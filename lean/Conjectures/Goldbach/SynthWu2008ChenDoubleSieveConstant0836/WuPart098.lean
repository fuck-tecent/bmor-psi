import Mathlib
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart096
import Conjectures.Goldbach.SynthWu2008ChenDoubleSieveConstant0836.WuPart097

-- Adapted from subfish-zhou/goldbach-lean, Apache-2.0.

section

-- Source: Wu08LargeQuadrature

noncomputable section

open Finset Set Real MeasureTheory

open scoped Classical

open Wu2008DoubleSieve FourRoughClosedMass

namespace Wu08FirstPrimeFour.Large

def Q (N : ℕ) (e : Bool) : ℝ := primeOrderedClosedSum N (1/10) FourRoughClosedMass.beta (Q1 N e)

def I (e : Bool) : ℝ := ∫ x in (1/10 : ℝ)..FourRoughClosedMass.beta, J1 e x/x

theorem cutoff_geometry : (1/10 : ℝ) ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta ∧ (1/10 : ℝ) ∈ low := by
  norm_num [FourRoughClosedMass.alpha,FourRoughClosedMass.beta,truncatedSixthLowerAlpha,truncatedSixthLowerBeta,low]

theorem inner_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool, ∀ x ∈ low,
      |Q1 N e x-J1 e x| ≤ ε := by
  let η := ε/31
  have hη : 0 < η := div_pos hε (by norm_num)
  obtain ⟨T0,hT0,h0⟩ := windowMass_uniform
  obtain ⟨T1,_,h1⟩ := SeventhEighth.classical_low_weighted_uniform 15 7200 η
    (by norm_num) (by norm_num) hη
  obtain ⟨T2,_,h2⟩ := SeventhEighth.classical_low_weighted_uniform 60 29250 η
    (by norm_num) (by norm_num) hη
  obtain ⟨T3,_,h3⟩ := SeventhEighth.classical_low_weighted_uniform 240 116100 η
    (by norm_num) (by norm_num) hη
  refine ⟨max T0 (max T1 (max T2 T3)),hT0.trans (le_max_left _ _),?_⟩
  intro N hN e x hx
  have hn : 1 < N := by omega
  have hm := h0 N (by omega)
  have hinner (y z : ℝ) (hy : y ∈ low) (hz : z ∈ low) :
      |Q3 N e x y z-J3 e x y z| ≤ η :=
    (h1 N (by omega) (F x y z) (lower e z) (upper e z)
      (low_continuous (F_fourth hx hy hz)) (fun t _ => F_bound x y z t)
      (F_fourth hx hy hz) (lower_low e z).1 (lower_le_upper e z) (upper_low e z).2).le
  have hmiddle (y : ℝ) (hy : y ∈ low) : |Q2 N e x y-J2 e x y| ≤ 6*η := by
    have hr := closed_replace hn (cap_low y) beta_low hm hη.le (fun z hz => hinner y z hy hz)
    have hq := (h2 N (by omega) (J3 e x y) (cap y) FourRoughClosedMass.beta
      (low_continuous (J3_third e hx hy)) (fun z _ => J3_bound e x y z)
      (J3_third e hx hy) (cap_low y).1 (cap_mem y).2 beta_low.2).le
    have ht := abs_sub_le (Q2 N e x y) (primeOrderedClosedSum N (cap y) FourRoughClosedMass.beta (J3 e x y)) (J2 e x y)
    change |Q2 N e x y-primeOrderedClosedSum N (cap y) FourRoughClosedMass.beta (J3 e x y)| ≤ _ at hr
    change |primeOrderedClosedSum N (cap y) FourRoughClosedMass.beta (J3 e x y)-J2 e x y| ≤ _ at hq
    linarith only [hr,hq,ht]
  have hr := closed_replace hn (cap_low x) beta_low hm (show 0 ≤ 6*η by positivity) hmiddle
  have hq := (h3 N (by omega) (J2 e x) (cap x) FourRoughClosedMass.beta
    (low_continuous (J2_second e hx)) (fun y _ => J2_bound e x y)
    (J2_second e hx) (cap_low x).1 (cap_mem x).2 beta_low.2).le
  have ht := abs_sub_le (Q1 N e x) (primeOrderedClosedSum N (cap x) FourRoughClosedMass.beta (J2 e x)) (J1 e x)
  change |Q1 N e x-primeOrderedClosedSum N (cap x) FourRoughClosedMass.beta (J2 e x)| ≤ _ at hr
  change |primeOrderedClosedSum N (cap x) FourRoughClosedMass.beta (J2 e x)-J1 e x| ≤ _ at hq
  dsimp [η] at hr hq
  linarith only [hr,hq,ht]

theorem partial_quadrature {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool, |Q N e-I e| < ε := by
  have hε6 : 0 < ε/6 := by positivity
  obtain ⟨T0,hT0,h0⟩ := windowMass_uniform
  obtain ⟨T1,_,h1⟩ := inner_uniform hε6
  obtain ⟨T2,_,h2⟩ := SeventhEighth.classical_low_weighted_uniform 960 464400 (ε/6)
    (by norm_num) (by norm_num) hε6
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN e
  have hn : 1 < N := by omega
  have hr := closed_replace hn cutoff_geometry.2 beta_low (h0 N (by omega)) hε6.le
    (h1 N (by omega) e)
  have hq := h2 N (by omega) (J1 e) (1/10) FourRoughClosedMass.beta (low_continuous (J1_lip e))
    (fun x _ => J1_bound e x) (J1_lip e) cutoff_geometry.2.1 cutoff_geometry.1.2 beta_low.2
  have ht := abs_sub_le (Q N e) (primeOrderedClosedSum N (1/10) FourRoughClosedMass.beta (J1 e)) (I e)
  change |Q N e-primeOrderedClosedSum N (1/10) FourRoughClosedMass.beta (J1 e)| ≤ _ at hr
  change |primeOrderedClosedSum N (1/10) FourRoughClosedMass.beta (J1 e)-I e| < _ at hq
  linarith only [hr,hq,ht]

theorem outer_identification (e : Bool) {x : ℝ} (hx : x ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta) :
    J1 e x/x = if e then regularOuter11 x else regularOuter10 x := by
  unfold J1 J2 J3
  simp_rw [← intervalIntegral.integral_div]
  rw [cap_eq hx]
  apply Eq.symm
  cases e
  · rw [ite_eq_right (by decide),outer10_eq hx]
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [uIcc_of_le hx.2] at hy
    have hy' : y ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta := ⟨hx.1.trans hy.1,hy.2⟩
    rw [cap_eq hy']
    apply intervalIntegral.integral_congr
    intro z hz
    dsimp only
    rw [uIcc_of_le hy.2] at hz
    have hz' : z ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta := ⟨hy'.1.trans hz.1,hz.2⟩
    simp only [lower,upper,Bool.false_eq_true,↓reduceIte,cap_eq hz']
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    rw [uIcc_of_le hz.2] at ht
    rw [F,cap_eq hx,cap_eq hy',cap_eq hz',ten_clip_identity hx.1 hy.1 hz.1 ht.1 ht.2]
    rw [← kernel_identity]
    ring
  · rw [ite_eq_left rfl,outer11_eq hx]
    apply intervalIntegral.integral_congr
    intro y hy
    dsimp only
    rw [uIcc_of_le hx.2] at hy
    have hy' : y ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta := ⟨hx.1.trans hy.1,hy.2⟩
    rw [cap_eq hy']
    apply intervalIntegral.integral_congr
    intro z hz
    dsimp only
    rw [uIcc_of_le hy.2] at hz
    have hz' : z ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta := ⟨hy'.1.trans hz.1,hz.2⟩
    simp only [lower,upper,↓reduceIte,cap_eq hz']
    apply intervalIntegral.integral_congr
    intro t ht
    dsimp only
    have hb : FourRoughClosedMass.beta ≤ lam-z := by linarith [fixed_geometry.2.2.2.2.2.2.1,hz.2]
    rw [uIcc_of_le hb] at ht
    rw [F,cap_eq hx,cap_eq hy',cap_eq hz',eleven_clip_identity hx.1 hy.1 hz.1 hz.2 ht.2]
    rw [← kernel_identity]
    ring

theorem integral_literal (e : Bool) :
    I e = ∫ x in (1/10 : ℝ)..FourRoughClosedMass.beta, if e then regularOuter11 x else regularOuter10 x := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le cutoff_geometry.1.2] at hx
  exact outer_identification e ⟨cutoff_geometry.1.1.trans hx.1,hx.2⟩

theorem integral_nonneg (e : Bool) : 0 ≤ I e := by
  rw [integral_literal]
  apply intervalIntegral.integral_nonneg cutoff_geometry.1.2
  intro x hx
  have hh : x ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta := ⟨cutoff_geometry.1.1.trans hx.1,hx.2⟩
  cases e
  · exact Wu08OriginalFourWeights.outer10_nonneg hh
  · exact Wu08OriginalFourWeights.outer11_nonneg hh

end Wu08FirstPrimeFour.Large

end

end

section

-- Source: Wu08SmallWeightedQuadrature

noncomputable section

open Finset Set Real MeasureTheory

open scoped Classical

open Wu2008DoubleSieve FourRoughClosedMass

namespace Wu08FirstPrimeFour.SmallQuadrature

def W (x : ℝ) : ℝ := (36/5)/(1-x)

def Q (N : ℕ) (e : Bool) : ℝ :=
  primeOrderedClosedSum N FourRoughClosedMass.alpha (1/10) (fun x => W x*Q1 N e x)

def I (e : Bool) : ℝ :=
  ∫ x in FourRoughClosedMass.alpha..(1/10 : ℝ), W x*J1 e x/x

theorem W_bounds {x : ℝ} (hx : x ∈ low) : 0 ≤ W x ∧ W x ≤ 11 := by
  have hp : 0 < 1-x := by linarith [hx.2]
  refine ⟨div_nonneg (by norm_num) hp.le,?_⟩
  unfold W
  apply (div_le_iff₀ hp).mpr
  linarith [hx.2]

theorem weighted_bound (e : Bool) : bounded 11000 (fun x => W x*J1 e x) := by
  intro x hx
  rw [abs_mul,abs_of_nonneg (W_bounds hx).1]
  exact (mul_le_mul (W_bounds hx).2 (J1_bound e x) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem weighted_lip (e : Bool) : lip 60000000 (fun x => W x*J1 e x) := by
  intro x hx y hy
  have hq := quotient_low (x := J1 e x) (y := J1 e y)
    (b := 1-x) (d := 1-y) (by linarith [hx.2]) (by linarith [hy.2]) (J1_bound e y)
  have hd : |(1-x)-(1-y)|=|x-y| := by
    rw [show (1-x)-(1-y)=-(x-y) by ring,abs_neg]
  rw [hd] at hq
  have hj := J1_lip e x hx y hy
  have he : W x*J1 e x-W y*J1 e y = (36/5)*(J1 e x/(1-x)-J1 e y/(1-y)) := by
    unfold W
    ring
  rw [he,abs_mul,abs_of_pos (by norm_num : (0 : ℝ)<36/5)]
  have hh := mul_le_mul_of_nonneg_left hq (by norm_num : (0 : ℝ)≤36/5)
  nlinarith only [hh,hj,abs_nonneg (x-y)]

theorem weighted_quadrature {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool, |Q N e-I e| < ε := by
  have hη : 0 < ε/56 := by positivity
  obtain ⟨T0,hT0,h0⟩ := windowMass_uniform
  obtain ⟨T1,_,h1⟩ := Large.inner_uniform hη
  obtain ⟨T2,_,h2⟩ := SeventhEighth.classical_low_weighted_uniform 11000 60000000 (ε/56)
    (by norm_num) (by norm_num) hη
  refine ⟨max T0 (max T1 T2),hT0.trans (le_max_left _ _),?_⟩
  intro N hN e
  have hn : 1 < N := by omega
  have hd : ∀ x ∈ low, |W x*Q1 N e x-W x*J1 e x| ≤ 11*(ε/56) := by
    intro x hx
    rw [← mul_sub,abs_mul,abs_of_nonneg (W_bounds hx).1]
    exact mul_le_mul (W_bounds hx).2 (h1 N (by omega) e x hx) (abs_nonneg _) (by norm_num)
  have hr := closed_replace hn alpha_low Large.cutoff_geometry.2 (h0 N (by omega))
    (show 0 ≤ 11*(ε/56) by positivity) hd
  have hq := h2 N (by omega) (fun x => W x*J1 e x) FourRoughClosedMass.alpha (1/10)
    (low_continuous (weighted_lip e)) (weighted_bound e) (weighted_lip e)
    alpha_low.1 Large.cutoff_geometry.1.1 Large.cutoff_geometry.2.2
  have ht := abs_sub_le (Q N e)
    (primeOrderedClosedSum N FourRoughClosedMass.alpha (1/10) (fun x => W x*J1 e x)) (I e)
  change |Q N e-primeOrderedClosedSum N FourRoughClosedMass.alpha (1/10) (fun x => W x*J1 e x)| ≤ _ at hr
  change |primeOrderedClosedSum N FourRoughClosedMass.alpha (1/10) (fun x => W x*J1 e x)-I e| < _ at hq
  linarith only [hr,hq,ht]

theorem integral_literal (e : Bool) :
    I e = ∫ x in FourRoughClosedMass.alpha..(1/10 : ℝ),
      (36/5)/(1-x)*(if e then regularOuter11 x else regularOuter10 x) := by
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le Large.cutoff_geometry.1.1] at hx
  have hx' : x ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta :=
    ⟨hx.1,hx.2.trans Large.cutoff_geometry.1.2⟩
  dsimp only
  rw [← Large.outer_identification e hx']
  unfold W
  ring

end Wu08FirstPrimeFour.SmallQuadrature

end

end

section

-- Source: Wu08LargeMassActual

noncomputable section

open Finset Real

open scoped Classical

open Wu2008DoubleSieve

namespace Wu08FirstPrimeFour.Large

def closedLabels (N : ℕ) (e : Bool) : Finset TruncatedFourPhysical.Quad :=
  (LastPrimeFour.fourClosedLabels N e).filter fun q => (N : ℝ)^(1/10 : ℝ) ≤ q.1

theorem closedLabels_subset (N : ℕ) (e : Bool) :
    closedLabels N e ⊆ FourRoughClosedMass.labels10 N ∪ FourRoughClosedMass.labels11 N := by
  intro q hq
  have h := (mem_filter.mp hq).1
  cases e
  · exact mem_union_left _ h
  · exact mem_union_right _ h

theorem actual_mass_le_closed (N : ℕ) (e : Bool) :
    (family N e).mass ≤ FourRoughClosedMass.mass N (closedLabels N e) := by
  let S := (family N e).labels.sigma fun t => (family N e).primes t
  have hm : (S.card : ℝ) = (family N e).mass := by
    simp only [S, card_sigma, Nat.cast_sum, LabelledPhysical.Family.mass]
    apply sum_congr rfl
    intro t _
    change (_ : ℝ) = 1 * _
    rw [one_mul]
  have hmap : Set.MapsTo LastPrimeFour.unswitch S
      ((closedLabels N e).sigma fun q => FourRoughClosedMass.cofactor N q) := by
    rintro ⟨⟨a,b,c,n⟩,d⟩ hx
    obtain ⟨ht,hd⟩ := mem_sigma.mp hx
    have ht' := mem_filter.mp ht
    have old : (⟨(a,b,c,n),d⟩ : Σ _ : LastPrimeFour.Index, ℕ) ∈
        LastPrimeFour.fourFullProfiles N e := mem_sigma.mpr ⟨ht'.1,hd⟩
    obtain ⟨hq,hn⟩ := mem_sigma.mp (LastPrimeFour.fourFullProfiles_maps old)
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨hq,ht'.2.le⟩,hn⟩
  have hc := card_le_card_of_injOn LastPrimeFour.unswitch hmap
    LastPrimeFour.unswitch_injective.injOn
  rw [← hm]
  have ht : ((((closedLabels N e).sigma fun q => FourRoughClosedMass.cofactor N q).card : ℕ) : ℝ) =
      FourRoughClosedMass.mass N (closedLabels N e) := by
    simp only [FourRoughClosedMass.mass,card_sigma,Nat.cast_sum]
  exact (show (S.card : ℝ) ≤ _ by exact_mod_cast hc).trans_eq ht

theorem closed_reciprocal_uniform :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool,
      FourRoughClosedMass.reciprocalMass (closedLabels N e) ≤ 625 := by
  obtain ⟨T,hT,h⟩ := FourRoughClosedMass.actual_reciprocal_uniform
  refine ⟨T,hT,?_⟩
  intro N hN e
  have hs : FourRoughClosedMass.reciprocalMass (closedLabels N e) ≤
      FourRoughClosedMass.reciprocalMass (LastPrimeFour.fourClosedLabels N e) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)
  apply hs.trans
  cases e
  · exact (h N hN).1
  · exact (h N hN).2

theorem actual_mass_main_paid {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool,
      (family N e).mass ≤
        (FourRoughClosedMass.mainMass N (closedLabels N e)+ε)*((N : ℝ)/log N) := by
  let τ := ε*FourRoughClosedMass.alpha/625
  have ha := FourRoughClosedMass.fixed_geometry.2.1
  have ht : 0 < τ := div_pos (mul_pos hε ha) (by norm_num)
  obtain ⟨T1,hT1,h1⟩ := FourRoughClosedMass.actual_pointwise_upper ht
  obtain ⟨T2,_,h2⟩ := closed_reciprocal_uniform
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN e
  have hscale : 0 ≤ (N : ℝ)/log N := div_nonneg (Nat.cast_nonneg N)
    (log_pos (by exact_mod_cast (show 1 < N by omega))).le
  have hs : FourRoughClosedMass.mass N (closedLabels N e) ≤
      ((N : ℝ)/log N)*(FourRoughClosedMass.mainMass N (closedLabels N e)+
        (τ/FourRoughClosedMass.alpha)*FourRoughClosedMass.reciprocalMass (closedLabels N e)) := by
    calc
      _ ≤ ∑ q ∈ closedLabels N e, ((N : ℝ)/log N)*
          (FourRoughClosedMass.mainTerm N q+(τ/FourRoughClosedMass.alpha)/fourModulusProduct q) :=
        sum_le_sum fun q hq => h1 N (by omega) q (closedLabels_subset N e hq)
      _ = _ := by
        rw [← mul_sum]
        congr 1
        simp only [FourRoughClosedMass.mainMass,FourRoughClosedMass.reciprocalMass,
          sum_add_distrib,mul_sum,mul_one_div]
  have herr : (τ/FourRoughClosedMass.alpha)*
      FourRoughClosedMass.reciprocalMass (closedLabels N e) ≤ ε := by
    calc
      _ ≤ (τ/FourRoughClosedMass.alpha)*625 :=
        mul_le_mul_of_nonneg_left (h2 N (by omega) e) (div_nonneg ht.le ha.le)
      _ = ε := by dsimp [τ]; field_simp [ha.ne']
  exact (actual_mass_le_closed N e).trans (hs.trans
    ((mul_le_mul_of_nonneg_left (add_le_add_right herr _) hscale).trans_eq (mul_comm _ _)))

end Wu08FirstPrimeFour.Large

end

end

section

-- Source: Wu08LargeMassQuadrature

noncomputable section

open Finset Real Set

open scoped Classical

open Wu2008DoubleSieve FourRoughClosedMass LiLiuPrereqBuchstab

namespace Wu08FirstPrimeFour.Large

theorem partial_first_primes {N : ℕ} (hN : 1 < N) :
    (primesIcc ((N : ℝ)^FourRoughClosedMass.alpha) ((N : ℝ)^FourRoughClosedMass.beta)).filter
      (fun a : ℕ => (N : ℝ)^(1/10 : ℝ) ≤ (a : ℝ)) =
      primesIcc ((N : ℝ)^(1/10 : ℝ)) ((N : ℝ)^FourRoughClosedMass.beta) := by
  have hpow : (N : ℝ)^FourRoughClosedMass.alpha ≤ (N : ℝ)^(1/10 : ℝ) :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) cutoff_geometry.1.1
  ext a
  rw [mem_filter]
  simp only [mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) FourRoughClosedMass.beta)]
  constructor
  · rintro ⟨⟨hp,_,hu⟩,hl⟩
    exact ⟨hp,hl,hu⟩
  · rintro ⟨hp,hl,hu⟩
    exact ⟨⟨hp,hpow.trans hl,hu⟩,hl⟩

theorem closed_main_nested {N : ℕ} (hN : 1 < N) (e : Bool) :
    mainMass N (closedLabels N e) =
      ∑ a ∈ primesIcc ((N : ℝ)^(1/10 : ℝ)) ((N : ℝ)^FourRoughClosedMass.beta),
      ∑ b ∈ primesIcc a ((N : ℝ)^FourRoughClosedMass.beta),
      ∑ c ∈ primesIcc b ((N : ℝ)^FourRoughClosedMass.beta),
      ∑ d ∈ primesIcc (if e then (N : ℝ)^FourRoughClosedMass.beta else c)
        (if e then (N : ℝ)^lam/c else (N : ℝ)^FourRoughClosedMass.beta),
        density (coord N a) (coord N b) (coord N c) (coord N d)/(a*b*c*d : ℝ) := by
  have heq : LastPrimeFour.fourClosedLabels N e = labelSet N e := (labelSet_eq N e).symm
  rw [mainMass,closedLabels,heq,sum_filter,labelSet]
  have nested (f : TruncatedFourPhysical.Quad → ℝ) (l u : ℕ → ℝ) :
      (∑ q ∈ FourRoughClosedMass.labels N l u, f q) =
        ∑ a ∈ primesIcc ((N : ℝ)^FourRoughClosedMass.alpha) ((N : ℝ)^FourRoughClosedMass.beta),
        ∑ b ∈ primesIcc a ((N : ℝ)^FourRoughClosedMass.beta),
        ∑ c ∈ primesIcc b ((N : ℝ)^FourRoughClosedMass.beta),
        ∑ d ∈ primesIcc (l c) (u c), f (a,b,c,d) := by
    simp only [FourRoughClosedMass.labels,sum_map,sum_sigma]
    rfl
  rw [nested,← partial_first_primes hN,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : (N : ℝ)^(1/10 : ℝ) ≤ a
  · simp only [ha,↓reduceIte,mainTerm,fourModulusProduct,Nat.cast_mul]
  · simp only [ha,↓reduceIte,sum_const_zero]

theorem closed_main_eq_Q {N : ℕ} (hN : 1 < N) (e : Bool) :
    mainMass N (closedLabels N e) = Q N e := by
  rw [closed_main_nested hN e]
  unfold Q primeOrderedClosedSum
  apply sum_congr rfl
  intro a ha
  have hca0 := closed_coord hN ha
  have hca : coord N a ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta :=
    ⟨cutoff_geometry.1.1.trans hca0.1,hca0.2⟩
  have hpa := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) FourRoughClosedMass.beta)).mp ha).1
  have haold : a ∈ primesIcc ((N : ℝ)^FourRoughClosedMass.alpha) ((N : ℝ)^FourRoughClosedMass.beta) :=
    (mem_filter.mp ((partial_first_primes hN).symm ▸ ha)).1
  unfold Q1 primeOrderedClosedSum
  simp only [← coord_eq_log]
  rw [cap_eq hca,rpow_coord hN hpa.pos,sum_div]
  apply sum_congr rfl
  intro b hb
  have hcb := prime_row_coord hN hca hpa.pos hb
  have hpb := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) FourRoughClosedMass.beta)).mp hb).1
  unfold Q2 primeOrderedClosedSum
  simp only [← coord_eq_log]
  rw [cap_eq hcb,rpow_coord hN hpb.pos,sum_div,sum_div]
  apply sum_congr rfl
  intro c hc
  have hcc := prime_row_coord hN hcb hpb.pos hc
  have hpc := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) FourRoughClosedMass.beta)).mp hc).1
  unfold Q3 primeOrderedClosedSum
  simp only [← coord_eq_log]
  obtain ⟨hl,hu⟩ := last_windows hN hpc.pos hcc e
  rw [hl,hu,sum_div,sum_div,sum_div]
  apply sum_congr rfl
  intro d hd
  have hq : (a,b,c,d) ∈ labelSet N e := mem_labels.mpr ⟨haold,hb,hc,hd⟩
  rw [F_actual hN e hq]
  ring

theorem actual_mass_integral_paid {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool,
      (family N e).mass ≤ (I e+ε)*((N : ℝ)/log N) := by
  have hh : 0 < ε/2 := by positivity
  obtain ⟨T1,hT1,h1⟩ := actual_mass_main_paid hh
  obtain ⟨T2,_,h2⟩ := partial_quadrature hh
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN e
  have hn : 1 < N := by omega
  have hm := h1 N (by omega) e
  rw [closed_main_eq_Q hn e] at hm
  have hq := (abs_lt.mp (h2 N (by omega) e)).2
  have he : Q N e+ε/2 ≤ I e+ε := by linarith only [hq]
  exact hm.trans (mul_le_mul_of_nonneg_right he (div_nonneg (Nat.cast_nonneg N)
    (log_pos (by exact_mod_cast hn)).le))

end Wu08FirstPrimeFour.Large

end

end

section

-- Source: Wu08LargeCountTerminal

noncomputable section

open Finset Real

open scoped Classical

open Wu2008DoubleSieve

namespace Wu08FirstPrimeFour.Large

theorem large_card_integral {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N → ∀ e : Bool,
      ((large N e).card : ℝ) ≤ (8*I e+ε)*(wuSingularSeries N*N/log N^2) := by
  let H := I false+I true+10
  have h0 := integral_nonneg false
  have h1 := integral_nonneg true
  have hH : 0 < H := by dsimp [H]; linarith only [h0,h1]
  let η := min 1 (ε/H)
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε hH)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hbudget : η*H ≤ ε := (le_div_iff₀ hH).mp (min_le_right _ _)
  obtain ⟨T1,hT1,hs⟩ := coefficient_eight hη
  obtain ⟨T2,_,hm⟩ := actual_mass_integral_paid hη
  refine ⟨max T1 T2,hT1.trans (le_max_left _ _),?_⟩
  intro N hN he e
  have hn : 0 < N := by omega
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hS := wuSingularSeries_pos N hn
  have hscale : 0 ≤ wuSingularSeries N*N/log N^2 := by positivity
  have hi : I e+10 ≤ H := by cases e <;> dsimp [H] <;> linarith only [h0,h1]
  have hpay : (8+η)*(I e+η)+η ≤ 8*I e+ε := by
    have hp := mul_le_mul_of_nonneg_left hi hη.le
    have hsq := mul_le_mul_of_nonneg_left hη1 hη.le
    nlinarith only [hp,hsq,hbudget]
  have hp := mul_le_mul_of_nonneg_left (hm N (by omega) e)
    (show 0 ≤ (8+η)*wuSingularSeries N/log N by positivity)
  calc
    _ ≤ ((8+η)*wuSingularSeries N/log N)*(family N e).mass+
        η*(wuSingularSeries N*N/log N^2) := hs N (by omega) he e
    _ ≤ ((8+η)*wuSingularSeries N/log N)*((I e+η)*((N : ℝ)/log N))+
        η*(wuSingularSeries N*N/log N^2) := add_le_add hp le_rfl
    _ = ((8+η)*(I e+η)+η)*(wuSingularSeries N*N/log N^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hpay hscale

theorem large_pair_integral {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      ((large N false).card : ℝ)+(large N true).card ≤
        (8*(I false+I true)+ε)*(wuSingularSeries N*N/log N^2) := by
  obtain ⟨T,hT,h⟩ := large_card_integral (show 0 < ε/2 by positivity)
  refine ⟨T,hT,?_⟩
  intro N hN he
  calc
    _ ≤ (8*I false+ε/2)*(wuSingularSeries N*N/log N^2)+
        (8*I true+ε/2)*(wuSingularSeries N*N/log N^2) := by
      exact add_le_add (h N hN he false) (h N hN he true)
    _ = _ := by ring

theorem large_prefix_joint {ε ξmax : ℝ} (hε : 0 < ε) (hmax : 0 < ξmax) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ min ξmax (1/2) ∧ ∃ T : ℕ, 512 ≤ T ∧
      ∀ N : ℕ, T ≤ N → Even N →
        ((large N false).card : ℝ)+(large N true).card+
          (smallPrefix N false ξ).card+(smallPrefix N true ξ).card ≤
            (8*(I false+I true)+ε)*(wuSingularSeries N*N/log N^2) := by
  obtain ⟨ξ,hξ,hξu,T1,_,h1⟩ := Prefix.smallPrefix_pair_payment
    (show 0 < ε/2 by positivity) hmax
  obtain ⟨T2,hT2,h2⟩ := large_pair_integral (show 0 < ε/2 by positivity)
  refine ⟨ξ,hξ,hξu,max T1 T2,hT2.trans (le_max_right _ _),?_⟩
  intro N hN he
  have hp := h1 N (by omega) he
  have hl := h2 N (by omega) he
  linarith only [hp,hl]

theorem properPairCore_large_prefix_paid {ε ξmax : ℝ} (hε : 0 < ε) (hmax : 0 < ξmax) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ min ξmax (1/2) ∧ ∃ T : ℕ, 512 ≤ T ∧
      ∀ N : ℕ, T ≤ N → Even N → ∀ ρ δ η : ℝ,
        Normalization.properPairCore N ξ ρ δ η ≤
          Normalization.properMain N false ξ ρ δ η+
          Normalization.properMain N true ξ ρ δ η+
          (8*(I false+I true)+ε)*(wuSingularSeries N*N/log N^2) := by
  obtain ⟨ξ,hξ,hξu,T,hT,h⟩ := large_prefix_joint hε hmax
  refine ⟨ξ,hξ,hξu,T,hT,?_⟩
  intro N hN he ρ δ η
  have hp := h N hN he
  unfold Normalization.properPairCore
  linarith only [hp]

end Wu08FirstPrimeFour.Large

end

end

section

-- Source: Wu08LargeOriginalPairPort

noncomputable section

open Real

open Wu2008DoubleSieve

namespace Wu08FirstPrimeFour.Large

theorem original_pair_large_prefix_paid {σ ξmax : ℝ} (hσ : 0 < σ) (hmax : 0 < ξmax) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ min ξmax (1/2) ∧
      ∀ (A : ℕ) (ρ ε δ η κ : ℝ),
      1 < ρ → ρ ≤ 5/4 → 0 < ε → ε < truncatedSixthLowerAlpha → ε < δ →
      δ < 1/2 → 0 < η → η < 1/8 → 0 < κ →
      ∃ N₀ : ℝ, ∀ N : ℕ, N₀ ≤ (N : ℝ) → Even N →
        (TruncatedFourPhysical.Q10 N : ℝ)+(TruncatedFourPhysical.Q11 N : ℝ) ≤
          Normalization.properMain N false ξ ρ δ η+
          Normalization.properMain N true ξ ρ δ η+
          (8*(I false+I true)+σ)*(wuSingularSeries N*N/log N^2)+
          (N : ℝ)/log (N : ℝ)^A+κ*wuSingularSeries N*N/log N^2 := by
  obtain ⟨ξ,hξ,hξu,T,_,hpaid⟩ := properPairCore_large_prefix_paid hσ hmax
  refine ⟨ξ,hξ,hξu,?_⟩
  intro A ρ ε δ η κ hρ hρu hε hεa hεδ hδ hη hηu hκ
  have hξ1 : ξ ≤ 1 := (hξu.trans (min_le_right _ _)).trans (by norm_num)
  obtain ⟨N₀,hraw⟩ := Normalization.original_pair_paid_upper A hξ hξ1 hρ hρu
    hε hεa hεδ hδ hη hηu hκ
  refine ⟨max N₀ (T : ℝ),?_⟩
  intro N hN he
  have hNT : T ≤ N := by exact_mod_cast ((le_max_right N₀ (T : ℝ)).trans hN)
  have hp := hpaid N hNT he ρ δ η
  have hr := hraw N ((le_max_left _ _).trans hN) he
  linarith only [hp,hr]

end Wu08FirstPrimeFour.Large

end

end

section

-- Source: Wu08FourMainEpsilon

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuPrereqWF

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Wu08FirstPrimeFour.Normalization

def normalizationLoss (C t : ℝ) : ℝ :=
  ((1+t)^2-1)*8+(1+t)^2*(32*t+4*exp (-eulerMascheroniConstant)*C*t+t)

theorem normalizationLoss_small (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1/8 ∧ normalizationLoss C t < ε := by
  have ht : Tendsto (normalizationLoss C) (nhds 0) (nhds 0) := by
    have hc : ContinuousAt (normalizationLoss C) 0 := by unfold normalizationLoss; fun_prop
    simpa only [normalizationLoss,add_zero,one_pow,sub_self,zero_mul,mul_zero,zero_add] using hc.tendsto
  obtain ⟨r,hr,hnear⟩ := Metric.tendsto_nhds_nhds.mp ht ε hε
  obtain ⟨t,ht0,htu⟩ := exists_between (lt_min hr (by norm_num : (0 : ℝ) < 1/8))
  have htr : t < r := htu.trans_le (min_le_left _ _)
  have hclose := hnear (show dist t (0 : ℝ) < r by simpa only [Real.dist_eq,sub_zero,abs_of_pos ht0] using htr)
  refine ⟨t,ht0,htu.trans_le (min_le_right _ _),?_⟩
  have hh : |normalizationLoss C t| < ε := by simpa only [Real.dist_eq,sub_zero] using hclose
  exact (abs_lt.mp hh).2

theorem gridMass_weight_le_eight {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hN : (4 : ℝ) ≤ N) (hξ : 0 < ξ) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hbig : 4 ≤ (N : ℝ)^truncatedSixthLowerAlpha/2) :
    0 ≤ plainGridMass N e ξ ρ ∧ weightedGridMass N e ξ ρ ≤ 8*plainGridMass N e ξ ρ := by
  refine ⟨sum_nonneg (fun k _ => cellMass_nonneg _ _ _ _ k),?_⟩
  unfold weightedGridMass plainGridMass
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  obtain ⟨_,_,_,hTl,hTu⟩ := occupied_geometry hξ hρ hρu hk
  have hT : 1 ≤ (2/3 : ℝ)*ρ^k.1 := by linarith
  obtain ⟨hx,hxu,_⟩ := level_log_geometry (δ := 0) hN hT hTu
  exact mul_le_mul_of_nonneg_right (cellWeight_bounds hx hxu).2 (cellMass_nonneg _ _ _ _ _)

end Wu08FirstPrimeFour.Normalization

end

end

section

-- Source: Wu08SmallGridGeometry

noncomputable section

open Finset Real

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Wu08FirstPrimeFour.SmallGrid

open Normalization

theorem rectangle_faces {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) {k : Key}
    (hk : k ∈ occupied N e ξ ρ) (hbig : 3 ≤ ρ^k.1)
    {t : Long} (ht : t ∈ longCell N e ξ ρ k)
    {a : ℕ} (ha : a ∈ shortCell ρ k) :
    LastPrimeFour.z N/ρ ≤ (a : ℝ) ∧
      (a : ℝ) < ρ*(N : ℝ)^(1/10 : ℝ) ∧ (a : ℝ) < ρ*t.1 ∧
      (a : ℝ)*(longProduct t : ℝ) < ρ*N ∧
      ξ*N < ρ*((a : ℝ)*(longProduct t : ℝ)) := by
  have hr : 0 < ρ := by linarith
  obtain ⟨hal,hau⟩ := (shortCell_mem hρ hρu k hbig a).mp ha
  obtain ⟨htL,_,_,_,hAb,hprod,hprefix⟩ := mem_filter.mp ht
  have hm : 0 < (longProduct t : ℝ) := by
    obtain ⟨hb,hc,hd,hn⟩ := longLabels_positive htL
    unfold longProduct
    positivity
  obtain ⟨x,hx,hkey⟩ := mem_image.mp hk
  obtain ⟨_,_,hz,hu,_,_,_⟩ := positive_data hx
  obtain ⟨hwl,hwu,_,_⟩ := grid_bounds hρ hx
  rw [hkey] at hwl hwu
  rw [pow_succ] at hau hwu hprefix
  have hAl : LastPrimeFour.z N ≤ ρ*ρ^k.1 := by nlinarith only [hz,hwu.le]
  have hAu : ρ^k.1 ≤ (N : ℝ)^(1/10 : ℝ) := hwl.trans hu
  refine ⟨(div_le_iff₀ hr).mpr ?_,?_,?_,?_,?_⟩
  · exact hAl.trans (by nlinarith only [mul_le_mul_of_nonneg_left hal hr.le])
  · exact hau.trans_le (by nlinarith only [mul_le_mul_of_nonneg_left hAu hr.le])
  · exact hau.trans (by nlinarith only [mul_lt_mul_of_pos_left hAb hr])
  · have h1 := mul_lt_mul_of_pos_right hau hm
    have h2 := mul_lt_mul_of_pos_left hprod hr
    nlinarith only [h1,h2]
  · have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hal hm.le) hr.le
    nlinarith only [hprefix,hh]

theorem index_unique {ρ x : ℝ} (hρ : 1 < ρ) {i j : ℕ}
    (hi : ρ^i ≤ x ∧ x < ρ^(i+1)) (hj : ρ^j ≤ x ∧ x < ρ^(j+1)) : i=j := by
  apply le_antisymm
  · by_contra h
    have hh : j+1 ≤ i := by omega
    have hp := pow_le_pow_right₀ hρ.le hh
    linarith only [hi.1,hj.2,hp]
  · by_contra h
    have hh : i+1 ≤ j := by omega
    have hp := pow_le_pow_right₀ hρ.le hh
    linarith only [hj.1,hi.2,hp]

theorem rectangle_key_unique {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hρ : 1 < ρ) (hρu : ρ ≤ 5/4) {k l : Key}
    (hkbig : 3 ≤ ρ^k.1) (hlbig : 3 ≤ ρ^l.1)
    {t : Long} (htk : t ∈ longCell N e ξ ρ k) (htl : t ∈ longCell N e ξ ρ l)
    {a : ℕ} (hak : a ∈ shortCell ρ k) (hal : a ∈ shortCell ρ l) : k=l := by
  apply Prod.ext
  · exact index_unique hρ ((shortCell_mem hρ hρu k hkbig a).mp hak)
      ((shortCell_mem hρ hρu l hlbig a).mp hal)
  · exact index_unique hρ ⟨(mem_filter.mp htk).2.1,(mem_filter.mp htk).2.2.1⟩
      ⟨(mem_filter.mp htl).2.1,(mem_filter.mp htl).2.2.1⟩

def atomWeight (N a : ℕ) : ℝ :=
  (36/5)/(1-min (log (a : ℝ)/log N) (1/10))

theorem atomWeight_nonneg (N a : ℕ) : 0 ≤ atomWeight N a := by
  unfold atomWeight
  apply div_nonneg (by norm_num)
  linarith [min_le_right (log (a : ℝ)/log N) (1/10 : ℝ)]

theorem cellWeight_le_atomWeight {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hN : (4 : ℝ) ≤ N) (hξ : 0 < ξ) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    {k : Key} (hk : k ∈ occupied N e ξ ρ) (hbig : 3 ≤ ρ^k.1)
    {a : ℕ} (ha : a ∈ shortCell ρ k) : cellWeight N ρ k ≤ atomWeight N a := by
  have hg := occupied_geometry hξ hρ hρu hk
  have hT : 1 ≤ (2/3 : ℝ)*ρ^k.1 := by linarith
  obtain ⟨_,hu,_⟩ := level_log_geometry (δ := 0) hN hT hg.2.2.2.2
  have hal := ((shortCell_mem hρ hρu k hbig a).mp ha).1
  have ht0 : 0 < (2/3 : ℝ)*ρ^k.1 := by linarith
  have hTa : (2/3 : ℝ)*ρ^k.1 ≤ (a : ℝ) := by linarith
  have hcoord : cellCoord N ρ k ≤ log (a : ℝ)/log N :=
    div_le_div_of_nonneg_right (log_le_log ht0 hTa) (log_nonneg (by linarith))
  have hm := le_min hcoord hu
  unfold cellWeight atomWeight
  exact div_le_div_of_nonneg_left (by norm_num)
    (by linarith [min_le_right (log (a : ℝ)/log N) (1/10 : ℝ)]) (by linarith)

end Wu08FirstPrimeFour.SmallGrid

end

end

section

-- Source: Wu08SmallGridTransport

noncomputable section

open Finset Real

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace Wu08FirstPrimeFour.SmallGrid

open Normalization

abbrev GridAtom := Σ _k : Key, Long × ℕ

def gridAtoms (N : ℕ) (e : Bool) (ξ ρ : ℝ) : Finset GridAtom :=
  (occupied N e ξ ρ).sigma fun k => (longCell N e ξ ρ k) ×ˢ shortCell ρ k

def relaxedAtoms (N : ℕ) (e : Bool) (ρ : ℝ) : Finset (Long × ℕ) :=
  (longLabels N e ×ˢ range (⌈ρ*(N : ℝ)^(1/10 : ℝ)⌉₊+1)).filter fun p =>
    LastPrimeFour.z N/ρ ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ ρ*(N : ℝ)^(1/10 : ℝ) ∧
    (p.2 : ℝ) < ρ*p.1.1 ∧ (p.2 : ℝ)*(longProduct p.1 : ℝ) < ρ*N

def relaxedMass (N : ℕ) (e : Bool) (ρ ε : ℝ) : ℝ :=
  ∑ p ∈ relaxedAtoms N e ρ, (atomWeight N p.2+ε)*beta N p.2

theorem occupied_big {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hξ : 0 < ξ) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hlarge : 4 ≤ (N : ℝ)^truncatedSixthLowerAlpha/2)
    {k : Key} (hk : k ∈ occupied N e ξ ρ) : 3 ≤ ρ^k.1 := by
  have hh := (occupied_geometry hξ hρ hρu hk).2.2.2.1
  linarith

theorem gridAtoms_injective {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hξ : 0 < ξ) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hlarge : 4 ≤ (N : ℝ)^truncatedSixthLowerAlpha/2) :
    Set.InjOn (fun p : GridAtom => p.2) (gridAtoms N e ξ ρ) := by
  rintro ⟨k,t,a⟩ hx ⟨l,u,b⟩ hy h
  have hp : (t,a)=(u,b) := h
  cases hp
  obtain ⟨hk,hta⟩ := mem_sigma.mp hx
  obtain ⟨hl,hub⟩ := mem_sigma.mp hy
  obtain ⟨htk,hak⟩ := mem_product.mp hta
  obtain ⟨htl,hal⟩ := mem_product.mp hub
  have he := rectangle_key_unique hρ hρu (occupied_big hξ hρ hρu hlarge hk)
    (occupied_big hξ hρ hρu hlarge hl) htk htl hak hal
  change k=l at he
  subst l
  rfl

theorem gridAtoms_maps {N : ℕ} {e : Bool} {ξ ρ : ℝ}
    (hξ : 0 < ξ) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hlarge : 4 ≤ (N : ℝ)^truncatedSixthLowerAlpha/2) :
    (gridAtoms N e ξ ρ).image (fun p : GridAtom => p.2) ⊆ relaxedAtoms N e ρ := by
  rintro p hp
  obtain ⟨⟨k,t,a⟩,hx,rfl⟩ := mem_image.mp hp
  obtain ⟨hk,hta⟩ := mem_sigma.mp hx
  obtain ⟨ht,ha⟩ := mem_product.mp hta
  obtain ⟨hl,hu,hab,hprod,_⟩ := rectangle_faces hρ hρu hk
    (occupied_big hξ hρ hρu hlarge hk) ht ha
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨(mem_filter.mp ht).1,?_⟩,hl,hu.le,hab,hprod⟩
  have hceil : a ≤ ⌈ρ*(N : ℝ)^(1/10 : ℝ)⌉₊ := by
    exact_mod_cast hu.le.trans (Nat.le_ceil _)
  exact mem_range.mpr (Nat.lt_succ_of_le hceil)

theorem gridMass_le_relaxed {N : ℕ} {e : Bool} {ξ ρ ε : ℝ}
    (hN : (4 : ℝ) ≤ N) (hξ : 0 < ξ) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    (hlarge : 4 ≤ (N : ℝ)^truncatedSixthLowerAlpha/2) (hε : 0 ≤ ε) :
    weightedGridMass N e ξ ρ+ε*plainGridMass N e ξ ρ ≤ relaxedMass N e ρ ε := by
  have heq : weightedGridMass N e ξ ρ+ε*plainGridMass N e ξ ρ =
      ∑ p ∈ gridAtoms N e ξ ρ, (cellWeight N ρ p.1+ε)*beta N p.2.2 := by
    unfold weightedGridMass plainGridMass
    rw [mul_sum,← sum_add_distrib]
    simp_rw [← add_mul,cellMass_labels,mul_sum]
    simp only [gridAtoms,sum_sigma,sum_product]
  rw [heq]
  calc
    _ ≤ ∑ p ∈ gridAtoms N e ξ ρ, (atomWeight N p.2.2+ε)*beta N p.2.2 := by
      apply sum_le_sum
      rintro ⟨k,t,a⟩ hp
      obtain ⟨hk,hta⟩ := mem_sigma.mp hp
      exact mul_le_mul_of_nonneg_right (add_le_add
        (cellWeight_le_atomWeight hN hξ hρ hρu hk (occupied_big hξ hρ hρu hlarge hk)
          (mem_product.mp hta).2) (le_refl ε)) (beta_nonneg N a)
    _ = ∑ p ∈ (gridAtoms N e ξ ρ).image (fun p : GridAtom => p.2),
        (atomWeight N p.2+ε)*beta N p.2 := by
      rw [sum_image (gridAtoms_injective hξ hρ hρu hlarge)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (gridAtoms_maps hξ hρ hρu hlarge)
      (fun p _ _ => mul_nonneg (add_nonneg (atomWeight_nonneg N p.2) hε) (beta_nonneg N p.2))

end Wu08FirstPrimeFour.SmallGrid

end

end

section

-- Source: Wu08SmallRoughFibres

noncomputable section

open Finset Real LiLiuPrereqBuchstab

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace Wu08FirstPrimeFour.SmallGrid

open Normalization

abbrev Quad := ℕ × ℕ × ℕ × ℕ

def quadOf (p : Long × ℕ) : Quad := (p.2,p.1.1,p.1.2.1,p.1.2.2.1)

def quadProduct (q : Quad) : ℕ := q.1*q.2.1*q.2.2.1*q.2.2.2

def relaxedQuads (N : ℕ) (e : Bool) (ρ : ℝ) : Finset Quad :=
  (relaxedAtoms N e ρ).image quadOf

def roughX (N : ℕ) (ρ : ℝ) (q : Quad) : ℝ := ρ*N/(quadProduct q : ℝ)

def roughFibre (N : ℕ) (ρ : ℝ) (q : Quad) : Finset ℕ :=
  (roughNumbers (roughX N ρ q) q.2.1).erase 1

def quadWeight (N : ℕ) (ε : ℝ) (q : Quad) : ℝ :=
  (atomWeight N q.1+ε)*beta N q.1

def roughMass (N : ℕ) (e : Bool) (ρ ε : ℝ) : ℝ :=
  ∑ q ∈ relaxedQuads N e ρ, quadWeight N ε q*(roughFibre N ρ q).card

theorem relaxed_data {N : ℕ} {e : Bool} {ρ : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ)
    {p : Long × ℕ} (hp : p ∈ relaxedAtoms N e ρ) :
    0 < p.2 ∧ p.1.1.Prime ∧ p.1.2.1.Prime ∧ p.1.2.2.1.Prime ∧
    1 < p.1.2.2.2 ∧ Rough (p.1.1 : ℝ) p.1.2.2.2 ∧
    0 < quadProduct (quadOf p) ∧ p.1.2.2.2 ∈ roughFibre N ρ (quadOf p) := by
  obtain ⟨hp,hz,_,_,hprod⟩ := mem_filter.mp hp
  obtain ⟨ht,_⟩ := mem_product.mp hp
  obtain ⟨_,hb,_,hc,_,hd,_,_,_,_,_,_,hn,hr⟩ := mem_filter.mp ht
  have hzpos : 0 < LastPrimeFour.z N/ρ :=
    div_pos (rpow_pos_of_pos (by linarith) _) (by linarith)
  have ha : 0 < p.2 := by exact_mod_cast hzpos.trans_le hz
  have hD : 0 < quadProduct (quadOf p) := by
    unfold quadProduct quadOf
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hb.pos) hc.pos) hd.pos
  refine ⟨ha,hb,hc,hd,hn,hr,hD,?_⟩
  apply mem_erase.mpr
  refine ⟨by omega,mem_roughNumbers.mpr ⟨by omega,?_,hr⟩⟩
  unfold roughX
  apply (le_div_iff₀ (by exact_mod_cast hD : (0 : ℝ) < quadProduct (quadOf p))).mpr
  have he : (p.1.2.2.2 : ℝ)*(quadProduct (quadOf p) : ℝ) =
      (p.2 : ℝ)*(longProduct p.1 : ℝ) := by
    simp only [quadProduct,quadOf,longProduct,Nat.cast_mul]
    ring
  exact he.trans_le hprod.le

theorem fibre_card_le {N : ℕ} {e : Bool} {ρ : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ) (q : Quad) :
    ((relaxedAtoms N e ρ).filter fun p => quadOf p=q).card ≤ (roughFibre N ρ q).card := by
  apply card_le_card_of_injOn (fun p : Long × ℕ => p.1.2.2.2)
  · intro p hp
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    change p.1.2.2.2 ∈ roughFibre N ρ q
    simpa only [he] using (relaxed_data hN hρ hp).2.2.2.2.2.2.2
  · rintro ⟨⟨b,c,d,n⟩,a⟩ hp ⟨⟨b',c',d',n'⟩,a'⟩ hp' hn
    have he := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
    change (a,b,c,d)=(a',b',c',d') at he
    have ha := congrArg Prod.fst he
    have hb := congrArg (fun q : Quad => q.2.1) he
    have hc := congrArg (fun q : Quad => q.2.2.1) he
    have hd := congrArg (fun q : Quad => q.2.2.2) he
    dsimp only at ha hb hc hd
    change n=n' at hn
    subst a'; subst b'; subst c'; subst d'; subst n'
    rfl

theorem relaxedMass_le_roughMass {N : ℕ} {e : Bool} {ρ ε : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ) (hε : 0 ≤ ε) :
    relaxedMass N e ρ ε ≤ roughMass N e ρ ε := by
  have he := sum_fiberwise_of_maps_to' (s := relaxedAtoms N e ρ)
    (t := relaxedQuads N e ρ) (g := quadOf)
    (fun p hp => mem_image_of_mem quadOf hp) (quadWeight N ε)
  change (∑ q ∈ relaxedQuads N e ρ, ∑ _p ∈ (relaxedAtoms N e ρ).filter (fun p => quadOf p=q),
    quadWeight N ε q) = relaxedMass N e ρ ε at he
  rw [← he]
  unfold roughMass
  apply sum_le_sum
  intro q _
  rw [sum_const,nsmul_eq_mul,mul_comm]
  apply mul_le_mul_of_nonneg_left
  · exact_mod_cast fibre_card_le hN hρ q
  · exact mul_nonneg (add_nonneg (atomWeight_nonneg N q.1) hε) (beta_nonneg N q.1)

end Wu08FirstPrimeFour.SmallGrid

end

end

section

-- Source: Wu08SmallRoughUniform

noncomputable section

open Finset Real Filter LiLiuPrereqBuchstab

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

open MathlibNt.SieveTheory.LiLiuOnePlusOneNine.GoldbachBig

namespace Wu08FirstPrimeFour.SmallGrid

open Normalization

theorem rough_geometry {N : ℕ} {e : Bool} {ρ : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ) (hρu : ρ ≤ 5/4)
    {q : Quad} (hq : q ∈ relaxedQuads N e ρ) :
    roughX N ρ q ≤ N ∧ (q.2.1 : ℝ) ≤ roughX N ρ q ∧
    (N : ℝ)^truncatedSixthLowerAlpha/2 ≤ (q.2.1 : ℝ) ∧
    q.2.1.Prime ∧ 0 < quadProduct q := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨ha,hb,hc,hd,hn,hr,hD,hnF⟩ := relaxed_data hN hρ hp
  obtain ⟨_,hz,_,hab,_⟩ := mem_filter.mp hp
  have hρ0 : 0 < ρ := by linarith
  have hb0 : (0 : ℝ) ≤ p.1.1 := Nat.cast_nonneg _
  have hD8 : 8 ≤ quadProduct (quadOf p) := by
    change 8 ≤ p.2*p.1.1*p.1.2.1*p.1.2.2.1
    have hh := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (show 1 ≤ p.2 by omega) hb.two_le) hc.two_le) hd.two_le
    exact hh
  have hD0 : (0 : ℝ) < quadProduct (quadOf p) := by exact_mod_cast hD
  have hDρ : ρ ≤ (quadProduct (quadOf p) : ℝ) := by
    have hh : (8 : ℝ) ≤ quadProduct (quadOf p) := by exact_mod_cast hD8
    linarith
  have hnx := (mem_roughNumbers.mp (mem_erase.mp hnF).2).2.1
  have hbn : (p.1.1 : ℝ) ≤ p.1.2.2.2 := by
    have hmin := (rough_iff_minFac (by omega : p.1.2.2.2 ≠ 1)).mp hr
    exact hmin.trans (by exact_mod_cast Nat.minFac_le_of_dvd (by omega : 2 ≤ p.1.2.2.2) (dvd_refl p.1.2.2.2))
  refine ⟨?_,hbn.trans hnx,?_,hb,hD⟩
  · unfold roughX
    apply (div_le_iff₀ hD0).mpr
    nlinarith only [mul_le_mul_of_nonneg_right hDρ (Nat.cast_nonneg N)]
  · have hz' := (div_le_iff₀ hρ0).mp hz
    have hh := mul_lt_mul_of_pos_right hab hρ0
    have hr2 : ρ*ρ ≤ (2 : ℝ) := by nlinarith
    have hh2 := mul_le_mul_of_nonneg_right hr2 hb0
    change (N : ℝ)^truncatedSixthLowerAlpha ≤ (p.2 : ℝ)*ρ at hz'
    dsimp only [quadOf]
    nlinarith only [hz',hh,hh2]

def buchstabGrid (N : ℕ) (e : Bool) (ρ ε τ : ℝ) : ℝ :=
  ∑ q ∈ relaxedQuads N e ρ, quadWeight N ε q*
    (buchstab (log (roughX N ρ q)/log (q.2.1 : ℝ))+τ)/
      ((quadProduct q : ℝ)*(log (q.2.1 : ℝ)/log N))

theorem uniform_rough_fibres {τ : ℝ} (hτ : 0 < τ) :
    ∃ T : ℝ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ (N : ℝ) →
    ∀ e : Bool, ∀ ρ : ℝ, 1 < ρ → ρ ≤ 5/4 →
    ∀ q ∈ relaxedQuads N e ρ,
      ((roughFibre N ρ q).card : ℝ) ≤
        (buchstab (log (roughX N ρ q)/log (q.2.1 : ℝ))+τ)*roughX N ρ q/log (q.2.1 : ℝ) := by
  have hα : 0 < truncatedSixthLowerAlpha/2 := by norm_num [truncatedSixthLowerAlpha]
  obtain ⟨Tu,hTu,hu⟩ := NonunitRoughUniform.uniform_upper hα hτ
  obtain ⟨Tp,hp⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le 2 0 (truncatedSixthLowerAlpha/2) hα)
  refine ⟨max 4 (max (Tu : ℝ) Tp),le_max_left _ _,?_⟩
  intro N hN e ρ hρ hρu q hq
  have hn4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hNu : Tu ≤ N := by exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNp : Tp ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  obtain ⟨hxN,hyx,hy,_,_⟩ := rough_geometry hn4 hρ hρu hq
  have hroot : (2 : ℝ) ≤ (N : ℝ)^(truncatedSixthLowerAlpha/2) := by simpa using hp N hNp
  have hsquare : (N : ℝ)^truncatedSixthLowerAlpha =
      (N : ℝ)^(truncatedSixthLowerAlpha/2)*(N : ℝ)^(truncatedSixthLowerAlpha/2) := by
    rw [← rpow_add (by linarith : (0 : ℝ)<N)]
    congr 1
    ring
  have hy' : (N : ℝ)^(truncatedSixthLowerAlpha/2) ≤ (q.2.1 : ℝ) := by
    rw [hsquare] at hy
    nlinarith
  exact (hu N hNu _ _ hxN hy').2 hyx

theorem roughMass_buchstab {τ : ℝ} (hτ : 0 < τ) :
    ∃ T : ℝ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ (N : ℝ) →
    ∀ e : Bool, ∀ ρ ε : ℝ, 1 < ρ → ρ ≤ 5/4 → 0 ≤ ε →
      roughMass N e ρ ε ≤ (ρ*(N : ℝ)/log N)*buchstabGrid N e ρ ε τ := by
  obtain ⟨T,hT,ht⟩ := uniform_rough_fibres hτ
  refine ⟨T,hT,?_⟩
  intro N hN e ρ ε hρ hρu hε
  have hn4 : (4 : ℝ) ≤ N := hT.trans hN
  have hln : 0 < log (N : ℝ) := log_pos (by linarith)
  unfold roughMass buchstabGrid
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have hw : 0 ≤ quadWeight N ε q :=
    mul_nonneg (add_nonneg (atomWeight_nonneg N q.1) hε) (beta_nonneg N q.1)
  have hh := mul_le_mul_of_nonneg_left (ht N hN e ρ hρ hρu q hq) hw
  have hg := rough_geometry hn4 hρ hρu hq
  have hD : (quadProduct q : ℝ) ≠ 0 := by exact_mod_cast hg.2.2.2.2.ne'
  have hlb : log (q.2.1 : ℝ) ≠ 0 :=
    (log_pos (by exact_mod_cast hg.2.2.2.1.one_lt)).ne'
  exact hh.trans_eq (by unfold roughX; field_simp)

end Wu08FirstPrimeFour.SmallGrid

end

end

section

-- Source: Wu08SmallActualBuchstab

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace Wu08FirstPrimeFour.SmallGrid

open Normalization

theorem actualGrid_buchstab {τ : ℝ} (hτ : 0 < τ) :
    ∃ T : ℝ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ (N : ℝ) →
    ∀ e : Bool, ∀ ξ ρ ε : ℝ, 0 < ξ → 1 < ρ → ρ ≤ 5/4 → 0 ≤ ε →
      weightedGridMass N e ξ ρ+ε*plainGridMass N e ξ ρ ≤
        (ρ*(N : ℝ)/log N)*buchstabGrid N e ρ ε τ := by
  obtain ⟨Tr,hTr,hr⟩ := roughMass_buchstab hτ
  obtain ⟨Tb,hb⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le
      8 0 truncatedSixthLowerAlpha (by norm_num [truncatedSixthLowerAlpha]))
  refine ⟨max Tr Tb,hTr.trans (le_max_left _ _),?_⟩
  intro N hN e ξ ρ ε hξ hρ hρu hε
  have hNr : Tr ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hn4 := hTr.trans hNr
  have hlarge : 4 ≤ (N : ℝ)^truncatedSixthLowerAlpha/2 := by
    have hh : (8 : ℝ) ≤ (N : ℝ)^truncatedSixthLowerAlpha := by
      simpa using hb N ((le_max_right _ _).trans hN)
    linarith
  exact (gridMass_le_relaxed hn4 hξ hρ hρu hlarge hε).trans
    ((relaxedMass_le_roughMass hn4 hρ hε).trans (hr N hNr e ρ ε hρ hρu hε))

theorem roughX_log_identity {N : ℕ} {e : Bool} {ρ : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ)
    {q : Quad} (hq : q ∈ relaxedQuads N e ρ) :
    log (roughX N ρ q)/log (q.2.1 : ℝ) =
      (1+log ρ/log N-log (q.1 : ℝ)/log N-log (q.2.1 : ℝ)/log N-
        log (q.2.2.1 : ℝ)/log N-log (q.2.2.2 : ℝ)/log N)/(log (q.2.1 : ℝ)/log N) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨ha,hb,hc,hd,_,_,hD,_⟩ := relaxed_data hN hρ hp
  have ha0 : (p.2 : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  have hb0 : (p.1.1 : ℝ) ≠ 0 := by exact_mod_cast hb.ne_zero
  have hc0 : (p.1.2.1 : ℝ) ≠ 0 := by exact_mod_cast hc.ne_zero
  have hd0 : (p.1.2.2.1 : ℝ) ≠ 0 := by exact_mod_cast hd.ne_zero
  have hN0 : (N : ℝ) ≠ 0 := by linarith
  have hρ0 : ρ ≠ 0 := by linarith
  have hln : log (N : ℝ) ≠ 0 := (log_pos (by linarith : (1 : ℝ) < N)).ne'
  have hlb : log (p.1.1 : ℝ) ≠ 0 := (log_pos (by exact_mod_cast hb.one_lt)).ne'
  simp only [roughX,quadProduct,quadOf,Nat.cast_mul]
  rw [log_div (mul_ne_zero hρ0 hN0) (mul_ne_zero (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) hd0),
    log_mul hρ0 hN0,log_mul (mul_ne_zero (mul_ne_zero ha0 hb0) hc0) hd0,
    log_mul (mul_ne_zero ha0 hb0) hc0,log_mul ha0 hb0]
  field_simp
  ring

end Wu08FirstPrimeFour.SmallGrid

end

end

section

-- Source: Wu08SmallBoundaryTerminal

noncomputable section

open Finset Real Filter Set MeasureTheory LiLiuPrereqBuchstab

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace Wu08FirstPrimeFour.SmallBoundary

open FourRoughClosedMass SmallGrid

theorem closed_strip_uniform {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      ∀ a b : ℝ, a ∈ low → b ∈ low → a ≤ b →
        (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b), 1/(p : ℝ)) ≤
          15*(b-a)+ε := by
  obtain ⟨T,hT,h⟩ := SeventhEighth.classical_low_weighted_uniform 1 0 ε
    (by norm_num) (by norm_num) hε
  refine ⟨T,hT,?_⟩
  intro N hN a b ha hb hab
  have hq := h N hN (fun _ => 1) a b continuousOn_const
    (by intros; norm_num) (by intros; simp) ha.1 hab hb.2
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (C := (15 : ℝ)) (a := a) (b := b) (f := fun t : ℝ => 1/t) (by
      intro t ht
      rw [uIoc_of_le hab] at ht
      have ht0 : 0 < t := by linarith [ha.1,ht.1]
      rw [Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr ht0)]
      apply (div_le_iff₀ ht0).mpr
      linarith [ha.1,ht.1])
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] at hi
  change |(∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b), 1/(p : ℝ))-
    ∫ t in a..b, (1 : ℝ)/t| < ε at hq
  linarith only [(abs_lt.mp hq).2,(le_abs_self (∫ t in a..b, (1 : ℝ)/t)).trans hi]

theorem first_strip_reciprocal {N : ℕ} {a b ε : ℝ}
    (hm : windowMass N ≤ 5) (hε : 0 ≤ ε) (hab : a ≤ b)
    (hs : (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b), 1/(p : ℝ)) ≤ 15*(b-a)+ε) :
    reciprocalMass (primesIcc ((N : ℝ)^a) ((N : ℝ)^b) ×ˢ
      window N ×ˢ window N ×ˢ window N) ≤ 125*(15*(b-a)+ε) := by
  have he : reciprocalMass (primesIcc ((N : ℝ)^a) ((N : ℝ)^b) ×ˢ
      window N ×ˢ window N ×ˢ window N) =
      (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b), 1/(p : ℝ))*windowMass N^3 := by
    simp only [reciprocalMass,sum_product,fourModulusProduct,Nat.cast_mul,one_div,mul_inv_rev]
    simp only [← sum_mul,← mul_sum,windowMass,one_div]
    ring
  rw [he]
  have hm0 : 0 ≤ windowMass N := sum_nonneg (by intros; positivity)
  have hp : windowMass N^3 ≤ 125 := by
    exact (pow_le_pow_left₀ hm0 hm 3).trans_eq (by norm_num)
  have hpos : 0 ≤ 15*(b-a)+ε := by positivity
  nlinarith only [mul_le_mul hs hp (pow_nonneg hm0 3) hpos]

theorem shifted_density_payment {u y s τ : ℝ}
    (hu : 2 ≤ u) (hy : 1/15 ≤ y) (hs : 0 ≤ s) :
    (buchstab (u+s/y)+τ)/y ≤ buchstab u/y+225*s+15*|τ| := by
  have hy0 : 0 < y := by linarith
  have hsy : 0 ≤ s/y := div_nonneg hs hy0.le
  have hω := primeOrdered_buchstab_lipschitz (by linarith : 1 ≤ u+s/y)
    (by linarith : 1 ≤ u)
  have hd : |u+s/y-u| = s/y := by rw [show u+s/y-u=s/y by ring,abs_of_nonneg (div_nonneg hs hy0.le)]
  rw [hd] at hω
  have hω' : buchstab (u+s/y)-buchstab u ≤ s/y := (le_abs_self _).trans hω
  have hrec : 1/y ≤ 15 := (div_le_iff₀ hy0).mpr (by linarith)
  have hss : s/y/y ≤ 225*s := by
    have hh := mul_le_mul hrec hrec (by positivity : 0 ≤ 1/y) (by norm_num : (0 : ℝ) ≤ 15)
    have ht := mul_le_mul_of_nonneg_left hh hs
    calc
      _ = s*((1/y)*(1/y)) := by ring
      _ ≤ s*(15*15) := ht
      _ = _ := by ring
  have ht : τ/y ≤ 15*|τ| := by
    calc
      _ ≤ |τ|/y := div_le_div_of_nonneg_right (le_abs_self _) hy0.le
      _ = |τ| *(1/y) := by ring
      _ ≤ |τ| *15 := mul_le_mul_of_nonneg_left hrec (abs_nonneg _)
      _ = _ := mul_comm _ _
  have hdiv := div_le_div_of_nonneg_right hω' hy0.le
  calc
    _ = buchstab u/y+(buchstab (u+s/y)-buchstab u)/y+τ/y := by ring
    _ ≤ buchstab u/y+s/y/y+15*|τ| := add_le_add (add_le_add (le_refl _) hdiv) ht
    _ ≤ _ := by linarith only [hss]

theorem log_shift_uniform {s : ℝ} (hs : 0 < s) :
    ∃ T : ℝ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ (N : ℝ) →
      ∀ ρ : ℝ, 1 < ρ → ρ ≤ 5/4 → 0 ≤ log ρ/log N ∧ log ρ/log N ≤ s := by
  refine ⟨max 4 (exp (log (5/4 : ℝ)/s)),le_max_left _ _,?_⟩
  intro N hN ρ hρ hρu
  have hn4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hl : 0 < log (N : ℝ) := log_pos (by linarith)
  have he : exp (log (5/4 : ℝ)/s) ≤ N := (le_max_right _ _).trans hN
  have hh := log_le_log (exp_pos (log (5/4 : ℝ)/s)) he
  rw [log_exp] at hh
  refine ⟨div_nonneg (log_nonneg hρ.le) hl.le,(div_le_iff₀ hl).mpr ?_⟩
  have hu : log ρ ≤ log (5/4 : ℝ) := log_le_log (by linarith) hρu
  have hmul := (div_le_iff₀ hs).mp hh
  nlinarith only [hu,hmul]

theorem relaxed_coordinates {N : ℕ} {e : Bool} {ρ : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ) {q : SmallGrid.Quad}
    (hq : q ∈ relaxedQuads N e ρ) (hweight : Wu08FirstPrimeFour.beta N q.1 ≠ 0) :
    q.1.Prime ∧ q.2.1.Prime ∧ q.2.2.1.Prime ∧ q.2.2.2.Prime ∧
    FourRoughClosedMass.alpha-log ρ/log N ≤ coord N q.1 ∧
    coord N q.1 ≤ 1/10+log ρ/log N ∧
    coord N q.1 ≤ coord N q.2.1+log ρ/log N ∧
    coord N q.2.1 ≤ coord N q.2.2.1 ∧ coord N q.2.2.1 ≤ FourRoughClosedMass.beta ∧
    coord N q.2.2.1 ≤ coord N q.2.2.2 ∧
    (if e then FourRoughClosedMass.beta ≤ coord N q.2.2.2 ∧
      coord N q.2.2.2 ≤ lam-coord N q.2.2.1 else coord N q.2.2.2 ≤ FourRoughClosedMass.beta) := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  obtain ⟨ha,hb,hc,hd,_,_,_,_⟩ := relaxed_data hN hρ hp
  obtain ⟨hmem,hlo,hhi,hab,_⟩ := mem_filter.mp hp
  obtain ⟨ht,_⟩ := mem_product.mp hmem
  obtain ⟨_,_,_,_,_,_,_,hbc,hcd,hcw,hwd,hcap,_,_⟩ := mem_filter.mp ht
  have hpa : p.2.Prime := by
    by_contra hh
    simp only [quadOf] at hweight
    simp [Wu08FirstPrimeFour.beta,primeSWBeta,hh] at hweight
  have hn : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  have hn0 : (0 : ℝ) < N := by linarith
  have hl : 0 < log (N : ℝ) := log_pos (by linarith)
  have hr0 : 0 < ρ := by linarith
  have ha0 : (0 : ℝ) < p.2 := by exact_mod_cast ha
  have hb0 : (0 : ℝ) < p.1.1 := by exact_mod_cast hb.pos
  have hc0 : (0 : ℝ) < p.1.2.1 := by exact_mod_cast hc.pos
  have hd0 : (0 : ℝ) < p.1.2.2.1 := by exact_mod_cast hd.pos
  have hlo' := log_le_log (div_pos (rpow_pos_of_pos hn0 truncatedSixthLowerAlpha) hr0) hlo
  have hhi' := log_le_log ha0 hhi
  have hab' := log_le_log ha0 hab.le
  have hcw' := log_le_log hc0 hcw.le
  change log ((N : ℝ)^truncatedSixthLowerAlpha/ρ) ≤ _ at hlo'
  change log (p.1.2.1 : ℝ) ≤ log ((N : ℝ)^truncatedSixthLowerBeta) at hcw'
  rw [log_div (rpow_pos_of_pos hn0 _).ne' hr0.ne',log_rpow hn0] at hlo'
  rw [log_mul hr0.ne' (rpow_pos_of_pos hn0 _).ne',log_rpow hn0] at hhi'
  rw [log_mul hr0.ne' hb0.ne'] at hab'
  rw [log_rpow hn0] at hcw'
  refine ⟨hpa,hb,hc,hd,?_,?_,?_,coord_mono hn hb.pos hbc.le,?_,coord_mono hn hc.pos hcd.le,?_⟩
  · dsimp only [coord,quadOf,FourRoughClosedMass.alpha]
    apply (le_div_iff₀ hl).mpr
    calc
      _ = truncatedSixthLowerAlpha*log N-log ρ := by field_simp
      _ ≤ _ := hlo'
  · dsimp only [coord,quadOf]
    apply (div_le_iff₀ hl).mpr
    calc
      _ ≤ log ρ+(1/10 : ℝ)*log N := hhi'
      _ = _ := by field_simp; ring
  · dsimp only [coord,quadOf]
    apply (div_le_iff₀ hl).mpr
    calc
      _ ≤ log ρ+log (p.1.1 : ℝ) := hab'
      _ = _ := by field_simp; ring
  · exact (div_le_iff₀ hl).mpr hcw'
  · cases e
    · have hh := log_le_log hd0 hcap.le
      change log (p.1.2.2.1 : ℝ) ≤ log ((N : ℝ)^truncatedSixthLowerBeta) at hh
      rw [log_rpow hn0] at hh
      exact (div_le_iff₀ hl).mpr hh
    · have hloD := log_le_log (rpow_pos_of_pos hn0 truncatedSixthLowerBeta) (hwd rfl)
      change log ((N : ℝ)^truncatedSixthLowerBeta) ≤ _ at hloD
      rw [log_rpow hn0] at hloD
      refine ⟨(le_div_iff₀ hl).mpr hloD,?_⟩
      have hh := log_le_log hd0 hcap.le
      change log (p.1.2.2.1 : ℝ) ≤ log ((N : ℝ)^truncatedSixthLowerLambda/(p.1.2.1 : ℝ)) at hh
      rw [log_div (rpow_pos_of_pos hn0 _).ne' hc0.ne',log_rpow hn0] at hh
      dsimp only [coord,quadOf,lam]
      apply (div_le_iff₀ hl).mpr
      calc
        _ ≤ truncatedSixthLowerLambda*log N-log (p.1.2.1 : ℝ) := hh
        _ = _ := by field_simp

theorem relaxed_low {N : ℕ} {e : Bool} {ρ s : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ)
    (hs : log ρ/log N ≤ s)
    (hlo : 2*s ≤ FourRoughClosedMass.alpha-1/15)
    (hhi : 1/10+s ≤ FourRoughClosedMass.beta)
    (htop : lam-FourRoughClosedMass.alpha+2*s ≤ 1/3)
    {q : SmallGrid.Quad} (hq : q ∈ relaxedQuads N e ρ)
    (hw : Wu08FirstPrimeFour.beta N q.1 ≠ 0) :
    coord N q.1 ∈ low ∧ coord N q.2.1 ∈ low ∧ coord N q.2.2.1 ∈ low ∧
    coord N q.2.2.2 ∈ low ∧
    2 ≤ parameter (coord N q.1) (coord N q.2.1) (coord N q.2.2.1) (coord N q.2.2.2) := by
  obtain ⟨_,_,_,_,ha,ha',hab,hbc,hc,hcd,hd⟩ := relaxed_coordinates hN hρ hq hw
  have hs0 : 0 ≤ log ρ/log N := div_nonneg (log_nonneg hρ.le) (log_nonneg (by linarith))
  have hg := fixed_geometry
  have hx : coord N q.1 ∈ low := ⟨by linarith,by linarith [hg.2.2.2.1]⟩
  have hy : coord N q.2.1 ∈ low := ⟨by linarith,by linarith [hg.2.2.2.1]⟩
  have hz : coord N q.2.2.1 ∈ low := ⟨by linarith [hy.1],by linarith [hg.2.2.2.1]⟩
  have hy0 : 0 < coord N q.2.1 := by linarith [hy.1]
  refine ⟨hx,hy,hz,?_,?_⟩
  · cases e
    · have hd' : coord N q.2.2.2 ≤ FourRoughClosedMass.beta := hd
      exact ⟨by linarith [hz.1],by linarith [hg.2.2.2.1]⟩
    · exact ⟨by linarith [hz.1],by linarith [hd.2]⟩
  · apply (le_div_iff₀ hy0).mpr
    cases e
    · have hd' : coord N q.2.2.2 ≤ FourRoughClosedMass.beta := hd
      linarith [hg.2.2.2.2.1]
    · linarith [hd.2,hg.2.2.2.2.2.1]

theorem beta_le_one (N a : ℕ) : Wu08FirstPrimeFour.beta N a ≤ 1 := by
  unfold Wu08FirstPrimeFour.beta primeSWBeta
  split_ifs <;> norm_num

theorem atomWeight_le_eight (N a : ℕ) : atomWeight N a ≤ 8 := by
  unfold atomWeight
  have hh := min_le_right (log (a : ℝ)/log N) (1/10 : ℝ)
  apply (div_le_iff₀ (by linarith : 0 < 1-min (log (a : ℝ)/log N) (1/10 : ℝ))).mpr
  linarith

def effectiveQuads (N : ℕ) (e : Bool) (ρ : ℝ) : Finset SmallGrid.Quad :=
  (relaxedQuads N e ρ).filter fun q => Wu08FirstPrimeFour.beta N q.1 ≠ 0

def unshiftedTerm (N : ℕ) (q : SmallGrid.Quad) : ℝ :=
  atomWeight N q.1*density (coord N q.1) (coord N q.2.1) (coord N q.2.2.1) (coord N q.2.2.2)/
    (quadProduct q : ℝ)

def unshiftedMass (N : ℕ) (e : Bool) (ρ : ℝ) : ℝ :=
  ∑ q ∈ effectiveQuads N e ρ, unshiftedTerm N q

theorem effective_subset_box {N : ℕ} {e : Bool} {ρ s : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ) (hs : log ρ/log N ≤ s)
    (hlo : 2*s ≤ FourRoughClosedMass.alpha-1/15)
    (hhi : 1/10+s ≤ FourRoughClosedMass.beta)
    (htop : lam-FourRoughClosedMass.alpha+2*s ≤ 1/3) :
    effectiveQuads N e ρ ⊆ FourRoughClosedMass.box N := by
  intro q hq
  obtain ⟨hq,hw⟩ := mem_filter.mp hq
  obtain ⟨ha,hb,hc,hd,_⟩ := relaxed_coordinates hN hρ hq hw
  obtain ⟨hx,hy,hz,ht,_⟩ := relaxed_low hN hρ hs hlo hhi htop hq hw
  have hn : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  exact mem_product.mpr ⟨mem_window_of_coord hn ha hx,
    mem_product.mpr ⟨mem_window_of_coord hn hb hy,
      mem_product.mpr ⟨mem_window_of_coord hn hc hz,mem_window_of_coord hn hd ht⟩⟩⟩

theorem weighted_density_payment {w v ε τ u y s : ℝ}
    (hw : 0 ≤ w) (hw8 : w ≤ 8) (_hv : 0 ≤ v) (hv1 : v ≤ 1)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hτ : 0 ≤ τ)
    (hu : 2 ≤ u) (hy : 1/15 ≤ y) (hs : 0 ≤ s) :
    (w+ε)*v*((buchstab (u+s/y)+τ)/y) ≤
      w*(buchstab u/y)+(2025*s+15*ε+135*τ) := by
  have hy0 : 0 < y := by linarith
  have hω := buchstab_nonneg (by linarith : 1 ≤ u)
  have hω1 := buchstab_le_one (by linarith : 1 ≤ u)
  have hsy : 0 ≤ s/y := div_nonneg hs hy0.le
  have hp : 0 ≤ (buchstab (u+s/y)+τ)/y :=
    div_nonneg (add_nonneg (buchstab_nonneg (by linarith)) hτ) hy0.le
  have hd : buchstab u/y ≤ 15 := by
    apply (div_le_iff₀ hy0).mpr
    linarith
  have hh := shifted_density_payment hu hy hs (τ := τ)
  rw [abs_of_nonneg hτ] at hh
  have hv' : (w+ε)*v ≤ w+ε := by nlinarith only [mul_le_mul_of_nonneg_left hv1 (add_nonneg hw hε)]
  have hcost : 0 ≤ 225*s+15*τ := by positivity
  calc
    _ ≤ (w+ε)*((buchstab (u+s/y)+τ)/y) := mul_le_mul_of_nonneg_right hv' hp
    _ ≤ (w+ε)*(buchstab u/y+225*s+15*τ) := mul_le_mul_of_nonneg_left hh (add_nonneg hw hε)
    _ = w*(buchstab u/y)+ε*(buchstab u/y)+(w+ε)*(225*s+15*τ) := by ring
    _ ≤ w*(buchstab u/y)+ε*15+9*(225*s+15*τ) := by
      exact add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hd hε))
        (mul_le_mul_of_nonneg_right (by linarith : w+ε ≤ 9) hcost)
    _ = _ := by ring

theorem buchstabGrid_shift_paid {N : ℕ} {e : Bool} {ρ s ε τ : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ) (_hρu : ρ ≤ 5/4)
    (hs : log ρ/log N ≤ s)
    (hlo : 2*s ≤ FourRoughClosedMass.alpha-1/15)
    (hhi : 1/10+s ≤ FourRoughClosedMass.beta)
    (htop : lam-FourRoughClosedMass.alpha+2*s ≤ 1/3)
    (hε : 0 ≤ ε) (hε1 : ε ≤ 1) (hτ : 0 ≤ τ) (hm : windowMass N ≤ 5) :
    buchstabGrid N e ρ ε τ ≤ unshiftedMass N e ρ+625*(2025*s+15*ε+135*τ) := by
  have hs0 : 0 ≤ log ρ/log N := div_nonneg (log_nonneg hρ.le) (log_nonneg (by linarith))
  have hs' : 0 ≤ s := hs0.trans hs
  let E := 2025*s+15*ε+135*τ
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hsum : buchstabGrid N e ρ ε τ =
      ∑ q ∈ effectiveQuads N e ρ, quadWeight N ε q*
        (buchstab (log (roughX N ρ q)/log (q.2.1 : ℝ))+τ)/
          ((quadProduct q : ℝ)*(coord N q.2.1)) := by
    unfold buchstabGrid effectiveQuads
    rw [sum_filter]
    apply sum_congr rfl
    intro q _
    by_cases hw : Wu08FirstPrimeFour.beta N q.1 = 0
    · simp [hw,quadWeight]
    · simp only [hw,ne_eq,not_false_eq_true,↓reduceIte,coord]
  rw [hsum]
  have hpoint : ∀ q ∈ effectiveQuads N e ρ,
      quadWeight N ε q*(buchstab (log (roughX N ρ q)/log (q.2.1 : ℝ))+τ)/
          ((quadProduct q : ℝ)*(coord N q.2.1)) ≤ unshiftedTerm N q+E/(quadProduct q : ℝ) := by
    intro q hq
    obtain ⟨hq,hw⟩ := mem_filter.mp hq
    obtain ⟨_,hy,_,_,hu⟩ := relaxed_low hN hρ hs hlo hhi htop hq hw
    have he : log (roughX N ρ q)/log (q.2.1 : ℝ) =
        parameter (coord N q.1) (coord N q.2.1) (coord N q.2.2.1) (coord N q.2.2.2)+
          (log ρ/log N)/coord N q.2.1 := by
      rw [roughX_log_identity hN hρ hq]
      unfold parameter coord
      ring
    have hh := weighted_density_payment (atomWeight_nonneg N q.1) (atomWeight_le_eight N q.1)
      (beta_nonneg N q.1) (beta_le_one N q.1) hε hε1 hτ hu hy.1 hs0
    rw [he]
    have hcomp : 2025*(log ρ/log N)+15*ε+135*τ ≤ E := by dsimp [E]; linarith
    have hp := div_le_div_of_nonneg_right (hh.trans (add_le_add (le_refl _) hcomp))
      (Nat.cast_nonneg (quadProduct q))
    dsimp only [quadWeight,unshiftedTerm,density]
    simp only [div_eq_mul_inv,mul_inv_rev,add_mul] at hp ⊢
    nlinarith only [hp]
  have hrec : reciprocalMass (effectiveQuads N e ρ) ≤ 625 := by
    calc
      _ ≤ reciprocalMass (FourRoughClosedMass.box N) := sum_le_sum_of_subset_of_nonneg
        (effective_subset_box hN hρ hs hlo hhi htop) (by intros; positivity)
      _ = windowMass N^4 := box_reciprocal N
      _ ≤ (5 : ℝ)^4 := pow_le_pow_left₀ (sum_nonneg (by intros; positivity)) hm 4
      _ = _ := by norm_num
  calc
    _ ≤ ∑ q ∈ effectiveQuads N e ρ, (unshiftedTerm N q+E/(quadProduct q : ℝ)) := sum_le_sum hpoint
    _ = unshiftedMass N e ρ+E*reciprocalMass (effectiveQuads N e ρ) := by
      simp only [unshiftedMass,reciprocalMass,sum_add_distrib,mul_sum,mul_one_div]
      rfl
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hrec hE]

end Wu08FirstPrimeFour.SmallBoundary

end

end

section

-- Source: Wu08RecoveryStrips

noncomputable section

open Finset Real Set LiLiuPrereqBuchstab

open scoped Classical

open Wu2008DoubleSieve

namespace Wu08FirstPrimeFour.SmallBoundaryRecovery

open FourRoughClosedMass SmallGrid SmallBoundary

def firstBand (N : ℕ) (a b : ℝ) : Finset SmallGrid.Quad :=
  (FourRoughClosedMass.box N).filter fun q => a ≤ coord N q.1 ∧ coord N q.1 ≤ b

def orderBand (N : ℕ) (s : ℝ) : Finset SmallGrid.Quad :=
  (FourRoughClosedMass.box N).filter fun q =>
    coord N q.2.1 ≤ coord N q.1 ∧ coord N q.1 ≤ coord N q.2.1+s

theorem coord_mem_closed {N p : ℕ} {a b : ℝ} (hN : 1 < N) (hp : p.Prime)
    (ha : a ≤ coord N p) (hb : coord N p ≤ b) :
    p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b) := by
  apply (mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) b)).mpr
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN.le
  refine ⟨hp,?_,?_⟩
  · exact (rpow_le_rpow_of_exponent_le hn ha).trans_eq (rpow_coord hN hp.pos)
  · exact (rpow_coord hN hp.pos).symm.trans_le (rpow_le_rpow_of_exponent_le hn hb)

theorem firstBand_paid {N : ℕ} {a b ε : ℝ} (hN : 1 < N)
    (hm : windowMass N ≤ 5) (hε : 0 ≤ ε) (hab : a ≤ b)
    (hp : (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b), 1/(p : ℝ)) ≤ 15*(b-a)+ε) :
    reciprocalMass (firstBand N a b) ≤ 125*(15*(b-a)+ε) := by
  apply (sum_le_sum_of_subset_of_nonneg (s := firstBand N a b)
    (t := primesIcc ((N : ℝ)^a) ((N : ℝ)^b) ×ˢ window N ×ˢ window N ×ˢ window N)
    ?_ (by intros; positivity)).trans (first_strip_reciprocal hm hε hab hp)
  intro q hq
  obtain ⟨hq,ha,hb⟩ := mem_filter.mp hq
  obtain ⟨hx,ht⟩ := mem_product.mp hq
  have hprime := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) (1/3 : ℝ))).mp hx).1
  exact mem_product.mpr ⟨coord_mem_closed hN hprime ha hb,ht⟩

theorem row_paid {N b : ℕ} {s ε : ℝ} (hN : 1 < N) (hs : 0 ≤ s)
    (hb : b ∈ window N)
    (hstrip : ∀ a c : ℝ, a ∈ low → c ∈ low → a ≤ c →
      (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^c), 1/(p : ℝ)) ≤ 15*(c-a)+ε) :
    (∑ a ∈ (window N).filter (fun a => coord N b ≤ coord N a ∧ coord N a ≤ coord N b+s),
      1/(a : ℝ)) ≤ 15*s+ε := by
  have hb' : coord N b ∈ low := closed_coord hN hb
  let c := min (coord N b+s) (1/3 : ℝ)
  have hbc : coord N b ≤ c := le_min (by linarith) hb'.2
  have hc : c ∈ low := ⟨hb'.1.trans hbc,min_le_right _ _⟩
  have hsub : (window N).filter (fun a => coord N b ≤ coord N a ∧ coord N a ≤ coord N b+s) ⊆
      primesIcc ((N : ℝ)^(coord N b)) ((N : ℝ)^c) := by
    intro a ha
    obtain ⟨ha,hba,hab⟩ := mem_filter.mp ha
    have ha' : coord N a ∈ low := closed_coord hN ha
    have hprime := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) (1/3 : ℝ))).mp ha).1
    exact coord_mem_closed hN hprime hba (le_min hab ha'.2)
  have hmass := (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity)).trans
    (hstrip _ _ hb' hc hbc)
  have hcu : c ≤ coord N b+s := min_le_left _ _
  linarith only [hmass,hcu]

theorem orderBand_paid {N : ℕ} {s ε : ℝ} (hN : 1 < N)
    (hm : windowMass N ≤ 5) (hs : 0 ≤ s) (hε : 0 ≤ ε)
    (hstrip : ∀ a b : ℝ, a ∈ low → b ∈ low → a ≤ b →
      (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b), 1/(p : ℝ)) ≤ 15*(b-a)+ε) :
    reciprocalMass (orderBand N s) ≤ 125*(15*s+ε) := by
  have heq : reciprocalMass (orderBand N s) =
      (∑ b ∈ window N, (1/(b : ℝ))*
        ∑ a ∈ (window N).filter (fun a => coord N b ≤ coord N a ∧ coord N a ≤ coord N b+s),
          1/(a : ℝ))*windowMass N^2 := by
    simp only [reciprocalMass,orderBand,FourRoughClosedMass.box,sum_filter,sum_product,
      fourModulusProduct,Nat.cast_mul]
    simp only [div_eq_mul_inv,mul_inv_rev]
    rw [sum_comm]
    simp only [windowMass,sum_mul,mul_sum,pow_two]
    conv_rhs =>
      arg 2
      ext c
      rw [sum_comm]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro b _
    rw [sum_comm]
    apply sum_congr rfl
    intro c _
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro a _
    split_ifs <;> ring
  rw [heq]
  have hm0 : 0 ≤ windowMass N := sum_nonneg (by intros; positivity)
  have hE : 0 ≤ 15*s+ε := by positivity
  have hrow : (∑ b ∈ window N, (1/(b : ℝ))*
      ∑ a ∈ (window N).filter (fun a => coord N b ≤ coord N a ∧ coord N a ≤ coord N b+s),
        1/(a : ℝ)) ≤ windowMass N*(15*s+ε) := by
    rw [windowMass,sum_mul]
    exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (row_paid hN hs hb hstrip) (by positivity)
  have hp : windowMass N^3 ≤ 125 := (pow_le_pow_left₀ hm0 hm 3).trans_eq (by norm_num)
  calc
    _ ≤ (windowMass N*(15*s+ε))*windowMass N^2 := mul_le_mul_of_nonneg_right hrow (sq_nonneg _)
    _ = windowMass N^3*(15*s+ε) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hp hE

end Wu08FirstPrimeFour.SmallBoundaryRecovery

end

end

section

-- Source: Wu08RecoveryInterior

noncomputable section

open Finset Real Set LiLiuPrereqBuchstab

open scoped Classical

open Wu2008DoubleSieve

namespace Wu08FirstPrimeFour.SmallBoundaryRecovery

open FourRoughClosedMass SmallGrid SmallBoundary

def smallClosed (N : ℕ) (e : Bool) : Finset SmallGrid.Quad :=
  (labelSet N e).filter fun q => (q.1 : ℝ) ≤ (N : ℝ)^(1/10 : ℝ)

theorem smallClosed_nonneg {N : ℕ} (hN : 1 < N) {e : Bool} {q : SmallGrid.Quad}
    (hq : q ∈ smallClosed N e) : 0 ≤ unshiftedTerm N q := by
  have hlabel := (mem_filter.mp hq).1
  have hf := F_actual hN e hlabel
  have hcap : 0 < cap (coord N q.2.1) := fixed_geometry.2.1.trans_le (cap_mem _).1
  have hF : 0 ≤ F (coord N q.1) (coord N q.2.1) (coord N q.2.2.1) (coord N q.2.2.2) := by
    unfold F clippedDensity
    exact div_nonneg (buchstab_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_left _ _))) hcap.le
  unfold unshiftedTerm
  rw [← hf]
  exact div_nonneg (mul_nonneg (atomWeight_nonneg _ _) hF) (Nat.cast_nonneg _)

theorem interior_mem {N : ℕ} {e : Bool} {ρ : ℝ} (hN : (4 : ℝ) ≤ N)
    (hρ : 1 < ρ) {q : SmallGrid.Quad} (hq : q ∈ effectiveQuads N e ρ)
    (ha : FourRoughClosedMass.alpha ≤ coord N q.1)
    (hu : coord N q.1 ≤ 1/10) (hab : coord N q.1 ≤ coord N q.2.1) :
    q ∈ smallClosed N e := by
  have hn : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  obtain ⟨hr,hw⟩ := mem_filter.mp hq
  obtain ⟨pa,pb,pc,pd,_,_,_,hbc,hc,hcd,hd⟩ := relaxed_coordinates hN hρ hr hw
  have hca : coord N q.1 ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta :=
    ⟨ha,hu.trans Large.cutoff_geometry.1.2⟩
  have hcc : coord N q.2.2.1 ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta :=
    ⟨ha.trans (hab.trans hbc),hc⟩
  have hma := coord_mem_closed hn pa ha hca.2
  have hmb := coord_mem_closed hn pb hab (hbc.trans hc)
  have hmc := coord_mem_closed hn pc hbc hc
  rw [rpow_coord hn pa.pos] at hmb
  rw [rpow_coord hn pb.pos] at hmc
  have hmd : q.2.2.2 ∈ primesIcc ((N : ℝ)^(lower e (coord N q.2.2.1)))
      ((N : ℝ)^(upper e (coord N q.2.2.1))) := by
    apply coord_mem_closed hn pd
    · cases e
      · simpa only [lower,Bool.false_eq_true,↓reduceIte,cap_eq hcc] using hcd
      · exact hd.1
    · cases e
      · exact hd
      · simpa only [upper,↓reduceIte,cap_eq hcc] using hd.2
  obtain ⟨hl,hh⟩ := last_windows hn pc.pos hcc e
  rw [hl,hh] at hmd
  apply mem_filter.mpr
  refine ⟨mem_labels.mpr ⟨hma,hmb,hmc,hmd⟩,?_⟩
  exact (rpow_coord hn pa.pos).symm.trans_le
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn.le) hu)

theorem small_first_primes {N : ℕ} (hN : 1 < N) :
    (primesIcc ((N : ℝ)^FourRoughClosedMass.alpha) ((N : ℝ)^FourRoughClosedMass.beta)).filter
      (fun a : ℕ => (a : ℝ) ≤ (N : ℝ)^(1/10 : ℝ)) =
      primesIcc ((N : ℝ)^FourRoughClosedMass.alpha) ((N : ℝ)^(1/10 : ℝ)) := by
  have hp : (N : ℝ)^(1/10 : ℝ) ≤ (N : ℝ)^FourRoughClosedMass.beta :=
    rpow_le_rpow_of_exponent_le (by exact_mod_cast hN.le) Large.cutoff_geometry.1.2
  ext a
  simp only [mem_filter,mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) FourRoughClosedMass.beta),
    mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) (1/10 : ℝ))]
  constructor
  · rintro ⟨⟨ha,hl,_⟩,hu⟩; exact ⟨ha,hl,hu⟩
  · rintro ⟨ha,hl,hu⟩; exact ⟨⟨ha,hl,hu.trans hp⟩,hu⟩

theorem smallClosed_nested {N : ℕ} (hN : 1 < N) (e : Bool) :
    (∑ q ∈ smallClosed N e, unshiftedTerm N q) =
      ∑ a ∈ primesIcc ((N : ℝ)^FourRoughClosedMass.alpha) ((N : ℝ)^(1/10 : ℝ)),
      ∑ b ∈ primesIcc a ((N : ℝ)^FourRoughClosedMass.beta),
      ∑ c ∈ primesIcc b ((N : ℝ)^FourRoughClosedMass.beta),
      ∑ d ∈ primesIcc (if e then (N : ℝ)^FourRoughClosedMass.beta else c)
        (if e then (N : ℝ)^lam/c else (N : ℝ)^FourRoughClosedMass.beta),
        atomWeight N a*density (coord N a) (coord N b) (coord N c) (coord N d)/(a*b*c*d : ℝ) := by
  rw [smallClosed,sum_filter,labelSet]
  have nested (f : SmallGrid.Quad → ℝ) (l u : ℕ → ℝ) :
      (∑ q ∈ FourRoughClosedMass.labels N l u, f q) =
        ∑ a ∈ primesIcc ((N : ℝ)^FourRoughClosedMass.alpha) ((N : ℝ)^FourRoughClosedMass.beta),
        ∑ b ∈ primesIcc a ((N : ℝ)^FourRoughClosedMass.beta),
        ∑ c ∈ primesIcc b ((N : ℝ)^FourRoughClosedMass.beta),
        ∑ d ∈ primesIcc (l c) (u c), f (a,b,c,d) := by
    simp only [FourRoughClosedMass.labels,sum_map,sum_sigma]
    rfl
  rw [nested,← small_first_primes hN,sum_filter]
  apply sum_congr rfl
  intro a _
  by_cases ha : (a : ℝ) ≤ (N : ℝ)^(1/10 : ℝ)
  · simp only [ha,↓reduceIte,unshiftedTerm,quadProduct,Nat.cast_mul]
  · simp only [ha,↓reduceIte,sum_const_zero]

theorem smallClosed_eq_Q {N : ℕ} (hN : 1 < N) (e : Bool) :
    (∑ q ∈ smallClosed N e, unshiftedTerm N q) = SmallQuadrature.Q N e := by
  rw [smallClosed_nested hN e]
  unfold SmallQuadrature.Q primeOrderedClosedSum
  apply sum_congr rfl
  intro a ha
  have hca0 := closed_coord hN ha
  have hca : coord N a ∈ Icc FourRoughClosedMass.alpha FourRoughClosedMass.beta :=
    ⟨hca0.1,hca0.2.trans Large.cutoff_geometry.1.2⟩
  have hpa := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) (1/10 : ℝ))).mp ha).1
  have haold : a ∈ primesIcc ((N : ℝ)^FourRoughClosedMass.alpha) ((N : ℝ)^FourRoughClosedMass.beta) :=
    (mem_filter.mp ((small_first_primes hN).symm ▸ ha)).1
  have hw : atomWeight N a = SmallQuadrature.W (coord N a) := by
    unfold atomWeight SmallQuadrature.W
    change (36/5)/(1-min (coord N a) (1/10)) = (36/5)/(1-coord N a)
    rw [min_eq_left hca0.2]
  rw [hw]
  unfold Q1 primeOrderedClosedSum
  simp only [← coord_eq_log]
  rw [cap_eq hca,rpow_coord hN hpa.pos,mul_sum,sum_div]
  apply sum_congr rfl
  intro b hb
  have hcb := prime_row_coord hN hca hpa.pos hb
  have hpb := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) FourRoughClosedMass.beta)).mp hb).1
  unfold Q2 primeOrderedClosedSum
  simp only [← coord_eq_log]
  rw [cap_eq hcb,rpow_coord hN hpb.pos,sum_div,mul_sum,sum_div]
  apply sum_congr rfl
  intro c hc
  have hcc := prime_row_coord hN hcb hpb.pos hc
  have hpc := ((mem_primesIcc (rpow_nonneg (Nat.cast_nonneg N) FourRoughClosedMass.beta)).mp hc).1
  unfold Q3 primeOrderedClosedSum
  simp only [← coord_eq_log]
  obtain ⟨hl,hu⟩ := last_windows hN hpc.pos hcc e
  rw [hl,hu,sum_div,sum_div,mul_sum,sum_div]
  apply sum_congr rfl
  intro d hd
  have hq : (a,b,c,d) ∈ labelSet N e := mem_labels.mpr ⟨haold,hb,hc,hd⟩
  rw [F_actual hN e hq]
  ring

end Wu08FirstPrimeFour.SmallBoundaryRecovery

end

end

section

-- Source: Wu08RecoveryMass

noncomputable section

open Finset Real Set LiLiuPrereqBuchstab

open scoped Classical

open Wu2008DoubleSieve

namespace Wu08FirstPrimeFour.SmallBoundaryRecovery

open FourRoughClosedMass SmallGrid SmallBoundary

theorem reciprocal_union_le (S T : Finset SmallGrid.Quad) :
    reciprocalMass (S ∪ T) ≤ reciprocalMass S+reciprocalMass T := by
  have he := sum_inter_add_sum_sdiff (S ∪ T) S (fun q => 1/(fourModulusProduct q : ℝ))
  have hi : (S ∪ T) ∩ S = S := by ext q; simp
  rw [hi] at he
  have hs : (S ∪ T) \ S ⊆ T := by
    intro q hq
    exact (mem_union.mp (mem_sdiff.mp hq).1).resolve_left (mem_sdiff.mp hq).2
  have ht := sum_le_sum_of_subset_of_nonneg hs (f := fun q => 1/(fourModulusProduct q : ℝ))
    (by intros; positivity)
  unfold reciprocalMass
  linarith only [he,ht]

theorem effective_term_bound {N : ℕ} {e : Bool} {ρ s : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ) (hs : log ρ/log N ≤ s)
    (hlo : 2*s ≤ FourRoughClosedMass.alpha-1/15)
    (hhi : 1/10+s ≤ FourRoughClosedMass.beta)
    (htop : lam-FourRoughClosedMass.alpha+2*s ≤ 1/3)
    {q : SmallGrid.Quad} (hq : q ∈ effectiveQuads N e ρ) :
    0 ≤ unshiftedTerm N q ∧ unshiftedTerm N q ≤ 120/(fourModulusProduct q : ℝ) := by
  obtain ⟨hr,hw⟩ := mem_filter.mp hq
  obtain ⟨_,hy,_,_,hu⟩ := relaxed_low hN hρ hs hlo hhi htop hr hw
  have hy0 : 0 < coord N q.2.1 := by linarith [hy.1]
  have hω := buchstab_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans hu)
  have hωu := buchstab_le_one ((by norm_num : (1 : ℝ) ≤ 2).trans hu)
  have hd : 0 ≤ density (coord N q.1) (coord N q.2.1) (coord N q.2.2.1) (coord N q.2.2.2) :=
    div_nonneg hω hy0.le
  have hdu : density (coord N q.1) (coord N q.2.1) (coord N q.2.2.1) (coord N q.2.2.2) ≤ 15 := by
    apply (div_le_iff₀ hy0).mpr
    linarith [hy.1]
  refine ⟨div_nonneg (mul_nonneg (atomWeight_nonneg _ _) hd) (Nat.cast_nonneg _),?_⟩
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (mul_le_mul (atomWeight_le_eight N q.1) hdu hd (by norm_num)).trans_eq (by norm_num)

theorem actual_three_band_cover {N : ℕ} {e : Bool} {ρ s : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ) (hs : log ρ/log N ≤ s)
    (hlo : 2*s ≤ FourRoughClosedMass.alpha-1/15)
    (hhi : 1/10+s ≤ FourRoughClosedMass.beta)
    (htop : lam-FourRoughClosedMass.alpha+2*s ≤ 1/3) :
    effectiveQuads N e ρ \ smallClosed N e ⊆
      (firstBand N (FourRoughClosedMass.alpha-s) FourRoughClosedMass.alpha ∪
        firstBand N (1/10) (1/10+s)) ∪ orderBand N s := by
  intro q hq
  obtain ⟨hq,hnot⟩ := mem_sdiff.mp hq
  have hb := effective_subset_box hN hρ hs hlo hhi htop hq
  obtain ⟨hr,hw⟩ := mem_filter.mp hq
  obtain ⟨_,_,_,_,ha,hu,hab,_,_,_,_⟩ := relaxed_coordinates hN hρ hr hw
  by_cases hl : FourRoughClosedMass.alpha ≤ coord N q.1
  · by_cases hh : coord N q.1 ≤ 1/10
    · have hn : ¬ coord N q.1 ≤ coord N q.2.1 := fun h => hnot (interior_mem hN hρ hq hl hh h)
      exact mem_union_right _ (mem_filter.mpr ⟨hb,(le_of_not_ge hn),by linarith⟩)
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hb,le_of_not_ge hh,by linarith⟩))
  · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hb,by linarith,le_of_not_ge hl⟩))

theorem unshiftedMass_Q_paid {N : ℕ} {e : Bool} {ρ s ε : ℝ}
    (hN : (4 : ℝ) ≤ N) (hρ : 1 < ρ) (hs : log ρ/log N ≤ s)
    (hlo : 2*s ≤ FourRoughClosedMass.alpha-1/15)
    (hhi : 1/10+s ≤ FourRoughClosedMass.beta)
    (htop : lam-FourRoughClosedMass.alpha+2*s ≤ 1/3)
    (hm : windowMass N ≤ 5) (hε : 0 ≤ ε)
    (hstrip : ∀ a b : ℝ, a ∈ low → b ∈ low → a ≤ b →
      (∑ p ∈ primesIcc ((N : ℝ)^a) ((N : ℝ)^b), 1/(p : ℝ)) ≤ 15*(b-a)+ε) :
    unshiftedMass N e ρ ≤ SmallQuadrature.Q N e+45000*(15*s+ε) := by
  have hn : 1 < N := by exact_mod_cast (show (1 : ℝ) < N by linarith)
  have hs0 : 0 ≤ s := (div_nonneg (log_nonneg hρ.le) (log_nonneg (by linarith))).trans hs
  have hal : FourRoughClosedMass.alpha-s ∈ low :=
    ⟨by linarith,by linarith [alpha_low.2]⟩
  have hbu : (1/10 : ℝ)+s ∈ low :=
    ⟨by linarith, hhi.trans beta_low.2⟩
  have h1 := firstBand_paid hn hm hε (show FourRoughClosedMass.alpha-s ≤ FourRoughClosedMass.alpha by linarith)
    (hstrip _ _ hal alpha_low (by linarith))
  have h2 := firstBand_paid hn hm hε (show (1/10 : ℝ) ≤ 1/10+s by linarith)
    (hstrip _ _ Large.cutoff_geometry.2 hbu (by linarith))
  have h3 := orderBand_paid hn hm hs0 hε hstrip
  let D := effectiveQuads N e ρ \ smallClosed N e
  have hb : reciprocalMass D ≤ 375*(15*s+ε) := by
    have hsub := sum_le_sum_of_subset_of_nonneg
      (actual_three_band_cover (e := e) hN hρ hs hlo hhi htop) (f := fun q => 1/(fourModulusProduct q : ℝ))
      (by intros; positivity)
    have hu := reciprocal_union_le
      (firstBand N (FourRoughClosedMass.alpha-s) FourRoughClosedMass.alpha ∪ firstBand N (1/10) (1/10+s)) (orderBand N s)
    have hu' := reciprocal_union_le (firstBand N (FourRoughClosedMass.alpha-s) FourRoughClosedMass.alpha)
      (firstBand N (1/10) (1/10+s))
    have hsub' : reciprocalMass D ≤ _ := hsub.trans hu
    linarith only [hsub',hu',h1,h2,h3]
  have hd : (∑ q ∈ D, unshiftedTerm N q) ≤ 120*reciprocalMass D := by
    rw [reciprocalMass,mul_sum]
    apply sum_le_sum
    intro q hq
    simpa only [mul_one_div] using (effective_term_bound hN hρ hs hlo hhi htop (mem_sdiff.mp hq).1).2
  have hi : (∑ q ∈ effectiveQuads N e ρ ∩ smallClosed N e, unshiftedTerm N q) ≤ SmallQuadrature.Q N e := by
    rw [← smallClosed_eq_Q hn e]
    exact sum_le_sum_of_subset_of_nonneg (inter_subset_right) (fun q hq _ => smallClosed_nonneg hn hq)
  have he := sum_inter_add_sum_sdiff (effectiveQuads N e ρ) (smallClosed N e) (unshiftedTerm N)
  change _+ (∑ q ∈ D, unshiftedTerm N q) = unshiftedMass N e ρ at he
  linarith only [hi,hd,hb,he]

theorem unshiftedMass_I_paid {s ε : ℝ} (_hs0 : 0 ≤ s) (hε : 0 < ε)
    (hlo : 2*s ≤ FourRoughClosedMass.alpha-1/15)
    (hhi : 1/10+s ≤ FourRoughClosedMass.beta)
    (htop : lam-FourRoughClosedMass.alpha+2*s ≤ 1/3) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → ∀ e : Bool, ∀ ρ : ℝ,
      1 < ρ → log ρ/log N ≤ s →
      unshiftedMass N e ρ ≤ SmallQuadrature.I e+ε+45000*(15*s+ε) := by
  obtain ⟨T1,hT1,h1⟩ := closed_strip_uniform hε
  obtain ⟨T2,_,h2⟩ := windowMass_uniform
  obtain ⟨T3,_,h3⟩ := SmallQuadrature.weighted_quadrature hε
  refine ⟨max T1 (max T2 T3),hT1.trans (le_max_left _ _),?_⟩
  intro N hN e ρ hρ hs
  have hn4 : (4 : ℝ) ≤ N := by exact_mod_cast (show 4 ≤ N by omega)
  have hb := unshiftedMass_Q_paid (e := e) hn4 hρ hs hlo hhi htop (h2 N (by omega)) hε.le (h1 N (by omega))
  have hq := (abs_lt.mp (h3 N (by omega) e)).2
  linarith only [hb,hq]

end Wu08FirstPrimeFour.SmallBoundaryRecovery

end

end

section

-- Source: Wu08RecoverySmallTerminal

noncomputable section

open Finset Real Set LiLiuPrereqBuchstab

open scoped Classical

open Wu2008DoubleSieve

namespace Wu08FirstPrimeFour.SmallBoundaryRecovery

open FourRoughClosedMass SmallGrid SmallBoundary

theorem buchstabGrid_integral_paid {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ ε τ : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 0 < τ ∧
      ∃ T : ℝ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ (N : ℝ) → ∀ e : Bool, ∀ ρ : ℝ,
        1 < ρ → ρ ≤ 5/4 → buchstabGrid N e ρ ε τ ≤ SmallQuadrature.I e+ζ := by
  have ha : 0 < (FourRoughClosedMass.alpha-1/15)/2 := by
    norm_num [FourRoughClosedMass.alpha,truncatedSixthLowerAlpha]
  have hb : 0 < FourRoughClosedMass.beta-1/10 := by
    norm_num [FourRoughClosedMass.beta,truncatedSixthLowerBeta]
  have hc : 0 < ((1/3 : ℝ)-lam+FourRoughClosedMass.alpha)/2 := by
    norm_num [lam,FourRoughClosedMass.alpha,truncatedSixthLowerAlpha,truncatedSixthLowerLambda]
  obtain ⟨t,ht,htu⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1)
    (lt_min ha (lt_min hb (lt_min hc (show 0 < ζ/3000000 by positivity)))))
  have ht1 : t ≤ 1 := (htu.trans_le (min_le_left _ _)).le
  have hta : t < (FourRoughClosedMass.alpha-1/15)/2 :=
    htu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have htb : t < FourRoughClosedMass.beta-1/10 :=
    htu.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have htc : t < ((1/3 : ℝ)-lam+FourRoughClosedMass.alpha)/2 :=
    htu.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have htz : t < ζ/3000000 :=
    htu.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
  have hlo : 2*t ≤ FourRoughClosedMass.alpha-1/15 := by linarith
  have hhi : 1/10+t ≤ FourRoughClosedMass.beta := by linarith
  have htop : lam-FourRoughClosedMass.alpha+2*t ≤ 1/3 := by linarith
  obtain ⟨T1,hT1,h1⟩ := unshiftedMass_I_paid ht.le ht hlo hhi htop
  obtain ⟨T2,_,h2⟩ := windowMass_uniform
  obtain ⟨T3,_,h3⟩ := log_shift_uniform ht
  refine ⟨t,t,ht,ht1,ht,max (T1 : ℝ) (max (T2 : ℝ) T3),?_,?_⟩
  · exact (show (4 : ℝ) ≤ T1 by exact_mod_cast hT1).trans (le_max_left _ _)
  intro N hN e ρ hρ hρu
  have hN1 : T1 ≤ N := by exact_mod_cast ((le_max_left _ _).trans hN)
  have hN2 : T2 ≤ N := by exact_mod_cast ((le_max_left _ _).trans ((le_max_right _ _).trans hN))
  have hN3 : T3 ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hn4 : (4 : ℝ) ≤ N := by exact_mod_cast (hT1.trans hN1)
  have hs := (h3 N hN3 ρ hρ hρu).2
  have hu := h1 N hN1 e ρ hρ hs
  have hg := buchstabGrid_shift_paid (e := e) hn4 hρ hρu hs hlo hhi htop ht.le ht1 ht.le (h2 N hN2)
  linarith only [hu,hg,htz,ht]

theorem choose_dilation {σ : ℝ} (hσ : 0 < σ) :
    ∃ ρ : ℝ, 1 < ρ ∧ ρ ≤ 5/4 ∧ ∀ e : Bool,
      ρ*(SmallQuadrature.I e+σ/4) ≤ SmallQuadrature.I e+σ := by
  let M := |SmallQuadrature.I false|+|SmallQuadrature.I true|+1
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨t,ht,htu⟩ := exists_between (lt_min (by norm_num : (0 : ℝ) < 1/4)
    (show 0 < σ/(4*M) by positivity))
  have ht1 : t < 1/4 := htu.trans_le (min_le_left _ _)
  have htm : t*M < σ/4 := by
    have hh := (lt_div_iff₀ (by positivity : 0 < 4*M)).mp (htu.trans_le (min_le_right _ _))
    nlinarith only [hh]
  refine ⟨1+t,by linarith,by linarith,?_⟩
  intro e
  have he : SmallQuadrature.I e ≤ M := by
    cases e
    · dsimp [M]; linarith [le_abs_self (SmallQuadrature.I false),abs_nonneg (SmallQuadrature.I true)]
    · dsimp [M]; linarith [le_abs_self (SmallQuadrature.I true),abs_nonneg (SmallQuadrature.I false)]
  have hmul := mul_le_mul_of_nonneg_left he ht.le
  have hsig := mul_le_mul_of_nonneg_right ht1.le (show 0 ≤ σ/4 by positivity)
  nlinarith only [htm,hmul,hsig,hσ]

end Wu08FirstPrimeFour.SmallBoundaryRecovery

end

end

section

-- Source: Wu08RecoveryCappedNormalization

noncomputable section

open Finset Real Filter

open scoped Classical

open Wu2008DoubleSieve

open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry

namespace Wu08FirstPrimeFour.SmallBoundaryRecovery

open Normalization SmallGrid

theorem properMain_normalized_below {ε dmax : ℝ} (hε : 0 < ε) (hmax : 0 < dmax) :
    ∃ δ η : ℝ, 0 < δ ∧ δ < dmax ∧ δ < 1/4 ∧ 0 < η ∧ η < 1/8 ∧
      ∃ T : ℝ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ (N : ℝ) → Even N →
        ∀ e : Bool, ∀ ξ ρ : ℝ, 0 < ξ → 1 < ρ → ρ ≤ 5/4 →
          properMain N e ξ ρ δ η ≤ (wuSingularSeries N/log N)*
            (weightedGridMass N e ξ ρ+ε*plainGridMass N e ξ ρ) := by
  obtain ⟨C,_,hc⟩ := properMain_weighted_upper
  obtain ⟨t,ht,htu,hsmall⟩ := normalizationLoss_small C hε
  let δ := min t (dmax/2)
  have hδ : 0 < δ := lt_min ht (by positivity)
  have hδt : δ ≤ t := min_le_left _ _
  have hδm : δ < dmax := (min_le_right _ _).trans_lt (by linarith)
  have hδu : δ < 1/4 := by linarith
  obtain ⟨Tm,hm⟩ := hc δ t t hδ.le hδu ht htu ht
  obtain ⟨Tb,hb⟩ := eventually_atTop.mp
    (g9Scale_eventually_const_mul_rpow_le 8 0 truncatedSixthLowerAlpha
      (by norm_num [truncatedSixthLowerAlpha]))
  refine ⟨δ,t,hδ,hδm,hδu,ht,htu,max 4 (max Tm Tb),le_max_left _ _,?_⟩
  intro N hN he e ξ ρ hξ hρ hρu
  have hn4 : (4 : ℝ) ≤ N := (le_max_left _ _).trans hN
  have hNm := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNb := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have hbig : 4 ≤ (N : ℝ)^truncatedSixthLowerAlpha/2 := by
    have hh : (8 : ℝ) ≤ (N : ℝ)^truncatedSixthLowerAlpha := by simpa using hb N hNb
    linarith
  obtain ⟨hp,hw⟩ := gridMass_weight_le_eight hn4 hξ hρ hρu hbig
  have hs : 0 ≤ wuSingularSeries N/log N := by
    rw [wuSingularSeries_eq_liu N (by exact_mod_cast (show (0 : ℝ) < N by linarith))]
    exact div_nonneg (MathlibNt.SieveTheory.SingularSeries.liuSingularSeries_pos N).le
      (log_nonneg (by linarith))
  have hsq : 0 ≤ (1+t)^2-1 := by nlinarith
  let E := 32*δ+4*exp (-eulerMascheroniConstant)*C*t+t
  let F := 32*t+4*exp (-eulerMascheroniConstant)*C*t+t
  have hEF : E ≤ F := by dsimp [E,F]; linarith only [hδt]
  have hpay : (1+t)^2*(weightedGridMass N e ξ ρ+E*plainGridMass N e ξ ρ) ≤
      weightedGridMass N e ξ ρ+ε*plainGridMass N e ξ ρ := by
    calc
      _ ≤ (1+t)^2*(weightedGridMass N e ξ ρ+F*plainGridMass N e ξ ρ) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hEF hp)) (sq_nonneg _)
      _ = weightedGridMass N e ξ ρ+((1+t)^2-1)*weightedGridMass N e ξ ρ+
          (1+t)^2*F*plainGridMass N e ξ ρ := by ring
      _ ≤ weightedGridMass N e ξ ρ+((1+t)^2-1)*(8*plainGridMass N e ξ ρ)+
          (1+t)^2*F*plainGridMass N e ξ ρ := by
        exact add_le_add (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hw hsq)) (le_refl _)
      _ = weightedGridMass N e ξ ρ+normalizationLoss C t*plainGridMass N e ξ ρ := by
        unfold normalizationLoss F
        ring
      _ ≤ _ := add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hsmall.le hp)
  calc
    _ ≤ (1+t)^2*(wuSingularSeries N/log N)*
        (weightedGridMass N e ξ ρ+E*plainGridMass N e ξ ρ) := hm N hNm he e ξ ρ hξ hρ hρu
    _ = (wuSingularSeries N/log N)*
        ((1+t)^2*(weightedGridMass N e ξ ρ+E*plainGridMass N e ξ ρ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpay hs

theorem properMain_buchstab_below {ε τ dmax : ℝ} (hε : 0 < ε) (hτ : 0 < τ) (hmax : 0 < dmax) :
    ∃ δ η : ℝ, 0 < δ ∧ δ < dmax ∧ δ < 1/4 ∧ 0 < η ∧ η < 1/8 ∧
      ∃ T : ℝ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ (N : ℝ) → Even N →
        ∀ e : Bool, ∀ ξ ρ : ℝ, 0 < ξ → 1 < ρ → ρ ≤ 5/4 →
          properMain N e ξ ρ δ η ≤
            (wuSingularSeries N*N/log N^2)*(ρ*buchstabGrid N e ρ ε τ) := by
  obtain ⟨δ,η,hδ,hδm,hδu,hη,hηu,Tp,hTp,hp⟩ := properMain_normalized_below hε hmax
  obtain ⟨Tg,_,hg⟩ := actualGrid_buchstab hτ
  refine ⟨δ,η,hδ,hδm,hδu,hη,hηu,max Tp Tg,hTp.trans (le_max_left _ _),?_⟩
  intro N hN he e ξ ρ hξ hρ hρu
  have hNp := (le_max_left _ _).trans hN
  have hn4 := hTp.trans hNp
  have hs : 0 ≤ wuSingularSeries N/log N := by
    rw [wuSingularSeries_eq_liu N (by exact_mod_cast (show (0 : ℝ) < N by linarith))]
    exact div_nonneg (MathlibNt.SieveTheory.SingularSeries.liuSingularSeries_pos N).le
      (log_nonneg (by linarith))
  have hh := hg N ((le_max_right _ _).trans hN) e ξ ρ ε hξ hρ hρu hε.le
  exact (hp N hNp he e ξ ρ hξ hρ hρu).trans
    ((mul_le_mul_of_nonneg_left hh hs).trans_eq (by ring))

theorem properMain_integral_below {σ dmax : ℝ} (hσ : 0 < σ) (hmax : 0 < dmax) :
    ∃ δ η ρ : ℝ, 0 < δ ∧ δ < dmax ∧ δ < 1/4 ∧ 0 < η ∧ η < 1/8 ∧ 1 < ρ ∧ ρ ≤ 5/4 ∧
      ∃ T : ℝ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ (N : ℝ) → Even N →
        ∀ e : Bool, ∀ ξ : ℝ, 0 < ξ →
          properMain N e ξ ρ δ η ≤
            (SmallQuadrature.I e+σ)*(wuSingularSeries N*N/log N^2) := by
  obtain ⟨ε,τ,hε,_,hτ,Tg,hTg,hg⟩ := buchstabGrid_integral_paid (show 0 < σ/4 by positivity)
  obtain ⟨δ,η,hδ,hδm,hδu,hη,hηu,Tp,_,hp⟩ := properMain_buchstab_below hε hτ hmax
  obtain ⟨ρ,hρ,hρu,hr⟩ := choose_dilation hσ
  refine ⟨δ,η,ρ,hδ,hδm,hδu,hη,hηu,hρ,hρu,max Tg Tp,hTg.trans (le_max_left _ _),?_⟩
  intro N hN he e ξ hξ
  have hNg := (le_max_left _ _).trans hN
  have hn4 := hTg.trans hNg
  have hs : 0 ≤ wuSingularSeries N*N/log N^2 := by
    rw [wuSingularSeries_eq_liu N (by exact_mod_cast (show (0 : ℝ) < N by linarith))]
    exact div_nonneg (mul_nonneg (MathlibNt.SieveTheory.SingularSeries.liuSingularSeries_pos N).le (Nat.cast_nonneg _)) (sq_nonneg _)
  have hgrid := mul_le_mul_of_nonneg_left (hg N hNg e ρ hρ hρu) (by linarith : 0 ≤ ρ)
  have hh := hp N ((le_max_right _ _).trans hN) he e ξ ρ hξ hρ hρu
  exact hh.trans ((mul_le_mul_of_nonneg_left (hgrid.trans (hr e)) hs).trans_eq (mul_comm _ _))

end Wu08FirstPrimeFour.SmallBoundaryRecovery

end

end

section

-- Source: Wu08RecoveryOriginalPair

noncomputable section

open Real MeasureTheory

open Wu2008DoubleSieve

namespace Wu08FirstPrimeFour.SmallBoundaryRecovery

def originalIntegral (e : Bool) : ℝ := SmallQuadrature.I e+8*Large.I e

theorem originalIntegral_literal (e : Bool) :
    originalIntegral e =
      (∫ x in FourRoughClosedMass.alpha..(1/10 : ℝ),
        (36/5)/(1-x)*(if e then FourRoughClosedMass.regularOuter11 x else FourRoughClosedMass.regularOuter10 x))+
      8*(∫ x in (1/10 : ℝ)..FourRoughClosedMass.beta,
        if e then FourRoughClosedMass.regularOuter11 x else FourRoughClosedMass.regularOuter10 x) := by
  rw [originalIntegral,SmallQuadrature.integral_literal,Large.integral_literal]

theorem original_pair_integral_parameters {σ ξmax : ℝ} (hσ : 0 < σ) (hmax : 0 < ξmax) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ ≤ min ξmax (1/2) ∧
      ∀ dmax : ℝ, 0 < dmax →
      ∃ δ η ρ ε : ℝ, 0 < δ ∧ δ < dmax ∧ δ < 1/4 ∧
        0 < η ∧ η < 1/8 ∧ 1 < ρ ∧ ρ ≤ 5/4 ∧
        0 < ε ∧ ε < truncatedSixthLowerAlpha ∧ ε < δ ∧
      ∀ A : ℕ, ∃ T : ℝ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ (N : ℝ) → Even N →
        (TruncatedFourPhysical.Q10 N : ℝ)+(TruncatedFourPhysical.Q11 N : ℝ) ≤
          (originalIntegral false+originalIntegral true+σ)*(wuSingularSeries N*N/log N^2)+
          (N : ℝ)/log (N : ℝ)^A := by
  have hσ4 : 0 < σ/4 := by positivity
  obtain ⟨ξ,hξ,hξu,hlarge⟩ := Large.original_pair_large_prefix_paid hσ4 hmax
  refine ⟨ξ,hξ,hξu,?_⟩
  intro dmax hdmax
  obtain ⟨δ,η,ρ,hδ,hδm,hδu,hη,hηu,hρ,hρu,Ts,hTs,hs⟩ := properMain_integral_below hσ4 hdmax
  have ha : 0 < truncatedSixthLowerAlpha := by norm_num [truncatedSixthLowerAlpha]
  obtain ⟨ε,hε,hεu⟩ := exists_between (lt_min ha hδ)
  have hεa := hεu.trans_le (min_le_left _ _)
  have hεδ := hεu.trans_le (min_le_right _ _)
  refine ⟨δ,η,ρ,ε,hδ,hδm,hδu,hη,hηu,hρ,hρu,hε,hεa,hεδ,?_⟩
  intro A
  obtain ⟨Tl,hl⟩ := hlarge A ρ ε δ η (σ/4) hρ hρu hε hεa hεδ
    (by linarith) hη hηu hσ4
  refine ⟨max Ts Tl,hTs.trans (le_max_left _ _),?_⟩
  intro N hN he
  have hNs := (le_max_left _ _).trans hN
  have hp0 := hs N hNs he false ξ hξ
  have hp1 := hs N hNs he true ξ hξ
  have hraw := hl N ((le_max_right _ _).trans hN) he
  unfold originalIntegral
  ring_nf at hp0 hp1 hraw ⊢
  linarith only [hp0,hp1,hraw]

end Wu08FirstPrimeFour.SmallBoundaryRecovery

end

end

section

-- Source: Wu08FourMotherIdentity

noncomputable section

open Real MeasureTheory Wu2008DoubleSieve

namespace Wu08FourMother

open Wu08FirstPrimeFour.SmallBoundaryRecovery Wu08OriginalFourWeights

theorem originalIntegral_false : originalIntegral false = original10 := by
  rw [originalIntegral_literal]
  simp only [Bool.false_eq_true, ite_false]
  unfold original10 original
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

theorem originalIntegral_true : originalIntegral true = original11 := by
  rw [originalIntegral_literal]
  simp only [ite_true]
  unfold original11 original
  congr 1
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  ring

def restoredDebit : ℝ := debit10+debit11

theorem restoredDebit_exact : restoredDebit =
    8*FourRoughClosedMass.I10+8*FourRoughClosedMass.I11-
      originalIntegral false-originalIntegral true := by
  rw [originalIntegral_false,originalIntegral_true]
  have h10 := actual_tenth_debit
  have h11 := actual_eleventh_debit
  unfold Wu08TerminalAlignment.tenthCurrent at h10
  unfold Wu08TerminalAlignment.eleventhCurrent at h11
  unfold restoredDebit
  linarith only [h10,h11]

end Wu08FourMother

end

end

section

-- Source: Wu08FourMotherRelative

noncomputable section

open Real MeasureTheory Wu2008DoubleSieve Filter

open scoped Topology

namespace Wu08FourMother

open MathlibNt.SieveTheory.SingularSeries

open Wu08FirstPrimeFour.SmallBoundaryRecovery

theorem scale_lower {N : ℕ} (hN : 0 < N) :
    liuUniversalProduct*((N : ℝ)/log N^2) ≤ U8CanonicalMother.M N := by
  rw [U8CanonicalMother.scale_eq_liu hN]
  calc
    _ ≤ liuSingularSeries N*((N : ℝ)/log N^2) :=
      mul_le_mul_of_nonneg_right (liuUniversalProduct_le_liuSingularSeries N) (by positivity)
    _ = _ := by ring

theorem raw_error_paid {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N →
      (N : ℝ)/log N^3 ≤ ε*U8CanonicalMother.M N := by
  have hc : 0 < ε*liuUniversalProduct := mul_pos hε liuUniversalProduct_pos
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨T,hT⟩ := eventually_atTop.mp
    (ht.eventually (eventually_ge_atTop (1/(ε*liuUniversalProduct))))
  refine ⟨max T 4,le_max_right _ _,fun N hN => ?_⟩
  have hN4 : 4 ≤ N := (le_max_right T 4).trans hN
  have hlog : 0 < log (N : ℝ) := log_pos (by exact_mod_cast (show 1 < N by omega))
  have hb := hT N ((le_max_left T 4).trans hN)
  have hinv : 1/log N ≤ ε*liuUniversalProduct := by
    apply (div_le_iff₀ hlog).mpr
    have := (div_le_iff₀ hc).mp hb
    nlinarith only [this]
  calc
    _ = (1/log N)*((N : ℝ)/log N^2) := by ring
    _ ≤ (ε*liuUniversalProduct)*((N : ℝ)/log N^2) :=
      mul_le_mul_of_nonneg_right hinv (by positivity)
    _ = ε*(liuUniversalProduct*((N : ℝ)/log N^2)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (scale_lower (by omega)) hε.le

end Wu08FourMother

end

end

section

-- Source: Wu08FourMotherCounts

noncomputable section

namespace Wu08FourMother

open Wu2008DoubleSieve Real Finset PositiveCoreResume PositiveSecondPayment PositiveTwoPayment

open Wu2008DoubleSieve.TruncatedElevenSignedLower

open Wu2008DoubleSieve.TruncatedElevenClassicalCountLower

open Wu2008DoubleSieve.SeventhEighth U8MotherInsertion

open Wu08FirstPrimeFour.SmallBoundaryRecovery

def PairUpper (σ : ℝ) : Prop :=
  ∃ T : ℕ, 4 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
    (TruncatedFourPhysical.Q10 N : ℝ)+(TruncatedFourPhysical.Q11 N : ℝ) ≤
      (originalIntegral false+originalIntegral true+σ)*U8CanonicalMother.M N

theorem remainder_rebuilt {δ ε σ : ℝ} (pair : PairUpper σ)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (SixthSlotCore.remainderCoefficient δ+increment secondGain fifthGain+
        restoredDebit-σ-ε)*wuSingularSeries N*N/log N^(2 : ℕ) ≤
      SixthSlotCore.remainder N := by
  have heps : 0 < ε/7 := by positivity
  obtain ⟨Tp,_,hp⟩ := positive_rebuilt two_counts heps
  obtain ⟨Tu,_,hu⟩ := HighSixLowHJoin.actual_pair_integral_psi_upper hδ hd heps
  obtain ⟨T9,hT9,h9⟩ := original_ninth_upper heps
  obtain ⟨Tw,_,hw⟩ := fixed_weighted_switching_epsilon heps
  obtain ⟨T7,_,h7⟩ := seventh_eighth_physical_classical_upper heps
  obtain ⟨Tl,_,hl⟩ := large_integral_upper heps
  obtain ⟨Tq,_,hq⟩ := pair
  refine ⟨max Tp (max Tu (max T9 (max Tw (max T7 (max Tl Tq))))),by omega,?_⟩
  intro N hN he
  have hpN := hp N (by omega) he
  have huN := hu N (by omega) he
  have h9N := h9 N (by omega) he
  have hwN := hw N (by omega) he
  have h7N := (h7 N (by omega) he).1
  have hlN := hl N (by omega) he
  have hqN := hq N (by omega) he
  change _ ≤ _ * (wuSingularSeries N*N/log N^(2 : ℕ)) at huN
  rw [show SeventhEighth.z N = (N : ℝ)^truncatedSixthLowerAlpha from rfl,
    show SeventhEighth.w N = (N : ℝ)^truncatedSixthLowerBeta from rfl,
    show SeventhEighth.u N = (N : ℝ)^truncatedSixthLowerSigma from rfl,
    show SeventhEighth.v N = (N : ℝ)^(1/3 : ℝ) from rfl] at hwN
  rw [physicalT8_card_split, Nat.cast_add] at hwN
  push_cast at hwN
  unfold TruncatedFourPhysical.Q10 TruncatedFourPhysical.Q11
    TruncatedFourPhysical.T10 TruncatedFourPhysical.T11 fourModulusProduct U8CanonicalMother.M at hqN
  unfold SixthSlotCore.remainder SixthSlotCore.sixth
  rw [fixed_expression_literal]
  unfold SixthSlotCore.remainderCoefficient FullLogMother.psiCoefficient
  rw [J8_split,restoredDebit_exact]
  unfold SixthSlotCore.positiveCoefficient at hpN
  ring_nf at hpN huN h9N hwN h7N hlN hqN ⊢
  linarith only [hpN,huN,h9N,hwN,h7N,hlN,hqN]

theorem ordinary_rebuilt {δ ε σ : ℝ} (pair : PairUpper σ)
    (hδ : 0 < δ) (hd : δ ≤ 1/100) (hε : 0 < ε) :
    ∃ T : ℕ, 512 ≤ T ∧ ∀ N : ℕ, T ≤ N → Even N →
      (SixthSlotCore.remainderCoefficient δ+increment secondGain fifthGain+
        restoredDebit-σ-ε)*wuSingularSeries N*N/log N^(2 : ℕ)+
        SixthSlotCore.sixth N-((small N).card : ℝ) ≤
      4*((MathlibNt.Wu2008DoubleSieve.wuPrimeComplements N).card : ℝ) := by
  obtain ⟨Ta,ha,hA⟩ := remainder_rebuilt pair hδ hd (half_pos hε)
  obtain ⟨Tb,_,hB⟩ := exceptional_power_error_paid (half_pos hε)
  obtain ⟨Tc,_,hC⟩ := fixed_cutoff_eventually_admissible
  refine ⟨max Ta (max Tb Tc),by omega,fun N hN he => ?_⟩
  have h1 := hA N (by omega) he
  have h2 := hB N (by omega)
  have h3 := truncatedSixth_fixed_le_count (by omega) he (hC N (by omega))
  unfold SixthSlotCore.remainder at h1
  ring_nf at h1 h2 ⊢
  linarith only [h1,h2,h3]

end Wu08FourMother

end

end

section

-- Source: Wu08FourMotherTerminal

noncomputable section

open Real Wu2008DoubleSieve U8CanonicalMother

namespace Wu08FourMother

open Wu08OriginalFourWeights Wu08TerminalAlignment

open PositiveTwoPayment PositiveCoreResume PositiveSecondPayment

open Wu08FirstPrimeFour.SmallBoundaryRecovery

def Qoriginal : ℝ :=
  (3*firstMain+secondMain-thirdMain-fourthMain+fifthMain+sixthMain-
    2*seventhMain-eighthMain-ninthMain-original10-original11+
    8*secondGain+fifthGain+FeedbackLimit.Cinf+4*Phase20.rawPsi+4*Phase18.g18)/4

theorem coefficient_exact : Qoriginal = Qtwo+restoredDebit/4 := by
  rw [Qtwo_original_weight_debits]
  unfold Qoriginal restoredDebit
  ring

theorem coefficient_cap {ε : ℝ} (hε : 0 < ε) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1/100 ∧ ∀ δ : ℝ, 0 < δ → δ < a →
      4*Qoriginal-ε ≤ FullLogMother.psiCoefficient δ+FeedbackLimit.Cinf-
        FullSourceLog.GammaLog6+increment secondGain fifthGain+restoredDebit+8*L-8*I := by
  have herror := Phase18.B18_pos
  obtain ⟨a,ha,ha1,hclose⟩ := HighSixDeltaLimit.coefficient_close
    (show 0 < ε/3 by positivity)
  let b : ℝ := min (a/2) (ε/(12*(Phase18.B18+1)))
  have hb : 0 < b := lt_min (half_pos ha) (div_pos hε (by positivity))
  have hba : b < a := (min_le_left _ _).trans_lt (half_lt_self ha)
  refine ⟨b,hb,hba.le.trans ha1,fun δ hδ hδb => ?_⟩
  have hδa : δ < a := hδb.trans hba
  have hδhi : δ ≤ 1/100 := hδa.le.trans ha1
  have hδpay : δ ≤ ε/(12*(Phase18.B18+1)) :=
    hδb.le.trans (min_le_right _ _)
  have hpay : 12*(Phase18.B18+1)*δ ≤ ε := by
    have hh := (le_div_iff₀ (by positivity : 0 < 12*(Phase18.B18+1))).mp hδpay
    nlinarith only [hh]
  have hbudget : 4*Phase18.B18*δ ≤ ε/3 := by nlinarith only [hpay,hδ]
  have hcoef := (abs_lt.mp (hclose δ hδ hδa)).1
  have hh := Phase18.gain18_linear_error hδ hδhi
  rw [FullLogCount.fixed_same_mother_identity,coefficient_exact,Qtwo_eq_Qof]
  unfold Qof FeedbackLimit.Qinf LogP2.Qlog Phase20.unroundedCoefficient
  linarith only [hcoef,hh,hbudget,hε]

end Wu08FourMother

end

end

section

-- Source: Wu04CurveVolume

namespace Wu04CurveVolume

open Wu2008DoubleSieve Set MeasureTheory Real

open SecondFunctionalParameters Wu04RecoverRectangle Wu04CurveGeometry

noncomputable section

open Classical

def P : Set (ℝ × ℝ) := {p | r<p.1 ∧ p.1≤rc ∧ c≤p.2 ∧ p.2≤2-b-4*p.1}

theorem P_measurable : MeasurableSet P := by
  have hlo : MeasurableSet {p : ℝ × ℝ | r < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hhi : MeasurableSet {p : ℝ × ℝ | p.1 ≤ rc} :=
    measurableSet_le measurable_fst measurable_const
  have hc : MeasurableSet {p : ℝ × ℝ | c ≤ p.2} :=
    measurableSet_le measurable_const measurable_snd
  have htop : Measurable (fun p : ℝ × ℝ => 2 - b - 4 * p.1) :=
    measurable_const.sub (measurable_const.mul measurable_fst)
  exact hlo.inter (hhi.inter (hc.inter (measurableSet_le measurable_snd htop)))

theorem split3_preserving : MeasurePreserving
    (fun t : Fin 3 → ℝ => (t 0,(t 1,t 2))) volume volume := by
  have h := ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (volume_preserving_finTwoArrow ℝ)).comp
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  convert h using 1
  rfl

theorem P_section (v : ℝ) : volume (Prod.mk v ⁻¹' P) =
    (Ioc r rc).indicator (fun v => ENNReal.ofReal (2-b-4*v-c)) v := by
  by_cases hv : v∈Ioc r rc
  · have he : Prod.mk v ⁻¹' P = Icc c (2-b-4*v) := by
      ext z
      simp only [mem_preimage,P,mem_ofPred_eq,mem_Icc]
      exact ⟨fun h => h.2.2, fun h => ⟨hv.1,hv.2,h⟩⟩
    rw [he,Real.volume_Icc,indicator_of_mem hv]
  · have he : Prod.mk v ⁻¹' P = ∅ := by
      ext z
      simp only [mem_preimage,P,mem_ofPred_eq,mem_empty_iff_false,iff_false]
      intro hz
      exact hv ⟨hz.1,hz.2.1⟩
    rw [he,measure_empty,indicator_of_notMem hv]

theorem height_integral : (∫ v in Ioc r rc, (2-b-4*v-c)) = (f-c)^2/8 := by
  rw [← intervalIntegral.integral_of_le geometry.2.2.2.1.le]
  have h : IntervalIntegrable (fun v : ℝ => 2-b-4*v-c) volume r rc :=
    (by fun_prop : Continuous (fun v : ℝ => 2-b-4*v-c)).intervalIntegrable _ _
  have hd (v : ℝ) : HasDerivAt (fun x : ℝ => (2-b-c)*x-2*x^2) (2-b-4*v-c) v := by
    convert (((hasDerivAt_id v).const_mul (2-b-c)).sub
      (((hasDerivAt_id v).pow 2).const_mul 2)) using 1 <;> first | rfl | (simp only [id_eq]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v) h]
  unfold r rc
  ring

theorem P_volume : volume P = ENNReal.ofReal ((f-c)^2/8) := by
  change (volume.prod volume) P = _
  rw [Measure.prod_apply P_measurable]
  simp_rw [P_section]
  rw [lintegral_indicator measurableSet_Ioc]
  have hi : IntegrableOn (fun v : ℝ => 2-b-4*v-c) (Ioc r rc) :=
    (by fun_prop : Continuous (fun v : ℝ => 2-b-4*v-c)).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hn : 0≤ᵐ[volume.restrict (Ioc r rc)] (fun v : ℝ => 2-b-4*v-c) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    change 0 ≤ 2-b-4*v-c
    have hh := hv.2
    unfold rc at hh
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn,height_integral]

theorem T_preimage : T = (fun t : Fin 3 → ℝ => (t 0,(t 1,t 2))) ⁻¹' (Icc a b ×ˢ P) := by
  ext t
  simp only [T,P,mem_ofPred_eq,mem_preimage,mem_prod,mem_Icc]
  tauto

theorem T_volume : volume T = ENNReal.ofReal ((b-a)*(f-c)^2/8) := by
  rw [T_preimage,split3_preserving.measure_preimage
    (measurableSet_Icc.prod P_measurable).nullMeasurableSet]
  change (volume.prod volume) (Icc a b ×ˢ P) = _
  rw [Measure.prod_prod,Real.volume_Icc,P_volume,← ENNReal.ofReal_mul (sub_nonneg.mpr geometry.2.1)]
  congr 1
  ring

theorem T_volume_real : volume.real T = (b-a)*(f-c)^2/8 := by
  rw [Measure.real,T_volume,ENNReal.toReal_ofReal]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr geometry.2.1) (sq_nonneg _)) (by norm_num)

end

end Wu04CurveVolume

end

section

-- Source: Wu04CurveMass

namespace Wu04CurveMass

open Wu2008DoubleSieve Set MeasureTheory Real

open SecondFunctionalParameters SecondFunctionalPositive SecondFunctionalFourSevenths

open SecondFunctionalJointTail Wu04CurveGeometry Wu04CurveVolume

noncomputable section

def massLower : ℝ := (Wu04RecoverRectangle.b-Wu04RecoverRectangle.a)*
  (Wu04RecoverRectangle.f-Wu04RecoverRectangle.c)^2/
  (8*Wu04RecoverRectangle.b*rc^2*Wu04RecoverRectangle.f)

def gain : ℝ := (Wu04MainTail.cap-Wu04ThreeTail.cap)*massLower

theorem massLower_exact : massLower = (3083449705 : ℝ)/492493138192 := by
  norm_num [massLower,rc,Wu04RecoverRectangle.a,Wu04RecoverRectangle.b,
    Wu04RecoverRectangle.c,Wu04RecoverRectangle.f,row1]

theorem gain_exact : gain = (24672971652343 : ℝ)/1274308265318825088 := by
  rw [gain,massLower_exact,Wu04ThreeTail.cap_value]
  norm_num [Wu04MainTail.cap]

theorem T_mass_paid : massLower ≤ geometricMass 1 T := by
  have hi : IntegrableOn (fun _ : Fin 3 → ℝ =>
      1/(Wu04RecoverRectangle.b*rc^2*Wu04RecoverRectangle.f)) T :=
    integrableOn_const (by rw [T_volume]; exact ENNReal.ofReal_ne_top)
  have h := setIntegral_mono_on hi (geometricWeight_integrable 1 T_cube)
    T_measurable (fun _ ht => weight_lower ht)
  rw [setIntegral_const,T_volume_real] at h
  change _ ≤ geometricMass 1 T at h
  convert h using 1
  simp only [smul_eq_mul]
  unfold massLower
  ring

theorem union_mass : geometricMass 1 (Wu04RecoverRectangle.R ∪ T) =
    geometricMass 1 Wu04RecoverRectangle.R + geometricMass 1 T := by
  unfold geometricMass
  exact setIntegral_union R_T_disjoint T_measurable
    (geometricWeight_integrable 1 (Wu04RecoverRectangle.R_subset.trans
      (LowerTripleContinuous.D_subset_cube (original_compact 0) 3)))
    (geometricWeight_integrable 1 T_cube)

theorem fourth_kernel {phi : ℝ} (hphi : 2≤phi) :
    LowerTripleContinuous.K (1/row1.S) (1/row1.kappa1) (1/row1.kappa2)
      (1/row1.kappa3) (1/row1.s) 3 phi ≤ Wu04MainTail.cap*lowerMass row1 3-
      Wu04RecoverRectangle.gain-gain := by
  have hsub : Wu04RecoverRectangle.R ∪ T ⊆ LowerTripleContinuous.D (1/row1.S)
      (1/row1.kappa1) (1/row1.kappa2) (1/row1.kappa3) (1/row1.s) 3 :=
    union_subset Wu04RecoverRectangle.R_subset T_subset
  have hk := Wu04RecoverRectangle.subdomain_payment 3
    (Wu04RecoverRectangle.R_measurable.union T_measurable) hsub hphi
    (fun t ht => ht.elim (fun hr => Wu04RecoverRectangle.R_argument hphi hr)
      (fun ht => T_argument hphi ht))
  rw [union_mass] at hk
  have hm := mul_le_mul_of_nonneg_left
    (add_le_add Wu04RecoverRectangle.R_mass_paid T_mass_paid)
    (sub_nonneg.mpr Wu04ThreeTail.cap_lt_main.le)
  unfold Wu04RecoverRectangle.gain gain
  linarith only [hk,hm]

end

end Wu04CurveMass

end
