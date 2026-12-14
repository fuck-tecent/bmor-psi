import Conjectures.Goldbach.WeakChen17693SmallFactorTail.SieveBridge
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveCostShape

open Finset Filter BuchstabSwitching MeasureTheory
open scoped Topology BigOperators

namespace TwinSwitch.Sieve

noncomputable section

private theorem split_sieveV (g : ℕ → ℝ) (P : Finset ℕ) (a : ℝ) :
    sieveV g P = sieveV g (P.filter (fun p : ℕ => (p : ℝ) < a)) *
      sieveV g (P.filter (fun p : ℕ => a ≤ (p : ℝ))) := by
  simp only [sieveV, ← not_lt]
  exact (Finset.prod_filter_mul_prod_filter_not P _ _).symm

/-- Removing the initial primes preserves finite Rosser boundary masses up to the removed Euler factor. -/
theorem boundary_presieve_factor (g : ℕ → ℝ) {D z a : ℝ} {P : Finset ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hz : 1 < z) (hDz : z ≤ D)
    (hP : ∀ p ∈ P, 1 ≤ p) (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (ha : a ≤ u_bjs n D z) :
    T_sum g n D P =
      sieveV g (P.filter (fun p : ℕ => (p : ℝ) < a)) *
        T_sum g n D (P.filter (fun p : ℕ => a ≤ (p : ℝ))) := by
  let P' := P.filter (fun p : ℕ => a ≤ (p : ℝ))
  have hmin (S : Finset ℕ) (hS : S ∈ (P.powersetCard n).filter (riTermPred D))
      (hne : S.Nonempty) : a ≤ (S.min' hne : ℝ) :=
    ha.trans (T_sum_prefix_min_gt hn hz hDz hP hPz hS hne)
  have hs : (P.powersetCard n).filter (riTermPred D) =
      (P'.powersetCard n).filter (riTermPred D) := by
    ext S
    constructor
    · intro hS
      obtain ⟨hs, hr⟩ := Finset.mem_filter.mp hS
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
      have hne := Finset.card_pos.mp (by omega : 0 < S.card)
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨fun p hp => Finset.mem_filter.mpr ⟨hsub hp,
          (hmin S hS hne).trans (Nat.cast_le.mpr (Finset.min'_le S p hp))⟩, hcard⟩, hr⟩
    · intro hS
      obtain ⟨hs, hr⟩ := Finset.mem_filter.mp hS
      obtain ⟨hsub,hcard⟩ := Finset.mem_powersetCard.mp hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨hsub.trans (Finset.filter_subset _ _), hcard⟩, hr⟩
  change T_sum g n D P = _ * T_sum g n D P'
  rw [T_sum, T_sum, Finset.mul_sum]
  apply Finset.sum_congr hs
  intro S hS
  have hcard := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2
  have hne := Finset.card_pos.mp (by omega : 0 < S.card)
  simp only [dite_eq_left hne]
  rw [split_sieveV g _ a]
  have hleft : (P.filter (· < S.min' hne)).filter (fun p : ℕ => (p : ℝ) < a) =
      P.filter (fun p : ℕ => (p : ℝ) < a) := by
    ext p
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,
      fun h => ⟨⟨h.1,Nat.cast_lt.mp (h.2.trans_le (hmin S (hs ▸ hS) hne))⟩,h.2⟩⟩
  have hright : (P.filter (· < S.min' hne)).filter (fun p : ℕ => a ≤ (p : ℝ)) =
      P'.filter (· < S.min' hne) := by
    ext p
    simp only [P', Finset.mem_filter]
    aesop
  rw [hleft,hright]
  ring

theorem boundary_presieve_normalized (g : ℕ → ℝ) {D z a : ℝ} {P : Finset ℕ} {n : ℕ}
    (hn : 1 ≤ n) (hz : 1 < z) (hDz : z ≤ D)
    (hP : ∀ p ∈ P, 1 ≤ p) (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hg : ∀ p ∈ P, g p < 1) (ha : a ≤ u_bjs n D z) :
    T_sum g n D (P.filter (fun p : ℕ => a ≤ (p : ℝ))) /
        sieveV g (P.filter (fun p : ℕ => a ≤ (p : ℝ))) =
      T_sum g n D P / sieveV g P := by
  rw [boundary_presieve_factor g hn hz hDz hP hPz ha, split_sieveV g P a]
  have hp : 0 < sieveV g (P.filter (fun p : ℕ => (p : ℝ) < a)) :=
    sieveV_pos fun p hp => hg p (Finset.mem_filter.mp hp).1
  field_simp [hp.ne']

private theorem boundary_nonneg {g : ℕ → ℝ} {D : ℝ} {P : Finset ℕ} {n : ℕ}
    (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1) :
    0 ≤ T_sum g n D P := by
  rw [T_sum]
  apply Finset.sum_nonneg
  intro S hS
  split_ifs with hn
  · have hs := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).1
    apply mul_nonneg
    · exact Finset.prod_nonneg fun p hp => (hg p (hs hp)).1
    · exact sieveV_nonneg fun p hp => (hg p (Finset.mem_filter.mp hp).1).2
  · exact le_rfl

/-- A finite lower bound for the even boundary terms gives an upper bound for the lower weight. -/
theorem WMinus_le_of_even_boundaries {g : ℕ → ℝ} {D c : ℝ} {P : Finset ℕ} (K : ℕ)
    (hP : ∀ p ∈ P, 1 ≤ p) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1)
    (h : c * sieveV g P ≤ ∑ k ∈ Finset.range K, T_sum g (2 * (k + 1)) D P) :
    WMinus g D P ≤ (1 - c) * sieveV g P := by
  change (∑ S ∈ P.powerset.filter (DMinus D), (-1 : ℝ)^S.card * ∏ p ∈ S, g p) ≤ _
  rw [ri_main_term_lower_eq g D P hP]
  have hshift : (∑ k ∈ Finset.Icc 1 P.card, T_sum g (2 * k) D P) =
      ∑ k ∈ Finset.range P.card, T_sum g (2 * (k + 1)) D P := by
    apply Finset.sum_bij (fun k _ => k - 1)
    · intro a ha
      simp only [Finset.mem_Icc, Finset.mem_range] at ha ⊢
      omega
    · intro a ha b hb he
      simp only [Finset.mem_Icc] at ha hb
      omega
    · intro b hb
      have hlt := Finset.mem_range.mp hb
      exact ⟨b + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro a ha
      rw [Finset.mem_Icc] at ha
      rw [Nat.sub_add_cancel ha.1]
  rw [hshift]
  have hlarge : (∑ k ∈ Finset.range K, T_sum g (2 * (k + 1)) D P) ≤
      ∑ k ∈ Finset.range P.card, T_sum g (2 * (k + 1)) D P := by
    rcases le_or_gt K P.card with hK | hK
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hK)
        fun k _ _ => boundary_nonneg hg
    · rw [← Finset.sum_subset (Finset.range_mono hK.le)]
      intro k _ hk
      have hk' : P.card ≤ k := Nat.le_of_not_lt fun hh => hk (Finset.mem_range.mpr hh)
      exact T_sum_eq_zero_of_card_lt (by omega)
  have h' := h.trans hlarge
  linarith

/-- A single finite even truncation suffices uniformly for the whole interval of residual scales. -/
theorem exists_even_truncation {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ s : ℝ, 2 ≤ s →
      1 - buchstabf cBuchstab s - ε ≤ ∑ k ∈ Finset.range K, fHat (2 * (k + 1)) s := by
  have hsum2 := External.buchstabSeriesPremise_proved.hasSum_even (s := 2) le_rfl
  have ht : Tendsto (fun K : ℕ => ∑' k : ℕ, fHat (2 * (k + K + 1)) 2) atTop (𝓝 0) := by
    convert (tendsto_sum_nat_add (f := fun k : ℕ => fHat (2 * (k + 1)) 2)) using 1
  obtain ⟨K,hK⟩ := (eventually_atTop.mp (ht.eventually (gt_mem_nhds hε)))
  refine ⟨K,fun s hs => ?_⟩
  have hsum := External.buchstabSeriesPremise_proved.hasSum_even hs
  have htail : (∑' k : ℕ, fHat (2 * (k + K + 1)) s) ≤
      ∑' k : ℕ, fHat (2 * (k + K + 1)) 2 := by
    apply (hsum.summable.comp_injective (fun _ _ h => Nat.add_right_cancel h)).tsum_le_tsum _
      (hsum2.summable.comp_injective (fun _ _ h => Nat.add_right_cancel h))
    intro k
    exact fHat_antitone _ (by omega) (by norm_num : (2 : ℝ) ∈ Set.Ici 1)
      (by exact (show 1 ≤ s by linarith) : s ∈ Set.Ici 1) hs
  have heq := hsum.summable.sum_add_tsum_nat_add K
  change (∑ k ∈ Finset.range K, fHat (2 * (k + 1)) s) +
    (∑' k : ℕ, fHat (2 * (k + K + 1)) s) = _ at heq
  rw [hsum.tsum_eq] at heq
  linarith [hK K le_rfl]

private theorem siftPrimes_spec {z : ℝ} {p : ℕ} (hp : p ∈ ChenCore.siftPrimes 2 1 z) :
    2 < p ∧ (p : ℝ) < z := by
  have h := Finset.mem_filter.mp hp
  exact ⟨h.2.2.1, Nat.lt_ceil.mp (Finset.mem_range.mp h.1)⟩

private theorem chenG_interval {p : ℕ} (hp : 2 < p) :
    0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p < 1 := by
  have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by omega)
  rw [ChenCore.chenG, ite_eq_left hp]
  constructor
  · exact div_nonneg zero_le_one (by linarith)
  · exact (div_lt_one (by linarith : 0 < (p : ℝ) - 1)).mpr (by linarith)

private theorem level_sq_le {D z : ℝ} (hz : 1 < z)
    (hs : 2 ≤ Real.log D / Real.log z) (hD : 0 < D) : z^2 ≤ D := by
  apply (Real.log_le_log_iff (by positivity : 0 < z^2) hD).1
  rw [Real.log_pow]
  exact_mod_cast (le_div_iff₀ (Real.log_pos hz)).mp hs

/-- Uniform lower convergence for one full-prime even boundary, on its residual scale interval. -/
def EvenBoundaryLower : Prop :=
  ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ z : ℝ in atTop, ∀ D : ℝ, 0 < D →
    2 ≤ Real.log D / Real.log z → Real.log D / Real.log z ≤ 4 →
    fHat (2 * (k + 1)) (Real.log D / Real.log z) - ε ≤
      T_sum ChenCore.chenG (2 * (k + 1)) D (ChenCore.siftPrimes 2 1 z) /
        sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 z)

private theorem twinProduct_tendsto :
    Tendsto (fun z : ℝ => ∏ p ∈ (Finset.range (Nat.ceil z)).filter
      (fun p => p.Prime ∧ 2 < p), (1 - 1 / ((p : ℝ) - 1)^2))
        atTop (𝓝 ChenCore.twinConst) := by
  let g : ℕ → ℝ := fun p => if 2 < p then 1 - 1 / ((p : ℝ) - 1)^2 else 1
  have hp : HasProd (fun p : Nat.Primes => g (p : ℕ)) ChenCore.twinConst :=
    ChenCore.multipliable_twinConst.hasProd
  have hn := ((Nat.Primes.hasProd_iff_hasProd_ite g).mp hp).tendsto_prod_nat
  have hc : Tendsto (fun z : ℝ => Nat.ceil z) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro n
    exact ⟨(n : ℝ), fun z hz => by exact_mod_cast hz.trans (Nat.le_ceil z)⟩
  apply (hn.comp hc).congr
  intro z
  dsimp only [Function.comp_apply, g]
  rw [Finset.prod_filter]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h1 : p.Prime <;> by_cases h2 : 2 < p <;> simp [h1,h2]

/-- The full odd-prime Euler product for the Chen density, in one real variable. -/
theorem chen_sieveV_log_tendsto :
    Tendsto (fun z : ℝ => Real.log z * sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 z))
      atTop (𝓝 (2 * ChenCore.twinConst * Real.exp (-Real.eulerMascheroniConstant))) := by
  have ht := (twinProduct_tendsto.mul ChenMertens.mertens_third_asymptotic).const_mul 2
  rw [show 2 * (ChenCore.twinConst * Real.exp (-Real.eulerMascheroniConstant)) =
      2 * ChenCore.twinConst * Real.exp (-Real.eulerMascheroniConstant) by ring] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with z hz
  let P := (Finset.range (Nat.ceil z)).filter (fun p => p.Prime ∧ 2 < p)
  let P' := (Finset.range (Nat.ceil z)).filter Nat.Prime
  have hP : ChenCore.siftPrimes 2 1 z = P := by
    ext p
    simp only [ChenCore.siftPrimes, P, Nat.mul_one, Finset.mem_filter]
    constructor
    · rintro ⟨hp, h1,h2,_⟩
      exact ⟨hp,h1,h2⟩
    · rintro ⟨hp,h1,h2⟩
      exact ⟨hp,h1,h2, fun h => (not_le.mpr h2) (Nat.le_of_dvd (by decide) h)⟩
  have hP' : P' = insert 2 P := by
    ext p
    have h2 : (2 : ℕ) ∈ Finset.range (Nat.ceil z) :=
      Finset.mem_range.mpr (Nat.lt_ceil.mpr (by simpa using hz))
    simp only [P', P, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hp,hprime⟩
      rcases eq_or_lt_of_le hprime.two_le with he | hlt
      · exact Or.inl he.symm
      · exact Or.inr ⟨hp,hprime,hlt⟩
    · rintro (rfl | ⟨hp,hprime,_⟩)
      · exact ⟨h2,Nat.prime_two⟩
      · exact ⟨hp,hprime⟩
  have h2P : (2 : ℕ) ∉ P := fun h => (Nat.lt_irrefl 2) (Finset.mem_filter.mp h).2.2
  have heq : sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 z) =
      (∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)^2)) * (∏ p ∈ P, (1 - 1 / (p : ℝ))) := by
    rw [hP, sieveV, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hp2 := (Finset.mem_filter.mp hp).2.2
    have hpR : (2 : ℝ) < (p : ℝ) := by exact_mod_cast hp2
    rw [ChenCore.chenG, ite_eq_left hp2]
    have hn : (p : ℝ) - 1 ≠ 0 := by linarith
    have hp₀ : (p : ℝ) ≠ 0 := by linarith
    field_simp [hn,hp₀]
    ring
  change 2 * ((∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)^2)) *
    (Real.log z * ∏ p ∈ P', (1 - 1 / (p : ℝ)))) = _
  rw [heq, hP', Finset.prod_insert h2P]
  norm_num
  ring

/-- A relative two-sided form of Mertens' product suitable for moving lower cutoffs. -/
theorem chen_sieveV_ratio_bounds {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1) :
    ∃ Y : ℝ, 2 ≤ Y ∧ ∀ w z : ℝ, Y ≤ w → Y ≤ z →
      ((1 - ε) / (1 + ε)) * (Real.log z / Real.log w) ≤
        sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 w) /
          sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 z) ∧
      sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 w) /
          sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 z) ≤
        ((1 + ε) / (1 - ε)) * (Real.log z / Real.log w) := by
  let C := 2 * ChenCore.twinConst * Real.exp (-Real.eulerMascheroniConstant)
  have hC : 0 < C := by positivity [ChenCore.twinConst_pos]
  let V : ℝ → ℝ := fun z => sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 z)
  have hlim := chen_sieveV_log_tendsto
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨Y,hY⟩ := hlim (ε*C) (mul_pos hε hC)
  refine ⟨max 2 Y,le_max_left ..,fun w z hw hz => ?_⟩
  have hwlog : 0 < Real.log w := Real.log_pos (by linarith [(le_max_left 2 Y).trans hw])
  have hzlog : 0 < Real.log z := Real.log_pos (by linarith [(le_max_left 2 Y).trans hz])
  have hclose (r : ℝ) (hr : max 2 Y ≤ r) :
      (1-ε)*C ≤ Real.log r * V r ∧ Real.log r * V r ≤ (1+ε)*C := by
    have h := (abs_lt.mp (by simpa only [Real.dist_eq] using hY r ((le_max_right 2 Y).trans hr)))
    change -(ε*C) < Real.log r * V r - C ∧ _ at h
    constructor <;> linarith
  obtain ⟨hwl,hwu⟩ := hclose w hw
  obtain ⟨hzl,hzu⟩ := hclose z hz
  have hVp : 0 < V z := by
    have hlow := (mul_pos (by linarith : 0 < 1-ε) hC).trans_le hzl
    exact pos_of_mul_pos_right hlow hzlog.le
  change _ ≤ V w / V z ∧ V w / V z ≤ _
  constructor
  · apply (le_div_iff₀ hVp).2
    field_simp [hwlog, show 0 < 1+ε by linarith]
    nlinarith [mul_le_mul_of_nonneg_left hzu (by linarith : 0 ≤ 1-ε),
      mul_le_mul_of_nonneg_left hwl (by linarith : 0 ≤ 1+ε)]
  · apply (div_le_iff₀ hVp).2
    field_simp [hwlog, show 0 < 1-ε by linarith]
    nlinarith [mul_le_mul_of_nonneg_left hwu (by linarith : 0 ≤ 1-ε),
      mul_le_mul_of_nonneg_left hzl (by linarith : 0 ≤ 1+ε)]

/-- Passing from uniform boundary convergence to the residual lower-weight upper bound. -/
theorem residualUpper_of_boundary_lower (hb : EvenBoundaryLower) : ResidualUpper := by
  intro η hη
  obtain ⟨K,hK⟩ := exists_even_truncation (by positivity : 0 < η / 2)
  let e : ℝ := η / (2 * (K + 1))
  have he : 0 < e := by dsimp [e]; positivity
  let u₀ : ℝ := (1 / 20 : ℝ) * (1 / 3 : ℝ)^K
  have hu₀ : 0 < u₀ := by dsimp [u₀]; positivity
  have hbound : ∀ᶠ z : ℝ in atTop, ∀ k ∈ Finset.range K, ∀ D : ℝ, 0 < D →
      2 ≤ Real.log D / Real.log z → Real.log D / Real.log z ≤ 4 →
      fHat (2 * (k + 1)) (Real.log D / Real.log z) - e ≤
        T_sum ChenCore.chenG (2 * (k + 1)) D (ChenCore.siftPrimes 2 1 z) /
          sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 z) :=
    (Filter.eventually_all_finset (I := Finset.range K)).mpr (fun k _ => hb k e he)
  obtain ⟨Z,hZ⟩ := eventually_atTop.mp hbound
  refine ⟨u₀, hu₀, fun u hu => ?_⟩
  have htrend : Tendsto (fun X : ℕ => (X : ℝ)^(1/20 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/20)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htrend.eventually (eventually_ge_atTop Z), eventually_ge_atTop (2 : ℕ)] with X hXZ hX
  intro D z hD hz hzl _hzu hs₂ hs₄
  let s : ℝ := Real.log D / Real.log z
  let P := ChenCore.siftPrimes 2 1 z
  let P' := largePrimes X u z
  have hP (p : ℕ) (hp : p ∈ P) := siftPrimes_spec hp
  have hP' (p : ℕ) (hp : p ∈ P') := hP p (Finset.mem_filter.mp hp).1
  have hV : 0 < sieveV ChenCore.chenG P' := sieveV_pos fun p hp => (chenG_interval (hP' p hp).1).2
  have hsq := level_sq_le hz hs₂ hD
  have hzD : z ≤ D := by nlinarith
  have hzDz : z ≤ D / z := (le_div_iff₀ (by linarith)).mpr (by simpa only [pow_two] using hsq)
  have hRow (k : ℕ) (hk : k ∈ Finset.range K) :
      fHat (2 * (k + 1)) s - e ≤
        T_sum ChenCore.chenG (2 * (k + 1)) D P' / sieveV ChenCore.chenG P' := by
    have hk' : k + 1 ≤ K := Finset.mem_range.mp hk
    have hu_le : (X : ℝ)^u ≤ u_bjs (2 * (k + 1)) D z := by
      have hv : (1 / 3 : ℝ)^K ≤ (1 / 3 : ℝ)^(k+1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) hk'
      have ha : 0 ≤ (1 / 3 : ℝ)^(k+1) := by positivity
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
      have hpar : (2 * (k+1)) % 2 = 0 := by omega
      have hd : 2 * (k + 1) / 2 = k+1 := by omega
      simp only [u_bjs, hpar, ite_true, hd]
      calc
        (X : ℝ)^u ≤ (X : ℝ)^((1 / 20 : ℝ) * (1 / 3 : ℝ)^(k+1)) :=
          Real.rpow_le_rpow_of_exponent_le hX1 (hu.2.le.trans (mul_le_mul_of_nonneg_left hv (by norm_num)))
        _ = ((X : ℝ)^(1/20 : ℝ))^((1 / 3 : ℝ)^(k+1)) := Real.rpow_mul (by positivity) _ _
        _ ≤ (D / z)^((1 / 3 : ℝ)^(k+1)) :=
          Real.rpow_le_rpow (by positivity) (hzl.trans hzDz) ha
    have hre := boundary_presieve_normalized ChenCore.chenG (n := 2 * (k+1))
      (by omega) hz hzD (fun p hp => by have := (hP p hp).1; omega) (fun p hp => (hP p hp).2)
      (fun p hp => (chenG_interval (hP p hp).1).2) hu_le
    change T_sum ChenCore.chenG (2 * (k + 1)) D P' / sieveV ChenCore.chenG P' = _ at hre
    rw [hre]
    exact hZ z (hXZ.trans hzl) k hk D hD hs₂ hs₄
  have hsum := Finset.sum_le_sum fun k hk => (le_div_iff₀ hV).mp (hRow k hk)
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hkE : (K : ℝ) * e ≤ η / 2 := by
    dsimp [e]
    have hkpos : (0 : ℝ) < 2 * ((K : ℝ) + 1) := by positivity
    rw [← mul_div_assoc, div_le_iff₀ hkpos]
    nlinarith
  have hm := WMinus_le_of_even_boundaries (g := ChenCore.chenG) (D := D) (P := P') K
    (fun p hp => by have := (hP' p hp).1; omega)
    (fun p hp => ⟨(chenG_interval (hP' p hp).1).1,(chenG_interval (hP' p hp).1).2.le⟩)
    ((mul_le_mul_of_nonneg_right (show 1 - (buchstabf cBuchstab s + η) ≤
      (∑ k ∈ Finset.range K, fHat (2 * (k + 1)) s) - (K : ℝ) * e by
        linarith [hK s hs₂]) hV.le).trans hsum)
  have hform := buchstabf_eq_on_2_4 cBuchstab hs₂ hs₄
  change WMinus ChenCore.chenG D P' ≤
    (cBuchstab * Real.log (s - 1) / s + η) * sieveV ChenCore.chenG P'
  rw [← hform]
  convert hm using 1
  ring

private theorem sum_band_sub {P : Finset ℕ} (g : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b), g p) =
      (∑ p ∈ P.filter (fun p : ℕ => a ≤ (p : ℝ)), g p) -
        (∑ p ∈ P.filter (fun p : ℕ => b ≤ (p : ℝ)), g p) := by
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rcases lt_or_ge (p : ℝ) a with hp | hp
  · have hp' := hp.trans_le hab
    simp [not_le.mpr hp, not_le.mpr hp']
  · rcases lt_or_ge (p : ℝ) b with hb | hb
    · simp [hp, hb, not_le.mpr hb]
    · simp [hp, hb, not_lt.mpr hb]

private def Vodd (z : ℝ) : ℝ := sieveV ChenCore.chenG (ChenCore.siftPrimes 2 1 z)
private def atomMass (p : ℕ) : ℝ := ChenCore.chenG p * Vodd p

private theorem siftPrimes_filter_eq {w z : ℝ} (hwz : w ≤ z) :
    (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ => (p : ℝ) < w) =
      ChenCore.siftPrimes 2 1 w := by
  ext p
  simp only [ChenCore.siftPrimes, Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans_le hwz,h.2⟩,h.1⟩⟩

private theorem atomMass_nonneg (p : ℕ) (hp : 2 < p) : 0 ≤ atomMass p := by
  exact mul_nonneg (chenG_interval hp).1
    (sieveV_nonneg fun q hq => (chenG_interval (siftPrimes_spec hq).1).2.le)

private theorem Vodd_pos (z : ℝ) : 0 < Vodd z :=
  sieveV_pos fun _ hq => (chenG_interval (siftPrimes_spec hq).1).2

private theorem sum_atomMass_band {a b z : ℝ} (hab : a ≤ b) (hbz : b ≤ z) :
    (∑ p ∈ (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ => a ≤ (p : ℝ) ∧ (p : ℝ) < b),
      atomMass p) = Vodd a - Vodd b := by
  let P := ChenCore.siftPrimes 2 1 z
  have ht (u : ℝ) (huz : u ≤ z) :
      (∑ p ∈ P.filter (fun p : ℕ => u ≤ (p : ℝ)), atomMass p) = Vodd u - Vodd z := by
    calc
      _ = ∑ p ∈ P.filter (fun p : ℕ => u ≤ (p : ℝ)), ChenCore.chenG p *
        sieveV ChenCore.chenG (P.filter (· < p)) := by
          apply Finset.sum_congr rfl
          intro p hp
          have hpz := (siftPrimes_spec (Finset.mem_filter.mp hp).1).2
          have hpf : P.filter (· < p) = ChenCore.siftPrimes 2 1 (p : ℝ) := by
            simpa only [Nat.cast_lt] using siftPrimes_filter_eq hpz.le
          rw [atomMass,Vodd,hpf]
      _ = _ := by
        rw [sum_filter_ge_mul_sieveV_eq]
        rw [siftPrimes_filter_eq huz]
        rfl
  rw [sum_band_sub _ hab, ht a (hab.trans hbz), ht b hbz]
  ring

private theorem le_sum_atoms_of_partition (P : Finset ℕ) (K : ℕ)
    (w : ℕ → ℝ) (hanti : Antitone w) (f : ℕ → ℝ) (c : ℕ → ℕ → ℝ)
    (hpos : ∀ p ∈ P, 0 ≤ f p)
    (hcell : ∀ j < K, ∀ p ∈ P, w (j + 1) ≤ (p : ℝ) → (p : ℝ) < w j → c j p ≤ f p) :
    (∑ j ∈ Finset.range K, ∑ p ∈ P.filter
      (fun p : ℕ => w (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < w j), c j p) ≤ ∑ p ∈ P, f p := by
  induction K with
  | zero => simpa using Finset.sum_nonneg hpos
  | succ K _ =>
    classical
    have hg : ∀ j < K + 1, ∀ p ∈ P.filter
        (fun p : ℕ => w (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < w j), c j p ≤ f p := by
      intro j hj p hp
      obtain ⟨hP,hl,hu⟩ := Finset.mem_filter.mp hp
      exact hcell j hj p hP hl hu
    have hd : (Finset.range (K+1) : Set ℕ).PairwiseDisjoint
        (fun j => P.filter (fun p : ℕ => w (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < w j)) := by
      intro a _ b _ hab
      apply Finset.disjoint_left.mpr
      intro p ha hb
      obtain ⟨_,hla,hua⟩ := Finset.mem_filter.mp ha
      obtain ⟨_,hlb,hub⟩ := Finset.mem_filter.mp hb
      rcases lt_or_gt_of_ne hab with h | h
      · have hh := hanti (Nat.succ_le_of_lt h)
        linarith
      · have hh := hanti (Nat.succ_le_of_lt h)
        linarith
    calc
      _ ≤ ∑ j ∈ Finset.range (K+1), ∑ p ∈ P.filter
          (fun p : ℕ => w (j + 1) ≤ (p : ℝ) ∧ (p : ℝ) < w j), f p :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum (hg j (Finset.mem_range.mp hj))
      _ ≤ _ := by
        rw [← Finset.sum_disjiUnion _ _ hd]
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro p hp
          obtain ⟨j,_,hj⟩ := Finset.mem_disjiUnion.mp hp
          exact (Finset.mem_filter.mp hj).1
        · exact fun p hp _ => hpos p hp

private theorem integral_uniform_grid
    {f : ℝ → ℝ} {s d : ℝ} (hs : 2 ≤ s) (hd : 0 ≤ d)
    (hmono : AntitoneOn f (Set.Ici 2)) (K : ℕ) :
    (∫ t in s..(s + (K : ℝ) * d), f t) ≤
      d * (∑ j ∈ Finset.range K, f (s + ((j + 1 : ℕ) : ℝ) * d)) + d * f s -
        d * f (s + (K : ℝ) * d) := by
  have hint (a b : ℝ) (ha : 2 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable f volume a b := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hab]
    exact hmono.mono fun x hx => ha.trans hx.1
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hK : 2 ≤ s + (K : ℝ) * d := by nlinarith
    have hstep : s + (K : ℝ) * d ≤ s + ((K + 1 : ℕ) : ℝ) * d := by
      push_cast
      linarith
    have hwhole : s ≤ s + (K : ℝ) * d := by nlinarith
    have hAdd := intervalIntegral.integral_add_adjacent_intervals
      (hint s _ hs hwhole) (hint _ _ hK hstep)
    have hbound : (∫ t in (s + (K : ℝ) * d)..(s + ((K + 1 : ℕ) : ℝ) * d), f t) ≤
        d * f (s + (K : ℝ) * d) := by
      calc
        _ ≤ ∫ _ in (s + (K : ℝ) * d)..(s + ((K + 1 : ℕ) : ℝ) * d),
            f (s + (K : ℝ) * d) := by
          apply intervalIntegral.integral_mono_on hstep (hint _ _ hK hstep)
            intervalIntegrable_const
          intro x hx
          exact hmono hK (hK.trans hx.1) hx.1
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; push_cast; ring
    have h1 : s + ((K + 1 : ℕ) : ℝ) * d = s + (↑K + 1) * d := by push_cast; rfl
    rw [← Nat.succ_eq_add_one, ← hAdd]
    linarith

private theorem lower_quadrature_setup
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) (hanti : AntitoneOn f (Set.Ici 2))
    {M e : ℝ} (hM : 2 ≤ M) (he : 0 < e) :
    ∃ K : ℕ, 0 < K ∧ ∀ s, 2 ≤ s → s ≤ M →
      (∫ t in s..M, f t) ≤
        ((M-s) / K) * (∑ j ∈ Finset.range K, f (s + ((j + 1 : ℕ) : ℝ) * ((M-s)/K))) + e := by
  obtain ⟨K,hK⟩ := exists_nat_gt (M * f 2 / e)
  have hM0 : 0 ≤ M := by linarith
  have hf2 := hf 2
  have hKpos : 0 < K := by exact_mod_cast (lt_of_le_of_lt (by positivity : 0 ≤ M * f 2 / e) hK)
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  refine ⟨K,hKpos,fun s hs hsM => ?_⟩
  let d := (M - s) / (K : ℝ)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hsM) hKR.le
  have hKM : s + (K : ℝ)*d = M := by dsimp [d]; field_simp; ring
  have hi := integral_uniform_grid hs hd hanti K
  rw [hKM] at hi
  have hmax : f s ≤ f 2 := hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hs) hs
  have hE : d * f s ≤ e := by
    have h0 : (M - s) ≤ M := by linarith
    have h1 := (div_lt_iff₀ he).mp hK
    have hh := mul_le_mul (div_le_div_of_nonneg_right h0 hKR.le) hmax (hf s) (by positivity : 0 ≤ M / (K : ℝ))
    have hh' : (M / (K : ℝ)) * f 2 ≤ e := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hKR]
      linarith
    exact hh.trans hh'
  have hneg := mul_nonneg hd (hf M)
  linarith

private def logBand (z D a b : ℝ) : Finset ℕ :=
  (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ =>
    D ^ (1 / b) ≤ (p : ℝ) ∧ (p : ℝ) < D ^ (1 / a))

private theorem rpow_log_quotient {D t : ℝ} (hD : 0 < D) (_ht : 0 < t) :
    Real.log (D ^ (1 / t)) = Real.log D / t := by
  rw [Real.log_rpow hD]
  ring

private theorem ratio_at_coordinate {D z t M δ Y : ℝ}
    (hD : 0 < D) (hz : 1 < z) (hs : 1 ≤ Real.log D / Real.log z)
    (ht : 0 < t) (htM : t ≤ M) (hδ : 0 < δ) (hδ₀ : δ < 1 / 2)
    (hY : ∀ w z : ℝ, Y ≤ w → Y ≤ z →
      ((1 - δ) / (1 + δ)) * (Real.log z / Real.log w) ≤ Vodd w / Vodd z ∧
      Vodd w / Vodd z ≤ ((1 + δ) / (1 - δ)) * (Real.log z / Real.log w))
    (hw : Y ≤ D ^ (1/t)) (hzy : Y ≤ z) :
    |Vodd (D ^ (1/t)) / Vodd z - t / (Real.log D / Real.log z)| ≤ 4 * δ * M := by
  have hR : Real.log D / Real.log z ≠ 0 := by linarith
  have hlogD : 0 < Real.log D := lt_of_lt_of_le (Real.log_pos hz) ((one_le_div (Real.log_pos hz)).mp hs)
  have hq : Real.log z / Real.log (D ^ (1 / t)) = t / (Real.log D / Real.log z) := by
    rw [rpow_log_quotient hD ht, div_div_eq_mul_div, div_div_eq_mul_div, mul_comm]
  have h := hY _ _ hw hzy
  rw [hq] at h
  have hA : 0 ≤ t / (Real.log D / Real.log z) := div_nonneg ht.le (by linarith)
  have hB : t / (Real.log D / Real.log z) ≤ M :=
    (div_le_self ht.le hs).trans htM
  have hδM : 0 ≤ δ * M := mul_nonneg hδ.le (ht.le.trans htM)
  have hr₀ : 1 - 4*δ ≤ (1-δ)/(1+δ) := by
    rw [le_div_iff₀ (by linarith : 0 < 1+δ)]
    nlinarith
  have hr₁ : (1+δ)/(1-δ) ≤ 1+4*δ := by
    rw [div_le_iff₀ (by linarith : 0 < 1-δ)]
    nlinarith [mul_nonneg hδ.le (show 0 ≤ 1/2-δ by linarith)]
  have hL := (mul_le_mul_of_nonneg_right hr₀ hA).trans h.1
  have hU := h.2.trans (mul_le_mul_of_nonneg_right hr₁ hA)
  have hb := mul_le_mul_of_nonneg_left hB (show 0 ≤ 4*δ by positivity)
  exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

private theorem logBand_quadrature_lower
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t) (hanti : AntitoneOn f (Set.Ici 2))
    {M ε : ℝ} (hM : 2 ≤ M) (hε : 0 < ε) :
    ∀ᶠ z : ℝ in atTop, ∀ D a : ℝ, 1 < D →
      let s := Real.log D / Real.log z
      1 ≤ s → 2 ≤ a → s ≤ a → a ≤ M →
      ((1 / s) * ∫ t in a..M, f t) - ε ≤
        (∑ p ∈ logBand z D a M, atomMass p * f (Real.log D / Real.log (p : ℝ))) / Vodd z := by
  obtain ⟨K,hK,hquad⟩ := lower_quadrature_setup f hf hanti hM (show 0 < ε / 2 by positivity)
  let δ : ℝ := min (1/4) (ε / (16 * (K : ℝ) * M * (f 2 + 1)))
  have hMpos : 0 < M := by linarith
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hfp := hf 2
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδsmall : δ < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨Y,hY,hVr⟩ := chen_sieveV_ratio_bounds hδ (hδsmall.trans (by norm_num))
  have htrend : Tendsto (fun z : ℝ => z ^ (1/M)) atTop atTop := tendsto_rpow_atTop (by positivity)
  filter_upwards [htrend.eventually (eventually_ge_atTop Y), eventually_ge_atTop Y] with z hzy hzY
  intro D a hD s hs ha hsa haM
  let d := (M - a) / (K : ℝ)
  let t : ℕ → ℝ := fun j => a + (j : ℝ) * d
  let w : ℕ → ℝ := fun j => D ^ (1 / t j)
  have hz : 1 < z := by linarith
  have hDpos : 0 < D := by linarith
  have hlogD : 0 < Real.log D := Real.log_pos hD
  have hspos : 0 < s := by linarith
  have hlogz : 0 < Real.log z := Real.log_pos hz
  have hslog : s * Real.log z = Real.log D := div_mul_cancel₀ _ hlogz.ne'
  have hzD : z ≤ D := (Real.log_le_log_iff (by linarith) hDpos).mp
    ((one_le_div hlogz).mp hs)
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr haM) hKpos.le
  have htmono : Monotone t := fun i j hij => by
    exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) hd) a
  have ht (j : ℕ) : 2 ≤ t j := by dsimp [t]; nlinarith
  have hzero : t 0 = a := by simp [t]
  have hlast : t K = M := by
    dsimp [t,d]
    field_simp
    ring
  have hwanti : Antitone w := fun i j hij =>
    Real.rpow_le_rpow_of_exponent_le hD.le (one_div_le_one_div_of_le
      (by linarith [ht i]) (htmono hij))
  have hYw (j : ℕ) (hj : j ≤ K) : Y ≤ w j := by
    have h1 : z ^ (1/M) ≤ D ^ (1/M) :=
      Real.rpow_le_rpow (by linarith) hzD (by positivity)
    exact hzy.trans (h1.trans (by rw [← hlast]; exact hwanti hj))
  have hwz (j : ℕ) : w j ≤ z := by
    apply (Real.log_le_log_iff (by positivity) (by linarith)).1
    rw [show Real.log (w j) = Real.log D / t j from rpow_log_quotient hDpos (by linarith [ht j])]
    apply (div_le_iff₀ (show 0 < t j by linarith [ht j])).2
    have hst : s ≤ t j := hsa.trans (by rw [← hzero]; exact htmono (Nat.zero_le _))
    nlinarith [mul_le_mul_of_nonneg_right hst hlogz.le]
  have hpTime (p : ℕ) (hp : 2 < p) (j : ℕ) (hl : w (j+1) ≤ (p : ℝ)) :
      Real.log D / Real.log (p : ℝ) ≤ t (j+1) := by
    have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
    have hwp : 0 < w (j+1) := by dsimp [w]; positivity
    have hl' := Real.log_le_log hwp hl
    rw [show Real.log (w (j+1)) = Real.log D / t (j+1) from
      rpow_log_quotient hDpos (by linarith [ht (j+1)])] at hl'
    exact (div_le_iff₀ (Real.log_pos hpR)).2 (by
      have h' := (div_le_iff₀ (show 0 < t (j+1) by linarith [ht (j+1)])).mp hl'
      rwa [mul_comm] at h')
  have hpsum := le_sum_atoms_of_partition (logBand z D a M) K w hwanti
    (fun p => atomMass p * f (Real.log D / Real.log (p : ℝ)))
    (fun j p => atomMass p * f (t (j+1)))
    (fun p hp => mul_nonneg (atomMass_nonneg p (siftPrimes_spec (Finset.mem_filter.mp hp).1).1) (hf _))
    (by
      intro j _ p hp hl _
      have hp' := siftPrimes_spec (Finset.mem_filter.mp hp).1
      have hpR : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      have hpt : 2 ≤ Real.log D / Real.log (p : ℝ) := by
        have hpH := (Finset.mem_filter.mp hp).2.2
        have hpl := Real.log_lt_log (by linarith : (0 : ℝ) < p) hpH
        rw [rpow_log_quotient hDpos (by linarith)] at hpl
        have hpa := (lt_div_iff₀ (show 0 < a by linarith)).mp hpl
        apply (le_div_iff₀ (Real.log_pos hpR)).mpr
        calc
          2 * Real.log (p : ℝ) ≤ a * Real.log (p : ℝ) :=
            mul_le_mul_of_nonneg_right ha (Real.log_pos hpR).le
          _ ≤ Real.log D := by linarith
      exact mul_le_mul_of_nonneg_left ((hanti (Set.mem_Ici.mpr hpt) (Set.mem_Ici.mpr (ht _)))
        (hpTime p hp'.1 j hl)) (atomMass_nonneg p hp'.1))
  have hmass j (hj : j < K) :
      (∑ p ∈ (logBand z D a M).filter
        (fun p : ℕ => w (j+1) ≤ (p : ℝ) ∧ (p : ℝ) < w j), atomMass p) = Vodd (w (j+1)) - Vodd (w j) := by
    have heq : (logBand z D a M).filter
        (fun p : ℕ => w (j+1) ≤ (p : ℝ) ∧ (p : ℝ) < w j) =
      (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ => w (j+1) ≤ (p : ℝ) ∧ (p : ℝ) < w j) := by
      ext p
      simp only [logBand, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hp,_⟩,hl,hu⟩
        exact ⟨hp,hl,hu⟩
      · rintro ⟨hp,hl,hu⟩
        have hl' := (hwanti (show j+1 ≤ K by omega)).trans hl
        have hu' := hu.trans_le (hwanti (Nat.zero_le j))
        have hl'' : w K = D ^ (1/M) := by dsimp [w]; rw [hlast]
        have hu'' : w 0 = D ^ (1/a) := by dsimp [w]; rw [hzero]
        exact ⟨⟨hp, hl'' ▸ hl', hu'' ▸ hu'⟩, hl, hu⟩
    rw [heq]
    exact sum_atomMass_band (hwanti (Nat.le_succ j)) (hwz j)
  have hpsum' : (∑ j ∈ Finset.range K, (Vodd (w (j+1)) - Vodd (w j)) * f (t (j+1))) ≤
      ∑ p ∈ logBand z D a M, atomMass p * f (Real.log D / Real.log (p : ℝ)) := by
    refine le_trans ?_ hpsum
    apply le_of_eq
    apply Finset.sum_congr rfl
    intro j hj
    rw [← hmass j (Finset.mem_range.mp hj), Finset.sum_mul]
  have hlow j (hj : j < K) :
      (d/s - 8*δ*M) * f (t (j+1)) * Vodd z ≤ (Vodd (w (j+1)) - Vodd (w j)) * f (t (j+1)) := by
    have hclose (i : ℕ) (hi : i ≤ K) :
        |Vodd (w i) / Vodd z - t i / s| ≤ 4 * δ * M :=
      ratio_at_coordinate hDpos hz hs (by linarith [ht i]) (by rw [← hlast]; exact htmono hi)
        hδ hδsmall hVr (hYw i hi) hzY
    have hL := (abs_le.mp (hclose (j+1) (by omega))).1
    have hU := (abs_le.mp (hclose j (by omega))).2
    have htd : t (j+1) / s - t j / s = d/s := by
      rw [← sub_div]
      congr 1
      dsimp [t]
      push_cast
      ring
    have hb : (d/s - 8*δ*M) ≤ (Vodd (w (j+1)) - Vodd (w j)) / Vodd z := by
      rw [sub_div]
      linarith
    have hB := (le_div_iff₀ (Vodd_pos z)).mp hb
    have hh := mul_le_mul_of_nonneg_right hB (hf (t (j+1)))
    linarith only [hh, show (d/s - 8*δ*M) * Vodd z * f (t (j+1)) =
      (d/s - 8*δ*M) * f (t (j+1)) * Vodd z by ring]
  have heC : 8*δ*M * ((K : ℝ) * f 2) ≤ ε/2 := by
    have hDg : 0 < 16 * (K : ℝ) * M * (f 2 + 1) := by positivity
    have hle : δ * (16 * (K : ℝ) * M * (f 2 + 1)) ≤ ε :=
      (le_div_iff₀ hDg).mp (min_le_right _ _)
    have hpos : 0 ≤ δ * (K : ℝ) * M := by positivity
    nlinarith
  have hfSum : (∑ j ∈ Finset.range K, f (t (j+1))) ≤ (K : ℝ) * f 2 := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      (Finset.sum_le_sum (s := Finset.range K) (g := fun _ => f 2)
        fun j _ => hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr (ht _)) (ht (j+1)))
  have heE := (mul_le_mul_of_nonneg_left hfSum (show 0 ≤ 8*δ*M by positivity)).trans heC
  have hq := (div_le_div_of_nonneg_right (hquad a ha haM) hspos.le)
  change (∫ t in a..M, f t) / s ≤ (d * (∑ j ∈ Finset.range K, f (t (j+1))) + ε/2)/s at hq
  have heS : ε/2/s ≤ ε/2 := div_le_self (by positivity) hs
  have hq' : ((1 / s) * ∫ t in a..M, f t) - ε ≤
      (d/s - 8*δ*M) * (∑ j ∈ Finset.range K, f (t (j+1))) := by
    rw [add_div] at hq
    rw [show (1 / s) * (∫ t in a..M, f t) = (∫ t in a..M, f t) / s by ring]
    have hn : (d * (∑ j ∈ Finset.range K, f (t (j+1)))) / s =
        d/s * (∑ j ∈ Finset.range K, f (t (j+1))) := by ring
    rw [hn] at hq
    nlinarith
  apply (le_div_iff₀ (Vodd_pos z)).2
  refine (mul_le_mul_of_nonneg_right hq' (Vodd_pos z).le).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  exact (Finset.sum_le_sum fun j hj => hlow j (Finset.mem_range.mp hj)).trans hpsum'

private theorem boundary_one_formula {D z : ℝ} (hD : 0 < D) (hz : 1 < z)
    (hs : Real.log D / Real.log z ≤ 3) :
    T_sum ChenCore.chenG 1 D (ChenCore.siftPrimes 2 1 z) =
      Vodd (D ^ (1/3 : ℝ)) - Vodd z := by
  have hw : 0 < D ^ (1/3 : ℝ) := Real.rpow_pos_of_pos hD _
  have hz' : 0 < z := by linarith
  have hwz : D ^ (1/3 : ℝ) ≤ z := by
    apply (Real.log_le_log_iff hw hz').1
    rw [rpow_log_quotient hD (by norm_num : (0 : ℝ) < 3)]
    linarith [(div_le_iff₀ (Real.log_pos hz)).mp hs]
  rw [T_sum_one]
  have heq : (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ => D ≤ (p : ℝ)^3) =
      (ChenCore.siftPrimes 2 1 z).filter (fun p : ℕ => D ^ (1/3 : ℝ) ≤ (p : ℝ)) := by
    ext p
    simp only [Finset.mem_filter]
    refine and_congr_right fun hp => ?_
    have hpR : (0 : ℝ) < p := by
      exact_mod_cast (show 0 < p by have := (siftPrimes_spec hp).1; omega)
    rw [← Real.log_le_log_iff hD (by positivity : (0 : ℝ) < (p : ℝ)^3),
      ← Real.log_le_log_iff hw hpR, Real.log_pow,
      rpow_log_quotient hD (by norm_num : (0 : ℝ) < 3)]
    norm_num
    constructor <;> intro h <;> linarith
  rw [heq, sum_filter_ge_mul_sieveV_eq, siftPrimes_filter_eq hwz]
  rfl

private def minBoundaryScale (n : ℕ) : ℝ := if Even n then 2 else 1

private def BoundaryLowerAt (n : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ z : ℝ in atTop, ∀ D : ℝ, 0 < D →
    minBoundaryScale n ≤ Real.log D / Real.log z →
    fHat n (Real.log D / Real.log z) - ε ≤ T_sum ChenCore.chenG n D (ChenCore.siftPrimes 2 1 z) / Vodd z

private theorem boundary_one_lower : BoundaryLowerAt 1 := by
  intro ε hε
  let δ : ℝ := min (1/4) (ε/12)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ' : δ < 1/2 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨Y,hY,hVr⟩ := chen_sieveV_ratio_bounds hδ (hδ'.trans (by norm_num))
  have htrend : Tendsto (fun z : ℝ => z ^ (1/3 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [htrend.eventually (eventually_ge_atTop Y), eventually_ge_atTop Y] with z hzy hzY
  intro D hD hs'
  have hs : 1 ≤ Real.log D / Real.log z := by simpa [minBoundaryScale] using hs'
  have hz : 1 < z := by linarith
  have hzD := (Real.log_le_log_iff (by linarith : 0 < z) hD).mp ((one_le_div (Real.log_pos hz)).mp hs)
  rcases lt_or_ge (3 : ℝ) (Real.log D / Real.log z) with hp | hp
  · rw [fHat_one_of_ge_three hp.le]
    exact (sub_nonpos.mpr hε.le).trans (div_nonneg (boundary_nonneg
      (fun _ h => ⟨(chenG_interval (siftPrimes_spec h).1).1,
        (chenG_interval (siftPrimes_spec h).1).2.le⟩)) (Vodd_pos z).le)
  · rw [fHat_one_of_Icc hs hp, boundary_one_formula hD hz hp]
    have hwy : Y ≤ D^(1/3 : ℝ) := hzy.trans (Real.rpow_le_rpow (by linarith) hzD (by norm_num))
    have hrat := (abs_le.mp (ratio_at_coordinate hD hz hs (by norm_num : (0 : ℝ)<3)
      (le_refl (3 : ℝ)) hδ hδ' hVr hwy hzY)).1
    have he : 12 * δ ≤ ε := by
      have hd := (min_le_right (1/4 : ℝ) (ε/12))
      change δ ≤ ε/12 at hd
      linarith
    rw [sub_div, div_self (show Real.log D / Real.log z ≠ 0 by linarith), sub_div,
      div_self (Vodd_pos z).ne']
    linarith

private theorem shifted_fHat_rep (m : ℕ) (hm : 1 ≤ m) {s M : ℝ}
    (hs : minBoundaryScale (m+1) ≤ s) (hM : (m : ℝ) + 3 ≤ M) :
    fHat (m+1) s =
      (1/s) * ∫ t in (if Even (m+1) then s else max 3 s)..M, fHat m (t-1) := by
  by_cases he : Even (m+1)
  · simp only [minBoundaryScale, ite_eq_left he] at hs ⊢
    exact (fHat_tail_integral m hm hM).1 he hs
  · rw [ite_eq_right he]
    have hs₀ : 1 ≤ s := by simpa only [minBoundaryScale, ite_eq_right he] using hs
    have ho := Nat.not_even_iff_odd.mp he
    rcases le_or_gt 3 s with hh | hh
    · rw [max_eq_right hh]
      exact (fHat_tail_integral m hm hM).2 ho hh
    · rw [max_eq_left hh.le]
      have hh0 : 0 < s := by linarith
      have h3 := (fHat_tail_integral m hm (s := 3) hM).2 ho le_rfl
      obtain ⟨j,rfl⟩ : ∃ j, m = j+1 := ⟨m-1,by omega⟩
      have he' : (j+2) % 2 ≠ 0 := by
        have ho' := Nat.odd_iff.mp ho
        omega
      have hn : ¬ s < 1 := not_lt.mpr hs₀
      have ht : ¬ (3 : ℝ) < 1 := by norm_num
      have h3' : fHat (j+1+1) 3 = (1/3) *
        ∫ t in (3 : ℝ)..(↑j+4), fHat (j+1) (t-1) := by
        simp only [fHat, ht, he', ite_false, max_self]
      have h4 : (∫ t in (3 : ℝ)..(↑j+4), fHat (j+1) (t-1)) =
          ∫ t in (3 : ℝ)..M, fHat (j+1) (t-1) := by linarith [h3'.symm.trans h3]
      simp only [fHat, hn, he', ite_false, max_eq_left hh.le]
      rw [h4]

private theorem boundary_succ_lower (m : ℕ) (hm : 1 ≤ m) (ih : BoundaryLowerAt m) :
    BoundaryLowerAt (m+1) := by
  intro ε hε
  let M : ℝ := (m : ℝ) + 3
  have hM : 3 ≤ M := by dsimp [M]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hMpos : 0 < M := by linarith
  let e : ℝ := ε / (2*M)
  have he : 0 < e := by dsimp [e]; positivity
  let f : ℝ → ℝ := fun t => max 0 (fHat m (t-1) - e)
  have hf (t : ℝ) : 0 ≤ f t := le_max_left _ _
  have hfmono : AntitoneOn f (Set.Ici 2) := by
    intro a ha b hb hab
    apply max_le_max le_rfl
    apply sub_le_sub_right
    exact fHat_antitone m hm (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ha]))
      (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp hb])) (by linarith)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (ih e he)
  have htrend : Tendsto (fun z : ℝ => z^(1/M)) atTop atTop := tendsto_rpow_atTop (by positivity)
  filter_upwards [logBand_quadrature_lower f hf hfmono (show 2 ≤ M by linarith)
    (show 0 < ε/2 by positivity), htrend.eventually (eventually_ge_atTop Y),
    eventually_gt_atTop (1 : ℝ)] with z hzQ hzY hz
  intro D hD hsmin
  let s := Real.log D / Real.log z
  have hs : 1 ≤ s := by
    by_cases h : Even (m+1)
    · simp only [minBoundaryScale, ite_eq_left h] at hsmin
      linarith
    · simpa only [minBoundaryScale, ite_eq_right h] using hsmin
  let P := ChenCore.siftPrimes 2 1 z
  have hDgt : 1 < D := hz.trans_le
    ((Real.log_le_log_iff (by linarith : 0 < z) hD).mp ((one_le_div (Real.log_pos hz)).mp hs))
  have hzD : z ≤ D := (Real.log_le_log_iff (by linarith : 0 < z) hD).mp
    ((one_le_div (Real.log_pos hz)).mp hs)
  have hP₁ : ∀ p ∈ P, 1 ≤ p := fun _ hp => by have := (siftPrimes_spec hp).1; omega
  have hhg : ∀ p ∈ P, 0 ≤ ChenCore.chenG p ∧ ChenCore.chenG p ≤ 1 :=
    fun _ hp => ⟨(chenG_interval (siftPrimes_spec hp).1).1,(chenG_interval (siftPrimes_spec hp).1).2.le⟩
  rcases le_or_gt s M with hsM | hsM
  · let a := if Even (m+1) then s else max 3 s
    have hsa : s ≤ a := by
      by_cases hp : Even (m+1) <;> simp [a,hp]
    have haM : a ≤ M := by
      by_cases hp : Even (m+1)
      · simpa only [a, ite_eq_left hp] using hsM
      · simp only [a, ite_eq_right hp, max_le_iff]
        exact ⟨hM,hsM⟩
    have ha₂ : 2 ≤ a := by
      by_cases hp : Even (m+1)
      · simpa only [a, minBoundaryScale, ite_eq_left hp] using hsmin
      · simp only [a, ite_eq_right hp]
        exact (by norm_num : (2 : ℝ) ≤ 3).trans (le_max_left _ _)
    have hr := shifted_fHat_rep m hm hsmin (show (m : ℝ)+3 ≤ M from le_rfl)
    change fHat (m+1) s = (1/s) * ∫ t in a..M, fHat m (t-1) at hr
    have hq := hzQ D a hDgt hs ha₂ hsa haM
    change (1/s) * (∫ t in a..M, f t) - ε/2 ≤
      (∑ p ∈ logBand z D a M, atomMass p * f (Real.log D / Real.log (p : ℝ))) / Vodd z at hq
    have hfun : ContinuousOn (fun t : ℝ => fHat m (t-1)) (Set.Icc a M) :=
      (fHat_continuousOn m hm).comp (continuousOn_id.sub continuousOn_const)
        (fun t ht => Set.mem_Ici.mpr (by linarith [ht.1]))
    have hfunInt : IntervalIntegrable (fun t : ℝ => fHat m (t-1)) volume a M :=
      (Set.uIcc_of_le haM ▸ hfun).intervalIntegrable
    have hfInt : IntervalIntegrable f volume a M :=
      (AntitoneOn.intervalIntegrable (by
        rw [Set.uIcc_of_le haM]
        exact hfmono.mono (fun t ht => Set.mem_Ici.mpr (ha₂.trans ht.1))))
    have hI : (∫ t in a..M, fHat m (t-1)) ≤ (∫ t in a..M, f t) + (M-a)*e := by
      have hc := intervalIntegral.integral_mono_on haM (hfunInt.sub intervalIntegrable_const)
        hfInt (fun t _ => le_max_right (0 : ℝ) (fHat m (t-1) - e))
      rw [intervalIntegral.integral_sub hfunInt intervalIntegrable_const,
        intervalIntegral.integral_const, smul_eq_mul] at hc
      linarith
    have hE : (1/s) * ((M-a)*e) ≤ ε/2 := by
      have heM : M*e = ε/2 := by dsimp [e]; field_simp
      have h0 : (M-a)*e ≤ M*e := mul_le_mul_of_nonneg_right (by linarith) he.le
      have h1 : (1/s) * ((M-a)*e) ≤ ((M-a)*e) := by
        apply mul_le_of_le_one_left (by positivity : 0 ≤ (M-a)*e)
        exact (div_le_one (by linarith : 0 < s)).mpr hs
      exact h1.trans (h0.trans heM.le)
    have htarget : fHat (m+1) s - ε ≤
        (∑ p ∈ logBand z D a M, atomMass p * f (Real.log D / Real.log (p : ℝ))) / Vodd z := by
      rw [hr]
      have hh := mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 1/s)
      linarith
    refine htarget.trans ((div_le_div_iff_of_pos_right (Vodd_pos z)).mpr ?_)
    have hband : logBand z D a M ⊆ P := Finset.filter_subset _ _
    have hpData (p : ℕ) (hp : p ∈ logBand z D a M) :
        Y ≤ (p : ℝ) ∧ a < Real.log D / Real.log (p : ℝ) ∧ 1 < (p : ℝ) := by
      have ⟨hpP,hl,hu⟩ := Finset.mem_filter.mp hp
      have h2 := (siftPrimes_spec hpP).1
      have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
      have h1 := Real.rpow_le_rpow (by linarith : 0 ≤ z) hzD (by positivity : 0 ≤ 1/M)
      have h2l := Real.log_lt_log (by linarith : 0 < (p : ℝ)) hu
      rw [rpow_log_quotient hD (by linarith : 0 < a)] at h2l
      exact ⟨hzY.trans (h1.trans hl), (lt_div_iff₀ (Real.log_pos hp1)).mpr (by
        have h3 := (lt_div_iff₀ (by linarith : 0 < a)).mp h2l
        rwa [mul_comm] at h3),hp1⟩
    have hpBound (p : ℕ) (hp : p ∈ logBand z D a M) :
        atomMass p * f (Real.log D / Real.log (p : ℝ)) ≤
          ChenCore.chenG p * T_sum ChenCore.chenG m (D/(p : ℝ)) (P.filter (· < p)) := by
      obtain ⟨hpy,hpa,hp1⟩ := hpData p hp
      have hpP := hband hp
      have hpz := (siftPrimes_spec hpP).2
      have hpf : P.filter (· < p) = ChenCore.siftPrimes 2 1 (p : ℝ) := by
        simpa only [Nat.cast_lt] using siftPrimes_filter_eq hpz.le
      have hDp : 0 < D / (p : ℝ) := div_pos hD (by linarith)
      have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
      have heq : Real.log (D / (p : ℝ)) / Real.log (p : ℝ) =
          Real.log D / Real.log (p : ℝ) - 1 := by
        rw [Real.log_div hD.ne' (by linarith), sub_div, div_self hlogp.ne']
      have haChild : minBoundaryScale m ≤ Real.log (D / (p : ℝ)) / Real.log (p : ℝ) := by
        rw [heq]
        by_cases hm' : Even m
        · have hn' : ¬ Even (m+1) := by
            have hm'' := Nat.even_iff.mp hm'
            intro hn'
            have hh := Nat.even_iff.mp hn'
            omega
          have hh : 3 ≤ a := by
            change 3 ≤ (if Even (m+1) then s else max 3 s)
            rw [ite_eq_right hn']
            exact le_max_left _ _
          simp only [minBoundaryScale,ite_eq_left hm']
          linarith
        · simp only [minBoundaryScale,ite_eq_right hm']
          linarith
      have h := hY (p : ℝ) hpy _ hDp haChild
      rw [heq] at h
      have hpos : 0 ≤ T_sum ChenCore.chenG m (D/(p : ℝ)) (ChenCore.siftPrimes 2 1 (p : ℝ)) / Vodd p :=
        div_nonneg (boundary_nonneg fun q hq => ⟨(chenG_interval (siftPrimes_spec hq).1).1,
          (chenG_interval (siftPrimes_spec hq).1).2.le⟩) (Vodd_pos p).le
      have hc : f (Real.log D / Real.log (p : ℝ)) ≤
          T_sum ChenCore.chenG m (D/(p : ℝ)) (ChenCore.siftPrimes 2 1 (p : ℝ)) / Vodd p :=
        max_le hpos h
      have hc' := mul_le_mul_of_nonneg_left ((le_div_iff₀ (Vodd_pos p)).mp hc) (hhg p hpP).1
      rw [hpf, atomMass, mul_assoc, mul_comm (Vodd p)]
      exact hc'
    have hnonneg (p : ℕ) (hp : p ∈ P) :
        0 ≤ ChenCore.chenG p * T_sum ChenCore.chenG m (D/(p : ℝ)) (P.filter (· < p)) :=
      mul_nonneg (hhg p hp).1 (boundary_nonneg fun q hq => hhg q (Finset.mem_filter.mp hq).1)
    by_cases hn : Even (m+1)
    · have hmod : m % 2 = 1 := by have := Nat.even_iff.mp hn; omega
      rw [T_sum_recursion_even_step _ _ hm hmod _ _ hP₁]
      exact (Finset.sum_le_sum hpBound).trans (Finset.sum_le_sum_of_subset_of_nonneg hband
        (fun p hp _ => hnonneg p hp))
    · have hmod : m % 2 = 0 := by
        have hh := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hn)
        omega
      have ha₃ : 3 ≤ a := by
        change 3 ≤ (if Even (m+1) then s else max 3 s)
        rw [ite_eq_right hn]
        exact le_max_left _ _
      have hsub : logBand z D a M ⊆ P.filter (fun p => (p : ℝ)^3 < D) := by
        intro p hp
        obtain ⟨_,hpa,hp1⟩ := hpData p hp
        have hlogp := Real.log_pos hp1
        apply Finset.mem_filter.mpr ⟨hband hp,?_⟩
        apply (Real.log_lt_log_iff (by positivity : (0 : ℝ) < (p : ℝ)^3) hD).1
        rw [Real.log_pow]
        push_cast
        exact (lt_div_iff₀ hlogp).mp (ha₃.trans_lt hpa)
      rw [T_sum_recursion_odd_step _ _ hm hmod _ _ hP₁]
      exact (Finset.sum_le_sum hpBound).trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun p hp _ => hnonneg p (Finset.mem_filter.mp hp).1))
  · rw [fHat_support (m+1) (by omega) (by push_cast; linarith [show M = (m : ℝ)+3 from rfl])]
    exact (sub_nonpos.mpr hε.le).trans (div_nonneg (boundary_nonneg hhg) (Vodd_pos z).le)

private theorem boundary_lower_at (n : ℕ) (hn : 1 ≤ n) : BoundaryLowerAt n := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · exact boundary_one_lower
    · exact boundary_succ_lower m (by omega) (ih (by omega))

theorem evenBoundaryLower : EvenBoundaryLower := by
  intro k ε hε
  have he : Even (2*(k+1)) := Nat.even_iff.mpr (by omega)
  filter_upwards [boundary_lower_at (2*(k+1)) (by omega) ε hε] with z hz
  intro D hD hs _
  exact hz D hD (by simpa only [minBoundaryScale, ite_eq_left he] using hs)

theorem residualUpper : ResidualUpper :=
  residualUpper_of_boundary_lower evenBoundaryLower

end

end TwinSwitch.Sieve
