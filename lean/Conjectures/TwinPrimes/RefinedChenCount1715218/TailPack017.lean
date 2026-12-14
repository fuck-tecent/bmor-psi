import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack010
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedRows
import Conjectures.TwinPrimes.RefinedChenCount1715218.TailPack016
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedPhase
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartTailNormalize

open Finset Real Filter Topology ChenCore Dyadic2k.RI BuchstabSwitching
open TwinSwitch TwinSwitch.Sieve

namespace Chen1715.Tail

noncomputable section

def wideLarge (θ : ℝ) (X : ℕ) (u : ℝ) := largePrimes X u ((X : ℝ)^(θ/2))
def wideLevel (θ : ℝ) (X : ℕ) : ℕ := ⌊(X : ℝ)^θ⌋₊
def wideRate (θ : ℝ) : ℝ := 4/θ
def wideWeight (θ : ℝ) (X : ℕ) (u : ℝ) (seed : ArithmeticFunction ℝ) :=
  seed * prunedArithmetic (wideLarge θ X u) (wideLevel θ X) ((X:ℝ)+1)

def WideMassReady (θ η u : ℝ) (M X : ℕ) (seed : ArithmeticFunction ℝ) : Prop :=
  let P := oddCoprimePrimesUpTo 2 (smallThreshold X u)
  let U := seedLevel X M u
  (∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0) ∧
  (∀ n, |seed n| ≤ 1) ∧ HasPrimeSupport P seed ∧
  (∀ m, m ≠ 0 → sieveSetIndicator P m ≤ divisorSum seed m) ∧
  oddTotientMass (U * wideLevel θ X) (wideWeight θ X u seed) ≤
    (wideRate θ + η) * twinConst / log X

private theorem wide_floor_level {θ : ℝ} (hθ : 0 < θ) {X : ℕ} (hX : 1 < (X : ℝ)) :
    let D := (wideLevel θ X : ℝ)
    let z := (X : ℝ) ^ (θ / 2)
    0 < D ∧ log D ≤ 2*log z ∧ 2*log z ≤ log 2 + log D := by
  intro D z
  have hX0 := zero_lt_one.trans hX
  have h1 := one_lt_rpow hX hθ
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast (show 1 ≤ wideLevel θ X from Nat.floor_pos.mpr h1.le)
  have hD0 := zero_lt_one.trans_le hD
  have hlog : 2*log z = log ((X : ℝ)^θ) := by
    unfold z
    rw [log_rpow hX0, log_rpow hX0]
    ring
  rw [hlog, ← log_mul (by norm_num : (2:ℝ) ≠ 0) hD0.ne']
  refine ⟨hD0, log_le_log hD0 (Nat.floor_le (zero_le_one.trans h1.le)),
    log_le_log (zero_lt_one.trans h1) ?_⟩
  have hf : (X : ℝ)^θ < D + 1 := Nat.lt_floor_add_one _
  linarith

theorem wide_basic_bound {θ : ℝ} (hθ : 0 < θ) {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (hδ' : δ ≤ 1/74) :
    ∀ᶠ X : ℕ in atTop, WPlus chenG (wideLevel θ X) (wideLarge θ X u) ≤
      Cost.ordinary δ * sieveV chenG (wideLarge θ X u) := by
  have ht : 0 < θ / 2 := half_pos hθ
  have hlim := tendsto_log_atTop.comp
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlim.eventually (eventually_ge_atTop (log 2 / δ)),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)), Cost.large_condition hu hδ]
    with X hlow hX hP
  let z := (X : ℝ)^(θ/2)
  let D := (wideLevel θ X : ℝ)
  change 1 < (X : ℝ) at hX
  change log 2 / δ ≤ log z at hlow
  have hz : 1 < z := one_lt_rpow hX ht
  have hl := log_pos hz
  obtain ⟨hD, hD2, hD1⟩ := wide_floor_level hθ hX
  have hbase : (2-δ)*log z ≤ log D := by
    linarith only [(div_le_iff₀ hδ).mp hlow, hD1]
  have hDz : z ≤ D := (log_le_log_iff (zero_lt_one.trans hz) hD).mp
    ((le_mul_of_one_le_left hl.le (by linarith : 1 ≤ 2-δ)).trans hbase)
  have h := WeakChen17693.WPlus_le_buchstabF hz hDz hδ hδ'
    (fun _ hp => Cost.large_spec hp) (hP z)
  have hs : 2-δ ≤ log D / log z := (le_div_iff₀ hl).mpr hbase
  have hs' : log D / log z ≤ 3 := (div_le_iff₀ hl).mpr (by linarith only [hD2,hl])
  have hδ0 : 0 < 2-δ := by linarith
  refine h.trans ?_
  rw [buchstabF_on_zero_three cBuchstab (hδ0.trans_le hs) hs', mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Cost.V_pos _).le
  exact add_le_add_left (div_le_div_of_nonneg_left cBuchstab_pos.le hδ0 hs) _

private theorem selectOrdinary {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/74 ∧ Cost.ordinary δ ≤ exp eulerMascheroniConstant + ε := by
  have h₀ : Cost.ordinary 0 = exp eulerMascheroniConstant := by
    unfold Cost.ordinary cBuchstab
    ring
  have hc : ContinuousAt Cost.ordinary 0 := by
    unfold Cost.ordinary
    exact (continuousAt_const.div (continuousAt_const.sub continuousAt_id) (by change (2:ℝ)-0 ≠ 0; norm_num)).add
      (continuousAt_id.mul continuousAt_const)
  have hh : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi 0] 0,
      Cost.ordinary δ < exp eulerMascheroniConstant + ε :=
    hc.continuousWithinAt.tendsto.eventually (eventually_lt_nhds (by linarith only [h₀,hε]))
  have hh' : ∀ᶠ δ : ℝ in 𝓝[Set.Ioi 0] 0, δ < 1/74 :=
    (eventually_lt_nhds (show (0:ℝ) < 1/74 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hhh, hhδ⟩ := (eventually_mem_nhdsWithin.and (hh.and hh')).exists
  exact ⟨δ,hδ,hhδ.le,hhh.le⟩

private theorem wide_choose_slack {θ : ℝ} (hθ : 0 < θ) {η : ℝ} (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop,
      exp e * (Real.exp Real.eulerMascheroniConstant + e) * sieveV chenG (siftPrimes 2 1 ((X : ℝ)^(θ/2))) ≤
        (wideRate θ + η) * twinConst / log X := by
  let L := 2 * twinConst * exp (-eulerMascheroniConstant)
  let g := fun e : ℝ => exp e * (Real.exp Real.eulerMascheroniConstant + e) * L
  have hg : ContinuousAt g 0 :=
    (continuous_exp.continuousAt.mul (continuousAt_const.add (continuousAt_id' (0:ℝ)))).mul continuousAt_const
  have h0 : g 0 = wideRate θ * twinConst * (θ/2) := by
    unfold g L wideRate
    rw [exp_zero, exp_neg]
    have he := exp_pos eulerMascheroniConstant
    field_simp
    ring
  have hgap : g 0 < (wideRate θ + η) * twinConst * (θ/2) := by
    have hc := twinConst_pos
    rw [h0]
    gcongr
    exact lt_add_of_pos_right _ hη
  have he := (hg.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto.eventually
    (eventually_lt_nhds hgap)
  obtain ⟨e, he, hg'⟩ := (eventually_mem_nhdsWithin.and he).exists
  refine ⟨e, he, ?_⟩
  have ht := half_pos hθ
  have hv := (chen_sieveV_log_tendsto.comp
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop)).const_mul (exp e * (Real.exp Real.eulerMascheroniConstant + e))
  filter_upwards [hv.eventually (eventually_lt_nhds hg'),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ))] with X h hX
  change 1 < (X : ℝ) at hX
  dsimp only [Function.comp_apply] at h
  rw [log_rpow (zero_lt_one.trans hX)] at h
  rw [le_div_iff₀ (log_pos hX)]
  apply le_of_mul_le_mul_right _ ht
  linarith only [h]

private theorem threshold_iff {X M : ℕ} {u : ℝ} (hX : 1 < (X : ℝ)) :
    (∀ p : ℕ, p ≤ smallThreshold X u ↔ (p : ℝ) < (X : ℝ)^u) ∧
      smallThreshold X u ^ M ≤ seedLevel X M u := by
  have hpos : 0 < (X : ℝ)^u := rpow_pos_of_pos (zero_lt_one.trans hX) _
  have hc : 0 < ⌈(X : ℝ)^u⌉₊ := Nat.ceil_pos.mpr hpos
  have h (p : ℕ) : p ≤ smallThreshold X u ↔ (p : ℝ) < (X : ℝ)^u := by
    rw [← Nat.lt_ceil, smallThreshold]
    omega
  refine ⟨h, Nat.le_floor ?_⟩
  rw [Nat.cast_pow, mul_comm (M : ℝ), rpow_mul (Nat.cast_nonneg _), rpow_natCast]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((h _).mp le_rfl).le M

private theorem wide_splitPrimes {θ : ℝ} {X : ℕ} {u : ℝ}
    (hX : 1 < (X : ℝ)) (hu : u ≤ θ/2) :
    let Q := oddCoprimePrimesUpTo 2 (smallThreshold X u)
    let P := wideLarge θ X u
    Disjoint Q P ∧
    (∏ p ∈ Q, (1 - 1 / ((p : ℝ) - 1))) = sieveV chenG Q ∧
    sieveV chenG Q * sieveV chenG P = sieveV chenG (siftPrimes 2 1 ((X : ℝ)^(θ/2))) := by
  intro Q P
  have ht := (threshold_iff (u := u) (M := 1) hX).1
  have hQ (p : ℕ) : p ∈ Q ↔ (p : ℝ) < (X : ℝ)^u ∧ p.Prime ∧ 2 < p ∧ ¬ p ∣ 2 := by
    simp only [Q, oddCoprimePrimesUpTo, oddPrimesUpTo, mem_filter, mem_range, Nat.lt_succ_iff, ht]
    constructor
    · rintro ⟨⟨hp, h, ho⟩, hnd⟩
      have hp' := h.two_le
      have hn : p ≠ 2 := fun he => hnd (by rw [he])
      exact ⟨hp,h,by omega,hnd⟩
    · rintro ⟨hp,h,hl,hnd⟩
      exact ⟨⟨hp,h,h.odd_of_ne_two (by omega)⟩,hnd⟩
  have hdis : Disjoint Q P := by
    rw [Finset.disjoint_left]
    exact fun _ hq hp => (not_le.mpr ((hQ _).mp hq).1) (mem_filter.mp hp).2
  refine ⟨hdis, ?_, ?_⟩
  · refine prod_congr rfl ?_
    intro p hp
    rw [chenG, ite_eq_left ((hQ _).mp hp).2.2.1]
  have heq : Q ∪ P = siftPrimes 2 1 ((X : ℝ)^(θ/2)) := by
    ext p
    rw [mem_union, hQ]
    simp only [P, wideLarge, largePrimes, siftPrimes, mem_filter, mem_range, Nat.lt_ceil, mul_one]
    constructor
    · rintro (h|h)
      · exact ⟨h.1.trans_le (rpow_le_rpow_of_exponent_le hX.le hu),h.2⟩
      · exact h.1
    · intro h
      rcases lt_or_ge (p:ℝ) ((X:ℝ)^u) with hp|hp
      · exact Or.inl ⟨hp,h.2⟩
      · exact Or.inr ⟨h,hp⟩
  unfold sieveV
  rw [← prod_union hdis, heq]

private theorem wide_actual_eq {θ : ℝ} (hθ : θ ≤ 1) {X : ℕ} (hX : 1 < (X : ℝ)) (u : ℝ) :
    let P := wideLarge θ X u
    trimmedWPlus chenG (wideLevel θ X) ((X : ℝ)+1) P =
      WPlus chenG (wideLevel θ X) P := by
  intro P
  have hZ := (rpow_le_rpow_of_exponent_le hX.le (by linarith : θ/2 ≤ 1)).trans (rpow_one _).le
  apply sub_eq_zero.mp
  rw [trimmedWPlus_sub_WPlus chenG (wideLevel θ X) ((X:ℝ)+1) P
    (fun _ hp => (Cost.large_spec hp).1.pos) (by positivity)]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => sum_eq_zero ?_
  intro r hr
  have hrX := (Cost.large_spec (mem_filter.mp hr).1).2.2.trans_le hZ
  rw [ite_eq_right (fun h => (show ¬ (X : ℝ)+1 ≤ r by linarith) h.1)]

private theorem wide_combined_price {θ : ℝ} (hθ : θ ≤ 1) {X U : ℕ} {u e η : ℝ}
    {seed : ArithmeticFunction ℝ} (hX : 1 < (X : ℝ)) (hu : u ≤ θ/2)
    (he : 0 < e) (hD : 2 ≤ wideLevel θ X)
    (hrange : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0)
    (hsupport : HasPrimeSupport (oddCoprimePrimesUpTo 2 (smallThreshold X u)) seed)
    (hseed : let V := ∏ p ∈ oddCoprimePrimesUpTo 2 (smallThreshold X u), (1 - 1 / ((p : ℝ) - 1))
             V ≤ oddTotientMass U seed ∧ oddTotientMass U seed ≤ V * exp e)
    (hw : WPlus chenG (wideLevel θ X) (wideLarge θ X u) ≤
      (Real.exp Real.eulerMascheroniConstant + e) * sieveV chenG (wideLarge θ X u))
    (hv : exp e * (Real.exp Real.eulerMascheroniConstant + e) * sieveV chenG (siftPrimes 2 1 ((X : ℝ)^(θ/2))) ≤
        (wideRate θ + η) * twinConst / log X) :
    oddTotientMass (U * wideLevel θ X) (wideWeight θ X u seed) ≤
      (wideRate θ + η) * twinConst / log X := by
  let Q := oddCoprimePrimesUpTo 2 (smallThreshold X u)
  let P := wideLarge θ X u
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p :=
    ⟨(Cost.large_spec hp).1,(Cost.large_spec hp).2.1⟩
  obtain ⟨hdis,hq,hprod⟩ := wide_splitPrimes hX hu
  dsimp only at hseed
  rw [hq] at hseed
  have hseed0 := (Cost.V_pos Q).le.trans hseed.1
  rw [wideWeight, rChen_complete_mass hP hdis hD hsupport hrange, wide_actual_eq hθ hX u]
  refine le_trans ?_ hv
  rw [← hprod]
  have hn : 0 ≤ (Real.exp Real.eulerMascheroniConstant + e) * sieveV chenG P := by
    exact mul_nonneg (by positivity) (Cost.V_pos _).le
  refine (mul_le_mul_of_nonneg_left hw hseed0).trans
    ((mul_le_mul_of_nonneg_right hseed.2 hn).trans ?_)
  dsimp only [Q,P]
  exact le_of_eq (by ring)

theorem wide_normalization {θ η u₁ : ℝ} (hθ : 0 < θ) (hθ' : θ ≤ 1)
    (hη : 0 < η) (hu₁ : 0 < u₁) :
    ∃ (M : ℕ) (u : ℝ), 0 < M ∧ 0 < u ∧ u < u₁ ∧ (M : ℝ)*u < tailSlack/100 ∧
      ∀ᶠ X : ℕ in atTop, ∃ seed : ArithmeticFunction ℝ, WideMassReady θ η u M X seed := by
  obtain ⟨e, he, hv⟩ := wide_choose_slack hθ hη
  obtain ⟨δ,hδ,hδ',hδe⟩ := selectOrdinary he
  obtain ⟨M, hM, hseed⟩ := exists_smallPrime_coprime_sieve_weights e he
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have ht := hθ
  have hslack : 0 < tailSlack := by unfold tailSlack; norm_num
  obtain ⟨u, hu, hcap⟩ := exists_between
    (show 0 < min u₁ (min (θ/2) (tailSlack/100/M)) by positivity)
  obtain ⟨hu₁',huθ,huM⟩ := (show u < u₁ ∧
    u < θ/2 ∧ u < tailSlack/100/M from by simpa only [lt_min_iff] using hcap)
  have hMu : (M : ℝ) * u < tailSlack/100 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM').mp huM
  refine ⟨M,u,hM,hu,hu₁',hMu,?_⟩
  filter_upwards [hv, wide_basic_bound hθ hu hδ hδ',
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    ((tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (2:ℝ)),
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2:ℝ))] with X hvX hw hX huX hD
  change 1 < (X : ℝ) at hX
  change 2 < (X : ℝ)^u at huX
  change 2 ≤ (X : ℝ)^θ at hD
  have hD' : 2 ≤ wideLevel θ X := Nat.le_floor (by simpa using hD)
  have hzt := threshold_iff (u := u) (M := M) hX
  have hz : 2 ≤ smallThreshold X u := (hzt.1 _).mpr (by simpa using huX)
  obtain ⟨_, seed,hr,hb,hs,_,hp,_,hupper,hlower,_⟩ := hseed 2 _ _ hz hzt.2
  have hr' := fun n h => (hr n h).2
  have hs' : HasPrimeSupport (oddCoprimePrimesUpTo 2 (smallThreshold X u)) seed := by
    intro n hn p hnp
    exact by_contra fun h => hn (hs n p hnp h).2
  refine ⟨seed,hr',fun n => (hb n).2,hs',fun m h => (hp m h).2,?_⟩
  exact wide_combined_price hθ' hX huθ.le he hD' hr' hs' ⟨hlower,hupper⟩
    (hw.trans (mul_le_mul_of_nonneg_right hδe (Cost.V_pos _).le)) hvX

end
end Chen1715.Tail

end PartTailNormalize

section PartTailRemainder

open Finset Dyadic2k.RI TwinSwitch TwinSwitch.Sieve
open scoped BigOperators Classical

namespace Chen1715.Tail

theorem wide_abs_sum_pruned_box {r X D U J : ℕ} {P : Finset ℕ}
    (j : Fin r → ℕ) (t cut : ℝ) (θ : ℝ) (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X)
    (hDa : (D : ℝ) ≤ (X : ℝ)^θ) (hpack : HasPacking t θ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X)
    (hU : ((U * 2^r : ℕ) : ℝ) ≤ (X:ℝ)^(tailSlack/100)) (hUp : 1 ≤ U)
    (hj : j ∈ cutBoxProfiles P X r D cut) (seed : ArithmeticFunction ℂ)
    (hs : ∀ n, U < n → seed n = 0) (hB : ∀ n, ‖seed n‖ ≤ (n.divisors.card : ℝ)^J)
    (E : ℕ → ℝ) (err : ℝ) (he : 0 ≤ err)
    {Rough : ℕ → Prop} (hrough : ∀ p ∈ P, Rough p)
    (hdist : ∀ (q a b : ℝ), AnalyticShape (tailSlack/2) t q a b → t + q + (tailSlack/2)/100 ≤ 9839/10000 →
      ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
        (∀ n, |α n| ≤ (n.divisors.card : ℝ)^(2*(J+r+1))) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → Rough p) →
        (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^(2*(J+r+1))) →
        |∑ u ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X:ℝ)^a⌋₊,
          ∑ w ∈ oddModuli ⌊(X:ℝ)^b⌋₊, α u*β v w*E (u*v*w)| ≤ err) :
    |∑ n ∈ oddModuli (U*D), (∑ d ∈ n.divisors, seed d * prunedBoxCount P j D cut (n/d)).re * E n| ≤
      4 * (3 + 2 * Real.log (rosserGridModulus X r)) ^ Fintype.card (RosserRow r) * err := by
  classical
  have hj' : ∃ x ∈ Fintype.piFinset (cutPrimeBox P j cut), tupleRosserCut D true x :=
    (Finset.mem_filter.mp hj).2
  obtain ⟨q,a,b,W,α,β,γ,hshape,htq,hcost,hbound,hsupp,hprime,hrep⟩ :=
    wide_pruned_box_complex j hX hD hDX hDa hpack hP hU hUp hj' seed hs hB
  simp_rw [hrep]
  apply rChen_bound_box W α β γ E (fun k n => (hsupp k n).1)
    (fun k n => (hsupp k n).2.1) (fun k n => (hsupp k n).2.2) hbound
    (fun k n p hp hpd hn => hrough p (hprime k n p hp hpd hn)) hcost he
  · intro n hmod
    rw [← hrep]
    apply Finset.sum_eq_zero
    intro d hd
    by_cases h : U < d
    · rw [hs _ h, zero_mul]
    · have hdn : D ≤ n/d := by
        by_contra! hlt
        have hle := Nat.mul_le_mul (le_of_not_gt h) hlt.le
        rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)] at hle
        exact hmod.not_ge hle
      rw [prunedBox_eq_zero hdn, mul_zero]
  · intro A B hA hB' hB₀
    apply hdist q a b hshape htq A B ?_ hB' ?_
    · simpa only [two_mul] using hA
    · simpa only [two_mul] using hB₀

 
theorem wide_bound_pruned_remainder {X D U R J : ℕ} {P : Finset ℕ} {t cut u : ℝ} {θ : ℝ}
    (hX : 1 < X) (hD : 2 ≤ D) (hDX : D ≤ X) (hu : 0 < u) (hR : ⌈1/u⌉₊ ≤ R)
    (hDa : (D : ℝ) ≤ (X:ℝ)^θ) (hpack : HasPacking t θ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ X ∧ (X:ℝ)^u ≤ (p:ℝ))
    (hcut : 0 < cut)
    (hU : ((U*2^R : ℕ) : ℝ) ≤ (X:ℝ)^(tailSlack/100)) (hUp : 1 ≤ U)
    (seed : ArithmeticFunction ℝ) (hs : ∀ n, U < n → seed n = 0)
    (hB : ∀ n, |seed n| ≤ (n.divisors.card : ℝ)^J) (E : ℕ → ℝ) (err : ℝ) (he : 0 ≤ err)
    (hdist : ∀ (q a b : ℝ), AnalyticShape (tailSlack/2) t q a b → t + q + (tailSlack/2)/100 ≤ 9839/10000 →
      ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
        (∀ n, |α n| ≤ (n.divisors.card : ℝ)^(2*(J+R+1))) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X:ℝ)^u ≤ (p:ℝ)) →
        (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^(2*(J+R+1))) →
        |∑ a₁ ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ a₂ ∈ oddModuli ⌊(X:ℝ)^a⌋₊,
          ∑ a₃ ∈ oddModuli ⌊(X:ℝ)^b⌋₊, α a₁*β a₂ a₃*E (a₁*a₂*a₃)| ≤ err) :
    |∑ n ∈ oddModuli (U*D), (seed * prunedArithmetic P D cut) n * E n| ≤
      (∑ r : Fin (R+1), rosserExpansionCost X r.val) * err := by
  classical
  let F (r : Fin (R+1)) := cutBoxProfiles P X r.val D cut
  let K (r : Fin (R+1)) := 4 * (3 + 2 * Real.log (rosserGridModulus X r.val)) ^ Fintype.card (RosserRow r.val)
  let T (r : Fin (R+1)) (j : Fin r.val → ℕ) (n : ℕ) :=
    (∑ d ∈ n.divisors, rChen_asComplex seed d * prunedBoxCount P j D cut (n/d)).re
  have hcoe (n : ℕ) : (seed * prunedArithmetic P D cut) n =
      ∑ r : Fin (R+1), (-1 : ℝ)^r.val * ∑ j ∈ F r, T r j n := by
    rw [convolution_apply]
    simp_rw [pruned_rank_sum hu hX hDX hR P (fun p hp => ⟨(hP p hp).1,(hP p hp).2.2⟩) cut hcut,
      pruned_group_by_boxes P X _ D _ cut (fun p hp => (hP p hp).2.1), Complex.re_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm (s := n.divisors) (t := univ)]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm (s := n.divisors) (t := F r)]
    simp only [T, Complex.re_sum, asComplex_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro d _
    ring
  have hrew : (∑ n ∈ oddModuli (U*D), (seed * prunedArithmetic P D cut) n * E n) =
      ∑ r : Fin (R+1), ∑ j ∈ F r, (-1 : ℝ)^r.val * (∑ n ∈ oddModuli (U*D), T r j n * E n) := by
    simp only [hcoe, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm (s := oddModuli (U*D)) (t := univ)]
    apply Finset.sum_congr rfl
    intro r _
    exact Finset.sum_comm
  have hb (r : Fin (R+1)) (j : Fin r.val → ℕ) (hj : j ∈ F r) :
      |∑ n ∈ oddModuli (U*D), T r j n * E n| ≤ K r * err := by
    have hUr : ((U * 2^r.val : ℕ) : ℝ) ≤ (X:ℝ)^(tailSlack/100) := by
      have hp : 2^r.val ≤ (2:ℕ)^R := Nat.pow_le_pow_right (by norm_num) (by have := r.isLt; omega)
      apply le_trans _ hU
      exact_mod_cast Nat.mul_le_mul_left U hp
    apply wide_abs_sum_pruned_box j t cut θ hX hD hDX hDa hpack
      (fun p hp => ⟨(hP p hp).1,(hP p hp).2.1⟩) hUr hUp hj (rChen_asComplex seed)
      (fun n hn => by simp [hs n hn]) (fun n => by simpa [Complex.norm_real, Real.norm_eq_abs] using hB n)
      E err he (fun p hp => (hP p hp).2.2)
    · intro q a b hshape htq α β hα hβ hβ'
      refine hdist q a b hshape htq α β ?_ hβ ?_
      · intro n
        by_cases hn : n = 0
        · subst n
          have hz := hα 0
          simpa [Nat.divisors_zero, show 2*(J+r.val+1) ≠ 0 by omega,
            show 2*(J+R+1) ≠ 0 by omega] using hz
        · have hn₁ : (1:ℝ) ≤ n.divisors.card := by
            exact_mod_cast (show 1 ≤ n.divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
          have hpow : 2*(J+r.val+1) ≤ 2*(J+R+1) := by have := r.isLt; omega
          exact (hα n).trans (pow_le_pow_right₀ hn₁ hpow)
      · intro v w
        by_cases hn : v*w = 0
        · have hz := hβ' v w
          simpa [hn, Nat.divisors_zero, show 2*(J+r.val+1) ≠ 0 by omega,
            show 2*(J+R+1) ≠ 0 by omega] using hz
        · have hn₁ : (1:ℝ) ≤ (v*w).divisors.card := by
            exact_mod_cast (show 1 ≤ (v*w).divisors.card from card_pos.mpr ⟨1, by simp [hn]⟩)
          have hpow : 2*(J+r.val+1) ≤ 2*(J+R+1) := by have := r.isLt; omega
          exact (hβ' v w).trans (pow_le_pow_right₀ hn₁ hpow)
  rw [hrew, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
  intro r _
  calc
    _ ≤ ∑ j ∈ F r, |(-1:ℝ)^r.val * ∑ n ∈ oddModuli (U*D), T r j n * E n| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ F r, K r * err := by
      apply Finset.sum_le_sum
      intro j hj
      simpa only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using hb r j hj
    _ ≤ rosserExpansionCost X r.val * err := by
      simp only [Finset.sum_const, nsmul_eq_mul]
      unfold rosserExpansionCost
      rw [mul_assoc]
      have hcard : ((F r).card : ℝ) ≤ ((Nat.log 2 X + 1 : ℕ) : ℝ)^r.val := by
        exact_mod_cast cutBox_card P X r.val D cut
      have hK : 0 ≤ K r := by
        unfold K
        have h := Real.log_natCast_nonneg (rosserGridModulus X r.val)
        positivity
      simpa only [K, mul_assoc] using mul_le_mul_of_nonneg_right hcard (mul_nonneg hK he)

end Chen1715.Tail

end PartTailRemainder

section PartTailLow

open Filter Finset Dyadic2k.RI TwinSwitch TwinSwitch.RChenDisp
open scoped Classical

namespace Chen1715.Tail

private theorem divisors_card_mono {m n : ℕ} (hn : n ≠ 0) (h : m ∣ n) :
    m.divisors.card ≤ n.divisors.card :=
  card_le_card (Nat.divisors_subset_of_dvd hn h)

private theorem norm_three_divisor_majorant (X D₁ D₂ D₃ B : ℕ)
    (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ) (f : ℕ → ℂ) (E : ℝ)
    (hX : 1 ≤ X) (hD : D₁*D₂*D₃ ≤ X) (hE : 0 ≤ E)
    (ha : ∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B)
    (hb : ∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B)
    (hf : ∀ d ∈ Icc 1 X, ‖f d‖ ≤ E/(d.totient : ℝ)) :
    ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      a u * b v w * f (u*v*w)‖ ≤
      E * (2 * (1 + Real.log (X : ℝ))^(2^(2*B+2)+1 : ℕ)) := by
  let T := oddModuli D₁ ×ˢ (oddModuli D₂ ×ˢ oddModuli D₃)
  let prod (p : ℕ × ℕ × ℕ) := p.1*p.2.1*p.2.2
  have hmap (p : ℕ × ℕ × ℕ) (hp : p ∈ T) : prod p ∈ Icc 1 X := by
    obtain ⟨hu, hvw⟩ := mem_product.mp hp
    obtain ⟨hv, hw⟩ := mem_product.mp hvw
    have hu' := mem_Icc.mp (mem_filter.mp hu).1
    have hv' := mem_Icc.mp (mem_filter.mp hv).1
    have hw' := mem_Icc.mp (mem_filter.mp hw).1
    exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hu'.1 hv'.1) hw'.1,
      (Nat.mul_le_mul (Nat.mul_le_mul hu'.2 hv'.2) hw'.2).trans hD⟩
  have hcard (d : ℕ) (hd : d ∈ Icc 1 X) :
      (T.filter (fun p => prod p = d)).card ≤ d.divisors.card^2 := by
    have hd0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    rw [pow_two, ← card_product]
    apply card_le_card_of_injOn (fun p : ℕ × ℕ × ℕ => (p.1, p.2.1))
    · intro p hp
      have h := (mem_filter.mp hp).2
      change (p.1,p.2.1) ∈ d.divisors ×ˢ d.divisors
      simp only [mem_product, Nat.mem_divisors]
      exact ⟨⟨⟨p.2.1*p.2.2, by rw [← h]; simp [prod, mul_assoc]⟩, hd0⟩,
        ⟨⟨p.1*p.2.2, by rw [← h]; simp [prod, mul_left_comm, mul_assoc]⟩, hd0⟩⟩
    · rintro ⟨u,v,w⟩ hp ⟨u',v',w'⟩ hp' h
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      have he : u*v*w = u*v*w' :=
        (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      have hpos : 0 < u*v := by
        have hdp : 0 < u*v*w := (mem_Icc.mp (hmap (u,v,w) (mem_filter.mp hp).1)).1
        exact Nat.pos_of_ne_zero (fun hz => by simp [hz] at hdp)
      have hw := Nat.eq_of_mul_eq_mul_left hpos he
      rw [hw]
  have hpt (p : ℕ × ℕ × ℕ) (hp : p ∈ T) :
      ‖a p.1 * b p.2.1 p.2.2 * f (prod p)‖ ≤
        E * ((prod p).divisors.card : ℝ)^(2*B)/(prod p).totient := by
    have hd := hmap p hp
    have hd0 := Nat.ne_of_gt (mem_Icc.mp hd).1
    have hu : p.1 ∣ prod p := ⟨p.2.1*p.2.2, by simp [prod, mul_assoc]⟩
    have hvw : p.2.1*p.2.2 ∣ prod p := ⟨p.1, by dsimp [prod]; ring⟩
    have ha' : ‖a p.1‖ ≤ ((prod p).divisors.card : ℝ)^B :=
      (ha _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast divisors_card_mono hd0 hu) _)
    have hb' : ‖b p.2.1 p.2.2‖ ≤ ((prod p).divisors.card : ℝ)^B :=
      (hb _ _).trans (pow_le_pow_left₀ (by positivity)
        (by exact_mod_cast divisors_card_mono hd0 hvw) _)
    rw [norm_mul, norm_mul]
    calc
      _ ≤ ((prod p).divisors.card : ℝ)^B * ((prod p).divisors.card : ℝ)^B *
          (E/(prod p).totient) := by gcongr; exact hf _ hd
      _ = _ := by rw [two_mul, pow_add]; ring
  have hprod :
      (∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        a u * b v w * f (u*v*w)) = ∑ p ∈ T, a p.1*b p.2.1 p.2.2*f (prod p) := by
    simp only [T, prod, sum_product]
  rw [hprod]
  calc
    _ ≤ ∑ p ∈ T, E * ((prod p).divisors.card : ℝ)^(2*B)/(prod p).totient :=
      (norm_sum_le _ _).trans (sum_le_sum hpt)
    _ = ∑ d ∈ Icc 1 X, ∑ _p ∈ T.filter (fun p => prod p = d),
        E*(d.divisors.card : ℝ)^(2*B)/d.totient := by
      rw [← sum_fiberwise_of_maps_to hmap]
      exact sum_congr rfl fun d _ => sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ ∑ d ∈ Icc 1 X, E*((d.divisors.card : ℝ)^(2*B+2)/d.totient) := by
      apply sum_le_sum
      intro d hd
      rw [sum_const, nsmul_eq_mul]
      calc
        _ ≤ ((d.divisors.card : ℝ)^2) * (E*(d.divisors.card : ℝ)^(2*B)/d.totient) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard d hd) (by positivity)
        _ = _ := by rw [pow_add]; ring
    _ = E * (∑ d ∈ Icc 1 X, (d.divisors.card : ℝ)^(2*B+2)/d.totient) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (ExceptionalModuli.sum_divisors_pow_div_totient_le _ _ hX) hE

private lemma long_ge_sqrt {X N U : ℕ} (hX : 1 ≤ X)
    (hh : 6 ≤ (X : ℝ)^(3/200000000 : ℝ))
    (hN : (N : ℝ) ≤ 2*(X : ℝ)^(99999997/200000000 : ℝ)) (hprod : X ≤ 3*(N*U)) :
    (X : ℝ)^(1/2 : ℝ) ≤ U := by
  have hx : (0 : ℝ) < X := by exact_mod_cast hX
  have h1 : (X : ℝ) ≤ 6*((X : ℝ)^(99999997/200000000 : ℝ))*(U : ℝ) := calc
    _ ≤ 3*((N : ℝ)*U) := by exact_mod_cast hprod
    _ = (3*(N : ℝ))*(U : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hN]) (by positivity)
  have h2 : 6*(X : ℝ)^(99999997/200000000 : ℝ)*(X : ℝ)^(1/2 : ℝ) ≤ X := calc
    _ ≤ (X : ℝ)^(3/200000000 : ℝ)*(X : ℝ)^(99999997/200000000 : ℝ)*(X : ℝ)^(1/2 : ℝ) := by gcongr
    _ = (X : ℝ)^(1 : ℝ) := by rw [← Real.rpow_add hx, ← Real.rpow_add hx]; norm_num
    _ = _ := Real.rpow_one _
  exact (mul_le_mul_iff_of_pos_left (by positivity : 0 < 6*(X : ℝ)^(99999997/200000000 : ℝ))).mp (h2.trans h1)

set_option maxHeartbeats 1400000 in
theorem wide_norm_lowRect_three (A B C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (N U V D₁ D₂ D₃ L : ℕ) (I : Finset ℕ),
        (N : ℝ) ≤ 2*(X : ℝ)^(99999997/200000000 : ℝ) →
        X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
        I ⊆ Ioc N (2*N) → D₁*D₂*D₃ ≤ X → (L : ℝ) ≤ (Real.log (X : ℝ))^C →
        ∀ (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ),
          (∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
            a u * b v w * lowRect I (Sieve.ordinary U V) (u*v*w) L‖ ≤
            K * (X : ℝ) / (Real.log (X : ℝ))^A := by
  let J : ℕ := 2^(2*B+2)+1
  let P : ℕ := A+J+2*C
  have hP : 0 < (P : ℝ) := by
    exact_mod_cast (show 0 < P by dsimp [P, J]; positivity)
  obtain ⟨K₀, U₀, hK₀, hU₀, hSW⟩ :=
    norm_lowRect_siegelWalfisz (P : ℝ) ((2*C+2 : ℕ) : ℝ) hP (by positivity)
  let K₁ : ℝ := K₀ * 2^P + 1
  have hK₁ : 0 < K₁ := by dsimp [K₁]; positivity
  refine ⟨8*K₁*2^J, by positivity, ?_⟩
  have hxcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (1 : ℕ),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 3/200000000)).comp hxcast).eventually
      (eventually_ge_atTop (6 : ℝ)),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp hxcast).eventually
      (eventually_ge_atTop (U₀ : ℝ)),
    (Real.tendsto_log_atTop.comp hxcast).eventually (eventually_ge_atTop (4 : ℝ)),
    log_le_power (P : ℝ) (1/2) (by norm_num)] with X hX hpow hUbase hlogbase hlogP
  intro N U V D₁ D₂ D₃ L I hN hprodLo hprodHi hUV hUV' hI hD hL a b ha hb
  change 4 ≤ Real.log (X : ℝ) at hlogbase
  have hx0 : (0 : ℝ) < X := by exact_mod_cast hX
  have hV2 : V ≤ 2*U := by omega
  have hsqrt := long_ge_sqrt hX hpow hN hprodLo
  have hUl : U₀ ≤ U := by exact_mod_cast hUbase.trans hsqrt
  have hVlo : (X : ℝ)^(1/2 : ℝ) ≤ V := hsqrt.trans (by exact_mod_cast hUV)
  have hlogUV : Real.log (X : ℝ) ≤ 2*Real.log (V : ℝ) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hVlo
    rw [Real.log_rpow hx0] at h
    linarith only [h]
  have hlogV : 2 ≤ Real.log (V : ℝ) := by linarith only [hlogbase, hlogUV]
  have hlogX : 0 < Real.log (X : ℝ) := by linarith only [hlogbase]
  have hUsq : X ≤ U^2 := by
    have h : ((X : ℝ)^(1/2 : ℝ))^2 ≤ (U : ℝ)^2 := by gcongr
    rw [← Real.rpow_mul_natCast hx0.le] at h
    norm_num [Real.rpow_one] at h
    exact_mod_cast h
  have hDsize (d : ℕ) (hd : d ∈ Icc 1 X) : d < (U+1)^2 :=
    ((mem_Icc.mp hd).2.trans hUsq).trans_lt (by gcongr; omega)
  have hLsw : (L : ℝ) ≤ Real.log (V : ℝ) ^ ((2*C+2 : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
    calc
      _ ≤ (Real.log (X : ℝ))^C := hL
      _ ≤ ((Real.log (V : ℝ))^2)^C := by
        gcongr
        nlinarith only [hlogUV, hlogV, mul_nonneg (sub_nonneg.mpr hlogV)
          (show 0 ≤ Real.log (V : ℝ) by linarith only [hlogV])]
      _ = (Real.log (V : ℝ))^(2*C) := by rw [pow_mul]
      _ ≤ _ := pow_le_pow_right₀ (by linarith only [hlogV]) (by omega)
  have hratio : K₀ * (V : ℝ) / (Real.log (V : ℝ))^(P : ℝ) + 1 ≤
      K₁ * (V : ℝ)/(Real.log (X : ℝ))^P := by
    have hden : 0 < (Real.log (V : ℝ))^P := by positivity
    have hXden : 0 < (Real.log (X : ℝ))^P := pow_pos hlogX _
    have hdp : (Real.log (X : ℝ))^P ≤ 2^P*(Real.log (V : ℝ))^P :=
      (pow_le_pow_left₀ hlogX.le hlogUV _).trans_eq (mul_pow _ _ _)
    have hA : K₀*(V : ℝ)/(Real.log (V : ℝ))^P ≤
        (K₀*2^P)*(V : ℝ)/(Real.log (X : ℝ))^P := by
      rw [div_le_div_iff₀ hden hXden]
      calc
        _ ≤ (K₀*(V : ℝ))*(2^P*(Real.log (V : ℝ))^P) :=
          mul_le_mul_of_nonneg_left hdp (by positivity)
        _ = _ := by ring
    have hB' : (1 : ℝ) ≤ (V : ℝ)/(Real.log (X : ℝ))^P := by
      rw [le_div_iff₀ hXden, one_mul]
      rw [Real.rpow_natCast] at hlogP
      exact hlogP.trans hVlo
    rw [Real.rpow_natCast]
    exact (add_le_add hA hB').trans_eq (by dsimp [K₁]; ring)
  let E : ℝ := (I.card : ℝ)*(L : ℝ)^2*(K₁*(V : ℝ)/(Real.log (X : ℝ))^P)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hpt (d : ℕ) (hd : d ∈ Icc 1 X) :
      ‖lowRect I (Sieve.ordinary U V) d L‖ ≤ E/(d.totient : ℝ) := by
    let : NeZero d := ⟨Nat.ne_of_gt (mem_Icc.mp hd).1⟩
    refine (hSW I U V d L hUl hUV hV2 (hDsize d hd) hLsw).trans ?_
    dsimp [E]
    gcongr
  have hIcard : I.card ≤ N := by
    have h := card_le_card hI
    rw [Nat.card_Ioc] at h
    omega
  have hIV : (I.card : ℝ)*V ≤ 4*(X : ℝ) := by
    have hNum : I.card*V ≤ 4*X := calc
      _ ≤ N*(2*U) := Nat.mul_le_mul hIcard hV2
      _ = 2*(N*U) := by ring
      _ ≤ 2*(2*X) := Nat.mul_le_mul_left _ hprodHi
      _ = _ := by ring
    exact_mod_cast hNum
  have hL2 : (L : ℝ)^2 ≤ (Real.log (X : ℝ))^(2*C) := by
    rw [Nat.mul_comm 2 C, pow_mul]
    gcongr
  have hJ : (1+Real.log (X : ℝ))^J ≤ 2^J*(Real.log (X : ℝ))^J :=
    (pow_le_pow_left₀ (by positivity) (by linarith only [hlogbase] :
      1+Real.log (X : ℝ) ≤ 2*Real.log (X : ℝ)) _).trans_eq (mul_pow _ _ _)
  refine (norm_three_divisor_majorant X D₁ D₂ D₃ B a b _ E hX hD hE ha hb hpt).trans ?_
  change E * (2*(1+Real.log (X : ℝ))^J) ≤ _
  calc
    _ = 2*K₁*((I.card : ℝ)*V)*(L : ℝ)^2*(1+Real.log (X : ℝ))^J /
        (Real.log (X : ℝ))^P := by dsimp [E]; ring
    _ ≤ 2*K₁*(4*(X : ℝ))*(Real.log (X : ℝ))^(2*C)*(2^J*(Real.log (X : ℝ))^J) /
        (Real.log (X : ℝ))^P := by gcongr
    _ = _ := by
      dsimp [P]
      rw [pow_add, pow_add]
      field_simp
      ring

theorem wide_shape_cutoff_product {X : ℕ} {margin t q r s : ℝ}
    (hX : 1 ≤ X) (ht : t ≤ 99999997/200000000) (hmargin : 0 ≤ margin)
    (shape : Sieve.AnalyticShape margin t q r s) :
    ⌊(X : ℝ)^q⌋₊ * ⌊(X : ℝ)^r⌋₊ * ⌊(X : ℝ)^s⌋₊ ≤ X := by
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 := zero_lt_one.trans_le hx
  have hrs : r+s ≤ 1/2-3*t/5 :=
    by linarith only [shape.third, shape.secondSpectral, shape.q_nonneg, hmargin]
  have hexp : q+r+s ≤ 1 := by linarith only [hrs, shape.short, ht, hmargin]
  have h : ((⌊(X : ℝ)^q⌋₊ : ℕ) : ℝ) * ((⌊(X : ℝ)^r⌋₊ : ℕ) : ℝ) *
      ((⌊(X : ℝ)^s⌋₊ : ℕ) : ℝ) ≤ X := calc
    _ ≤ (X : ℝ)^q * (X : ℝ)^r * (X : ℝ)^s := by
      gcongr <;> exact Nat.floor_le (by positivity)
    _ = (X : ℝ)^(q+r+s) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
    _ ≤ (X : ℝ)^(1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx hexp
    _ = _ := Real.rpow_one _
  exact_mod_cast h

theorem wide_norm_lowRect_shape (A B C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop,
      ∀ (t q r s : ℝ) (N U V : ℕ) (I : Finset ℕ) (L : ℕ) {margin : ℝ},
        41697/100000 ≤ t → t ≤ 99999997/200000000 → Sieve.AnalyticShape margin t q r s → 0 ≤ margin →
        (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
        X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
        (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) → (L : ℝ) ≤ (Real.log (X : ℝ))^C →
        ∀ (a : ℕ → ℂ) (b : ℕ → ℕ → ℂ),
          (∀ n, ‖a n‖ ≤ (n.divisors.card : ℝ)^B) →
          (∀ v w, ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B) →
          ‖∑ u ∈ oddModuli ⌊(X : ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X : ℝ)^r⌋₊,
            ∑ w ∈ oddModuli ⌊(X : ℝ)^s⌋₊,
              a u * b v w * lowRect I (Sieve.ordinary U V) (u*v*w) L‖ ≤
            K * (X : ℝ) / (Real.log (X : ℝ))^A := by
  obtain ⟨K, hK, hbnd⟩ := wide_norm_lowRect_three A B C
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hbnd] with X hX hbnd
  intro t q r s N U V I L margin _ htu hshape hmargin _ hN hNUlo hNUhi hUV hUV'
    hI hL a b ha hb
  have hx : (1 : ℝ) ≤ X := by exact_mod_cast hX
  have hN' := hN.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hx htu) (by norm_num : (0 : ℝ) ≤ 2))
  have hI' : I ⊆ Ioc N (2*N) := fun p hp => mem_Ioc.mpr (hI p hp).2
  exact hbnd N U V _ _ _ L I hN' hNUlo hNUhi hUV hUV' hI'
    (wide_shape_cutoff_product hX htu hmargin hshape) hL a b ha hb

end Chen1715.Tail

end PartTailLow

section PartTailDistribution

open Filter Finset Real Dyadic2k.RI TwinSwitch TwinSwitch.RChenDisp

namespace Chen1715.Tail

def WideRectangleDistribution : Prop :=
  ∀ u₀ : ℝ, 0 < u₀ → ∀ A B : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ (t q r s : ℝ) (N U V : ℕ) (I : Finset ℕ),
      41697/100000 ≤ t → t ≤ 99999997/200000000 → Sieve.AnalyticShape (tailSlack/2) t q r s → t + q + (tailSlack/2)/100 ≤ 9839/10000 →
      (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
      X ≤ 3*(N*U) → N*U ≤ 2*X → U ≤ V → 2*(V-U) ≤ U →
      (∀ p ∈ I, p.Prime ∧ N < p ∧ p ≤ 2*N) →
      ∀ (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ),
        (∀ n, |α n| ≤ (n.divisors.card : ℝ)^B) →
        (∀ v w, β v w ≠ 0 → ∀ p : ℕ, p.Prime → p ∣ v*w → (X : ℝ)^u₀ ≤ (p : ℝ)) →
        (∀ v w, |β v w| ≤ ((v*w).divisors.card : ℝ)^B) →
        |∑ u ∈ oddModuli ⌊(X:ℝ)^q⌋₊, ∑ v ∈ oddModuli ⌊(X:ℝ)^r⌋₊,
          ∑ w ∈ oddModuli ⌊(X:ℝ)^s⌋₊,
            α u * β v w * TwinSwitch.RChenDisp.discPrimeRect I (Sieve.ordinary U V) (u*v*w)| ≤
          C * X / (Real.log X)^A

private theorem sum_rect_combine {I J : Finset ℕ} {D₁ D₂ D₃ L : ℕ}
    (α : ℕ → ℝ) (β : ℕ → ℕ → ℝ) (C₁ C₂ : ℝ)
    (hh : ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      (α u : ℂ) * (β v w : ℂ) * highRect I J (u*v*w) L‖ ≤ C₁)
    (hl : ‖∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      (α u : ℂ) * (β v w : ℂ) * lowRect I J (u*v*w) L‖ ≤ C₂) :
    |∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      α u * β v w * discPrimeRect I J (u*v*w)| ≤ C₁+C₂ := by
  have hcoe : (↑(∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
      α u * β v w * discPrimeRect I J (u*v*w)) : ℂ) =
      (∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        (α u : ℂ) * (β v w : ℂ) * highRect I J (u*v*w) L) +
        (∑ u ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ w ∈ oddModuli D₃,
        (α u : ℂ) * (β v w : ℂ) * lowRect I J (u*v*w) L) := by
    push_cast
    simp_rw [← Finset.sum_add_distrib, ← mul_add, highRect, sub_add_cancel]
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hcoe]
  exact (norm_add_le _ _).trans (add_le_add hh hl)

 
theorem wide_rectangleDistribution_of_dyadic (h : WideDyadicHighDistribution) :
    WideRectangleDistribution := by
  intro u hu A B
  obtain ⟨C₁,hC₁,h₁⟩ := wide_high_global h u hu A B
  obtain ⟨C₂,hC₂,h₂⟩ := wide_norm_lowRect_shape A B (blockCutoffPower (A+4) B)
  refine ⟨C₁+C₂,by positivity,?_⟩
  filter_upwards [h₁,h₂] with X hh hl
  intro t q r s N U V I ht ht' hshape htq hn hn' hNU hNU' hUV hUV' hI α β hα hrough hβ
  let a (n : ℕ) : ℂ := α n
  let b (v w : ℕ) : ℂ := β v w
  have ha (n : ℕ) : ‖a n‖ ≤ (n.divisors.card : ℝ)^B := by
    simpa only [a,Complex.norm_real,Real.norm_eq_abs] using hα n
  have hb (v w : ℕ) : ‖b v w‖ ≤ ((v*w).divisors.card : ℝ)^B := by
    simpa only [b,Complex.norm_real,Real.norm_eq_abs] using hβ v w
  have hR (v w : ℕ) (hv : b v w ≠ 0) : ∀ p : ℕ, p.Prime → p ∣ v*w → (X:ℝ)^u ≤ (p:ℝ) :=
    hrough v w (fun hz => hv (by simp [b,hz]))
  have hL : (blockCutoff X (A+4) B : ℝ) ≤ (log (X:ℝ))^(blockCutoffPower (A+4) B) :=
    Nat.floor_le (pow_nonneg (Real.log_natCast_nonneg X) _)
  have hmargin : 0 ≤ tailSlack/2 := by unfold tailSlack; positivity
  have hJ : Sieve.ordinary U V ⊆ Icc U (2*U) := by
    intro j hj
    have hj := mem_Ioc.mp (mem_filter.mp hj).1
    exact mem_Icc.mpr ⟨hj.1.le, by omega⟩
  have hhigh := hh t q r s N U I (Sieve.ordinary U V)
    ht ht' hshape htq hn hn' hNU hNU' hJ hI a b ha hb hR
  have hlow := hl t q r s N U V I (blockCutoff X (A+4) B)
    ht ht' hshape hmargin hn hn' hNU hNU' hUV hUV' hI hL a b ha hb
  refine (sum_rect_combine α β _ _ hhigh hlow).trans_eq ?_
  rw [add_mul, add_div]

theorem wideRectangleDistribution : WideRectangleDistribution :=
  wide_rectangleDistribution_of_dyadic
    (wide_dyadicHighDistribution TwinSwitch.RChenETwo.spectralInput)

end Chen1715.Tail

end PartTailDistribution
