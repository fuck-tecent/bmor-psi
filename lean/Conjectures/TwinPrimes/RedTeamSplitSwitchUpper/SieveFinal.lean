import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveRemainder
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveNormShape
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.SieveMainCost

section PartSieveGrowth

open Finset Filter Dyadic2k.RI
open scoped BigOperators

namespace TwinSwitch.Sieve

/- The grid polynomial bound is adapted from the public WeakChen RosserCost module. -/
private theorem rosserGridModulus_le {N : ℕ} (hN : 0 < N) (r : ℕ) :
    rosserGridModulus N r ≤ (6 * (r + 4)) ^ 3 * N ^ 3 := by
  let R := r + 4
  let X := R * N
  have hRX : R ≤ X := Nat.le_mul_of_pos_right _ hN
  have hNX : N ≤ X := Nat.le_mul_of_pos_left _ (by dsimp only [R]; omega)
  have hX : 1 ≤ X := by omega
  have hU : rosserGridScale N r ≤ 2 * X := by
    change R * (N + 1) ≤ 2 * X
    rw [Nat.mul_add_one]
    change X + R ≤ 2 * X
    omega
  have huN := Nat.mul_le_mul hU hNX
  have hx2 : X ≤ X ^ 2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ hX
  have hmid : 3 * (rosserGridScale N r * N + 1) + 2 * N + 1 ≤ 12 * X ^ 2 := by
    nlinarith only [huN, hNX, hx2, hX]
  have hq := Nat.mul_le_mul hRX hmid
  have hx3 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hX
  change R * (3 * (rosserGridScale N r * N + 1) + 2 * N + 1) + 2 ≤ (6 * R) ^ 3 * N ^ 3
  rw [show (6 * R) ^ 3 * N ^ 3 = 216 * X ^ 3 by dsimp only [X]; ring]
  nlinarith only [hq, hx3]


private theorem rosser_cost_logarithm (r : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
    rosserExpansionCost X r ≤ C * (1 + Real.log (X:ℝ)) ^ ((r + 1)^2) := by
  let M : ℝ := ((6 * (r + 4) : ℕ) : ℝ)^3
  let F := 3 + 2 * Real.log M + 6
  let G := 1 + (Real.log 2)⁻¹
  let m := Fintype.card (RosserRow r)
  have hM : 1 ≤ M := one_le_pow₀ (by exact_mod_cast (show 1 ≤ (6*(r+4) : ℕ) by omega))
  have hMl := Real.log_nonneg hM
  have h2l : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hF : 0 ≤ F := by dsimp [F]; linarith
  have hG : 0 ≤ G := by dsimp [G]; positivity
  refine ⟨4 * G^r * F^m, by positivity, ?_⟩
  intro X hX
  have hX' : 1 < (X:ℝ) := by exact_mod_cast (show 1 < X by omega)
  have hXlog := Real.log_pos hX'
  have hgrid : (rosserGridModulus X r : ℝ) ≤ M * (X:ℝ)^3 := by
    dsimp [M]
    exact_mod_cast rosserGridModulus_le (by omega : 0<X) r
  have hgridlog := Real.log_le_log (by exact_mod_cast NeZero.pos (rosserGridModulus X r)) hgrid
  rw [Real.log_mul (by linarith : M ≠ 0) (by positivity), Real.log_pow (X:ℝ) 3] at hgridlog
  norm_num only [Nat.cast_ofNat] at hgridlog
  have hbox : 3 + 2 * Real.log (rosserGridModulus X r : ℝ) ≤ F * (1 + Real.log (X:ℝ)) := by
    dsimp [F]
    nlinarith [mul_nonneg hMl hXlog.le]
  have hpow := Nat.pow_log_le_self 2 (by omega : X ≠ 0)
  have hln := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 X)
    (by exact_mod_cast hpow : (2:ℝ)^Nat.log 2 X ≤ (X:ℝ))
  rw [Real.log_pow] at hln
  have hnatlog : (Nat.log 2 X : ℝ) ≤ Real.log (X:ℝ) / Real.log 2 := (le_div_iff₀ h2l).mpr hln
  have hlen : ((Nat.log 2 X + 1 : ℕ):ℝ) ≤ G * (1 + Real.log (X:ℝ)) := by
    push_cast
    dsimp [G]
    rw [div_eq_mul_inv] at hnatlog
    nlinarith [inv_nonneg.mpr h2l.le]
  have hcard : r+m = (r+1)^2 := by
    simp only [m,Fintype.card_sum,Fintype.card_prod,Fintype.card_unit,Fintype.card_fin]
    ring
  unfold rosserExpansionCost
  calc
    _ ≤ (G * (1 + Real.log (X:ℝ))) ^ r * (4 * (F * (1 + Real.log (X:ℝ))) ^ m) := by
      have h₀ : 0 ≤ (3 + 2 * Real.log (rosserGridModulus X r : ℝ)) := by
        linarith [Real.log_natCast_nonneg (rosserGridModulus X r)]
      apply mul_le_mul (pow_le_pow_left₀ (by positivity) hlen _)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ hbox _) (by norm_num)) (by positivity)
      positivity
    _ = _ := by rw [← hcard, pow_add, mul_pow, mul_pow]; ring

private theorem rosser_total_logarithm (R : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
    (∑ r : Fin (R+1), rosserExpansionCost X r.val) ≤ C * (1 + Real.log (X:ℝ)) ^ ((R+1)^2) := by
  classical
  choose C hC hbound using rosser_cost_logarithm
  refine ⟨∑ r : Fin (R+1), C r.val, Finset.sum_nonneg fun r _ => hC r.val, ?_⟩
  intro X hX
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro r _
  apply (hbound r.val X hX).trans
  apply mul_le_mul_of_nonneg_left _ (hC r.val)
  apply pow_le_pow_right₀ (by linarith [Real.log_natCast_nonneg X])
  exact Nat.pow_le_pow_left (by have := r.isLt; omega) _

/-- Extra logarithm powers in Type II absorb the entire signed box cost. -/
theorem cost_absorbed (R : ℕ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℕ in atTop,
    (∑ r : Fin (R+1), rosserExpansionCost X r.val) *
      (C * X / (Real.log X)^((R+1)^2+5)) ≤ X / (Real.log X)^4 := by
  obtain ⟨K, hK, hbound⟩ := rosser_total_logarithm R
  let m := (R+1)^2
  have hlog : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop (2:ℕ), hlog.eventually_ge_atTop (max 1 (K*C*2^m))] with X hX hX'
  let L := Real.log (X:ℝ)
  have hL : 1 ≤ L := (le_max_left _ _).trans hX'
  have hL0 : 0 < L := by linarith
  have ht := (le_max_right 1 (K*C*2^m)).trans hX'
  have hgrowth : (∑ r : Fin (R+1), rosserExpansionCost X r.val) * C ≤ L ^ (m+1) := by
    calc
      _ ≤ (K * (1+L)^m) * C := mul_le_mul_of_nonneg_right (hbound X hX) hC
      _ ≤ (K * (2*L)^m) * C := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity : 0 ≤ 1+L) (by linarith : 1+L ≤ 2*L) _) hK) hC
      _ = (K*C*2^m) * L^m := by rw [mul_pow]; ring
      _ ≤ L^(m+1) := by rw [pow_succ, mul_comm (L^m) L]; exact mul_le_mul_of_nonneg_right ht (by positivity)
  change (∑ r : Fin (R+1), rosserExpansionCost X r.val) * (C * X / L^(m+5)) ≤ X / L^4
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = ((∑ r : Fin (R+1), rosserExpansionCost X r.val) * C) * (X:ℝ) * L^4 := by ring
    _ ≤ L^(m+1) * (X:ℝ) * L^4 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgrowth (Nat.cast_nonneg _)) (by positivity)
    _ = _ := by rw [show m+5 = (m+1)+4 by omega, pow_add]; ring

end TwinSwitch.Sieve

end PartSieveGrowth

section PartSieveNormalization

open Finset Real Filter Topology ChenCore Dyadic2k.RI BuchstabSwitching

namespace TwinSwitch.Sieve
noncomputable section

private def costRatio (i : Fin 160) := buchstabF cBuchstab 2 * (1 + charge i)

private theorem costRatio_eq (i : Fin 160) :
    costRatio i = exp eulerMascheroniConstant * (1 + charge i) := by
  rw [costRatio, buchstabF_on_zero_three cBuchstab (by norm_num : (0:ℝ) < 2)
    (by norm_num), cBuchstab]
  ring

private theorem choose_slack (i : Fin 160) {η : ℝ} (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ᶠ X : ℕ in atTop,
      exp e * (costRatio i + e) * sieveV chenG (siftPrimes 2 1 ((X : ℝ)^(theta i/2))) ≤
        (rate i + η) * twinConst / log X := by
  let L := 2 * twinConst * exp (-eulerMascheroniConstant)
  let g := fun e : ℝ => exp e * (costRatio i + e) * L
  have hg : ContinuousAt g 0 :=
    (continuous_exp.continuousAt.mul (continuousAt_const.add (continuousAt_id' (0:ℝ)))).mul continuousAt_const
  have h0 : g 0 = rate i * twinConst * (theta i/2) := by
    unfold g L rate
    rw [exp_zero, costRatio_eq, exp_neg]
    have ht := (bin_geometry i).theta_pos
    have he := exp_pos eulerMascheroniConstant
    field_simp
    ring
  have hgap : g 0 < (rate i + η) * twinConst * (theta i/2) := by
    have ht := (bin_geometry i).theta_pos
    have hc := twinConst_pos
    rw [h0]
    gcongr
    exact lt_add_of_pos_right _ hη
  have he := (hg.continuousWithinAt (s := Set.Ioi (0 : ℝ))).tendsto.eventually
    (eventually_lt_nhds hgap)
  obtain ⟨e, he, hg'⟩ := (eventually_mem_nhdsWithin.and he).exists
  refine ⟨e, he, ?_⟩
  have ht := half_pos (bin_geometry i).theta_pos
  have hv := (chen_sieveV_log_tendsto.comp
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop)).const_mul (exp e * (costRatio i + e))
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

private theorem splitPrimes {i : Fin 160} {X : ℕ} {u : ℝ}
    (hX : 1 < (X : ℝ)) (hu : u ≤ theta i/2) :
    let Q := oddCoprimePrimesUpTo 2 (smallThreshold X u)
    let P := sieveLarge i X u
    Disjoint Q P ∧
    (∏ p ∈ Q, (1 - 1 / ((p : ℝ) - 1))) = sieveV chenG Q ∧
    sieveV chenG Q * sieveV chenG P = sieveV chenG (siftPrimes 2 1 ((X : ℝ)^(theta i/2))) := by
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
  have heq : Q ∪ P = siftPrimes 2 1 ((X : ℝ)^(theta i/2)) := by
    ext p
    rw [mem_union, hQ]
    simp only [P, sieveLarge, largePrimes, siftPrimes, mem_filter, mem_range, Nat.lt_ceil, mul_one]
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

private theorem actual_eq (i : Fin 160) {X : ℕ} (hX : 1 < (X : ℝ)) (u : ℝ) :
    let P := sieveLarge i X u
    trimmedWPlus chenG (sieveLevel i X) (actualCut i X) P =
      mainWeight i (sieveLevel i X) ((X : ℝ)^stop i) P := by
  intro P
  unfold actualCut mainWeight
  by_cases hi : i.val < 80
  · rw [ite_eq_left hi,ite_eq_left hi]
  rw [ite_eq_right hi,ite_eq_right hi]
  have hθ : theta i/2 ≤ 1 := by
    have h1 := (bin_geometry i).hi_le
    rw [binHi] at h1
    unfold theta base
    rw [(bin_geometry i).upgrade_eq_zero (Nat.le_of_not_gt hi)]
    linarith
  have hZ := (rpow_le_rpow_of_exponent_le hX.le hθ).trans (rpow_one _).le
  apply sub_eq_zero.mp
  rw [trimmedWPlus_sub_WPlus chenG (sieveLevel i X) ((X:ℝ)+1) P (fun _ hp => (Cost.large_spec hp).1.pos) (by positivity)]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => sum_eq_zero ?_
  intro r hr
  have hrX := (Cost.large_spec (mem_filter.mp hr).1).2.2.trans_le hZ
  rw [ite_eq_right (fun h => (show ¬ (X : ℝ)+1 ≤ r by linarith) h.1)]

private theorem combined_price {i : Fin 160} {X U : ℕ} {u e η : ℝ}
    {seed : ArithmeticFunction ℝ} (hX : 1 < (X : ℝ)) (hu : u ≤ theta i/2)
    (he : 0 < e) (hD : 2 ≤ sieveLevel i X)
    (hrange : ∀ n, ¬ (Odd n ∧ n ≤ U) → seed n = 0)
    (hsupport : HasPrimeSupport (oddCoprimePrimesUpTo 2 (smallThreshold X u)) seed)
    (hseed : let V := ∏ p ∈ oddCoprimePrimesUpTo 2 (smallThreshold X u), (1 - 1 / ((p : ℝ) - 1))
             V ≤ oddTotientMass U seed ∧ oddTotientMass U seed ≤ V * exp e)
    (hw : mainWeight i (sieveLevel i X) ((X : ℝ)^stop i) (sieveLarge i X u) ≤
      (costRatio i + e) * sieveV chenG (sieveLarge i X u))
    (hv : exp e * (costRatio i + e) * sieveV chenG (siftPrimes 2 1 ((X : ℝ)^(theta i/2))) ≤
        (rate i + η) * twinConst / log X) :
    oddTotientMass (U * sieveLevel i X) (fullWeight i X u seed) ≤
      (rate i + η) * twinConst / log X := by
  let Q := oddCoprimePrimesUpTo 2 (smallThreshold X u)
  let P := sieveLarge i X u
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 2 < p :=
    ⟨(Cost.large_spec hp).1,(Cost.large_spec hp).2.1⟩
  obtain ⟨hdis,hq,hprod⟩ := splitPrimes hX hu
  dsimp only at hseed
  rw [hq] at hseed
  have hseed0 := (Cost.V_pos Q).le.trans hseed.1
  rw [fullWeight, complete_mass hP hdis hD hsupport hrange, actual_eq i hX u]
  refine le_trans ?_ hv
  rw [← hprod]
  have hn : 0 ≤ (costRatio i + e) * sieveV chenG P := by
    rw [costRatio_eq]
    have hc := (bin_geometry i).charge_nonneg
    exact mul_nonneg (by positivity) (Cost.V_pos _).le
  refine (mul_le_mul_of_nonneg_left hw hseed0).trans
    ((mul_le_mul_of_nonneg_right hseed.2 hn).trans ?_)
  dsimp only [Q,P]
  exact le_of_eq (by ring)

/-- The strict small-prime cut and the inclusive large-prime cut partition the full density. -/
theorem normalization : Normalization := by
  intro i η hη u₁ hu₁
  obtain ⟨e, he, hv⟩ := choose_slack i hη
  obtain ⟨u₀, hu₀, hm⟩ := mainCost i e he
  obtain ⟨M, hM, hseed⟩ := exists_smallPrime_coprime_sieve_weights e he
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have ht := (bin_geometry i).theta_pos
  have hslack : 0 < binSlack := by unfold binSlack; norm_num
  obtain ⟨u, hu, hcap⟩ := exists_between
    (show 0 < min (min u₁ u₀) (min (theta i/2) (binSlack/100/M)) by positivity)
  obtain ⟨⟨hu₁',hu₀'⟩,huθ,huM⟩ := (show (u < u₁ ∧ u < u₀) ∧
    u < theta i/2 ∧ u < binSlack/100/M from by simpa only [lt_min_iff] using hcap)
  have hMu : (M : ℝ) * u < binSlack/100 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hM').mp huM
  refine ⟨M,u,hM,hu,hu₁',hMu,?_⟩
  filter_upwards [hv, hm u ⟨hu,hu₀'⟩,
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (1:ℝ)),
    ((tendsto_rpow_atTop hu).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop (2:ℝ)),
    ((tendsto_rpow_atTop ht).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2:ℝ))] with X hvX hw hX huX hD
  change 1 < (X : ℝ) at hX
  change 2 < (X : ℝ)^u at huX
  change 2 ≤ (X : ℝ)^theta i at hD
  have hD' : 2 ≤ sieveLevel i X := Nat.le_floor (by simpa using hD)
  have hzt := threshold_iff (u := u) (M := M) hX
  have hz : 2 ≤ smallThreshold X u := (hzt.1 _).mpr (by simpa using huX)
  obtain ⟨_, seed,hr,hb,hs,_,hp,_,hupper,hlower,_⟩ := hseed 2 _ _ hz hzt.2
  have hr' := fun n h => (hr n h).2
  have hs' : HasPrimeSupport (oddCoprimePrimesUpTo 2 (smallThreshold X u)) seed := by
    intro n hn p hnp
    exact by_contra fun h => hn (hs n p hnp h).2
  refine ⟨seed,hr',fun n => (hb n).2,hs',fun m h => (hp m h).2,?_⟩
  exact combined_price hX huθ.le he hD' hr' hs' ⟨hlower,hupper⟩ hw hvX

end
end TwinSwitch.Sieve

end PartSieveNormalization

section PartSieveFinal

open Finset Filter Real ChenCore Dyadic2k.RI
open scoped BigOperators

namespace TwinSwitch.Sieve

private theorem theta_lt (i : Fin 160) : theta i < 62/100 := by
  have h₀ : 0 ≤ (i.val : ℝ) := Nat.cast_nonneg _
  have h₁ : (i.val : ℝ) ≤ 159 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  by_cases h : i.val < 80
  · simp only [theta, base, upgrade, ite_eq_left h, binLo]
    linarith
  · simp only [theta, base, upgrade, ite_eq_right h, binLo]
    linarith

private theorem small_mem {X : ℕ} {u : ℝ} (hX : 1 < (X : ℝ)) {p : ℕ}
    (hp : p ∈ oddCoprimePrimesUpTo 2 (smallThreshold X u)) :
    p.Prime ∧ (p : ℝ) < (X : ℝ)^u := by
  simp only [oddCoprimePrimesUpTo, oddPrimesUpTo, mem_filter, mem_range, Nat.lt_succ_iff] at hp
  refine ⟨hp.1.2.1, Nat.lt_ceil.mp ?_⟩
  have hc : 0 < ⌈(X : ℝ)^u⌉₊ := Nat.ceil_pos.mpr (rpow_pos_of_pos (by linarith) _)
  have h := hp.1.1
  unfold smallThreshold at h
  omega

private theorem large_mem {i : Fin 160} {X : ℕ} {u : ℝ} {p : ℕ}
    (hp : p ∈ sieveLarge i X u) :
    p.Prime ∧ 2 < p ∧ (X : ℝ)^u ≤ (p : ℝ) ∧ (p : ℝ) < (X : ℝ)^(theta i/2) := by
  simp only [sieveLarge, largePrimes, siftPrimes, mem_filter, mem_range, Nat.lt_ceil, mul_one] at hp
  exact ⟨hp.1.2.1, hp.1.2.2.1, hp.2, hp.1.1⟩

private theorem mul_prime_support {P Q : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : HasPrimeSupport P f) (hg : HasPrimeSupport Q g) :
    HasPrimeSupport (P ∪ Q) (f*g) := by
  intro n hn p hp
  obtain ⟨hp, hpn, h0⟩ := Nat.mem_primeFactors.mp hp
  rw [ArithmeticFunction.mul_apply] at hn
  obtain ⟨⟨a,b⟩, hab, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have he : a*b = n := (Nat.mem_divisorsAntidiagonal.mp hab).1
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hz
  rw [← he] at hpn
  rcases hp.dvd_mul.mp hpn with hpa | hpb
  · exact mem_union_left _ (hf a ha (Nat.mem_primeFactors.mpr ⟨hp,hpa,fun h => ha (by simp [h])⟩))
  · exact mem_union_right _ (hg b hb (Nat.mem_primeFactors.mpr ⟨hp,hpb,fun h => hb (by simp [h])⟩))

private theorem sift_domain {I J P : Finset ℕ} {X : ℕ} {D : ℕ} {w : ArithmeticFunction ℝ}
    (hP : ∀ p ∈ P, (p : ℝ) < (X : ℝ)^(31/100:ℝ))
    (hI : ∀ r ∈ I, r.Prime ∧ (X : ℝ)^(31/100:ℝ) < r)
    (hJ : ∀ q ∈ J, q.Prime ∧ (X : ℝ)^(31/100:ℝ) < q)
    (hw : HasPrimeSupport P w) :
    ∀ r ∈ I, ∀ q ∈ J, 2 < r*q ∧
      (∀ p ∈ P, p < r*q - 2) ∧ ∀ d ∈ oddModuli D, w d ≠ 0 → Nat.Coprime (r*q) d := by
  intro r hr q hq
  obtain ⟨hr₀, hr₁⟩ := hI r hr
  obtain ⟨hq₀, hq₁⟩ := hJ q hq
  have hr₂ := hr₀.two_le
  have hq₂ := hq₀.two_le
  have hmul := Nat.mul_le_mul_left r hq₂
  constructor
  · omega
  constructor
  · intro p hp
    have hp' : p < r := by exact_mod_cast (hP p hp).trans hr₁
    omega
  · intro d _ hd
    apply Nat.coprime_of_dvd
    intro p hp hpd hdd
    have hp' := hP p (hw d hd (Nat.mem_primeFactors.mpr ⟨hp,hdd,fun h => hd (by simp [h])⟩))
    rcases hp.dvd_mul.mp hpd with h | h
    · rw [(Nat.prime_dvd_prime_iff_eq hp hr₀).mp h] at hp'
      exact (not_lt_of_ge hr₁.le) hp'
    · rw [(Nat.prime_dvd_prime_iff_eq hp hq₀).mp h] at hp'
      exact (not_lt_of_ge hq₁.le) hp'

private theorem eventually_rectangle_large : ∀ᶠ X : ℕ in atTop, ∀ (t : ℝ) (N U : ℕ),
    9/20 ≤ t → t ≤ 49/100 → (X : ℝ)^t/2 ≤ N → (N : ℝ) ≤ 2*(X : ℝ)^t →
    X ≤ 3*(N*U) → (X : ℝ)^(31/100:ℝ) < N ∧ (X : ℝ)^(31/100:ℝ) < U := by
  have hr (a : ℝ) (ha : 0 < a) : Tendsto (fun X : ℕ => (X : ℝ)^a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ),
    (hr (14/100) (by norm_num)).eventually_gt_atTop (2:ℝ),
    (hr (20/100) (by norm_num)).eventually_gt_atTop (6:ℝ)] with X hX h₂ h₆
  intro t N U htlo hthi hNlo hNhi hNU
  have hX₀ : 1 < (X:ℝ) := by exact_mod_cast hX
  have hXpos : 0 < (X:ℝ) := by linarith
  have hp : 0 < (X:ℝ)^(31/100:ℝ) := rpow_pos_of_pos hXpos _
  have hN : (X:ℝ)^(9/20:ℝ)/2 ≤ (N:ℝ) :=
    (div_le_div_of_nonneg_right (rpow_le_rpow_of_exponent_le hX₀.le htlo) (by norm_num)).trans hNlo
  have hN' : (N:ℝ) ≤ 2*(X:ℝ)^(49/100:ℝ) :=
    hNhi.trans (mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hX₀.le hthi) (by norm_num))
  have hl : (X:ℝ)^(9/20:ℝ) = (X:ℝ)^(14/100:ℝ) * (X:ℝ)^(31/100:ℝ) := by
    rw [← rpow_add hXpos]; norm_num
  have hu : (X:ℝ)^(51/100:ℝ) = (X:ℝ)^(20/100:ℝ) * (X:ℝ)^(31/100:ℝ) := by
    rw [← rpow_add hXpos]; norm_num
  have hU : (X:ℝ)^(51/100:ℝ) ≤ 6*(U:ℝ) := by
    have hNU' : (X:ℝ) ≤ 3*((N:ℝ)*(U:ℝ)) := by exact_mod_cast hNU
    have he : (X:ℝ)^(51/100:ℝ)*(X:ℝ)^(49/100:ℝ) = X := by
      rw [← rpow_add hXpos, show (51/100:ℝ)+49/100=1 by norm_num, rpow_one]
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos hXpos (49/100))
    rw [he]
    nlinarith only [hNU', mul_le_mul_of_nonneg_right hN' (Nat.cast_nonneg U)]
  exact ⟨by rw [hl] at hN; nlinarith only [hN, mul_lt_mul_of_pos_right h₂ hp],
    by rw [hu] at hU; nlinarith only [hU, mul_lt_mul_of_pos_right h₆ hp]⟩

private theorem seed_bound {M : ℕ} {u : ℝ} (hu : 0 < u)
    (hMu : (M : ℝ)*u < binSlack/100) (R : ℕ) :
    ∀ᶠ X : ℕ in atTop, 1 ≤ seedLevel X M u ∧
      ((seedLevel X M u * 2^R : ℕ) : ℝ) ≤ (X:ℝ)^(binSlack/100) := by
  have hgap : 0 < binSlack/100 - (M:ℝ)*u := sub_pos.mpr hMu
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^(binSlack/100-(M:ℝ)*u)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (1:ℕ), ht.eventually_ge_atTop ((2:ℝ)^R)] with X hX hX'
  have hX₁ : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hX₀ : 0 < (X:ℝ) := by linarith
  refine ⟨Nat.le_floor (one_le_rpow hX₁ (mul_nonneg (Nat.cast_nonneg M) hu.le)), ?_⟩
  push_cast
  calc
    _ ≤ (X:ℝ)^((M:ℝ)*u) * (2:ℝ)^R :=
      mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)
    _ ≤ (X:ℝ)^((M:ℝ)*u) * (X:ℝ)^(binSlack/100-(M:ℝ)*u) :=
      mul_le_mul_of_nonneg_left hX' (by positivity)
    _ = _ := by rw [← rpow_add hX₀, add_sub_cancel]

private theorem level_bound (i : Fin 160) :
    ∀ᶠ X : ℕ in atTop, 2 ≤ sieveLevel i X := by
  have ht : Tendsto (fun X : ℕ => (X:ℝ)^theta i) atTop atTop :=
    (tendsto_rpow_atTop (bin_geometry i).theta_pos).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (2:ℝ)] with X hx
  exact Nat.le_floor hx

/-- Distribution uniform in the marked short-prime set supplies the sifted rectangle bound. -/
theorem rectUpper_of_distribution (h : RectangleDistribution) : RectUpper := by
  intro i η hη
  have hθ := (bin_geometry i).theta_pos
  obtain ⟨M,u,_,hu,hu',hMu,hmass⟩ :=
    normalization i η hη (theta i/4) (by positivity)
  let R := ⌈1/u⌉₊
  obtain ⟨C,hC,hdis⟩ := h u hu ((R+1)^2+5) (2*(R+1))
  filter_upwards [hmass, hdis, seed_bound hu hMu R, level_bound i,
    cost_absorbed R C hC.le, eventually_rectangle_large, eventually_gt_atTop (1:ℕ)] with
    X hm hdist hseedS hgran hcost hlarge hX
  intro t N U V I htlo hthi hNlo hNhi hNU hNU' hUV hUV' hI
  obtain ⟨seed,hS,hS₁,hS₂,hS₃,hS₄⟩ := hm
  let P := sieveLarge i X u
  let Q := oddCoprimePrimesUpTo 2 (smallThreshold X u)
  let D := sieveLevel i X
  let W := seedLevel X M u
  let cut := actualCut i X
  let E := TwinSwitch.Disp.discPrimeRect I (ordinary U V)
  have hX₁ : 1 < (X:ℝ) := by exact_mod_cast hX
  have hX₀ : 0 < (X:ℝ) := by linarith
  have ht₀ := (bin_geometry i).lo_ge.trans htlo
  have ht₁ := hthi.trans (bin_geometry i).hi_le
  obtain ⟨hNG,hUG⟩ := hlarge t N U ht₀ ht₁ hNlo hNhi hNU
  have hDa : (D:ℝ) ≤ (X:ℝ)^theta i := Nat.floor_le (by positivity)
  have hDX : D ≤ X := by
    exact_mod_cast hDa.trans ((rpow_le_rpow_of_exponent_le hX₁.le (by linarith [theta_lt i] : theta i ≤ 1)).trans_eq (rpow_one _))
  have hcut : 0 < cut := by unfold cut actualCut; split <;> positivity
  have hcut' (hi : i.val < 80) : cut ≤ (X:ℝ)^stop i := by simp [cut, actualCut, hi]
  have hp' (p : ℕ) (hp : p ∈ P) := large_mem hp
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ 2 < p := ⟨(hp' p h).1,(hp' p h).2.1⟩
  have hQ (p : ℕ) (h : p ∈ Q) := small_mem hX₁ h
  have hPQ : Disjoint Q P := Finset.disjoint_left.mpr fun p hq hp =>
    (not_le.mpr (hQ p hq).2) (hp' p hp).2.2.1
  have hquant (p : ℕ) (hp₀ : p ∈ Q ∪ P) : p.Prime ∧ (p:ℝ) < (X:ℝ)^(31/100:ℝ) := by
    have ht' : theta i/2 ≤ (31/100:ℝ) := by linarith [theta_lt i]
    rcases mem_union.mp hp₀ with hq | hp₁
    · exact ⟨(hQ p hq).1, (hQ p hq).2.trans_le (rpow_le_rpow_of_exponent_le hX₁.le (by linarith))⟩
    · exact ⟨(hp p hp₁).1, (hp' p hp₁).2.2.2.trans_le (rpow_le_rpow_of_exponent_le hX₁.le ht')⟩
  have hweight : HasPrimeSupport (Q ∪ P) (fullWeight i X u seed) :=
    mul_prime_support hS₂ (pruned_hasPrimeSupport P D cut (fun p h => (hp p h).1))
  have hsupp (d : ℕ) (hd : d ∉ oddModuli (W*D)) : fullWeight i X u seed d = 0 := by
    have hd' : ¬ (Odd d ∧ d ≤ W*D) := by
      intro ⟨ho,hl⟩
      have h0 : 1 ≤ d := by
        by_contra! h
        have he : d = 0 := by omega
        simp [he] at ho
      exact hd (mem_filter.mpr ⟨mem_Icc.mpr ⟨h0,hl⟩,ho⟩)
    exact (presievedRosser_support seed seed (prunedArithmetic P D cut) (prunedArithmetic P D cut)
      le_rfl hS hS (pruned_range P D cut hp) (pruned_range P D cut hp) d hd').2
  have hcount := count_from_weight (I := I) (J := ordinary U V)
    (fun p hp => (hquant p hp).1)
    (sift_domain (fun p hp => (hquant p hp).2)
      (fun r hr => ⟨(hI r hr).1, hNG.trans (by exact_mod_cast (hI r hr).2.1)⟩)
      (fun q hq => ⟨(mem_filter.mp hq).2, hUG.trans (by exact_mod_cast (mem_Ioc.mp (mem_filter.mp hq).1).1)⟩)
      hweight) hsupp
    (fun m hm => complete_pointwise (fun p hp₀ => (hp p hp₀).1) hPQ hgran hcut hS₂ hS₃ hm)
  have herr : 0 ≤ C*X/(log X)^((R+1)^2+5) := by positivity
  have hPₓ (p : ℕ) (h : p ∈ P) : p.Prime ∧ p ≤ X ∧ (X:ℝ)^u ≤ (p:ℝ) := by
    have hpx := hp' p h
    refine ⟨hpx.1, ?_, hpx.2.2.1⟩
    exact_mod_cast hpx.2.2.2.le.trans
      ((rpow_le_rpow_of_exponent_le hX₁.le (by linarith [theta_lt i] : theta i/2 ≤ 1)).trans_eq (rpow_one _))
  have hb := bound_pruned_remainder (J := 0) hX hgran hDX hu (le_rfl : ⌈1/u⌉₊ ≤ R)
    hDa htlo hthi hPₓ hcut hcut' hseedS.2 hseedS.1 seed
    (fun n hn => hS n (fun h => (not_le_of_gt hn) h.2)) (fun n => by simpa using hS₁ n)
    E _ herr (fun q r s hshape => by
      simpa only [Nat.zero_add, E, R] using
        hdist t q r s N U V I ht₀ ht₁ hshape hNlo hNhi hNU hNU' hUV hUV' hI)
  apply hcount.trans
  exact add_le_add (mul_le_mul_of_nonneg_left hS₄ (Nat.cast_nonneg _))
    ((le_abs_self _).trans (hb.trans hcost))

end TwinSwitch.Sieve

end PartSieveFinal
