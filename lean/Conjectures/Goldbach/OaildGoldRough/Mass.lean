import Conjectures.Goldbach.OaildGoldRough.Weights

/- SPDX-License-Identifier: Apache-2.0
Adapted from Goldbach-Proofs, FouvryIwaniec1983GoldbachUpperBound34over9
and logtrusoul's Dyadic2kLitHighModulusGhClosure and Dyadic2kLitRiNarrowStripSieve.
The residue is L and the summation endpoint may be smaller. -/

noncomputable section
namespace OaildInterior
open Finset Filter FIGold Goldbach.Dyadic2k.HighModulus

open Dyadic2k.RI
open Dyadic2k.P3star (twinConstant twinConstant_pos)
open MathlibNt.SieveTheory
open MathlibNt.SieveTheory.SuzukiFiniteContinuousLayers
open MathlibNt.SieveTheory.SwitchingPrinciple
open MathlibNt.SieveTheory.SwitchingPrinciple.SuzukiLemma144KappaOne
open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne
open scoped Topology

def ratio : ℝ := 20001/10000
def gain : ℝ := suzukiContinuousLowerFactor ratio / 2
def loss : ℝ := |suzukiContinuousUpperFactor 2| + 1
def mainConst : ℝ := Real.exp (-Real.eulerMascheroniConstant) * twinConstant

lemma mainConst_pos : 0 < mainConst := mul_pos (Real.exp_pos _) twinConstant_pos

/- First interval computation as in wcwishson's OaildTwinRough.Density. -/
lemma gain_pos : 0 < gain := by
  unfold gain suzukiContinuousLowerFactor suzukiContinuousLowerTail
  rw [one_sub_suzukiProposition118SourceTMinus_eq_lowerSieveFactorFirstInterval
      jr1965Section13HatSourceContract (by norm_num [ratio]) (by norm_num [ratio]),
    suzukiLowerSieveFactorFirstInterval_eq_log (by norm_num [ratio]) (by norm_num [ratio]),
    rosserSieveAmplitude_eq]
  have hL : 0 < Real.log (ratio - 1) := Real.log_pos (by norm_num [ratio])
  have hr : 0 < ratio := by norm_num [ratio]
  positivity

lemma loss_pos : 0 < loss := by unfold loss; positivity

lemma margin : ∃ e : ℝ, 0 < e ∧ (Real.exp e - (1 - e * Real.exp e)) * loss ≤ gain / 2 := by
  have h : Continuous (fun x : ℝ => (Real.exp x - (1 - x * Real.exp x)) * loss) := by fun_prop
  have h0 : (Real.exp 0 - (1 - 0 * Real.exp 0)) * loss < gain / 2 := by
    simpa using half_pos gain_pos
  have ht := (h.continuousAt (x := 0)).continuousWithinAt (s := Set.Ioi 0)
  exact ((eventually_mem_nhdsWithin).and
    (ht.eventually (gt_mem_nhds h0))).exists.imp (fun _ hx => ⟨hx.1,le_of_lt hx.2⟩)

lemma cut :
    ∀ᶠ H : ℕ in atTop, upperZ H < ⌈(upperD H : ℝ) ^ (1 / ratio)⌉₊ ∧
      upperZ H < ⌈(upperD H : ℝ) ^ ((1:ℝ) / 2)⌉₊ ∧ upperZ H ^ 2 ≤ upperD H := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/100000)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_ge_atTop 3, eventually_ge_atTop 2] with H hh hn
  have hp : (1:ℝ) < H := by exact_mod_cast hn
  have hx := zero_lt_one.trans hp
  change 3 ≤ (H:ℝ)^(1/100000:ℝ) at hh
  have low : (H:ℝ)^(52989/100000:ℝ) ≤ (upperD H:ℝ) := by
    have hf := Nat.lt_floor_add_one ((H:ℝ)^(5299/10000:ℝ))
    change (H:ℝ)^(5299/10000:ℝ) < (upperD H:ℝ)+1 at hf
    have h1 := Real.one_le_rpow hp.le (by norm_num : (0:ℝ) ≤ 52989/100000)
    have h2 := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ (H:ℝ)^(52989/100000:ℝ))
    rw [← Real.rpow_add hx,show (52989/100000:ℝ)+1/100000=5299/10000 by norm_num] at h2
    linarith
  have high : (upperZ H:ℝ) < (H:ℝ)^(26491/100000:ℝ) := by
    have hf : (upperZ H:ℝ) < (H:ℝ)^(2649/10000:ℝ)+1 := Nat.ceil_lt_add_one (by positivity)
    have h1 := Real.one_le_rpow hp.le (by norm_num : (0:ℝ) ≤ 2649/10000)
    have h2 := mul_le_mul_of_nonneg_left hh (by linarith : 0 ≤ (H:ℝ)^(2649/10000:ℝ))
    rw [← Real.rpow_add hx,show (2649/10000:ℝ)+1/100000=26491/100000 by norm_num] at h2
    linarith
  have hu : (upperZ H:ℝ) < (upperD H:ℝ)^(1/ratio) := by
    refine high.trans_le (le_trans ?_ (Real.rpow_le_rpow (by positivity) low (by norm_num [ratio])))
    rw [← Real.rpow_mul hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num [ratio])
  have hsq : (upperZ H:ℝ)^2 ≤ (upperD H:ℝ) := by
    refine (pow_le_pow_left₀ (by positivity) high.le 2).trans (le_trans ?_ low)
    rw [← Real.rpow_mul_natCast hx.le]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (by norm_num)
  have hd := (Real.one_le_rpow hp.le (by norm_num : (0:ℝ) ≤ 52989/100000)).trans low
  exact ⟨Nat.lt_ceil.mpr hu,Nat.lt_ceil.mpr (hu.trans_le
    (Real.rpow_le_rpow_of_exponent_le hd (by norm_num [ratio]))),by exact_mod_cast hsq⟩

private theorem mass_product {η : ℝ} (hη : η < 1 / 100000)
    {H : ℕ} (hH : 1 ≤ H) :
    upperV η H * rosserDensityProduct (upperQ η H) =
      rosserDensityProduct ((oddPrimesUpTo (upperZ H)).filter fun p => ¬p ∣ H) := by
  have hle : ⌊(H : ℝ) ^ η⌋₊ ≤ upperZ H :=
    Nat.cast_le.mp ((Nat.floor_le (by positivity)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hH : (1 : ℝ) ≤ H)
        (show η ≤ 2649 / 10000 by linarith)).trans (Nat.le_ceil _)))
  have hsub : oddPrimesUpTo ⌊(H : ℝ) ^ η⌋₊ ⊆ oddPrimesUpTo (upperZ H) :=
    filter_subset_filter _ (range_mono (Nat.succ_le_succ hle))
  have hset : upperP η H ∪ upperQ η H =
      (oddPrimesUpTo (upperZ H)).filter (fun p => ¬p ∣ H) := by
    unfold upperP upperQ largeRosserPrimes
    rw [Nat.add_sub_cancel, ← filter_union, union_sdiff_of_subset hsub]
  unfold upperV rosserDensityProduct
  rw [← prod_union (upper_disjoint η H), hset]

private theorem z_top : Tendsto upperZ atTop atTop :=
  tendsto_nat_ceil_atTop.comp ((tendsto_rpow_atTop
    (by norm_num : (0 : ℝ) < 2649 / 10000)).comp tendsto_natCast_atTop_atTop)


lemma floor_mass {η : ℝ} (hη : η < 1/100000) :
    ∀ᶠ H : ℕ in atTop, mainConst ≤ Real.log H * (upperV η H * rosserDensityProduct (upperQ η H)) := by
  have hlim := goldbachEulerProduct_log_tendsto.comp z_top
  have hlt : mainConst < 2 * Real.exp (-Real.eulerMascheroniConstant) * twinConstant := by
    have := mainConst_pos
    unfold mainConst at *
    linarith
  filter_upwards [hlim.eventually (lt_mem_nhds hlt),eventually_ge_atTop 2,
    z_top.eventually_ge_atTop 1] with H h hn hz
  have hone : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hZ : upperZ H ≤ H :=
    Nat.ceil_le.mpr ((Real.rpow_le_rpow_of_exponent_le hone
      (by norm_num : (2649/10000:ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  refine (show mainConst < Real.log (upperZ H) * goldbachEulerProduct (upperZ H) from h).le.trans ?_
  rw [mass_product hη (by omega)]
  apply mul_le_mul (Real.log_le_log (by positivity) (Nat.cast_le.mpr hZ)) _
    (goldbachEulerProduct_nonneg _) (Real.log_nonneg hone)
  unfold goldbachEulerProduct rosserDensityProduct
  refine prod_le_prod_of_subset_of_le_one₀ (filter_subset _ _) ?_ ?_
  · intro p hp
    have hh : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0 < (p:ℝ)-1)).mpr (by linarith))
  · intro p hp _
    have hh : (2:ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.two_le
    exact sub_le_self _ (div_nonneg zero_le_one (by linarith))

lemma paid {v w a b c d e : ℝ} (hv : 0 ≤ v) (hw : 0 ≤ w)
    (ha : v * (1 - e * Real.exp e) ≤ a) (hb : b ≤ v * Real.exp e)
    (hv' : v ≤ b) (hab : a ≤ b) (hc : w * gain ≤ c) (hd : d ≤ w * loss)
    (he : (Real.exp e - (1 - e * Real.exp e)) * loss ≤ gain / 2) :
    v * w * (gain / 2) ≤ b*c + (a-b)*d := by
  have h1 := mul_le_mul hv' hc (mul_nonneg hw gain_pos.le) (hv.trans hv')

  have h2 := mul_le_mul_of_nonneg_left hd (sub_nonneg.mpr hab)
  have h3 := mul_le_mul_of_nonneg_right (sub_le_sub hb ha) (mul_nonneg hw loss_pos.le)
  have h4 := mul_le_mul_of_nonneg_left he (mul_nonneg hv hw)
  linarith only [h1,h2,h3,h4]

theorem mass {η e : ℝ} (hη : η < 1/100000)
    (he : (Real.exp e - (1 - e * Real.exp e)) * loss ≤ gain / 2) :
    ∀ᶠ H : ℕ in atTop, ∀ l u, Seed e η H l u → ∀ T, upperA H * upperD H ≤ T →
      mainConst * (gain / 2) ≤ Real.log H * oddTotientMass T (wt η H l u) := by
  have hD : Tendsto upperD atTop atTop := upper_floor_tendsto (by norm_num)
  filter_upwards [floor_mass hη,cut,
    hD.eventually (rosser_lower_density (s:=ratio) (by norm_num [ratio]) gain_pos),
    hD.eventually (rosser_upper_density (s:=2) (by norm_num) (by norm_num)
      (by norm_num : (0:ℝ)<1))] with H hf hz hl hu l u hs T ht
  have hq (p : ℕ) (hp : p ∈ upperQ η H) : p.Prime ∧ 2 < p :=
    let h := largeRosserPrimes_mem (mem_filter.mp hp).1
    ⟨h.1,h.2.1⟩
  have hlow := hl _ hq (fun _ hp => (upperQ_info hp).2.2.2.2.trans_lt hz.1)
  rw [show suzukiContinuousLowerFactor ratio - gain = gain by unfold gain;ring] at hlow
  have hupp := hu _ hq (fun _ hp => (upperQ_info hp).2.2.2.2.trans_lt hz.2.1)
  have hv : 0 ≤ upperV η H := by
    apply rosserDensityProduct_nonneg (upperP η H)
    intro p hp
    obtain ⟨_, hpr, ho⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact lt_of_le_of_ne hpr.two_le (fun he => (by decide : ¬ Odd (2 : ℕ)) (he.symm ▸ ho))
  have hw := rosserDensityProduct_nonneg (upperQ η H) (fun p hp => (hq p hp).2)
  unfold wt
  rw [(presievedRosser_totient_mass (upper_disjoint η H) l u _ _ hs.prime hs.primeU
    (lower_large_support η H) (upper_large_support η H) ht hs.support hs.suppU
    (lower_large_level η H) (upper_large_level η H)).1]
  refine (mul_le_mul_of_nonneg_right hf (half_pos gain_pos).le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (paid hv hw hs.low hs.hi hs.leU hs.le hlow
    (hupp.trans (mul_le_mul_of_nonneg_left (add_le_add_left (le_abs_self _) _) hw)) he)
    (Real.log_natCast_nonneg _)

end OaildInterior
