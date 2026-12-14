import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.SelbergEffectiveLower
import Conjectures.Goldbach.MontgomeryVaughan1973ExplicitBrunTitchmarsh.WeightedRoughSieve
import Conjectures.Legendre.RedAExactDivisorModel.CertHighCost
import Conjectures.Legendre.RedAExactDivisorModel.GridCurve
import Conjectures.Legendre.RedAExactDivisorModel.Harmonic
import Conjectures.Legendre.RedAExactDivisorModel.Projection
import Conjectures.Legendre.RedAExactDivisorModel.ProjectionBalance
import Conjectures.Legendre.RichertWeightFloor.Leaf
import Conjectures.Legendre.RichertWeightFloor.PrimeEndpoint
import Conjectures.Legendre.RichertWeightFloor.SharpGood

section PartUMassSieve

open Filter Finset IwaniecLaborde Dyadic2k.RI
open scoped Topology

namespace LegendreFloor.RedU

open Sieve
noncomputable section

def z : ℝ := 1 / 8
def markEnd : ℝ := 13 / 100
def level : ℝ := 499 / 1000
def penaltyEnd : ℝ := 219 / 500

def plainBand (n : ℕ) (a b : ℝ) : AF :=
  Sieve.markBox (band n a b) (fun _ => 1)

def marks (n : ℕ) : AF := plainBand n z markEnd
def markMass : ℝ := Real.log markEnd - Real.log z

def normalized (n : ℕ) (a : ℝ) (f : AF) : ℝ :=
  L n * sift n (leafCutoff a n) f / (2 * n)

theorem bandSize {n : ℕ} (hn : 2 ≤ n) {a b : ℝ} {d : ℕ}
    (hd : plainBand n a b d ≠ 0) : size n d ≤ b :=
  ((mem_band_iff hn).mp (mem_band_of_markBox hd)).2.2.le

theorem plainBand_positive (n : ℕ) (a b : ℝ) : Positive (plainBand n a b) :=
  positive_plain n a b

theorem plainBand_divBound (n : ℕ) (a b : ℝ) : DivBound (plainBand n a b) 2 := by
  apply DivBound.mono (J := 1) _ (by norm_num)
  intro d
  by_cases h : plainBand n a b d = 0
  · simp [h]
  · have hcard := Finset.card_pos.mpr
          ⟨1, Nat.mem_divisors.mpr ⟨one_dvd d, index_ne_zero h⟩⟩
    rw [pow_one]
    exact (unit_plain n a b d).trans (by exact_mod_cast (show 1 ≤ d.divisors.card from hcard))

private theorem scaleSmall {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, L n * X n ^ (-δ) ≤ ε := by
  have hob := (Asymptotics.isLittleO_iff.mp (isLittleO_log_rpow_atTop hδ)) hε
  filter_upwards [X_tendsto.eventually hob, eventually_ge_atTop (2 : ℕ)] with n hlog hn
  have hx := x_gt hn
  have hx0 := zero_lt_one.trans hx
  change ‖L n‖ ≤ ε * ‖X n ^ δ‖ at hlog
  have hL : 0 ≤ L n := Real.log_nonneg hx.le
  rw [Real.norm_of_nonneg hL,
    Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _)] at hlog
  have h := mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hx0.le (-δ))
  rwa [mul_assoc, ← Real.rpow_add hx0, add_neg_cancel, Real.rpow_zero, mul_one] at h

private theorem bandEstimate {v a R K : ℝ} {upper : Bool}
    (hR : 0 ≤ R) (hv : 0 ≤ v) (hvR : v + R ≤ level)
    (P : ℕ → AF) (hPositive : ∀ n, Positive (P n))
    (hDiv : ∀ n, DivBound (P n) 2)
    (hSize : ∀ n, 2 ≤ n → ∀ d, P n d ≠ 0 → size n d ≤ v)
    {C : ℝ} (hMass : Tendsto (fun n => mass n (P n)) atTop (𝓝 C))
    (hWeight : ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop, ∃ g : AF,
      DivBound g 1 ∧ (∀ d, g d ≠ 0 → size n d ≤ R) ∧
      (∀ m, m ≠ 0 →
        let b : ℝ := if m.Coprime (IwaniecLaborde.primorial (leafCutoff a n)) then 1 else 0
        if upper then b ≤ divisorSum g m else divisorSum g m ≤ b) ∧
      (if upper then L n * mass n g else -(L n * mass n g)) ≤ K + η)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      (if upper then 1 else -1) * normalized n a (marks n * P n) ≤
      K * (markMass * C) + ε := by
  let t := markMass * C
  have hlevel : level < 1 / 2 - 1 / 2000 := by norm_num [level]
  obtain ⟨δ,hδ,hrem⟩ := sharp_good (1/2000) (by norm_num) (by norm_num) 4
  let η := ε / (4 * (|t| + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  have hM := tendsto_mass_plain (a := z) (b := markEnd)
    (by norm_num [z]) (by norm_num [z,markEnd]) (by norm_num [markEnd])
  have hmul := (hM.mul hMass).const_mul (K + η)
  have hηt : η * t ≤ ε / 4 := by
    dsimp [η]
    calc
      _ ≤ (ε / (4 * (|t| + 1))) * (|t| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self t]) hη.le
      _ = _ := by field_simp [show 0 < |t| + 1 by positivity]
  have htlim : (K + η) * t < K * t + ε/2 := by nlinarith only [hε,hηt]
  filter_upwards [hWeight η hη, hrem, scaleSmall hδ (half_pos hε),
    eventually_ge_atTop (2 : ℕ), hmul.eventually (eventually_lt_nhds htlim)]
    with n hw hr hs hn hm
  obtain ⟨g,hgd,hgs,hgp,hgm⟩ := hw
  let F := marks n
  let Q := P n
  let A := F * Q
  have hF : Positive F := plainBand_positive _ _ _
  have hP : Positive Q := hPositive n
  have hfs : ∀ d, F d ≠ 0 → size n d ≤ markEnd := fun _ => bandSize hn
  have hps : ∀ d, Q d ≠ 0 → size n d ≤ v := hSize n hn
  have hshortF : Short n F := short_of_size hn (fun d hd => (hfs d hd).trans (by norm_num [markEnd]))
  have hshortP : Short n Q := short_of_size hn (fun d hd => (hps d hd).trans (by linarith))
  have hshortg : Short n g := short_of_size hn (fun d hd => (hgs d hd).trans (by linarith))
  have hAs : ∀ d, A d ≠ 0 → size n d ≤ markEnd + v := by
    intro d hd
    obtain ⟨f,p,rfl,hf,hp⟩ := factors_of_mul_ne hd
    rw [size_mul (index_ne_zero hf) (index_ne_zero hp)]
    exact add_le_add (hfs _ hf) (hps _ hp)
  have hshortA : Short n A := short_of_size hn (fun d hd =>
    (hAs d hd).trans (by unfold markEnd; linarith))
  have hshortAg : Short n (A * g) := by
    apply short_of_size hn
    intro d hd
    obtain ⟨f,p,rfl,hf,hp⟩ := factors_of_mul_ne hd
    rw [size_mul (index_ne_zero hf) (index_ne_zero hp)]
    exact (add_le_add (hAs _ hf) (hgs _ hp)).trans (by unfold markEnd; linarith)
  have hres : |residue n (A*g)| ≤ (n : ℝ) * X n ^ (-δ) := by
    change |residue n ((F*Q)*g)| ≤ _
    rw [mul_assoc, mul_comm F]
    apply hr (Q*g) F
    · exact convolution_abs_le_divisors_pow (hDiv n) hgd
    · exact DivBound.mono (plainBand_divBound _ _ _) (by norm_num)
    · intro d p hd hp
      have hdv : size n d ≤ level := by
        obtain ⟨j,k,rfl,hj,hk⟩ := factors_of_mul_ne hd
        rw [size_mul (index_ne_zero hj) (index_ne_zero hk)]
        exact (add_le_add (hps _ hj) (hgs _ hk)).trans hvR
      exact Expo.good hn (index_ne_zero hd) (index_ne_zero hp)
        ⟨hdv.trans hlevel.le, (hfs _ hp).trans (by norm_num [markEnd]),
          Or.inl ((hfs _ hp).trans (by norm_num [markEnd]))⟩
  have hmass : mass n A = mass n F * mass n Q := mass_mul hshortF hshortP hshortA
  have hM0 : 0 ≤ mass n A := (hF.mul hP).mass_nonneg n
  have hL : 0 ≤ L n := Real.log_nonneg (x_gt hn).le
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hden : 0 < 2 * (n : ℝ) := by positivity
  have htail : L n * |residue n (A*g)| ≤ (2 * (n : ℝ)) * (ε / 2) := calc
    _ ≤ L n * (n * X n ^ (-δ)) := mul_le_mul_of_nonneg_left hres hL
    _ = n * (L n * X n ^ (-δ)) := by ring
    _ ≤ n * (ε / 2) := mul_le_mul_of_nonneg_left hs hn0.le
    _ ≤ _ := by nlinarith only [mul_nonneg hn0.le hε.le]
  have hmain : (K + η) * mass n A ≤ K * t + ε / 2 := by
    rw [hmass]
    exact hm.le
  cases upper
  · have hgp' : ∀ m, m ≠ 0 → divisorSum g m ≤
        (if m.Coprime (IwaniecLaborde.primorial (leafCutoff a n)) then 1 else 0 : ℝ) := by
      intro m hm; simpa using hgp m hm
    have hlow := sieve_lower (hF.mul hP) hshortA hshortg hshortAg hgp'
    change 2 * n * (mass n A * mass n g) + residue n (A*g) ≤ sift n (leafCutoff a n) A at hlow
    have h := mul_le_mul_of_nonneg_left hlow hL
    have h' := mul_le_mul_of_nonneg_right (show -(L n * mass n g) ≤ K + η by simpa using hgm) hM0
    have h'' := mul_le_mul_of_nonneg_left (neg_le_abs (residue n (A*g))) hL
    simp only [Bool.false_eq_true, ite_false, neg_one_mul, normalized, ← neg_div]
    change -(L n * sift n (leafCutoff a n) A) / (2 * n) ≤ K * t + ε
    apply (div_le_iff₀ hden).2
    nlinarith only [h, mul_le_mul_of_nonneg_left (h'.trans hmain) hden.le, h'', htail]
  · have hgp' : ∀ m, m ≠ 0 → (if m.Coprime (IwaniecLaborde.primorial (leafCutoff a n)) then 1 else 0 : ℝ)
        ≤ divisorSum g m := by
      intro m hm; simpa using hgp m hm
    have hupp := sieve_upper (hF.mul hP) hshortA hshortg hshortAg hgp'
    change sift n (leafCutoff a n) A ≤ 2 * n * (mass n A * mass n g) + residue n (A*g) at hupp
    have h := mul_le_mul_of_nonneg_left hupp hL
    have h' := mul_le_mul_of_nonneg_right (show L n * mass n g ≤ K + η by simpa using hgm) hM0
    have h'' := mul_le_mul_of_nonneg_left (le_abs_self (residue n (A*g))) hL
    simp only [ite_true, one_mul, normalized]
    change L n * sift n (leafCutoff a n) A / (2 * n) ≤ K * t + ε
    apply (div_le_iff₀ hden).2
    nlinarith only [h, mul_le_mul_of_nonneg_left (h'.trans hmain) hden.le, h'', htail]


private theorem massOne {n : ℕ} (hn : 2 ≤ n) : mass n (1 : AF) = 1 := by
  have hmem : 1 ∈ Ioc 0 (edge n) := by
    have h : 1 ≤ edge n := by unfold edge; nlinarith
    exact mem_Ioc.mpr ⟨by decide,h⟩
  unfold mass natDivMass
  rw [sum_eq_single_of_mem 1 hmem]
  · simp
  · intro d _ hd
    simp [ArithmeticFunction.one_apply_ne hd]

open MathlibNt.SieveTheory.JurkatRichert1965ChenGammaOneQOne MeasureTheory

theorem lowerConstant : lowerMain level z = 2 / level * Real.log (level/z - 1) := by
  let s := level / z
  have hs2 : 2 ≤ s := by norm_num [s,level,z]
  have hs4 : s ≤ 4 := by norm_num [s,level,z]
  have hc : 0 < jr1965DelayConstant := profileConstant_pos
  have h := jr1965f_integral_recurrence (v := 2) (u := s) le_rfl hs2
  rw [jr1965f_initial le_rfl, mul_zero, zero_add] at h
  have hi : (∫ t in (2 : ℝ)..s, jr1965F (t - 1)) =
      jr1965DelayConstant * Real.log (s - 1) := by
    calc
      _ = ∫ t in (2 : ℝ)..s, jr1965DelayConstant * (t - 1)⁻¹ := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le hs2] at ht
        change jr1965F (t - 1) = jr1965DelayConstant * (t - 1)⁻¹
        rw [jr1965F_eq_of_le_three (by linarith [ht.2]), jr1965DelayConstant, div_eq_mul_inv]
      _ = _ := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        have he : (∫ t in (2 : ℝ)..s, (t - 1)⁻¹) =
            ∫ t in (1 : ℝ)..(s - 1), t⁻¹ := by
          simpa only [sub_eq_add_neg, (by norm_num : (2 : ℝ) + -1 = 1)] using intervalIntegral.integral_comp_add_right
            (a := (2 : ℝ)) (b := s) (fun t : ℝ => t⁻¹) (-1)
        rw [he, integral_inv_of_pos (by norm_num) (by linarith), div_one]
  rw [hi] at h
  unfold lowerMain leafLowerProfile
  change 2 / level * (s * jr1965f s / jr1965DelayConstant) = _
  rw [h, mul_comm jr1965DelayConstant, mul_div_cancel_right₀ _ hc.ne']

theorem markedLower (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, lowerMain level z * markMass - ε ≤ normalized n z (marks n) := by
  have hp : Positive (1 : AF) := by
    intro d
    rw [ArithmeticFunction.one_apply]
    split <;> norm_num
  have hd : DivBound (1 : AF) 2 := by
    intro d
    rw [ArithmeticFunction.one_apply]
    split
    · rename_i h
      subst d
      simp
    · simp
  have hsize (n : ℕ) (_ : 2 ≤ n) (d : ℕ) (hd : (1 : AF) d ≠ 0) : size n d ≤ 0 := by
    by_cases he : d = 1
    · simp [he, size]
    · exact (hd (ArithmeticFunction.one_apply_ne he)).elim
  have hm : Tendsto (fun n : ℕ => mass n (1 : AF)) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (massOne hn).symm
  have hw (η : ℝ) (hη : 0 < η) := leaf_lower (a := z) (R := level) (by norm_num [z])
    (by norm_num [z,level]) (by norm_num [level]) hη
  have hw' (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∃ g : AF,
      DivBound g 1 ∧ (∀ d, g d ≠ 0 → size n d ≤ level) ∧
      (∀ m, m ≠ 0 → divisorSum g m ≤
        (if m.Coprime (IwaniecLaborde.primorial (leafCutoff z n)) then 1 else 0 : ℝ)) ∧
      -(L n * mass n g) ≤ -lowerMain level z + η := by
    filter_upwards [hw η hη] with n hn
    obtain ⟨g, hg, hgs, hgp, hgm⟩ := hn
    exact ⟨g, hg, hgs, hgp, by unfold mass; linarith⟩
  have h := bandEstimate (upper := false) (R := level) (v := 0)
    (by norm_num [level]) le_rfl (by simp) (fun _ => 1) (fun _ => hp) (fun _ => hd)
    hsize hm hw' ε hε
  filter_upwards [h] with n hn
  simp only [Bool.false_eq_true, ite_false, mul_one, one_mul, neg_mul] at hn
  linarith only [hn]

theorem markedPairUpper {u v : ℝ} (hu : z ≤ u) (huv : u < v) (hv : v ≤ penaltyEnd)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      normalized n z (marks n * plainBand n u v) ≤
        (2 / (level-v)) * (markMass * (Real.log v - Real.log u)) + ε := by
  let R := level-v
  have hu0 : 0 < u := (show 0 < z by norm_num [z]).trans_le hu
  have hv0 := hu0.trans huv
  have hR : 0 < R := by unfold R; norm_num [penaltyEnd,level] at hv ⊢; linarith
  have hR1 : R ≤ 1 := by unfold R; norm_num [level]; linarith
  have hRz : R/3 ≤ z := by unfold R; norm_num [level,z] at hu ⊢; linarith
  have hR3 : R / (R/3) = 3 := by field_simp [hR.ne']
  have hmain : upperMain R (R/3) = 2 / R := by
    unfold upperMain
    rw [hR3, leafUpperProfile_initial (by norm_num) le_rfl, mul_one]
  have hw (η : ℝ) (hη : 0 < η) := leaf_upper (a := R/3) (R := R) (by positivity)
    (by rw [hR3]; norm_num) hR1 hη
  have hw' (η : ℝ) (hη : 0 < η) : ∀ᶠ n : ℕ in atTop, ∃ g : AF,
      DivBound g 1 ∧ (∀ d, g d ≠ 0 → size n d ≤ R) ∧
      (∀ m, m ≠ 0 →
        (if m.Coprime (IwaniecLaborde.primorial (leafCutoff (R/3) n)) then 1 else 0 : ℝ) ≤
        divisorSum g m) ∧ L n * mass n g ≤ 2 / R + η := by
    filter_upwards [hw η hη] with n hn
    simpa only [hmain, mass] using hn
  have hm := tendsto_mass_plain hu0 huv.le (hv.trans (by norm_num [penaltyEnd]))
  have h := bandEstimate (upper := true) hR.le hv0.le (by unfold R; linarith)
    (fun n => plainBand n u v) (fun _ => plainBand_positive _ _ _)
    (fun _ => plainBand_divBound _ _ _) (fun _ hn _ => bandSize hn) hm hw' ε hε
  filter_upwards [h, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  simp only [ite_true, one_mul] at hn
  have hzcut : leafCutoff (R/3) n ≤ leafCutoff z n :=
    Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (x_gt hn2).le hRz)
  have he := ((plainBand_positive n z markEnd).mul (plainBand_positive n u v)).antitone hzcut n
  have hL : 0 ≤ L n := Real.log_nonneg (x_gt hn2).le
  refine le_trans ?_ hn
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hL) (by positivity)

end
end LegendreFloor.RedU

end PartUMassSieve

section PartUMassPenalty

open Filter Finset Dyadic2k.RI

namespace LegendreFloor.RedU

open Sieve
noncomputable section

def weightAt (n q : ℕ) : ℝ := 1 - size n q / penaltyEnd

def penaltyBand (n : ℕ) (a b : ℝ) : AF :=
  Sieve.markBox (band n a b) (weightAt n)

def penalty (n : ℕ) : AF := penaltyBand n z penaltyEnd

theorem markMass_pos : 0 < markMass := by
  unfold markMass
  exact sub_pos.mpr (Real.log_lt_log (by norm_num [z]) (by norm_num [z,markEnd]))

theorem weightAt_bounds {n q : ℕ} (hn : 2 ≤ n) (hq : q ∈ band n z penaltyEnd) :
    0 ≤ weightAt n q ∧ weightAt n q ≤ 1 := by
  have hb : 0 < penaltyEnd := by norm_num [penaltyEnd]
  have hs := ((mem_band_iff hn).mp hq).2.2.le
  unfold weightAt
  exact ⟨sub_nonneg.mpr ((div_le_one hb).mpr hs), sub_le_self _ (div_nonneg (size_nonneg hn q) hb.le)⟩

private theorem cut_mono_fun {n : ℕ} (hn : 2 ≤ n) {a b : ℝ}
    {d : ℕ} :
    penaltyBand n a b d ≤ (1 - a / penaltyEnd) * plainBand n a b d := by
  rw [penaltyBand, plainBand, markBox_band, markBox_band]
  by_cases hd : d ∈ band n a b
  · simp only [hd, ite_true, mul_one, weightAt]
    exact sub_le_sub_left (div_le_div_of_nonneg_right ((mem_band_iff hn).mp hd).2.1 (by norm_num [penaltyEnd])) 1
  · simp [hd]

private theorem normalized_le_smul {n : ℕ} (hn : 2 ≤ n) (a : ℝ) {f g : AF}
    {c : ℝ} (h : ∀ d, f d ≤ c * g d) :
    normalized n a (marks n * f) ≤ c * normalized n a (marks n * g) := by
  have hm := plainBand_positive n z markEnd
  have hs (m : ℕ) : 0 ≤ sieveCond (leafCutoff a n) m := by
    by_cases hm : m = 0
    · simp [hm]
    rw [sieveCond_apply hm]
    split <;> norm_num
  have hh (m : ℕ) : (marks n * f) m ≤ c * (marks n * g) m := by
    rw [convolution_apply, convolution_apply, Finset.mul_sum]
    apply sum_le_sum
    intro d _
    calc
      _ ≤ marks n d * (c * g (m/d)) := mul_le_mul_of_nonneg_left (h _) (hm d)
      _ = _ := by ring
  have hrow (m : ℕ) : (marks n * f * sieveCond (leafCutoff a n)) m ≤
      c * (marks n * g * sieveCond (leafCutoff a n)) m := by
    rw [convolution_apply, convolution_apply, Finset.mul_sum]
    apply sum_le_sum
    intro d _
    calc
      _ ≤ (c * (marks n * g) d) * sieveCond (leafCutoff a n) (m/d) :=
        mul_le_mul_of_nonneg_right (hh d) (hs _)
      _ = _ := by ring
  have hsum := Finset.sum_le_sum (s := window n) (fun m _ => hrow m)
  rw [← Finset.mul_sum] at hsum
  unfold normalized sift
  have hL : 0 ≤ L n := Real.log_nonneg (x_gt hn).le
  calc
    _ ≤ L n * (c * ∑ m ∈ window n, (marks n*g*sieveCond (leafCutoff a n)) m) / (2*n) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsum hL) (by positivity)
    _ = _ := by ring

private theorem normalized_add (n : ℕ) (a : ℝ) (f g : AF) :
    normalized n a (marks n * (f+g)) = normalized n a (marks n*f) + normalized n a (marks n*g) := by
  unfold normalized
  rw [mul_add, sift_add]
  ring

def cut (i : ℕ) : ℝ := z + i * ((penaltyEnd - z) / 48)

private theorem cut_0 : cut 0 = z := by simp [cut]
private theorem cut_last : cut 48 = penaltyEnd := by norm_num [cut,z,penaltyEnd]

private theorem cut_strict : StrictMono cut := by
  intro i j hij
  have h : (i : ℝ) < j := by exact_mod_cast hij
  unfold cut
  gcongr
  norm_num [z,penaltyEnd]

private theorem sum_penalty_band {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    normalized n z (marks n * penaltyBand n z (cut k)) =
    ∑ i ∈ range k, normalized n z (marks n * penaltyBand n (cut i) (cut (i+1))) := by
  induction k with
  | zero =>
    rw [cut_0, range_zero, sum_empty]
    have hz : penaltyBand n z z = 0 := by
      ext d
      simp [penaltyBand, markBox_apply, band]
    rw [hz, mul_zero]
    simp [normalized,sift]
  | succ k ih =>
    rw [sum_range_succ, ← ih, ← normalized_add]
    congr 2
    exact markBox_split hn (cut_0 ▸ cut_strict.monotone (Nat.zero_le k))
      (cut_strict.monotone (Nat.le_succ k)) _

def binCost (i : ℕ) : ℝ :=
  (1 - cut i / penaltyEnd) * (level / (level - cut (i+1))) *
    ((cut (i+1) - cut i) / cut i)

set_option maxHeartbeats 2000000 in
theorem binCost_sum : (∑ i ∈ range 48, binCost i) ≤ 107 / 100 := by
  norm_num [Finset.sum_range_succ, binCost,cut,z,penaltyEnd,level]

theorem log_lower : (109 : ℝ) / 100 ≤ Real.log (level/z-1) := by
  have h := Real.sum_range_le_log_div (x := (249 : ℝ)/499) (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  have he : level/z-1 = (1 + (249 : ℝ)/499) / (1 - (249 : ℝ)/499) := by norm_num [level,z]
  rw [he]
  linarith

theorem markedPenaltyUpper (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, normalized n z (marks n * penalty n) ≤
      2 / level * markMass * (107 / 100) + ε := by
  let C := 2 / level * markMass
  have hC : 0 < C := mul_pos (by norm_num [level]) markMass_pos
  have hlocal (i : ℕ) (hi : i ∈ range 48) : ∀ᶠ n : ℕ in atTop,
      normalized n z (marks n * penaltyBand n (cut i) (cut (i+1))) ≤ C * binCost i + ε / 48 := by
    have hu : z ≤ cut i := by simpa only [cut_0] using cut_strict.monotone (Nat.zero_le i)
    have huv := cut_strict (Nat.lt_succ_self i)
    have hv : cut (i+1) ≤ penaltyEnd := by
      rw [← cut_last]
      exact cut_strict.monotone (by have := mem_range.mp hi; omega)
    have hu0 : 0 < cut i := (show 0 < z by norm_num [z]).trans_le hu
    have hweight : 0 ≤ 1 - cut i / penaltyEnd := sub_nonneg.mpr
      ((div_le_one (by norm_num [penaltyEnd])).mpr (huv.le.trans hv))
    have hweight1 : 1 - cut i / penaltyEnd ≤ 1 := by
      exact sub_le_self _ (div_nonneg hu0.le (by norm_num [penaltyEnd]))
    have hlog : Real.log (cut (i+1)) - Real.log (cut i) ≤ (cut (i+1) - cut i) / cut i := by
      rw [← Real.log_div (hu0.trans huv).ne' hu0.ne']
      calc
        _ ≤ cut (i+1) / cut i - 1 := Real.log_le_sub_one_of_pos (div_pos (hu0.trans huv) hu0)
        _ = _ := by field_simp
    have hR : 0 < level - cut (i+1) := sub_pos.mpr (hv.trans_lt (by norm_num [penaltyEnd,level]))
    have hmain : (1 - cut i / penaltyEnd) *
        ((2 / (level - cut (i+1))) * (markMass * (Real.log (cut (i+1)) - Real.log (cut i)))) ≤
        C * binCost i := by
      calc
        _ ≤ (1 - cut i / penaltyEnd) *
          ((2 / (level - cut (i+1))) * (markMass * ((cut (i+1) - cut i) / cut i))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hlog markMass_pos.le) (by positivity)) hweight
        _ = _ := by
          unfold C binCost
          have hlevel : level ≠ 0 := by norm_num [level]
          field_simp [hlevel, hR.ne', hu0.ne']
    filter_upwards [markedPairUpper hu huv hv (ε / 48) (by positivity),
      eventually_ge_atTop (2 : ℕ)] with n hn h2
    have h := normalized_le_smul h2 z (fun d => cut_mono_fun h2 (a := cut i) (b := cut (i+1)) (d := d))
    calc
      _ ≤ (1 - cut i / penaltyEnd) *
        ((2 / (level - cut (i+1))) * (markMass * (Real.log (cut (i+1)) - Real.log (cut i))) + ε / 48) :=
        h.trans (mul_le_mul_of_nonneg_left hn hweight)
      _ ≤ _ := by
        have he := mul_le_mul_of_nonneg_right hweight1 (show 0 ≤ ε / 48 by positivity)
        linarith only [he, hmain]
  have he : ∀ᶠ n : ℕ in atTop, ∀ i ∈ range 48,
      normalized n z (marks n * penaltyBand n (cut i) (cut (i+1))) ≤ C * binCost i + ε / 48 := by
    exact (Filter.eventually_all.2 fun i : {i // i ∈ range 48} => hlocal i.1 i.2).mono
      fun _ hn i hi => hn ⟨i,hi⟩
  filter_upwards [he, eventually_ge_atTop (2 : ℕ)] with n hn h2
  rw [penalty, ← cut_last, sum_penalty_band h2]
  calc
    _ ≤ ∑ i ∈ range 48, (C * binCost i + ε / 48) := sum_le_sum hn
    _ = C * (∑ i ∈ range 48, binCost i) + ε := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      ring
    _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left binCost_sum hC.le) ε

end
end LegendreFloor.RedU

end PartUMassPenalty

section PartUMassPointwise

open Filter Finset Dyadic2k.RI

namespace LegendreFloor.RedU

open Sieve
noncomputable section

def sifted (n : ℕ) : Finset ℕ :=
  (window n).filter (fun m => m.Coprime (IwaniecLaborde.primorial (leafCutoff z n)))

def target (n : ℕ) : Finset ℕ :=
  (window n).filter (fun m => n ≤ m.minFac ^ 4 ∧ m.primeFactorsList.length ≤ 3 ∧ ¬m.Prime)

def repeated (n : ℕ) : Finset ℕ :=
  (sifted n).filter (fun m => ¬Squarefree m)

def richness (n : ℕ) : ℝ :=
  sift n (leafCutoff z n) (marks n) - sift n (leafCutoff z n) (marks n * penalty n)

theorem richness_normalized (n : ℕ) :
    L n * richness n / (2 * n) =
      normalized n z (marks n) - normalized n z (marks n * penalty n) := by
  unfold richness normalized
  ring

private theorem powCut_eq (n : ℕ) :
    (X n ^ z)^4 = (n : ℝ) := by
  have hX : 0 ≤ X n := by unfold X; positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
  rw [show z * ((4 : ℕ) : ℝ) = 1/2 by norm_num [z], ← Real.sqrt_eq_rpow]
  exact Real.sqrt_sq (Nat.cast_nonneg n)

theorem rough_of_sifted {n m : ℕ} (hn : 2 ≤ n) (hm : m ∈ sifted n) :
    m ∈ roughWindow n := by
  obtain ⟨hw,hc⟩ := mem_filter.mp hm
  have h2 : 2 ≤ m := by have := (mem_Ioc.mp hw).1; nlinarith
  have hf := (IwaniecLaborde.coprime_primorial_iff.mp hc)
    m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd _)
  have hr : X n ^ z ≤ (m.minFac : ℝ) := Nat.ceil_le.mp hf
  refine mem_filter.mpr ⟨hw,?_⟩
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg (show 0 ≤ X n by unfold X; positivity) z) hr 4
  rw [powCut_eq] at hh
  exact_mod_cast hh

private theorem clearBand {n : ℕ} {a b : ℝ} (hz : z ≤ a) (hn : 2 ≤ n) (w : ℕ → ℝ) :
    Clear (leafCutoff z n) (Sieve.markBox (band n a b) w) := by
  intro d hd
  have hmem := mem_band_of_markBox hd
  have hp := (mem_filter.mp hmem).2
  have ha := (mem_Ico.mp (mem_filter.mp hmem).1).1
  have hda : leafCutoff z n ≤ d :=
    (Nat.ceil_mono (Real.rpow_le_rpow_of_exponent_le (x_gt hn).le hz)).trans ha
  apply IwaniecLaborde.coprime_primorial_iff.mpr
  intro p hpp hpd
  rcases (Nat.dvd_prime hp).1 hpd with h1 | rfl
  · exact (hpp.ne_one h1).elim
  · exact hda

private theorem sumDiv_eq_factor {m : ℕ} {f : AF}
    (h : ∀ q, f q ≠ 0 → q.Prime) :
    divisorSum f m = ∑ q ∈ m.primeFactors, f q := by
  unfold divisorSum
  have hsub : m.primeFactors ⊆ m.divisors := by
    intro q hq
    obtain ⟨_, hd, hm⟩ := Nat.mem_primeFactors.mp hq
    exact Nat.mem_divisors.mpr ⟨hd,hm⟩
  symm
  exact sum_subset hsub fun q hq hn => by
    by_contra hqf
    obtain ⟨hd,hm⟩ := Nat.mem_divisors.mp hq
    exact hn (Nat.mem_primeFactors.mpr ⟨h q hqf,hd,hm⟩)

private theorem penaltyDivSum {n k : ℕ} :
    divisorSum (penalty n) k =
      ∑ q ∈ k.primeFactors.filter (fun q => q ∈ band n z penaltyEnd), weightAt n q := by
  unfold penalty penaltyBand
  rw [sumDiv_eq_factor (fun q h => (mem_filter.mp (mem_band_of_markBox h)).2)]
  change (∑ q ∈ k.primeFactors, Sieve.markBox (band n z penaltyEnd) (weightAt n) q) = _
  simp_rw [markBox_band, sum_filter]

private theorem penaltyDivSum_nonneg {n k : ℕ} (hn : 2 ≤ n) :
    0 ≤ divisorSum (penalty n) k := by
  rw [penaltyDivSum]
  exact sum_nonneg fun q hq => (weightAt_bounds hn (mem_filter.mp hq).2).1

private theorem size_bound :
    ∀ᶠ n : ℕ in atTop, ∀ m ∈ window n, size n m ≤ 1001 / 1000 := by
  have hx := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/1000)).comp X_tendsto).eventually_ge_atTop (2:ℝ)
  filter_upwards [hx, eventually_ge_atTop (2 : ℕ)] with n hn hn2
  intro m hm
  have hm0 := window_ne_zero hm
  have hm' : (m : ℝ) ≤ 2 * X n := by
    have he : m ≤ n^2+2*n := (mem_Ioc.mp hm).2
    have hh : n^2+2*n ≤ 2*n^2 := by nlinarith [Nat.mul_le_mul_right n hn2]
    unfold X
    exact_mod_cast he.trans hh
  have hX := zero_lt_one.trans (x_gt hn2)
  have hh : (m : ℝ) ≤ X n ^ (1001/1000 : ℝ) := calc
    _ ≤ 2 * X n := hm'
    _ ≤ X n ^ (1/1000 : ℝ) * X n := mul_le_mul_of_nonneg_right hn hX.le
    _ = X n ^ (1/1000 : ℝ) * X n ^ (1 : ℝ) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add hX]; norm_num
  rw [x_size hn2 hm0] at hh
  exact (Real.rpow_le_rpow_left_iff (x_gt hn2)).mp hh

private theorem primeWeightIdentity (n k : ℕ) :
    ∑ q ∈ k.primeFactors, (k.factorization q : ℝ) * weightAt n q =
      (k.primeFactorsList.length : ℝ) - size n k / penaltyEnd := by
  have hΩ : ∑ q ∈ k.primeFactors, k.factorization q = k.primeFactorsList.length := by
    simpa only [ArithmeticFunction.cardFactors_apply,Finsupp.sum,Nat.support_factorization]
      using (ArithmeticFunction.cardFactors_eq_sum_factorization (n := k)).symm
  have hlog : ∑ q ∈ k.primeFactors, (k.factorization q : ℝ) * Real.log (q : ℝ) = Real.log k := by
    simpa only [Finsupp.sum,Nat.support_factorization] using (Real.log_nat_eq_sum_factorization k).symm
  simp only [weightAt,size,mul_sub,mul_one,← mul_div_assoc,Finset.sum_sub_distrib,← Finset.sum_div]
  rw [hlog, ← Nat.cast_sum,hΩ]

private theorem primeFactors_penalty {n k : ℕ} (hn : 2 ≤ n)
    (hc : k.Coprime (IwaniecLaborde.primorial (leafCutoff z n))) (hk : Squarefree k) :
    ((k.primeFactorsList.length : ℝ) - size n k / penaltyEnd) ≤ divisorSum (penalty n) k := by
  rw [← primeWeightIdentity, penaltyDivSum, sum_filter]
  apply sum_le_sum
  intro q hq
  obtain ⟨hp,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
  have hzNat := IwaniecLaborde.coprime_primorial_iff.mp hc q hp hdiv
  have hzReal : z ≤ size n q := by
    have h := Nat.ceil_le.mp hzNat
    rw [x_size hn hp.ne_zero] at h
    exact (Real.rpow_le_rpow_left_iff (x_gt hn)).mp h
  have h1 : k.factorization q = 1 := by
    have hpos : 0 < k.factorization q := hp.factorization_pos_of_dvd hk.ne_zero hdiv
    have hle := (Nat.squarefree_iff_factorization_le_one hk.ne_zero).mp hk q
    omega
  rw [h1, Nat.cast_one, one_mul]
  split
  · rfl
  · rename_i hb
    have hle : penaltyEnd ≤ size n q := by
      by_contra! h
      exact hb ((mem_band_iff hn).mpr ⟨hp,hzReal,h⟩)
    exact sub_nonpos.mpr ((one_le_div (by norm_num [penaltyEnd])).mpr hle)

private theorem marksDivSum_le {n m : ℕ} (hn : 2 ≤ n)
    (hm : m ≠ 0) (hsize : size n m ≤ 1001/1000) :
    divisorSum (marks n) m ≤ 9 := by
  have hsupport : ∀ q, marks n q ≠ 0 → q.Prime :=
    fun q h => (mem_filter.mp (mem_band_of_markBox h)).2
  rw [sumDiv_eq_factor hsupport]
  have hpre : (∑ q ∈ m.primeFactors, z * (marks n q)) ≤
      ∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * size n q := by
    apply sum_le_sum
    intro q hq
    obtain ⟨hp,hdiv,_⟩ := Nat.mem_primeFactors.mp hq
    have hc : (1 : ℝ) ≤ (m.factorization q : ℝ) := by
      exact_mod_cast (hp.factorization_pos_of_dvd hm hdiv)
    by_cases hb : q ∈ band n z markEnd
    · have hz := ((mem_band_iff hn).mp hb).2.1
      change z * plainBand n z markEnd q ≤ _
      unfold plainBand
      rw [markBox_band, ite_eq_left hb, mul_one]
      exact hz.trans (le_mul_of_one_le_left (size_nonneg hn _) hc)
    · change z * plainBand n z markEnd q ≤ _
      unfold plainBand
      rw [markBox_band, ite_eq_right hb, mul_zero]
      exact mul_nonneg (by positivity) (size_nonneg hn _)
  have hlog : (∑ q ∈ m.primeFactors, (m.factorization q : ℝ) * Real.log (q : ℝ)) = Real.log m := by
    simpa only [Finsupp.sum,Nat.support_factorization] using (Real.log_nat_eq_sum_factorization m).symm
  simp_rw [size, ← mul_div_assoc, ← sum_div, hlog, ← mul_sum] at hpre
  change z * ∑ q ∈ m.primeFactors, marks n q ≤ size n m at hpre
  norm_num [z] at hpre
  linarith only [hpre, hsize]

def row (n m : ℕ) : ℝ :=
  ∑ p ∈ m.divisors, marks n p * (1 - divisorSum (penalty n) (m/p))

private theorem richness_eq_row {n : ℕ} (hn : 2 ≤ n) :
    richness n = ∑ m ∈ sifted n, row n m := by
  have hcM : Clear (leafCutoff z n) (marks n) := clearBand le_rfl hn _
  have hcP : Clear (leafCutoff z n) (penalty n) := clearBand le_rfl hn _
  rw [richness, sift_of_clear hcM, sift_of_clear (hcM.mul hcP)]
  simp only [mul_ite, mul_one, mul_zero, ← sum_filter, ← sum_sub_distrib, sifted]
  apply sum_congr rfl
  intro m hm
  rw [divisorSum_mul]
  unfold row divisorSum
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro p hp
  ring

private theorem row_le {n m : ℕ} (hn : 2 ≤ n) (hm : m ∈ sifted n) (hsize : size n m ≤ 1001/1000) :
    row n m ≤ 9 := by
  have h := marksDivSum_le hn (window_ne_zero (mem_filter.mp hm).1) hsize
  refine le_trans ?_ h
  unfold row divisorSum
  apply sum_le_sum
  intro p _
  exact mul_le_of_le_one_right (plainBand_positive n z markEnd p)
    (sub_le_self _ (penaltyDivSum_nonneg hn))

private theorem row_nonpos {n m : ℕ} (hn : 2 ≤ n) (hm : m ∈ sifted n)
    (hsize : size n m ≤ 1001/1000)
    (ht : m ∉ target n) (hsq : Squarefree m) : row n m ≤ 0 := by
  have hw := (mem_filter.mp hm).1
  have hrough := (mem_filter.mp (rough_of_sifted hn hm)).2
  have hm0 := window_ne_zero hw
  unfold row
  apply sum_nonpos
  intro p hp
  by_cases hmp : marks n p = 0
  · simp [hmp]
  have hp' : p ∈ band n z markEnd := mem_band_of_markBox hmp
  obtain ⟨hpPrime,hpLo,hpHi⟩ := (mem_band_iff hn).mp hp'
  have hpm := (Nat.mem_divisors.mp hp).1
  have hpp : p < m := by
    have hx := x_gt hn
    have he : (p : ℝ) < X n := by
      calc
        (p : ℝ) = X n ^ size n p := x_size hn hpPrime.ne_zero
        _ < X n ^ (1 : ℝ) := Real.rpow_lt_rpow_of_exponent_lt hx (hpHi.trans (by norm_num [markEnd]))
        _ = X n := Real.rpow_one _
    exact (by unfold X at he; exact_mod_cast he : p < n^2).trans (mem_Ioc.mp hw).1
  have hprime : ¬m.Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp hpm with h1 | he
    · exact hpPrime.ne_one h1
    · omega
  have hlen : 4 ≤ m.primeFactorsList.length := by
    by_contra! h
    exact ht (mem_filter.mpr ⟨hw,hrough,by omega,hprime⟩)
  let k := m/p
  have hk0 : k ≠ 0 := div_nonzero hp
  have hpk : p * k = m := Nat.mul_div_cancel' hpm
  have hkd : k ∣ m := (Dvd.intro_left p hpk)
  have hkc : k.Coprime (IwaniecLaborde.primorial (leafCutoff z n)) :=
    Nat.Coprime.coprime_dvd_left hkd (mem_filter.mp hm).2
  have hks : Squarefree k := hsq.squarefree_of_dvd hkd
  have hklen : 3 ≤ k.primeFactorsList.length := by
    have hperm := (Nat.perm_primeFactorsList_mul hpPrime.ne_zero hk0).length_eq
    rw [hpk, Nat.primeFactorsList_prime hpPrime, List.length_append] at hperm
    simp at hperm
    omega
  have hkSize : size n k ≤ 2 * penaltyEnd := by
    have h := size_mul hpPrime.ne_zero hk0 n
    rw [hpk] at h
    norm_num [z, penaltyEnd] at hpLo ⊢
    linarith
  have hpBound := primeFactors_penalty hn hkc hks
  have hkLength : (3 : ℝ) ≤ k.primeFactorsList.length := by exact_mod_cast hklen
  have hpen : 1 ≤ divisorSum (penalty n) k := by
    have hkDiv := (div_le_iff₀ (by norm_num [penaltyEnd] : 0 < penaltyEnd)).mpr hkSize
    linarith only [hpBound, hkLength, hkDiv]
  exact mul_nonpos_of_nonneg_of_nonpos (plainBand_positive n z markEnd p)
    (sub_nonpos.mpr hpen)

theorem richness_le :
    ∀ᶠ n : ℕ in atTop, richness n ≤ 9 * (target n).card + 9 * (repeated n).card := by
  filter_upwards [size_bound, eventually_ge_atTop (2 : ℕ)] with n hsize hn
  rw [richness_eq_row hn]
  have hrow : (∑ m ∈ sifted n, row n m) ≤
      ∑ m ∈ sifted n, (9 * (if m ∈ target n then (1 : ℝ) else 0) +
                       9 * (if m ∈ repeated n then (1 : ℝ) else 0)) := by
    apply sum_le_sum
    intro m hm
    have hs := hsize m (mem_filter.mp hm).1
    by_cases ht : m ∈ target n
    · by_cases hR : m ∈ repeated n <;> simp [ht,hR] <;> linarith only [row_le hn hm hs]
    by_cases hR : m ∈ repeated n
    · simpa [ht,hR] using row_le hn hm hs
    · have hsq : Squarefree m := by by_contra hh; exact hR (mem_filter.mpr ⟨hm,hh⟩)
      simpa [ht,hR] using row_nonpos hn hm hs ht hsq
  rw [sum_add_distrib] at hrow
  calc
    _ ≤ _ := hrow
    _ ≤ _ := by
      rw [← mul_sum, ← mul_sum, ← sum_filter, ← sum_filter]
      simp only [sum_const, nsmul_eq_mul, mul_one]
      have ht := Finset.card_le_card (show (sifted n).filter (fun m => m ∈ target n) ⊆ target n from
        fun m hm => (mem_filter.mp hm).2)
      have hR := Finset.card_le_card (show (sifted n).filter (fun m => m ∈ repeated n) ⊆ repeated n from
        fun m hm => (mem_filter.mp hm).2)
      have ht' : (((sifted n).filter (fun m => m ∈ target n)).card : ℝ) ≤ (target n).card := by exact_mod_cast ht
      have hR' : (((sifted n).filter (fun m => m ∈ repeated n)).card : ℝ) ≤ (repeated n).card := by exact_mod_cast hR
      linarith only [ht',hR']

end
end LegendreFloor.RedU

end PartUMassPointwise

section PartUMass

open Filter Finset

namespace LegendreFloor.RedU

open Sieve
noncomputable section

private def primeExcess (m q : ℕ) : ℝ :=
  (m.factorization q : ℝ) - if q ∣ m then 1 else 0

private theorem primeExcess_nonneg {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) :
    0 ≤ primeExcess m q := by
  unfold primeExcess
  split
  · rename_i hdiv
    have h : 1 ≤ m.factorization q := hq.factorization_pos_of_dvd hm hdiv
    exact sub_nonneg.mpr (by exact_mod_cast h)
  · simp

private theorem repeated_le_excess {n : ℕ} (hn : 2 ≤ n) :
    ((repeated n).card : ℝ) ≤ ∑ m ∈ roughWindow n, ∑ q ∈ primeBand n, primeExcess m q := by
  classical
  have hsub : repeated n ⊆ roughWindow n := fun m hm =>
    rough_of_sifted hn (mem_filter.mp hm).1
  calc
    _ = ∑ m ∈ repeated n, (1:ℝ) := by simp
    _ ≤ ∑ m ∈ repeated n, ∑ q ∈ primeBand n, primeExcess m q := by
      apply sum_le_sum
      intro m hm
      have hw := (mem_filter.mp ((mem_filter.mp hm).1 : m ∈ sifted n)).1
      have hm0 := window_ne_zero hw
      have hs := (mem_filter.mp hm).2
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨q,hq,hqn⟩ := hs
      have hsq : q^2 ∣ m := by simpa only [pow_two] using hqn
      have hqd : q ∣ m := (dvd_pow_self q (by decide : 2 ≠ 0)).trans hsq
      have hqhi : q ≤ n := by
        have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hsq
        have hmi := (mem_Ioc.mp hw).2
        by_contra! h
        have hpow := Nat.pow_le_pow_left (show n+1 ≤ q by omega) 2
        nlinarith only [hle,hmi,hpow]
      have hqlo : n ≤ q ^ 4 :=
        (mem_filter.mp (hsub hm)).2.trans (Nat.pow_le_pow_left (Nat.minFac_le_of_dvd hq.two_le hqd) 4)
      have hmem : q ∈ primeBand n := mem_filter.mpr ⟨mem_Icc.mpr ⟨hq.two_le,hqhi⟩,hq,hqlo⟩
      have hfac : 2 ≤ m.factorization q := (hq.pow_dvd_iff_le_factorization hm0).mp hsq
      have hfac' : (2 : ℝ) ≤ (m.factorization q : ℝ) := by exact_mod_cast hfac
      calc
        (1 : ℝ) ≤ primeExcess m q := by unfold primeExcess; rw [ite_eq_left hqd]; linarith
        _ ≤ _ := single_le_sum (f := primeExcess m) (fun p hp => primeExcess_nonneg hm0 (mem_filter.mp hp).2.1) hmem
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun m hm _ =>
      sum_nonneg fun q hq => primeExcess_nonneg (window_ne_zero (mem_filter.mp hm).1)
        (mem_filter.mp hq).2.1

private theorem repeated_negligible (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((repeated n).card : ℝ) ≤ ε * n / Real.log n := by
  filter_upwards [powers_negligible ε hε, eventually_ge_atTop (2 : ℕ)] with n he hn
  exact (repeated_le_excess hn).trans he

theorem composite_mass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * n / Real.log n ≤ (((Finset.Ioc (n^2) (n^2 + 2*n)).filter
      (fun m => n ≤ m.minFac ^ 4 ∧ m.primeFactorsList.length ≤ 3 ∧ ¬m.Prime)).card : ℝ) := by
  let A := 2 / level * markMass
  have hA : 0 < A := mul_pos (by norm_num [level]) markMass_pos
  let ε := A / 200
  let c := A / 1800
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  have hmain : A * (109 / 100) ≤ lowerMain level z * markMass := by
    rw [lowerConstant]
    calc
      _ ≤ A * Real.log (level/z-1) := mul_le_mul_of_nonneg_left log_lower hA.le
      _ = _ := by unfold A; ring
  filter_upwards [markedLower ε hε, markedPenaltyUpper ε hε, repeated_negligible c hc,
    richness_le, eventually_ge_atTop (2 : ℕ)] with n hlo hhi hrep hrow hn
  change c * n / Real.log n ≤ ((target n).card : ℝ)
  have hLn : 0 < L n := Real.log_pos (x_gt hn)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hnorm : A / 100 ≤ L n * richness n / (2 * n) := by
    rw [richness_normalized]
    change normalized n z (marks n * penalty n) ≤ A * (107 / 100) + ε at hhi
    dsimp [ε] at hlo hhi
    linarith only [hlo,hhi,hmain]
  have hRaw : A / 100 * (n / Real.log n) ≤ richness n := by
    rw [← x_scale, ← mul_div_assoc]
    apply (div_le_iff₀ hLn).mpr
    have h := (le_div_iff₀ (show (0 : ℝ) < 2*n by positivity)).mp hnorm
    linarith only [h]
  have hR : ((repeated n).card : ℝ) ≤ c * (n / Real.log n) := by
    simpa only [mul_div_assoc] using hrep
  have hAc : A / 100 = 18 * c := by dsimp [c]; ring
  rw [hAc] at hRaw
  rw [mul_div_assoc]
  linarith only [hRaw,hR,hrow]

end
end LegendreFloor.RedU

end PartUMass

section PartCertPhysical

open Finset Filter

namespace LegendreFloor.RedA

noncomputable section

/-- After discarding exceptional labels the estimates hold on each active test. -/
def PhysicalApprox (p : ProjectionData) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ bad : Finset (Finset ℕ),
    let w := fundedPhysicalWindow n p bad
    ∀ V ∈ w.visibleFamily p, (w.lo V).card ≤ p.N → (V = ∅ ∨ ∃ m ∈ w.I, V ⊆ w.σ m) →
      ∃ M, w.Approx p V M δ

/-- The eventual divisor model on the full square interval. -/
def ExactDivisorModel : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 3 ≤ N ∧ ∀ n ≥ N,
    ∃ w : ℕ → ℝ,
      (∀ m, 0 ≤ w m ∧ w m ≤ 2) ∧
      (∀ m ∈ modelWindow n, m.Prime → w m = 0) ∧
      (∀ d : ℕ, 0 < d → d^5 ≤ (n+1)^2 →
        (∑ m ∈ (modelWindow n).filter (fun m => d ∣ m), w m) =
          ((modelWindow n).filter (fun m => d ∣ m)).card) ∧
      c * n / Real.log n ≤ ∑ m ∈ modelU n, w m

theorem model_composite_mass : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop,
    c * n / Real.log n ≤ ((compositeRows (modelU n)).card : ℝ) := by
  obtain ⟨c,hc,h⟩ := RedU.composite_mass
  refine ⟨c,hc,?_⟩
  filter_upwards [h] with n hn
  simpa only [compositeRows, modelU, modelWindow, filter_filter, and_assoc] using hn

namespace Cert

def primeCap : ℝ := 29228/10000

theorem primeCap_lt : primeCap < instanceData.P := by
  change primeCap < 2923/1000
  norm_num [primeCap]

theorem primeCap_nonneg : 0 ≤ primeCap := by norm_num [primeCap]

theorem window_prime_bound : ∀ᶠ n : ℕ in atTop,
    ((primeRows (modelWindow n)).card : ℝ) ≤ primeCap * (n / Real.log n) := by
  filter_upwards [RedGrid.prime_bound (21/100000) (by norm_num)] with n h
  rw [← mul_div_assoc, show primeCap = 292259/100000 + 21/100000 by norm_num [primeCap]]
  exact h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
/-- Complete transfer from the directed inequalities and the local filtered estimates. -/
theorem model_of_approx (hLP : ProjectionLP instanceData) (ha : PhysicalApprox instanceData) :
    ExactDivisorModel := by
  obtain ⟨δ,hδ,hbal⟩ := balance_of_projectionLP instanceRules instanceKernels hLP
  obtain ⟨c,hc,hmass⟩ := model_composite_mass
  let ratio := 1 - primeCap / (2 * instanceData.P - primeCap)
  have hr : 0 < ratio := by
    change 0 < 1 - primeCap / (2 * (2923/1000) - primeCap)
    norm_num [primeCap]
  have hf : ∀ᶠ n : ℕ in atTop, 3 ≤ n ∧ ∃ w : ℕ → ℝ,
      (∀ m, 0 ≤ w m ∧ w m ≤ 2) ∧
      (∀ m ∈ modelWindow n, m.Prime → w m = 0) ∧
      (∀ d : ℕ, 0 < d → d^5 ≤ (n+1)^2 →
        (∑ m ∈ (modelWindow n).filter (fun m => d ∣ m), w m) =
          ((modelWindow n).filter (fun m => d ∣ m)).card) ∧
      (ratio*c) * n / Real.log n ≤ ∑ m ∈ modelU n, w m := by
    filter_upwards [eventually_ge_atTop 3, hbal, ha δ hδ, window_prime_bound, hmass]
      with n hn hb hraw hprime hU
    obtain ⟨bad,hlocal⟩ := hraw
    let w := fundedPhysicalWindow n instanceData bad
    have hw : w.Fits instanceData :=
      fundedPhysicalWindow_fits (by omega) instanceRules instance_nonneg bad
    obtain ⟨g,hg,_,hvan,hgMass⟩ := hb w hw rfl rfl rfl hlocal
    have htest := fundedPhysicalWindow_visibleTests hn instanceRules bad
    refine ⟨hn, model_weights_of_balanced n hn w.I w.σ (w.visibleFamily instanceData)
      g w.B primeCap instanceData.P (ratio*c) (physicalWindow_subset n instanceData bad)
      hg hvan htest hw.scale primeCap_nonneg primeCap_lt hprime hgMass.le ?_⟩
    rw [mul_assoc, div_eq_mul_inv, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by rw [← div_eq_mul_inv]; exact hU) hr.le
  obtain ⟨N,hN⟩ := eventually_atTop.1 hf
  exact ⟨ratio*c, mul_pos hr hc, N, (hN N le_rfl).1, fun n hn => (hN n hn).2⟩

end Cert

end

end LegendreFloor.RedA

end PartCertPhysical

section PartCertApproxSupport

open Finset Filter

namespace LegendreFloor.RedA.Cert

open ProjectionWindow

noncomputable section

variable {w : ProjectionWindow} {V D : Finset ℕ}

theorem visible_bounds (hw : w.Fits instanceData) (hV : V ∈ w.visibleFamily instanceData)
    (hi : (w.lo V).card ≤ instanceData.N) : V.card ≤ 11 := by
  have hhi := (high_range hw (D := w.hi V) inter_subset_right).1
  have hlim := vis_grade hV
  have hgr := split_grade hw (vis_sub hV)
  change (w.lo V).card ≤ 9 at hi
  change (w.hi V).card * 126 ≤ _ at hhi
  change w.grade V < 280 at hlim
  rw [split_card hw (vis_sub hV)]
  omega

theorem pilot_bounds (hw : w.Fits instanceData) (hV : V ∈ w.visibleFamily instanceData)
    (hD : D ∈ w.extensionFamily V) (hu : w.usePilot instanceData V D) :
    D.card ≤ 11 ∧ w.grade D ≤ 576 := by
  obtain ⟨⟨C,E⟩,hCE,rfl⟩ := mem_image.mp hD
  obtain ⟨hC,hE⟩ := mem_product.mp hCE
  have hc : w.Coordinates V C E := coordinates hw (vis_sub hV) (mem_powerset.mp hC) (mem_powerset.mp hE)
  obtain ⟨hj,hs,ht⟩ := hu
  rw [hc.highDiff] at ht
  change (w.lo (V ∪ C ∪ E)).card ≤ 9 at hj
  change w.grade (w.lo (V ∪ C ∪ E)) ≤ 297 at hs
  change w.grade V + w.grade E < 280 at ht
  have hhi := (high_range hw (D := w.hi (V ∪ C ∪ E)) inter_subset_right).1
  change (w.hi (V ∪ C ∪ E)).card * 126 ≤ _ at hhi
  have hv := split_grade hw (vis_sub hV)
  have hh := hc.highGrade
  rw [split_card hw hc.sub, split_grade hw hc.sub]
  omega

theorem reserve_bounds (hw : w.Fits instanceData) (hD : D ⊆ w.low ∪ w.high)
    (hu : w.useReserve instanceData D) : D.card ≤ 12 ∧ w.grade D ≤ 395 := by
  have hj := hu.1
  have ht := hu.2.1
  have hhi := (high_range hw (D := w.hi D) inter_subset_right).1
  have hgr := split_grade hw hD
  change (w.lo D).card ≤ 9 at hj
  change (w.hi D).card * 126 ≤ _ at hhi
  change w.grade D ≤ 395 at ht
  rw [split_card hw hD]
  omega

theorem extension_mass_le {p : ProjectionData} (hw : w.Fits p)
    (hV : V ⊆ w.low ∪ w.high) :
    (∑ D ∈ w.extensionFamily V, w.refMass D) ≤
      Real.exp (∑ q ∈ w.low ∪ w.high, (q:ℝ)⁻¹) * w.refMass V := by
  let M := w.low ∪ w.high
  let r := fun q : ℕ => (q:ℝ)⁻¹
  have hr : ∀ q, 0 ≤ r q := fun q => by unfold r; positivity
  rw [← extensionSum_eq_family V hw.sep, extensionSum_eq_Icc hw.sep hV, sum_extension_residual hV]
  calc
    _ = (∏ q ∈ M \ V, (1 + r q)) * w.refMass V := by
      rw [prod_one_add, sum_mul]
      refine sum_congr rfl fun C hC => ?_
      have hd := disjoint_sdiff_self_right.mono_right (mem_powerset.mp hC)
      unfold refMass signatureMass
      rw [prod_union hd]
      dsimp only [r]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mass_nonneg hw V)
      apply (Real.prod_one_add_le_exp_sum _ hr).trans
      exact Real.exp_le_exp.mpr (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun q _ _ => hr q))

set_option maxRecDepth 8000 in
theorem extension_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ bad : Finset (Finset ℕ),
      let w := fundedPhysicalWindow n instanceData bad
      ∀ V ∈ w.visibleFamily instanceData,
        (∑ D ∈ w.extensionFamily V, w.refMass D) ≤ C * w.refMass V := by
  let a := gradeLower 280 1
  let b : ℝ := 0.2001
  let l := Real.log b - Real.log a
  have ht := Sieve.tendsto_band (show 0 < a by norm_num [a,gradeLower])
    (show a ≤ b by norm_num [a,b,gradeLower])
  have hup : ∀ᶠ n : ℕ in atTop, (∑ q ∈ Sieve.band n a b, 1 / (q:ℝ)) < l + 1 :=
    ht.eventually (gt_mem_nhds (lt_add_one l))
  refine ⟨Real.exp (l+1), Real.exp_pos _, ?_⟩
  filter_upwards [hup, eventually_ge_atTop 2] with n hn hn₂ bad w V hV
  have hw : w.Fits instanceData := fundedPhysicalWindow_fits hn₂ instanceRules instance_nonneg bad
  have hs : w.low ∪ w.high = Sieve.band n a b := by
    change gradePool 280 n (Ico 1 126) ∪ gradePool 280 n (Ico 126 280) = _
    rw [gradePool_union n 280 126 1 (by decide) (by decide),
      gradePool_Ico_eq_band hn₂ (by decide) (by decide) le_rfl, ite_eq_left rfl]
  refine (extension_mass_le hw (vis_sub hV)).trans
    (mul_le_mul_of_nonneg_right ?_ (mass_nonneg hw _))
  apply Real.exp_le_exp.mpr
  simpa only [hs,one_div] using hn.le

end

end LegendreFloor.RedA.Cert

end PartCertApproxSupport

section PartCurveBadMass

open Filter Finset
open scoped Topology

namespace LegendreFloor.RedA

open Sieve

noncomputable section

private theorem harmonic_filler_zero :
    ∀ δ > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c ≤ ∑ d ∈ (Ioc 0 (edge n)).filter (fun d => |size n d-0| ≤ δ), (1:ℝ)/d := by
  intro δ hδ
  refine ⟨1, one_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hmem : 1 ∈ (Ioc 0 (edge n)).filter (fun d => |size n d-0| ≤ δ) := by
    apply mem_filter.mpr
    refine ⟨mem_Ioc.mpr ⟨by decide, ?_⟩, ?_⟩
    · unfold edge
      omega
    · simpa [size] using hδ.le
  simpa using (single_le_sum (f := fun d : ℕ => (1 : ℝ)/d)
    (fun _ _ => by positivity) hmem)

private theorem local_badMass {x z sg C ρ : ℝ} (hx₀ : 0 ≤ x) (hx₁ : x < 1)
    (hρ : 0 < ρ) (h : Bound (singleExponent x) z sg C) :
    ∃ δ > 0, ∀ E : ℕ → Finset ℕ,
    (∀ᶠ n in atTop, E n ⊆ Ioc 0 (edge n) ∧ ∀ d ∈ E n, |size n d-x| ≤ δ) →
    ∀ η > 0, ∀ᶠ n in atTop,
      ∑ d ∈ (E n).filter (fun d => (C+ρ)/d < sg*normalizedQuotientCount n z d), (1:ℝ)/d < η := by
  have hfill : ∀ δ > 0, ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c ≤ ∑ d ∈ (Ioc 0 (edge n)).filter (fun d => |size n d-x| ≤ δ), (1:ℝ)/d := by
    rcases hx₀.eq_or_lt with he | hp
    · rw [← he]
      exact harmonic_filler_zero
    · exact harmonic_filler hp hx₁
  let count (n d : ℕ) := if d ∈ Ioc 0 (edge n) then normalizedQuotientCount n z d else 0
  let weight (n d : ℕ) := if d ∈ Ioc 0 (edge n) then (1:ℝ)/d else 0
  have hb : SubfamilyBound x (fun n E => ∑ d ∈ E, count n d) weight size sg C := by
    simpa only [count, sum_filter] using subfamilyBound_of_bound hfill h
  obtain ⟨δ,hδ,hlocal⟩ := smallDeficientMass hρ hb
  refine ⟨δ,hδ,fun E hE η hη => ?_⟩
  filter_upwards [hE,hlocal E (hE.mono fun _ hn => hn.2) η hη] with n hn hnat
  have hfilter :
      (E n).filter (fun d => (C+ρ)*weight n d < sg*count n d) =
        (E n).filter (fun d => (C+ρ)/d < sg*normalizedQuotientCount n z d) := by
    apply filter_congr
    intro d hd
    simp only [count,weight,ite_eq_left (hn.1 hd),div_eq_mul_inv,one_mul]
  rw [hfilter] at hnat
  refine lt_of_eq_of_lt ?_ hnat
  refine sum_congr rfl fun d hd => ?_
  simp only [weight,ite_eq_left (hn.1 (mem_filter.mp hd).1)]

/-- Pointwise signed sieve bounds on a compact set give a uniform bound on the
harmonic mass of products exceeding the pointwise estimate by fixed slack. -/
theorem badMass_of_isCompact {U : Set ℝ} (hU : IsCompact U)
    (hunit : ∀ x ∈ U, 0 ≤ x ∧ x < 1) {z sg C ρ : ℝ} (hρ : 0 < ρ)
    (hbound : ∀ x ∈ U, Bound (singleExponent x) z sg C)
    (E : ℕ → Finset ℕ) (hE : ∀ᶠ n in atTop,
      E n ⊆ Ioc 0 (edge n) ∧ ∀ d ∈ E n, size n d ∈ U) :
    ∀ η > 0, ∀ᶠ n in atTop,
      ∑ d ∈ (E n).filter (fun d => (C+ρ)/d < sg*normalizedQuotientCount n z d), (1:ℝ)/d < η := by
  classical
  intro η hη
  have hlocal (x : U) := local_badMass (hunit x x.2).1 (hunit x x.2).2 hρ (hbound x x.2)
  choose δ hδ hmass using hlocal
  obtain ⟨T,hT⟩ := hU.elim_nhds_subcover' (fun x hx => Metric.ball x (δ ⟨x,hx⟩))
    (fun x hx => Metric.ball_mem_nhds x (hδ ⟨x,hx⟩))
  let bad (n : ℕ) := (E n).filter fun d => (C+ρ)/d < sg*normalizedQuotientCount n z d
  let sub (x : U) (n : ℕ) := (bad n).filter fun d => |size n d - (x : ℝ)| ≤ δ x
  let tol : ℝ := η/((T.card : ℝ)+1)
  have htol : 0 < tol := by dsimp [tol]; positivity
  have hsub : ∀ᶠ n in atTop, ∀ x ∈ T, ∑ d ∈ sub x n, (1:ℝ)/d < tol := by
    apply (eventually_all_finset T).mpr
    intro x _
    have hb : ∀ᶠ n in atTop, sub x n ⊆ Ioc 0 (edge n) ∧
        ∀ d ∈ sub x n, |size n d - (x : ℝ)| ≤ δ x := by
      filter_upwards [hE] with n hn
      exact ⟨fun _ hd => hn.1 (mem_filter.mp (mem_filter.mp hd).1).1,
        fun _ hd => (mem_filter.mp hd).2⟩
    apply (hmass x (sub x) hb tol htol).mono
    intro n hn
    have hf : (sub x n).filter (fun d => (C+ρ)/d < sg*normalizedQuotientCount n z d) =
        sub x n := by
      apply filter_eq_self.mpr
      intro d hd
      exact (mem_filter.mp (mem_filter.mp hd).1).2
    rwa [hf] at hn
  filter_upwards [hE,hsub] with n hn hsn
  change ∑ d ∈ bad n, (1:ℝ)/d < η
  calc
    _ ≤ ∑ d ∈ bad n, ∑ x ∈ T, if |size n d-(x:ℝ)| ≤ δ x then (1:ℝ)/d else 0 := by
      apply sum_le_sum
      intro d hd
      obtain ⟨x,hx,hm⟩ := Set.mem_iUnion₂.mp (hT (hn.2 d (mem_filter.mp hd).1))
      have hle : |size n d-(x:ℝ)| ≤ δ x := (by
        simpa only [Metric.mem_ball, Real.dist_eq] using hm : |size n d-(x:ℝ)| < δ x).le
      apply le_trans _ (single_le_sum (f := fun y : U =>
        if |size n d-(y:ℝ)| ≤ δ y then (1:ℝ)/d else 0) (fun _ _ => by positivity) hx)
      rw [ite_eq_left hle]
    _ = ∑ x ∈ T, ∑ d ∈ sub x n, (1:ℝ)/d := by
      rw [sum_comm]
      simp only [sub,sum_filter]
    _ ≤ ∑ _ ∈ T, tol := sum_le_sum fun x hx => (hsn x hx).le
    _ < η := by
      rw [sum_const,nsmul_eq_mul]
      change (T.card : ℝ) * (η/((T.card:ℝ)+1)) < η
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith

end
end LegendreFloor.RedA

end PartCurveBadMass

section PartLabelBadMass

open Filter Finset

namespace LegendreFloor.RedA

noncomputable section

open Sieve

theorem badLabelMass_of_isCompact {U : Set ℝ} (hU : IsCompact U)
    (hunit : ∀ x ∈ U, 0 ≤ x ∧ x < 1) {z sg C ρ : ℝ} (hρ : 0 < ρ)
    (hbound : ∀ x ∈ U, Bound (singleExponent x) z sg C)
    (E : ℕ → Finset (Finset ℕ))
    (hE : ∀ᶠ n in atTop, ∀ D ∈ E n,
      (∀ q ∈ D, q.Prime) ∧ labelProd D ∈ Ioc 0 (edge n) ∧ size n (labelProd D) ∈ U) :
    ∀ η > 0, ∀ᶠ n in atTop,
    familyMass (fun q : ℕ => (q:ℝ)⁻¹)
      ((E n).filter (fun D => (C+ρ)/labelProd D < sg*normalizedQuotientCount n z (labelProd D))) < η := by
  classical
  let F (n : ℕ) := (E n).image labelProd
  have hF : ∀ᶠ n in atTop, F n ⊆ Ioc 0 (edge n) ∧ ∀ d ∈ F n, size n d ∈ U := by
    filter_upwards [hE] with n hn
    constructor
    · intro d hd
      obtain ⟨D,hD,rfl⟩ := mem_image.mp hd
      exact (hn D hD).2.1
    · intro d hd
      obtain ⟨D,hD,rfl⟩ := mem_image.mp hd
      exact (hn D hD).2.2
  intro η hη
  filter_upwards [hE,badMass_of_isCompact hU hunit hρ hbound F hF η hη] with n hn hl
  let f (d : ℕ) : Prop := (C+ρ)/d < sg*normalizedQuotientCount n z d
  have hi : Set.InjOn labelProd (E n : Set (Finset ℕ)) := by
    intro A ha B hb he
    change A ∈ E n at ha
    change B ∈ E n at hb
    rw [← labelProd_primeFactors (hn A ha).1,← labelProd_primeFactors (hn B hb).1,he]
  have heq : (F n).filter f = ((E n).filter (fun D => f (labelProd D))).image labelProd := by
    ext d
    simp only [F,mem_filter,mem_image]
    constructor
    · rintro ⟨⟨D,hD,rfl⟩,hD'⟩
      exact ⟨D,⟨hD,hD'⟩,rfl⟩
    · rintro ⟨D,⟨hD,hD'⟩,rfl⟩
      exact ⟨⟨D,hD,rfl⟩,hD'⟩
  change ∑ d ∈ (F n).filter f, (1:ℝ)/d < η at hl
  rw [heq,sum_image (fun a ha b hb => hi (mem_filter.mp ha).1 (mem_filter.mp hb).1)] at hl
  simpa only [familyMass,signatureMass_eq_inv_labelProd,one_div,f] using hl

theorem gradeLabel_curveBand {n : ℕ} {J D : Finset ℕ} (hn : 2 ≤ n)
    (hJ : J ⊆ Ico 1 280) (hD : D ⊆ gradePool 280 n J) :
    InCurveBand D.card (gradeSum (gradeCost 280 n) D) (size n (labelProd D)) := by
  have hh := grade_product_interval hn (by decide : 1 < (280:ℕ)) hJ hD
  change InCurveBand D.card (gradeSum (gradeCost 280 n) D) (size n (∏ q ∈ D,q))
  by_cases he : D = ∅
  · simp [he, InCurveBand, gradeSum, size]
  · have hu := hh.2 (nonempty_iff_ne_empty.mpr he)
    refine ⟨?_,?_⟩
    · norm_num [gradeLower] at hh
      exact hh.1
    · norm_num [gradeLower,Nat.cast_add,Nat.cast_min] at hu ⊢
      linarith only [hu]

theorem label_curve_bounds {x : ℝ} {a t : ℕ} (hx : InCurveBand a t x)
    (hstop : curveStop a t ≤ RedGrid.K/2) (hp : 0 < x) :
    Bound (singleExponent x) (9/100) (-1) (-((pilotLo a t:ℝ)/RedGrid.T)) ∧
    Bound (singleExponent x) (9/100) 1 ((pilotHi a t:ℝ)/RedGrid.T) ∧
    Bound (singleExponent x) (2001/10000) (-1) (-((curveReserve a t:ℝ)/RedGrid.T)) := by
  exact projection_curves (fun _ => hp) (by simpa [singleExponent] using hx) hstop

theorem empty_label_curves :
    Bound (fun _ : Empty => (0:ℝ)) (9/100) (-1) (-((pilotLo 0 0:ℝ)/RedGrid.T)) ∧
    Bound (fun _ : Empty => (0:ℝ)) (9/100) 1 ((pilotHi 0 0:ℝ)/RedGrid.T) ∧
    Bound (fun _ : Empty => (0:ℝ)) (2001/10000) (-1) (-((curveReserve 0 0:ℝ)/RedGrid.T)) := by
  exact projection_curves Empty.elim (by norm_num [InCurveBand]) (by decide)

theorem normalizedQuotientCount_of_empty_bound {z sg C ε : ℝ} (hε : 0 < ε)
    (h : Bound (fun _ : Empty => (0:ℝ)) z sg C) :
    ∀ᶠ n in atTop, sg*normalizedQuotientCount n z 1 ≤ C+ε := by
  obtain ⟨δ,hδ,hreg⟩ := h ε hε
  let f : Family Empty := fun _ i => i.elim
  have hf : Regular (fun _ : Empty => (0:ℝ)) δ f := by
    refine ⟨1,one_pos,?_⟩
    filter_upwards with n
    exact ⟨fun i => i.elim, by simp⟩
  filter_upwards [hreg f hf z (by simpa using hδ)] with n hn
  have he : productIndicator {1} = 1 := by
    ext d
    by_cases hd : d = 1
    · simp [hd,productIndicator_apply]
    · simp [hd,productIndicator_apply,ArithmeticFunction.one_apply_ne hd]
  have hs := sift_productIndicator_eq n ⌈X n ^ z⌉₊ {1}
  rw [he,sum_singleton] at hs
  unfold score at hn
  simp only [Finset.univ_eq_empty,prod_empty,mul_one,hs] at hn
  exact hn

theorem labelProd_mem_at_curve {n : ℕ} {D : Finset ℕ} {a t : ℕ} (hn : 2 ≤ n)
    (hD : ∀ q ∈ D, q.Prime) (hx : InCurveBand a t (size n (labelProd D)))
    (hstop : curveStop a t ≤ RedGrid.K/2) : labelProd D ∈ Ioc 0 (edge n) := by
  have hN := labelProd_pos hD
  have hu := (curveBand_unit hx hstop).2
  have h1 : (labelProd D:ℝ) ≤ X n := by
    rw [x_size hn hN.ne']
    exact (Real.rpow_le_rpow_of_exponent_le (x_gt hn).le hu.le).trans_eq (Real.rpow_one _)
  unfold X at h1
  exact mem_Ioc.mpr ⟨hN,(show labelProd D ≤ n^2 by exact_mod_cast h1).trans (Nat.le_add_right _ _)⟩

/-- A fixed degree and grade slice may be tested with an arbitrary subfamily of labels. -/
theorem gradeCurve_badMass {a t : ℕ} (hstop : curveStop a t ≤ RedGrid.K/2)
    {z sg C ρ : ℝ} (hρ : 0 < ρ)
    (hcase : (z = 9/100 ∧ sg = -1 ∧ C = -((pilotLo a t:ℝ)/RedGrid.T)) ∨
      (z = 9/100 ∧ sg = 1 ∧ C = (pilotHi a t:ℝ)/RedGrid.T) ∨
      (z = 2001/10000 ∧ sg = -1 ∧ C = -((curveReserve a t:ℝ)/RedGrid.T)))
    (E : ℕ → Finset (Finset ℕ)) (J : Finset ℕ) (hJ : J ⊆ Ico 1 280)
    (hE : ∀ᶠ n in atTop, ∀ D ∈ E n, D ⊆ gradePool 280 n J ∧
      D.card = a ∧ gradeSum (gradeCost 280 n) D = t) :
    ∀ η > 0, ∀ᶠ n in atTop,
    familyMass (fun q : ℕ => (q:ℝ)⁻¹)
      ((E n).filter (fun D => (C+ρ)/labelProd D < sg*normalizedQuotientCount n z (labelProd D))) < η := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hE' : ∀ᶠ n in atTop, ∀ D ∈ E n, D = ∅ := by
      filter_upwards [hE,eventually_ge_atTop (2:ℕ)] with n hn hn2 D hD
      have hs := (hn D hD).2.2
      by_contra he
      obtain ⟨q,hq⟩ := nonempty_iff_ne_empty.mpr he
      have hcost := mem_Ico.mp (hJ ((mem_gradePool_iff hJ hn2).mp ((hn D hD).1 hq)).1)
      have hsum : gradeCost 280 n q ≤ gradeSum (gradeCost 280 n) D :=
        single_le_sum (f := gradeCost 280 n) (fun _ _ => Nat.zero_le _) hq
      omega
    by_cases ha : a = 0
    · subst a
      have hbound : Bound (fun _ : Empty => (0:ℝ)) z sg C := by
        rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
        · exact empty_label_curves.1
        · exact empty_label_curves.2.1
        · exact empty_label_curves.2.2
      intro η hη
      filter_upwards [hE',normalizedQuotientCount_of_empty_bound hρ hbound] with n hn hb
      rw [show (E n).filter (fun D => (C+ρ)/labelProd D < sg*normalizedQuotientCount n z (labelProd D)) = ∅ by
        apply eq_empty_iff_forall_notMem.mpr
        intro D hD
        have h := hn D (mem_filter.mp hD).1
        have hf : C+ρ < sg * normalizedQuotientCount n z 1 := by
          simpa [h,labelProd] using (mem_filter.mp hD).2
        exact (not_lt_of_ge hb) hf]
      simpa [familyMass] using hη
    · intro η hη
      filter_upwards [hE,hE'] with n hn hn'
      rw [show E n = ∅ by
        apply eq_empty_iff_forall_notMem.mpr
        intro D hD
        exact ha (by simpa [hn' D hD] using (hn D hD).2.1.symm)]
      simpa [familyMass] using hη
  · refine badLabelMass_of_isCompact (isCompact_curveBand a t)
      (fun x hx => curveBand_unit hx hstop) hρ ?_ E ?_
    · intro x hx
      have hx' : 0 < x := lt_of_lt_of_le (by positivity : (0:ℝ) < (t:ℝ)/1400) hx.1
      have hb := label_curve_bounds hx hstop hx'
      rcases hcase with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
      · exact hb.1
      · exact hb.2.1
      · exact hb.2.2
    · filter_upwards [hE,eventually_ge_atTop (2:ℕ)] with n hn hn2 D hD
      obtain ⟨hD',rfl,rfl⟩ := hn D hD
      have hpr : ∀ q ∈ D, q.Prime := fun q hq =>
        ((mem_gradeBand_iff hn2).mp ((mem_gradePool_iff hJ hn2).mp (hD' hq)).2).1
      have hx := gradeLabel_curveBand hn2 hJ hD'
      exact ⟨hpr,labelProd_mem_at_curve hn2 hpr hx hstop,hx⟩

def badCurveFamily (E : Finset (Finset ℕ)) (n : ℕ) (ρ : ℝ) : Finset (Finset ℕ) :=
  E.filter fun D =>
    let a := D.card
    let t := gradeSum (gradeCost 280 n) D
    let d := labelProd D
    (-(pilotLo a t:ℝ)/RedGrid.T+ρ)/d < -normalizedQuotientCount n (9/100) d ∨
      ((pilotHi a t:ℝ)/RedGrid.T+ρ)/d < normalizedQuotientCount n (9/100) d ∨
      (-(curveReserve a t:ℝ)/RedGrid.T+ρ)/d < -normalizedQuotientCount n (2001/10000) d

theorem badCurveFamily_small {ρ : ℝ} (hρ : 0 < ρ)
    (E : ℕ → Finset (Finset ℕ)) {J : Finset ℕ} (hJ : J ⊆ Ico 1 280)
    {A T : ℕ} (hstop : ∀ a ≤ A, ∀ t ≤ T, curveStop a t ≤ RedGrid.K/2)
    (hE : ∀ᶠ n in atTop, ∀ D ∈ E n, D ⊆ gradePool 280 n J ∧ D.card ≤ A ∧
      gradeSum (gradeCost 280 n) D ≤ T) :
    ∀ η > 0, ∀ᶠ n in atTop,
      familyMass (fun q : ℕ => (q:ℝ)⁻¹) (badCurveFamily (E n) n ρ) < η := by
  classical
  let part (n a t : ℕ) := (E n).filter (fun D => D.card = a ∧ gradeSum (gradeCost 280 n) D = t)
  let K := range (A+1) ×ˢ range (T+1)
  let w (q : ℕ) := (q:ℝ)⁻¹
  have hw : ∀ q, 0 ≤ w q := fun q => inv_nonneg.mpr (Nat.cast_nonneg q)
  intro η hη
  let tol := η/(6*((A+1:ℕ):ℝ)*((T+1:ℕ):ℝ))
  have htol : 0 < tol := by dsimp [tol]; positivity
  have hpart (a t : ℕ) : ∀ᶠ n in atTop, ∀ D ∈ part n a t,
      D ⊆ gradePool 280 n J ∧ D.card = a ∧ gradeSum (gradeCost 280 n) D = t := by
    filter_upwards [hE] with n hn D hD
    have h := mem_filter.mp hD
    exact ⟨(hn D h.1).1,h.2⟩
  have hmass : ∀ u ∈ K, ∀ᶠ n in atTop,
      familyMass w (badCurveFamily (part n u.1 u.2) n ρ) ≤ 3*tol := by
    rintro ⟨a,t⟩ h
    obtain ⟨ha,ht⟩ := mem_product.mp h
    have hst := hstop a (Nat.lt_succ_iff.mp (mem_range.mp ha)) t (Nat.lt_succ_iff.mp (mem_range.mp ht))
    have h₁ := gradeCurve_badMass hst hρ (Or.inl ⟨rfl,rfl,rfl⟩) (fun n => part n a t) J hJ (hpart a t) tol htol
    have h₂ := gradeCurve_badMass hst hρ (Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)) (fun n => part n a t) J hJ (hpart a t) tol htol
    have h₃ := gradeCurve_badMass hst hρ (Or.inr (Or.inr ⟨rfl,rfl,rfl⟩)) (fun n => part n a t) J hJ (hpart a t) tol htol
    filter_upwards [h₁,h₂,h₃] with n hn₁ hn₂ hn₃
    let T₁ := (part n a t).filter (fun D =>
      (-((pilotLo a t:ℝ)/RedGrid.T)+ρ)/labelProd D < (-1:ℝ)*normalizedQuotientCount n (9/100) (labelProd D))
    let T₂ := (part n a t).filter (fun D =>
      ((pilotHi a t:ℝ)/RedGrid.T+ρ)/labelProd D < (1:ℝ)*normalizedQuotientCount n (9/100) (labelProd D))
    let T₃ := (part n a t).filter (fun D =>
      (-((curveReserve a t:ℝ)/RedGrid.T)+ρ)/labelProd D <
        (-1:ℝ)*normalizedQuotientCount n (2001/10000) (labelProd D))
    have hh₁ : familyMass w T₁ < tol := hn₁
    have hh₂ : familyMass w T₂ < tol := hn₂
    have hh₃ : familyMass w T₃ < tol := hn₃
    have hsub : badCurveFamily (part n a t) n ρ ⊆ T₁ ∪ T₂ ∪ T₃ := by
      intro D hD
      have h := mem_filter.mp hD
      obtain ⟨hda,hdt⟩ := (mem_filter.mp h.1).2
      simp only [hda,hdt] at h
      simpa only [T₁,T₂,T₃,mem_union,mem_filter,h.1,true_and,neg_div,neg_one_mul,one_mul,or_assoc] using h.2
    have hjoin (S T : Finset (Finset ℕ)) : familyMass w (S ∪ T) ≤ familyMass w S + familyMass w T := by
      unfold familyMass
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun D _ => prod_nonneg fun q _ => hw q)
    have hh := (familyMass_mono hw hsub).trans (hjoin (T₁ ∪ T₂) T₃)
    linarith only [hh, hjoin T₁ T₂, hh₁,hh₂,hh₃]
  have hevent : ∀ᶠ n in atTop, ∀ u ∈ K, familyMass w (badCurveFamily (part n u.1 u.2) n ρ) ≤ 3*tol :=
    (eventually_all_finset K).mpr hmass
  filter_upwards [hevent,hE] with n hn hn'
  have hsub : badCurveFamily (E n) n ρ ⊆ K.biUnion (fun u => badCurveFamily (part n u.1 u.2) n ρ) := by
    intro D hD
    have h := mem_filter.mp hD
    obtain ⟨_,ha,ht⟩ := hn' D h.1
    exact mem_biUnion.mpr ⟨(D.card,gradeSum (gradeCost 280 n) D),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ha),mem_range.mpr (Nat.lt_succ_of_le ht)⟩,
      mem_filter.mpr ⟨mem_filter.mpr ⟨h.1,rfl,rfl⟩,h.2⟩⟩
  have hsum := familyMass_biUnion_le hw K (fun u => badCurveFamily (part n u.1 u.2) n ρ)
  have htotal := (familyMass_mono hw hsub).trans hsum
  refine htotal.trans_lt ((sum_le_sum hn).trans_lt ?_)
  have hh : (∑ _u ∈ K, 3*tol) = η/2 := by
    rw [sum_const,nsmul_eq_mul]
    simp [K,tol]
    field_simp
    ring
  rw [hh]
  linarith

end

end LegendreFloor.RedA

end PartLabelBadMass

section PartRoughUpper

open Finset Filter AnalyticNumberTheory.SieveMethods AnalyticNumberTheory.AnalyticTools

namespace LegendreFloor.RedA

noncomputable section

theorem quotientRough_card_le {a H d z : ℕ} {Y : ℝ} (hd : 0 < d)
    (hY : 100 ≤ Y) (hz : Y < z)
    (hN : weightedHilbertConstant / Real.pi * Y^2 ≤ ((a+H)/d-a/d : ℕ)) :
    (((Ioc a (a+H)).filter fun m => d ∣ m ∧ (m/d).Coprime (IwaniecLaborde.primorial z)).card : ℝ) ≤
      ((H:ℝ)/d+1) / Real.log Y := by
  let S := (Ioc a (a+H)).filter fun m => d ∣ m ∧ (m/d).Coprime (IwaniecLaborde.primorial z)
  let T := S.image (· / d)
  let N := (a+H)/d-a/d
  have hcard : T.card = S.card := by
    apply card_image_of_injOn
    intro m hm m' hm' he
    change m/d = m'/d at he
    have h₁ := Nat.div_mul_cancel (mem_filter.mp hm).2.1
    have h₂ := Nat.div_mul_cancel (mem_filter.mp hm').2.1
    rw [he,h₂] at h₁
    exact h₁.symm
  have hinterval : T ⊆ Ioc (a/d) (a/d+N) := by
    intro k hk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    obtain ⟨hmI,hmd,hr⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hmI
    refine mem_Ioc.mpr ⟨?_,?_⟩
    · rw [Nat.div_lt_iff_lt_mul hd, Nat.div_mul_cancel hmd]
      exact hl
    · have ha : a/d ≤ (a+H)/d := Nat.div_le_div_right (Nat.le_add_right _ _)
      dsimp [N]
      rw [Nat.add_sub_of_le ha]
      exact Nat.div_le_div_right hu
  have hrough : ∀ k ∈ T, ∀ q : ℕ, q.Prime → (q:ℝ)≤Y → ¬ q ∣ k := by
    intro k hk q hp hq hqk
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hk
    have hh := (IwaniecLaborde.coprime_primorial_iff.mp (mem_filter.mp hm).2.2) q hp hqk
    have : (z:ℝ) ≤ q := by exact_mod_cast hh
    linarith
  have hc := card_rough_mul_weighted_denominator (by linarith : (1:ℝ) ≤ Y) hN T hinterval hrough
  have hlog : 0 < Real.log Y := Real.log_pos (by linarith)
  have hY' : Real.log Y ≤ selbergWeightedDenominator Y := by
    linarith [selbergWeightedDenominator_ge_log hY]
  have hdiv : (N:ℝ) ≤ (H:ℝ)/d+1 := by
    have ha : a/d ≤ (a+H)/d := Nat.div_le_div_right (Nat.le_add_right _ _)
    dsimp [N]
    rw [Nat.cast_sub ha]
    have hl : (a:ℝ)/(d:ℝ) < ((a/d : ℕ):ℝ) + 1 := by
      have hs : a < a/d*d+d := Nat.lt_div_mul_add hd
      rw [div_lt_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)]
      have hs' : (a:ℝ) < ((a/d : ℕ):ℝ)*(d:ℝ)+d := by exact_mod_cast hs
      linarith
    have hu : (((a+H)/d : ℕ):ℝ) ≤ ((a+H : ℕ):ℝ)/d := by
      rw [le_div_iff₀ (by exact_mod_cast hd : (0:ℝ)<d)]
      exact_mod_cast Nat.div_mul_le_self (a+H) d
    push_cast at hu
    rw [add_div] at hu
    linarith
  apply (le_div_iff₀ hlog).mpr
  change (S.card:ℝ) * Real.log Y ≤ _
  rw [← hcard]
  exact ((mul_le_mul_of_nonneg_left hY' (Nat.cast_nonneg _)).trans hc).trans hdiv

open Sieve

theorem quotientRough_uniform {α μ : ℝ} (hα : 0 < α) (hμ : μ < 1/2) :
    ∃ C > 0, ∀ᶠ n : ℕ in atTop, ∀ (d : ℕ), 0 < d → (d:ℝ) ≤ X n ^ μ →
      normalizedQuotientCount n α d ≤ C / d := by
  let ell := min (α/2) ((1/2-μ)/4)
  have hell : 0 < ell := lt_min (by linarith) (by linarith)
  have hella : ell < α := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hgap : 0 < (1/2-μ)-2*ell := by
    have h := min_le_right (α/2) ((1/2-μ)/4)
    change ell ≤ _ at h
    linarith
  refine ⟨2/ell, by positivity, ?_⟩
  have hXpow {r : ℝ} (hr : 0 < r) : Tendsto (fun n => X n ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp baseX_atTop
  let c := weightedHilbertConstant / Real.pi
  filter_upwards [eventually_ge_atTop (2:ℕ), (hXpow hell).eventually_ge_atTop 100,
    (hXpow hgap).eventually_ge_atTop (max c 1),
    (hXpow (show 0 < 1/2-μ by linarith)).eventually_ge_atTop (1:ℝ)] with n hn hY hlarge hsmall
  intro d hd hdn
  have hX := x_gt hn
  have hdp : (0:ℝ) < d := by exact_mod_cast hd
  have hnH : (2*n : ℝ) = 2 * X n ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    simp only [X, Real.sqrt_sq (Nat.cast_nonneg n)]
  have hdate : X n ^ ((1/2:ℝ)-μ) ≤ (n : ℝ)/d := by
    rw [le_div_iff₀ hdp]
    calc
      _ ≤ X n ^ ((1/2:ℝ)-μ) * X n ^ μ := mul_le_mul_of_nonneg_left hdn (by positivity)
      _ = X n ^ (1/2:ℝ) := by
        rw [← Real.rpow_add (by linarith : 0 < X n)]
        congr 1
        ring
      _ = n := by rw [← Real.sqrt_eq_rpow]; simp [X, Real.sqrt_sq (Nat.cast_nonneg n)]
  have hstep : c * (X n ^ ell) ^ 2 ≤ X n ^ ((1/2:ℝ)-μ) := by
    calc
      _ ≤ X n ^ (((1/2:ℝ)-μ)-2*ell) * (X n ^ ell) ^ 2 :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hlarge) (sq_nonneg _)
      _ = _ := by
        rw [sq, ← Real.rpow_add (by linarith : 0 < X n), ← Real.rpow_add (by linarith : 0 < X n)]
        congr 1
        ring
  have hinteger : (n:ℝ)/d ≤ ((n^2+2*n)/d - n^2/d : ℕ) := by
    have ha : n^2/d ≤ (n^2+2*n)/d := Nat.div_le_div_right (Nat.le_add_right _ _)
    rw [Nat.cast_sub ha]
    have hA : ((n^2/d : ℕ):ℝ) ≤ ((n:ℝ)^2)/d := by
      rw [le_div_iff₀ hdp]
      exact_mod_cast Nat.div_mul_le_self (n^2) d
    have hT : ((n:ℝ)^2+2*n)/d < (((n^2+2*n)/d : ℕ):ℝ)+1 := by
      rw [div_lt_iff₀ hdp]
      have hT : (n^2+2*n : ℕ) < ((n^2+2*n)/d)*d+d := Nat.lt_div_mul_add hd
      have hT' : (n:ℝ)^2+2*n < (((n^2+2*n)/d : ℕ):ℝ)*d+d := by exact_mod_cast hT
      linarith
    rw [add_div,mul_div_assoc] at hT
    linarith [hsmall.trans hdate]
  have hcut : X n ^ ell < (⌈X n ^ α⌉₊:ℝ) :=
    (Real.rpow_lt_rpow_of_exponent_lt hX hella).trans_le (Nat.le_ceil _)
  have hb := quotientRough_card_le (a := n^2) (H := 2*n) hd hY hcut
    (hstep.trans (hdate.trans hinteger))
  have hYlog : Real.log (X n ^ ell) = ell * L n := by rw [Real.log_rpow (by linarith : 0 < X n), L, mul_comm]
  have hL : 0 < L n := Real.log_pos hX
  have hH : 0 < (2*n : ℝ) := by positivity
  unfold normalizedQuotientCount
  apply (div_le_iff₀ hH).mpr
  apply le_trans (mul_le_mul_of_nonneg_left hb hL.le)
  push_cast
  rw [hYlog]
  have hline : (2*n : ℝ)/d+1 ≤ 2*((2*n : ℝ)/d) := by
    linarith [hsmall.trans hdate, show (2*n:ℝ)/d = 2*((n:ℝ)/d) by ring]
  calc
    _ ≤ L n * (2*((2*n : ℝ)/d) / (ell * L n)) := by gcongr
    _ = (2/ell / (d:ℝ)) * (2*n) := by field_simp [hell.ne', hL.ne', hdp.ne']

end

end LegendreFloor.RedA

end PartRoughUpper

section PartRawLoss

open Filter Finset

namespace LegendreFloor.RedA

noncomputable section

def firstOmissions (n : ℕ) : Finset ℕ :=
  omittedSquareRows (modelWindow n) (gradePool 280 n (Ico 1 280)) ∪ cutoffRows n

theorem firstOmissions_subset (n : ℕ) : firstOmissions n ⊆ modelWindow n := by
  apply union_subset
  · exact filter_subset _ _
  · intro m hm
    obtain ⟨d,hd,hm'⟩ := mem_biUnion.mp hm
    exact (mem_filter.mp hm').1

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem firstOmissions_negligible {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ((firstOmissions n).card:ℝ) ≤ ε*((n:ℝ)/Real.log n) := by
  have hp : ∀ᶠ n in atTop, ∀ q ∈ gradePool 280 n (Ico 1 280),
      ((n:ℝ)^2)^(1/1400:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ ((n:ℝ)^2)^(2001/10000:ℝ) := by
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    intro q hq
    obtain ⟨hpr,hl,hu⟩ := (mem_gradePool_full_iff hn (by decide : 1 < 280)).mp hq
    have hx := Sieve.x_gt hn
    change X n ^ (1/1400:ℝ) ≤ (q:ℝ) ∧ (q:ℝ) ≤ X n ^ (2001/10000:ℝ)
    rw [Sieve.x_size hn hpr.ne_zero]
    exact ⟨Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num [gradeLower] at hl ⊢; exact hl),
      Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num at hu ⊢; exact hu.le)⟩
  have hs := omittedSquareRows_negligible (α:=1/1400) (β:=2001/10000) (by norm_num) (by norm_num)
    (show 0 < ε/2 by positivity) modelWindow (fun n => gradePool 280 n (Ico 1 280))
    (by filter_upwards with n; exact subset_refl _) hp
  filter_upwards [hs,cutoffRows_negligible (show 0 < ε/2 by positivity)] with n hn hs
  have hh : ((firstOmissions n).card:ℝ) ≤
      ((omittedSquareRows (modelWindow n) (gradePool 280 n (Ico 1 280))).card:ℝ)+(cutoffRows n).card := by
    exact_mod_cast card_union_le _ _
  linarith

def firstLossFamily (n : ℕ) (S : Finset (Finset ℕ)) (δ : ℝ) : Finset (Finset ℕ) :=
  let marked := gradePool 280 n (Ico 1 280)
  S.filter fun D => δ * ((n:ℝ)/Real.log n) * signatureMass (fun q : ℕ => (q:ℝ)⁻¹) D <
    ((matchingRows (firstOmissions n) (markedSignature marked) D).card : ℝ)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem markedSignature_card_le {n m : ℕ} (hn : 2 ≤ n) (hmW : m ∈ modelWindow n) :
    (markedSignature (gradePool 280 n (Ico 1 280)) m).card ≤ 2800 := by
  let marked := gradePool 280 n (Ico 1 280)
  have hm0 : m ≠ 0 := fun h => by simpa [h] using (mem_Ioc.mp hmW).1
  let D := markedSignature marked m
  have hpr : ∀ q ∈ D, q.Prime := fun q hq =>
    ((mem_gradePool_full_iff hn (by decide : 1 < 280)).mp (mem_filter.mp hq).1).1
  have hmin : ∀ q ∈ D, X n ^ (1/1400:ℝ) ≤ (q:ℝ) := by
    intro q hq
    obtain ⟨hpr,hl,_⟩ := (mem_gradePool_full_iff hn (by decide : 1 < 280)).mp (mem_filter.mp hq).1
    rw [Sieve.x_size hn hpr.ne_zero]
    exact Real.rpow_le_rpow_of_exponent_le (Sieve.x_gt hn).le (by norm_num [gradeLower] at hl ⊢; exact hl)
  have hd : labelProd D ∣ m := (labelProd_dvd_iff hpr hm0).mpr fun q hq =>
      (hpr q hq).mem_primeFactors (mem_filter.mp hq).2 hm0
  exact labelCard_le_of_window hn hmW (by norm_num : 0 < (1/1400:ℝ)) hmin hd
    (by norm_num : 2 ≤ (2800:ℝ)*(1/1400))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem firstLossFamily_small {δ : ℝ} (hδ : 0 < δ) (S : ℕ → Finset (Finset ℕ)) :
    ∀ η > 0, ∀ᶠ n in atTop,
      familyMass (fun q : ℕ => (q:ℝ)⁻¹) (firstLossFamily n (S n) δ) < η := by
  intro η hη
  let K : ℕ := 2^2800
  have hK : (0:ℝ) < K := by exact_mod_cast pow_pos (by decide : 0 < (2:ℕ)) 2800
  let tol := η*δ/(2*(K:ℝ))
  have htol : 0 < tol := by dsimp [tol]; positivity
  filter_upwards [eventually_ge_atTop (2:ℕ),firstOmissions_negligible htol] with n hn hsmall
  let marked := gradePool 280 n (Ico 1 280)
  let h : ℕ → ℝ := fun q => (q:ℝ)⁻¹
  let scale := (n:ℝ)/Real.log n
  have hscale : 0 < scale := by
    apply div_pos (by exact_mod_cast (show 0<n by omega))
    exact Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hk : ∀ m ∈ firstOmissions n, ((markedSignature marked m).powerset).card ≤ K := by
    intro m hm
    have hc := markedSignature_card_le hn (firstOmissions_subset n hm)
    rw [card_powerset]
    exact pow_le_pow_right₀ (by decide) hc
  have hm := signatureLoss_badMass_le (firstOmissions n) (S n)
    (fun m => (markedSignature marked m).powerset) (signatureMass h) K hk (mul_pos hδ hscale)
  simp only [mem_powerset] at hm
  have hgoal : familyMass h (firstLossFamily n (S n) δ) ≤
        (K:ℝ)*(firstOmissions n).card/(δ*scale) := hm
  apply hgoal.trans_lt
  apply (div_lt_iff₀ (mul_pos hδ hscale)).mpr
  have hb := mul_le_mul_of_nonneg_left hsmall hK.le
  have he : (K:ℝ)*(tol*scale) = (η*δ*scale)/2 := by
    dsimp [tol]; field_simp [hK.ne']
  change (K:ℝ)*(firstOmissions n).card ≤ (K:ℝ)*(tol*scale) at hb
  rw [he] at hb
  calc
    _ ≤ _ := hb
    _ < _ := by nlinarith only [mul_pos (mul_pos hη hδ) hscale]

theorem normCount_eq (n : ℕ) (hn : 2 ≤ n) (a : ℝ) (D : Finset ℕ) :
    normalizedQuotientCount n a (labelProd D) =
      ((rawQuotientRows n a D).card:ℝ)/((n:ℝ)/Real.log n) := by
  rw [normalizedQuotientCount_eq_raw]
  unfold L X
  have h₁ : (n:ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have h₂ : Real.log (n:ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1<n by omega))).ne'
  rw [Real.log_pow]
  field_simp [h₁,h₂]
  ring

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
theorem eligibleMatching_upper {μ : ℝ} (hμ : μ < 1/2) :
    ∃ C > 0, ∀ᶠ n in atTop, ∀ D ⊆ gradePool 280 n (Ico 1 280),
      (labelProd D:ℝ) ≤ X n ^ μ →
      ((matchingRows (eligibleRows n 280 1) (markedSignature (gradePool 280 n (Ico 1 280))) D).card : ℝ) ≤
        C*((n:ℝ)/Real.log n)*signatureMass (fun q : ℕ => (q:ℝ)⁻¹) D := by
  obtain ⟨C,hC,h⟩ := quotientRough_uniform (by norm_num : 0 < (1/1400:ℝ)) hμ
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with n hn hn2 D hD hsz
  let P := gradePool 280 n (Ico 1 280)
  have hpr : ∀ q ∈ D,q.Prime := fun q hq => ((mem_gradePool_full_iff hn2 (by decide : 1<280)).mp (hD hq)).1
  have hd := labelProd_pos hpr
  let scale := (n:ℝ)/Real.log n
  have hs : 0 < scale := by
    apply div_pos (by exact_mod_cast (show 0<n by omega))
    exact Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hsub : matchingRows (eligibleRows n 280 1) (markedSignature P) D ⊆
      rawQuotientRows n (1/1400) D := by
    intro m hm
    obtain ⟨hmR,hmD⟩ := mem_filter.mp hm
    have hmI := eligibleRows_subset n 280 1 hmR
    have hm0 : m ≠ 0 := fun h => by simpa [h] using (mem_Ioc.mp hmI).1
    have hdiv : labelProd D ∣ m := (labelProd_dvd_iff hpr hm0).mpr (fun q hq =>
      (hpr q hq).mem_primeFactors (mem_filter.mp (hmD hq)).2 hm0)
    have hr := (mem_filter.mp (eligibleRows_subset_rough n 280 1 hmR)).2
    refine mem_filter.mpr ⟨hmI,hdiv,IwaniecLaborde.coprime_primorial_iff.mpr ?_⟩
    intro q hq hqm
    have hq' : q ∣ m := hqm.trans ⟨labelProd D,(Nat.div_mul_cancel hdiv).symm⟩
    have ht := IwaniecLaborde.coprime_primorial_iff.mp hr q hq hq'
    rw [show gradeLower 280 1 = (1/1400:ℝ) by norm_num [gradeLower]] at ht
    exact ht
  have hc : ((matchingRows (eligibleRows n 280 1) (markedSignature P) D).card:ℝ) ≤
      (rawQuotientRows n (1/1400) D).card := by exact_mod_cast card_le_card hsub
  have hnorm := hn _ hd hsz
  rw [normCount_eq n hn2] at hnorm
  apply hc.trans
  rw [signatureMass_eq_inv_labelProd]
  have hb := (div_le_iff₀ hs).mp hnorm
  convert hb using 1
  ring

end

end LegendreFloor.RedA

end PartRawLoss
