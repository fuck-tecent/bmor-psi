import Conjectures.Goldbach.SynthTwf5over8CompressedWindowParityReduction.ZeroEstimates
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxBrickFinish

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangRefinedExcludedSemiprimeUpper/BrickAuxBrick.lean
Arbitrary fixed tuple length, small prime factors allowed down to exponent 1/50000. -/

namespace EXBrick.Brick
structure WideValid {r : ℕ} (b : Brick r) (H : ℕ) : Prop where
  ge : ∀ j, (H:ℝ)^(0.00002:ℝ) ≤ b.lo j
  ord : ∀ j, b.lo j ≤ b.hi j
  twice : ∀ j, b.hi j ≤ 2*b.lo j
  le : ∀ j, b.hi j ≤ H
  size : val b.hi ≤ 2*H
end EXBrick.Brick

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangRefinedExcludedSemiprimeUpper/BrickAuxBrickChar.lean
Arbitrary fixed tuple length, small prime factors allowed down to exponent 1/50000. -/
/- BrickAuxBrickChar -/
section

/-!
The lift of the character to the product modulus and logarithm comparison
follow BB.Count in PortWangSieveSbbSameBandPairLowerPremise.HBCharacter and
JointTenth.Pairs in RoughSemiprimeJointTenth.ProductCount, using logtrusoul's
character estimates in Dyadic2kLitHighModulusGhClosure.Part007 (Apache-2.0).
The full product of side lengths is controlled before taking the square root.
-/
open Finset Filter Goldbach.Dyadic2k.HighModulus BB.Blocks
open scoped Classical
noncomputable section
namespace EXBrick.Brick.Wide

variable {k L d H r : ℕ}

private lemma segment_lift (L u v : ℕ) (χ : DirichletCharacter ℂ d) :
    (∑ p ∈ segment L u v, χ (p : ZMod d)) =
      ∑ p ∈ Dyadic2k.P3star.primeInterval u v,
        χ.changeLevel (dvd_mul_right d L) (p : ZMod (d*L)) := by
  rw [segment, Dyadic2k.P3star.primeInterval, sum_filter, sum_filter]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime <;> simp [hp, changeLevel_natCast_mul_level, Nat.coprime_comm (m := p)]

private lemma log_lift {v : ℕ} (hd : 0 < d) (hl : 0 < L)
    (hdH : d ≤ H) (hlH : L ≤ H) (hv : 2 ≤ v) (hvH : v ≤ H) :
    Real.log (2 * ((d*L:ℕ):ℝ) * v)^2 ≤ (4 * Real.log H)^2 := by
  rw [Nat.cast_mul]
  have hH : 2 ≤ (H:ℝ) := by exact_mod_cast hv.trans hvH
  have hm : 1 ≤ 2*(d*L:ℝ)*v := by
    have h₁ : 1 ≤ (d:ℝ) := by exact_mod_cast hd
    have h₂ : 1 ≤ (L:ℝ) := by exact_mod_cast hl
    have h₃ : 1 ≤ (v:ℝ) := by exact_mod_cast (show 1 ≤ v by omega)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num)
        (one_le_mul_of_one_le_of_one_le h₁ h₂)) h₃
  have hu : 2*(d*L:ℝ)*v ≤ (H:ℝ)^4 := by
    rw [show (H:ℝ)^4 = H*(H*H:ℝ)*H by ring]
    gcongr
  have hu' := Real.log_le_log (zero_lt_one.trans_le hm) hu
  rw [Real.log_pow, Nat.cast_ofNat] at hu'
  exact pow_le_pow_left₀ (Real.log_nonneg hm) hu' _

private lemma prod_bound {R : ℕ} {b : Brick r} (hb : b.WideValid H) (hr : r ≤ R)
    (hlog : 1 ≤ Real.log H) {D : ℝ} (hD : 1 ≤ D) :
    (∏ i, D * Real.log H ^ 2 * Real.sqrt (b.hi i : ℝ)) ≤
      2 * D ^ R * Real.sqrt H * Real.log H ^ (2*R) := by
  have hh : 0 ≤ Real.log H := by linarith
  have hprod : (∏ i, Real.sqrt (b.hi i : ℝ)) ≤ 2 * Real.sqrt H := by
    rw [← Real.sqrt_prod _ (fun i _ => Nat.cast_nonneg (b.hi i)), ← Nat.cast_prod]
    have hs : (val b.hi : ℝ) ≤ 2 * H := by exact_mod_cast hb.size
    refine (Real.sqrt_le_sqrt hs).trans ?_
    rw [Real.sqrt_mul (by norm_num)]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
  have hD' : 1 ≤ D * Real.log H ^ 2 :=
    one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ hlog)
  refine (mul_le_mul (pow_le_pow_right₀ hD' hr) hprod
    (by positivity) (by have := zero_le_one.trans hD'; positivity)).trans_eq ?_
  rw [mul_pow, ← pow_mul]
  ring

private theorem char_bound_grh (R : ℕ) (hgrh : DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k : ℕ in atTop, ∀ {L r : ℕ} {b : Brick r},
      Site k L → r ≤ R → b.WideValid (2^k) → ∀ (d : ℕ) [NeZero d], d ≤ 2^k →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ b.points L, χ (val q : ZMod d)‖ ≤
        C * Real.sqrt ((2^k:ℕ):ℝ) * Real.log ((2^k:ℕ):ℝ)^(2*R) := by
  obtain ⟨C,hC,htwist⟩ := Dyadic2k.P3star.grh_prime_interval_nonprincipal hgrh
  let D := 16*C + 1
  have hD : 1 ≤ D := by unfold D; linarith
  refine ⟨2 * D^R, by unfold D; positivity, ?_⟩
  filter_upwards [logs.eventually_ge_atTop 1, casting.eventually
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.00002)).eventually_ge_atTop 2)]
    with k hlog hge L r b s hr hb d _ hd χ hχ
  have hprod : (∑ q ∈ b.points L, χ (val q : ZMod d)) =
      ∏ i, ∑ p ∈ b.side L i, χ (p : ZMod d) := by
    rw [prod_univ_sum (b.side L) (fun _ n => χ (n : ZMod d))]
    simp only [points, val, Nat.cast_prod, map_prod]
  rw [hprod, norm_prod]
  refine le_trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_) (prod_bound hb hr hlog hD)
  intro i _
  have hlo : 2 ≤ b.lo i := by exact_mod_cast hge.trans (hb.ge i)
  let _ : NeZero (d*L) := ⟨(Nat.mul_pos (NeZero.pos d) s.pos).ne'⟩
  have hχ' := mt (DirichletCharacter.changeLevel_eq_one_iff (χ:=χ) (dvd_mul_right d L)).mp hχ
  rw [side, segment_lift]
  refine (htwist _ _ hχ' _ _ hlo (hb.ord i)).trans ?_
  refine (mul_le_mul_of_nonneg_left (log_lift (NeZero.pos d) s.pos hd s.high
    (hlo.trans (hb.ord i)) (hb.le i)) (by positivity)).trans ?_
  show _ ≤ (16*C+1) * _ * _
  nlinarith only [show 0 ≤ Real.log ((2^k:ℕ):ℝ)^2 * Real.sqrt (b.hi i:ℝ) by positivity]

theorem low_character (R : ℕ) (hgrh : DirichletGRH) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L → ∀ {r : ℕ}, r ≤ R →
      ∀ b : Brick r, b.WideValid (2^k) → ∀ {d : ℕ} [NeZero d], d ≤ 2^k →
      ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ b.points L, χ (val q : ZMod d)‖ ≤ ((2^k : ℕ):ℝ)^(0.501:ℝ) := by
  obtain ⟨C,hC,h⟩ := char_bound_grh R hgrh
  filter_upwards [h, casting.eventually (abl_eventually_logPower_mul_le_rpow
    (2*R) hC (η:=0.001) (by norm_num))] with k h₁ h₂ L s r hr b hb d _ hd χ hχ
  refine (h₁ s hr hb d hd χ hχ).trans ?_
  rw [mul_right_comm, show (0.501:ℝ) = 0.001 + 1/2 by norm_num,
    Real.rpow_add (by positivity), Real.sqrt_eq_rpow]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

end EXBrick.Brick.Wide
end

end

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangRefinedExcludedSemiprimeUpper/BrickAuxBrickLow.lean
Arbitrary fixed tuple length, small prime factors allowed down to exponent 1/50000. -/
/- BrickAuxBrickLow -/
section

/-!
Small moduli for a full prime rectangle. The orthogonality calculation and
the summation over the modulus support adapt our previous
PortWangSieveSbbSameBandPairLowerPremise.HBLow (HBCharacter and HBLow).
The former follows logtrusoul's
Dyadic2kLitHighModulusRemainingFreqBound.SubrootBilinear, the latter
WeakChenLi2026S2SieveLower.LongFactors, goldbach-proofs
64cc7901a8629e7d3865e45143b165b6924d9e6c, Apache-2.0.
The kernel is evaluated at the product of every tuple, without imposing
an upper bound by the target.
-/

open Goldbach.Dyadic2k.HighModulus Finset Filter
open Wang2.Pack (Weight Small Capped save)
open BB.Blocks
open scoped Classical
noncomputable section
namespace EXBrick.Brick.Wide

private lemma kernel_sum {H r : ℕ} [NeZero r] (hcop : H.Coprime r) (x : ℕ) :
    (hbKernel H r x : ℂ) =
      ((r.totient : ℂ)⁻¹) *
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ r)).filter (fun χ => 1 < χ.conductor),
          χ ((H : ZMod r)⁻¹) * χ (x : ZMod r) := by
  have ha : IsUnit (H : ZMod r) := (ZMod.isUnit_iff_coprime H r).mpr hcop
  have hφ : (r.totient : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos r)).ne'
  rw [nonprincipal_character_sum ha (x : ZMod r)]
  have hmod : ((H : ZMod r) = (x : ZMod r)) ↔ (x % r = H % r) := by
    rw [ZMod.natCast_eq_natCast_iff', eq_comm]
  have hunit : IsUnit (x : ZMod r) ↔ x.Coprime r := ZMod.isUnit_iff_coprime x r
  unfold hbKernel
  simp only [hmod, hunit]
  split_ifs <;> push_cast <;> field_simp [hφ] <;> ring

private theorem err_le {r L d : ℕ} [NeZero d] (z : Brick r) (hc : L.Coprime d)
    {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ q ∈ z.points L, χ (val q : ZMod d)‖ ≤ b) :
    |z.err L d| ≤ b := by
  let S := (univ : Finset (DirichletCharacter ℂ d)).filter (fun χ => 1 < χ.conductor)
  have he : (z.err L d : ℂ) = (d.totient : ℂ)⁻¹ *
      ∑ χ ∈ S, χ ((L : ZMod d)⁻¹) * ∑ q ∈ z.points L, χ (val q : ZMod d) := by
    simp only [err,Complex.ofReal_sum,kernel_sum hc,mul_sum]
    rw [sum_comm (s:=S)]
  have hc' : S.card ≤ d.totient := by
    apply (card_le_univ S).trans
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos d)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he, norm_mul, norm_inv, Complex.norm_natCast]
  apply (inv_mul_le_iff₀ hφ).mpr
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => b) ?_).trans ?_)
  · intro χ hχ
    have hn : χ ≠ 1 := by
      intro ht
      have ht' := (mem_filter.mp hχ).2
      simp [ht,DirichletCharacter.conductor_one] at ht'
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans
      (h χ hn)
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') hb

theorem low_sum (R a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∀ {r : ℕ}, r ≤ R → ∀ b : Brick r, b.WideValid (2^k) →
      ∀ w : Weight, Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.49501 w →
        (∑ d ∈ Icc 1 (2^k), |w d * b.err L d|) ≤ save (2^k) a := by
  filter_upwards [low_character R Compressed.zerosOnLine, dyadic.eventually r6_large,r6_slow 1,logs.eventually_ge_atTop 1,
    casting.eventually (abl_eventually_logPower_mul_le_rpow a (C:=1)
      (by norm_num) (η:=0.001) (by norm_num))]
    with k hχ hh hs hl hap L s r hr b hb w hu hz hw
  let H := (2^k:ℕ)
  have : R6Large H := hh
  have he : 0 < Real.log H := zero_lt_one.trans_le hl
  have hv : R6Up H (Real.log H ^ a) 0.001 := ⟨by positivity,by simpa only [one_mul] using hap⟩
  let S := (Icc 1 H).filter fun d => w d ≠ 0
  let f (d : ℕ) := |w d * b.err L d|
  have heq : (∑ d ∈ Icc 1 H, f d) = ∑ d ∈ S, f d := by
    symm
    refine sum_subset (filter_subset _ _) (fun d hd hn => ?_)
    have h0 : w d = 0 := not_not.mp (fun h' => hn (mem_filter.mpr ⟨hd,h'⟩))
    simp [f,h0]
  have hm : R6Up H S.card 0.49501 :=
    mass_card (fun i hi => ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,hw i (mem_filter.mp hi).2⟩)
  have hf (i : ℕ) (hi : i ∈ S) : R6Up H |f i| (r6ι+0.501) := by
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    obtain ⟨hi₀,hi₁⟩ := mem_Icc.mp hi
    have : NeZero i := ⟨Nat.one_le_iff_ne_zero.mp hi₀⟩
    unfold f
    rw [abs_abs,abs_mul]
    exact ((tau_bound hs hi₀ hi₁).of_le (abs_nonneg _) (by simpa using hz i)).times
      ⟨abs_nonneg _,err_le b (hu _ hn) (by positivity) (hχ L s hr b hb hi₁)⟩
  change (∑ d ∈ Icc 1 H, f d) ≤ _
  rw [heq]
  apply le_of_abs_le
  exact (le_div_iff₀ (by positivity)).mpr
    ((((sum_up hm hf).times hv).raise (b:=1) (by norm_num [r6ι])).le.trans_eq
      (Real.rpow_one _))

theorem low_bill (R a : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, Site k L →
      ∀ {r : ℕ}, r ≤ R → ∀ b : Brick r, b.WideValid (2^k) →
      ∀ w : Weight, Wang2.Pack.Unit L w → Small 1 w → Capped (2^k) 0.49501 w →
        |b.bill (2^k) L w| ≤ save (2^k) a := by
  filter_upwards [low_sum R a] with k h L s r hr b hb w hu hz hw
  rw [bill,Wang2.Pack.assess]
  exact (Finset.abs_sum_le_sum_abs ..).trans (h L s hr b hb w hu hz hw)

end EXBrick.Brick.Wide
end

end

/- Adapted under Apache-2.0 from @gfhdhytghd, Goldbach-Proofs
https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/b2a343c18a578b18e8350e71caf5dbe8dd171e4b/lean/Conjectures/Goldbach/PortWangRefinedExcludedSemiprimeUpper/BrickAuxBrickDefect.lean
Arbitrary fixed tuple length, small prime factors allowed down to exponent 1/50000. -/
/- BrickAuxBrickDefect -/
section

/-! A bad modulus shares a large prime with the product of the marked primes.
Use the harmonic common-divisor estimate from Goldbach-Proofs,
PortWangSieveSbbSameBandPairLowerPremise.DualZeroBase and the simultaneous
logarithm and divisor bound in SelSlow. -/

open Finset Filter BB.Second BB.Spectrum.Sel
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Wang2.Pack (Weight Small)

namespace EXBrick.Brick.Wide

private lemma cost_le {w : Weight} (hw : Small 1 w) {Q : ℝ} {d : ℕ} (hd : 0 < d)
    (ht : (d.divisors.card : ℝ) ≤ Q) : |w d| / (d.totient : ℝ) ≤ Q^2 / (d:ℝ) := by
  have hw' := hw d
  rw [pow_one] at hw'
  have hφ : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr hd
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hc : (d:ℝ) ≤ (d.totient:ℝ) * d.divisors.card := by
    exact_mod_cast (fouvryTau_two d ▸ le_totient_mul_fouvryTau_two d)
  rw [div_le_div_iff₀ hφ hd']
  calc
    _ ≤ (d.divisors.card:ℝ) * ((d.totient:ℝ) * d.divisors.card) :=
      mul_le_mul hw' hc hd'.le (by positivity)
    _ = (d.divisors.card:ℝ)^2 * d.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2) hφ.le

private lemma large_common {r L H d : ℕ} {b : Brick r} (hb : b.WideValid H)
    {q : Fin r → ℕ} (hq : q ∈ b.points L) (hv : 0 < val q) (h : ¬(val q).Coprime d) :
    (H:ℝ)^(0.00002:ℝ) ≤ ramCap 1 (val q) d := by
  have hp (j : Fin r) := mem_filter.mp (Fintype.mem_piFinset.mp hq j)
  obtain ⟨j,hj⟩ : ∃ j, q j ∣ d := by
    by_contra! hh
    exact h (Nat.Coprime.prod_left fun j _ => (hp j).2.1.coprime_iff_not_dvd.mpr (hh j))
  have hmem : q j ∈ (val q).divisors :=
    Nat.mem_divisors.mpr ⟨dvd_prod_of_mem q (mem_univ j), hv.ne'⟩
  unfold ramCap
  refine le_trans ?_ (single_le_sum (f := fun l => if l ∣ 1 * d then (l:ℝ) else 0)
    (fun i _ => by split <;> positivity) hmem)
  rw [one_mul, ite_eq_left hj]
  exact (hb.ge j).trans (by exact_mod_cast (mem_Ioc.mp (hp j).1).1.le)

private lemma defect_bound {r H L : ℕ} {Q : ℝ} (hH : 0 < H)
    (hQ : Budget (H^10) Q) (hpow : Q^8 = (H:ℝ)^(0.00002:ℝ))
    {b : Brick r} (hb : b.WideValid H) {w : Weight} (hw : Small 1 w)
    {q : Fin r → ℕ} (hq : q ∈ b.points L) :
    defectSum H (val q) w * Q^8 ≤ Q^4 := by
  have hp (j : Fin r) := mem_filter.mp (Fintype.mem_piFinset.mp hq j)
  have hv : 0 < val q := prod_pos fun j _ => (hp j).2.1.pos
  have hu : val q ≤ 2 * H :=
    le_trans (prod_le_prod fun j _ => (mem_Ioc.mp (hp j).1).2) hb.size
  have hu' : 2*H ≤ 4 * (H^10)^2 :=
    Nat.mul_le_mul (by decide) ((Nat.le_self_pow (by decide : 10 ≠ 0) H).trans
      (Nat.le_self_pow (by decide : 2 ≠ 0) _))
  have hpos : 0 < Q := lt_of_lt_of_le (by norm_num) hQ.const
  have hh : (∑ d ∈ Ioc 0 H, ramCap 1 (val q) d / d) ≤ Q*Q := by
    have ht := ramCap_harm 1 H hv
    rw [Nat.gcd_one_right, Nat.cast_one, mul_one] at ht
    have h1 : 1 + Real.log H ≤ Q := by
      have hle : H ≤ 2 * H^10 := by have := Nat.le_self_pow (by decide : 10 ≠ 0) H; omega
      exact le_trans (add_le_add_right (Real.log_le_log
        (by exact_mod_cast hH) (by exact_mod_cast hle)) 1) hQ.log
    exact ht.trans (mul_le_mul (hQ.tau _ (hu.trans hu')) h1
      (add_nonneg zero_le_one (Real.log_natCast_nonneg H)) hpos.le)
  calc
    _ ≤ ∑ d ∈ Icc 1 H with ¬(val q).Coprime d, Q^2 * (ramCap 1 (val q) d / d) := by
      rw [defectSum,sum_mul]
      refine sum_le_sum fun d hd => ?_
      obtain ⟨hd,hd'⟩ := mem_filter.mp hd
      obtain ⟨hd₁,hd₂⟩ := mem_Icc.mp hd
      have ht := cost_le hw hd₁ (hQ.tau d ((show d ≤ 2*H by omega).trans hu'))
      rw [hpow]
      exact (mul_le_mul ht (large_common hb hq hv hd') (by positivity) (by positivity)).trans_eq
        (by ring)
    _ ≤ ∑ d ∈ Ioc 0 H, Q^2 * (ramCap 1 (val q) d / d) :=
      sum_le_sum_of_subset_of_nonneg
        (fun d hd => mem_Ioc.mpr (mem_Icc.mp (mem_filter.mp hd).1))
        (fun d _ _ => mul_nonneg (sq_nonneg _) (div_nonneg (ramCap_nonneg _ _ _) (by positivity)))
    _ ≤ Q^2 * (Q*Q) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = _ := by ring

private lemma absorb {H L : ℕ} {Q : ℝ} (hL : 1 < L) (hu : L ≤ H)
    (hQ : Budget (H^10) Q) (hbig : 32 ≤ Q) {z : ℝ} (hz : z * Q^8 ≤ Q^4) :
    z ≤ 0.0001 * brPrice L := by
  have hL' : (1:ℝ) < L := by exact_mod_cast hL
  have hlog : 0 < Real.log L := Real.log_pos hL'
  have hl : Real.log L ≤ Q := by
    have hle : L ≤ 2 * H^10 := by have := Nat.le_self_pow (by decide : 10 ≠ 0) H; omega
    have ht := Real.log_le_log (zero_lt_one.trans hL') (show (L:ℝ) ≤ (2*H^10:ℕ) by
      exact_mod_cast hle)
    linarith only [ht,hQ.log]
  have hp : 0 < Q := by linarith
  have hpow : 1 ≤ 0.0001 * WangSieve.sing L * Q^3 := by
    have h1 := mul_le_mul_of_nonneg_left (WangSieve.sing_half L) (by norm_num : (0:ℝ) ≤ 0.0001)
    exact le_trans (by norm_num : (1:ℝ) ≤ 0.0001*(1/2)*32^3)
      (mul_le_mul h1 (pow_le_pow_left₀ (by norm_num) hbig 3) (by norm_num)
        (le_trans (by norm_num) h1))
  rw [brPrice, ← mul_div_assoc, le_div_iff₀ hlog]
  apply le_of_mul_le_mul_right _ (show 0 < Q^8 by positivity)
  calc
    _ = z * Q^8 * Real.log L := by ring
    _ ≤ Q^4 * Q := mul_le_mul hz hl hlog.le (by positivity)
    _ = 1 * Q^5 := by ring
    _ ≤ (0.0001 * WangSieve.sing L * Q^3) * Q^5 :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

theorem defect_le : ∀ᶠ k : ℕ in atTop, ∀ L : ℕ, BB.Blocks.Site k L →
    ∀ {r : ℕ}, ∀ b : Brick r, b.WideValid (2^k) →
    ∀ w : Wang2.Pack.Weight, Wang2.Pack.Small 1 w → ∀ q ∈ b.points L,
    defectSum (2^k) (val q) w ≤ 0.0001 * brPrice L := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.000025/10)).comp BB.Blocks.casting
  filter_upwards [BB.Blocks.dyadic.eventually (budget_eventually 0.000025 (by norm_num)),
    ht.eventually_ge_atTop 32] with k hd hbig L s r b hb w hw q hq
  have hL : 1 < L := by have := s.big; omega
  apply absorb hL s.high hd hbig
  apply defect_bound (by positivity) hd _ hb hw hq
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

end EXBrick.Brick.Wide

end
