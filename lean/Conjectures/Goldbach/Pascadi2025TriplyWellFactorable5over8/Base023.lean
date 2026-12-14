import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base003
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough004
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Spectral022
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Base001
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispBulkDefs

-- Fixed-residue adaptation of LiftGeometry, Frequency, ShiftPower, Defs.
section SourceLiftGeometry

open Filter Real TwinSwitch.Disp DistributionSwitch
noncomputable section
namespace Pascal
namespace Lift

variable {a P X M N Q R S : ℕ} {η : ℝ}

structure Ready (a P : ℕ) (η : ℝ) (X : ℕ) : Prop where
  large : 1 < X
  extra : 16*(a:ℝ) ≤ (X:ℝ)^(η/10^6)
  gain : 2*(a:ℝ)*log X^P ≤ (X:ℝ)^(η/1000)

theorem ready (a P : ℕ) (hη : 0 < η) :
    ∀ᶠ X : ℕ in atTop, Ready a P η X := by
  have ha := (tendsto_rpow_atTop (show 0 < η/10^6 by positivity)).eventually_ge_atTop (16*(a:ℝ))
  have hp := ((isLittleO_log_rpow_rpow_atTop (P:ℝ) (show 0 < η/1000 by positivity)).const_mul_left
    (2*(a:ℝ))).eventuallyLE
  filter_upwards [eventually_gt_atTop 1,tendsto_natCast_atTop_atTop.eventually ha,
    tendsto_natCast_atTop_atTop.eventually hp] with X hx he hg
  refine ⟨hx,he,?_⟩
  have hlog : 0 ≤ log (X:ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hx.le)
  simpa only [Real.rpow_natCast,Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ 2*(a:ℝ) * log X^P by positivity),
    abs_of_nonneg (show 0 ≤ (X:ℝ)^(η/1000) by positivity)] using hg

lemma quot_ge {y z : ℕ} (hz : 0 < z) (h : z ≤ y) :
    (y:ℝ) ≤ 2*(z:ℝ)*((y/z:ℕ):ℝ) := by
  have h₁ := Nat.mod_lt y hz
  have h₂ := Nat.div_add_mod y z
  have h₃ : z ≤ z * (y/z) := Nat.le_mul_of_pos_right _ (Nat.div_pos h hz)
  have : y ≤ 2*z*(y/z) := by rw [mul_assoc]; omega
  exact_mod_cast this

lemma short_length (b : Scales η P X M N Q R S) (hx : 1 < X) :
    (X:ℝ)^(59/1000:ℝ) ≤ ((N*R:ℕ):ℝ) ∧
    ((N*R:ℕ):ℝ) ≤ (X:ℝ)^(3/8:ℝ) ∧ N*R ≤ X := by
  have hx' : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr hx.le
  have hx₀ := zero_lt_one.trans_le hx'
  have h : ((N*R:ℕ):ℝ) ≤ (X:ℝ)^(3/8:ℝ) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ (N:ℝ) * (X:ℝ)^(3/8-log N/log X) := by gcongr; exact b.Rle
      _ = _ := by
        rw [rpow_sub hx₀, Rough.short_exponent hx b.Npos]
        have hn := b.Npos
        field_simp
  refine ⟨b.lower.trans (by exact_mod_cast Nat.le_mul_of_pos_right N b.Rpos),h,?_⟩
  have hz : (X:ℝ)^(3/8:ℝ) ≤ (X:ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx' (by norm_num : (3/8:ℝ) ≤ 1))
  exact_mod_cast h.trans hz

lemma liftedQ (b : Scales η P X M N Q R S) (h : Ready a P η X)
    (ha : 1 ≤ a) (he : 0 < η) :
    a ≤ Q*R ∧ (X:ℝ)^(1/2-(η/8)/10000) ≤ 8*((Q*R/a:ℕ):ℝ)*1*S := by
  have hx : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr h.large.le
  have hx₀ := zero_lt_one.trans_le hx
  have hb := b.high
  push_cast at hb
  have ha₀ : 0 < (a:ℝ) := Nat.cast_pos.mpr ha
  have hs : 0 < (S:ℝ) := Nat.cast_pos.mpr b.Spos
  have hqa : (a:ℝ) ≤ (Q:ℝ)*R := by
    apply le_of_mul_le_mul_right _ (show 0 < 8*(S:ℝ) by positivity)
    calc
      _ ≤ (X:ℝ)^(η/10^6)*(X:ℝ)^(1/4-η/2) := by
        rw [← mul_assoc]
        gcongr
        · exact le_trans (by linarith : (a:ℝ)*8 ≤ 16*a) h.extra
        · exact b.Sle
      _ ≤ (X:ℝ)^(1/2-η/10^8) := by
        rw [← rpow_add hx₀]
        exact rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ _ := hb.trans_eq (by ring)
  have hq : a ≤ Q*R := by exact_mod_cast hqa
  refine ⟨hq,?_⟩
  have hf := quot_ge ha hq
  rw [Nat.cast_mul] at hf
  apply le_of_mul_le_mul_left _ (show 0 < 2*(a:ℝ) by positivity)
  calc
    _ ≤ (X:ℝ)^(η/10^6)*(X:ℝ)^(1/2-(η/8)/10000) :=
      mul_le_mul_of_nonneg_right ((by linarith : 2*(a:ℝ) ≤ 16*a).trans h.extra) (by positivity)
    _ ≤ (X:ℝ)^(1/2-η/10^8) := by
      rw [← rpow_add hx₀]
      exact rpow_le_rpow_of_exponent_le hx (by linarith)
    _ ≤ _ := hb.trans (by
      have hb' := mul_le_mul_of_nonneg_right hf hs.le
      linarith only [hb'])

lemma movedM (b : Scales η P X M N Q R S) (hx : 1 < X) :
    (R:ℝ) * ((X/(N*R):ℕ):ℝ) ≤ log X^P * M := by
  have hx' : 1 < (X:ℝ) := Nat.one_lt_cast.mpr hx
  have hL := log_pos hx'
  have he := (div_le_iff₀ (pow_pos hL P)).mp b.close
  have hi : (N:ℝ) * R * ((X/(N*R):ℕ):ℝ) ≤ X := by
    exact_mod_cast Nat.mul_div_le X (N*R)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr b.Npos)
  linarith only [hi,he]

lemma cap (b : Scales η P X M N Q R S) (h : Ready a P η X)
    (ha : 1 ≤ a) (he : 0 < η) :
    2*dispY X (η/100)*baseModulus Q R S/M ≤
      2*dispY X (η/8)*baseModulus (Q*R/a) 1 S / ((X/(N*R):ℕ):ℝ) := by
  have hx : 1 < (X:ℝ) := Nat.one_lt_cast.mpr h.large
  have hx₀ := zero_lt_one.trans hx
  have hM := b.Mpos
  have hM' := Nat.div_pos (short_length b h.large).2.2 (Nat.mul_pos b.Npos b.Rpos)
  have hq := quot_ge ha (liftedQ b h ha he).1
  rw [Nat.cast_mul] at hq
  have ht : dispY X (η/100) * (2*(a:ℝ)*log X^P) ≤ dispY X (η/8) := by
    unfold dispY
    apply (mul_le_mul_of_nonneg_left h.gain (Real.rpow_nonneg hx₀.le ((η/100)/100))).trans
    rw [← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hm := movedM b h.large
  have hL := log_pos hx
  have hy : 0 < dispY X (η/100) := by unfold dispY; positivity
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  unfold baseModulus
  push_cast
  calc
    _ = 2*dispY X (η/100)*((Q:ℝ)*R)*((R:ℝ)*((X/(N*R):ℕ):ℝ))*S^2 := by ring
    _ ≤ 2*dispY X (η/100)*(2*(a:ℝ)*((Q*R/a:ℕ):ℝ))*(log X^P * M)*S^2 := by gcongr
    _ = (dispY X (η/100)*(2*(a:ℝ)*log X^P))*(2*((Q*R/a:ℕ):ℝ)*S^2*M) := by ring
    _ ≤ dispY X (η/8)*(2*((Q*R/a:ℕ):ℝ)*S^2*M) :=
      mul_le_mul_of_nonneg_right ht (by positivity)
    _ = _ := by ring

theorem regular (a : ℕ) (b : Scales η P X M N Q R S) (h : 1 < X)
    (he : 0 < η) (hu : η ≤ 1/10000) :
    ∃ t : ℝ, 1/20 ≤ t ∧ t ≤ 1 ∧
      DistributionShape.TripleShape (η/8) t (t-η/4) 0 (1/4-η/2) ∧
      (X:ℝ)^t = ((N*R:ℕ):ℝ) ∧
      ((Q*R/a:ℕ):ℝ) ≤ 2*(X:ℝ)^(t-η/4) := by
  let t := log ((N*R:ℕ):ℝ)/log X
  have hx : 1 < (X:ℝ) := Nat.one_lt_cast.mpr h
  have h₀ := zero_lt_one.trans hx
  have ht : (X:ℝ)^t = ((N*R:ℕ):ℝ) := Rough.short_exponent h (Nat.mul_pos b.Npos b.Rpos)
  obtain ⟨hl,hh,_⟩ := short_length b h
  have ht₁ : 59/1000 ≤ t := (rpow_le_rpow_left_iff hx).mp (hl.trans_eq ht.symm)
  have ht₂ : t ≤ 3/8 := (rpow_le_rpow_left_iff hx).mp (ht.trans_le hh)
  refine ⟨t,by linarith,by linarith,?_,ht,?_⟩
  · constructor <;> linarith
  · have hQ := b.Qle
    rw [rpow_sub h₀, Rough.short_exponent h b.Npos] at hQ
    rw [rpow_sub h₀,ht,Nat.cast_mul]
    calc
      _ ≤ (Q:ℝ)*R := by exact_mod_cast Nat.div_le_self (Q*R) a
      _ ≤ ((N:ℝ)/(X:ℝ)^(η/4))*R := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ ≤ _ := by rw [div_mul_eq_mul_div]; exact le_mul_of_one_le_left (by positivity) (by norm_num)

end Lift
end Pascal
end

end SourceLiftGeometry

section SourceFrequency

noncomputable section
open Finset TwinSwitch.ETwo DistributionSwitch
open scoped Classical ComplexConjugate

namespace Pascal

private lemma shiftInner_le {a S f b c t d : ℕ} (hc : 0 < c)
    (htd : t*d = 2)
    (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (hv : ∀ s ∈ Icc S (2*S), v s ≠ 0 → Odd s) :
    ‖shiftInner a S freq v g f b c‖^2 ≤
      ‖wFourInner S freq v g (a*f) (b*t) (c*d)‖^2 := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at htd
  have ht2 : t ∣ 2 := ⟨d,htd.symm⟩
  have hd2 : d ∣ 2 := ⟨t,by rw [mul_comm,htd]⟩
  rw [shiftInner]
  split
  next h =>
    obtain ⟨hb,hc',hbc⟩ := h
    have htc := (Nat.coprime_two_left.mpr hc').coprime_dvd_left ht2
    have hbd := (Nat.coprime_two_right.mpr hb).coprime_dvd_right hd2
    have hcop : t.Coprime d := by
      rcases (Nat.dvd_prime Nat.prime_two).mp ht2 with h | h
      · simp [h]
      · have : d = 1 := by rw [h] at htd; omega
        simp [this]
    have hlarge : (b*t).Coprime (c*d) :=
      (hbc.mul_right hbd).mul_left (htc.mul_right hcop)
    rw [wFourInner,ite_eq_left hlarge]
    apply le_of_eq
    refine congrArg (fun z : ℂ => ‖z‖^2) ?_
    apply sum_congr rfl
    intro s hs
    by_cases hvs : v s = 0
    · simp [hvs]
    have hsd := (Nat.coprime_two_right.mpr (hv s hs hvs)).coprime_dvd_right hd2
    by_cases hsc : s.Coprime c
    · rw [ite_eq_left hsc, ite_eq_left (hsc.mul_right hsd)]
      refine congrArg (fun z : ℂ => v s * z) ?_
      apply sum_congr rfl
      intro h _
      have hcop' : (b*s*t).Coprime (c*d) := by
        rw [mul_right_comm]
        exact hlarge.mul_left (hsc.mul_right hsd)
      rw [phaseInv_scale hc hd hcop', mul_right_comm b s t,
        show (a:ℤ)*h*f*t*d = 2*h*((a*f:ℕ):ℤ) by
          rw [mul_assoc _ (t:ℤ), ← Nat.cast_mul, htd]
          push_cast
          ring]
    · rw [ite_eq_right hsc, ite_eq_right (fun h => hsc (Nat.coprime_mul_iff_right.mp h).1)]
  next => rw [norm_zero, zero_pow (by decide : 2 ≠ 0)]; positivity

private abbrev Triple := ℕ × ℕ × ℕ

private def liftKey (a t d : ℕ) (k : Triple) : Triple :=
  (a*k.1,k.2.1*t,k.2.2*d)

private theorem liftKey_inj {a t d : ℕ} (ha : 0 < a) (ht : 0 < t) (hd : 0 < d) :
    Function.Injective (liftKey a t d) := by
  rintro ⟨f,b,c⟩ ⟨f',b',c'⟩ he
  simp only [liftKey, Prod.mk.injEq] at he ⊢
  exact ⟨Nat.eq_of_mul_eq_mul_left ha he.1,
    Nat.eq_of_mul_eq_mul_right ht he.2.1, Nat.eq_of_mul_eq_mul_right hd he.2.2⟩

private theorem encodes_f {a f N Q R : ℕ} (ha : 0 < a) (hQ : a ≤ Q*R)
    (hf : f ∈ Icc 1 (2*N/Q)) :
    a*f ∈ Icc 1 (2*(N*R)/(Q*R/a)) := by
  obtain ⟨hf,hf'⟩ := mem_Icc.mp hf
  refine mem_Icc.mpr ⟨Nat.mul_pos ha hf, (Nat.le_div_iff_mul_le (Nat.div_pos hQ ha)).mpr ?_⟩
  calc
    a*f*(Q*R/a) = f*(Q*R/a*a) := by ring
    _ ≤ f*(Q*R) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
    _ = (f*Q)*R := by ring
    _ ≤ 2*N*R := Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right Q hf').trans (Nat.div_mul_le_self _ _))
    _ = 2*(N*R) := by ring

private theorem block_le {a S t d : ℕ} (ha : 0 < a) (htd : t*d = 2) (U V : Finset Triple)
    (hpos : ∀ k ∈ U, 0 < k.2.2)
    (hUV : ∀ k ∈ U, liftKey a t d k ∈ V)
    (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (hv : ∀ s ∈ Icc S (2*S), v s ≠ 0 → Odd s) :
    ∑ k ∈ U, ‖shiftInner a S freq v g k.1 k.2.1 k.2.2‖^2 ≤
      ∑ k ∈ V, ‖wFourInner S freq v g k.1 k.2.1 k.2.2‖^2 := by
  have ht : 0 < t := Nat.pos_of_ne_zero fun h => by simp [h] at htd
  have hd : 0 < d := Nat.pos_of_ne_zero fun h => by simp [h] at htd
  apply sum_le_sum_of_injOn (liftKey a t d) (liftKey_inj ha ht hd).injOn
  · intro k hk
    obtain ⟨k',hk',rfl⟩ := mem_image.mp hk
    exact hUV k' hk'
  · exact fun k hk => shiftInner_le (hpos k hk) htd freq v g hv
  · exact fun _ _ _ => sq_nonneg _

theorem shiftFour_le {a N Q R S : ℕ} (ha : 0 < a) (hN : 0 < N)
    (hR : 0 < R) (hS : 0 < S) (hQ : a ≤ Q*R)
    (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (hv : ∀ s ∈ Icc S (2*S), v s ≠ 0 → Odd s) :
    shiftFour a N Q R S freq v g ≤
      wFour (N*R) (Q*R/a) 1 S freq v g + wFour (2*(N*R)) (Q*R/a) 1 S freq v g := by
  let p : Triple → Prop := fun k => k.2.1 ≤ 2*(N*R)
  have hp : ∀ k ∈ DispLabel.keyWindow N Q R S, 0 < k.2.2 := by
    intro k hk
    exact (Nat.mul_pos (Nat.mul_pos hN hR) hS).trans_le
      (mem_Icc.mp (mem_product.mp (mem_product.mp hk).2).2).1
  rw [shiftFour, ← sum_filter_add_sum_filter_not _ p]
  apply add_le_add
  · refine block_le (t:=2) (d:=1) ha (by decide) _ _
      (fun k hk => hp k (mem_filter.mp hk).1) ?_ freq v g hv
    rintro ⟨f,b,c⟩ hk
    simp only [p, mem_filter, DispLabel.keyWindow, mem_product] at hk
    obtain ⟨⟨hf,hb,hc⟩,hbb⟩ := hk
    simp only [liftKey, DispLabel.keyWindow, mem_product, mul_one]
    exact ⟨encodes_f ha hQ hf, mem_Icc.mpr (by obtain ⟨_,_⟩ := mem_Icc.mp hb; omega), hc⟩
  · refine block_le (t:=1) (d:=2) ha (by decide) _ _
      (fun k hk => hp k (mem_filter.mp hk).1) ?_ freq v g hv
    rintro ⟨f,b,c⟩ hk
    simp only [p, mem_filter, DispLabel.keyWindow, mem_product] at hk
    obtain ⟨⟨hf,hb,hc⟩,hbb⟩ := hk
    simp only [liftKey, DispLabel.keyWindow, mem_product, mul_one, mem_Icc]
    obtain ⟨hfl,hfu⟩ := mem_Icc.mp (encodes_f ha hQ hf)
    obtain ⟨hbl,hbu⟩ := mem_Icc.mp hb
    obtain ⟨hcl,hcu⟩ := mem_Icc.mp hc
    exact ⟨⟨hfl,hfu.trans (Nat.div_le_div_right (by omega))⟩,
      ⟨by omega,by omega⟩, by rw [mul_assoc 2 (N*R) S]; omega⟩

end Pascal
end

end SourceFrequency

section SourceShiftPower

open Filter Real TwinSwitch.Disp DistributionSwitch
noncomputable section
namespace Pascal
open Lift

set_option maxHeartbeats 1800000 in
theorem shift_power (a P : ℕ) {η : ℝ}
    (ha : 1 ≤ a) (hη : 0 < η) (hη' : η ≤ 1/10000) :
    ShiftPower a P η := by
  obtain ⟨C,hC,hw⟩ := Spectral.wFour_power (κ := 1/20) (μ := η/8)
    (by norm_num) (by positivity) (by linarith)
  refine ⟨5*C, by positivity, ?_⟩
  filter_upwards [ready a P hη, tendsto_natCast_atTop_atTop.eventually hw] with X hx h
  intro M N Q R S L b hl hcap σ D ω hD hodd hσ hω
  have hx' : 1 < (X:ℝ) := Nat.one_lt_cast.mpr hx.large
  have hx₀ := zero_lt_one.trans hx'
  have hb := Nat.mul_pos b.Npos b.Rpos
  have hb' := (short_length b hx.large).2.2
  have hbM : 0 < X/(N*R) := Nat.div_pos hb' hb
  have hprod := quot_ge hb hb'
  have hprod' : ((N*R:ℕ):ℝ) * ((X/(N*R):ℕ):ℝ) ≤ (X:ℝ) := by
    exact_mod_cast Nat.mul_div_le X (N*R)
  obtain ⟨t,ht,ht',hs,he,hq⟩ := regular a b hx.large hη hη'
  obtain ⟨hqr,hh⟩ := liftedQ b hx ha hη
  have hH := hcap.trans (cap b hx ha hη)
  have hS : (S:ℝ) ≤ 2*(X:ℝ)^(1/4-η/2) :=
    b.Sle.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hω' : |ω| * (L:ℝ) ≤ 12*dispY X (η/8) := by
    apply hω.trans
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hx'.le
      (by linarith : η/100/100 ≤ η/8/100)) (by norm_num)
  have applyAt (B : ℕ) (h₁ : N*R ≤ B) (h₂ : B ≤ 2*(N*R)) :
      wFour B (Q*R/a) 1 S (positiveFreq L) σ (positiveFreqWeight L ω) ≤
        C*D^2*(B:ℝ)^2*(1:ℝ)^2*S^3*(X:ℝ)^(-((η/8)/10)) := by
    have h₁' : ((N*R:ℕ):ℝ) ≤ B := by exact_mod_cast h₁
    have h₂' : (B:ℝ) ≤ 2*((N*R:ℕ):ℝ) := by exact_mod_cast h₂
    have hB : (X:ℝ)^t/2 ≤ B := by rw [he]; linarith
    have hB' := h₂'.trans_eq (congrArg ((2:ℝ)*·) he.symm)
    have hM : (X:ℝ)/3 ≤ (B:ℝ)*((X/(N*R):ℕ):ℝ) := by
      have hd := mul_le_mul_of_nonneg_right h₁' (Nat.cast_nonneg (α := ℝ) (X/(N*R)))
      linarith only [hprod, hd, hx₀]
    have hM' : (B:ℝ)*((X/(N*R):ℕ):ℝ) ≤ 2*X := by
      have hd := mul_le_mul_of_nonneg_right h₂' (Nat.cast_nonneg (α := ℝ) (X/(N*R)))
      linarith only [hd,hprod']
    simpa only [Nat.cast_one] using
      h (M:=X/(N*R)) (N:=B) (Q:=Q*R/a) (R:=1) (S:=S) (H:=L)
        ht ht' hs hB hB' hM hM' hq (by norm_num) hS
        (by simpa only [Nat.cast_one] using hh)
        hbM (hb.trans_le h₁) (Nat.div_pos hqr ha) le_rfl b.Spos hl
        hH σ D ω hD hσ hω'
  have hbound := add_le_add (applyAt (N*R) le_rfl (by omega))
    (applyAt (2*(N*R)) (by omega) le_rfl)
  apply (shiftFour_le ha b.Npos b.Rpos b.Spos hqr (positiveFreq L) σ
    (positiveFreqWeight L ω) hodd).trans
  apply hbound.trans
  push_cast
  calc
    _ = 5*C*D^2*(N:ℝ)^2*R^2*S^3*(X:ℝ)^(-((η/8)/10)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hx'.le (by linarith)) (by positivity)

end Pascal
end

end SourceShiftPower

section SourceDefs

noncomputable section
open Finset Real SwitchSqrt TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical ComplexConjugate

namespace Pascal

def RoughAt (w : ℝ) (n : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ n → w ≤ (p:ℝ)

structure ShortWeight (H N K : ℕ) (F : ℕ → ℝ) : Prop where
  size : ∀ i ∈ Ioc N (2*N), |F i| ≤ (log H * (i.divisors.card:ℝ))^6
  rough : ∀ i ∈ Ioc N (2*N), F i ≠ 0 → RoughAt (log H ^ K) i

structure ColumnWeight (H R S B K : ℕ) (β : ℕ → ℂ) : Prop where
  size : ∀ t ∈ bulkT R S, ‖β t‖ ≤ (t.divisors.card:ℝ)^B
  rough : ∀ t ∈ bulkT R S, β t ≠ 0 → RoughAt (log H ^ K) t

 
def hit (a d m i : ℕ) : Prop := m*i ≡ a [MOD d]

def link (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (i : ℕ) : ℂ :=
  ∑ t ∈ T, β t / (t:ℂ) * (if i.Coprime t then (F i:ℂ) else 0)

def count (a N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q m : ℕ) : ℂ :=
  ∑ i ∈ Ioc N (2*N), ∑ t ∈ T, if hit a (q*t) m i then (F i:ℂ)*β t else 0

def expected (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  (∑ i ∈ (Ioc N (2*N)).filter (fun i => i.Coprime q), link T β F i) / (q.totient:ℂ)

def center (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q m : ℕ) : ℂ :=
  if m.Coprime q then expected N T β F q else 0

def smooth (M : ℕ) (f g : ℕ → ℂ) : ℂ :=
  ∑ m ∈ Icc 1 (3*M), bumpC ((m:ℝ)/M) * (f m * conj (g m))

def mean (M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  ((M:ℂ) / q * bumpHat 0) * (q.totient:ℂ) *
    (expected N T β F q * conj (expected N T β F q))

def fullZero (M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℂ :=
  ((M:ℂ) / q * bumpHat 0) *
    ∑ i ∈ (Ioc N (2*N)).filter (fun n => n.Coprime q),
    ∑ j ∈ (Ioc N (2*N)).filter (fun n => n.Coprime q),
      if i % q = j % q then link T β F i * conj (link T β F j) else 0

def pairCount (a M q t u i j : ℕ) : ℂ :=
  ∑ m ∈ (Icc 1 (3*M)).filter (fun m => hit a (q*t) m i ∧ hit a (q*u) m j),
    bumpC ((m:ℝ)/M)

def weightedPairs (N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ i ∈ Ioc N (2*N), ∑ j ∈ Ioc N (2*N),
    if pairCond q i j then
      (F i:ℂ)*(F j:ℂ)*∑ t ∈ T, ∑ u ∈ T,
        if modCond i j t u then β t * conj (β u) * g q t u i j else 0
    else 0

def variance (a M N : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 (3*M), bumpFun ((m:ℝ)/M) *
    ‖count a N T β F q m - center N T β F q m‖^2

end Pascal
end

end SourceDefs
