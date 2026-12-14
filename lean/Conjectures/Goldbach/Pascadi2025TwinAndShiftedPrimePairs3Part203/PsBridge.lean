import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPActual061
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPRough056
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPFourier051
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsSingle

section PsFlexScope

/- Adapted from Goldbach-Proofs contributors, yiffyi, Apache-2.0,
   2c186563df257c6465cdc194c067fee8eccb94c5, Base003. Variable column capacities. -/
open Filter Real TwinSwitch.Disp DistributionSwitch

namespace Pascal
noncomputable section

structure FlexScales (η : ℝ) (P X M N Q R S : ℕ) : Prop where
  Mpos : 0 < M
  Npos : 0 < N
  Qpos : 0 < Q
  Rpos : 0 < R
  Spos : 0 < S
  lower : (X:ℝ)^(59/1000:ℝ) ≤ N
  upper : (N:ℝ) ≤ (X:ℝ)^(3/8:ℝ)
  product : M*N ≤ X
  close : (X:ℝ)/log X^P ≤ (M:ℝ)*N
  Qle : (Q:ℝ) ≤ (X:ℝ)^(log (N:ℝ)/log (X:ℝ)-η/4)
  flex : ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 1/4-η/2 ∧
    (R:ℝ) ≤ (X:ℝ)^(3/8-log (N:ℝ)/log (X:ℝ)+τ/2) ∧
    (S:ℝ) ≤ (X:ℝ)^(1/4-τ-η/2)
  high : (X:ℝ)^(1/2-η/10^8) ≤ ((8*Q*R*S:ℕ):ℝ)
  bulk : 4*(R*S) ≤ X

def FlexShiftPower (a P : ℕ) (η : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {M N Q R S L : ℕ}, FlexScales η P X M N Q R S →
      1 ≤ L → (L:ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M →
      ∀ (σ : ℕ → ℂ) (D ω : ℝ), 0 ≤ D →
      (∀ s ∈ Finset.Icc S (2*S), σ s ≠ 0 → Odd s) →
      (∀ s ∈ Finset.Icc S (2*S), ‖σ s‖ ≤ D) →
      |ω| *(L:ℝ) ≤ 12*dispY X (η/100) →
      shiftFour a N Q R S (positiveFreq L) σ (positiveFreqWeight L ω) ≤
        C*D^2*(N:ℝ)^2*R^2*S^3*(X:ℝ)^(-((η/100)/10))

end
end Pascal

end PsFlexScope

section PsShiftScope

/- Adapted from Goldbach-Proofs contributors, yiffyi, Apache-2.0,
   2c186563df257c6465cdc194c067fee8eccb94c5,
   Pascadi2025TriplyWellFactorable5over8.Base023, LiftGeometry and ShiftPower.
   The second column may grow by half the exponent saved from the third.
   Both resulting frequency intervals use the same flexible triple. -/

open Filter Real TwinSwitch.Disp DistributionSwitch
noncomputable section
namespace Pascal

open Lift

namespace FlexLift

variable {a P X M N Q R S : ℕ} {η : ℝ}

private theorem regular (a : ℕ) (b : FlexScales η P X M N Q R S) (h : 1 < X)
    (he : 0 < η) (hu : η ≤ 1/10000) :
    ∃ t s : ℝ, 1/20 ≤ t ∧ t ≤ 1 ∧
      DistributionShape.TripleShape (η/8) t (t-η/4) 0 s ∧
      (X:ℝ)^t = ((N*R:ℕ):ℝ) ∧
      ((Q*R/a:ℕ):ℝ) ≤ 2*(X:ℝ)^(t-η/4) ∧ (S:ℝ) ≤ 2*(X:ℝ)^s ∧ N*R ≤ X := by
  obtain ⟨τ,hτ,hτ',hR,hS⟩ := b.flex
  let t := log ((N*R:ℕ):ℝ)/log X
  have hx : 1 < (X:ℝ) := Nat.one_lt_cast.mpr h
  have h₀ := zero_lt_one.trans hx
  have ht : (X:ℝ)^t = ((N*R:ℕ):ℝ) := Rough.short_exponent h (Nat.mul_pos b.Npos b.Rpos)
  have hl : (X:ℝ)^(59/1000:ℝ) ≤ ((N*R:ℕ):ℝ) :=
    b.lower.trans (by exact_mod_cast Nat.le_mul_of_pos_right N b.Rpos)
  have hh : ((N*R:ℕ):ℝ) ≤ (X:ℝ)^(3/8+τ/2) := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg N)).trans_eq ?_
    rw [show 3/8-log N/log X+τ/2 = 3/8+τ/2-log N/log X by ring,
      rpow_sub h₀, Rough.short_exponent h b.Npos]
    have hn := b.Npos
    field_simp
  have ht₁ : 59/1000 ≤ t := (rpow_le_rpow_left_iff hx).mp (hl.trans_eq ht.symm)
  have ht₂ : t ≤ 3/8+τ/2 := (rpow_le_rpow_left_iff hx).mp (ht.trans_le hh)
  have ht₃ : t ≤ 1 := by linarith
  refine ⟨t,1/4-τ-η/2,by linarith,ht₃,?_,ht,?_,
    hS.trans (le_mul_of_one_le_left (by positivity) (by norm_num)),?_⟩
  · constructor <;> linarith
  · have hQ := b.Qle
    rw [rpow_sub h₀, Rough.short_exponent h b.Npos] at hQ
    rw [rpow_sub h₀,ht,Nat.cast_mul]
    calc
      _ ≤ (Q:ℝ)*R := by exact_mod_cast Nat.div_le_self (Q*R) a
      _ ≤ ((N:ℝ)/(X:ℝ)^(η/4))*R := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ ≤ _ := by rw [div_mul_eq_mul_div]; exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · have hz := rpow_le_rpow_of_exponent_le hx.le ht₃
    rw [ht,Real.rpow_one] at hz
    exact_mod_cast hz

private lemma liftedQ (b : FlexScales η P X M N Q R S) (h : Ready a P η X)
    (ha : 1 ≤ a) (he : 0 < η) :
    a ≤ Q*R ∧ (X:ℝ)^(1/2-(η/8)/10000) ≤ 8*((Q*R/a:ℕ):ℝ)*1*S := by
  have hx : 1 ≤ (X:ℝ) := Nat.one_le_cast.mpr h.large.le
  have hx₀ := zero_lt_one.trans_le hx
  obtain ⟨τ,hτ,_,_,hS⟩ := b.flex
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
        · exact hS.trans (rpow_le_rpow_of_exponent_le hx (by linarith))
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

private lemma movedM (b : FlexScales η P X M N Q R S) (hx : 1 < X) :
    (R:ℝ) * ((X/(N*R):ℕ):ℝ) ≤ log X^P * M := by
  have hx' : 1 < (X:ℝ) := Nat.one_lt_cast.mpr hx
  have hL := log_pos hx'
  have he := (div_le_iff₀ (pow_pos hL P)).mp b.close
  have hi : (N:ℝ) * R * ((X/(N*R):ℕ):ℝ) ≤ X := by
    exact_mod_cast Nat.mul_div_le X (N*R)
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr b.Npos)
  linarith only [hi,he]

private lemma cap (b : FlexScales η P X M N Q R S) (h : Ready a P η X)
    (ha : 1 ≤ a) (hqr : a ≤ Q*R) (hnr : N*R ≤ X) (he : 0 < η) :
    2*dispY X (η/100)*baseModulus Q R S/M ≤
      2*dispY X (η/8)*baseModulus (Q*R/a) 1 S / ((X/(N*R):ℕ):ℝ) := by
  have hx : 1 < (X:ℝ) := Nat.one_lt_cast.mpr h.large
  have hx₀ := zero_lt_one.trans hx
  have hM := b.Mpos
  have hM' := Nat.div_pos hnr (Nat.mul_pos b.Npos b.Rpos)
  have hq := quot_ge ha hqr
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

end FlexLift

set_option maxHeartbeats 1800000 in
theorem flex_shift_power (a P : ℕ) {η : ℝ}
    (ha : 1 ≤ a) (hη : 0 < η) (hη' : η ≤ 1/10000) :
    FlexShiftPower a P η := by
  obtain ⟨C,hC,hw⟩ := Spectral.wFour_power (κ := 1/20) (μ := η/8)
    (by norm_num) (by positivity) (by linarith)
  refine ⟨5*C, by positivity, ?_⟩
  filter_upwards [ready a P hη, tendsto_natCast_atTop_atTop.eventually hw] with X hx h
  intro M N Q R S L b hl hcap σ D ω hD hodd hσ hω
  have hx' : 1 < (X:ℝ) := Nat.one_lt_cast.mpr hx.large
  have hx₀ := zero_lt_one.trans hx'
  have hb := Nat.mul_pos b.Npos b.Rpos
  obtain ⟨t,s,ht,ht',hs,he,hq,hS,hb'⟩ := FlexLift.regular a b hx.large hη hη'
  have hbM : 0 < X/(N*R) := Nat.div_pos hb' hb
  have hprod := quot_ge hb hb'
  have hprod' : ((N*R:ℕ):ℝ) * ((X/(N*R):ℕ):ℝ) ≤ (X:ℝ) := by
    exact_mod_cast Nat.mul_div_le X (N*R)
  obtain ⟨hqr,hh⟩ := FlexLift.liftedQ b hx ha hη
  have hH := hcap.trans (FlexLift.cap b hx ha hqr hb' hη)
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

end PsShiftScope

section PsOuterScope

/- Adapted from Goldbach-Proofs contributors, yiffyi, Apache-2.0,
   2c186563df257c6465cdc194c067fee8eccb94c5, Pascadi2025TriplyWellFactorable5over8
   Outer039, Fourier051, Outer048 and Outer052. The last two column capacities
   vary together, so their joint exponent decreases by half the transfer. -/

noncomputable section
open Finset Filter Real TwinSwitch.Disp
open DistributionSwitch (baseModulus)
open scoped Classical
namespace Pascal.Outer

private theorem q_le_n_flex {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (g : FlexScales η P X M N Q R S) : Q ≤ N := by
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr g.Npos
  have hb : (X:ℝ)^(log N/log X) = (N:ℝ) :=
    rpow_logb (zero_lt_one.trans hX) hX.ne' hN
  refine Nat.cast_le.mp (g.Qle.trans ?_)
  exact (rpow_le_rpow_of_exponent_le hX.le (sub_le_self _ (by positivity))).trans_eq hb

private theorem scale_separation_flex {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (hl : log X ^ P ≤ (X:ℝ)^(η/10^6))
    (g : FlexScales η P X M N Q R S) :
    (Q:ℝ)*R*S*(X:ℝ)^(10*(η/10^6)) ≤ M := by
  have hx := zero_lt_one.trans hX
  have hp : 0 < log X := log_pos hX
  have hN : (0:ℝ) < N := Nat.cast_pos.mpr g.Npos
  have hQ := g.Qle
  obtain ⟨τ,hτ,_,hR,hS⟩ := g.flex
  have hu := g.upper
  apply le_of_mul_le_mul_right _ hN
  refine le_trans ((le_div_iff₀ (pow_pos hp P)).mpr ?_) g.close
  calc
    _ ≤ (X:ℝ)^(log N/log X-η/4)*(X:ℝ)^(3/8-log N/log X+τ/2)*(X:ℝ)^(1/4-τ-η/2)*
        (X:ℝ)^(10*(η/10^6))*(X:ℝ)^(3/8:ℝ)*(X:ℝ)^(η/10^6) := by gcongr
    _ ≤ _ := by
      simp only [← rpow_add hx]
      exact (rpow_le_rpow_of_exponent_le hX.le (by linarith : _ ≤ (1:ℝ))).trans_eq (rpow_one _)

private theorem truncation_lower_flex {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (h₂ : 2*(X:ℝ)^(2*(η/10^8)) ≤ (X:ℝ)^(η/10^6))
    (g : FlexScales η P X M N Q R S) :
    1 ≤ Poisson.truncationRadius M Q R S X (η/10^6) := by
  have hx := zero_lt_one.trans hX
  have hm : (0:ℝ) < M := Nat.cast_pos.mpr g.Mpos
  have hq : (0:ℝ) < Q := Nat.cast_pos.mpr g.Qpos
  have hhi := g.high
  push_cast at hhi
  have he : (X:ℝ) = ((X:ℝ)^(1/2-η/10^8))^2 * (X:ℝ)^(2*(η/10^8)) := by
    rw [← rpow_mul_natCast hx.le,← rpow_add hx,
      show (1/2-η/10^8)*(↑(2:ℕ):ℝ)+2*(η/10^8) = 1 by push_cast;ring,rpow_one]
  rw [Poisson.truncationRadius,le_div_iff₀ hm,one_mul]
  apply le_of_mul_le_mul_right _ hq
  calc
    _ ≤ (X:ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_left M (q_le_n_flex hη hX g)).trans g.product
    _ = _ := he
    _ ≤ (8*(Q:ℝ)*R*S)^2 * (X:ℝ)^(2*(η/10^8)) := by gcongr
    _ = (32*(Q:ℝ)*((R:ℝ)*S)^2)*(2*(X:ℝ)^(2*(η/10^8)))*Q := by ring
    _ ≤ _ := by gcongr

private theorem choose_frequency_flex {η : ℝ} {P X M N Q R S : ℕ} (hη : 0 < η) (hX : 1 < (X:ℝ))
    (h₂ : 2*(X:ℝ)^(2*(η/10^8)) ≤ (X:ℝ)^(η/10^6))
    (h₃ : 32*(X:ℝ)^(η/10^6) ≤ dispY X (η/100))
    (g : FlexScales η P X M N Q R S) :
    ∃ j : ℕ, 32*(Q:ℝ)*((R:ℝ)*S)^2*(X:ℝ)^(η/10^6) ≤ ((2^j:ℕ):ℝ)*M ∧
      ((2^j:ℕ):ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M := by
  obtain ⟨_,hlo,hhi⟩ := Poisson.truncation_choice g.Mpos (truncation_lower_flex hη hX h₂ g)
  refine ⟨Nat.log 2 ⌊Poisson.truncationRadius M Q R S X (η/10^6)⌋₊ + 1,hlo,hhi.trans ?_⟩
  unfold Poisson.truncationRadius
  rw [← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg M)
  calc
    _ = 2*(32*(X:ℝ)^(η/10^6))*baseModulus Q R S := by unfold baseModulus; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num))
      (by unfold baseModulus; positivity)

end Pascal.Outer
end

section SourceFourierScale

open Filter Finset Real TwinSwitch.Disp TwinSwitch.ETwo SwitchSqrt
open scoped Classical ComplexConjugate

namespace Pascal.Outer

noncomputable section

open DistributionSwitch (baseModulus transformWindow cutoffWeight)

private theorem tau_cap_flex (ε : ℝ) (hε : 0 < ε) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ n : ℕ, n ≤ X^10 → (n.divisors.card:ℝ)^B ≤ (X:ℝ)^ε := by
  have hm : 0 < 5000*ε := by positivity
  have hd : 0 < ε/2 := by positivity
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [eventually_ge_atTop (2:ℕ),ht.eventually (eventually_divisor_power_divK (j:=B) hm hm),
    (tendsto_rpow_atTop hd).comp ht |>.eventually_ge_atTop (2:ℝ)] with X hX hD hP
  intro n hn
  change 2 ≤ (X:ℝ)^(ε/2) at hP
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have he : dispDelta (5000*ε) (5000*ε) = ε/2 := by simp [dispDelta]; ring
  have hcap := hD n (by exact_mod_cast hn)
  unfold dispK at hcap
  rw [he] at hcap
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (X:ℝ)^(ε/2) by positivity)
  calc
    _ ≤ (⌈(X:ℝ)^(ε/2)⌉₊ : ℝ) := by exact_mod_cast hcap
    _ ≤ 2*(X:ℝ)^(ε/2) := by linarith
    _ ≤ (X:ℝ)^(ε/2)*(X:ℝ)^(ε/2) := mul_le_mul_of_nonneg_right hP (by positivity)
    _ = _ := by rw [← rpow_add hx]; congr 1; ring

private theorem dyadic_index_cap_flex {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ j : ℕ, (2:ℝ)^j ≤ (X:ℝ)^8 → (j+1:ℕ) ≤ (X:ℝ)^ε := by
  have hlog := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  let A : ℝ := 8/log 2 + 1
  filter_upwards [hlog.eventually_ge_atTop A,log_le_power 2 ε hε] with X hA hpow
  change A ≤ log X at hA
  have h₂ : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hA₁ : 1 ≤ A := by unfold A; linarith [show 0 ≤ 8/log (2:ℝ) by positivity]
  rw [Real.rpow_ofNat] at hpow
  intro j hj
  have hh := log_le_log (show 0 < (2:ℝ)^j by positivity) hj
  rw [Real.log_pow,Real.log_pow] at hh
  have hj' : (j:ℝ) ≤ 8*log X/log 2 := (le_div_iff₀ h₂).mpr hh
  calc
    _ = (j:ℝ)+1 := by push_cast; rfl
    _ ≤ A*log X := by
      have he : 8*log X/log 2 = 8/log 2*log X := by ring
      have hl := hA₁.trans hA
      dsimp [A]
      nlinarith only [hj',hl,he]
    _ ≤ (log X)^2 := by
      have h₀ : 0 ≤ log X := by linarith [hA₁.trans hA]
      nlinarith only [mul_le_mul_of_nonneg_right hA h₀]
    _ ≤ _ := hpow

private theorem dyadic_frequency_poly_flex {η : ℝ} {P X M N Q R S j : ℕ}
    (hη : 0 < η) (hη' : η ≤ 1/10000) (hX : 2 ≤ X) (g : FlexScales η P X M N Q R S)
    (hf : ((2^j:ℕ):ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M) :
    (2:ℝ)^j ≤ (X:ℝ)^8 := by
  have hx : (2:ℝ) ≤ X := by exact_mod_cast hX
  have hn : 1 ≤ (X:ℝ) := by linarith
  have hM : (1:ℝ) ≤ M := by exact_mod_cast g.Mpos
  have hR : (R:ℝ) ≤ X := by exact_mod_cast
    (show R ≤ X from (Nat.le_mul_of_pos_right R g.Spos).trans (by have := g.bulk; omega))
  have hS : (S:ℝ) ≤ X := by exact_mod_cast
    (show S ≤ X from (Nat.le_mul_of_pos_left S g.Rpos).trans (by have := g.bulk; omega))
  have hQ : (Q:ℝ) ≤ X := Nat.cast_le.mpr
    ((q_le_n_flex hη (by exact_mod_cast (show 1 < X by omega)) g).trans
      ((Nat.le_mul_of_pos_left N g.Mpos).trans g.product))
  have hY : dispY X (η/100) ≤ (X:ℝ) := by
    unfold dispY
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hn (show (η/100)/100 ≤ 1 by linarith)
  rw [Nat.cast_pow,Nat.cast_ofNat] at hf
  calc
    _ ≤ 2*dispY X (η/100)*baseModulus Q R S/M := hf
    _ ≤ 2*(X:ℝ)*((X:ℝ)*(X:ℝ)^2*(X:ℝ)^2) := by
      unfold baseModulus
      have hu : 0 ≤ 2*dispY X (η/100)*((Q:ℝ)*R^2*S^2) := by unfold dispY; positivity
      exact (div_le_self hu hM).trans (by gcongr)
    _ ≤ (X:ℝ)*(X:ℝ)*((X:ℝ)*(X:ℝ)^2*(X:ℝ)^2) := by gcongr
    _ ≤ _ := by
      rw [show (X:ℝ)*(X:ℝ)*((X:ℝ)*(X:ℝ)^2*(X:ℝ)^2) = (X:ℝ)^7 by ring]
      exact pow_le_pow_right₀ hn (by decide)

private theorem weight_cap_flex {X N Q R S K : ℕ} {γ ρ σ : ℕ → ℂ} {F : ℕ → ℝ}
    {ε : ℝ} (hX : 2 ≤ X) (hN : N ≤ X) (hf : ShortWeight X N K F)
    (hτ : ∀ n : ℕ, n ≤ X^10 → (n.divisors.card:ℝ)^6 ≤ (X:ℝ)^ε)
    (hl : log X^6 ≤ (X:ℝ)^ε) (hγ : ∀ q, ‖γ q‖ ≤ 1)
    (hρ : ∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ 1) (hσ : ∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ 1) :
    ∀ l ∈ DispLabel.window N Q R S, ‖origWeight N γ ρ σ F l‖ ≤ (X:ℝ)^(4*ε) := by
  intro l hL
  obtain ⟨hq,_,_,hr,hr',hs,_⟩ := DispLabel.mem_window.mp hL
  have hx : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hw (i : ℕ) (hi : i ∈ Ioc N (2*N)) : |F i| ≤ (X:ℝ)^ε*(X:ℝ)^ε := by
    refine (hf.size i hi).trans ?_
    rw [mul_pow]
    exact mul_le_mul hl (hτ i (by
      have h₂ : i ≤ 2*X := (mem_Ioc.mp hi).2.trans (Nat.mul_le_mul_left _ hN)
      have h₃ : 2*X ≤ X^2 := by nlinarith
      exact h₂.trans (h₃.trans (Nat.pow_le_pow_right (by omega) (by decide))))) (by positivity) (by positivity)
  unfold origWeight
  split
  · rename_i hp
    have hh : (X:ℝ)^(4*ε) = ((X:ℝ)^ε*(X:ℝ)^ε)*((X:ℝ)^ε*(X:ℝ)^ε) := by
      simp only [← rpow_add hx]
      congr 1
      ring
    rw [hh]
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,RCLike.norm_conj]
    calc
      _ ≤ 1*((X:ℝ)^ε*(X:ℝ)^ε)*((X:ℝ)^ε*(X:ℝ)^ε)*1*1*1 := by
        gcongr
        · exact hγ _
        · exact hw _ hp.1
        · exact hw _ hp.2.1
        · exact hρ _ hr
        · exact hρ _ hr'
        · exact hσ _ hs
      _ = _ := by ring
  · simpa using rpow_nonneg hx.le (4*ε)

private theorem eventually_wordRaw_power_flex {a P : ℕ} {η : ℝ}
    (hη : 0 < η) (hη' : η ≤ 1/10000) (hshift : FlexShiftPower a P η) :
    ∀ᶠ X : ℕ in atTop, ∀ {M N Q R S K j : ℕ}, FlexScales η P X M N Q R S →
      ((2^j:ℕ):ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M →
      ∀ {ρ σ : ℕ → ℂ} {F : ℕ → ℝ},
      (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ 1) →
      (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ 1) →
      (∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s) → ShortWeight X N K F →
      ∀ γ : ℕ → ℂ, (∀ q, ‖γ q‖ ≤ 1) →
      ‖wordRaw a M N Q R S γ ρ σ F (freqs (2*(2^j))) (cutoffWeight (2^j))‖ ≤
        (N:ℝ)^2/(Q*(X:ℝ)^(η/4000)) := by
  obtain ⟨W,hW,hshift⟩ := hshift
  obtain ⟨C,hC,hword⟩ := wordRaw_cut_power
  let ε : ℝ := η/100000
  let A : ℝ := 4*C*Real.sqrt (96*W)
  have hε : 0 < ε := by unfold ε; positivity
  have ht := tendsto_natCast_atTop_atTop (R:=ℝ)
  filter_upwards [hshift,eventually_ge_atTop (2:ℕ),tau_cap_flex ε hε 1,tau_cap_flex ε hε 6,
    log_le_power 6 ε hε,dyadic_index_cap_flex hε,(tendsto_rpow_atTop hε).comp ht |>.eventually_ge_atTop A]
    with X hShift hX hτ₁ hτ₆ hlog hj hA
  rw [Real.rpow_ofNat] at hlog
  change A ≤ (X:ℝ)^ε at hA
  intro M N Q R S K j hg hfreq ρ σ F hρ hσ hσo hF γ hγ
  let B := ⌈(X:ℝ)^ε⌉₊
  have hX₁ : (1:ℝ) ≤ X := by exact_mod_cast (show 1 ≤ X by omega)
  have hx : (0:ℝ) < X := by linarith
  have hε₁ := one_le_rpow hX₁ hε.le
  have hB₁ : 1 ≤ B := Nat.cast_le.mp (hε₁.trans (Nat.le_ceil _))
  have hBe : (B:ℝ) ≤ 2*(X:ℝ)^ε := by
    have h := Nat.ceil_lt_add_one (show (0:ℝ) ≤ (X:ℝ)^ε by positivity)
    change (B:ℝ) < (X:ℝ)^ε+1 at h
    linarith
  have hN := (Nat.le_mul_of_pos_left N hg.Mpos).trans hg.product
  have hdiv (k : ℕ × ℕ × ℕ) (hk : k ∈ DispLabel.keyWindow N Q R S) :
      k.2.1.divisors.card ≤ B ∧ k.2.2.divisors.card ≤ B := by
    have hwin : k.2.1 ≤ 4*(N*R) ∧ k.2.2 ≤ 8*(N*R*S) := by
      change k ∈ DistributionSwitch.DispLabel.keyWindow .. at hk
      rw [DistributionSwitch.DispLabel.keyWindow,mem_product,mem_product] at hk
      exact ⟨(mem_Icc.mp hk.2.1).2,(mem_Icc.mp hk.2.2).2⟩
    have hp : 8*(N*R*S) ≤ X^10 := by
      have h₁ : 8*(N*R*S) ≤ 2*X^2 := by
        have h₁ := Nat.mul_le_mul hN hg.bulk
        nlinarith only [h₁]
      have h₂ : 2*X^2 ≤ X^3 := by
        simpa only [show (3:ℕ) = 1+2 by decide,pow_add,pow_one] using Nat.mul_le_mul_right (X^2) hX
      exact h₁.trans (h₂.trans (Nat.pow_le_pow_right (by omega) (by decide)))
    have hb : 4*(N*R) ≤ 8*(N*R*S) := by
      have h := Nat.le_mul_of_pos_right (N*R) hg.Spos
      omega
    constructor
    · exact Nat.cast_le.mp ((by simpa only [pow_one] using hτ₁ _ ((hwin.1.trans hb).trans hp) :
        (k.2.1.divisors.card:ℝ) ≤ (X:ℝ)^ε).trans (Nat.le_ceil _))
    · exact Nat.cast_le.mp ((by simpa only [pow_one] using hτ₁ _ (hwin.2.trans hp) :
        (k.2.2.divisors.card:ℝ) ≤ (X:ℝ)^ε).trans (Nat.le_ceil _))
  have hj' := hj j (dyadic_frequency_poly_flex hη hη' hX hg hfreq)
  have hω (u : ℝ) (hu : u ∈ transformWindow) (k : ℕ) (hk : k ≤ j) :
      |-M*u/baseModulus Q R S| * (((2^k:ℕ):ℝ)) ≤ 12*dispY X (η/100) := by
    have hQ := hg.Qpos
    have hR := hg.Rpos
    have hS := hg.Spos
    have hp : 0 < baseModulus Q R S := by unfold baseModulus; positivity
    have hM₀ : (0:ℝ) < M := Nat.cast_pos.mpr hg.Mpos
    have hu' : 0 ≤ u := (by norm_num : (0:ℝ) ≤ 1/200).trans hu.1
    have hh : (((2^k:ℕ):ℝ)) ≤ 2*dispY X (η/100)*baseModulus Q R S/M :=
      (Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hk)).trans hfreq
    rw [show -↑M*u/baseModulus Q R S = -((M:ℝ)*u/baseModulus Q R S) by ring,
      abs_neg,abs_of_nonneg (div_nonneg (mul_nonneg hM₀.le hu') hp.le)]
    refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
    calc
      _ = 2*dispY X (η/100)*u := by field_simp [hM₀.ne']
      _ ≤ _ := by
        have h₀ : 0 ≤ dispY (X:ℝ) (η/100) := by unfold dispY; positivity
        nlinarith only [mul_le_mul_of_nonneg_left hu.2 h₀]
  have hb := hword (j:=j) (K:=B) (μ:=η/100) (W:=W) (Z:=1) hx hg.Npos hg.Qpos hg.Rpos hg.Spos
    hB₁ hW.le (by positivity) zero_le_one (weight_cap_flex hX hN hF hτ₆ hlog hγ hρ hσ) hdiv hσ hσo
    (fun k hk u hu v hv ho => hShift hg (Nat.two_pow_pos k)
      ((Nat.cast_le.mpr (Nat.pow_le_pow_right (by decide) hk)).trans hfreq)
      v 1 _ zero_le_one ho hv (hω u hu k hk))
  refine hb.trans ?_
  let xPow := (X:ℝ)^(-((η/100)/20))
  calc
    _ ≤ (X:ℝ)^ε*C*Real.sqrt (96*W)*(X:ℝ)^(4*ε)*1*(2*(X:ℝ)^ε)^2*((N:ℝ)^2/Q)*xPow := by
      dsimp only [xPow]
      gcongr
    _ = A*((N:ℝ)^2/Q)*(X:ℝ)^(7*ε-η/2000) := by
      unfold A xPow
      rw [mul_pow,← Real.rpow_mul_natCast hx.le]
      push_cast
      rw [show 7*ε-η/2000=(ε+4*ε+ε*2)+(-((η/100)/20)) by ring,
        rpow_add hx,rpow_add hx,rpow_add hx]
      ring
    _ ≤ (X:ℝ)^ε*((N:ℝ)^2/Q)*(X:ℝ)^(7*ε-η/2000) := by gcongr
    _ = ((N:ℝ)^2/Q)*(X:ℝ)^(8*ε-η/2000) := by
      rw [show 8*ε-η/2000 = ε+(7*ε-η/2000) by ring,rpow_add hx]
      ring
    _ ≤ ((N:ℝ)^2/Q)*(X:ℝ)^(-(η/4000)) := by
      gcongr
      unfold ε
      linarith
    _ = _ := by rw [rpow_neg hx.le]; ring

end
end Pascal.Outer

end SourceFourierScale

noncomputable section
open Finset Filter Real TwinSwitch.Disp TwinSwitch.ETwo
open DistributionSwitch (baseModulus cutoffWeight)
open scoped Classical
namespace Pascal.Outer

private theorem high_of_wordRaw_flex {a P : ℕ} {η : ℝ} (hη : 0 < η)
    (hw : ∀ᶠ X : ℕ in atTop, ∀ {M N Q R S K j : ℕ}, FlexScales η P X M N Q R S →
      ((2^j:ℕ):ℝ) ≤ 2*dispY X (η/100)*baseModulus Q R S/M →
      ∀ {ρ σ : ℕ → ℂ} {F : ℕ → ℝ},
      (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ 1) →
      (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ 1) →
      (∀ s ∈ Icc S (2*S), σ s ≠ 0 → Odd s) → ShortWeight X N K F →
      ∀ γ : ℕ → ℂ, (∀ q, ‖γ q‖ ≤ 1) →
      ‖wordRaw a M N Q R S γ ρ σ F (freqs (2*(2^j))) (cutoffWeight (2^j))‖ ≤
        (N:ℝ)^2/(Q*(X:ℝ)^(η/4000))) :
    Rough.FlexHighDyadic a η (η/10^8) (η/10^8) P := by
  refine ⟨1,?_⟩
  intro K hK
  have hd : 0 < η/10^6 := by positivity
  filter_upwards [hw,eventual_cut_room η hη,log_le_power P (η/10^6) hd,
    Poisson.oriented_sum_reduction 1 K a (η/10^6) hd,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop (2:ℝ))]
      with X hword hroom hlog hpoisson hL
  change 2 < log X at hL
  rw [Real.rpow_natCast] at hlog
  obtain ⟨hx,h₂,h₃,h₄⟩ := hroom
  intro M N i j k Q R S n hM hN hlo hhi hmn hclose hQ hflex hhigh hbulk U hU _ ρ σ F
    hρ hσ β hβ _ hF
  have g : FlexScales η P X M N Q R S :=
    ⟨hM,hN,Nat.two_pow_pos i,Nat.two_pow_pos j,Nat.two_pow_pos k,hlo,hhi,hmn,hclose,
      hQ,hflex,hhigh,hbulk⟩
  obtain ⟨l,hcut,hcap⟩ := choose_frequency_flex hη hx h₂ h₃ g
  have hp := hpoisson M N Q R S (2^l) (bulkT R S) β F U g.Qpos
    (q_le_n_flex hη hx g) g.Rpos g.Spos g.product (scale_separation_flex hη hx hlog g)
    hcut Subset.rfl hβ hF hU
  have odd_of_factor {D : ℕ} {f : ℕ → ℝ} (hf : Rough.ColumnFactor a D f) :
      ∀ r ∈ Icc D (2*D), (f r:ℂ) ≠ 0 → Odd r := by
    intro r _ hr
    exact (hf.2 r (fun he => hr (by rw [he,Complex.ofReal_zero]))).2.1
  have norm_of_factor {D : ℕ} {f : ℕ → ℝ} (hf : Rough.ColumnFactor a D f) :
      ∀ r ∈ Icc D (2*D), ‖(f r:ℂ)‖ ≤ 1 := fun r _ => by simpa using hf.1 r
  have hodd := odd_of_shortWeight hF (hL.trans_le (le_self_pow₀ (by linarith : 1 ≤ log X)
    (by omega : K ≠ 0)))
  have hs := orientedRaw_norm_le hN g.Qpos (odd_of_factor hρ) (odd_of_factor hσ) hodd hU a M (2^l)
    (hword g hcap (norm_of_factor hρ) (norm_of_factor hσ) (odd_of_factor hσ) hF)
  exact hp.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hs (by positivity)) _).trans
    (dyadic_combine hη hx g.Qpos h₄))

end Pascal.Outer
end

namespace Pascal

theorem flex_high_of_shift {a P : ℕ} {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10000)
    (hshift : FlexShiftPower a P η) :
    Rough.FlexHighDyadic a η (η/10^8) (η/10^8) P :=
  Outer.high_of_wordRaw_flex hη (Outer.eventually_wordRaw_power_flex hη hη' hshift)

end Pascal

end PsOuterScope

section PsBridgeScope

/- Column decompositions share a common power saving. The choice of the
   three column sizes is made separately for each bilinear rectangle. -/
namespace PS

theorem all_columns (L : ℕ) : Pascal.Prime.FlexTypeII L := by
  refine Pascal.Prime.flex_of_single (Pascal.Rough.single_of_flex ?_) L
  intro a η P ha hη hη'
  exact ⟨η/10^8, η/10^8, by positivity, by linarith only [hη'], by positivity,
    Pascal.flex_high_of_shift hη hη' (Pascal.flex_shift_power a P ha hη hη')⟩

end PS

end PsBridgeScope
