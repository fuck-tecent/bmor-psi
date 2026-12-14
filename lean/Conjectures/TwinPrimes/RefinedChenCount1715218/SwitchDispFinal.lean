import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchFourier
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchDispMoments
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedEnergy
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RefinedChenCount1715218.SwitchDispMain

open TwinSwitch.Disp

section PartDispWFourPower

open Filter Finset SwitchSqrt TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace ChenTriangle

open ChenSwitch

/-- Uniform fourth moment for one dyadic frequency band. The secondary
arithmetic coefficients remain freely chosen and bounded. -/
def WFourInput : Prop :=
  ∀ margin : ℝ, 1/10^8 ≤ margin → margin ≤ 1 →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      ∀ {t q r s : ℝ} {M N Q R S H : ℕ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      x^t/2 ≤ N → (N:ℝ) ≤ 2*x^t → x/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*x →
      (Q:ℝ) ≤ 2*x^q → (R:ℝ) ≤ 2*x^r → (S:ℝ) ≤ 2*x^s →
      x^(1/2-margin/10000) ≤ 8*(Q:ℝ)*R*S →
      1 ≤ M → 1 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S → 1 ≤ H →
      (H:ℝ) ≤ 2*dispY x margin * baseModulus Q R S/M →
      ∀ (σ : ℕ → ℂ) (D ω : ℝ), 0 ≤ D →
        (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ D) → |ω| *(H:ℝ) ≤ 12*dispY x margin →
        wFour N Q R S (positiveFreq H) σ (positiveFreqWeight H ω) ≤
          C*D^2*(N:ℝ)^2*R^2*S^3*x^(-(margin/10))

/-- Apply the same W4 estimate to the two frequency signs. -/
theorem oneBand_wordRaw_norm_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Finset ℕ} {M N Q R S H K : ℕ} {ρ σ : ℕ → ℂ} {D E : ℝ},
      3 ≤ M → 3 ≤ N → 0 < Q → 0 < R → 0 < S → 0 ≤ D → 0 ≤ E →
      (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ D) → (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ D) →
      (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
      (∀ u ∈ transformWindow, ∀ v : ℝ,
        wFour N Q R S (positiveFreq H) (fun s => σ s * eC (v*((s:ℝ)/S)))
          (positiveFreqWeight H (-M*u/baseModulus Q R S)) ≤ E ∧
        wFour N Q R S (positiveFreq H) (fun s => conj (σ s * eC (v*((s:ℝ)/S))))
          (positiveFreqWeight H (-M*u/baseModulus Q R S)) ≤ E) →
      ‖wordRaw I M N Q R S ρ σ (freqs (2*H)) (freqCut H)‖ ≤
        (C*D^3/baseModulus Q R S) * Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E) := by
  obtain ⟨C,hC,h⟩ := wordRaw_norm_le
  refine ⟨2*C,by positivity,?_⟩
  intro I M N Q R S H K ρ σ D E hM hN hQ hR hS hD hE hρ hσ hdiv hw
  have hpositive := h (I:=I) (freq:=positiveFreq H) (cut:=freqCut H) (E:=E)
    hM hN hQ hR hS hD hE hρ hσ hdiv (fun u hu v => by
      have he : (fun h : ℤ => freqCut H h * eC (-(h:ℝ)*M*u/baseModulus Q R S)) =
          positiveFreqWeight H (-M*u/baseModulus Q R S) := by
        funext h
        unfold freqCut positiveFreqWeight
        congr 2
        ring
      rw [he]
      exact (hw u hu v).1)
  have hnegative := h (I:=I) (freq:=negFreq H) (cut:=freqCut H) (E:=E)
    hM hN hQ hR hS hD hE hρ hσ hdiv (fun u hu v => by
      simp only [show ∀ (h:ℤ), -(h:ℝ)*M*u/baseModulus Q R S =
        (h:ℝ)*(-M*u/baseModulus Q R S) from fun _ => by ring,wFour_negative]
      exact (hw u hu v).2)
  rw [wordRaw_frequency_split]
  exact (norm_add_le _ _).trans ((add_le_add hpositive hnegative).trans_eq (by ring))

end ChenTriangle

end PartDispWFourPower

section PartDispBandPayment

open Filter Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenTriangle

open ChenSwitch

lemma band_payment {N Q R S : ℕ} {x margin u C W K : ℝ}
    (hx : 1 ≤ x) (hC : 0 ≤ C) (hW : 0 ≤ W) (hK : 1 ≤ K)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (hp : K^10*x^(-(margin/40)) ≤ x^(-dispDelta margin u)) :
    K^2*((C*K^3/baseModulus Q R S) *
      Real.sqrt ((96*(N:ℝ)^2*R^2*S)*K^3*(W*K^2*(N:ℝ)^2*R^2*S^3*x^(-(margin/10))))) ≤
      (N:ℝ)^2/Q*(C*Real.sqrt (96*W))*x^(-dispDelta margin u)*x^(-(margin/40)) := by
  let A := C*Real.sqrt (96*W)
  let v := x^(-(margin/20))
  let T := (N:ℝ)^2*R^2*S^2
  have hKz : 0 ≤ K := zero_le_one.trans hK
  have hTl : 0 ≤ T := by unfold T; positivity
  have hv : 0 ≤ v := by unfold v; positivity
  have hA : 0 ≤ A := by unfold A; positivity
  have hv₂ : v^2 = x^(-(margin/10)) := by
    unfold v
    rw [← Real.rpow_mul_natCast (zero_le_one.trans hx)]
    congr 1
    norm_num
    ring
  have hsqrt : Real.sqrt ((96*(N:ℝ)^2*R^2*S)*K^3*(W*K^2*(N:ℝ)^2*R^2*S^3*x^(-(margin/10)))) =
      Real.sqrt (96*W) * T * (K^2 * Real.sqrt K) * v := by
    rw [← hv₂]
    have he : (96*(N:ℝ)^2*R^2*S)*K^3*(W*K^2*(N:ℝ)^2*R^2*S^3*v^2) =
        (96*W)*(T^2*(K^4*K))*v^2 := by unfold T; ring
    rw [he, Real.sqrt_mul (by positivity : 0 ≤ (96:ℝ)*W*(T^2*(K^4*K))),
      Real.sqrt_mul (by positivity : 0 ≤ (96:ℝ)*W),
      Real.sqrt_mul (by positivity : 0 ≤ T^2),Real.sqrt_mul (by positivity : 0 ≤ K^4),
      Real.sqrt_sq hTl, show K^4=(K^2)^2 by ring, Real.sqrt_sq (sq_nonneg K), Real.sqrt_sq hv]
    ring
  have hsq : Real.sqrt K ≤ K := by
    rw [Real.sqrt_le_iff]
    exact ⟨hKz, by nlinarith only [mul_le_mul_of_nonneg_right hK hKz]⟩
  have hbase : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  have hsmall : x^(-(margin/20)) = x^(-(margin/40))*x^(-(margin/40)) := by
    rw [← Real.rpow_add (zero_lt_one.trans_le hx)]
    congr 1
    ring
  rw [hsqrt]
  calc
    _ ≤ K^2*((C*K^3/baseModulus Q R S) * (Real.sqrt (96*W)*T*(K^2*K)*v)) := by gcongr
    _ = (N:ℝ)^2/Q*A*(K^8*v) := by unfold baseModulus T A; field_simp
    _ ≤ (N:ℝ)^2/Q*A*(K^10*v) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hK (show 8 ≤ (10:ℕ) by decide)) hv) (by positivity)
    _ = (N:ℝ)^2/Q*A*(K^10*x^(-(margin/40)))*x^(-(margin/40)) := by rw [show v = _ from hsmall]; ring
    _ ≤ _ := by gcongr


theorem eventually_oneBand_power (hWFour : WFourInput) {margin u : ℝ}
    (hm₀ : (1/10^8:ℝ) ≤ margin) (hm₁ : margin ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
    ∀ {t q r s : ℝ} {M N Q R S H K P : ℕ}
      {I : Finset ℕ} {ρ σ : ℕ → ℂ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      x^t/2 ≤ N → (N:ℝ) ≤ 2*x^t → x/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*x →
      (Q:ℝ) ≤ 2*x^q → (R:ℝ) ≤ 2*x^r → (S:ℝ) ≤ 2*x^s →
      x^(1/2-margin/10000) ≤ 8*(Q:ℝ)*R*S →
      3 ≤ M → 3 ≤ N → 1 ≤ Q → 1 ≤ R → 1 ≤ S → 1 ≤ H →
      (H:ℝ) ≤ 2*dispY x margin * baseModulus Q R S/M →
      PowerBudget x margin u P → K = dispK x margin u →
      (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ K) → (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ K) →
      (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
      (K:ℝ)^2 * ‖wordRaw I M N Q R S ρ σ (freqs (2*H)) (freqCut H)‖ ≤
        (N:ℝ)^2/Q*C*x^(-dispDelta margin u)*x^(-(margin/40)) := by
  obtain ⟨W,hW,hWFour⟩ := hWFour margin hm₀ hm₁
  obtain ⟨C,hC,hBand⟩ := oneBand_wordRaw_norm_le
  refine ⟨C*Real.sqrt (96*W),by positivity,?_⟩
  filter_upwards [hWFour] with x hFour
  intro t q r s M N Q R S H K P I ρ σ htl hth hshape hnlo hnhi hnmlo hnmhi
    hq hr hs hprod hM hN hQ hR hS hH hHhi pb hKe hρ hσ hdiv
  let E := W*(K:ℝ)^2*(N:ℝ)^2*R^2*S^3*x^(-(margin/10))
  have hx : 0 ≤ x := zero_le_one.trans pb.x_ge
  have hbase : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  have hω (u : ℝ) (hu : u ∈ transformWindow) :
      |-M*u/baseModulus Q R S| *(H:ℝ) ≤ 12*dispY x margin := by
    have hnon : 0 ≤ (M:ℝ)*u/baseModulus Q R S := by
      have hu' : 0 ≤ u := (by norm_num : (0:ℝ)≤1/200).trans hu.1
      positivity
    rw [show -↑M*u/baseModulus Q R S = -((M:ℝ)*u/baseModulus Q R S) by ring,
      abs_neg,abs_of_nonneg hnon]
    refine (mul_le_mul_of_nonneg_left hHhi hnon).trans ?_
    have hm : (M:ℝ) ≠ 0 := by positivity
    calc
      _ = 2*dispY x margin*u := by field_simp
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left hu.2 (zero_le_one.trans pb.y_ge)]
  have hb : ‖wordRaw I M N Q R S ρ σ (freqs (2*H)) (freqCut H)‖ ≤
      (C*(K:ℝ)^3/baseModulus Q R S) * Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E) := by
    apply hBand hM hN hQ hR hS (by positivity) (by dsimp [E]; positivity) hρ hσ hdiv
    intro u hu v
    let σ' (s : ℕ) := σ s * eC (v*((s:ℝ)/S))
    have hσ' (s : ℕ) (hs : s ∈ Icc S (2*S)) : ‖σ' s‖ ≤ K := by
      simpa only [σ',norm_mul,norm_eC,mul_one] using hσ s hs
    have ha := hFour htl hth hshape hnlo hnhi hnmlo hnmhi hq hr hs hprod
      (by omega : 1 ≤ M) (by omega : 1 ≤ N) hQ hR hS hH hHhi
    exact ⟨ha σ' K _ (by positivity) hσ' (hω u hu),
      ha (fun s => conj (σ' s)) K _ (by positivity)
        (fun s hs => by simpa only [RCLike.norm_conj] using hσ' s hs) (hω u hu)⟩
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_
  subst K
  exact band_payment pb.x_ge hC.le hW.le
    (by exact_mod_cast pb.k_ge) hQ hR hS pb.spectrum

end ChenTriangle

end PartDispBandPayment

section PartDispBandScale

open Finset ChenSwitch TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

lemma band_scale_le {Y : ℝ} {M Q R S k : ℕ} (hY : 0 ≤ Y)
    (ht : 0 < truncationTwo Y M Q R S)
    (hk : k ∈ range (Nat.log 2 (truncationTwo Y M Q R S)+2)) :
    (2:ℝ)^k ≤ 2*Y*Q*((R*S:ℕ):ℝ)^2/M := by
  have hk' : k ≤ Nat.log 2 (truncationTwo Y M Q R S)+1 := by
    have := mem_range.mp hk
    omega
  have htop : 2^k ≤ freqTop (truncationTwo Y M Q R S) :=
    Nat.pow_le_pow_right (by decide) hk'
  have hl : (truncationTwo Y M Q R S:ℝ) ≤ Y*Q*((R*S:ℕ):ℝ)^2/M :=
    Nat.floor_le (by positivity)
  calc
    _ ≤ 2*(truncationTwo Y M Q R S:ℝ) := by
      exact_mod_cast htop.trans (freqTop_bounds ht).2
    _ ≤ 2*(Y*Q*((R*S:ℕ):ℝ)^2/M) := by gcongr
    _ = _ := by ring

lemma band_count_le {x : ℝ} {H N : ℕ} (hx : 1 ≤ x)
    (hH : 4*H < N) (hN : (N:ℝ) ≤ x) :
    ((Nat.log 2 H+2 : ℕ):ℝ) ≤ (2+(Real.log 2)⁻¹)*(1+Real.log x) := by
  have hd := dyadIndices_card_le hx ((Nat.cast_le.mpr (by omega : H ≤ N)).trans hN)
  simp only [dyadIndices,card_range,Nat.cast_add,Nat.cast_one,div_eq_mul_inv] at hd
  have hl := Real.log_nonneg hx
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Nat.cast_add,Nat.cast_ofNat]
  linarith only [hd,hl,inv_pos.mpr h2]

lemma keyWindow_bound {x Y : ℝ} {M N Q R S : ℕ}
    (sc : MomentBounds x Y M N Q R S)
    {k : ℕ × ℕ × ℕ} (hk : k ∈ DispLabel.keyWindow N Q R S) :
    (k.2.1:ℝ) ≤ x^10 ∧ (k.2.2:ℝ) ≤ x^10 := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_product.mp hk).2
  have hb := (mem_Icc.mp h₁).2
  have hc := (mem_Icc.mp h₂).2
  have hxn : 2 ≤ x := (show 2 ≤ (N:ℝ) by exact_mod_cast sc.hn.le).trans sc.hnhi
  have hx : 1 ≤ x := by linarith
  have hnr : N*R ≤ N*R*S := Nat.le_mul_of_pos_right _ sc.hs
  have hh : ((8*(N*R*S):ℕ):ℝ) ≤ x^10 := by
    calc
      _ = 2*(N:ℝ)*((4*(R*S):ℕ):ℝ) := by push_cast; ring
      _ ≤ x*x*x := mul_le_mul (mul_le_mul hxn sc.hnhi (by positivity) (by linarith))
        sc.tbound (by positivity) (by positivity)
      _ = x^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hx (by decide)
  exact ⟨(Nat.cast_le.mpr (by omega : k.2.1 ≤ 8*(N*R*S))).trans hh,(Nat.cast_le.mpr hc).trans hh⟩

lemma keyWindow_divisors {x Y : ℝ} {M N Q R S K : ℕ}
    (sc : MomentBounds x Y M N Q R S)
    (hτ : ∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card ≤ K)
    (k : ℕ × ℕ × ℕ) (hk : k ∈ DispLabel.keyWindow N Q R S) :
    k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K :=
  ⟨hτ _ (keyWindow_bound sc hk).1,hτ _ (keyWindow_bound sc hk).2⟩

end ChenTriangle

end PartDispBandScale

section PartDispThirdErrors

open Finset TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

private lemma exception_nat_ratio {N Q W : ℕ} (hq : 0 < Q) (hw : 0 < W) :
    ((2*N / (((Q+1)/2)*W) : ℕ):ℝ) ≤ 4*N/((Q:ℝ)*W) := by
  have h : Q*W ≤ 2*(((Q+1)/2)*W) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have h' : (2*N / (((Q+1)/2)*W)) * (Q*W) ≤ 4*N := by
    calc
      _ ≤ (2*N / (((Q+1)/2)*W)) * (2*(((Q+1)/2)*W)) := Nat.mul_le_mul_left _ h
      _ = 2*((2*N / (((Q+1)/2)*W))*(((Q+1)/2)*W)) := by ring
      _ ≤ 2*(2*N) := Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _)
      _ = _ := by ring
  exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast h')

private lemma exception_scale {B M N Q K W A j : ℝ}
    (hm : 0 ≤ M) (hn : 0 < N) (hq : 0 < Q) (hK : 1 ≤ K) (hW : 0 < W)
    (_hA : 0 ≤ A) (ha : A ≤ 2*N) (hj : 0 ≤ j) (hj' : j ≤ 4*N/(Q*W)) :
    (K*B)^2 * (3*M*A*K^2*(K+K*(j+1)*K)) ≤
      M*N^2/Q*B^2 * (24*K^6 * (Q/N + 1/W)) := by
  have hK2 : K ≤ K^2 := by nlinarith only [hK]
  calc
    _ ≤ (K*B)^2 * (3*M*(2*N)*K^2*(K^2+K*(4*N/(Q*W)+1)*K)) := by gcongr
    _ = M*N^2/Q*B^2 * (K^6 * (12*(Q/N) + 24*(1/W))) := by field_simp; ring
    _ ≤ _ := by
      rw [mul_assoc 24, mul_left_comm 24, mul_add 24]
      gcongr
      norm_num

theorem three_exception_on {I T : Finset ℕ} {M N Q R S W K : ℕ}
    {β : ℕ → ℂ} {B : ℝ}
    (hsub : I ⊆ Icc N (2*N)) (ht0 : 1 ≤ R*S) (hn : 3 ≤ N) (hq : 0 < Q) (hw : 0 < W) (hK : 1 ≤ K)
    (hT : T ⊆ bulkT R S) (hz : ∀ t ∈ bulkT R S, t ∉ T → β t = 0)
    (hrough : ∀ t ∈ T, ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p)
    (hd : ∀ t ∈ bulkT R S, t.divisors.card ≤ K)
    (hτ : ∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ K)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ K*B) :
    ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q*B^2 * (24*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  have hq₀ : 0 < (Q+1)/2 := by omega
  have hqs (q : ℕ) (h : q ∈ qWindow Q) : (Q+1)/2 ≤ q ∧ Odd q :=
    ⟨by have := (mem_filter.mp h).2.1; omega, (mem_filter.mp h).2.2⟩
  have hts (t : ℕ) (h : t ∈ T) : 0 < t ∧ Odd t ∧ t.divisors.card ≤ K ∧
      ∀ p : ℕ, p.Prime → p ∣ t → W ≤ p :=
    ⟨ht0.trans (mem_Icc.mp (mem_filter.mp (hT h)).1).1,
      (mem_filter.mp (hT h)).2, hd _ (hT h), hrough _ h⟩
  have his (i : ℕ) (h : i ∈ I) : 3 ≤ i ∧ i ≤ 2*N :=
    ⟨hn.trans (mem_Icc.mp (hsub h)).1, (mem_Icc.mp (hsub h)).2⟩
  have hh := exceptionalCount_bound I (qWindow Q) T hq₀ hw hqs hts his hτ
  refine (smoothThree_sub_bulk3 I T β M Q R S hT hz (mul_nonneg (Nat.cast_nonneg K) hB)
    (fun t h => hβ t (hT h))).trans ?_
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hh) (sq_nonneg _)).trans ?_
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  exact exception_scale (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hK) (by positivity) (by positivity)
    (card_I_le_two (by omega) hsub) (by positivity) (exception_nat_ratio hq hw)

theorem three_diagonal_on {I : Finset ℕ} {M N Q R S W K : ℕ} {β : ℕ → ℂ} {B : ℝ}
    (hsub : I ⊆ Icc N (2*N)) (ht0 : 1 ≤ R*S) (hn : 1 ≤ N) (hq : 0 < Q) (hK : 1 ≤ K)
    (hB : 0 ≤ B) (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ K*B) :
    ‖zero3full I β M Q R S - zero3bulk I β M Q R S‖ ≤
      (M:ℝ)*(N:ℝ)^2/Q*B^2 * (384*(K:ℝ)^6 * ((Q:ℝ)/N + 1/(W:ℝ))) := by
  have hc : ((qWindow Q).card:ℝ) ≤ 3*Q := by
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)
  have hi := card_I_le_two hn hsub
  have hk : (K:ℝ)^2 ≤ (K:ℝ)^6 := pow_le_pow_right₀ (by exact_mod_cast hK) (by norm_num)
  rw [zero3_diagonal]
  refine (norm_commonMain_le β _ hq ht0 (mul_nonneg (Nat.cast_nonneg K) hB) hβ).trans ?_
  simp only [sum_const, nsmul_eq_mul, Complex.norm_natCast]
  calc
    _ ≤ 64*((K:ℝ)*B)^2*M/Q * (3*Q*(2*N)) := by gcongr
    _ = (M:ℝ)*(N:ℝ)^2/Q*B^2 * (384*(K:ℝ)^2 * ((Q:ℝ)/N)) := by field_simp; ring
    _ ≤ _ := by
      gcongr
      exact le_add_of_nonneg_right (by positivity)

end ChenTriangle

end PartDispThirdErrors

section PartDispThirdNonfrequency

open Finset TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical

namespace ChenTriangle

private lemma third_three_add {u v w z F : ℂ} {A B C : ℝ}
    (ha : ‖u-v‖ ≤ A) (hb : ‖v-(w+F)‖ ≤ B) (hc : ‖z-w‖ ≤ C) :
    ‖u-z-F‖ ≤ A+B+C := by
  rw [show u-z-F = ((u-v)+(v-(w+F)))-(z-w) by ring]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ha hb)) hc)

/-- The third moment minus its zero mode and finite nonzero-frequency sum.
The cutoff can lie as low as half the usual Poisson scale. -/
theorem thirdNonfrequency_power (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {x margin u t q : ℝ} {M N Q R S H : ℕ}
      {I T : Finset ℕ} {w : ℕ → ℕ → ℂ},
      MomentBounds x (dispY x margin) M N Q R S → PowerBudget x margin u P →
      q+margin ≤ t → x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q →
      (dispY x margin/2)*(Q:ℝ)*((R*S:ℕ):ℝ)^2 < ((H+1:ℕ):ℝ)*M →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      T ⊆ bulkT R S → (∀ i ∈ I, ∀ b ∈ T, Nat.Coprime i b) →
      (∀ b ∈ bulkT R S, b ∉ T → splitWeight R S w b = 0) →
      (∀ b ∈ T, ∀ p : ℕ, p.Prime → p ∣ b → dispW x u ≤ p) →
      (∀ b ∈ bulkT R S, b.divisors.card ≤ dispK x margin u) →
      (∀ a ∈ Icc 1 (3*M), ∀ i ∈ I, (a*i-2).divisors.card ≤ dispK x margin u) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ‖w r s‖ ≤ dispK x margin u) →
      (dispK x margin u:ℝ)^2 *
        ‖smoothThree I (splitWeight R S w) M Q R S -
          zero3full I (splitWeight R S w) M Q R S -
          (M:ℂ)*bulkSum I (splitWeight R S w) Q R S (jointNZ M H)‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q * C * x^(-dispDelta margin u) := by
  obtain ⟨C,hC,hp⟩ := bulk3_poisson_on P
  refine ⟨816+48*C*2^P,by positivity,?_⟩
  intro x margin u t q M N Q R S H I T w sc pb hqt hN hQ hcut hi hT hcop hz hrough hd hτ hw
  let K := dispK x margin u
  let W := dispW x u
  let β := splitWeight R S w
  let U := ((R*S:ℕ):ℝ)
  let Y := dispY x margin
  let A := (M:ℝ)*(N:ℝ)^2/Q
  let D := x^(-dispDelta margin u)
  have hm : (1:ℝ) ≤ M := by exact_mod_cast sc.hm
  have hn : 1 ≤ N := by have := sc.hn; omega
  have hq : (0:ℝ) < Q := by exact_mod_cast sc.hq
  have hQx : (Q:ℝ) ≤ x := (Nat.cast_le.mpr sc.hqn).trans sc.hnhi
  have hx0 := zero_le_one.trans pb.x_ge
  have hY0 : 0 < Y := zero_lt_one.trans_le pb.y_ge
  have hmod : 0 ≤ bulkModulus Q R S := by unfold bulkModulus; positivity
  have hk : (1:ℝ) ≤ K := by exact_mod_cast pb.k_ge
  have hW : (0:ℝ) < W := by exact_mod_cast pb.w_ge
  have hsub : I ⊆ Icc N (2*N) := fun i h => mem_Icc.mpr ⟨(hi i h).2.1.le,(hi i h).2.2⟩
  have hβ (b : ℕ) (hb : b ∈ bulkT R S) : ‖β b‖ ≤ (K:ℝ)*K := by
    exact (norm_splitWeight_le w sc.hs (sc.tpos.trans (mem_Icc.mp (mem_filter.mp hb).1).1)
      (by positivity) hw).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hd b hb)) (by positivity))
  have hcop' (i : ℕ) (hi' : i ∈ I) (b : ℕ) (hb : b ∈ bulkT R S) (hne : β b ≠ 0) :
      i.Coprime b := hcop i hi' b (by by_contra h; exact hne (hz b hb h))
  have hL := three_exception_on hsub sc.tpos sc.hn sc.hq pb.w_ge pb.k_ge
    hT hz hrough hd hτ (B := (K:ℝ)) (by positivity) hβ
  have hR := three_diagonal_on (M:=M) (W:=W) hsub sc.tpos hn sc.hq pb.k_ge
    (B := (K:ℝ)) (by positivity) hβ
  have hP := hp hsub (fun i h => (hi i h).1) sc.hq_lt sc.tpos hcop'
    (K := 3*M) (H := H) sc.hm le_rfl (B := (K:ℝ)*K) (by positivity) hβ
  have hratio : bulkModulus Q R S / (((H+1:ℕ):ℝ)*M) ≤ 2*(48/Y) := by
    rw [show 2*(48/Y) = 96/Y by ring]
    rw [div_le_div_iff₀ (by positivity) (show 0 < Y by exact zero_lt_one.trans_le pb.y_ge),
      bulkModulus]
    calc
      _ = 96*((Y/2)*(Q:ℝ)*U^2) := by ring
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_left hcut.le (show 0 ≤ (96:ℝ) by norm_num) using 1 <;> ring
  have hbase : (Q:ℝ)^3*U^4/(M:ℝ)^2 ≤ x^10 := by
    have hU : U^2 ≤ x := by nlinarith only [sc.hthi,sq_nonneg U]
    calc
      _ ≤ (Q:ℝ)^3*U^4 := div_le_self (by positivity) (one_le_pow₀ hm)
      _ = (Q:ℝ)^3*(U^2)^2 := by ring
      _ ≤ x^3*x^2 := by gcongr
      _ = x^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ pb.x_ge (by norm_num)
  have hPois : (K:ℝ)^6*((Q:ℝ)^3*U^4/(M:ℝ)^2)*(48/Y)^P ≤ D := by
    refine le_trans ?_ pb.poisson
    calc
      _ ≤ (K:ℝ)^10*x^10*(48/Y)^P := by
        have hp' : (K:ℝ)^6 ≤ (K:ℝ)^10 := pow_le_pow_right₀ hk (by norm_num)
        gcongr
      _ = _ := by ring
  have hsmallQ : (K:ℝ)^10*((Q:ℝ)/N) ≤ D := pb.short hqt hN hQ
  have hsmallW : (K:ℝ)^10*(1/(W:ℝ)) ≤ D := by
    have h := pb.rough
    simpa only [div_eq_mul_inv, one_mul] using h
  have hE₁ : (K:ℝ)^2*‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖ ≤
      A*24*(D+D) := by
    refine (mul_le_mul_of_nonneg_left hL (by positivity)).trans ?_
    calc
      _ = A*24*((K:ℝ)^10*((Q:ℝ)/N)+(K:ℝ)^10*(1/(W:ℝ))) := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsmallQ hsmallW) (by positivity)
  have hE₃ : (K:ℝ)^2*‖zero3full I β M Q R S - zero3bulk I β M Q R S‖ ≤
      A*384*(D+D) := by
    refine (mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_
    calc
      _ = A*384*((K:ℝ)^10*((Q:ℝ)/N)+(K:ℝ)^10*(1/(W:ℝ))) := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hsmallQ hsmallW) (by positivity)
  have hE₂ : (K:ℝ)^2*‖bulk3 I β (3*M) M Q R S - (zero3bulk I β M Q R S +
      (M:ℂ)*bulkSum I β Q R S (jointNZ M H))‖ ≤ A*(48*C*2^P)*D := by
    refine (mul_le_mul_of_nonneg_left hP (by positivity)).trans ?_
    calc
      _ ≤ (K:ℝ)^2*(C*((K:ℝ)*K)^2*Q*(N:ℝ)^2*U^2*
          (bulkModulus Q R S/M)*(2*(48/Y))^P) := by gcongr
      _ = A*(48*C*2^P)*((K:ℝ)^6*((Q:ℝ)^3*U^4/(M:ℝ)^2)*(48/Y)^P) := by
        rw [mul_pow (2:ℝ) (48/Y) P]
        dsimp [A,U,bulkModulus]
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hPois (by positivity)
  have hh := third_three_add
    (le_refl ‖smoothThree I β M Q R S - bulk3 I β (3*M) M Q R S‖)
    (le_refl ‖bulk3 I β (3*M) M Q R S - (zero3bulk I β M Q R S +
      (M:ℂ)*bulkSum I β Q R S (jointNZ M H))‖)
    (le_refl ‖zero3full I β M Q R S - zero3bulk I β M Q R S‖)
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ (K:ℝ)^2)).trans ?_
  rw [mul_add,mul_add]
  exact (add_le_add (add_le_add hE₁ hE₂) hE₃).trans_eq (by dsimp [A,D]; ring)

end ChenTriangle

end PartDispThirdNonfrequency

section PartDispMainOverlap

open Filter Finset TwinSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

/-- At the overlap with the character large sieve, the squared modulus
already ensures that the second Poisson window reaches frequency one. -/
lemma eventually_truncationTwo_pos {margin δ : ℝ} (hδ : 2*δ < margin/100) :
    ∀ᶠ x : ℝ in atTop, ∀ {M N Q R S : ℕ},
      MomentBounds x (dispY x margin) M N Q R S →
      (N:ℝ)*M ≤ 2*x →
      x^(1/2-δ) < 8*(Q:ℝ)*R*S →
      0 < truncationTwo (dispY x margin) M Q R S := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hδ)).eventually (eventually_ge_atTop (128:ℝ))]
    with x hx hscale
  intro M N Q R S sc hnm hbig
  have hx0 := zero_lt_one.trans_le hx
  have hq : 0 < (Q:ℝ) := by exact_mod_cast sc.hq
  have hm : 0 < (M:ℝ) := by exact_mod_cast sc.hm
  have hqm : (Q:ℝ)*M ≤ 2*x :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr sc.hqn) hm.le).trans hnm
  have hs : 128*x ≤ dispY x margin * (x^(1/2-δ))^2 := by
    calc
      _ ≤ x^(margin/100-2*δ)*x := mul_le_mul_of_nonneg_right hscale hx0.le
      _ = _ := by
        unfold dispY
        rw [← Real.rpow_mul_natCast hx0.le,← Real.rpow_add hx0,
          show margin/100+(1/2-δ)*(↑(2:ℕ):ℝ) = margin/100-2*δ+1 by push_cast; ring,
          Real.rpow_add hx0,Real.rpow_one]
  have hY : 0 ≤ dispY x margin := (Real.rpow_pos_of_pos hx0 _).le
  have hp := hs.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hbig.le 2) hY)
  change 1 ≤ ⌊dispY x margin * Q * ((R*S:ℕ):ℝ)^2 / M⌋₊
  apply Nat.le_floor
  rw [Nat.cast_one,le_div_iff₀ hm,one_mul,Nat.cast_mul]
  apply le_of_mul_le_mul_left _ hq
  linarith only [hp,hqm]

lemma third_poisson_cut {Y : ℝ} {M Q R S H : ℕ} (hm : 1 ≤ M) (hy : 0 ≤ Y)
    (hH : truncationTwo Y M Q R S ≤ H) :
    (Y/2)*(Q:ℝ)*((R*S:ℕ):ℝ)^2 < ((H+1:ℕ):ℝ)*M := by
  have hM : 0 < (M:ℝ) := by exact_mod_cast hm
  have h := (Nat.lt_floor_add_one (Y*Q*((R*S:ℕ):ℝ)^2/M)).trans_le
    (add_le_add_left (Nat.cast_le.mpr hH) 1)
  rw [Nat.cast_add,Nat.cast_one]
  refine lt_of_le_of_lt ?_ ((div_lt_iff₀ hM).mp h)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (half_le_self hy) (by positivity)) (sq_nonneg _)

lemma third_weighted_sum {z e : ℂ} {x a C D : ℝ} {M N Q K : ℕ}
    (h : (K:ℝ)^2*‖z-(M:ℂ)*e‖ ≤ (M:ℝ)*N^2/Q*C*x^a)
    (h' : (K:ℝ)^2*‖e‖ ≤ (N:ℝ)^2/Q*D*x^a) :
    (K:ℝ)^2*‖z‖ ≤ (M:ℝ)*N^2/Q*(C+D)*x^a := by
  have he := mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg M)
  have hn : ‖z‖ ≤ ‖z-(M:ℂ)*e‖ + (M:ℝ)*‖e‖ := by
    simpa only [sub_add_cancel,norm_mul,Complex.norm_natCast] using
      norm_add_le (z-(M:ℂ)*e) ((M:ℂ)*e)
  refine (mul_le_mul_of_nonneg_left hn (sq_nonneg (K:ℝ))).trans ?_
  rw [mul_add, ← mul_assoc, mul_comm ((K:ℝ)^2) (M:ℝ),mul_assoc (M:ℝ) ((K:ℝ)^2)]
  exact (add_le_add h he).trans_eq (by ring)

end ChenTriangle

end PartDispMainOverlap

section PartDispMainInput

open Filter Finset ChenSwitch TwinSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

/-- The remaining high-frequency estimate for a single product box.
Each secondary column has its own weight and each endpoint is allowed. -/
def WordBulkBound (P : ℕ) (margin u C x : ℝ) : Prop :=
  ∀ {t q r s : ℝ} {M N Q R S : ℕ} {I : Finset ℕ} {ρ σ : ℕ → ℂ},
    28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
    x^t/2 ≤ (N:ℝ) → (N:ℝ) ≤ 2*x^t →
    x/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*x →
    (Q:ℝ) ≤ 2*x^q → (R:ℝ) ≤ 2*x^r → (S:ℝ) ≤ 2*x^s →
    x^(1/2-margin/10000) ≤ 8*(Q:ℝ)*R*S →
    MomentBounds x (dispY x margin) M N Q R S → PowerBudget x margin u P →
    0 < truncationTwo (dispY x margin) M Q R S →
    4*truncationTwo (dispY x margin) M Q R S < N →
    (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
    (∀ r, ¬ Odd r → ρ r = 0) → (∀ s, ¬ Odd s → σ s = 0) →
    (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ dispK x margin u) →
    (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ dispK x margin u) →
    (∀ i ∈ I, ∀ z ∈ bulkT R S, splitWeight R S (fun r s => ρ r*σ s) z ≠ 0 → i.Coprime z) →
    (∀ n : ℕ, (n:ℝ) ≤ x^10 → n.divisors.card ≤ dispK x margin u) →
    (dispK x margin u:ℝ)^2 *
      ‖bulkSum I (splitWeight R S (fun r s => ρ r*σ s)) Q R S
        (jointNZ M (freqTop (truncationTwo (dispY x margin) M Q R S)))‖ ≤
      (N:ℝ)^2/Q*C*x^(-dispDelta margin u)

end ChenTriangle

end PartDispMainInput

section PartDispTailPower

open Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenTriangle

open ChenSwitch

noncomputable section

private lemma bulk_sub (I : Finset ℕ) (β : ℕ → ℂ) (Q R S : ℕ)
    (f g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    bulkSum I β Q R S f - bulkSum I β Q R S g =
      bulkSum I β Q R S (fun q t u i j => f q t u i j - g q t u i j) := by
  simp only [bulkSum, ← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun q _ => ?_
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split_ifs
  · simp only [← sum_sub_distrib]
    refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  · simp

/-- The price of replacing the third moment's hard cutoff by the compact
cutoff used in the dyadic partition. -/
theorem bulk_cutoff_bound (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {x margin u : ℝ} {I : Finset ℕ} {M N Q R S : ℕ} {β : ℕ → ℂ},
      MomentBounds x (dispY x margin) M N Q R S → PowerBudget x margin u P →
      I ⊆ Icc N (2*N) →
      (∀ s ∈ bulkT R S, ‖β s‖ ≤ (dispK x margin u:ℝ)^3) →
      0 < truncationTwo (dispY x margin) M Q R S →
      let H := freqTop (truncationTwo (dispY x margin) M Q R S)
      (dispK x margin u:ℝ)^2 * ‖bulkSum I β Q R S (cutJointNZ M (freqs (2*H)) (cutoffWeight H)) -
        bulkSum I β Q R S (jointNZ M H)‖ ≤ (N:ℝ)^2/Q*C*x^(-dispDelta margin u) := by
  obtain ⟨C,hC,hcut⟩ := cutJointNZ_replace P
  refine ⟨192*C,by positivity,?_⟩
  intro x margin u I M N Q R S β sc pb hI hβ htr H
  let K := (dispK x margin u:ℝ)
  let Y := dispY x margin
  let D := bulkModulus Q R S
  let E := C/(M:ℝ)*(48/Y)^P
  have hM : 0 < (M:ℝ) := by exact_mod_cast sc.hm
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast sc.hq
  have hY : 0 < Y := zero_lt_one.trans_le pb.y_ge
  have hh := (freqTop_bounds htr).1
  have hHn : 0 < H := htr.trans hh
  have hH : 0 < (H:ℝ) := by exact_mod_cast hHn
  have hfloor : Y*(Q:ℝ)*((R*S:ℕ):ℝ)^2/M < H := by
    apply lt_of_lt_of_le (Nat.lt_floor_add_one _)
    have hh' : truncationTwo Y M Q R S + 1 ≤ H := hh
    have hh'' : ((truncationTwo Y M Q R S:ℕ):ℝ)+1 ≤ (H:ℝ) := by exact_mod_cast hh'
    exact hh''
  have hD : D/(H*M) ≤ 48/Y := by
    unfold D bulkModulus
    apply (div_le_div_iff₀ (by positivity) hY).mpr
    have hh := (div_lt_iff₀ hM).mp hfloor
    nlinarith only [mul_le_mul_of_nonneg_left hh.le (by norm_num : (0:ℝ) ≤ 48)]
  rw [bulk_sub]
  have hbound : ‖bulkSum I β Q R S (fun q t u' i j =>
      cutJointNZ M (freqs (2*H)) (cutoffWeight H) q t u' i j - jointNZ M H q t u' i j)‖ ≤
      192*(K^3)^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E := by
    apply bulkSum_norm_on hI (by have := sc.hn; omega) sc.tpos (by positivity) (by dsimp [E]; positivity) hβ
    intro q hq i hi j hj hne hmod t ht u' hu htu htβ huβ
    have hq' := (mem_Icc.mp (mem_filter.mp hq).1).1
    have ht' := sc.tpos.trans (mem_Icc.mp (mem_filter.mp ht).1).1
    have hu' := sc.tpos.trans (mem_Icc.mp (mem_filter.mp hu).1).1
    refine (hcut hHn sc.hm hq' ht' hu').trans ?_
    unfold E
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have hb := div_le_div_of_nonneg_right (le_bulkModulus hq ht hu) (show 0 ≤ (H:ℝ)*M by positivity)
    exact (by simpa only [Nat.cast_mul] using hb.trans hD)
  have hcap : (Q:ℝ)^2*((R*S:ℕ):ℝ)^2/M ≤ x^10 := by
    have hQM : (Q:ℝ) ≤ x := (Nat.cast_le.mpr sc.hqn).trans sc.hnhi
    have hT : ((R*S:ℕ):ℝ)^2 ≤ x := by linarith only [sc.hthi, sq_nonneg (((R*S:ℕ):ℝ))]
    have hx : 0 ≤ x := zero_le_one.trans pb.x_ge
    have hm : (1:ℝ) ≤ M := by exact_mod_cast sc.hm
    calc
      _ ≤ x^2*x/1 := by gcongr
      _ = x^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ pb.x_ge (by decide)
  have hK : 1 ≤ K := by dsimp [K]; exact_mod_cast pb.k_ge
  have hKpow : K^8 ≤ K^10 := pow_le_pow_right₀ hK (by decide)
  refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans ?_
  calc
    _ = (N:ℝ)^2/Q*(192*C) * (((Q:ℝ)^2*((R*S:ℕ):ℝ)^2/M) * K^8 * (48/Y)^P) := by
      unfold E
      field_simp
      ring
    _ ≤ (N:ℝ)^2/Q*(192*C) * (x^10*K^10*(48/Y)^P) := by gcongr
    _ ≤ _ := by exact mul_le_mul_of_nonneg_left pb.poisson (by positivity)

end
end ChenTriangle

end PartDispTailPower

section PartDispWordBulk

open Filter Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenTriangle

open ChenSwitch

noncomputable section

private lemma splitWeight_le_cube {R S t K : ℕ} (hS : 1 ≤ S)
    {ρ σ : ℕ → ℂ} (hρ : ∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ K)
    (hσ : ∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ K) (ht : 0 < t) (hτ : t.divisors.card ≤ K) :
    ‖splitWeight R S (fun r s => ρ r*σ s) t‖ ≤ (K:ℝ)^3 := by
  unfold splitWeight
  have h (s : ℕ) (hs : s ∈ Icc S (2*S)) :
      ‖∑ r ∈ Icc R (2*R), if t = r*s then ρ r*σ s else 0‖ ≤
      if s ∣ t then (K:ℝ)^2 else 0 := by
    by_cases hd : s ∣ t
    · rw [ite_eq_left hd]
      have hs0 : 0 < s := hS.trans (mem_Icc.mp hs).1
      have he : (t/s)*s = t := Nat.div_mul_cancel hd
      have hdif {r : ℕ} (h : r ≠ t/s) : t ≠ r*s :=
        fun he' => h (Nat.eq_of_mul_eq_mul_right hs0 (he'.symm.trans he.symm))
      by_cases hm : t/s ∈ Icc R (2*R)
      · rw [sum_eq_single_of_mem (t/s) hm (fun r _ hn => ite_eq_right (hdif hn)),
          ite_eq_left he.symm, norm_mul, sq]
        exact mul_le_mul (hρ _ hm) (hσ _ hs) (norm_nonneg _) (by positivity)
      · rw [sum_eq_zero (fun r hr => ite_eq_right (hdif (fun h => hm (h ▸ hr)))),norm_zero]
        positivity
    · rw [ite_eq_right hd]
      simp only [show ∀ r : ℕ, t ≠ r*s from fun r h => hd ⟨r,by simpa [mul_comm] using h⟩,
        ite_false,sum_const_zero,norm_zero,le_refl]
  calc
    _ ≤ ∑ s ∈ Icc S (2*S), ‖∑ r ∈ Icc R (2*R), if t = r*s then ρ r*σ s else 0‖ := norm_sum_le _ _
    _ ≤ ∑ s ∈ Icc S (2*S), if s ∣ t then (K:ℝ)^2 else 0 := sum_le_sum h
    _ = ∑ _s ∈ (Icc S (2*S)).filter (fun s => s ∣ t), (K:ℝ)^2 := (sum_filter _ _).symm
    _ ≤ ∑ _s ∈ t.divisors, (K:ℝ)^2 := sum_le_sum_of_subset_of_nonneg
      (fun s hs => Nat.mem_divisors.mpr ⟨(mem_filter.mp hs).2,ht.ne'⟩) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,show (K:ℝ)^3 = K*K^2 by ring]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hτ) (sq_nonneg _)

private theorem eventually_log_spend (C : ℝ) (hC : 0 ≤ C) {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ x : ℝ in atTop, C*(1+Real.log x)*x^(-γ) ≤ 1 := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    eventually_power_log_le (2*C) 1 0 hγ,eventually_ge_atTop (0:ℝ)] with x hx h hx₀
  rw [Real.rpow_one,neg_zero,Real.rpow_zero] at h
  exact (show C*(1+Real.log x)*x^(-γ) ≤ 2*C*Real.log x*x^(-γ) from by
    have hs : 1+Real.log x ≤ 2*Real.log x := by linarith only [hx]
    calc
      _ ≤ C*(2*Real.log x)*x^(-γ) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs hC) (Real.rpow_nonneg hx₀ _)
      _ = _ := by ring).trans h

private lemma combine_bulk_errors (a : ℝ) (z z' : ℂ) (A B : ℝ)
    (ha : 0 ≤ a) (h₁ : a*‖z'‖ ≤ 2*A) (h₂ : a*‖z'-z‖ ≤ B) :
    a*‖z‖ ≤ 2*A+B := by
  have h : ‖z‖ ≤ ‖z'‖+‖z'-z‖ := by
    rw [← norm_sub_rev z z']
    have he : z = z'+(z-z') := by ring
    calc
      _ = ‖z'+(z-z')‖ := congrArg norm he
      _ ≤ _ := norm_add_le _ _
  exact (mul_le_mul_of_nonneg_left h ha).trans (by rw [mul_add]; exact add_le_add h₁ h₂)

set_option maxHeartbeats 800000 in
/-- From the fourth moment estimate and the finite dispersion reduction to
the high-frequency hypothesis used by the rectangle assembly. -/
theorem eventually_wordBulk (hFour : WFourInput) (P : ℕ) {margin u : ℝ}
    (hm₀ : (1/10^8 : ℝ) ≤ margin) (hm₁ : margin ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop, WordBulkBound P margin u C x := by
  obtain ⟨C,hC,hBand⟩ := eventually_oneBand_power hFour (u:=u) hm₀ hm₁
  obtain ⟨E,hE,hTail⟩ := bulk_cutoff_bound P
  let L := (2 + (Real.log 2)⁻¹)
  have hL : 0 ≤ L := by
    unfold L
    have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hδ : 0 < margin/40 := by linarith
  refine ⟨2+E,by positivity,?_⟩
  filter_upwards [hBand, eventually_log_spend (L*C) (by positivity) hδ,
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 28/100)).eventually (eventually_ge_atTop 6),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 56/100)).eventually (eventually_ge_atTop 18)]
    with x hxBand hxLog hxN hxM
  intro t q r s M N Q R S I ρ σ htl hth hshape hnlo hnhi hnmlo hnmhi
    hq hr hs hprod sc pb htr htrlt hi hρo hσo hρ hσ hcop hτ
  let H₀ := truncationTwo (dispY x margin) M Q R S
  let H := freqTop H₀
  let K := dispK x margin u
  let β := splitWeight R S (fun r s => ρ r * σ s)
  have hx0 : 0 ≤ x := zero_le_one.trans pb.x_ge
  have hN : 3 ≤ N := by
    have hh := Real.rpow_le_rpow_of_exponent_le pb.x_ge htl
    have h : (3:ℝ) ≤ N := by linarith only [hxN.trans hh,hnlo]
    exact_mod_cast h
  have hM : 3 ≤ M := by
    have hh := Real.rpow_le_rpow_of_exponent_le pb.x_ge (show t ≤ 44/100 by exact hth)
    have hN' := hnhi.trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
    have hxp : 0 < x := zero_lt_one.trans_le pb.x_ge
    have hpow : x^(56/100:ℝ)*x^(44/100:ℝ) = x := by
      rw [← Real.rpow_add hxp,show (56/100:ℝ)+44/100=1 by norm_num,Real.rpow_one]
    have hh' := mul_le_mul_of_nonneg_right hxM (Real.rpow_nonneg hx0 (44/100:ℝ))
    rw [hpow] at hh'
    have hh₁ : (3:ℝ)*N ≤ x/3 := by linarith only [hN',hh']
    have hNM : (N:ℝ)*3 ≤ (N:ℝ)*M := by
      simpa only [mul_comm (N:ℝ) 3] using hh₁.trans hnmlo
    exact_mod_cast (le_of_mul_le_mul_left hNM (by exact_mod_cast (by omega : 0<N)))
  have hI : I ⊆ Icc N (2*N) := fun i h => mem_Icc.mpr ⟨(hi i h).2.1.le, (hi i h).2.2⟩
  have hIp (i : ℕ) (h : i ∈ I) : i.Prime := (hi i h).1
  have hβ (z : ℕ) (hz : z ∈ bulkT R S) : ‖β z‖ ≤ (K:ℝ)^3 := by
    have hz₀ : 0 < z := sc.tpos.trans (mem_Icc.mp (mem_filter.mp hz).1).1
    have hzX : (z:ℝ) ≤ x := by
      exact (show (z:ℝ) ≤ ((4*(R*S):ℕ):ℝ) from Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hz).1).2)
        |>.trans sc.tbound
    exact splitWeight_le_cube sc.hs hρ hσ hz₀
      (hτ z (hzX.trans (by
        simpa only [pow_one] using pow_le_pow_right₀ pb.x_ge (show 1 ≤ (10:ℕ) by decide))))
  have hdiv := keyWindow_divisors sc hτ
  have hq₀ : 0 < (Q:ℝ) := by exact_mod_cast sc.hq
  have hk (k : ℕ) (hk : k ∈ range (Nat.log 2 H₀+2)) :
      (K:ℝ)^2 * ‖wordRaw I M N Q R S ρ σ (freqs (2*(2^k))) (freqCut (2^k))‖ ≤
        (N:ℝ)^2/Q*C*x^(-dispDelta margin u)*x^(-(margin/40)) := by
    apply hxBand htl hth hshape hnlo hnhi hnmlo hnmhi hq hr hs hprod hM hN sc.hq sc.hr sc.hs
      (Nat.one_le_pow _ _ (by decide)) _ pb rfl hρ hσ hdiv
    have hh := band_scale_le (zero_le_one.trans pb.y_ge) htr hk
    simpa only [baseModulus,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_assoc] using hh
  have hkc (k : ℕ) (hik : k ∈ range (Nat.log 2 H₀+2)) :
      (K:ℝ)^2 * ‖wordRaw I M N Q R S (fun r => conj (ρ r)) (fun s => conj (σ s))
        (freqs (2*(2^k))) (freqCut (2^k))‖ ≤
        (N:ℝ)^2/Q*C*x^(-dispDelta margin u)*x^(-(margin/40)) := by
    apply hxBand htl hth hshape hnlo hnhi hnmlo hnmhi hq hr hs hprod hM hN sc.hq sc.hr sc.hs
      (Nat.one_le_pow _ _ (by decide)) _ pb rfl
      (fun r hr => by simpa only [RCLike.norm_conj] using hρ r hr)
      (fun s hs => by simpa only [RCLike.norm_conj] using hσ s hs) hdiv
    have hh := band_scale_le (zero_le_one.trans pb.y_ge) htr hik
    simpa only [baseModulus,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_pow,mul_assoc] using hh
  have hj : H = 2^(Nat.log 2 H₀+1) := rfl
  have hcnt := band_count_le pb.x_ge htrlt sc.hnhi
  have hAb (ρ' σ' : ℕ → ℂ) (hlocal : ∀ k ∈ range (Nat.log 2 H₀+2),
      (K:ℝ)^2 * ‖wordRaw I M N Q R S ρ' σ' (freqs (2*(2^k))) (freqCut (2^k))‖ ≤
        (N:ℝ)^2/Q*C*x^(-dispDelta margin u)*x^(-(margin/40))) :
      (K:ℝ)^2 * ‖wordRaw I M N Q R S ρ' σ' (freqs (2*H)) (cutoffWeight H)‖ ≤
        (N:ℝ)^2/Q*x^(-dispDelta margin u) := by
    rw [hj,wordRaw_cutoff_sum]
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [mul_sum]
    refine (sum_le_sum hlocal).trans ?_
    rw [sum_const,nsmul_eq_mul,card_range]
    calc
      _ ≤ (L*(1+Real.log x))*((N:ℝ)^2/Q*C*x^(-dispDelta margin u)*x^(-(margin/40))) := by
        exact mul_le_mul_of_nonneg_right hcnt (by positivity)
      _ = (N:ℝ)^2/Q*x^(-dispDelta margin u) *
          ((L*C)*(1+Real.log x)*x^(-(margin/40))) := by ring
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hxLog (by positivity :
         0 ≤ (N:ℝ)^2/Q*x^(-dispDelta margin u))
  let A := (N:ℝ)^2/Q*x^(-dispDelta margin u)
  let S₁ := wordRaw I M N Q R S ρ σ (freqs (2*H)) (cutoffWeight H)
  let S₂ := wordRaw I M N Q R S (fun r => conj (ρ r)) (fun s => conj (σ s))
        (freqs (2*H)) (cutoffWeight H)
  have hAb₁ : (K:ℝ)^2 * ‖S₁‖ ≤ A := hAb ρ σ hk
  have hAb₂ : (K:ℝ)^2 * ‖S₂‖ ≤ A := hAb (fun r => conj (ρ r)) (fun s => conj (σ s)) hkc
  have hsoftEq :
      bulkSum I β Q R S (cutJointNZ M (freqs (2*H)) (cutoffWeight H)) = S₁ + S₂ :=
    bulkSum_eq_wordRaw_add (by omega : 1 ≤ N) sc.hq hI hIp hρo hσo hcop
      sc.hq_lt sc.tpos M (freqs (2*H)) (cutoffWeight H)
  have hsoft : (K:ℝ)^2 *
      ‖bulkSum I β Q R S (cutJointNZ M (freqs (2*H)) (cutoffWeight H))‖ ≤ 2*A := by
    rw [hsoftEq]
    calc
      _ ≤ (K:ℝ)^2 * (‖S₁‖ + ‖S₂‖) :=
        mul_le_mul_of_nonneg_left (norm_add_le _ _) (sq_nonneg _)
      _ = (K:ℝ)^2 * ‖S₁‖ + (K:ℝ)^2 * ‖S₂‖ := by rw [mul_add]
      _ ≤ A+A := add_le_add hAb₁ hAb₂
      _ = _ := (two_mul A).symm
  let z := bulkSum I β Q R S (jointNZ M H)
  let z' := bulkSum I β Q R S (cutJointNZ M (freqs (2*H)) (cutoffWeight H))
  have ht : (K:ℝ)^2 * ‖z'-z‖ ≤ (N:ℝ)^2/Q*E*x^(-dispDelta margin u) :=
    hTail sc pb hI hβ htr
  change (K:ℝ)^2*‖z‖ ≤ (N:ℝ)^2/Q*(2+E)*x^(-dispDelta margin u)
  exact combine_bulk_errors ((K:ℝ)^2) z z' A ((N:ℝ)^2/Q*E*x^(-dispDelta margin u))
    (sq_nonneg _) hsoft ht |>.trans_eq (by dsimp [A]; ring)

end
end ChenTriangle

end PartDispWordBulk

section PartDispMainThird

open Filter Finset ChenSwitch TwinSwitch TwinSwitch.RChenETwo TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

private lemma small_factor_range {x Y : ℝ} {M N Q R S : ℕ}
    (sc : MomentBounds x Y M N Q R S) (hx : 1 ≤ x)
    {v : ℕ} (hv : v ≤ 2*R ∨ v ≤ 2*S) : (v:ℝ) ≤ x^10 := by
  have hr : R ≤ R*S := Nat.le_mul_of_pos_right _ sc.hs
  have hs : S ≤ R*S := Nat.le_mul_of_pos_left _ sc.hr
  have hv' : v ≤ 4*(R*S) := by omega
  exact (Nat.cast_le.mpr hv').trans (sc.tbound.trans (le_self_pow₀ hx (by decide)))

/-- Add the nonfrequency estimate at the rounded Fourier endpoint.
The short-prime coprimality test is performed on the folded support. -/
theorem eventually_thirdAt_of_wordBulkBound (P B : ℕ) {margin u C : ℝ}
    (hm : 0 < margin) (hm' : margin ≤ 1) (hu : 0 < u) (hC : 0 < C) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ᶠ x : ℝ in atTop, WordBulkBound P margin u C x →
      ∀ {t q r s : ℝ} {M N Q R S : ℕ} {I : Finset ℕ} {ρ σ : ℕ → ℂ},
        28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
        x^t/2 ≤ (N:ℝ) → (N:ℝ) ≤ 2*x^t →
        x/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*x →
        (Q:ℝ) ≤ 2*x^q → (R:ℝ) ≤ 2*x^r → (S:ℝ) ≤ 2*x^s →
        x^(1/2-margin/10000) < 8*(Q:ℝ)*R*S →
        (∀ r, ¬ Odd r → ρ r = 0) → (∀ s, ¬ Odd s → σ s = 0) →
        (∀ r, ‖ρ r‖ ≤ (r.divisors.card:ℝ)^B) →
        (∀ s, ‖σ s‖ ≤ (s.divisors.card:ℝ)^B) →
        ThirdAt P x margin u C₃ M N Q R S I (fun r s => ρ r*σ s) := by
  obtain ⟨C₀,hC₀,h₀⟩ := thirdNonfrequency_power P
  refine ⟨C₀+C,by positivity,?_⟩
  filter_upwards [eventually_truncationTwo_pos (δ:=margin/10000) (margin:=margin)
      (by linarith), eventually_moments_shape hm hm',
    eventually_divisor_power_divK (j:=B) hm hu,
    eventually_divisor_power_divK (j:=1) hm hu] with x htrunc hgeom hτB hτ₁
  intro hword t q r s M N Q R S I ρ σ ht ht' hshape hn hn' hnm hnm' hq hr hs hbig
    hρ hσ hρ' hσ' q₀ t₀ T sc pb hqt₀ hn₀ hq₀ _ hi hT hc hz hrough hd hτ hw
  have hpos := htrunc sc hnm' hbig
  have hlt := (hgeom ht ht' hshape hn hn' hnm sc.hq hq sc.hr hr sc.hs hs).2.2.1
  have hcut := third_poisson_cut sc.hm (zero_le_one.trans pb.y_ge)
    (freqTop_bounds hpos).1.le
  have he := h₀ sc pb hqt₀ hn₀ hq₀ hcut hi hT hc hz hrough hd hτ hw
  have hρK (v : ℕ) (hv : v ∈ Icc R (2*R)) : ‖ρ v‖ ≤ dispK x margin u := by
    apply (hρ' v).trans
    exact_mod_cast hτB v (small_factor_range sc pb.x_ge (.inl (mem_Icc.mp hv).2))
  have hσK (z : ℕ) (hz' : z ∈ Icc S (2*S)) : ‖σ z‖ ≤ dispK x margin u := by
    apply (hσ' z).trans
    exact_mod_cast hτB z (small_factor_range sc pb.x_ge (.inr (mem_Icc.mp hz').2))
  have hfreq := hword ht ht' hshape hn hn' hnm hnm' hq hr hs hbig.le sc pb hpos hlt hi
    hρ hσ hρK hσK
    (fun i hi' b hb hne => hc i hi' b (by by_contra h; exact hne (hz b hb h)))
    (fun n hh => by simpa only [pow_one] using hτ₁ n hh)
  exact third_weighted_sum he hfreq

theorem eventually_thirdRange_of_wordBulkBound (P B : ℕ) {margin u C : ℝ}
    (hm : 0 < margin) (hm' : margin ≤ 1) (hu : 0 < u) (hC : 0 < C) :
    ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ᶠ X : ℕ in atTop, WordBulkBound P margin u C X →
      ∀ {t q r s : ℝ} {M N D₁ D₂ D₃ : ℕ} {I : Finset ℕ} {b c : ℕ → ℂ},
        28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
        (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
        (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
        (D₁:ℝ) ≤ 2*(X:ℝ)^q → (D₂:ℝ) ≤ 2*(X:ℝ)^r → (D₃:ℝ) ≤ 2*(X:ℝ)^s →
        (∀ v ∈ oddModuli D₂, ‖b v‖ ≤ (v.divisors.card:ℝ)^B) →
        (∀ z ∈ oddModuli D₃, ‖c z‖ ≤ (z.divisors.card:ℝ)^B) →
        ThirdRange P X margin u (margin/10000) C₃ M N D₁ D₂ D₃ I (fun v z => b v*c z) := by
  obtain ⟨C₃,hC₃,h₃⟩ := eventually_thirdAt_of_wordBulkBound P B hm hm' hu hC
  refine ⟨C₃,hC₃,?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h₃,eventually_ge_atTop (1:ℕ)]
    with X h hX
  intro hword t q r s M N D₁ D₂ D₃ I b c ht ht' hshape hn hn' hnm hnm' hq hr hs hb hc
    i hi j hj k hk hbig
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  rw [dyadPairWeight_mul]
  intro q₀ t₀ T sc pb hqt hn₀ hq₀ hN hi₀ hT
  refine h hword ht ht' hshape hn hn' hnm hnm'
    (dyad_rpow_bound hx hshape.q_nonneg hq hi)
    (dyad_rpow_bound hx hshape.r_nonneg hr hj)
    (dyad_rpow_bound hx hshape.s_nonneg hs hk) ?_
    (dyad_alpha_odd D₂ j b) (dyad_alpha_odd D₃ k c)
    (dyadWeight_divisor hb) (dyadWeight_divisor hc) sc pb hqt hn₀ hq₀ hN hi₀ hT
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using hbig

end ChenTriangle

end PartDispMainThird

section PartDispMainFinish

open Filter Finset TwinSwitch TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

/-- A uniform high-frequency estimate implies the three-column
discrepancy for arbitrary long subsets, including the small modulus range. -/
theorem triple_rect_of_wordBulkBound (A B P : ℕ) {margin u C₀ : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u)
    (hP : 20 ≤ (P:ℝ)*margin/100) (hC₀ : 0 < C₀)
    (hword : ∀ᶠ X : ℕ in atTop, WordBulkBound P margin u C₀ X) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {t q r s : ℝ} {N M V D₁ D₂ D₃ : ℕ} {J : Finset ℕ} {a b c : ℕ → ℂ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
      (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
      N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
      (D₁:ℝ) ≤ 2*(X:ℝ)^q → (D₂:ℝ) ≤ 2*(X:ℝ)^r → (D₃:ℝ) ≤ 2*(X:ℝ)^s →
      (∀ n ∈ oddModuli D₁, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ‖b v‖ ≤ (v.divisors.card:ℝ)^B) →
      (∀ z ∈ oddModuli D₃, ‖c z‖ ≤ (z.divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, b v*c z ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*z → (X:ℝ)^u ≤ p) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, b v*c z ≠ 0 →
        ∀ i ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime i (v*z)) →
      (∀ p ∈ oddModuli D₁, ∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, a p*b v*c z ≠ 0 →
        ∀ m ∈ J, Nat.Coprime m (p*v*z)) →
      ‖∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
        a p*b v*c z*(discPrimeRect ((Ioc N V).filter Nat.Prime) J (p*v*z) : ℂ)‖ ≤
        C * X / (Real.log X)^A := by
  have hm : 0 < margin := by linarith
  obtain ⟨C₃,hC₃,h₃⟩ := eventually_thirdRange_of_wordBulkBound P B hm hm₁ hu hC₀
  obtain ⟨C,hC,h⟩ := aggregate_three_rect A B P hm₀ hm₁ hu
    (by positivity : 0 < margin/10000) hP hC₃
  refine ⟨C,hC,?_⟩
  filter_upwards [hword,h₃,h] with X hw hspec hbox
  intro t q r s N M V D₁ D₂ D₃ J a b c ht ht' hshape hn hn' hnm hnm' hv hv' hJ
    hq hr hs ha hb hc hwr hwc hmc
  exact hbox ht ht' hshape hn hn' hnm hnm' hv hv' hJ hq hr hs ha hb hc hwr hwc hmc
    (hspec hw ht ht' hshape hn hn' hnm hnm' hq hr hs hb hc)

end ChenTriangle

end PartDispMainFinish

section PartDispFinal

open Filter Finset ChenSwitch TwinSwitch TwinSwitch.RChenDisp Dyadic2k.RI
open scoped Classical

namespace ChenTriangle

/-- Three independently weighted modulus columns for the switched triple sequence. -/
theorem triple_rect_of_wFour (hFour : WFourInput) (A B : ℕ) {margin u : ℝ}
    (hm₀ : 1/10^8 ≤ margin) (hm₁ : margin ≤ 1) (hu : 0 < u) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ∀ {t q r s : ℝ} {N M V D₁ D₂ D₃ : ℕ} {J : Finset ℕ} {a b c : ℕ → ℂ},
      28/100 ≤ t → t ≤ 44/100 → TripleShape margin t q r s →
      (X:ℝ)^t/2 ≤ N → (N:ℝ) ≤ 2*(X:ℝ)^t →
      (X:ℝ)/3 ≤ (N:ℝ)*M → (N:ℝ)*M ≤ 2*(X:ℝ) →
      N ≤ V → V ≤ 2*N → J ⊆ Icc M (2*M) →
      (D₁:ℝ) ≤ 2*(X:ℝ)^q → (D₂:ℝ) ≤ 2*(X:ℝ)^r → (D₃:ℝ) ≤ 2*(X:ℝ)^s →
      (∀ n ∈ oddModuli D₁, ‖a n‖ ≤ (n.divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ‖b v‖ ≤ (v.divisors.card:ℝ)^B) →
      (∀ z ∈ oddModuli D₃, ‖c z‖ ≤ (z.divisors.card:ℝ)^B) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, b v*c z ≠ 0 →
        ∀ p : ℕ, p.Prime → p ∣ v*z → (X:ℝ)^u ≤ p) →
      (∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, b v*c z ≠ 0 →
        ∀ i ∈ (Ioc N V).filter Nat.Prime, Nat.Coprime i (v*z)) →
      (∀ p ∈ oddModuli D₁, ∀ v ∈ oddModuli D₂, ∀ z ∈ oddModuli D₃, a p*b v*c z ≠ 0 →
        ∀ m ∈ J, Nat.Coprime m (p*v*z)) →
      ‖∑ p ∈ oddModuli D₁, ∑ v ∈ oddModuli D₂, ∑ z ∈ oddModuli D₃,
        a p*b v*c z*(discPrimeRect ((Ioc N V).filter Nat.Prime) J (p*v*z) : ℂ)‖ ≤
        C * X / (Real.log X)^A := by
  have hm : 0 < margin := (by norm_num : (0:ℝ)<1/10^8).trans_le hm₀
  obtain ⟨P,hP⟩ := exists_nat_ge (2000/margin)
  have hP' : 20 ≤ (P:ℝ)*margin/100 := by
    have hh := (div_le_iff₀ hm).mp hP
    linarith
  obtain ⟨C,hC,h⟩ := eventually_wordBulk hFour P (u:=u) hm₀ hm₁
  exact triple_rect_of_wordBulkBound A B P hm₀ hm₁ hu hP' hC
    (tendsto_natCast_atTop_atTop.eventually h)

end ChenTriangle

end PartDispFinal
