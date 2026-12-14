import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispWeightedMain
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.ETwo
import Conjectures.Goldbach.WeakChen17693SmallFactorTail.ExceptionalModuli
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispScales

section PartDispMainVariance

open Finset Filter TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

private lemma main_nat_log {x : ℝ} {D : ℕ} (hl : 1 ≤ Real.log x)
    (hd : 1 ≤ D) (hD : (D:ℝ) ≤ x) :
    ((Nat.log 2 D+1:ℕ):ℝ) ≤ 3 * Real.log x := by
  have h2 : (1/2:ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hb := Real.log_le_log (by positivity : 0 < (2:ℝ)^Nat.log 2 D)
    (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.ne_of_gt hd) : (2:ℝ)^Nat.log 2 D ≤ (D:ℝ))
  rw [Real.log_pow] at hb
  have hdx := Real.log_le_log (by positivity : (0:ℝ)<D) hD
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hl, hb, hdx, mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (Nat.log 2 D))]

private lemma main_tail {N Q L : ℕ} {l : ℝ}
    (hl : 0 < l) (hc : l ≤ 2*L) (hq : (Q:ℝ) ≤ 4*N/l) :
    Real.pi * ((2*N-N:ℕ):ℝ) / L + 4*((3*Q:ℕ):ℝ) ≤ 56*N/l := by
  have h3 : Real.pi < 4 := Real.pi_lt_four
  rw [show 2*N-N=N by omega,Nat.cast_mul,Nat.cast_ofNat]
  calc
    _ ≤ 4*(N:ℝ)/(l/2) + 4*(3*(4*N/l)) := by
      exact add_le_add (div_le_div₀ (by positivity) (by gcongr) (by positivity)
        (by linarith only [hc])) (by gcongr)
    _ = _ := by ring

lemma main_variance_le {x : ℝ} {N Q L : ℕ} {l : ℝ} {I : Finset ℕ}
    (hl : 1 ≤ Real.log x) (hl' : 0 < l) (hL : 1 ≤ L) (hcut : l ≤ 2*L)
    (hd : 3*Q < N) (hD : (N:ℝ) ≤ x) (hq : (Q:ℝ) ≤ 4*N/l)
    (hi : ∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) :
    (∑ q ∈ qWindow Q, ‖(highVariance I L q:ℂ)‖) ≤
      3024*(Real.log x)^4*(N:ℝ)^2/l := by
  have hsum : (∑ q ∈ qWindow Q, ‖(highVariance I L q:ℂ)‖) ≤
      ∑ q ∈ Icc 1 (3*Q), highVariance I L q := by
    simp only [Complex.norm_real, Real.norm_of_nonneg (highVariance_nonneg I L _)]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun q _ _ => highVariance_nonneg I L q)
  refine hsum.trans ?_
  by_cases h : L ≤ 3*Q
  · have hi' : I ⊆ Ioc N (2*N) := fun i h => mem_Ioc.mpr (hi i h).2
    have hc : (I.card:ℝ) ≤ N := by
      have h' := card_le_card hi'
      rw [Nat.card_Ioc] at h'
      exact_mod_cast (show I.card ≤ N by omega)
    have hk := highVariance_mean_bound I (show N ≤ 2*N by omega) hi'
      (fun i h => ⟨(hi i h).1, hd.trans (hi i h).2.1⟩) hL h
    have hd' := hL.trans h
    have hdx : ((3*Q:ℕ):ℝ) ≤ x := (Nat.cast_le.mpr hd.le).trans hD
    have hlog := Real.log_le_log (by positivity : (0:ℝ) < (3*Q:ℕ)) hdx
    have h0 := Real.log_nonneg (show (1:ℝ) ≤ (3*Q:ℕ) by exact_mod_cast hd')
    have h1 : 2 * Real.log ((3*Q:ℕ):ℝ) + 1 ≤ 3*Real.log x := by linarith only [hl,hlog]
    have h2 : Real.log ((3*Q:ℕ):ℝ) + 1 ≤ 2*Real.log x := by linarith only [hl,hlog]
    have h3 := main_nat_log hl hd' hdx
    have h4 := main_tail hl' hcut hq
    refine hk.trans ?_
    calc
      _ ≤ (3*Real.log x * (2*Real.log x)) *
          (3*Real.log x * (3*Real.log x) * N * (56*N/l)) := by gcongr
      _ = _ := by ring
  · rw [sum_eq_zero (fun q hq => highVariance_zero I
      ((mem_Icc.mp hq).2.trans (le_of_not_ge h)))]
    positivity

lemma eventual_main_cut (Lpow : ℕ) :
    ∀ᶠ x : ℝ in atTop, ∀ {margin t q : ℝ} {N Q : ℕ},
      1/10^8 ≤ margin → q+margin ≤ t → x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q →
      (Q:ℝ) ≤ 4*N/(Real.log x)^Lpow := by
  have hp := eventually_power_log_le 1 0 Lpow (by norm_num : (0:ℝ) < 1/10^8)
  filter_upwards [hp,eventually_gt_atTop (1:ℝ)] with x h hx
  intro margin t q N Q hm hqt hn hq
  have hN : (0:ℝ) < N := lt_of_lt_of_le (by positivity) hn
  have hl := Real.log_pos hx
  rw [Real.rpow_zero,one_mul,one_mul,Real.rpow_neg hl.le,Real.rpow_natCast] at h
  have hh : x^(-margin) ≤ ((Real.log x)^Lpow)⁻¹ :=
    (Real.rpow_le_rpow_of_exponent_le hx.le (neg_le_neg hm)).trans h
  have he := (disp_q_ratio hx.le hqt hn hq).trans
    (mul_le_mul_of_nonneg_left hh (by norm_num))
  calc
    _ ≤ (4*((Real.log x)^Lpow)⁻¹)*N := (div_le_iff₀ hN).mp he
    _ = _ := by ring

end TwinSwitch.Disp

end PartDispMainVariance

section PartDispWeightMoments

open Finset BigOperators
open scoped Classical

namespace TwinSwitch.Disp

noncomputable section

lemma splitWeight_norm_divisors {R S t : ℕ} (w : ℕ → ℕ → ℂ) (B : ℕ) (hS : 1 ≤ S)
    (ht : 0 < t) (hw : ∀ r s, ‖w r s‖ ≤ ((r*s).divisors.card : ℝ)^B) :
    ‖ETwo.splitWeight R S w t‖ ≤ (t.divisors.card : ℝ)^(B+1) := by
  classical
  let v : ℕ → ℕ → ℂ := fun r s => if t=r*s then w r s else 0
  have heq : ETwo.splitWeight R S w t = ETwo.splitWeight R S v t := by
    unfold ETwo.splitWeight
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro r _
    by_cases h : t=r*s <;> simp [v,h]
  have hv (r : ℕ) (_hr : r ∈ Icc R (2*R)) (s : ℕ) (_hs : s ∈ Icc S (2*S)) :
      ‖v r s‖ ≤ (t.divisors.card : ℝ)^B := by
    unfold v
    split_ifs with h
    · rw [h]; exact hw r s
    · simp
  rw [heq]
  exact (ETwo.norm_splitWeight_le v hS ht (by positivity) hv).trans_eq (by rw [pow_succ, mul_comm])

lemma secondaryMass_divisors {R S : ℕ} (w : ℕ → ℕ → ℂ) (B : ℕ) (hR : 0 < R)
    (hS : 0 < S) (hw : ∀ r s, ‖w r s‖ ≤ ((r*s).divisors.card : ℝ)^B) :
    secondaryMass (ETwo.splitWeight R S w) R S ≤
      2*(1+Real.log (4*((R*S : ℕ) : ℝ)))^(2^(B+1)+1) := by
  let T := R*S
  have hT1 : 1 ≤ T := Nat.mul_pos hR hS
  have h4T : 1 ≤ 4*T := by omega
  have hsub : bulkT R S ⊆ Icc 1 (4*T) := by
    intro r hr
    have hh := Finset.mem_Icc.mp (Finset.mem_filter.mp hr).1
    exact Finset.mem_Icc.mpr ⟨hT1.trans hh.1,hh.2⟩
  unfold secondaryMass
  calc _ ≤ ∑ r ∈ bulkT R S, ((r.divisors.card : ℝ)^(B+1)) / (r.totient : ℝ) := by
        apply Finset.sum_le_sum
        intro r hr
        have hr1 := (Finset.mem_Icc.mp (hsub hr)).1
        have hrpos : (0 : ℝ) < r.totient := by exact_mod_cast Nat.totient_pos.mpr hr1
        apply div_le_div₀ (by positivity) (splitWeight_norm_divisors w B hS hr1 hw) hrpos
        exact_mod_cast Nat.totient_le r
    _ ≤ ∑ r ∈ Icc 1 (4*T), ((r.divisors.card : ℝ)^(B+1)) / (r.totient : ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := by
      simpa only [T, Nat.cast_mul, Nat.cast_ofNat] using
        ExceptionalModuli.sum_divisors_pow_div_totient_le (B+1) (4*T) h4T

lemma firstWeight_divisors {Q : ℕ} (α : ℕ → ℂ) (B : ℕ) (hQ : 0 < Q)
    (hα : ∀ q, ‖α q‖ ≤ (q.divisors.card : ℝ)^B) :
    (∑ q ∈ (Icc Q (2*Q)).filter Odd, ‖α q‖^2) ≤
      4*(Q : ℝ)*(1+Real.log (2*(Q : ℝ)))^(2^(2*B)+1) := by
  have hsub : (Icc Q (2*Q)).filter Odd ⊆ Icc 1 (2*Q) := by
    intro q hq
    have hh := Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1
    exact Finset.mem_Icc.mpr ⟨hQ.trans_le hh.1,hh.2⟩
  have h2Q : 1 ≤ 2*Q := by omega
  calc
    _ ≤ ∑ q ∈ (Icc Q (2*Q)).filter Odd,
        (2*(Q : ℝ))*(((q.divisors.card : ℝ)^(2*B))/(q.totient : ℝ)) := by
      apply Finset.sum_le_sum
      intro q hq
      have hh := Finset.mem_Icc.mp (hsub hq)
      have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hh.1
      have ht : (q.totient : ℝ) ≤ 2*(Q : ℝ) := by exact_mod_cast (Nat.totient_le q).trans hh.2
      calc _ ≤ ((q.divisors.card : ℝ)^B)^2 := pow_le_pow_left₀ (norm_nonneg _) (hα q) 2
        _ = (q.divisors.card : ℝ)^(2*B) := by rw [mul_comm 2 B, pow_mul]
        _ ≤ _ := by
          rw [← mul_div_assoc, le_div_iff₀ hφ]
          simpa [mul_comm] using mul_le_mul_of_nonneg_right ht
            (show 0 ≤ (q.divisors.card : ℝ)^(2*B) by positivity)
    _ ≤ (2*(Q : ℝ)) * ∑ q ∈ Icc 1 (2*Q), ((q.divisors.card : ℝ)^(2*B))/(q.totient : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (2*(Q : ℝ)) * (2*(1+Real.log ((2*Q : ℕ) : ℝ))^(2^(2*B)+1)) :=
      mul_le_mul_of_nonneg_left (ExceptionalModuli.sum_divisors_pow_div_totient_le (2*B) (2*Q) h2Q) (by positivity)
    _ = _ := by push_cast; ring

end
end TwinSwitch.Disp

end PartDispWeightMoments

section PartDispMainPower

open Finset Filter TwinSwitch.ETwo
open scoped Classical

namespace TwinSwitch.Disp

private lemma main_absorb {l M N Q : ℝ} {A d L : ℕ}
    (hm : 0 ≤ M) (hq : 0 < Q) (hl : 1 ≤ l)
    (hc : 48384*((2:ℝ)^d)^2 ≤ l)
    (hL : A + 2*d + 8 ≤ L) :
    4*M/Q*(2*(2*l)^d)^2 * (3024*l^4*N^2/l^L) ≤ M*N^2/Q/l^A := by
  have hpoly : 48384*((2:ℝ)^d)^2 * l^(A+2*d+4) ≤ l^L := by
    calc
      _ ≤ l*l^(A+2*d+4) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = l^(A+2*d+4+1) := (pow_succ' _ _).symm
      _ ≤ _ := pow_le_pow_right₀ hl (by omega)
  have hl0 : 0 < l := zero_lt_one.trans_le hl
  rw [← mul_div_assoc]
  rw [div_le_div_iff₀ (show (0:ℝ) < l^L by positivity) (show (0:ℝ)<l^A by positivity)]
  calc
    _ = (M*N^2/Q)*(48384*(2^d:ℝ)^2*l^(A+2*d+4)) := by
      rw [mul_pow 2 l d, pow_add, pow_add, Nat.mul_comm 2 d, pow_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpoly (by positivity)

/-- Harmonic second-modulus weights and the primitive large sieve retain
arbitrary logarithmic saving in the common variance term. -/
theorem main_power (A B Lpow : ℕ) (hL : A + 2*(2^(B+1)+1) + 8 ≤ Lpow) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {margin Y q t : ℝ} {M N Q R S : ℕ} {I : Finset ℕ} {w : ℕ → ℕ → ℂ},
      ScaleBounds x margin Y M N Q R S → 1/10^8 ≤ margin → q+margin ≤ t →
      x^t/2 ≤ (N:ℝ) → (Q:ℝ) ≤ 2*x^q →
      (∀ i ∈ I, i.Prime ∧ N < i ∧ i ≤ 2*N) →
      (∀ r s, ‖w r s‖ ≤ ((r*s).divisors.card:ℝ)^B) →
      ‖commonMain (splitWeight R S w) M Q R S
          (fun b => (highVariance I ⌊(Real.log x)^Lpow⌋₊ b:ℂ))‖ ≤
        (M:ℝ)*(N:ℝ)^2/Q/(Real.log x)^A := by
  let d := 2^(B+1)+1
  filter_upwards [eventual_main_cut Lpow,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1:ℝ)),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (48384*((2:ℝ)^d)^2))]
    with x hcut hl hc
  intro margin Y q t M N Q R S I w sc hm hqt hn hq hi hw
  let l := Real.log x
  let L := ⌊l^Lpow⌋₊
  have h1 : 1 ≤ L := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ hl)
  have h2 : l^Lpow ≤ 2*L := by
    have hh : l^Lpow < (L:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [hh, (show (1:ℝ) ≤ L by exact_mod_cast h1)]
  have hvar := main_variance_le hl (by positivity : 0 < (Real.log x)^Lpow) h1 h2
    sc.q_lt sc.eTwo.hnhi (hcut hm hqt hn hq) hi
  have hβ := secondaryMass_divisors w B sc.eTwo.hr sc.eTwo.hs hw
  have hT : 0 < ((R*S:ℕ):ℝ) := by exact_mod_cast sc.eTwo.tpos
  have hT1 : (1:ℝ) ≤ 4*((R*S:ℕ):ℝ) := by
    have h := sc.eTwo.tpos
    exact_mod_cast (show 1 ≤ 4*(R*S) by omega)
  have hT2 : 4*((R*S:ℕ):ℝ) ≤ x := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using sc.eTwo.tbound
  have ht := Real.log_nonneg hT1
  have hh : 1 + Real.log (4*((R*S:ℕ):ℝ)) ≤ 2*l := by
    unfold l
    linarith only [hl, Real.log_le_log (by positivity) hT2]
  have hβ' : secondaryMass (splitWeight R S w) R S ≤ 2*(2*l)^d :=
    hβ.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh d) (by norm_num))
  have hβ₀ : 0 ≤ secondaryMass (splitWeight R S w) R S :=
    sum_nonneg fun _ _ => by positivity
  refine (norm_commonMain_harmonic _ _ sc.eTwo.hq sc.eTwo.tpos).trans ?_
  refine le_trans ?_ (main_absorb (Nat.cast_nonneg M) (by exact_mod_cast sc.eTwo.hq) hl hc hL)
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ₀ hβ' 2) (by positivity))
    hvar (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)

end TwinSwitch.Disp

end PartDispMainPower
