import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack055
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedPhase
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad

open TwinSwitch.Disp

section PartCenterMean

noncomputable section
open Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace Chen1715.High

def centerGap (M q : ℕ) : ℂ :=
  (∑ m ∈ (Icc 1 (3*M)).filter (fun m => Nat.Coprime m q), bumpC ((m:ℝ)/M)) -
    ((M:ℂ)/q * bumpHat 0) * (q.totient:ℂ)

theorem centerGap_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ M q : ℕ, 0 < M → 0 < q →
      ‖centerGap M q‖ ≤ C * q.divisors.card := by
  obtain ⟨C,hC,hs⟩ := norm_bump_coprime_periodic_mean
  refine ⟨C,hC,?_⟩
  intro M q hM hq
  have h := hs q 1 (3*M) M 0 1 (fun _ => 1) hq le_rfl hM le_rfl
    (by simp) zero_le_one (by simp)
  have hφ : coprimePeriodicMean q 1 (fun _ => 1) = (q:ℂ)⁻¹*(q.totient:ℂ) := by
    rw [coprimePeriodicMean_eq_units q 1 hq zero_lt_one (one_dvd q), sum_const,
      nsmul_eq_mul, mul_one, Nat.totient_eq_card_coprime]
    simp only [show (fun a => Nat.Coprime a q) = (fun a => Nat.Coprime q a) from funext fun _ => propext Nat.coprime_comm]
  simp only [hφ, sub_zero, Nat.cast_one, mul_one] at h
  unfold centerGap
  rw [show ((M:ℂ)/q * bumpHat 0) * (q.totient:ℂ) =
      M * bumpHat 0 * ((q:ℂ)⁻¹*(q.totient:ℂ)) by rw [div_eq_mul_inv]; ring]
  exact h

theorem center_difference (M N Q : ℕ) (T : Finset ℕ) (β : ℕ → ℂ)
    (F : ℕ → ℝ) (e : ℕ) :
    smooth M Q e (center N T β F e) (center N T β F e) - mean M N Q T β F e =
      ∑ q ∈ outer Q e, bumpC ((q:ℝ)/Q) * ∑ v ∈ range e,
        centerGap M q * (expected N T β F e q v * conj (expected N T β F e q v)) := by
  rw [smooth, mean, ← sum_sub_distrib]
  apply sum_congr rfl
  intro q _
  rw [← mul_sub, ← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro v _
  rw [centerGap, sub_mul, sum_mul, sum_filter]
  congr 1
  apply sum_congr rfl
  intro m _
  unfold center
  split_ifs <;> simp_all only [map_zero, mul_zero]

private theorem center_totient (q : ℕ) (hq : 0 < q) :
    (q:ℝ) ≤ (q.divisors.card:ℝ) * q.totient := by
  have h : q ≤ q.divisors.card * q.totient := by
    calc
      q = ∑ d ∈ q.divisors, d.totient := (Nat.sum_totient q).symm
      _ ≤ ∑ _d ∈ q.divisors, q.totient := sum_le_sum fun d hd =>
        Nat.le_of_dvd (Nat.totient_pos.mpr hq)
          (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
      _ = _ := by simp
  exact_mod_cast h

 
private theorem center_row (N e v : ℕ) (heN : e ≤ 2*N) :
    ((row N e v).card:ℝ) * e ≤ 4*(N:ℝ) := by
  have hcard : (row N e v).card ≤ 2*N/e+1 := by
    rw [← card_range (2*N/e+1)]
    apply card_le_card_of_injOn (fun m => m/e)
    · intro m hm
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_Ioc.mp (mem_filter.mp hm).1).2))
    · intro m hm n hn hmn
      change m/e = n/e at hmn
      have hm' := (mem_filter.mp hm).2.2
      have hn' := (mem_filter.mp hn).2.2
      calc
        m = m % e + e*(m/e) := (Nat.mod_add_div m e).symm
        _ = n % e + e*(n/e) := by rw [hm', hn', hmn]
        _ = n := Nat.mod_add_div n e
  have h : (row N e v).card * e ≤ 4*N := by
    refine (Nat.mul_le_mul_right e hcard).trans ?_
    rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (2*N) e
    omega
  exact_mod_cast h

private theorem center_link {R S : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    {K L : ℝ} (hRS : 0 < R*S) (hT : T ⊆ bulkT R S) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ K) (e i : ℕ) (hF : |F i| ≤ L) :
    ‖link T β F e i‖ ≤ 4*K*L := by
  let D := R*S
  have hD : (0:ℝ) < D := Nat.cast_pos.mpr hRS
  have hsub : inner T e ⊆ Icc D (4*D) := fun _ ht =>
    (mem_filter.mp (hT (mem_filter.mp ht).1)).1
  have hcard : ((inner T e).card:ℝ) ≤ 4*(D:ℝ) := by
    have hh : (inner T e).card ≤ 4*D := by
      refine (card_le_card hsub).trans ?_
      rw [Nat.card_Icc]
      change 0 < D at hRS
      omega
    exact_mod_cast hh
  unfold link
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _t ∈ inner T e, K/D * L := by
      apply sum_le_sum
      intro t ht
      have htD : (D:ℝ) ≤ t := Nat.cast_le.mpr (mem_Icc.mp (hsub ht)).1
      rw [norm_mul, norm_div, Complex.norm_natCast]
      apply mul_le_mul _ _ (by positivity) (by positivity)
      · exact div_le_div₀ hK (hβ t (mem_filter.mp ht).1) hD htD
      · split <;> simp [Complex.norm_real, hF, hL]
    _ = ((inner T e).card:ℝ) * (K/D * L) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ 4*(D:ℝ) * (K/D * L) := by gcongr
    _ = _ := by field_simp

theorem center_expected {N Q R S e q : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    {K L : ℝ} (hRS : 0 < R*S) (hT : T ⊆ bulkT R S) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ K) (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ L)
    (he : 0 < e) (heN : e ≤ 2*N) (hQ : 0 < Q)
    (hq : q ∈ outer Q e) (hτ : (q.divisors.card:ℝ) ≤ K) (v : ℕ) :
    ‖expected N T β F e q v‖ ≤ 32*(N:ℝ)*K^2*L / (e*(Q:ℝ)) := by
  have hq' := mem_filter.mp (mem_filter.mp hq).1
  have hq0 : 0 < q := (mem_Icc.mp hq'.1).1
  have hφ : (0:ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq0)
  have hQφ : (Q:ℝ) ≤ 2*(K*q.totient) := by
    calc
      _ ≤ 2*(q:ℝ) := by exact_mod_cast hq'.2.1
      _ ≤ 2*((q.divisors.card:ℝ)*q.totient) := by gcongr; exact center_totient q hq0
      _ ≤ _ := by gcongr
  let I := (row N e v).filter (fun i => i.Coprime q)
  have hI : (I.card:ℝ)*e ≤ 4*(N:ℝ) := by
    apply le_trans _ (center_row N e v heN)
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity)
  have hsum : ‖∑ i ∈ I, link T β F e i‖ ≤ (I.card:ℝ)*(4*K*L) := by
    rw [← nsmul_eq_mul, ← sum_const]
    refine (norm_sum_le _ _).trans (sum_le_sum fun i hi => ?_)
    exact center_link hRS hT hK hL hβ e i (hF i (mem_filter.mp (mem_filter.mp hi).1).1)
  rw [expected, norm_div, Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right hsum hφ.le).trans
  rw [div_le_div_iff₀ hφ (by positivity)]
  calc
    _ = ((I.card:ℝ)*e)*(4*K*L)*Q := by ring
    _ ≤ (4*(N:ℝ))*(4*K*L)*(2*(K*q.totient)) := by gcongr
    _ = _ := by ring

end Chen1715.High
end

end PartCenterMean

section PartCenterSum

noncomputable section
open Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace Chen1715.High

private theorem center_outer_card (Q e : ℕ) :
    ((outer Q e).card:ℝ) ≤ 3*(Q:ℝ) := by
  have hc : (outer Q e).card ≤ 3*Q := by
    unfold outer qWindow
    refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
    rw [Nat.card_Icc]
    omega
  exact_mod_cast hc

private theorem center_single {M N Q R S e : ℕ} {T : Finset ℕ} {β : ℕ → ℂ}
    {F : ℕ → ℝ} {C K L : ℝ} (hC : 0 ≤ C)
    (hgap : ∀ q : ℕ, 0 < q → ‖centerGap M q‖ ≤ C * q.divisors.card)
    (hRS : 0 < R*S) (hT : T ⊆ bulkT R S) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ K) (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ L)
    (he : 0 < e) (heN : e ≤ 2*N) (hQ : 0 < Q)
    (hτ : ∀ q ∈ qWindow Q, (q.divisors.card:ℝ) ≤ K) :
    ‖smooth M Q e (center N T β F e) (center N T β F e) - mean M N Q T β F e‖ ≤
      (3072*C*K^5*L^2*(N:ℝ)^2) / (e*(Q:ℝ)) := by
  let Y := 32*(N:ℝ)*K^2*L / (e*(Q:ℝ))
  have hY : 0 ≤ Y := by unfold Y; positivity
  have hv (q : ℕ) (hq : q ∈ outer Q e) (v : ℕ) :
      ‖centerGap M q * (expected N T β F e q v * conj (expected N T β F e q v))‖ ≤
        C*K*Y^2 := by
    have hq' := (mem_filter.mp hq).1
    have hq0 : 0 < q := (mem_Icc.mp (mem_filter.mp hq').1).1
    have hτq := hτ q hq'
    have hg := (hgap q hq0).trans (mul_le_mul_of_nonneg_left hτq hC)
    have hy : ‖expected N T β F e q v‖ ≤ Y :=
      center_expected hRS hT hK hL hβ hF he heN hQ hq hτq v
    rw [norm_mul, norm_mul, Complex.norm_conj, pow_two]
    gcongr
  rw [center_difference]
  calc
    _ ≤ ((outer Q e).card:ℝ) * ((e:ℝ)*(C*K*Y^2)) := by
      rw [← nsmul_eq_mul, ← sum_const]
      apply norm_sum_le_of_le
      intro q hq
      have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
        rw [bumpC, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (bumpFun_nonneg _)]
        exact bumpFun_le_one _
      rw [norm_mul]
      apply (mul_le_of_le_one_left (norm_nonneg _) hb).trans
      rw [show (e:ℝ)*(C*K*Y^2) = ∑ _v ∈ range e, C*K*Y^2 by
        rw [sum_const, card_range, nsmul_eq_mul]]
      exact norm_sum_le_of_le _ fun v _ => hv q hq v
    _ ≤ 3*(Q:ℝ) * ((e:ℝ)*(C*K*Y^2)) := by gcongr; exact center_outer_card Q e
    _ = _ := by unfold Y; field_simp; ring

theorem center_sum {M N Q R S E : ℕ} {T : Finset ℕ} {β : ℕ → ℂ} {F : ℕ → ℝ}
    {C K L : ℝ} (hC : 0 ≤ C)
    (hgap : ∀ q : ℕ, 0 < q → ‖centerGap M q‖ ≤ C * q.divisors.card)
    (hRS : 0 < R*S) (hT : T ⊆ bulkT R S) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hβ : ∀ t ∈ T, ‖β t‖ ≤ K) (hF : ∀ i ∈ Ioc N (2*N), |F i| ≤ L)
    (hE : 0 < E) (hEN : E ≤ N) (hQ : 0 < Q)
    (hτ : ∀ q ∈ qWindow Q, (q.divisors.card:ℝ) ≤ K) :
    (∑ e ∈ aux E, ‖smooth M Q e (center N T β F e) (center N T β F e) -
      mean M N Q T β F e‖) ≤ (3072*C*K^5*L^2*(N:ℝ)^2)/Q := by
  have hcard : (aux E).card ≤ E := by
    unfold aux
    split
    · simp; omega
    · refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Ioc]
      omega
  let D := 3072*C*K^5*L^2*(N:ℝ)^2
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ ∑ _e ∈ aux E, D / (E*(Q:ℝ)) := by
      apply sum_le_sum
      intro e he
      have hr : E ≤ e ∧ e ≤ 2*E := by
        unfold aux at he
        split at he
        · simp only [mem_singleton] at he; omega
        · have := mem_Ioc.mp (mem_filter.mp he).1
          omega
      have he0 : 0 < e := hE.trans_le hr.1
      refine (center_single hC hgap hRS hT hK hL hβ hF he0 (by omega) hQ hτ).trans ?_
      exact div_le_div_of_nonneg_left hD (by positivity) (by gcongr; exact hr.1)
    _ = ((aux E).card:ℝ) * (D / (E*(Q:ℝ))) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (E:ℝ) * (D / (E*(Q:ℝ))) := by gcongr
    _ = D/Q := by field_simp

end Chen1715.High
end

end PartCenterSum

section PartCenterBound

noncomputable section
open Finset Filter Real TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace Chen1715.High

private theorem center_divisor_cap (j : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ n : ℕ, n ≤ 4*(H*H) →
      (n.divisors.card:ℝ)^j ≤ 2*(H:ℝ)^(1/10^8:ℝ) := by
  have hm : (0:ℝ) < 1/10000 := by norm_num
  filter_upwards [eventually_ge_atTop (4:ℕ),
    tendsto_natCast_atTop_atTop.eventually
      (eventually_divisor_power_divK (j := j) hm hm)] with H hH hcap
  intro n hn
  have hH1 : 1 ≤ H := by omega
  have h10 : n ≤ H^10 := by
    calc
      _ ≤ 4*(H*H) := hn
      _ ≤ H*(H*H) := by gcongr
      _ = H^3 := by ring
      _ ≤ H^10 := Nat.pow_le_pow_right hH1 (by decide)
  have hc := hcap n (by exact_mod_cast h10)
  have hx : (1:ℝ) ≤ H := by exact_mod_cast hH1
  have hX := Real.one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/10^8)
  have hδ : dispDelta (1/10000) (1/10000) = (1/10^8:ℝ) := by
    norm_num [dispDelta]
  unfold dispK at hc
  rw [hδ] at hc
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ (H:ℝ)^(1/10^8:ℝ) by positivity)
  exact (by exact_mod_cast hc :
    (n.divisors.card:ℝ)^j ≤ (⌈(H:ℝ)^(1/10^8:ℝ)⌉₊:ℝ)).trans (by linarith)

private theorem center_saving (C : ℝ) (hC : 0 ≤ C) (A : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, 1 ≤ (M:ℝ)*(H:ℝ)^(-(1/10^7:ℝ)) →
      3072*C*(2*(H:ℝ)^(1/10^8:ℝ))^5*
        ((log H)^4*(2*(H:ℝ)^(1/10^8:ℝ)))^2 ≤ (M:ℝ)/(log H)^A := by
  have hs := eventually_power_log_le (393216*C) ((8:ℕ):ℝ) (A:ℝ)
    (by norm_num : (0:ℝ) < 3/10^8)
  filter_upwards [eventually_gt_atTop (1:ℕ),
    tendsto_natCast_atTop_atTop.eventually hs] with H hH hpow
  intro M hM
  have hx : (1:ℝ) < H := by exact_mod_cast hH
  have hx0 : (0:ℝ) < H := zero_lt_one.trans hx
  have hl := Real.log_pos hx
  let K := 2*(H:ℝ)^(1/10^8:ℝ)
  let D := 3072*C*K^5*((log H)^4*K)^2
  have hD : 0 ≤ D := by unfold D K; positivity
  have hid : D*(H:ℝ)^(-(1/10^7:ℝ)) =
      393216*C*(log H)^8*(H:ℝ)^(-(3/10^8:ℝ)) := by
    calc
      _ = 393216*C*(log H)^8 *
          (((H:ℝ)^(1/10^8:ℝ))^7*(H:ℝ)^(-(1/10^7:ℝ))) := by unfold D K; ring
      _ = _ := by
        rw [← Real.rpow_mul_natCast hx0.le, ← Real.rpow_add hx0]
        norm_num
  rw [Real.rpow_natCast, Real.rpow_neg hl.le, Real.rpow_natCast] at hpow
  calc
    D ≤ D*((M:ℝ)*(H:ℝ)^(-(1/10^7:ℝ))) := le_mul_of_one_le_right hD hM
    _ = (M:ℝ)*(D*(H:ℝ)^(-(1/10^7:ℝ))) := by ring
    _ ≤ (M:ℝ)*((log H)^A)⁻¹ := by rw [hid]; gcongr
    _ = _ := (div_eq_mul_inv _ _).symm

 
theorem center_bound (A B : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N Q R S E : ℕ) (T : Finset ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ),
      0 < M → 0 < Q → 0 < R*S → 0 < E → E ≤ N → N ≤ H → Q ≤ H → R ≤ H → S ≤ H →
      (Q:ℝ) ≤ M*(H:ℝ)^(-(1/10^7:ℝ)) → T ⊆ bulkT R S →
      (∀ i ∈ Ioc N (2*N), |F i| ≤ (log H * (i.divisors.card:ℝ))^4) →
      (∀ t ∈ T, ‖β t‖ ≤ (t.divisors.card:ℝ)^B) →
      (∑ e ∈ aux E, ‖smooth M Q e (center N T β F e) (center N T β F e) -
          mean M N Q T β F e‖) ≤ (M:ℝ)*N^2/(Q*(log H)^A) := by
  obtain ⟨C,hC,hgap⟩ := centerGap_bound
  filter_upwards [center_divisor_cap 1, center_divisor_cap 4, center_divisor_cap B,
    center_saving C hC.le A, eventually_gt_atTop (1:ℕ)] with H hτ hτ4 hτB hs hH
  intro M N Q R S E T β F hM hQ hRS hE hEN hNH hQH hRH hSH hQM hT hF hβ
  let K := 2*(H:ℝ)^(1/10^8:ℝ)
  have hK : 0 ≤ K := by unfold K; positivity
  have hx : (1:ℝ) < H := by exact_mod_cast hH
  have hl := Real.log_pos hx
  have hHH : H ≤ H*H := Nat.le_mul_of_pos_right _ (by omega)
  have hsave : 3072*C*K^5*((log H)^4*K)^2 ≤ (M:ℝ)/(log H)^A :=
    hs M ((show (1:ℝ) ≤ Q by exact_mod_cast hQ).trans hQM)
  have hq (q : ℕ) (hq : q ∈ qWindow Q) : (q.divisors.card:ℝ) ≤ K := by
    have := (mem_Icc.mp (mem_filter.mp hq).1).2
    simpa only [pow_one] using hτ q (by omega)
  have hf (i : ℕ) (hi : i ∈ Ioc N (2*N)) : |F i| ≤ (log H)^4*K := by
    have := (mem_Ioc.mp hi).2
    refine (hF i hi).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (hτ4 i (by omega)) (by positivity)
  have hb (t : ℕ) (ht : t ∈ T) : ‖β t‖ ≤ K := by
    have h := (mem_Icc.mp (mem_filter.mp (hT ht)).1).2
    exact (hβ t ht).trans (hτB t (h.trans (by gcongr)))
  apply (center_sum hC.le (hgap M · hM) hRS hT hK (by positivity) hb hf hE hEN hQ hq).trans
  calc
    _ ≤ ((M:ℝ)/(log H)^A)*N^2/Q := by gcongr
    _ = _ := by ring

end Chen1715.High
end

end PartCenterBound
