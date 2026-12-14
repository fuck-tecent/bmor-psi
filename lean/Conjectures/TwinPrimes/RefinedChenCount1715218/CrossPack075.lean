import Conjectures.TwinPrimes.RefinedChenCount1715218.CrossPack074
import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack057
import Conjectures.TwinPrimes.RefinedChenCount1715218.CrossPack073
import Conjectures.TwinPrimes.RefinedChenCount1715218.GeometryPack059
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartCrossHighBudget

open Finset Filter SwitchSqrt TwinSwitch.RChenDisp
open scoped Classical

namespace Chen1715.Cross

noncomputable section

private theorem mem_aux_bounds {E e : ℕ} (he : e ∈ High.aux E) :
    0 < e ∧ e ≤ 2 * E := by
  by_cases h : E = 1
  · rw [High.aux, ite_eq_left h, mem_singleton] at he
    omega
  · rw [High.aux, ite_eq_right h] at he
    obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp he).1
    omega

private theorem sum_aux_row_bound {E N : ℕ} (hE : 0 < E) (hEN : E ≤ N) :
    (∑ e ∈ High.aux E, ((N / e + 1 : ℕ) : ℝ)) ≤ 2 * N := by
  by_cases h : E = 1
  · simp only [High.aux, ite_eq_left h, sum_singleton, Nat.div_one, Nat.cast_add, Nat.cast_one]
    have : (1 : ℝ) ≤ N := by exact_mod_cast hE.trans_le hEN
    linarith
  · have hcard : (High.aux E).card ≤ E := by
      rw [High.aux, ite_eq_right h]
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Ioc]
      omega
    calc
      _ ≤ ∑ _e ∈ High.aux E, ((N / E + 1 : ℕ) : ℝ) := by
        apply sum_le_sum
        intro e he
        rw [High.aux, ite_eq_right h] at he
        have heE := (mem_Ioc.mp (mem_filter.mp he).1).1
        have hh := Nat.div_le_div_left heE.le hE (a := N)
        exact_mod_cast Nat.add_le_add_right hh 1
      _ = ((High.aux E).card : ℝ) * ((N / E + 1 : ℕ) : ℝ) := by simp; ring
      _ ≤ (E : ℝ) * ((N / E + 1 : ℕ) : ℝ) := by gcongr
      _ ≤ _ := by
        have hh : (E : ℝ) * ((N / E : ℕ) : ℝ) ≤ N := by
          exact_mod_cast (Nat.mul_comm E (N / E) ▸ Nat.div_mul_le_self N E)
        have heN : (E : ℝ) ≤ N := by exact_mod_cast hEN
        push_cast
        nlinarith

private theorem weight_bounds {δ : ℝ} (hδ : 0 < δ) (J : ℕ) :
    ∃ B W : ℝ, 0 < B ∧ 0 < W ∧ ∀ (H N R S K : ℕ) (u : ℝ) (β : ℕ → ℂ) (F : ℕ → ℝ),
      1 ≤ H → (2 * N : ℝ) ≤ H → (4 * (R * S : ℕ) : ℝ) ≤ H → 0 < R → 0 < S →
      High.ShortWeight H N K F → High.ColumnWeight H R S J u β →
      (∀ t ∈ bulkT R S, ‖β t‖ ≤ B * (H : ℝ)^δ) ∧
      (∀ i ∈ Ioc N (2 * N), |F i| ≤ W * (H : ℝ)^δ) := by
  let η := δ / ((J + 1 : ℕ) : ℝ)
  let κ := δ / 8
  have hη : 0 < η := by unfold η; positivity
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨B, hB, hBτ⟩ := tau_le_const_rpow η hη
  obtain ⟨W, hW, hWτ⟩ := tau_le_const_rpow κ hκ
  refine ⟨B^J, (W / κ)^4, by positivity, by positivity, ?_⟩
  intro H N R S K u β F hH hNx hTx hR hS hF hβ
  have hH0 : (0 : ℝ) < H := by exact_mod_cast hH
  have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHlog : 0 ≤ Real.log (H : ℝ) := Real.log_nonneg hH1
  constructor
  · intro t ht
    have htr := mem_Icc.mp (mem_filter.mp ht).1
    have ht0 : 0 < t := (Nat.mul_pos hR hS).trans_le htr.1
    have htx : (t : ℝ) ≤ H := (by exact_mod_cast htr.2 : (t : ℝ) ≤ 4 * (R * S : ℕ)).trans hTx
    have hb : (t.divisors.card : ℝ) ≤ B * (H : ℝ)^η := by
      exact (hBτ t ht0).trans (by gcongr)
    calc
      _ ≤ (t.divisors.card : ℝ)^J := hβ.size t ht
      _ ≤ (B * (H : ℝ)^η)^J := pow_le_pow_left₀ (Nat.cast_nonneg _) hb _
      _ = B^J * (H : ℝ)^(η * (J : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hH0.le, Real.rpow_natCast]
      _ ≤ _ := by
        gcongr
        unfold η
        have hden : (0 : ℝ) < ((J + 1 : ℕ) : ℝ) := by positivity
        rw [div_mul_eq_mul_div]
        apply (div_le_iff₀ hden).2
        push_cast
        linarith
  · intro i hi
    obtain ⟨hi0, hiN⟩ := mem_Ioc.mp hi
    have hix : (i : ℝ) ≤ H := (by exact_mod_cast hiN : (i : ℝ) ≤ 2 * N).trans hNx
    have hw : (i.divisors.card : ℝ) ≤ W * (H : ℝ)^κ := by
      exact (hWτ i (by omega)).trans (by gcongr)
    have hl := Real.log_le_rpow_div hH0.le hκ
    calc
      _ ≤ (Real.log (H : ℝ) * (i.divisors.card : ℝ))^4 := hF.size i hi
      _ ≤ (((H : ℝ)^κ / κ) * (W * (H : ℝ)^κ))^4 := by gcongr
      _ = _ := by
        have hprod : ((H : ℝ)^κ / κ) * (W * (H : ℝ)^κ) =
            (W / κ) * (H : ℝ)^(2 * κ) := by
          rw [two_mul, Real.rpow_add hH0]
          ring
        rw [hprod, mul_pow]
        apply congrArg (fun y : ℝ => (W / κ)^4 * y)
        rw [← Real.rpow_natCast ((H : ℝ)^(2 * κ)) 4, ← Real.rpow_mul hH0.le]
        congr 1
        norm_num [κ]
        ring

set_option maxHeartbeats 800000 in
 
theorem eventually_high_mixed_budget (A J K : ℕ) (u : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ (M N Q R S E : ℕ) (β : ℕ → ℂ) (F : ℕ → ℝ),
      0 < Q → 0 < R → 0 < S → 0 < E → N ≤ M → M * N ≤ H →
      (Q : ℝ) * (H : ℝ)^(1 / 10^7 : ℝ) ≤ N →
      (E : ℝ) ≤ (H : ℝ)^(1 / 10^9 : ℝ) →
      (4 * (R * S : ℕ) : ℝ) ≤ H →
      ((R * S : ℕ) : ℝ) * Real.sqrt N * (H : ℝ)^(1 / 1000 : ℝ) ≤ M →
      High.ShortWeight H N K F → High.ColumnWeight H R S J u β →
      (∀ i ∈ Ioc N (2 * N), F i ≠ 0 → Odd i) →
      (∑ e ∈ High.aux E,
        ‖High.smooth M Q e (High.count N (bulkT R S) β F e) (High.center N (bulkT R S) β F e) -
          High.mean M N Q (bulkT R S) β F e‖) ≤
        (M : ℝ) * (N : ℝ)^2 / ((Q : ℝ) * (Real.log (H : ℝ))^A) := by
  let δ : ℝ := 1 / 10000
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨C, hC, hmix⟩ := norm_high_mixed_eps hδ
  obtain ⟨B, W, hB, hW, hwt⟩ := weight_bounds hδ J
  let C₀ := 4 * C * B^2 * W^2
  have hC₀ : 0 < C₀ := by unfold C₀; positivity
  have hsmall := (isLittleO_log_rpow_rpow_atTop (A : ℝ)
    (by norm_num : (0 : ℝ) < 1 / 2000)).comp_tendsto
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)
  have hlog := hsmall.bound (inv_pos.mpr hC₀)
  filter_upwards [eventually_ge_atTop (4 : ℕ), hlog] with H hH hL
  intro M N Q R S E β F hQ hR hS hE hNM hMNH hQN hEx hTx hsave hF hβ hFo
  let x : ℝ := H
  let T₀ : ℕ := R * S
  let T := bulkT R S
  have hx4 : 4 ≤ x := by unfold x; exact_mod_cast hH
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hQx : 0 < (Q : ℝ) := by exact_mod_cast hQ
  have hlog0 : 0 < Real.log x := Real.log_pos (by linarith)
  have hQN' : Q ≤ N := by
    exact_mod_cast (le_mul_of_one_le_right hQx.le (Real.one_le_rpow hx1 (by positivity))).trans hQN
  have hN : 0 < N := hQ.trans_le hQN'
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (N : ℝ)^2 ≤ x := by
    have hh := (Nat.mul_le_mul_right N hNM).trans hMNH
    unfold x
    exact_mod_cast (show N^2 ≤ H by simpa only [pow_two] using hh)
  have hNx : (2 * N : ℝ) ≤ x := by
    by_cases h : N = 1
    · subst N
      norm_num
      linarith
    · have hN₂ : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      nlinarith
  have hEN : E ≤ N := by
    have hEN' : (E : ℝ) ≤ N := calc
      _ ≤ x ^ (1 / 10^9 : ℝ) := hEx
      _ ≤ x ^ (1 / 10^7 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ ≤ (Q : ℝ) * x ^ (1 / 10^7 : ℝ) := by
        apply le_mul_of_one_le_left (by positivity)
        exact_mod_cast hQ
      _ ≤ _ := hQN
    exact_mod_cast hEN'
  have hT₀ : 0 < T₀ := Nat.mul_pos hR hS
  have hT : T ⊆ Icc T₀ (4 * T₀) := filter_subset _ _
  have hTo : ∀ t ∈ T, Odd t := fun t ht => (mem_filter.mp ht).2
  obtain ⟨hβB, hFW⟩ := hwt H N R S K u β F (by omega) hNx hTx hR hS hF hβ
  have hTail : x ^ (-3 : ℝ) ≤ x^δ * Real.sqrt N / Q := by
    have hQs : (Q : ℝ) ≤ x := (by exact_mod_cast hQN' : (Q : ℝ) ≤ N).trans (by linarith)
    have hpow : x ^ (-3 : ℝ) ≤ x ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
    refine hpow.trans ?_
    rw [Real.rpow_neg_one, ← one_div]
    refine (div_le_div_of_nonneg_left (by norm_num) hQx hQs).trans ?_
    apply div_le_div_of_nonneg_right _ hQx.le
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx1 hδ.le)
      (by simpa using Real.sqrt_le_sqrt hN1)
  let U := C * (B * x^δ)^2 * (W * x^δ)^2 * T₀ * N *
    (2 * (x^δ * Real.sqrt N / Q))
  have hb (e : ℕ) (he : e ∈ High.aux E) :
      ‖High.smooth M Q e (High.count N T β F e) (High.center N T β F e) -
        High.mean M N Q T β F e‖ ≤ U * ((N / e + 1 : ℕ) : ℝ) := by
    obtain ⟨he0, heE⟩ := mem_aux_bounds he
    have heN : (e : ℝ) ≤ 2 * N := by exact_mod_cast heE.trans (Nat.mul_le_mul_left 2 hEN)
    have hNex : (2 * N : ℝ) * e ≤ x^2 := by
      calc
        _ ≤ (2 * N : ℝ) * (2 * N) := mul_le_mul_of_nonneg_left heN (by positivity)
        _ ≤ 4 * x := by nlinarith
        _ ≤ x^2 := by nlinarith
    apply (hmix x (B * x^δ) (W * x^δ) M N Q e T₀ T β F hx1 (by positivity)
      (by positivity) hQ (hQN'.trans hNM) hQN' he0 hT₀ hNx hNex hTx
      hT hTo hβB hFW hFo).trans
    calc
      _ ≤ C * (B * x^δ)^2 * (W * x^δ)^2 * T₀ * N *
          ((N / e + 1 : ℕ) : ℝ) * (2 * (x^δ * Real.sqrt N / Q)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
      _ = _ := by unfold U; ring
  have hsum :
      (∑ e ∈ High.aux E,
        ‖High.smooth M Q e (High.count N T β F e) (High.center N T β F e) -
          High.mean M N Q T β F e‖) ≤
      C₀ * (((T₀ : ℝ) * Real.sqrt N) * x^(1 / 2000 : ℝ)) * ((N : ℝ)^2 / Q) := by
    calc
      _ ≤ ∑ e ∈ High.aux E, U * ((N / e + 1 : ℕ) : ℝ) := sum_le_sum hb
      _ ≤ U * (2 * N) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_aux_row_bound hE hEN) (by unfold U; positivity)
      _ = _ := by
        unfold U C₀
        have heq : x^(1 / 2000 : ℝ) = x^δ * x^δ * x^δ * x^δ * x^δ := by
          rw [show (1 / 2000 : ℝ) = δ + δ + δ + δ + δ by norm_num [δ]]
          simp only [Real.rpow_add hx0]
        rw [heq]
        ring
  have hpow0 : 0 < x^(1 / 2000 : ℝ) := by positivity
  change ‖Real.log x ^ (A : ℝ)‖ ≤ C₀⁻¹ * ‖x^(1 / 2000 : ℝ)‖ at hL
  rw [Real.rpow_natCast, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hpow0.le] at hL
  have hLpos : 0 < Real.log x ^ A := by positivity
  have hpow : x^(1 / 1000 : ℝ) = x^(1 / 2000 : ℝ) * x^(1 / 2000 : ℝ) := by
    rw [← Real.rpow_add hx0]
    norm_num
  rw [hpow] at hsave
  have hsave' : (T₀ : ℝ) * Real.sqrt N * x^(1 / 2000 : ℝ) ≤ M / x^(1 / 2000 : ℝ) := by
    exact (le_div_iff₀ hpow0).mpr (by simpa only [mul_assoc] using hsave)
  have hratio : C₀ / x^(1 / 2000 : ℝ) ≤ 1 / Real.log x ^ A := by
    apply (div_le_div_iff₀ hpow0 hLpos).2
    have h' := mul_le_mul_of_nonneg_left hL hC₀.le
    rw [← mul_assoc, mul_inv_cancel₀ hC₀.ne', one_mul] at h'
    simpa only [one_mul] using h'
  apply hsum.trans
  calc
    _ ≤ C₀ * (M / x^(1 / 2000 : ℝ)) * ((N : ℝ)^2 / Q) := by gcongr
    _ = (C₀ / x^(1 / 2000 : ℝ)) * ((M : ℝ) * (N : ℝ)^2 / Q) := by ring
    _ ≤ (1 / Real.log x ^ A) * ((M : ℝ) * (N : ℝ)^2 / Q) :=
      mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = _ := by unfold x; simp only [div_eq_mul_inv, mul_inv_rev]; ring

end

end Chen1715.Cross

end PartCrossHighBudget

section PartCrossPhysical

open Filter Finset Real TwinSwitch.RChenDisp TwinSwitch.RChenETwo
open Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Chen1715

noncomputable section

namespace Cross

 
theorem eventually_physical_mixed_budget (P A J K : ℕ) (u : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ {M N Q R S E : ℕ} {B F : ℕ → ℝ}
      {β : ℕ → ℂ} {q r s : ℝ},
      R4Physical H P M N B F →
      Weight.Shape (Real.log (N : ℝ) / Real.log (H : ℝ)) q r s →
      1 ≤ Q → 1 ≤ R → 1 ≤ S →
      (Q : ℝ) ≤ (H : ℝ)^q → (R : ℝ) ≤ (H : ℝ)^r → (S : ℝ) ≤ (H : ℝ)^s →
      (H : ℝ)^(1/2-1/10^14 : ℝ) ≤ ((8*Q*R*S : ℕ) : ℝ) →
      0 < E → (E : ℝ) ≤ (H : ℝ)^(1/10^9 : ℝ) →
      High.ShortWeight H N K F → High.ColumnWeight H R S J u β →
      (∀ i ∈ Ioc N (2*N), F i ≠ 0 → Odd i) →
      (∑ e ∈ High.aux E,
        ‖High.smooth M Q e (High.count N (bulkT R S) β F e) (High.center N (bulkT R S) β F e) -
          High.mean M N Q (bulkT R S) β F e‖) ≤
        (M : ℝ) * (N : ℝ)^2 / ((Q : ℝ) * (Real.log (H : ℝ))^A) := by
  filter_upwards [Geometry.eventually_physical P, eventually_high_mixed_budget A J K u]
    with H hgeom hbudget
  intro M N Q R S E B F β q r s hrect hshape hQ hR hS hq hr hs hhigh hE hEH hF hβ hFo
  have h := hgeom hrect hshape hQ hR hS hq hr hs hhigh
  have hT : (4 * ((R * S : ℕ) : ℝ) : ℝ) ≤ H := by
    have hz : 4 * (R * S) ≤ H := by simpa only [Nat.mul_assoc] using h.linkedUpper
    exact_mod_cast hz
  have hsave : ((R * S : ℕ) : ℝ) * Real.sqrt N * (H : ℝ)^(1/1000 : ℝ) ≤ M := by
    push_cast
    exact h.linkedSaving
  exact hbudget M N Q R S E β F hQ hR hS hE h.shortOrder hrect.upper h.shortSlack
    hEH hT hsave hF hβ hFo

end Cross

namespace Li

 
theorem eventually_physical_rawE_budget (hspec : SpectralInput) (P A J : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∀ {M N Q R S : ℕ} {B F : ℕ → ℝ} {q r s : ℝ},
      let t := Real.log (N : ℝ) / Real.log (X : ℝ)
      R4Physical X P M N B F → Weight.Shape t q r s →
      s ≤ 1 - 2*t →
      t/2 + q/2 + 4*(r+s) - s/2 + 1/10^8 ≤ 1 →
      t + q/2 + (5/2)*(r+s) - s/4 + 1/10^8 ≤ 1 →
      1 ≤ Q → 1 ≤ R → 1 ≤ S →
      (Q : ℝ) ≤ (X : ℝ)^q → (R : ℝ) ≤ (X : ℝ)^r → (S : ℝ) ≤ (X : ℝ)^s →
      (X : ℝ)^(1/2 - 1/10^14 : ℝ) ≤ ((8 * Q * R * S : ℕ) : ℝ) →
      ∀ e ∈ High.aux (auxiliaryScale X),
      ∀ {M₀ : ℝ} {w : ℕ → ℕ → ℂ}, |M₀| ≤ 4*M →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S),
        ‖w r s‖ ≤ ((r.divisors.card : ℝ) * (s.divisors.card : ℝ))^J) →
      (∀ r ∈ Icc R (2*R), ∀ s ∈ Icc S (2*S), ¬ (r*s).Coprime e → w r s = 0) →
      ‖rawE (fun n => (F n : ℂ)) (splitWeight R S w) e M N Q R S
        (frequencyCutoff X M Q R S) M₀‖ ≤
        (N : ℝ)^2 / ((Q : ℝ) * auxiliaryScale X * (Real.log (X : ℝ))^A) := by
  filter_upwards [eventually_li_ranges P, eventually_rawE_budget hspec A J,
    eventually_auxiliaryScale_bounds] with X hrange hbudget hAux
  intro M N Q R S B F q r s t hrect hshape hLiS hLi8 hLi5 hQ hR hS hq hr hs hhigh
    e he M₀ w hM₀ hw hcop
  have m := hrange hQ hR hS hrect.short hrect.order hrect.upper hrect.lower
    hrect.exponent.1 hrect.exponent.2 hshape hLiS hLi8 hLi5 hq hr hs hhigh e he
  apply hbudget m (hAux.2.2 e he).1 hM₀ _ hw hcop
  intro n _
  rw [Complex.norm_real, Real.norm_eq_abs]
  exact hrect.shortWeight n

end Li

end

end Chen1715

end PartCrossPhysical
