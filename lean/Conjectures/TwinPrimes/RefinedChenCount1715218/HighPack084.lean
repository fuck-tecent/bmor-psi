import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack082
import Conjectures.TwinPrimes.RefinedChenCount1715218.ZeroPack057
import Conjectures.TwinPrimes.RefinedChenCount1715218.HighPack055
import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack020
import Conjectures.TwinPrimes.RefinedChenCount1715218.BdPack056
import Conjectures.TwinPrimes.RefinedChenCount1715218.CsPack083
import Conjectures.TwinPrimes.RefinedChenCount1715218.PrimePack060
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartHighScale

namespace Chen1715.High

open Finset Real TwinSwitch.RChenDisp
open scoped Classical

noncomputable section

private theorem sharp_bounds {Q q : ℕ} (hq : q ∈ sharpMods Q) : Q ≤ q ∧ q ≤ 2*Q :=
  mem_Icc.mp (mem_filter.mp hq).1

private theorem bulk_bounds {R S t : ℕ} (ht : t ∈ bulkT R S) : R*S ≤ t ∧ t ≤ 4*(R*S) :=
  mem_Icc.mp (mem_filter.mp ht).1

private theorem sharp_card {Q : ℕ} (hQ : 0 < Q) : (sharpMods Q).card ≤ 2*Q := by
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]
  omega

private theorem bulk_card {R S : ℕ} (hRS : 0 < R*S) : (bulkT R S).card ≤ 5*(R*S) := by
  refine (card_filter_le _ _).trans ?_
  rw [Nat.card_Icc]
  omega

theorem average_scaled {H M N Q R S E B K J : ℕ} {u X : ℝ}
    {α β : ℕ → ℂ} {L F : ℕ → ℝ}
    (hH : 1 ≤ H) (hM : M ≤ H) (hN : N ≤ H) (hQ : 0 < Q) (hQH : Q ≤ H)
    (hRS : 0 < R*S) (hRSH : R*S ≤ H) (hMN : M*N ≤ H)
    (hX : 1 ≤ X) (hlog : log H ≤ X)
    (hτ : ∀ n : ℕ, 0 < n → n ≤ 36*H^3 → (n.divisors.card:ℝ) ≤ X)
    (hα : ∀ q ∈ sharpMods Q, ‖α q‖ ≤ (q.divisors.card:ℝ)^J)
    (hβ : ColumnWeight H R S B u β) (hF : ShortWeight H N K F)
    (hL : ∀ m ∈ longRow M, |L m| ≤ (log H*(m.divisors.card:ℝ))^7)
    (hE : E = 1 ∨ (0 < E ∧ (E:ℝ)/4 ≤ ((aux E).card:ℝ)*log H)) :
    ‖exactColumn M N (sharpMods Q) (bulkT R S) α β L F -
       averageRow M N E (sharpMods Q) (bulkT R S) α β L F‖ ≤
      40*(H:ℝ)*X^(J+B+24)/(H:ℝ)^u +
        if E = 1 then 0 else 44*(H:ℝ)*X^(J+B+26)/E := by
  let C := X^(J+B+22)
  let V := (Q:ℝ)*(R*S:ℕ)
  let U := (H:ℝ)^u
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans hX) _
  have hV : 0 < V := mul_pos (Nat.cast_pos.mpr hQ) (Nat.cast_pos.mpr hRS)
  have hU : 0 < U := rpow_pos_of_pos (by exact_mod_cast (show 0 < H by omega)) _
  have hM' (m : ℕ) (hm : m ∈ longRow M) : 0 < m ∧ m ≤ 2*H := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp (mem_filter.mp hm).1
    exact ⟨(Nat.zero_le M).trans_lt h₁,h₂.trans (Nat.mul_le_mul_left 2 hM)⟩
  have hN' (i : ℕ) (hi : i ∈ shortRow N) : 0 < i ∧ i ≤ 2*H := by
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hi
    exact ⟨(Nat.zero_le N).trans_lt h₁,h₂.trans (Nat.mul_le_mul_left 2 hN)⟩
  have hQ' (q : ℕ) (hq : q ∈ sharpMods Q) : 0 < q ∧ q ≤ 2*H :=
    ⟨hQ.trans_le (sharp_bounds hq).1,(sharp_bounds hq).2.trans (Nat.mul_le_mul_left 2 hQH)⟩
  have hT' (t : ℕ) (ht : t ∈ bulkT R S) : 0 < t ∧ t ≤ 4*H :=
    ⟨hRS.trans_le (bulk_bounds ht).1,(bulk_bounds ht).2.trans (Nat.mul_le_mul_left 4 hRSH)⟩
  have hHpow : H ≤ H^3 := by
    simpa using Nat.pow_le_pow_right hH (show 1 ≤ 3 by omega)
  have hτ₁ (n : ℕ) (hn : 0 < n) (hn' : n ≤ 4*H) : (n.divisors.card:ℝ) ≤ X :=
    hτ n hn (by omega)
  have hCoeff (k : ℕ) {n : ℕ} (hn : 0 < n) (hn' : n ≤ 4*H) :
      (log H * (n.divisors.card:ℝ))^k ≤ X^(2*k) := by
    rw [pow_mul, pow_two]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul hlog (hτ₁ n hn hn') (Nat.cast_nonneg _) (zero_le_one.trans hX)) _
  have hW (m : ℕ) (hm : m ∈ longRow M) (i : ℕ) (hi : i ∈ shortRow N)
      (q : ℕ) (hq : q ∈ sharpMods Q) (t : ℕ) (ht : t ∈ bulkT R S) :
      ‖W q t m i α β L F‖ ≤ C := by
    obtain ⟨hm₀,hm₁⟩ := hM' m hm
    obtain ⟨hi₀,hi₁⟩ := hN' i hi
    obtain ⟨hq₀,hq₁⟩ := hQ' q hq
    obtain ⟨ht₀,ht₁⟩ := hT' t ht
    unfold W
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have hLm := (hL m hm).trans (hCoeff 7 hm₀ (by omega))
    have hFi := (hF.size i hi).trans (hCoeff 4 hi₀ (by omega))
    have hαq := (hα q hq).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ₁ q hq₀ (by omega)) J)
    have hβt := (hβ.size t ht).trans (pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ₁ t ht₀ ht₁) B)
    calc
      _ ≤ X^(2*7)*X^(2*4)*X^J*X^B := by gcongr
      _ = C := by dsimp [C]; simp only [← pow_add]; congr 1; omega
  have hP (t : ℕ) (ht : t ∈ bulkT R S) (hbt : β t ≠ 0) : primeMass t ≤ X/U := by
    refine (primeMass_le_card_divisors hU fun p hp => hβ.rough t ht hbt p
      (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)).trans ?_
    exact div_le_div_of_nonneg_right (hτ₁ t (hT' t ht).1 (hT' t ht).2) hU.le
  have hφ (q : ℕ) (hq : q ∈ sharpMods Q) (t : ℕ) (ht : t ∈ bulkT R S) :
      ‖(1:ℝ)/((q*t).totient:ℝ)‖ ≤ X/V := by
    have hqt₀ := Nat.mul_pos (hQ' q hq).1 (hT' t ht).1
    have hqt₁ := Nat.mul_le_mul (hQ' q hq).2 (hT' t ht).2
    have hqt₂ : q*t ≤ 36*H^3 := by nlinarith only [hqt₁,Nat.mul_le_mul_left (8*H^2) hH]
    have hqt₃ : V ≤ ((q*t:ℕ):ℝ) := by
      unfold V
      exact_mod_cast (Nat.mul_le_mul (sharp_bounds hq).1 (bulk_bounds ht).1)
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    calc
      _ = (((q*t:ℕ):ℝ)/((q*t).totient:ℝ))/((q*t:ℕ):ℝ) := by
        field_simp [(Nat.cast_pos.mpr hqt₀ : 0 < ((q*t:ℕ):ℝ)).ne']
      _ ≤ X/V := div_le_div₀ (by positivity)
        ((totient_ratio_le_divisors hqt₀).trans (hτ _ hqt₀ hqt₂)) hV hqt₃
  have hcards : ((sharpMods Q).card:ℝ)*(bulkT R S).card ≤ 10*V := by
    have h := Nat.mul_le_mul (sharp_card hQ) (bulk_card hRS)
    have hh : (sharpMods Q).card*(bulkT R S).card ≤ 10*(Q*(R*S)) := h.trans_eq (by ring)
    unfold V
    exact_mod_cast hh
  have hcenter₀ := center_column_norm (sharpMods Q) (bulkT R S) α β L F hC
    (div_nonneg (zero_le_one.trans hX) hU.le) (div_nonneg (zero_le_one.trans hX) hV.le)
    (fun h => (hQ' 0 h).1.false) (fun h => (hT' 0 h).1.false) hW hP hφ
  have hcenter : ‖mainColumn M N (sharpMods Q) (bulkT R S) α β L F‖ ≤
      40*(H:ℝ)*X^(J+B+24)/U := by
    refine hcenter₀.trans ?_
    have hMN' : (M:ℝ)*N ≤ H := by exact_mod_cast hMN
    calc
      _ = ((sharpMods Q).card:ℝ)*(bulkT R S).card*((M:ℝ)*N)*(4*C*(X/U)*(X/V)) := by ring
      _ ≤ 10*V*(H:ℝ)*(4*C*(X/U)*(X/V)) := by gcongr
      _ = _ := by
        have hX₂ : X^(J+B+24) = C*X^2 := by dsimp [C]; rw [← pow_add]
        rw [hX₂]
        field_simp [hV.ne',hU.ne']
        <;> ring
  rcases hE with rfl | ⟨hE,hcard⟩
  · rw [average_difference_one,ite_eq_left rfl,add_zero]
    exact hcenter
  have hcard₀ : 0 < ((aux E).card:ℝ) := by
    have hE' : (0:ℝ) < E := Nat.cast_pos.mpr hE
    by_contra! hn
    have hprod := mul_nonpos_of_nonpos_of_nonneg hn (log_natCast_nonneg H)
    linarith only [hE',hcard,hprod]
  have haux : (aux E).Nonempty := card_pos.mp (Nat.cast_pos.mp hcard₀)
  by_cases hE₁ : E = 1
  · subst E
    rw [average_difference_one,ite_eq_left rfl,add_zero]
    exact hcenter
  rw [ite_eq_right hE₁]
  have hcount := discarded_count_norm (E := E) (sharpMods Q) (bulkT R S) α β L F
    hC (zero_le_one.trans hX) hW (fun m hm i hi => by
      have hp := Nat.mul_pos (hM' m hm).1 (hN' i hi).1
      have hp' := (Nat.mul_le_mul (mem_Ioc.mp (mem_filter.mp hm).1).2 (mem_Ioc.mp hi).2).trans
        (calc
          (2*M)*(2*N) = 4*(M*N) := by ring
          _ ≤ 4*H := Nat.mul_le_mul_left _ hMN)
      have h₂ : m*i+2 ≤ 6*H := by omega
      have hprod := Nat.mul_le_mul h₂ hp'
      have hHpow' : H^2 ≤ H^3 := Nat.pow_le_pow_right hH (by omega)
      exact ⟨hτ _ (by omega) (by omega),
        hτ _ (Nat.mul_pos (by omega) hp) (by nlinarith only [hprod,hHpow'])⟩)
  have hmain := discarded_main_norm (E := E) (sharpMods Q) (bulkT R S) α β L F
    hC (zero_le_one.trans hX) (div_nonneg (zero_le_one.trans hX) hV.le)
    (fun h => (hQ' 0 h).1.false) (fun h => (hT' 0 h).1.false) hW (fun i hi q hq t ht => by
      have hprod := Nat.mul_le_mul (Nat.mul_le_mul (hQ' q hq).2 (hT' t ht).2) (hN' i hi).2
      exact hτ _ (Nat.mul_pos (Nat.mul_pos (hQ' q hq).1 (hT' t ht).1) (hN' i hi).1)
        (by nlinarith only [hprod,Nat.zero_le (H^3)])) hφ
  refine (average_difference_bound (sharpMods Q) (bulkT R S) α β L F haux hcenter hcount hmain).trans ?_
  refine add_le_add_right ?_ _
  have hMN' : (M:ℝ)*N ≤ H := by exact_mod_cast hMN
  have hcount' : (M:ℝ)*N*(C*X^3) ≤ (H:ℝ)*C*X^3 := by
    rw [mul_assoc (H:ℝ) C]
    exact mul_le_mul_of_nonneg_right hMN' (by positivity)
  have hmain' : (M:ℝ)*N*((sharpMods Q).card:ℝ)*(bulkT R S).card*(C*X*(X/V)) ≤
      10*(H:ℝ)*C*X^2 := by
    calc
      _ = ((M:ℝ)*N)*(((sharpMods Q).card:ℝ)*(bulkT R S).card)*(C*X*(X/V)) := by ring
      _ ≤ (H:ℝ)*(10*V)*(C*X*(X/V)) := by gcongr
      _ = _ := by field_simp [hV.ne'] <;> ring
  have htotal : (M:ℝ)*N*(C*X^3) +
    (M:ℝ)*N*((sharpMods Q).card:ℝ)*(bulkT R S).card*(C*X*(X/V)) ≤ 11*(H:ℝ)*C*X^3 := by
    refine (add_le_add hcount' hmain').trans ?_
    have hp : X^2 ≤ X^3 := pow_le_pow_right₀ hX (by omega)
    calc
      _ ≤ (H:ℝ)*C*X^3 + 10*(H:ℝ)*C*X^3 := by gcongr
      _ = _ := by ring
  have hrecip : 1/((aux E).card:ℝ) ≤ 4*X/E := by
    apply (div_le_div_iff₀ hcard₀ (Nat.cast_pos.mpr hE)).mpr
    have hcard' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg ((aux E).card))
    linarith only [hcard,hcard']
  calc
    _ ≤ 11*(H:ℝ)*C*X^3/((aux E).card:ℝ) := div_le_div_of_nonneg_right htotal hcard₀.le
    _ = (11*(H:ℝ)*C*X^3)*(1/((aux E).card:ℝ)) := by ring
    _ ≤ (11*(H:ℝ)*C*X^3)*(4*X/E) := mul_le_mul_of_nonneg_left hrecip (by positivity)
    _ = _ := by
      have hX₄ : X^(J+B+26) = C*X^4 := by dsimp [C]; rw [← pow_add]
      rw [hX₄]
      ring

end
end Chen1715.High

end PartHighScale

section PartHighGrowth

namespace Chen1715.High

open Finset Filter Real Asymptotics Goldbach.Dyadic2k.HighModulus
open scoped Topology

noncomputable section

theorem eventually_tau_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ n : ℕ, 0 < n → n ≤ 36*H^3 → (n.divisors.card:ℝ) ≤ (H:ℝ)^δ := by
  obtain ⟨J,hJ⟩ := exists_nat_gt (6/δ)
  have hJ' : 0 < (J:ℝ) := (div_pos (by norm_num) hδ).trans hJ
  have hJ₀ := Nat.cast_pos.mp hJ'
  have hExp : 3/(J:ℝ) ≤ δ/2 := by
    rw [div_le_iff₀ hJ']
    have hh := (div_lt_iff₀ hδ).mp hJ
    linarith only [hh]
  let C : ℝ := (J:ℝ)^(2^J:ℕ) * (36:ℝ)^(1/(J:ℝ))
  have hT := (tendsto_rpow_atTop (show 0 < δ/2 by positivity)).comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_ge_atTop (1:ℕ),hT.eventually (eventually_ge_atTop C)] with H hH hC n hn hN
  change C ≤ (H:ℝ)^(δ/2) at hC
  have hHL : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hN' : (n:ℝ) ≤ 36*(H:ℝ)^3 := by exact_mod_cast hN
  calc
    _ ≤ (J:ℝ)^(2^J:ℕ) * (n:ℝ)^(1/(J:ℝ)) := card_divisors_le_rpow J n hJ₀ hn.ne'
    _ ≤ (J:ℝ)^(2^J:ℕ) * (36*(H:ℝ)^3)^(1/(J:ℝ)) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (Nat.cast_nonneg _) hN' (by positivity)) (by positivity)
    _ = C*(H:ℝ)^(3/(J:ℝ)) := by
      have hpow : ((H:ℝ)^3)^(1/(J:ℝ)) = (H:ℝ)^(3/(J:ℝ)) := by
        rw [← Real.rpow_natCast (H:ℝ) 3, ← rpow_mul (Nat.cast_nonneg H)]
        norm_num
        ring
      rw [Real.mul_rpow (by norm_num) (by positivity),hpow]
      unfold C
      ring
    _ ≤ (H:ℝ)^(δ/2)*(H:ℝ)^(δ/2) :=
      mul_le_mul hC (rpow_le_rpow_of_exponent_le hHL hExp) (by positivity) (by positivity)
    _ = _ := by rw [← rpow_add (zero_lt_one.trans_le hHL)]; ring_nf

theorem eventually_log_pow_rpow (k : ℕ) {d c : ℝ} (hd : 0 < d) (hc : 0 < c) :
    ∀ᶠ H : ℕ in atTop, log (H:ℝ)^k ≤ c*(H:ℝ)^d := by
  have h := (isLittleO_log_rpow_rpow_atTop (k:ℝ) hd).comp_tendsto
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [h.bound hc] with H hH
  simpa only [Function.comp_apply,Real.rpow_natCast,Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (Real.log_natCast_nonneg H) _),abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] using hH

theorem error_absorb (A : ℕ) {d C ε : ℝ} (hd : 0 < d) (hC : 0 < C) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, C*(H:ℝ)^(1-d) ≤ ε*((H:ℝ)/log (H:ℝ)^A) := by
  filter_upwards [eventually_gt_atTop (1:ℕ), eventually_log_pow_rpow A hd (div_pos hε hC)]
    with H hH hL
  have hH1 : (1:ℝ) < H := by exact_mod_cast hH
  have hH₀ := zero_lt_one.trans hH1
  have hLog := Real.log_pos hH1
  have hz : (H:ℝ)^(1-d)*(H:ℝ)^d = (H:ℝ) := by
    rw [← rpow_add hH₀,sub_add_cancel,rpow_one]
  rw [← mul_div_assoc,le_div_iff₀ (pow_pos hLog A)]
  calc
    _ ≤ C*(H:ℝ)^(1-d)*(ε/C*(H:ℝ)^d) :=
      mul_le_mul_of_nonneg_left hL (by positivity)
    _ = _ := by
      rw [show C*(H:ℝ)^(1-d)*(ε/C*(H:ℝ)^d) =
          ε*((H:ℝ)^(1-d)*(H:ℝ)^d) by field_simp]
      rw [hz]

end
end Chen1715.High

end PartHighGrowth

section PartHighError

namespace Chen1715.High

open Finset Filter Real TwinSwitch.RChenDisp
open scoped Classical Topology

noncomputable section

private theorem scaled_term {H C d δ Y : ℝ} {n K : ℕ}
    (hH : 1 ≤ H) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hK : δ*(K:ℝ) = d) (hn : n ≤ K) (hY : H^(2*d) ≤ Y) :
    C*H*(H^δ)^n/Y ≤ C*H^(1-d) := by
  have hH₀ := zero_lt_one.trans_le hH
  have hX : 1 ≤ H^δ := Real.one_le_rpow hH hδ
  have hpow : (H^δ)^K = H^d := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hH₀.le,hK]
  have hz : H*H^d/H^(2*d) = H^(1-d) := by
    nth_rw 1 [← Real.rpow_one H]
    rw [← Real.rpow_add hH₀,← Real.rpow_sub hH₀]
    congr 1
    ring
  calc
    _ ≤ (C*H*(H^δ)^K)/H^(2*d) := div_le_div₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX hn) (by positivity))
      (Real.rpow_pos_of_pos hH₀ _) hY
    _ = C*H^(1-d) := by rw [hpow,← hz]; ring

 
theorem eventually_average_error (A J B K : ℕ) {u ε : ℝ} (hu : 0 < u) (hε : 0 < ε) :
    ∀ᶠ H : ℕ in atTop, ∀ M N Q R S E : ℕ,
    M ≤ H → N ≤ H → 0 < Q → Q ≤ H → 0 < R*S → R*S ≤ H → M*N ≤ H → E ≤ H →
    (E = 1 ∨ (H:ℝ)^(1/10^10:ℝ) ≤ E) →
    ∀ (α β : ℕ → ℂ) (L F : ℕ → ℝ),
    (∀ q ∈ sharpMods Q, ‖α q‖ ≤ (q.divisors.card:ℝ)^J) →
    ColumnWeight H R S B u β → ShortWeight H N K F →
    (∀ m ∈ longRow M, |L m| ≤ (log H*(m.divisors.card:ℝ))^7) →
    ‖exactColumn M N (sharpMods Q) (bulkT R S) α β L F -
      averageRow M N E (sharpMods Q) (bulkT R S) α β L F‖ ≤ ε*((H:ℝ)/log H^A) := by
  let a : ℝ := 1/10^10
  have ha : 0 < a := by norm_num [a]
  let d := min u a / 2
  have hd : 0 < d := div_pos (lt_min hu ha) (by norm_num)
  let k := J+B+26
  have hk : 0 < (k:ℝ) := by dsimp [k]; positivity
  let δ := d /(k:ℝ)
  have hδ : 0 < δ := div_pos hd hk
  have hdk : δ*(k:ℝ) = d := div_mul_cancel₀ _ hk.ne'
  have hd_eq : 2*d = min u a := by dsimp [d]; ring
  have hdu : 2*d ≤ u := hd_eq.le.trans (min_le_left u a)
  have hda : 2*d ≤ a := hd_eq.le.trans (min_le_right u a)
  filter_upwards [eventually_ge_atTop (1:ℕ), eventually_tau_rpow hδ,
    eventually_log_pow_rpow 1 hδ (by norm_num : (0:ℝ)<1), aux_card_log ha,
    error_absorb A hd (by norm_num : (0:ℝ)<84) hε] with H hH hτ hlog hcard herr
  intro M N Q R S E hM hN hQ hQH hRS hRSH hMN hEH hE α β L F hα hβ hF hL
  have hH' : (1:ℝ) ≤ H := by exact_mod_cast hH
  have hX : 1 ≤ (H:ℝ)^δ := Real.one_le_rpow hH' hδ.le
  have hlog' : log H ≤ (H:ℝ)^δ := by simpa only [pow_one,one_mul] using hlog
  have hcard' : E = 1 ∨ (0 < E ∧ (E:ℝ)/4 ≤ ((aux E).card:ℝ)*log H) := by
    rcases hE with h | h
    · exact Or.inl h
    · exact Or.inr ⟨Nat.cast_pos.mp ((zero_lt_one.trans_le (Real.one_le_rpow hH' ha.le)).trans_le h),
        hcard E (Or.inr h) hEH⟩
  have hscaled := average_scaled hH hM hN hQ hQH hRS hRSH hMN hX hlog' hτ hα hβ hF hL hcard'
  have hcenter : 40*(H:ℝ)*((H:ℝ)^δ)^(J+B+24)/(H:ℝ)^u ≤ 40*(H:ℝ)^(1-d) :=
    scaled_term hH' (by norm_num) hδ.le hdk (by dsimp [k]; omega)
      (Real.rpow_le_rpow_of_exponent_le hH' hdu)
  have hdisc : (if E = 1 then 0 else 44*(H:ℝ)*((H:ℝ)^δ)^k/E) ≤ 44*(H:ℝ)^(1-d) := by
    split_ifs with h
    · positivity
    have hE' := hE.resolve_left h
    exact scaled_term hH' (by norm_num) hδ.le hdk le_rfl
      ((Real.rpow_le_rpow_of_exponent_le hH' hda).trans hE')
  refine hscaled.trans ((add_le_add hcenter hdisc).trans ?_)
  linarith only [herr]

end
end Chen1715.High

end PartHighError

section PartSharpPhysical

noncomputable section
open Filter Finset Real TwinSwitch.RChenDisp Goldbach.Dyadic2k.HighModulus
namespace Chen1715.High

def varPower (A J : ℕ) := 2*(A+1)+16+2^(2*J)+2^14

theorem sharp_physical (P A J D K : ℕ) {u : ℝ} (hu : 0 < u) :
    ∀ᶠ H : ℕ in atTop, ∀ {M N Q R S E : ℕ} {B F : ℕ → ℝ} {α β : ℕ → ℂ},
    R4Physical H P M N B F → Geometry.Physical H M N Q R S →
    0 < E → (E:ℝ) ≤ (H:ℝ)^(1/10^9:ℝ) → (E = 1 ∨ (H:ℝ)^(1/10^10:ℝ) ≤ E) →
    (∀ n, ‖α n‖ ≤ (n.divisors.card:ℝ)^J) →
    ColumnWeight H R S D u β → ShortWeight H N K F →
    (∑ e ∈ aux E, smoothVariance M N Q (bulkT R S) β F e) ≤
      (M:ℝ)*N^2/(Q*log H^varPower A J) →
    ‖exactColumn M N (sharpMods Q) (bulkT R S) α β B F‖ ≤ (H:ℝ)/log H^A := by
  have hlog := tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  filter_upwards [eventually_average_error (A+1) J D K hu (show (0:ℝ) < 1 by norm_num),
    aux_card_log (show (0:ℝ) < 1/10^10 by norm_num),
    hlog.eventually_ge_atTop ((32:ℝ)*3^(2^(2*J)+2^14:ℕ)),
    eventually_ge_atTop (1:ℕ)] with H herr hcard hL hH
  intro M N Q R S E B F α β hrect hp he he' he'' ha hb hf hv
  have hge : 1 ≤ (H:ℝ) := by exact_mod_cast hH
  have hEH : E ≤ H := Nat.cast_le.mp (he'.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hge
      (by norm_num : (1/10^9:ℝ) ≤ 1)))
  have hT : R*S ≤ H := by
    have h := hp.linkedUpper
    rw [mul_assoc] at h
    omega
  have hB : ∀ m ∈ longRow M, |B m| ≤ (log H*(m.divisors.card:ℝ))^7 :=
    fun m _ => hrect.longWeight m
  have hc := herr M N Q R S E hp.mLe hp.nLe hp.qPos hp.qLe (Nat.mul_pos hp.rPos hp.sPos)
    hT hrect.upper hEH he'' α β B F (fun n _ => ha n) hb hf hB
  rw [one_mul] at hc
  exact exactColumn_saving hp.mPos hp.mLe he hp.qPos hp.qLe hrect.upper
    (hcard E he'' hEH) hL _ α β B F (fun n _ => ha n) hB hv hc

end Chen1715.High
end

end PartSharpPhysical
