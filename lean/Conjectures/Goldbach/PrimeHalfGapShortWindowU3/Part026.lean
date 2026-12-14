import Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares.MinorArcs
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part009
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part013
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part015
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part016
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part019
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part020
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part021
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part024
import Conjectures.Goldbach.PrimeHalfGapShortWindowU3.Part025

/- HuaSmallWindow.  -/
section
open Finset Filter
open scoped Topology
open Conjectures.Goldbach.Hua1938WaringGoldbachFivePrimeSquares
namespace PrimeHalfGap.SmallInput

def dyadicHuaMinor (H : ℕ) (α : ℝ) : Prop :=
  ∀ P : ℕ, H ≤ P → P ≤ 2*H → α ∈ minorSet ⌊(P:ℝ)^(1/32:ℝ)⌋₊ (P^2)

theorem hua_log_width_bound : ∀ᶠ X : ℕ in atTop, Real.log (X:ℝ) ≤ 4*Real.log (width X:ℝ) := by
  have ht : Tendsto (fun X : ℕ => Real.log (X:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (4*Real.log 2),Wheel.width_tendsto_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (2:ℕ)] with X hL hH hX
  have hx : 0 < (X:ℝ) := by exact_mod_cast (show 0<X by omega)
  have hH' : 1 ≤ (width X:ℝ) := by exact_mod_cast hH
  have hf := Nat.lt_floor_add_one ((X:ℝ)^(11/20:ℝ))
  change (X:ℝ)^(11/20:ℝ)<(width X:ℝ)+1 at hf
  have he := Real.log_le_log (Real.rpow_pos_of_pos hx _) (show (X:ℝ)^(11/20:ℝ) ≤ 2*(width X:ℝ) by linarith)
  rw [Real.log_mul (by norm_num) (by linarith), Real.log_rpow hx] at he
  linarith [Real.log_natCast_nonneg X]

theorem hua_log_over_width (A : ℕ) {d : ℝ} (hd : 0 < d) :
    Tendsto (fun X : ℕ => Real.log (X:ℝ)^A / (width X:ℝ)^d) atTop (𝓝 0) := by
  have ht := ((isLittleO_log_rpow_rpow_atTop (A:ℝ) hd).tendsto_div_nhds_zero.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp Wheel.width_tendsto_atTop)).const_mul ((4:ℝ)^A)
  simp only [Function.comp_apply,Real.rpow_natCast,mul_zero] at ht
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ ht
  filter_upwards [hua_log_width_bound] with X h
  calc
    _ ≤ (4*Real.log (width X:ℝ))^A/(width X:ℝ)^d := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (Real.log_natCast_nonneg _) h _) (by positivity)
    _ = _ := by rw [mul_pow]; ring

private theorem prefix_difference (f : ℕ → ℂ) (l k : ℕ) :
    (∑ n ∈ Ioc l (l+k), f n) = (∑ n ∈ Icc 1 (l+k), f n) - ∑ n ∈ Icc 1 l, f n := by
  have hs : Icc 1 l ∪ Ioc l (l+k) = Icc 1 (l+k) := by ext n; simp; omega
  have hd : Disjoint (Icc 1 l) (Ioc l (l+k)) := disjoint_left.mpr (fun _ h h' => by
    have := mem_Icc.mp h; have := mem_Ioc.mp h'; omega)
  rw [←hs,sum_union hd]
  abel

theorem hua_minor_window_bound {P₀ H l h : ℕ} {C α γ : ℝ} (hC : 0 ≤ C) (hP : P₀≤H)
    (hl : H≤l) (hh : l+h≤2*H) (ha : dyadicHuaMinor H α)
    (hprefix : ∀ P : ℕ, P₀≤P → α ∈ minorSet ⌊(P:ℝ)^(1/32:ℝ)⌋₊ (P^2) →
      ‖T_sum_linear P α γ‖ ≤ C*(P:ℝ)^(1999/2000:ℝ))
    (v : ℕ → ℂ) (hv : ∀ n, ‖v n‖ ≤ 1) :
    ‖∑ n ∈ Ioc l (l+h), v n * ((lambdaWeight n:ℂ)*ePhase (α*(n:ℝ)^2 + γ*(n:ℝ)))‖ ≤
      4*C*(H:ℝ)^(1999/2000:ℝ)*(1+windowVariation v l h) := by
  let f (n : ℕ) := (lambdaWeight n:ℂ)*ePhase (α*(n:ℝ)^2+γ*(n:ℝ))
  let e := (1999/2000:ℝ)
  have h2 : (2:ℝ)^e ≤ 2 := (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [e]; norm_num : e ≤ 1)).trans_eq (Real.rpow_one _)
  have hsmall (P : ℕ) (hHP : H≤P) (hPH : P≤2*H) : ‖T_sum_linear P α γ‖ ≤ 2*C*(H:ℝ)^e := by
    refine (hprefix P (hP.trans hHP) (ha P hHP hPH)).trans ?_
    have hPr : (P:ℝ)≤2*(H:ℝ) := by exact_mod_cast hPH
    calc
      _ ≤ C*(2*(H:ℝ))^e := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hPr (by dsimp [e]; norm_num)) hC
      _ ≤ C*(2*(H:ℝ)^e) := by rw [Real.mul_rpow (by norm_num) (Nat.cast_nonneg _)]; gcongr
      _ = _ := by ring
  apply abel_modulation v f l h hv
  intro k hk
  rw [prefix_difference]
  apply (norm_sub_le ..).trans
  change ‖T_sum_linear (l+k) α γ‖ + ‖T_sum_linear l α γ‖ ≤ _
  linarith only [hsmall (l+k) (by omega) (by omega), hsmall l hl (by omega)]

theorem hua_minor_lambda_saving (A : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, let H := width X
    ∀ α γ : ℝ, dyadicHuaMinor H α → ∀ l h : ℕ, H≤l → l+h≤2*H →
    ∀ v : ℕ → ℂ, (∀ n, ‖v n‖ ≤ 1) → 1+windowVariation v l h ≤ (H:ℝ)^(1/4000:ℝ) →
    Real.log (X:ℝ)^A *
      ‖∑ n ∈ Ioc l (l+h), v n*((lambdaWeight n:ℂ)*ePhase (α*(n:ℝ)^2+γ*(n:ℝ)))‖/(H:ℝ) ≤ ε := by
  obtain ⟨C,P₀,hC,_,h⟩ := minorArc_T_sum_bound_linear
  have ht := (hua_log_over_width A (by norm_num : (0:ℝ)<1/4000)).const_mul (4*C)
  simp only [mul_zero] at ht
  filter_upwards [Wheel.width_tendsto_atTop.eventually_ge_atTop (max P₀ 2),ht.eventually_le_const hε]
    with X hH hs
  intro H α γ ha l n hl hn v hv hvb
  have hf (P : ℕ) (hp : P₀≤P) (ham : α ∈ minorSet ⌊(P:ℝ)^(1/32:ℝ)⌋₊ (P^2)) :
      ‖T_sum_linear P α γ‖ ≤ C*(P:ℝ)^(1999/2000:ℝ) := by
    have hP := h (P^2) (Nat.pow_le_pow_left hp 2)
    simp only [Nat.sqrt_eq'] at hP
    exact hP α ham γ
  have hb := hua_minor_window_bound hC.le (show P₀≤H by change P₀≤width X; omega) hl hn ha hf v hv
  have Hpos : 0 < (H:ℝ) := by exact_mod_cast (show 0<H by change 0<width X; omega)
  calc
    _ ≤ Real.log (X:ℝ)^A * (4*C*(H:ℝ)^(1999/2000:ℝ)*(H:ℝ)^(1/4000:ℝ))/(H:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hb.trans
        (mul_le_mul_of_nonneg_left hvb (by positivity))) (by positivity)) Hpos.le
    _ = 4*C*(Real.log (X:ℝ)^A / (H:ℝ)^(1/4000:ℝ)) := by
      field_simp
      rw [sq, mul_assoc, ←Real.rpow_add Hpos, ←Real.rpow_add Hpos]
      norm_num
    _ ≤ ε := hs

end PrimeHalfGap.SmallInput
end

/- QuadraticWheelAssembly.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap

theorem wheel_sum_bound_of_multiples {z : ℕ} (hz : 1 ≤ z) (H k : ℕ) (f : ℕ → ℂ)
    (B : ℝ) (hf : ∀ n ∈ Ioc H (2*H), ‖f n‖ ≤ 1)
    (hB : ∀ j ∈ range k, ∀ T ∈ (Wheel.primes z).powersetCard j,
      ‖∑ n ∈ (Ioc H (2*H)).filter (fun n => (∏ p ∈ T,p) ∣ n), f n‖ ≤ B) :
    ‖∑ n ∈ Ioc H (2*H), (Wheel.weight z n : ℂ)*f n‖ ≤
      (z:ℝ)*((H:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k)+(z:ℝ)^k*Real.exp 3) +
      Wheel.normalizer z * (∑ j ∈ range k, (((Wheel.primes z).card.choose j : ℕ):ℝ)) * B := by
  classical
  let D := Ioc H (2*H)
  let P := Wheel.primes z
  let F (T : Finset ℕ) := ∑ n ∈ D.filter (fun n => (∏ p ∈ T,p) ∣ n), f n
  have expansion : (∑ n ∈ D, (truncatedWeight z k n:ℂ)*f n) =
      (Wheel.normalizer z:ℂ)*∑ j ∈ range k, (-1:ℂ)^j*(∑ T ∈ P.powersetCard j,F T) := by
    calc
      _ = (Wheel.normalizer z:ℂ)* ∑ n ∈ D, ∑ j ∈ range k, (-1:ℂ)^j *
        ∑ T ∈ P.powersetCard j, if (∏ p ∈ T,p)∣n then f n else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        rw [truncatedWeight_expansion]
        push_cast
        rw [mul_assoc,sum_mul]
        congr 1
        apply sum_congr rfl
        intro j _
        rw [mul_assoc,sum_mul]
        congr 1
        apply sum_congr rfl
        intro T _
        split_ifs <;> simp
      _ = _ := by
        congr 1
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [←mul_sum,sum_comm]
        congr 1
        apply sum_congr rfl
        intro T _
        simp only [F,sum_filter]
  have hN := (Wheel.normalizer_bounds hz).1
  have hj (j : ℕ) (hj : j ∈ range k) : ‖(-1:ℂ)^j * ∑ T ∈ P.powersetCard j, F T‖ ≤
      ((P.card.choose j:ℕ):ℝ)*B := calc
    _ = ‖∑ T ∈ P.powersetCard j, F T‖ := by simp
    _ ≤ ∑ T ∈ P.powersetCard j, ‖F T‖ := norm_sum_le _ _
    _ ≤ ∑ _T ∈ P.powersetCard j, B := sum_le_sum fun T h => hB j hj T h
    _ = _ := by simp [card_powersetCard,nsmul_eq_mul]
  have htr : ‖∑ n ∈ D, (truncatedWeight z k n:ℂ)*f n‖ ≤
      Wheel.normalizer z * (∑ j ∈ range k, ((P.card.choose j:ℕ):ℝ)) * B := by
    rw [expansion,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hN,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hN
    rw [sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum hj)
  have hrem : ‖∑ n ∈ D, ((Wheel.weight z n-truncatedWeight z k n:ℝ):ℂ)*f n‖ ≤
      (z:ℝ)*((H:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k)+(z:ℝ)^k*Real.exp 3) := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (trunc_weight_l1 hz H k)
    apply sum_le_sum
    intro n hn
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf n hn)
  have hw : (∑ n ∈ D, (Wheel.weight z n:ℂ)*f n) =
      (∑ n ∈ D, ((Wheel.weight z n-truncatedWeight z k n:ℝ):ℂ)*f n) +
      ∑ n ∈ D, (truncatedWeight z k n:ℂ)*f n := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  change ‖∑ n ∈ D,(Wheel.weight z n:ℂ)*f n‖ ≤ _
  rw [hw]
  exact (norm_add_le ..).trans (add_le_add hrem htr)

end PrimeHalfGap
end

/- QuadraticWheelInterval.  -/
section
open Finset
open scoped Classical
namespace PrimeHalfGap

private theorem interval_weight_eq_indicator (z n : ℕ) :
    Wheel.weight z n = Wheel.normalizer z * (if (Wheel.Rough.primesDividing (Wheel.primes z) n).card = 0 then 1 else 0) := by
  have he : (Wheel.Rough.primesDividing (Wheel.primes z) n).card = 0 ↔ ∀ p ∈ Wheel.primes z, ¬p∣n := by
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    simp [Wheel.Rough.primesDividing]
  by_cases h : ∀ p ∈ Wheel.primes z, ¬p∣n
  · simp [Wheel.weight, he]
  · simp [Wheel.weight, he, h]

theorem trunc_weight_l1_interval {z : ℕ} (hz : 1 ≤ z) (l H k : ℕ) :
    ∑ d ∈ Ioc l (l+H), |Wheel.weight z d - truncatedWeight z k d| ≤
      (z:ℝ) * ((H:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k) + (z:ℝ)^k*Real.exp 3) := by
  have hn := Wheel.normalizer_bounds hz
  have hp : Wheel.Rough.activePrimes z 1 = Wheel.primes z := by
    apply filter_true_of_mem
    intro p h
    exact fun hd => (mem_filter.mp h).2.ne_one (Nat.dvd_one.mp hd)
  have h := Wheel.Rough.truncation_l1 (z := z) (q := 1) (r := 0) hz (by decide) (by decide) l H k
  simp only [hp, Nat.modEq_one, Finset.filter_true, Nat.cast_one, div_one] at h
  simp only [interval_weight_eq_indicator, truncatedWeight, ← mul_sub, abs_mul, abs_of_nonneg hn.1, ← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left h hn.1).trans
  exact mul_le_mul_of_nonneg_right hn.2 (by positivity)

theorem wheel_Ioc_bound_of_multiples {z : ℕ} (hz : 1 ≤ z) (l H k : ℕ) (f : ℕ → ℂ)
    (B : ℝ) (hf : ∀ n ∈ Ioc l (l+H), ‖f n‖ ≤ 1)
    (hB : ∀ j ∈ range k, ∀ T ∈ (Wheel.primes z).powersetCard j,
      ‖∑ n ∈ (Ioc l (l+H)).filter (fun n => (∏ p ∈ T,p) ∣ n), f n‖ ≤ B) :
    ‖∑ n ∈ Ioc l (l+H), (Wheel.weight z n : ℂ)*f n‖ ≤
      (z:ℝ)*((H:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k)+(z:ℝ)^k*Real.exp 3) +
      Wheel.normalizer z * (∑ j ∈ range k, (((Wheel.primes z).card.choose j : ℕ):ℝ)) * B := by
  classical
  let D := Ioc l (l+H)
  let P := Wheel.primes z
  let F (T : Finset ℕ) := ∑ n ∈ D.filter (fun n => (∏ p ∈ T,p) ∣ n), f n
  have expansion : (∑ n ∈ D, (truncatedWeight z k n:ℂ)*f n) =
      (Wheel.normalizer z:ℂ)*∑ j ∈ range k, (-1:ℂ)^j*(∑ T ∈ P.powersetCard j,F T) := by
    calc
      _ = (Wheel.normalizer z:ℂ)* ∑ n ∈ D, ∑ j ∈ range k, (-1:ℂ)^j *
        ∑ T ∈ P.powersetCard j, if (∏ p ∈ T,p)∣n then f n else 0 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro n _
        rw [truncatedWeight_expansion]
        push_cast
        rw [mul_assoc,sum_mul]
        congr 1
        apply sum_congr rfl
        intro j _
        rw [mul_assoc,sum_mul]
        congr 1
        apply sum_congr rfl
        intro T _
        split_ifs <;> simp
      _ = _ := by
        congr 1
        rw [sum_comm]
        apply sum_congr rfl
        intro j _
        rw [←mul_sum,sum_comm]
        congr 1
        apply sum_congr rfl
        intro T _
        simp only [F,sum_filter]
  have hN := (Wheel.normalizer_bounds hz).1
  have hj (j : ℕ) (hj : j ∈ range k) : ‖(-1:ℂ)^j * ∑ T ∈ P.powersetCard j, F T‖ ≤
      ((P.card.choose j:ℕ):ℝ)*B := calc
    _ = ‖∑ T ∈ P.powersetCard j, F T‖ := by simp
    _ ≤ ∑ T ∈ P.powersetCard j, ‖F T‖ := norm_sum_le _ _
    _ ≤ ∑ _T ∈ P.powersetCard j, B := sum_le_sum fun T h => hB j hj T h
    _ = _ := by simp [card_powersetCard,nsmul_eq_mul]
  have htr : ‖∑ n ∈ D, (truncatedWeight z k n:ℂ)*f n‖ ≤
      Wheel.normalizer z * (∑ j ∈ range k, ((P.card.choose j:ℕ):ℝ)) * B := by
    rw [expansion,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hN,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hN
    rw [sum_mul]
    exact (norm_sum_le _ _).trans (sum_le_sum hj)
  have hrem : ‖∑ n ∈ D, ((Wheel.weight z n-truncatedWeight z k n:ℝ):ℂ)*f n‖ ≤
      (z:ℝ)*((H:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k)+(z:ℝ)^k*Real.exp 3) := by
    apply (norm_sum_le _ _).trans
    apply le_trans _ (trunc_weight_l1_interval hz l H k)
    apply sum_le_sum
    intro n hn
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hf n hn)
  have hw : (∑ n ∈ D, (Wheel.weight z n:ℂ)*f n) =
      (∑ n ∈ D, ((Wheel.weight z n-truncatedWeight z k n:ℝ):ℂ)*f n) +
      ∑ n ∈ D, (truncatedWeight z k n:ℂ)*f n := by
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro n _
    push_cast
    ring
  change ‖∑ n ∈ D,(Wheel.weight z n:ℂ)*f n‖ ≤ _
  rw [hw]
  exact (norm_add_le ..).trans (add_le_add hrem htr)

end PrimeHalfGap
end

/- QuadraticShortEnergy.  -/
section
open Finset
namespace PrimeHalfGap.PhaseTransfer

noncomputable def quadraticShort {p : ℕ} [NeZero p] (b : ZMod p) (u : ℝ) (l h : ℕ) : ℂ :=
  ∑ i ∈ range h, ZMod.stdAddChar (b*((l+i:ℕ):ZMod p)^2)*cis (u*((l+i:ℕ):ℝ))

theorem sum_val_truncated {p h : ℕ} [NeZero p] (hh : h≤p) {A : Type*} [AddCommMonoid A]
    (g : ZMod p → A) :
    (∑ x : ZMod p, if x.val < h then g x else 0) = ∑ n ∈ range h, g (n:ZMod p) := by
  rw [← sum_filter]
  apply sum_nbij' ZMod.val (fun n : ℕ => (n : ZMod p))
  · intro x hx
    exact mem_range.mpr (mem_filter.mp hx).2
  · intro n hn
    have ht := mem_range.mp hn
    simp [ZMod.val_natCast_of_lt (ht.trans_le hh),ht]
  · exact fun x _ => ZMod.natCast_zmod_val x
  · exact fun n hn => ZMod.val_natCast_of_lt ((mem_range.mp hn).trans_le hh)
  · simp

theorem quadraticShort_energy {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (b : ZMod p) (hb : b ≠ 0)
    (u : ℝ) (l h : ℕ) (hh : h≤p) :
    (∑ v ∈ range p, ‖quadraticShort b u (l+v) h‖^2) = (p:ℝ)*h := by
  classical
  let F (x : ZMod p) : ℂ := if x.val<h then ZMod.stdAddChar (b*x^2)*cis (u*x.val) else 0
  have htwo : (2:ZMod p) ≠ 0 := by
    change ((2:ℕ):ZMod p) ≠ 0
    rw [ne_eq,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by have := (Fact.out (p:=p.Prime)).two_le; omega)
  have hfreq : (-2*b:ZMod p) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr htwo) hb
  have hF : (∑ x : ZMod p, ‖F x‖^2) = (h:ℝ) := by
    have term (x : ZMod p) : ‖F x‖^2 = if x.val<h then (1:ℝ) else 0 := by
      dsimp [F]; split_ifs <;> simp [norm_mul,AddChar.norm_apply,norm_cis]
    simp_rw [term]
    rw [sum_val_truncated hh (fun _ => (1:ℝ))]
    simp
  have freqs (L : ℕ) : ‖quadraticShort b u L h‖ = ‖ZMod.dft F ((-2*b)*L)‖ := by
    have eq : quadraticShort b u L h =
      (ZMod.stdAddChar (b*(L:ZMod p)^2)*cis (u*L)) * ZMod.dft F ((-2*b)*L) := by
      rw [ZMod.dft_apply]
      simp only [smul_eq_mul,F,mul_ite,mul_zero]
      rw [sum_val_truncated hh, mul_sum]
      apply sum_congr rfl
      intro i hi
      rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le hh)]
      simp only [Nat.cast_add,mul_add,cis_add]
      have he : b*((L:ZMod p)+i)^2 = b*(L:ZMod p)^2 + -((i:ZMod p)*((-2*b)*L)) + b*(i:ZMod p)^2 := by ring
      rw [he,AddChar.map_add_eq_mul,AddChar.map_add_eq_mul]
      ring
    rw [eq,norm_mul,norm_mul,AddChar.norm_apply,norm_cis,one_mul,one_mul]
  simp_rw [freqs,Nat.cast_add]
  let e := (Equiv.addLeft (l:ZMod p)).trans (Units.mk0 (-2*b) hfreq).mulLeft
  have he (x : ZMod p) : e x = (-2*b)*((l:ZMod p)+x) := rfl
  have hs : (∑ v ∈ range p, ‖ZMod.dft F ((-2*b)*((l:ZMod p)+v))‖^2) =
      ∑ x : ZMod p, ‖ZMod.dft F (e x)‖^2 := by
    symm
    simpa only [ite_eq_left (ZMod.val_lt _),he] using
      sum_val_truncated (h:=p) le_rfl (fun x : ZMod p => ‖ZMod.dft F (e x)‖^2)
  rw [hs,Equiv.sum_comp e (fun k => ‖ZMod.dft F k‖^2),DFTTools.dft_parseval,hF]

end PrimeHalfGap.PhaseTransfer
end

/- QuadraticWindowTools.  -/
section
open Finset
namespace PrimeHalfGap.PhaseTransfer

noncomputable def blockSum (f:ℕ→ℂ) (l h:ℕ) : ℂ := ∑ i ∈ range h, f (l+i)

private theorem block_add (f:ℕ→ℂ) (l h k:ℕ) :
    blockSum f l (h+k) = blockSum f l h + blockSum f (l+h) k := by
  simp only [blockSum,sum_range_add,Nat.add_assoc]

private theorem block_size (f:ℕ→ℂ) (hn: ∀ i, ‖f i‖≤1) (l v:ℕ) :
    ‖blockSum f l v‖ ≤ v := by
  exact (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hn (l+i))).trans_eq (by simp))

theorem block_shift (f:ℕ→ℂ) (hn:∀ i,‖f i‖≤1) (l h v:ℕ) :
    ‖blockSum f l h‖ ≤ ‖blockSum f (l+v) h‖+2*v := by
  have eq := (block_add f l h v).symm.trans
    ((congrArg (blockSum f l) (Nat.add_comm h v)).trans (block_add f l v h))
  have diff : blockSum f l h-blockSum f (l+v) h=blockSum f l v-blockSum f (l+h) v := by
    linear_combination eq
  have hdiff : ‖blockSum f l h-blockSum f (l+v) h‖ ≤ 2*v := by
    rw [diff];exact (norm_sub_le ..).trans (by linarith only [block_size f hn l v,block_size f hn (l+h) v])
  linarith only [norm_sub_norm_le (blockSum f l h) (blockSum f (l+v) h),hdiff]

theorem block_from_energy {p l h:ℕ} (hp:1≤p) (hh:h≤p) (f:ℕ→ℂ) (hn:∀ i,‖f i‖≤1)
    (energy : (∑ v ∈ range p, ‖blockSum f (l+v) h‖^2) ≤ (p:ℝ)^2) :
    ‖blockSum f l h‖ ≤ 5*(p:ℝ)^(3/4:ℝ) := by
  let m := ⌈Real.sqrt p⌉₊
  have hpr : 1≤(p:ℝ) := by exact_mod_cast hp
  have hs : 1≤Real.sqrt p := by simpa using Real.sqrt_le_sqrt hpr
  have hmlo : Real.sqrt p ≤ (m:ℝ) := Nat.le_ceil _
  have hmhi : (m:ℝ)<Real.sqrt p+1 := Nat.ceil_lt_add_one (by positivity)
  have hmp : m≤p := Nat.ceil_le.mpr (Real.sqrt_le_self_iff.mpr (Or.inr hpr))
  have hm1 : 0 < m := (Nat.cast_pos (α:=ℝ)).mp (by linarith only [hs,hmlo])
  have hmr : 0 < (m:ℝ) := Nat.cast_pos.mpr hm1
  obtain ⟨v,hv,hhv⟩ : ∃ v∈range m, ‖blockSum f (l+v) h‖^2 ≤ (p:ℝ)^2/m := by
    by_contra! hw
    have hlt := sum_lt_sum_of_nonempty (s:=range m) (f:=fun _ => (p:ℝ)^2/m)
      (g:=fun v => ‖blockSum f (l+v) h‖^2) (show (range m).Nonempty from ⟨0,mem_range.mpr hm1⟩) hw
    have hbd := sum_le_sum_of_subset_of_nonneg (f:=fun v => ‖blockSum f (l+v) h‖^2)
      (range_mono hmp) (fun _ _ _ => sq_nonneg _)
    simp only [sum_const,card_range,nsmul_eq_mul] at hlt
    have he : (m:ℝ)*((p:ℝ)^2/m)=(p:ℝ)^2 := by field_simp
    linarith only [hlt,he,hbd,energy]
  let R := (p:ℝ)^(3/4:ℝ)
  have hp0 : 0 < (p:ℝ) := zero_lt_one.trans_le hpr
  have heq : (p:ℝ)^2/Real.sqrt p = R^2 := by
    dsimp [R]
    rw [Real.sqrt_eq_rpow,← Real.rpow_mul_natCast hp0.le,← Real.rpow_natCast (p:ℝ) 2,← Real.rpow_sub hp0]
    norm_num
  have hr : ‖blockSum f (l+v) h‖≤R := by
    have hz := hhv.trans (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hmlo)
    rw [heq] at hz
    exact le_of_sq_le_sq hz (Real.rpow_nonneg hp0.le _)
  have hsR : Real.sqrt p ≤ R := by rw [Real.sqrt_eq_rpow];exact Real.rpow_le_rpow_of_exponent_le hpr (by norm_num)
  have hR1 : 1≤R := Real.one_le_rpow hpr (by norm_num)
  have hv' : (v:ℝ) < m := by exact_mod_cast (mem_range.mp hv)
  have hh' := block_shift f hn l h v
  change _ ≤ 5*R
  linarith only [hh',hr,hv',hmhi,hsR,hR1]

theorem long_from_blocks (f:ℕ→ℂ) (p:ℕ) (hp:0<p) (B:ℝ)
    (hb:∀ l h:ℕ,h≤p→ ‖blockSum f l h‖≤B) (l N:ℕ) :
    ‖blockSum f l N‖ ≤ ((N/p:ℕ)+1:ℝ)*B := by
  have whole (k:ℕ) : ‖blockSum f l (p*k)‖ ≤ k*B := by
    induction k with
    | zero => simp [blockSum]
    | succ k ih =>
      rw [Nat.mul_succ,block_add]
      exact (norm_add_le ..).trans (by push_cast; linarith only [ih,hb (l+p*k) p le_rfl])
  have he : N=p*(N/p)+N % p := (Nat.div_add_mod N p).symm
  calc
    _ ≤ ‖blockSum f l (p*(N/p))‖ + ‖blockSum f (l+p*(N/p)) (N % p)‖ := by
      conv_lhs => rw [he,block_add]
      exact norm_add_le .. 
    _ ≤ _ := by linarith only [whole (N/p),hb (l+p*(N/p)) (N % p) (Nat.mod_lt _ hp).le]

theorem quadraticShort_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {b : ZMod p} (hb : b ≠ 0)
    (u : ℝ) (l h : ℕ) (hh : h ≤ p) :
    ‖quadraticShort b u l h‖ ≤ 5*(p:ℝ)^(3/4:ℝ) := by
  let f (n : ℕ) := ZMod.stdAddChar (b*(n:ZMod p)^2)*cis (u*(n:ℝ))
  have hf (n:ℕ) : ‖f n‖ ≤ 1 := by simp [f,norm_mul,AddChar.norm_apply,norm_cis]
  apply block_from_energy (p:=p) (l:=l) (h:=h) (Fact.out (p:=p.Prime)).pos hh f hf
  change (∑ v ∈ range p, ‖quadraticShort b u (l+v) h‖^2) ≤ _
  rw [quadraticShort_energy hp b hb u l h hh, sq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (Nat.cast_nonneg _)

theorem quadraticLong_le {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {b : ZMod p} (hb : b ≠ 0)
    (u : ℝ) (l N : ℕ) :
    ‖quadraticShort b u l N‖ ≤ ((N/p:ℕ)+1:ℝ)*(5*(p:ℝ)^(3/4:ℝ)) :=
  long_from_blocks (fun n : ℕ => ZMod.stdAddChar (b*(n:ZMod p)^2)*cis (u*(n:ℝ)))
    p (Fact.out (p:=p.Prime)).pos _ (quadraticShort_le hp hb u) l N

end PrimeHalfGap.PhaseTransfer
end

/- QuadraticMultiples.  -/
section
open Finset
namespace PrimeHalfGap.PhaseTransfer

noncomputable def quadraticValue {p : ℕ} [NeZero p] (b : ZMod p) (u : ℝ) (n : ℕ) : ℂ :=
  ZMod.stdAddChar (b*(n:ZMod p)^2)*cis (u*(n:ℝ))

private theorem ioc_sum (l h : ℕ) (f : ℕ → ℂ) :
    (∑ k ∈ Ioc l (l+h), f k) = blockSum f (l+1) h := by
  induction h with
  | zero => simp [blockSum, Finset.Ioc_self]
  | succ h ih =>
    rw [Nat.add_succ,sum_Ioc_succ_top (by omega : l≤l+h),ih]
    simp only [blockSum,sum_range_succ]
    grind

theorem sum_multiples_interval {A : Type*} [AddCommMonoid A] (s : ℕ → A) (H U t : ℕ) (ht : 0 < t) :
    (∑ d ∈ (Ioc H (U)).filter (t ∣ ·), s d) =
      ∑ k ∈ Ioc (H/t) (U/t), s (k*t) := by
  apply Finset.sum_nbij' (· / t) (· * t)
  · intro d hd
    obtain ⟨hI,hdiv⟩ := mem_filter.mp hd
    obtain ⟨hL,hU⟩ := mem_Ioc.mp hI
    rw [mem_Ioc, Nat.div_lt_iff_lt_mul ht, Nat.div_mul_cancel hdiv]
    exact ⟨hL, Nat.div_le_div_right hU⟩
  · intro k hk
    obtain ⟨hL,hU⟩ := mem_Ioc.mp hk
    exact mem_filter.mpr ⟨mem_Ioc.mpr
      ⟨(Nat.div_lt_iff_lt_mul ht).mp hL, (Nat.le_div_iff_mul_le ht).mp hU⟩, dvd_mul_left ..⟩
  · intro d hd
    exact Nat.div_mul_cancel (mem_filter.mp hd).2
  · intro k _
    exact Nat.mul_div_cancel _ ht
  · intro d hd
    rw [Nat.div_mul_cancel (mem_filter.mp hd).2]

theorem sum_multiples_Icc {A : Type*} [AddCommMonoid A] (f : ℕ → A) (l h d : ℕ) (hd : 0 < d) :
    (∑ n ∈ (Ioc l (l+h)).filter (d ∣ ·), f n) =
      ∑ j ∈ Icc (l/d+1) ((l+h)/d), f (d*j) := by
  rw [sum_multiples_interval]
  · have e : Ioc (l/d) ((l+h)/d) = Icc (l/d+1) ((l+h)/d) := by
      ext j; simp only [mem_Icc,mem_Ioc]; omega
    rw [e]
    apply sum_congr rfl
    intro j _
    rw [Nat.mul_comm j d]
  · exact hd

theorem quadratic_multiples_interval {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {b : ZMod p} (hb : b ≠ 0)
    (u : ℝ) (start H t : ℕ) (ht : 0<t) (hpt : ¬ p ∣ t) :
    ‖∑ n ∈ (Ioc start (start+H)).filter (t ∣ ·), quadraticValue b u n‖ ≤
      ((H/p:ℕ)+1:ℝ)*(5*(p:ℝ)^(3/4:ℝ)) := by
  let L := start/t
  let N := (start+H)/t-L
  have he : L+N = (start+H)/t := Nat.add_sub_of_le (Nat.div_le_div_right (by omega : start ≤ start+H))
  have hN : N ≤ H := by
    have hle : (start+H)/t ≤ start/t+H := calc
      _ ≤ (start+t*H)/t := Nat.div_le_div_right (Nat.add_le_add_left (by simpa using Nat.mul_le_mul_right H ht) _)
      _ = _ := Nat.add_mul_div_left _ _ ht
    dsimp [N,L]
    omega
  have hn : (t:ZMod p) ≠ 0 := fun h => hpt ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have coeff : b*(t:ZMod p)^2 ≠ 0 := mul_ne_zero hb (pow_ne_zero _ hn)
  have phase (k:ℕ) : quadraticValue b u (k*t) = quadraticValue (b*(t:ZMod p)^2) (u*t) k := by
    simp only [quadraticValue,Nat.cast_mul,mul_pow]
    ring_nf
  rw [sum_multiples_interval _ start (start+H) t ht]
  change ‖∑ k ∈ Ioc L ((start+H)/t),quadraticValue b u (k*t)‖ ≤ _
  simp_rw [phase]
  rw [←he,ioc_sum]
  apply (quadraticLong_le hp coeff (u*t) (L+1) N).trans
  gcongr

theorem quadratic_multiples {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {b : ZMod p} (hb : b ≠ 0)
    (u : ℝ) (H t : ℕ) (ht : 0<t) (hpt : ¬ p ∣ t) :
    ‖∑ n ∈ (Ioc H (2*H)).filter (t ∣ ·), quadraticValue b u n‖ ≤
      ((H/p:ℕ)+1:ℝ)*(5*(p:ℝ)^(3/4:ℝ)) := by
  simpa only [two_mul] using quadratic_multiples_interval hp hb u H H t ht hpt

end PrimeHalfGap.PhaseTransfer
end

/- QuadraticSieveCount.  -/
section
open Finset
namespace PrimeHalfGap.PhaseTransfer

theorem wheel_subset_count_le {z : ℕ} (hz : 1≤z) (k : ℕ) :
    (∑ j ∈ range k, (((Wheel.primes z).card.choose j : ℕ):ℝ)) ≤ (z:ℝ)^k*Real.exp 3 := by
  classical
  let P := Wheel.primes z
  let S := P.powerset.filter (fun T => T.card < k)
  have hm : ∀ T∈S, T.card ∈ range k := fun _ h => mem_range.mpr (mem_filter.mp h).2
  have he (j : ℕ) (hj : j∈range k) : S.filter (fun T => T.card=j) = P.powersetCard j := by
    ext T
    simp only [S,mem_filter,mem_powersetCard,mem_powerset]
    grind [mem_range.mp hj]
  have hs : S ⊆ P.powerset.filter (fun T => T.card≤k) := by
    intro T h
    exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.le⟩
  have hP : P ⊆ Icc 1 z := by
    intro r h
    obtain ⟨hr,hr'⟩ := mem_Icc.mp (mem_filter.mp h).1
    exact mem_Icc.mpr ⟨by omega,hr'⟩
  calc
    _ = ∑ j ∈ range k, ∑ _T ∈ S.filter (fun T => T.card=j), (1:ℝ) := by
      apply sum_congr rfl; intro j hj
      simp [he j hj,card_powersetCard,P]
    _ = ∑ _T ∈ S,(1:ℝ) := sum_fiberwise_of_maps_to hm _
    _ ≤ ∑ T ∈ S,(3:ℝ)^T.card := sum_le_sum (fun T _ => one_le_pow₀ (by norm_num))
    _ ≤ _ := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)).trans
      (Wheel.Sieve.short_layers z k hz P hP)

end PrimeHalfGap.PhaseTransfer
end

/- QuadraticSievedInterval.  -/
section
open Finset
namespace PrimeHalfGap.PhaseTransfer

theorem quadratic_wheel_interval {p z : ℕ} [Fact p.Prime] (hp : p≠2) (hz : 1≤z)
    (hzp : z<p) {b : ZMod p} (hb : b≠0) (u : ℝ) (l H k : ℕ) :
    ‖∑ n ∈ Ioc l (l+H), (Wheel.weight z n : ℂ)*quadraticValue b u n‖ ≤
      (z:ℝ)*((H:ℝ)*(((z:ℝ)+1)^6/(2:ℝ)^k)+(z:ℝ)^k*Real.exp 3) +
      Wheel.normalizer z * ((z:ℝ)^k*Real.exp 3) *
        (((H/p:ℕ)+1:ℝ)*(5*(p:ℝ)^(3/4:ℝ))) := by
  apply (wheel_Ioc_bound_of_multiples hz l H k (quadraticValue b u) (((H/p:ℕ)+1:ℝ)*(5*(p:ℝ)^(3/4:ℝ)))
    (fun n _ => by simp [quadraticValue,AddChar.norm_apply,norm_cis]) ?_).trans
  · apply add_le_add le_rfl
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (wheel_subset_count_le hz k) (Wheel.normalizer_bounds hz).1
  · intro j hj T hT
    have hs := (mem_powersetCard.mp hT).1
    have ht : ∀ r∈T,0<r ∧ r<p := by
      intro r hr
      obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp (mem_filter.mp (hs hr)).1
      exact ⟨by omega,hr₂.trans_lt hzp⟩
    apply quadratic_multiples_interval hp hb u l H _ (prod_pos (fun r hr => (ht r hr).1))
    exact (Nat.prime_iff.mp (Fact.out (p:=p.Prime))).not_dvd_finsetProd
      (fun r h => Nat.not_dvd_of_pos_of_lt (ht r h).1 (ht r h).2)

end PrimeHalfGap.PhaseTransfer
end

/- HuaQuadraticRate.  -/
section
open Filter Finset
open scoped Topology
open PrimeHalfGap.MovingScale PrimeHalfGap.PhaseTransfer
namespace PrimeHalfGap.SmallInput

set_option maxRecDepth 8192 in
theorem divisor_over_width_rpow (B a b : ℕ) {d : ℝ} (hd : 0<d) :
    Tendsto (fun X : ℕ => (divisorBudget B X:ℝ)^a * (Real.log X)^b / (width X:ℝ)^d) atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall (fun _ => by positivity)) ?_ (divisor_log_over_power B a b (show 0<d/4 by positivity))
  filter_upwards [hua_log_width_bound,Wheel.width_tendsto_atTop.eventually_ge_atTop 1,eventually_ge_atTop (1:ℕ)] with X h hH hX
  have hx : 0<(X:ℝ) := by exact_mod_cast hX
  have hw : 0<(width X:ℝ) := by exact_mod_cast hH
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  rw [Real.rpow_def_of_pos hx,Real.rpow_def_of_pos hw]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right h hd.le]

set_option maxRecDepth 8192 in
private theorem block_rate {H p : ℕ} (hH : 1≤H) (hp : 1≤p) (hpH : p≤H)
    (hp0 : (H:ℝ)^(1/16:ℝ) ≤ p) :
    (((H/p:ℕ)+1:ℝ)*(5*(p:ℝ)^(3/4:ℝ))) ≤ 10*(H:ℝ)/(H:ℝ)^(1/64:ℝ) := by
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  have hH' : 0<(H:ℝ) := by exact_mod_cast hH
  have hdiv : ((H/p:ℕ):ℝ) ≤ H/(p:ℝ) := by
    apply (le_div_iff₀ hp').mpr
    exact_mod_cast Nat.div_mul_le_self H p
  have hpH' : (1:ℝ)≤H/(p:ℝ) := (one_le_div hp').mpr (by exact_mod_cast hpH)
  have hroot : (H:ℝ)^(1/64:ℝ) ≤ (p:ℝ)^(1/4:ℝ) := by
    have h := Real.rpow_le_rpow (by positivity) hp0 (by norm_num : (0:ℝ)≤1/4)
    rwa [← Real.rpow_mul hH'.le,show (1/16:ℝ)*(1/4)=1/64 by norm_num] at h
  calc
    _ ≤ (2*((H:ℝ)/p))*(5*(p:ℝ)^(3/4:ℝ)) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 10*(H:ℝ)/(p:ℝ)^(1/4:ℝ) := by
      have he : (p:ℝ)^(3/4:ℝ)*(p:ℝ)^(1/4:ℝ)=p := by rw [←Real.rpow_add hp']; norm_num
      field_simp
      linear_combination 10*he
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) hroot

set_option maxRecDepth 8192 in
theorem hua_wheel_interval_saving (A : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, let H := width X; let z := cutoff 192 X
    ∀ (p : ℕ) [Fact p.Prime], (H:ℝ)^(1/16:ℝ) ≤ p → p≤H →
    ∀ (b : ZMod p), b≠0 → ∀ u : ℝ, ∀ l h : ℕ, h≤H →
    Real.log (X:ℝ)^A *
      ‖∑ n ∈ Ioc l (l+h), (Wheel.weight z n : ℂ)*quadraticValue b u n‖/(H:ℝ) ≤ ε := by
  have terr := polylog_tail_tendsto_zero 192 (A+192)
  have derr := (divisor_over_width_rpow 192 1 (A+192) (by norm_num : (0:ℝ)<1/64)).const_mul (11*Real.exp 3)
  simp only [pow_one,mul_zero] at derr
  have hlimit := terr.add derr
  simp only [add_zero] at hlimit
  have zsmall := (hua_log_over_width 192 (by norm_num : (0:ℝ)<1/16)).eventually_lt_const (by norm_num : (0:ℝ)<1)
  filter_upwards [hlimit.eventually_le_const hε, Wheel.width_tendsto_atTop.eventually_ge_atTop 3,
    (cutoff_growth (by decide : 1≤192)).1.eventually_ge_atTop 3,zsmall] with X hs hHw hzW hzsmall
  intro H z p inst hq hq' b hb u l h hh
  let L := Real.log (X:ℝ)
  let D := (divisorBudget 192 X:ℝ)
  let T := ((z:ℝ)+1)^6/(2:ℝ)^depth X
  let R := (H:ℝ)^(1/64:ℝ)
  have hr : 0<R := by dsimp [R]; positivity
  have hH : 1≤H := by dsimp [H]; omega
  have hH' : 1≤(H:ℝ) := by exact_mod_cast hH
  have hp := (Fact.out (p:=p.Prime)).pos
  have hz : 1≤z := by dsimp [z]; omega
  have hL : 0≤L := Real.log_natCast_nonneg _
  have hzp : (z:ℝ) ≤ L^192 := Nat.floor_le (by positivity)
  have hzq : z<p := by
    have hreal : (z:ℝ)<(p:ℝ) := hzp.trans_lt (((div_lt_one (by positivity : 0<(H:ℝ)^(1/16:ℝ))).mp hzsmall).trans_le hq)
    exact_mod_cast hreal
  have hp2 : p≠2 := by dsimp [z] at hzq; omega
  have hγ : (z:ℝ)^depth X = D := by dsimp only [z,D,divisorBudget]; rw [Nat.cast_pow]
  have hB := quadratic_wheel_interval hp2 hz hzq hb u l h (depth X)
  have hHR : (h:ℝ)≤H := by exact_mod_cast hh
  have hQR : ((h/p:ℕ):ℝ)≤((H/p:ℕ):ℝ) := by exact_mod_cast Nat.div_le_div_right hh
  rw [hγ] at hB
  have hcore : ‖∑ n ∈ Ioc l (l+h), (Wheel.weight z n : ℂ)*quadraticValue b u n‖ ≤
      L^192*((H:ℝ)*T+D*Real.exp 3) + L^192*(D*Real.exp 3)*(10*(H:ℝ)/R) := by
    apply hB.trans
    have hnorm := ((Wheel.normalizer_bounds hz).2).trans hzp
    have hbnd := block_rate hH hp hq' hq
    have hbnd' : (((h/p:ℕ)+1:ℝ)*(5*(p:ℝ)^(3/4:ℝ))) ≤ 10*(H:ℝ)/R := (mul_le_mul_of_nonneg_right (show ((h/p:ℕ):ℝ)+1≤((H/p:ℕ):ℝ)+1 by linarith) (by positivity : (0:ℝ)≤5*(p:ℝ)^(3/4:ℝ))).trans hbnd
    dsimp only [T,R]
    gcongr
  have hRH : R ≤ H := (Real.rpow_le_rpow_of_exponent_le hH' (by norm_num : (1/64:ℝ)≤1)).trans_eq (Real.rpow_one _)
  have hs' : T*L^(A+192) + (11*Real.exp 3)*(D*L^(A+192)/R) ≤ ε := hs
  calc
    _ ≤ L^A*(L^192*((H:ℝ)*T+D*Real.exp 3) + L^192*(D*Real.exp 3)*(10*(H:ℝ)/R))/(H:ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcore (by positivity)) (Nat.cast_nonneg _)
    _ = T*L^(A+192) + Real.exp 3*(D*L^(A+192)/(H:ℝ)) + (10*Real.exp 3)*(D*L^(A+192)/R) := by
      rw [pow_add]; field_simp
    _ ≤ T*L^(A+192) + Real.exp 3*(D*L^(A+192)/R) + (10*Real.exp 3)*(D*L^(A+192)/R) := by
      gcongr
    _ = _ := by ring
    _ ≤ _ := hs'

set_option maxRecDepth 8192 in
theorem hua_wheel_saving (A : ℕ) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, let H := width X; let z := cutoff 192 X
    ∀ (p : ℕ) [Fact p.Prime], (H:ℝ)^(1/16:ℝ) ≤ p → p≤H →
    ∀ (b : ZMod p), b≠0 → ∀ u : ℝ,
    Real.log (X:ℝ)^A *
      ‖∑ n ∈ Ioc H (2*H), (Wheel.weight z n : ℂ)*quadraticValue b u n‖/(H:ℝ) ≤ ε := by
  filter_upwards [hua_wheel_interval_saving A hε] with X hX
  intro H z p inst hp hq b hb u
  simpa only [←two_mul] using hX p hp hq b hb u H H le_rfl

end PrimeHalfGap.SmallInput
end

/- FourPrimeCenterPrimePowers.  -/
section
open Filter Finset
open scoped Topology
namespace PrimeHalfGap.Dispersion.Geometry
open SmallInput MovingScale PhaseTransfer

private theorem center_triple_sub (f g : ℕ → ℝ) (H m:ℕ) :
    triple (f-g) weight weight H m=triple f weight weight H m-triple g weight weight H m := by
  simp only [triple,Pi.sub_apply,sub_mul,sum_sub_distrib]

theorem center_linear_power_error (A:ℕ) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ X:ℕ in atTop, let H:=width X
      ∀ M:ℕ, X≤M → M≤2*X → ∀ θ:ℝ, (Real.log X)^A *
        ‖∑ m∈Ioc M (M+H),cis (θ*m)*
          ((triple lambdaWeight weight weight H m-triple weight weight weight H m:ℝ):ℂ)‖
        ≤ ε*(H:ℝ)^2 := by
  obtain ⟨C,hC,herr⟩ := HalfGapFour.SmallPrimePowers.weighted_discrepancy
  have ht : Tendsto (fun X:ℕ => (4*C*Real.sqrt 2)*(Real.log X^(A+2)/Real.sqrt (width X:ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero,Real.sqrt_eq_rpow] using
      (hua_log_over_width (A+2) (by norm_num : (0:ℝ)<1/2)).const_mul (4*C*Real.sqrt 2)
  filter_upwards [(tendsto_order.mp ht).2 ε hε,Wheel.width_tendsto_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (16:ℕ)] with X hbound hwidth hX
  intro H M hXM hMX θ
  let L := Real.log X
  have hH:0<(H:ℝ) := by exact_mod_cast hwidth
  have hWL:=Wheel.twice_width_le hX
  change 2*H≤X at hWL
  have hL:0≤L:=Real.log_natCast_nonneg _
  let E (m:ℕ) := triple lambdaWeight weight weight H m-triple weight weight weight H m
  have hp (m:ℕ) (hm:m∈Ioc M (M+H)) : |E m|≤C*Real.sqrt (2*(H:ℝ))*((2*L)*(2*L)) := by
    have htop:=(mem_Ioc.mp hm).2
    apply herr H m weight weight (2*L) (2*L)
    · intro d hd;have h:=weight_bounds (by omega : 5≤X) (n:=m-d) (by omega)
      simpa only [abs_of_nonneg h.1] using h.2
    · intro d hd;have hr:=(mem_Ioc.mp hd).2
      have h:=weight_bounds (by omega : 5≤X) (n:=m+d) (by omega)
      simpa only [abs_of_nonneg h.1] using h.2
    all_goals positivity
  have hg : ‖∑ m∈Ioc M (M+H),cis (θ*m)*(E m:ℂ)‖≤
        (H:ℝ)*(C*Real.sqrt (2*(H:ℝ))*((2*L)*(2*L))) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _m∈Ioc M (M+H), C*Real.sqrt (2*(H:ℝ))*((2*L)*(2*L)) := by
        apply sum_le_sum; intro m hm
        simpa only [norm_mul,norm_cis,one_mul,Complex.norm_real,Real.norm_eq_abs] using hp m hm
      _ = _ := by simp
  refine (mul_le_mul_of_nonneg_left hg (pow_nonneg hL A)).trans ?_
  have hs : (H:ℝ)*Real.sqrt (H:ℝ) = (H:ℝ)^2/Real.sqrt H := by
    apply (eq_div_iff (Real.sqrt_pos.mpr hH).ne').mpr
    rw [mul_assoc,←sq,Real.sq_sqrt hH.le,pow_two]
  calc
    _ = (4*C*Real.sqrt 2*L^(A+2))*((H:ℝ)*Real.sqrt H) := by
      rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2),pow_add];ring
    _ = ((4*C*Real.sqrt 2)*(L^(A+2)/Real.sqrt H))*(H:ℝ)^2 := by rw [hs];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound.le (sq_nonneg _)

theorem center_linear_prime_first_moment (A:ℕ) (hA:A+3<192) {ε:ℝ} (hε:0<ε) :
    ∀ᶠ X:ℕ in atTop, let H:=width X; let z:=cutoff 192 X
      ∀ M:ℕ, X≤M → M≤2*X → ∀ θ:ℝ, (Real.log X)^A *
        ‖∑ m∈Ioc M (M+H),cis (θ*m)*(triple (weight-Wheel.weight z) weight weight H m:ℂ)‖
        ≤ ε*(H:ℝ)^2 := by
  have hη : 0<ε/2:= by positivity
  filter_upwards [center_linear_lambda_first_moment A hA hη,center_linear_power_error A hη] with X hh he
  intro H z M hXM hMX θ
  let P (m:ℕ) : ℂ := cis (θ*m)*(triple (weight-Wheel.weight z) weight weight H m:ℂ)
  let Q (m:ℕ) : ℂ := cis (θ*m)*(triple (lambdaWeight-Wheel.weight z) weight weight H m:ℂ)
  let E (m:ℕ) : ℂ := cis (θ*m)*((triple lambdaWeight weight weight H m-triple weight weight weight H m:ℝ):ℂ)
  have hsub : (∑ m∈Ioc M (M+H),P m) = (∑ m∈Ioc M (M+H),Q m)-(∑ m∈Ioc M (M+H),E m) := by
    rw [←sum_sub_distrib];apply sum_congr rfl;intro m _
    dsimp only [P,Q,E];rw [center_triple_sub,center_triple_sub];push_cast;ring
  change (Real.log X)^A*‖∑ m∈Ioc M (M+H),P m‖≤_
  rw [hsub]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (pow_nonneg (Real.log_natCast_nonneg X) A)).trans
  rw [mul_add]
  exact (add_le_add (hh M hXM hMX θ) (he M hXM hMX θ)).trans_eq (by ring)

end PrimeHalfGap.Dispersion.Geometry
end

/- FourPrimeTensorWeightedPrime.  -/
section
open Finset Filter
namespace PrimeHalfGap.Dispersion.Geometry

theorem center_singular_prime_first_moment (ε:ℝ) (hε:0<ε) :
    ∀ᶠ X:ℕ in atTop, ∀ M:ℕ, X≤M → M≤2*X →
      |∑ m ∈ PrimeHalfGap.centers M (width X), localModel X m * smallGapDiscrepancy 192 X M m| ≤
        ε*(width X:ℝ)^2 :=
  restricted_singular_first_moment _ (fun η hη => center_linear_prime_first_moment 2 (by decide) hη) ε hε

end PrimeHalfGap.Dispersion.Geometry
end
