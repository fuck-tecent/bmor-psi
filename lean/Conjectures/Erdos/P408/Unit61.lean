import Conjectures.Erdos.P408.Unit1
import Conjectures.Erdos.P408.Unit11
import Conjectures.Erdos.P408.Unit12
import Conjectures.Erdos.P408.Unit16
import Conjectures.Erdos.P408.Unit18
import Conjectures.Erdos.P408.Unit2
import Conjectures.Erdos.P408.Unit21
import Conjectures.Erdos.P408.Unit28
import Conjectures.Erdos.P408.Unit29
import Conjectures.Erdos.P408.Unit31
import Conjectures.Erdos.P408.Unit33
import Conjectures.Erdos.P408.Unit43
import Conjectures.Erdos.P408.Unit44
import Conjectures.Erdos.P408.Unit45
import Conjectures.Erdos.P408.Unit5
import Conjectures.Erdos.P408.Unit50
import Conjectures.Erdos.P408.Unit51
import Conjectures.Erdos.P408.Unit57
import Conjectures.Erdos.P408.Unit58
import Conjectures.Erdos.P408.Unit59
import Conjectures.Erdos.P408.Unit60
import Conjectures.Erdos.P408.Unit8
import Conjectures.Erdos.P408.Unit9
import Mathlib.Data.Fin.Tuple.Finset

section
namespace Erdos408.TwoSided
open Filter
namespace DivModel
open Finset
theorem meanSquare_numeric {L κ₁ κ₂ B C₀ vhi: ℝ} {r m₀ c h₀ N: ℕ} (hL0: 0 < L)
    (hT1 : 1 ≤ Real.log L) (hB1 : 1 ≤ B) (hrT : (r : ℝ) ≤ Real.log L)
    (hι : (c : ℝ) ≤ 2 * |C₀| * Real.log L)
    (hrι : (r : ℝ) + c * vhi ≤ κ₁ * Real.log L) (hh₀ge : L ^ (0.01 : ℝ) - 1 ≤ h₀)
    (hκ₂ : κ₂ = Real.log 2 + 2 * (m₀ + 1) * |C₀| * Real.log B)
    (hK₂ : (2 * κ₂ + (4 ^ (m₀ + 3) - 1) * κ₁ + N + 2) * Real.log L ≤ L ^ (0.01 : ℝ)) :
    2 * (2 ^ r * B ^ ((m₀ + 1) * c)) ^ 2 *
        Real.exp ((4 ^ (m₀ + 3) - 1) * (r + c * vhi)) / 4 ^ h₀ ≤
      1 * L ^ (-(N : ℝ)) := by
  set T := Real.log L with hT
  have hB0 : 0 < B := by linarith
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  have hpow : ∀ (y : ℝ) (n : ℕ), 0 < y → y ^ n = Real.exp (n * Real.log y) := fun y n hy => by
    rw [Real.exp_nat_mul, Real.exp_log hy]
  have hCx : 2 ^ r * B ^ ((m₀ + 1) * c) ≤ Real.exp (κ₂ * T) := by
    rw [hpow 2 r two_pos, hpow B _ hB0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hl2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h₁ : (r : ℝ) * Real.log 2 ≤ T * Real.log 2 := mul_le_mul_of_nonneg_right hrT hl2
    have h₂ : ((m₀ : ℝ) + 1) * c * Real.log B ≤ (2 * (m₀ + 1) * |C₀| * T) * Real.log B := by
      refine mul_le_mul_of_nonneg_right ?_ hlogB
      calc ((m₀ : ℝ) + 1) * c ≤ (m₀ + 1) * (2 * |C₀| * T) :=
            mul_le_mul_of_nonneg_left hι (by positivity)
        _ = 2 * (m₀ + 1) * |C₀| * T := by ring
    rw [Nat.cast_mul, Nat.cast_add_one, hκ₂]
    linarith
  have hz1 : (0 : ℝ) ≤ 4 ^ (m₀ + 3) - 1 := by
    have : (1 : ℝ) ≤ 4 ^ (m₀ + 3) := one_le_pow₀ (by norm_num)
    linarith
  have hE : Real.exp ((4 ^ (m₀ + 3) - 1) * (r + c * vhi)) ≤
      Real.exp ((4 ^ (m₀ + 3) - 1) * κ₁ * T) := by
    rw [mul_assoc]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hrι hz1)
  have hlog4 : 1 ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    linarith [Real.exp_one_lt_d9]
  have h4 : Real.exp (L ^ (0.01 : ℝ) - 1) ≤ 4 ^ h₀ := by
    rw [hpow 4 h₀ (by norm_num)]
    refine Real.exp_le_exp.2 (hh₀ge.trans ?_)
    nlinarith [Nat.cast_nonneg (α := ℝ) h₀]
  have hl2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp two_pos]
    linarith [Real.exp_one_gt_d9]
  have hCx0 : 0 ≤ 2 ^ r * B ^ ((m₀ + 1) * c) := by positivity
  have hsq : Real.exp (κ₂ * T) ^ 2 = Real.exp (2 * κ₂ * T) := by
    rw [← Real.exp_nat_mul]
    ring_nf
  calc 2 * (2 ^ r * B ^ ((m₀ + 1) * c)) ^ 2 *
        Real.exp ((4 ^ (m₀ + 3) - 1) * (r + c * vhi)) / 4 ^ h₀
      ≤ 2 * Real.exp (κ₂ * T) ^ 2 * Real.exp ((4 ^ (m₀ + 3) - 1) * κ₁ * T) /
          Real.exp (L ^ (0.01 : ℝ) - 1) := by
        gcongr
    _ = Real.exp (Real.log 2 + 2 * κ₂ * T + (4 ^ (m₀ + 3) - 1) * κ₁ * T -
          (L ^ (0.01 : ℝ) - 1)) := by
        rw [hsq]
        conv_rhs => rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log two_pos]
    _ ≤ Real.exp (-(N : ℝ) * T) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith
    _ = 1 * L ^ (-(N : ℝ)) := by
        rw [one_mul, Real.rpow_def_of_pos hL0, mul_comm]
end DivModel
open Finset in
theorem exists_divisorModel (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ) (CN: ℝ)
    (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo)
    (halo : 1 / 10 < alo) (hahi : ahi < 1 / 5) (m₀ : ℕ) :
    ∃ C₈ : ℝ, ∀ N : ℕ, ∃ CNN : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ), InertAdmissible K₀ CN alo ahi x a →
        ∀ (M : ℕ) (S : ι → Finset (Fin M)) (b : (ι → Fin M → ℕ) → ℂ),
          (∀ g, (S g).card ≤ m₀ + 1) → (∀ p, ‖b p‖ ≤ 1) →
          ∃ A : ℕ → ℂ, DivisorModel x q q₀ a P S b C₈ CNN N A := by
  set B := max 1 vlo⁻¹ with hB
  set κ₁ : ℝ := 1 + 2 * |C₀| * |vhi| with hκ₁
  set κ₂ : ℝ := Real.log 2 + 2 * (m₀ + 1) * |C₀| * Real.log B with hκ₂
  refine ⟨2 * |C₀| * |vhi| + 2, fun N => ⟨1, ?_⟩⟩
  have hB1 : 1 ≤ B := le_max_left _ _
  have hlogB : 0 ≤ Real.log B := Real.log_nonneg hB1
  filter_upwards [OneSided.eventually_harmonicMass_band halo.le,
    Real.tendsto_log_atTop.eventually_ge_atTop 1, Sieve.tendsto_logLog.eventually_ge_atTop 1,
    Sieve.eventually_mul_logLogLog_le (K₀ + |CN|),
    OneSided.eventually_two_mul_rpow_lt (show (0 : ℝ) < 0.27 - ahi by linarith),
    Sieve.eventually_mul_rpow_le_log_rpow (1 + 2 * (m₀ + 1) * |C₀|) 1
      (show (0 : ℝ) < 0.01 by norm_num),
    Sieve.eventually_mul_rpow_le_log_rpow
      (2 * κ₂ + ((4 : ℝ) ^ (m₀ + 3) - 1) * κ₁ + N + 2) 1 (show (0 : ℝ) < 0.01 by norm_num)]
    with x hVB hL1 hT1 hs htwo hK₁ hK₂
  intro ι _ _ P big hadm r a hin M S b hS hb
  simp only [logLog, logLogLog, Real.rpow_one] at hT1 hs hK₁ hK₂
  set L := Real.log x with hL
  set T := Real.log L with hT
  have hL0 : 0 < L := by linarith
  have hT0 : 0 ≤ T := by linarith
  obtain ⟨hPd, -, hsm, -, hbg, hVP, hsmall, hbig, -⟩ := hadm
  obtain ⟨hr, ha, hGd⟩ := hin
  have hι : (Fintype.card ι : ℝ) ≤ 2 * |C₀| * T := by
    have : Fintype.card ι ≤ (univ \ big).card + big.card := by
      rw [← card_univ]
      calc (univ : Finset ι).card = ((univ \ big) ∪ big).card := by
            rw [sdiff_union_of_subset (subset_univ big)]
        _ ≤ _ := card_union_le _ _
    have h' : (Fintype.card ι : ℝ) ≤ (univ \ big).card + big.card := by exact_mod_cast this
    have : C₀ * T ≤ |C₀| * T := mul_le_mul_of_nonneg_right (le_abs_self C₀) hT0
    linarith
  have hsT : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hrT : (r : ℝ) ≤ T := by
    have h₁ : CN * Real.log T ≤ |CN| * Real.log T := mul_le_mul_of_nonneg_right (le_abs_self _) hsT
    have h₂ := hs
    have : (0 : ℝ) ≤ K₀ := Nat.cast_nonneg _
    nlinarith [abs_nonneg CN]
  have hband_lt : ∀ i, ∀ p ∈ band x (a i), (p : ℝ) < Real.exp (L ^ (0.27 : ℝ)) := by
    intro i p hp
    have := Real.exp_lt_exp.2 (htwo (a i) 0.27 (by linarith [(ha i).2]))
    linarith [OneSided.le_exp_of_mem_band hp]
  have hgroup : ∀ g, ∀ p ∈ P g, p.Prime ∧ Real.exp (L ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (L ^ (0.46 : ℝ)) := by
    intro g p hp
    have h27 : L ^ (0.27 : ℝ) ≤ L ^ (0.39 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h36 : L ^ (0.36 : ℝ) ≤ L ^ (0.46 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    by_cases hg : g ∈ big
    · obtain ⟨h₁, h₂, h₃⟩ := mem_primesIcc.1 (hbig g hg hp)
      exact ⟨h₁, (Real.exp_le_exp.2 h27).trans h₂, h₃⟩
    · obtain ⟨h₁, h₂, h₃⟩ := mem_primesIcc.1 (hsmall g hg hp)
      exact ⟨h₁, h₂, h₃.trans (Real.exp_le_exp.2 h36)⟩
  have hQd : Disjoint (univ.biUnion fun i => band x (a i)) (univ.biUnion P) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    obtain ⟨i, -, hi⟩ := mem_biUnion.1 hp
    obtain ⟨g, -, hg⟩ := mem_biUnion.1 hp'
    linarith [hband_lt i p hi, (hgroup g p hg).2.1]
  have h2746 : Real.exp (L ^ (0.27 : ℝ)) ≤ Real.exp (L ^ (0.46 : ℝ)) :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hprime : ∀ p ∈ (univ.biUnion fun i => band x (a i)) ∪ univ.biUnion P, p.Prime ∧
      (p : ℝ) ≤ Real.exp (L ^ (0.46 : ℝ)) := by
    intro p hp
    rcases mem_union.1 hp with h | h
    · obtain ⟨i, -, hi⟩ := mem_biUnion.1 h
      exact ⟨TypeII.band_prime hi, (hband_lt i p hi).le.trans h2746⟩
    · obtain ⟨g, -, hg⟩ := mem_biUnion.1 h
      exact ⟨(hgroup g p hg).1, (hgroup g p hg).2.2⟩
  set h₀ := ⌊L ^ (0.01 : ℝ)⌋₊ with hh₀
  have hL01 : 0 ≤ L ^ (0.01 : ℝ) := Real.rpow_nonneg hL0.le _
  have hh₀le : (h₀ : ℝ) ≤ L ^ (0.01 : ℝ) := Nat.floor_le hL01
  have hh₀ge : L ^ (0.01 : ℝ) - 1 ≤ h₀ := by
    have := Nat.lt_floor_add_one (L ^ (0.01 : ℝ))
    rw [← hh₀] at this
    linarith
  have hrι : (r : ℝ) + Fintype.card ι * vhi ≤ κ₁ * T := by
    have : (Fintype.card ι : ℝ) * vhi ≤ 2 * |C₀| * T * |vhi| :=
      (mul_le_mul_of_nonneg_left (le_abs_self vhi) (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right hι (abs_nonneg _))
    rw [hκ₁]
    nlinarith
  refine DivModel.divisorModel_of_facts hq hq₁ hq₀ hq₀₁ hvlo _ 1 N h₀ hL0.le hPd hGd hQd
    (fun p hp => (hprime p hp).1) (fun p hp => (hprime p hp).2)
    (fun i => hVB (a i) (ha i).1) hVP hS hb ?_ ?_ ?_
  ·
    have hcnt : ((r + (m₀ + 1) * Fintype.card ι + h₀ : ℕ) : ℝ) ≤ 2 * L ^ (0.01 : ℝ) := by
      push_cast
      have : ((m₀ : ℝ) + 1) * Fintype.card ι ≤ 2 * (m₀ + 1) * |C₀| * T := by
        nlinarith
      linarith
    calc ((r + (m₀ + 1) * Fintype.card ι + h₀ : ℕ) : ℝ) * L ^ (0.46 : ℝ)
        ≤ 2 * L ^ (0.01 : ℝ) * L ^ (0.46 : ℝ) :=
          mul_le_mul_of_nonneg_right hcnt (Real.rpow_nonneg hL0.le _)
      _ = 2 * L ^ (0.47 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hL0]
          norm_num
  ·
    rw [Sieve.log_rpow_eq hL0]
    refine Real.exp_le_exp.2 (hrι.trans ?_)
    rw [logLog, hκ₁]
    nlinarith
  ·
    exact DivModel.meanSquare_numeric hL0 hT1 hB1 hrT hι hrι hh₀ge (by rw [hκ₂]) hK₂
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided.LowFreq
open Finset
noncomputable def addTwist (h : ℤ) (k w : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ))
noncomputable def twistMean (h : ℤ) (k : ℕ) : ℂ :=
  (k : ℂ)⁻¹ * ∑ a ∈ range k, addTwist h k a
theorem norm_addTwist (h: ℤ) (k w: ℕ): ‖addTwist h k w‖ = 1 := by
  rw [addTwist, Complex.norm_exp]
  simp
theorem addTwist_mod (h: ℤ) {k: ℕ} (hk: 0 < k) (w: ℕ) :
    addTwist h k w = addTwist h k (w % k) := by
  unfold addTwist
  have hw : (w : ℝ) = k * (w / k : ℕ) + (w % k : ℕ) := by
    exact_mod_cast (Nat.div_add_mod w k).symm
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have : (h * w / k : ℝ) = ((h * (w / k : ℕ) : ℤ) : ℝ) + h * (w % k : ℕ) / k := by
    rw [Int.cast_mul, Int.cast_natCast]
    nth_rewrite 1 [hw]
    field_simp
  rw [this, Complex.ofReal_add, mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * ((h * (w / k : ℕ) : ℤ) : ℝ)) = 1 := by
    rw [← Complex.exp_int_mul_two_pi_mul_I (h * (w / k : ℕ))]
    congr 1
    push_cast
    ring
  rw [h1, one_mul]
theorem eq_sum_Icc_sub {f: ℕ → ℂ} (hf0: f 0 = 0) (u: ℕ) :
    f u = ∑ m ∈ Icc 1 u, (f m - f (m - 1)) := by
  induction u with
  | zero => simp [hf0]
  | succ u ih => rw [sum_Icc_succ_top (by omega), ← ih, Nat.add_sub_cancel]; ring
theorem sum_filter_eq_sum_sub {f: ℕ → ℂ} (hf0: f 0 = 0) (N: ℕ) (p: ℕ → Prop)
    [DecidablePred p] :
    ∑ u ∈ (Icc 1 N).filter p, f u =
      ∑ m ∈ Icc 1 N, (f m - f (m - 1)) * #((Icc m N).filter p) := by
  rw [sum_congr rfl fun u _ => eq_sum_Icc_sub hf0 u]
  rw [sum_comm' (t' := Icc 1 N) (s' := fun m => (Icc m N).filter p)]
  · refine sum_congr rfl fun m _ => ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
  · intro u m
    simp only [mem_filter, mem_Icc]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      exact ⟨⟨⟨h5, h2⟩, h3⟩, h4, h5.trans h2⟩
    · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4, h5⟩
      exact ⟨⟨⟨h4.trans h1, h2⟩, h3⟩, h4, h1⟩
theorem norm_sum_modEq_sub_le {q: ℕ} (hq: 0 < q) (v N: ℕ) {f: ℕ → ℂ} (hf0: f 0 = 0) :
    ‖∑ u ∈ (Icc 1 N).filter (· ≡ v [MOD q]), f u - (1 / q : ℂ) * ∑ u ∈ Icc 1 N, f u‖ ≤
      ∑ m ∈ Icc 1 N, ‖f m - f (m - 1)‖ := by
  have hfull : ∑ u ∈ Icc 1 N, f u =
      ∑ m ∈ Icc 1 N, (f m - f (m - 1)) * ((N + 1 - m : ℕ) : ℂ) := by
    have := sum_filter_eq_sum_sub hf0 N (fun _ => True)
    rw [filter_true_of_mem fun _ _ => trivial] at this
    rw [this]
    refine sum_congr rfl fun m _ => ?_
    rw [filter_true_of_mem fun _ _ => trivial, Nat.card_Icc]
  rw [sum_filter_eq_sum_sub hf0, hfull, mul_sum, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m hm => ?_)
  obtain ⟨hm1, hmN⟩ := mem_Icc.1 hm
  have h := Sieve.abs_card_modEq_sub_le hq v hm1 (by omega : m ≤ N + 1)
  rw [show (f m - f (m - 1)) * (#((Icc m N).filter (· ≡ v [MOD q])) : ℂ) -
      1 / q * ((f m - f (m - 1)) * ((N + 1 - m : ℕ) : ℂ)) =
      (f m - f (m - 1)) * (((#((Icc m N).filter (· ≡ v [MOD q])) : ℝ) -
        ((N + 1 - m : ℕ) : ℝ) / q : ℝ) : ℂ) by push_cast; ring, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_right (norm_nonneg _) h
theorem exists_modEq_iff {m k: ℕ} (hmk: Nat.Coprime m k) (a: ℕ) :
    ∃ v, ∀ w, (m ∣ w ∧ w ≡ a [MOD k]) ↔ w ≡ v [MOD m * k] := by
  obtain ⟨v, hv₁, hv₂⟩ := Nat.chineseRemainder hmk 0 a
  refine ⟨v, fun w => ?_⟩
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hmk, ← Nat.modEq_zero_iff_dvd]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.trans hv₁.symm, h₂.trans hv₂.symm⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨h₁.trans hv₁, h₂.trans hv₂⟩
theorem norm_sum_dvd_twist_sub_le {m k: ℕ} (hm: 0 < m) (hk: 0 < k) (hmk: Nat.Coprime m k)
    (h : ℤ) (N : ℕ) {f : ℕ → ℂ} (hf0 : f 0 = 0) :
    ‖∑ w ∈ (Icc 1 N).filter (m ∣ ·), f w * addTwist h k w -
        twistMean h k * (∑ w ∈ Icc 1 N, f w) / m‖ ≤
      k * ∑ w ∈ Icc 1 N, ‖f w - f (w - 1)‖ := by
  have hsplit : ∑ w ∈ (Icc 1 N).filter (m ∣ ·), f w * addTwist h k w =
      ∑ a ∈ range k, addTwist h k a *
        ∑ w ∈ ((Icc 1 N).filter (m ∣ ·)).filter (fun w => w % k = a), f w := by
    rw [← sum_fiberwise_of_maps_to (g := (· % k)) (t := range k)
      (fun w _ => mem_range.2 (Nat.mod_lt w hk))]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun w hw => ?_
    rw [addTwist_mod h hk w, (mem_filter.1 hw).2, mul_comm]
  have hclass : ∀ a ∈ range k, ∃ v, ((Icc 1 N).filter (m ∣ ·)).filter (fun w => w % k = a) =
      (Icc 1 N).filter (· ≡ v [MOD m * k]) := by
    intro a ha
    obtain ⟨v, hv⟩ := exists_modEq_iff hmk a
    refine ⟨v, ?_⟩
    rw [filter_filter]
    refine filter_congr fun w _ => ?_
    rw [← hv]
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (mem_range.1 ha)]
  have hmain : twistMean h k * (∑ w ∈ Icc 1 N, f w) / m =
      ∑ a ∈ range k, addTwist h k a * ((1 / ((m * k : ℕ) : ℂ)) * ∑ w ∈ Icc 1 N, f w) := by
    rw [← sum_mul, twistMean]
    have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
    push_cast
    field_simp
  rw [hsplit, hmain, ← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ a ∈ range k, ‖addTwist h k a *
        ∑ w ∈ ((Icc 1 N).filter (m ∣ ·)).filter (fun w => w % k = a), f w -
          addTwist h k a * ((1 / ((m * k : ℕ) : ℂ)) * ∑ w ∈ Icc 1 N, f w)‖
      ≤ ∑ _a ∈ range k, ∑ w ∈ Icc 1 N, ‖f w - f (w - 1)‖ := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨v, hv⟩ := hclass a ha
        rw [← mul_sub, norm_mul, norm_addTwist, one_mul, hv]
        have := norm_sum_modEq_sub_le (Nat.mul_pos hm hk) v N hf0
        push_cast at this ⊢
        exact this
    _ = k * ∑ w ∈ Icc 1 N, ‖f w - f (w - 1)‖ := by
        rw [sum_const, card_range, nsmul_eq_mul]
theorem norm_cpow_sub_cpow_le {u v: ℝ} (hu: 0 < u) (huv: u ≤ v) (τ: ℝ) :
    ‖(v : ℂ) ^ ((τ : ℂ) * Complex.I) - (u : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
      |τ| * (v - u) / u := by
  have hv : 0 < v := hu.trans_le huv
  have hcpow : ∀ y : ℝ, 0 < y →
      (y : ℂ) ^ ((τ : ℂ) * Complex.I) = Complex.exp (Complex.I * ((τ * Real.log y : ℝ) : ℂ)) := by
    intro y hy
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'), ← Complex.ofReal_log hy.le]
    congr 1
    push_cast
    ring
  rw [hcpow v hv, hcpow u hu]
  have hsplit : Complex.exp (Complex.I * ((τ * Real.log v : ℝ) : ℂ)) -
      Complex.exp (Complex.I * ((τ * Real.log u : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((τ * Real.log u : ℝ) : ℂ)) *
        (Complex.exp (Complex.I * ((τ * Real.log v - τ * Real.log u : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [hsplit, norm_mul, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.I_re, Complex.ofReal_re, zero_mul, Complex.I_im,
    Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero, one_mul]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, ← mul_sub, abs_mul]
  have hlog : 0 ≤ Real.log v - Real.log u := by
    linarith [Real.log_le_log hu huv]
  have hlog' : Real.log v - Real.log u ≤ (v - u) / u := by
    rw [← Real.log_div hv.ne' hu.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hv hu)).trans_eq ?_
    field_simp
  rw [abs_of_nonneg hlog, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hlog' (abs_nonneg τ)
theorem sum_norm_sub_le {ψ₁: ℝ → ℂ} (hd: Differentiable ℝ ψ₁) {M₀ M₁: ℝ}
    (h₀ : ∀ y, ‖ψ₁ y‖ ≤ M₀) (h₁ : ∀ y, ‖deriv ψ₁ y‖ ≤ M₁) (hs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y)
    {Y : ℝ} (hY : 0 < Y) (τ : ℝ) (N : ℕ) :
    ∑ w ∈ Icc 1 N, ‖ψ₁ (w / Y) * (w : ℂ) ^ ((τ : ℂ) * Complex.I) -
        ψ₁ ((w - 1 : ℕ) / Y) * ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
      N * ((M₁ + |τ| * M₀) / Y) := by
  have hterm : ∀ w ∈ Icc 1 N, ‖ψ₁ (w / Y) * (w : ℂ) ^ ((τ : ℂ) * Complex.I) -
      ψ₁ ((w - 1 : ℕ) / Y) * ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
        (M₁ + |τ| * M₀) / Y := by
    intro w hw
    have hw1 := (mem_Icc.1 hw).1
    have hcast : ((w - 1 : ℕ) : ℝ) = w - 1 := by rw [Nat.cast_sub hw1, Nat.cast_one]
    have hw0 : (0 : ℝ) < w := by exact_mod_cast hw1
    have hsplit : ψ₁ (w / Y) * (w : ℂ) ^ ((τ : ℂ) * Complex.I) -
        ψ₁ ((w - 1 : ℕ) / Y) * ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I) =
        (ψ₁ (w / Y) - ψ₁ ((w - 1 : ℕ) / Y)) * (w : ℂ) ^ ((τ : ℂ) * Complex.I) +
          ψ₁ ((w - 1 : ℕ) / Y) * ((w : ℂ) ^ ((τ : ℂ) * Complex.I) -
            ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)) := by ring
    rw [hsplit]
    refine (norm_add_le _ _).trans ?_
    have hA : ‖(ψ₁ (w / Y) - ψ₁ ((w - 1 : ℕ) / Y)) * (w : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤
        M₁ / Y := by
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hw1]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
      have := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.univ) (fun y _ => hd y)
        (fun y _ => h₁ y) convex_univ (Set.mem_univ (((w - 1 : ℕ) : ℝ) / Y))
        (Set.mem_univ ((w : ℝ) / Y))
      refine this.trans_eq ?_
      rw [hcast, show (w : ℝ) / Y - (w - 1) / Y = 1 / Y by ring, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      ring
    have hB : ‖ψ₁ ((w - 1 : ℕ) / Y) * ((w : ℂ) ^ ((τ : ℂ) * Complex.I) -
        ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I))‖ ≤ |τ| * M₀ / Y := by
      by_cases h0 : ψ₁ ((w - 1 : ℕ) / Y) = 0
      · rw [h0, zero_mul, norm_zero]
        have := (norm_nonneg (ψ₁ 0)).trans (h₀ 0)
        positivity
      · have h1 := hs _ h0
        rw [le_div_iff₀ hY, one_mul] at h1
        have hu : (0 : ℝ) < ((w - 1 : ℕ) : ℝ) := hY.trans_le h1
        have hle : ((w - 1 : ℕ) : ℝ) ≤ w := by rw [hcast]; linarith
        rw [norm_mul]
        have hc := norm_cpow_sub_cpow_le hu hle τ
        rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at hc
        have hdiff : |τ| * ((w : ℝ) - ((w - 1 : ℕ) : ℝ)) / ((w - 1 : ℕ) : ℝ) ≤ |τ| / Y := by
          rw [hcast, sub_sub_cancel, mul_one, ← hcast]
          exact div_le_div_of_nonneg_left (abs_nonneg τ) hY h1
        calc ‖ψ₁ ((w - 1 : ℕ) / Y)‖ * ‖(w : ℂ) ^ ((τ : ℂ) * Complex.I) -
              ((w - 1 : ℕ) : ℂ) ^ ((τ : ℂ) * Complex.I)‖ ≤ M₀ * (|τ| / Y) :=
              mul_le_mul (h₀ _) (hc.trans hdiff) (norm_nonneg _)
                ((norm_nonneg (ψ₁ 0)).trans (h₀ 0))
          _ = |τ| * M₀ / Y := by ring
    calc _ ≤ M₁ / Y + |τ| * M₀ / Y := add_le_add hA hB
      _ = (M₁ + |τ| * M₀) / Y := by ring
  calc _ ≤ ∑ _w ∈ Icc 1 N, (M₁ + |τ| * M₀) / Y := sum_le_sum hterm
    _ = N * ((M₁ + |τ| * M₀) / Y) := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
end Erdos408.TwoSided.LowFreq
end

section
namespace Erdos408.TwoSided.LowFreq
open Finset
theorem sum_divisors_eq_sum_filter {A: ℕ → ℂ} {D: Finset ℕ} (hA: ∀ d, A d ≠ 0 → d ∈ D)
    {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, A d = ∑ d ∈ D, if d ∣ n then A d else 0 := by
  rw [← sum_filter]
  have h₁ : ∑ d ∈ n.divisors, A d = ∑ d ∈ n.divisors ∩ D, A d := by
    refine (sum_subset inter_subset_left fun d hd hd' => ?_).symm
    by_contra h
    exact hd' (mem_inter.2 ⟨hd, hA d h⟩)
  rw [h₁]
  congr 1
  ext d
  simp only [mem_inter, Nat.mem_divisors, mem_filter]
  tauto
theorem sum_dvd_eq {Φ H A: ℕ → ℂ} {D: Finset ℕ} (hA: ∀ d, A d ≠ 0 → d ∈ D) {m: ℕ}
    (hm : 0 < m) (hH : ∀ n, H (m * n) = H n) (Nw : ℕ) :
    ∑ w ∈ (Icc 1 Nw).filter (m ∣ ·), Φ w * H w =
      ∑ d ∈ D, A d * ∑ w ∈ (Icc 1 Nw).filter (m * d ∣ ·), Φ w +
        ∑ w ∈ (Icc 1 Nw).filter (m ∣ ·),
          Φ w * (H (w / m) - ∑ d ∈ (w / m).divisors, A d) := by
  have hw : ∀ w ∈ (Icc 1 Nw).filter (m ∣ ·), Φ w * H w =
      (∑ d ∈ D, A d * if m * d ∣ w then Φ w else 0) +
        Φ w * (H (w / m) - ∑ d ∈ (w / m).divisors, A d) := by
    intro w hw'
    obtain ⟨hw₁, hmw⟩ := mem_filter.1 hw'
    have hw0 : w ≠ 0 := by have := (mem_Icc.1 hw₁).1; omega
    have hq0 : w / m ≠ 0 := by
      intro h
      rw [Nat.div_eq_zero_iff_lt hm] at h
      exact hw0 (Nat.eq_zero_of_dvd_of_lt hmw h)
    have hHw : H w = H (w / m) := by rw [← hH (w / m), Nat.mul_div_cancel' hmw]
    rw [hHw, sum_divisors_eq_sum_filter hA hq0, mul_sub, mul_sum]
    have : ∀ d ∈ D, (Φ w * if d ∣ w / m then A d else 0) =
        A d * if m * d ∣ w then Φ w else 0 := by
      intro d _
      by_cases hd : m * d ∣ w
      · rw [ite_eq_left ((Nat.dvd_div_iff_mul_dvd hmw).2 hd), ite_eq_left hd]
        ring
      · rw [ite_eq_right fun h => hd ((Nat.dvd_div_iff_mul_dvd hmw).1 h), ite_eq_right hd]
        ring
    rw [sum_congr rfl this]
    ring
  rw [sum_congr rfl hw, sum_add_distrib, sum_comm]
  congr 1
  refine sum_congr rfl fun d _ => ?_
  rw [← mul_sum, ← sum_filter, filter_filter]
  congr 2
  refine filter_congr fun w _ => ?_
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨(Dvd.intro d rfl).trans h, h⟩
theorem norm_sum_mul_sub_model_le {Φ E: ℕ → ℂ} {M₀ Y CNN ρ: ℝ} (hM₀: 0 ≤ M₀)
    (hρ : 0 ≤ ρ) (hΦ : ∀ w, ‖Φ w‖ ≤ M₀) (hΦs : ∀ w : ℕ, Φ w ≠ 0 → Y < w) {m : ℕ}
    (hm : 0 < m) (hmY : (m : ℝ) ≤ Y)
    (hE : ∑ n ∈ Ioc ⌊Y / m⌋₊ ⌊2 * (Y / m)⌋₊, ‖E n‖ ^ 2 ≤ CNN * (Y / m) * ρ) :
    ‖∑ w ∈ (Icc 1 ⌊2 * Y⌋₊).filter (m ∣ ·), Φ w * E (w / m)‖ ≤
      M₀ * (Real.sqrt 2 * Real.sqrt CNN * (Y / m) * Real.sqrt ρ) := by
  set R := Y / m with hR
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hR1 : 1 ≤ R := by rw [hR, le_div_iff₀ hm', one_mul]; exact hmY
  set I := Ioc ⌊R⌋₊ ⌊2 * R⌋₊
  set F := ((Icc 1 ⌊2 * Y⌋₊).filter (m ∣ ·)).filter fun w : ℕ => Y < w
  have h1 : ‖∑ w ∈ (Icc 1 ⌊2 * Y⌋₊).filter (m ∣ ·), Φ w * E (w / m)‖ ≤
      M₀ * ∑ w ∈ F, ‖E (w / m)‖ := by
    refine (norm_sum_le _ _).trans ?_
    rw [mul_sum, show (∑ w ∈ F, M₀ * ‖E (w / m)‖) = ∑ w ∈ (Icc 1 ⌊2 * Y⌋₊).filter (m ∣ ·),
      if Y < w then M₀ * ‖E (w / m)‖ else 0 from sum_filter _ _]
    refine sum_le_sum fun w _ => ?_
    split_ifs with hw
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hΦ w) (norm_nonneg _)
    · have : Φ w = 0 := by
        by_contra h
        exact hw (hΦs w h)
      rw [this, zero_mul, norm_zero]
  have hinj : Set.InjOn (· / m) (F : Set ℕ) := by
    intro w₁ hw₁ w₂ hw₂ h
    have h₁ := (mem_filter.1 (mem_filter.1 hw₁).1).2
    have h₂ := (mem_filter.1 (mem_filter.1 hw₂).1).2
    simp only at h
    rw [← Nat.mul_div_cancel' h₁, ← Nat.mul_div_cancel' h₂, h]
  have himg : F.image (· / m) ⊆ I := by
    intro n hn
    obtain ⟨w, hw, rfl⟩ := mem_image.1 hn
    obtain ⟨⟨hw₁, hmw⟩, hYw⟩ := mem_filter.1 hw |>.imp_left mem_filter.1
    have hwN := (mem_Icc.1 hw₁).2
    have hcast : ((w / m : ℕ) : ℝ) = w / m := Nat.cast_div hmw hm'.ne'
    have hw2 : (w : ℝ) ≤ 2 * Y := (Nat.cast_le.2 hwN).trans (Nat.floor_le (by
      have : (0 : ℝ) ≤ m := hm'.le
      linarith))
    refine mem_Ioc.2 ⟨?_, ?_⟩
    · rw [← Nat.cast_lt (α := ℝ), hcast]
      refine (Nat.floor_le (by linarith)).trans_lt ?_
      rw [hR]
      exact div_lt_div_of_pos_right hYw hm'
    · refine Nat.le_floor ?_
      rw [hcast, hR, mul_div_assoc']
      exact div_le_div_of_nonneg_right hw2 hm'.le
  have h2 : ∑ w ∈ F, ‖E (w / m)‖ ≤ ∑ n ∈ I, ‖E n‖ := by
    rw [← sum_image (f := fun n => ‖E n‖) hinj]
    exact sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => norm_nonneg _
  have hcard : (#I : ℝ) ≤ 2 * R := by
    rw [Nat.card_Ioc]
    have h₁ := Nat.floor_le (show 0 ≤ 2 * R by linarith)
    have h₂ := Nat.lt_floor_add_one R
    rw [Nat.cast_sub (Nat.floor_le_floor (by linarith))]
    linarith
  have h3 : (∑ n ∈ I, ‖E n‖) ^ 2 ≤ 2 * R * (CNN * R * ρ) := by
    have := sum_mul_sq_le_sq_mul_sq I (fun _ => (1 : ℝ)) fun n => ‖E n‖
    simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at this
    refine this.trans ?_
    exact mul_le_mul hcard hE (sum_nonneg fun _ _ => by positivity) (by linarith)
  have h4 : ∑ n ∈ I, ‖E n‖ ≤ Real.sqrt 2 * Real.sqrt CNN * R * Real.sqrt ρ := by
    have hsq : Real.sqrt (2 * R * (CNN * R * ρ)) =
        Real.sqrt 2 * Real.sqrt CNN * R * Real.sqrt ρ := by
      rw [show 2 * R * (CNN * R * ρ) = CNN * (2 * (R ^ 2 * ρ)) by ring,
        Real.sqrt_mul' _ (by positivity), Real.sqrt_mul' _ (by positivity),
        Real.sqrt_mul' _ hρ, Real.sqrt_sq (by linarith)]
      ring
    rw [← hsq]
    exact Real.le_sqrt_of_sq_le h3
  calc _ ≤ M₀ * ∑ w ∈ F, ‖E (w / m)‖ := h1
    _ ≤ M₀ * ∑ n ∈ I, ‖E n‖ := mul_le_mul_of_nonneg_left h2 hM₀
    _ ≤ _ := mul_le_mul_of_nonneg_left h4 hM₀
theorem norm_sum_dvd_sub_le {G H A: ℕ → ℂ} {D: Finset ℕ} (hA: ∀ d, A d ≠ 0 → d ∈ D)
    (hD : ∀ d ∈ D, 0 < d) {M₀ Y CNN ρ : ℝ} (hM₀ : 0 ≤ M₀) (hρ : 0 ≤ ρ) {h : ℤ} {k : ℕ}
    (hk : 0 < k) (hG0 : G 0 = 0) (hΦ : ∀ w, ‖G w * LowFreq.addTwist h k w‖ ≤ M₀)
    (hΦs : ∀ w : ℕ, G w * LowFreq.addTwist h k w ≠ 0 → Y < w) {m : ℕ} (hm : 0 < m)
    (hmY : (m : ℝ) ≤ Y) (hH : ∀ n, H (m * n) = H n)
    (hcop : ∀ d ∈ D, A d ≠ 0 → Nat.Coprime (m * d) k)
    (hE : ∑ n ∈ Ioc ⌊Y / m⌋₊ ⌊2 * (Y / m)⌋₊, ‖H n - ∑ d ∈ n.divisors, A d‖ ^ 2 ≤
      CNN * (Y / m) * ρ) :
    ‖∑ w ∈ (Icc 1 ⌊2 * Y⌋₊).filter (m ∣ ·), G w * LowFreq.addTwist h k w * H w -
        twistMean h k * (∑ w ∈ Icc 1 ⌊2 * Y⌋₊, G w) * (∑ d ∈ D, A d / d) / m‖ ≤
      M₀ * (Real.sqrt 2 * Real.sqrt CNN * (Y / m) * Real.sqrt ρ) +
        (∑ d ∈ D, ‖A d‖) * (k * ∑ w ∈ Icc 1 ⌊2 * Y⌋₊, ‖G w - G (w - 1)‖) := by
  set Nw := ⌊2 * Y⌋₊
  set S := ∑ w ∈ Icc 1 Nw, G w
  set TV := ∑ w ∈ Icc 1 Nw, ‖G w - G (w - 1)‖
  rw [sum_dvd_eq (Φ := fun w => G w * addTwist h k w) hA hm hH Nw]
  have hmain : twistMean h k * S * (∑ d ∈ D, A d / d) / m =
      ∑ d ∈ D, A d * (twistMean h k * S / (m * d : ℕ)) := by
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun d hd => ?_
    have hd0 : (d : ℂ) ≠ 0 := by exact_mod_cast (hD d hd).ne'
    have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    push_cast
    field_simp
  rw [hmain, add_sub_right_comm, ← sum_sub_distrib]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add ?_ (norm_sum_mul_sub_model_le hM₀ hρ hΦ hΦs hm hmY hE)).trans_eq
    (add_comm _ _)
  ·
    refine (norm_sum_le _ _).trans ?_
    rw [sum_mul]
    refine sum_le_sum fun d hd => ?_
    rw [← mul_sub, norm_mul]
    by_cases hAd : A d = 0
    · rw [hAd, norm_zero, zero_mul, zero_mul]
    · refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have := norm_sum_dvd_twist_sub_le (Nat.mul_pos hm (hD d hd)) hk (hcop d hd hAd) h Nw
        hG0
      exact this
end Erdos408.TwoSided.LowFreq
end

section
namespace Erdos408.TwoSided.LowFreq
open Filter Finset
noncomputable def lowWeight (ψ₁ : ℝ → ℂ) (Y τ : ℝ) (w : ℕ) : ℂ :=
  ψ₁ (w / Y) * (w : ℂ) ^ ((τ : ℂ) * Complex.I)
noncomputable def marks (x q q₀ : ℝ) {r : ℕ} (a : Fin r → ℝ) {ι : Type} [Fintype ι]
    [DecidableEq ι] (P : ι → Finset ℕ) {J : ℕ} (C : ι → Finset (Fin J))
    (b : (ι → Fin (J + 1) → ℕ) → ℂ) (n : ℕ) : ℂ :=
  (markedWeight Finset.univ q (fun i => band x (a i)) n : ℂ) *
    markedListWeight P q₀ (unsharedSlots C) b n
noncomputable def progSum (ψ₁ : ℝ → ℂ) (Y τ : ℝ) (h : ℤ) (k : ℕ) (H : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ w ∈ (Icc 1 ⌊2 * Y⌋₊).filter (m ∣ ·), lowWeight ψ₁ Y τ w * addTwist h k w * H w
set_option maxHeartbeats 800000 in
theorem twistedPoly_eq (x q q₀: ℝ) {r d: ℕ} (a: Fin r → ℝ) (u v: Fin (d + 1) → ℝ)
    (Bc : (Fin d → ℕ) → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    {J : ℕ} (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ) {ψ₁ : ℝ → ℂ}
    (hψs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y) {Y : ℝ} (hY : 1 ≤ Y) (σ : ℝ) (h : ℤ) (k : ℕ) (t : ℝ) :
    twistedPoly Y (endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ) h k t =
      (Y : ℂ)⁻¹ * (∑ Q ∈ slotTuples x u v, (Bc (Fin.init Q) : ℂ) *
          progSum ψ₁ Y (σ + t) h k (marks x q q₀ a P C b) (∏ i, Q i) -
        (slotMean x u v Bc : ℂ) * progSum ψ₁ Y (σ + t) h k (marks x q q₀ a P C b) 1) := by
  unfold twistedPoly
  apply congrArg (fun z : ℂ => (Y : ℂ)⁻¹ * z)
  set Nw := ⌊2 * Y⌋₊
  set Φ : ℕ → ℂ := fun w => lowWeight ψ₁ Y (σ + t) w * addTwist h k w * marks x q q₀ a P C b w
  have hY0 : 0 < Y := by linarith
  have hext : ∑ w ∈ Icc ⌈Y⌉₊ Nw, endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w *
        Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
        (w : ℂ) ^ ((t : ℂ) * Complex.I) =
      ∑ w ∈ Icc 1 Nw, endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w *
        Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
        (w : ℂ) ^ ((t : ℂ) * Complex.I) := by
    refine sum_subset (Icc_subset_Icc_left (Nat.one_le_iff_ne_zero.2
      (Nat.ceil_pos.2 hY0).ne')) fun w hw hw' => ?_
    have hwY : (w : ℝ) < Y := by
      have : w < ⌈Y⌉₊ := by
        by_contra h'
        exact hw' (mem_Icc.2 ⟨not_lt.1 h', (mem_Icc.1 hw).2⟩)
      exact Nat.lt_ceil.1 this
    have hψ : ψ₁ (w / Y) = 0 := by
      by_contra h'
      have := hψs _ h'
      rw [le_div_iff₀ hY0, one_mul] at this
      linarith
    simp only [endpointCoeff, hψ, zero_mul, mul_zero]
  have hterm : ∀ w ∈ Icc 1 Nw, endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w *
        Complex.exp (2 * Real.pi * Complex.I * (h * w / k : ℝ)) *
        (w : ℂ) ^ ((t : ℂ) * Complex.I) =
      Φ w * ((slotCount x u v Bc w : ℂ) - (slotMean x u v Bc : ℂ)) := by
    intro w hw
    have hw0 : (w : ℂ) ≠ 0 := by
      have := (mem_Icc.1 hw).1
      exact_mod_cast (show w ≠ 0 by omega)
    simp only [Φ, endpointCoeff, centeredCore, lowWeight, addTwist, marks]
    rw [show (((σ + t : ℝ) : ℂ) * Complex.I) = (σ : ℂ) * Complex.I + (t : ℂ) * Complex.I by
      push_cast; ring, Complex.cpow_add _ _ hw0]
    push_cast
    ring
  rw [hext, sum_congr rfl hterm]
  simp only [mul_sub, sum_sub_distrib]
  apply congrArg₂ (fun v w : ℂ => v - w)
  ·
    have hf : ∀ w, (slotCount x u v Bc w : ℂ) =
        ∑ Q ∈ slotTuples x u v, if ∏ i, Q i ∣ w then (Bc (Fin.init Q) : ℂ) else 0 := by
      intro w
      rw [slotCount, ← sum_filter]
      push_cast
      rfl
    simp only [hf, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun Q _ => ?_
    rw [progSum, mul_sum, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    split_ifs <;> simp only [Φ, mul_zero, zero_mul] <;> exact mul_comm _ _
  · rw [progSum, filter_true_of_mem fun w _ => one_dvd w, mul_sum]
    exact sum_congr rfl fun w _ => mul_comm _ _
theorem norm_combine_le {d: ℕ} {Ts: Finset (Fin (d + 1) → ℕ)} {Bc: (Fin d → ℕ) → ℝ}
    (hBc : ∀ Q, |Bc Q| ≤ 1) (hl : ∀ Q ∈ Ts, 0 < ∏ i, Q i) {Pm : ℕ → ℂ} {Θ : ℂ}
    {α β Y : ℝ}
    (hΔ : ∀ Q ∈ Ts, ‖Pm (∏ i, Q i) - Θ / ((∏ i, Q i : ℕ) : ℂ)‖ ≤
      α * Y / (∏ i, Q i : ℕ) + β)
    (hΔ₁ : ‖Pm 1 - Θ‖ ≤ α * Y + β) :
    ‖∑ Q ∈ Ts, (Bc (Fin.init Q) : ℂ) * Pm (∏ i, Q i) -
        ((∑ Q ∈ Ts, Bc (Fin.init Q) / ∏ i, (Q i : ℝ) : ℝ) : ℂ) * Pm 1‖ ≤
      2 * α * Y * (∑ Q ∈ Ts, 1 / ∏ i, (Q i : ℝ)) +
        β * (#Ts + ∑ Q ∈ Ts, 1 / ∏ i, (Q i : ℝ)) := by
  set Sinv := ∑ Q ∈ Ts, 1 / ∏ i, (Q i : ℝ)
  set CB := ∑ Q ∈ Ts, Bc (Fin.init Q) / ∏ i, (Q i : ℝ)
  have hcast : ∀ Q : Fin (d + 1) → ℕ, ((∏ i, Q i : ℕ) : ℝ) = ∏ i, (Q i : ℝ) := fun Q => by
    push_cast; rfl
  have hCB : |CB| ≤ Sinv := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun Q hQ => ?_)
    have hpos : (0 : ℝ) < ∏ i, (Q i : ℝ) := by rw [← hcast]; exact_mod_cast hl Q hQ
    rw [abs_div, abs_of_pos hpos]
    exact div_le_div_of_nonneg_right (hBc _) hpos.le
  have hsplit : ∑ Q ∈ Ts, (Bc (Fin.init Q) : ℂ) * Pm (∏ i, Q i) - (CB : ℂ) * Pm 1 =
      ∑ Q ∈ Ts, (Bc (Fin.init Q) : ℂ) * (Pm (∏ i, Q i) - Θ / ((∏ i, Q i : ℕ) : ℂ)) -
        (CB : ℂ) * (Pm 1 - Θ) := by
    have : (CB : ℂ) * Θ = ∑ Q ∈ Ts, (Bc (Fin.init Q) : ℂ) * (Θ / ((∏ i, Q i : ℕ) : ℂ)) := by
      simp only [CB, Complex.ofReal_sum, sum_mul]
      refine sum_congr rfl fun Q _ => ?_
      push_cast
      ring
    simp only [mul_sub, sum_sub_distrib]
    rw [← this]
    ring
  rw [hsplit]
  refine (norm_sub_le _ _).trans ?_
  have h₁ : ‖∑ Q ∈ Ts, (Bc (Fin.init Q) : ℂ) * (Pm (∏ i, Q i) - Θ / ((∏ i, Q i : ℕ) : ℂ))‖ ≤
      α * Y * Sinv + β * #Ts := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ Q ∈ Ts, (α * Y * (1 / ∏ i, (Q i : ℝ)) + β) := by
          refine sum_le_sum fun Q hQ => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          have hb := hΔ Q hQ
          rw [hcast] at hb
          have hpos : (0 : ℝ) < ∏ i, (Q i : ℝ) := by rw [← hcast]; exact_mod_cast hl Q hQ
          calc |Bc (Fin.init Q)| * ‖Pm (∏ i, Q i) - Θ / ((∏ i, Q i : ℕ) : ℂ)‖
              ≤ 1 * (α * Y / ∏ i, (Q i : ℝ) + β) :=
                mul_le_mul (hBc _) hb (norm_nonneg _) zero_le_one
            _ = _ := by ring
      _ = α * Y * Sinv + β * #Ts := by
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_comm β]
  have h₂ : ‖(CB : ℂ) * (Pm 1 - Θ)‖ ≤ Sinv * (α * Y + β) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul hCB hΔ₁ (norm_nonneg _) ((abs_nonneg _).trans hCB)
  calc _ ≤ α * Y * Sinv + β * #Ts + Sinv * (α * Y + β) := add_le_add h₁ h₂
    _ = _ := by ring
theorem one_lt_of_ne_zero {ψ₁: ℝ → ℂ} (hc: Continuous ψ₁)
    (hs : ∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) {y : ℝ} (hy : ψ₁ y ≠ 0) : 1 < y := by
  have hsub : Set.Iio (1 : ℝ) ⊆ {y | ψ₁ y = 0} := by
    intro z hz
    by_contra h
    exact absurd (hs z h).1 (not_le.2 hz)
  have hcl : closure (Set.Iio (1 : ℝ)) ⊆ {y | ψ₁ y = 0} :=
    (IsClosed.closure_subset_iff (isClosed_eq hc continuous_const)).2 hsub
  rw [closure_Iio] at hcl
  have h1 : ψ₁ 1 = 0 := hcl (Set.mem_Iic.2 le_rfl)
  refine lt_of_le_of_ne (hs y hy).1 fun h => hy ?_
  rw [← h, h1]
theorem eventually_mul_log_rpow_le (K: ℝ) {a b: ℝ} (hab: a < b) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ a ≤ Real.log x ^ b := by
  filter_upwards [((tendsto_rpow_atTop (sub_pos.2 hab)).comp
      Real.tendsto_log_atTop).eventually_ge_atTop K,
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hK hL
  simp only [Function.comp_apply] at hK
  have : Real.log x ^ b = Real.log x ^ (b - a) * Real.log x ^ a := by
    rw [← Real.rpow_add hL]
    ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hL.le a)
theorem eventually_rpow_lt_exp_rpow (A: ℝ) {g: ℝ} (hg: 0 < g) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ A < Real.exp (Real.log x ^ g) := by
  have hexp := (tendsto_exp_div_rpow_atTop (A / g)).comp
    ((tendsto_rpow_atTop hg).comp Real.tendsto_log_atTop)
  filter_upwards [hexp.eventually_gt_atTop 1, Real.tendsto_log_atTop.eventually_ge_atTop 1]
    with x hx hL
  have hx' : 1 < Real.exp (Real.log x ^ g) / (Real.log x ^ g) ^ (A / g) := hx
  rw [← Real.rpow_mul (by linarith), mul_div_cancel₀ _ hg.ne'] at hx'
  rwa [one_lt_div (by positivity)] at hx'
theorem eventually_three_rpow_le {c: ℝ} (hc: 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      3 * Real.log x ^ (0.47 : ℝ) ≤ c / 2 * Real.log x / Real.log (Real.log x) ^ 20 := by
  filter_upwards [Sieve.eventually_mul_rpow_le_log_rpow 1 20 (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_log_rpow_le (6 / c) (show (0.47 : ℝ) < 1 / 2 by norm_num),
    Sieve.tendsto_logLog.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x hT20 h47 hT1 hL
  simp only [logLog, one_mul] at hT20 hT1
  set L := Real.log x
  set T := Real.log L
  have hT20' : T ^ 20 ≤ L ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast]
    exact_mod_cast hT20
  have hTpos : 0 < T ^ 20 := by positivity
  have hhalf : L / L ^ (1 / 2 : ℝ) = L ^ (1 / 2 : ℝ) := by
    rw [div_eq_iff (by positivity), ← Real.rpow_add hL]
    norm_num
  calc 3 * L ^ (0.47 : ℝ) = c / 2 * (6 / c * L ^ (0.47 : ℝ)) := by field_simp; ring
    _ ≤ c / 2 * L ^ (1 / 2 : ℝ) := by gcongr
    _ = c / 2 * L / L ^ (1 / 2 : ℝ) := by rw [mul_div_assoc, hhalf]
    _ ≤ c / 2 * L / T ^ 20 := div_le_div_of_nonneg_left (by positivity) hTpos hT20'
theorem eventually_mul_exp_le {c: ℝ} (hc: 0 < c) (K C: ℝ) :
    ∀ᶠ x : ℝ in atTop, K * Real.log x ^ C * Real.exp (2 * Real.log x ^ (0.47 : ℝ)) ≤
      Real.exp (c / 2 * Real.log x / Real.log (Real.log x) ^ 20) := by
  filter_upwards [eventually_three_rpow_le hc,
    Sieve.eventually_mul_rpow_le_log_rpow (Real.log (|K| + 1) + |C|) 1
      (show (0 : ℝ) < 0.47 by norm_num),
    Sieve.tendsto_logLog.eventually_ge_atTop 1, Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with x h3 hK hT1 hL
  simp only [logLog, Real.rpow_one] at hK hT1
  set L := Real.log x
  set T := Real.log L
  have hK1 : 0 < |K| + 1 := by positivity
  have hLC : K * L ^ C ≤ Real.exp (L ^ (0.47 : ℝ)) := by
    calc K * L ^ C ≤ (|K| + 1) * L ^ C :=
          mul_le_mul_of_nonneg_right (by linarith [le_abs_self K]) (by positivity)
      _ = Real.exp (Real.log (|K| + 1) + C * T) := by
          rw [Real.exp_add, Real.exp_log hK1, Real.rpow_def_of_pos hL, mul_comm C]
      _ ≤ Real.exp (L ^ (0.47 : ℝ)) := by
          refine Real.exp_le_exp.2 (le_trans ?_ hK)
          have : C * T ≤ |C| * T := mul_le_mul_of_nonneg_right (le_abs_self C) (by linarith)
          have h0 : 0 ≤ Real.log (|K| + 1) := Real.log_nonneg (by linarith [abs_nonneg K])
          nlinarith
  calc K * L ^ C * Real.exp (2 * L ^ (0.47 : ℝ))
      ≤ Real.exp (L ^ (0.47 : ℝ)) * Real.exp (2 * L ^ (0.47 : ℝ)) :=
        mul_le_mul_of_nonneg_right hLC (Real.exp_pos _).le
    _ = Real.exp (3 * L ^ (0.47 : ℝ)) := by rw [← Real.exp_add]; ring_nf
    _ ≤ _ := Real.exp_le_exp.2 h3
theorem eventually_log_le_rpow (c: ℝ) :
    ∀ᶠ x : ℝ in atTop,
      Real.log x ≤ x ^ (1 - c / Real.log (Real.log x) ^ 20) := by
  filter_upwards [Sieve.tendsto_logLog.eventually_ge_atTop (max 1 (2 * c)),
    Sieve.eventually_mul_rpow_le_log_rpow 2 1 one_pos,
    Real.tendsto_log_atTop.eventually_gt_atTop 0, eventually_gt_atTop 0] with x hT h2 hL hx
  simp only [logLog, Real.rpow_one] at hT h2
  set L := Real.log x
  set T := Real.log L
  have hT1 : 1 ≤ T := le_of_max_le_left hT
  have hT2 : 2 * c ≤ T := le_of_max_le_right hT
  have hT20 : T ≤ T ^ 20 := le_self_pow₀ hT1 (by norm_num)
  have hε : c / T ^ 20 ≤ 1 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  rw [Real.rpow_def_of_pos hx]
  calc L = Real.exp T := (Real.exp_log hL).symm
    _ ≤ Real.exp (L * (1 - c / T ^ 20)) := by
        refine Real.exp_le_exp.2 ?_
        nlinarith
end Erdos408.TwoSided.LowFreq
end

section
namespace Erdos408.TwoSided
open Filter
theorem exists_norm_lowFrequency_le (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ) (CN c: ℝ)
    (d : ℕ) (halo : 1 / 10 < alo) (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c) (Cm : ℝ)
    (M₁ : ℕ → ℝ) (B' C₈ : ℝ) (N : ℕ) (CNN : ℝ) :
    ∃ E₀ : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) →
        ∀ (J : ℕ) (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ),
        ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
          (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) →
          (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
        ∀ (Y σ : ℝ) (k : ℕ) (h : ℤ),
          x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y →
          Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)) →
          |σ| ≤ Real.log x ^ Cm → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
        ∀ A : ℕ → ℂ, DivisorModel x q q₀ a P (unsharedSlots C) b C₈ CNN N A →
        ∀ t : ℝ, |t| ≤ Real.log x ^ B' →
          ‖twistedPoly Y (endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ) h k t‖ ≤
            6 * M₁ 0 * Real.sqrt CNN * Real.log x ^ (-(N : ℝ) / 2) *
                (Real.log (Real.log x) + E₀) ^ (d + 1) +
              Real.exp (-(c / 2 * Real.log x / Real.log (Real.log x) ^ 20)) := by
  obtain ⟨E, -, hE⟩ := Sieve.abs_sum_inv_primes_sub_le
  refine ⟨E, ?_⟩
  set K : ℝ := 4 * (|M₁ 1| + 2 * |M₁ 0|) with hK
  set Cexp : ℝ := C₈ + Cm + (|Cm| + |B'|) with hCexp
  filter_upwards [eventually_ge_atTop 2, Real.tendsto_log_atTop.eventually_ge_atTop 1,
    OneSided.eventually_rpow_lt_of_mem_band (show (0 : ℝ) < alo by linarith) Cm,
    LowFreq.eventually_rpow_lt_exp_rpow Cm (show (0 : ℝ) < 0.27 by norm_num),
    OneSided.eventually_two_mul_rpow_lt (show (0 : ℝ) < 0.27 - ahi by linarith),
    LowFreq.eventually_three_rpow_le hc, LowFreq.eventually_log_le_rpow c,
    LowFreq.eventually_mul_exp_le hc K Cexp, eventually_logLog_add_pow_le E (d + 1),
    Sieve.tendsto_logLog.eventually_ge_atTop 1]
    with x hx2 hL1 hband hCm htwo h3 hLx hfin hTE hT1
  intro ι _ _ P big hadm r a u v Bc hin hsl hBc J C b ψ₁ hψ hψs hψd Y σ k h hY₁ hY₂ hσ hk₁
    hk₂ A hA t ht
  set L := Real.log x with hL
  set T := Real.log L with hT
  simp only [logLog] at hT1
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hL0 : 0 < L := by linarith
  have hY0 : 0 < Y := lt_of_lt_of_le (by positivity) hY₁
  have hxY : x ≤ Y := le_trans (le_mul_of_one_le_right hx0.le (Real.one_le_exp (by positivity)))
    hY₁
  have hY1 : 1 ≤ Y := hx1.trans hxY
  have hk0 : 0 < k := hk₁
  have hM0 : 0 ≤ M₁ 0 := (norm_nonneg _).trans (hψd 0 0)
  have hM1 : 0 ≤ M₁ 1 := (norm_nonneg _).trans (hψd 1 0)
  obtain ⟨hPd, -, -, -, -, hVP, hsmall, hbig, -⟩ := hadm
  obtain ⟨-, ha, -⟩ := hin
  obtain ⟨hAs, hAm, hAms⟩ := hA
  set ε := c / T ^ 20 with hε
  have hgroup : ∀ g, ∀ p ∈ P g, p.Prime ∧ Real.exp (L ^ (0.27 : ℝ)) ≤ p ∧
      (p : ℝ) ≤ Real.exp (L ^ (0.46 : ℝ)) := by
    intro g p hp
    have h27 : L ^ (0.27 : ℝ) ≤ L ^ (0.39 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h36 : L ^ (0.36 : ℝ) ≤ L ^ (0.46 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    by_cases hg : g ∈ big
    · obtain ⟨h₁, h₂, h₃⟩ := mem_primesIcc.1 (hbig g hg hp)
      exact ⟨h₁, (Real.exp_le_exp.2 h27).trans h₂, h₃⟩
    · obtain ⟨h₁, h₂, h₃⟩ := mem_primesIcc.1 (hsmall g hg hp)
      exact ⟨h₁, h₂, h₃.trans (Real.exp_le_exp.2 h36)⟩
  have h2746 : Real.exp (L ^ (0.27 : ℝ)) ≤ Real.exp (L ^ (0.46 : ℝ)) :=
    Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num))
  have hbandle : ∀ i, ∀ p ∈ band x (a i), (p : ℝ) ≤ Real.exp (L ^ (0.46 : ℝ)) := by
    intro i p hp
    have := Real.exp_lt_exp.2 (htwo (a i) 0.27 (by linarith [(ha i).2]))
    linarith [OneSided.le_exp_of_mem_band hp]
  have h46 : L ^ (0.46 : ℝ) < ε * L := by
    have h₁ : L ^ (0.46 : ℝ) ≤ L ^ (0.47 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
    have h₂ : 0 < L ^ (0.47 : ℝ) := by positivity
    have h₃ : ε * L = 2 * (c / 2 * L / T ^ 20) := by rw [hε]; ring
    have h₄ : 0 ≤ c / 2 * L / T ^ 20 := by positivity
    linarith
  have hslot : ∀ Q ∈ slotTuples x u v, ∀ i, (Q i).Prime ∧
      Real.exp (L ^ (0.46 : ℝ)) < Q i := by
    intro Q hQ i
    obtain ⟨⟨-, hp, hlt⟩, -⟩ := (Sieve.mem_slotTuples.1 hQ).imp_left fun h => h i
    refine ⟨hp, lt_of_lt_of_le ?_ hlt.le⟩
    calc Real.exp (L ^ (0.46 : ℝ)) < Real.exp (ε * L) := Real.exp_lt_exp.2 h46
      _ = x ^ ε := by rw [Real.rpow_def_of_pos hx0, mul_comm]
      _ ≤ x ^ u i := Real.rpow_le_rpow_of_exponent_le hx1 (hsl.1 i)
  have hnd : ∀ Q ∈ slotTuples x u v, ∀ p : ℕ, p.Prime →
      (p : ℝ) ≤ Real.exp (L ^ (0.46 : ℝ)) → ¬ p ∣ ∏ i, Q i := by
    intro Q hQ p hp hple hdvd
    obtain ⟨i, -, hi⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have := (Nat.prime_dvd_prime_iff_eq hp (hslot Q hQ i).1).1 hi
    rw [this] at hple
    linarith [(hslot Q hQ i).2]
  have hH : ∀ Q ∈ slotTuples x u v, ∀ n, LowFreq.marks x q q₀ a P C b ((∏ i, Q i) * n) =
      LowFreq.marks x q q₀ a P C b n := by
    intro Q hQ n
    have hiff : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ Real.exp (L ^ (0.46 : ℝ)) →
        (p ∣ (∏ i, Q i) * n ↔ p ∣ n) := fun p hp hple =>
      ⟨fun h => (hp.dvd_mul.1 h).resolve_left (hnd Q hQ p hp hple),
        fun h => dvd_mul_of_dvd_right h _⟩
    unfold LowFreq.marks
    rw [markedWeight_congr _ _ _ fun i _ p hp =>
        hiff p (TypeII.band_prime hp) (hbandle i p hp),
      markedListWeight_congr _ _ _ fun g p hp =>
        hiff p (hgroup g p hp).1 (hgroup g p hp).2.2]
  set X := ⌊Real.exp (2 * L ^ (0.47 : ℝ))⌋₊ with hX
  set D := Finset.Icc 1 X with hD
  have hAD : ∀ d, A d ≠ 0 → d ∈ D := by
    intro d hd
    obtain ⟨hsq, hle, -⟩ := hAs d hd
    exact Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hsq.ne_zero, Nat.le_floor hle⟩
  have hkp : ∀ p : ℕ, L ^ Cm < p → ¬ p ∣ k := by
    intro p hp hdvd
    have : (p : ℝ) ≤ k := by exact_mod_cast Nat.le_of_dvd hk0 hdvd
    linarith
  have hcop : ∀ m : ℕ, (∀ p : ℕ, p.Prime → p ∣ m → L ^ Cm < p) →
      ∀ d ∈ D, A d ≠ 0 → Nat.Coprime (m * d) k := by
    intro m hm d _ hd
    refine Nat.coprime_of_dvd fun p hp hpd => hkp p ?_
    rcases hp.dvd_mul.1 hpd with h' | h'
    · exact hm p hp h'
    · have hd0 : d ≠ 0 := (hAs d hd).1.ne_zero
      rcases (hAs d hd).2.2 p (Nat.mem_primeFactors.2 ⟨hp, h', hd0⟩) with hg | ⟨i, hi⟩
      · obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 hg
        linarith [hCm, (hgroup g p hg).2.1]
      · exact hband (a i) (ha i).1 p hi
  have hcopQ : ∀ Q ∈ slotTuples x u v, ∀ p : ℕ, p.Prime → p ∣ ∏ i, Q i → L ^ Cm < p := by
    intro Q hQ p hp hdvd
    by_contra hlt
    exact hnd Q hQ p hp (by linarith [not_lt.1 hlt, hCm]) hdvd
  set τ := σ + t with hτ
  set G := LowFreq.lowWeight ψ₁ Y τ with hG
  set H := LowFreq.marks x q q₀ a P C b with hHdef
  set Nw := ⌊2 * Y⌋₊ with hNw
  set ρ : ℝ := L ^ (-(N : ℝ)) with hρ
  set Θ := LowFreq.twistMean h k * (∑ w ∈ Finset.Icc 1 Nw, G w) * (∑ d ∈ D, A d / d) with hΘ
  set TV := ∑ w ∈ Finset.Icc 1 Nw, ‖G w - G (w - 1)‖ with hTV
  set α := M₁ 0 * (Real.sqrt 2 * Real.sqrt CNN * Real.sqrt ρ) with hα
  set β := (∑ d ∈ D, ‖A d‖) * (k * TV) with hβ
  have hψ1 := fun y => LowFreq.one_lt_of_ne_zero hψ.continuous hψs (y := y)
  have hG0 : G 0 = 0 := by
    have : ψ₁ 0 = 0 := by
      by_contra h'
      linarith [(hψs 0 h').1]
    simp [hG, LowFreq.lowWeight, this]
  have hΦ : ∀ w, ‖G w * LowFreq.addTwist h k w‖ ≤ M₁ 0 := by
    intro w
    rw [norm_mul, LowFreq.norm_addTwist, mul_one]
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · rw [hG0, norm_zero]; exact hM0
    · rw [hG, LowFreq.lowWeight, norm_mul, Complex.norm_natCast_cpow_of_pos hw]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
        Complex.I_im, mul_one, sub_self, Real.rpow_zero, mul_one]
      exact hψd 0 _
  have hΦs : ∀ w : ℕ, G w * LowFreq.addTwist h k w ≠ 0 → Y < w := by
    intro w hw
    have : ψ₁ (w / Y) ≠ 0 := by
      intro h0
      exact hw (by simp [hG, LowFreq.lowWeight, h0])
    have := hψ1 _ this
    rwa [lt_div_iff₀ hY0, one_mul] at this
  have hρ0 : 0 ≤ ρ := by positivity
  have hstep : ∀ m : ℕ, 0 < m → (m : ℝ) ≤ Y → (∀ n, H (m * n) = H n) →
      (∀ p : ℕ, p.Prime → p ∣ m → L ^ Cm < p) →
      ‖LowFreq.progSum ψ₁ Y τ h k H m - Θ / (m : ℂ)‖ ≤ α * Y / m + β := by
    intro m hm hmY hHm hmp
    have hR : 1 ≤ Y / m := by
      rw [le_div_iff₀ (by exact_mod_cast hm), one_mul]; exact hmY
    have := LowFreq.norm_sum_dvd_sub_le hAD (fun d hd => (Finset.mem_Icc.1 hd).1) hM0 hρ0 hk0
      hG0 hΦ hΦs hm hmY hHm (hcop m hmp) (hAms (Y / m) hR)
    refine this.trans_eq ?_
    rw [hα, hβ, hTV]
    ring
  rw [LowFreq.twistedPoly_eq x q q₀ a u v Bc P C b (fun y hy => (hψs y hy).1) hY1 σ h k t]
  set Ts := slotTuples x u v with hTs
  set Sinv := ∑ Q ∈ Ts, 1 / ∏ i, (Q i : ℝ) with hSinv
  have hε0 : 0 ≤ ε := by positivity
  have hv1 : ∑ i, v i ≤ 1 := by
    have := hsl.2
    simp only [logLog] at this
    linarith
  have hlpos : ∀ Q ∈ Ts, 0 < ∏ i, Q i := fun Q hQ =>
    Finset.prod_pos fun i _ => (hslot Q hQ i).1.pos
  have hlY : ∀ Q ∈ Ts, ((∏ i, Q i : ℕ) : ℝ) ≤ Y := by
    intro Q hQ
    have := Sieve.prod_le_of_mem_slotTuples hx0 hQ
    push_cast
    calc ∏ i, (Q i : ℝ) ≤ x ^ ∑ i, v i := this
      _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 hv1
      _ = x := Real.rpow_one x
      _ ≤ Y := hxY
  have hΔ : ∀ Q ∈ Ts, ‖LowFreq.progSum ψ₁ Y τ h k H (∏ i, Q i) - Θ / ((∏ i, Q i : ℕ) : ℂ)‖ ≤
      α * Y / (∏ i, Q i : ℕ) + β := fun Q hQ =>
    hstep _ (hlpos Q hQ) (hlY Q hQ) (hH Q hQ) (hcopQ Q hQ)
  have hΔ₁ : ‖LowFreq.progSum ψ₁ Y τ h k H 1 - Θ‖ ≤ α * Y + β := by
    have := hstep 1 one_pos (by simpa using hY1) (fun n => by rw [one_mul])
      fun p hp hd => absurd (Nat.le_of_dvd one_pos hd) (by have := hp.two_le; omega)
    simpa using this
  have hcomb := LowFreq.norm_combine_le hBc hlpos hΔ hΔ₁
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hY0.le]
  refine (mul_le_mul_of_nonneg_left hcomb (inv_nonneg.2 hY0.le)).trans ?_
  have hSinv0 : 0 ≤ Sinv := Finset.sum_nonneg fun Q _ => by positivity
  have hSinvT : Sinv ≤ (T + E) ^ (d + 1) := by
    refine (Sieve.sum_inv_slotTuples_le (by linarith) hv1).trans ?_
    exact pow_le_pow_left₀ (Finset.sum_nonneg fun p _ => by positivity)
      (Sieve.sum_inv_primes_le_logLog hE hx2 le_rfl) _
  have hcard : (Ts.card : ℝ) ≤ x ^ (1 - ε) :=
    (Sieve.card_slotTuples_le hx0 u v).trans (Real.rpow_le_rpow_of_exponent_le hx1 hsl.2)
  have hβ0 : 0 ≤ β := by positivity
  have hα0 : 0 ≤ α := by positivity
  have hsplit : Y⁻¹ * (2 * α * Y * Sinv + β * (Ts.card + Sinv)) =
      2 * α * Sinv + β * ((Ts.card + Sinv) / Y) := by
    field_simp
  rw [hsplit]
  refine add_le_add ?_ ?_
  ·
    have hsqρ : Real.sqrt ρ = L ^ (-(N : ℝ) / 2) := by
      rw [hρ, Real.sqrt_eq_rpow, ← Real.rpow_mul hL0.le]
      ring_nf
    have hsq2 : Real.sqrt 2 ≤ 3 := by
      rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by norm_num)
    rw [hα, hsqρ]
    have h0 : 0 ≤ M₁ 0 * Real.sqrt CNN * L ^ (-(N : ℝ) / 2) := by positivity
    calc 2 * (M₁ 0 * (Real.sqrt 2 * Real.sqrt CNN * L ^ (-(N : ℝ) / 2))) * Sinv
        = 2 * Real.sqrt 2 * (M₁ 0 * Real.sqrt CNN * L ^ (-(N : ℝ) / 2)) * Sinv := by ring
      _ ≤ 6 * (M₁ 0 * Real.sqrt CNN * L ^ (-(N : ℝ) / 2)) * (T + E) ^ (d + 1) := by
          gcongr
          linarith
      _ = _ := by ring
  ·
    have hX0 : (0 : ℝ) < Real.exp (2 * L ^ (0.47 : ℝ)) := Real.exp_pos _
    have hAsum : ∑ d ∈ D, ‖A d‖ ≤ Real.exp (2 * L ^ (0.47 : ℝ)) * L ^ C₈ := by
      calc ∑ d ∈ D, ‖A d‖ ≤ ∑ d ∈ D, Real.exp (2 * L ^ (0.47 : ℝ)) * (‖A d‖ / d) := by
            refine Finset.sum_le_sum fun d hd => ?_
            obtain ⟨hd1, hdX⟩ := Finset.mem_Icc.1 hd
            have hd0 : (0 : ℝ) < d := by exact_mod_cast hd1
            have hdle : (d : ℝ) ≤ Real.exp (2 * L ^ (0.47 : ℝ)) :=
              (Nat.cast_le.2 hdX).trans (Nat.floor_le hX0.le)
            rw [mul_div_assoc', le_div_iff₀ hd0]
            exact (mul_le_mul_of_nonneg_left hdle (norm_nonneg (A d))).trans_eq (mul_comm _ _)
        _ = Real.exp (2 * L ^ (0.47 : ℝ)) * ∑ d ∈ D, ‖A d‖ / d := by rw [Finset.mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hAm hX0.le
    have hderiv : ∀ y, ‖deriv ψ₁ y‖ ≤ M₁ 1 := fun y => by
      have := hψd 1 y
      rwa [iteratedDeriv_one] at this
    have hval : ∀ y, ‖ψ₁ y‖ ≤ M₁ 0 := fun y => by
      have := hψd 0 y
      rwa [iteratedDeriv_zero] at this
    have hTVle : TV ≤ 2 * (M₁ 1 + |τ| * M₁ 0) := by
      have := LowFreq.sum_norm_sub_le (hψ.differentiable (by simp)) hval hderiv
        (fun y hy => (hψs y hy).1) hY0 τ Nw
      have hNw : (Nw : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
      have hS0 : 0 ≤ (M₁ 1 + |τ| * M₁ 0) / Y := by positivity
      calc TV ≤ Nw * ((M₁ 1 + |τ| * M₁ 0) / Y) := this
        _ ≤ 2 * Y * ((M₁ 1 + |τ| * M₁ 0) / Y) := mul_le_mul_of_nonneg_right hNw hS0
        _ = 2 * (M₁ 1 + |τ| * M₁ 0) := by field_simp
    set Lp := L ^ (|Cm| + |B'|) with hLp
    have hLp1 : 1 ≤ Lp := Real.one_le_rpow hL1 (by positivity)
    have hτle : |τ| ≤ 2 * Lp := by
      have h₁ : L ^ Cm ≤ Lp := Real.rpow_le_rpow_of_exponent_le hL1 (by
        linarith [le_abs_self Cm, abs_nonneg B'])
      have h₂ : L ^ B' ≤ Lp := Real.rpow_le_rpow_of_exponent_le hL1 (by
        linarith [le_abs_self B', abs_nonneg Cm])
      calc |τ| ≤ |σ| + |t| := abs_add_le σ t
        _ ≤ 2 * Lp := by linarith only [hσ, ht, h₁, h₂]
    have hM' : M₁ 1 + |τ| * M₁ 0 ≤ (|M₁ 1| + 2 * |M₁ 0|) * Lp := by
      rw [abs_of_nonneg hM0, abs_of_nonneg hM1]
      have h₁ : M₁ 1 ≤ M₁ 1 * Lp := le_mul_of_one_le_right hM1 hLp1
      have h₂ : |τ| * M₁ 0 ≤ 2 * Lp * M₁ 0 := mul_le_mul_of_nonneg_right hτle hM0
      calc M₁ 1 + |τ| * M₁ 0 ≤ M₁ 1 * Lp + 2 * Lp * M₁ 0 := add_le_add h₁ h₂
        _ = (M₁ 1 + 2 * M₁ 0) * Lp := by ring
    have hβle : β ≤ Real.exp (2 * L ^ (0.47 : ℝ)) * L ^ C₈ *
        (L ^ Cm * (2 * ((|M₁ 1| + 2 * |M₁ 0|) * Lp))) := by
      rw [hβ]
      refine mul_le_mul hAsum (mul_le_mul hk₂ (hTVle.trans
        (mul_le_mul_of_nonneg_left hM' (by norm_num))) (by positivity) (by positivity))
        (by positivity) (by positivity)
    have hrest : (Ts.card + Sinv) / Y ≤ 2 * Real.exp (-(ε * L)) := by
      have h₁ : (Ts.card : ℝ) + Sinv ≤ 2 * x ^ (1 - ε) := by
        rw [two_mul]
        exact add_le_add hcard ((hSinvT.trans hTE.2).trans hLx)
      have h₂ : x ^ (1 - ε) / x = Real.exp (-(ε * L)) := by
        rw [Real.rpow_def_of_pos hx0, div_eq_iff hx0.ne']
        conv_rhs => rw [← Real.exp_log hx0]
        rw [← Real.exp_add, hL]
        ring_nf
      calc (Ts.card + Sinv) / Y ≤ 2 * x ^ (1 - ε) / x :=
            div_le_div₀ (by positivity) h₁ hx0 hxY
        _ = 2 * Real.exp (-(ε * L)) := by rw [mul_div_assoc, h₂]
    have hεL : ε * L = 2 * (c / 2 * L / T ^ 20) := by rw [hε]; ring
    have hfin' : K * L ^ Cexp * Real.exp (2 * L ^ (0.47 : ℝ)) ≤
        Real.exp (c / 2 * L / T ^ 20) := hfin
    have hKL : Real.exp (2 * L ^ (0.47 : ℝ)) * L ^ C₈ *
        (L ^ Cm * (2 * ((|M₁ 1| + 2 * |M₁ 0|) * Lp))) * (2 * Real.exp (-(ε * L))) =
        K * L ^ Cexp * Real.exp (2 * L ^ (0.47 : ℝ)) * Real.exp (-(ε * L)) := by
      rw [hK, hCexp, Real.rpow_add hL0, Real.rpow_add hL0]
      ring
    calc β * ((Ts.card + Sinv) / Y)
        ≤ Real.exp (2 * L ^ (0.47 : ℝ)) * L ^ C₈ *
            (L ^ Cm * (2 * ((|M₁ 1| + 2 * |M₁ 0|) * Lp))) * (2 * Real.exp (-(ε * L))) :=
          mul_le_mul hβle hrest (div_nonneg (add_nonneg (Nat.cast_nonneg _) hSinv0) hY0.le)
            (hβ0.trans hβle)
      _ = K * L ^ Cexp * Real.exp (2 * L ^ (0.47 : ℝ)) * Real.exp (-(ε * L)) := hKL
      _ ≤ Real.exp (c / 2 * L / T ^ 20) * Real.exp (-(ε * L)) :=
          mul_le_mul_of_nonneg_right hfin' (Real.exp_pos (-(ε * L))).le
      _ = Real.exp (-(c / 2 * L / T ^ 20)) := by
          rw [← Real.exp_add, hεL]
          ring_nf
theorem exists_integral_lowFrequency_le (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ)
    (CN c : ℝ) (d : ℕ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1)
    (hvlo : 0 < vlo) (halo : 1 / 10 < alo) (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c)
    (m₀ : ℕ) (Cm A₀ : ℝ) (M₁ : ℕ → ℝ) (B' : ℝ) :
    ∃ CL : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big →
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) →
        ∀ (J : ℕ) (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ),
          (∀ g, (C g).card ≤ m₀) → (∀ p, ‖b p‖ ≤ 1) →
        ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
          (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) →
          (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
        ∀ (Y σ : ℝ) (k : ℕ) (h : ℤ),
          x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y →
          Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)) →
          |σ| ≤ Real.log x ^ Cm → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
          ∫ t in -(Real.log x ^ B')..(Real.log x ^ B'),
              ‖twistedPoly Y (endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ) h k t‖ ^ 2 ≤
            CL * Real.log x ^ (-A₀) := by
  obtain ⟨C₈, hE1⟩ := exists_divisorModel q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN hq hq₁ hq₀ hq₀₁ hvlo
    halo hahi m₀
  set N : ℕ := ⌈A₀ + B' + 2⌉₊ with hN
  obtain ⟨CNN, hE1x⟩ := hE1 N
  obtain ⟨E₀, hE2⟩ := exists_norm_lowFrequency_le q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c d halo hal
    hahi hc Cm M₁ B' C₈ N CNN
  set K : ℝ := 6 * |M₁ 0| * Real.sqrt CNN + 1 with hK
  refine ⟨2 * K ^ 2, ?_⟩
  filter_upwards [hE1x, hE2, eventually_logLog_add_pow_le E₀ (d + 1),
    eventually_exp_neg_margin_le (half_pos hc) ((A₀ + B') / 2),
    Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hE1x hE2 hT hmar hL
  intro ι _ _ P big hadm r a u v Bc hin hsl hBc J C b hC hb ψ₁ hψ hψs hψd Y σ k h hY₁ hY₂ hσ
    hk₁ hk₂
  set L := Real.log x with hLdef
  have hL0 : 0 < L := by linarith
  obtain ⟨Amod, hmod⟩ := hE1x P big hadm r a hin (J + 1) (unsharedSlots C) b
    (fun g => by rw [card_unsharedSlots]; exact Nat.add_le_add_right (hC g) 1) hb
  set D : ℝ := (A₀ + B') / 2 with hD
  have hND : -(N : ℝ) / 2 + 1 ≤ -D := by
    have := Nat.le_ceil (A₀ + B' + 2)
    rw [← hN] at this
    rw [hD]
    linarith
  have hpt : ∀ t : ℝ, |t| ≤ L ^ B' →
      ‖twistedPoly Y (endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ) h k t‖ ≤ K * L ^ (-D) := by
    intro t ht
    refine (hE2 P big hadm r a u v Bc hin hsl hBc J C b ψ₁ hψ hψs hψd Y σ k h hY₁ hY₂ hσ hk₁
      hk₂ Amod hmod t ht).trans ?_
    have hmar' : Real.exp (-(c / 2 * L / Real.log L ^ 20)) ≤ L ^ (-D) := hmar
    have hM : 6 * M₁ 0 * Real.sqrt CNN ≤ 6 * |M₁ 0| * Real.sqrt CNN := by
      gcongr
      exact le_abs_self _
    have hpow : L ^ (-(N : ℝ) / 2) * (Real.log L + E₀) ^ (d + 1) ≤ L ^ (-D) := by
      calc L ^ (-(N : ℝ) / 2) * (Real.log L + E₀) ^ (d + 1) ≤ L ^ (-(N : ℝ) / 2) * L :=
            mul_le_mul_of_nonneg_left hT.2 (by positivity)
        _ = L ^ (-(N : ℝ) / 2 + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]
        _ ≤ L ^ (-D) := Real.rpow_le_rpow_of_exponent_le hL hND
    have hT0 : 0 ≤ (Real.log L + E₀) ^ (d + 1) := pow_nonneg hT.1 _
    calc 6 * M₁ 0 * Real.sqrt CNN * L ^ (-(N : ℝ) / 2) * (Real.log L + E₀) ^ (d + 1) +
          Real.exp (-(c / 2 * L / Real.log L ^ 20))
        ≤ 6 * |M₁ 0| * Real.sqrt CNN * (L ^ (-(N : ℝ) / 2) * (Real.log L + E₀) ^ (d + 1)) +
            L ^ (-D) := by
          rw [← mul_assoc]
          gcongr
      _ ≤ 6 * |M₁ 0| * Real.sqrt CNN * L ^ (-D) + L ^ (-D) := by gcongr
      _ = K * L ^ (-D) := by rw [hK]; ring
  have hK0 : 0 ≤ K := by positivity
  have hLB : 0 ≤ L ^ B' := by positivity
  calc ∫ t in -(L ^ B')..(L ^ B'),
        ‖twistedPoly Y (endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ) h k t‖ ^ 2
      ≤ ‖∫ t in -(L ^ B')..(L ^ B'),
          ‖twistedPoly Y (endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ) h k t‖ ^ 2‖ :=
        Real.le_norm_self _
    _ ≤ (K * L ^ (-D)) ^ 2 * |L ^ B' - -(L ^ B')| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => ?_
        rw [Real.norm_of_nonneg (by positivity)]
        have ht' : |t| ≤ L ^ B' := by
          rw [Set.uIoc_of_le (by linarith)] at ht
          exact abs_le.2 ⟨ht.1.le, ht.2⟩
        exact pow_le_pow_left₀ (norm_nonneg _) (hpt t ht') 2
    _ = 2 * K ^ 2 * ((L ^ (-D)) ^ 2 * L ^ B') := by
        rw [abs_of_nonneg (by linarith)]
        ring
    _ = 2 * K ^ 2 * L ^ (-A₀) := by
        congr 1
        rw [← Real.rpow_two, ← Real.rpow_mul hL0.le, ← Real.rpow_add hL0, hD]
        congr 1
        ring
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided
open Filter
noncomputable def sparePrimes (x : ℝ) {d : ℕ} (u v : Fin (d + 1) → ℝ) : Finset ℕ :=
  (Finset.Iic ⌊x ^ v (Fin.last d)⌋₊).filter fun p : ℕ => p.Prime ∧ x ^ u (Fin.last d) < p
noncomputable def weightedSlotCount (x : ℝ) {d : ℕ} (u v : Fin (d + 1) → ℝ)
    (Bc : (Fin d → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ Q ∈ (Fintype.piFinset fun i : Fin d =>
      (Finset.Iic ⌊x ^ v i.castSucc⌋₊).filter fun p : ℕ => p.Prime ∧ x ^ u i.castSucc < p) with
      ∏ i, Q i ∣ n,
    Bc Q
noncomputable def tupleCoeff (x q q₀ : ℝ) {r d : ℕ} (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ)
    (Bc : (Fin d → ℕ) → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    {J : ℕ} (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ) (gs : ι)
    (ψ₁ : ℝ → ℂ) (Y σ : ℝ) (w : ℕ) : ℂ :=
  ψ₁ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * (((harmonicMass (P gs))⁻¹ : ℝ) : ℂ) *
    ∑ ps ∈ (P gs).filter (· ∣ w), ∑ pl ∈ (sparePrimes x u v).filter (· ∣ w / ps),
      ((markedWeight Finset.univ q (fun i => band x (a i)) (w / ps / pl) *
          weightedSlotCount x u v Bc (w / ps / pl) : ℝ) : ℂ) *
        markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b (w / ps / pl)
noncomputable def constCoeff (x q q₀ : ℝ) {r d : ℕ} (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ)
    (Bc : (Fin d → ℕ) → ℝ) {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ)
    {J : ℕ} (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ) (gs : ι)
    (ψ₁ : ℝ → ℂ) (Y σ : ℝ) (w : ℕ) : ℂ :=
  ψ₁ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) *
    ((slotMean x u v Bc / harmonicMass (P gs) : ℝ) : ℂ) *
    ∑ ps ∈ (P gs).filter (· ∣ w),
      (markedWeight Finset.univ q (fun i => band x (a i)) (w / ps) : ℂ) *
        markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b (w / ps)
theorem slotCount_eq_sum_sparePrimes {x: ℝ} (hx: 0 ≤ x) {d: ℕ} (u v: Fin (d + 1) → ℝ)
    (Bc : (Fin d → ℕ) → ℝ) {w : ℕ}
    (hsq : ∀ p : ℕ, p.Prime → (∃ i, x ^ u i < p ∧ (p : ℝ) ≤ x ^ v i) → ¬ p ^ 2 ∣ w) :
    slotCount x u v Bc w =
      ∑ pl ∈ (sparePrimes x u v).filter (· ∣ w), weightedSlotCount x u v Bc (w / pl) := by
  set s : Fin (d + 1) → Finset ℕ := fun i =>
    (Finset.Iic ⌊x ^ v i⌋₊).filter fun p : ℕ => p.Prime ∧ x ^ u i < p with hs
  have hinj : ∀ Q ∈ Fintype.piFinset s, ∏ i, Q i ∣ w → Function.Injective Q := by
    intro Q hQ hdvd i i' hii'
    by_contra hne
    have hQi := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hQ i)
    refine hsq (Q i) hQi.2.1 ⟨i, hQi.2.2,
      (Nat.le_floor_iff (Real.rpow_nonneg hx _)).1 (Finset.mem_Iic.1 hQi.1)⟩ ?_
    have hpair : Q i * Q i' ∣ ∏ k, Q k := by
      rw [← Finset.prod_pair hne]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    rw [pow_two]
    nth_rewrite 2 [hii']
    exact hpair.trans hdvd
  have hall : (slotTuples x u v).filter (fun Q => ∏ i, Q i ∣ w) =
      (Fintype.piFinset s).filter (fun Q => ∏ i, Q i ∣ w) := by
    ext Q
    simp only [slotTuples, Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hinj Q h.1 h.2⟩, h.2⟩⟩
  have hR : ∑ pl ∈ (sparePrimes x u v).filter (· ∣ w), weightedSlotCount x u v Bc (w / pl) =
      ∑ y ∈ s (Fin.last d) ×ˢ Fintype.piFinset (Fin.init s),
        if y.1 ∣ w ∧ ∏ i, y.2 i ∣ w / y.1 then Bc y.2 else 0 := by
    rw [Finset.sum_product, sparePrimes, Finset.sum_filter]
    refine Finset.sum_congr rfl fun pl _ => ?_
    unfold weightedSlotCount
    rw [Finset.sum_filter]
    split_ifs with h
    · exact Finset.sum_congr rfl fun Q _ => by simp only [h, true_and]
    · exact (Finset.sum_eq_zero fun Q _ => by simp only [h, false_and, ite_false]).symm
  unfold slotCount
  rw [hR, hall, Finset.sum_filter]
  refine Finset.sum_nbij' (fun Q => (Q (Fin.last d), Fin.init Q))
    (fun y => Fin.snoc y.2 y.1) ?_ ?_ ?_ ?_ ?_
  · intro Q hQ
    exact Finset.mem_product.2 (Fin.mem_piFinset_iff_last_init.1 hQ)
  · intro y hy
    rw [Finset.mem_product] at hy
    rw [Fin.mem_piFinset_iff_last_init, Fin.snoc_last, Fin.init_snoc]
    exact hy
  · intro Q _
    exact Fin.snoc_init_self Q
  · intro y _
    simp only [Fin.snoc_last, Fin.init_snoc]
  · intro Q _
    rw [Fin.prod_univ_castSucc]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · have hl : Q (Fin.last d) ∣ w := (dvd_mul_left _ _).trans h
      refine ⟨hl, (Nat.dvd_div_iff_mul_dvd hl).2 ?_⟩
      rw [mul_comm]
      exact h
    · rw [mul_comm]
      exact (Nat.dvd_div_iff_mul_dvd h.1).1 h.2
theorem abs_weightedSlotCount_le {x ε: ℝ} (hx: 1 < x) (hε: 0 < ε) {d: ℕ}
    {u v : Fin (d + 1) → ℝ} (hu : ∀ i, ε ≤ u i) {Bc : (Fin d → ℕ) → ℝ}
    (hB : ∀ Q, |Bc Q| ≤ 1) {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ x ^ 2) :
    |weightedSlotCount x u v Bc n| ≤ (2 / ε) ^ d := by
  set F := n.primeFactors.filter fun p : ℕ => x ^ ε < (p : ℝ)
  set T := Fintype.piFinset fun i : Fin d =>
    (Finset.Iic ⌊x ^ v i.castSucc⌋₊).filter fun p : ℕ => p.Prime ∧ x ^ u i.castSucc < p
  have hsub : T.filter (fun Q => ∏ i, Q i ∣ n) ⊆ Fintype.piFinset fun _ => F := by
    intro Q hQ
    obtain ⟨hQ, hdvd⟩ := Finset.mem_filter.1 hQ
    rw [Fintype.mem_piFinset] at hQ ⊢
    intro i
    obtain ⟨-, hp, hlt⟩ := Finset.mem_filter.1 (hQ i)
    exact Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp,
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).trans hdvd, hn.ne'⟩,
      lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx.le (hu i.castSucc)) hlt⟩
  calc |weightedSlotCount x u v Bc n| ≤ ∑ Q ∈ T.filter (fun Q => ∏ i, Q i ∣ n), |Bc Q| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ Q ∈ T.filter (fun Q => ∏ i, Q i ∣ n), (1 : ℝ) := Finset.sum_le_sum fun _ _ => hB _
    _ ≤ (Fintype.piFinset fun _ : Fin d => F).card := by
        rw [Finset.sum_const, nsmul_one]
        exact_mod_cast Finset.card_le_card hsub
    _ = (F.card : ℝ) ^ d := by rw [Fintype.card_piFinset]; simp
    _ ≤ (2 / ε) ^ d :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (Sieve.card_primeFactors_gt_le hx hε hn hnx) _
theorem eventually_endpointCoeff_eq_tuple_sub_const (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ)
    (K₀ : ℕ) (CN c : ℝ) (d : ℕ) (hahi : ahi < 1 / 5) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big → ∀ gs ∉ big,
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v →
        ∀ (J : ℕ) (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ),
          (∀ g ∉ big, C g = ∅) → (∀ p p', (∀ g ∈ big, p g = p' g) → b p = b p') →
        ∀ (ψ₁ : ℝ → ℂ) (Y σ : ℝ) (w : ℕ), 1 ≤ w →
          (∀ p ∈ P gs, ¬ p ^ 2 ∣ w) →
          (∀ p : ℕ, p.Prime → (∃ i, x ^ u i < p ∧ (p : ℝ) ≤ x ^ v i) → ¬ p ^ 2 ∣ w) →
          endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w =
            tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ w -
              constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ w := by
  filter_upwards [FactorAux.eventually_scales hahi hc, eventually_gt_atTop 0] with x hsc hx
  obtain ⟨hL, -, hband, hslot⟩ := hsc
  intro ι _ _ P big hadm gs hgs r a u v Bc hin hsl J C b hC hb ψ₁ Y σ w hw hsqP hsqQ
  obtain ⟨hPr, hbs, hbandr, hslotr⟩ :=
    FactorAux.scales_of_admissible hx hL hband hslot hadm hin hsl
  set S := unsharedSlots C with hSdef
  set S' := Function.update S gs ∅ with hS'def
  set Fs := (P gs).filter (· ∣ w) with hFs
  set Fl := (sparePrimes x u v).filter (· ∣ w) with hFl
  have hSgs : S gs = {Fin.last J} := by
    rw [hSdef, unsharedSlots, hC gs hgs, Finset.map_empty]
    rfl
  have hpl : ∀ pl ∈ Fl, pl.Prime ∧ Real.exp (Real.log x ^ (0.46 : ℝ)) < pl ∧ pl ∣ w := by
    intro pl hpl
    obtain ⟨hpl, hdvd⟩ := Finset.mem_filter.1 hpl
    obtain ⟨-, hp, hlt⟩ := Finset.mem_filter.1 hpl
    exact ⟨hp, (hslotr (Fin.last d)).trans hlt, hdvd⟩
  have hps : ∀ ps ∈ Fs, ps.Prime ∧ Real.exp (Real.log x ^ (0.27 : ℝ)) ≤ ps ∧
      (ps : ℝ) ≤ Real.exp (Real.log x ^ (0.46 : ℝ)) ∧ ps ∣ w := by
    intro ps hps
    obtain ⟨hpsP, hdvd⟩ := Finset.mem_filter.1 hps
    exact ⟨(hPr gs ps hpsP).1, hbs gs hgs ps hpsP, (hPr gs ps hpsP).2, hdvd⟩
  have hne : ∀ {p p' : ℕ}, (p : ℝ) < p' → p ≠ p' := fun h h' => by
    rw [h'] at h
    exact lt_irrefl _ h
  have hbandp : ∀ i, ∀ p ∈ band x (a i), p.Prime := fun i p hp =>
    (Finset.mem_filter.1 hp).2
  have hW₁ : ∀ ps ∈ Fs, markedWeight Finset.univ q (fun i => band x (a i)) (w / ps) =
      markedWeight Finset.univ q (fun i => band x (a i)) w := by
    intro ps hps'
    obtain ⟨hpsp, hps27, -, hdvd⟩ := hps ps hps'
    refine markedWeight_congr _ _ _ fun i _ p hp => ?_
    exact FactorAux.dvd_div_iff_of_coprime hdvd (FactorAux.coprime_of_prime_ne (hbandp i p hp)
      hpsp (hne ((hbandr i p hp).trans_le hps27)))
  have hplps : ∀ ps ∈ Fs, ∀ pl ∈ Fl, pl ∣ w / ps := by
    intro ps hps' pl hpl'
    obtain ⟨hpsp, -, hps46, hdvd⟩ := hps ps hps'
    obtain ⟨hplp, hpl46, hpldvd⟩ := hpl pl hpl'
    exact (FactorAux.dvd_div_iff_of_coprime hdvd (FactorAux.coprime_of_prime_ne hplp hpsp
      (hne (hps46.trans_lt hpl46)).symm)).2 hpldvd
  have hW₂ : ∀ ps ∈ Fs, ∀ pl ∈ Fl,
      markedWeight Finset.univ q (fun i => band x (a i)) (w / ps / pl) =
        markedWeight Finset.univ q (fun i => band x (a i)) w := by
    intro ps hps' pl hpl'
    obtain ⟨hplp, hpl46, -⟩ := hpl pl hpl'
    rw [← hW₁ ps hps']
    refine markedWeight_congr _ _ _ fun i _ p hp => ?_
    refine FactorAux.dvd_div_iff_of_coprime (hplps ps hps' pl hpl')
      (FactorAux.coprime_of_prime_ne (hbandp i p hp) hplp (hne ?_))
    calc (p : ℝ) < Real.exp (Real.log x ^ (0.27 : ℝ)) := hbandr i p hp
      _ ≤ Real.exp (Real.log x ^ (0.46 : ℝ)) :=
        Real.exp_le_exp.2 (Real.rpow_le_rpow_of_exponent_le hL.le (by norm_num))
      _ < pl := hpl46
  have hM : ∀ ps ∈ Fs, ∀ pl ∈ Fl,
      markedListWeight P q₀ S' b (w / ps / pl) = markedListWeight P q₀ S' b (w / ps) := by
    intro ps hps' pl hpl'
    obtain ⟨hplp, hpl46, -⟩ := hpl pl hpl'
    refine markedListWeight_congr _ _ _ fun g p hp => ?_
    exact FactorAux.dvd_div_iff_of_coprime (hplps ps hps' pl hpl')
      (FactorAux.coprime_of_prime_ne (hPr g p hp).1 hplp (hne ((hPr g p hp).2.trans_lt hpl46)))
  have hA : ∀ ps ∈ Fs, ∀ pl ∈ Fl,
      weightedSlotCount x u v Bc (w / ps / pl) = weightedSlotCount x u v Bc (w / pl) := by
    intro ps hps' pl hpl'
    obtain ⟨hpsp, -, hps46, hdvd⟩ := hps ps hps'
    obtain ⟨hplp, hpl46, hpldvd⟩ := hpl pl hpl'
    have hpsl : ps ∣ w / pl := (FactorAux.dvd_div_iff_of_coprime hpldvd
      (FactorAux.coprime_of_prime_ne hpsp hplp (hne (hps46.trans_lt hpl46)))).2 hdvd
    rw [Nat.div_div_eq_div_mul, mul_comm, ← Nat.div_div_eq_div_mul]
    unfold weightedSlotCount
    refine Finset.sum_congr (Finset.filter_congr fun Q hQ => ?_) fun _ _ => rfl
    refine FactorAux.dvd_div_iff_of_coprime hpsl (Nat.Coprime.prod_left fun i _ => ?_)
    obtain ⟨-, hQp, hQlt⟩ := Finset.mem_filter.1 (Fintype.mem_piFinset.1 hQ i)
    exact FactorAux.coprime_of_prime_ne hQp hpsp
      (hne (hps46.trans_lt ((hslotr i.castSucc).trans hQlt))).symm
  have hFl' : ∀ ps ∈ Fs, (sparePrimes x u v).filter (· ∣ w / ps) = Fl := by
    intro ps hps'
    obtain ⟨hpsp, -, hps46, hdvd⟩ := hps ps hps'
    refine Finset.filter_congr fun pl hpl' => ?_
    obtain ⟨-, hplp, hlt⟩ := Finset.mem_filter.1 hpl'
    exact FactorAux.dvd_div_iff_of_coprime hdvd (FactorAux.coprime_of_prime_ne hplp hpsp
      (hne (hps46.trans_lt ((hslotr (Fin.last d)).trans hlt))).symm)
  have hE3 := FactorAux.markedListWeight_eq_removal (fun g p hp => (hPr g p hp).1) hadm.1 q₀
    S b gs (Fin.last J) hSgs (fun p p' h => hb p p' fun g hg => h g fun h' => hgs (h' ▸ hg))
    hsqP
  have hE5 := slotCount_eq_sum_sparePrimes hx.le u v Bc hsqQ
  have htup : tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ w =
      ψ₁ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) * (((harmonicMass (P gs))⁻¹ : ℝ) : ℂ) *
        ((∑ ps ∈ Fs, markedListWeight P q₀ S' b (w / ps)) *
          ∑ pl ∈ Fl, ((markedWeight Finset.univ q (fun i => band x (a i)) w *
            weightedSlotCount x u v Bc (w / pl) : ℝ) : ℂ)) := by
    rw [Finset.sum_mul_sum]
    unfold tupleCoeff
    refine congrArg _ (Finset.sum_congr rfl fun ps hps' => ?_)
    rw [hFl' ps hps']
    refine Finset.sum_congr rfl fun pl hpl' => ?_
    rw [hW₂ ps hps' pl hpl', hA ps hps' pl hpl', hM ps hps' pl hpl', mul_comm]
  have hcon : constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ w =
      ψ₁ (w / Y) * (w : ℂ) ^ ((σ : ℂ) * Complex.I) *
        ((slotMean x u v Bc / harmonicMass (P gs) : ℝ) : ℂ) *
        ((markedWeight Finset.univ q (fun i => band x (a i)) w : ℝ) *
          ∑ ps ∈ Fs, markedListWeight P q₀ S' b (w / ps)) := by
    rw [Finset.mul_sum]
    unfold constCoeff
    exact congrArg _ (Finset.sum_congr rfl fun ps hps' => by rw [hW₁ ps hps'])
  rw [htup, hcon]
  unfold endpointCoeff centeredCore
  rw [hE3, hE5, mul_sub, Finset.mul_sum]
  push_cast
  ring
theorem exists_integral_removal_le (q q₀ c₀ C₀ vlo vhi alo ahi: ℝ) (K₀: ℕ) (CN c: ℝ)
    (d : ℕ) (hq : 0 < q) (hq₁ : q < 1) (hq₀ : 0 < q₀) (hq₀₁ : q₀ < 1) (hvlo : 0 < vlo)
    (halo : 1 / 10 < alo) (hal : alo ≤ ahi) (hahi : ahi < 1 / 5) (hc : 0 < c) (m₀ : ℕ)
    (Cm : ℝ) (M₁ : ℕ → ℝ) :
    ∃ CR : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (P : ι → Finset ℕ) (big : Finset ι),
        GroupAdmissible c₀ C₀ vlo vhi x P big → ∀ gs ∉ big,
        ∀ (r : ℕ) (a : Fin r → ℝ) (u v : Fin (d + 1) → ℝ) (Bc : (Fin d → ℕ) → ℝ),
          InertAdmissible K₀ CN alo ahi x a → AdmissibleSlots c x u v → (∀ Q, |Bc Q| ≤ 1) →
        ∀ (J : ℕ) (C : ι → Finset (Fin J)) (b : (ι → Fin (J + 1) → ℕ) → ℂ),
          (∀ g, (C g).card ≤ m₀) → (∀ g ∉ big, C g = ∅) → (∀ p, ‖b p‖ ≤ 1) →
          (∀ p p', (∀ g ∈ big, p g = p' g) → b p = b p') →
        ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
          (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) →
          (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
        ∀ (Y σ : ℝ) (k : ℕ) (h : ℤ),
          x * Real.exp (Real.log x ^ (0.38 : ℝ)) ≤ Y →
          Y ≤ x * Real.exp (Real.log x ^ (0.47 : ℝ)) →
          |σ| ≤ Real.log x ^ Cm → 1 ≤ k → (k : ℝ) ≤ Real.log x ^ Cm →
          ∫ t in -(x * Real.log x ^ (Cm + 2))..(x * Real.log x ^ (Cm + 2)),
              ‖twistedPoly Y (fun w => endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ w -
                  tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ w +
                  constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ w) h k t‖ ^ 2 ≤
            Real.log x ^ CR * (Real.exp (-Real.log x ^ (0.27 : ℝ)) +
              Real.exp (-(c * Real.log x / Real.log (Real.log x) ^ 20))) := by
  obtain ⟨K, hK1, hKW⟩ := exists_norm_markedListWeight_le_pow hq₀ hq₀₁ hvlo m₀
  set a₁ := |Real.log (2 / (1 - q))| with ha₁
  set a₂ := |2 * C₀ * Real.log K| with ha₂
  set D : ℝ := (M₁ 0 * (2 + 2 / vlo)) ^ 2 * 4 ^ (6 * (d + 2)) with hD
  set E : ℝ := ((6 * (d + 2) : ℕ) : ℝ) + 2 * a₁ + 2 * a₂ + 1 with hE
  refine ⟨|Cm| + 3 + E, ?_⟩
  filter_upwards [eventually_endpointCoeff_eq_tuple_sub_const q q₀ c₀ C₀ vlo vhi alo ahi K₀ CN c
      d hahi hc, FactorAux.eventually_scales hahi hc,
    OneSided.eventually_harmonicMass_band halo.le, FactorAux.eventually_inert_le K₀ CN,
    FactorAux.eventually_slot_ratio_le hc, FactorAux.eventually_two_exp_le,
    Real.tendsto_log_atTop.eventually_ge_atTop D,
    Real.tendsto_log_atTop.eventually_ge_atTop (100 * max vhi 2), eventually_gt_atTop 1]
    with x hid hsc hVb hr hslr hexp hDL hvL hx
  intro ι _ _ P big hadm gs hgs r a u v Bc hin hsl hBc J C b hC hCb hb hbb ψ₁ hψ hψs hψd Y σ k
    h hY₁ hY₂ hσ hk₁ hk₂
  obtain ⟨hL, hT, -, -⟩ := hsc
  set L := Real.log x with hLdef
  set T := Real.log L with hTdef
  have hL0 : 0 < L := by linarith
  have hx0 : 0 < x := by linarith
  set ε := c / T ^ 20 with hεdef
  have hε : 0 < ε := by positivity
  have hu : ∀ i, ε ≤ u i := fun i => by
    have := hsl.1 i
    unfold logLog at this
    exact this
  have hv1 : ∑ i, v i ≤ 1 := by
    have := hsl.2
    unfold logLog at this
    linarith
  have hxY : x ≤ Y :=
    le_trans (le_mul_of_one_le_right hx0.le (Real.one_le_exp (by positivity))) hY₁
  have hY1 : 1 ≤ Y := by linarith
  have hY0 : 0 < Y := by linarith
  have h2Y : 2 * Y ≤ x ^ 2 := by
    calc 2 * Y ≤ 2 * (x * Real.exp (L ^ (0.47 : ℝ))) := by linarith
      _ = x * (2 * Real.exp (L ^ (0.47 : ℝ))) := by ring
      _ ≤ x * x := mul_le_mul_of_nonneg_left hexp hx0.le
      _ = x ^ 2 := (sq x).symm
  set N := ⌊2 * Y⌋₊ with hNdef
  have hN : (N : ℝ) ≤ 2 * Y := Nat.floor_le (by linarith)
  have hN1 : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  set Λ : ℝ := (4 * L) ^ (d + 2) with hΛ
  have h4L : 1 ≤ 4 * L := by linarith
  have hΛ1 : 1 ≤ Λ := one_le_pow₀ h4L
  have hpowΛ : ∀ y : ℝ, 0 ≤ y → y ≤ 4 * L → ∀ n ≤ d + 2, y ^ n ≤ Λ := fun y hy hyL n hn =>
    (pow_le_pow_left₀ hy hyL n).trans (pow_le_pow_right₀ h4L hn)
  have hratio : 2 / ε ≤ 4 * L := by linarith
  have hM0 : 0 ≤ M₁ 0 := (norm_nonneg _).trans (hψd 0 0)
  have hψb : ∀ y, ‖ψ₁ y‖ ≤ M₁ 0 := fun y => by simpa using hψd 0 y
  have hcpow : ∀ w : ℕ, 0 < w → ‖(w : ℂ) ^ ((σ : ℂ) * Complex.I)‖ = 1 := by
    intro w hw
    rw [Complex.norm_natCast_cpow_of_pos hw]
    simp
  have hW : ∀ n, 0 ≤ markedWeight Finset.univ q (fun i => band x (a i)) n ∧
      markedWeight Finset.univ q (fun i => band x (a i)) n ≤ L ^ a₁ := by
    intro n
    obtain ⟨h₀, h₁⟩ := markedWeight_bands_le hq hq₁ a
      (fun i => (hVb (a i) (hin.2.1 i).1).1) n
    refine ⟨h₀, h₁.trans ?_⟩
    have hK : 1 ≤ 2 / (1 - q) := by rw [le_div_iff₀ (by linarith)]; linarith
    calc (2 / (1 - q)) ^ r ≤ L ^ (1 * Real.log (2 / (1 - q))) :=
          pow_le_rpow_mul_log hK hL0 (by rw [one_mul]; linarith [hin.1])
      _ ≤ L ^ a₁ :=
          Real.rpow_le_rpow_of_exponent_le hL.le (by rw [one_mul]; exact le_abs_self _)
  have hcardι : (Fintype.card ι : ℝ) ≤ 2 * C₀ * T := by
    have h₁ := hadm.2.2.1
    have h₂ := hadm.2.2.2.2.1
    have : Fintype.card ι = (Finset.univ \ big).card + big.card := by
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
    rw [this]
    push_cast
    linarith
  have hMW : ∀ S : ι → Finset (Fin (J + 1)), (∀ g, (S g).card ≤ m₀ + 1) →
      ∀ n, ‖markedListWeight P q₀ S b n‖ ≤ L ^ a₂ := by
    intro S hS n
    refine (hKW P (fun g => (hadm.2.2.2.2.2.1 g).1) (J + 1) S b hS hb n).trans ?_
    calc K ^ Fintype.card ι ≤ L ^ (2 * C₀ * Real.log K) :=
          pow_le_rpow_mul_log hK1 hL0 hcardι
      _ ≤ L ^ a₂ := Real.rpow_le_rpow_of_exponent_le hL.le (le_abs_self _)
  have hS : ∀ g, (unsharedSlots C g).card ≤ m₀ + 1 := fun g => by
    rw [card_unsharedSlots]; exact Nat.add_le_add_right (hC g) 1
  have hS' : ∀ g, (Function.update (unsharedSlots C) gs ∅ g).card ≤ m₀ + 1 := by
    intro g
    rcases eq_or_ne g gs with rfl | hg
    · rw [Function.update_self, Finset.card_empty]
      exact Nat.zero_le _
    · rw [Function.update_of_ne hg]
      exact hS g
  have hf : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x ^ 2 → |slotCount x u v Bc n| ≤ Λ := fun n hn hnx =>
    (Sieve.abs_slotCount_le hx hε hu hBc hn hnx).trans
      (hpowΛ _ (by positivity) hratio _ (by omega))
  have hA : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x ^ 2 → |weightedSlotCount x u v Bc n| ≤ Λ :=
    fun n hn hnx => (abs_weightedSlotCount_le hx hε hu hBc hn hnx).trans
      (hpowΛ _ (by positivity) hratio _ (by omega))
  have hCB : |slotMean x u v Bc| ≤ Λ :=
    (FactorAux.abs_slotMean_le hx hv1 hBc).trans
      (hpowΛ _ (by linarith) (by linarith) _ (by omega))
  have hω : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x ^ 2 → (n.primeFactors.card : ℝ) ≤ Λ :=
    fun n hn hnx => (FactorAux.card_primeFactors_le_four_mul_log hx hn hnx).trans
      (by simpa using hpowΛ (4 * L) (by linarith) le_rfl 1 (by omega))
  have hPpr : ∀ p ∈ P gs, p.Prime := fun p hp =>
    (mem_primesIcc.1 (hadm.2.2.2.2.2.2.1 gs hgs hp)).1
  have hFs : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x ^ 2 → (((P gs).filter (· ∣ n)).card : ℝ) ≤ Λ := by
    intro n hn hnx
    refine le_trans ?_ (hω n hn hnx)
    exact_mod_cast Finset.card_le_card fun p hp => Nat.mem_primeFactors.2
      ⟨hPpr p (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2, hn.ne'⟩
  have hspare : ∀ p ∈ sparePrimes x u v, p.Prime := fun p hp => by
    unfold sparePrimes at hp
    exact (Finset.mem_filter.1 hp).2.1
  have hFl : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ x ^ 2 →
      (((sparePrimes x u v).filter (· ∣ n)).card : ℝ) ≤ Λ := by
    intro n hn hnx
    refine le_trans ?_ (hω n hn hnx)
    exact_mod_cast Finset.card_le_card fun p hp => Nat.mem_primeFactors.2
      ⟨hspare p (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2, hn.ne'⟩
  have hV : vlo ≤ harmonicMass (P gs) := (hadm.2.2.2.2.2.1 gs).1
  have hV0 : 0 < harmonicMass (P gs) := hvlo.trans_le hV
  have hVinv : (harmonicMass (P gs))⁻¹ ≤ vlo⁻¹ := inv_anti₀ hvlo hV
  set U := endpointCoeff x q q₀ a u v Bc P C b ψ₁ Y σ with hUdef
  set Ut := tupleCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ with hUtdef
  set Uc := constCoeff x q q₀ a u v Bc P C b gs ψ₁ Y σ with hUcdef
  set Z : ℝ := M₁ 0 * L ^ a₁ * L ^ a₂ with hZ
  have hZ0 : 0 ≤ Z := by positivity
  set B₀ : ℝ := Z * ((2 + 2 / vlo) * Λ ^ 3) with hB₀
  have hcoef : ∀ w : ℕ, 1 ≤ w → (w : ℝ) ≤ x ^ 2 → ‖U w - Ut w + Uc w‖ ≤ B₀ := by
    intro w hw hwx
    have hw0 : 0 < w := hw
    have hLa₁ : 0 ≤ L ^ a₁ := by positivity
    have hLa₂ : 0 ≤ L ^ a₂ := by positivity
    have hU : ‖U w‖ ≤ Z * (2 * Λ) := by
      rw [hUdef]
      unfold endpointCoeff
      rw [norm_mul, norm_mul, norm_mul, hcpow w hw0, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      have hcc : |centeredCore x q a u v Bc w| ≤ L ^ a₁ * (2 * Λ) := by
        unfold centeredCore
        rw [abs_mul, abs_of_nonneg (hW w).1]
        refine mul_le_mul (hW w).2 ?_ (abs_nonneg _) hLa₁
        calc |slotCount x u v Bc w - slotMean x u v Bc|
            ≤ |slotCount x u v Bc w| + |slotMean x u v Bc| := abs_sub _ _
          _ ≤ Λ + Λ := add_le_add (hf w hw0 hwx) hCB
          _ = 2 * Λ := by ring
      calc ‖ψ₁ (w / Y)‖ * |centeredCore x q a u v Bc w| *
            ‖markedListWeight P q₀ (unsharedSlots C) b w‖
          ≤ M₁ 0 * (L ^ a₁ * (2 * Λ)) * L ^ a₂ :=
            mul_le_mul (mul_le_mul (hψb _) hcc (abs_nonneg _) hM0) (hMW _ hS w)
              (norm_nonneg _) (by positivity)
        _ = Z * (2 * Λ) := by rw [hZ]; ring
    have hUt : ‖Ut w‖ ≤ Z * (vlo⁻¹ * Λ ^ 3) := by
      rw [hUtdef]
      unfold tupleCoeff
      rw [norm_mul, norm_mul, norm_mul, hcpow w hw0, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.2 hV0.le)]
      have hsum : ‖∑ ps ∈ (P gs).filter (· ∣ w), ∑ pl ∈ (sparePrimes x u v).filter (· ∣ w / ps),
          ((markedWeight Finset.univ q (fun i => band x (a i)) (w / ps / pl) *
              weightedSlotCount x u v Bc (w / ps / pl) : ℝ) : ℂ) *
            markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b (w / ps / pl)‖ ≤
          Λ * (Λ * (L ^ a₁ * Λ * L ^ a₂)) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (Λ * (L ^ a₁ * Λ * L ^ a₂)) fun ps hps => ?_).trans
          ?_
        · obtain ⟨hpsP, hpsd⟩ := Finset.mem_filter.1 hps
          have hps0 : 0 < w / ps := Nat.div_pos (Nat.le_of_dvd hw0 hpsd) (hPpr ps hpsP).pos
          have hpsx : ((w / ps : ℕ) : ℝ) ≤ x ^ 2 :=
            (Nat.cast_le.2 (Nat.div_le_self _ _)).trans hwx
          refine (norm_sum_le _ _).trans ?_
          refine (Finset.sum_le_card_nsmul _ _ (L ^ a₁ * Λ * L ^ a₂) fun pl hpl => ?_).trans ?_
          · obtain ⟨hplS, hpld⟩ := Finset.mem_filter.1 hpl
            have hplp : pl.Prime := hspare pl hplS
            have hpl0 : 0 < w / ps / pl := Nat.div_pos (Nat.le_of_dvd hps0 hpld) hplp.pos
            have hplx : ((w / ps / pl : ℕ) : ℝ) ≤ x ^ 2 :=
              (Nat.cast_le.2 (Nat.div_le_self _ _)).trans hpsx
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hW _).1]
            exact mul_le_mul (mul_le_mul (hW _).2 (hA _ hpl0 hplx) (abs_nonneg _) hLa₁)
              (hMW _ hS' _) (norm_nonneg _) (by positivity)
          · rw [nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (hFl _ hps0 hpsx) (by positivity)
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hFs w hw0 hwx) (by positivity)
      calc ‖ψ₁ (w / Y)‖ * (harmonicMass (P gs))⁻¹ * ‖_‖
          ≤ M₁ 0 * vlo⁻¹ * (Λ * (Λ * (L ^ a₁ * Λ * L ^ a₂))) :=
            mul_le_mul (mul_le_mul (hψb _) hVinv (inv_nonneg.2 hV0.le) hM0) hsum
              (norm_nonneg _) (by positivity)
        _ = Z * (vlo⁻¹ * Λ ^ 3) := by rw [hZ]; ring
    have hUc : ‖Uc w‖ ≤ Z * (vlo⁻¹ * Λ ^ 2) := by
      rw [hUcdef]
      unfold constCoeff
      rw [norm_mul, norm_mul, norm_mul, hcpow w hw0, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_div, abs_of_pos hV0]
      have hsum : ‖∑ ps ∈ (P gs).filter (· ∣ w),
          (markedWeight Finset.univ q (fun i => band x (a i)) (w / ps) : ℂ) *
            markedListWeight P q₀ (Function.update (unsharedSlots C) gs ∅) b (w / ps)‖ ≤
          Λ * (L ^ a₁ * L ^ a₂) := by
        refine (norm_sum_le _ _).trans ?_
        refine (Finset.sum_le_card_nsmul _ _ (L ^ a₁ * L ^ a₂) fun ps hps => ?_).trans ?_
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hW _).1]
          exact mul_le_mul (hW _).2 (hMW _ hS' _) (norm_nonneg _) hLa₁
        · rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hFs w hw0 hwx) (by positivity)
      have hCV : |slotMean x u v Bc| / harmonicMass (P gs) ≤ Λ * vlo⁻¹ := by
        rw [div_eq_mul_inv]
        exact mul_le_mul hCB hVinv (inv_nonneg.2 hV0.le) (by linarith)
      calc ‖ψ₁ (w / Y)‖ * (|slotMean x u v Bc| / harmonicMass (P gs)) * ‖_‖
          ≤ M₁ 0 * (Λ * vlo⁻¹) * (Λ * (L ^ a₁ * L ^ a₂)) :=
            mul_le_mul (mul_le_mul (hψb _) hCV (by positivity) hM0) hsum
              (norm_nonneg _) (by positivity)
        _ = Z * (vlo⁻¹ * Λ ^ 2) := by rw [hZ]; ring
    have hΛ3 : Λ ≤ Λ ^ 3 := by
      calc Λ = Λ ^ 1 := (pow_one Λ).symm
        _ ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ1 (by norm_num)
    have hΛ2 : Λ ^ 2 ≤ Λ ^ 3 := pow_le_pow_right₀ hΛ1 (by norm_num)
    have hvi : 0 ≤ vlo⁻¹ := inv_nonneg.2 hvlo.le
    calc ‖U w - Ut w + Uc w‖ ≤ ‖U w‖ + ‖Ut w‖ + ‖Uc w‖ :=
          (norm_add_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ Z * (2 * Λ) + Z * (vlo⁻¹ * Λ ^ 3) + Z * (vlo⁻¹ * Λ ^ 2) := by
          linarith
      _ = Z * (2 * Λ + vlo⁻¹ * Λ ^ 3 + vlo⁻¹ * Λ ^ 2) := by ring
      _ ≤ Z * ((2 + 2 / vlo) * Λ ^ 3) := by
          refine mul_le_mul_of_nonneg_left ?_ hZ0
          calc 2 * Λ + vlo⁻¹ * Λ ^ 3 + vlo⁻¹ * Λ ^ 2
              ≤ 2 * Λ ^ 3 + vlo⁻¹ * Λ ^ 3 + vlo⁻¹ * Λ ^ 3 := add_le_add (add_le_add (by linarith) le_rfl)
                  (mul_le_mul_of_nonneg_left hΛ2 hvi)
            _ = (2 + 2 / vlo) * Λ ^ 3 := by ring
  set m := ⌊x ^ ε⌋₊ with hmdef
  have hxε : x ^ ε = Real.exp (c * L / T ^ 20) := by
    rw [Real.rpow_def_of_pos hx0]
    show Real.exp (L * ε) = _
    rw [hεdef]
    ring_nf
  set e₁ := Real.exp (-L ^ (0.27 : ℝ)) with he₁
  set e₂ := Real.exp (-(c * L / T ^ 20)) with he₂
  set ind : ℕ → ℝ := fun w => ∑ p ∈ P gs, (if p ^ 2 ∣ w then (1 : ℝ) else 0) +
    ∑ q' ∈ Finset.Ioo m (N + 1), (if q' ^ 2 ∣ w then (1 : ℝ) else 0) with hind
  have hpt : ∀ w ∈ Finset.Icc ⌈Y⌉₊ N, ‖U w - Ut w + Uc w‖ ^ 2 ≤ B₀ ^ 2 * ind w := by
    intro w hw
    obtain ⟨hw₁, hw₂⟩ := Finset.mem_Icc.1 hw
    have hw1 : 1 ≤ w := le_trans (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hY0).ne') hw₁
    have hwx : (w : ℝ) ≤ x ^ 2 := le_trans (by exact_mod_cast hw₂) (hN.trans h2Y)
    have hind0 : 0 ≤ ind w := by
      rw [hind]
      positivity
    by_cases hex : (∃ p ∈ P gs, p ^ 2 ∣ w) ∨
        ∃ p : ℕ, p.Prime ∧ (∃ i, x ^ u i < p ∧ (p : ℝ) ≤ x ^ v i) ∧ p ^ 2 ∣ w
    · have h1 : 1 ≤ ind w := by
        rw [hind]
        have h₁ : 0 ≤ ∑ p ∈ P gs, (if p ^ 2 ∣ w then (1 : ℝ) else 0) := by positivity
        have h₂ : 0 ≤ ∑ q' ∈ Finset.Ioo m (N + 1), (if q' ^ 2 ∣ w then (1 : ℝ) else 0) := by
          positivity
        rcases hex with ⟨p, hp, hpw⟩ | ⟨p, -, ⟨i, hpi, -⟩, hpw⟩
        · have := Finset.single_le_sum (f := fun p => if p ^ 2 ∣ w then (1 : ℝ) else 0)
            (fun _ _ => by positivity) hp
          rw [ite_eq_left hpw] at this
          linarith
        · have hpm : p ∈ Finset.Ioo m (N + 1) := by
            rw [Finset.mem_Ioo]
            constructor
            · have : (m : ℝ) < p := lt_of_le_of_lt (Nat.floor_le (by positivity))
                (lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hx.le (hu i)) hpi)
              exact_mod_cast this
            · have hpw' : p ≤ w := (Nat.le_self_pow two_ne_zero p).trans
                (Nat.le_of_dvd hw1 hpw)
              omega
          have := Finset.single_le_sum (f := fun p => if p ^ 2 ∣ w then (1 : ℝ) else 0)
            (fun _ _ => by positivity) hpm
          rw [ite_eq_left hpw] at this
          linarith
      have hc := hcoef w hw1 hwx
      calc ‖U w - Ut w + Uc w‖ ^ 2 ≤ B₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hc 2
        _ = B₀ ^ 2 * 1 := (mul_one _).symm
        _ ≤ B₀ ^ 2 * ind w := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
    · obtain ⟨hex₁, hex₂⟩ := not_or.1 hex
      have heq := hid P big hadm gs hgs r a u v Bc hin hsl J C b hCb hbb ψ₁ Y σ w hw1
        (fun p hp hpw => hex₁ ⟨p, hp, hpw⟩) (fun p hp hpi hpw => hex₂ ⟨p, hp, hpi, hpw⟩)
      have h0 : U w - Ut w + Uc w = 0 := by
        rw [hUdef, hUtdef, hUcdef, heq]
        ring
      rw [h0, norm_zero, zero_pow two_ne_zero]
      positivity
  have hsub : Finset.Icc ⌈Y⌉₊ N ⊆ Finset.Icc 1 N := by
    intro w hw
    rw [Finset.mem_Icc] at hw ⊢
    exact ⟨le_trans (Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 hY0).ne') hw.1, hw.2⟩
  have hvhi : 0 < vhi := hV0.trans_le (hadm.2.2.2.2.2.1 gs).2
  have hcnt₁ : ∑ p ∈ P gs, ∑ w ∈ Finset.Icc 1 N, (if p ^ 2 ∣ w then (1 : ℝ) else 0) ≤
      N * (vhi * e₁) := by
    calc ∑ p ∈ P gs, ∑ w ∈ Finset.Icc 1 N, (if p ^ 2 ∣ w then (1 : ℝ) else 0)
        ≤ ∑ p ∈ P gs, (N : ℝ) * e₁ * (1 / p) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp0 : 0 < p := (hPpr p hp).pos
          rw [Finset.sum_boole]
          refine (FactorAux.card_filter_dvd_le N (pow_pos hp0 2)).trans ?_
          have hp1 : 1 / (p : ℝ) ≤ e₁ := by
            rw [he₁, Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos _)
              (mem_primesIcc.1 (hadm.2.2.2.2.2.2.1 gs hgs hp)).2.1
          have hpp : (0 : ℝ) < p := by exact_mod_cast hp0
          rw [Nat.cast_pow, div_eq_mul_inv, ← inv_pow, pow_two]
          calc (N : ℝ) * ((p : ℝ)⁻¹ * (p : ℝ)⁻¹) = N * (1 / p) * (1 / p) := by ring
            _ ≤ N * e₁ * (1 / p) := by
                gcongr
      _ = N * e₁ * harmonicMass (P gs) := by rw [← Finset.mul_sum]; rfl
      _ ≤ N * (vhi * e₁) := by
          rw [show (N : ℝ) * (vhi * e₁) = N * e₁ * vhi by ring]
          exact mul_le_mul_of_nonneg_left (hadm.2.2.2.2.2.1 gs).2 (by positivity)
  have hcnt₂ : ∑ q' ∈ Finset.Ioo m (N + 1), ∑ w ∈ Finset.Icc 1 N,
      (if q' ^ 2 ∣ w then (1 : ℝ) else 0) ≤ N * (2 * e₂) := by
    calc ∑ q' ∈ Finset.Ioo m (N + 1), ∑ w ∈ Finset.Icc 1 N, (if q' ^ 2 ∣ w then (1 : ℝ) else 0)
        ≤ ∑ q' ∈ Finset.Ioo m (N + 1), (N : ℝ) * ((q' : ℝ) ^ 2)⁻¹ := by
          refine Finset.sum_le_sum fun q' hq' => ?_
          have hq0 : 0 < q' := lt_of_le_of_lt (Nat.zero_le m) (Finset.mem_Ioo.1 hq').1
          rw [Finset.sum_boole]
          refine (FactorAux.card_filter_dvd_le N (pow_pos hq0 2)).trans ?_
          rw [Nat.cast_pow, div_eq_mul_inv]
      _ = N * ∑ q' ∈ Finset.Ioo m (N + 1), ((q' : ℝ) ^ 2)⁻¹ := (Finset.mul_sum _ _ _).symm
      _ ≤ N * (2 / (m + 1)) := mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le m (N + 1))
          (Nat.cast_nonneg _)
      _ ≤ N * (2 * e₂) := by
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          have hm : x ^ ε < (m : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [hxε] at hm
          rw [he₂, Real.exp_neg, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_left (inv_anti₀ (Real.exp_pos _) hm.le) (by norm_num)
  have hsum : ∑ w ∈ Finset.Icc ⌈Y⌉₊ N, ‖U w - Ut w + Uc w‖ ^ 2 ≤
      B₀ ^ 2 * (N * (vhi * e₁ + 2 * e₂)) := by
    calc ∑ w ∈ Finset.Icc ⌈Y⌉₊ N, ‖U w - Ut w + Uc w‖ ^ 2
        ≤ ∑ w ∈ Finset.Icc ⌈Y⌉₊ N, B₀ ^ 2 * ind w := Finset.sum_le_sum hpt
      _ ≤ ∑ w ∈ Finset.Icc 1 N, B₀ ^ 2 * ind w :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun w _ _ => by
            rw [hind]
            positivity
      _ = B₀ ^ 2 * (∑ p ∈ P gs, ∑ w ∈ Finset.Icc 1 N, (if p ^ 2 ∣ w then (1 : ℝ) else 0) +
          ∑ q' ∈ Finset.Ioo m (N + 1), ∑ w ∈ Finset.Icc 1 N,
            (if q' ^ 2 ∣ w then (1 : ℝ) else 0)) := by
          rw [← Finset.mul_sum, hind]
          simp only [Finset.sum_add_distrib]
          rw [Finset.sum_comm (s := Finset.Icc 1 N) (t := P gs),
            Finset.sum_comm (s := Finset.Icc 1 N) (t := Finset.Ioo m (N + 1))]
      _ ≤ B₀ ^ 2 * (N * (vhi * e₁ + 2 * e₂)) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          linarith
  have hB₀sq : B₀ ^ 2 ≤ L ^ E := by
    have hsq : ∀ a' : ℝ, (L ^ a') ^ 2 = L ^ (2 * a') := fun a' => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
      ring_nf
    have hexpand : B₀ ^ 2 = D * (L ^ (6 * (d + 2)) * (L ^ a₁) ^ 2 * (L ^ a₂) ^ 2) := by
      rw [hB₀, hZ, hΛ, hD]
      ring
    rw [hexpand, hsq, hsq]
    calc D * (L ^ (6 * (d + 2)) * L ^ (2 * a₁) * L ^ (2 * a₂))
        ≤ L * (L ^ (6 * (d + 2)) * L ^ (2 * a₁) * L ^ (2 * a₂)) :=
          mul_le_mul_of_nonneg_right hDL (by positivity)
      _ = L ^ E := by
          rw [hE, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_add hL0, Real.rpow_one,
            Real.rpow_natCast]
          ring
  have hT₀0 : 0 ≤ x * L ^ (Cm + 2) := by positivity
  refine (FactorAux.integral_norm_twistedPoly_sq_le hY1 (fun w => U w - Ut w + Uc w) h k
    hT₀0).trans ?_
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlogN : Real.log N ≤ 2 * L := by
    calc Real.log N ≤ Real.log (x ^ 2) := Real.log_le_log hNpos (hN.trans h2Y)
      _ = 2 * L := by rw [Real.log_pow]; push_cast; ring
  have hLC : L ^ (Cm + 2) ≤ L ^ (|Cm| + 2) :=
    Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [le_abs_self Cm])
  have hL1C : L ≤ L ^ (|Cm| + 2) := by
    calc L = L ^ (1 : ℝ) := (Real.rpow_one L).symm
      _ ≤ L ^ (|Cm| + 2) :=
          Real.rpow_le_rpow_of_exponent_le hL.le (by linarith [abs_nonneg Cm])
  have hfirst : x * L ^ (Cm + 2) - -(x * L ^ (Cm + 2)) + 8 * N * (1 + Real.log N) ≤
      50 * Y * L ^ (|Cm| + 2) := by
    have h₀ : x * L ^ (Cm + 2) ≤ Y * L ^ (|Cm| + 2) :=
      mul_le_mul hxY hLC (by positivity) hY0.le
    have h₁ : 0 ≤ 1 + Real.log N := by linarith [Real.log_natCast_nonneg N]
    have h₂ : 8 * (N : ℝ) * (1 + Real.log N) ≤ 8 * (2 * Y) * (3 * L) := by
      have := mul_le_mul hN (show 1 + Real.log N ≤ 3 * L by linarith) h₁ (by linarith)
      linarith
    have h₃ : 48 * Y * L ≤ 48 * Y * L ^ (|Cm| + 2) :=
      mul_le_mul_of_nonneg_left hL1C (by linarith)
    linarith
  have hG : vhi * e₁ + 2 * e₂ ≤ max vhi 2 * (e₁ + e₂) := by
    have he₁0 : 0 ≤ e₁ := (Real.exp_pos _).le
    have he₂0 : 0 ≤ e₂ := (Real.exp_pos _).le
    calc vhi * e₁ + 2 * e₂ ≤ max vhi 2 * e₁ + max vhi 2 * e₂ := add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) he₁0)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) he₂0)
      _ = max vhi 2 * (e₁ + e₂) := by ring
  have hsum0 : 0 ≤ ∑ w ∈ Finset.Icc ⌈Y⌉₊ N, ‖U w - Ut w + Uc w‖ ^ 2 := by positivity
  have hY2 : (0 : ℝ) < Y ^ 2 := by positivity
  calc (Y ^ 2)⁻¹ * ((x * L ^ (Cm + 2) - -(x * L ^ (Cm + 2)) + 8 * N * (1 + Real.log N)) *
        ∑ w ∈ Finset.Icc ⌈Y⌉₊ N, ‖U w - Ut w + Uc w‖ ^ 2)
      ≤ (Y ^ 2)⁻¹ * ((50 * Y * L ^ (|Cm| + 2)) * (B₀ ^ 2 * (N * (vhi * e₁ + 2 * e₂)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hfirst hsum hsum0 (by positivity))
          (inv_nonneg.2 hY2.le)
    _ ≤ (Y ^ 2)⁻¹ * ((50 * Y * L ^ (|Cm| + 2)) *
          (L ^ E * ((2 * Y) * (max vhi 2 * (e₁ + e₂))))) := by
        have hG0 : 0 ≤ vhi * e₁ + 2 * e₂ := by positivity
        gcongr
    _ = 100 * max vhi 2 * (L ^ (|Cm| + 2) * L ^ E) * (e₁ + e₂) := by
        field_simp
        ring
    _ ≤ L * (L ^ (|Cm| + 2) * L ^ E) * (e₁ + e₂) := by
        gcongr
    _ = L ^ (|Cm| + 3 + E) * (e₁ + e₂) := by
        have hfin : L * (L ^ (|Cm| + 2) * L ^ E) = L ^ (|Cm| + 3 + E) := by
          calc L * (L ^ (|Cm| + 2) * L ^ E) = L ^ (1 : ℝ) * (L ^ (|Cm| + 2) * L ^ E) := by
                rw [Real.rpow_one]
            _ = L ^ (1 + ((|Cm| + 2) + E)) := by
                rw [Real.rpow_add hL0 1, Real.rpow_add hL0 (|Cm| + 2) E]
            _ = L ^ (|Cm| + 3 + E) := by ring_nf
        rw [hfin]
end Erdos408.TwoSided
end

section
namespace Erdos408.TwoSided.TupleHigh
open Filter
theorem mellin_eq_cpow {y: ℝ} (hy: 0 < y) (t: ℝ) :
    Erdos821.Blueprint.Analytic.mellin y t = (y : ℂ) ^ ((t : ℂ) * Complex.I) := by
  rw [Erdos821.Blueprint.Analytic.mellin, Complex.cpow_def_of_ne_zero (by exact_mod_cast hy.ne'),
    ← Complex.ofReal_log hy.le]
  ring_nf
open scoped Classical in
theorem exists_card_exceptional_le (A: ℝ) (hA: 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      ∀ (Y P Tmax : ℝ) (s : Finset ℕ) (coeff : ℕ → ℂ),
        x ^ (1 / 2 : ℝ) ≤ Y → Y ≤ x ^ 2 → 0 ≤ Tmax → Tmax ≤ Y →
        Real.exp (Real.log x ^ (0.27 : ℝ)) / 2 ≤ P → P ≤ Real.exp (Real.log x ^ (0.36 : ℝ)) →
        (∀ p ∈ s, p.Prime ∧ P ≤ p ∧ (p : ℝ) ≤ 2 * P) → (∀ p ∈ s, ‖coeff p‖ ≤ 1) →
        (((Finset.Icc (-⌈Tmax⌉ - 1) ⌈Tmax⌉).filter fun j : ℤ =>
            ∃ t : ℝ, (j : ℝ) ≤ t ∧ t ≤ j + 1 ∧ |t| ≤ Tmax ∧
              Real.log x ^ (-A) <
                ‖(P : ℂ)⁻¹ * ∑ p ∈ s, coeff p * (p : ℂ) ^ ((t : ℂ) * Complex.I)‖).card : ℝ) ≤
          Real.exp (K * (Real.log x ^ (0.36 : ℝ) +
            Real.log x ^ (0.73 : ℝ) * Real.log (Real.log x))) := by
  obtain ⟨K, hK, hev⟩ := Erdos821.Blueprint.Analytic.exceptional_times 0.27 0.36 (A + 1)
    (by norm_num) (by norm_num) (by norm_num) (by linarith)
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev, Real.tendsto_log_atTop.eventually_ge_atTop 2] with x hx hL
  intro Y P Tmax s coeff hY₁ hY₂ hT₀ hTY hP₁ hP₂ hs hcoeff
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP₁
  set coeff' : ℕ → ℂ := fun p => coeff p * (p : ℂ) / (2 * P) with hcoeff'
  have hc' : ∀ p ∈ s, ‖coeff' p‖ ≤ 1 := by
    intro p hp
    rw [hcoeff', norm_div, norm_mul, Complex.norm_natCast, div_le_one (by
      rw [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hP0.le]
      positivity)]
    rw [Complex.norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hP0.le]
    calc ‖coeff p‖ * p ≤ 1 * (2 * P) :=
          mul_le_mul (hcoeff p hp) (hs p hp).2.2 (Nat.cast_nonneg _) zero_le_one
      _ = 2 * P := one_mul _
  obtain ⟨hfin, hcard⟩ := hx Y P Tmax s coeff' hY₁ hY₂ hT₀ hTY hP₁ hP₂ hs hc'
  rw [show (1 : ℝ) - 0.27 = 0.73 by norm_num] at hcard
  refine le_trans ?_ hcard
  rw [← Set.ncard_coe_finset]
  refine Nat.cast_le.2 (Set.ncard_le_ncard (fun j hj => ?_) hfin)
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hj
  obtain ⟨-, t, ht₁, ht₂, ht₃, ht₄⟩ := hj
  refine ⟨t, ht₁, ht₂, ht₃, ?_⟩
  have hpoly : Erdos821.Blueprint.Analytic.primePolynomial s coeff' t =
      ((P : ℂ)⁻¹ * ∑ p ∈ s, coeff p * (p : ℂ) ^ ((t : ℂ) * Complex.I)) / 2 := by
    rw [Erdos821.Blueprint.Analytic.primePolynomial, Erdos821.Blueprint.Analytic.dp,
      Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp0 : (0 : ℝ) < p := lt_of_lt_of_le hP0 (hs p hp).2.1
    rw [mellin_eq_cpow hp0, Complex.ofReal_natCast, hcoeff']
    have : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
    have : (P : ℂ) ≠ 0 := by exact_mod_cast hP0.ne'
    field_simp
  rw [hpoly, norm_div, Complex.norm_ofNat]
  have hL0 : 0 < Real.log x := by linarith
  have hsplit : Real.log x ^ (-(A + 1)) = Real.log x ^ (-A) / Real.log x := by
    rw [neg_add, Real.rpow_add hL0, Real.rpow_neg_one, div_eq_mul_inv]
  change Real.log x ^ (-(A + 1)) < _
  rw [hsplit, div_lt_div_iff₀ hL0 (by norm_num)]
  have : 0 < Real.log x ^ (-A) := by positivity
  nlinarith
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open Filter MeasureTheory
theorem exists_mellin_piece (M₁: ℕ → ℝ) :
    ∃ Cf K : ℝ, 0 < Cf ∧ 0 < K ∧ ∀ At : ℝ, 0 < At → ∃ KA : ℝ, 0 < KA ∧ ∀ᶠ x : ℝ in atTop,
      ∀ ψ₁ : ℝ → ℂ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ₁ →
        (∀ y, ψ₁ y ≠ 0 → 1 ≤ y ∧ y ≤ 2) →
        (∀ (j : ℕ) (y : ℝ), ‖iteratedDeriv j ψ₁ y‖ ≤ M₁ j) →
        ∃ a : ℝ → ℂ, Integrable a ∧ (∫ ξ, ‖a ξ‖) ≤ Real.log x ^ K ∧
          (∀ y : ℝ, 0 < y →
            ψ₁ y = ∫ ξ, a ξ * (y : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) ∧
          (∫ ξ in {ξ : ℝ | Real.log x ^ Cf < |ξ|}, ‖a ξ‖) ≤ KA * Real.log x ^ (-At) := by
  obtain ⟨Cf, K, hCf, hK, hmel⟩ := Erdos821.P5Mellin.mellinCutoffTask_proof
    Erdos821.Classical.blueprint_lem_fourier_separation 1 1 2 (fun j => max (M₁ j) 0)
    one_pos one_pos one_lt_two (fun j => le_max_right _ _)
  refine ⟨Cf, K, hCf, hK, fun At hAt => ?_⟩
  obtain ⟨KA, hKA, hx⟩ := hmel At hAt
  refine ⟨KA, hKA, ?_⟩
  filter_upwards [hx, Real.tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
  intro ψ₁ hψ hψs hψd
  obtain ⟨a, hai, ha₁, harep, hat⟩ := hx ψ₁ ⟨hψ,
    fun y hy => hψs y (Function.mem_support.1 hy),
    fun j y => (hψd j y).trans (le_trans (le_max_left _ _) (le_mul_of_one_le_right
      (le_max_right _ _) (Real.one_le_rpow hL (by positivity))))⟩
  set e := (MeasurableEquiv.funUnique (Fin 1) ℝ).symm with he
  have hmp : MeasurePreserving e volume volume := (volume_preserving_funUnique (Fin 1) ℝ).symm
  have he₀ : ∀ t, e t 0 = t := fun t => rfl
  refine ⟨fun t => a (e t), (hmp.integrable_comp_emb e.measurableEmbedding).2 hai, ?_, ?_, ?_⟩
  · rw [hmp.integral_comp' (fun ξ => ‖a ξ‖)]
    exact ha₁
  · intro y hy
    rw [harep y hy, ← hmp.integral_comp' (fun ξ => a ξ * Erdos821.Blueprint.Analytic.mellin y
      (2 * Real.pi * ξ 0))]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    simp only [he₀, mellin_eq_cpow hy]
  · have hpre : e ⁻¹' {ξ : Fin 1 → ℝ | Erdos821.Blueprint.Analytic.L x ^ Cf < ‖ξ‖} =
        {ξ : ℝ | Real.log x ^ Cf < |ξ|} := by
      ext t
      have : ‖e t‖ = |t| := by
        change ‖fun _ : Fin 1 => t‖ = |t|
        rw [pi_norm_const, Real.norm_eq_abs]
      change Real.log x ^ Cf < ‖e t‖ ↔ Real.log x ^ Cf < |t|
      rw [this]
    rw [← hpre, hmp.setIntegral_preimage_emb e.measurableEmbedding (fun ξ => ‖a ξ‖)]
    exact hat
theorem integral_sq_le_of_le_integral_split {a b c M E₁ E₂ R: ℝ} (hab: a ≤ b)
    {w : ℝ → ℝ} (hw : Integrable w) (hw0 : ∀ ξ, 0 ≤ w ξ) {h : ℝ → ℝ → ℝ}
    (hh : Continuous (Function.uncurry h)) (hh0 : ∀ ξ τ, 0 ≤ h ξ τ)
    (hhM : ∀ ξ τ, h ξ τ ≤ M) (hE₁0 : 0 ≤ E₁) (hE₁ : ∀ ξ, |ξ| ≤ R → ∫ τ in a..b, h ξ τ ^ 2 ≤ E₁)
    (hE₂ : ∀ ξ, ∫ τ in a..b, h ξ τ ^ 2 ≤ E₂) {F : ℝ → ℝ}
    (hF0 : ∀ τ, 0 ≤ F τ) (hF : ∀ τ, F τ ≤ c * ∫ ξ, w ξ * h ξ τ) :
    ∫ τ in a..b, F τ ^ 2 ≤
      c ^ 2 * (∫ ξ, w ξ) * (E₁ * (∫ ξ, w ξ) + E₂ * ∫ ξ in {ξ : ℝ | R < |ξ|}, w ξ) := by
  set μ := volume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  set W := ∫ ξ, w ξ
  have hW : 0 ≤ W := integral_nonneg hw0
  set f : ℝ → ℝ → ℝ := fun τ ξ => w ξ * h ξ τ ^ 2
  have hf : Integrable (Function.uncurry f) (μ.prod volume) := by
    refine Integrable.mono' ((integrable_const (M ^ 2)).mul_prod hw) ?_
      (Filter.Eventually.of_forall fun p => ?_)
    · exact hw.aestronglyMeasurable.comp_snd.mul
        ((hh.comp continuous_swap).pow 2).aestronglyMeasurable
    · simp only [Function.uncurry, f, Real.norm_eq_abs]
      rw [abs_of_nonneg (mul_nonneg (hw0 _) (sq_nonneg _)), mul_comm (M ^ 2)]
      gcongr
      · exact hw0 _
      · exact hh0 _ _
      · exact hhM _ _
  have hCS : ∀ τ, F τ ^ 2 ≤ c ^ 2 * W * ∫ ξ, f τ ξ := by
    intro τ
    have hM : ∀ ξ, |h ξ τ| ≤ M := fun ξ => by
      rw [abs_of_nonneg (hh0 ξ τ)]
      exact hhM ξ τ
    have h₁ := OneSided.sq_integral_mul_le hw hw0
      (hh.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable hM
    calc F τ ^ 2 ≤ (c * ∫ ξ, w ξ * h ξ τ) ^ 2 := pow_le_pow_left₀ (hF0 τ) (hF τ) 2
      _ = c ^ 2 * (∫ ξ, w ξ * h ξ τ) ^ 2 := by ring
      _ ≤ c ^ 2 * (W * ∫ ξ, w ξ * h ξ τ ^ 2) := by gcongr; exact h₁
      _ = c ^ 2 * W * ∫ ξ, f τ ξ := by ring
  have hs : MeasurableSet {ξ : ℝ | R < |ξ|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hin : ∀ ξ, ∫ τ in Set.Ioc a b, f τ ξ ≤
      E₁ * w ξ + E₂ * ({ξ : ℝ | R < |ξ|}.indicator w ξ) := by
    intro ξ
    simp only [f]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hab]
    by_cases hξ : R < |ξ|
    · rw [Set.indicator_of_mem (show ξ ∈ {ξ : ℝ | R < |ξ|} from hξ)]
      nlinarith [mul_le_mul_of_nonneg_left (hE₂ ξ) (hw0 ξ), mul_nonneg hE₁0 (hw0 ξ)]
    · rw [Set.indicator_of_notMem (show ξ ∉ {ξ : ℝ | R < |ξ|} from hξ), mul_zero, add_zero]
      nlinarith [mul_le_mul_of_nonneg_left (hE₁ ξ (not_lt.1 hξ)) (hw0 ξ)]
  have hi₂ : Integrable fun ξ => E₁ * w ξ + E₂ * ({ξ : ℝ | R < |ξ|}.indicator w ξ) :=
    (hw.const_mul E₁).add ((hw.indicator hs).const_mul E₂)
  rw [intervalIntegral.integral_of_le hab]
  calc ∫ τ in Set.Ioc a b, F τ ^ 2 ≤ ∫ τ in Set.Ioc a b, c ^ 2 * W * ∫ ξ, f τ ξ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun τ => sq_nonneg _)
          (hf.integral_prod_left.const_mul _) (Filter.Eventually.of_forall hCS)
    _ = c ^ 2 * W * ∫ ξ, ∫ τ in Set.Ioc a b, f τ ξ := by
        rw [integral_const_mul, integral_integral_swap hf]
    _ ≤ c ^ 2 * W * ∫ ξ, (E₁ * w ξ + E₂ * ({ξ : ℝ | R < |ξ|}.indicator w ξ)) :=
        mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Filter.Eventually.of_forall fun ξ =>
          integral_nonneg fun τ => mul_nonneg (hw0 ξ) (sq_nonneg _)) hi₂
          (Filter.Eventually.of_forall hin)) (by positivity)
    _ = c ^ 2 * W * (E₁ * W + E₂ * ∫ ξ in {ξ : ℝ | R < |ξ|}, w ξ) := by
        rw [integral_add (hw.const_mul E₁) ((hw.indicator hs).const_mul E₂), integral_const_mul,
          integral_const_mul, integral_indicator hs]
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open Filter
theorem eventually_mul_rpow_mul_exp_le_exp {a b: ℝ} (ha: 0 ≤ a) (hab: a < b) (C D: ℝ) :
    ∀ᶠ x : ℝ in atTop,
      D * Real.log x ^ C * Real.exp (Real.log x ^ a) ≤ Real.exp (Real.log x ^ b) := by
  have hb : 0 < b := lt_of_le_of_lt ha hab
  filter_upwards [Real.tendsto_log_atTop.eventually
      (TypeII.eventually_mul_log_rpow_le (4 * C) 1 _ hb),
    ((tendsto_rpow_atTop (sub_pos.2 hab)).comp Real.tendsto_log_atTop).eventually_ge_atTop 2,
    ((tendsto_rpow_atTop hb).comp Real.tendsto_log_atTop).eventually_ge_atTop
      (4 * |Real.log D|),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x h₁ h₂ h₃ hL
  simp only [Function.comp_apply, Real.rpow_one] at h₁ h₂ h₃
  set L := Real.log x
  rcases le_or_gt D 0 with hD | hD
  · have : D * L ^ C * Real.exp (L ^ a) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hD (by positivity))
        (by positivity)
    linarith [Real.exp_pos (L ^ b)]
  have hLa : L ^ a ≤ L ^ b / 2 := by
    have : L ^ b = L ^ a * L ^ (b - a) := by rw [← Real.rpow_add hL]; ring_nf
    have : 0 ≤ L ^ a := by positivity
    nlinarith
  have hlogD : Real.log D ≤ L ^ b / 4 := by
    have := le_abs_self (Real.log D)
    linarith
  calc D * L ^ C * Real.exp (L ^ a)
      = Real.exp (Real.log D + C * Real.log L + L ^ a) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hD, Real.rpow_def_of_pos hL]
        ring_nf
    _ ≤ Real.exp (L ^ b) := Real.exp_le_exp.2 (by linarith)
theorem eventually_mul_exp_rpow_le_margin {a: ℝ} (ha: 0 ≤ a) (ha₁: a < 1) {c: ℝ}
    (hc : 0 < c) (D : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      D * Real.exp (Real.log x ^ a) ≤
        Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (TypeII.eventually_mul_log_rpow_le
      ((|Real.log D| + 1) / c) 20 _ (sub_pos.2 ha₁)),
    Real.tendsto_log_atTop.eventually_ge_atTop (Real.exp 1)] with x h₁ hL
  have hL1 : 1 ≤ Real.log x := le_trans (Real.one_le_exp (by norm_num)) hL
  have hL0 : 0 < Real.log x := by linarith
  set L := Real.log x
  have hT1 : 1 ≤ Real.log L := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) hL
  have hT20 : 0 < Real.log L ^ 20 := by positivity
  rcases le_or_gt D 0 with hD | hD
  · have : D * Real.exp (L ^ a) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD (by positivity)
    linarith [Real.exp_pos (c * L / Real.log L ^ 20)]
  have hLa : 1 ≤ L ^ a := Real.one_le_rpow hL1 ha
  have h₂ : (|Real.log D| + 1) * Real.log L ^ 20 ≤ c * L ^ (1 - a) := by
    have h₁' : (|Real.log D| + 1) / c * Real.log L ^ (20 : ℕ) ≤ L ^ (1 - a) := by
      rw [← Real.rpow_natCast]
      exact_mod_cast h₁
    calc (|Real.log D| + 1) * Real.log L ^ 20
        = c * ((|Real.log D| + 1) / c * Real.log L ^ (20 : ℕ)) := by field_simp
      _ ≤ c * L ^ (1 - a) := mul_le_mul_of_nonneg_left h₁' hc.le
  have hLL : L ^ (1 - a) * L ^ a = L := by rw [← Real.rpow_add hL0]; ring_nf; exact Real.rpow_one L
  have h₃ : Real.log D + L ^ a ≤ c * L / Real.log L ^ 20 := by
    rw [le_div_iff₀ hT20]
    have hlD : Real.log D ≤ |Real.log D| := le_abs_self _
    have : (Real.log D + L ^ a) * Real.log L ^ 20 ≤
        (|Real.log D| + 1) * L ^ a * Real.log L ^ 20 := by
      gcongr
      nlinarith [mul_nonneg (abs_nonneg (Real.log D)) (sub_nonneg.2 hLa)]
    calc (Real.log D + L ^ a) * Real.log L ^ 20
        ≤ (|Real.log D| + 1) * L ^ a * Real.log L ^ 20 := this
      _ = (|Real.log D| + 1) * Real.log L ^ 20 * L ^ a := by ring
      _ ≤ c * L ^ (1 - a) * L ^ a := by gcongr
      _ = c * L := by rw [mul_assoc, hLL]
  calc D * Real.exp (L ^ a) = Real.exp (Real.log D + L ^ a) := by
        rw [Real.exp_add, Real.exp_log hD]
    _ ≤ _ := Real.exp_le_exp.2 h₃
theorem eventually_mul_exp_div_le_margin {c: ℝ} (hc: 0 < c) (D: ℝ) :
    ∀ᶠ x : ℝ in atTop,
      D * Real.exp (Real.log x / Real.log (Real.log x) ^ 22) ≤
        Real.exp (c * Real.log x / Real.log (Real.log x) ^ 20) := by
  filter_upwards [Real.tendsto_log_atTop.eventually (TypeII.eventually_mul_log_rpow_le
      |Real.log D| 22 _ one_pos),
    (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop
      (Real.sqrt (2 / c) + 1),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with x h₁ hT hL0
  simp only [Function.comp_apply, Real.rpow_one] at h₁ hT
  set L := Real.log x
  set T := Real.log L
  have hT1 : 1 ≤ T := le_trans (by linarith [Real.sqrt_nonneg (2 / c)]) hT
  have hT0 : 0 < T := by linarith
  rcases le_or_gt D 0 with hD | hD
  · have : D * Real.exp (L / T ^ 22) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hD (by positivity)
    linarith [Real.exp_pos (c * L / T ^ 20)]
  have hcT : 2 ≤ c * T ^ 2 := by
    have hs : Real.sqrt (2 / c) ≤ T := by linarith
    have h := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt (by positivity)] at h
    rw [div_le_iff₀ hc] at h
    linarith
  have h22 : (|Real.log D| : ℝ) * T ^ (22 : ℕ) ≤ L := by
    rw [← Real.rpow_natCast]
    exact_mod_cast h₁
  have h₃ : Real.log D + L / T ^ 22 ≤ c * L / T ^ 20 := by
    have hlD : Real.log D ≤ |Real.log D| := le_abs_self _
    have e₂ : c * L / T ^ 20 = (c * T ^ 2) * (L / T ^ 22) := by
      field_simp
    have hpos : 0 ≤ L / T ^ 22 := by positivity
    have hD' : Real.log D ≤ L / T ^ 22 := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_right hlD (by positivity)).trans h22
    rw [e₂]
    nlinarith
  calc D * Real.exp (L / T ^ 22) = Real.exp (Real.log D + L / T ^ 22) := by
        rw [Real.exp_add, Real.exp_log hD]
    _ ≤ _ := Real.exp_le_exp.2 h₃
end Erdos408.TwoSided.TupleHigh
end

section
namespace Erdos408.TwoSided.TupleHigh
open Filter Finset
theorem sum_norm_sq_le_of_gram_rowSum {ι: Type*} (I: Finset ι) (S: Finset ℕ)
    (e : ι → ℕ → ℂ) (c : ℕ → ℂ) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : ∀ i ∈ I, ∑ i' ∈ I, ‖∑ n ∈ S, e i n * starRingEnd ℂ (e i' n)‖ ≤ R) :
    ∑ i ∈ I, ‖∑ n ∈ S, c n * e i n‖ ^ 2 ≤ R * ∑ n ∈ S, ‖c n‖ ^ 2 := by
  set b : ι → ℂ := fun i => ∑ n ∈ S, c n * e i n
  set G : ι → ι → ℂ := fun i i' => ∑ n ∈ S, e i n * starRingEnd ℂ (e i' n)
  set v : ℕ → ℂ := fun n => ∑ i ∈ I, starRingEnd ℂ (b i) * e i n
  set Q := ∑ i ∈ I, ‖b i‖ ^ 2
  have hQ0 : 0 ≤ Q := sum_nonneg fun i _ => by positivity
  have hc0 : 0 ≤ ∑ n ∈ S, ‖c n‖ ^ 2 := sum_nonneg fun n _ => by positivity
  have hQv : (Q : ℂ) = ∑ n ∈ S, c n * v n := by
    simp only [Q, v, Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp only [b, mul_sum]
    exact sum_congr rfl fun n _ => by ring
  have hvG : ((∑ n ∈ S, ‖v n‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ I, ∑ i' ∈ I, starRingEnd ℂ (b i) * b i' * G i i' := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', v, G, map_sum,
      map_mul, Complex.conj_conj, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun i' _ => sum_congr rfl fun n _ => by ring
  have hGsymm : ∀ i i', ‖G i' i‖ = ‖G i i'‖ := by
    intro i i'
    have h : G i' i = starRingEnd ℂ (G i i') := by
      simp only [G, map_sum, map_mul, Complex.conj_conj]
      exact sum_congr rfl fun n _ => mul_comm _ _
    rw [h, Complex.norm_conj]
  have hv : ∑ n ∈ S, ‖v n‖ ^ 2 ≤ R * Q := by
    have h₁ : ∑ n ∈ S, ‖v n‖ ^ 2 ≤
        ∑ i ∈ I, ∑ i' ∈ I, (‖b i‖ ^ 2 * ‖G i i'‖ + ‖b i'‖ ^ 2 * ‖G i' i‖) / 2 := by
      have h := congrArg norm hvG
      rw [Complex.norm_real, Real.norm_of_nonneg (sum_nonneg fun n _ => by positivity)] at h
      rw [h]
      refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (sum_le_sum fun i' _ => ?_))
      rw [norm_mul, norm_mul, Complex.norm_conj, hGsymm]
      nlinarith [mul_nonneg (sq_nonneg (‖b i‖ - ‖b i'‖)) (norm_nonneg (G i' i))]
    have h₂ : ∑ i ∈ I, ∑ i' ∈ I, (‖b i‖ ^ 2 * ‖G i i'‖ + ‖b i'‖ ^ 2 * ‖G i' i‖) / 2 =
        ∑ i ∈ I, ‖b i‖ ^ 2 * ∑ i' ∈ I, ‖G i i'‖ := by
      simp only [add_div, sum_add_distrib]
      rw [sum_comm (f := fun i i' => ‖b i'‖ ^ 2 * ‖G i' i‖ / 2), ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_add_distrib, mul_sum]
      exact sum_congr rfl fun i' _ => by ring
    rw [h₂] at h₁
    refine h₁.trans ?_
    rw [mul_comm R, sum_mul]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hR i hi) (by positivity)
  have hQ : Q ^ 2 ≤ (∑ n ∈ S, ‖c n‖ ^ 2) * (R * Q) := by
    have h : Q ≤ ∑ n ∈ S, ‖c n‖ * ‖v n‖ := by
      have := congrArg norm hQv
      rw [Complex.norm_real, Real.norm_of_nonneg hQ0] at this
      rw [this]
      exact (norm_sum_le _ _).trans_eq (sum_congr rfl fun n _ => norm_mul _ _)
    calc Q ^ 2 ≤ (∑ n ∈ S, ‖c n‖ * ‖v n‖) ^ 2 := pow_le_pow_left₀ hQ0 h 2
      _ ≤ (∑ n ∈ S, ‖c n‖ ^ 2) * ∑ n ∈ S, ‖v n‖ ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hv hc0
  rcases hQ0.eq_or_lt with h | h
  · rw [← h]
    positivity
  · nlinarith
theorem sum_inv_abs_intCast_sub_le {S: Finset ℤ} {lo hi m: ℤ} (hS: S ⊆ Icc lo hi)
    (hm : m ∈ Icc lo hi) :
    ∑ m' ∈ S, |((m - m' : ℤ) : ℝ)|⁻¹ ≤ 2 * (1 + Real.log (hi - lo + 1).toNat) := by
  set f : ℤ → ℕ := fun l => (l - lo + 1).toNat
  have hf : ∀ l ∈ Icc lo hi, ((f l : ℕ) : ℤ) = l - lo + 1 := fun l hl =>
    Int.toNat_of_nonneg (by rw [mem_Icc] at hl; omega)
  have hfmem : ∀ l ∈ Icc lo hi, f l ∈ Icc 1 (hi - lo + 1).toNat := by
    intro l hl
    have h := hf l hl
    rw [mem_Icc] at hl ⊢
    omega
  have hcast : ∀ l ∈ Icc lo hi, ((f l : ℕ) : ℝ) = ((l - lo + 1 : ℤ) : ℝ) := fun l hl => by
    rw [← hf l hl, Int.cast_natCast]
  have hinj : Set.InjOn f S := fun l hl l' hl' h => by
    have h₁ := hf l (hS hl)
    have h₂ := hf l' (hS hl')
    rw [h] at h₁
    omega
  calc ∑ m' ∈ S, |((m - m' : ℤ) : ℝ)|⁻¹ = ∑ m' ∈ S, |((f m : ℕ) : ℝ) - f m'|⁻¹ := by
        refine sum_congr rfl fun m' hm' => ?_
        rw [hcast m hm, hcast m' (hS hm')]
        push_cast
        ring_nf
    _ = ∑ n ∈ S.image f, |((f m : ℕ) : ℝ) - n|⁻¹ :=
        (sum_image (f := fun n : ℕ => |((f m : ℕ) : ℝ) - n|⁻¹) hinj).symm
    _ ≤ ∑ n ∈ Icc 1 (hi - lo + 1).toNat, |((f m : ℕ) : ℝ) - n|⁻¹ := by
        refine sum_le_sum_of_subset_of_nonneg (fun n hn => ?_) fun n _ _ => by positivity
        obtain ⟨l, hl, rfl⟩ := mem_image.1 hn
        exact hfmem l (hS hl)
    _ ≤ _ := OneSided.sum_inv_abs_sub_le (hfmem m hm)
theorem natCast_cpow_mul_I_mul_conj_cpow {n: ℕ} (hn: n ≠ 0) (a b: ℝ) :
    (n : ℂ) ^ ((a : ℂ) * Complex.I) * starRingEnd ℂ ((n : ℂ) ^ ((b : ℂ) * Complex.I)) =
      (n : ℂ) ^ (((a - b : ℝ) : ℂ) * Complex.I) := by
  rw [OneSided.natCast_cpow_mul_I hn, OneSided.natCast_cpow_mul_I hn,
    OneSided.natCast_cpow_mul_I hn, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring
theorem norm_natCast_cpow_ofReal_mul_I {n: ℕ} (hn: 0 < n) (t: ℝ) :
    ‖(n : ℂ) ^ ((t : ℂ) * Complex.I)‖ = 1 := by
  rw [Complex.norm_natCast_cpow_of_pos hn]
  simp
theorem card_Ioc_floor_le {R: ℝ} (hR: 0 ≤ R): (#(Ioc ⌊R⌋₊ ⌊2 * R⌋₊): ℝ) ≤ R + 1 := by
  rw [Nat.card_Ioc]
  rcases le_or_gt ⌊R⌋₊ ⌊2 * R⌋₊ with h | h
  · rw [Nat.cast_sub h]
    linarith [Nat.floor_le (show 0 ≤ 2 * R by linarith), Nat.lt_floor_add_one R]
  · rw [Nat.sub_eq_zero_of_le h.le, Nat.cast_zero]
    linarith
end Erdos408.TwoSided.TupleHigh
end

-- Adapted for Erdős problem 408 from Plasma AI and the authors credited in P408.lean. Distributed under the Apache License, Version 2.0.
