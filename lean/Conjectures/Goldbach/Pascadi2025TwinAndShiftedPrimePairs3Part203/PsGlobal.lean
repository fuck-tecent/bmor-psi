import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsShell
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsSingle
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPGlobal079
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Sieve

/- Adapted from Pascadi2025TriplyWellFactorable5over8.Global079,
   Goldbach-Proofs contributors, yiffyi, Apache-2.0, revision
   2c186563df257c6465cdc194c067fee8eccb94c5.
   Flexible shells with a common lower cutoff and a fixed positive even shift. -/

open private Pascal.Global.psi_grh from Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPGlobal079
open private Pascal.Global.psi_coprime_gap from Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPGlobal079
open private Pascal.Global.totient_average from Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPGlobal079

noncomputable section
namespace PS
open Finset Filter WangSieve Dyadic2k.RI ArithmeticFunction
open scoped Classical

private theorem ext_sum_support (s t : Finset ℕ) (f : ℕ → ℝ)
    (h : ∀ q, f q ≠ 0 → (q ∈ s ↔ q ∈ t)) :
    ∑ q ∈ s, f q = ∑ q ∈ t, f q := by
  have he : s.filter (fun q => f q ≠ 0) = t.filter (fun q => f q ≠ 0) := by
    ext q
    by_cases hq : f q ≠ 0
    · simp only [mem_filter, h q hq]
    · simp [hq]
  rw [← sum_filter_ne_zero, he, sum_filter_ne_zero]

private theorem shift_weights {k N B : ℕ} (hs : Special k N) (hcut : 2*k ≤ cut N)
    (w : ArithmeticFunction ℝ) (hw : WangSieve.Supported B w) (hc : ∀ q, w q ≠ 0 → N.Coprime q) :
    let s := (Icc 1 B).filter (fun q => q.Coprime (2*k))
    weighted k N w - (N:ℝ) * oddTotientMass B w =
      ∑ q ∈ s, w q * ((∑ n ∈ (dom N).filter (fun n => n % q = (2*k) % q),
        vonMangoldt n) - (N:ℝ) / q.totient) := by
  intro s
  obtain ⟨l, _, hN⟩ := hs
  have hmem (q : ℕ) (hq : w q ≠ 0) : q ∈ oddModuli B ∧ q ∈ s := by
    have h : Odd q ∧ q ≤ B := Classical.byContradiction fun he => hq (hw _ he)
    have hi : q ∈ Icc 1 B := mem_Icc.mpr ⟨h.1.pos, h.2⟩
    exact ⟨mem_filter.mpr ⟨hi, h.1⟩, mem_filter.mpr
      ⟨hi, (hc q hq).symm.of_dvd_right (show 2*k ∣ N from ⟨l, hN⟩)⟩⟩
  have hmass : oddTotientMass B w = ∑ q ∈ s, w q / q.totient := by
    refine ext_sum_support _ _ _ fun q hq => ?_
    have h := hmem q (fun hh => hq (by simp [hh]))
    exact iff_of_true h.1 h.2
  have hsum : weighted k N w = ∑ q ∈ s, w q *
      ∑ n ∈ (dom N).filter (fun n => n % q = (2*k) % q), vonMangoldt n := by
    simp only [sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    refine sum_congr rfl fun n hn => ?_
    have hlt := hcut.trans_lt (mem_Ioc.mp hn).1
    have hd : divisorSum w (n-2*k) =
        ∑ q ∈ s.filter (fun q => n % q = (2*k) % q), w q := by
      refine ext_sum_support _ _ _ fun q hq => ?_
      have hm := (hmem q hq).2
      rw [Nat.mem_divisors, mem_filter, and_iff_right hm,
        and_iff_left (Nat.sub_ne_zero_of_lt hlt), ← Nat.modEq_iff_dvd' hlt.le]
      exact eq_comm
    rw [hd, sum_filter, mul_sum]
    refine sum_congr rfl fun q _ => ?_
    rw [mul_ite, mul_zero, mul_comm (vonMangoldt n)]
  rw [hsum, hmass, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun q _ => by ring

private theorem mass_dom {N q : ℕ} {C : ℝ} (hN : 1 ≤ (N:ℝ))
    (hW : cut N ≤ N) (hl : 1 ≤ Real.log N) (hC : 0 < C)
    (hψ : |(∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), vonMangoldt n)-(N:ℝ)| ≤
      (C+4)*Real.sqrt N*(Real.log N)^2) :
    |(∑ n ∈ (dom N).filter (fun n => n.Coprime q), vonMangoldt n)-(N:ℝ)| ≤
      (C+5)*(N:ℝ)^(99999/100000:ℝ)*(Real.log N)^2 := by
  let S := (Icc 1 (cut N)).filter (fun n => n.Coprime q)
  let V := (dom N).filter (fun n => n.Coprime q)
  have hd : Disjoint V S := by
    apply disjoint_left.mpr
    intro n hn hn'
    exact (mem_Ioc.mp (mem_filter.mp hn).1).1.not_ge (mem_Icc.mp (mem_filter.mp hn').1).2
  have he : (Icc 1 N).filter (fun n => n.Coprime q) = V ∪ S := by
    ext n
    simp only [V, S, dom, mem_filter, mem_Icc, mem_Ioc, mem_union]
    omega
  have hp : 0 ≤ ∑ n ∈ S, vonMangoldt n := sum_nonneg fun _ _ => vonMangoldt_nonneg
  have hu : ∑ n ∈ S, vonMangoldt n ≤ (N:ℝ)^(99999/100000:ℝ)*(Real.log N)^2 := by
    calc
      _ ≤ ∑ n ∈ Icc 1 (cut N), vonMangoldt n :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => vonMangoldt_nonneg
      _ ≤ ∑ _ ∈ Icc 1 (cut N), Real.log N := by
        refine sum_le_sum fun n hn => vonMangoldt_le_log.trans (Real.log_le_log ?_ ?_)
        · exact Nat.cast_pos.mpr (mem_Icc.mp hn).1
        · exact Nat.cast_le.mpr ((mem_Icc.mp hn).2.trans hW)
      _ = (cut N:ℝ)*Real.log N := by simp [Nat.card_Icc]
      _ ≤ _ := mul_le_mul (Nat.floor_le (by positivity)) (by nlinarith) (by linarith)
        (by positivity)
  have hr : Real.sqrt N ≤ (N:ℝ)^(99999/100000:ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hN (by norm_num)
  rw [he, sum_union hd] at hψ
  change |(∑ n ∈ V, vonMangoldt n) - (N:ℝ)| ≤ _
  rw [abs_le] at hψ ⊢
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr
    (by positivity : 0 ≤ C+4)) (sq_nonneg (Real.log N))
  constructor <;> linarith only [hψ.1, hψ.2, hb, hp, hu]

open Goldbach.Dyadic2k.HighModulus

private theorem dom_kernel (a q N : ℕ) :
    (∑ n ∈ (dom N).filter (fun n => n % q = a % q), vonMangoldt n) -
      (N:ℝ)/(q.totient:ℝ) =
      (∑ n ∈ dom N, vonMangoldt n * hbKernel a q n) +
      ((∑ n ∈ (dom N).filter (fun n => n.Coprime q), vonMangoldt n)-(N:ℝ)) /
        (q.totient:ℝ) := by
  unfold hbKernel
  simp only [sum_filter, mul_sub, sum_sub_distrib, mul_ite, mul_one, mul_zero,
    div_eq_mul_inv]
  have he (n : ℕ) :
      (if n.Coprime q then vonMangoldt n * (q.totient:ℝ)⁻¹ else 0) =
        (if n.Coprime q then vonMangoldt n else 0)*(q.totient:ℝ)⁻¹ := by
    split_ifs <;> simp
  simp_rw [he, ← sum_mul]
  ring

private theorem compare_center {k N B : ℕ} {C : ℝ} (hN : 1 ≤ (N:ℝ))
    (hs : Special k N) (hcut : 2*k ≤ cut N) (hW : cut N ≤ N) (hl : 1 ≤ Real.log N)
    (hC : 0 < C) (w : ArithmeticFunction ℝ) (hw : WangSieve.Supported B w)
    (hc : ∀ q, w q ≠ 0 → N.Coprime q) (habs : ∀ q, 1 ≤ q → |w q| ≤ 1)
    (hψ : ∀ q : ℕ, 1 ≤ q → q ≤ B →
      |(∑ n ∈ (Icc 1 N).filter (fun n => n.Coprime q), vonMangoldt n)-(N:ℝ)| ≤
      (C+4)*Real.sqrt N*(Real.log N)^2)
    (htot : (∑ q ∈ (Icc 1 B).filter (fun q => q.Coprime (2*k)),
      (1:ℝ)/q.totient) ≤ 4*(Real.log N)^2) :
    |weighted k N w - (N:ℝ) * oddTotientMass B w -
      ∑ q ∈ (Icc 1 B).filter (fun q => q.Coprime (2*k)), w q *
        ∑ n ∈ dom N, vonMangoldt n * hbKernel (2*k) q n| ≤
      4*(C+5)*(N:ℝ)^(99999/100000:ℝ)*(Real.log N)^4 := by
  let s := (Icc 1 B).filter (fun q => q.Coprime (2*k))
  let c := (C+5)*(N:ℝ)^(99999/100000:ℝ)*(Real.log N)^2
  rw [shift_weights hs hcut w hw hc, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ q ∈ s, c*((1:ℝ)/q.totient) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hq₁,hq₂⟩ := mem_Icc.mp (mem_filter.mp hq).1
      rw [dom_kernel, mul_add, add_sub_cancel_left, abs_mul, abs_div,
        abs_of_nonneg (show (0:ℝ) ≤ q.totient by positivity), ← div_eq_mul_one_div]
      exact (mul_le_of_le_one_left (by positivity) (habs q hq₁)).trans
        (div_le_div_of_nonneg_right (mass_dom hN hW hl hC (hψ q hq₁ hq₂)) (by positivity))
    _ ≤ c*(4*(Real.log N)^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left htot (by unfold c; positivity)
    _ = _ := by unfold c; ring

private theorem shell_scale {N B H : ℕ} (hN : 1 ≤ (N:ℝ)) (hl : 1 ≤ Real.log N)
    (hB : (B:ℝ) ≤ (N:ℝ)^(0.6249:ℝ)) (hH : cut N < H) :
    (B:ℝ) ≤ (H:ℝ)^(5/8-1/1000000:ℝ) ∧
      (H:ℝ)/Real.log H^2 ≤ (4/Real.log N^2)*H := by
  have hpow : (N:ℝ)^(99999/100000:ℝ) ≤ H :=
    ((Nat.floor_lt (by positivity)).mp hH).le
  constructor
  · refine hB.trans ((Real.rpow_le_rpow_of_exponent_le hN
      (show (0.6249:ℝ) ≤ (99999/100000)*(5/8-1/1000000) by norm_num)).trans ?_)
    rw [Real.rpow_mul (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
  · have hpos := zero_lt_one.trans_le hN
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos _) hpow
    rw [Real.log_rpow hpos] at hlog
    have hhalf : Real.log N / 2 ≤ Real.log H := by linarith
    have hh : 0 < Real.log N / 2 := by linarith
    calc
      _ ≤ (H:ℝ)/(Real.log N / 2)^2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hh.le hhalf _)
      _ = _ := by rw [div_pow, div_div_eq_mul_div]; ring

private theorem finish_comparison (hhalf : ∀ N : ℕ, 1/2 ≤ WangSieve.sing N)
    {N : ℕ} {C ε d v : ℝ} (he : 0 < ε)
    (hl : 1 ≤ Real.log N) (hl' : 18/ε ≤ Real.log N)
    (ha : 4*(C+5)*(N:ℝ)^(99999/100000:ℝ) ≤ (N:ℝ)/Real.log N^6)
    (h₁ : |d - v| ≤ 4*(C+5)*(N:ℝ)^(99999/100000:ℝ)*(Real.log N)^4)
    (h₂ : |v| ≤ 2*(4/Real.log N^2)*N) : |d| ≤ ε * WangSieve.base N := by
  have hpos : 0 < Real.log N := zero_lt_one.trans_le hl
  have hc : 9 ≤ ε * WangSieve.sing N * Real.log N := by
    have h := mul_le_mul_of_nonneg_left (hhalf N)
      (mul_nonneg he.le hpos.le)
    linarith only [(div_le_iff₀ he).mp hl', h]
  calc
    |d| = |d - v + v| := by rw [sub_add_cancel]
    _ ≤ _ := abs_add_le _ _
    _ ≤ ((N:ℝ)/Real.log N^6)*(Real.log N)^4 + 2*(4/Real.log N^2)*N :=
      by exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_right ha (by positivity))) h₂
    _ = 9 * ((N:ℝ)/Real.log N^2) := by field_simp; ring
    _ ≤ (ε * WangSieve.sing N * Real.log N) * ((N:ℝ)/Real.log N^2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by unfold WangSieve.base; field_simp

set_option maxHeartbeats 1000000 in
theorem distribution (hsh : ∀ L : ℕ, Pascal.Prime.FlexTypeII L)
    (hhalf : ∀ N : ℕ, 1/2 ≤ WangSieve.sing N)
    (k : ℕ) (hk : 1 ≤ k) (L : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Special k N → ∀ B : ℕ, (B:ℝ) ≤ (N:ℝ)^(0.6249:ℝ) →
      ∀ w : ArithmeticFunction ℝ, WangSieve.Supported B w →
      (∀ q, w q ≠ 0 → N.Coprime q) →
      (∀ H : ℕ, cut N < H → H ≤ N → Pascal.Prime.Flexible (1/1000000) L H (B:ℝ) w) →
      |weighted k N w - (N:ℝ) * oddTotientMass B w| ≤ ε * WangSieve.base N := by
  obtain ⟨C,hC,hψ⟩ := Pascal.Global.psi_grh
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp
    (Pascal.Prime.eventually_flex_shell LFunction_eq_zero_re (hsh L) (2*k) 2
      (by omega) (η := 1/1000000) (by norm_num) (by norm_num))
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hlog := Real.tendsto_log_atTop.comp ht
  have hcut := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99999/100000)).comp ht
  filter_upwards [ht.eventually_ge_atTop 2, hlog.eventually_ge_atTop 1,
    hlog.eventually_ge_atTop (18/ε), hcut.eventually_ge_atTop ((max N₀ (2*k):ℕ):ℝ),
    ht.eventually (Pascal.Global.power_absorb_eventually (4*(C+5)) 6 (by norm_num : (99999/100000:ℝ)<1))]
    with N hN hl hl' hfloor ha
  intro hs B hB w hw hc hflex
  change 2 ≤ (N:ℝ) at hN
  change 1 ≤ Real.log N at hl
  have hx : 1 < (N:ℝ) := by linarith
  have hW : cut N < N := (Nat.floor_lt (by positivity)).mpr
    (Real.rpow_lt_self_of_one_lt hx (by norm_num))
  have hw₀ : max N₀ (2*k) ≤ cut N := Nat.le_floor hfloor
  have hw₁ : 2*k ≤ cut N := (le_max_right _ _).trans hw₀
  have hBN : (B:ℝ) ≤ N :=
    (hB.trans (Real.rpow_le_rpow_of_exponent_le hx.le (by norm_num : (0.6249:ℝ) ≤ 1))).trans_eq
      (Real.rpow_one _)
  apply finish_comparison hhalf (v := Pascal.Global.centered (2*k) B w (dom N)) he hl hl' ha
  · rw [Pascal.Global.centered, Pascal.Prime.sourceModuli, Nat.floor_natCast]
    refine compare_center hx.le hs hw₁ hW.le hl hC w hw hc
      (hflex N hW le_rfl).abs_le ?_ ?_
    · intro q hq hqB
      have hqN := (Nat.cast_le.mpr hqB : (q:ℝ) ≤ B).trans hBN
      simpa only [Nat.floor_natCast] using
        Pascal.Global.psi_coprime_gap hx.le hl (hψ N hN) q hq hqN
    · simpa only [Pascal.Prime.sourceModuli, Nat.floor_natCast] using
        Pascal.Global.totient_average hx.le hl hBN (2*k)
  · refine Pascal.Global.centered_of_dyadic_shells (2*k) (cut N) N B w (by positivity) ?_
    intro H hH hHN
    obtain ⟨hQ,hpay⟩ := shell_scale hx.le hl hB hH
    have hstart := (le_max_left _ _).trans (hw₀.trans hH.le)
    exact (hN₀ H hstart (max (cut N) (H/2)) H (hw₁.trans (le_max_left _ _))
      (le_max_right _ _) le_rfl B w hQ (hflex H hH hHN)).trans hpay

end PS
end
