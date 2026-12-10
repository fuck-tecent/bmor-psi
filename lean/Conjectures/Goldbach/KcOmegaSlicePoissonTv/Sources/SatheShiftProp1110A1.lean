import Mathlib
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.ChainPattern
import Conjectures.Goldbach.KcOmegaSlicePoissonTv.Sources.SatheShiftEuler

-- Source: KcOmegaSatheShift.Prop1110W by whyself.
section
namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped Classical

lemma twin_factor_pos (p : ℕ) :
    0 < (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1) := by
  split_ifs with h
  · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
    have h1 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have h2 : 1 / ((p : ℝ) - 1) ^ 2 ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h1
    linarith
  · norm_num

lemma twin_log_bound (p : ℕ) :
    ‖Real.log (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)‖ ≤
      5 * (1 / (p : ℝ) ^ 2) := by
  split_ifs with h
  · have hp : (3 : ℝ) ≤ p := by exact_mod_cast h.2
    set x : ℝ := 1 / ((p : ℝ) - 1) ^ 2 with hx
    have hx0 : 0 ≤ x := by positivity
    have h4 : (4 : ℝ) ≤ ((p : ℝ) - 1) ^ 2 := by nlinarith
    have hx4 : x ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) h4
    have hpos : 0 < 1 - x := by linarith
    have hle0 : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    have hge : 1 - (1 - x)⁻¹ ≤ Real.log (1 - x) := Real.one_sub_inv_le_log_of_pos hpos
    have hinv : (1 - x)⁻¹ ≤ 1 + 2 * x := by
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith
    rw [Real.norm_eq_abs, abs_of_nonpos hle0]
    have hxp : x ≤ 9 / 4 * (1 / (p : ℝ) ^ 2) := by
      rw [hx, div_le_iff₀ (by positivity)]
      have : (4 : ℝ) * (p : ℝ) ^ 2 ≤ 9 * ((p : ℝ) - 1) ^ 2 := by nlinarith
      field_simp
      nlinarith
    nlinarith
  · simp

lemma C2_pos : 0 < C2 := by
  have hs : Summable (fun p : ℕ =>
      Real.log (if Nat.Prime p ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1)) :=
    Summable.of_norm_bounded ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left 5)
      twin_log_bound
  rw [C2, ← Real.rexp_tsum_eq_tprod twin_factor_pos hs]
  exact Real.exp_pos _

lemma Sb_ge (b : ℤ) : 2 * C2 ≤ Sb b := by
  rw [Sb]
  have h1 : 1 ≤ ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p),
      ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    refine Finset.prod_induction _ (fun x => 1 ≤ x)
      (fun a c ha hc => one_le_mul_of_one_le_of_one_le ha hc) le_rfl ?_
    intro p hp
    have h2 : (2 : ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have := C2_pos
  nlinarith

lemma Sb_pos (b : ℤ) : 0 < Sb b := lt_of_lt_of_le (by linarith [C2_pos]) (Sb_ge b)

lemma Sb_nonneg (b : ℤ) : 0 ≤ Sb b := (Sb_pos b).le

lemma sb_nonneg (b : ℤ) : 0 ≤ sb b := by
  unfold sb
  exact Finset.sum_nonneg fun p _ => by positivity

lemma lt_pR (R : ℝ) : R < (pR R : ℝ) := by
  have hne : {p : ℕ | Nat.Prime p ∧ R < (p : ℝ)}.Nonempty := by
    obtain ⟨p, hp1, hp2⟩ := Nat.exists_infinite_primes (⌈R⌉₊ + 1)
    refine ⟨p, hp2, ?_⟩
    have h1 : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
    have h2 : ((⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
    push_cast at h2
    linarith
  exact (Nat.sInf_mem hne).2

lemma primes_le_R_of_le_mid (R : ℝ) (p : ℕ) (hp : p.Prime)
    (hpR : (p : ℝ) ≤ (R + (pR R : ℝ)) / 2) : (p : ℝ) ≤ R := by
  by_contra h
  push Not at h
  have hle : pR R ≤ p := Nat.sInf_le ⟨hp, h⟩
  have hleR : (pR R : ℝ) ≤ p := by exact_mod_cast hle
  linarith

lemma RCond_dvd {b : ℤ} {R : ℝ} (hRC : RCond false b R) :
    ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ R → (p : ℤ) ∣ b := by
  have hlt : R < (Pb b : ℝ) := by
    rcases hRC with h | h
    · exact absurd h (by decide)
    · exact h
  intro p hp hpR
  by_contra hndvd
  have hle : Pb b ≤ p := Nat.sInf_le ⟨hp, hndvd⟩
  have hleR : (Pb b : ℝ) ≤ p := by exact_mod_cast hle
  linarith

lemma RCond_dvd_mid {b : ℤ} {R : ℝ} (hRC : RCond false b R) :
    ∀ p : ℕ, Nat.Prime p → (p : ℝ) ≤ (R + (pR R : ℝ)) / 2 → (p : ℤ) ∣ b :=
  fun p hp hpR => RCond_dvd hRC p hp (primes_le_R_of_le_mid R p hp hpR)

lemma rp_cast (j v : ℕ) (h : 1 ≤ j - 1 - v) :
    (((j - 1 - v : ℕ) : ℝ)) = (j : ℝ) - 1 - (v : ℝ) := by
  have h1 : v ≤ j - 1 := by omega
  have h2 : 1 ≤ j := by omega
  rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_one]

lemma shiftNat_eq_of_gt {b : ℤ} {p : ℕ} (hp : Int.natAbs b < p) :
    0 < (p : ℤ) - b ∧ ((shiftNat b p : ℕ) : ℤ) = (p : ℤ) - b ∧
      1 ≤ shiftNat b p ∧ shiftNat b p ≤ p + Int.natAbs b := by
  have hba : b ≤ (Int.natAbs b : ℤ) := Int.le_natAbs
  have hba2 : -(Int.natAbs b : ℤ) ≤ b := by
    have := Int.neg_le_of_neg_le (Int.le_natAbs (a := -b))
    simpa [Int.natAbs_neg] using this
  have hpZ : (Int.natAbs b : ℤ) < (p : ℤ) := by exact_mod_cast hp
  have hpos : 0 < (p : ℤ) - b := by omega
  have heq : ((shiftNat b p : ℕ) : ℤ) = (p : ℤ) - b := by
    unfold shiftNat
    exact Int.natAbs_of_nonneg hpos.le
  refine ⟨hpos, heq, ?_, ?_⟩
  · omega
  · omega

lemma shiftNat_injOn (b : ℤ) :
    Set.InjOn (shiftNat b) {p : ℕ | Int.natAbs b < p} := by
  intro p hp q hq heq
  have hp' := (shiftNat_eq_of_gt hp).2.1
  have hq' := (shiftNat_eq_of_gt hq).2.1
  have hZ : (p : ℤ) - b = (q : ℤ) - b := by
    rw [← hp', ← hq', heq]
  have hpq : (p : ℤ) = (q : ℤ) := by linarith
  exact_mod_cast hpq

lemma ev_log_ge (c : ℝ) : ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → c ≤ Real.log (x : ℝ) := by
  have h := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
    (eventually_ge_atTop c)
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp h
  exact ⟨x0, fun x hx => hx0 x hx⟩

lemma ev_log2_ge (c : ℝ) : ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → c ≤ Real.log (Real.log (x : ℝ)) := by
  have h := (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R := ℝ)))).eventually (eventually_ge_atTop c)
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp h
  exact ⟨x0, fun x hx => hx0 x hx⟩

lemma sb_small (b : ℤ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      1 ≤ Real.log (Real.log (x : ℝ)) ∧ sb b ≤ δ * Real.log (Real.log (x : ℝ)) := by
  obtain ⟨x0, hx0⟩ := ev_log2_ge (max 1 (sb b / δ))
  refine ⟨x0, fun x hx => ?_⟩
  have h := hx0 x hx
  refine ⟨le_trans (le_max_left _ _) h, ?_⟩
  have h1 : sb b / δ ≤ Real.log (Real.log (x : ℝ)) := le_trans (le_max_right _ _) h
  linarith [(div_le_iff₀ hδ).mp h1]

lemma mpow_fact_lower (R : ℝ) (hR : 0 < R) (m L2 : ℝ) (r : ℕ) (hL2 : 1 ≤ L2) (hm : L2 / 2 ≤ m)
    (hr1 : 1 ≤ r) (hr : (r : ℝ) ≤ R * L2) :
    Real.exp (-(R * Real.log (2 * R + 1)) * L2) ≤ m ^ r / (Nat.factorial r : ℝ) := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr1
  have hm0 : 0 < m := by linarith
  have hfac : (Nat.factorial r : ℝ) ≤ (r : ℝ) ^ r := by exact_mod_cast Nat.factorial_le_pow r
  have hs0 : (0 : ℝ) < 1 / (2 * R + 1) := by positivity
  have hs1 : 1 / (2 * R + 1) ≤ (1 : ℝ) := by
    rw [div_le_one (by positivity)]
    linarith
  have ht : 1 / (2 * R + 1) ≤ m / r := by
    rw [div_le_div_iff₀ (by positivity) hr0]
    nlinarith
  calc Real.exp (-(R * Real.log (2 * R + 1)) * L2)
      = (1 / (2 * R + 1)) ^ (R * L2) := by
        rw [Real.rpow_def_of_pos hs0, one_div, Real.log_inv]
        ring_nf
    _ ≤ (1 / (2 * R + 1)) ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hr
    _ = (1 / (2 * R + 1)) ^ r := Real.rpow_natCast _ _
    _ ≤ (m / r) ^ r := pow_le_pow_left₀ hs0.le ht r
    _ = m ^ r / (r : ℝ) ^ r := div_pow _ _ _
    _ ≤ m ^ r / (Nat.factorial r : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hfac

lemma Hstar_lower (b : ℤ) (R : ℝ) (hR : 0 < R) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      1 ≤ Real.log (Real.log (x : ℝ)) ∧
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ R * Real.log (Real.log (x : ℝ)) →
        2 * C2 * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1)) - 2) ≤ Hstar b x r := by
  obtain ⟨x0, hx0⟩ := sb_small b (1 / 2) (by norm_num)
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨hL2, hs⟩ := hx0 x hx
  refine ⟨hL2, fun r hr1 hr => ?_⟩
  set L := Real.log (x : ℝ) with hLdef
  set L2 := Real.log L with hL2def
  have hL0 : 0 ≤ L := Real.log_natCast_nonneg x
  have hLpos : 0 < L := by
    rcases hL0.lt_or_eq with h | h
    · exact h
    · have : L2 = 0 := by rw [hL2def, ← h, Real.log_zero]
      linarith
  have hm : L2 / 2 ≤ mb b x := by
    rw [mb]
    linarith
  have hk := mpow_fact_lower R hR (mb b x) L2 r hL2 hm hr1 hr
  have hexp : Real.exp (-(R * Real.log (2 * R + 1)) * L2) = L ^ (-(R * Real.log (2 * R + 1))) := by
    rw [Real.rpow_def_of_pos hLpos, hL2def]
    ring_nf
  rw [hexp] at hk
  have hpow : L ^ (-(R * Real.log (2 * R + 1)) - 2) = L ^ (-(R * Real.log (2 * R + 1))) / L ^ 2 := by
    rw [Real.rpow_sub hLpos, Real.rpow_two]
  have hS := Sb_ge b
  have hC := C2_pos
  have hx0' : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hfac : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hLsq : 0 < L ^ 2 := by positivity
  have hq0 : 0 ≤ L ^ (-(R * Real.log (2 * R + 1))) := Real.rpow_nonneg hL0 _
  rw [Hstar, hpow]
  have e1 : Sb b * (x : ℝ) * mb b x ^ r / ((Nat.factorial r : ℝ) * L ^ 2) =
      Sb b * (x : ℝ) * (mb b x ^ r / (Nat.factorial r : ℝ)) / L ^ 2 := by
    field_simp
  have e2 : 2 * C2 * (x : ℝ) * (L ^ (-(R * Real.log (2 * R + 1))) / L ^ 2) =
      2 * C2 * (x : ℝ) * L ^ (-(R * Real.log (2 * R + 1))) / L ^ 2 := by ring
  rw [e1, e2]
  apply div_le_div_of_nonneg_right _ hLsq.le
  have := Sb_nonneg b
  exact mul_le_mul (mul_le_mul_of_nonneg_right hS hx0') hk hq0 (by positivity)

lemma tele_sum (Y : ℕ) (hY : 1 ≤ Y) : ∀ M : ℕ,
    ∑ l ∈ Finset.Ioc Y M, (1 : ℝ) / (l : ℝ) ^ 2 ≤ 1 / (Y : ℝ) - 1 / (max M Y : ℝ) := by
  intro M
  induction M with
  | zero =>
    have : Finset.Ioc Y 0 = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    simp
  | succ M ih =>
    by_cases hMY : M + 1 ≤ Y
    · have : Finset.Ioc Y (M + 1) = ∅ := Finset.Ioc_eq_empty (by omega)
      rw [this, Finset.sum_empty, max_eq_right (by exact_mod_cast hMY)]
      simp
    · have hYM : Y ≤ M := by omega
      rw [Finset.sum_Ioc_succ_top hYM]
      rw [max_eq_left (by exact_mod_cast hYM)] at ih
      have hM1 : (Y : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Y ≤ M + 1)
      rw [max_eq_left hM1]
      have hM0 : (1 : ℝ) ≤ M := by exact_mod_cast (le_trans hY hYM)
      have key : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
          (by positivity)]
        nlinarith
      linarith

lemma bad_count (N Y : ℕ) (hY : 1 ≤ Y) :
    ((((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧
      ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n)).card : ℕ) : ℝ) ≤ (N : ℝ) / (Y : ℝ) := by
  have hsub : (Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧
      ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n) ⊆
      (Finset.Ioc Y N).biUnion (fun l => (Finset.range (N + 1)).filter
        (fun n => n ≠ 0 ∧ l ^ 2 ∣ n)) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_range] at hn
    obtain ⟨hnN, hn0, l, hl, hYl, hdvd⟩ := hn
    rw [Finset.mem_biUnion]
    have hl2 : l ≤ l ^ 2 := by nlinarith [hl.two_le]
    have hln : l ^ 2 ≤ n := Nat.le_of_dvd (by omega) hdvd
    refine ⟨l, Finset.mem_Ioc.mpr ⟨hYl, by omega⟩, ?_⟩
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨hnN, hn0, hdvd⟩
  have hc := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hc' : (((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧
      ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n)).card : ℝ) ≤
      ∑ l ∈ Finset.Ioc Y N, ((N / l ^ 2 : ℕ) : ℝ) := by
    have h2 : ∀ l, ((Finset.range (N + 1)).filter (fun n => n ≠ 0 ∧ l ^ 2 ∣ n)).card = N / l ^ 2 :=
      fun l => Nat.card_multiples' N (l ^ 2)
    simp only [h2] at hc
    exact_mod_cast hc
  refine hc'.trans ?_
  calc ∑ l ∈ Finset.Ioc Y N, ((N / l ^ 2 : ℕ) : ℝ)
      ≤ ∑ l ∈ Finset.Ioc Y N, (N : ℝ) * (1 / (l : ℝ) ^ 2) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have := Nat.cast_div_le (α := ℝ) (m := N) (n := l ^ 2)
        push_cast at this
        rw [mul_one_div]
        exact this
    _ = (N : ℝ) * ∑ l ∈ Finset.Ioc Y N, 1 / (l : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (N : ℝ) * (1 / (Y : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        have := tele_sum Y hY N
        have h3 : 0 ≤ 1 / (max (N : ℝ) (Y : ℝ)) := by positivity
        linarith
    _ = (N : ℝ) / (Y : ℝ) := by ring

lemma mem_markP (lam0 : ℝ) (b : ℤ) (i p : ℕ) :
    p ∈ markP lam0 b i ↔ Nat.Prime p ∧
      Real.exp (((2 : ℕ) ^ (i - 1) : ℝ) * lam0) < (p : ℝ) ∧
      (p : ℝ) ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) ∧ ¬ ((p : ℤ) ∣ b) := by
  unfold markP
  rw [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h1, h2, h3, h4⟩
    have := Nat.le_floor h3
    omega

lemma AJ_pos {lam0 : ℝ} {b : ℤ} {J : Finset ℕ} {a : ℕ} (ha : a ∈ AJ lam0 b J) : 1 ≤ a := by
  unfold AJ at ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  apply Nat.one_le_iff_ne_zero.mpr
  rw [Finset.prod_ne_zero_iff]
  intro j _
  have hm := (mem_markP lam0 b j (f j)).mp (Fintype.mem_piFinset.mp hf j)
  exact hm.1.ne_zero

lemma gJ_nonneg (lam0 : ℝ) (b : ℤ) (B : ℕ) (J : Finset ℕ) (h : ℕ) : 0 ≤ gJ lam0 b B J h := by
  unfold gJ
  apply mul_nonneg
  · exact Finset.prod_nonneg fun i _ => by split_ifs <;> norm_num
  · exact Finset.prod_nonneg fun i _ => by positivity

lemma gJ_le_one (lam0 : ℝ) (b : ℤ) (B : ℕ) (J : Finset ℕ) (h : ℕ) : gJ lam0 b B J h ≤ 1 := by
  unfold gJ
  have h1 : (∏ i ∈ ZJ B J, if omegaI lam0 b i h = 0 then (1 : ℝ) else 0) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro i _; split_ifs <;> norm_num
    · intro i _; split_ifs <;> norm_num
  have h20 : 0 ≤ ∏ j ∈ J, (1 : ℝ) / ((omegaI lam0 b j h : ℝ) + 1) :=
    Finset.prod_nonneg fun i _ => by positivity
  have h2 : (∏ j ∈ J, (1 : ℝ) / ((omegaI lam0 b j h : ℝ) + 1)) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro i _; positivity
    · intro i _
      rw [div_le_one (by positivity)]
      have : (0 : ℝ) ≤ (omegaI lam0 b i h : ℝ) := Nat.cast_nonneg _
      linarith
  calc (∏ i ∈ ZJ B J, if omegaI lam0 b i h = 0 then (1 : ℝ) else 0) *
        ∏ j ∈ J, 1 / ((omegaI lam0 b j h : ℝ) + 1)
      ≤ 1 * 1 := mul_le_mul h1 h2 h20 zero_le_one
    _ = 1 := one_mul 1

lemma cStar_nonneg (flat : Bool) (lam0 : ℝ) (b : ℤ) (B k r : ℕ) (J : Finset ℕ) (d : ℕ) :
    0 ≤ cStar flat lam0 b B k r J d := by
  unfold cStar
  have h0 := gJ_nonneg lam0 b B J d
  split_ifs <;> simp [h0]

lemma cStar_le (flat : Bool) (lam0 : ℝ) (b : ℤ) (B k r : ℕ) (J : Finset ℕ) (d : ℕ) :
    cStar flat lam0 b B k r J d ≤ gJ lam0 b B J d := by
  unfold cStar
  have h0 := gJ_nonneg lam0 b B J d
  split_ifs <;> simp [h0]

lemma cStar_abs_le (flat : Bool) (lam0 : ℝ) (b : ℤ) (B k r : ℕ) (J : Finset ℕ) (d : ℕ) :
    |cStar flat lam0 b B k r J d| ≤ 1 := by
  rw [abs_of_nonneg (cStar_nonneg _ _ _ _ _ _ _ _)]
  exact (cStar_le _ _ _ _ _ _ _ _).trans (gJ_le_one _ _ _ _ _)

lemma cStar_coprime (flat : Bool) (lam0 : ℝ) (b : ℤ) (B k r : ℕ) (J : Finset ℕ) (d : ℕ)
    (h : cStar flat lam0 b B k r J d ≠ 0) : Nat.Coprime d (Int.natAbs b) := by
  unfold cStar at h
  split_ifs at h with hc
  · exact hc.2
  · exact hc.2
  · exact hc.2
  · exact absurd rfl h

lemma cLam_nonneg (lam : ℝ) (x : ℕ) (cs : ℕ → ℝ) (hcs : ∀ d, 0 ≤ cs d) (n : ℕ) :
    0 ≤ cLam lam x cs n := by
  unfold cLam
  split_ifs
  · exact hcs _
  · exact le_rfl

lemma Pplus_mem (m : ℕ) (y : ℝ) (hy : 1 ≤ y) (h : y < (Pplus m : ℝ)) :
    Pplus m ∈ m.primeFactors := by
  unfold Pplus at h ⊢
  split_ifs with hne
  · exact Finset.max'_mem _ _
  · simp only [hne, ↓reduceDIte] at h
    push_cast at h
    linarith

lemma omegaI_mul (lam0 : ℝ) (b : ℤ) (i d q : ℕ) (hq : q.Prime)
    (hqi : Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) < (q : ℝ)) (hd : d ≠ 0) :
    omegaI lam0 b i (d * q) = omegaI lam0 b i d := by
  unfold omegaI
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨_, hpr, hlo, hhi, hb, hdvd⟩
    have hpd : p ∣ d := by
      rcases (Nat.Prime.dvd_mul hpr).mp hdvd with h | h
      · exact h
      · have hpq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hq).mp h
        subst hpq
        linarith
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpd), hpr, hlo, hhi, hb, hpd⟩
  · rintro ⟨_, hpr, hlo, hhi, hb, hpd⟩
    have hdq : d ≤ d * q := Nat.le_mul_of_pos_right d hq.pos
    have hpd' : p ≤ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hpd
    exact ⟨by omega, hpr, hlo, hhi, hb, Dvd.dvd.mul_right hpd q⟩

lemma chains_sub {k B : ℕ} {J : Finset ℕ} (hJ : J ∈ chains k B) :
    J ⊆ Finset.Icc 1 B ∧ J.card = k := by
  unfold chains at hJ
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
  exact hJ.1

lemma chains_empty {k B : ℕ} (h : B < k) : chains k B = ∅ := by
  unfold chains
  rw [Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.filter_empty]

lemma gJ_mul (lam0 : ℝ) (b : ℤ) (B k : ℕ) (J : Finset ℕ) (hJ : J ∈ chains k B) (d q : ℕ)
    (hq : q.Prime)
    (hqB : ∀ i, 1 ≤ i → i ≤ B → Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) < (q : ℝ)) (hd : d ≠ 0) :
    gJ lam0 b B J (d * q) = gJ lam0 b B J d := by
  have hJB := (chains_sub hJ).1
  unfold gJ
  congr 1
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i ∈ Finset.Icc 1 B := (Finset.mem_filter.mp hi).1
    rw [Finset.mem_Icc] at hi'
    rw [omegaI_mul lam0 b i d q hq (hqB i hi'.1 hi'.2) hd]
  · refine Finset.prod_congr rfl fun i hi => ?_
    have hi' := Finset.mem_Icc.mp (hJB hi)
    rw [omegaI_mul lam0 b i d q hq (hqB i hi'.1 hi'.2) hd]

def MarksBelow (lam lam0 : ℝ) (x B : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ B → Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) < (x : ℝ) ^ lam

lemma cLam_le_gJ (flat : Bool) (lam lam0 : ℝ) (b : ℤ) (B k r x : ℕ) (J : Finset ℕ)
    (hJ : J ∈ chains k B) (hx1 : 1 ≤ (x : ℝ) ^ lam) (hM : MarksBelow lam lam0 x B) (m : ℕ) :
    cLam lam x (cStar flat lam0 b B k r J) m ≤ gJ lam0 b B J m := by
  unfold cLam
  split_ifs with h
  · have hq := Pplus_mem m _ hx1 h
    have hqp : (Pplus m).Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : Pplus m ∣ m := Nat.dvd_of_mem_primeFactors hq
    have hm0 : m ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
    have hd0 : m / Pplus m ≠ 0 := by
      intro h0
      rw [Nat.div_eq_zero_iff] at h0
      rcases h0 with h0 | h0
      · exact hqp.ne_zero h0
      · exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hqd) (by omega)
    have hqB : ∀ i, 1 ≤ i → i ≤ B → Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) < ((Pplus m : ℕ) : ℝ) :=
      fun i h1 h2 => lt_trans (hM i h1 h2) h
    have heq := gJ_mul lam0 b B k J hJ (m / Pplus m) (Pplus m) hqp hqB hd0
    rw [Nat.div_mul_cancel hqd] at heq
    rw [heq]
    exact cStar_le _ _ _ _ _ _ _ _
  · exact gJ_nonneg _ _ _ _ _

lemma Wfun_nonneg (flat : Bool) (lam lam0 : ℝ) (b : ℤ) (B k r x n : ℕ) :
    0 ≤ Wfun flat lam lam0 b B k r x n := by
  unfold Wfun
  exact Finset.sum_nonneg fun J _ => Finset.sum_nonneg fun a _ =>
    cLam_nonneg _ _ _ (cStar_nonneg _ _ _ _ _ _ _) _

lemma Wfun_le_one (flat : Bool) (lam lam0 : ℝ) (b : ℤ) (B k r x n : ℕ) (hk : 1 ≤ k) (hb : b ≠ 0)
    (hlam0 : 1 ≤ lam0) (hx1 : 1 ≤ (x : ℝ) ^ lam) (hM : MarksBelow lam lam0 x B) :
    Wfun flat lam lam0 b B k r x n ≤ 1 := by
  by_cases hkB : k ≤ B
  · by_cases hn : n = 0
    · subst hn
      unfold Wfun
      have h0 : ∀ J a, cLam lam x (cStar flat lam0 b B k r J) (0 / a) = 0 := by
        intro J a
        unfold cLam
        rw [Nat.zero_div]
        have hP : Pplus 0 = 1 := by unfold Pplus; simp
        rw [hP, ite_eq_right_of_eq_false _ _ (eq_false (by push_cast; linarith))]
      simp only [h0, Finset.sum_const_zero]
      norm_num
    · have hcp := (Conjectures.Goldbach.KcOmegaChainPattern b lam0 B k hb hlam0 hk hkB) n
        (Nat.one_le_iff_ne_zero.mpr hn)
      refine le_trans ?_ hcp.2.2.2
      unfold Wfun
      refine Finset.sum_le_sum fun J hJ => Finset.sum_le_sum fun a _ => ?_
      exact cLam_le_gJ flat lam lam0 b B k r x J hJ hx1 hM _
  · unfold Wfun
    rw [chains_empty (by omega), Finset.sum_empty]
    norm_num

lemma cardFactors_prod_primes {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, (f i).Prime) : ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hpa := h a (Finset.mem_insert_self a t)
    have hne : (∏ i ∈ t, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => (h i (Finset.mem_insert_of_mem hi)).ne_zero
    rw [Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul hpa.ne_zero hne,
      ArithmeticFunction.cardFactors_apply_prime hpa,
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)), Finset.card_insert_of_notMem ha]
    ring

lemma exp_le_mark (lam0 : ℝ) (hlam0 : 0 ≤ lam0) (i : ℕ) :
    Real.exp lam0 ≤ Real.exp (((2 : ℕ) ^ i : ℝ) * lam0) := by
  apply Real.exp_le_exp.mpr
  have : (1 : ℝ) ≤ ((2 : ℕ) ^ i : ℝ) := by exact_mod_cast Nat.one_le_two_pow
  nlinarith

lemma Wfun_spec (flat : Bool) (lam lam0 : ℝ) (b : ℤ) (B k r x n : ℕ) (_hn : n ≠ 0) (hk : 1 ≤ k)
    (hlam0 : 0 ≤ lam0) (hx1 : 1 ≤ (x : ℝ) ^ lam) (hM : MarksBelow lam lam0 x B)
    (hW : Wfun flat lam lam0 b B k r x n ≠ 0) :
    ArithmeticFunction.cardFactors n = r + 1 ∧
      (flat = true → Squarefree n ∨ ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ n) := by
  unfold Wfun at hW
  obtain ⟨J, hJ, hJ'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hW
  obtain ⟨a, ha, ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ'
  rw [Finset.mem_filter] at ha
  obtain ⟨haJ, han⟩ := ha
  have hP : (x : ℝ) ^ lam < (Pplus (n / a) : ℝ) := by
    by_contra hP
    apply ha'
    unfold cLam
    rw [ite_eq_right_of_eq_false _ _ (eq_false hP)]
  have hc' : cStar flat lam0 b B k r J (n / a / Pplus (n / a)) ≠ 0 := by
    unfold cLam at ha'
    rwa [ite_eq_left_of_eq_true _ _ (eq_true hP)] at ha'
  set m := n / a with hm
  set q := Pplus m with hqdef
  set d := m / q with hd
  have hq := Pplus_mem m _ hx1 hP
  have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
  have hqd : q ∣ m := Nat.dvd_of_mem_primeFactors hq
  have hm0 : m ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hmd : d * q = m := Nat.div_mul_cancel hqd
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hmd
    exact hm0 hmd.symm
  have hna : a * m = n := Nat.mul_div_cancel' han
  have hc : ArithmeticFunction.cardFactors d + k = r ∧ Nat.Coprime d (Int.natAbs b) := by
    by_contra hc
    apply hc'
    unfold cStar
    rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
  have hsq : flat = true → Squarefree d := by
    intro hf
    by_contra hs
    apply hc'
    unfold cStar
    rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
    simp [hf, hs]
  have hJs := chains_sub hJ
  unfold AJ at haJ
  rw [Finset.mem_image] at haJ
  obtain ⟨f, hf, hfa⟩ := haJ
  rw [Fintype.mem_piFinset] at hf
  have hfp : ∀ y : J, (f y).Prime := fun y => (Finset.mem_filter.mp (hf y)).2.1
  have ha0 : a ≠ 0 := by
    rw [← hfa]
    exact Finset.prod_ne_zero_iff.mpr fun y _ => (hfp y).ne_zero
  have hΩa : ArithmeticFunction.cardFactors a = k := by
    rw [← hfa, cardFactors_prod_primes Finset.univ f (fun y _ => hfp y), Finset.card_univ,
      Fintype.card_coe, hJs.2]
  refine ⟨?_, ?_⟩
  · rw [← hna, ArithmeticFunction.cardFactors_mul ha0 hm0, ← hmd,
      ArithmeticFunction.cardFactors_mul hd0 hqp.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime hqp, hΩa]
    omega
  · intro hflat
    by_cases hsn : Squarefree n
    · exact Or.inl hsn
    · right
      rw [Nat.squarefree_iff_prime_squarefree] at hsn
      push Not at hsn
      obtain ⟨l, hl, hll⟩ := hsn
      refine ⟨l, hl, ?_, by rw [sq]; exact hll⟩
      by_contra hle
      push Not at hle
      obtain ⟨j0, hj0⟩ : J.Nonempty := by
        rw [← Finset.card_pos, hJs.2]
        omega
      have hj0' := Finset.mem_Icc.mp (hJs.1 hj0)
      have hqbig : Real.exp lam0 < (q : ℝ) :=
        lt_of_le_of_lt (exp_le_mark lam0 hlam0 j0) (lt_trans (hM j0 hj0'.1 hj0'.2) hP)
      have hlq : ¬ l ∣ q := by
        intro h
        have := (Nat.prime_dvd_prime_iff_eq hl hqp).mp h
        subst this
        linarith
      have hla : ¬ l ∣ a := by
        intro h
        rw [← hfa] at h
        obtain ⟨y, _, hy⟩ := hl.prime.exists_mem_finset_dvd h
        have hly := (Nat.prime_dvd_prime_iff_eq hl (hfp y)).mp hy
        have hlo := (Finset.mem_filter.mp (hf y)).2.2.1
        rw [← hly] at hlo
        have := exp_le_mark lam0 hlam0 ((y : ℕ) - 1)
        linarith
      have hcop : Nat.Coprime l (a * q) := by
        rw [Nat.Prime.coprime_iff_not_dvd hl]
        intro h
        rcases (Nat.Prime.dvd_mul hl).mp h with h | h
        · exact hla h
        · exact hlq h
      have hcop2 : Nat.Coprime (l * l) (a * q) := Nat.Coprime.mul_left hcop hcop
      have hn' : n = d * (a * q) := by
        rw [← hna, ← hmd]
        ring
      rw [hn'] at hll
      have hld : l * l ∣ d := Nat.Coprime.dvd_of_dvd_mul_right hcop2 hll
      exact (Nat.squarefree_iff_prime_squarefree.mp (hsq hflat)) l hl hld

lemma BOf_bound (x : ℕ) (hL : 1 ≤ Real.log (x : ℝ)) (hB : 1 ≤ BOf x) :
    (2 : ℝ) ^ (BOf x) * lam0Of x ≤ Real.log (x : ℝ) ^ ((1 : ℝ) / 5) := by
  set L := Real.log (x : ℝ) with hLdef
  have hLpos : 0 < L := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set fl := Nat.floor ((1 / 10 : ℝ) * Real.log L / Real.log 2) with hfl
  have hfl_ge : 3 ≤ fl := by
    have : BOf x = fl - 2 := rfl
    omega
  have hB2 : BOf x ≤ fl := by
    have : BOf x = fl - 2 := rfl
    omega
  have hfl_le : (fl : ℝ) ≤ (1 / 10 : ℝ) * Real.log L / Real.log 2 := by
    apply Nat.floor_le
    have hL2 : 0 ≤ Real.log L := Real.log_nonneg hL
    positivity
  have hBle : (BOf x : ℝ) ≤ (1 / 10 : ℝ) * Real.log L / Real.log 2 :=
    le_trans (by exact_mod_cast hB2) hfl_le
  have hmul : (BOf x : ℝ) * Real.log 2 ≤ (1 / 10 : ℝ) * Real.log L := (le_div_iff₀ hlog2).mp hBle
  have h2B : (2 : ℝ) ^ (BOf x) ≤ L ^ ((1 : ℝ) / 10) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hLpos]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (2 : ℝ) ^ (BOf x) * lam0Of x
      ≤ L ^ ((1 : ℝ) / 10) * L ^ ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right h2B (Real.rpow_nonneg hLpos.le _)
    _ = L ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_add hLpos]
        congr 1; norm_num

lemma BOf_le (x : ℕ) (hL : 1 ≤ Real.log (x : ℝ)) :
    (BOf x : ℝ) ≤ Real.log (Real.log (x : ℝ)) := by
  set L := Real.log (x : ℝ) with hLdef
  have hL2 : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hfl : (Nat.floor ((1 / 10 : ℝ) * Real.log L / Real.log 2) : ℝ) ≤
      (1 / 10 : ℝ) * Real.log L / Real.log 2 :=
    Nat.floor_le (by positivity)
  have h1 : (BOf x : ℝ) ≤ (Nat.floor ((1 / 10 : ℝ) * Real.log L / Real.log 2) : ℝ) := by
    exact_mod_cast Nat.sub_le _ 2
  have h2 : (1 / 10 : ℝ) * Real.log L / Real.log 2 ≤ Real.log L := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

lemma BOf_lower (x : ℕ) (hL2 : 70 ≤ Real.log (Real.log (x : ℝ))) :
    Real.log (Real.log (x : ℝ)) / 10 ≤ (BOf x : ℝ) := by
  set L2 := Real.log (Real.log (x : ℝ)) with hL2def
  have hlog2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : Real.log 2 < 7 / 10 := by have := Real.log_two_lt_d9; linarith
  have h1 : L2 / 7 ≤ (1 / 10 : ℝ) * L2 / Real.log 2 := by
    rw [div_le_div_iff₀ (by norm_num) hlog2p]
    nlinarith
  have h2 : (1 / 10 : ℝ) * L2 / Real.log 2 - 1 ≤
      (Nat.floor ((1 / 10 : ℝ) * L2 / Real.log 2) : ℝ) := by
    have := Nat.lt_floor_add_one ((1 / 10 : ℝ) * L2 / Real.log 2)
    linarith
  have hfl3 : 2 ≤ Nat.floor ((1 / 10 : ℝ) * L2 / Real.log 2) := by
    apply Nat.le_floor
    push_cast
    linarith
  have hB : (BOf x : ℝ) = (Nat.floor ((1 / 10 : ℝ) * L2 / Real.log 2) : ℝ) - 2 := by
    unfold BOf
    rw [← hL2def, Nat.cast_sub hfl3]
    push_cast; ring
  linarith

lemma small_pow5 (lam L : ℝ) (hlam : 0 < lam) (hL1 : 1 ≤ L) (hL : (1 / lam + 1) ^ 2 ≤ L) :
    L ^ ((1 : ℝ) / 5) < lam * L := by
  have hs : 1 / lam + 1 ≤ Real.sqrt L := by
    have := Real.sqrt_le_sqrt hL
    rwa [Real.sqrt_sq (by positivity)] at this
  have hp : L ^ ((1 : ℝ) / 5) ≤ Real.sqrt L := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num)
  have hLL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt (by linarith)
  have hs0 : 0 < Real.sqrt L := by linarith [show 0 < 1 / lam + 1 by positivity]
  have h1 : lam * (1 / lam + 1) = 1 + lam := by field_simp
  have h3 := mul_le_mul_of_nonneg_left hs (mul_nonneg hlam.le hs0.le)
  have h2 : (1 + lam) * Real.sqrt L ≤ lam * L := by
    calc (1 + lam) * Real.sqrt L = lam * Real.sqrt L * (1 / lam + 1) := by rw [← h1]; ring
      _ ≤ lam * Real.sqrt L * Real.sqrt L := h3
      _ = lam * L := by rw [mul_assoc, hLL]
  have h4 : 0 < lam * Real.sqrt L := mul_pos hlam hs0
  linarith

lemma marks_below (lam : ℝ) (x : ℕ) (hL1 : 1 ≤ Real.log (x : ℝ)) (hx : 0 < (x : ℝ))
    (hsmall : Real.log (x : ℝ) ^ ((1 : ℝ) / 5) < lam * Real.log (x : ℝ)) :
    MarksBelow lam (lam0Of x) x (BOf x) := by
  intro i h1 h2
  have hB := BOf_bound x hL1 (le_trans h1 h2)
  have hl0 : 0 ≤ lam0Of x := Real.rpow_nonneg (by linarith) _
  have hi : ((2 : ℕ) ^ i : ℝ) ≤ (2 : ℝ) ^ (BOf x) := by
    push_cast
    exact pow_le_pow_right₀ (by norm_num) h2
  rw [Real.rpow_def_of_pos hx]
  calc Real.exp (((2 : ℕ) ^ i : ℝ) * lam0Of x)
      ≤ Real.exp (Real.log (x : ℝ) ^ ((1 : ℝ) / 5)) :=
        Real.exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_right hi hl0) hB)
    _ < Real.exp (Real.log (x : ℝ) * lam) := by
        apply Real.exp_lt_exp.mpr
        linarith

lemma ev_exp_lam0_ge (A c : ℝ) (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x →
      1 ≤ Real.log (x : ℝ) ∧ 4 ≤ lam0Of x ∧ c * Real.log (x : ℝ) ^ A ≤ Real.exp (lam0Of x) := by
  have h1 := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).bound
    (show (0 : ℝ) < 1 / (2 * (A + 1)) by positivity)
  have h2 := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually
    (eventually_ge_atTop (max 4 (2 * |Real.log c|)))
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := hlog.eventually ((eventually_ge_atTop (1 : ℝ)).and (h1.and h2))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨hL1, hb1, hb2⟩ := hx0 x hx
  simp only [Function.comp] at hL1 hb1 hb2
  set L := Real.log (x : ℝ) with hLdef
  have hLpos : 0 < L := by linarith
  have hlam : lam0Of x = L ^ ((1 : ℝ) / 10) := rfl
  have hlam4 : 4 ≤ lam0Of x := le_trans (le_max_left _ _) hb2
  have hlamc : 2 * |Real.log c| ≤ lam0Of x := le_trans (le_max_right _ _) hb2
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hL1),
    abs_of_nonneg (Real.rpow_nonneg hLpos.le _)] at hb1
  have hAL : A * Real.log L ≤ lam0Of x / 2 := by
    have ha1 : A * Real.log L ≤ (A + 1) * Real.log L :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hL1)
    have ha2 : (A + 1) * Real.log L ≤ (A + 1) * (1 / (2 * (A + 1)) * lam0Of x) :=
      mul_le_mul_of_nonneg_left hb1 (by positivity)
    have ha3 : (A + 1) * (1 / (2 * (A + 1)) * lam0Of x) = lam0Of x / 2 := by field_simp
    linarith
  have hcL : Real.log c ≤ lam0Of x / 2 := by
    have := le_abs_self (Real.log c)
    linarith
  refine ⟨hL1, hlam4, ?_⟩
  have hprod : c * L ^ A = Real.exp (Real.log c + A * Real.log L) := by
    rw [Real.exp_add, Real.exp_log hc, Real.rpow_def_of_pos hLpos, mul_comm A (Real.log L)]
  rw [hprod]
  exact Real.exp_le_exp.mpr (by linarith)

lemma sum_le_count (I : Finset ℕ) (w : ℕ → ℝ) (G Bd : ℕ → Prop) [DecidablePred G]
    [DecidablePred Bd] (h01 : ∀ p ∈ I, 0 ≤ w p ∧ w p ≤ 1)
    (hspec : ∀ p ∈ I, w p ≠ 0 → G p ∨ Bd p) :
    ∑ p ∈ I, w p ≤ ((I.filter G).card : ℝ) + ((I.filter Bd).card : ℝ) := by
  have hpt : ∀ p ∈ I, w p ≤ (if G p then (1 : ℝ) else 0) + (if Bd p then (1 : ℝ) else 0) := by
    intro p hp
    by_cases hw : w p = 0
    · rw [hw]
      have h1 : (0 : ℝ) ≤ if G p then 1 else 0 := by split_ifs <;> norm_num
      have h2 : (0 : ℝ) ≤ if Bd p then 1 else 0 := by split_ifs <;> norm_num
      linarith
    · have hw1 := (h01 p hp).2
      rcases hspec p hp hw with h | h
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        have h2 : (0 : ℝ) ≤ if Bd p then 1 else 0 := by split_ifs <;> norm_num
        linarith
      · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]
        have h1 : (0 : ℝ) ≤ if G p then 1 else 0 := by split_ifs <;> norm_num
        linarith
  calc ∑ p ∈ I, w p ≤ ∑ p ∈ I, ((if G p then (1 : ℝ) else 0) + (if Bd p then (1 : ℝ) else 0)) :=
        Finset.sum_le_sum hpt
    _ = ((I.filter G).card : ℝ) + ((I.filter Bd).card : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]

theorem blk1110W_proof : Blk1110W := by
  intro b hb flat R hR _ k hk η hη0 _ lam hl0 _ ε hε
  set κ := R * Real.log (2 * R + 1) with hκdef
  have hκ : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  have hC := C2_pos
  obtain ⟨x1, hx1⟩ := Hstar_lower b R hR
  obtain ⟨x2, hx2⟩ := ev_exp_lam0_ge (κ + 3) 1 (by positivity) one_pos
  obtain ⟨x3, hx3⟩ := ev_log_ge (max ((1 / lam + 1) ^ 2) (2 / (ε * C2)))
  set x4 : ℕ := max (Int.natAbs b + 1) (⌈((Int.natAbs b : ℝ) + 2) / η⌉₊ + 1) with hx4def
  refine ⟨max (max x1 x2) (max x3 x4), ?_⟩
  intro x hx j hj hjR
  dsimp only
  have hx1' : x1 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hx2' : x2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx3' : x3 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx4' : x4 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hL2, hH⟩ := hx1 x hx1'
  obtain ⟨hL1, hlam04, hexpL⟩ := hx2 x hx2'
  have hLb := hx3 x hx3'
  set L := Real.log (x : ℝ) with hLdef
  have hLpos : 0 < L := by linarith
  have hLlam : (1 / lam + 1) ^ 2 ≤ L := le_trans (le_max_left _ _) hLb
  have hLε : 2 / (ε * C2) ≤ L := le_trans (le_max_right _ _) hLb
  have hxb : Int.natAbs b + 1 ≤ x := le_trans (le_max_left _ _) hx4'
  have hxη : ((Int.natAbs b : ℝ) + 2) / η ≤ (x : ℝ) := by
    have h1 : ⌈((Int.natAbs b : ℝ) + 2) / η⌉₊ ≤ x :=
      le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hx4')
    exact le_trans (Nat.le_ceil _) (by exact_mod_cast h1)
  have hηx : (Int.natAbs b : ℝ) + 2 ≤ η * (x : ℝ) := by
    have := (div_le_iff₀ hη0).mp hxη
    linarith
  have hxpos : 0 < (x : ℝ) := by
    have : 1 ≤ x := by omega
    exact_mod_cast this
  have hx1_nat : 1 ≤ x := by omega
  have hr'R : ((j - 1 - varpi b : ℕ) : ℝ) ≤ R * Real.log L := by
    rw [rp_cast j (varpi b) hj]; exact hjR
  have hHlow := hH (j - 1 - varpi b) hj hr'R
  have hlow0 : 0 ≤ 2 * C2 * (x : ℝ) * L ^ (-κ - 2) := by
    have := Real.rpow_nonneg hLpos.le (-κ - 2)
    positivity
  set lam0 := lam0Of x with hlam0def
  have hM : MarksBelow lam lam0 x (BOf x) :=
    marks_below lam x hL1 hxpos (small_pow5 lam L hl0 hL1 hLlam)
  have hx1r : 1 ≤ (x : ℝ) ^ lam :=
    Real.one_le_rpow (by exact_mod_cast hx1_nat) hl0.le
  refine ⟨le_trans hlow0 hHlow, fun n => ⟨Wfun_nonneg _ _ _ _ _ _ _ _ _,
    Wfun_le_one _ _ _ _ _ _ _ _ _ hk hb (by linarith) hx1r hM⟩, ?_⟩

  set Y : ℕ := Nat.floor (Real.exp lam0) with hYdef
  have hexp2 : 2 ≤ Real.exp lam0 := by
    have := Real.add_one_le_exp lam0
    linarith
  have hYge : Real.exp lam0 / 2 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one (Real.exp lam0)
    linarith
  have hY1 : 1 ≤ Y := by
    have : (1 : ℝ) ≤ (Y : ℝ) := by linarith
    exact_mod_cast this
  set Bd : ℕ → Prop := fun p => ∃ l : ℕ, l.Prime ∧ Real.exp lam0 < (l : ℝ) ∧ l ^ 2 ∣ shiftNat b p
  have hI : ∀ p ∈ primesI η x, p ≤ x ∧ Nat.Prime p ∧ Int.natAbs b < p := by
    intro p hp
    rw [primesI, Finset.mem_filter, Finset.mem_range] at hp
    refine ⟨by omega, hp.2.1, ?_⟩
    have : (Int.natAbs b : ℝ) < (p : ℝ) := by linarith [hp.2.2]
    exact_mod_cast this
  have hbad : (((primesI η x).filter Bd).card : ℝ) ≤ ((x + Int.natAbs b : ℕ) : ℝ) / (Y : ℝ) := by
    refine le_trans ?_ (bad_count (x + Int.natAbs b) Y hY1)
    have hcard := Finset.card_le_card_of_injOn (s := (primesI η x).filter Bd)
      (t := (Finset.range (x + Int.natAbs b + 1)).filter (fun n => n ≠ 0 ∧
        ∃ l : ℕ, Nat.Prime l ∧ Y < l ∧ l ^ 2 ∣ n)) (shiftNat b) ?_ ?_
    · exact_mod_cast hcard
    · intro p hp
      have hp' := Finset.mem_filter.mp hp
      obtain ⟨hpx, _, hpgt⟩ := hI p hp'.1
      obtain ⟨_, _, hsn1, hsnle⟩ := shiftNat_eq_of_gt hpgt
      obtain ⟨l, hl, hlY, hld⟩ := hp'.2
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range]
      exact ⟨by omega, by omega, l, hl, (Nat.floor_lt (Real.exp_pos _).le).mpr hlY, hld⟩
    · intro p hp q hq hpq
      have h1 := (hI p (Finset.mem_filter.mp hp).1).2.2
      have h2 := (hI q (Finset.mem_filter.mp hq).1).2.2
      exact shiftNat_injOn b h1 h2 hpq
  have hxadd : ((x + Int.natAbs b : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by
    push_cast
    have : (Int.natAbs b : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show Int.natAbs b ≤ x by omega)
    linarith
  have hNY : ((x + Int.natAbs b : ℕ) : ℝ) / (Y : ℝ) ≤ ε * Hstar b x (j - 1 - varpi b) := by
    have hP : 0 < L ^ (κ + 2) := Real.rpow_pos_of_pos hLpos _
    have hA : L ^ (κ + 2) * L ≤ Real.exp lam0 := by
      have h1 : L ^ (κ + 2) * L = L ^ (κ + 3) := by
        rw [← Real.rpow_add_one hLpos.ne']; congr 1; ring
      rw [h1]
      linarith [hexpL]
    have hneg : L ^ (-κ - 2) = 1 / L ^ (κ + 2) := by
      rw [show -κ - 2 = -(κ + 2) by ring, Real.rpow_neg hLpos.le, one_div]
    have hinvL : 2 / L ≤ ε * C2 := by
      rw [div_le_iff₀ hLpos]
      rw [div_le_iff₀ (by positivity)] at hLε
      linarith
    have hY0 : 0 < (Y : ℝ) := by linarith
    calc ((x + Int.natAbs b : ℕ) : ℝ) / (Y : ℝ)
        ≤ (2 * (x : ℝ)) / (Real.exp lam0 / 2) := by
          apply div_le_div₀ (by positivity) hxadd (by positivity) hYge
      _ ≤ (2 * (x : ℝ)) / (L ^ (κ + 2) * L / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ = 2 * (x : ℝ) / L ^ (κ + 2) * (2 / L) := by field_simp
      _ ≤ 2 * (x : ℝ) / L ^ (κ + 2) * (ε * C2) :=
          mul_le_mul_of_nonneg_left hinvL (by positivity)
      _ = ε * (2 * C2 * (x : ℝ) * L ^ (-κ - 2)) := by rw [hneg]; field_simp
      _ ≤ ε * Hstar b x (j - 1 - varpi b) := mul_le_mul_of_nonneg_left hHlow hε.le
  have hspec : ∀ p ∈ primesI η x,
      Wfun flat lam lam0 b (BOf x) k (j - 1) x (shiftNat b p) ≠ 0 →
      ArithmeticFunction.cardFactors (shiftNat b p) = j ∧
        (flat = true → Squarefree (shiftNat b p) ∨ Bd p) := by
    intro p hp hW
    obtain ⟨_, _, hpgt⟩ := hI p hp
    have hsn1 := (shiftNat_eq_of_gt hpgt).2.2.1
    have h := Wfun_spec flat lam lam0 b (BOf x) k (j - 1) x (shiftNat b p) (by omega) hk
      (by linarith) hx1r hM hW
    refine ⟨by rw [h.1]; omega, h.2⟩
  have h01 : ∀ p ∈ primesI η x, 0 ≤ Wfun flat lam lam0 b (BOf x) k (j - 1) x (shiftNat b p) ∧
      Wfun flat lam lam0 b (BOf x) k (j - 1) x (shiftNat b p) ≤ 1 :=
    fun p _ => ⟨Wfun_nonneg _ _ _ _ _ _ _ _ _,
      Wfun_le_one _ _ _ _ _ _ _ _ _ hk hb (by linarith) hx1r hM⟩
  have hIsub : primesI η x ⊆ Finset.range (x + 1) := by
    intro p hp
    exact (Finset.mem_filter.mp hp).1
  cases flat with
  | false =>
    have hs := sum_le_count (primesI η x)
      (fun p => Wfun false lam lam0 b (BOf x) k (j - 1) x (shiftNat b p))
      (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)
      Bd h01 (fun p hp hW => Or.inl ⟨(hI p hp).2.1, (hspec p hp hW).1⟩)
    have hG : (((primesI η x).filter
        (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card : ℝ) ≤
        (piSel false b j x : ℝ) := by
      have : ((primesI η x).filter
          (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card ≤
          pib b j x := Finset.card_le_card (Finset.filter_subset_filter _ hIsub)
      unfold piSel
      exact_mod_cast this
    linarith
  | true =>
    have hs := sum_le_count (primesI η x)
      (fun p => Wfun true lam lam0 b (BOf x) k (j - 1) x (shiftNat b p))
      (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p : ℤ) - b)) ∧
        (Int.natAbs ((p : ℤ) - b)).primeFactors.card = j)
      Bd h01
      (by
        intro p hp hW
        obtain ⟨hΩ, hsq⟩ := hspec p hp hW
        rcases hsq rfl with h | h
        · left
          refine ⟨(hI p hp).2.1, h, ?_⟩
          have hsn1 := (shiftNat_eq_of_gt (hI p hp).2.2).2.2.1
          change (shiftNat b p).primeFactors.card = j
          rw [← ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
            (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
              (by omega)).mpr h, hΩ]
        · exact Or.inr h)
    have hG : (((primesI η x).filter
        (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p : ℤ) - b)) ∧
          (Int.natAbs ((p : ℤ) - b)).primeFactors.card = j)).card : ℝ) ≤
        (piSel true b j x : ℝ) := by
      have : ((primesI η x).filter
          (fun p => Nat.Prime p ∧ Squarefree (Int.natAbs ((p : ℤ) - b)) ∧
            (Int.natAbs ((p : ℤ) - b)).primeFactors.card = j)).card ≤
          pibb b j x := Finset.card_le_card (Finset.filter_subset_filter _ hIsub)
      unfold piSel
      exact_mod_cast this
    linarith

end

end KcSatheShift

end

-- Source: KcOmegaSatheShift.Prop1110A1 by whyself.
section
namespace KcSatheShift

noncomputable section

open Finset Filter
open scoped BigOperators Classical

def HL (b : ℤ) (x r' : ℕ) : ℝ := Hstar b x r' * Real.log (x : ℝ)

def Mfun (flat : Bool) (lam η : ℝ) (b : ℤ) (x k j : ℕ) : ℝ :=
  ∑ J ∈ chains k (BOf x), rhs118 lam η b x (AJ (lam0Of x) b J)
    (cStar flat (lam0Of x) b (BOf x) k (j - 1) J)

def rSel (flat : Bool) (b : ℤ) (n : ℕ) : ℝ :=
  if flat then (if Squarefree n then (1 : ℝ) else 0) * Sbe b n else Sbe b n

def Sj (flat : Bool) (η : ℝ) (b : ℤ) (x j : ℕ) : ℝ :=
  ∑ n ∈ (Finset.range (x + Int.natAbs b + 1)).filter (fun n : ℕ =>
      η * (x : ℝ) ≤ (n : ℝ) + (b : ℝ) ∧ (n : ℝ) + (b : ℝ) ≤ (x : ℝ) ∧
        ArithmeticFunction.cardFactors n = j),
    rSel flat b n

def BlkA1 : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∃ k : ℕ, 1 ≤ k ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      |(∑ p ∈ primesI η x, Real.log (p : ℝ) *
          Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x (shiftNat b p)) - Mfun flat lam η b x k j|
        ≤ ε * HL b x (j - 1 - varpi b)

def BlkA2U : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ k : ℕ, 1 ≤ k →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      Mfun flat lam η b x k j ≤ Sj flat η b x j + ε * HL b x (j - 1 - varpi b)

def BlkA2L : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ k : ℕ, 1 ≤ k → ∃ γ : ℝ, 0 < γ ∧ ∃ K : ℝ, 1 ≤ K ∧
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ lam : ℝ, 0 < lam → lam ≤ 1 / 8 →
    ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      Sj flat η b x j ≤ Mfun flat lam η b x k j +
        (K * Real.exp (-γ * ((j - 1 - varpi b : ℕ) : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) + ε)
          * HL b x (j - 1 - varpi b)

def BlkA5 : Prop :=
  ∀ (b : ℤ), b ≠ 0 → ∀ (flat : Bool) (R : ℝ), 0 < R → RCond flat b R →
    ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∀ ε : ℝ, 0 < ε → ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
    ∀ j : ℕ, 1 ≤ j - 1 - varpi b → ((j : ℝ) - 1 - (varpi b : ℝ)) ≤ R * Real.log (Real.log (x : ℝ)) →
      |Sj flat η b x j - (1 - η) * Afun flat b (((j - 1 - varpi b : ℕ) : ℝ) / mb b x) *
          HL b x (j - 1 - varpi b)| ≤ ε * HL b x (j - 1 - varpi b)

lemma HL_lower (b : ℤ) (R : ℝ) (hR : 0 < R) (x r : ℕ) (hL : 0 < Real.log (x : ℝ))
    (hL2 : 1 ≤ Real.log (Real.log (x : ℝ))) (hr1 : 1 ≤ r)
    (hrR : (r : ℝ) ≤ R * Real.log (Real.log (x : ℝ)))
    (hm : Real.log (Real.log (x : ℝ)) / 2 ≤ mb b x) :
    Sb b * (x : ℝ) * Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1))) / Real.log (x : ℝ) ≤ HL b x r := by
  have hT := mpow_fact_lower R hR (mb b x) (Real.log (Real.log (x : ℝ))) r hL2 hm hr1 hrR
  have hexp : Real.exp (-(R * Real.log (2 * R + 1)) * Real.log (Real.log (x : ℝ))) =
      Real.log (x : ℝ) ^ (-(R * Real.log (2 * R + 1))) := by
    rw [Real.rpow_def_of_pos hL]; ring_nf
  rw [hexp] at hT
  have hfac0 : (0 : ℝ) < Nat.factorial r := by exact_mod_cast Nat.factorial_pos r
  have heq : HL b x r = Sb b * (x : ℝ) * (mb b x ^ r / (Nat.factorial r : ℝ)) / Real.log (x : ℝ) := by
    unfold HL Hstar
    field_simp
  rw [heq]
  apply div_le_div_of_nonneg_right _ hL.le
  exact mul_le_mul_of_nonneg_left hT (mul_nonneg (Sb_nonneg b) (Nat.cast_nonneg _))

lemma ev_logpow_small (k : ℕ) (c : ℝ) (hc : 0 < c) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → 1 ≤ Real.log (x : ℝ) ∧
      Real.log (Real.log (x : ℝ)) ^ k ≤ c * Real.log (x : ℝ) := by
  have ho := (Real.isLittleO_pow_log_id_atTop (n := k)).bound hc
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hev := hlog.eventually (ho.and (eventually_ge_atTop (1 : ℝ)))
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨h1, h2⟩ := hx0 x hx
  simp only [Function.comp, id] at h1 h2
  refine ⟨h2, ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ Real.log x)] at h1
  exact le_trans (le_abs_self _) h1

lemma card_chains_le (k B : ℕ) (L2 : ℝ) (hB : (B : ℝ) ≤ L2) :
    ((chains k B).card : ℝ) ≤ L2 ^ k := by
  have h1 : (chains k B).card ≤ B ^ k := by
    unfold chains
    refine le_trans (Finset.card_filter_le _ _) ?_
    rw [Finset.card_powersetCard, Nat.card_Icc, Nat.add_sub_cancel]
    exact Nat.choose_le_pow B k
  calc ((chains k B).card : ℝ) ≤ ((B ^ k : ℕ) : ℝ) := by exact_mod_cast h1
    _ = (B : ℝ) ^ k := by push_cast; ring
    _ ≤ L2 ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hB k

lemma sum_lhs_chains (flat : Bool) (lam η : ℝ) (b : ℤ) (x k j : ℕ) :
    (∑ p ∈ primesI η x, Real.log (p : ℝ) *
        Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x (shiftNat b p)) =
      ∑ J ∈ chains k (BOf x), lhs118 lam η b x (AJ (lam0Of x) b J)
        (cStar flat (lam0Of x) b (BOf x) k (j - 1) J) := by
  unfold Wfun lhs118
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

theorem blkA1_of (h118 : Prop118Stmt) : BlkA1 := by
  intro b hb flat R hR _
  set κ : ℝ := R * Real.log (2 * R + 1) with hκ
  have hκ0 : 0 ≤ κ := mul_nonneg hR.le (Real.log_nonneg (by linarith))
  obtain ⟨k, hk, h118k⟩ := h118 (κ + 2) (by linarith)
  refine ⟨k, hk, fun η hη hη4 lam hl hl8 ε hε => ?_⟩
  obtain ⟨C, hC, xp, hxp⟩ := h118k b hb η hη (by linarith) lam hl hl8
  obtain ⟨xs, hxs⟩ := sb_small b (1 / 2) (by norm_num)
  have hSpos : 0 < Sb b := Sb_pos b
  obtain ⟨xl, hxl⟩ := ev_logpow_small k (ε * Sb b / C) (by positivity)
  refine ⟨max xp (max xs xl), ?_⟩
  intro x hx j hj1 hj2
  have hxp' : xp ≤ x := le_of_max_le_left hx
  have hxs' : xs ≤ x := le_of_max_le_left (le_of_max_le_right hx)
  have hxl' : xl ≤ x := le_of_max_le_right (le_of_max_le_right hx)
  obtain ⟨hL2one, hsb⟩ := hxs x hxs'
  obtain ⟨hL1, hLk⟩ := hxl x hxl'
  set L := Real.log (x : ℝ) with hL
  set L2 := Real.log L with hL2
  have hL0 : 0 < L := by linarith
  have hBL : (BOf x : ℝ) ≤ L2 := BOf_le x hL1
  have hcard := card_chains_le k (BOf x) L2 hBL
  set P : ℝ := L ^ (-κ) with hP
  have hPpos : 0 < P := Real.rpow_pos_of_pos hL0 _
  have hpow : L ^ (-(κ + 2)) = P / L ^ 2 := by
    rw [show -(κ + 2) = -κ + (-2 : ℝ) by ring, Real.rpow_add hL0, Real.rpow_neg hL0.le (2 : ℝ),
      Real.rpow_two, div_eq_mul_inv]
  have hchain : ∀ J ∈ chains k (BOf x),
      |lhs118 lam η b x (AJ (lam0Of x) b J) (cStar flat (lam0Of x) b (BOf x) k (j - 1) J) -
        rhs118 lam η b x (AJ (lam0Of x) b J) (cStar flat (lam0Of x) b (BOf x) k (j - 1) J)|
        ≤ C * (x : ℝ) * (P / L ^ 2) := by
    intro J hJ
    have h := hxp x hxp' J hJ (cStar flat (lam0Of x) b (BOf x) k (j - 1) J)
      (fun d => cStar_abs_le _ _ _ _ _ _ _ d) (fun d hd => cStar_coprime _ _ _ _ _ _ _ d hd)
    rwa [hpow] at h
  have hdiff : |(∑ p ∈ primesI η x, Real.log (p : ℝ) *
        Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x (shiftNat b p)) - Mfun flat lam η b x k j|
      ≤ ((chains k (BOf x)).card : ℝ) * (C * (x : ℝ) * (P / L ^ 2)) := by
    rw [sum_lhs_chains, Mfun, ← Finset.sum_sub_distrib]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    refine le_trans (Finset.sum_le_sum hchain) ?_
    rw [Finset.sum_const, nsmul_eq_mul]
  refine le_trans hdiff ?_
  set r' := j - 1 - varpi b with hr'
  have hr'R : (r' : ℝ) ≤ R * L2 := by
    rw [hr', rp_cast j (varpi b) hj1]; exact hj2
  have hm : L2 / 2 ≤ mb b x := by unfold mb; rw [← hL, ← hL2]; linarith
  have hHL := HL_lower b R hR x r' hL0 hL2one hj1 hr'R hm
  have hkey : ((chains k (BOf x)).card : ℝ) * C ≤ ε * Sb b * L := by
    have h1 : L2 ^ k * C ≤ (ε * Sb b / C * L) * C :=
      mul_le_mul_of_nonneg_right hLk hC.le
    have h2 : (ε * Sb b / C * L) * C = ε * Sb b * L := by field_simp
    have h3 : ((chains k (BOf x)).card : ℝ) * C ≤ L2 ^ k * C :=
      mul_le_mul_of_nonneg_right hcard hC.le
    linarith
  have hPdiv : 0 ≤ P * (x : ℝ) / L ^ 2 := by positivity
  calc ((chains k (BOf x)).card : ℝ) * (C * (x : ℝ) * (P / L ^ 2))
      = ((chains k (BOf x)).card : ℝ) * C * (P * (x : ℝ) / L ^ 2) := by ring
    _ ≤ (ε * Sb b * L) * (P * (x : ℝ) / L ^ 2) := mul_le_mul_of_nonneg_right hkey hPdiv
    _ = ε * (Sb b * (x : ℝ) * P / L) := by field_simp
    _ ≤ ε * HL b x r' := mul_le_mul_of_nonneg_left hHL hε.le

lemma log_primesI (η : ℝ) (hη : 0 < η) (x p : ℕ) (hp : p ∈ primesI η x) :
    Real.log (x : ℝ) + Real.log η ≤ Real.log (p : ℝ) ∧ Real.log (p : ℝ) ≤ Real.log (x : ℝ) := by
  unfold primesI at hp
  rw [Finset.mem_filter, Finset.mem_range] at hp
  obtain ⟨hpx, hpr, h1⟩ := hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpr.pos
  have hx0 : (0 : ℝ) < x := by
    have : p ≤ x := by omega
    have : 0 < x := lt_of_lt_of_le hpr.pos this
    exact_mod_cast this
  constructor
  · rw [← Real.log_mul hx0.ne' hη.ne', mul_comm]
    exact Real.log_le_log (by positivity) h1
  · exact Real.log_le_log hp0 (by exact_mod_cast (show p ≤ x by omega))

lemma step6_core {X Y L c H T0 e ε K1 : ℝ} (hL : 0 < L) (hc : 0 < c) (hcL : c ≤ L)
    (hH : 0 ≤ H) (hT0 : T0 ≤ K1) (he : 0 ≤ e) (hε : 0 < ε)
    (hsmall : (K1 + 1) * (L - c) ≤ ε / 2 * c)
    (hYL : X ≤ L * Y) (hYc : c * Y ≤ X)
    (hXu : X ≤ (T0 + ε / 2) * (H * L)) (hXl : (T0 - e - ε / 2) * (H * L) ≤ X)
    (hε1 : ε ≤ 1) :
    |Y - H * T0| ≤ (e + ε) * H := by
  rw [abs_le]
  constructor
  · have h1 : (T0 - e - ε / 2) * H * L ≤ Y * L := by nlinarith
    have h2 : (T0 - e - ε / 2) * H ≤ Y := le_of_mul_le_mul_right h1 hL
    nlinarith
  · have hLc : 0 ≤ L - c := by linarith
    have h3 : (T0 + ε / 2) * (L - c) ≤ (K1 + 1) * (L - c) :=
      mul_le_mul_of_nonneg_right (by linarith) hLc
    have h4 : (T0 + ε / 2) * L ≤ (T0 + ε) * c := by nlinarith
    have h5 : c * Y ≤ c * ((T0 + ε) * H) := by
      have := mul_le_mul_of_nonneg_left h4 hH
      nlinarith
    have h6 : Y ≤ (T0 + ε) * H := le_of_mul_le_mul_left h5 hc
    nlinarith

def Qr (R : ℝ) : ℝ := min (R + 1) ((R + (pR R : ℝ)) / 2)

lemma R_lt_Qr (R : ℝ) : R < Qr R := by
  unfold Qr
  have := lt_pR R
  apply lt_min <;> linarith

lemma Qr_le_Rq (flat : Bool) (R : ℝ) : Qr R ≤ Rq flat R := by
  unfold Qr Rq
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact min_le_right _ _
  · simp only [↓reduceIte]; exact min_le_left _ _

lemma alpha_le_Rq (b : ℤ) (R : ℝ) (hR : 0 < R) (flat : Bool) {x r' : ℕ}
    (hL2 : 1 ≤ Real.log (Real.log (x : ℝ)))
    (hsb : sb b ≤ ((Qr R - R) / Qr R) * Real.log (Real.log (x : ℝ)))
    (hr : (r' : ℝ) ≤ R * Real.log (Real.log (x : ℝ))) :
    0 < mb b x ∧ (r' : ℝ) / mb b x ≤ Rq flat R := by
  have hQ := R_lt_Qr R
  have hQ0 : 0 < Qr R := by linarith
  have hm_ge : (R / Qr R) * Real.log (Real.log (x : ℝ)) ≤ mb b x := by
    unfold mb
    have heq : (Qr R - R) / Qr R * Real.log (Real.log (x : ℝ)) =
        Real.log (Real.log (x : ℝ)) - (R / Qr R) * Real.log (Real.log (x : ℝ)) := by
      field_simp
    linarith
  have hm0 : 0 < mb b x := by
    have : 0 < (R / Qr R) * Real.log (Real.log (x : ℝ)) := by positivity
    linarith
  refine ⟨hm0, le_trans ?_ (Qr_le_Rq flat R)⟩
  rw [div_le_iff₀ hm0]
  have h1 : Qr R * ((R / Qr R) * Real.log (Real.log (x : ℝ))) = R * Real.log (Real.log (x : ℝ)) := by
    field_simp
  have h2 := mul_le_mul_of_nonneg_left hm_ge hQ0.le
  linarith

theorem blk1110A_of_blocks (h1 : BlkA1) (h2u : BlkA2U) (h2l : BlkA2L) (h5 : BlkA5)
    (hE : BlkEuler) : Blk1110A := by
  intro b hb flat R hR hRC
  obtain ⟨k, hk, h1'⟩ := h1 b hb flat R hR hRC
  obtain ⟨γ, hγ, K, hK, h2l'⟩ := h2l b hb flat R hR hRC k hk
  obtain ⟨K1, hK1, hE'⟩ := hE R hR
  refine ⟨k, hk, γ, hγ, K, hK, ?_⟩
  intro η hη hη4 lam hl hl8 ε hε
  set ε0 : ℝ := min ε 1 with hε0
  have hε0p : 0 < ε0 := lt_min hε one_pos
  have hε01 : ε0 ≤ 1 := min_le_right _ _
  have hε0e : ε0 ≤ ε := min_le_left _ _
  set ε' : ℝ := ε0 / 6 with hε'
  have hε'p : 0 < ε' := by positivity
  obtain ⟨x1, hx1⟩ := h1' η hη hη4 lam hl hl8 ε' hε'p
  obtain ⟨x2, hx2⟩ := h2u b hb flat R hR hRC k hk η hη hη4 lam hl hl8 ε' hε'p
  obtain ⟨x3, hx3⟩ := h2l' η hη hη4 lam hl hl8 ε' hε'p
  obtain ⟨x5, hx5⟩ := h5 b hb flat R hR hRC η hη hη4 ε' hε'p
  obtain ⟨x6, hx6⟩ := sb_small b ((Qr R - R) / Qr R) (by
    have := R_lt_Qr R
    exact div_pos (by linarith) (by linarith))
  obtain ⟨x7, hx7⟩ := ev_log_ge ((K1 + 1) * (-Real.log η) / (ε0 / 2) - Real.log η)
  obtain ⟨x8, hx8⟩ := ev_log_ge (1 - Real.log η)
  refine ⟨max (max (max x1 x2) (max x3 x5)) (max (max x6 x7) (max x8 1)), ?_⟩
  intro x hx j hj1 hj2
  have hx1' : x1 ≤ x := by omega
  have hx2' : x2 ≤ x := by omega
  have hx3' : x3 ≤ x := by omega
  have hx5' : x5 ≤ x := by omega
  have hx6' : x6 ≤ x := by omega
  have hx7' : x7 ≤ x := by omega
  have hx8' : x8 ≤ x := by omega
  dsimp only
  set r' : ℕ := j - 1 - varpi b with hr'def
  set W : ℕ → ℝ := Wfun flat lam (lam0Of x) b (BOf x) k (j - 1) x with hWdef
  have e1 := hx1 x hx1' j hj1 hj2
  have e2 := hx2 x hx2' j hj1 hj2
  have e3 := hx3 x hx3' j hj1 hj2
  have e5 := hx5 x hx5' j hj1 hj2
  obtain ⟨hL2, hsb⟩ := hx6 x hx6'
  have hr'R : (r' : ℝ) ≤ R * Real.log (Real.log (x : ℝ)) := by
    rw [hr'def, rp_cast j (varpi b) hj1]; exact hj2
  obtain ⟨hm, hαR⟩ := alpha_le_Rq b R hR flat hL2 hsb hr'R
  have hα0 : 0 ≤ (r' : ℝ) / mb b x := div_nonneg (Nat.cast_nonneg _) hm.le
  obtain ⟨hEb, -⟩ := hE' flat b hb hRC
  obtain ⟨-, hA0, hA1⟩ := hEb ((r' : ℝ) / mb b x) hα0 hαR
  generalize hAdef : Afun flat b ((r' : ℝ) / mb b x) = A at hA0 hA1 e5 ⊢
  have hApos : 0 ≤ A := le_trans (by positivity) hA0
  have hT0K : (1 - η) * A ≤ K1 := by
    have : (1 - η) * A ≤ 1 * A := mul_le_mul_of_nonneg_right (by linarith) hApos
    linarith
  have hH : 0 ≤ Hstar b x r' := by
    unfold Hstar
    have hm' : 0 ≤ mb b x := hm.le
    have := Sb_nonneg b
    positivity
  generalize hHdef : Hstar b x r' = H at hH ⊢
  have hHL : HL b x (j - 1 - varpi b) = H * Real.log (x : ℝ) := by
    unfold HL; rw [← hHdef]
  rw [hHL] at e1 e2 e3 e5
  generalize hLdef : Real.log (x : ℝ) = L at e1 e2 e3 e5
  have hLbig : (K1 + 1) * (-Real.log η) / (ε0 / 2) - Real.log η ≤ L := hLdef ▸ hx7 x hx7'
  have hLbig2 : 1 - Real.log η ≤ L := hLdef ▸ hx8 x hx8'
  have hlogη : Real.log η ≤ 0 := Real.log_nonpos hη.le (by linarith)
  have hLpos : 0 < L + Real.log η := by linarith
  have hL : 0 < L := by linarith
  have hsmall : (K1 + 1) * (L - (L + Real.log η)) ≤ ε0 / 2 * (L + Real.log η) := by
    have h : (K1 + 1) * (-Real.log η) / (ε0 / 2) ≤ L + Real.log η := by linarith
    rw [div_le_iff₀ (by positivity)] at h
    linarith
  have hW0 : ∀ n, 0 ≤ W n := fun n => Wfun_nonneg _ _ _ _ _ _ _ _ n
  have hYL : (∑ p ∈ primesI η x, Real.log (p : ℝ) * W (shiftNat b p)) ≤
      L * ∑ p ∈ primesI η x, W (shiftNat b p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    rw [← hLdef]
    exact mul_le_mul_of_nonneg_right (log_primesI η hη x p hp).2 (hW0 _)
  have hYc : (L + Real.log η) * (∑ p ∈ primesI η x, W (shiftNat b p)) ≤
      ∑ p ∈ primesI η x, Real.log (p : ℝ) * W (shiftNat b p) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro p hp
    rw [← hLdef]
    exact mul_le_mul_of_nonneg_right (log_primesI η hη x p hp).1 (hW0 _)
  generalize hXdef : (∑ p ∈ primesI η x, Real.log (p : ℝ) * W (shiftNat b p)) = X at hYL hYc
  have e1x : |X - Mfun flat lam η b x k j| ≤ ε' * (H * L) := by rw [← hXdef]; exact e1
  generalize Mfun flat lam η b x k j = M at e1x e2 e3
  generalize Sj flat η b x j = S at e2 e3 e5
  have hlam1 : lam⁻¹ ≤ lam⁻¹ ^ 2 := by
    have : 1 ≤ lam⁻¹ := by rw [one_le_inv₀ hl]; linarith
    rw [sq]; exact le_mul_of_one_le_left (by positivity) this
  have he0 : 0 ≤ K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) := by
    have : 0 ≤ lam⁻¹ := by positivity
    positivity
  have heerr : K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) ≤
      errOf K γ lam r' := by
    unfold errOf
    have : K * lam⁻¹ * Real.exp (-1 / (3 * lam)) ≤ K * lam⁻¹ ^ 2 * Real.exp (-1 / (3 * lam)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left hlam1 (by linarith)
    linarith
  generalize K * Real.exp (-γ * (r' : ℝ) / 3) + K * lam⁻¹ * Real.exp (-1 / (3 * lam)) = e
    at he0 heerr e3
  have e1' := abs_le.mp e1x
  have e5' := abs_le.mp e5
  have hHLnn : 0 ≤ H * L := mul_nonneg hH hL.le
  have hXu : X ≤ ((1 - η) * A + ε0 / 2) * (H * L) := by
    have h3 : ε' * (H * L) = ε0 / 6 * (H * L) := by rw [hε']
    linarith [e1'.2, e5'.2, e2]
  have hXl : ((1 - η) * A - e - ε0 / 2) * (H * L) ≤ X := by
    have h3 : ε' * (H * L) = ε0 / 6 * (H * L) := by rw [hε']
    linarith [e1'.1, e5'.1, e3]
  have hfin := step6_core hL hLpos (by linarith) hH hT0K he0 hε0p hsmall hYL hYc hXu hXl hε01
  refine le_trans hfin ?_
  apply mul_le_mul_of_nonneg_right _ hH
  linarith

end

end KcSatheShift

end
