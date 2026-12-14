import Conjectures.Erdos.EpsMrtL2ShortVariance.SieveKernel

namespace MrtShortVariance

open Filter Finset OAI.JointDickman OAI.TwoPointCorrelations
open scoped Classical Topology

noncomputable section

private theorem eventually_sieve_level (R : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ E : ℝ, L ^ (3 / 5 : ℝ) ≤ E →
      let Z := ⌊Real.exp (E / 4)⌋₊
      2 ≤ Z ∧ R ≤ (Z : ℝ) ∧ E / 8 ≤ Real.log (Z : ℝ) ∧
        ((Z + 1 : ℕ) : ℝ) ≤ 2 * Real.exp (E / 4) := by
  have ht : Tendsto (fun L : ℝ => Real.exp (L ^ (3 / 5 : ℝ) / 8)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop
      (show (0 : ℝ) < 3 / 5 by norm_num)).atTop_div_const (by norm_num))
  filter_upwards [ht.eventually_ge_atTop (max 2 R)] with L hL
  intro E hE Z
  have h1 : max 2 R ≤ Real.exp (E / 8) := hL.trans
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hE (by norm_num)))
  have h2 : (Real.exp (E / 8)) ^ 2 = Real.exp (E / 4) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  have hfloor : Real.exp (E / 8) ≤ (Z : ℝ) := by
    have hh := Nat.lt_floor_add_one (Real.exp (E / 4))
    change Real.exp (E / 4) < (Z : ℝ) + 1 at hh
    rw [← h2] at hh
    have htwo := (le_max_left (2 : ℝ) R).trans h1
    nlinarith only [hh, htwo, sq_nonneg (Real.exp (E / 8) - 1)]
  have hZ2 : (2 : ℝ) ≤ Z := (le_max_left _ _).trans (h1.trans hfloor)
  refine ⟨by exact_mod_cast hZ2, (le_max_right _ _).trans (h1.trans hfloor), ?_, ?_⟩
  · simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hfloor
  · have hf := Nat.floor_le (Real.exp_pos (E / 4)).le
    change (Z : ℝ) ≤ Real.exp (E / 4) at hf
    push_cast
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) ((le_max_left _ _).trans h1) 2
    rw [h2] at hh
    linarith

private theorem eventually_sieve_budget (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ E : ℝ, L ^ (3 / 5 : ℝ) ≤ E → E ≤ L →
      (2 * C * L) * Real.exp (L ^ (1 / 5 : ℝ) + E / 4 - E) ≤ 1 / E := by
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (10 / 3 : ℝ) (1 / 2 : ℝ)
    (by norm_num)).comp (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 5 by norm_num))
  have hlim' := (hlim.const_mul (2 * C)).eventually
    (eventually_le_nhds (by simp : 2 * C * 0 < (1 : ℝ)))
  filter_upwards [hlim', eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 2 / 5 by norm_num)).eventually_ge_atTop 4]
    with L hlim hL hpow
  intro E hE hEL
  have hL0 : 0 < L := by linarith
  have hE0 : 0 < E := (Real.rpow_pos_of_pos hL0 _).trans_le hE
  have hpow' : L ^ (1 / 5 : ℝ) * L ^ (2 / 5 : ℝ) = L ^ (3 / 5 : ℝ) := by
    rw [← Real.rpow_add hL0]
    norm_num
  have hsingle := mul_le_mul_of_nonneg_left hpow (show 0 ≤ L ^ (1 / 5 : ℝ) by positivity)
  rw [hpow'] at hsingle
  change 2 * C * ((L ^ (3 / 5 : ℝ)) ^ (10 / 3 : ℝ) *
    Real.exp (-(1 / 2 : ℝ) * L ^ (3 / 5 : ℝ))) ≤ 1 at hlim
  rw [← Real.rpow_mul hL0.le, show (3 / 5 : ℝ) * (10 / 3) = 2 by norm_num,
    Real.rpow_two] at hlim
  have he : L ^ (1 / 5 : ℝ) + E / 4 - E ≤ -(1 / 2 : ℝ) * L ^ (3 / 5 : ℝ) := by linarith
  apply (le_div_iff₀ hE0).mpr
  calc
    _ ≤ (2 * C * L) * Real.exp (-(1 / 2 : ℝ) * L ^ (3 / 5 : ℝ)) * L := by
      have hh := Real.exp_le_exp.mpr he
      gcongr
    _ = 2 * C * (L ^ 2 * Real.exp (-(1 / 2 : ℝ) * L ^ (3 / 5 : ℝ))) := by ring
    _ ≤ _ := hlim

theorem wide_prime_sampling :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ a : ℝ,
      Real.exp ((Real.log X) ^ (9 / 10 : ℝ)) ≤ a → a ≤ X →
      ∀ (P : Finset ℕ) (S : Finset ℝ) (b : ℕ → ℂ),
        (∀ p ∈ P, p.Prime ∧ a ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * a) →
        (∀ t ∈ S, ∀ u ∈ S, |t - u| ≤ 2 * X) →
        (∀ t ∈ S, ∀ u ∈ S, t ≠ u → 1 ≤ |t - u|) →
        (S.card : ℝ) ≤ Real.exp ((Real.log X) ^ (1 / 5 : ℝ)) →
        (∑ t ∈ S, ‖mrtExponentialPolynomial P b (fun p => -Real.log (p : ℝ)) t‖ ^ 2) ≤
          C * a * (Real.log X) ^ 2 / (Real.log a) ^ 3 * ∑ p ∈ P, ‖b p‖ ^ 2 := by
  obtain ⟨C₀, hC₀, hsample⟩ := mellin_prime_sampling
  obtain ⟨D, hD, hsurvive⟩ := prime_survival_eventually_le
  obtain ⟨R, hR⟩ := eventually_atTop.mp hsurvive
  let K₀ := 6 + 96 * Real.exp 13
  let C := 8 * (256 * C₀ * D + 1) * (11 ^ 3 * 10 ^ 17)
  have hK₀ : 0 ≤ K₀ := by unfold K₀; positivity
  refine ⟨C, by unfold C; positivity, ?_⟩
  have hqevent : ∀ᶠ a : ℝ in atTop, 16 ≤ ⌊a ^ (1 / 10 : ℝ)⌋₊ ∧
      (⌊a ^ (1 / 10 : ℝ)⌋₊ : ℝ) ^ 10 ≤ a ∧ a ≤ (⌊a ^ (1 / 10 : ℝ)⌋₊ : ℝ) ^ 11 ∧
      a ^ (1 / 20 : ℝ) ≤ (⌊a ^ (1 / 10 : ℝ)⌋₊ : ℝ) := by
    filter_upwards [mellin_real_scale_eventually,
      (tendsto_nat_floor_atTop.comp (tendsto_rpow_atTop
        (show (0 : ℝ) < 1 / 10 by norm_num))).eventually_ge_atTop 16] with a ha hq
    exact ⟨hq, ha.2⟩
  obtain ⟨A, hA⟩ := eventually_atTop.mp hqevent
  filter_upwards [Real.tendsto_log_atTop.eventually wide_sieve_kernel,
    Real.tendsto_log_atTop.eventually sieveExponent_eventually_large,
    Real.tendsto_log_atTop.eventually (eventually_sieve_level R),
    Real.tendsto_log_atTop.eventually (eventually_sieve_budget K₀ hK₀),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    (((Real.tendsto_exp_atTop.comp (tendsto_rpow_atTop
      (show (0 : ℝ) < 9 / 10 by norm_num))).comp Real.tendsto_log_atTop)).eventually_ge_atTop A]
    with X hk hlarge hlevel hbudget hL hX
  intro a ha haX P S b hP hdiam hsep hcard
  let L := Real.log X
  let q := ⌊a ^ (1 / 10 : ℝ)⌋₊
  let v := Real.log (q : ℝ)
  let E := sieveExponent L v
  let Z := ⌊Real.exp (E / 4)⌋₊
  let Q := (Icc 2 Z).filter Nat.Prime
  let δ := K₀ * L * a * Real.exp (-E)
  obtain ⟨hq, haq₁, haq₂, hqal⟩ := hA a (hX.trans ha)
  have hqR : (16 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hq1 : (1 : ℝ) ≤ q := by linarith
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := (Real.exp_pos _).trans_le ha
  have hXa : 0 < X := ha0.trans_le haX
  have hv0 : 0 < v := Real.log_pos (by linarith)
  have hvhi : v ≤ L := by
    have hqa : (q : ℝ) ≤ a := (le_self_pow₀ hq1 (by norm_num : 10 ≠ 0)).trans haq₁
    exact Real.log_le_log hq0 (hqa.trans haX)
  have hloglow : L ^ (9 / 10 : ℝ) / 20 ≤ v := by
    have hh := Real.log_le_log (Real.rpow_pos_of_pos ha0 (1 / 20 : ℝ)) hqal
    rw [Real.log_rpow ha0] at hh
    have hh' := Real.log_le_log (Real.exp_pos _) ha
    rw [Real.log_exp] at hh'
    linarith
  have hE := hlarge v hloglow
  have hEhi := sieveExponent_le hL0 hv0.le hvhi
  have hEL : E ≤ L := by linarith
  have hE0 : 0 < E := (Real.rpow_pos_of_pos hL0 _).trans_le hE
  obtain ⟨hZ₂, hZR, hZlog, hZplus⟩ := hlevel E hE
  have hZ0 : (0 : ℝ) < Z := by exact_mod_cast (show 0 < Z from zero_lt_two.trans_le hZ₂)
  have hZq : Z ≤ q := by
    apply (Nat.cast_le (α := ℝ)).mp
    exact (Nat.floor_le (Real.exp_pos (E / 4)).le).trans
      ((Real.exp_le_exp.mpr (show E / 4 ≤ v by linarith)).trans_eq (Real.exp_log hq0))
  have hqZ : (Z : ℝ) < a := (show (Z : ℝ) ≤ q by exact_mod_cast hZq).trans_lt
    ((lt_self_pow₀ (by linarith : (1 : ℝ) < q) (by norm_num : 1 < 10)).trans_le haq₁)
  have hprod := hR (Z : ℝ) hZR
  rw [Nat.floor_natCast] at hprod
  change (∏ p ∈ Q, (1 - 1 / (p : ℝ))) ≤ D / Real.log (Z : ℝ) at hprod
  have hprod' : (∏ p ∈ Q, (1 - 1 / (p : ℝ))) ≤ 8 * D / E := by
    apply hprod.trans
    have hh := div_le_div_of_nonneg_left hD.le (by positivity : 0 < E / 8) hZlog
    exact hh.trans_eq (by ring)
  have hQK : P ⊆ Icc 1 (q ^ 12) := by
    intro p hp
    refine mem_Icc.mpr ⟨(hP p hp).1.one_le, ?_⟩
    have hh := (hP p hp).2.2.trans (mul_le_mul_of_nonneg_left haq₂ (by norm_num : (0 : ℝ) ≤ 2))
    have htwo : (2 : ℝ) ≤ q := by linarith
    have hh' := mul_le_mul_of_nonneg_right htwo (pow_nonneg hq0.le 11)
    rw [← pow_succ'] at hh'
    exact_mod_cast hh.trans hh'
  have hker (U : Finset ℕ) (hU : U ∈ Q.powerset.filter (fun V => (∏ p ∈ V, p) ≤ Z))
      (s : ℝ) (hs : s ∈ S) (t : ℝ) (ht : t ∈ S) :
      ‖mellinSieveDiscreteKernel (q ^ 12) (∏ p ∈ U, p) a (s - t) -
        mellinSieveMainKernel a (s - t) / ((∏ p ∈ U, p : ℕ) : ℂ)‖ ≤ δ := by
    have hsub := mem_powerset.mp (mem_filter.mp hU).1
    have hd : 0 < ∏ p ∈ U, p := prod_pos
      (fun p hp => (mem_filter.mp (hsub hp)).2.pos)
    have hdq := (mem_filter.mp hU).2.trans hZq
    have htbound : |s - t| ≤ Real.exp (2 * L) := by
      have h : 2 * X ≤ X ^ 2 := by
        have hh := (Real.exp_one_gt_two.trans_le (Real.exp_le_exp.mpr hL)).le
        rw [Real.exp_log hXa] at hh
        nlinarith only [mul_le_mul_of_nonneg_right hh hXa.le]
      rw [show Real.exp (2 * L) = X ^ 2 by
        rw [two_mul, Real.exp_add]; unfold L; rw [Real.exp_log hXa, sq]]
      exact (hdiam s hs t ht).trans h
    have hh := hk q _ a (s - t) hq hd hdq hloglow hvhi haq₁ haq₂ htbound
    have hJ : ((Nat.log 2 (q ^ 3) + 1 : ℕ) : ℝ) ≤ 8 * L :=
      (mellin_dyadic_count_le (by omega : 2 ≤ q)).trans (by linarith)
    have hpow : (q : ℝ) ^ 9 ≤ a * Real.exp (-E) := by
      have he : (q : ℝ) ^ 9 = (q : ℝ) ^ 10 * Real.exp (-v) := by
        rw [Real.exp_neg]
        unfold v
        rw [Real.exp_log hq0]
        field_simp
      rw [he]
      have hsmall := Real.exp_le_exp.mpr (show -v ≤ -E by linarith)
      gcongr
    apply hh.trans
    change 6 * (q : ℝ) ^ 9 + ((Nat.log 2 (q ^ 3) + 1 : ℕ) : ℝ) *
      (12 * Real.exp 13 * a * Real.exp (-E)) ≤ δ
    calc
      _ ≤ 6 * (a * Real.exp (-E)) + (8 * L) * (12 * Real.exp 13 * a * Real.exp (-E)) := by gcongr
      _ ≤ 6 * L * (a * Real.exp (-E)) + (8 * L) * (12 * Real.exp 13 * a * Real.exp (-E)) := by
        have h₁ := mul_le_mul_of_nonneg_right (show 6 ≤ 6 * L by linarith) (show 0 ≤ a * Real.exp (-E) by positivity)
        exact add_le_add h₁ le_rfl
      _ = _ := by unfold δ K₀; ring
  have hb := hsample (q ^ 12) Z Q P a S δ hZ₂ ha0 (by unfold δ; positivity)
    (fun p hp => ⟨(mem_filter.mp hp).2, (mem_Icc.mp (mem_filter.mp hp).1).2⟩)
    hQK (fun p hp => ⟨(hP p hp).1, by exact_mod_cast hqZ.trans_le (hP p hp).2.1⟩)
    (fun p hp => (hP p hp).2) hsep hker b
  have hcost : ((Z + 1 : ℕ) : ℝ) * δ * (S.card : ℝ) ≤ a / E := by
    have hh := hbudget E hE hEL
    calc
      _ ≤ 2 * Real.exp (E / 4) * δ * Real.exp (L ^ (1 / 5 : ℝ)) := by gcongr
      _ = a * ((2 * K₀ * L) * Real.exp (L ^ (1 / 5 : ℝ) + E / 4 - E)) := by
        unfold δ
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_add]
        ring
      _ ≤ a * (1 / E) := mul_le_mul_of_nonneg_left hh ha0.le
      _ = _ := by ring
  have hcoeff : (8 * (256 * C₀ * D + 1)) * a / E ≤ C * a * L ^ 2 / (Real.log a) ^ 3 := by
    have hlog : Real.log a ≤ 11 * v := by
      have hh := Real.log_le_log ha0 haq₂
      rwa [Real.log_pow] at hh
    have hloga : 0 < Real.log a := by
      have hh := Real.log_le_log (Real.exp_pos _) ha
      rw [Real.log_exp] at hh
      exact (Real.rpow_pos_of_pos hL0 _).trans_le hh
    have hp := pow_le_pow_left₀ hloga.le hlog 3
    have hv3 : (11 * v) ^ 3 = 11 ^ 3 * v ^ 3 := mul_pow _ _ _
    rw [hv3] at hp
    unfold C E sieveExponent
    rw [div_div_eq_mul_div]
    calc
      _ ≤ (8 * (256 * C₀ * D + 1)) * a * ((10 ^ 17 : ℝ) * L ^ 2) /
        ((Real.log a) ^ 3 / 11 ^ 3) := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 11 ^ 3)).mpr (by simpa only [mul_comm] using hp)
      _ = _ := by field_simp
  apply hb.trans
  calc
    _ ≤ 8 * (32 * C₀ * a * (8 * D / E) + a / E) * ∑ p ∈ P, ‖b p‖ ^ 2 := by gcongr
    _ = ((8 * (256 * C₀ * D + 1)) * a / E) * ∑ p ∈ P, ‖b p‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hcoeff (by positivity)

end

end MrtShortVariance
