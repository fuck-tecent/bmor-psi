import Mathlib
import Conjectures.Goldbach.KcOmegaShiftEvenBetahat.OccAndTotient
import Conjectures.Goldbach.KcOmegaTwoLinearSieve

/-!
Two-linear-sieve upper bounds for fixed nonzero even shift `b`:
- `Naux b x = 2 ^ Nat.clog 2 (x + b.natAbs + 1)` power-of-two auxiliary scale;
- `two_linear_sieve_shift`: Bombieri-Davenport bound for `b + d * q` prime;
- `pib_upper_le_seven`: upper bound `(4 + ε) * Hb b j x` for `1 <= j <= 7`;
- `edge_shift_Munion_le`: uniform edge bound `C_E * η * Hb b (r + 1) x` for `p < η * x`;
- `pib_upper_bad`: upper bound `(4 * multinomBad r θ + ε / 8) * Hb b (r + 1) x` for `Bad`.
-/

namespace KcOmegaShiftEven

open Finset Filter
open scoped BigOperators Classical Topology

noncomputable section

/-! ### 1. Basic shift objects and `Naux` -/

def Sb (b : ℤ) : ℝ :=
  2 * C2 * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

def Hb (b : ℤ) (j x : ℕ) : ℝ :=
  Sb b * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ (j - 1) /
    (((Nat.factorial (j - 1)) : ℝ) * (Real.log (x : ℝ)) ^ 2)

def pib (b : ℤ) (j x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = j)).card

def pibb (b : ℤ) (j x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter (fun p =>
    Nat.Prime p ∧ Squarefree (Int.natAbs ((p : ℤ) - b)) ∧
      (Int.natAbs ((p : ℤ) - b)).primeFactors.card = j)).card

def Naux (b : ℤ) (x : ℕ) : ℕ :=
  2 ^ (Nat.clog 2 (x + b.natAbs + 1))

theorem pibb_le_pib (b : ℤ) (j x : ℕ) : pibb b j x ≤ pib b j x := by
  unfold pibb pib
  refine Finset.card_le_card fun p hp => ?_
  obtain ⟨hpR, hpr, hsq, hpf⟩ := Finset.mem_filter.mp hp
  refine Finset.mem_filter.mpr ⟨hpR, hpr, ?_⟩
  have hne : Int.natAbs ((p : ℤ) - b) ≠ 0 := by
    intro h0; rw [h0] at hsq; exact not_squarefree_zero hsq
  have hnd := (Nat.squarefree_iff_nodup_primeFactorsList hne).mp hsq
  rw [cardFactors_eq_length, ← List.toFinset_card_of_nodup hnd]
  exact hpf

theorem Sb_ge_two_C2 (b : ℤ) : 2 * C2 ≤ Sb b := by
  unfold Sb
  have h1 : (1 : ℝ) ≤ ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2) := by
    have hconst : (1 : ℝ) = ∏ _p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), (1 : ℝ) := by simp
    rw [hconst]
    refine Finset.prod_le_prod₀ (fun _ _ => zero_le_one) fun p hp => ?_
    have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
    exact (one_le_div (by linarith)).mpr (by linarith)
  have hC2 := C2_pos
  nlinarith

theorem Sb_pos (b : ℤ) : 0 < Sb b := lt_of_lt_of_le (by have := C2_pos; linarith) (Sb_ge_two_C2 b)

theorem Naux_ge (b : ℤ) (x : ℕ) : x + b.natAbs + 1 ≤ Naux b x :=
  Nat.le_pow_clog (by norm_num) _

theorem Naux_le (b : ℤ) (x : ℕ) : Naux b x ≤ 2 * (x + b.natAbs + 1) := by
  unfold Naux
  set m := x + b.natAbs + 1
  have hm1 : 1 ≤ m := by omega
  rcases Nat.eq_zero_or_pos (Nat.clog 2 m) with h0 | hpos
  · rw [h0, pow_zero]; omega
  · have hlt : 2 ^ (Nat.clog 2 m - 1) < m :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).mp (Nat.sub_lt hpos one_pos)
    have hpow : 2 ^ Nat.clog 2 m = 2 * 2 ^ (Nat.clog 2 m - 1) := by
      conv_lhs => rw [show Nat.clog 2 m = (Nat.clog 2 m - 1) + 1 by omega, pow_succ']
    omega

theorem Naux_even (b : ℤ) {x : ℕ} (hx : 1 ≤ x) : Even (Naux b x) := by
  unfold Naux
  have hclog : 1 ≤ Nat.clog 2 (x + b.natAbs + 1) := by
    by_contra h
    have h0 : Nat.clog 2 (x + b.natAbs + 1) = 0 := by omega
    have hle := Nat.le_pow_clog (by norm_num : 1 < 2) (x + b.natAbs + 1)
    rw [h0, pow_zero] at hle; omega
  refine ⟨2 ^ (Nat.clog 2 (x + b.natAbs + 1) - 1), ?_⟩
  conv_lhs => rw [show Nat.clog 2 (x + b.natAbs + 1) = (Nat.clog 2 (x + b.natAbs + 1) - 1) + 1 by omega, pow_succ']
  ring

theorem Naux_coprime_of_odd (b : ℤ) (x d : ℕ) (hodd : ¬ 2 ∣ d) : Nat.Coprime d (Naux b x) := by
  unfold Naux
  refine Nat.Coprime.pow_right _ ?_
  exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hodd |>.symm

theorem Naux_tendsto (b : ℤ) : Tendsto (fun x : ℕ => Naux b x) atTop atTop :=
  tendsto_atTop_mono (fun x => le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x)) tendsto_id

theorem log_Naux_ratio_tendsto (b : ℤ) :
    Tendsto (fun x : ℕ => Real.log (Naux b x : ℝ) / Real.log (x : ℝ)) atTop (nhds 1) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlo : ∀ᶠ x : ℕ in atTop, (1 : ℝ) ≤ Real.log (Naux b x : ℝ) / Real.log (x : ℝ) := by
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with x hx
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hL0 : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast show 1 < x by omega)
    rw [one_le_div hL0]
    exact Real.log_le_log hx0 (by exact_mod_cast le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x))
  have hhi : ∀ᶠ x : ℕ in atTop,
      Real.log (Naux b x : ℝ) / Real.log (x : ℝ) ≤ 1 + Real.log 4 / Real.log (x : ℝ) := by
    filter_upwards [eventually_ge_atTop (max (b.natAbs + 1) 3)] with x hx
    have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
    have hxb : b.natAbs + 1 ≤ x := (le_max_left _ _).trans hx
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hL0 : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast show 1 < x by omega)
    have hle4 : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by
      have h1 := Naux_le b x
      exact_mod_cast (show Naux b x ≤ 4 * x by omega)
    have hlog4 : Real.log (Naux b x : ℝ) ≤ Real.log 4 + Real.log (x : ℝ) := by
      calc Real.log (Naux b x : ℝ) ≤ Real.log (4 * (x : ℝ)) :=
            Real.log_le_log (by exact_mod_cast lt_of_lt_of_le (by omega : 0 < x + b.natAbs + 1) (Naux_ge b x)) hle4
        _ = Real.log 4 + Real.log (x : ℝ) := Real.log_mul (by norm_num) hx0.ne'
    rw [div_le_iff₀ hL0]
    have hrew : (1 + Real.log 4 / Real.log (x : ℝ)) * Real.log (x : ℝ) = Real.log (x : ℝ) + Real.log 4 := by
      field_simp [hL0.ne']
    linarith
  have hup_t : Tendsto (fun x : ℕ => 1 + Real.log 4 / Real.log (x : ℝ)) atTop (nhds 1) := by
    convert (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hlog) using 1
    norm_num
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_t hlo hhi

theorem ll_Naux_ratio_tendsto (b : ℤ) :
    Tendsto (fun x : ℕ => Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) atTop (nhds 1) := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hrat := log_Naux_ratio_tendsto b
  have hlog_rat : Tendsto (fun x : ℕ => Real.log (Real.log (Naux b x : ℝ) / Real.log (x : ℝ))) atTop (nhds 0) := by
    have h1 := (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp hrat
    simpa only [Function.comp_def, Real.log_one] using h1
  have hdiv0 : Tendsto (fun x : ℕ => Real.log (Real.log (Naux b x : ℝ) / Real.log (x : ℝ)) / Real.log (Real.log (x : ℝ)))
      atTop (nhds 0) := by
    have h0 := hlog_rat.div_atTop hll
    exact h0
  have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add hdiv0
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [hlog.eventually (eventually_gt_atTop (1 : ℝ)), hll.eventually (eventually_gt_atTop (0 : ℝ)),
    eventually_ge_atTop (3 : ℕ)] with x hL1 hll0 hx3
  have hLN0 : 0 < Real.log (Naux b x : ℝ) := by
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have h1' : Real.log (x : ℝ) ≤ Real.log (Naux b x : ℝ) :=
      Real.log_le_log hx0 (by exact_mod_cast le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x))
    linarith
  have hL0 : 0 < Real.log (x : ℝ) := by linarith
  rw [Real.log_div hLN0.ne' hL0.ne']
  field_simp [hll0.ne']
  ring

/-! ### 2. Two-linear-sieve wrapper for fixed even shift `b` -/

theorem two_linear_sieve_shift {b : ℤ} (hb : b ≠ 0) (hbe : Even b) (τ : ℝ) (hτ : 0 < τ) :
    ∃ X0 : ℝ, 2 ≤ X0 ∧ ∀ (Y : ℝ) (d : ℕ), 1 ≤ d → Nat.Coprime d b.natAbs →
      0 ≤ Y → X0 ≤ (Y + (b.natAbs : ℝ)) / (d : ℝ) →
      (((Finset.range (Nat.floor Y + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) ≤
      (4 + τ) * Sb b * rho d * ((Y + (b.natAbs : ℝ)) / (d : ℝ)) /
        (Real.log ((Y + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2 := by
  obtain ⟨X1, hSieve⟩ := Conjectures.Goldbach.KcOmegaTwoLinearSieve τ hτ
  refine ⟨max X1 2, le_max_right _ _, fun Y d hd1 hcop hY0 hXd => ?_⟩
  have hX1 : X1 ≤ (Y + (b.natAbs : ℝ)) / (d : ℝ) := (le_max_left _ _).trans hXd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
  have hevZ : Even (b * (d : ℤ)) := by
    obtain ⟨k, hk⟩ := hbe
    exact ⟨k * (d : ℤ), by rw [hk]; ring⟩
  have hbd := hSieve ((Y + (b.natAbs : ℝ)) / (d : ℝ)) hX1 d b (1 : ℤ) hd1 hb hcop hevZ (Or.inl rfl)
  have hcard : ((Finset.range (Nat.floor Y + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / d).Prime)).card ≤
      ((Finset.range (Nat.floor ((Y + (b.natAbs : ℝ)) / (d : ℝ)) + 1)).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + (1 : ℤ) * (d : ℤ) * (q : ℤ))))).card := by
    refine Finset.card_le_card_of_injOn (fun p => Int.natAbs ((p : ℤ) - b) / d) ?_ ?_
    · intro p hp
      obtain ⟨hpR, hpr, hpb, hdvd, hqp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hp)
      have hpY : (p : ℝ) ≤ Y :=
        (by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp hpR) : (p : ℝ) ≤ (Nat.floor Y : ℝ)).trans (Nat.floor_le hY0)
      have hposZ : (0 : ℤ) < (p : ℤ) - b := by
        have h1 : (b.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hpb
        have h2 : b ≤ (b.natAbs : ℤ) := Int.le_natAbs
        linarith
      have hnatAbs : ((Int.natAbs ((p : ℤ) - b) : ℕ) : ℤ) = (p : ℤ) - b := Int.natAbs_of_nonneg hposZ.le
      have hnatAbsR : (Int.natAbs ((p : ℤ) - b) : ℝ) ≤ Y + (b.natAbs : ℝ) := by
        have h1 : (Int.natAbs ((p : ℤ) - b) : ℝ) = (p : ℝ) - (b : ℝ) := by
          rw [← Int.cast_natCast (R := ℝ), hnatAbs]; push_cast; rfl
        have h2 : -(b : ℝ) ≤ (b.natAbs : ℝ) := by
          have := neg_abs_le (b : ℝ); rw [Nat.cast_natAbs, Int.cast_abs]; linarith
        linarith
      have hqle : Int.natAbs ((p : ℤ) - b) / d ≤ Nat.floor ((Y + (b.natAbs : ℝ)) / (d : ℝ)) := by
        refine Nat.le_floor ?_
        calc ((Int.natAbs ((p : ℤ) - b) / d : ℕ) : ℝ)
            ≤ (Int.natAbs ((p : ℤ) - b) : ℝ) / (d : ℝ) := Nat.cast_div_le
          _ ≤ (Y + (b.natAbs : ℝ)) / (d : ℝ) := div_le_div_of_nonneg_right hnatAbsR hd_pos.le
      have hback : Int.toNat (b + (1 : ℤ) * (d : ℤ) * ((Int.natAbs ((p : ℤ) - b) / d : ℕ) : ℤ)) = p := by
        have hmul : d * (Int.natAbs ((p : ℤ) - b) / d) = Int.natAbs ((p : ℤ) - b) := Nat.mul_div_cancel' hdvd
        have hmulZ : (d : ℤ) * ((Int.natAbs ((p : ℤ) - b) / d : ℕ) : ℤ) = (p : ℤ) - b := by
          have := congrArg (fun n : ℕ => (n : ℤ)) hmul
          rw [Nat.cast_mul, hnatAbs] at this; exact this
        have hsum : b + (1 : ℤ) * (d : ℤ) * ((Int.natAbs ((p : ℤ) - b) / d : ℕ) : ℤ) = (p : ℤ) := by linarith
        rw [hsum, Int.toNat_natCast]
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hqle), hqp, ?_⟩)
      dsimp only; rwa [hback]
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)
      have h2 := Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)
      dsimp only at heq
      have habs_eq : Int.natAbs ((p₁ : ℤ) - b) = Int.natAbs ((p₂ : ℤ) - b) := by
        rw [← Nat.mul_div_cancel' h1.2.2.2.1, ← Nat.mul_div_cancel' h2.2.2.2.1, heq]
      have hpos1 : (0 : ℤ) ≤ (p₁ : ℤ) - b := by
        have : (b.natAbs : ℤ) < (p₁ : ℤ) := by exact_mod_cast h1.2.2.1
        linarith [Int.le_natAbs (a := b)]
      have hpos2 : (0 : ℤ) ≤ (p₂ : ℤ) - b := by
        have : (b.natAbs : ℤ) < (p₂ : ℤ) := by exact_mod_cast h2.2.2.1
        linarith [Int.le_natAbs (a := b)]
      have hZ : (p₁ : ℤ) - b = (p₂ : ℤ) - b := by
        rw [← Int.natAbs_of_nonneg hpos1, ← Int.natAbs_of_nonneg hpos2, habs_eq]
      exact_mod_cast (show (p₁ : ℤ) = (p₂ : ℤ) by linarith)
  have hcast : (((Finset.range (Nat.floor Y + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) ≤
      (((Finset.range (Nat.floor ((Y + (b.natAbs : ℝ)) / (d : ℝ)) + 1)).filter
        (fun q => Nat.Prime q ∧ Nat.Prime (Int.toNat (b + (1 : ℤ) * (d : ℤ) * (q : ℤ))))).card : ℝ) := by
    exact_mod_cast hcard
  exact hcast.trans hbd

/-! ### 3. Reciprocal sum helpers for error divisors (independent of `N - p` vs `p - b`) -/

private theorem sum_inv_cardFactors_le' (N : ℕ) : ∀ s : ℕ,
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s), (1 : ℝ) / (d : ℝ) ≤
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ s := by
  intro s; induction s with
  | zero =>
    rw [pow_zero]
    have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = 0) ⊆ {1} := fun d hd => by
      obtain ⟨hdI, hcf⟩ := Finset.mem_filter.mp hd
      have hd1 := (Finset.mem_Icc.mp hdI).1
      rw [Finset.mem_singleton]
      by_contra hne
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
      rw [cardFactors_eq_length] at hcf
      have hmem : p ∈ d.primeFactorsList := (Nat.mem_primeFactorsList (by omega)).mpr ⟨hp, hpd⟩
      have hpos : 0 < d.primeFactorsList.length := List.length_pos_of_mem hmem
      omega
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity).trans (by simp)
  | succ s ih =>
    let Ps := (Finset.Icc 1 N).filter Nat.Prime
    let Ms := (Finset.Icc 1 N).filter (fun m => ArithmeticFunction.cardFactors m = s)
    have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s + 1) ⊆
        (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.2) := by
      intro d hd
      obtain ⟨hdI, hcf⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
      have hdne1 : d ≠ 1 := fun h => by subst h; simp at hcf
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hdne1
      refine Finset.mem_image.mpr ⟨(p, d / p), Finset.mem_product.mpr ⟨?_, ?_⟩, Nat.mul_div_cancel' hpd⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, (Nat.le_of_dvd (by omega) hpd).trans hdN⟩, hp⟩
      · have hdp_pos : 1 ≤ d / p := Nat.div_pos (Nat.le_of_dvd (by omega) hpd) hp.pos
        have hcf_mul : ArithmeticFunction.cardFactors d = ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors (d / p) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hpd]
          exact ArithmeticFunction.cardFactors_mul hp.ne_zero (by omega)
        rw [ArithmeticFunction.cardFactors_apply_prime hp] at hcf_mul
        have hcf_dp : ArithmeticFunction.cardFactors (d / p) = s := by omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdp_pos, (Nat.div_le_self d p).trans hdN⟩, hcf_dp⟩
    calc _ ≤ ∑ d ∈ (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.2), (1 : ℝ) / (d : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ ≤ ∑ x ∈ Ps ×ˢ Ms, (1 : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
          Finset.sum_image_le_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun _ _ => by positivity
      _ = (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) * (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) := by
          rw [Finset.sum_product]
          have hrew : ∀ p ∈ Ps, ∑ m ∈ Ms, (1 : ℝ) / ((p * m : ℕ) : ℝ) = ((1 : ℝ) / (p : ℝ)) * ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) := by
            intro p _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_mul]; ring
          rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
      _ ≤ (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) ^ s :=
          mul_le_mul_of_nonneg_left ih (Finset.sum_nonneg fun _ _ => by positivity)
      _ = (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) ^ (s + 1) := (pow_succ' _ s).symm

private theorem sum_inv_cardFactors_nonsqf_le' (N s : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s ∧ ¬ Squarefree d), (1 : ℝ) / (d : ℝ) ≤
      2 * (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ^ (s - 2) := by
  let Ps := (Finset.Icc 1 N).filter Nat.Prime
  let Ms := (Finset.Icc 1 N).filter (fun m => ArithmeticFunction.cardFactors m = s - 2)
  have hsub : (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = s ∧ ¬ Squarefree d) ⊆
      (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.1 * x.2) := by
    intro d hd
    obtain ⟨hdI, hcf, hnsq⟩ := Finset.mem_filter.mp hd
    obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
    rw [Nat.squarefree_iff_prime_squarefree] at hnsq; push Not at hnsq
    obtain ⟨p, hp, hppd⟩ := hnsq
    have hpp_pos : 0 < p * p := Nat.mul_pos hp.pos hp.pos
    have hdp_pos : 1 ≤ d / (p * p) := Nat.div_pos (Nat.le_of_dvd (by omega) hppd) hpp_pos
    have hcf_mul : ArithmeticFunction.cardFactors d =
        ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors p + ArithmeticFunction.cardFactors (d / (p * p)) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hppd]
      rw [ArithmeticFunction.cardFactors_mul hpp_pos.ne' (by omega), ArithmeticFunction.cardFactors_mul hp.ne_zero hp.ne_zero]
    rw [ArithmeticFunction.cardFactors_apply_prime hp] at hcf_mul
    have hcf_dp : ArithmeticFunction.cardFactors (d / (p * p)) = s - 2 := by omega
    have hpN : p ≤ N := (Nat.le_of_dvd (by omega) ((dvd_mul_right p p).trans hppd)).trans hdN
    exact Finset.mem_image.mpr ⟨(p, d / (p * p)), Finset.mem_product.mpr ⟨
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpN⟩, hp⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hdp_pos, (Nat.div_le_self _ _).trans hdN⟩, hcf_dp⟩⟩,
      Nat.mul_div_cancel' hppd⟩
  calc _ ≤ ∑ d ∈ (Ps ×ˢ Ms).image (fun x : ℕ × ℕ => x.1 * x.1 * x.2), (1 : ℝ) / (d : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ ∑ x ∈ Ps ×ˢ Ms, (1 : ℝ) / ((x.1 * x.1 * x.2 : ℕ) : ℝ) :=
        Finset.sum_image_le_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) fun _ _ => by positivity
    _ = (∑ p ∈ Ps, (1 : ℝ) / ((p : ℝ) * (p : ℝ))) * (∑ m ∈ Ms, (1 : ℝ) / (m : ℝ)) := by
        rw [Finset.sum_product]
        have hrew : ∀ p ∈ Ps, ∑ m ∈ Ms, (1 : ℝ) / ((p * p * m : ℕ) : ℝ) =
            ((1 : ℝ) / ((p : ℝ) * (p : ℝ))) * ∑ m ∈ Ms, (1 : ℝ) / (m : ℝ) := by
          intro p _; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ => by rw [Nat.cast_mul, Nat.cast_mul]; ring
        rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul]
    _ ≤ 2 * (∑ p ∈ Ps, (1 : ℝ) / (p : ℝ)) ^ (s - 2) :=
        mul_le_mul (sum_inv_sq_primes_le_two Ps fun p hp => (Finset.mem_filter.mp hp).2)
          (sum_inv_cardFactors_le' N (s - 2)) (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)

private theorem list_prod_le_pow' (l : List ℕ) (q : ℕ) (hq : ∀ x ∈ l, x ≤ q) :
    l.prod ≤ q ^ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.prod_cons, List.length_cons, pow_succ']
    exact Nat.mul_le_mul (hq a (by simp)) (ih fun x hx => hq x (by simp [hx]))

/-! ### 4. Split by largest prime factor of `|p - b|` -/

theorem split_shift_maxPrime {b : ℤ} {x r : ℕ} (hx : 10 ≤ x) (_hr : 1 ≤ r)
    (P_p : ℕ → Prop) [DecidablePred P_p] (D : Finset ℕ)
    (hcover : ∀ p : ℕ, p ≤ x → p.Prime → b.natAbs < p → 2 < p →
      (x : ℝ) / (Real.log (x : ℝ)) ^ 3 < (Int.natAbs ((p : ℤ) - b) : ℝ) →
      ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 1 → P_p p →
      ∃ q : ℕ, q.Prime ∧ q ∣ Int.natAbs ((p : ℤ) - b) ∧ Int.natAbs ((p : ℤ) - b) / q ∈ D ∧
        Int.natAbs ((p : ℤ) - b) ≤ q ^ (r + 1)) :
    (((Finset.range (x + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 1 ∧ P_p p)).card : ℝ) ≤
      (b.natAbs : ℝ) + 4 + ((x : ℝ) / (Real.log (x : ℝ)) ^ 3 + 1) +
        ∑ d ∈ D, (((Finset.range (x + 1)).filter (fun p : ℕ =>
          Nat.Prime p ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) := by
  set S := (Finset.range (x + 1)).filter (fun p : ℕ =>
    Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 1 ∧ P_p p)
  set S1 := S.filter (fun p => p ≤ b.natAbs ∨ p ≤ 2)
  set S2 := S.filter (fun p => b.natAbs < p ∧ 2 < p ∧ (Int.natAbs ((p : ℤ) - b) : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 3)
  set S3 := S.filter (fun p => b.natAbs < p ∧ 2 < p ∧ (x : ℝ) / (Real.log (x : ℝ)) ^ 3 < (Int.natAbs ((p : ℤ) - b) : ℝ))
  have hSsub : S ⊆ (S1 ∪ S2) ∪ S3 := fun p hp => by
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : p ≤ b.natAbs ∨ p ≤ 2
    · exact Or.inl (Or.inl ⟨hp, h1⟩)
    · push Not at h1
      by_cases h2 : (Int.natAbs ((p : ℤ) - b) : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 3
      · exact Or.inl (Or.inr ⟨hp, h1.1, h1.2, h2⟩)
      · exact Or.inr ⟨hp, h1.1, h1.2, lt_of_not_ge h2⟩
  have hS1_le : (S1.card : ℝ) ≤ (b.natAbs : ℝ) + 4 := by
    have hsub : S1 ⊆ Finset.range (max b.natAbs 2 + 1) := fun p hp => by
      have h1 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_range.mpr (by omega)
    have hc : S1.card ≤ max b.natAbs 2 + 1 := (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
    have hle : max b.natAbs 2 + 1 ≤ b.natAbs + 4 := by omega
    exact_mod_cast hc.trans hle
  have hS2_le : (S2.card : ℝ) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 3 + 1 := by
    have hL0 : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast show 1 < x by omega)
    have hinj : S2.card ≤ (Finset.range (Nat.floor ((x : ℝ) / (Real.log (x : ℝ)) ^ 3) + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun p => Int.natAbs ((p : ℤ) - b)) ?_ ?_
      · intro p hp
        have hle := (Finset.mem_filter.mp (Finset.mem_coe.mp hp)).2.2.2
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hle)))
      · intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2.1
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2.1
        dsimp only at heq
        have hp1 : (0 : ℤ) ≤ (p₁ : ℤ) - b := by
          have : (b.natAbs : ℤ) < (p₁ : ℤ) := by exact_mod_cast h1
          linarith [Int.le_natAbs (a := b)]
        have hp2 : (0 : ℤ) ≤ (p₂ : ℤ) - b := by
          have : (b.natAbs : ℤ) < (p₂ : ℤ) := by exact_mod_cast h2
          linarith [Int.le_natAbs (a := b)]
        have hZ : (p₁ : ℤ) - b = (p₂ : ℤ) - b := by
          rw [← Int.natAbs_of_nonneg hp1, ← Int.natAbs_of_nonneg hp2, heq]
        exact_mod_cast (show (p₁ : ℤ) = (p₂ : ℤ) by linarith)
    rw [Finset.card_range] at hinj
    have hcast : (S2.card : ℝ) ≤ (Nat.floor ((x : ℝ) / (Real.log (x : ℝ)) ^ 3) : ℝ) + 1 := by exact_mod_cast hinj
    linarith [Nat.floor_le (div_nonneg (Nat.cast_nonneg x) (pow_nonneg hL0.le 3))]
  have hS3_le : (S3.card : ℝ) ≤ ∑ d ∈ D,
      (((Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) := by
    have hcov : S3 ⊆ D.biUnion (fun d => (Finset.range (x + 1)).filter (fun p =>
        p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
          (Int.natAbs ((p : ℤ) - b) / d).Prime)) := by
      intro p hp
      obtain ⟨hpS, hpb, hp2, hgt⟩ := Finset.mem_filter.mp hp
      obtain ⟨hpR, hpr, hcf, hPp⟩ := Finset.mem_filter.mp hpS
      obtain ⟨q, hqp, hqdvd, hdD, _⟩ := hcover p (Nat.le_of_lt_succ (Finset.mem_range.mp hpR)) hpr hpb hp2 hgt hcf hPp
      have hd_dvd : Int.natAbs ((p : ℤ) - b) / q ∣ Int.natAbs ((p : ℤ) - b) := Nat.div_dvd_of_dvd hqdvd
      have hback : Int.natAbs ((p : ℤ) - b) / (Int.natAbs ((p : ℤ) - b) / q) = q := by
        have hposZ : (0 : ℤ) < (p : ℤ) - b := by
          have : (b.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hpb
          linarith [Int.le_natAbs (a := b)]
        have hpos : 0 < Int.natAbs ((p : ℤ) - b) := Int.natAbs_pos.mpr hposZ.ne'
        have hd_pos : 0 < Int.natAbs ((p : ℤ) - b) / q := Nat.div_pos (Nat.le_of_dvd hpos hqdvd) hqp.pos
        exact Nat.div_eq_of_eq_mul_left hd_pos (Nat.mul_div_cancel' hqdvd).symm
      exact Finset.mem_biUnion.mpr ⟨Int.natAbs ((p : ℤ) - b) / q, hdD,
        Finset.mem_filter.mpr ⟨hpR, hpr, hpb, hd_dvd, by rw [hback]; exact hqp⟩⟩
    exact_mod_cast (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have htot : S.card ≤ S1.card + S2.card + S3.card :=
    (Finset.card_le_card hSsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have htotR : (S.card : ℝ) ≤ (S1.card : ℝ) + (S2.card : ℝ) + (S3.card : ℝ) := by exact_mod_cast htot
  linarith

/-! ### 5. Universal error-divisor and high-prime sieve bounds for fixed even `b` -/

theorem sieve_shift_universal_err_o {b : ℤ} (hb : b ≠ 0) (hbe : Even b)
    {r : ℕ} (hr : 1 ≤ r) {B δs τ : ℝ} (hB : 1 ≤ B) (hδs : 0 < δs) (hδs1 : δs ≤ 1 / 2) (hτ : 0 < τ) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      let N := Naux b x
      let Derr := (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
        (¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ p ∈ d.primeFactors, (p : ℝ) ≤ (Real.log (N : ℝ)) ^ B))
      (∑ d ∈ Derr, (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ)) ≤
        τ * Hb b (r + 1) x := by
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  obtain ⟨X0, _, hSieve⟩ := two_linear_sieve_shift hb hbe 1 one_pos
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlogN : Tendsto (fun x : ℕ => Real.log (Naux b x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))
  have hllN : Tendsto (fun x : ℕ => Real.log (Real.log (Naux b x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogN
  let K : ℝ := 10 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r
  have hK0 : 0 < K := by positivity
  let C_const : ℝ := Real.log ((r : ℝ) / δs) + 2 * CM + Real.log B + |MM| + CM + 4
  have herr_tend : Tendsto (fun x : ℕ =>
      (K * (Nat.factorial r : ℝ) *
        ((2 * (2 : ℝ) ^ (r - 2) / Real.log (Real.log (Naux b x : ℝ))) +
          ((C_const + Real.log (Real.log (Real.log (Naux b x : ℝ)))) * (2 : ℝ) ^ (r - 1) /
            Real.log (Real.log (Naux b x : ℝ))))) *
      (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r)
      atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℕ => 2 * (2 : ℝ) ^ (r - 2) / Real.log (Real.log (Naux b x : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hllN
    have h2 : Tendsto (fun x : ℕ => C_const * (2 : ℝ) ^ (r - 1) / Real.log (Real.log (Naux b x : ℝ))) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop hllN
    have h3 : Tendsto (fun x : ℕ => Real.log (Real.log (Real.log (Naux b x : ℝ))) * (2 : ℝ) ^ (r - 1) /
        Real.log (Real.log (Naux b x : ℝ))) atTop (nhds 0) := by
      have hlo := (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1)).tendsto_div_nhds_zero.comp hllN
      have hmul := hlo.mul (tendsto_const_nhds (x := (2 : ℝ) ^ (r - 1)))
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hllN.eventually (eventually_gt_atTop (0 : ℝ))] with x hx
      dsimp only [Function.comp_apply]; rw [Real.rpow_one]; ring
    have h23 : Tendsto (fun x : ℕ => (C_const + Real.log (Real.log (Real.log (Naux b x : ℝ)))) * (2 : ℝ) ^ (r - 1) /
        Real.log (Real.log (Naux b x : ℝ))) atTop (nhds 0) := by
      convert (h2.add h3) using 1
      · funext x; ring
      · simp
    have hleft : Tendsto (fun x : ℕ => K * (Nat.factorial r : ℝ) *
        ((2 * (2 : ℝ) ^ (r - 2) / Real.log (Real.log (Naux b x : ℝ))) +
          ((C_const + Real.log (Real.log (Real.log (Naux b x : ℝ)))) * (2 : ℝ) ^ (r - 1) /
            Real.log (Real.log (Naux b x : ℝ))))) atTop (nhds 0) := by
      convert ((tendsto_const_nhds (x := K * (Nat.factorial r : ℝ))).mul (h1.add h23)) using 1; simp
    have hright : Tendsto (fun x : ℕ => (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r)
        atTop (nhds 1) := by
      convert (ll_Naux_ratio_tendsto b).pow r using 1; simp
    convert hleft.mul hright using 1; simp
  have hX_ev : ∀ᶠ x : ℕ in atTop, X0 ≤ (Naux b x : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * ((r : ℝ) + 1)))).comp
      (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))).eventually (eventually_ge_atTop X0)
  have hNδ_ev : ∀ᶠ x : ℕ in atTop,
      (2 : ℝ) ≤ (Naux b x : ℝ) ^ (δs / (r : ℝ)) ∧ 1 ≤ (δs / (r : ℝ)) * Real.log (Naux b x : ℝ) := by
    have h1 := ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < δs / (r : ℝ))).comp
      (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))).eventually (eventually_ge_atTop (2 : ℝ))
    have h2 := hlogN.eventually (eventually_ge_atTop ((r : ℝ) / δs))
    filter_upwards [h1, h2] with x h1x h2x
    refine ⟨h1x, ?_⟩
    have hmul := mul_le_mul_of_nonneg_left h2x (by positivity : 0 ≤ δs / (r : ℝ))
    have hcancel : (δs / (r : ℝ)) * ((r : ℝ) / δs) = 1 := by field_simp [hδs.ne', (show (r : ℝ) ≠ 0 by positivity)]
    linarith
  have hcomb : ∀ᶠ x : ℕ in atTop,
      let N := Naux b x
      let Derr := (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
        (¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ p ∈ d.primeFactors, (p : ℝ) ≤ (Real.log (N : ℝ)) ^ B))
      (∑ d ∈ Derr, (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ)) ≤
        τ * Hb b (r + 1) x := by
    filter_upwards [eventually_ge_atTop (max (b.natAbs + 10) 10),
      hlog.eventually (eventually_ge_atTop (3 : ℝ)),
      hll.eventually (eventually_ge_atTop (1 : ℝ)),
      hllN.eventually (eventually_ge_atTop (max 2 (|MM| + CM + 2))),
      hX_ev, hNδ_ev, eventually_atTop.mpr (Metric.tendsto_atTop.mp herr_tend τ hτ)] with x hx hL3 hll1 hllN_big hXN hNδ herr
    intro N Derr
    have hxb : b.natAbs + 10 ≤ x := (le_max_left _ _).trans hx
    have hx10 : 10 ≤ x := (le_max_right _ _).trans hx
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hNge : x ≤ N := le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x)
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
    have hL0 : 0 < Real.log (x : ℝ) := by linarith
    have hLN_ge : Real.log (x : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hx0 (by exact_mod_cast hNge)
    have hLN0 : 0 < Real.log (N : ℝ) := by linarith
    have hll0 : 0 < Real.log (Real.log (x : ℝ)) := by linarith
    have hllN0 : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hllN_big)
    have hllN2 : 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_left _ _).trans hllN_big
    have hxab_le : ((x + b.natAbs : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (show x + b.natAbs ≤ 2 * x by omega)
    have hper_d : ∀ d ∈ Derr,
        (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) ≤
        K * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hdI, hcf, hcop, hNd, _⟩ := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hcast_ab : ((x : ℝ) + (b.natAbs : ℝ)) = ((x + b.natAbs : ℕ) : ℝ) := by push_cast; rfl
      have hbd := hSieve (x : ℝ) d hd1 hcop (Nat.cast_nonneg x) (by rw [hcast_ab]; exact hXN.trans hNd)
      rw [Nat.floor_natCast, hcast_ab] at hbd
      have hlog_lo : (1 / (2 * ((r : ℝ) + 1))) * Real.log (x : ℝ) ≤ Real.log (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ)) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hNd
        rw [Real.log_rpow hN0] at h1
        have h2 : (1 / (2 * ((r : ℝ) + 1))) * Real.log (x : ℝ) ≤ (1 / (2 * ((r : ℝ) + 1))) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left hLN_ge (by positivity)
        linarith
      have hlog_inv : 1 / (Real.log (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) ^ 2 ≤
          (2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (x : ℝ)) ^ 2 := by
        have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((1 / (2 * ((r : ℝ) + 1))) * Real.log (x : ℝ)) ^ 2)
          (pow_le_pow_left₀ (by positivity) hlog_lo 2)
        refine h1.trans_eq ?_; field_simp [show 2 * ((r : ℝ) + 1) ≠ 0 by positivity, hL0.ne']
      have hrho : rho d ≤ (2 : ℝ) ^ r := hcf ▸ rho_le_two_pow_cardFactors d
      have hSb0 := Sb_pos b
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hfrac_le : ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ≤ (2 * (x : ℝ)) / (d : ℝ) :=
        div_le_div_of_nonneg_right hxab_le hd_pos.le
      calc _ ≤ (5 * Sb b * rho d * (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) *
              (1 / (Real.log (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) ^ 2) := by
            linarith [show (4 + 1) * Sb b * rho d * (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ)) /
              (Real.log (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) ^ 2 =
              (5 * Sb b * rho d * (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) *
              (1 / (Real.log (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) ^ 2) by ring]
        _ ≤ (5 * Sb b * (2 : ℝ) ^ r * ((2 * (x : ℝ)) / (d : ℝ))) *
              ((2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (x : ℝ)) ^ 2) := by
            have hrho_nn : 0 ≤ rho d := le_trans zero_le_one (rho_ge_one d)
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrho (by positivity)) hfrac_le (by positivity) (by positivity))
              hlog_inv (by positivity) (by positivity)
        _ = K * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by dsimp only [K]; ring
    have hMsum_N : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
      have h1 := (abs_le.mp (hMert (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
      rw [Nat.floor_natCast] at h1
      have hCM1 : CM / Real.log (N : ℝ) ≤ CM := div_le_self hCM.le (by linarith)
      have hbig : |MM| + CM + 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hllN_big
      linarith [le_abs_self MM]
    let D1 := (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = r ∧ ¬ Squarefree d)
    let P2 : Finset ℕ := (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ (δs / (r : ℝ)) < (p : ℝ))
    let D2 := (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = r ∧ ∃ p ∈ P2, p ∣ d)
    let P3 : Finset ℕ := (Finset.Icc (1 : ℕ) (Nat.floor ((Real.log (N : ℝ)) ^ B))).filter Nat.Prime
    let D3 := (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = r ∧ ∃ p ∈ P3, p ∣ d)
    have hDsub : Derr ⊆ (D1 ∪ D2) ∪ D3 := by
      intro d hd
      obtain ⟨hdI, hcf, _, _, hcond⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
      rcases hcond with hnsq | hgt | ⟨p, hp, hple⟩
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hdI, hcf, hnsq⟩))
      · refine Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdI, hcf, ?_⟩))
        have hne : d.primeFactors.Nonempty := by
          have hdne1 : d ≠ 1 := fun h => by subst h; simp at hcf; omega
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hdne1
          exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩⟩
        let q := d.primeFactors.max' hne
        have hqm := Finset.max'_mem d.primeFactors hne
        have hqp := Nat.prime_of_mem_primeFactors hqm
        have hqd := Nat.dvd_of_mem_primeFactors hqm
        have hd_le_qr : d ≤ q ^ r := by
          have hprod := Nat.prod_primeFactorsList (by omega : d ≠ 0)
          have hlen : d.primeFactorsList.length = r := by rw [← cardFactors_eq_length, hcf]
          rw [← hprod, ← hlen]
          exact list_prod_le_pow' d.primeFactorsList q fun l hl => by
            have hl' := (Nat.mem_primeFactorsList (by omega)).mp hl
            exact Finset.le_max' d.primeFactors l (Nat.mem_primeFactors.mpr ⟨hl'.1, hl'.2, by omega⟩)
        have hqgt : (N : ℝ) ^ (δs / (r : ℝ)) < (q : ℝ) := by
          by_contra hle; rw [not_lt] at hle
          have h1 : (d : ℝ) ≤ ((q : ℝ)) ^ r := by exact_mod_cast hd_le_qr
          have h2 : ((q : ℝ)) ^ r ≤ ((N : ℝ) ^ (δs / (r : ℝ))) ^ r := pow_le_pow_left₀ (Nat.cast_nonneg q) hle r
          have h3 : ((N : ℝ) ^ (δs / (r : ℝ))) ^ r = (N : ℝ) ^ δs := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le, div_mul_cancel₀ _ (by positivity : (r : ℝ) ≠ 0)]
          linarith
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hqp.one_lt.le, (Nat.le_of_dvd (by omega) hqd).trans hdN⟩, hqp, hqgt⟩, hqd⟩
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hdI, hcf, p, ?_, Nat.dvd_of_mem_primeFactors hp⟩)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).one_lt.le, Nat.le_floor hple⟩,
          Nat.prime_of_mem_primeFactors hp⟩
    have hD1_le : ∑ d ∈ D1, (1 : ℝ) / (d : ℝ) ≤ 2 * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 2) :=
      (sum_inv_cardFactors_nonsqf_le' N r).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum_N _) (by norm_num))
    have hP2_le : ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) ≤ Real.log ((r : ℝ) / δs) + 2 * CM := by
      have huv : (N : ℝ) ^ (δs / (r : ℝ)) ≤ (N : ℝ) := by
        simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast show 1 ≤ N by omega)
          (show δs / (r : ℝ) ≤ 1 by
            have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
            rw [div_le_one (by positivity)]; linarith)
      have hdiff := (abs_le.mp (sum_inv_primes_interval_diff CM MM hCM hMert hNδ.1 huv)).2
      rw [Nat.floor_natCast, Real.log_rpow hN0] at hdiff
      have hlog_sub : Real.log (Real.log (N : ℝ)) - Real.log ((δs / (r : ℝ)) * Real.log (N : ℝ)) = Real.log ((r : ℝ) / δs) := by
        rw [Real.log_mul (by positivity) hLN0.ne', Real.log_div hδs.ne' (by positivity), Real.log_div (by positivity) hδs.ne']; ring
      rw [hlog_sub] at hdiff
      have hCM1 : 2 * CM / ((δs / (r : ℝ)) * Real.log (N : ℝ)) ≤ 2 * CM := div_le_self (by linarith) hNδ.2
      change ∑ p ∈ (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ (N : ℝ) ^ (δs / (r : ℝ)) < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ _
      linarith
    have hP3_le : ∑ p ∈ P3, (1 : ℝ) / (p : ℝ) ≤ Real.log B + Real.log (Real.log (Real.log (N : ℝ))) + |MM| + CM + 4 := by
      have hLB2 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ B :=
        (show (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ) by rw [Real.rpow_one]; linarith).trans
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hB)
      have h1 := (abs_le.mp (hMert ((Real.log (N : ℝ)) ^ B) hLB2)).2
      rw [Real.log_rpow hLN0, Real.log_mul (by linarith) hllN0.ne'] at h1
      have hCM1 : CM / (B * Real.log (Real.log (N : ℝ))) ≤ CM := div_le_self hCM.le (by nlinarith)
      change ∑ p ∈ (Finset.Icc (1 : ℕ) (Nat.floor ((Real.log (N : ℝ)) ^ B))).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ _
      linarith [le_abs_self MM]
    have hD2_le : ∑ d ∈ D2, (1 : ℝ) / (d : ℝ) ≤ (Real.log ((r : ℝ) / δs) + 2 * CM) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
      have h1 := sum_inv_cardFactors_with_prime_le N (r - 1) P2 fun p hp => (Finset.mem_filter.mp hp).2.1
      rw [Nat.sub_add_cancel hr] at h1
      exact h1.trans (mul_le_mul hP2_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum_N _)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (by
          have : 0 ≤ ∑ p ∈ P2, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          linarith))
    have hD3_le : ∑ d ∈ D3, (1 : ℝ) / (d : ℝ) ≤ (Real.log B + Real.log (Real.log (Real.log (N : ℝ))) + |MM| + CM + 4) *
        (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
      have h1 := sum_inv_cardFactors_with_prime_le N (r - 1) P3 fun p hp => (Finset.mem_filter.mp hp).2
      rw [Nat.sub_add_cancel hr] at h1
      exact h1.trans (mul_le_mul hP3_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum_N _)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (by
          have : 0 ≤ ∑ p ∈ P3, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          linarith))
    have hsum_inv_Derr : ∑ d ∈ Derr, (1 : ℝ) / (d : ℝ) ≤
        2 * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 2) +
          (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
      have hU12 : ∑ d ∈ D1 ∪ D2, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ D1, (1 : ℝ) / (d : ℝ) + ∑ d ∈ D2, (1 : ℝ) / (d : ℝ) := by
        have := Finset.sum_union_inter (s₁ := D1) (s₂ := D2) (f := fun d => (1 : ℝ) / (d : ℝ))
        have hnn : 0 ≤ ∑ d ∈ D1 ∩ D2, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have hU123 : ∑ d ∈ (D1 ∪ D2) ∪ D3, (1 : ℝ) / (d : ℝ) ≤ ∑ d ∈ D1 ∪ D2, (1 : ℝ) / (d : ℝ) + ∑ d ∈ D3, (1 : ℝ) / (d : ℝ) := by
        have := Finset.sum_union_inter (s₁ := D1 ∪ D2) (s₂ := D3) (f := fun d => (1 : ℝ) / (d : ℝ))
        have hnn : 0 ≤ ∑ d ∈ (D1 ∪ D2) ∩ D3, (1 : ℝ) / (d : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        linarith
      have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) hDsub fun _ _ _ => by positivity
      have hsumC : (Real.log ((r : ℝ) / δs) + 2 * CM) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) +
          (Real.log B + Real.log (Real.log (Real.log (N : ℝ))) + |MM| + CM + 4) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) =
          (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
        dsimp only [C_const]; ring
      linarith
    have hK_le_τ : K * (∑ d ∈ Derr, (1 : ℝ) / (d : ℝ)) ≤ τ * ((Real.log (Real.log (x : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
      have hpow_le : (Real.log (Real.log (N : ℝ))) ^ (r - 2) ≤ (Real.log (Real.log (N : ℝ))) ^ (r - 1) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      have hpow_r : (Real.log (Real.log (N : ℝ))) ^ r =
          (Real.log (Real.log (N : ℝ))) ^ (r - 1) * Real.log (Real.log (N : ℝ)) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      have hbound : K * (∑ d ∈ Derr, (1 : ℝ) / (d : ℝ)) ≤
          ((K * (Nat.factorial r : ℝ) *
            ((2 * (2 : ℝ) ^ (r - 2) / Real.log (Real.log (N : ℝ))) +
              ((C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 : ℝ) ^ (r - 1) / Real.log (Real.log (N : ℝ))))) *
          (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r) *
          ((Real.log (Real.log (x : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
        have h1 : 2 * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 2) ≤
            2 * (2 : ℝ) ^ (r - 2) * (Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
          rw [mul_pow]; nlinarith [show 0 ≤ 2 * (2 : ℝ) ^ (r - 2) by positivity]
        have h2 : (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) =
            (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 : ℝ) ^ (r - 1) * (Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
          rw [mul_pow]; ring
        have h3 : ∑ d ∈ Derr, (1 : ℝ) / (d : ℝ) ≤
            (2 * (2 : ℝ) ^ (r - 2) + (C_const + Real.log (Real.log (Real.log (N : ℝ)))) * (2 : ℝ) ^ (r - 1)) *
              (Real.log (Real.log (N : ℝ))) ^ (r - 1) := by linarith
        refine (mul_le_mul_of_nonneg_left h3 hK0.le).trans_eq ?_
        rw [div_pow, hpow_r]
        have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
        have hllx_ne : (Real.log (Real.log (x : ℝ))) ^ r ≠ 0 := (pow_pos hll0 r).ne'
        field_simp [hf, hllN0.ne', hllx_ne]
      rw [Real.dist_eq, sub_zero] at herr
      exact hbound.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans herr.le) (by positivity))
    calc ∑ d ∈ Derr, _ ≤ ∑ d ∈ Derr, K * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hper_d
      _ = (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * (K * ∑ d ∈ Derr, (1 : ℝ) / (d : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * (τ * ((Real.log (Real.log (x : ℝ))) ^ r / (Nat.factorial r : ℝ))) :=
          mul_le_mul_of_nonneg_left hK_le_τ (by have := Sb_pos b; positivity)
      _ = τ * Hb b (r + 1) x := by unfold Hb; simp only [Nat.add_sub_cancel]; ring
  exact eventually_atTop.mp hcomb

theorem sieve_shift_high_prime_le {b : ℤ} (hb : b ≠ 0) (hbe : Even b)
    {r : ℕ} (hr : 1 ≤ r) {ζ τ : ℝ} (hζlo : (1 : ℝ) / 2 ≤ ζ) (hζ1 : ζ < 1) (hτ : 0 < τ)
    (hsmall : (10 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r) * (Nat.factorial r : ℝ) * (2 * (2 : ℝ) ^ (r - 1)) * (1 - ζ) ≤ τ / 2) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
      let N := Naux b x
      let Dhi := (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
        ∃ p ∈ d.primeFactors, zz ζ N < (p : ℝ))
      (∑ d ∈ Dhi, (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ)) ≤
        τ * Hb b (r + 1) x := by
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  obtain ⟨X0, _, hSieve⟩ := two_linear_sieve_shift hb hbe 1 one_pos
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlogN : Tendsto (fun x : ℕ => Real.log (Naux b x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))
  have hllN : Tendsto (fun x : ℕ => Real.log (Real.log (Naux b x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogN
  let K : ℝ := 10 * (2 * ((r : ℝ) + 1)) ^ 2 * (2 : ℝ) ^ r
  have hK0 : 0 < K := by positivity
  have hrem_tend : Tendsto (fun x : ℕ =>
      K * (Nat.factorial r : ℝ) * (2 * CM * (2 : ℝ) ^ (r - 1)) / Real.log (Real.log (Naux b x : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hllN
  have hrat_tend : Tendsto (fun x : ℕ => (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r)
      atTop (nhds 1) := by convert (ll_Naux_ratio_tendsto b).pow r using 1; simp
  have hX_ev : ∀ᶠ x : ℕ in atTop, X0 ≤ (Naux b x : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (2 * ((r : ℝ) + 1)))).comp
      (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))).eventually (eventually_ge_atTop X0)
  have hcomb : ∀ᶠ x : ℕ in atTop,
      let N := Naux b x
      let Dhi := (Finset.Icc 1 N).filter (fun d =>
        ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧
        (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
        ∃ p ∈ d.primeFactors, zz ζ N < (p : ℝ))
      (∑ d ∈ Dhi, (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ)) ≤
        τ * Hb b (r + 1) x := by
    filter_upwards [eventually_ge_atTop (max (b.natAbs + 10) 10),
      hlog.eventually (eventually_ge_atTop (4 : ℝ)),
      hll.eventually (eventually_ge_atTop (1 : ℝ)),
      hllN.eventually (eventually_ge_atTop (max 2 (|MM| + CM + 2))),
      hX_ev, eventually_atTop.mpr (Metric.tendsto_atTop.mp hrem_tend (τ / 4) (by positivity)),
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hrat_tend (1 : ℝ) one_pos)] with x hx hL4 hll1 hllN_big hXN hrem hrat
    intro N Dhi
    have hxb : b.natAbs + 10 ≤ x := (le_max_left _ _).trans hx
    have hx10 : 10 ≤ x := (le_max_right _ _).trans hx
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hNge : x ≤ N := le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x)
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
    have hL0 : 0 < Real.log (x : ℝ) := by linarith
    have hLN_ge : Real.log (x : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log hx0 (by exact_mod_cast hNge)
    have hLN0 : 0 < Real.log (N : ℝ) := by linarith
    have hll0 : 0 < Real.log (Real.log (x : ℝ)) := by linarith
    have hllN0 : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hllN_big)
    have hxab_le : ((x + b.natAbs : ℕ) : ℝ) ≤ 2 * (x : ℝ) := by exact_mod_cast (show x + b.natAbs ≤ 2 * x by omega)
    have hrat_le2 : (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r ≤ 2 := by
      rw [Real.dist_eq] at hrat; linarith [(abs_lt.mp hrat).2]
    have hper_d : ∀ d ∈ Dhi,
        (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) ≤
        K * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hdI, hcf, hcop, hNd, _⟩ := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hcast_ab : ((x : ℝ) + (b.natAbs : ℝ)) = ((x + b.natAbs : ℕ) : ℝ) := by push_cast; rfl
      have hbd := hSieve (x : ℝ) d hd1 hcop (Nat.cast_nonneg x) (by rw [hcast_ab]; exact hXN.trans hNd)
      rw [Nat.floor_natCast, hcast_ab] at hbd
      have hlog_lo : (1 / (2 * ((r : ℝ) + 1))) * Real.log (x : ℝ) ≤ Real.log (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ)) := by
        have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN0 _) hNd
        rw [Real.log_rpow hN0] at h1
        have h2 : (1 / (2 * ((r : ℝ) + 1))) * Real.log (x : ℝ) ≤ (1 / (2 * ((r : ℝ) + 1))) * Real.log (N : ℝ) :=
          mul_le_mul_of_nonneg_left hLN_ge (by positivity)
        linarith
      have hlog_inv : 1 / (Real.log (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) ^ 2 ≤
          (2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (x : ℝ)) ^ 2 := by
        have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((1 / (2 * ((r : ℝ) + 1))) * Real.log (x : ℝ)) ^ 2)
          (pow_le_pow_left₀ (by positivity) hlog_lo 2)
        refine h1.trans_eq ?_; field_simp [show 2 * ((r : ℝ) + 1) ≠ 0 by positivity, hL0.ne']
      have hrho : rho d ≤ (2 : ℝ) ^ r := hcf ▸ rho_le_two_pow_cardFactors d
      have hSb0 := Sb_pos b
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hfrac_le : ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ≤ (2 * (x : ℝ)) / (d : ℝ) :=
        div_le_div_of_nonneg_right hxab_le hd_pos.le
      calc _ ≤ (5 * Sb b * rho d * (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) *
              (1 / (Real.log (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) ^ 2) := by
            linarith [show (4 + 1) * Sb b * rho d * (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ)) /
              (Real.log (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) ^ 2 =
              (5 * Sb b * rho d * (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) *
              (1 / (Real.log (((x + b.natAbs : ℕ) : ℝ) / (d : ℝ))) ^ 2) by ring]
        _ ≤ (5 * Sb b * (2 : ℝ) ^ r * ((2 * (x : ℝ)) / (d : ℝ))) *
              ((2 * ((r : ℝ) + 1)) ^ 2 / (Real.log (x : ℝ)) ^ 2) := by
            have hrho_nn : 0 ≤ rho d := le_trans zero_le_one (rho_ge_one d)
            refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrho (by positivity)) hfrac_le (by positivity) (by positivity))
              hlog_inv (by positivity) (by positivity)
        _ = K * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by dsimp only [K]; ring
    have hMsum_N : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
      have h1 := (abs_le.mp (hMert (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
      rw [Nat.floor_natCast] at h1
      have hCM1 : CM / Real.log (N : ℝ) ≤ CM := div_le_self hCM.le (by linarith)
      have hbig : |MM| + CM + 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hllN_big
      linarith [le_abs_self MM]
    let Phi : Finset ℕ := (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ zz ζ N < (p : ℝ))
    have hPhi_le : ∑ p ∈ Phi, (1 : ℝ) / (p : ℝ) ≤ (1 - ζ) * Real.log (Real.log (N : ℝ)) + 2 * CM := by
      have hzz2 : (2 : ℝ) ≤ zz ζ N := by
        unfold zz
        have h1 : (2 : ℝ) ≤ (Real.log (N : ℝ)) ^ ζ := by
          have : (4 : ℝ) ^ ((1 : ℝ) / 2) ≤ (Real.log (N : ℝ)) ^ ζ :=
            (Real.rpow_le_rpow (by norm_num) (by linarith) (by norm_num)).trans
              (Real.rpow_le_rpow_of_exponent_le (by linarith) hζlo)
          have h4 : (4 : ℝ) ^ ((1 : ℝ) / 2) = 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          linarith
        exact le_trans (by linarith [h1]) (Real.add_one_le_exp ((Real.log (N : ℝ)) ^ ζ))
      have hzzN : zz ζ N ≤ (N : ℝ) := by
        unfold zz
        calc Real.exp ((Real.log (N : ℝ)) ^ ζ) ≤ Real.exp (Real.log (N : ℝ)) :=
              Real.exp_le_exp.mpr (by simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith) hζ1.le)
          _ = (N : ℝ) := Real.exp_log hN0
      have hdiff := (abs_le.mp (sum_inv_primes_interval_diff CM MM hCM hMert hzz2 hzzN)).2
      rw [Nat.floor_natCast] at hdiff
      have hlogzz : Real.log (zz ζ N) = (Real.log (N : ℝ)) ^ ζ := by unfold zz; exact Real.log_exp _
      rw [hlogzz, Real.log_rpow hLN0] at hdiff
      have hCM1 : 2 * CM / (Real.log (N : ℝ)) ^ ζ ≤ 2 * CM :=
        div_le_self (by linarith) (Real.one_le_rpow (by linarith) (by linarith))
      change ∑ p ∈ (Finset.Icc (1 : ℕ) N).filter (fun p : ℕ => p.Prime ∧ zz ζ N < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ _
      linarith
    have hDhi_sub : Dhi ⊆ (Finset.Icc 1 N).filter (fun d => ArithmeticFunction.cardFactors d = r ∧ ∃ p ∈ Phi, p ∣ d) := by
      intro d hd
      obtain ⟨hdI, hcf, _, _, p, hp, hpgt⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      exact Finset.mem_filter.mpr ⟨hdI, hcf, p,
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, (Nat.le_of_dvd (by omega) hpd).trans hdN⟩, hpr, hpgt⟩, hpd⟩
    have hsum_inv : ∑ d ∈ Dhi, (1 : ℝ) / (d : ℝ) ≤
        ((1 - ζ) * Real.log (Real.log (N : ℝ)) + 2 * CM) * (2 * Real.log (Real.log (N : ℝ))) ^ (r - 1) := by
      have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (1 : ℝ) / (d : ℝ)) hDhi_sub fun _ _ _ => by positivity
      have h2 := sum_inv_cardFactors_with_prime_le N (r - 1) Phi fun p hp => (Finset.mem_filter.mp hp).2.1
      rw [Nat.sub_add_cancel hr] at h2
      exact h1.trans (h2.trans (mul_le_mul hPhi_le (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMsum_N _)
        (pow_nonneg (Finset.sum_nonneg fun _ _ => by positivity) _) (by
          have : 0 ≤ ∑ p ∈ Phi, (1 : ℝ) / (p : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
          linarith)))
    have hK_le : K * (∑ d ∈ Dhi, (1 : ℝ) / (d : ℝ)) ≤ τ * ((Real.log (Real.log (x : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
      have hpow_r : (Real.log (Real.log (N : ℝ))) ^ r =
          (Real.log (Real.log (N : ℝ))) ^ (r - 1) * Real.log (Real.log (N : ℝ)) := by
        conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ]
      have h1 : K * (∑ d ∈ Dhi, (1 : ℝ) / (d : ℝ)) ≤
          (K * (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (r - 1) * (1 - ζ)) +
            K * (Nat.factorial r : ℝ) * (2 * CM * (2 : ℝ) ^ (r - 1)) / Real.log (Real.log (N : ℝ))) *
          (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
          ((Real.log (Real.log (x : ℝ))) ^ r / (Nat.factorial r : ℝ)) := by
        refine (mul_le_mul_of_nonneg_left hsum_inv hK0.le).trans_eq ?_
        rw [mul_pow, div_pow, hpow_r]
        have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
        have hllx_ne : (Real.log (Real.log (x : ℝ))) ^ r ≠ 0 := (pow_pos hll0 r).ne'
        field_simp [hf, hllN0.ne', hllx_ne]
      have h2 : K * (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (r - 1) * (1 - ζ)) ≤ τ / 4 := by
        have hsmall' : 2 * (K * (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (r - 1) * (1 - ζ))) ≤ τ / 2 := by
          dsimp only [K]; linarith [hsmall]
        linarith
      rw [Real.dist_eq, sub_zero] at hrem
      have h3 : K * (Nat.factorial r : ℝ) * (2 * CM * (2 : ℝ) ^ (r - 1)) / Real.log (Real.log (N : ℝ)) ≤ τ / 4 :=
        (le_abs_self _).trans hrem.le
      have hsum_le : (K * (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (r - 1) * (1 - ζ)) +
          K * (Nat.factorial r : ℝ) * (2 * CM * (2 : ℝ) ^ (r - 1)) / Real.log (Real.log (N : ℝ))) *
          (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r ≤ τ := by
        have hnn_sum : 0 ≤ K * (Nat.factorial r : ℝ) * ((2 : ℝ) ^ (r - 1) * (1 - ζ)) +
            K * (Nat.factorial r : ℝ) * (2 * CM * (2 : ℝ) ^ (r - 1)) / Real.log (Real.log (N : ℝ)) := by
          have : 0 ≤ 1 - ζ := by linarith
          positivity
        calc _ ≤ (τ / 2) * 2 := mul_le_mul (by linarith) hrat_le2 (by positivity) (by positivity)
          _ = τ := by ring
      exact h1.trans (mul_le_mul_of_nonneg_right hsum_le (by positivity))
    calc ∑ d ∈ Dhi, _ ≤ ∑ d ∈ Dhi, K * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := Finset.sum_le_sum hper_d
      _ = (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * (K * ∑ d ∈ Dhi, (1 : ℝ) / (d : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * (τ * ((Real.log (Real.log (x : ℝ))) ^ r / (Nat.factorial r : ℝ))) :=
          mul_le_mul_of_nonneg_left hK_le (by have := Sb_pos b; positivity)
      _ = τ * Hb b (r + 1) x := by unfold Hb; simp only [Nat.add_sub_cancel]; ring
  exact eventually_atTop.mp hcomb

/-! ### 6. Upper bound for `1 <= j <= 7` -/

private theorem pib_upper_one {b : ℤ} (hb : b ≠ 0) (hbe : Even b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → (pib b 1 x : ℝ) ≤ (4 + ε) * Hb b 1 x := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨X0, _, hSieve⟩ := two_linear_sieve_shift hb hbe (ε / 4) (by positivity)
  have hlo_b : ∀ᶠ x : ℕ in atTop,
      ((b.natAbs : ℝ) + 2) ≤ (ε / 4) * (2 * C2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
    have hL2 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos
    have hx12 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (((b.natAbs : ℝ) + 2) / ((ε / 4) * (2 * C2))))
    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop).eventually hL2,
      hx12, hlog.eventually (eventually_ge_atTop (2 : ℝ)), eventually_ge_atTop (2 : ℕ)] with x hbx h12 hL2g hx2
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hL0 : 0 < Real.log (x : ℝ) := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      show Real.log (x : ℝ) ^ (2 : ℝ) = Real.log (x : ℝ) ^ (2 : ℕ) from Real.rpow_natCast _ 2, one_mul] at hbx
    rw [le_div_iff₀ (pow_pos hL0 2)]
    have hC2 := C2_pos
    have hmul := mul_le_mul_of_nonneg_left h12 (show 0 ≤ (ε / 4) * (2 * C2) by positivity)
    rw [mul_div_cancel₀ _ (by positivity)] at hmul
    calc ((b.natAbs : ℝ) + 2) * (Real.log (x : ℝ)) ^ 2
        ≤ ((ε / 4) * (2 * C2) * (x : ℝ) ^ ((1 : ℝ) / 2)) * (x : ℝ) ^ ((1 : ℝ) / 2) :=
          mul_le_mul hmul hbx (pow_nonneg hL0.le 2) (by positivity)
      _ = (ε / 4) * (2 * C2) * ((x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 2)) := by ring
      _ = (ε / 4) * (2 * C2) * (x : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
  have hrat_x : ∀ᶠ x : ℕ in atTop,
      (4 + ε / 4) * (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ)) ≤ 4 + ε / 2 := by
    have h1 : Tendsto (fun x : ℕ => (4 + ε / 4) * (1 + (b.natAbs : ℝ) / (x : ℝ))) atTop (nhds (4 + ε / 4)) := by
      have hdiv : Tendsto (fun x : ℕ => (b.natAbs : ℝ) / (x : ℝ)) atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      convert (tendsto_const_nhds (x := 4 + ε / 4)).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hdiv) using 1
      simp
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp h1 (ε / 4) (by positivity)),
      eventually_ge_atTop (1 : ℕ)] with x hx hx1
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
    rw [Real.dist_eq] at hx
    have heq : ((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ) = 1 + (b.natAbs : ℝ) / (x : ℝ) := by field_simp [hx0.ne']
    rw [heq]; linarith [(abs_lt.mp hx).2]
  have hcomb : ∀ᶠ x : ℕ in atTop, (pib b 1 x : ℝ) ≤ (4 + ε) * Hb b 1 x := by
    filter_upwards [eventually_ge_atTop (max (Nat.ceil X0 + b.natAbs + 10) 10),
      hlog.eventually (eventually_ge_atTop (2 : ℝ)), hlo_b, hrat_x] with x hx hL2 hlob hrat
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by have := (le_max_right _ _).trans hx; omega)
    have hL0 : 0 < Real.log (x : ℝ) := by linarith
    have hX0le : X0 ≤ ((x : ℝ) + (b.natAbs : ℝ)) / (1 : ℕ) := by
      rw [Nat.cast_one, div_one]
      have h1 : (Nat.ceil X0 : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast (show Nat.ceil X0 ≤ x by have := (le_max_left _ _).trans hx; omega)
      linarith [Nat.le_ceil X0, Nat.cast_nonneg (α := ℝ) b.natAbs]
    have hbd := hSieve (x : ℝ) 1 le_rfl (Nat.coprime_one_left _) (Nat.cast_nonneg x) hX0le
    rw [Nat.floor_natCast, Nat.cast_one, div_one] at hbd
    have hrho1 : rho 1 = 1 := by unfold rho; simp
    rw [hrho1, mul_one] at hbd
    -- Split `pib b 1 x` into `p ≤ b.natAbs` and `b.natAbs < p`
    have hsub : (Finset.range (x + 1)).filter (fun p =>
          Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = 1) ⊆
        (Finset.range (b.natAbs + 1)) ∪
        (Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ 1 ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / 1).Prime) := by
      intro p hp
      obtain ⟨hpR, hpr, hcf⟩ := Finset.mem_filter.mp hp
      by_cases hpb : p ≤ b.natAbs
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      · push Not at hpb
        refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hpR, hpr, hpb, one_dvd _, ?_⟩)
        rw [Nat.div_one]
        have hm0 : Int.natAbs ((p : ℤ) - b) ≠ 0 := by
          have h1 : (b.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hpb
          have h2 : (0 : ℤ) < (p : ℤ) - b := by linarith [Int.le_natAbs (a := b)]
          exact Int.natAbs_ne_zero.mpr h2.ne'
        rw [cardFactors_eq_length] at hcf
        obtain ⟨q, hql⟩ := List.length_eq_one_iff.mp hcf
        have hqpr : q.Prime := ((Nat.mem_primeFactorsList hm0).mp (by rw [hql]; simp)).1
        have hprod := Nat.prod_primeFactorsList hm0
        rw [hql, List.prod_singleton] at hprod; exact hprod ▸ hqpr
    have hcard : (pib b 1 x : ℝ) ≤ ((b.natAbs : ℝ) + 1) +
        (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ 1 ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / 1).Prime)).card : ℝ) := by
      have h1 : pib b 1 x ≤ (Finset.range (b.natAbs + 1)).card +
          ((Finset.range (x + 1)).filter (fun p =>
            p.Prime ∧ b.natAbs < p ∧ 1 ∣ Int.natAbs ((p : ℤ) - b) ∧
              (Int.natAbs ((p : ℤ) - b) / 1).Prime)).card := by
        unfold pib; exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      rw [Finset.card_range] at h1
      exact_mod_cast h1
    have hlog_ge : Real.log (x : ℝ) ≤ Real.log ((x : ℝ) + (b.natAbs : ℝ)) :=
      Real.log_le_log hx0 (by linarith [Nat.cast_nonneg (α := ℝ) b.natAbs])
    have hbd2 : (4 + ε / 4) * Sb b * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log ((x : ℝ) + (b.natAbs : ℝ))) ^ 2 ≤
        (4 + ε / 2) * Hb b 1 x := by
      have h1 : 1 / (Real.log ((x : ℝ) + (b.natAbs : ℝ))) ^ 2 ≤ 1 / (Real.log (x : ℝ)) ^ 2 :=
        one_div_le_one_div_of_le (pow_pos hL0 2) (pow_le_pow_left₀ hL0.le hlog_ge 2)
      have hSb0 := Sb_pos b
      have h2 : (4 + ε / 4) * Sb b * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log ((x : ℝ) + (b.natAbs : ℝ))) ^ 2 ≤
          (4 + ε / 4) * Sb b * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2 := by
        gcongr
      have h3 : (4 + ε / 4) * Sb b * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2 =
          ((4 + ε / 4) * (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ))) * Hb b 1 x := by
        unfold Hb; simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, one_mul, mul_one]
        field_simp [hx0.ne', hL0.ne']
      have hHb0 : 0 ≤ Hb b 1 x := by unfold Hb; simp; positivity
      rw [h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_right hrat hHb0)
    have hlob2 : ((b.natAbs : ℝ) + 1) ≤ (ε / 4) * Hb b 1 x := by
      have hSge := Sb_ge_two_C2 b
      have hHb1 : Hb b 1 x = Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
        unfold Hb; simp
      rw [hHb1]
      have hstep : (ε / 4) * (2 * C2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤
          (ε / 4) * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) := by
        have hrew : (ε / 4) * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) =
            (ε / 4) * Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by ring
        rw [hrew]; gcongr
      linarith
    have hHb0 : 0 ≤ Hb b 1 x := by unfold Hb; have := Sb_pos b; simp; positivity
    linarith
  exact eventually_atTop.mp hcomb

private theorem pib_upper_ge_two {b : ℤ} (hb : b ≠ 0) (hbe : Even b)
    {r : ℕ} (hr1 : 1 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → (pib b (r + 1) x : ℝ) ≤ (4 + ε) * Hb b (r + 1) x := by
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  let δs : ℝ := min (1 / 200) (ε / 640)
  have hδs0 : 0 < δs := lt_min (by norm_num) (by positivity)
  have hδs_le : δs ≤ 1 / 200 := min_le_left _ _
  have hδs_eps : (4 + ε / 16) / (1 - 2 * δs) ^ 2 ≤ 4 + ε / 8 := by
    have h1 : δs ≤ ε / 640 := min_le_right _ _
    have h2 : 1 - 4 * δs ≤ (1 - 2 * δs) ^ 2 := by nlinarith [sq_nonneg δs]
    rw [div_le_iff₀ (pow_pos (by linarith) 2)]
    have h3 : (4 + ε / 8) * (1 - 4 * δs) ≤ (4 + ε / 8) * (1 - 2 * δs) ^ 2 := mul_le_mul_of_nonneg_left h2 (by positivity)
    nlinarith
  obtain ⟨X0_m, _, hSieve_m⟩ := two_linear_sieve_shift hb hbe (ε / 16) (by positivity)
  obtain ⟨x_err, hErr⟩ := sieve_shift_universal_err_o hb hbe hr1 (B := 1) le_rfl hδs0 (by linarith) (τ := ε / 4) (by positivity)
  have hlogN : Tendsto (fun x : ℕ => Real.log (Naux b x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))
  have hllN : Tendsto (fun x : ℕ => Real.log (Real.log (Naux b x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogN
  have hfac_tend : Tendsto (fun x : ℕ =>
      (1 + 2 / (Real.log (Naux b x : ℝ) - 2)) ^ r *
      (1 + (|MM| + CM + 2) / Real.log (Real.log (Naux b x : ℝ))) ^ r *
      (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
      (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ))) atTop (nhds 1) := by
    have ha : Tendsto (fun x : ℕ => 1 + 2 / (Real.log (Naux b x : ℝ) - 2)) atTop (nhds 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop (hlogN.atTop_add (tendsto_const_nhds (x := (-2 : ℝ))))) using 1
      norm_num
    have hb' : Tendsto (fun x : ℕ => 1 + (|MM| + CM + 2) / Real.log (Real.log (Naux b x : ℝ))) atTop (nhds 1) := by
      convert (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop hllN) using 1
      norm_num
    have hc : Tendsto (fun x : ℕ => (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ))) atTop (nhds 1) := by
      have h1 : Tendsto (fun x : ℕ => 1 + (b.natAbs : ℝ) / (x : ℝ)) atTop (nhds 1) := by
        convert (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop) using 1
        norm_num
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with x hx
      have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx
      field_simp [hx0.ne']
    convert (((ha.pow r).mul (hb'.pow r)).mul ((ll_Naux_ratio_tendsto b).pow r)).mul hc using 1
    simp
  have hlow_ev : ∀ᶠ x : ℕ in atTop,
      (Naux b x : ℝ) ^ ((1 : ℝ) / 2) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 3 ∧
      (b.natAbs : ℝ) + 4 + ((x : ℝ) / (Real.log (x : ℝ)) ^ 3 + 1) ≤
        (ε / 4) * (2 * C2) * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (3 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound (by norm_num : (0 : ℝ) < 1 / 4)
    have hL_big : ∀ᶠ x : ℕ in atTop, 16 * (Nat.factorial r : ℝ) / (ε * C2) + 2 ≤ Real.log (x : ℝ) :=
      hlog.eventually (eventually_ge_atTop _)
    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop).eventually hlo,
      hlog.eventually (eventually_ge_atTop (4 : ℝ)), hll.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (max (b.natAbs + 10) 10), hL_big,
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop ((b.natAbs : ℝ) + 5))] with x hbx hL4 hll1 hx hLb hx12
    have hxb : b.natAbs + 10 ≤ x := (le_max_left _ _).trans hx
    have hx10 : 10 ≤ x := (le_max_right _ _).trans hx
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hL0 : 0 < Real.log (x : ℝ) := by linarith
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      show Real.log (x : ℝ) ^ (3 : ℝ) = Real.log (x : ℝ) ^ (3 : ℕ) from Real.rpow_natCast _ 3] at hbx
    have hNle4x : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by
      have := Naux_le b x; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
    have hN12 : (Naux b x : ℝ) ^ ((1 : ℝ) / 2) ≤ 2 * (x : ℝ) ^ ((1 : ℝ) / 2) := by
      calc (Naux b x : ℝ) ^ ((1 : ℝ) / 2) ≤ (4 * (x : ℝ)) ^ ((1 : ℝ) / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hNle4x (by norm_num)
        _ = (4 : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 2) := Real.mul_rpow (by norm_num) hx0.le
        _ = 2 * (x : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    have hhalf : (Naux b x : ℝ) ^ ((1 : ℝ) / 2) ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hL0 3)]
      calc (Naux b x : ℝ) ^ ((1 : ℝ) / 2) * Real.log (x : ℝ) ^ 3
          ≤ (2 * (x : ℝ) ^ ((1 : ℝ) / 2)) * ((1 / 4 : ℝ) * (x : ℝ) ^ ((1 : ℝ) / 2)) :=
            mul_le_mul hN12 hbx (pow_nonneg hL0.le 3) (by positivity)
        _ = (1 / 2 : ℝ) * ((x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = (1 / 2 : ℝ) * (x : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
        _ ≤ (x : ℝ) := by linarith
    refine ⟨hhalf, ?_⟩
    have hC2 := C2_pos
    have hll_r : (1 : ℝ) ≤ (Real.log (Real.log (x : ℝ))) ^ r := one_le_pow₀ hll1
    have hba_le : (b.natAbs : ℝ) + 5 ≤ (x : ℝ) / (Real.log (x : ℝ)) ^ 3 := by
      have h1 : (x : ℝ) ^ ((1 : ℝ) / 2) ≤ (Naux b x : ℝ) ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow hx0.le (by exact_mod_cast le_trans (by omega : x ≤ x + b.natAbs + 1) (Naux_ge b x)) (by norm_num)
      change (b.natAbs : ℝ) + 5 ≤ (x : ℝ) ^ ((1 : ℝ) / 2) at hx12
      linarith only [hx12, h1, hhalf]
    have h2div : 2 * ((x : ℝ) / (Real.log (x : ℝ)) ^ 3) ≤
        (ε / 4) * (2 * C2) * (x : ℝ) * 1 / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) := by
      rw [le_div_iff₀ (by positivity : 0 < (Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2)]
      have h16 : 16 * (Nat.factorial r : ℝ) ≤ ε * C2 * Real.log (x : ℝ) := by
        have := mul_le_mul_of_nonneg_left hLb (show 0 ≤ ε * C2 by positivity)
        have hrew : ε * C2 * (16 * (Nat.factorial r : ℝ) / (ε * C2) + 2) = 16 * (Nat.factorial r : ℝ) + 2 * ε * C2 := by
          field_simp [hε.ne', hC2.ne']
        linarith [show 0 ≤ 2 * ε * C2 by positivity]
      have hrew : 2 * ((x : ℝ) / Real.log (x : ℝ) ^ 3) * ((Nat.factorial r : ℝ) * Real.log (x : ℝ) ^ 2) =
          (2 * (Nat.factorial r : ℝ)) * (x : ℝ) / Real.log (x : ℝ) := by field_simp [hL0.ne']
      rw [hrew, div_le_iff₀ hL0]; nlinarith [hx0]
    have hmono : (ε / 4) * (2 * C2) * (x : ℝ) * 1 / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) ≤
        (ε / 4) * (2 * C2) * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) := by
      gcongr
    linarith
  have hlog_δs : ∀ᶠ x : ℕ in atTop,
      X0_m ≤ (x : ℝ) / (Naux b x : ℝ) ^ δs ∧ (1 - 2 * δs) * Real.log (x : ℝ) ≤ Real.log ((x : ℝ) / (Naux b x : ℝ) ^ δs) := by
    have h1 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 - δs by linarith)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 * X0_m))
    have h2 := hlog.eventually (eventually_ge_atTop (Real.log 4 / δs + 1))
    filter_upwards [h1, h2, eventually_ge_atTop (max (b.natAbs + 10) 10)] with x h1x h2x hx
    have hxb : b.natAbs + 10 ≤ x := (le_max_left _ _).trans hx
    have hx10 : 10 ≤ x := (le_max_right _ _).trans hx
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hNle4x : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by
      have := Naux_le b x; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
    have hNδ : (Naux b x : ℝ) ^ δs ≤ 4 * (x : ℝ) ^ δs := by
      have h4δ : (4 : ℝ) ^ δs ≤ 4 := by
        conv_rhs => rw [← Real.rpow_one (4 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc (Naux b x : ℝ) ^ δs ≤ (4 * (x : ℝ)) ^ δs := Real.rpow_le_rpow (Nat.cast_nonneg _) hNle4x hδs0.le
        _ = (4 : ℝ) ^ δs * (x : ℝ) ^ δs := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 4 * (x : ℝ) ^ δs := mul_le_mul_of_nonneg_right h4δ (Real.rpow_nonneg hx0.le _)
    have hfrac : (x : ℝ) ^ (1 - δs) / 4 ≤ (x : ℝ) / (Naux b x : ℝ) ^ δs := by
      rw [div_le_div_iff₀ (by norm_num) (Real.rpow_pos_of_pos (by exact_mod_cast show 0 < Naux b x by have := Naux_ge b x; omega) _)]
      calc (x : ℝ) ^ (1 - δs) * (Naux b x : ℝ) ^ δs ≤ (x : ℝ) ^ (1 - δs) * (4 * (x : ℝ) ^ δs) :=
            mul_le_mul_of_nonneg_left hNδ (Real.rpow_nonneg hx0.le _)
        _ = 4 * ((x : ℝ) ^ (1 - δs) * (x : ℝ) ^ δs) := by ring
        _ = (x : ℝ) * 4 := by rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]; ring
    refine ⟨by change 4 * X0_m ≤ (x : ℝ) ^ (1 - δs) at h1x; linarith only [h1x, hfrac], ?_⟩
    have hlg : Real.log ((x : ℝ) ^ (1 - δs) / 4) ≤ Real.log ((x : ℝ) / (Naux b x : ℝ) ^ δs) :=
      Real.log_le_log (by positivity) hfrac
    rw [Real.log_div (Real.rpow_pos_of_pos hx0 _).ne' (by norm_num), Real.log_rpow hx0] at hlg
    have hmul := mul_le_mul_of_nonneg_left h2x hδs0.le
    have hrew : δs * (Real.log 4 / δs + 1) = Real.log 4 + δs := by field_simp [hδs0.ne']
    linarith
  have hcomb : ∀ᶠ x : ℕ in atTop, (pib b (r + 1) x : ℝ) ≤ (4 + ε) * Hb b (r + 1) x := by
    filter_upwards [eventually_ge_atTop (max x_err (max (b.natAbs + 10) 10)),
      hlog.eventually (eventually_ge_atTop (4 : ℝ)), hll.eventually (eventually_ge_atTop (1 : ℝ)),
      hlogN.eventually (eventually_ge_atTop (4 : ℝ)), hllN.eventually (eventually_ge_atTop (1 : ℝ)),
      hlow_ev, hlog_δs,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hfac_tend (ε / (4 * (4 + ε / 8))) (by positivity))]
      with x hx hL4 hll1 hLN4 hllN1 hlow hlogδ hfac
    set N := Naux b x
    have hxerr : x_err ≤ x := (le_max_left _ _).trans hx
    have hxb : b.natAbs + 10 ≤ x := (le_max_left _ _).trans ((le_max_right _ _).trans hx)
    have hx10 : 10 ≤ x := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hNge : x + b.natAbs + 1 ≤ N := Naux_ge b x
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by omega
    have hL0 : 0 < Real.log (x : ℝ) := by linarith
    have hLN0 : 0 < Real.log (N : ℝ) := by linarith
    have hll0 : 0 < Real.log (Real.log (x : ℝ)) := by linarith
    have hllN0 : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    let Dmain := (Finset.Icc 1 N).filter (fun d =>
      ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧ Squarefree d ∧
      (d : ℝ) ≤ (N : ℝ) ^ δs ∧ ∀ p ∈ d.primeFactors, Real.log (N : ℝ) < (p : ℝ))
    let Derr := (Finset.Icc 1 N).filter (fun d =>
      ArithmeticFunction.cardFactors d = r ∧ Nat.Coprime d b.natAbs ∧
      (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) ∧
      (¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ p ∈ d.primeFactors, (p : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ)))
    have hsplit := split_shift_maxPrime (b := b) hx10 hr1 (fun _ => True) (Dmain ∪ Derr)
      fun p hpx hpr hpb hp2 hgt hcf _ => by
        have hm2 : 2 ≤ Int.natAbs ((p : ℤ) - b) := by
          have h1 : (2 : ℝ) < (N : ℝ) ^ ((1 : ℝ) / 2) := by
            have h9 : (9 : ℝ) ≤ (N : ℝ) := by exact_mod_cast show 9 ≤ N by omega
            calc (2 : ℝ) < (9 : ℝ) ^ ((1 : ℝ) / 2) := by
                  rw [show (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
              _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) h9 (by norm_num)
          exact_mod_cast (by linarith [hlow.1] : (2 : ℝ) ≤ (Int.natAbs ((p : ℤ) - b) : ℝ))
        obtain ⟨q, hqp, hqdvd, hle_pow, hd1, hdcf⟩ := exists_maxPrime_factor hm2 hcf
        set m := Int.natAbs ((p : ℤ) - b)
        set d := m / q
        have hm_posZ : (0 : ℤ) < (p : ℤ) - b := by
          have : (b.natAbs : ℤ) < (p : ℤ) := by exact_mod_cast hpb
          linarith [Int.le_natAbs (a := b)]
        have hm_le_xab : m ≤ x + b.natAbs := by
          have hZ : (m : ℤ) = (p : ℤ) - b := Int.natAbs_of_nonneg hm_posZ.le
          have h1 : (m : ℤ) ≤ (x : ℤ) + (b.natAbs : ℤ) := by
            have : -b ≤ (b.natAbs : ℤ) := by omega
            have : (p : ℤ) ≤ (x : ℤ) := by exact_mod_cast hpx
            linarith
          exact_mod_cast h1
        have hd_leN : d ≤ N := (Nat.div_le_self _ _).trans (hm_le_xab.trans (by omega))
        have hd_cop : Nat.Coprime d b.natAbs := by
          refine Nat.coprime_iff_gcd_eq_one.mpr ?_
          by_contra hne
          obtain ⟨l, hl, hlg⟩ := Nat.exists_prime_and_dvd hne
          have hlb : l ∣ b.natAbs := hlg.trans (Nat.gcd_dvd_right d b.natAbs)
          have hlbZ : (l : ℤ) ∣ b := Int.natCast_dvd.mpr hlb
          have hlm : l ∣ m := (hlg.trans (Nat.gcd_dvd_left d b.natAbs)).trans (Nat.div_dvd_of_dvd hqdvd)
          have hlmZ : (l : ℤ) ∣ (p : ℤ) - b := by rw [← Int.natAbs_of_nonneg hm_posZ.le]; exact Int.natCast_dvd_natCast.mpr hlm
          have hlpZ : (l : ℤ) ∣ (p : ℤ) := by have := dvd_add hlmZ hlbZ; simpa using this
          have hlp : l ∣ p := Int.natCast_dvd_natCast.mp hlpZ
          have hpeq : l = p := (Nat.prime_dvd_prime_iff_eq hl hpr).mp hlp
          have hple : p ≤ b.natAbs := hpeq ▸ Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hlb
          omega
        have hNd_ge : (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) := by
          have hq_ge : (N : ℝ) ^ ((1 : ℝ) / (2 * ((r : ℝ) + 1))) ≤ (q : ℝ) := by
            have h1 : (N : ℝ) ^ ((1 : ℝ) / 2) ≤ ((q : ℝ)) ^ (r + 1) := by
              have hm_le : (m : ℝ) ≤ ((q : ℝ)) ^ (r + 1) := by exact_mod_cast hle_pow
              linarith [hlow.1]
            have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hN0.le _) h1 (by positivity : (0 : ℝ) ≤ 1 / ((r : ℝ) + 1))
            rw [← Real.rpow_mul hN0.le, ← Real.rpow_natCast (q : ℝ) (r + 1), ← Real.rpow_mul (Nat.cast_nonneg q)] at h2
            have hrew1 : ((1 : ℝ) / 2) * (1 / ((r : ℝ) + 1)) = 1 / (2 * ((r : ℝ) + 1)) := by rw [one_div_mul_one_div]
            have hrew2 : ((r + 1 : ℕ) : ℝ) * (1 / ((r : ℝ) + 1)) = 1 := by push_cast; field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]
            rwa [hrew1, hrew2, Real.rpow_one] at h2
          have hq_le : (q : ℝ) ≤ ((x + b.natAbs : ℕ) : ℝ) / (d : ℝ) := by
            rw [le_div_iff₀ (by exact_mod_cast hd1 : (0 : ℝ) < (d : ℝ))]
            have hmul : q * d ≤ x + b.natAbs := by dsimp only [d]; rw [Nat.mul_div_cancel' hqdvd]; exact hm_le_xab
            exact_mod_cast hmul
          exact hq_ge.trans hq_le
        refine ⟨q, hqp, hqdvd, ?_, hle_pow⟩
        by_cases hcond : ¬ Squarefree d ∨ (N : ℝ) ^ δs < (d : ℝ) ∨ ∃ l ∈ d.primeFactors, (l : ℝ) ≤ (Real.log (N : ℝ)) ^ (1 : ℝ)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hNd_ge, hcond⟩)
        · push Not at hcond
          exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hd_leN⟩, hdcf, hd_cop, hcond.1, hcond.2.1,
            fun l hl => by simpa [Real.rpow_one] using hcond.2.2 l hl⟩)
    have hDmain_per : ∀ d ∈ Dmain,
        (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) ≤
        (4 + ε / 8) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
          (Sb b * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by
      intro d hd
      obtain ⟨hdI, hcf, hcop, hsq, hdδs, hlo⟩ := Finset.mem_filter.mp hd
      have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hdI).1
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd1
      have hXd_ge : (x : ℝ) / (N : ℝ) ^ δs ≤ ((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ) := by
        calc (x : ℝ) / (N : ℝ) ^ δs ≤ (x : ℝ) / (d : ℝ) :=
              div_le_div_of_nonneg_left hx0.le hd_pos hdδs
          _ ≤ ((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ) :=
              div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) b.natAbs]) hd_pos.le
      have hbd := hSieve_m (x : ℝ) d hd1 hcop (Nat.cast_nonneg x) (hlogδ.1.trans hXd_ge)
      rw [Nat.floor_natCast] at hbd
      have hlog_lo : (1 - 2 * δs) * Real.log (x : ℝ) ≤ Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ)) :=
        hlogδ.2.trans (Real.log_le_log (by positivity) hXd_ge)
      have h1m2 : 0 < 1 - 2 * δs := by linarith
      have hLNsub : 0 < Real.log (N : ℝ) - 2 := by linarith
      have hlog_inv : 1 / (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2 ≤
          (1 / (1 - 2 * δs) ^ 2) / (Real.log (x : ℝ)) ^ 2 := by
        have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((1 - 2 * δs) * Real.log (x : ℝ)) ^ 2)
          (pow_le_pow_left₀ (by positivity) hlog_lo 2)
        refine h1.trans_eq ?_; field_simp [h1m2.ne', hL0.ne']
      have hrho_le : rho d ≤ (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r := by
        unfold rho
        calc ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)
            ≤ ∏ _p ∈ d.primeFactors.filter (fun p => 2 < p), (1 + 2 / (Real.log (N : ℝ) - 2)) := by
              refine Finset.prod_le_prod₀ (fun p hp => by
                have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := (Finset.mem_filter.mp hp).2; omega)
                exact div_nonneg (by linarith) (by linarith)) fun p hp => ?_
              have hp_lo := hlo p (Finset.mem_filter.mp hp).1
              have h1 : ((p : ℝ) - 1) / ((p : ℝ) - 2) = 1 + 1 / ((p : ℝ) - 2) := by
                have : (p : ℝ) - 2 ≠ 0 := by linarith
                field_simp; ring
              rw [h1]
              have h2 : 1 / ((p : ℝ) - 2) ≤ 2 / (Real.log (N : ℝ) - 2) := by
                rw [div_le_div_iff₀ (by linarith) hLNsub]; linarith
              linarith
          _ = (1 + 2 / (Real.log (N : ℝ) - 2)) ^ (d.primeFactors.filter (fun p => 2 < p)).card := by rw [Finset.prod_const]
          _ ≤ (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r := by
              have hge1 : 1 ≤ 1 + 2 / (Real.log (N : ℝ) - 2) := by
                have : 0 ≤ 2 / (Real.log (N : ℝ) - 2) := by positivity
                linarith
              have hcard_le : (d.primeFactors.filter (fun p => 2 < p)).card ≤ r := by
                calc (d.primeFactors.filter (fun p => 2 < p)).card
                    ≤ d.primeFactors.card := Finset.card_le_card (Finset.filter_subset _ _)
                  _ ≤ d.primeFactorsList.length := List.toFinset_card_le _
                  _ = r := by rw [← cardFactors_eq_length, hcf]
              exact pow_le_pow_right₀ hge1 hcard_le
      have hSb0 := Sb_pos b
      have hrho_nn : 0 ≤ rho d := le_trans zero_le_one (rho_ge_one d)
      calc _ ≤ ((4 + ε / 16) * Sb b * rho d * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) *
              (1 / (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2) := by
            linarith [show (4 + ε / 16) * Sb b * rho d * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ)) /
              (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2 =
              ((4 + ε / 16) * Sb b * rho d * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) *
              (1 / (Real.log (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) ^ 2) by ring]
        _ ≤ ((4 + ε / 16) * Sb b * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r * (((x : ℝ) + (b.natAbs : ℝ)) / (d : ℝ))) *
              ((1 / (1 - 2 * δs) ^ 2) / (Real.log (x : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrho_le (by positivity)) (by positivity))
              hlog_inv (by positivity) (by positivity)
        _ = ((4 + ε / 16) / (1 - 2 * δs) ^ 2) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
              (Sb b * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by ring
        _ ≤ (4 + ε / 8) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
              (Sb b * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (d : ℝ)) := by gcongr
    -- Bound `∑_{d ∈ Dmain} 1/d ≤ (log log N + |MM| + CM + 2)^r / r!`
    have hDmain_inv : ∑ d ∈ Dmain, (1 : ℝ) / (d : ℝ) ≤
        (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r / (Nat.factorial r : ℝ) := by
      let PN := (Finset.Icc 1 N).filter Nat.Prime
      have hinj : Set.InjOn Nat.primeFactors (↑Dmain : Set ℕ) := fun a ha b' hb' heq => by
        rw [← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp ha).2.2.2.1,
          ← Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hb').2.2.2.1, heq]
      have hsub : Dmain.image Nat.primeFactors ⊆ PN.powersetCard r := by
        intro S hS
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hS
        obtain ⟨hdI, hcf, _, hsq, _, _⟩ := Finset.mem_filter.mp hd
        obtain ⟨hd1, hdN⟩ := Finset.mem_Icc.mp hdI
        refine Finset.mem_powersetCard.mpr ⟨fun p hp => ?_, ?_⟩
        · have hpr := Nat.prime_of_mem_primeFactors hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)).trans hdN⟩, hpr⟩
        · have hnd' := (Nat.squarefree_iff_nodup_primeFactorsList (by omega)).mp hsq
          rw [Nat.primeFactors, List.toFinset_card_of_nodup hnd', ← cardFactors_eq_length, hcf]
      have heq : ∑ d ∈ Dmain, (1 : ℝ) / (d : ℝ) = ∑ S ∈ Dmain.image Nat.primeFactors, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2.2.2.1]
      have hpow_le : ∑ S ∈ PN.powersetCard r, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) ≤
          (∑ p ∈ PN, (1 : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ) :=
        powersetCard_prod_le PN (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) r
      have hMert_N : ∑ p ∈ PN, (1 : ℝ) / (p : ℝ) ≤ Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2) := by
        have h1 := (abs_le.mp (hMert (N : ℝ) (by exact_mod_cast show 2 ≤ N by omega))).2
        rw [Nat.floor_natCast] at h1
        have hCM1 : CM / Real.log (N : ℝ) ≤ CM := div_le_self hCM.le (by linarith)
        linarith [le_abs_self MM]
      calc ∑ d ∈ Dmain, (1 : ℝ) / (d : ℝ) ≤ ∑ S ∈ PN.powersetCard r, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
            rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
        _ ≤ (∑ p ∈ PN, (1 : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ) := hpow_le
        _ ≤ (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r / (Nat.factorial r : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMert_N r) (by positivity)
    have hDmain_tot : ∑ d ∈ Dmain, (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) ≤ (4 + ε / 2) * Hb b (r + 1) x := by
      rw [Real.dist_eq] at hfac
      have hfac_up : (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
          (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) ^ r *
          (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
          (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ)) ≤ 1 + ε / (4 * (4 + ε / 8)) := by
        linarith [(abs_lt.mp hfac).2]
      have h4eps : (4 + ε / 8) * (1 + ε / (4 * (4 + ε / 8))) = 4 + 3 * ε / 8 := by
        have hne : (4 + ε / 8 : ℝ) ≠ 0 := by positivity
        field_simp [hne]; ring
      have hSb0 := Sb_pos b
      have hHb0 : 0 ≤ Hb b (r + 1) x := by unfold Hb; simp only [Nat.add_sub_cancel]; positivity
      have hLNsub : 0 < Real.log (N : ℝ) - 2 := by linarith
      have hpull : (Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r =
          (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) ^ r * (Real.log (Real.log (N : ℝ))) ^ r := by
        rw [← mul_pow]; congr 1; field_simp [hllN0.ne']
      have hrew : (4 + ε / 8) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
          (Sb b * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2) *
          ((Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r / (Nat.factorial r : ℝ)) =
          ((4 + ε / 8) * ((1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
            (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) ^ r *
            (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
            (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ)))) * Hb b (r + 1) x := by
        rw [hpull, div_pow]; unfold Hb; simp only [Nat.add_sub_cancel]
        have hllx_ne : (Real.log (Real.log (x : ℝ))) ^ r ≠ 0 := (pow_pos hll0 r).ne'
        field_simp [hx0.ne', hL0.ne', hllx_ne]
      calc _ ≤ (4 + ε / 8) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
            (Sb b * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2) *
            (∑ d ∈ Dmain, (1 : ℝ) / (d : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hDmain_per
        _ ≤ (4 + ε / 8) * (1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
            (Sb b * ((x : ℝ) + (b.natAbs : ℝ)) / (Real.log (x : ℝ)) ^ 2) *
            ((Real.log (Real.log (N : ℝ)) + (|MM| + CM + 2)) ^ r / (Nat.factorial r : ℝ)) :=
            mul_le_mul_of_nonneg_left hDmain_inv (by positivity)
        _ = ((4 + ε / 8) * ((1 + 2 / (Real.log (N : ℝ) - 2)) ^ r *
            (1 + (|MM| + CM + 2) / Real.log (Real.log (N : ℝ))) ^ r *
            (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r *
            (((x : ℝ) + (b.natAbs : ℝ)) / (x : ℝ)))) * Hb b (r + 1) x := hrew
        _ ≤ ((4 + ε / 8) * (1 + ε / (4 * (4 + ε / 8)))) * Hb b (r + 1) x :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hfac_up (by positivity)) hHb0
        _ ≤ (4 + ε / 2) * Hb b (r + 1) x := by
            rw [h4eps]; exact mul_le_mul_of_nonneg_right (by linarith) hHb0
    have hDerr_tot := hErr x hxerr
    have hLow_H : (b.natAbs : ℝ) + 4 + ((x : ℝ) / (Real.log (x : ℝ)) ^ 3 + 1) ≤ (ε / 4) * Hb b (r + 1) x := by
      refine hlow.2.trans ?_
      unfold Hb; simp only [Nat.add_sub_cancel]
      have hSge := Sb_ge_two_C2 b
      have hnum : (ε / 4) * (2 * C2) * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r ≤
          (ε / 4) * (Sb b * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r) := by
        have h1 := mul_le_mul_of_nonneg_right hSge (mul_nonneg hx0.le (pow_nonneg hll0.le r))
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ ε / 4)
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum (show 0 ≤ (Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2 by positivity)
      refine hdiv.trans_eq ?_; ring
    have hunion : ∑ d ∈ Dmain ∪ Derr, (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) ≤
        ∑ d ∈ Dmain, (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) +
        ∑ d ∈ Derr, (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) := by
      have := Finset.sum_union_inter (s₁ := Dmain) (s₂ := Derr)
        (f := fun d => (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ))
      have hnn : 0 ≤ ∑ d ∈ Dmain ∩ Derr, (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) :=
        Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
      linarith only [this, hnn]
    have hpi_eq : (pib b (r + 1) x : ℝ) = (((Finset.range (x + 1)).filter (fun p : ℕ =>
        Nat.Prime p ∧ ArithmeticFunction.cardFactors (Int.natAbs ((p : ℤ) - b)) = r + 1 ∧ True)).card : ℝ) := by
      unfold pib; congr 1; congr 1; ext p; simp
    have htot_bd : (pib b (r + 1) x : ℝ) ≤ (b.natAbs : ℝ) + 4 + ((x : ℝ) / (Real.log (x : ℝ)) ^ 3 + 1) +
        ∑ d ∈ Dmain ∪ Derr, (((Finset.range (x + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ d ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / d).Prime)).card : ℝ) := by
      rw [hpi_eq]; exact hsplit
    linarith only [htot_bd, hLow_H, hunion, hDmain_tot, hDerr_tot]
  exact eventually_atTop.mp hcomb

theorem pib_upper_le_seven {b : ℤ} (hb : b ≠ 0) (hbe : Even b)
  {j : ℕ} (hj1 : 1 ≤ j) (_hj7 : j ≤ 7) {ε : ℝ} (hε : 0 < ε) :
    ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x → (pib b j x : ℝ) ≤ (4 + ε) * Hb b j x := by
  by_cases hj_eq1 : j = 1
  · subst hj_eq1; exact pib_upper_one hb hbe hε
  · have hr1 : 1 ≤ j - 1 := by omega
    have hj_eq : j = (j - 1) + 1 := by omega
    rw [hj_eq]; exact pib_upper_ge_two hb hbe hr1 hε

/-! ### 7. Uniform edge bound for `p < η * x` represented by `Munion` -/

theorem edge_shift_Munion_le {b : ℤ} (hb : b ≠ 0) (hbe : Even b)
    {r : ℕ} (hr : 7 ≤ r) {θ : ℕ → ℝ}
    (_hθ0 : ∀ k < 7, θ k = 0)
    (hθ_pos : ∀ k ∈ Finset.Icc 7 r, 0 < θ k) (hθ_lt : ∀ k ∈ Finset.Icc 7 r, θ k < gamma k)
    (hθ_mono : ∀ k ∈ Finset.Icc 7 (r - 1), θ k ≤ θ (k + 1))
    {B ζ δd : ℝ} (hB : 12 ≤ B) (hζlo : (1 : ℝ) / 2 ≤ ζ) (hζ1 : ζ < 1)
    (hδ0 : 0 < δd) (hδhi : δd ≤ 1 / 200) :
    ∃ C_E : ℝ, 0 < C_E ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 4 →
      ∃ x₀ : ℕ, ∀ x : ℕ, x₀ ≤ x →
        (((Finset.range (x + 1)).filter (fun p : ℕ => Nat.Prime p ∧ ((p : ℝ) < η * (x : ℝ) ∨ p ≤ b.natAbs) ∧
            ∃ a' ∈ Munion θ B ζ δd r (Naux b x), a' ∣ Int.natAbs ((p : ℤ) - b) ∧
              (Int.natAbs ((p : ℤ) - b) / a').Prime)).card : ℝ) ≤
          C_E * η * Hb b (r + 1) x := by
  obtain ⟨X0, hX0, hSieve⟩ := two_linear_sieve_shift hb hbe 1 one_pos
  obtain ⟨CM, MM, hCM, hMert⟩ := mertens_second
  refine ⟨80 * (4 : ℝ) ^ r + 1, by positivity, fun η hη hη4 => ?_⟩
  obtain ⟨N_mu, hMu⟩ := Munion_properties hr hθ_pos hθ_lt hθ_mono hB hζlo hζ1 hδ0 hδhi hη hη4
  have hlog : Tendsto (fun x : ℕ => Real.log (x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hll : Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  have hlogN : Tendsto (fun x : ℕ => Real.log (Naux b x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (Naux_tendsto b))
  have hllN : Tendsto (fun x : ℕ => Real.log (Real.log (Naux b x : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp hlogN
  have hba_ev : ∀ᶠ x : ℕ in atTop,
      (b.natAbs : ℝ) + 1 ≤ η * Hb b (r + 1) x := by
    have hL2 := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound one_pos
    have hx12 := ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (((b.natAbs : ℝ) + 1) * (Nat.factorial r : ℝ) / (η * (2 * C2))))
    filter_upwards [(tendsto_natCast_atTop_atTop : Tendsto (fun x : ℕ => (x : ℝ)) atTop atTop).eventually hL2,
      hx12, hlog.eventually (eventually_ge_atTop (2 : ℝ)), hll.eventually (eventually_ge_atTop (1 : ℝ)),
      eventually_ge_atTop (2 : ℕ)] with x hbx h12 hL2g hll1 hx2
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hL0 : 0 < Real.log (x : ℝ) := by linarith
    have hC2 := C2_pos
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0.le _), Real.norm_of_nonneg (Real.rpow_nonneg hx0.le _),
      show Real.log (x : ℝ) ^ (2 : ℝ) = Real.log (x : ℝ) ^ (2 : ℕ) from Real.rpow_natCast _ 2, one_mul] at hbx
    have hmul := mul_le_mul_of_nonneg_left h12 (show 0 ≤ η * (2 * C2) / (Nat.factorial r : ℝ) by positivity)
    have hrew : η * (2 * C2) / (Nat.factorial r : ℝ) * (((b.natAbs : ℝ) + 1) * (Nat.factorial r : ℝ) / (η * (2 * C2))) =
        (b.natAbs : ℝ) + 1 := by field_simp [hη.ne', hC2.ne', (show (Nat.factorial r : ℝ) ≠ 0 by positivity)]
    rw [hrew] at hmul
    have h1 : ((b.natAbs : ℝ) + 1) * (Real.log (x : ℝ)) ^ 2 ≤ (η * (2 * C2) / (Nat.factorial r : ℝ)) * (x : ℝ) := by
      calc _ ≤ ((η * (2 * C2) / (Nat.factorial r : ℝ)) * (x : ℝ) ^ ((1 : ℝ) / 2)) * (x : ℝ) ^ ((1 : ℝ) / 2) :=
            mul_le_mul hmul hbx (pow_nonneg hL0.le 2) (by positivity)
        _ = (η * (2 * C2) / (Nat.factorial r : ℝ)) * ((x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ ((1 : ℝ) / 2)) := by ring
        _ = (η * (2 * C2) / (Nat.factorial r : ℝ)) * (x : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
    have h2 : (b.natAbs : ℝ) + 1 ≤ η * (2 * C2) * (x : ℝ) * 1 / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hre : (η * (2 * C2) / (Nat.factorial r : ℝ)) * (x : ℝ) * (Nat.factorial r : ℝ) = η * (2 * C2) * (x : ℝ) * 1 := by
        field_simp [show (Nat.factorial r : ℝ) ≠ 0 by positivity]
      have hmul2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (Nat.factorial r : ℝ) by positivity)
      linarith
    have hll_r : (1 : ℝ) ≤ (Real.log (Real.log (x : ℝ))) ^ r := one_le_pow₀ hll1
    have hSge := Sb_ge_two_C2 b
    have hSb0 := Sb_pos b
    refine h2.trans ?_
    unfold Hb; simp only [Nat.add_sub_cancel]
    have hre2 : η * (Sb b * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2)) =
        η * Sb b * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2) := by ring
    rw [hre2]; gcongr
  have hX_ev : ∀ᶠ x : ℕ in atTop,
      X0 ≤ η * (x : ℝ) / (Naux b x : ℝ) ^ (2 * δd) ∧
      (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (η * (x : ℝ) / (Naux b x : ℝ) ^ (2 * δd)) ∧
      (b.natAbs : ℝ) ≤ η * (x : ℝ) ∧
      (b.natAbs : ℝ) < (Real.log (Naux b x : ℝ)) ^ B := by
    have h1 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 - 2 * δd by linarith)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 * X0 / η))
    have h2 := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 - 2 * δd by linarith)).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (4 / η))
    have h3 := hlogN.eventually (eventually_ge_atTop (((b.natAbs : ℝ) + 2) ^ (1 / B) + 1))
    filter_upwards [h1, h2, h3, eventually_ge_atTop (max (Nat.ceil ((b.natAbs : ℝ) / η) + 10) (b.natAbs + 10))] with x h1x h2x h3x hx
    have hxb : b.natAbs + 10 ≤ x := (le_max_right _ _).trans hx
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast show 0 < x by omega
    have hNle4x : (Naux b x : ℝ) ≤ 4 * (x : ℝ) := by have := Naux_le b x; exact_mod_cast (show Naux b x ≤ 4 * x by omega)
    have hN0 : (0 : ℝ) < (Naux b x : ℝ) := by exact_mod_cast show 0 < Naux b x by have := Naux_ge b x; omega
    have hN2δ : (Naux b x : ℝ) ^ (2 * δd) ≤ 4 * (x : ℝ) ^ (2 * δd) := by
      have h4 : (4 : ℝ) ^ (2 * δd) ≤ 4 := by
        conv_rhs => rw [← Real.rpow_one (4 : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      calc _ ≤ (4 * (x : ℝ)) ^ (2 * δd) := Real.rpow_le_rpow (Nat.cast_nonneg _) hNle4x (by positivity)
        _ = (4 : ℝ) ^ (2 * δd) * (x : ℝ) ^ (2 * δd) := Real.mul_rpow (by norm_num) hx0.le
        _ ≤ 4 * (x : ℝ) ^ (2 * δd) := mul_le_mul_of_nonneg_right h4 (by positivity)
    have hfr1 : X0 ≤ η * (x : ℝ) / (Naux b x : ℝ) ^ (2 * δd) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hN0 _)]
      have hmul := mul_le_mul_of_nonneg_left h1x hη.le
      rw [show η * (4 * X0 / η) = 4 * X0 by field_simp [hη.ne']] at hmul
      calc X0 * (Naux b x : ℝ) ^ (2 * δd) ≤ X0 * (4 * (x : ℝ) ^ (2 * δd)) := mul_le_mul_of_nonneg_left hN2δ (by linarith)
        _ = (4 * X0) * (x : ℝ) ^ (2 * δd) := by ring
        _ ≤ (η * (x : ℝ) ^ (1 - 2 * δd)) * (x : ℝ) ^ (2 * δd) := mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = η * ((x : ℝ) ^ (1 - 2 * δd) * (x : ℝ) ^ (2 * δd)) := by ring
        _ = η * (x : ℝ) := by rw [← Real.rpow_add hx0, sub_add_cancel, Real.rpow_one]
    have hfr2 : (x : ℝ) ^ ((1 : ℝ) / 2) ≤ η * (x : ℝ) / (Naux b x : ℝ) ^ (2 * δd) := by
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hN0 _)]
      have hmul := mul_le_mul_of_nonneg_left h2x hη.le
      rw [show η * (4 / η) = 4 by field_simp [hη.ne']] at hmul
      calc (x : ℝ) ^ ((1 : ℝ) / 2) * (Naux b x : ℝ) ^ (2 * δd)
          ≤ (x : ℝ) ^ ((1 : ℝ) / 2) * (4 * (x : ℝ) ^ (2 * δd)) := mul_le_mul_of_nonneg_left hN2δ (by positivity)
        _ = 4 * (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ (2 * δd) := by ring
        _ ≤ (η * (x : ℝ) ^ (1 / 2 - 2 * δd)) * (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ (2 * δd) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul (by positivity)) (by positivity)
        _ = η * ((x : ℝ) ^ (1 / 2 - 2 * δd) * (x : ℝ) ^ ((1 : ℝ) / 2) * (x : ℝ) ^ (2 * δd)) := by ring
        _ = η * (x : ℝ) := by rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf; rw [Real.rpow_one]
    have hlg : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log (η * (x : ℝ) / (Naux b x : ℝ) ^ (2 * δd)) := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos hx0 _) hfr2
      rwa [Real.log_rpow hx0] at h
    have hba : (b.natAbs : ℝ) ≤ η * (x : ℝ) := by
      have h1 : (Nat.ceil ((b.natAbs : ℝ) / η) : ℝ) ≤ (x : ℝ) := by
        exact_mod_cast (show Nat.ceil ((b.natAbs : ℝ) / η) ≤ x by have := (le_max_left _ _).trans hx; omega)
      have h2 := (Nat.le_ceil _).trans h1
      rwa [div_le_iff₀ hη, mul_comm] at h2
    have hbaLB : (b.natAbs : ℝ) < (Real.log (Naux b x : ℝ)) ^ B := by
      have hpow : (b.natAbs : ℝ) + 2 ≤ (Real.log (Naux b x : ℝ)) ^ B := by
        calc (b.natAbs : ℝ) + 2 = (((b.natAbs : ℝ) + 2) ^ (1 / B)) ^ B := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith), Real.rpow_one]
          _ ≤ (Real.log (Naux b x : ℝ)) ^ B := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      linarith
    exact ⟨hfr1, hlg, hba, hbaLB⟩
  have hrat_tend : Tendsto (fun x : ℕ => (Real.log (Real.log (Naux b x : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r)
      atTop (nhds 1) := by convert (ll_Naux_ratio_tendsto b).pow r using 1; simp
  have hcomb : ∀ᶠ x : ℕ in atTop,
      (((Finset.range (x + 1)).filter (fun p : ℕ => Nat.Prime p ∧ ((p : ℝ) < η * (x : ℝ) ∨ p ≤ b.natAbs) ∧
          ∃ a' ∈ Munion θ B ζ δd r (Naux b x), a' ∣ Int.natAbs ((p : ℤ) - b) ∧
            (Int.natAbs ((p : ℤ) - b) / a').Prime)).card : ℝ) ≤
        (80 * (4 : ℝ) ^ r + 1) * η * Hb b (r + 1) x := by
    filter_upwards [(Naux_tendsto b).eventually (eventually_ge_atTop N_mu),
      eventually_ge_atTop (max (b.natAbs + 10) 10),
      hlog.eventually (eventually_ge_atTop (4 : ℝ)), hll.eventually (eventually_ge_atTop (1 : ℝ)),
      hlogN.eventually (eventually_ge_atTop (4 : ℝ)),
      hllN.eventually (eventually_ge_atTop (max 2 (|MM| + CM + 2))),
      hba_ev, hX_ev,
      eventually_atTop.mpr (Metric.tendsto_atTop.mp hrat_tend (1 : ℝ) one_pos)]
      with x hNmu hx hL4 hll1 hLN4 hllN_big hbaH hX hrat
    set N := Naux b x
    set M := Munion θ B ζ δd r N
    obtain ⟨hMGood, ha'_le2δ, _⟩ := hMu N hNmu
    have hx0 : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by have := (le_max_right _ _).trans hx; omega)
    have hL0 : 0 < Real.log (x : ℝ) := by linarith
    have hLN0 : 0 < Real.log (N : ℝ) := by linarith
    have hll0 : 0 < Real.log (Real.log (x : ℝ)) := by linarith
    have hllN0 : 0 < Real.log (Real.log (N : ℝ)) := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hllN_big)
    have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast show 0 < N by have := Naux_ge b x; omega
    have hrat_le2 : (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r ≤ 2 := by
      rw [Real.dist_eq] at hrat; linarith [(abs_lt.mp hrat).2]
    set Eset := (Finset.range (x + 1)).filter (fun p : ℕ => Nat.Prime p ∧ ((p : ℝ) < η * (x : ℝ) ∨ p ≤ b.natAbs) ∧
        ∃ a' ∈ M, a' ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / a').Prime)
    have hEsub : Eset ⊆ Finset.range (b.natAbs + 1) ∪
        M.biUnion (fun a' => (Finset.range (Nat.floor (η * (x : ℝ)) + 1)).filter (fun p : ℕ =>
          Nat.Prime p ∧ b.natAbs < p ∧ a' ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / a').Prime)) := by
      intro p hp
      obtain ⟨_, hpr, hedge, a', ha'M, hdvd, hqp⟩ := Finset.mem_filter.mp hp
      by_cases hpb : p ≤ b.natAbs
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      · push Not at hpb
        have hplt : (p : ℝ) < η * (x : ℝ) := hedge.resolve_right (by omega)
        refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a', ha'M,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hplt.le)), hpr, hpb, hdvd, hqp⟩⟩)
    have hEcard : (Eset.card : ℝ) ≤ ((b.natAbs : ℝ) + 1) + ∑ a' ∈ M,
        (((Finset.range (Nat.floor (η * (x : ℝ)) + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ a' ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / a').Prime)).card : ℝ) := by
      have h1 : Eset.card ≤ (Finset.range (b.natAbs + 1)).card +
          ∑ a' ∈ M, ((Finset.range (Nat.floor (η * (x : ℝ)) + 1)).filter (fun p =>
            p.Prime ∧ b.natAbs < p ∧ a' ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / a').Prime)).card :=
        (Finset.card_le_card hEsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_biUnion_le _))
      rw [Finset.card_range] at h1
      exact_mod_cast h1
    have hper : ∀ a' ∈ M,
        (((Finset.range (Nat.floor (η * (x : ℝ)) + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ a' ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / a').Prime)).card : ℝ) ≤
        40 * (2 : ℝ) ^ r * η * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (a' : ℝ)) := by
      intro a' ha'
      have ha1 := hMGood.pos a' ha'
      have ha_pos : (0 : ℝ) < (a' : ℝ) := by exact_mod_cast ha1
      have hcop_b : Nat.Coprime a' b.natAbs := by
        refine Nat.coprime_of_dvd fun p hp hpa hpb => ?_
        have hpf : p ∈ a'.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩
        have hlo := hMGood.pf_lo a' ha' p hpf
        have hple : (p : ℝ) ≤ (b.natAbs : ℝ) := by exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr hb) hpb
        linarith [hX.2.2.2]
      have hXd_ge : η * (x : ℝ) / (N : ℝ) ^ (2 * δd) ≤ (η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ) := by
        calc η * (x : ℝ) / (N : ℝ) ^ (2 * δd) ≤ η * (x : ℝ) / (a' : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) ha_pos (ha'_le2δ a' ha')
          _ ≤ (η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ) :=
              div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) b.natAbs]) ha_pos.le
      have hbd := hSieve (η * (x : ℝ)) a' ha1 hcop_b (by positivity) (hX.1.trans hXd_ge)
      have hlog_lo : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ Real.log ((η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ)) :=
        hX.2.1.trans (Real.log_le_log (by positivity) hXd_ge)
      have hlog_inv : 1 / (Real.log ((η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ))) ^ 2 ≤ 4 / (Real.log (x : ℝ)) ^ 2 := by
        have h1 := one_div_le_one_div_of_le (by positivity : 0 < ((1 / 2 : ℝ) * Real.log (x : ℝ)) ^ 2)
          (pow_le_pow_left₀ (by positivity) hlog_lo 2)
        refine h1.trans_eq ?_; field_simp [hL0.ne']; ring
      have hcf_a' : ArithmeticFunction.cardFactors a' = r := by
        have hnd := (Nat.squarefree_iff_nodup_primeFactorsList (by omega : a' ≠ 0)).mp (hMGood.sqf a' ha')
        rw [cardFactors_eq_length, ← List.toFinset_card_of_nodup hnd]; exact hMGood.card_pf a' ha'
      have hrho_le : rho a' ≤ (2 : ℝ) ^ r := hcf_a' ▸ rho_le_two_pow_cardFactors a'
      have hSb0 := Sb_pos b
      have hrho_nn : 0 ≤ rho a' := le_trans zero_le_one (rho_ge_one a')
      have hfrac_le : (η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ) ≤ (2 * η * (x : ℝ)) / (a' : ℝ) :=
        div_le_div_of_nonneg_right (by linarith [hX.2.2.1]) ha_pos.le
      calc _ ≤ (5 * Sb b * rho a' * ((η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ))) *
              (1 / (Real.log ((η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ))) ^ 2) := by
            linarith [show (4 + 1) * Sb b * rho a' * ((η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ)) /
              (Real.log ((η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ))) ^ 2 =
              (5 * Sb b * rho a' * ((η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ))) *
              (1 / (Real.log ((η * (x : ℝ) + (b.natAbs : ℝ)) / (a' : ℝ))) ^ 2) by ring]
        _ ≤ (5 * Sb b * (2 : ℝ) ^ r * ((2 * η * (x : ℝ)) / (a' : ℝ))) * (4 / (Real.log (x : ℝ)) ^ 2) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hrho_le (by positivity)) hfrac_le (by positivity) (by positivity))
              hlog_inv (by positivity) (by positivity)
        _ = 40 * (2 : ℝ) ^ r * η * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * ((1 : ℝ) / (a' : ℝ)) := by ring
    have hM_inv : ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) := by
      let PN := (Finset.Icc 1 N).filter Nat.Prime
      have hinj : Set.InjOn Nat.primeFactors (↑M : Set ℕ) := fun a₁ ha₁ a₂ ha₂ heq => by
        rw [← Nat.prod_primeFactors_of_squarefree (hMGood.sqf a₁ ha₁),
          ← Nat.prod_primeFactors_of_squarefree (hMGood.sqf a₂ ha₂), heq]
      have hsub : M.image Nat.primeFactors ⊆ PN.powersetCard r := by
        intro S hS
        obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hS
        refine Finset.mem_powersetCard.mpr ⟨fun p hp => ?_, hMGood.card_pf a' ha'⟩
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le,
          (Nat.le_of_dvd (hMGood.pos a' ha') (Nat.dvd_of_mem_primeFactors hp)).trans (hMGood.le_N a' ha')⟩, hpr⟩
      have heq : ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) = ∑ S ∈ M.image Nat.primeFactors, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun a' ha' => ?_
        rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Nat.cast_prod,
          Nat.prod_primeFactors_of_squarefree (hMGood.sqf a' ha')]
      have hMert_N : ∑ p ∈ PN, (1 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (N : ℝ)) := by
        have h1 := (abs_le.mp (hMert (N : ℝ) (by exact_mod_cast show 2 ≤ N by have := Naux_ge b x; omega))).2
        rw [Nat.floor_natCast] at h1
        have hCM1 : CM / Real.log (N : ℝ) ≤ CM := div_le_self hCM.le (by linarith)
        have hbig : |MM| + CM + 2 ≤ Real.log (Real.log (N : ℝ)) := (le_max_right _ _).trans hllN_big
        linarith [le_abs_self MM]
      calc ∑ a' ∈ M, (1 : ℝ) / (a' : ℝ) ≤ ∑ S ∈ PN.powersetCard r, ∏ p ∈ S, (1 : ℝ) / (p : ℝ) := by
            rw [heq]; exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Finset.prod_nonneg fun _ _ => by positivity
        _ ≤ (∑ p ∈ PN, (1 : ℝ) / (p : ℝ)) ^ r / (Nat.factorial r : ℝ) :=
            powersetCard_prod_le PN (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) r
        _ ≤ (2 * Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ) :=
            div_le_div_of_nonneg_right (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) hMert_N r) (by positivity)
    have hSb0 := Sb_pos b
    have hsum_le : ∑ a' ∈ M, (((Finset.range (Nat.floor (η * (x : ℝ)) + 1)).filter (fun p =>
          p.Prime ∧ b.natAbs < p ∧ a' ∣ Int.natAbs ((p : ℤ) - b) ∧ (Int.natAbs ((p : ℤ) - b) / a').Prime)).card : ℝ) ≤
        80 * (4 : ℝ) ^ r * η * Hb b (r + 1) x := by
      calc _ ≤ 40 * (2 : ℝ) ^ r * η * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) * (∑ a' ∈ M, (1 : ℝ) / (a' : ℝ)) := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hper
        _ ≤ 40 * (2 : ℝ) ^ r * η * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
              ((2 * Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) :=
            mul_le_mul_of_nonneg_left hM_inv (by positivity)
        _ = 40 * (4 : ℝ) ^ r * (Real.log (Real.log (N : ℝ)) / Real.log (Real.log (x : ℝ))) ^ r * η * Hb b (r + 1) x := by
            rw [mul_pow, div_pow]; unfold Hb; simp only [Nat.add_sub_cancel]
            have h4 : (2 : ℝ) ^ r * (2 : ℝ) ^ r = (4 : ℝ) ^ r := by rw [← mul_pow]; norm_num
            have hllx_ne : (Real.log (Real.log (x : ℝ))) ^ r ≠ 0 := (pow_pos hll0 r).ne'
            have hf : (Nat.factorial r : ℝ) ≠ 0 := by positivity
            have h1 : (40 * (2 : ℝ) ^ r * η * (Sb b * (x : ℝ) / (Real.log (x : ℝ)) ^ 2)) *
                ((2 : ℝ) ^ r * (Real.log (Real.log (N : ℝ))) ^ r / (Nat.factorial r : ℝ)) =
                40 * ((2 : ℝ) ^ r * (2 : ℝ) ^ r) * ((Real.log (Real.log (N : ℝ))) ^ r / (Real.log (Real.log (x : ℝ))) ^ r) *
                η * (Sb b * (x : ℝ) * (Real.log (Real.log (x : ℝ))) ^ r / ((Nat.factorial r : ℝ) * (Real.log (x : ℝ)) ^ 2)) := by
              field_simp [hllx_ne, hf, hL0.ne']
            rw [h1, h4]
        _ ≤ 40 * (4 : ℝ) ^ r * 2 * η * Hb b (r + 1) x := by
            have hHb0 : 0 ≤ Hb b (r + 1) x := by unfold Hb; simp only [Nat.add_sub_cancel]; positivity
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_le2 (by positivity : 0 ≤ 40 * (4 : ℝ) ^ r)) (mul_nonneg hη.le hHb0)
            linarith
        _ = 80 * (4 : ℝ) ^ r * η * Hb b (r + 1) x := by ring
    linarith
  exact eventually_atTop.mp hcomb

end
end KcOmegaShiftEven
