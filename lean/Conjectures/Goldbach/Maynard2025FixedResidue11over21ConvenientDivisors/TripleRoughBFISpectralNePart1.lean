import Mathlib
import Conjectures.Goldbach.Maynard2025FixedResidue11over21ConvenientDivisors.TripleRoughBFISpectral
















namespace Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectralNe

open Finset Filter Complex MeasureTheory
open Conjectures.Goldbach.Maynard11over21
open Conjectures.Goldbach.Maynard11over21.PolarDoubleH
open Conjectures.Goldbach.Maynard11over21.PointwiseRationalMass
open Conjectures.Goldbach.Maynard11over21.SingleLevelKloosterman
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFICompletion
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIReduction
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFIExp
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFISlice
open Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectral
open DistributionSwitch DistributionSwitch.Additive DistributionSwitch.Double
open Erdos287 Erdos287.ClassicalDI Erdos287.ClassicalDI.CorrectedBound Erdos287.ClassicalDI.IntervalMean
open Erdos287.DIBilinear Erdos287.DIAverage Erdos287.DIMellin Erdos287.PairPrimeMoment Erdos287.DoubleHeight
open scoped BigOperators Topology Classical ComplexConjugate

noncomputable section





def idxNePart (E L : ℝ) (R_cur k_e0 k_n0 k_S : ℕ) (g_hi : Bool) : Finset (OffLabel × ℕ) :=
  ((idxNe E L R_cur k_e0 k_n0 1) ×ˢ dyadicIco k_S).filter (fun p =>
    p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧
    (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2).Coprime p.2 ∧
    decide (2 * 2 ^ k_S * 2 ^ k_n0 ≤ p.2 * n0_crt p.1.2.2.2.1 p.1.2.2.2.2) = g_hi)

lemma idxNePart_sum_bool {E L : ℝ} {R_cur k_e0 k_n0 k_S : ℕ} (f : OffLabel × ℕ → ℂ) :
    (∑ p ∈ ((idxNe E L R_cur k_e0 k_n0 1) ×ˢ dyadicIco k_S).filter (fun p =>
        p.2 ∣ p.1.1 * e0_crt p.1.2.1 p.1.2.2.1 ∧
        (r2_crt p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2).Coprime p.2), f p) =
      ∑ g_hi : Bool, ∑ p ∈ idxNePart E L R_cur k_e0 k_n0 k_S g_hi, f p := by
  rw [Fintype.sum_bool]
  have hdisj : Disjoint (idxNePart E L R_cur k_e0 k_n0 k_S true)
      (idxNePart E L R_cur k_e0 k_n0 k_S false) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    have ht := (Finset.mem_filter.mp h1).2.2.2
    have hf := (Finset.mem_filter.mp h2).2.2.2
    rw [ht] at hf; exact Bool.noConfusion hf
  rw [← Finset.sum_union hdisj]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [idxNePart, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨h1, h2, h3⟩
    cases hb : decide (2 * 2 ^ k_S * 2 ^ k_n0 ≤ p.2 * n0_crt p.1.2.2.2.1 p.1.2.2.2.2)
    · right; exact ⟨h1, h2, h3, rfl⟩
    · left; exact ⟨h1, h2, h3, rfl⟩
  · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩


lemma ne_fiber_card_varS_le {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S : ℕ} (ρ_pos : Bool) (g_hi : Bool) {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω) (p : Triple) :
    (((idxNePart E L R_cur k_e0 k_n0 k_S g_hi).filter
      (fun q => tripleOfNe a' ρ_pos q.2 q.1 = p)).card : ℝ) ≤ T ^ 5 := by
  set F := (idxNePart E L R_cur k_e0 k_n0 k_S g_hi).filter (fun q => tripleOfNe a' ρ_pos q.2 q.1 = p)
  have hx1 := C.x_gt_one
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hTpos : 0 < T := lt_of_lt_of_le zero_lt_one C.hT1
  by_cases hne : F.Nonempty
  · obtain ⟨q₀, hq0⟩ := hne
    obtain ⟨hq0_p, hp_eq⟩ := Finset.mem_filter.mp hq0
    obtain ⟨hq0_prod, hS0_dvd, _, _⟩ := Finset.mem_filter.mp hq0_p
    obtain ⟨hq0_ne, hS0_m⟩ := Finset.mem_product.mp hq0_prod
    have hval0 := (Finset.mem_filter.mp hq0_ne).1
    have hne0 := (Finset.mem_filter.mp hq0_ne).2.1
    obtain ⟨hr0, he1_0, _, hl1_ge2, _, hcop1_0, _, hdvd_ell0⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval0
    have hS0_pos : 0 < q₀.2 := Nat.lt_of_lt_of_le (Nat.one_le_pow k_S 2 (by norm_num)) (Finset.mem_Ico.mp hS0_m).1
    have hp1_eq : p.1 = q₀.2 * n0_crt q₀.1.2.2.2.1 q₀.1.2.2.2.2 := congrArg (fun t => t.1) hp_eq.symm
    have hp1_pos : 0 < p.1 := by rw [hp1_eq]; exact Nat.mul_pos hS0_pos (n0_pos (by omega))
    have hp1_le : (p.1 : ℝ) ≤ x ^ (40 : ℝ) := by
      obtain ⟨hmb0, _⟩ := Finset.mem_filter.mp hval0
      obtain ⟨_, hm2⟩ := Finset.mem_product.mp hmb0
      obtain ⟨_, hm3⟩ := Finset.mem_product.mp hm2
      obtain ⟨_, hm4⟩ := Finset.mem_product.mp hm3
      obtain ⟨hl1_m0, hl2_m0⟩ := Finset.mem_product.mp hm4
      have hl1_u : (q₀.1.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m0).2).trans (Nat.floor_le (by positivity))
      have hl2_u : (q₀.1.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m0).2).trans (Nat.floor_le (by positivity))
      have hre0_le := crt_re0_le_lp_max hne0 (crt_div_lp_sub hcop1_0 hdvd_ell0)
      have hS_le : q₀.2 ≤ max q₀.1.2.2.2.1 q₀.1.2.2.2.2 :=
        ((Nat.le_of_dvd (Nat.mul_pos hr0 (e0_pos he1_0)) hS0_dvd).trans hre0_le).trans
          (max_le_max (Nat.div_le_self _ _) (Nat.div_le_self _ _))
      have hn0_le : n0_crt q₀.1.2.2.2.1 q₀.1.2.2.2.2 ≤ q₀.1.2.2.2.1 := Nat.gcd_le_left _ (by omega)
      have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
      have hS_R : (q₀.2 : ℝ) ≤ 2 * L :=
        (Nat.cast_le.mpr hS_le).trans (by rw [Nat.cast_max]; exact max_le hl1_u hl2_u)
      have hn0_R : (n0_crt q₀.1.2.2.2.1 q₀.1.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr hn0_le).trans hl1_u
      have h4x : (4 : ℝ) ≤ x := by linarith only [C.hx]
      rw [hp1_eq, Nat.cast_mul]
      calc (q₀.2 : ℝ) * (n0_crt q₀.1.2.2.2.1 q₀.1.2.2.2.2 : ℝ) ≤ (2 * L) * (2 * L) := by gcongr
        _ = 4 * L ^ 2 := by ring
        _ ≤ x * x ^ 2 := by gcongr
        _ = x ^ (3 : ℝ) := by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    have hmaps : ∀ q ∈ F, q.2 ∈ p.1.divisors := fun q hq => by
      have hpq := congrArg (fun t => t.1) (Finset.mem_filter.mp hq).2
      exact Nat.mem_divisors.mpr ⟨⟨n0_crt q.1.2.2.2.1 q.1.2.2.2.2, hpq.symm⟩, hp1_pos.ne'⟩
    have htau_4EL : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 4 * E * L → (n.divisors.card : ℝ) ≤ T := by
      intro n _ hn; refine C.htau n (hn.trans ?_)
      have hLx : L ≤ x := (le_mul_of_one_le_left hLpos.le C.K1).trans C.KL_le_x
      have hEx := C.E_le_x
      have h4x : (4 : ℝ) ≤ x := by linarith only [C.hx]
      calc 4 * E * L ≤ x * x * x := by gcongr
        _ = x ^ (3 : ℝ) := by rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ x ^ (40 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
    have hfib_S : ∀ S ∈ p.1.divisors, ((F.filter (fun q => q.2 = S)).card : ℝ) ≤ T ^ 4 := by
      intro S hS
      have hS_pos : 0 < S := Nat.pos_of_mem_divisors hS
      have hinj : (F.filter (fun q => q.2 = S)).card ≤
          ((idxNe E L R_cur k_e0 k_n0 S).filter (fun lbl => tripleOfNe a' ρ_pos S lbl = p)).card := by
        refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
        · intro q hq
          obtain ⟨hqF, hqS⟩ := Finset.mem_filter.mp hq
          obtain ⟨hq_p, hqp⟩ := Finset.mem_filter.mp hqF
          obtain ⟨hq_prod, hSdvd, hcop, _⟩ := Finset.mem_filter.mp hq_p
          have hq_ne := (Finset.mem_product.mp hq_prod).1
          obtain ⟨hval, hne_l, he0_m, hn0_m, _, _⟩ := Finset.mem_filter.mp hq_ne
          rw [hqS] at hSdvd hcop hqp
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨hval, hne_l, he0_m, hn0_m, hSdvd, hcop⟩, hqp⟩)
        · intro q₁ h1 q₂ h2 hf
          exact Prod.ext hf ((Finset.mem_filter.mp h1).2.trans (Finset.mem_filter.mp h2).2.symm)
      exact (Nat.cast_le.mpr hinj).trans (fiber_card_ne_le ρ_pos C.E1 C.L1 C.hR1 hS_pos C.hT1 htau_4EL p)
    have hsum_F : (F.card : ℝ) = ∑ S ∈ p.1.divisors, ((F.filter (fun q => q.2 = S)).card : ℝ) := by
      exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (s := F) (t := p.1.divisors)
        (fun q hq => Finset.mem_coe.mpr (hmaps q hq))
    rw [hsum_F]
    calc (∑ S ∈ p.1.divisors, ((F.filter (fun q => q.2 = S)).card : ℝ))
        ≤ ∑ _S ∈ p.1.divisors, T ^ 4 := Finset.sum_le_sum hfib_S
      _ = (p.1.divisors.card : ℝ) * T ^ 4 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T * T ^ 4 := mul_le_mul_of_nonneg_right (C.htau p.1 hp1_le) (by positivity)
      _ = T ^ 5 := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity


def stageBNeConst : ℝ :=
  10 ^ 37 * fixedSourceConstant ^ 8 * Real.exp 200 *
    (1 + Real.sqrt (Real.exp 301000 + neLConst) *
      Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget))) *
    (positiveBudget ^ 2 + 1)

lemma stageBNeConst_one_le : 1 ≤ stageBNeConst := by
  have h1 : (1 : ℝ) ≤ (10 : ℝ) ^ 37 := by norm_num
  have h2 : 1 ≤ fixedSourceConstant ^ 8 := one_le_pow₀ fixedSourceConstant_one_le
  have h3 : 1 ≤ Real.exp 200 := Real.one_le_exp (by norm_num)
  have h4 : 1 ≤ 1 + Real.sqrt (Real.exp 301000 + neLConst) *
      Real.sqrt (Real.exp 301000 + (10 ^ 8 + columnCost positiveBudget)) :=
    le_add_of_nonneg_right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have h5 : 1 ≤ positiveBudget ^ 2 + 1 := le_add_of_nonneg_left (sq_nonneg _)
  unfold stageBNeConst
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3) h4) h5

lemma stageBNeConst_nonneg : 0 ≤ stageBNeConst := zero_le_one.trans stageBNeConst_one_le





lemma h5TripleRoughBFISpectralNe_stageB_ne_exponents {a a' : ℤ} {ε c₁ c₂ x Q K L M E T : ℝ}
    {R_cur H_cur k_e0 k_n0 k_S k_l j_m : ℕ} (g_hi : Bool) {ω : ℝ}
    (C : LargeCtx a a' ε c₁ c₂ x Q K L M E T R_cur H_cur ω)
    (hkl : k_l ≤ Nat.log 2 ⌊40 * (R_cur : ℝ) * E ^ 2 / ((2 ^ k_e0 : ℕ) : ℝ) * L * x ^ (ε / 2000)⌋₊ + 1)
    (p₀ : OffLabel × ℕ) (hp0 : p₀ ∈ idxNePart E L R_cur k_e0 k_n0 k_S g_hi)
    (hPm_act : mScale j_m ≤ 16 * (H_cur : ℝ) *
      max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ)))) :
    let q := Real.log Q / Real.log x
    let k := Real.log K / Real.log x
    let l := Real.log L / Real.log x
    let e := Real.log E / Real.log x
    let h := Real.log (64 * (a.natAbs : ℝ) * (H_cur : ℝ)) / Real.log x
    ∃ r e0 n0 s pm p : ℝ,
      0 ≤ r ∧ r ≤ k + l - q - e ∧ x ^ r ≤ (R_cur : ℝ) ∧ (R_cur : ℝ) ≤ 16 * (a.natAbs : ℝ) * x ^ r ∧
      0 ≤ e0 ∧ e0 ≤ e ∧ x ^ e0 ≤ ((2 ^ k_e0 : ℕ) : ℝ) ∧ ((2 ^ k_e0 : ℕ) : ℝ) ≤ 4 * x ^ e0 ∧
      0 ≤ n0 ∧ n0 ≤ l ∧ x ^ n0 ≤ ((2 ^ k_n0 : ℕ) : ℝ) ∧ ((2 ^ k_n0 : ℕ) : ℝ) ≤ 2 * x ^ n0 ∧
      r + e0 + n0 ≤ l ∧
      0 ≤ s ∧ s ≤ r + e0 ∧ x ^ s ≤ ((2 ^ k_S : ℕ) : ℝ) ∧ ((2 ^ k_S : ℕ) : ℝ) ≤ 256 * (a.natAbs : ℝ) * x ^ s ∧
      (1 / 8 : ℝ) * x ^ ((e - e0) + (l - n0)) ≤ max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))) ∧
      max 1 ((E / ((2 ^ k_e0 : ℕ) : ℝ)) * (L / ((2 ^ k_n0 : ℕ) : ℝ))) ≤ x ^ ((e - e0) + (l - n0)) ∧
      0 ≤ pm ∧ pm ≤ h + (e - e0) + (l - n0) ∧ (3 / 4 : ℝ) * x ^ pm ≤ mScale j_m ∧ mScale j_m ≤ x ^ pm ∧
      0 ≤ p ∧ p ≤ (r + 2 * e - e0) + l + ε / 1000 ∧ x ^ p = lScale k_l := by
  intro q k l e h
  have hx1 := C.x_gt_one
  have hxpos : 0 < x := zero_lt_one.trans hx1
  have hlx : 0 < Real.log x := Real.log_pos hx1
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one C.K1
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one C.L1
  have hEpos : 0 < E := lt_of_lt_of_le zero_lt_one C.E1
  have hRpos : (0 : ℝ) < (R_cur : ℝ) := by exact_mod_cast C.hR1
  have ha1 : (1 : ℝ) ≤ (a.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr C.ha
  have hH1R : (1 : ℝ) ≤ (H_cur : ℝ) := by exact_mod_cast C.hH1
  set E₀ : ℕ := 2 ^ k_e0
  set N₀ : ℕ := 2 ^ k_n0
  set S₀ : ℕ := 2 ^ k_S
  have hE0_pos : (0 : ℝ) < (E₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num)
  have hN0_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_n0 2 (by norm_num)
  have hS0_pos : (0 : ℝ) < (S₀ : ℝ) := by exact_mod_cast Nat.one_le_pow k_S 2 (by norm_num)
  set P_l : ℝ := lScale k_l
  set P_m : ℝ := mScale j_m
  have hPl1 : 1 ≤ P_l := one_le_lScale k_l
  have hPl_pos : 0 < P_l := lt_of_lt_of_le zero_lt_one hPl1
  have hPm_pos : 0 < P_m := mScale_pos j_m
  have hPm_ge : 3 / 4 ≤ P_m := mScale_ge j_m
  set L_uv : ℝ := max 1 ((E / (E₀ : ℝ)) * (L / (N₀ : ℝ)))
  have R := C.toLogRegime
  have he_nn := logRegime_e_nonneg R
  have hqe := logRegime_q_add_e_le R
  have hl_nn : 0 ≤ l := by linarith only [R.hl_lo, R.hε_pos]

  obtain ⟨hp0_prod, hS0_dvd, _, _⟩ := Finset.mem_filter.mp hp0
  obtain ⟨hp0_ne, hS0_m⟩ := Finset.mem_product.mp hp0_prod
  obtain ⟨hval0, hne_l0, he0_m0, hn0_m0, _, _⟩ := Finset.mem_filter.mp hp0_ne
  obtain ⟨hr0, he1_0, _, hl1_ge2, _, hcop1_0, _, hdvd_ell0⟩ := mem_validLabels_pos C.E1 C.L1 C.hR1 hval0
  obtain ⟨hmb0, _⟩ := Finset.mem_filter.mp hval0
  obtain ⟨hr_m0, h2⟩ := Finset.mem_product.mp hmb0
  obtain ⟨he1_m0, h3⟩ := Finset.mem_product.mp h2
  obtain ⟨_, h4⟩ := Finset.mem_product.mp h3
  obtain ⟨hl1_m0, hl2_m0⟩ := Finset.mem_product.mp h4
  have hE0_le_2E : (E₀ : ℝ) ≤ 2 * E := by
    have h1 : E₀ ≤ p₀.1.2.1 := (Finset.mem_Ico.mp he0_m0).1.trans (Nat.gcd_le_left _ he1_0)
    exact (Nat.cast_le.mpr h1).trans ((Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp he1_m0).1).2).trans (Nat.floor_le (by positivity)))
  have hN0_le_L : (N₀ : ℝ) ≤ L := by
    have hl1_lo : L < (p₀.1.2.2.2.1 : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one L) (by exact_mod_cast (Finset.mem_Ioc.mp hl1_m0).1)
    have hl2_lo : L < (p₀.1.2.2.2.2 : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one L) (by exact_mod_cast (Finset.mem_Ioc.mp hl2_m0).1)
    have hl1_hi : (p₀.1.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m0).2).trans (Nat.floor_le (by positivity))
    have hl2_hi : (p₀.1.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m0).2).trans (Nat.floor_le (by positivity))
    have hdvd_diff : (n0_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2 : ℤ) ∣ (p₀.1.2.2.2.1 : ℤ) - (p₀.1.2.2.2.2 : ℤ) :=
      dvd_sub (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_left _ _)) (Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right _ _))
    have hdiff_pos : 0 < ((p₀.1.2.2.2.1 : ℤ) - (p₀.1.2.2.2.2 : ℤ)).natAbs := Int.natAbs_pos.mpr (by omega)
    have hn0_le_diff : n0_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2 ≤ ((p₀.1.2.2.2.1 : ℤ) - (p₀.1.2.2.2.2 : ℤ)).natAbs :=
      Nat.le_of_dvd hdiff_pos (by have ht := Int.natAbs_dvd_natAbs.mpr hdvd_diff; rwa [Int.natAbs_natCast] at ht)
    have hdiff_le_L : (((p₀.1.2.2.2.1 : ℤ) - (p₀.1.2.2.2.2 : ℤ)).natAbs : ℝ) ≤ L := by
      rw [← Int.cast_natCast, ← Int.abs_eq_natAbs, Int.cast_abs, Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      rw [abs_le]; constructor <;> linarith only [hl1_lo, hl2_lo, hl1_hi, hl2_hi]
    exact (Nat.cast_le.mpr ((Finset.mem_Ico.mp hn0_m0).1.trans hn0_le_diff)).trans hdiff_le_L
  have hREN_le : (R_cur : ℝ) * (E₀ : ℝ) * (N₀ : ℝ) ≤ 2 * L := by
    have hre0_le := crt_re0_le_lp_max hne_l0 (crt_div_lp_sub hcop1_0 hdvd_ell0)
    have hmul_nat : R_cur * E₀ * N₀ ≤ max p₀.1.2.2.2.1 p₀.1.2.2.2.2 := by
      have h1 : R_cur ≤ p₀.1.1 := (Finset.mem_Ioc.mp hr_m0).1.le
      have h2' : E₀ ≤ e0_crt p₀.1.2.1 p₀.1.2.2.1 := (Finset.mem_Ico.mp he0_m0).1
      have h3' : N₀ ≤ n0_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2 := (Finset.mem_Ico.mp hn0_m0).1
      calc R_cur * E₀ * N₀ ≤ (p₀.1.1 * e0_crt p₀.1.2.1 p₀.1.2.2.1) * n0_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2 :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2') h3'
        _ ≤ max (l1p_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2) (l2p_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2) *
              n0_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2 := Nat.mul_le_mul_right _ hre0_le
        _ = max (l1p_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2 * n0_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2)
              (l2p_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2 * n0_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2) := by
            rcases le_total (l1p_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2) (l2p_crt p₀.1.2.2.2.1 p₀.1.2.2.2.2) with hle | hle
            · rw [max_eq_right hle, max_eq_right (Nat.mul_le_mul_right _ hle)]
            · rw [max_eq_left hle, max_eq_left (Nat.mul_le_mul_right _ hle)]
        _ = max p₀.1.2.2.2.1 p₀.1.2.2.2.2 := by
            rw [mul_comm _ (n0_crt _ _), mul_comm _ (n0_crt _ _), n0_mul_l1p, n0_mul_l2p]
    have hl1_hi : (p₀.1.2.2.2.1 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl1_m0).2).trans (Nat.floor_le (by positivity))
    have hl2_hi : (p₀.1.2.2.2.2 : ℝ) ≤ 2 * L := (Nat.cast_le.mpr (Finset.mem_Ioc.mp hl2_m0).2).trans (Nat.floor_le (by positivity))
    exact ((Nat.cast_le.mpr hmul_nat).trans (by rw [Nat.cast_max]; exact max_le hl1_hi hl2_hi)).trans_eq' (by push_cast; rfl)

  set r_raw := min (Real.log (R_cur : ℝ) / Real.log x) (k + l - q - e)
  set e0_raw := min (Real.log (E₀ : ℝ) / Real.log x) e
  set n0_raw := Real.log (N₀ : ℝ) / Real.log x
  set δ₂ := Real.log 2 / Real.log x
  have hδ2_nn : 0 ≤ δ₂ := div_nonneg (Real.log_nonneg (by norm_num)) hlx.le
  have hxδ2 : x ^ δ₂ = 2 := rpow_log_div hx1 (by norm_num)
  have hsum_raw : r_raw + e0_raw + n0_raw ≤ l + δ₂ := by
    have hlog_REN := Real.log_le_log (by positivity) hREN_le
    rw [Real.log_mul (by positivity) hN0_pos.ne', Real.log_mul hRpos.ne' hE0_pos.ne',
      Real.log_mul (by norm_num) hLpos.ne'] at hlog_REN
    have hdiv := div_le_div_of_nonneg_right hlog_REN hlx.le
    rw [add_div, add_div, add_div] at hdiv
    have h1 : r_raw ≤ Real.log (R_cur : ℝ) / Real.log x := min_le_left _ _
    have h2 : e0_raw ≤ Real.log (E₀ : ℝ) / Real.log x := min_le_left _ _
    dsimp only [n0_raw, l, δ₂]; linarith only [h1, h2, hdiv]
  obtain ⟨r, e0, n0, hr_nn, hr_le_raw, hraw_le_r, he0_nn, he0_le_raw, he0_raw_le, hn0_nn, hn0_le_raw, hn0_raw_le, hre0n0⟩ :=
    greedy_clamp_triple
      (le_min (div_nonneg (Real.log_nonneg (by exact_mod_cast C.hR1)) hlx.le) (by linarith only [hqe, R.hε_pos]))
      (le_min (div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k_e0 2 (by norm_num))) hlx.le) he_nn)
      (div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k_n0 2 (by norm_num))) hlx.le)
      hl_nn hδ2_nn hsum_raw
  have hr_hi : r ≤ k + l - q - e := hr_le_raw.trans (min_le_right _ _)
  have he0_hi : e0 ≤ e := he0_le_raw.trans (min_le_right _ _)
  have hn0_hi : n0 ≤ l := by linarith only [hr_nn, he0_nn, hre0n0]
  have hR_lo_x : x ^ r ≤ (R_cur : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (hr_le_raw.trans (min_le_left _ _))).trans_eq (rpow_log_div hx1 hRpos)
  have hR_hi_x : (R_cur : ℝ) ≤ 16 * (a.natAbs : ℝ) * x ^ r := by
    have h1 : (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * x ^ r_raw := by
      rcases le_total (Real.log (R_cur : ℝ) / Real.log x) (k + l - q - e) with hle | hgt
      · rw [show r_raw = Real.log (R_cur : ℝ) / Real.log x from min_eq_left hle, rpow_log_div hx1 hRpos]
        nlinarith only [ha1, hRpos]
      · rw [show r_raw = k + l - q - e from min_eq_right hgt]
        have hxpow : x ^ (k + l - q - e) = K * L / (Q * E) := by
          rw [Real.rpow_sub hxpos, Real.rpow_sub hxpos, Real.rpow_add hxpos,
            rpow_log_div hx1 hKpos, rpow_log_div hx1 hLpos, rpow_log_div hx1 C.Q_pos, rpow_log_div hx1 hEpos]; ring
        rw [hxpow]; exact C.hR_hi.trans_eq (by ring)
    have h2 : x ^ r_raw ≤ 2 * x ^ r := by
      calc x ^ r_raw ≤ x ^ (r + δ₂) := Real.rpow_le_rpow_of_exponent_le hx1.le hraw_le_r
        _ = x ^ r * x ^ δ₂ := Real.rpow_add hxpos r δ₂
        _ = 2 * x ^ r := by rw [hxδ2]; ring
    calc (R_cur : ℝ) ≤ 8 * (a.natAbs : ℝ) * x ^ r_raw := h1
      _ ≤ 8 * (a.natAbs : ℝ) * (2 * x ^ r) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 16 * (a.natAbs : ℝ) * x ^ r := by ring
  have hE0_lo_x : x ^ e0 ≤ (E₀ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (he0_le_raw.trans (min_le_left _ _))).trans_eq (rpow_log_div hx1 hE0_pos)
  have hE0_hi_x : (E₀ : ℝ) ≤ 4 * x ^ e0 := by
    have h1 : (E₀ : ℝ) ≤ 2 * x ^ e0_raw := by
      rcases le_total (Real.log (E₀ : ℝ) / Real.log x) e with hle | hgt
      · rw [show e0_raw = Real.log (E₀ : ℝ) / Real.log x from min_eq_left hle, rpow_log_div hx1 hE0_pos]
        linarith only [hE0_pos]
      · rw [show e0_raw = e from min_eq_right hgt, rpow_log_div hx1 hEpos]; exact hE0_le_2E
    have h2 : x ^ e0_raw ≤ 2 * x ^ e0 := by
      calc x ^ e0_raw ≤ x ^ (e0 + δ₂) := Real.rpow_le_rpow_of_exponent_le hx1.le he0_raw_le
        _ = x ^ e0 * x ^ δ₂ := Real.rpow_add hxpos e0 δ₂
        _ = 2 * x ^ e0 := by rw [hxδ2]; ring
    linarith only [h1, h2]
  have hN0_lo_x : x ^ n0 ≤ (N₀ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le hn0_le_raw).trans_eq (rpow_log_div hx1 hN0_pos)
  have hN0_hi_x : (N₀ : ℝ) ≤ 2 * x ^ n0 := by
    calc (N₀ : ℝ) = x ^ n0_raw := (rpow_log_div hx1 hN0_pos).symm
      _ ≤ x ^ (n0 + δ₂) := Real.rpow_le_rpow_of_exponent_le hx1.le hn0_raw_le
      _ = x ^ n0 * x ^ δ₂ := Real.rpow_add hxpos n0 δ₂
      _ = 2 * x ^ n0 := by rw [hxδ2]; ring

  have hS0_le : (S₀ : ℝ) ≤ 4 * (R_cur : ℝ) * (E₀ : ℝ) := by
    have h1 : S₀ ≤ p₀.2 := (Finset.mem_Ico.mp hS0_m).1
    have h2 : p₀.2 ≤ p₀.1.1 * e0_crt p₀.1.2.1 p₀.1.2.2.1 := Nat.le_of_dvd (Nat.mul_pos hr0 (e0_pos he1_0)) hS0_dvd
    have h3 : p₀.1.1 ≤ 2 * R_cur := (Finset.mem_Ioc.mp hr_m0).2
    have h4 : e0_crt p₀.1.2.1 p₀.1.2.2.1 ≤ 2 * E₀ := by have := (Finset.mem_Ico.mp he0_m0).2; rw [pow_succ'] at this; omega
    exact (Nat.cast_le.mpr ((h1.trans h2).trans (Nat.mul_le_mul h3 h4))).trans_eq (by push_cast; ring)
  set s := min (Real.log (S₀ : ℝ) / Real.log x) (r + e0)
  have hs_nn : 0 ≤ s := le_min (div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k_S 2 (by norm_num))) hlx.le) (by linarith only [hr_nn, he0_nn])
  have hs_hi : s ≤ r + e0 := min_le_right _ _
  have hS0_lo_x : x ^ s ≤ (S₀ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hx1.le (min_le_left _ _)).trans_eq (rpow_log_div hx1 hS0_pos)
  have hS0_hi_x : (S₀ : ℝ) ≤ 256 * (a.natAbs : ℝ) * x ^ s := by
    rcases le_total (Real.log (S₀ : ℝ) / Real.log x) (r + e0) with hle | hgt
    · rw [show s = Real.log (S₀ : ℝ) / Real.log x from min_eq_left hle, rpow_log_div hx1 hS0_pos]
      nlinarith only [ha1, hS0_pos]
    · rw [show s = r + e0 from min_eq_right hgt, Real.rpow_add hxpos]
      calc (S₀ : ℝ) ≤ 4 * (R_cur : ℝ) * (E₀ : ℝ) := hS0_le
        _ ≤ 4 * (16 * (a.natAbs : ℝ) * x ^ r) * (4 * x ^ e0) := by gcongr
        _ = 256 * (a.natAbs : ℝ) * (x ^ r * x ^ e0) := by ring

  set l_uv := (e - e0) + (l - n0)
  have hLuv_hi_x : L_uv ≤ x ^ l_uv := by
    have h1 : 1 ≤ x ^ l_uv := Real.one_le_rpow hx1.le (by dsimp only [l_uv]; linarith only [he0_hi, hn0_hi])
    have h2 : (E / (E₀ : ℝ)) * (L / (N₀ : ℝ)) ≤ x ^ l_uv := by
      dsimp only [l_uv]; rw [Real.rpow_add hxpos, Real.rpow_sub hxpos, Real.rpow_sub hxpos,
        rpow_log_div hx1 hEpos, rpow_log_div hx1 hLpos]
      exact mul_le_mul (div_le_div_of_nonneg_left hEpos.le (Real.rpow_pos_of_pos hxpos e0) hE0_lo_x)
        (div_le_div_of_nonneg_left hLpos.le (Real.rpow_pos_of_pos hxpos n0) hN0_lo_x) (by positivity) (by positivity)
    exact max_le h1 h2
  have hLuv_lo_x : (1 / 8 : ℝ) * x ^ l_uv ≤ L_uv := by
    refine le_trans ?_ (le_max_right 1 _)
    dsimp only [l_uv]; rw [Real.rpow_add hxpos, Real.rpow_sub hxpos, Real.rpow_sub hxpos,
      rpow_log_div hx1 hEpos, rpow_log_div hx1 hLpos]
    have h1 : E / (4 * x ^ e0) ≤ E / (E₀ : ℝ) := div_le_div_of_nonneg_left hEpos.le hE0_pos hE0_hi_x
    have h2 : L / (2 * x ^ n0) ≤ L / (N₀ : ℝ) := div_le_div_of_nonneg_left hLpos.le hN0_pos hN0_hi_x
    calc (1 / 8 : ℝ) * ((E / x ^ e0) * (L / x ^ n0))
        = (E / (4 * x ^ e0)) * (L / (2 * x ^ n0)) := by ring
      _ ≤ (E / (E₀ : ℝ)) * (L / (N₀ : ℝ)) := mul_le_mul h1 h2 (by positivity) (by positivity)

  have hxh_eq : x ^ h = 64 * (a.natAbs : ℝ) * (H_cur : ℝ) := rpow_log_div hx1 (by positivity)
  have hPm_hi_all : P_m ≤ x ^ (h + l_uv) := by
    rw [Real.rpow_add hxpos, hxh_eq]
    have h16 : 16 * (H_cur : ℝ) ≤ 64 * (a.natAbs : ℝ) * (H_cur : ℝ) := by nlinarith only [ha1, hH1R]
    exact hPm_act.trans (mul_le_mul h16 hLuv_hi_x (zero_le_one.trans (le_max_left _ _)) (by positivity))
  set pm := min (max 0 (Real.log P_m / Real.log x)) (h + l_uv)
  have hpm_nn : 0 ≤ pm := le_min (le_max_left _ _) (by dsimp only [l_uv]; linarith only [R.hh_nn, he0_hi, hn0_hi])
  have hpm_hi : pm ≤ h + (e - e0) + (l - n0) := (min_le_right _ _).trans_eq (by dsimp only [l_uv]; ring)
  have hPm_lo_x : (3 / 4 : ℝ) * x ^ pm ≤ P_m := by
    rcases le_total 1 P_m with hge1 | hlt1
    · have hlog_nn : 0 ≤ Real.log P_m / Real.log x := div_nonneg (Real.log_nonneg hge1) hlx.le
      have h1 : x ^ pm ≤ P_m :=
        (Real.rpow_le_rpow_of_exponent_le hx1.le ((min_le_left _ _).trans_eq (max_eq_right hlog_nn))).trans_eq
          (rpow_log_div hx1 hPm_pos)
      linarith only [h1, Real.rpow_pos_of_pos hxpos pm]
    · have hlog_np : Real.log P_m / Real.log x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hPm_pos.le hlt1) hlx.le
      have hpm0 : pm = 0 := le_antisymm ((min_le_left _ _).trans_eq (max_eq_left hlog_np)) hpm_nn
      rw [hpm0, Real.rpow_zero, mul_one]; exact hPm_ge
  have hPm_hi_x : P_m ≤ x ^ pm := by
    rcases le_total (max 0 (Real.log P_m / Real.log x)) (h + l_uv) with hle | hgt
    · rw [show pm = max 0 (Real.log P_m / Real.log x) from min_eq_left hle]
      exact (rpow_log_div hx1 hPm_pos).symm.trans_le (Real.rpow_le_rpow_of_exponent_le hx1.le (le_max_right _ _))
    · rw [show pm = h + l_uv from min_eq_right hgt]; exact hPm_hi_all

  set p := Real.log P_l / Real.log x
  have hp_nn : 0 ≤ p := div_nonneg (Real.log_nonneg hPl1) hlx.le
  have hPl_eq : x ^ p = P_l := rpow_log_div hx1 hPl_pos
  have hp_hi : p ≤ (r + 2 * e - e0) + l + ε / 1000 := by
    have hPl_ub : P_l ≤ x ^ ((r + 2 * e - e0) + l + ε / 1000) := by
      set M_cut := 40 * (R_cur : ℝ) * E ^ 2 / (E₀ : ℝ) * L * x ^ (ε / 2000)
      have hM_ge1 : 1 ≤ M_cut := by
        have hxe : 1 ≤ x ^ (ε / 2000) := Real.one_le_rpow hx1.le (by linarith only [C.hε])
        have hRL : 1 ≤ (R_cur : ℝ) * (L * x ^ (ε / 2000)) :=
          one_le_mul_of_one_le_of_one_le (by exact_mod_cast C.hR1) (one_le_mul_of_one_le_of_one_le C.L1 hxe)
        have hE1 := C.E1
        dsimp only [M_cut]; rw [mul_assoc, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hE0_pos]
        have h40 : 2 * E ≤ 40 * E ^ 2 := by nlinarith only [hE1]
        calc 1 * (E₀ : ℝ) ≤ 2 * E := by linarith only [hE0_le_2E]
          _ ≤ 40 * E ^ 2 := h40
          _ ≤ (40 * E ^ 2) * ((R_cur : ℝ) * (L * x ^ (ε / 2000))) := le_mul_of_one_le_right (by positivity) hRL
          _ = 40 * ((R_cur : ℝ) * E ^ 2) * (L * x ^ (ε / 2000)) := by ring
      have hfl0 : ⌊M_cut⌋₊ ≠ 0 :=
        Nat.pos_iff_ne_zero.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_floor (by exact_mod_cast hM_ge1)))
      have hk1 : 2 ^ k_l ≤ 2 * ⌊M_cut⌋₊ := by
        have h1 : 2 ^ k_l ≤ 2 ^ (Nat.log 2 ⌊M_cut⌋₊ + 1) := Nat.pow_le_pow_right (by norm_num) hkl
        have h2 := Nat.pow_log_le_self 2 hfl0; rw [pow_succ'] at h1; omega
      have hfl_le : (⌊M_cut⌋₊ : ℝ) ≤ M_cut := Nat.floor_le (zero_le_one.trans hM_ge1)
      have hpow : ((2 ^ k_l : ℕ) : ℝ) ≤ 2 * M_cut :=
        (Nat.cast_le.mpr hk1).trans (by push_cast; linarith only [hfl_le])
      have hxa : 2560 * (a.natAbs : ℝ) ≤ x ^ (ε / 2000) := by
        have h1 : 2560 * (a.natAbs : ℝ) ≤ 10000 * (a.natAbs : ℝ) * max 1 (1 / c₁) := by
          have hm1 : (1 : ℝ) ≤ max 1 (1 / c₁) := le_max_left _ _
          have ha_nn : (0 : ℝ) ≤ (a.natAbs : ℝ) := Nat.cast_nonneg _
          nlinarith only [hm1, ha_nn]
        exact h1.trans C.hx_a
      calc P_l ≤ 2 * ((2 ^ k_l : ℕ) : ℝ) := lScale_le k_l
        _ ≤ 4 * M_cut := by linarith only [hpow]
        _ = 160 * (R_cur : ℝ) * E ^ 2 / (E₀ : ℝ) * L * x ^ (ε / 2000) := by dsimp only [M_cut]; ring
        _ ≤ 160 * (16 * (a.natAbs : ℝ) * x ^ r) * E ^ 2 / x ^ e0 * L * x ^ (ε / 2000) := by gcongr
        _ = (2560 * (a.natAbs : ℝ)) * (x ^ r * (x ^ e) ^ 2 / x ^ e0 * x ^ l * x ^ (ε / 2000)) := by
            rw [rpow_log_div hx1 hEpos, rpow_log_div hx1 hLpos]; ring
        _ ≤ x ^ (ε / 2000) * (x ^ r * (x ^ e) ^ 2 / x ^ e0 * x ^ l * x ^ (ε / 2000)) := by gcongr
        _ = x ^ ((r + 2 * e - e0) + l + ε / 1000) := by
            rw [show (x ^ e) ^ 2 = x ^ (2 * e) by rw [← Real.rpow_natCast (x ^ e) 2, ← Real.rpow_mul hxpos.le]; push_cast; ring,
              ← Real.rpow_add hxpos, ← Real.rpow_sub hxpos, ← Real.rpow_add hxpos, ← Real.rpow_add hxpos,
              ← Real.rpow_add hxpos]
            congr 1; ring
    have h1 := Real.log_le_log hPl_pos hPl_ub
    rw [Real.log_rpow hxpos] at h1
    exact (div_le_iff₀ hlx).mpr h1
  exact ⟨r, e0, n0, s, pm, p, hr_nn, hr_hi, hR_lo_x, hR_hi_x, he0_nn, he0_hi, hE0_lo_x, hE0_hi_x,
    hn0_nn, hn0_hi, hN0_lo_x, hN0_hi_x, hre0n0, hs_nn, hs_hi, hS0_lo_x, hS0_hi_x,
    hLuv_lo_x, hLuv_hi_x, hpm_nn, hpm_hi, hPm_lo_x, hPm_hi_x, hp_nn, hp_hi, hPl_eq⟩


end
end Conjectures.Goldbach.Maynard11over21.TripleRoughBFISpectralNe
