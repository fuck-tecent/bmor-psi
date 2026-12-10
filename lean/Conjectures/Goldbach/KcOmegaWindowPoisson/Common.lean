import Mathlib
import Conjectures.Goldbach.MoebiusShiftedPrimesLargeShift
import Conjectures.Goldbach.KcOmegaTargetModmV2.PrincipalMuPhiRough
import Conjectures.Goldbach.KcOmegaEulerValue

namespace KcOmegaWindowPoisson

open Real Filter Finset Topology ArithmeticFunction
open scoped BigOperators Classical

noncomputable section

/-! ### 1. Core arithmetic definitions matching the frozen statement -/

/-- Twin-prime constant matching the frozen statement. -/
def C2 : ℝ := KcOmegaTargetModmV2.PrincipalMuPhi.C2

/-- Singular series factor from `PrincipalMuPhi`. -/
def S0 (K : ℕ) : ℝ := KcOmegaTargetModmV2.PrincipalMuPhi.S0 K

/-- Multiplicative odd-prime weight `rho`. -/
def rho (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Singular series `Sb b` matching the frozen statement. -/
def Sb (b : ℤ) : ℝ :=
  2 * C2 * ∏ p ∈ (Int.natAbs b).primeFactors.filter (fun p => 2 < p), ((p : ℝ) - 1) / ((p : ℝ) - 2)

/-- Parity shift `varpi b` matching the frozen statement. -/
def varpi (b : ℤ) : ℕ :=
  if Even b then 0 else 1

/-- Parity- and coprimality-filtered weight `rfun b` matching `KcOmegaSelbergDelange`. -/
def rfun (b : ℤ) (d : ℕ) : ℝ :=
  if Nat.Coprime d (Int.natAbs b) ∧ Even (b * (d : ℤ)) then rho d else 0

/-- Squarefree-filtered weight `rflat b` matching `KcOmegaSelbergDelange`. -/
def rflat (b : ℤ) (d : ℕ) : ℝ :=
  (if Squarefree d then 1 else 0) * rfun b d

/-- Unified integer weight for `flat = false` (`rfun`) and `flat = true` (`rflat`). -/
def rWeight (flat : Bool) (b : ℤ) (d : ℕ) : ℝ :=
  if flat then rflat b d else rfun b d

/-- Signed shift `n ↦ |n - b|` as a natural number. -/
def shiftNat (b : ℤ) (n : ℕ) : ℕ :=
  Int.natAbs ((n : ℤ) - b)

/-- Image of the dyadic interval `(x, 2x]` under `n ↦ |n - b|` (for `b.natAbs < x`). -/
def shiftIoc (b : ℤ) (x : ℕ) : Finset ℕ :=
  Finset.Ioc (shiftNat b x) (shiftNat b (2 * x))

/-- Shifted prime counting function `pib b j x`. -/
def pib (b : ℤ) (j x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter
    (fun p => Nat.Prime p ∧ ArithmeticFunction.cardFactors (shiftNat b p) = j)).card

/-- Squarefree shifted prime counting function `pibb b j x`. -/
def pibb (b : ℤ) (j x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter
    (fun p => Nat.Prime p ∧ Squarefree (shiftNat b p) ∧ (shiftNat b p).primeFactors.card = j)).card

/-- Prime counting function `pi x`. -/
def pi (x : ℕ) : ℕ :=
  ((Finset.range (x + 1)).filter Nat.Prime).card

/-- Euler constant `c(b)` for the squarefree branch. -/
def flatConst (b : ℤ) : ℝ :=
  ∏' p : ℕ, if Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b) then 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1

/-- Unified 1-bounded multiplicative weight on the unit disc `‖z‖ ≤ 1`. -/
def multWeight (flat : Bool) (z : ℂ) (m : ℕ) : ℂ :=
  if flat then
    if Squarefree m then z ^ ArithmeticFunction.cardFactors m else 0
  else
    z ^ ArithmeticFunction.cardFactors m

/-- Complex typical-pattern weight `F_J` for arbitrary shift `h` and `flat : Bool`. -/
def F_J (flat : Bool) (x h k : ℕ) (J : Finset ℕ) (z_c : ℂ) (u : ℕ) : ℂ :=
  multWeight flat z_c u * (GoldbachTypeI.q1f x h k J u : ℂ)

/-! ### 2. Positivity, `S0` factorization, and `flatConst` convergence -/

lemma C2_pos : 0 < C2 :=
  KcOmegaTargetModmV2.PrincipalMuPhiRough.C2_pos

lemma rho_nonneg (d : ℕ) : 0 ≤ rho d := by
  unfold rho
  refine Finset.prod_nonneg fun p hp => ?_
  have hgt : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)

lemma rho_pos (d : ℕ) : 0 < rho d := by
  unfold rho
  refine Finset.prod_pos fun p hp => ?_
  have hgt : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_pos (by linarith) (by linarith)

lemma Sb_eq_two_C2_rho (b : ℤ) : Sb b = 2 * C2 * rho (Int.natAbs b) := rfl

lemma Sb_pos (b : ℤ) : 0 < Sb b := by
  rw [Sb_eq_two_C2_rho]
  have hC2 := C2_pos
  have hr := rho_pos (Int.natAbs b)
  positivity

lemma rfun_nonneg (b : ℤ) (d : ℕ) : 0 ≤ rfun b d := by
  unfold rfun
  split_ifs
  · exact rho_nonneg d
  · exact le_rfl

lemma rflat_nonneg (b : ℤ) (d : ℕ) : 0 ≤ rflat b d := by
  unfold rflat
  refine mul_nonneg ?_ (rfun_nonneg b d)
  split_ifs <;> norm_num

lemma rWeight_nonneg (flat : Bool) (b : ℤ) (d : ℕ) : 0 ≤ rWeight flat b d := by
  unfold rWeight
  cases flat
  · exact rfun_nonneg b d
  · exact rflat_nonneg b d

lemma S0_nonneg (K : ℕ) : 0 ≤ S0 K := by
  unfold S0 KcOmegaTargetModmV2.PrincipalMuPhi.S0
  refine mul_nonneg (mul_nonneg (by norm_num) C2_pos.le) (Finset.prod_nonneg fun p hp => ?_)
  have hgt : (2 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact div_nonneg (by linarith) (by linarith)

lemma rho_mul_of_coprime {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0) (hcop : Nat.Coprime a c) :
    rho (a * c) = rho a * rho c := by
  unfold rho
  have hdisj : Disjoint (a.primeFactors.filter (fun p => 2 < p)) (c.primeFactors.filter (fun p => 2 < p)) := by
    rw [Finset.disjoint_left]
    intro p hpa hpc
    have hpr := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpa).1
    have hda := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpa).1
    have hdc := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hpc).1
    have hd1 : p ∣ Nat.gcd a c := Nat.dvd_gcd hda hdc
    rw [hcop.gcd_eq_one] at hd1
    exact hpr.not_dvd_one hd1
  rw [Nat.primeFactors_mul ha hc, Finset.filter_union, Finset.prod_union hdisj]

lemma S0_mul_eq_Sb_mul_rho {b : ℤ} (hb : b ≠ 0) {m : ℕ} (hm : m ≠ 0)
    (hcop : Nat.Coprime m (Int.natAbs b)) :
    S0 (Int.natAbs b * m) = Sb b * rho m := by
  unfold S0 KcOmegaTargetModmV2.PrincipalMuPhi.S0 Sb C2 rho
  have hb0 : Int.natAbs b ≠ 0 := Int.natAbs_ne_zero.mpr hb
  have hrm := rho_mul_of_coprime hb0 hm hcop.symm
  unfold rho at hrm
  rw [hrm]
  ring

lemma S0_filter_mul_multWeight_eq {b : ℤ} (hb : b ≠ 0) (flat : Bool) (z_c : ℂ) {m : ℕ} (hm : m ≠ 0) :
    (if Nat.Coprime m (Int.natAbs b) ∧ Even (b * (m : ℤ)) then (S0 (Int.natAbs b * m) : ℂ) else 0) *
      multWeight flat z_c m =
      (Sb b : ℂ) * (rWeight flat b m : ℂ) * z_c ^ ArithmeticFunction.cardFactors m := by
  by_cases hcond : Nat.Coprime m (Int.natAbs b) ∧ Even (b * (m : ℤ))
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), S0_mul_eq_Sb_mul_rho hb hm hcond.1]
    unfold rWeight rflat rfun multWeight
    cases flat
    · simp [hcond]
    · by_cases hsq : Squarefree m
      · simp [hcond, hsq]
      · simp [hcond, hsq]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), zero_mul]
    unfold rWeight rflat rfun
    cases flat <;> simp [hcond]

lemma flatConst_props (b : ℤ) :
    0 < flatConst b ∧ flatConst b ≤ 1 ∧
      Filter.Tendsto
        (fun y : ℕ =>
          ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)),
            ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))))
        Filter.atTop (nhds (flatConst b)) := by
  let term : ℕ → ℝ := fun p =>
    if Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b) then 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) else 1
  have hterm_pos : ∀ p : ℕ, 0 < term p := fun p => by
    dsimp only [term]
    split_ifs with h
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.1.two_le
      have hden : (2 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hdiv : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hden
      linarith
    · norm_num
  have hterm_le1 : ∀ p : ℕ, term p ≤ 1 := fun p => by
    dsimp only [term]
    split_ifs with h
    · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.1.two_le
      have hnn : 0 ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := div_nonneg zero_le_one (by nlinarith)
      linarith
    · exact le_rfl
  have hsumm : Summable (fun p : ℕ => Real.log (term p)) := by
    have h1 : Summable (fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    refine Summable.of_norm_bounded_eventually (h1.mul_left 8) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 2] with p hp2
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (hterm_pos p).le (hterm_le1 p))]
    dsimp only [term]
    split_ifs with h
    · have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      have hden_ge : (2 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
      have hv_pos : 0 < 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden_ge
        linarith
      have hlog := Real.one_sub_inv_le_log_of_pos hv_pos
      have hinv : (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))⁻¹ - 1 ≤ 8 * (1 / (p : ℝ) ^ 2) := by
        have hv_ge : (1 / 2 : ℝ) ≤ 1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          have := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden_ge
          linarith
        have hsub : (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1)))⁻¹ - 1 =
            (1 / ((p : ℝ) * ((p : ℝ) - 1))) / (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          set t : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 1))
          have h1t : 1 - t ≠ 0 := hv_pos.ne'
          field_simp [h1t]
          ring
        rw [hsub, div_le_iff₀ hv_pos]
        have hstep1 : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 2 / (p : ℝ) ^ 2 := by
          rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
          nlinarith
        have hstep2 : 2 / (p : ℝ) ^ 2 ≤ 8 * (1 / (p : ℝ) ^ 2) * (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
          have hnn : 0 ≤ 1 / (p : ℝ) ^ 2 := by positivity
          have : 2 / (p : ℝ) ^ 2 = 2 * (1 / (p : ℝ) ^ 2) := by ring
          nlinarith
        exact hstep1.trans hstep2
      linarith
    · simp only [Real.log_one, neg_zero]
      positivity
  have hhasProd : HasProd term (Real.exp (∑' p : ℕ, Real.log (term p))) := by
    have h := hsumm.hasSum.rexp
    have heq : (Real.exp ∘ fun p : ℕ => Real.log (term p)) = term := by
      ext p; exact Real.exp_log (hterm_pos p)
    rwa [heq] at h
  have hfc_eq : flatConst b = Real.exp (∑' p : ℕ, Real.log (term p)) := hhasProd.tprod_eq
  have hfc_pos : 0 < flatConst b := by rw [hfc_eq]; exact Real.exp_pos _
  have hfc_le1 : flatConst b ≤ 1 := by
    rw [hfc_eq]
    have hsum_le0 : (∑' p : ℕ, Real.log (term p)) ≤ 0 := by
      have hle : ∀ p : ℕ, Real.log (term p) ≤ 0 := fun p => Real.log_nonpos (hterm_pos p).le (hterm_le1 p)
      exact tsum_nonpos hle
    exact (Real.exp_le_exp.mpr hsum_le0).trans_eq Real.exp_zero
  have hlim_sum : Filter.Tendsto (fun y : ℕ => ∑ p ∈ Finset.range y, Real.log (term p))
      Filter.atTop (nhds (∑' p : ℕ, Real.log (term p))) :=
    hsumm.hasSum.tendsto_sum_nat
  have hlim_prod : Filter.Tendsto (fun y : ℕ => ∏ p ∈ Finset.range y, term p)
      Filter.atTop (nhds (flatConst b)) := by
    rw [hfc_eq]
    have h := (Real.continuous_exp.tendsto _).comp hlim_sum
    refine h.congr fun y => ?_
    dsimp only [Function.comp_apply]
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun p _ => Real.exp_log (hterm_pos p)
  have hfilt_eq : ∀ y : ℕ,
      (∏ p ∈ Finset.range y, term p) =
        ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)),
          ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))) := fun y => by
    dsimp only [term]
    rw [Finset.prod_filter]
  simp_rw [hfilt_eq] at hlim_prod
  exact ⟨hfc_pos, hfc_le1, hlim_prod⟩

lemma flatConst_pos (b : ℤ) : 0 < flatConst b := (flatConst_props b).1

lemma flatConst_le_one (b : ℤ) : flatConst b ≤ 1 := (flatConst_props b).2.1

lemma flatConst_tendsto (b : ℤ) :
    Filter.Tendsto
      (fun y : ℕ =>
        ∏ p ∈ (Finset.range y).filter (fun p => Nat.Prime p ∧ ¬ ((p : ℤ) ∣ b)),
          ((1 : ℝ) - 1 / ((p : ℝ) * ((p : ℝ) - 1))))
      Filter.atTop (nhds (flatConst b)) := (flatConst_props b).2.2

/-! ### 3. Signed shift arithmetic lemmas -/

lemma shiftNat_of_neg {b : ℤ} (hb : b < 0) (n : ℕ) :
    shiftNat b n = n + Int.natAbs b := by
  unfold shiftNat
  have h1 : (n : ℤ) - b = ((n + Int.natAbs b : ℕ) : ℤ) := by omega
  rw [h1, Int.natAbs_natCast]

lemma shiftNat_of_pos {b : ℤ} (hb : 0 < b) {n : ℕ} (hn : Int.natAbs b ≤ n) :
    shiftNat b n = n - Int.natAbs b := by
  unfold shiftNat
  have h1 : (n : ℤ) - b = ((n - Int.natAbs b : ℕ) : ℤ) := by omega
  rw [h1, Int.natAbs_natCast]

lemma shiftNat_cast_of_gt {b : ℤ} {n : ℕ} (hn : Int.natAbs b ≤ n) :
    (shiftNat b n : ℤ) = (n : ℤ) - b := by
  unfold shiftNat
  have hnn : 0 ≤ (n : ℤ) - b := by omega
  exact Int.natAbs_of_nonneg hnn

lemma shiftNat_pos_of_gt {b : ℤ} {n : ℕ} (hn : Int.natAbs b < n) :
    1 ≤ shiftNat b n := by
  have h := shiftNat_cast_of_gt (le_of_lt hn)
  omega

lemma shiftNat_le_add {b : ℤ} (n : ℕ) :
    shiftNat b n ≤ n + Int.natAbs b := by
  unfold shiftNat
  omega

lemma shiftNat_coprime_iff {b : ℤ} {n : ℕ} (hn : Int.natAbs b ≤ n) :
    Nat.Coprime (shiftNat b n) (Int.natAbs b) ↔ Nat.Coprime n (Int.natAbs b) := by
  rcases lt_trichotomy b 0 with hneg | rfl | hpos
  · rw [shiftNat_of_neg hneg n, Nat.coprime_comm, Nat.coprime_add_self_right, Nat.coprime_comm]
  · simp [shiftNat]
  · rw [shiftNat_of_pos hpos hn]
    have heq : n = (n - Int.natAbs b) + Int.natAbs b := (Nat.sub_add_cancel hn).symm
    conv_rhs => rw [heq, Nat.coprime_comm, Nat.coprime_add_self_right, Nat.coprime_comm]

lemma shiftNat_even_mul_of_odd {b : ℤ} {n : ℕ} (hn : Int.natAbs b ≤ n) (hodd : Odd n) :
    Even (b * (shiftNat b n : ℤ)) := by
  rw [shiftNat_cast_of_gt hn]
  rcases hodd with ⟨k, rfl⟩
  by_cases hbe : Even b
  · rcases hbe with ⟨t, rfl⟩
    exact ⟨t * ((2 * k + 1 : ℕ) - (t + t)), by push_cast; ring⟩
  · rw [Int.not_even_iff_odd] at hbe
    rcases hbe with ⟨t, rfl⟩
    exact ⟨(2 * t + 1) * ((k : ℤ) - t), by push_cast; ring⟩

lemma shiftNat_inv_of_gt {b : ℤ} {n : ℕ} (hn : Int.natAbs b < n) :
    shiftNat (-b) (shiftNat b n) = n := by
  have h1 : (shiftNat b n : ℤ) = (n : ℤ) - b := shiftNat_cast_of_gt (le_of_lt hn)
  unfold shiftNat
  rw [show (Int.natAbs ((n : ℤ) - b) : ℤ) = (n : ℤ) - b from h1]
  have h2 : (n : ℤ) - b - -b = (n : ℤ) := by ring
  rw [h2, Int.natAbs_natCast]

lemma shiftNat_mem_shiftIoc_iff {b : ℤ} {x n : ℕ} (hx : Int.natAbs b < x) (hn : n ∈ Finset.Ioc x (2 * x)) :
    shiftNat b n ∈ shiftIoc b x := by
  have hnI := Finset.mem_Ioc.mp hn
  unfold shiftIoc
  rw [Finset.mem_Ioc]
  have h1 := shiftNat_cast_of_gt (b := b) (n := x) (by omega)
  have h2 := shiftNat_cast_of_gt (b := b) (n := 2 * x) (by omega)
  have h3 := shiftNat_cast_of_gt (b := b) (n := n) (by omega)
  omega

lemma shiftNat_sum_Ioc {β : Type*} [AddCommMonoid β] {b : ℤ} {x : ℕ} (hx : Int.natAbs b < x)
    (f : ℕ → β) :
    (∑ n ∈ Finset.Ioc x (2 * x), f (shiftNat b n)) = ∑ m ∈ shiftIoc b x, f m := by
  refine Finset.sum_bij (fun n _ => shiftNat b n) (fun n hn => shiftNat_mem_shiftIoc_iff hx hn)
    (fun n1 hn1 n2 hn2 heq => ?_) (fun m hm => ?_) (fun _ _ => rfl)
  · have h1 := shiftNat_cast_of_gt (b := b) (n := n1) (by have := (Finset.mem_Ioc.mp hn1).1; omega)
    have h2 := shiftNat_cast_of_gt (b := b) (n := n2) (by have := (Finset.mem_Ioc.mp hn2).1; omega)
    omega
  · unfold shiftIoc at hm
    rw [Finset.mem_Ioc] at hm
    have hx1 := shiftNat_cast_of_gt (b := b) (n := x) (by omega)
    have hx2 := shiftNat_cast_of_gt (b := b) (n := 2 * x) (by omega)
    refine ⟨Int.toNat ((m : ℤ) + b), ?_, ?_⟩
    · rw [Finset.mem_Ioc]; omega
    · have hnn : 0 ≤ (m : ℤ) + b := by omega
      have hcast : (Int.toNat ((m : ℤ) + b) : ℤ) = (m : ℤ) + b := Int.toNat_of_nonneg hnn
      unfold shiftNat
      rw [hcast, add_sub_cancel_right, Int.natAbs_natCast]

lemma shiftIoc_eq_Ioc_add {b : ℤ} (hb : b < 0) (x : ℕ) :
    shiftIoc b x = Finset.Ioc (x + Int.natAbs b) (2 * x + Int.natAbs b) := by
  unfold shiftIoc
  rw [shiftNat_of_neg hb x, shiftNat_of_neg hb (2 * x)]

lemma shiftIoc_eq_Ioc_sub {b : ℤ} (hb : 0 < b) {x : ℕ} (hx : Int.natAbs b ≤ x) :
    shiftIoc b x = Finset.Ioc (x - Int.natAbs b) (2 * x - Int.natAbs b) := by
  unfold shiftIoc
  rw [shiftNat_of_pos hb hx, shiftNat_of_pos hb (by omega)]

/-! ### 4. Multiplicative weight and typical-pattern properties -/

lemma cardFactors_eq_primeFactors_card_of_sqf {n : ℕ} (hsq : Squarefree n) :
    ArithmeticFunction.cardFactors n = n.primeFactors.card := by
  rw [ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]
  have hone : ∀ q ∈ n.primeFactors, n.factorization q = 1 := fun q hq => by
    have hq_pr := Nat.prime_of_mem_primeFactors hq
    have hge1 : 1 ≤ n.factorization q :=
      Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
    have hle1 : n.factorization q ≤ 1 := by
      by_contra hgt
      have h2dvd : q * q ∣ n := by
        rw [← sq]
        exact dvd_trans (pow_dvd_pow q (by omega)) (Nat.ordProj_dvd n q)
      have h1 := Nat.isUnit_iff.mp (hsq q h2dvd)
      have h2 := hq_pr.two_le
      omega
    omega
  rw [Finset.sum_congr rfl hone, Finset.sum_const, smul_eq_mul, mul_one]

lemma norm_multWeight_le_one {flat : Bool} {z : ℂ} (hz : ‖z‖ ≤ 1) (m : ℕ) :
    ‖multWeight flat z m‖ ≤ 1 := by
  unfold multWeight
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte, norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
  · simp only [↓reduceIte]
    split_ifs
    · rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz
    · simp

lemma multWeight_mul_of_coprime {flat : Bool} (z : ℂ) {a c : ℕ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hcop : Nat.Coprime a c) :
    multWeight flat z (a * c) = multWeight flat z a * multWeight flat z c := by
  unfold multWeight
  cases flat
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [ArithmeticFunction.cardFactors_mul ha hc, pow_add]
  · simp only [↓reduceIte, Nat.squarefree_mul hcop, ArithmeticFunction.cardFactors_mul ha hc, pow_add]
    by_cases hsa : Squarefree a <;> by_cases hsc : Squarefree c <;> simp [hsa, hsc]

lemma norm_F_J_le_one {flat : Bool} {x h k : ℕ} {J : Finset ℕ} {z_c : ℂ} (hz : ‖z_c‖ ≤ 1) (u : ℕ) :
    ‖F_J flat x h k J z_c u‖ ≤ 1 := by
  unfold F_J GoldbachTypeI.q1f
  rw [norm_mul]
  have hw := norm_multWeight_le_one (flat := flat) hz u
  split_ifs
  · simpa using hw
  · simp

lemma sum_q1f_eq_indicator (x h k u : ℕ) :
    (∑ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
      GoldbachTypeI.q1f x h k J u) =
    if GoldbachTypeI.qhl x h k u then 1 else 0 :=
  (GoldbachTypeI.ql3 x h k u).symm

lemma sum_F_J_eq_typical (flat : Bool) (x h k : ℕ) (z_c : ℂ) (u : ℕ) :
    (∑ J ∈ (Finset.range (GoldbachTypeI.q6j x)).powersetCard (3 * k),
      F_J flat x h k J z_c u) =
    if GoldbachTypeI.qhl x h k u then multWeight flat z_c u else 0 := by
  unfold F_J
  rw [← Finset.mul_sum, ← Complex.ofReal_sum, sum_q1f_eq_indicator x h k u]
  split_ifs <;> simp

/-! ### 5. Complex Vaughan rough-sieved decomposition for arbitrary shift `h ≥ 1` -/

/-- Vaughan Type I first sum `T1` on `(x, 2x]` with rough-sieve cutoff `Z = q1n x`, `h`, and `U = q6k (1/2) x`. -/
def vaughanT1 (x h : ℕ) (W : ℕ → ℂ) : ℂ :=
  let U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
  let Z : ℕ := GoldbachTypeI.q1n x
  ∑ d ∈ Finset.Icc 1 U,
    (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d : ℝ) : ℂ) *
      ∑ c ∈ Finset.Ioc (x / d) (2 * x / d),
        ((Real.log (c : ℝ) * GoldbachVaughan.q07 Z h c : ℝ) : ℂ) * W (d * c)

/-- Vaughan Type I second sum `T2` on `(x, 2x]` with `U = V = q6k (1/2) x`. -/
def vaughanT2 (x h : ℕ) (W : ℕ → ℂ) : ℂ :=
  let U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
  let Z : ℕ := GoldbachTypeI.q1n x
  ∑ d ∈ Finset.Icc 1 U, ∑ l ∈ Finset.Icc 1 U,
    (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d *
      ArithmeticFunction.vonMangoldt l * GoldbachVaughan.q07 Z h l : ℝ) : ℂ) *
      ∑ c ∈ Finset.Ioc (x / (d * l)) (2 * x / (d * l)),
        (GoldbachVaughan.q07 Z h c : ℂ) * W (d * l * c)

/-- Vaughan Type II bilinear sum on `(x, 2x]` with `U = V = q6k (1/2) x`. -/
def vaughanTypeII (x h : ℕ) (W : ℕ → ℂ) : ℂ :=
  let U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
  let Z : ℕ := GoldbachTypeI.q1n x
  ∑ d ∈ Finset.Ioc U (2 * x), ∑ r ∈ Finset.Ioc U (2 * x),
    if x < d * r ∧ d * r ≤ 2 * x then
      (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d : ℝ) : ℂ) *
      ((GoldbachVaughan.q5i U r * GoldbachVaughan.q07 Z h r : ℝ) : ℂ) * W (d * r)
    else 0

lemma q6k_half_le_self {x : ℕ} (hx : 1 ≤ x) :
    GoldbachVaughan.q6k (1 / 2 : ℝ) x ≤ x := by
  unfold GoldbachVaughan.q6k GoldbachTypeI.q0z
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hle : (x : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 10) ≤ (x : ℝ) := by
    calc (x : ℝ) ^ ((1 - (1 / 2 : ℝ)) / 10)
        ≤ (x : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = (x : ℝ) := Real.rpow_one (x : ℝ)
  exact Nat.floor_le_of_le hle

lemma norm_sum_vonMangoldt_sub_rough_le {x h : ℕ} (hx : 16 ≤ x) (hh1 : 1 ≤ h) (hh2 : h ≤ x ^ 2)
    (W : ℕ → ℂ) (hW : ∀ n, ‖W n‖ ≤ 1) :
    ‖(∑ n ∈ Finset.Ioc x (2 * x), (ArithmeticFunction.vonMangoldt n : ℂ) * W n) -
      (∑ n ∈ Finset.Ioc x (2 * x),
        ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n x) h n : ℝ) : ℂ) * W n)‖ ≤
      2 * (((GoldbachTypeI.q1n x : ℝ) + 4 * Real.log (x : ℝ)) * Real.log ((2 * x : ℕ) : ℝ)) := by
  have hre_bd : ∀ n, |(W n).re| ≤ 1 := fun n => (Complex.abs_re_le_norm (W n)).trans (hW n)
  have him_bd : ∀ n, |(W n).im| ≤ 1 := fun n => (Complex.abs_im_le_norm (W n)).trans (hW n)
  have hre := GoldbachVaughan.qjm hx hh1 hh2 (fun n => (W n).re) hre_bd
  have him := GoldbachVaughan.qjm hx hh1 hh2 (fun n => (W n).im) him_bd
  set S : ℂ := (∑ n ∈ Finset.Ioc x (2 * x), (ArithmeticFunction.vonMangoldt n : ℂ) * W n) -
      (∑ n ∈ Finset.Ioc x (2 * x),
        ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n x) h n : ℝ) : ℂ) * W n)
  have hS_re : S.re =
      (∑ n ∈ Finset.Ioc x (2 * x), ArithmeticFunction.vonMangoldt n * (W n).re) -
      (∑ n ∈ Finset.Ioc x (2 * x),
        ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n x) h n * (W n).re) := by
    dsimp only [S]
    rw [Complex.sub_re, Complex.re_sum, Complex.re_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun n _ => ?_ <;> simp
  have hS_im : S.im =
      (∑ n ∈ Finset.Ioc x (2 * x), ArithmeticFunction.vonMangoldt n * (W n).im) -
      (∑ n ∈ Finset.Ioc x (2 * x),
        ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n x) h n * (W n).im) := by
    dsimp only [S]
    rw [Complex.sub_im, Complex.im_sum, Complex.im_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun n _ => ?_ <;> simp
  have hnorm : ‖S‖ ≤ |S.re| + |S.im| := Complex.norm_le_abs_re_add_abs_im S
  rw [hS_re, hS_im] at hnorm
  linarith

lemma vaughan_rough_decomp_complex {x h : ℕ} (hx : 16 ≤ x) (W : ℕ → ℂ) :
    (∑ n ∈ Finset.Ioc x (2 * x),
      ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 (GoldbachTypeI.q1n x) h n : ℝ) : ℂ) * W n) =
      vaughanT1 x h W - vaughanT2 x h W + vaughanTypeII x h W := by
  let U : ℕ := GoldbachVaughan.q6k (1 / 2 : ℝ) x
  let Z : ℕ := GoldbachTypeI.q1n x
  have hUx : U ≤ x := q6k_half_le_self (by omega)
  have hpt : ∀ n ∈ Finset.Ioc x (2 * x),
      ((ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 Z h n : ℝ) : ℂ) * W n =
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d : ℝ) : ℂ) *
            ((Real.log ((n / d : ℕ) : ℝ) * GoldbachVaughan.q07 Z h (n / d) : ℝ) : ℂ) * W n) -
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ U),
            (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d *
              ArithmeticFunction.vonMangoldt l * GoldbachVaughan.q07 Z h l : ℝ) : ℂ) *
              (GoldbachVaughan.q07 Z h (n / d / l) : ℂ) * W n) +
        (∑ d ∈ n.divisors.filter (fun d => U < d),
          (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d : ℝ) : ℂ) *
            ((GoldbachVaughan.q5i U (n / d) * GoldbachVaughan.q07 Z h (n / d) : ℝ) : ℂ) * W n) := by
    intro n hn
    have hn_lo : x < n := (Finset.mem_Ioc.mp hn).1
    have hn1 : 1 ≤ n := by omega
    have hnotle : ¬ n ≤ U := by omega
    have hvh := GoldbachVaughan.qh9 U U n hn1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnotle), zero_add] at hvh
    have hmulR : ArithmeticFunction.vonMangoldt n * GoldbachVaughan.q07 Z h n =
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d) *
            (Real.log ((n / d : ℕ) : ℝ) * GoldbachVaughan.q07 Z h (n / d))) -
        (∑ d ∈ n.divisors.filter (fun d => d ≤ U),
          ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ U),
            ((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d *
              ArithmeticFunction.vonMangoldt l * GoldbachVaughan.q07 Z h l) *
              GoldbachVaughan.q07 Z h (n / d / l)) +
        (∑ d ∈ n.divisors.filter (fun d => U < d),
          ((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d) *
            (GoldbachVaughan.q5i U (n / d) * GoldbachVaughan.q07 Z h (n / d))) := by
      rw [hvh, add_mul, sub_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun d hd => ?_
          have hd_div : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
          have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd_div; omega
          have hnd0 : n / d ≠ 0 := by
            intro h0; have hmul := Nat.mul_div_cancel' hd_div; rw [h0, mul_zero] at hmul; omega
          have hfac : GoldbachVaughan.q07 Z h n =
              GoldbachVaughan.q07 Z h d * GoldbachVaughan.q07 Z h (n / d) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hd_div]
            exact GoldbachVaughan.qgf hd0 hnd0
          rw [hfac]; ring
        · refine Finset.sum_congr rfl fun d hd => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l hl => ?_
          have hd_div : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
          have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd_div; omega
          have hnd0 : n / d ≠ 0 := by
            intro h0; have hmul := Nat.mul_div_cancel' hd_div; rw [h0, mul_zero] at hmul; omega
          have hl_div : l ∣ n / d := (Nat.mem_divisors.mp (Finset.mem_filter.mp hl).1).1
          have hl0 : l ≠ 0 := by intro h0; subst h0; exact hnd0 (zero_dvd_iff.mp hl_div)
          have hndl0 : n / d / l ≠ 0 := by
            intro h0; have hmul := Nat.mul_div_cancel' hl_div; rw [h0, mul_zero] at hmul; exact hnd0 hmul.symm
          have hfac1 : GoldbachVaughan.q07 Z h n =
              GoldbachVaughan.q07 Z h d * GoldbachVaughan.q07 Z h (n / d) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hd_div]
            exact GoldbachVaughan.qgf hd0 hnd0
          have hfac2 : GoldbachVaughan.q07 Z h (n / d) =
              GoldbachVaughan.q07 Z h l * GoldbachVaughan.q07 Z h (n / d / l) := by
            conv_lhs => rw [← Nat.mul_div_cancel' hl_div]
            exact GoldbachVaughan.qgf hl0 hndl0
          rw [hfac1, hfac2]; ring
      · refine Finset.sum_congr rfl fun d hd => ?_
        have hd_div : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
        have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd_div; omega
        have hnd0 : n / d ≠ 0 := by
          intro h0; have hmul := Nat.mul_div_cancel' hd_div; rw [h0, mul_zero] at hmul; omega
        have hfac : GoldbachVaughan.q07 Z h n =
            GoldbachVaughan.q07 Z h d * GoldbachVaughan.q07 Z h (n / d) := by
          conv_lhs => rw [← Nat.mul_div_cancel' hd_div]
          exact GoldbachVaughan.qgf hd0 hnd0
        rw [hfac]; ring
    rw [hmulR, Complex.ofReal_add, Complex.ofReal_sub, add_mul, sub_mul]
    congr 1
    · congr 1
      · rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => by push_cast; ring
      · rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => by push_cast; ring
    · rw [Complex.ofReal_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by push_cast; ring
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hT1 :
      (∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
        (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d : ℝ) : ℂ) *
          ((Real.log ((n / d : ℕ) : ℝ) * GoldbachVaughan.q07 Z h (n / d) : ℝ) : ℂ) * W n) =
      vaughanT1 x h W := by
    unfold vaughanT1
    dsimp only [U, Z]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨n, d⟩ hd
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_Icc] at hd ⊢
      rcases hd with ⟨⟨hn1, hn2⟩, ⟨⟨hdn, _⟩, hdU⟩⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      refine ⟨⟨hdpos, hdU⟩, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hdpos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hdn]; exact hn1)
      · exact (Nat.le_div_iff_mul_le hdpos).mpr (by rw [mul_comm, Nat.mul_div_cancel' hdn]; exact hn2)
    · intro ⟨n1, d1⟩ h1 ⟨n2, d2⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h1 h2
      have hd : d1 = d2 := congrArg Sigma.fst heq
      have hq : n1 / d1 = n2 / d2 := by simpa using congrArg Sigma.snd heq
      have hn : n1 = n2 := by
        calc n1 = d1 * (n1 / d1) := (Nat.mul_div_cancel' h1.2.1.1).symm
          _ = d2 * (n2 / d2) := by rw [hq, hd]
          _ = n2 := Nat.mul_div_cancel' h2.2.1.1
      exact Sigma.ext hn (heq_of_eq hd)
    · intro ⟨d, c⟩ hc
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hc
      rcases hc with ⟨⟨hd1, hdU⟩, ⟨hc1, hc2⟩⟩
      have hdpos : 0 < d := by omega
      have hlo : x < d * c := by
        have h1 := (Nat.div_lt_iff_lt_mul hdpos).mp hc1
        linarith [mul_comm c d]
      have hhi : d * c ≤ 2 * x := by
        have h1 := (Nat.le_div_iff_mul_le hdpos).mp hc2
        linarith [mul_comm c d]
      refine ⟨⟨d * c, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hlo, hhi⟩, ⟨⟨dvd_mul_right d c, by omega⟩, hdU⟩⟩
      · exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left c hdpos))
    · intro ⟨n, d⟩ hd
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hd
      dsimp only
      rw [Nat.mul_div_cancel' hd.2.1.1, mul_assoc]
  have hT2 :
      (∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ n.divisors.filter (fun d => d ≤ U),
        ∑ l ∈ (n / d).divisors.filter (fun l => l ≤ U),
          (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d *
            ArithmeticFunction.vonMangoldt l * GoldbachVaughan.q07 Z h l : ℝ) : ℂ) *
            (GoldbachVaughan.q07 Z h (n / d / l) : ℂ) * W n) =
      vaughanT2 x h W := by
    unfold vaughanT2
    dsimp only [U, Z]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨⟨p.1.2, p.2⟩, p.1.1 / p.1.2 / p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨⟨n, d⟩, l⟩ hl
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors,
        Finset.mem_Icc] at hl ⊢
      rcases hl with ⟨⟨⟨hn1, hn2⟩, ⟨⟨hdn, _⟩, hdU⟩⟩, ⟨⟨hlnd, hnd0⟩, hlU⟩⟩
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
      have hlpos : 0 < l := Nat.pos_of_dvd_of_pos hlnd (Nat.pos_of_ne_zero hnd0)
      have hdlpos : 0 < d * l := Nat.mul_pos hdpos hlpos
      have hmul : d * l * (n / d / l) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' hlnd, Nat.mul_div_cancel' hdn]
      refine ⟨⟨⟨hdpos, hdU⟩, ⟨hlpos, hlU⟩⟩, ?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hdlpos).mpr (by rw [mul_comm, hmul]; exact hn1)
      · exact (Nat.le_div_iff_mul_le hdlpos).mpr (by rw [mul_comm, hmul]; exact hn2)
    · intro ⟨⟨n1, d1⟩, l1⟩ h1 ⟨⟨n2, d2⟩, l2⟩ h2 heq
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at h1 h2
      have hdl : (⟨d1, l1⟩ : Σ _ : ℕ, ℕ) = ⟨d2, l2⟩ := congrArg Sigma.fst heq
      have hd : d1 = d2 := congrArg Sigma.fst hdl
      have hl : l1 = l2 := by simpa using congrArg Sigma.snd hdl
      have hq : n1 / d1 / l1 = n2 / d2 / l2 := by simpa using congrArg Sigma.snd heq
      have hn1_eq : d1 * l1 * (n1 / d1 / l1) = n1 := by
        rw [mul_assoc, Nat.mul_div_cancel' h1.2.1.1, Nat.mul_div_cancel' h1.1.2.1.1]
      have hn2_eq : d2 * l2 * (n2 / d2 / l2) = n2 := by
        rw [mul_assoc, Nat.mul_div_cancel' h2.2.1.1, Nat.mul_div_cancel' h2.1.2.1.1]
      have hn : n1 = n2 := by rw [← hn1_eq, hq, hd, hl, hn2_eq]
      exact Sigma.ext (Sigma.ext hn (heq_of_eq hd)) (heq_of_eq hl)
    · intro ⟨⟨d, l⟩, c⟩ hc
      simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_Ioc] at hc
      rcases hc with ⟨⟨⟨hd1, hdU⟩, ⟨hl1, hlU⟩⟩, ⟨hc1, hc2⟩⟩
      have hdpos : 0 < d := by omega
      have hlpos : 0 < l := by omega
      have hdlpos : 0 < d * l := Nat.mul_pos hdpos hlpos
      have hlo : x < d * l * c := by
        have h1 := (Nat.div_lt_iff_lt_mul hdlpos).mp hc1
        linarith [mul_comm c (d * l)]
      have hhi : d * l * c ≤ 2 * x := by
        have h1 := (Nat.le_div_iff_mul_le hdlpos).mp hc2
        linarith [mul_comm c (d * l)]
      refine ⟨⟨⟨d * l * c, d⟩, l⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_filter, Nat.mem_divisors]
        have hdiv_d : d * l * c / d = l * c := by
          rw [mul_assoc, Nat.mul_div_cancel_left (l * c) hdpos]
        refine ⟨⟨⟨hlo, hhi⟩, ⟨⟨⟨l * c, by ring⟩, by omega⟩, hdU⟩⟩, ?_, hlU⟩
        rw [hdiv_d]
        exact ⟨dvd_mul_right l c, by
          have hcpos : 0 < c := by
            by_contra hc0
            have hcz : c = 0 := by omega
            subst hcz
            simp at hlo
          exact Nat.mul_ne_zero (by omega) (by omega)⟩
      · have hdiv_dl : d * l * c / d / l = c := by
          rw [mul_assoc, Nat.mul_div_cancel_left (l * c) hdpos, Nat.mul_div_cancel_left c hlpos]
        exact Sigma.ext rfl (heq_of_eq hdiv_dl)
    · intro ⟨⟨n, d⟩, l⟩ hl
      simp only [Finset.mem_sigma, Finset.mem_filter, Nat.mem_divisors] at hl
      dsimp only
      have hmul : d * l * (n / d / l) = n := by
        rw [mul_assoc, Nat.mul_div_cancel' hl.2.1.1, Nat.mul_div_cancel' hl.1.2.1.1]
      rw [hmul, mul_assoc]
  have hTII :
      (∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ n.divisors.filter (fun d => U < d),
        (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d : ℝ) : ℂ) *
          ((GoldbachVaughan.q5i U (n / d) * GoldbachVaughan.q07 Z h (n / d) : ℝ) : ℂ) * W n) =
      vaughanTypeII x h W := by
    unfold vaughanTypeII
    dsimp only [U, Z]
    have hlhs :
        (∑ n ∈ Finset.Ioc x (2 * x), ∑ d ∈ n.divisors.filter (fun d => U < d),
          (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d : ℝ) : ℂ) *
            ((GoldbachVaughan.q5i U (n / d) * GoldbachVaughan.q07 Z h (n / d) : ℝ) : ℂ) * W n) =
        ∑ p ∈ (Finset.Ioc x (2 * x)).sigma (fun n => n.divisors.filter (fun d => U < d)),
          if U < p.1 / p.2 then
            (((ArithmeticFunction.moebius p.2 : ℝ) * GoldbachVaughan.q07 Z h p.2 : ℝ) : ℂ) *
              ((GoldbachVaughan.q5i U (p.1 / p.2) * GoldbachVaughan.q07 Z h (p.1 / p.2) : ℝ) : ℂ) * W p.1
          else 0 := by
      rw [Finset.sum_sigma']
      refine Finset.sum_congr rfl fun ⟨n, d⟩ _ => ?_
      split_ifs with hgt
      · rfl
      · have hle : n / d ≤ U := Nat.le_of_not_lt hgt
        rw [GoldbachVaughan.qld hle]; simp
    rw [hlhs, ← Finset.sum_filter]
    have hrhs :
        (∑ d ∈ Finset.Ioc U (2 * x), ∑ r ∈ Finset.Ioc U (2 * x),
          if x < d * r ∧ d * r ≤ 2 * x then
            (((ArithmeticFunction.moebius d : ℝ) * GoldbachVaughan.q07 Z h d : ℝ) : ℂ) *
              ((GoldbachVaughan.q5i U r * GoldbachVaughan.q07 Z h r : ℝ) : ℂ) * W (d * r)
          else 0) =
        ∑ p ∈ ((Finset.Ioc U (2 * x)) ×ˢ (Finset.Ioc U (2 * x))).filter
            (fun p => x < p.1 * p.2 ∧ p.1 * p.2 ≤ 2 * x),
          (((ArithmeticFunction.moebius p.1 : ℝ) * GoldbachVaughan.q07 Z h p.1 : ℝ) : ℂ) *
            ((GoldbachVaughan.q5i U p.2 * GoldbachVaughan.q07 Z h p.2 : ℝ) : ℂ) * W (p.1 * p.2) := by
      rw [← Finset.sum_product', Finset.sum_filter]
    rw [hrhs]
    refine Finset.sum_bij (fun p _ => (p.2, p.1 / p.2)) ?_ ?_ ?_ ?_
    · intro ⟨n, d⟩ hd
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors,
        Finset.mem_product] at hd ⊢
      rcases hd with ⟨⟨⟨hn1, hn2⟩, ⟨⟨hdn, _⟩, hdU⟩⟩, hndU⟩
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hd_le : d ≤ 2 * x := (Nat.le_of_dvd (by omega) hdn).trans hn2
      have hnd_le : n / d ≤ 2 * x := (Nat.div_le_self n d).trans hn2
      exact ⟨⟨⟨hdU, hd_le⟩, ⟨hndU, hnd_le⟩⟩, by rw [hmul]; exact hn1, by rw [hmul]; exact hn2⟩
    · intro ⟨n1, d1⟩ h1 ⟨n2, d2⟩ h2 heq
      simp only [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors] at h1 h2
      have hd : d1 = d2 := congrArg Prod.fst heq
      have hq : n1 / d1 = n2 / d2 := congrArg Prod.snd heq
      have hn : n1 = n2 := by
        calc n1 = d1 * (n1 / d1) := (Nat.mul_div_cancel' h1.1.2.1.1).symm
          _ = d2 * (n2 / d2) := by rw [hq, hd]
          _ = n2 := Nat.mul_div_cancel' h2.1.2.1.1
      exact Sigma.ext hn (heq_of_eq hd)
    · intro ⟨d, r⟩ hr
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ioc] at hr
      rcases hr with ⟨⟨⟨hdU, _⟩, ⟨hrU, _⟩⟩, hlo, hhi⟩
      have hdpos : 0 < d := by omega
      refine ⟨⟨d * r, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors]
        refine ⟨⟨⟨hlo, hhi⟩, ⟨⟨dvd_mul_right d r, by omega⟩, hdU⟩⟩, ?_⟩
        rw [Nat.mul_div_cancel_left r hdpos]
        exact hrU
      · exact Prod.ext rfl (Nat.mul_div_cancel_left r hdpos)
    · intro ⟨n, d⟩ hd
      simp only [Finset.mem_filter, Finset.mem_sigma, Nat.mem_divisors] at hd
      dsimp only
      rw [Nat.mul_div_cancel' hd.1.2.1.1]
  rw [hT1, hT2, hTII]

end

end KcOmegaWindowPoisson
