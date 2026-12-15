import Conjectures.Goldbach.FnsTwistsAtTwo.AdditiveCertificates
import Conjectures.Goldbach.FnsTwistsAtTwo.QuarticSeparation

namespace Conjectures.Goldbach.FnsTwistsAtTwoAux.AdditiveRootCases

open AdditiveCertificates QuarticSeparation
open scoped BigOperators

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

def ResidueTrivial (v : Valuation K Γ₀) (g : K ≃+* K) : Prop :=
  ∀ x : K, v x ≤ 1 → v (x - g x) < 1

private theorem fixes_quadratic_root [CharZero K] {v : Valuation K Γ₀} {g : K ≃+* K}
    (h₂ : v (2 : K) < 1) (hg : ResidueTrivial v g) {x c : K} (hx : v x ≤ 1)
    (hc : g c = c) (h : x ^ 2 = -x - c) : g x = x := by
  have hm : (g x) ^ 2 = -(g x) - c := by
    rw [← map_pow, h, map_sub, map_neg, hc]
  have hp : (g x - x) * (g x + x + 1) = 0 := by linear_combination hm - h
  rcases mul_eq_zero.mp hp with hs | hs
  · exact sub_eq_zero.mp hs
  · have hsub : x - g x = 2 * x + 1 := by linear_combination -hs
    have hsmall : v (2 * x) < 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left hx zero_le).trans_lt (by rwa [mul_one])
    have hunit : v (x - g x) = 1 := by
      rw [hsub]
      exact (v.map_add_eq_of_lt_right (hsmall.trans_eq v.map_one.symm)).trans v.map_one
    exact ((hg x hx).ne hunit).elim

theorem fixes_zeta [CharZero K] {v : Valuation K Γ₀} {B : RadicalBasis K}
    (h₂ : v (2 : K) < 1) (g : K ≃+* K) (hg : ResidueTrivial v g) : g B.z = B.z :=
  fixes_quadratic_root h₂ hg (Values.of_two (R := B) h₂).z_le_one (map_one g) B.z_sq

theorem fixes_theta [CharZero K] {v : Valuation K Γ₀} {B : RadicalBasis K}
    (h₂ : v (2 : K) < 1) (g : K ≃+* K) (hg : ResidueTrivial v g) : g B.theta = B.theta :=
  fixes_quadratic_root h₂ hg (Values.of_two (R := B) h₂).theta_le_one (fixes_zeta h₂ g hg) B.theta_sq

private theorem fixes_unit_cube_root [CharZero K] {v : Valuation K Γ₀} {g : K ≃+* K}
    (h₂ : v (2 : K) < 1) (hg : ResidueTrivial v g) {x : K} (hx : v x = 1)
    (h : g (x ^ 3) = x ^ 3) : g x = x := by
  rw [map_pow] at h
  have hp : (g x - x) * ((g x) ^ 2 + g x * x + x ^ 2) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hp with hfix | hunit
  · exact sub_eq_zero.mp hfix
  · have hclose : v (g x - x) < 1 := by
      rw [← neg_sub x (g x), v.map_neg]
      exact hg x hx.le
    have hxg : v (g x) ≤ 1 := by
      rw [show g x = (g x - x) + x by ring]
      exact v.map_add_le hclose.le hx.le
    have hnorm : v (g x + 2 * x) ≤ 1 := by
      apply v.map_add_le hxg
      rw [map_mul, hx, mul_one]
      exact h₂.le
    have hsmall : v ((g x - x) * (g x + 2 * x)) < 1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_left hnorm zero_le).trans_lt (by rwa [mul_one])
    have h₃ : v (3 * x ^ 2) = 1 := by
      rw [map_mul, map_pow, hx, one_pow, mul_one, show (3 : K) = 1 + 2 by norm_num,
        v.map_one_add_of_lt h₂]
    have huv : v ((g x) ^ 2 + g x * x + x ^ 2) = 1 := by
      rw [show (g x) ^ 2 + g x * x + x ^ 2 = (g x - x) * (g x + 2 * x) + 3 * x ^ 2 by ring]
      exact (v.map_add_eq_of_lt_right (hsmall.trans_eq h₃.symm)).trans h₃
    rw [hunit, map_zero] at huv
    exact (zero_ne_one huv).elim

private theorem valuation_int_le_one (v : Valuation K Γ₀) (n : ℤ) : v (n : K) ≤ 1 := by
  have h (n : ℕ) : v (n : K) ≤ 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ]
      exact v.map_add_le ih v.map_one.le
  cases n with
  | ofNat n =>
    change v ((n : ℤ) : K) ≤ 1
    simpa only [Int.cast_natCast] using h n
  | negSucc n => simpa only [Int.cast_negSucc, v.map_neg, Nat.cast_succ] using h (n + 1)

private theorem odd_value [CharZero K] (v : Valuation K Γ₀) (h₂ : v (2 : K) < 1)
    {n : ℤ} (hn : Odd n) : v (n : K) = 1 := by
  obtain ⟨m, hm⟩ := hn
  have hm' : n = 1 + 2 * m := by omega
  rw [hm', Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat]
  apply v.map_one_add_of_lt
  rw [map_mul]
  exact (mul_le_mul_of_nonneg_left (valuation_int_le_one v m) zero_le).trans_lt (by rwa [mul_one])

private theorem exists_unit_resolvent [CharZero K] [IsAlgClosed K]
    {v : Valuation K Γ₀} {B : RadicalBasis K} (h₂ : v (2 : K) < 1)
    {a b : ℤ} (hodd : Odd (a ^ 2 + b ^ 3)) :
    ∃ T : Resolvent (a : K) (b : K), T.zeta = B.z ∧ v T.eta = 1 ∧
      T.eta ^ 3 = (a : K) ^ 2 + (b : K) ^ 3 ∧ v (T.eta - 1) ≤ v (2 : K) := by
  let c := a ^ 2 + b ^ 3
  obtain ⟨m, hm⟩ := hodd
  have hc : c = 1 + 2 * m := by dsimp [c]; omega
  have hvc : v ((c : K) - 1) ≤ v (2 : K) := by
    rw [hc, Int.cast_add, Int.cast_mul, Int.cast_one, Int.cast_ofNat,
      show 1 + 2 * (m : K) - 1 = 2 * (m : K) by ring, map_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (valuation_int_le_one v m)
      (show 0 ≤ v (2 : K) from zero_le)
  have hz : B.z ^ 2 + B.z + 1 = 0 := by linear_combination B.z_sq
  obtain ⟨eta, hcube, hnear⟩ := exists_close_cube_root v h₂ hz
    (y := (1 : K)) v.map_one (by simpa only [one_pow] using hvc.trans_lt h₂)
  have hnear' : v (eta - 1) ≤ v (2 : K) := by simpa only [hnear, one_pow] using hvc
  have heta : v eta = 1 := by
    rw [show eta = (eta - 1) + 1 by ring]
    exact (v.map_add_eq_of_lt_right ((hnear'.trans_lt h₂).trans_eq v.map_one.symm)).trans v.map_one
  have heq : eta ^ 3 = (a : K) ^ 2 + (b : K) ^ 3 := by
    simpa [c, Int.cast_add, Int.cast_pow] using hcube
  obtain ⟨T, rfl, hT⟩ := exists_resolvent heq hz
  exact ⟨T, hT, heta, heq, hnear'⟩

structure LocalRoot (v : Valuation K Γ₀) (B : RadicalBasis K) (a b : ℤ) (center : K)
    (level : ℕ) where
  resolvent : Resolvent (a : K) (b : K)
  index : Fin 4
  zeta_eq : resolvent.zeta = B.z
  eta_cube : resolvent.eta ^ 3 = (a : K) ^ 2 + (b : K) ^ 3
  eta_near_one_or_two : v (resolvent.eta - 1) ≤ v (2 : K) ∨ resolvent.eta = 2
  eta_fixed : ∀ g : K ≃+* K, ResidueTrivial v g → g resolvent.eta = resolvent.eta
  injective : Function.Injective resolvent.root
  close : v (center - resolvent.root index) ≤ v B.pi ^ (8 + level)
  value : v (resolvent.root index) = v B.pi ^ level

theorem LocalRoot.root_ne_zero [CharZero K] {v : Valuation K Γ₀} {B : RadicalBasis K}
    {a b : ℤ} {center : K} {level : ℕ} (h : LocalRoot v B a b center level)
    (h₂ : v (2 : K) < 1) : h.resolvent.root h.index ≠ 0 := by
  intro hx
  have hv := h.value
  rw [hx, map_zero] at hv
  exact (pow_pos (Values.of_two (R := B) h₂).pi_pos _).ne' hv.symm

theorem LocalRoot.eta_unit_of_odd [CharZero K] {v : Valuation K Γ₀} {B : RadicalBasis K}
    {a b : ℤ} {center : K} {level : ℕ} (h : LocalRoot v B a b center level)
    (h₂ : v (2 : K) < 1) (hodd : Odd (a ^ 2 + b ^ 3)) : v h.resolvent.eta = 1 := by
  apply (pow_eq_one_iff_of_nonneg zero_le (by decide : 3 ≠ 0)).mp
  rw [← map_pow, h.eta_cube, ← Int.cast_pow, ← Int.cast_pow, ← Int.cast_add]
  exact odd_value v h₂ hodd

theorem LocalRoot.eta_near_one_of_odd [CharZero K] {v : Valuation K Γ₀} {B : RadicalBasis K}
    {a b : ℤ} {center : K} {level : ℕ} (h : LocalRoot v B a b center level)
    (h₂ : v (2 : K) < 1) (hodd : Odd (a ^ 2 + b ^ 3)) : v (h.resolvent.eta - 1) ≤ v (2 : K) := by
  rcases h.eta_near_one_or_two with hn | he
  · exact hn
  · have hu := h.eta_unit_of_odd h₂ hodd
    rw [he] at hu
    exact (h₂.ne hu).elim

theorem LocalRoot.eta_two_of_nonunit_cube {v : Valuation K Γ₀} {B : RadicalBasis K}
    {a b : ℤ} {center : K} {level : ℕ} (h : LocalRoot v B a b center level)
    (h₂ : v (2 : K) < 1) (hc : v ((a : K) ^ 2 + (b : K) ^ 3) < 1) : h.resolvent.eta = 2 := by
  rcases h.eta_near_one_or_two with hn | he
  · have hu : v h.resolvent.eta = 1 := by
      rw [show h.resolvent.eta = (h.resolvent.eta - 1) + 1 by ring]
      exact (v.map_add_eq_of_lt_right ((hn.trans_lt h₂).trans_eq v.map_one.symm)).trans v.map_one
    rw [← h.eta_cube, map_pow, hu, one_pow] at hc
    exact (lt_irrefl _ hc).elim
  · exact he

theorem LocalRoot.fixes_zeta [CharZero K] {v : Valuation K Γ₀} {B : RadicalBasis K}
    {a b : ℤ} {center : K} {level : ℕ} (h : LocalRoot v B a b center level)
    (h₂ : v (2 : K) < 1) (g : K ≃+* K) (hg : ResidueTrivial v g) :
    g h.resolvent.zeta = h.resolvent.zeta := by
  rw [h.zeta_eq]
  exact AdditiveRootCases.fixes_zeta h₂ g hg

private theorem root_value_of_close {v : Valuation K Γ₀} {B : RadicalBasis K} (hv : Values v B)
    {center x : K} {level : ℕ} (hcenter : v center = v B.pi ^ level)
    (hclose : v (center - x) ≤ v B.pi ^ (8 + level)) : v x = v B.pi ^ level := by
  have hlt := hclose.trans_lt
    (pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one (by omega : level < 8 + level))
  rw [show x = center - (center - x) by ring, sub_eq_add_neg]
  apply (v.map_add_eq_of_lt_left ?_).trans hcenter
  rw [v.map_neg, hcenter]
  exact hlt

private theorem injective_of_separation {v : Valuation K Γ₀} {a b : K} (T : Resolvent a b)
    {u : Γ₀} (hu : 0 < u) (hs : ∀ ⦃i j⦄, i ≠ j → v (T.root i - T.root j) = u) :
    Function.Injective T.root := by
  intro i j h
  by_contra hne
  have hu' := hs hne
  rw [h, sub_self, map_zero] at hu'
  exact hu.ne' hu'.symm

private theorem fixes_eta_of_unit [CharZero K] {v : Valuation K Γ₀} {a b : ℤ}
    (h₂ : v (2 : K) < 1) (T : Resolvent (a : K) (b : K))
    (he : T.eta ^ 3 = (a : K) ^ 2 + (b : K) ^ 3) (hunit : v T.eta = 1)
    (g : K ≃+* K) (hg : ResidueTrivial v g) : g T.eta = T.eta := by
  apply fixes_unit_cube_root h₂ hg hunit
  rw [he, map_add, map_pow, map_pow, map_intCast, map_intCast]

private theorem pow_antitone {t : Γ₀} (ht : 0 < t) (ht' : t < 1) :
    Antitone fun n : ℕ => t ^ n := by
  intro m n h
  rcases h.eq_or_lt with h | h
  · rw [h]
  · exact (pow_lt_pow_right_of_lt_one₀ ht ht' h).le

private theorem odd_model_parameters (j : Fin 13) (hj : j ≠ 10) :
    Odd ((parameters j).1 ^ 2 + (parameters j).2 ^ 3) := by
  fin_cases j <;> first | exact (hj rfl).elim | decide

private theorem model_resolvent [CharZero K] [IsAlgClosed K]
    {v : Valuation K Γ₀} {B : RadicalBasis K} (h₂ : v (2 : K) < 1) (j : Fin 13) :
    ∃ T : Resolvent ((parameters j).1 : K) ((parameters j).2 : K), T.zeta = B.z ∧
      T.eta ^ 3 = ((parameters j).1 : K) ^ 2 + ((parameters j).2 : K) ^ 3 ∧
      (v (T.eta - 1) ≤ v (2 : K) ∨ T.eta = 2) ∧
      (∀ g : K ≃+* K, ResidueTrivial v g → g T.eta = T.eta) ∧
      (if j = 10 then T.eta = 2 else v T.eta = 1) := by
  by_cases hj : j = 10
  · have hcube : (2 : K) ^ 3 = ((parameters j).1 : K) ^ 2 + ((parameters j).2 : K) ^ 3 := by
      subst j
      norm_num [parameters]
    have hz : B.z ^ 2 + B.z + 1 = 0 := by linear_combination B.z_sq
    obtain ⟨T, he, hz'⟩ := exists_resolvent hcube hz
    refine ⟨T, hz', by rw [he]; exact hcube, Or.inr he, ?_, ?_⟩
    · intro g _
      rw [he, map_ofNat g]
    · simpa only [ite_eq_left hj] using he
  · obtain ⟨T, hz, hunit, hcube, hnear⟩ := exists_unit_resolvent (B := B) h₂ (odd_model_parameters j hj)
    refine ⟨T, hz, hcube, Or.inl hnear, fixes_eta_of_unit h₂ T hcube hunit, ?_⟩
    simpa only [ite_eq_right hj] using hunit

/-- Every approximant in the certificate table is near an actual, nonzero root.
The exceptional representative has its stronger separation taken into account. -/
theorem model_root [CharZero K] [IsAlgClosed K] {v : Valuation K Γ₀} {B : RadicalBasis K}
    (h₂ : v (2 : K) < 1) (j : Fin 13) :
    Nonempty (LocalRoot v B (parameters j).1 (parameters j).2 ((approximateRoot j).eval B)
      (approximateRootLevel j)) := by
  let hv : Values v B := Values.of_two h₂
  let k : ℕ := if j = 10 then 6 else 4
  let m := approximateRootLevel j
  let center := (approximateRoot j).eval B
  obtain ⟨T, hz, he, hnear, hfixed, hcase⟩ := model_resolvent (B := B) h₂ j
  have hsep : ∀ ⦃i l : Fin 4⦄, i ≠ l → v (T.root i - T.root l) = v B.pi ^ k := by
    intro i l hne
    by_cases hj : j = 10
    · change v (T.root i - T.root l) = v B.pi ^ (if j = 10 then 6 else 4)
      rw [ite_eq_left hj]
      have hunit : v (((parameters j).2 : ℤ) : K) = 1 := by
        rw [hj]
        norm_num [parameters, v.map_neg, map_one]
      have heta : T.eta = 2 := by simpa only [ite_eq_left hj] using hcase
      exact T.two_separation v h₂ hunit (by rw [heta]) hv.two.symm hne
    · change v (T.root i - T.root l) = v B.pi ^ (if j = 10 then 6 else 4)
      rw [ite_eq_right hj, ← hv.two]
      have hunit : v T.eta = 1 := by simpa only [ite_eq_right hj] using hcase
      exact T.unit_separation v h₂ (valuation_int_le_one v (parameters j).2) hunit hne
  have hprecision : 8 + m + k * 3 ≤ quarticLevel j := by
    change 8 + approximateRootLevel j + (if j = 10 then 6 else 4) * 3 ≤ quarticLevel j
    fin_cases j <;> decide
  have hprec' : k < 8 + m := by
    change (if j = 10 then 6 else 4) < 8 + approximateRootLevel j
    fin_cases j <;> decide
  have hval : v (∏ i : Fin 4, (center - T.root i)) ≤ v B.pi ^ (8 + m) * (v B.pi ^ k) ^ 3 := by
    rw [← T.quartic_factor, ← pow_mul, ← pow_add]
    exact (quartic_valuation hv j).trans (pow_antitone hv.pi_pos hv.pi_lt_one hprecision)
  obtain ⟨i, hi, _⟩ := close_index_of_product_bound v (pow_pos hv.pi_pos k)
    (pow_lt_pow_right_of_lt_one₀ hv.pi_pos hv.pi_lt_one hprec') hsep hval
  exact ⟨⟨T, i, hz, he, hnear, hfixed, injective_of_separation T (pow_pos hv.pi_pos _) hsep,
    hi, root_value_of_close hv (approximateRoot_valuation hv j) hi⟩⟩

/-- A table row for the normalized input. Odd `a` is normalized to `1` modulo `4`. -/
structure Row (a b : ℤ) (j : Fin 13) : Prop where
  lt_ten : j.val < 10
  a_residue : a % 4 = (parameters j).1
  b_residue : b % 8 = (parameters j).2
  level : approximateRootLevel j = if b % 2 = 1 then 0 else 2
  class_eq : comparisonClass j =
    if b % 2 = 1 then
      if a % 4 = 0 then (if b % 4 = 1 then 0 else 2) else (if b % 4 = 1 then 1 else 3)
    else if b % 8 = 2 then 3 else 2

theorem exists_normalized_row {a b : ℤ}
    (h : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 4 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6))) :
    ∃ j : Fin 13, Row a b j := by
  have hb₂ : b % 2 = (b % 8) % 2 := by omega
  have hb₄ : b % 4 = (b % 8) % 4 := by omega
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have ha₄ : a % 4 = 0 ∨ a % 4 = 2 := by omega
    have hb₈ : b % 8 = 1 ∨ b % 8 = 3 ∨ b % 8 = 5 ∨ b % 8 = 7 := by omega
    rcases ha₄ with ha₄ | ha₄ <;> rcases hb₈ with hb₈ | hb₈ | hb₈ | hb₈
    · exact ⟨0, by constructor <;> norm_num [parameters, approximateRootLevel, comparisonClass, *]⟩
    · exact ⟨1, by constructor <;> norm_num [parameters, approximateRootLevel, comparisonClass, *]⟩
    · exact ⟨2, by constructor <;> norm_num [parameters, approximateRootLevel, comparisonClass, *]⟩
    · exact ⟨3, by constructor <;> norm_num [parameters, approximateRootLevel, comparisonClass, *]⟩
    · exact ⟨4, by constructor <;> norm_num [parameters, approximateRootLevel, comparisonClass, *]⟩
    · exact ⟨5, by constructor <;> norm_num [parameters, approximateRootLevel, comparisonClass, *]⟩
    · exact ⟨6, by constructor <;> norm_num [parameters, approximateRootLevel, comparisonClass, *]⟩
    · exact ⟨7, by constructor <;> norm_num [parameters, approximateRootLevel, comparisonClass, *]⟩
  · rcases hb with hb | hb
    · exact ⟨8, by constructor <;> norm_num [parameters, approximateRootLevel, comparisonClass, *]⟩
    · exact ⟨9, by constructor <;> norm_num [parameters, approximateRootLevel, comparisonClass, *]⟩

/-- Uniform closeness to a certified approximant for the normalized additive cases. -/
theorem normalized_root_case [CharZero K] [IsAlgClosed K]
    {v : Valuation K Γ₀} {B : RadicalBasis K} (h₂ : v (2 : K) < 1) {a b : ℤ}
    (hodd : Odd (a ^ 2 + b ^ 3))
    (hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 4 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6))) :
    ∃ j : Fin 13, Row a b j ∧ Nonempty
      (LocalRoot v B a b ((approximateRoot j).eval B) (approximateRootLevel j)) := by
  let hv : Values v B := Values.of_two h₂
  obtain ⟨j, hj⟩ := exists_normalized_row hpar
  obtain ⟨P⟩ := model_root (B := B) h₂ j
  obtain ⟨T, hz, heta, hcube, hnear⟩ := exists_unit_resolvent (B := B) h₂ hodd
  have hj' : j ≠ 10 := by
    intro h
    have hn := hj.lt_ten
    rw [h] at hn
    exact (lt_irrefl _ hn)
  have heta' := P.eta_unit_of_odd h₂ (odd_model_parameters j hj')
  have ha : (2 : ℤ) ^ 2 ∣ a - (parameters j).1 := by
    change (4 : ℤ) ∣ _
    have h := hj.a_residue
    omega
  have hb : (2 : ℤ) ^ 3 ∣ b - (parameters j).2 := by
    change (8 : ℤ) ∣ _
    have h := hj.b_residue
    omega
  have hpair : ∃ x : K, quartic (a : K) (b : K) x = 0 ∧
      v (P.resolvent.root P.index - x) ≤ v B.pi ^ (8 + approximateRootLevel j) := by
    by_cases hb' : b % 2 = 1
    · obtain ⟨x, hx, _⟩ := P.resolvent.congruent_close_root v T hv.pi_pos hv.pi_lt_one hv.two
        heta'.le heta ha hb P.index
      exact ⟨x, by simpa only [hj.level, ite_eq_left hb', add_zero] using hx⟩
    · have hbmodel : ((parameters j).2 = 2) ∨ ((parameters j).2 = 6) := by
        rcases hpar with h | h
        · exact (hb' h.2).elim
        · simpa only [← hj.b_residue] using h.2
      have hbval : v ((parameters j).2 : K) = v B.pi ^ 4 := by
        rcases hbmodel with h | h
        · rw [h, Int.cast_ofNat, hv.two]
        · rw [h, Int.cast_ofNat, show (6 : K) = 2 * 3 by norm_num, map_mul,
            show (3 : K) = 1 + 2 by norm_num, v.map_one_add_of_lt h₂, mul_one, hv.two]
      obtain ⟨_, x, hx, _⟩ := P.resolvent.congruent_close_root_even_b v T hv.pi_pos hv.pi_lt_one
        hv.two heta'.le heta hbval ha hb P.index
      exact ⟨x, by simpa only [hj.level, ite_eq_right hb'] using hx⟩
  obtain ⟨x, hqx, hx⟩ := hpair
  obtain ⟨i, rfl⟩ := (T.quartic_zero_iff x).mp hqx
  have hsep : ∀ ⦃i l : Fin 4⦄, i ≠ l → v (T.root i - T.root l) = v (2 : K) :=
    fun _ _ h => T.unit_separation v h₂ (valuation_int_le_one v b) heta h
  have ht : 0 < v (2 : K) := hv.two.symm ▸ pow_pos hv.pi_pos 4
  have hclose : v ((approximateRoot j).eval B - T.root i) ≤
      v B.pi ^ (8 + approximateRootLevel j) := by
    rw [show (approximateRoot j).eval B - T.root i =
      ((approximateRoot j).eval B - P.resolvent.root P.index) + (P.resolvent.root P.index - T.root i)
      by ring]
    exact v.map_add_le P.close hx
  exact ⟨j, hj, ⟨⟨T, i, hz, hcube, Or.inl hnear, fixes_eta_of_unit h₂ T hcube heta,
    injective_of_separation T ht hsep, hclose,
    root_value_of_close hv (approximateRoot_valuation hv j) hclose⟩⟩⟩

private def LocalRoot.negated {v : Valuation K Γ₀} {B : RadicalBasis K} {a b : ℤ}
    {center : K} {level : ℕ} (h : LocalRoot v B (-a) b center level) :
    LocalRoot v B a b (-center) level := by
  let T := h.resolvent
  let S : Resolvent (a : K) (b : K) :=
    ⟨T.eta, T.zeta, -T.r₀, -T.r₁, -T.r₂, T.zeta_quadratic, by simpa only [neg_sq] using T.r₀_sq,
      by simpa only [neg_sq] using T.r₁_sq, by simpa only [neg_sq] using T.r₂_sq, by
        rw [show (-T.r₀) * (-T.r₁) * (-T.r₂) = -(T.r₀ * T.r₁ * T.r₂) by ring,
          T.prod, Int.cast_neg, neg_neg]⟩
  have hneg (i : Fin 4) : S.root i = -T.root i := by
    fin_cases i <;> simp [S, Resolvent.root] <;> ring
  refine ⟨S, h.index, h.zeta_eq, by simpa only [Int.cast_neg, neg_sq] using h.eta_cube,
    h.eta_near_one_or_two, h.eta_fixed, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hneg, hneg] at hij
    exact h.injective (neg_injective hij)
  · rw [hneg, show -center - -T.root h.index = -(center - T.root h.index) by ring, v.map_neg]
    exact h.close
  · rw [hneg, v.map_neg]
    exact h.value

/-- In the two even-`b` rows, negating `a` also negates the approximant. The sign in the
conclusion records this normalization. -/
theorem root_case [CharZero K] [IsAlgClosed K] {v : Valuation K Γ₀} {B : RadicalBasis K}
    (h₂ : v (2 : K) < 1) {a b : ℤ} (hodd : Odd (a ^ 2 + b ^ 3))
    (hpar : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 2 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6))) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ ∃ j : Fin 13, Row (s * a) b j ∧
      Nonempty (LocalRoot v B a b ((s : K) * (approximateRoot j).eval B) (approximateRootLevel j)) := by
  by_cases hnorm : (a % 2 = 0 ∧ b % 2 = 1) ∨ (a % 4 = 1 ∧ (b % 8 = 2 ∨ b % 8 = 6))
  · obtain ⟨j, hj, P⟩ := normalized_root_case (B := B) h₂ hodd hnorm
    exact ⟨1, Or.inl rfl, j, by simpa only [one_mul] using hj,
      by simpa only [Int.cast_one, one_mul] using P⟩
  · rcases hpar with h | ⟨ha, hb⟩
    · exact (hnorm (Or.inl h)).elim
    have ha' : a % 4 ≠ 1 := fun h => hnorm (Or.inr ⟨h, hb⟩)
    have ha'' : (-a) % 4 = 1 := by omega
    have hodd' : Odd ((-a) ^ 2 + b ^ 3) := by simpa only [neg_sq] using hodd
    obtain ⟨j, hj, ⟨P⟩⟩ := normalized_root_case (B := B) h₂ hodd' (Or.inr ⟨ha'', hb⟩)
    exact ⟨-1, Or.inr rfl, j, by simpa only [neg_mul, one_mul] using hj,
      ⟨by simpa only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] using P.negated⟩⟩

end Conjectures.Goldbach.FnsTwistsAtTwoAux.AdditiveRootCases
