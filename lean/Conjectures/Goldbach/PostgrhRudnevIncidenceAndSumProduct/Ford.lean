import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordLower
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordOccupancy
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordBins
import Conjectures.Goldbach.PostgrhRudnevIncidenceAndSumProduct.FordUpper

/-!
Finite counting step in Kevin Ford, *Integers with a divisor in (y, 2y]*.
The analytic bounds on the divisor-interval count are separate from these inclusions.
-/

namespace Conjectures.Goldbach.Ford

open Finset

/-- Distinct entries of the positive square multiplication table. -/
def products (U : ℕ) : Finset ℕ :=
  (Icc 1 U ×ˢ Icc 1 U).image (fun z => z.1 * z.2)

theorem divisorInterval_subset_products {U y : ℕ} (hy : 2 * y ≤ U) :
    divisorInterval (y * U) y ⊆ products U := by
  intro n hn
  obtain ⟨hnX, d, hdy, k, rfl⟩ := mem_divisorInterval.mp hn
  obtain ⟨hpos, hbound⟩ := mem_Icc.mp hnX
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hdy
  have hd : 0 < d := by omega
  have hk : 0 < k := by
    by_contra! h
    simp [show k = 0 by omega] at hpos
  have hkU : k ≤ U := by
    by_contra! h
    exact (not_lt_of_ge hbound) (lt_of_le_of_lt
      (Nat.mul_le_mul_right U hlo.le) (Nat.mul_lt_mul_of_pos_left h hd))
  exact mem_image.mpr ⟨(d, k), mem_product.mpr
    ⟨mem_Icc.mpr ⟨hd, hhi.trans hy⟩, mem_Icc.mpr ⟨hk, hkU⟩⟩, rfl⟩

private theorem mem_one_or_dyadic {a k : ℕ} (ha : 1 ≤ a) (hak : a ≤ 2 ^ k) :
    a = 1 ∨ ∃ j < k, 2 ^ j < a ∧ a ≤ 2 ^ (j + 1) := by
  induction k with
  | zero =>
    simp at hak
    exact Or.inl (by omega)
  | succ k ih =>
    by_cases h : a ≤ 2 ^ k
    · rcases ih h with h1 | ⟨j, hj, hl, hu⟩
      · exact Or.inl h1
      · exact Or.inr ⟨j, by omega, hl, hu⟩
    · exact Or.inr ⟨k, by omega, by omega, hak⟩

theorem products_card_le_dyadic_sum (U k : ℕ) (hU : U ≤ 2 ^ k) :
    (products U).card ≤ U + ∑ j ∈ range k, (divisorInterval (2 ^ (j + 1) * U) (2 ^ j)).card := by
  classical
  let layers := fun j : ℕ => divisorInterval (2 ^ (j + 1) * U) (2 ^ j)
  have cover : products U ⊆ Icc 1 U ∪ (range k).biUnion layers := by
    intro n hn
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hn
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨ha1, haU⟩ := mem_Icc.mp ha
    obtain ⟨hb1, hbU⟩ := mem_Icc.mp hb
    rcases mem_one_or_dyadic ha1 (haU.trans hU) with h | ⟨j, hj, hlo, hhi⟩
    · change a = 1 at h
      subst a
      exact mem_union_left _ (by simpa using hb)
    · apply mem_union_right
      apply mem_biUnion.mpr
      refine ⟨j, mem_range.mpr hj, mem_divisorInterval.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩⟩
      · exact Nat.mul_pos ha1 hb1
      · exact Nat.mul_le_mul hhi hbU
      · exact ⟨a, mem_Ioc.mpr ⟨hlo, by simpa [pow_succ, Nat.mul_comm] using hhi⟩, dvd_mul_right a b⟩
  calc
    (products U).card ≤ _ := card_le_card cover
    _ ≤ (Icc 1 U).card + ((range k).biUnion layers).card := card_union_le _ _
    _ ≤ U + ∑ j ∈ range k, (layers j).card := by
      simpa using Nat.add_le_add_left (card_biUnion_le (s := range k) (t := layers)) U

/-- Bounds for every table size, including sizes between consecutive powers of two. -/
theorem products_card_bounds (U : ℕ) :
    (divisorInterval ((U / 2) * U) (U / 2)).card ≤ (products U).card ∧
    (products U).card ≤ U + ∑ j ∈ range (Nat.clog 2 U),
      (divisorInterval (2 ^ (j + 1) * U) (2 ^ j)).card :=
  ⟨card_le_card (divisorInterval_subset_products (by omega)),
    products_card_le_dyadic_sum U _ (Nat.le_pow_clog (by decide) U)⟩

theorem products_card_pos {U : ℕ} (hU : 1 ≤ U) : 0 < (products U).card := by
  apply card_pos.mpr
  refine ⟨1, mem_image.mpr ⟨(1, 1), mem_product.mpr ⟨?_, ?_⟩, rfl⟩⟩ <;>
    exact mem_Icc.mpr ⟨le_rfl, hU⟩

theorem products_card_le_sq (U : ℕ) : (products U).card ≤ U ^ 2 := by
  unfold products
  simpa [card_product, pow_two] using
    (card_image_le (s := Icc 1 U ×ˢ Icc 1 U) (f := fun z : ℕ × ℕ => z.1 * z.2))

/-- A product outside the smaller table has a factor in the last divisor interval. -/
theorem products_card_step {U v : ℕ} (hUv : U ≤ 2 * v) :
    (products U).card ≤ (products v).card + (divisorInterval (U * U) v).card := by
  classical
  have cover : products U ⊆ products v ∪ divisorInterval (U * U) v := by
    intro n hn
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp hn
    obtain ⟨ha, hb⟩ := mem_product.mp hab
    obtain ⟨ha1, haU⟩ : 1 ≤ a ∧ a ≤ U := mem_Icc.mp ha
    obtain ⟨hb1, hbU⟩ : 1 ≤ b ∧ b ≤ U := mem_Icc.mp hb
    by_cases h : a ≤ v ∧ b ≤ v
    · exact mem_union_left _ (mem_image.mpr ⟨(a, b), mem_product.mpr
        ⟨mem_Icc.mpr ⟨ha1, h.1⟩, mem_Icc.mpr ⟨hb1, h.2⟩⟩, rfl⟩)
    · apply mem_union_right
      apply mem_divisorInterval.mpr
      refine ⟨mem_Icc.mpr ⟨Nat.mul_pos ha1 hb1, Nat.mul_le_mul haU hbU⟩, ?_⟩
      by_cases ha' : a ≤ v
      · exact ⟨b, mem_Ioc.mpr ⟨by omega, hbU.trans hUv⟩, dvd_mul_left b a⟩
      · exact ⟨a, mem_Ioc.mpr ⟨by omega, haU.trans hUv⟩, dvd_mul_right a b⟩
  exact (card_le_card cover).trans (card_union_le _ _)

noncomputable def fordExponent : ℝ := 1 - (1 + Real.log (Real.log 2)) / Real.log 2

noncomputable def logWeight (x : ℝ) : ℝ :=
  (Real.log x) ^ fordExponent * (Real.log (Real.log x)) ^ ((3 : ℝ) / 2)

private theorem exponent_bounds : 0 ≤ fordExponent ∧ fordExponent ≤ 1 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hh : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hll := Real.log_le_log (by norm_num : 0 < (1 : ℝ) / 2) hh
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at hll
  constructor
  · unfold fordExponent
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hl).mpr
    linarith [Real.log_le_sub_one_of_pos hl]
  · unfold fordExponent
    have : 0 ≤ (1 + Real.log (Real.log 2)) / Real.log 2 :=
      div_nonneg (by linarith [Real.log_two_lt_d9]) hl.le
    linarith

private theorem one_lt_log {x : ℝ} (hx : 16 ≤ x) : 1 < Real.log x := by
  have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ) ^ 4) (show (2 : ℝ)^4 ≤ x by norm_num; exact hx)
  rw [Real.log_pow] at h
  norm_num at h
  linarith [Real.log_two_gt_d9]

theorem logWeight_pos {x : ℝ} (hx : 16 ≤ x) : 0 < logWeight x :=
  mul_pos (Real.rpow_pos_of_pos (by linarith [one_lt_log hx]) _)
    (Real.rpow_pos_of_pos (Real.log_pos (one_lt_log hx)) _)

theorem logWeight_mono {x y : ℝ} (hx : 16 ≤ x) (hxy : x ≤ y) :
    logWeight x ≤ logWeight y := by
  have hlx : 0 < Real.log x := by linarith [one_lt_log hx]
  have hlog := Real.log_le_log (by linarith : 0 < x) hxy
  have hloglog := Real.log_le_log hlx hlog
  apply mul_le_mul
  · exact Real.rpow_le_rpow hlx.le hlog exponent_bounds.1
  · exact Real.rpow_le_rpow (Real.log_pos (one_lt_log hx)).le hloglog (by norm_num)
  · exact Real.rpow_nonneg (Real.log_pos (one_lt_log hx)).le _
  · exact Real.rpow_nonneg (hlx.le.trans hlog) _

/-- The weight grows by a factor of at most two on a sufficiently large dyadic step. -/
theorem logWeight_double {x : ℝ} (hx : 65536 ≤ x) : logWeight (2 * x) ≤ 2 * logWeight x := by
  have h16 : 16 ≤ x := by linarith
  have hl : 8 ≤ Real.log x := by
    have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ)^16)
      (show (2 : ℝ)^16 ≤ x by norm_num; exact hx)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  have hll : 1 ≤ Real.log (Real.log x) := by
    have h := Real.log_le_log (by norm_num : 0 < (2 : ℝ)^3) (show (2 : ℝ)^3 ≤ Real.log x by norm_num; exact hl)
    rw [Real.log_pow] at h
    norm_num at h
    linarith [Real.log_two_gt_d9]
  let r : ℝ := 9 / 8
  have hr : 1 ≤ r := by norm_num [r]
  have hr0 : 0 < r := by linarith
  have hx0 : 0 < x := by linarith
  have hl2 : Real.log (2*x) ≤ r * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    dsimp [r]
    linarith [Real.log_two_lt_d9]
  have hl20 : 0 < Real.log (2*x) := Real.log_pos (by linarith)
  have hll2 : Real.log (Real.log (2*x)) ≤ r * Real.log (Real.log x) := by
    have h := Real.log_le_log hl20 hl2
    rw [Real.log_mul hr0.ne' (by linarith : Real.log x ≠ 0)] at h
    have hlogr := Real.log_le_sub_one_of_pos hr0
    dsimp [r] at hlogr ⊢
    linarith
  have hpow {a b s n : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ≤ r*b)
      (hs : 0 ≤ s) (hn : s ≤ n) : a^s ≤ r^n * b^s := by
    calc
      a^s ≤ (r*b)^s := Real.rpow_le_rpow ha h hs
      _ = r^s * b^s := Real.mul_rpow hr0.le hb
      _ ≤ r^n * b^s := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hr hn) (Real.rpow_nonneg hb s)
  have ha := hpow hl20.le (by linarith : 0 ≤ Real.log x) hl2 exponent_bounds.1 exponent_bounds.2
  have hb := hpow (Real.log_pos (one_lt_log (show 16 ≤ 2*x by linarith))).le
    (by linarith : 0 ≤ Real.log (Real.log x)) hll2 (by norm_num : 0 ≤ (3:ℝ)/2)
    (by norm_num : (3:ℝ)/2 ≤ (2:ℝ))
  rw [Real.rpow_one] at ha
  norm_num only [Real.rpow_two] at hb
  have hh := mul_le_mul ha hb (Real.rpow_nonneg (Real.log_pos (one_lt_log (show 16 ≤ 2*x by linarith))).le _)
    (mul_nonneg hr0.le (Real.rpow_nonneg (by linarith : 0 ≤ Real.log x) _))
  unfold logWeight
  calc
    _ ≤ _ := hh
    _ = r^3 * logWeight x := by unfold logWeight; ring
    _ ≤ 2 * logWeight x := mul_le_mul_of_nonneg_right (by norm_num [r]) (logWeight_pos h16).le

/-- The large-parameter part of equation (1.1) in Ford's dyadic divisor paper. -/
def DivisorIntervalEstimate : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ Y : ℕ, ∀ y X : ℕ, Y ≤ y → y * y ≤ X →
    a * (X : ℝ) / logWeight y ≤ ((divisorInterval X y).card : ℝ) ∧
    ((divisorInterval X y).card : ℝ) ≤ b * (X : ℝ) / logWeight y

/-- Only the slice X = 4y² of the divisor problem is needed for the multiplication table. -/
def DivisorDiagonalEstimate : Prop :=
  ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∃ Y : ℕ, ∀ y : ℕ, Y ≤ y →
    a * (y : ℝ)^2 / logWeight y ≤ ((divisorInterval (4*y^2) y).card : ℝ) ∧
    ((divisorInterval (4*y^2) y).card : ℝ) ≤ b * (y : ℝ)^2 / logWeight y

theorem divisorInterval_mono {X Z : ℕ} (hXZ : X ≤ Z) (y : ℕ) :
    divisorInterval X y ⊆ divisorInterval Z y := by
  intro n hn
  obtain ⟨h, hd⟩ := mem_divisorInterval.mp hn
  exact mem_divisorInterval.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp h).1, (mem_Icc.mp h).2.trans hXZ⟩, hd⟩

theorem diagonal_of_uniform (h : DivisorIntervalEstimate) : DivisorDiagonalEstimate := by
  obtain ⟨a, b, ha, hb, Y, H⟩ := h
  refine ⟨4*a, 4*b, by positivity, by positivity, Y, ?_⟩
  intro y hy
  have hh := H y (4*y^2) hy (by nlinarith only [Nat.zero_le (y^2)])
  push_cast at hh
  simpa only [mul_assoc, mul_left_comm, mul_comm] using hh

private theorem upper_shrink {u v B b : ℝ} (hv : 0 ≤ v)
    (hr : 5*v ≤ 3*u) (hB : 0 ≤ B) (hBb : 8*b ≤ B) :
    2 * (B*v^2 + b*u^2) ≤ B*u^2 := by
  have hs := mul_self_le_mul_self (by positivity : 0 ≤ 5*v) hr
  have hv2 : 8*v^2 ≤ 3*u^2 := by nlinarith [sq_nonneg u]
  nlinarith [mul_le_mul_of_nonneg_left hv2 hB, mul_le_mul_of_nonneg_right hBb (sq_nonneg u)]

/-- Transfer the diagonal divisor bounds to every integer table size in the frozen range. -/
theorem ford_multiplication_table_of_diagonal (hFord : DivisorDiagonalEstimate) :
    ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧
      let γ : ℝ := 1 - (1 + Real.log (Real.log 2)) / Real.log 2
      ∀ U : ℕ, 16 ≤ U →
        let M_U : ℝ := (((Finset.Icc 1 U ×ˢ Finset.Icc 1 U).image (fun z => z.1 * z.2)).card : ℝ)
        let denom : ℝ := (Real.log (U : ℝ)) ^ γ * (Real.log (Real.log (U : ℝ))) ^ ((3 : ℝ) / 2)
        C₁ * (U : ℝ) ^ 2 / denom ≤ M_U ∧ M_U ≤ C₂ * (U : ℝ) ^ 2 / denom := by
  obtain ⟨a, b, ha, hb, Y, h⟩ := hFord
  let T := 4 * (max Y 65536 + 1)
  have hT : 16 ≤ T := by dsimp [T]; omega
  have hTR : (16 : ℝ) ≤ T := by exact_mod_cast hT
  let A := min (a/25) (logWeight 16 / (T : ℝ)^2)
  let B := max (8*b) (logWeight T)
  have hA : 0 < A := lt_min (by positivity) (div_pos (logWeight_pos le_rfl) (by positivity))
  have hB : 0 < B := lt_of_lt_of_le (by positivity : 0 < 8*b) (le_max_left _ _)
  have hABase (u : ℕ) (hu : 16 ≤ u) (huT : u ≤ T) :
      A*(u : ℝ)^2 ≤ ((products u).card : ℝ)*logWeight u := by
    have hur : (16 : ℝ) ≤ u := by exact_mod_cast hu
    have hut : (u : ℝ) ≤ T := by exact_mod_cast huT
    have hm : (1 : ℝ) ≤ (products u).card := by exact_mod_cast products_card_pos (by omega : 1 ≤ u)
    have hAT : A*(T : ℝ)^2 ≤ logWeight 16 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    calc
      A*(u : ℝ)^2 ≤ A*(T : ℝ)^2 := by gcongr
      _ ≤ logWeight 16 := hAT
      _ ≤ logWeight u := logWeight_mono le_rfl hur
      _ ≤ ((products u).card : ℝ)*logWeight u := le_mul_of_one_le_left (logWeight_pos hur).le hm
  have hBBase (u : ℕ) (hu : 16 ≤ u) (huT : u ≤ T) :
      ((products u).card : ℝ)*logWeight u ≤ B*(u : ℝ)^2 := by
    have hur : (16 : ℝ) ≤ u := by exact_mod_cast hu
    have hut : (u : ℝ) ≤ T := by exact_mod_cast huT
    have hm : ((products u).card : ℝ) ≤ (u : ℝ)^2 := by exact_mod_cast products_card_le_sq u
    have hw : logWeight u ≤ B := (logWeight_mono hur hut).trans (le_max_right _ _)
    simpa [mul_comm] using mul_le_mul hm hw (logWeight_pos hur).le (sq_nonneg (u : ℝ))
  have hlo (u : ℕ) (hu : 16 ≤ u) : A*(u : ℝ)^2 ≤ ((products u).card : ℝ)*logWeight u := by
    by_cases hsmall : u ≤ T
    · exact hABase u hu hsmall
    let v := u / 4
    have hv : Y ≤ v ∧ 16 ≤ v ∧ v ≤ u ∧ 4*v ≤ u ∧ u ≤ 5*v := by
      dsimp [v, T] at *; omega
    have hvr : (16 : ℝ) ≤ v := by exact_mod_cast hv.2.1
    have hvu : (u : ℝ) ≤ 5*(v : ℝ) := by exact_mod_cast hv.2.2.2.2
    have hx : 4*v^2 ≤ v*u := by nlinarith only [Nat.mul_le_mul_left v hv.2.2.2.1]
    have hsub := (divisorInterval_mono hx v).trans
      (divisorInterval_subset_products (by omega : 2*v ≤ u))
    have hcard : ((divisorInterval (4*v^2) v).card : ℝ) ≤ (products u).card := by
      exact_mod_cast card_le_card hsub
    have hL := (div_le_iff₀ (logWeight_pos hvr)).mp (h v hv.1).1
    calc
      A*(u : ℝ)^2 ≤ a*(v : ℝ)^2 := by
        have ha' : A ≤ a/25 := min_le_left _ _
        have hsq : (u : ℝ)^2 ≤ 25*(v : ℝ)^2 := by
          nlinarith only [mul_self_le_mul_self (Nat.cast_nonneg u) hvu]
        nlinarith only [mul_le_mul_of_nonneg_right ha' (sq_nonneg (u:ℝ)),
          mul_le_mul_of_nonneg_left hsq ha.le]
      _ ≤ _ := hL
      _ ≤ _ := mul_le_mul hcard (logWeight_mono hvr (by exact_mod_cast hv.2.2.1))
        (logWeight_pos hvr).le (Nat.cast_nonneg _)
  have hup (u : ℕ) : 16 ≤ u → ((products u).card : ℝ)*logWeight u ≤ B*(u : ℝ)^2 := by
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu
      by_cases hsmall : u ≤ T
      · exact hBBase u hu hsmall
      let v := (u+1)/2
      have hv : Y ≤ v ∧ 65536 ≤ v ∧ v < u ∧ u ≤ 2*v ∧ 5*v ≤ 3*u := by
        dsimp [v, T] at *; omega
      have hv16 : 16 ≤ v := by omega
      have hvr : (16 : ℝ) ≤ v := by exact_mod_cast hv16
      have hx : u*u ≤ 4*v^2 := by nlinarith only [Nat.mul_le_mul hv.2.2.2.1 hv.2.2.2.1]
      have hcount : ((divisorInterval (u*u) v).card : ℝ) ≤ (divisorInterval (4*v^2) v).card := by
        exact_mod_cast card_le_card (divisorInterval_mono hx v)
      have hH := (mul_le_mul_of_nonneg_right hcount (logWeight_pos hvr).le).trans
        ((le_div_iff₀ (logWeight_pos hvr)).mp (h v hv.1).2)
      have hbu : b*(v : ℝ)^2 ≤ b*(u : ℝ)^2 := by
        have : (v : ℝ) ≤ u := by exact_mod_cast hv.2.2.1.le
        gcongr
      have hweight : logWeight u ≤ 2*logWeight v := by
        apply (logWeight_mono (by exact_mod_cast hu) (show (u : ℝ) ≤ 2*(v : ℝ) by exact_mod_cast hv.2.2.2.1)).trans
        simpa using logWeight_double (by exact_mod_cast hv.2.1 : (65536 : ℝ) ≤ v)
      have hstep : ((products u).card : ℝ) ≤ (products v).card + ((divisorInterval (u*u) v).card : ℝ) := by
        exact_mod_cast products_card_step hv.2.2.2.1
      calc
        ((products u).card : ℝ)*logWeight u ≤
            ((products v).card + ((divisorInterval (u*u) v).card : ℝ))*(2*logWeight v) :=
          mul_le_mul hstep hweight (logWeight_pos (by exact_mod_cast hu)).le (by positivity)
        _ ≤ 2*(B*(v : ℝ)^2 + b*(u : ℝ)^2) := by linarith [ih v hv.2.2.1 hv16, hH.trans hbu]
        _ ≤ _ := upper_shrink (Nat.cast_nonneg v)
          (by exact_mod_cast hv.2.2.2.2) hB.le (le_max_left _ _)
  refine ⟨A, B, hA, hB, ?_⟩
  dsimp only
  intro u hu
  change A*(u : ℝ)^2/logWeight u ≤ ((products u).card : ℝ) ∧
    ((products u).card : ℝ) ≤ B*(u : ℝ)^2/logWeight u
  have hw := logWeight_pos (by exact_mod_cast hu : (16 : ℝ) ≤ u)
  exact ⟨(div_le_iff₀ hw).mpr (hlo u hu), (le_div_iff₀ hw).mpr (hup u hu)⟩

end Conjectures.Goldbach.Ford
