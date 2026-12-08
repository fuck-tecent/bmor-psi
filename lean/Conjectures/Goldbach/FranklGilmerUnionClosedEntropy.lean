import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace Conjectures.Goldbach.FranklGilmerAux

open scoped Classical

private noncomputable def binEnt (p : ℝ) : ℝ :=
  if p ≤ 0 ∨ 1 ≤ p then 0 else -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p)

private noncomputable def shannon {α : Type} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a : α, if p a ≤ 0 then 0 else -p a * Real.logb 2 (p a)

private noncomputable def hNat (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

private noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2
private noncomputable def psi : ℝ := (Real.sqrt 5 - 1) / 2

private lemma log_two_pos : (0 : ℝ) < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma sqrt5_sq : Real.sqrt 5 ^ 2 = 5 :=
  Real.sq_sqrt (by norm_num)

private lemma two_lt_sqrt5 : (2 : ℝ) < Real.sqrt 5 := by
  have h : (2 : ℝ) ^ 2 < Real.sqrt 5 ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma sqrt5_lt_three : Real.sqrt 5 < 3 := by
  have h : Real.sqrt 5 ^ 2 < (3 : ℝ) ^ 2 := by rw [sqrt5_sq]; norm_num
  nlinarith [Real.sqrt_nonneg 5]

private lemma phi_pos : 0 < phi := by
  unfold phi; linarith [two_lt_sqrt5]

private lemma phi_lt_two : phi < 2 := by
  unfold phi; linarith [sqrt5_lt_three]

private lemma psi_pos : 0 < psi := by
  unfold psi; linarith [two_lt_sqrt5]

private lemma psi_lt_one : psi < 1 := by
  unfold psi; linarith [sqrt5_lt_three]

private lemma phi_mul_psi : phi * psi = 1 := by
  unfold phi psi
  have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  nlinarith

private lemma psi_sq : psi ^ 2 = 1 - psi := by
  unfold psi
  have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
  nlinarith

private lemma one_sub_psi_sq : 1 - psi ^ 2 = psi := by
  linarith [psi_sq]

private lemma one_sub_threshold : 1 - (3 - Real.sqrt 5) / 2 = psi := by
  unfold psi; ring

/-! ### Section 1: Binary entropy and concavity -/

private lemma binEnt_eq_hNat_div {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    binEnt x = hNat x / Real.log 2 := by
  unfold binEnt hNat Real.negMulLog
  by_cases h01 : x ≤ 0 ∨ 1 ≤ x
  · simp only [h01, ite_true]
    rcases h01 with h0 | h1
    · have hx : x = 0 := le_antisymm h0 hx0
      subst hx; simp
    · have hx : x = 1 := le_antisymm hx1 h1
      subst hx; simp
  · simp only [h01, ite_false]
    unfold Real.logb
    ring

private lemma hNat_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ hNat x := by
  unfold hNat Real.negMulLog
  have h1 : 0 ≤ -(x * Real.log x) := by
    by_cases h : x = 0
    · subst h; simp
    · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h)
      have hlog : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
      nlinarith
  have h2 : 0 ≤ -((1 - x) * Real.log (1 - x)) := by
    by_cases h : 1 - x = 0
    · rw [h]; simp
    · have hpos : 0 < 1 - x := lt_of_le_of_ne (by linarith) (Ne.symm h)
      have hlog : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
      nlinarith
  linarith

private lemma binEnt_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEnt x := by
  rw [binEnt_eq_hNat_div hx0 hx1]
  exact div_nonneg (hNat_nonneg hx0 hx1) (le_of_lt log_two_pos)

private lemma hNat_concave : ConcaveOn ℝ (Set.Icc 0 1) hNat := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have h1 := Real.concaveOn_negMulLog.2 (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr hy.1) ha hb hab
  have h2 := Real.concaveOn_negMulLog.2
    (Set.mem_Ici.mpr (by linarith [hx.2] : (0 : ℝ) ≤ 1 - x))
    (Set.mem_Ici.mpr (by linarith [hy.2] : (0 : ℝ) ≤ 1 - y)) ha hb hab
  have hcomb : a • (1 - x) + b • (1 - y) = 1 - (a • x + b • y) := by
    simp only [smul_eq_mul]; nlinarith
  rw [hcomb] at h2
  simp only [hNat, smul_eq_mul] at h1 h2 ⊢
  linarith

private lemma binEnt_concaveOn : ConcaveOn ℝ (Set.Icc 0 1) binEnt := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy a b ha hb hab
  have hxy0 : 0 ≤ a * x + b * y := by nlinarith [hx.1, hy.1]
  have hxy1 : a * x + b * y ≤ 1 := by nlinarith [hx.2, hy.2]
  simp only [smul_eq_mul]
  rw [binEnt_eq_hNat_div hx.1 hx.2, binEnt_eq_hNat_div hy.1 hy.2, binEnt_eq_hNat_div hxy0 hxy1]
  have hstep := hNat_concave.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hstep
  have hlog := log_two_pos
  have hrew : a * (hNat x / Real.log 2) + b * (hNat y / Real.log 2) =
      (a * hNat x + b * hNat y) / Real.log 2 := by ring
  rw [hrew]
  exact div_le_div_of_nonneg_right hstep (le_of_lt hlog)

private lemma binEnt_concave_pair (p q t : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t * binEnt p + (1 - t) * binEnt q ≤ binEnt (t * p + (1 - t) * q) := by
  have h := binEnt_concaveOn.2 ⟨hp0, hp1⟩ ⟨hq0, hq1⟩ ht0 (by linarith : (0 : ℝ) ≤ 1 - t) (by ring)
  simpa only [smul_eq_mul] using h

/-! ### Section 2: Gibbs inequality and Shannon subadditivity -/

private lemma gibbs_ineq {α : Type} [Fintype α] (p q : α → ℝ)
    (hp0 : ∀ a, 0 ≤ p a) (hp1 : ∑ a : α, p a = 1)
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a : α, q a ≤ 1)
    (hsupp : ∀ a, 0 < p a → 0 < q a) :
    shannon p ≤ ∑ a : α, if p a ≤ 0 then 0 else -p a * Real.logb 2 (q a) := by
  have hlog2 := log_two_pos
  have hterm : ∀ a : α,
      (if p a ≤ 0 then 0 else -p a * Real.log (p a)) -
      (if p a ≤ 0 then 0 else -p a * Real.log (q a)) ≤ q a - p a := by
    intro a
    by_cases hpa : p a ≤ 0
    · simp only [hpa, ite_true]
      have hpeq : p a = 0 := le_antisymm hpa (hp0 a)
      linarith [hq0 a]
    · simp only [hpa, ite_false]
      have hppos : 0 < p a := lt_of_not_ge hpa
      have hqpos : 0 < q a := hsupp a hppos
      have hle : Real.log (q a / p a) ≤ q a / p a - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hqpos hppos)
      rw [Real.log_div (ne_of_gt hqpos) (ne_of_gt hppos)] at hle
      have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hppos)
      have hr : p a * (q a / p a - 1) = q a - p a := by field_simp
      linarith
  have hsum : ∑ a : α, ((if p a ≤ 0 then 0 else -p a * Real.log (p a)) -
      (if p a ≤ 0 then 0 else -p a * Real.log (q a))) ≤ ∑ a : α, (q a - p a) :=
    Finset.sum_le_sum (fun a _ => hterm a)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hp1] at hsum
  have hnat : (∑ a : α, if p a ≤ 0 then 0 else -p a * Real.log (p a)) ≤
      ∑ a : α, if p a ≤ 0 then 0 else -p a * Real.log (q a) := by linarith
  have hdiv := div_le_div_of_nonneg_right hnat (le_of_lt hlog2)
  rw [Finset.sum_div, Finset.sum_div] at hdiv
  unfold shannon
  refine le_trans (le_of_eq ?_) (le_trans hdiv (le_of_eq ?_))
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hpa : p a ≤ 0
    · simp [hpa]
    · simp only [hpa, ite_false, Real.logb]; ring
  · refine Finset.sum_congr rfl (fun a _ => ?_)
    by_cases hpa : p a ≤ 0
    · simp [hpa]
    · simp only [hpa, ite_false, Real.logb]; ring

private lemma shannon_subadd (m n : ℕ) (μ : Fin m × Fin n → ℝ)
    (hμ0 : ∀ z, 0 ≤ μ z) (hμ1 : ∑ z : Fin m × Fin n, μ z = 1) :
    shannon μ ≤
      shannon (fun i : Fin m => ∑ j : Fin n, μ (i, j)) +
      shannon (fun j : Fin n => ∑ i : Fin m, μ (i, j)) := by
  let μ1 : Fin m → ℝ := fun i => ∑ j : Fin n, μ (i, j)
  let μ2 : Fin n → ℝ := fun j => ∑ i : Fin m, μ (i, j)
  have hμ1_nn : ∀ i, 0 ≤ μ1 i := fun i => Finset.sum_nonneg (fun j _ => hμ0 (i, j))
  have hμ2_nn : ∀ j, 0 ≤ μ2 j := fun j => Finset.sum_nonneg (fun i _ => hμ0 (i, j))
  have hμ1_sum : ∑ i : Fin m, μ1 i = 1 := by
    simpa [μ1, Fintype.sum_prod_type] using hμ1
  have hμ2_sum : ∑ j : Fin n, μ2 j = 1 := by
    simpa [μ2, Fintype.sum_prod_type_right] using hμ1
  let prodμ : Fin m × Fin n → ℝ := fun z => μ1 z.1 * μ2 z.2
  have hprod_nn : ∀ z, 0 ≤ prodμ z := fun z => mul_nonneg (hμ1_nn z.1) (hμ2_nn z.2)
  have hprod_sum : ∑ z : Fin m × Fin n, prodμ z ≤ 1 := by
    have heq : ∑ z : Fin m × Fin n, prodμ z = (∑ i : Fin m, μ1 i) * (∑ j : Fin n, μ2 j) := by
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.mul_sum]
    rw [heq, hμ1_sum, hμ2_sum, one_mul]
  have hsupp : ∀ z : Fin m × Fin n, 0 < μ z → 0 < prodμ z := by
    intro ⟨i, j⟩ hpos
    have h1 : μ (i, j) ≤ μ1 i :=
      Finset.single_le_sum (fun j' _ => hμ0 (i, j')) (Finset.mem_univ j)
    have h2 : μ (i, j) ≤ μ2 j :=
      Finset.single_le_sum (fun i' _ => hμ0 (i', j)) (Finset.mem_univ i)
    exact mul_pos (lt_of_lt_of_le hpos h1) (lt_of_lt_of_le hpos h2)
  have hgibbs := gibbs_ineq μ prodμ hμ0 hμ1 hprod_nn hprod_sum hsupp
  have hsplit : (∑ z : Fin m × Fin n, if μ z ≤ 0 then 0 else -μ z * Real.logb 2 (prodμ z)) =
      shannon μ1 + shannon μ2 := by
    have hterm : ∀ z : Fin m × Fin n,
        (if μ z ≤ 0 then 0 else -μ z * Real.logb 2 (prodμ z)) =
        (if μ1 z.1 ≤ 0 then 0 else -μ z * Real.logb 2 (μ1 z.1)) +
        (if μ2 z.2 ≤ 0 then 0 else -μ z * Real.logb 2 (μ2 z.2)) := by
      intro ⟨i, j⟩
      by_cases hμz : μ (i, j) ≤ 0
      · have hzeq : μ (i, j) = 0 := le_antisymm hμz (hμ0 (i, j))
        simp [hzeq]
      · have hpos : 0 < μ (i, j) := lt_of_not_ge hμz
        have h1pos : 0 < μ1 i := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun j' _ => hμ0 (i, j')) (Finset.mem_univ j))
        have h2pos : 0 < μ2 j := lt_of_lt_of_le hpos
          (Finset.single_le_sum (fun i' _ => hμ0 (i', j)) (Finset.mem_univ i))
        have h1n : ¬ μ1 i ≤ 0 := not_le.mpr h1pos
        have h2n : ¬ μ2 j ≤ 0 := not_le.mpr h2pos
        simp only [hμz, h1n, h2n, ite_false, prodμ, Real.logb_mul (ne_of_gt h1pos) (ne_of_gt h2pos)]
        ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      by_cases h1 : μ1 i ≤ 0
      · simp [h1]
      · simp only [h1, ite_false, neg_mul]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
    · rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h2 : μ2 j ≤ 0
      · simp [h2]
      · simp only [h2, ite_false, neg_mul]
        rw [Finset.sum_neg_distrib, ← Finset.sum_mul]
  linarith

private lemma shannon_le_logb_card {α : Type} [Fintype α] (q : α → ℝ) (S : Finset α)
    (hSne : S.Nonempty) (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a : α, q a = 1)
    (hsupp : ∀ a, a ∉ S → q a = 0) :
    shannon q ≤ Real.logb 2 (S.card : ℝ) := by
  have hcard_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  let u : α → ℝ := fun a => if a ∈ S then ((S.card : ℝ))⁻¹ else 0
  have hu0 : ∀ a, 0 ≤ u a := by
    intro a; by_cases ha : a ∈ S
    · simp [u, ha, inv_nonneg.mpr (le_of_lt hcard_pos)]
    · simp [u, ha]
  have hu1 : ∑ a : α, u a ≤ 1 := by
    have heq : ∑ a : α, u a = ∑ a ∈ S, ((S.card : ℝ))⁻¹ := by
      simp [u, Finset.sum_ite_mem]
    rw [heq, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard_pos)]
  have hsu : ∀ a, 0 < q a → 0 < u a := by
    intro a hpos
    have ha : a ∈ S := by
      by_contra hna
      linarith [hsupp a hna]
    simp [u, ha, inv_pos.mpr hcard_pos]
  have hgibbs := gibbs_ineq q u hq0 hq1 hu0 hu1 hsu
  have hrhs : (∑ a : α, if q a ≤ 0 then 0 else -q a * Real.logb 2 (u a)) =
      Real.logb 2 (S.card : ℝ) := by
    have hterm : ∀ a : α,
        (if q a ≤ 0 then 0 else -q a * Real.logb 2 (u a)) = q a * Real.logb 2 (S.card : ℝ) := by
      intro a
      by_cases hqa : q a ≤ 0
      · have hqeq : q a = 0 := le_antisymm hqa (hq0 a)
        simp [hqeq]
      · have hqpos : 0 < q a := lt_of_not_ge hqa
        have ha : a ∈ S := by
          by_contra hna; linarith [hsupp a hna]
        simp only [hqa, ite_false, u, ha, ite_true, Real.logb_inv]
        ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, hq1, one_mul]
  linarith

/-! ### Section 3: Boppana 1D golden-ratio binary entropy inequality -/

private noncomputable def qFun (x : ℝ) : ℝ := hNat x / x
private noncomputable def DFun (x : ℝ) : ℝ := qFun (x ^ 2) - phi * qFun x
private noncomputable def NFun (x : ℝ) : ℝ :=
  2 * Real.log (1 - x ^ 2) - phi * x * Real.log (1 - x)
private noncomputable def N1Fun (x : ℝ) : ℝ :=
  -4 * x / (1 - x ^ 2) - phi * Real.log (1 - x) + phi * x / (1 - x)
private noncomputable def PFun (x : ℝ) : ℝ :=
  phi * (1 + x) ^ 2 * (2 - x) - 4 * (1 + x ^ 2)
private noncomputable def N2Fun (x : ℝ) : ℝ :=
  PFun x / (1 - x ^ 2) ^ 2

private lemma hasDerivAt_negMulLog {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt Real.negMulLog (-Real.log x - 1) x := by
  have hd := (hasDerivAt_id x).neg.mul (Real.hasDerivAt_log hx)
  convert hd using 1
  · ext t; simp only [Real.negMulLog, Pi.mul_apply, Pi.neg_apply, id_eq]
  · simp only [Pi.neg_apply, id_eq]; field_simp [hx]; ring

private lemma hasDerivAt_hNat {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt hNat (Real.log (1 - x) - Real.log x) x := by
  have h1 : HasDerivAt Real.negMulLog (-Real.log x - 1) x :=
    hasDerivAt_negMulLog (ne_of_gt hx0)
  have h1x : 1 - x ≠ 0 := by linarith
  have hinner : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
    · ext t; rfl
    · ring
  have h2 : HasDerivAt (fun t => Real.negMulLog (1 - t)) (Real.log (1 - x) + 1) x := by
    convert (hasDerivAt_negMulLog h1x).comp x hinner using 1
    · ext t; rfl
    · ring
  convert h1.add h2 using 1
  · ext t; rfl
  · ring

private lemma hasDerivAt_qFun {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt qFun (Real.log (1 - x) / x ^ 2) x := by
  have hd := (hasDerivAt_hNat hx0 hx1).div (hasDerivAt_id x) (ne_of_gt hx0)
  convert hd using 1
  · ext t; rfl
  · simp only [id_eq, hNat, Real.negMulLog]
    field_simp [ne_of_gt hx0]
    ring

private lemma hasDerivAt_DFun {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt DFun (NFun x / x ^ 3) x := by
  have hx2_0 : 0 < x ^ 2 := by positivity
  have hx2_1 : x ^ 2 < 1 := by nlinarith
  have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
    simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun t => qFun (t ^ 2)) (Real.log (1 - x ^ 2) / (x ^ 2) ^ 2 * (2 * x)) x :=
    HasDerivAt.comp x (hasDerivAt_qFun hx2_0 hx2_1) hsq
  have h2 : HasDerivAt (fun t => phi * qFun t) (phi * (Real.log (1 - x) / x ^ 2)) x :=
    (hasDerivAt_qFun hx0 hx1).const_mul phi
  convert h1.sub h2 using 1
  · ext t; rfl
  · unfold NFun
    field_simp [ne_of_gt hx0]

private lemma hasDerivAt_NFun {x : ℝ} (hx_gt : -1 < x) (hx_lt : x < 1) :
    HasDerivAt NFun (N1Fun x) x := by
  have h1x : 1 - x ≠ 0 := by linarith
  have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (hasDerivAt_const x (1 : ℝ)).sub hsq using 1
    ring
  have hl1 : HasDerivAt (fun t : ℝ => 2 * Real.log (1 - t ^ 2))
      (2 * (-(2 * x) / (1 - x ^ 2))) x :=
    (hd1.log h1x2).const_mul 2
  have hd2 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
    · ext t; rfl
    · ring
  have hl2 : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - x)) x :=
    hd2.log h1x
  have hmul : HasDerivAt (fun t : ℝ => phi * t * Real.log (1 - t))
      (phi * Real.log (1 - x) + phi * x * (-1 / (1 - x))) x := by
    have hlin : HasDerivAt (fun t : ℝ => phi * t) phi x := by
      simpa using (hasDerivAt_id x).const_mul phi
    exact hlin.mul hl2
  convert hl1.sub hmul using 1
  · ext t; rfl
  · unfold N1Fun
    field_simp [h1x, h1x2]
    ring

private lemma hasDerivAt_N1Fun {x : ℝ} (hx_gt : -1 < x) (hx_lt : x < 1) :
    HasDerivAt N1Fun (N2Fun x) x := by
  have h1x : 1 - x ≠ 0 := by linarith
  have h1x2 : 1 - x ^ 2 ≠ 0 := by nlinarith
  have hd_denom1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-(2 * x)) x := by
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    convert (hasDerivAt_const x (1 : ℝ)).sub hsq using 1
    ring
  have ht1 : HasDerivAt (fun t : ℝ => -4 * t / (1 - t ^ 2))
      ((-4 * (1 - x ^ 2) - (-4 * x) * (-(2 * x))) / (1 - x ^ 2) ^ 2) x := by
    have hnum : HasDerivAt (fun t : ℝ => -4 * t) (-4) x := by
      simpa using (hasDerivAt_id x).const_mul (-4 : ℝ)
    exact hnum.div hd_denom1 h1x2
  have hd_1x : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x) using 1
    · ext t; rfl
    · ring
  have ht2 : HasDerivAt (fun t : ℝ => phi * Real.log (1 - t)) (phi * (-1 / (1 - x))) x :=
    (hd_1x.log h1x).const_mul phi
  have ht3 : HasDerivAt (fun t : ℝ => phi * t / (1 - t))
      ((phi * (1 - x) - phi * x * (-1)) / (1 - x) ^ 2) x := by
    have hnum : HasDerivAt (fun t : ℝ => phi * t) phi x := by
      simpa using (hasDerivAt_id x).const_mul phi
    exact hnum.div hd_1x h1x
  convert (ht1.sub ht2).add ht3 using 1
  · ext t; rfl
  · unfold N2Fun PFun
    field_simp [h1x, h1x2]
    ring

private lemma hasDerivAt_PFun (x : ℝ) :
    HasDerivAt PFun (-3 * phi * x ^ 2 - 8 * x + 3 * phi) x := by
  have hpoly : PFun = fun t : ℝ => -phi * t ^ 3 - 4 * t ^ 2 + 3 * phi * t + (2 * phi - 4) := by
    ext t; unfold PFun; ring
  rw [hpoly]
  have h3 : HasDerivAt (fun t : ℝ => -phi * t ^ 3) (-phi * (3 * x ^ 2)) x := by
    simpa using (hasDerivAt_pow 3 x).const_mul (-phi)
  have h2 : HasDerivAt (fun t : ℝ => 4 * t ^ 2) (4 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (4 : ℝ)
  have h1 : HasDerivAt (fun t : ℝ => 3 * phi * t) (3 * phi) x := by
    simpa using (hasDerivAt_id x).const_mul (3 * phi)
  convert ((h3.sub h2).add h1).add (hasDerivAt_const x (2 * phi - 4)) using 1
  ring

private lemma hasDerivAt_PFun_deriv (x : ℝ) :
    HasDerivAt (fun t : ℝ => -3 * phi * t ^ 2 - 8 * t + 3 * phi) (-6 * phi * x - 8) x := by
  have h2 : HasDerivAt (fun t : ℝ => -3 * phi * t ^ 2) (-3 * phi * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul (-3 * phi)
  have h1 : HasDerivAt (fun t : ℝ => 8 * t) 8 x := by
    simpa using (hasDerivAt_id x).const_mul (8 : ℝ)
  convert (h2.sub h1).add (hasDerivAt_const x (3 * phi)) using 1
  ring

private lemma PFun_continuous : Continuous PFun :=
  continuous_iff_continuousAt.mpr (fun x => (hasDerivAt_PFun x).continuousAt)

private lemma PFun_strictConcave : StrictConcaveOn ℝ (Set.Icc 0 1) PFun := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc 0 1) PFun_continuous.continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  have hderiv_eq : deriv PFun = fun t => -3 * phi * t ^ 2 - 8 * t + 3 * phi := by
    ext t; exact (hasDerivAt_PFun t).deriv
  change deriv (deriv PFun) x < 0
  rw [hderiv_eq, (hasDerivAt_PFun_deriv x).deriv]
  nlinarith [phi_pos, hx.1]

private lemma PFun_zero_neg : PFun 0 < 0 := by
  unfold PFun; linarith [phi_lt_two]

private lemma PFun_one_neg : PFun 1 < 0 := by
  unfold PFun; linarith [phi_lt_two]

private lemma PFun_psi_pos : 0 < PFun psi := by
  have hval : PFun psi = (2 - psi) * (Real.sqrt 5 - 2) := by
    unfold PFun phi psi
    have h5 : Real.sqrt 5 ^ 2 = 5 := sqrt5_sq
    nlinarith
  rw [hval]
  exact mul_pos (by linarith [psi_lt_one]) (by linarith [two_lt_sqrt5])

private lemma NFun_zero : NFun 0 = 0 := by
  unfold NFun; simp

private lemma N1Fun_zero : N1Fun 0 = 0 := by
  unfold N1Fun; simp

private lemma NFun_psi : NFun psi = 0 := by
  unfold NFun
  rw [one_sub_psi_sq, phi_mul_psi, one_mul, ← psi_sq, Real.log_pow]
  ring

private lemma DFun_psi : DFun psi = 0 := by
  unfold DFun qFun
  have hsym : hNat (psi ^ 2) = hNat psi := by
    unfold hNat; rw [psi_sq]; ring
  rw [hsym]
  have hpp : psi ≠ 0 := ne_of_gt psi_pos
  have hmp : psi * phi = 1 := by rw [mul_comm]; exact phi_mul_psi
  field_simp [hpp]
  rw [hmp]
  ring

private lemma DFun_one : DFun 1 = 0 := by
  unfold DFun qFun hNat Real.negMulLog; simp

private lemma DFun_continuousOn_Ioi : ContinuousOn DFun (Set.Ioi 0) := by
  have hcont_h : Continuous hNat :=
    Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hcont_q : ContinuousOn qFun (Set.Ioi 0) :=
    hcont_h.continuousOn.div continuousOn_id (fun x hx => ne_of_gt hx)
  have hcont_q2 : ContinuousOn (fun x => qFun (x ^ 2)) (Set.Ioi 0) :=
    hcont_q.comp (continuousOn_pow 2) (fun x hx => by change 0 < x ^ 2; exact sq_pos_of_pos hx)
  exact hcont_q2.sub (continuousOn_const.mul hcont_q)

private lemma DFun_nonneg_on_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 ≤ DFun x := by
  have hPcont : ContinuousOn PFun (Set.Icc 0 1) := PFun_continuous.continuousOn
  have hr1_ex : ∃ r₁ ∈ Set.Icc (0 : ℝ) psi, PFun r₁ = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Icc (PFun 0) (PFun psi) :=
      ⟨le_of_lt PFun_zero_neg, le_of_lt PFun_psi_pos⟩
    exact intermediate_value_Icc (le_of_lt psi_pos)
      (hPcont.mono (Set.Icc_subset_Icc_right (le_of_lt psi_lt_one))) hmem
  rcases hr1_ex with ⟨r₁, hr1_mem, hr1_zero⟩
  have hr1_pos : 0 < r₁ := lt_of_le_of_ne hr1_mem.1 (fun h => by
    rw [← h] at hr1_zero; linarith [PFun_zero_neg])
  have hr1_lt_psi : r₁ < psi := lt_of_le_of_ne hr1_mem.2 (fun h => by
    rw [h] at hr1_zero; linarith [PFun_psi_pos])
  have hr2_ex : ∃ r₂ ∈ Set.Icc psi (1 : ℝ), PFun r₂ = 0 := by
    have hmem : (0 : ℝ) ∈ Set.Icc (PFun 1) (PFun psi) :=
      ⟨le_of_lt PFun_one_neg, le_of_lt PFun_psi_pos⟩
    exact intermediate_value_Icc' (le_of_lt psi_lt_one)
      (hPcont.mono (Set.Icc_subset_Icc_left (le_of_lt psi_pos))) hmem
  rcases hr2_ex with ⟨r₂, hr2_mem, hr2_zero⟩
  have hpsi_lt_r2 : psi < r₂ := lt_of_le_of_ne hr2_mem.1 (fun h => by
    rw [← h] at hr2_zero; linarith [PFun_psi_pos])
  have hr2_lt_one : r₂ < 1 := lt_of_le_of_ne hr2_mem.2 (fun h => by
    rw [h] at hr2_zero; linarith [PFun_one_neg])
  have hP_neg_left : ∀ t ∈ Set.Ico 0 r₁, PFun t < 0 := by
    intro t ht
    have hden : 0 < psi - t := by linarith [ht.2, hr1_lt_psi]
    let a : ℝ := (psi - r₁) / (psi - t)
    let b : ℝ := (r₁ - t) / (psi - t)
    have ha : 0 < a := div_pos (by linarith) hden
    have hb : 0 < b := div_pos (by linarith [ht.2]) hden
    have hab : a + b = 1 := by simp only [a, b]; field_simp [ne_of_gt hden]; ring
    have hcomb : a * t + b * psi = r₁ := by simp only [a, b]; field_simp [ne_of_gt hden]; ring
    have hlt := PFun_strictConcave.2
      ⟨ht.1, by linarith [ht.2, hr1_lt_psi, psi_lt_one]⟩
      ⟨le_of_lt psi_pos, le_of_lt psi_lt_one⟩
      (by linarith [ht.2, hr1_lt_psi]) ha hb hab
    simp only [smul_eq_mul, hcomb, hr1_zero] at hlt
    nlinarith [PFun_psi_pos]
  have hP_pos_mid : ∀ t ∈ Set.Ioo r₁ r₂, 0 < PFun t := by
    intro t ht
    have hden : 0 < r₂ - r₁ := by linarith [hr1_lt_psi, hpsi_lt_r2]
    let a : ℝ := (r₂ - t) / (r₂ - r₁)
    let b : ℝ := (t - r₁) / (r₂ - r₁)
    have ha : 0 < a := div_pos (by linarith [ht.2]) hden
    have hb : 0 < b := div_pos (by linarith [ht.1]) hden
    have hab : a + b = 1 := by simp only [a, b]; field_simp [ne_of_gt hden]; ring
    have hcomb : a * r₁ + b * r₂ = t := by simp only [a, b]; field_simp [ne_of_gt hden]; ring
    have hlt := PFun_strictConcave.2
      ⟨le_of_lt hr1_pos, by linarith [hr1_lt_psi, psi_lt_one]⟩
      ⟨by linarith [psi_pos, hpsi_lt_r2], le_of_lt hr2_lt_one⟩
      (by linarith [hr1_lt_psi, hpsi_lt_r2]) ha hb hab
    simp only [smul_eq_mul, hcomb, hr1_zero, hr2_zero, mul_zero, add_zero] at hlt
    exact hlt
  have hP_neg_right : ∀ t ∈ Set.Ioc r₂ 1, PFun t < 0 := by
    intro t ht
    have hden : 0 < t - psi := by linarith [ht.1, hpsi_lt_r2]
    let a : ℝ := (t - r₂) / (t - psi)
    let b : ℝ := (r₂ - psi) / (t - psi)
    have ha : 0 < a := div_pos (by linarith [ht.1]) hden
    have hb : 0 < b := div_pos (by linarith [hpsi_lt_r2]) hden
    have hab : a + b = 1 := by simp only [a, b]; field_simp [ne_of_gt hden]; ring
    have hcomb : a * psi + b * t = r₂ := by simp only [a, b]; field_simp [ne_of_gt hden]; ring
    have hlt := PFun_strictConcave.2
      ⟨le_of_lt psi_pos, le_of_lt psi_lt_one⟩
      ⟨by linarith [psi_pos, hpsi_lt_r2, ht.1], ht.2⟩
      (by linarith [hpsi_lt_r2, ht.1]) ha hb hab
    simp only [smul_eq_mul, hcomb, hr2_zero] at hlt
    nlinarith [PFun_psi_pos]
  have hN1_anti : StrictAntiOn N1Fun (Set.Icc 0 r₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 r₁) ?_ ?_
    · intro t ht
      exact (hasDerivAt_N1Fun (by linarith [ht.1]) (by linarith [ht.2, hr1_lt_psi, psi_lt_one])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_N1Fun (by linarith [ht.1]) (by linarith [ht.2, hr1_lt_psi, psi_lt_one])).deriv]
      unfold N2Fun
      have hden : 0 < (1 - t ^ 2) ^ 2 := by
        have h1t : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2, hr1_lt_psi, psi_lt_one]
        positivity
      exact div_neg_of_neg_of_pos (hP_neg_left t ⟨le_of_lt ht.1, ht.2⟩) hden
  have hN_anti : StrictAntiOn NFun (Set.Icc 0 r₁) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 r₁) ?_ ?_
    · intro t ht
      exact (hasDerivAt_NFun (by linarith [ht.1]) (by linarith [ht.2, hr1_lt_psi, psi_lt_one])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hasDerivAt_NFun (by linarith [ht.1]) (by linarith [ht.2, hr1_lt_psi, psi_lt_one])).deriv]
      have hlt := hN1_anti ⟨le_refl 0, le_of_lt hr1_pos⟩ ⟨le_of_lt ht.1, le_of_lt ht.2⟩ ht.1
      linarith [N1Fun_zero]
  have hN_r1_neg : NFun r₁ < 0 := by
    have hlt := hN_anti ⟨le_refl 0, le_of_lt hr1_pos⟩ ⟨le_of_lt hr1_pos, le_refl r₁⟩ hr1_pos
    linarith [NFun_zero]
  have hN_convex : ConvexOn ℝ (Set.Icc r₁ r₂) NFun := by
    refine convexOn_of_deriv2_nonneg (convex_Icc r₁ r₂) ?_ ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_NFun (by linarith [ht.1, hr1_pos]) (by linarith [ht.2, hr2_lt_one])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_NFun (by linarith [ht.1, hr1_pos]) (by linarith [ht.2, hr2_lt_one])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have heq : deriv NFun =ᶠ[nhds t] N1Fun := by
        filter_upwards [Ioo_mem_nhds (by linarith [ht.1, hr1_pos] : (-1 : ℝ) < t) (by linarith [ht.2, hr2_lt_one] : t < 1)] with s hs
        exact (hasDerivAt_NFun hs.1 hs.2).deriv
      exact ((hasDerivAt_N1Fun (by linarith [ht.1, hr1_pos]) (by linarith [ht.2, hr2_lt_one])).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have heq : deriv NFun =ᶠ[nhds t] N1Fun := by
        filter_upwards [Ioo_mem_nhds (by linarith [ht.1, hr1_pos] : (-1 : ℝ) < t) (by linarith [ht.2, hr2_lt_one] : t < 1)] with s hs
        exact (hasDerivAt_NFun hs.1 hs.2).deriv
      change 0 ≤ deriv (deriv NFun) t
      rw [((hasDerivAt_N1Fun (by linarith [ht.1, hr1_pos]) (by linarith [ht.2, hr2_lt_one])).congr_of_eventuallyEq heq).deriv]
      unfold N2Fun
      exact div_nonneg (le_of_lt (hP_pos_mid t ht)) (sq_nonneg _)
  have hN_nonpos_left : ∀ t ∈ Set.Ioc 0 psi, NFun t ≤ 0 := by
    intro t ht
    by_cases htr1 : t ≤ r₁
    · have hlt := hN_anti ⟨le_refl 0, le_of_lt hr1_pos⟩ ⟨le_of_lt ht.1, htr1⟩ ht.1
      linarith [NFun_zero]
    · have hr1t : r₁ < t := lt_of_not_ge htr1
      have hden : 0 < psi - r₁ := by linarith [hr1_lt_psi]
      let a : ℝ := (psi - t) / (psi - r₁)
      let b : ℝ := (t - r₁) / (psi - r₁)
      have ha : 0 ≤ a := div_nonneg (by linarith [ht.2]) (le_of_lt hden)
      have hb : 0 ≤ b := div_nonneg (by linarith) (le_of_lt hden)
      have hab : a + b = 1 := by simp only [a, b]; field_simp [ne_of_gt hden]; ring
      have hcomb : a * r₁ + b * psi = t := by simp only [a, b]; field_simp [ne_of_gt hden]; ring
      have hle := hN_convex.2 ⟨le_refl r₁, by linarith [hr1_lt_psi, hpsi_lt_r2]⟩
        ⟨le_of_lt hr1_lt_psi, le_of_lt hpsi_lt_r2⟩ ha hb hab
      simp only [smul_eq_mul, hcomb, NFun_psi, mul_zero, add_zero] at hle
      nlinarith [hN_r1_neg]
  have hN_pos_mid : ∀ t ∈ Set.Ioc psi r₂, 0 < NFun t := by
    intro t ht
    have hden : 0 < t - r₁ := by linarith [hr1_lt_psi, ht.1]
    let a : ℝ := (t - psi) / (t - r₁)
    let b : ℝ := (psi - r₁) / (t - r₁)
    have ha : 0 < a := div_pos (by linarith [ht.1]) hden
    have hb : 0 < b := div_pos (by linarith [hr1_lt_psi]) hden
    have hab : a + b = 1 := by simp only [a, b]; field_simp [ne_of_gt hden]; ring
    have hcomb : a * r₁ + b * t = psi := by simp only [a, b]; field_simp [ne_of_gt hden]; ring
    have hle := hN_convex.2 ⟨le_refl r₁, by linarith [hr1_lt_psi, hpsi_lt_r2]⟩
      ⟨by linarith [hr1_lt_psi, ht.1], ht.2⟩ (le_of_lt ha) (le_of_lt hb) hab
    simp only [smul_eq_mul, hcomb, NFun_psi] at hle
    nlinarith [hN_r1_neg]
  have hD_nonneg_left : ∀ t ∈ Set.Ioc 0 psi, 0 ≤ DFun t := by
    intro t ht
    have hanti : AntitoneOn DFun (Set.Ioc 0 psi) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 psi) ?_ ?_ ?_
      · exact DFun_continuousOn_Ioi.mono (fun s hs => hs.1)
      · intro s hs
        rw [interior_Ioc] at hs
        exact (hasDerivAt_DFun hs.1 (lt_trans hs.2 psi_lt_one)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Ioc] at hs
        rw [(hasDerivAt_DFun hs.1 (lt_trans hs.2 psi_lt_one)).deriv]
        have hs0 : 0 < s := hs.1
        exact div_nonpos_of_nonpos_of_nonneg (hN_nonpos_left s ⟨hs.1, le_of_lt hs.2⟩) (by positivity)
    have hle := hanti ht ⟨psi_pos, le_refl psi⟩ ht.2
    linarith [DFun_psi]
  have hD_nonneg_mid : ∀ t ∈ Set.Icc psi r₂, 0 ≤ DFun t := by
    intro t ht
    have hmono : MonotoneOn DFun (Set.Icc psi r₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc psi r₂) ?_ ?_ ?_
      · exact DFun_continuousOn_Ioi.mono (fun s hs => lt_of_lt_of_le psi_pos hs.1)
      · intro s hs
        rw [interior_Icc] at hs
        exact (hasDerivAt_DFun (lt_trans psi_pos hs.1) (lt_trans hs.2 hr2_lt_one)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        rw [(hasDerivAt_DFun (lt_trans psi_pos hs.1) (lt_trans hs.2 hr2_lt_one)).deriv]
        have hs0 : 0 < s := lt_trans psi_pos hs.1
        exact div_nonneg (le_of_lt (hN_pos_mid s ⟨hs.1, le_of_lt hs.2⟩)) (by positivity)
    have hle := hmono ⟨le_refl psi, le_of_lt hpsi_lt_r2⟩ ht ht.1
    linarith [DFun_psi]
  by_cases hxp : x ≤ psi
  · exact hD_nonneg_left x ⟨hx0, hxp⟩
  · by_cases hxr2 : x ≤ r₂
    · exact hD_nonneg_mid x ⟨le_of_lt (lt_of_not_ge hxp), hxr2⟩
    · have hr2x : r₂ < x := lt_of_not_ge hxr2
      have hN_concave : ConcaveOn ℝ (Set.Ico r₂ 1) NFun := by
        refine concaveOn_of_deriv2_nonpos (convex_Ico r₂ 1) ?_ ?_ ?_ ?_
        · intro t ht
          exact (hasDerivAt_NFun (by linarith [ht.1, psi_pos, hpsi_lt_r2]) ht.2).continuousAt.continuousWithinAt
        · intro t ht
          rw [interior_Ico] at ht
          exact (hasDerivAt_NFun (by linarith [ht.1, psi_pos, hpsi_lt_r2]) ht.2).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ico] at ht
          have heq : deriv NFun =ᶠ[nhds t] N1Fun := by
            filter_upwards [Ioo_mem_nhds (by linarith [ht.1, psi_pos, hpsi_lt_r2] : (-1 : ℝ) < t) ht.2] with s hs
            exact (hasDerivAt_NFun hs.1 hs.2).deriv
          exact ((hasDerivAt_N1Fun (by linarith [ht.1, psi_pos, hpsi_lt_r2]) ht.2).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ico] at ht
          have heq : deriv NFun =ᶠ[nhds t] N1Fun := by
            filter_upwards [Ioo_mem_nhds (by linarith [ht.1, psi_pos, hpsi_lt_r2] : (-1 : ℝ) < t) ht.2] with s hs
            exact (hasDerivAt_NFun hs.1 hs.2).deriv
          change deriv (deriv NFun) t ≤ 0
          rw [((hasDerivAt_N1Fun (by linarith [ht.1, psi_pos, hpsi_lt_r2]) ht.2).congr_of_eventuallyEq heq).deriv]
          unfold N2Fun
          exact div_nonpos_of_nonpos_of_nonneg (le_of_lt (hP_neg_right t ⟨ht.1, le_of_lt ht.2⟩)) (sq_nonneg _)
      by_contra hneg
      have hDx_neg : DFun x < 0 := lt_of_not_ge hneg
      have hDr2 : 0 ≤ DFun r₂ := hD_nonneg_mid r₂ ⟨le_of_lt hpsi_lt_r2, le_refl r₂⟩
      have hmvt1 : ∃ a ∈ Set.Ioo r₂ x, deriv DFun a = (DFun x - DFun r₂) / (x - r₂) := by
        refine exists_deriv_eq_slope DFun hr2x ?_ ?_
        · exact DFun_continuousOn_Ioi.mono (fun s hs => by change 0 < s; linarith [hs.1, psi_pos, hpsi_lt_r2])
        · intro s hs
          exact (hasDerivAt_DFun (by linarith [hs.1, psi_pos, hpsi_lt_r2]) (lt_trans hs.2 hx1)).differentiableAt.differentiableWithinAt
      rcases hmvt1 with ⟨a, ha_mem, ha_eq⟩
      have hNa_neg : NFun a < 0 := by
        have hda : deriv DFun a = NFun a / a ^ 3 :=
          (hasDerivAt_DFun (by linarith [ha_mem.1, psi_pos, hpsi_lt_r2]) (lt_trans ha_mem.2 hx1)).deriv
        have hslope : (DFun x - DFun r₂) / (x - r₂) < 0 :=
          div_neg_of_neg_of_pos (by linarith) (by linarith)
        have ha3 : 0 < a ^ 3 := by
          have hapos : 0 < a := by linarith [ha_mem.1, psi_pos, hpsi_lt_r2]
          positivity
        rw [hda] at ha_eq
        have hlt : NFun a / a ^ 3 < 0 := by linarith
        exact ((div_neg_iff.mp hlt).resolve_left (fun h => by linarith [h.2])).1
      have hmvt2 : ∃ b ∈ Set.Ioo x 1, deriv DFun b = (DFun 1 - DFun x) / (1 - x) := by
        refine exists_deriv_eq_slope DFun hx1 ?_ ?_
        · exact DFun_continuousOn_Ioi.mono (fun s hs => lt_of_lt_of_le hx0 hs.1)
        · intro s hs
          exact (hasDerivAt_DFun (lt_trans hx0 hs.1) hs.2).differentiableAt.differentiableWithinAt
      rcases hmvt2 with ⟨b, hb_mem, hb_eq⟩
      have hNb_pos : 0 < NFun b := by
        have hdb : deriv DFun b = NFun b / b ^ 3 :=
          (hasDerivAt_DFun (lt_trans hx0 hb_mem.1) hb_mem.2).deriv
        have hslope : 0 < (DFun 1 - DFun x) / (1 - x) :=
          div_pos (by linarith [DFun_one]) (by linarith)
        have hb3 : 0 < b ^ 3 := by
          have hbpos : 0 < b := lt_trans hx0 hb_mem.1
          positivity
        rw [hdb] at hb_eq
        have hgt : 0 < NFun b / b ^ 3 := by linarith
        exact ((div_pos_iff.mp hgt).resolve_right (fun h => by linarith [h.2])).1
      have hNr2_pos : 0 < NFun r₂ := hN_pos_mid r₂ ⟨hpsi_lt_r2, le_refl r₂⟩
      have hden : 0 < b - r₂ := by linarith [ha_mem.1, ha_mem.2, hb_mem.1]
      let u : ℝ := (b - a) / (b - r₂)
      let v : ℝ := (a - r₂) / (b - r₂)
      have hu : 0 < u := div_pos (by linarith [ha_mem.2, hb_mem.1]) hden
      have hv : 0 < v := div_pos (by linarith [ha_mem.1]) hden
      have huv : u + v = 1 := by simp only [u, v]; field_simp [ne_of_gt hden]; ring
      have hcomb : u * r₂ + v * b = a := by simp only [u, v]; field_simp [ne_of_gt hden]; ring
      have hconc := hN_concave.2 ⟨le_refl r₂, hr2_lt_one⟩ ⟨by linarith [ha_mem.1, ha_mem.2, hb_mem.1], hb_mem.2⟩
        (le_of_lt hu) (le_of_lt hv) huv
      simp only [smul_eq_mul, hcomb] at hconc
      nlinarith

private lemma boppana_1d_hNat {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    phi * x * hNat x ≤ hNat (x ^ 2) := by
  by_cases h0 : x = 0
  · subst h0; unfold hNat Real.negMulLog; simp
  · by_cases h1 : x = 1
    · subst h1; unfold hNat Real.negMulLog; simp
    · have hpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
      have hlt : x < 1 := lt_of_le_of_ne hx1 h1
      have hD : 0 ≤ DFun x := DFun_nonneg_on_Ioo hpos hlt
      unfold DFun qFun at hD
      have hmul := mul_le_mul_of_nonneg_left hD (sq_nonneg x)
      have hxne : x ≠ 0 := ne_of_gt hpos
      have hlhs : x ^ 2 * (hNat (x ^ 2) / x ^ 2 - phi * (hNat x / x)) =
          hNat (x ^ 2) - phi * x * hNat x := by
        field_simp [hxne]
      linarith

private lemma boppana_1d (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ((1 + Real.sqrt 5) / 2) * x * binEnt x ≤ binEnt (x ^ 2) := by
  have hx2_0 : 0 ≤ x ^ 2 := sq_nonneg x
  have hx2_1 : x ^ 2 ≤ 1 := by nlinarith
  rw [binEnt_eq_hNat_div hx0 hx1, binEnt_eq_hNat_div hx2_0 hx2_1]
  have h1 := boppana_1d_hNat hx0 hx1
  have hlog := log_two_pos
  have hrew : ((1 + Real.sqrt 5) / 2) * x * (hNat x / Real.log 2) =
      (phi * x * hNat x) / Real.log 2 := by unfold phi; ring
  rw [hrew]
  exact div_le_div_of_nonneg_right h1 (le_of_lt hlog)

/-! ### Section 4: Boppana 2D inequality via concavity of a ↦ hNat(e^{-a})/e^{-a} -/

private noncomputable def fExp (a : ℝ) : ℝ :=
  a - (Real.exp a - 1) * Real.log (1 - Real.exp (-a))

private noncomputable def fExp1 (a : ℝ) : ℝ :=
  -Real.exp a * Real.log (1 - Real.exp (-a))

private lemma fExp_eq_qFun {a : ℝ} :
    fExp a = hNat (Real.exp (-a)) / Real.exp (-a) := by
  unfold fExp hNat Real.negMulLog
  have hene : Real.exp (-a) ≠ 0 := ne_of_gt (Real.exp_pos (-a))
  have hmul : Real.exp a * Real.exp (-a) = 1 := by
    rw [← Real.exp_add]; simp
  rw [Real.log_exp]
  rw [eq_div_iff hene]
  calc (a - (Real.exp a - 1) * Real.log (1 - Real.exp (-a))) * Real.exp (-a)
      = a * Real.exp (-a) - (Real.exp a * Real.exp (-a) - Real.exp (-a)) * Real.log (1 - Real.exp (-a)) := by ring
    _ = a * Real.exp (-a) - (1 - Real.exp (-a)) * Real.log (1 - Real.exp (-a)) := by rw [hmul]
    _ = -Real.exp (-a) * -a + -(1 - Real.exp (-a)) * Real.log (1 - Real.exp (-a)) := by ring

private lemma hasDerivAt_one_sub_exp_neg (a : ℝ) :
    HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-a)) a := by
  have hneg : HasDerivAt (fun t : ℝ => -t) (-1) a := (hasDerivAt_id a).neg
  have hcomp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (Real.exp (-a) * (-1)) a :=
    HasDerivAt.comp a (Real.hasDerivAt_exp (-a)) hneg
  convert (hasDerivAt_const a (1 : ℝ)).sub hcomp using 1
  ring

private lemma hasDerivAt_fExp {a : ℝ} (ha : 0 < a) :
    HasDerivAt fExp (fExp1 a) a := by
  have hlt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e : 1 - Real.exp (-a) ≠ 0 := by linarith
  have hde1 : HasDerivAt (fun t : ℝ => Real.exp t - 1) (Real.exp a) a := by
    convert (Real.hasDerivAt_exp a).sub (hasDerivAt_const a (1 : ℝ)) using 1
    ring
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t)))
      (Real.exp (-a) / (1 - Real.exp (-a))) a :=
    (hasDerivAt_one_sub_exp_neg a).log h1e
  have hprod := hde1.mul hlog
  convert (hasDerivAt_id a).sub hprod using 1
  · ext t; rfl
  · unfold fExp1
    have hmul : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    field_simp [h1e]
    calc -(Real.exp a * (1 - Real.exp (-a)) * Real.log (1 - Real.exp (-a)))
        = 1 - Real.exp (-a) - (Real.exp a * (1 - Real.exp (-a)) * Real.log (1 - Real.exp (-a)) +
            (Real.exp a * Real.exp (-a) - Real.exp (-a))) := by rw [hmul]; ring
      _ = 1 - Real.exp (-a) - (Real.exp a * (1 - Real.exp (-a)) * Real.log (1 - Real.exp (-a)) +
            Real.exp (-a) * (Real.exp a - 1)) := by ring

private lemma hasDerivAt_fExp1 {a : ℝ} (ha : 0 < a) :
    HasDerivAt fExp1 (-Real.exp a * Real.log (1 - Real.exp (-a)) - (1 - Real.exp (-a))⁻¹) a := by
  have hlt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e : 1 - Real.exp (-a) ≠ 0 := by linarith
  have hde1 : HasDerivAt (fun t : ℝ => -Real.exp t) (-Real.exp a) a :=
    (Real.hasDerivAt_exp a).neg
  have hlog : HasDerivAt (fun t : ℝ => Real.log (1 - Real.exp (-t)))
      (Real.exp (-a) / (1 - Real.exp (-a))) a :=
    (hasDerivAt_one_sub_exp_neg a).log h1e
  convert hde1.mul hlog using 1
  · ext t; rfl
  · have hmul : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    field_simp [h1e]
    calc -(Real.exp a * (1 - Real.exp (-a)) * Real.log (1 - Real.exp (-a))) - 1
        = -(Real.exp a * (1 - Real.exp (-a)) * Real.log (1 - Real.exp (-a))) - Real.exp a * Real.exp (-a) := by rw [hmul]
      _ = Real.exp a * (-((1 - Real.exp (-a)) * Real.log (1 - Real.exp (-a))) + -Real.exp (-a)) := by ring

private lemma fExp_concave : ConcaveOn ℝ (Set.Ioi 0) fExp := by
  refine concaveOn_of_deriv2_nonpos (convex_Ioi 0) ?_ ?_ ?_ ?_
  · intro a ha
    exact (hasDerivAt_fExp ha).continuousAt.continuousWithinAt
  · intro a ha
    rw [interior_Ioi] at ha
    exact (hasDerivAt_fExp ha).differentiableAt.differentiableWithinAt
  · intro a ha
    rw [interior_Ioi, Set.mem_Ioi] at ha
    have heq : deriv fExp =ᶠ[nhds a] fExp1 := by
      filter_upwards [Ioi_mem_nhds ha] with t ht
      exact (hasDerivAt_fExp ht).deriv
    exact ((hasDerivAt_fExp1 ha).congr_of_eventuallyEq heq).differentiableAt.differentiableWithinAt
  · intro a ha
    rw [interior_Ioi, Set.mem_Ioi] at ha
    have heq : deriv fExp =ᶠ[nhds a] fExp1 := by
      filter_upwards [Ioi_mem_nhds ha] with t ht
      exact (hasDerivAt_fExp ht).deriv
    change deriv (deriv fExp) a ≤ 0
    rw [((hasDerivAt_fExp1 ha).congr_of_eventuallyEq heq).deriv]
    have hlt1 : Real.exp (-a) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hpos : 0 < 1 - Real.exp (-a) := by linarith
    have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    rw [Real.log_inv] at hle
    have hmul : Real.exp a * Real.exp (-a) = 1 := by rw [← Real.exp_add]; simp
    have hexp : 0 < Real.exp a := Real.exp_pos a
    have h1 : -Real.log (1 - Real.exp (-a)) - Real.exp (-a) * (1 - Real.exp (-a))⁻¹ ≤ 0 := by
      have hid : (1 - Real.exp (-a))⁻¹ - 1 = Real.exp (-a) * (1 - Real.exp (-a))⁻¹ := by
        field_simp [ne_of_gt hpos]; ring
      linarith
    have h2 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hexp) h1
    have hrew : Real.exp a * (-Real.log (1 - Real.exp (-a)) - Real.exp (-a) * (1 - Real.exp (-a))⁻¹) =
        -Real.exp a * Real.log (1 - Real.exp (-a)) - (1 - Real.exp (-a))⁻¹ := by
      calc Real.exp a * (-Real.log (1 - Real.exp (-a)) - Real.exp (-a) * (1 - Real.exp (-a))⁻¹)
          = -Real.exp a * Real.log (1 - Real.exp (-a)) - (Real.exp a * Real.exp (-a)) * (1 - Real.exp (-a))⁻¹ := by ring
        _ = -Real.exp a * Real.log (1 - Real.exp (-a)) - (1 - Real.exp (-a))⁻¹ := by rw [hmul, one_mul]
    linarith

private lemma fExp_midpoint {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (1 / 2 : ℝ) * fExp a + (1 / 2 : ℝ) * fExp b ≤ fExp ((a + b) / 2) := by
  have h := fExp_concave.2 ha hb
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have hmid : (1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b = (a + b) / 2 := by ring
  simpa only [smul_eq_mul, hmid] using h

private lemma boppana_2d (x y : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    ((1 + Real.sqrt 5) / 4) * (y * binEnt x + x * binEnt y) ≤ binEnt (x * y) := by
  by_cases hx_zero : x = 0
  · subst hx_zero; unfold binEnt; simp
  · by_cases hy_zero : y = 0
    · subst hy_zero; unfold binEnt; simp
    · by_cases hx_one : x = 1
      · subst hx_one
        have hb0 : binEnt 1 = 0 := by unfold binEnt; simp
        rw [hb0, mul_zero, zero_add, one_mul, one_mul]
        have hc : (1 + Real.sqrt 5) / 4 ≤ 1 := by linarith [sqrt5_lt_three]
        nlinarith [binEnt_nonneg hy0 hy1]
      · by_cases hy_one : y = 1
        · subst hy_one
          have hb0 : binEnt 1 = 0 := by unfold binEnt; simp
          rw [hb0, mul_zero, add_zero, one_mul, mul_one]
          have hc : (1 + Real.sqrt 5) / 4 ≤ 1 := by linarith [sqrt5_lt_three]
          nlinarith [binEnt_nonneg hx0 hx1]
        · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx_zero)
          have hxlt : x < 1 := lt_of_le_of_ne hx1 hx_one
          have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy_zero)
          have hylt : y < 1 := lt_of_le_of_ne hy1 hy_one
          set a : ℝ := -Real.log x with ha_def
          set b : ℝ := -Real.log y with hb_def
          have ha : 0 < a := neg_pos.mpr (Real.log_neg hxpos hxlt)
          have hb : 0 < b := neg_pos.mpr (Real.log_neg hypos hylt)
          set t : ℝ := (a + b) / 2 with ht_def
          have ht : 0 < t := by linarith
          set z : ℝ := Real.exp (-t) with hz_def
          have hz0 : 0 < z := Real.exp_pos (-t)
          have hz1 : z < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          have hconc : (1 / 2 : ℝ) * fExp a + (1 / 2 : ℝ) * fExp b ≤ fExp t :=
            fExp_midpoint ha hb
          rw [fExp_eq_qFun (a := a), fExp_eq_qFun (a := b), fExp_eq_qFun (a := t)] at hconc
          have hea : Real.exp (-a) = x := by rw [ha_def, neg_neg, Real.exp_log hxpos]
          have heb : Real.exp (-b) = y := by rw [hb_def, neg_neg, Real.exp_log hypos]
          rw [hea, heb, ← hz_def] at hconc
          have hz2 : z ^ 2 = x * y := by
            rw [hz_def, sq, ← Real.exp_add]
            have h2t : -t + -t = -a + -b := by rw [ht_def]; ring
            rw [h2t, Real.exp_add, hea, heb]
          have h1d := boppana_1d_hNat (le_of_lt hz0) (le_of_lt hz1)
          have hstep1 : y * hNat x + x * hNat y ≤ 2 * (z * hNat z) := by
            have hmul := mul_le_mul_of_nonneg_left hconc (le_of_lt (mul_pos hxpos hypos))
            have hlhs : x * y * ((1 / 2 : ℝ) * (hNat x / x) + (1 / 2 : ℝ) * (hNat y / y)) =
                (y * hNat x + x * hNat y) / 2 := by
              field_simp [ne_of_gt hxpos, ne_of_gt hypos]
            have hrhs : x * y * (hNat z / z) = z * hNat z := by
              rw [← hz2]; field_simp [ne_of_gt hz0]
            linarith
          have hnat : (phi / 2) * (y * hNat x + x * hNat y) ≤ hNat (x * y) := by
            rw [← hz2]
            have h2 : (phi / 2) * (y * hNat x + x * hNat y) ≤ phi * z * hNat z := by
              nlinarith [phi_pos]
            exact le_trans h2 h1d
          have hxy0 : 0 ≤ x * y := mul_nonneg hx0 hy0
          have hxy1 : x * y ≤ 1 := by nlinarith
          rw [binEnt_eq_hNat_div hx0 hx1, binEnt_eq_hNat_div hy0 hy1, binEnt_eq_hNat_div hxy0 hxy1]
          have hrew : ((1 + Real.sqrt 5) / 4) * (y * (hNat x / Real.log 2) + x * (hNat y / Real.log 2)) =
              ((phi / 2) * (y * hNat x + x * hNat y)) / Real.log 2 := by
            unfold phi; ring
          rw [hrew]
          exact div_le_div_of_nonneg_right hnat (le_of_lt log_two_pos)

/-! ### Section 5: Chain rule and i.i.d. union entropy increase -/

private lemma shannon_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (p : β → ℝ) :
    shannon (p ∘ e) = shannon p := by
  unfold shannon
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

private lemma chain_rule_pointwise {r0 r1 : ℝ} (h0 : 0 ≤ r0) (h1 : 0 ≤ r1) :
    (if r0 ≤ 0 then 0 else -r0 * Real.logb 2 r0) +
    (if r1 ≤ 0 then 0 else -r1 * Real.logb 2 r1) =
    (if r0 + r1 ≤ 0 then 0 else -(r0 + r1) * Real.logb 2 (r0 + r1)) +
    (r0 + r1) * binEnt (if r0 + r1 = 0 then 0 else r0 / (r0 + r1)) := by
  by_cases hs : r0 + r1 = 0
  · have hr0 : r0 = 0 := by linarith
    have hr1 : r1 = 0 := by linarith
    subst hr0; subst hr1; simp
  · have hspos : 0 < r0 + r1 := lt_of_le_of_ne (by linarith) (Ne.symm hs)
    have hsnle : ¬ r0 + r1 ≤ 0 := not_le.mpr hspos
    simp only [hsnle, hs, ite_false]
    by_cases h0z : r0 = 0
    · subst h0z
      have hr1pos : 0 < r1 := by linarith
      have hb : binEnt 0 = 0 := by unfold binEnt; simp
      simp only [zero_add, zero_div, hb, mul_zero, add_zero, le_refl, ite_true,
        not_le.mpr hr1pos, ite_false]
    · by_cases h1z : r1 = 0
      · subst h1z
        have hr0pos : 0 < r0 := by linarith
        have hdiv : r0 / r0 = 1 := div_self h0z
        have hb : binEnt 1 = 0 := by unfold binEnt; simp
        simp only [add_zero, hdiv, hb, mul_zero, le_refl, ite_true,
          not_le.mpr hr0pos, ite_false]
      · have h0pos : 0 < r0 := lt_of_le_of_ne h0 (Ne.symm h0z)
        have h1pos : 0 < r1 := lt_of_le_of_ne h1 (Ne.symm h1z)
        have hc0 : 0 < r0 / (r0 + r1) := div_pos h0pos hspos
        have hc1 : r0 / (r0 + r1) < 1 := (div_lt_one hspos).mpr (by linarith)
        have h1mc : 1 - r0 / (r0 + r1) = r1 / (r0 + r1) := by field_simp [hs]; ring
        have hnc : ¬ (r0 / (r0 + r1) ≤ 0 ∨ 1 ≤ r0 / (r0 + r1)) := by
          push Not; exact ⟨hc0, hc1⟩
        simp only [not_le.mpr h0pos, not_le.mpr h1pos, ite_false]
        unfold binEnt
        simp only [hnc, ite_false, h1mc]
        rw [Real.logb_div (ne_of_gt h0pos) hs, Real.logb_div (ne_of_gt h1pos) hs]
        field_simp [hs]
        ring

private lemma chain_rule_bool {α : Type} [Fintype α] (r : α × Bool → ℝ) (hr0 : ∀ x, 0 ≤ r x) :
    shannon r =
      shannon (fun a : α => r (a, false) + r (a, true)) +
      ∑ a : α, (r (a, false) + r (a, true)) *
        binEnt (if r (a, false) + r (a, true) = 0 then 0 else r (a, false) / (r (a, false) + r (a, true))) := by
  unfold shannon
  rw [Fintype.sum_prod_type, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  have hbool : ∀ g : Bool → ℝ, (∑ b : Bool, g b) = g false + g true := fun g => by
    rw [Fintype.sum_bool]; ring
  rw [hbool]
  exact chain_rule_pointwise (hr0 (a, false)) (hr0 (a, true))

private noncomputable def splitEquiv (n : ℕ) : Finset (Fin (n + 1)) ≃ Finset (Fin n) × Bool where
  toFun A := (Finset.univ.filter (fun i : Fin n => i.castSucc ∈ A), decide (Fin.last n ∈ A))
  invFun p := p.1.map ⟨Fin.castSucc, Fin.castSucc_injective n⟩ ∪ (if p.2 then {Fin.last n} else ∅)
  left_inv A := by
    ext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · by_cases h : Fin.last n ∈ A
      · simp [h]
      · simp [h, Fin.castSucc_ne_last]
    · by_cases h : Fin.last n ∈ A <;> simp [h, Fin.castSucc_ne_last]
  right_inv := by
    rintro ⟨S, b⟩
    ext i
    · cases b <;> simp [Fin.castSucc_ne_last]
    · cases b <;> simp [Fin.castSucc_ne_last]

private lemma splitEquiv_union (n : ℕ) (A B : Finset (Fin (n + 1))) :
    splitEquiv n (A ∪ B) =
      ((splitEquiv n A).1 ∪ (splitEquiv n B).1, (splitEquiv n A).2 || (splitEquiv n B).2) := by
  ext i
  · simp [splitEquiv]
  · simp [splitEquiv]

private lemma splitEquiv_mem_castSucc (n : ℕ) (A : Finset (Fin (n + 1))) (i : Fin n) :
    i.castSucc ∈ A ↔ i ∈ (splitEquiv n A).1 := by
  simp [splitEquiv]

private lemma splitEquiv_mem_last (n : ℕ) (A : Finset (Fin (n + 1))) :
    Fin.last n ∈ A ↔ (splitEquiv n A).2 = true := by
  simp [splitEquiv]

private noncomputable def unionDist (n : ℕ) (p : Finset (Fin n) → ℝ) : Finset (Fin n) → ℝ :=
  fun C => ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), if A ∪ B = C then p A * p B else 0

private lemma union_entropy_scaled : ∀ (n : ℕ) (p : Finset (Fin n) → ℝ),
    (∀ A, 0 ≤ p A) → (∑ A : Finset (Fin n), p A = 1) →
    ∀ (θ : ℝ),
      (∀ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A), p A ≤ θ) →
      phi * (1 - θ) * shannon p ≤ shannon (unionDist n p) := by
  intro n
  induction n with
  | zero =>
    intro p hp0 hp1 θ _
    have huniq : ∀ A : Finset (Fin 0), A = ∅ := fun A => Finset.eq_empty_of_isEmpty A
    have hp_empty : p ∅ = 1 := by
      have hsum : ∑ A : Finset (Fin 0), p A = p ∅ := by
        rw [Finset.sum_eq_single ∅]
        · intro A _ hne; exact absurd (huniq A) hne
        · intro h; exact absurd (Finset.mem_univ ∅) h
      linarith
    have hq_empty : unionDist 0 p ∅ = 1 := by
      unfold unionDist
      have h1 : ∀ A : Finset (Fin 0),
          (∑ B : Finset (Fin 0), if A ∪ B = ∅ then p A * p B else 0) = p A * p ∅ := by
        intro A
        rw [Finset.sum_eq_single ∅]
        · simp [huniq A]
        · intro B _ hne; exact absurd (huniq B) hne
        · intro h; exact absurd (Finset.mem_univ ∅) h
      simp_rw [h1]
      rw [← Finset.sum_mul, hp1, hp_empty, one_mul]
    have hsp : shannon p = 0 := by
      unfold shannon
      rw [Finset.sum_eq_single ∅]
      · simp [hp_empty]
      · intro A _ hne; exact absurd (huniq A) hne
      · intro h; exact absurd (Finset.mem_univ ∅) h
    have hsq : shannon (unionDist 0 p) = 0 := by
      unfold shannon
      rw [Finset.sum_eq_single ∅]
      · simp [hq_empty]
      · intro A _ hne; exact absurd (huniq A) hne
      · intro h; exact absurd (Finset.mem_univ ∅) h
    rw [hsp, hsq, mul_zero]
  | succ n ih =>
    intro p hp0 hp1 θ hθ
    let e := (splitEquiv n).symm
    let rp : Finset (Fin n) × Bool → ℝ := p ∘ e
    let rq : Finset (Fin n) × Bool → ℝ := unionDist (n + 1) p ∘ e
    have hrp0 : ∀ x, 0 ≤ rp x := fun x => hp0 (e x)
    have hrq0 : ∀ x, 0 ≤ rq x := fun x => by
      dsimp only [rq, Function.comp, unionDist]
      exact Finset.sum_nonneg (fun A _ => Finset.sum_nonneg (fun B _ => by
        by_cases h : A ∪ B = e x
        · simp only [h, ite_true]; exact mul_nonneg (hp0 A) (hp0 B)
        · simp only [h, ite_false]; exact le_refl 0))
    let p' : Finset (Fin n) → ℝ := fun A' => rp (A', false) + rp (A', true)
    let q' : Finset (Fin n) → ℝ := fun C' => rq (C', false) + rq (C', true)
    let c0p : Finset (Fin n) → ℝ := fun A' => if p' A' = 0 then 0 else rp (A', false) / p' A'
    let c0q : Finset (Fin n) → ℝ := fun C' => if q' C' = 0 then 0 else rq (C', false) / q' C'
    have hp'0 : ∀ A', 0 ≤ p' A' := fun A' => add_nonneg (hrp0 (A', false)) (hrp0 (A', true))
    have hp'1 : ∑ A' : Finset (Fin n), p' A' = 1 := by
      have h1 : ∑ x : Finset (Fin n) × Bool, rp x = 1 := by
        rw [← hp1]
        exact Fintype.sum_equiv e _ _ (fun _ => rfl)
      rw [Fintype.sum_prod_type] at h1
      simpa [p', Fintype.sum_bool, add_comm] using h1
    have hrq_eq : ∀ (C' : Finset (Fin n)) (c : Bool),
        rq (C', c) = ∑ x : Finset (Fin n) × Bool, ∑ y : Finset (Fin n) × Bool,
          if x.1 ∪ y.1 = C' ∧ (x.2 || y.2) = c then rp x * rp y else 0 := by
      intro C' c
      dsimp only [rq, Function.comp, unionDist]
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      have hiff : e x ∪ e y = e (C', c) ↔ x.1 ∪ y.1 = C' ∧ (x.2 || y.2) = c := by
        have h1 : splitEquiv n (e x ∪ e y) = (x.1 ∪ y.1, x.2 || y.2) := by
          rw [splitEquiv_union]; simp [e]
        constructor
        · intro heq
          have := congrArg (splitEquiv n) heq
          rw [h1] at this
          simp only [e, Equiv.apply_symm_apply, Prod.mk.injEq] at this
          exact this
        · rintro ⟨h1', h2'⟩
          apply (splitEquiv n).injective
          rw [h1, h1', h2']
          simp [e]
      by_cases h : x.1 ∪ y.1 = C' ∧ (x.2 || y.2) = c
      · simp only [hiff.mpr h, h, ite_true]; rfl
      · simp only [mt hiff.mp h, h, ite_false]
    have hq'_eq : q' = unionDist n p' := by
      ext C'
      dsimp only [q', unionDist]
      rw [hrq_eq C' false, hrq_eq C' true, Fintype.sum_prod_type, Fintype.sum_prod_type,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun A' _ => ?_)
      rw [← Finset.sum_add_distrib]
      simp_rw [← Finset.sum_add_distrib]
      have hcomb : ∀ (b1 : Bool) (y : Finset (Fin n) × Bool),
          (if A' ∪ y.1 = C' ∧ (b1 || y.2) = false then rp (A', b1) * rp y else 0) +
          (if A' ∪ y.1 = C' ∧ (b1 || y.2) = true then rp (A', b1) * rp y else 0) =
          if A' ∪ y.1 = C' then rp (A', b1) * rp y else 0 := by
        intro b1 y
        cases b1 || y.2 <;> by_cases hU : A' ∪ y.1 = C' <;> simp [hU]
      simp_rw [hcomb]
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun B' _ => ?_)
      by_cases hU : A' ∪ B' = C'
      · simp only [hU, ite_true, Fintype.sum_bool, p']; ring
      · simp [hU]
    have hrq_false : ∀ C' : Finset (Fin n),
        rq (C', false) = ∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
          if A' ∪ B' = C' then p' A' * p' B' * (c0p A' * c0p B') else 0 := by
      intro C'
      rw [hrq_eq C' false, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun A' _ => ?_)
      simp_rw [Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun B' _ => ?_)
      have hterm : (∑ b1 : Bool, ∑ b2 : Bool,
          if A' ∪ B' = C' ∧ (b1 || b2) = false then rp (A', b1) * rp (B', b2) else 0) =
          if A' ∪ B' = C' then rp (A', false) * rp (B', false) else 0 := by
        simp only [Fintype.sum_bool]
        by_cases hU : A' ∪ B' = C' <;> simp [hU]
      rw [hterm]
      have hpc : ∀ X' : Finset (Fin n), p' X' * c0p X' = rp (X', false) := by
        intro X'
        dsimp only [c0p]
        by_cases h0 : p' X' = 0
        · simp only [h0, ite_true, mul_zero]
          have h1 := hrp0 (X', false); have h2 := hrp0 (X', true)
          dsimp only [p'] at h0; linarith
        · simp only [h0, ite_false, mul_div_cancel₀ _ h0]
      by_cases hU : A' ∪ B' = C'
      · simp only [hU, ite_true, ← hpc A', ← hpc B']; ring
      · simp only [hU, ite_false]
    have hc0p_mem : ∀ A', c0p A' ∈ Set.Icc (0 : ℝ) 1 := by
      intro A'
      dsimp only [c0p]
      by_cases h0 : p' A' = 0
      · simp only [h0, ite_true]; exact ⟨le_refl 0, zero_le_one⟩
      · simp only [h0, ite_false]
        have hpos : 0 < p' A' := lt_of_le_of_ne (hp'0 A') (Ne.symm h0)
        refine ⟨div_nonneg (hrp0 (A', false)) (le_of_lt hpos), ?_⟩
        rw [div_le_one hpos]
        dsimp only [p']; linarith [hrp0 (A', true)]
    have hθ' : ∀ i : Fin n,
        ∑ A' ∈ Finset.univ.filter (fun A' : Finset (Fin n) => i ∈ A'), p' A' ≤ θ := by
      intro i
      have heq : (∑ A' ∈ Finset.univ.filter (fun A' : Finset (Fin n) => i ∈ A'), p' A') =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (n + 1)) => i.castSucc ∈ A), p A := by
        have hl : (∑ A' ∈ Finset.univ.filter (fun A' : Finset (Fin n) => i ∈ A'), p' A') =
            ∑ x : Finset (Fin n) × Bool, if i ∈ x.1 then rp x else 0 := by
          rw [Fintype.sum_prod_type, Finset.sum_filter]
          refine Finset.sum_congr rfl (fun A' _ => ?_)
          by_cases hi : i ∈ A'
          · simp [hi, p', add_comm]
          · simp [hi]
        have hr : (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (n + 1)) => i.castSucc ∈ A), p A) =
            ∑ x : Finset (Fin n) × Bool, if i ∈ x.1 then rp x else 0 := by
          rw [Finset.sum_filter, ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
          refine Finset.sum_congr rfl (fun x _ => ?_)
          have hiff : i.castSucc ∈ e x ↔ i ∈ x.1 := by
            rw [splitEquiv_mem_castSucc]; simp [e]
          by_cases hi : i ∈ x.1
          · simp only [hiff.mpr hi, hi, ite_true]; rfl
          · simp only [mt hiff.mp hi, hi, ite_false]
        rw [hl, hr]
      rw [heq]
      exact hθ i.castSucc
    have hlast_ge : 1 - θ ≤ ∑ B' : Finset (Fin n), p' B' * c0p B' := by
      have hpc : ∀ B' : Finset (Fin n), p' B' * c0p B' = rp (B', false) := by
        intro B'
        dsimp only [c0p]
        by_cases h0 : p' B' = 0
        · simp only [h0, ite_true, mul_zero]
          have h1 := hrp0 (B', false); have h2 := hrp0 (B', true)
          dsimp only [p'] at h0; linarith
        · simp only [h0, ite_false, mul_div_cancel₀ _ h0]
      simp_rw [hpc]
      have hsum_true : (∑ B' : Finset (Fin n), rp (B', true)) =
          ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin (n + 1)) => Fin.last n ∈ A), p A := by
        rw [Finset.sum_filter, ← Fintype.sum_equiv e _ _ (fun _ => rfl)]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl (fun B' _ => ?_)
        rw [Fintype.sum_bool]
        have hf : ¬ Fin.last n ∈ e (B', false) := by
          rw [splitEquiv_mem_last]; simp [e]
        have ht : Fin.last n ∈ e (B', true) := by
          rw [splitEquiv_mem_last]; simp [e]
        simp [hf, ht, rp]
      have htot : (∑ B' : Finset (Fin n), rp (B', false)) +
          (∑ B' : Finset (Fin n), rp (B', true)) = 1 := by
        rw [← Finset.sum_add_distrib]
        exact hp'1
      linarith [hθ (Fin.last n)]
    have hchain_p : shannon p = shannon p' + ∑ A' : Finset (Fin n), p' A' * binEnt (c0p A') := by
      rw [← shannon_equiv e p]
      exact chain_rule_bool rp hrp0
    have hchain_q : shannon (unionDist (n + 1) p) =
        shannon q' + ∑ C' : Finset (Fin n), q' C' * binEnt (c0q C') := by
      rw [← shannon_equiv e (unionDist (n + 1) p)]
      exact chain_rule_bool rq hrq0
    have hjensen_C : ∀ C' : Finset (Fin n),
        (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
          if A' ∪ B' = C' then p' A' * p' B' * binEnt (c0p A' * c0p B') else 0) ≤
        q' C' * binEnt (c0q C') := by
      intro C'
      by_cases hq0 : q' C' = 0
      · rw [hq0, zero_mul]
        have hall0 : ∀ A' B' : Finset (Fin n), A' ∪ B' = C' → p' A' * p' B' = 0 := by
          intro A' B' hU
          have hqeq : q' C' = ∑ X' : Finset (Fin n), ∑ Y' : Finset (Fin n),
              if X' ∪ Y' = C' then p' X' * p' Y' else 0 := by rw [hq'_eq]; rfl
          have hterm_nn : ∀ X' Y' : Finset (Fin n),
              0 ≤ (if X' ∪ Y' = C' then p' X' * p' Y' else 0) := by
            intro X' Y'
            by_cases h : X' ∪ Y' = C'
            · simp only [h, ite_true]; exact mul_nonneg (hp'0 X') (hp'0 Y')
            · simp only [h, ite_false]; exact le_refl 0
          have hle1 : (∑ Y' : Finset (Fin n), if A' ∪ Y' = C' then p' A' * p' Y' else 0) ≤ q' C' := by
            rw [hqeq]
            exact Finset.single_le_sum
              (f := fun X' => ∑ Y' : Finset (Fin n), if X' ∪ Y' = C' then p' X' * p' Y' else 0)
              (fun X' _ => Finset.sum_nonneg (fun Y' _ => hterm_nn X' Y'))
              (Finset.mem_univ A')
          have hle2 : (if A' ∪ B' = C' then p' A' * p' B' else 0) ≤
              ∑ Y' : Finset (Fin n), if A' ∪ Y' = C' then p' A' * p' Y' else 0 :=
            Finset.single_le_sum
              (f := fun Y' => if A' ∪ Y' = C' then p' A' * p' Y' else 0)
              (fun Y' _ => hterm_nn A' Y')
              (Finset.mem_univ B')
          simp only [hU, ite_true] at hle2
          exact le_antisymm (by linarith) (mul_nonneg (hp'0 A') (hp'0 B'))
        have hzero : (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
            if A' ∪ B' = C' then p' A' * p' B' * binEnt (c0p A' * c0p B') else 0) = 0 := by
          refine Finset.sum_eq_zero (fun A' _ => Finset.sum_eq_zero (fun B' _ => ?_))
          by_cases hU : A' ∪ B' = C'
          · simp only [hU, ite_true, hall0 A' B' hU, zero_mul]
          · simp only [hU, ite_false]
        linarith
      · have hqpos : 0 < q' C' := lt_of_le_of_ne (add_nonneg (hrq0 (C', false)) (hrq0 (C', true))) (Ne.symm hq0)
        let S := (Finset.univ : Finset (Finset (Fin n) × Finset (Fin n))).filter (fun z => z.1 ∪ z.2 = C')
        let w : Finset (Fin n) × Finset (Fin n) → ℝ := fun z => p' z.1 * p' z.2 / q' C'
        have hw0 : ∀ z ∈ S, 0 ≤ w z := fun z _ =>
          div_nonneg (mul_nonneg (hp'0 z.1) (hp'0 z.2)) (le_of_lt hqpos)
        have hw1 : ∑ z ∈ S, w z = 1 := by
          have hsum : ∑ z ∈ S, p' z.1 * p' z.2 = q' C' := by
            rw [hq'_eq]
            dsimp only [S, unionDist]
            rw [Finset.sum_filter, Fintype.sum_prod_type]
          simp only [w, ← Finset.sum_div, hsum, div_self hq0]
        have hmem : ∀ z ∈ S, c0p z.1 * c0p z.2 ∈ Set.Icc (0 : ℝ) 1 := fun z _ =>
          ⟨mul_nonneg (hc0p_mem z.1).1 (hc0p_mem z.2).1,
            by nlinarith [(hc0p_mem z.1).1, (hc0p_mem z.1).2, (hc0p_mem z.2).1, (hc0p_mem z.2).2]⟩
        have hj := binEnt_concaveOn.le_map_sum hw0 hw1 hmem
        simp only [smul_eq_mul] at hj
        have havg : (∑ z ∈ S, w z * (c0p z.1 * c0p z.2)) = c0q C' := by
          dsimp only [c0q]
          simp only [hq0, ite_false]
          rw [hrq_false C']
          have hnum : (∑ z ∈ S, p' z.1 * p' z.2 * (c0p z.1 * c0p z.2)) =
              ∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
                if A' ∪ B' = C' then p' A' * p' B' * (c0p A' * c0p B') else 0 := by
            dsimp only [S]
            rw [Finset.sum_filter, Fintype.sum_prod_type]
          rw [← hnum, Finset.sum_div]
          refine Finset.sum_congr rfl (fun z _ => ?_)
          dsimp only [w]; ring
        rw [havg] at hj
        have hmul := mul_le_mul_of_nonneg_left hj (le_of_lt hqpos)
        have hlhs : q' C' * ∑ z ∈ S, w z * binEnt (c0p z.1 * c0p z.2) =
            ∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
              if A' ∪ B' = C' then p' A' * p' B' * binEnt (c0p A' * c0p B') else 0 := by
          rw [Finset.mul_sum]
          have heq : (∑ z ∈ S, q' C' * (w z * binEnt (c0p z.1 * c0p z.2))) =
              ∑ z ∈ S, p' z.1 * p' z.2 * binEnt (c0p z.1 * c0p z.2) := by
            refine Finset.sum_congr rfl (fun z _ => ?_)
            dsimp only [w]; field_simp [hq0]
          rw [heq]
          dsimp only [S]
          rw [Finset.sum_filter, Fintype.sum_prod_type]
        linarith
    have hcond_bound :
        phi * (1 - θ) * (∑ A' : Finset (Fin n), p' A' * binEnt (c0p A')) ≤
        ∑ C' : Finset (Fin n), q' C' * binEnt (c0q C') := by
      have h1 : (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
          p' A' * p' B' * binEnt (c0p A' * c0p B')) ≤
          ∑ C' : Finset (Fin n), q' C' * binEnt (c0q C') := by
        have hsum_j := Finset.sum_le_sum (s := Finset.univ) (fun C' _ => hjensen_C C')
        have hswap : (∑ C' : Finset (Fin n), ∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
            if A' ∪ B' = C' then p' A' * p' B' * binEnt (c0p A' * c0p B') else 0) =
            ∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
              p' A' * p' B' * binEnt (c0p A' * c0p B') := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun A' _ => ?_)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun B' _ => ?_)
          simp
        linarith
      have h2 : phi * (∑ B' : Finset (Fin n), p' B' * c0p B') *
          (∑ A' : Finset (Fin n), p' A' * binEnt (c0p A')) ≤
          ∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
            p' A' * p' B' * binEnt (c0p A' * c0p B') := by
        have hterm : ∀ A' B' : Finset (Fin n),
            (phi / 2) * (p' A' * p' B' * (c0p B' * binEnt (c0p A') + c0p A' * binEnt (c0p B'))) ≤
            p' A' * p' B' * binEnt (c0p A' * c0p B') := by
          intro A' B'
          have hb := boppana_2d (c0p A') (c0p B') (hc0p_mem A').1 (hc0p_mem A').2
            (hc0p_mem B').1 (hc0p_mem B').2
          have hconst : (1 + Real.sqrt 5) / 4 = phi / 2 := by unfold phi; ring
          rw [hconst] at hb
          have hmul := mul_le_mul_of_nonneg_left hb (mul_nonneg (hp'0 A') (hp'0 B'))
          linarith
        have hsum2 := Finset.sum_le_sum (s := Finset.univ) (fun A' _ =>
          Finset.sum_le_sum (s := Finset.univ) (fun B' _ => hterm A' B'))
        have hfact : (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
            (phi / 2) * (p' A' * p' B' * (c0p B' * binEnt (c0p A') + c0p A' * binEnt (c0p B')))) =
            phi * (∑ B' : Finset (Fin n), p' B' * c0p B') *
              (∑ A' : Finset (Fin n), p' A' * binEnt (c0p A')) := by
          have h1s : (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
              (p' A' * binEnt (c0p A')) * (p' B' * c0p B')) =
              (∑ A' : Finset (Fin n), p' A' * binEnt (c0p A')) *
              (∑ B' : Finset (Fin n), p' B' * c0p B') := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have h2s : (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n),
              (p' A' * c0p A') * (p' B' * binEnt (c0p B'))) =
              (∑ A' : Finset (Fin n), p' A' * c0p A') *
              (∑ B' : Finset (Fin n), p' B' * binEnt (c0p B')) := by
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          have hrew : ∀ A' B' : Finset (Fin n),
              (phi / 2) * (p' A' * p' B' * (c0p B' * binEnt (c0p A') + c0p A' * binEnt (c0p B'))) =
              (phi / 2) * ((p' A' * binEnt (c0p A')) * (p' B' * c0p B')) +
              (phi / 2) * ((p' A' * c0p A') * (p' B' * binEnt (c0p B'))) := by
            intro A' B'; ring
          have hpull : ∀ f : Finset (Fin n) → Finset (Fin n) → ℝ,
              (∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n), (phi / 2) * f A' B') =
              (phi / 2) * ∑ A' : Finset (Fin n), ∑ B' : Finset (Fin n), f A' B' := fun f => by
            simp_rw [← Finset.mul_sum]
          simp_rw [hrew, Finset.sum_add_distrib]
          rw [hpull, hpull, h1s, h2s]
          ring
        linarith
      have hcond_nn : 0 ≤ ∑ A' : Finset (Fin n), p' A' * binEnt (c0p A') :=
        Finset.sum_nonneg (fun A' _ => mul_nonneg (hp'0 A')
          (binEnt_nonneg (hc0p_mem A').1 (hc0p_mem A').2))
      have h3 : phi * (1 - θ) * (∑ A' : Finset (Fin n), p' A' * binEnt (c0p A')) ≤
          phi * (∑ B' : Finset (Fin n), p' B' * c0p B') *
            (∑ A' : Finset (Fin n), p' A' * binEnt (c0p A')) := by
        have hstep := mul_le_mul_of_nonneg_left hlast_ge (le_of_lt phi_pos)
        exact mul_le_mul_of_nonneg_right hstep hcond_nn
      exact le_trans h3 (le_trans h2 h1)
    have hih := ih p' hp'0 hp'1 θ hθ'
    rw [← hq'_eq] at hih
    rw [hchain_p, hchain_q]
    linarith

private lemma union_entropy_increase (n : ℕ) (p : Finset (Fin n) → ℝ)
    (hp0 : ∀ A, 0 ≤ p A) (hp1 : ∑ A : Finset (Fin n), p A = 1) :
    ((∀ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A), p A ≤
        (3 - Real.sqrt 5) / 2) → shannon p ≤ shannon (unionDist n p)) ∧
    (0 < shannon p →
      (∀ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A), p A <
        (3 - Real.sqrt 5) / 2) → shannon p < shannon (unionDist n p)) := by
  constructor
  · intro hle
    have h := union_entropy_scaled n p hp0 hp1 ((3 - Real.sqrt 5) / 2) hle
    rw [one_sub_threshold, phi_mul_psi, one_mul] at h
    exact h
  · intro hpos hlt
    by_cases hn : n = 0
    · subst hn
      have huniq : ∀ A : Finset (Fin 0), A = ∅ := fun A => Finset.eq_empty_of_isEmpty A
      have hp_empty : p ∅ = 1 := by
        have hsum : ∑ A : Finset (Fin 0), p A = p ∅ := by
          rw [Finset.sum_eq_single ∅]
          · intro A _ hne; exact absurd (huniq A) hne
          · intro h; exact absurd (Finset.mem_univ ∅) h
        linarith
      have hsp : shannon p = 0 := by
        unfold shannon
        rw [Finset.sum_eq_single ∅]
        · simp [hp_empty]
        · intro A _ hne; exact absurd (huniq A) hne
        · intro h; exact absurd (Finset.mem_univ ∅) h
      linarith
    · have hne : (Finset.univ : Finset (Fin n)).Nonempty := by
        have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
        exact Finset.univ_nonempty
      let marg : Fin n → ℝ := fun i =>
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A), p A
      let θ : ℝ := Finset.univ.sup' hne marg
      have hθ_le : ∀ i : Fin n, marg i ≤ θ := fun i =>
        Finset.le_sup' marg (Finset.mem_univ i)
      have hθ_lt : θ < (3 - Real.sqrt 5) / 2 := by
        rw [Finset.sup'_lt_iff]
        intro i _; exact hlt i
      have hscale_gt : 1 < phi * (1 - θ) := by
        have h1 : psi < 1 - θ := by linarith [one_sub_threshold]
        have h2 := mul_lt_mul_of_pos_left h1 phi_pos
        linarith [phi_mul_psi]
      have hmain := union_entropy_scaled n p hp0 hp1 θ hθ_le
      have hstrict : shannon p < phi * (1 - θ) * shannon p := by nlinarith
      exact lt_of_lt_of_le hstrict hmain

/-! ### Section 6: Frankl union-closed sets conjecture (3 - sqrt(5))/2 bound -/

private lemma frankl_lower_bound (n : ℕ) (ℱ : Finset (Finset (Fin n)))
    (hne : ∃ A ∈ ℱ, A.Nonempty)
    (hclosed : ∀ A ∈ ℱ, ∀ B ∈ ℱ, A ∪ B ∈ ℱ) :
    ∃ i : Fin n, ((3 - Real.sqrt 5) / 2) * (ℱ.card : ℝ) ≤
      ((ℱ.filter (fun A => i ∈ A)).card : ℝ) := by
  rcases hne with ⟨A0, hA0_mem, hA0_ne⟩
  have hFne : ℱ.Nonempty := ⟨A0, hA0_mem⟩
  by_cases hcard1 : ℱ.card = 1
  · rcases hA0_ne with ⟨i0, hi0⟩
    refine ⟨i0, ?_⟩
    have hsub : A0 ∈ ℱ.filter (fun A => i0 ∈ A) := Finset.mem_filter.mpr ⟨hA0_mem, hi0⟩
    have hfilt_pos : 1 ≤ (ℱ.filter (fun A => i0 ∈ A)).card := Finset.card_pos.mpr ⟨A0, hsub⟩
    have hfilt_cast : (1 : ℝ) ≤ ((ℱ.filter (fun A => i0 ∈ A)).card : ℝ) := by exact_mod_cast hfilt_pos
    rw [hcard1]
    simp only [Nat.cast_one, mul_one]
    linarith [two_lt_sqrt5]
  · have hcard_ge2 : 2 ≤ ℱ.card := by
      have hpos := hFne.card_pos
      omega
    have hcard_pos : (0 : ℝ) < (ℱ.card : ℝ) := Nat.cast_pos.mpr hFne.card_pos
    have hcard_gt1 : (1 : ℝ) < (ℱ.card : ℝ) := by
      have : (2 : ℝ) ≤ (ℱ.card : ℝ) := by exact_mod_cast hcard_ge2
      linarith
    by_contra hall
    push Not at hall
    let p : Finset (Fin n) → ℝ := fun A => if A ∈ ℱ then ((ℱ.card : ℝ))⁻¹ else 0
    have hp0 : ∀ A, 0 ≤ p A := by
      intro A; by_cases hA : A ∈ ℱ
      · simp [p, hA, inv_nonneg.mpr (le_of_lt hcard_pos)]
      · simp [p, hA]
    have hp1 : ∑ A : Finset (Fin n), p A = 1 := by
      have heq : ∑ A : Finset (Fin n), p A = ∑ A ∈ ℱ, ((ℱ.card : ℝ))⁻¹ := by
        simp [p, Finset.sum_ite_mem]
      rw [heq, Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ (ne_of_gt hcard_pos)]
    have hsp : shannon p = Real.logb 2 (ℱ.card : ℝ) := by
      unfold shannon
      have hterm : ∀ A : Finset (Fin n),
          (if p A ≤ 0 then 0 else -p A * Real.logb 2 (p A)) =
          if A ∈ ℱ then ((ℱ.card : ℝ))⁻¹ * Real.logb 2 (ℱ.card : ℝ) else 0 := by
        intro A
        by_cases hA : A ∈ ℱ
        · have hpos : 0 < ((ℱ.card : ℝ))⁻¹ := inv_pos.mpr hcard_pos
          simp only [p, hA, ite_true, not_le.mpr hpos, ite_false, Real.logb_inv]
          ring
        · simp [p, hA]
      simp_rw [hterm]
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ (ne_of_gt hcard_pos), one_mul]
    have hsp_pos : 0 < shannon p := by
      rw [hsp]
      exact Real.logb_pos (by norm_num) hcard_gt1
    have hmarg : ∀ i : Fin n,
        ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A), p A <
        (3 - Real.sqrt 5) / 2 := by
      intro i
      have heq : (∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A), p A) =
          ((ℱ.filter (fun A => i ∈ A)).card : ℝ) / (ℱ.card : ℝ) := by
        rw [Finset.sum_filter]
        have hrew : ∀ A : Finset (Fin n),
            (if i ∈ A then p A else 0) =
            if A ∈ ℱ.filter (fun A => i ∈ A) then ((ℱ.card : ℝ))⁻¹ else 0 := by
          intro A
          by_cases hA : A ∈ ℱ <;> by_cases hi : i ∈ A <;> simp [p, hA, hi]
        simp_rw [hrew]
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
      rw [heq, div_lt_iff₀ hcard_pos]
      exact hall i
    have hstrict := (union_entropy_increase n p hp0 hp1).2 hsp_pos hmarg
    have hq0 : ∀ C, 0 ≤ unionDist n p C := fun C =>
      Finset.sum_nonneg (fun A _ => Finset.sum_nonneg (fun B _ => by
        by_cases h : A ∪ B = C
        · simp only [h, ite_true]; exact mul_nonneg (hp0 A) (hp0 B)
        · simp only [h, ite_false]; exact le_refl 0))
    have hq1 : ∑ C : Finset (Fin n), unionDist n p C = 1 := by
      unfold unionDist
      rw [Finset.sum_comm]
      have h1 : ∀ A : Finset (Fin n),
          (∑ C : Finset (Fin n), ∑ B : Finset (Fin n), if A ∪ B = C then p A * p B else 0) =
          ∑ B : Finset (Fin n), p A * p B := by
        intro A
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun B _ => ?_)
        simp
      simp_rw [h1, ← Finset.mul_sum, hp1, mul_one]
      exact hp1
    have hqsupp : ∀ C, C ∉ ℱ → unionDist n p C = 0 := by
      intro C hC
      unfold unionDist
      refine Finset.sum_eq_zero (fun A _ => Finset.sum_eq_zero (fun B _ => ?_))
      by_cases hU : A ∪ B = C
      · simp only [hU, ite_true]
        by_cases hA : A ∈ ℱ
        · by_cases hB : B ∈ ℱ
          · exact absurd (hU ▸ hclosed A hA B hB) hC
          · simp [p, hB]
        · simp [p, hA]
      · simp only [hU, ite_false]
    have hupper := shannon_le_logb_card (unionDist n p) ℱ hFne hq0 hq1 hqsupp
    linarith

end Conjectures.Goldbach.FranklGilmerAux

theorem Conjectures.Goldbach.FranklGilmerUnionClosedEntropy : (by
  classical
  exact (let binEnt : ℝ → ℝ := fun p => if p ≤ 0 ∨ 1 ≤ p then 0 else -p * Real.logb 2 p - (1 - p) * Real.logb 2 (1 - p); let shannon {α : Type} [Fintype α] (p : α → ℝ) : ℝ := ∑ a : α, if p a ≤ 0 then 0 else -p a * Real.logb 2 (p a); (∀ p q t : ℝ, 0 ≤ p → p ≤ 1 → 0 ≤ q → q ≤ 1 → 0 ≤ t → t ≤ 1 → t * binEnt p + (1 - t) * binEnt q ≤ binEnt (t * p + (1 - t) * q)) ∧ (∀ (m n : ℕ) (μ : Fin m × Fin n → ℝ), (∀ z, 0 ≤ μ z) → (∑ z : Fin m × Fin n, μ z = 1) → shannon μ ≤ shannon (fun i : Fin m => ∑ j : Fin n, μ (i, j)) + shannon (fun j : Fin n => ∑ i : Fin m, μ (i, j))) ∧ (∀ x : ℝ, 0 ≤ x → x ≤ 1 → ((1 + Real.sqrt 5) / 2) * x * binEnt x ≤ binEnt (x ^ 2)) ∧ (∀ x y : ℝ, 0 ≤ x → x ≤ 1 → 0 ≤ y → y ≤ 1 → ((1 + Real.sqrt 5) / 4) * (y * binEnt x + x * binEnt y) ≤ binEnt (x * y)) ∧ (∀ (n : ℕ) (p : Finset (Fin n) → ℝ), (∀ A, 0 ≤ p A) → (∑ A : Finset (Fin n), p A = 1) → let q : Finset (Fin n) → ℝ := fun C => ∑ A : Finset (Fin n), ∑ B : Finset (Fin n), if A ∪ B = C then p A * p B else 0; ((∀ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A), p A ≤ (3 - Real.sqrt 5) / 2) → shannon p ≤ shannon q) ∧ (0 < shannon p → (∀ i : Fin n, ∑ A ∈ Finset.univ.filter (fun A : Finset (Fin n) => i ∈ A), p A < (3 - Real.sqrt 5) / 2) → shannon p < shannon q)) ∧ (∀ (n : ℕ) (ℱ : Finset (Finset (Fin n))), (∃ A ∈ ℱ, A.Nonempty) → (∀ A ∈ ℱ, ∀ B ∈ ℱ, A ∪ B ∈ ℱ) → ∃ i : Fin n, ((3 - Real.sqrt 5) / 2) * (ℱ.card : ℝ) ≤ ((ℱ.filter (fun A => i ∈ A)).card : ℝ)))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Conjectures.Goldbach.FranklGilmerAux.binEnt_concave_pair
  · exact Conjectures.Goldbach.FranklGilmerAux.shannon_subadd
  · exact Conjectures.Goldbach.FranklGilmerAux.boppana_1d
  · exact Conjectures.Goldbach.FranklGilmerAux.boppana_2d
  · intro n p hp0 hp1
    have h := Conjectures.Goldbach.FranklGilmerAux.union_entropy_increase n p hp0 hp1
    dsimp only [Conjectures.Goldbach.FranklGilmerAux.shannon,
      Conjectures.Goldbach.FranklGilmerAux.unionDist] at h
    convert h <;> (dsimp only; congr!)
  · exact Conjectures.Goldbach.FranklGilmerAux.frankl_lower_bound
