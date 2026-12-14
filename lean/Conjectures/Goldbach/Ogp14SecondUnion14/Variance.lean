import Conjectures.Goldbach.Ogp14SecondUnion14.OrbitFields
import Conjectures.Goldbach.Ogp14SecondUnion14.Torsion

open Finset Filter FiniteLevel Topology
open scoped Classical
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

def OrbitFields : Prop :=
  ∃ (cost : ℝ) (score : ℕ → ℕ → ℝ) (start : ℕ), 0 < cost ∧
    ∀ ell : ℕ, ell.Prime → start ≤ ell →
      (∀ prime : ℕ, ∀ [Fact prime.Prime], ¬ ell ∣ Nat.card (Pt model prime) → score ell prime = 0) ∧
      orbit cost ell (score ell) ∧
      orbit cost ell (fun prime => score ell prime * (score ell prime - (ell - 1 : ℝ))) ∧
      ∀ other : ℕ, other.Prime → start ≤ other → ell ≠ other →
        orbit cost (ell * other) (fun prime => score ell prime * score other prime)

def deviation (score : ℕ → ℕ → ℝ) (ell prime : ℕ) := (score ell prime - 1) / ell

lemma cross_term {score : ℕ → ℕ → ℝ} {left right bound : ℕ} (hl : 1 ≤ left) (hr : 1 ≤ right)
    {err : ℝ} (nonneg : 0 ≤ err)
    (first : |discrepancy (score left) bound| ≤ err)
    (second : |discrepancy (score right) bound| ≤ err)
    (both : |discrepancy (fun prime => score left prime * score right prime) bound| ≤ err) :
    ∑ prime ∈ primesTo bound, deviation score left prime * deviation score right prime ≤ 3 * err := by
  have pos : (1 : ℝ) ≤ (left : ℝ) * right := by exact_mod_cast Nat.mul_le_mul hl hr
  simp only [deviation,div_mul_div_comm,← sum_div,mul_sub,sub_mul,one_mul,mul_one,
    sum_sub_distrib,sum_const,nsmul_eq_mul]
  rw [div_le_iff₀ (by linarith : 0 < (left : ℝ) * right)]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) pos)
  unfold discrepancy at *
  linarith [(abs_le.mp first).1,(abs_le.mp second).1,(abs_le.mp both).2]

lemma diagonal_term {score : ℕ → ℕ → ℝ} {ell bound : ℕ} (he : 3 ≤ ell)
    {err : ℝ} (nonneg : 0 ≤ err)
    (first : |discrepancy (score ell) bound| ≤ err)
    (both : |discrepancy (fun prime => score ell prime * (score ell prime - (ell - 1 : ℝ))) bound| ≤ err) :
    ∑ prime ∈ primesTo bound, deviation score ell prime * deviation score ell prime ≤
      (primesTo bound).card * (1 / (ell : ℝ)) + 3 * err := by
  have pos : (3 : ℝ) ≤ ell := by exact_mod_cast he
  have gt : (0 : ℝ) < ell := by linarith
  have eq (prime : ℕ) : deviation score ell prime * deviation score ell prime =
      (score ell prime * (score ell prime - (ell - 1 : ℝ)) +
        ((ell : ℝ)-3)*score ell prime + 1) / (ell : ℝ)^2 := by
    unfold deviation
    ring
  simp only [eq,← sum_div,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one]
  rw [div_le_iff₀ (by positivity)]
  have extra := mul_le_mul_of_nonneg_left (abs_le.mp first).2 (by linarith : 0 ≤ (ell : ℝ)-3)
  have small : (ell : ℝ) * err ≤ 3 * err * (ell : ℝ)^2 := by
    rw [mul_comm _ err,mul_comm 3,mul_assoc]
    exact mul_le_mul_of_nonneg_left (by nlinarith) nonneg
  have cancel : (primesTo bound).card * (1 / (ell : ℝ)) * ell^2 =
      ((primesTo bound).card : ℝ) * ell := by field_simp
  rw [add_mul,cancel]
  have control := (abs_le.mp both).2
  unfold discrepancy at control extra
  linarith [Nat.cast_nonneg (α := ℝ) (primesTo bound).card]

lemma variance_bound {score : ℕ → ℕ → ℝ} {base depth bound : ℕ} {err : ℝ}
    (support : ∀ ell ∈ band base 5 (depth/10), ∀ prime ∈ missing base depth bound, score ell prime = 0)
    (estimate : ∀ left ∈ band base 5 (depth/10), ∀ right ∈ band base 5 (depth/10),
      ∑ prime ∈ primesTo bound, deviation score left prime * deviation score right prime ≤
        (if left = right then (primesTo bound).card * (1 / (left : ℝ)) else 0) + 3 * err) :
    ((missing base depth bound).card : ℝ) * massAt base 5 (depth/10)^2 ≤
      (primesTo bound).card * massAt base 5 (depth/10) +
        ((band base 5 (depth/10)).card : ℝ)^2 * (3 * err) := by
  let indices := band base 5 (depth/10)
  let weight := fun prime => ∑ ell ∈ indices, deviation score ell prime
  have zero (prime) (mem : prime ∈ missing base depth bound) :
      weight prime = -massAt base 5 (depth/10) := by
    unfold weight massAt
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun ell he => by simp [deviation,support ell he prime mem,neg_div]
  calc
    _ = ∑ prime ∈ missing base depth bound, weight prime ^ 2 := by
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun prime mem => by rw [zero prime mem,neg_sq]
    _ ≤ ∑ prime ∈ primesTo bound, weight prime ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ left ∈ indices, ∑ right ∈ indices, ∑ prime ∈ primesTo bound,
        deviation score left prime * deviation score right prime := by
      simp only [weight,sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ left ∈ indices, ∑ right ∈ indices,
        ((if left = right then (primesTo bound).card * (1 / (left : ℝ)) else 0) + 3 * err) :=
      sum_le_sum fun left hl => sum_le_sum fun right hr => estimate left hl right hr
    _ = _ := by
      simp only [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
      rw [sum_congr rfl (fun ell (he : ell ∈ indices) => ite_eq_left he), ← mul_sum]
      unfold massAt indices
      ring

theorem mass_grows {limit : ℝ} : ∀ᶠ depth : ℕ in atTop, ∀ᶠ bound : ℕ in atTop,
    limit ≤ massAt (baseAt depth bound) 5 (depth/10) := by
  have div : Tendsto (fun depth : ℕ => depth/10) atTop atTop := by
    refine tendsto_atTop.2 fun start => ?_
    filter_upwards [eventually_ge_atTop (10 * start)] with depth hd
    exact Nat.le_div_iff_mul_le (by decide : 0 < 10) |>.mpr (by omega)
  have growth : Tendsto (fun depth : ℕ => Real.log ((depth/10 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp div)
  filter_upwards [eventually_ge_atTop 60,growth.eventually (eventually_gt_atTop
    (limit + Real.log ((5 : ℕ) : ℝ)))] with depth hd high
  have gt : limit < Real.log ((depth/10 : ℕ) : ℝ) - Real.log ((5 : ℕ) : ℝ) := lt_sub_iff_add_lt.mpr high
  exact ((band_mass (by decide : 0 < 5) (show 5 < depth/10 by omega)).comp
    (base_growth depth)).eventually_const_le gt

set_option maxHeartbeats 800000 in
theorem almost_divisor (orbits : OrbitFields) : divisorEstimate := by
  obtain ⟨cost,score,start,hc,fields⟩ := orbits
  obtain ⟨coef,hco,error⟩ := orbit_estimate hc
  intro eps he
  filter_upwards [eventually_ge_atTop 60,mass_grows (limit := max 1 (2 / eps))] with depth hd plenty
  have tiny := cutoff_cost depth (by positivity : 0 < (3 * coef)⁻¹)
  filter_upwards [eventually_ge_atTop 3,plenty,base_window depth,tiny,
    (base_growth depth).eventually (eventually_ge_atTop (start + 3))] with bound hb hm win small big
  let base := baseAt depth bound
  let top := base^(depth/10)
  let indices := band base 5 (depth/10)
  have one : 1 ≤ base := by unfold base; omega
  have ht : 1 ≤ top := Nat.one_le_pow _ _ one
  have ht2 : top^2 ≤ bound := by
    unfold top
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right one (by omega : depth/10 * 2 ≤ 4*depth+3)).trans win.2.1
  have spec (ell : ℕ) (mem : ell ∈ indices) : ell.Prime ∧ start ≤ ell ∧ 3 ≤ ell ∧ ell ≤ top := by
    obtain ⟨size,prime⟩ := mem_filter.mp mem
    obtain ⟨lo,hi⟩ := mem_Ioc.mp size
    have hlo := big.trans ((Nat.le_self_pow (by decide : 5 ≠ 0) base).trans lo.le)
    exact ⟨prime,by omega,by omega,hi⟩
  let err := coef * ((top : ℝ)^2)^4 * errorScale bound
  have nonneg : 0 ≤ errorScale bound := zero_le_one.trans (errorScale_ge hb)
  have herr : 0 ≤ err := by unfold err; positivity
  have control {size : ℕ} (pos : 1 ≤ size) (le : size ≤ top^2) {test : ℕ → ℝ}
      (wit : orbit cost size test) : |discrepancy test bound| ≤ err := by
    refine (error _ _ wit bound pos (le.trans ht2) hb).trans ?_
    unfold err
    gcongr
    exact_mod_cast le
  have single (ell : ℕ) (mem : ell ∈ indices) : |discrepancy (score ell) bound| ≤ err := by
    obtain ⟨prime,lo,_,hi⟩ := spec ell mem
    exact control prime.pos (hi.trans (Nat.le_self_pow two_ne_zero top)) (fields ell prime lo).2.1
  have support : ∀ ell ∈ indices, ∀ prime ∈ missing base depth bound, score ell prime = 0 := by
    intro ell mem prime hit
    obtain ⟨_,proof,fail⟩ := mem_filter.mp hit
    let _ : Fact prime.Prime := proof
    obtain ⟨hell,lo,_⟩ := spec ell mem
    exact (fields _ hell lo).1 prime (fun dvd => fail ⟨ell,mem,dvd⟩)
  have variance := variance_bound support (err := err) (by
    intro left hl right hr
    obtain ⟨pl,lo,leftBig,lu⟩ := spec left hl
    obtain ⟨pr,ro,rightBig,ru⟩ := spec right hr
    split
    · rename_i eq
      subst right
      exact diagonal_term leftBig herr (single left hl)
        (control pl.pos (lu.trans (Nat.le_self_pow two_ne_zero top)) (fields _ pl lo).2.2.1)
    · rename_i ne
      rw [zero_add]
      apply cross_term pl.pos pr.pos herr (single left hl) (single right hr)
      exact control (Nat.mul_pos pl.pos pr.pos) (by rw [sq]; exact Nat.mul_le_mul lu ru)
        ((fields _ pl lo).2.2.2 _ pr ro ne))
  have count : indices.card ≤ top := by
    refine (card_le_card (show indices ⊆ Ioc 0 top from fun ell mem =>
      mem_Ioc.mpr ⟨(spec ell mem).1.pos,(spec ell mem).2.2.2⟩)).trans ?_
    simp
  have power : top^10 ≤ (base^depth)^2 := by
    unfold top; rw [← pow_mul,← pow_mul]; exact Nat.pow_le_pow_right one (by omega)
  have total : (indices.card : ℝ)^2 * (3 * err) ≤ (primesTo bound).card := by
    calc
      _ ≤ (top : ℝ)^2 * (3 * err) := by gcongr
      _ = 3 * coef * ((top : ℝ)^10 * errorScale bound) := by unfold err; ring
      _ ≤ 3 * coef * (((base^depth : ℕ) : ℝ)^2 * errorScale bound) := by gcongr; exact_mod_cast power
      _ ≤ _ := (mul_le_mul_of_nonneg_left small (show 0 ≤ 3 * coef by positivity)).trans
        (by rw [mul_inv_cancel_left₀ (by positivity : 3 * coef ≠ 0)])
  let mass := massAt base 5 (depth/10)
  have large : 1 ≤ mass := (le_max_left _ _).trans hm
  have ample : 2 ≤ eps * mass := by
    rw [mul_comm]; exact (div_le_iff₀ he).mp ((le_max_right _ _).trans hm)
  have aux : mass + 1 ≤ eps * mass^2 := by nlinarith
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < mass^2)).mp
  refine variance.trans ?_
  have paid := mul_le_mul_of_nonneg_left aux (Nat.cast_nonneg (α := ℝ) (primesTo bound).card)
  change (primesTo bound).card * mass + (indices.card : ℝ)^2 * (3 * err) ≤ _
  linarith only [paid,total]

theorem orders_of_orbits (orbits : OrbitFields) : orderEstimate :=
  orders_of_divisors (almost_divisor orbits)

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
