import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Credit

namespace SignedDebit.Sieve
open Finset Filter MidpointWindow MidpointRows MidpointDebit
open scoped Classical Topology
noncomputable section

def rest (B : ℝ) (N q r : ℕ) [Fact q.Prime] :=
  2*costError B N q r r + ∑ t ∈ markRange N r, costError B N q r t

lemma rest_nonneg (B : ℝ) (N q r : ℕ) [Fact q.Prime] : 0 ≤ rest B N q r :=
  by exact add_nonneg (mul_nonneg (by norm_num) (costError_nn ..))
           (sum_nonneg fun t _ => costError_nn B N q r t)

lemma credit_rows (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ r ∈ outer N q, modified N r →
      (2*head/(c-exponent N r)-δ)*scale N q r ≤
        credit N q r + ∑ t ∈ markRange N r, costError B N q r t := by
  obtain ⟨ε,he,hmean⟩ := mark_mean (B := B) hd
  filter_upwards [one_mark B he,eventually_comap.mp hmean,eventually_ge_atTop (2:ℕ)] with N hc hm hn
  intro even q inst hq r hr hmod
  let j : Mark B := ⟨⟨N,q,inst,hq⟩,r,hmod⟩
  have hmean' := hm j rfl
  have hb : c/2 ≤ c-exponent N r := by linarith [hmod.2]
  have hb₀ : 0 < c-exponent N r := lt_of_lt_of_le (by norm_num [c]) hb
  have hscale := div_nonneg (scale_nonneg hn hq.1 r) hb₀.le
  unfold credit
  rw [← sum_add_distrib]
  calc
    _ = (2*head-δ*(c-exponent N r))*(scale N q r/(c-exponent N r)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right ((sub_le_sub_left
      (mul_le_mul_of_nonneg_left hb hd.le) (2*head)).trans hmean') hscale
    _ ≤ ∑ t ∈ (markBands B).cells j u z, (((oneFiber N q r t).card:ℝ) + costError B N q r t) := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro t ht
      exact hc even q hq r hr hmod t (marks_subset hn hmod q ht) (mem_filter.mp ht).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (marks_subset hn hmod q)
      (fun t _ _ => add_nonneg (Nat.cast_nonneg _) (costError_nn B N q r t))

lemma rows {B δ : ℝ} (hB : 0 < B) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q → ∀ r ∈ outer N q,
        rowCost N q r ≤ 2*((if modified N r then sharp (exponent N r)
          else basic (exponent N r)) + 2*δ)*scale N q r + rest B N q r := by
  filter_upwards [base_rows B hd,credit_rows B hd,sharp_cubic hB.le hd,eventually_ge_atTop (2:ℕ)]
    with N h₁ h₂ h₃ hn
  intro even q inst hq r hr
  have hb := h₁ even q hq r hr
  unfold rest
  by_cases h : modified N r
  · rw [modified_cost h,ite_eq_left h,mul_add,sharp_eq]
    simp only [baseSet,ite_eq_left h] at hb
    linarith only [hb,h₂ even q hq r hr h,h₃ even q hq r hr h]
  · rw [rowCost,ite_eq_right h,ite_eq_right h]
    simp only [baseSet,ite_eq_right h] at hb
    have hr' := sum_nonneg (s := markRange N r) fun t _ => costError_nn B N q r t
    linarith only [hb,hr',mul_nonneg hd.le (scale_nonneg hn hq.1 r)]

lemma weighted {B ε δ : ℝ} (hB : 0 < B) (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N →
      ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
        (debit N q:ℝ) ≤ 2*(mass N q sharp basic +
          2*δ*mass N q (fun _ => 1) (fun _ => 1))*(bq N q*U N) + ε*U N := by
  filter_upwards [rows hB hd,joint_budget hB.le (show 0 < ε/6 by positivity),
    eventually_ge_atTop (2:ℕ)] with N hu hj hn
  intro even q inst hq
  have h₁ := hj even q hq (outer N q) (fun r => {r})
  simp only [sum_singleton] at h₁
  have h₂ := hj even q hq (outer N q) (markRange N)
  have hsum : 2*(∑ r ∈ outer N q, rest B N q r) ≤ ε*U N := by
    unfold rest costError
    rw [sum_add_distrib,← mul_sum]
    linarith only [h₁,h₂]
  apply le_trans _ (add_le_add le_rfl hsum)
  rw [outer_eq q hn]
  unfold mass
  rw [Finset.mul_sum,← sum_add_distrib,Finset.mul_sum,Finset.sum_mul,Finset.mul_sum,
    ← sum_add_distrib]
  apply Finset.sum_le_sum
  intro r hr
  have hw : 0 ≤ (weight N r:ℝ) := by unfold weight; split <;> norm_num
  have hw' : (weight N r:ℝ) ≤ 2 := by unfold weight; split <;> norm_num
  refine (mul_le_mul_of_nonneg_left (hu even q hq r hr) hw).trans ?_
  rw [mul_add]
  apply add_le_add _ (mul_le_mul_of_nonneg_right hw' (rest_nonneg B N q r))
  simp only [ite_self,scale]
  exact le_of_eq (by ring)

lemma complete {B : ℝ} (hB : 0 < B) : DebitUpper B := by
  have ho := outer_law B
  intro ε he
  let M := (∫ x in x₀..(c/2), (1:ℝ)/x) + (∫ x in (c/2)..yStar, (1:ℝ)/x) + 1
  let δ := ε/(16*(|M|+1))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : 2*δ*M ≤ ε/8 := by
    have heq : 2*δ*(|M|+1) = ε/8 := by unfold δ; field_simp; ring
    rw [← heq]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (by linarith)) (by positivity)
  have hM := ho (fun _ => 1) (fun _ => 1) continuousOn_const continuousOn_const 1 one_pos
  have hi := ho sharp basic sharp_cont (basic_cont (by norm_num [c,yStar])) (ε/8) (by positivity)
  apply eventually_atTop.1
  filter_upwards [weighted hB he hd,hM,hi,eventually_ge_atTop (2:ℕ)] with N hu hm hi hn
  intro even q inst hq
  have h₁ : mass N q (fun _ => 1) (fun _ => 1) ≤ M := hm q hq
  have h₂ := hi q hq
  rw [sharp_integral] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 2*δ by positivity)
  let D := direct x₀-direct yStar-correction
  have h₄ : mass N q sharp basic + 2*δ*mass N q (fun _ => 1) (fun _ => 1) ≤ D+ε/4 := by
    unfold D
    linarith only [h₂,h₃,hd']
  have hq' : (7:ℝ) ≤ q := by exact_mod_cast hq.1
  have hq₂ : bq N q ≤ 2 := by
    unfold bq
    apply (div_le_iff₀ (by linarith)).mpr
    have ha : (allowed N q).card ≤ q := (card_le_univ _).trans_eq (ZMod.card q)
    have ha' : ((allowed N q).card:ℝ) ≤ q := by exact_mod_cast ha
    linarith
  have hq₀ : 0 ≤ bq N q := (by norm_num : (0:ℝ) ≤ 2/5).trans (bq_lower N q hq.1)
  refine (hu even q hq).trans ?_
  rw [← mul_assoc,← add_mul]
  apply mul_le_mul_of_nonneg_right _ (U_pos hn).le
  change _ ≤ 2*(bq N q*D+ε)
  linarith only [mul_le_mul_of_nonneg_right h₄ hq₀,mul_le_mul_of_nonneg_right hq₂ he.le]

end
end SignedDebit.Sieve
