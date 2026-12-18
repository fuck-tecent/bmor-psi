import Conjectures.Goldbach.MarscarponeMidpointSignedDebitUpper.Rows

namespace SignedDebit
open Finset Filter MidpointRows MidpointWindow MidpointSeed MidpointDebit
open scoped Classical
noncomputable section

def cubicMain (δ : ℝ) (N q r : ℕ) [Fact q.Prime] :=
  if modified N r then
    let a := markExponent N r
    (1+δ)*(bq N q*U N/((r:ℝ)*a*(rho N r-a)))*((Real.log (z/u)+δ)^3/6)
  else 0

theorem cubic_budget {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
    ∀ r ∈ active N q, cubic N q r ≤ cubicMain δ N q r := by
  obtain ⟨K,hK,h⟩ := marked_row_cubic_upper hB hδ
  filter_upwards [h,eventually_ge_atTop (2:ℕ),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (K/δ)]
    with N hc hN hL
  intro hev q inst hq r hr
  by_cases hm : modified N r
  · have hp := (mem_filter.mp hr).2.1
    have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast hN : (1:ℝ) < N)
    have hk : K / Real.log N ≤ δ := by
      rw [div_le_iff₀ hlog,mul_comm]
      exact (div_le_iff₀ hδ).mp hL
    have hz : 0 ≤ Real.log (z/u) := Real.log_nonneg (by norm_num [z,u])
    have hrow : 0 ≤ bq N q := le_trans (by norm_num) (bq_lower N q hq.1)
    have hU := U_pos hN
    have ha : 0 < markExponent N r := by
      have hu := hm.2
      unfold c at hu
      unfold markExponent c u
      linarith
    have hb : 0 < rho N r - markExponent N r := by
      have hl := hm.1
      unfold x₀ at hl
      unfold rho markExponent theta c u z
      linarith
    simp only [cubic,cubicMain,ite_eq_left hm]
    apply (hc hev q hq r hp hm).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    gcongr
  · simp [cubic,cubicMain,hm]

def system (B : ℝ) (N q : ℕ) [Fact q.Prime] (w : ℕ → ℕ → ℕ → ℝ) : Prop :=
  ∀ r ∈ active N q, Majorant N (seedLevel B N) r r (baseCut N r) (w r r) ∧
    ∀ t ∈ inner N r, Minorant N (seedLevel B N) r t (aCut N r) (w r t)

def modelRow (B δ : ℝ) (N q r : ℕ) [Fact q.Prime] (w : ℕ → ℕ → ℕ → ℝ) :=
  2 * mainTerm N q (seedLevel B N) (w r r) -
  (∑ t ∈ inner N r, mainTerm N q (seedLevel B N) (w r t)) + cubicMain δ N q r

def modelDebit (B δ : ℝ) (N q : ℕ) [Fact q.Prime] (w : ℕ → ℕ → ℕ → ℝ) :=
  ∑ r ∈ active N q, (weight N r:ℝ)*modelRow B δ N q r w

def rowError (B : ℝ) (N q r : ℕ) [Fact q.Prime] :=
  ∑ t ∈ insert r (inner N r), costError B N q r t

theorem row_transfer {B δ : ℝ} {N q r : ℕ} [Fact q.Prime]
    {w : ℕ → ℕ → ℕ → ℝ} (hN : 2 ≤ N) (hr : r ∈ active N q)
    (hw : system B N q w) (hc : cubic N q r ≤ cubicMain δ N q r) :
    (weight N r:ℝ) * rowCost N q r ≤
      (weight N r:ℝ) * modelRow B δ N q r w + 4 * rowError B N q r := by
  have hu := base_bound (q := q) hN (hw r hr).1
  have hl := sum_le_sum (s := inner N r) fun t ht =>
    credit_bound hN hr ht ((hw r hr).2 t ht)
  rw [sum_sub_distrib] at hl
  have h₀ := costError_nn B N q r r
  have h₁ := sum_nonneg (s := inner N r) fun t _ => costError_nn B N q r t
  have hn : r ∉ inner N r := by unfold inner; split <;> simp
  rw [row_split, rowError, sum_insert hn]
  unfold modelRow weight
  split <;> push_cast <;> linarith only [hu,hl,hc,h₀,h₁]

theorem debit_transfer {B δ ε : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ (q : ℕ) [Fact q.Prime], eligible B N q →
      ∀ w, system B N q w → (debit N q:ℝ) ≤ modelDebit B δ N q w + ε*U N := by
  filter_upwards [cubic_budget hB hδ, joint_budget hB (show 0 < ε/4 by positivity),
    eventually_ge_atTop (2:ℕ)] with N hc hb hN
  intro hev q inst hq w hw
  rw [debit_active]
  have hs := sum_le_sum (s := active N q) fun r hr => row_transfer hN hr hw (hc hev q hq r hr)
  rw [sum_add_distrib,← mul_sum] at hs
  apply hs.trans
  apply add_le_add le_rfl
  have hj : (∑ r ∈ active N q, rowError B N q r) ≤ ε/4*U N :=
    hb hev q hq (active N q) (fun r => insert r (inner N r))
  linarith only [hj]

def MainEstimate (B : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ N : ℕ in atTop, Even N →
    ∀ (q : ℕ) [Fact q.Prime], eligible B N q → ∃ w, system B N q w ∧
      modelDebit B δ N q w ≤
        (2*bq N q*(direct x₀ - direct yStar - MidpointWindow.correction) + ε)*U N

theorem debitUpper_of_main {B : ℝ} (hB : 0 < B) (h : MainEstimate B) : DebitUpper B := by
  intro ε he
  obtain ⟨δ,hδ,hm⟩ := h ε he
  apply eventually_atTop.mp
  filter_upwards [hm,debit_transfer hB.le hδ he] with N hmain ht
  intro hev q inst hq
  obtain ⟨w,hw,hc⟩ := hmain hev q hq
  linarith only [hc,ht hev q hq w hw]

end
end SignedDebit
