import Mathlib
import Conjectures.Goldbach.Ogp14Tight.Mean

open scoped Classical
open Filter Topology Finset FiniteLevel SieveBalance SieveIndex IdealCount Artin
open OAI.NumberTheory.Transcendence Arith Local
open Artin.DivisionAux
noncomputable section
namespace Tight

lemma primes_grow : Tendsto (fun X => ((primesTo X).card:ℝ)) atTop atTop := by
  refine (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).congr'
    (Eventually.of_forall fun X => ?_)
  change (Nat.primeCounting X:ℝ) = _
  rw [Nat.primeCounting,Nat.primeCounting',Nat.count_eq_card_filter_range]
  congr 2
  ext p
  simp only [primesTo,mem_filter,mem_range,mem_Icc,Nat.lt_succ_iff]
  exact ⟨fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩,fun h => ⟨h.1.2,h.2⟩⟩

variable {r : ℕ} {W : WeierstrassCurve ℤ} (P : Fin r → (Curve W).Point)
    [(Rational W).IsElliptic]

def small (M : ℕ) := ∑ d ∈ Icc 1 M, 3*(d:ℝ)^2

lemma large_score (M : ℕ) (hm : 1 ≤ M) (p : ℕ) (hp : p.Prime)
    (h : 2 * small M < (index P p:ℝ)) : Real.log M / 2 ≤ score P p := by
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
  have hl := Real.log_nonneg hm'
  have hs : 0 ≤ small M := sum_nonneg fun _ _ => by positivity
  have hi : 0 < (index P p:ℝ) := by linarith
  let f (d : ℕ) := if d ≤ M then 3*(d:ℝ)^2 else 0
  have hsum : ∑ d ∈ Icc 1 (index P p), f d ≤ small M := by
    unfold f small
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
    intro d hd
    exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hd).1).1,(mem_filter.mp hd).2⟩
  have hmain : Real.log M * (index P p:ℝ) ≤
      (index P p:ℝ)*score P p + Real.log M * small M := by
    refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum hl))
    conv_lhs => rw [← mass_sum P p]
    unfold score part
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro d hd
    obtain ⟨h1,h2⟩ := mem_Icc.mp hd
    have hd0 : 0 < (d:ℝ) := by exact_mod_cast (show 0 < d from h1)
    have hnn := nonneg P p d
    by_cases hdM : d ≤ M
    · have : NeZero d := ⟨by omega⟩
      rw [show f d = _ from ite_eq_left hdM]
      exact (mul_le_mul_of_nonneg_left (mass_le P p hp h1) hl).trans
        (le_add_of_nonneg_left (mul_nonneg hi.le (mul_nonneg (wpos h1) hnn)))
    · rw [show f d = 0 from ite_eq_right hdM,mul_zero,add_zero,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hnn
      have hlog := Real.log_le_log (by linarith : 0 < (M:ℝ))
        (Nat.cast_le.mpr (le_of_not_ge hdM))
      refine hlog.trans ?_
      have hle : (d:ℝ) ≤ index P p := by exact_mod_cast h2
      calc
        _ = (d:ℝ) * wtOrd d := by unfold wtOrd; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hle (wpos h1)
  apply le_of_mul_le_mul_left _ hi
  linarith only [hmain,mul_le_mul_of_nonneg_left h.le hl]

theorem density (hr : 7 ≤ r) (hi : Free P) (T : ℕ → Prop)
    (hT : ∀ K : ℝ, 0 < K → ∀ᶠ p : ℕ in atTop, p.Prime → (index P p:ℝ) ≤ K → T p) :
    Tendsto (ratio T) atTop (𝓝 1) := by
  obtain ⟨B,hb,hu⟩ := mean_bound P hr hi
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let A := (B+1)/ε
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨M,hm,hm'⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2*A)))).exists
  change 2*A ≤ Real.log M at hm'
  have hs : 0 ≤ small M := sum_nonneg fun _ _ => by positivity
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hT (2 * small M + 1) (by positivity))
  filter_upwards [hu,primes_grow.eventually (eventually_gt_atTop (A*N))] with X hX hx
  have hx0 : 0 < ((primesTo X).card:ℝ) := lt_of_le_of_lt (by positivity) hx
  let S := primesTo X
  let U := S.filter fun p => ¬ T p
  have hbad : A * U.card ≤ B * S.card + A*N := by
    have hN' : ∑ p ∈ S, (if p < N then A else 0) ≤ A*N := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm A]
      have hn : (S.filter (· < N)).card ≤ N :=
        (card_le_card (show S.filter (· < N) ⊆ range N from
          fun _ h => mem_range.mpr (mem_filter.mp h).2)).trans_eq (card_range _)
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ha.le
    unfold total at hX
    rw [Nat.floor_natCast] at hX
    refine le_trans ?_ (add_le_add hX hN')
    rw [mul_comm A,← nsmul_eq_mul,← sum_const]
    unfold U
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro p hp
    have pp := (mem_filter.mp hp).2
    have hn := score_nonneg P p
    by_cases hpn : p < N
    · rw [ite_eq_left hpn]
      split <;> linarith
    rw [ite_eq_right hpn,add_zero]
    split
    · rename_i ht
      have hbig := lt_of_not_ge (fun h => ht (hN p (le_of_not_gt hpn) pp h))
      exact (show A ≤ Real.log M/2 by linarith).trans (large_score P M hm p pp (by linarith))
    · exact hn
  have hlt : (U.card:ℝ) < ε*S.card := by
    apply lt_of_mul_lt_mul_left _ ha.le
    rw [← mul_assoc,show A*ε = B+1 from div_mul_cancel₀ _ he.ne']
    change A*N < (S.card:ℝ) at hx
    linarith
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr (ratio_mem T X).2)]
  have heq : ((S.filter T).card:ℝ) + U.card = S.card := by
    exact_mod_cast card_filter_add_card_filter_not (s := S) T
  change -(((S.filter T).card:ℝ) / S.card - 1) < ε
  rw [neg_sub,sub_lt_iff_lt_add',← sub_lt_iff_lt_add,lt_div_iff₀ hx0]
  linarith
