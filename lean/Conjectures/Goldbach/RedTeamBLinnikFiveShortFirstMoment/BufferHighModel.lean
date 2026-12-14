import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.BufferHighEdges
import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APTail

/-! The mean square of the centered periodic weight is controlled by
the absolute Ramanujan tail away from the diagonal. -/
noncomputable section
namespace Five.Line
open Finset Filter
open scoped BigOperators Topology

namespace Model

private theorem decay (M E : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ l : ℕ, (2:ℝ)^l ≤ ((M*T:ℕ):ℝ)^(0.2805:ℝ) →
      ((E:ℝ) + 4 * (2:ℝ)^l) * (E+1)^2 / T ≤ ε := by
  let K := ((E:ℝ)+4) * (M:ℝ)^(0.2805:ℝ) * ((E:ℝ)+1)^2
  have h : Tendsto (fun T : ℕ => K * (T:ℝ)^(-(0.7195:ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<0.7195)).comp
      tendsto_natCast_atTop_atTop).const_mul K
  filter_upwards [h.eventually_le_const he, eventually_gt_atTop 0] with T hT ht
  intro l hl
  apply le_trans _ hT
  have h₀ := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=l)
  have h₁ : (E:ℝ) + 4 * (2:ℝ)^l ≤ ((E:ℝ)+4)*((M*T:ℕ):ℝ)^(0.2805:ℝ) := by
    rw [add_mul]
    exact add_le_add (le_mul_of_one_le_right (by positivity) (h₀.trans hl))
      (mul_le_mul_of_nonneg_left hl (by norm_num))
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((E:ℝ)+1))) (Nat.cast_nonneg T))
  dsimp only [K]
  rw [show -(0.7195:ℝ) = (0.2805:ℝ)-1 by norm_num,
    Real.rpow_sub_one (by positivity : (T:ℝ) ≠ 0), Nat.cast_mul,
    Real.mul_rpow (by positivity) (by positivity)]
  exact le_of_eq (by ring)

theorem square_avg {M E T : ℕ} [NeZero T] {I : Finset ℕ} (hI : I.Nonempty)
    (r : ℕ → ℕ) (v : ℕ → ZMod T) :
    (𝔼 t, (modelAvg M E I r v t - 1)^2) =
      𝔼 i ∈ I, 𝔼 j ∈ I, 𝔼 t, term M E r v i t * term M E r v j t := by
  have h (t : ZMod T) : (modelAvg M E I r v t - 1)^2 =
      𝔼 i ∈ I, 𝔼 j ∈ I, term M E r v i t * term M E r v j t := by
    have h₁ : modelAvg M E I r v t - 1 = 𝔼 i ∈ I, term M E r v i t := by
      simp only [term, core, Int.natAbs_natCast, expect_sub_distrib, expect_const hI,
        modelAvg]
    rw [h₁, sq, expect_mul]
    refine expect_congr rfl fun _ _ => mul_expect _ _ _
  simp_rw [h]
  rw [expect_comm]
  refine expect_congr rfl fun _ _ => expect_comm _ _ _

def charge (E i j : ℕ) : ℝ :=
  if i=j then 0 else major E ((2:ℤ)^(i+1)-2^(j+1))

private theorem charge_nonneg (E i j : ℕ) : 0 ≤ charge E i j := by
  unfold charge
  split
  · exact le_rfl
  · exact major_nonneg _ _

theorem family_bound {T M E l : ℕ} [NeZero T] {I : Finset ℕ} {r : ℕ → ℕ}
    {v : ℕ → ZMod T} (hc : E.Coprime M) (hs : Squarefree E)
    (hf : Family M T l I r v) {ε : ℝ} (he : 0 < ε)
    (hd : ((E:ℝ)+4*(2:ℝ)^l)*(E+1)^2/T ≤ ε) :
    (𝔼 t, (modelAvg M E I r v t - 1)^2) ≤
      ε + (∑ i ∈ range l, ∑ j ∈ range l, charge E i j)/(I.card:ℝ)^2 +
        ((E:ℝ)+1)^2 / I.card := by
  let B := ((E:ℝ)+1)^2
  have hI := hf.nonempty
  have hcard : (0:ℝ) < I.card := by exact_mod_cast card_pos.mpr hI
  have hp (i : ℕ) (hi : i ∈ I) (j : ℕ) (hj : j ∈ I) :
      (𝔼 t, term M E r v i t * term M E r v j t) ≤
      ε + charge E i j + (if i=j then B else 0) := by
    by_cases h : i=j
    · subst j
      rw [ite_eq_left rfl]
      apply le_add_of_nonneg_of_le (add_nonneg he.le (charge_nonneg _ _ _))
      exact expect_le univ_nonempty fun _ _ => (le_abs_self _).trans (core_mul _ _ _)
    · rw [charge, ite_eq_right h, ite_eq_right h, add_zero, add_comm ε]
      exact (pairs E hc hs hf hi hj).trans (add_le_add le_rfl hd)
  have hh : (∑ i ∈ I, ∑ j ∈ I, charge E i j) ≤
      (∑ i ∈ range l, ∑ j ∈ range l, charge E i j) := by
    refine le_trans (sum_le_sum (fun i _ =>
      sum_le_sum_of_subset_of_nonneg hf.subset (fun j _ _ => charge_nonneg E i j))) ?_
    exact sum_le_sum_of_subset_of_nonneg hf.subset fun i _ _ =>
      sum_nonneg fun j _ => charge_nonneg E i j
  rw [square_avg hI]
  apply le_trans (expect_le_expect (fun i hi => expect_le_expect (hp i hi)))
  refine le_trans ?_ (add_le_add_left
    (add_le_add_right (div_le_div_of_nonneg_right hh (sq_nonneg (I.card:ℝ))) ε)
    (((E:ℝ)+1)^2 / I.card))
  have hsum : (∑ i ∈ I, ∑ j ∈ I, if i=j then B else 0) = I.card * B := by
    calc
      _ = ∑ _ ∈ I, B := sum_congr rfl (fun i hi => by simp [sum_ite_eq, hi])
      _ = _ := by simp
  simp only [expect_eq_sum_div_card, ← sum_div, sum_add_distrib]
  rw [hsum]
  simp only [sum_const, nsmul_eq_mul]
  dsimp only [B]
  exact le_of_eq (by field_simp)

end Model

theorem model_avg_bound : ∃ C : ℝ, 0 < C ∧ ∀ (P M E : ℕ), 2 ≤ P → 0 < M →
    E.Coprime M → Squarefree E → (∀ p ∈ E.primeFactors, P < p) →
    ∀ {ε : ℝ}, 0 < ε → ∀ᶠ T : ℕ in atTop, ∀ [NeZero T] (l : ℕ),
    (2:ℝ)^l ≤ ((M*T:ℕ):ℝ)^(0.2805:ℝ) →
    ∀ (I : Finset ℕ) (r : ℕ → ℕ) (v : ℕ → ZMod T), Family M T l I r v →
    (𝔼 t, (modelAvg M E I r v t - 1)^2) ≤ ε +
      C*(P:ℝ)^(-(1:ℝ)/8)*(l:ℝ)^2 / (I.card:ℝ)^2 + ((E:ℝ)+1)^2 / I.card := by
  obtain ⟨C,hC,h⟩ := AP.ram_tail
  refine ⟨C,hC,?_⟩
  intro P M E hP _ hc hs hbig ε he
  have hS (q : ℕ) (hq : q ∈ E.divisors.erase 1) :
      1 < q ∧ Odd q ∧ Squarefree q ∧ ∀ p ∈ q.primeFactors, P < p := by
    obtain ⟨hne, hd⟩ := mem_erase.mp hq
    have hqE := Nat.dvd_of_mem_divisors hd
    have hqpos := Nat.pos_of_mem_divisors hd
    have hb (p : ℕ) (hp : p ∈ q.primeFactors) : P < p :=
      hbig p (Nat.primeFactors_mono hqE hs.ne_zero hp)
    refine ⟨by omega, Nat.coprime_two_left.mp (Nat.prime_two.coprime_iff_not_dvd.mpr ?_),
      hs.squarefree_of_dvd hqE, hb⟩
    intro hd₂
    exact (not_lt.mpr hP) (hb 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd₂,hqpos.ne'⟩))
  filter_upwards [Model.decay M E he] with T hT
  intro _ l hl I r v hf
  have hle : (∑ i ∈ range l, ∑ j ∈ range l, Model.charge E i j) ≤
      C * (P:ℝ)^(-(1:ℝ)/8) * (l:ℝ)^2 := h P l hP _ hS
  apply le_trans (Model.family_bound hc hs hf he (hT l hl))
  exact add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right hle
    (sq_nonneg _))) le_rfl

end Five.Line
