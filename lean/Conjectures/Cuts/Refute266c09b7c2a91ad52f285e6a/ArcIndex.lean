import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.Tactic.Linarith

namespace SignedArcs

theorem rat_num_in_unit_of_close {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) {r : ℚ}
    (hc : |x - (r : ℝ)| < 1/(r.den : ℝ)) :
    0 ≤ r.num ∧ r.num ≤ (r.den : ℤ) := by
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  rw [Rat.cast_def, abs_lt] at hc
  
  have h1 := mul_lt_mul_of_pos_right hc.1 hd
  have h2 := mul_lt_mul_of_pos_right hc.2 hd
  rw [neg_mul, div_mul_cancel₀ _ hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne'] at h1
  rw [div_mul_cancel₀ _ hd.ne', sub_mul, div_mul_cancel₀ _ hd.ne'] at h2
  constructor
  · have hg := mul_nonneg hx.1 hd.le
    have hz : (-1 : ℝ) < (r.num : ℝ) := by linarith only [h2,hg]
    have hh : (-1 : ℤ) < r.num := by exact_mod_cast hz
    omega
  · have hg := mul_le_mul_of_nonneg_right hx.2 hd.le
    have hz : (r.num : ℝ) < (r.den : ℝ) + 1 := by linarith only [h1,hg]
    have hh : r.num < (r.den : ℤ) + 1 := by exact_mod_cast hz
    omega

theorem explicit_enlarged_arc_iff {x X P : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hP : 0 ≤ P) (hX : 2*P < X) :
    (∃ r : ℚ, (r.den : ℝ) ≤ P ∧ |x - (r : ℝ)| ≤ 2*P/((r.den : ℝ)*X)) ↔
    (∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ P ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ)/(q : ℝ)| ≤ 2*P/((q : ℝ)*X)) := by
  have hXp : 0 < X := by linarith
  constructor
  · rintro ⟨r, hd, hdist⟩
    have hdp : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
    have hclose : |x - (r : ℝ)| < 1/(r.den : ℝ) := by
      apply hdist.trans_lt
      apply (div_lt_div_iff₀ (mul_pos hdp hXp) hdp).2
      simpa only [one_mul, mul_comm (r.den : ℝ) X] using mul_lt_mul_of_pos_right hX hdp
    obtain ⟨hn, hl⟩ := rat_num_in_unit_of_close hx hclose
    have he : (r.num.natAbs : ℤ) = r.num := Int.natAbs_of_nonneg hn
    have hh : r.num.natAbs ≤ r.den := by exact_mod_cast (he ▸ hl)
    have he' : (r.num.natAbs : ℝ) = (r.num : ℝ) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℝ)) he
    exact ⟨r.den, r.num.natAbs, r.pos, hd, hh, r.reduced,
      by rw [he', ← Rat.cast_def]; exact hdist⟩
  · rintro ⟨q,a,hq,hqP,_,hcop,ha⟩
    let r : ℚ := Rat.mk' (a : ℤ) q (by omega) (by simpa using hcop)
    refine ⟨r, hqP, ?_⟩
    simpa [Rat.cast_def, r] using ha

theorem frozen_small_arc_subset_enlarged {x X P : ℝ} {Q : ℕ}
    (hX : 0 < X) (hQP : (Q : ℝ) ≤ P) (hwidth : (Q : ℝ)^2 ≤ 2*P)
    (hs : ∃ q a : ℕ, 1 ≤ q ∧ q ≤ Q ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ)/(q : ℝ)| ≤ (Q : ℝ)/X) :
    ∃ q a : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ P ∧ a ≤ q ∧ a.Coprime q ∧
      |x - (a : ℝ)/(q : ℝ)| ≤ 2*P/((q : ℝ)*X) := by
  obtain ⟨q,a,hq,hqQ,ha,hcop,hd⟩ := hs
  have hqQ' : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
  have hqp : 0 < (q : ℝ) := by exact_mod_cast hq
  refine ⟨q,a,hq,hqQ'.trans hQP,ha,hcop,hd.trans ?_⟩
  apply (div_le_div_iff₀ hX (mul_pos hqp hX)).mpr
  have h := (mul_le_mul_of_nonneg_left hqQ' (Nat.cast_nonneg Q)).trans
    (by simpa only [pow_two] using hwidth)
  nlinarith only [mul_le_mul_of_nonneg_right h hX.le]

end SignedArcs
