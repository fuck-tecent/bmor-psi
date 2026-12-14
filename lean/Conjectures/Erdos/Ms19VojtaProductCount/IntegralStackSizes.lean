import Conjectures.Erdos.Ms19VojtaProductCount.AsymptoticEstimates
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part015Lattice

/-
Adapted from OpenAI, openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Modified for the published arithmetic libraries and explicit proof terms.
-/

-- Integral Stack Sizes

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage

open Real (exp log)

variable {P : ProbeParameters} {T : ℕ} (d : Stage P T)

private lemma coeff_size (i) {e : ℝ}
    (hR : ∀ j y x, |(d.R i j y x : ℝ)| ≤ exp (e / P.σ.n))
    (y x) :
    |(d.coeff i y x : ℝ)| ≤ exp e := by
  rw [coeff, Int.cast_prod, Finset.abs_prod]
  refine (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hR j _ _)).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr P.σ.n_pos.ne')]

private lemma diff_size (i) {e : ℝ}
    (hp : ∀ a r c, |(d.probe i a r c : ℝ)| ≤ exp e)
    (r c) :
    |(d.diff i r c : ℝ)| ≤ exp (1 + e) := by
  rw [diff, Matrix.sub_apply, Int.cast_sub, Real.exp_add]
  refine (abs_sub ..).trans ((add_le_add (hp false _ _) (hp true _ _)).trans ?_)
  rw [← two_mul, ← one_add_one_eq_two]
  exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_pos _).le

private lemma mul_size {x y : ℤ} {a b c : ℝ}
    (hx : |(x : ℝ)| ≤ exp a) (hy : |(y : ℝ)| ≤ exp b)
    (hc : a + b ≤ c) :
    |(↑(x * y) : ℝ)| ≤ exp c := by
  rw [Int.cast_mul, abs_mul]
  refine le_trans ?_ (Real.exp_le_exp.mpr hc)
  rw [Real.exp_add]
  exact mul_le_mul hx hy (abs_nonneg _) (Real.exp_pos _).le

private lemma spike_size {z : Matrix d.Row d.Col ℤ} {e b : ℝ}
    (hz : ∀ r c, |(z r c : ℝ)| ≤ exp e)
    (hb : P.σ.zeta * (((T : ℝ) * P.H)) / 4 + e ≤ b) :
    ∀ x, |(d.stack (d.spike z) x : ℝ)| ≤ exp b := by
  rintro ⟨⟨a, x, ⟨i, u, y, c⟩, w⟩, r⟩
  rw [stack_apply]
  split
  · rw [spike]
    split
    · subst i
      exact mul_size (d.coeff_size _ d.small_R y x) (hz r c) hb
    · simpa using (Real.exp_pos b).le
  · simpa using (Real.exp_pos b).le

variable {d}

private lemma spike_budget (ht : d.SizeEstimates) :
    P.σ.zeta * (((T : ℝ) * P.H)) / 4 + (1 + 3 * T * P.H) ≤ 4 * (((T : ℝ) * P.H)) := by
  have hh : 0 ≤ (((T : ℝ) * P.H)) := le_trans (by norm_num) ht.height
  linarith only [ht.height, mul_le_mul_of_nonneg_right P.σ.zeta_le_one hh]

section

lemma U_size (ht : d.SizeEstimates) :
    ∀ x, |(d.U x : ℝ)| ≤ exp (3 * helperHeight P T) := by
  rintro ⟨⟨a, x, ⟨i, u, y, c⟩, w⟩, r⟩
  rw [U, stack_apply]
  split
  · rw [helpers]
    split
    · simpa using (Real.exp_pos (3 * helperHeight P T)).le
    · next hi =>
        have hp : ∀ l r c, |(d.probe i l r c : ℝ)| ≤ exp (helperHeight P T) := by
          simpa only [helperHeight, mul_assoc] using d.tiny i hi
        exact mul_size (d.coeff_size i (d.tiny_R i hi) y x (e := helperHeight P T))
          (d.diff_size i hp r c) (by linarith only [ht.floor])
  · simpa using (Real.exp_pos (3 * helperHeight P T)).le

lemma B_size (ht : d.SizeEstimates) :
    ∀ x, |(d.B x : ℝ)| ≤ exp (4 * (((T : ℝ) * P.H))) :=
  d.spike_size (d.diff_size _ d.small) (spike_budget ht)

lemma C_size (ht : d.SizeEstimates) :
    ∀ x, |(d.C x : ℝ)| ≤ exp (4 * (((T : ℝ) * P.H))) :=
  d.spike_size (d.small false) (by linarith only [spike_budget ht])

lemma C_gain (d : Stage P T) :
    ∃ m : ℤ, (∀ x, |(d.C x : ℝ)| ≤ exp (log |(m : ℝ)| - 3 * P.σ.zeta * (((T : ℝ) * P.H)) / 4)) ∧
      ∀ x, m ∣ d.C x - d.B x := by
  obtain ⟨e, m, -, he, hm, hb⟩ := d.gain
  refine ⟨m, d.spike_size he (by linarith only [hb]), ?_⟩
  rintro ⟨⟨a, x, ⟨i, u, y, c⟩, w⟩, r⟩
  rw [C, B, stack_apply, stack_apply]
  split
  · rw [← mul_sub, spike, spike]
    split
    · rw [diff, Matrix.sub_apply, sub_sub_cancel]
      exact dvd_mul_of_dvd_right (hm _ _) _
    · simp
  · simp

end

end OAI.NumberTheory.EffectiveVojta.Obstruction.ProbeCost.Stage
