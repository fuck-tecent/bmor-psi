import Conjectures.Goldbach.FixedEvenJordanShortRowTruePrimePairTail.JSum
open Real Finset JordanPeel
open scoped Classical
noncomputable section
namespace JT
variable {x p r : ℕ} {s d C : ℝ}

lemma row_total (x r : ℕ) (s : ℝ) :
    weight x s r * (F x r + B x r) = ∑ p∈P x r,charge x s r p := by
  unfold charge rest pair F B
  rw [mul_add,mul_sum,mul_div_assoc',sum_add_distrib,←sum_div,mul_sum]
  simp_rw [mul_sum]

lemma cost_rest (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hd : d≤1663/10000) (hp : p∈keys x d)
    (hc : 0<C) (hm : ∀ x r p : ℕ, 1≤r → p∈P x r → mass p ≤ C*m x r) :
    (∑ r∈fiber x d p,rest x s r p/m x r) ≤ C * fee x s p := by
  have h1 := zero_lt_one.trans_le (one_mass p)
  apply le_trans (b:=C/mass p * ∑ r∈fiber x d p, rest x s r p)
  · rw [mul_sum]
    apply sum_le_sum
    intro r hr
    obtain ⟨ha,hb,hp'⟩ := check_fiber hr
    have h2 := zero_lt_one.trans_le (mn hp')
    have hh : 0≤rest x s r p := sum_nonneg fun q _ =>
      mul_nonneg (wpos hx hs hb) (mul_nonneg (term_bounds _ _).1 (term_bounds _ _).1)
    have ht := hm x r p ha hp'
    field_simp
    linarith only [mul_le_mul_of_nonneg_right ht hh]
  apply le_trans (mul_le_mul_of_nonneg_left (all_neighbors hx hs hd hp) (by positivity))
  exact le_of_eq (by field_simp)

lemma cost_total (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hd : d≤1663/10000)
    (hc : 0<C) (hm : ∀ x r p : ℕ, 1≤r → p∈P x r → mass p ≤ C*m x r) :
    (∑ r∈eligible x d,weight x s r * (F x r + B x r)) ≤
      (1+C) * fare x s * ∑ p∈keys x d,log p/p := by
  simp_rw [row_total]
  rw [switch _ (P x) (keys x d) (fun _ h => cover hx h),mul_sum]
  apply sum_le_sum
  intro p hp
  unfold charge
  rw [sum_add_distrib]
  apply le_trans (add_le_add (first hx hs hd hp) (cost_rest hx hs hd hp hc hm))
  unfold fee
  exact le_of_eq (by ring)

lemma key_price (x : ℕ) (hd : 0≤d) :
    (∑ p∈keys x d,log p/p) ≤ 2*(d*log x) := by
  have hh := log_natCast_nonneg x
  have he := one_le_exp_iff.mpr (mul_nonneg hd hh)
  have hp := Nat.floor_pos.mpr he
  apply (JordanPeel.harmonic hp).trans
  have hl := log_le_log (Nat.cast_pos.mpr hp) (Nat.floor_le (exp_pos _).le)
  rw [log_exp] at hl
  exact mul_le_mul_of_nonneg_left hl (by norm_num)

lemma total (hx : 16≤(x:ℝ)) (hs : 1 ≤ s) (hd0 : 0≤d) (hd : d≤1663/10000)
    (hc : 0<C) (hm : ∀ x r p : ℕ, 1≤r → p∈P x r → mass p ≤ C*m x r) :
    (∑ r∈eligible x d,weight x s r * (F x r + B x r)) ≤
      32*cR*(1+C)*s^2*d*((x:ℝ)/(2*log x)) := by
  have hl := log_pos (show 1<(x:ℝ) by linarith)
  have hr := cR_pos
  apply (cost_total hx hs hd hc hm).trans
  unfold fare
  apply le_trans (mul_le_mul_of_nonneg_left (key_price x hd0) (by positivity))
  apply le_of_eq
  field_simp
  ring

end JT
