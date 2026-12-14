import Conjectures.Goldbach.Ogp12ErdosDistinct.PacketSaving

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

variable {X G θ : ℝ} {Q : Finset ℕ} {R : ℕ}

def discard (X G : ℝ) (q n : ℕ) := G ^ 4 < tau q ∨ G < tau n ∨ X - X / G ^ 8 < n

def dropped (X G : ℝ) (q a : ℕ) (w : ℤ × ℤ) :=
  (window X q a w).filter fun z => discard X G q (rad w * rad z)

def edge (X G : ℝ) (n : ℕ) : ℝ := if X - X / G ^ 8 < n then 1 else 0

def debit (X G : ℝ) (q n : ℕ) := (tau n ^ 4 + tau q) / G + G ^ 3 * edge X G n

lemma edge_nonneg (X G : ℝ) (n : ℕ) : 0 ≤ edge X G n := by unfold edge; split <;> norm_num

lemma debit_nonneg (hg : 0 < G) (q n : ℕ) : 0 ≤ debit X G q n := by
  have := edge_nonneg X G n; unfold debit tau; positivity

lemma debit_bound (hg : 0 < G) {q n : ℕ} (h : discard X G q n) : tau n ^ 3 ≤ debit X G q n := by
  have hn : 0 ≤ tau n := by unfold tau; positivity
  have hq : 0 ≤ tau q := by unfold tau; positivity
  have he := edge_nonneg X G n
  unfold debit
  rcases le_or_gt (tau n) G with h₁ | h₁
  · refine le_trans (pow_le_pow_left₀ hn h₁ 3) ?_
    rcases h with h₂ | h₂ | h₂
    · apply le_add_of_le_of_nonneg _ (by positivity)
      rw [le_div_iff₀ hg, ← pow_succ]
      exact le_add_of_nonneg_of_le (by positivity) h₂.le
    · exact (h₁.not_gt h₂).elim
    · rw [edge, ite_eq_left h₂, mul_one]; exact le_add_of_nonneg_left (by positivity)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [le_div_iff₀ hg, pow_succ (tau n) 3]
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h₁.le (by positivity)) hq

lemma dropped_per_modulus (hg : 0 < G) (q a : ℕ) (W : Finset (ℤ × ℤ)) :
    ∑ w ∈ W, ((dropped X G q a w).card : ℝ) ≤
      16 * ∑ n ∈ Icc 1 ⌊X⌋₊ with n % q = a % q, debit X G q n := by
  let S := (W ×ˢ disc X).filter fun t =>
    (1 ≤ pairNorm t ∧ pairNorm t ≤ ⌊X⌋₊ ∧ pairNorm t % q = a % q) ∧ discard X G q (pairNorm t)
  let T := (Icc 1 ⌊X⌋₊).filter fun n => n % q = a % q ∧ discard X G q n
  have hm (t : (ℤ × ℤ) × (ℤ × ℤ)) (ht : t ∈ S) : pairNorm t ∈ T := by
    obtain ⟨_, ⟨hp, hu, he⟩, hd⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp, hu⟩, he, hd⟩
  calc
    _ = ∑ _t ∈ S, (1 : ℝ) := by
      unfold S; rw [sum_filter, sum_product]
      refine sum_congr rfl fun w _ => ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, dropped, window, filter_filter]; rfl
    _ ≤ 16 * ∑ n ∈ T, debit X G q n := by
      rw [← sum_fiberwise_of_maps_to hm (fun _ => (1 : ℝ)), mul_sum]
      refine sum_le_sum fun n hn => ?_
      rw [sum_const, nsmul_eq_mul, mul_one]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (debit_bound hg (mem_filter.mp hn).2.2) (by norm_num : (0 : ℝ) ≤ 16))
      unfold tau; exact_mod_cast pair_bound S (mem_Icc.mp (mem_filter.mp hn).1).1
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      refine sum_le_sum_of_subset_of_nonneg ?_ (fun n _ _ => debit_nonneg hg q n)
      exact fun n hn => mem_filter.mpr ⟨(mem_filter.mp hn).1, (mem_filter.mp hn).2.1⟩

lemma edge_card (hg : 1 ≤ G) (hx : G ^ 8 ≤ X) :
    ∑ n ∈ Icc 1 ⌊X⌋₊, edge X G n ≤ 2 * X / G ^ 8 := by
  have hx' := (one_le_pow₀ hg).trans hx
  have hx₀ : 0 ≤ X := by linarith
  have he : 0 ≤ X - X / G ^ 8 := sub_nonneg.mpr (div_le_self hx₀ (one_le_pow₀ hg))
  unfold edge; rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  have hs : ((Icc 1 ⌊X⌋₊).filter fun n : ℕ => X - X / G ^ 8 < n) ⊆ Ioc ⌊X - X / G ^ 8⌋₊ ⌊X⌋₊ := by
    intro n hn
    exact mem_Ioc.mpr ⟨(Nat.floor_lt he).mpr (mem_filter.mp hn).2, (mem_Icc.mp (mem_filter.mp hn).1).2⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (sub_le_self _ (by positivity))), mul_div_assoc]
  linarith [Nat.lt_floor_add_one (X - X / G ^ 8), Nat.floor_le hx₀, (one_le_div (by positivity)).mpr hx]

lemma weighted_moduli (hr : 1 ≤ R) (hR : (R : ℝ) ^ 2 ≤ X) (hs : Q ⊆ Icc 1 R) (c : ℕ → ℕ) :
    ∑ q ∈ Q, ∑ n ∈ Icc 1 ⌊X⌋₊, hits c n q * tau q ≤ 2 * X * (1 + Real.log R) ^ 2 := by
  have hx := (sq_nonneg _).trans hR
  calc
    _ ≤ ∑ q ∈ Q, 2 * X * (tau q / q) := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hp, hq'⟩ := mem_Icc.mp (hs hq)
      have h := double_hits (Y := X) c hp hp (by rw [← sq]; exact (pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr hq') 2).trans hR)
      have hsq (n : ℕ) : hits c n q * hits c n q = hits c n q := by unfold hits; split <;> simp
      simp only [Nat.lcm_self, hsq] at h
      rw [← sum_mul, show 2 * X * (tau q / q) = 2 * X * (1 / q) * tau q by ring]
      apply mul_le_mul_of_nonneg_right _ (by unfold tau; positivity)
      exact h
    _ ≤ _ := by
      rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold tau; positivity)).trans ?_
      simpa using harmonic_majorant hr 1

lemma edge_cost (hg : 1 ≤ G) (hx : G ^ 8 ≤ X) (c : ℕ → ℕ) :
    G ^ 3 * ∑ n ∈ Icc 1 ⌊X⌋₊, multiplicity Q c n * edge X G n ≤
      (2 * X + ∑ n ∈ Icc 1 ⌊X⌋₊, multiplicity Q c n ^ 2) / G := by
  have hg' : 0 < G := by linarith
  rw [le_div_iff₀ hg', mul_right_comm, ← pow_succ, mul_sum]
  have ht := edge_card hg hx
  rw [le_div_iff₀ (by positivity), mul_comm] at ht
  refine le_trans ?_ (add_le_add_left ht _)
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun n _ => ?_
  unfold edge; split
  · rw [mul_one, mul_one]
    change G ^ 4 * multiplicity Q c n ≤ G ^ 8 + multiplicity Q c n ^ 2
    nlinarith only [sq_nonneg (G ^ 4 - multiplicity Q c n), sq_nonneg (G ^ 4), sq_nonneg (multiplicity Q c n)]
  · simp only [mul_zero, zero_add]; exact sq_nonneg _

set_option maxRecDepth 4096 in
theorem debit_sum (hg : 1 ≤ G) (hx : G ^ 8 ≤ X) (hr : 1 ≤ R) (hR : (R : ℝ) ^ 2 ≤ X)
    (hs : Q ⊆ Icc 1 R) (c : ℕ → ℕ) :
    ∑ q ∈ Q, ∑ n ∈ Icc 1 ⌊X⌋₊ with n % q = c q % q, debit X G q n ≤
      9 * X * (1 + Real.log X) ^ 256 / G := by
  have hx' := (one_le_pow₀ hg).trans hx
  have hr' : 1 ≤ (R : ℝ) := Nat.one_le_cast.mpr hr
  have hl := Real.log_nonneg hx'
  have hrX := (le_self_pow₀ hr' (by decide : (2 : ℕ) ≠ 0)).trans hR
  have hle (k : ℕ) (hk : k ≤ 256) : (1 + Real.log R) ^ k ≤ (1 + Real.log X) ^ 256 := by
    have := Real.log_nonneg hr'
    exact (pow_le_pow_left₀ (by positivity) (add_le_add_right (Real.log_le_log (by positivity) hrX) 1) k).trans
      (pow_le_pow_right₀ (by linarith) hk)
  let I := Icc 1 ⌊X⌋₊
  have hm : ∑ n ∈ I, multiplicity Q c n ^ 2 ≤ 2 * X * (1 + Real.log X) ^ 256 :=
    (multiplicity_second hr hR hs c).trans (mul_le_mul_of_nonneg_left (hle _ (by decide)) (by positivity))
  have hu := (weighted_moduli hr hR hs c).trans (mul_le_mul_of_nonneg_left (hle _ (by decide)) (by positivity))
  have ht : ∑ q ∈ Q, ∑ n ∈ I, hits c n q * tau n ^ 4 ≤
      2 * X * (1 + Real.log X) ^ 256 + X * (1 + Real.log X) ^ 256 := by
    rw [sum_comm]; simp only [← sum_mul]
    refine le_trans ?_ (add_le_add hm (tau_moment hx' 8))
    rw [← sum_add_distrib]; refine sum_le_sum fun n _ => ?_
    change multiplicity Q c n * tau n ^ 4 ≤ _
    nlinarith only [sq_nonneg (multiplicity Q c n - tau n ^ 4), sq_nonneg (multiplicity Q c n), sq_nonneg (tau n ^ 4)]
  calc
    _ = ((∑ q ∈ Q, ∑ n ∈ I, hits c n q * tau n ^ 4) + (∑ q ∈ Q, ∑ n ∈ I, hits c n q * tau q)) / G +
        G ^ 3 * ∑ n ∈ I, multiplicity Q c n * edge X G n := by
      simp only [multiplicity, sum_mul]
      rw [sum_comm (s := I), ← sum_add_distrib, sum_div, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun q _ => ?_
      rw [← sum_add_distrib, sum_div, mul_sum, ← sum_add_distrib, sum_filter]
      refine sum_congr rfl fun n _ => ?_
      unfold hits debit; split <;> ring
    _ ≤ _ := by
      refine (add_le_add (div_le_div_of_nonneg_right (add_le_add ht hu) (by positivity))
        (edge_cost (Q := Q) hg hx c)).trans ?_
      rw [← add_div]; apply div_le_div_of_nonneg_right _ (by positivity)
      linarith only [hm, mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith : 1 ≤ 1 + Real.log X) (n := 256))
        (by positivity : 0 ≤ X)]

theorem dropped_total (hg : 1 ≤ G) (hx : G ^ 8 ≤ X) (hθ : 0 ≤ θ) (hθ' : θ < 1 / 8)
    (c : ℕ → ℕ) (W : Finset (ℤ × ℤ)) : ∑ q ∈ unitModuli X θ c, ∑ w ∈ W,
      ((dropped X G q (c q) w).card : ℝ) ≤ 144 * X * (1 + Real.log X) ^ 256 / G := by
  have hx' := (one_le_pow₀ hg).trans hx
  obtain ⟨hr, _⟩ := modulus_range hx' hθ (by linarith)
  have hR : (⌊X ^ θ⌋₊ : ℝ) ^ 2 ≤ X := by
    refine (pow_le_pow_left₀ (by positivity) (Nat.floor_le (by positivity : 0 ≤ X ^ θ)) 2).trans ?_
    rw [← Real.rpow_mul_natCast (by positivity : 0 ≤ X)]
    exact (Real.rpow_le_rpow_of_exponent_le hx' (by push_cast; linarith : θ * (↑(2 : ℕ) : ℝ) ≤ 1)).trans_eq (Real.rpow_one X)
  have hs : unitModuli X θ c ⊆ Icc 1 ⌊X ^ θ⌋₊ := filter_subset _ _
  refine (sum_le_sum fun q _ => dropped_per_modulus (X := X) (by linarith : 0 < G) q (c q) W).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (debit_sum hg hx hr hR hs c) (by norm_num : (0 : ℝ) ≤ 16)).trans_eq (by ring)

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
