import Conjectures.Goldbach.Ogp12DiagonalWeighted.Endpoint

namespace Conjectures.Goldbach.Ogp12DiagonalWeighted_aux

open Finset Filter
noncomputable section

lemma tau_submul (m n : ℕ) : tau (m * n) ≤ tau m * tau n := by
  unfold tau
  rw [Nat.divisors_mul, ← Nat.cast_mul]
  exact Nat.cast_le.mpr Finset.card_mul_le

lemma harmonic_step (R k : ℕ) : (∑ n ∈ Icc 1 R, tau n ^ (k + 1) / n) ≤
    (∑ n ∈ Icc 1 R, tau n ^ k / n) ^ 2 := by
  let S := Icc 1 R
  let prodIndex (p : ℕ × ℕ) := p.1 * p.2
  let w (n : ℕ) := tau n ^ k / n
  have hw (n : ℕ) : 0 ≤ w n := by unfold w tau; positivity
  have hcard (n : ℕ) (hn : n ∈ S) : n.divisors.card ≤
      ((S ×ˢ S).filter fun p => prodIndex p = n).card := by
    have hmem {d : ℕ} (hd : d ∈ n.divisors) : d ∈ S := mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hd, (Nat.le_of_dvd (mem_Icc.mp hn).1
        (Nat.dvd_of_mem_divisors hd)).trans (mem_Icc.mp hn).2⟩
    refine card_le_card_of_injOn (fun d => (d, n / d)) (fun d hd => ?_)
      (fun _ _ _ _ he => congrArg Prod.fst he)
    have hd' := Nat.dvd_of_mem_divisors hd
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hmem hd, hmem (Nat.mem_divisors.mpr
      ⟨Nat.div_dvd_of_dvd hd', (Nat.mem_divisors.mp hd).2⟩)⟩, Nat.mul_div_cancel' hd'⟩
  calc
    _ ≤ ∑ n ∈ S, ∑ p ∈ S ×ˢ S with prodIndex p = n, w n := by
      refine sum_le_sum fun n hn => ?_
      rw [sum_const, nsmul_eq_mul, pow_succ', mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hcard n hn)) (hw n)
    _ = ∑ p ∈ S ×ˢ S with prodIndex p ∈ S, w (prodIndex p) :=
      sum_fiberwise_eq_sum_filter' _ _ prodIndex w
    _ ≤ ∑ p ∈ S ×ˢ S, w p.1 * w p.2 := by
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => hw _)).trans ?_
      refine sum_le_sum fun p _ => ?_
      dsimp only [w, prodIndex]
      rw [div_mul_div_comm, Nat.cast_mul, ← mul_pow]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by unfold tau; positivity)
        (tau_submul _ _) _) (by positivity)
    _ = _ := by rw [sum_product, sq, sum_mul_sum]

lemma harmonic_majorant {R : ℕ} (_hR : 1 ≤ R) (k : ℕ) :
    ∑ n ∈ Icc 1 R, tau n ^ k / n ≤ (1 + Real.log R) ^ (2 ^ k : ℕ) := by
  induction k with
  | zero =>
    simpa only [pow_zero, pow_one, one_div, harmonic_eq_sum_Icc, Rat.cast_sum,
      Rat.cast_inv, Rat.cast_natCast] using harmonic_le_one_add_log R
  | succ k ih =>
    rw [pow_succ 2, pow_mul]
    exact (harmonic_step R k).trans (pow_le_pow_left₀
      (sum_nonneg fun _ _ => by unfold tau; positivity) ih 2)

def hits (c : ℕ → ℕ) (n q : ℕ) : ℝ := if n % q = c q % q then 1 else 0

def multiplicity (Q : Finset ℕ) (c : ℕ → ℕ) (n : ℕ) : ℝ := ∑ q ∈ Q, hits c n q

lemma hits_nonneg (c : ℕ → ℕ) (n q : ℕ) : 0 ≤ hits c n q := by
  unfold hits; split <;> norm_num

lemma double_hits {Y : ℝ} (c : ℕ → ℕ) {q r : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : (q : ℝ) * r ≤ Y) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, hits c n q * hits c n r ≤ 2 * Y * (1 / (q.lcm r : ℝ)) := by
  let S := (Icc 1 ⌊Y⌋₊).filter fun n => n % q = c q % q ∧ n % r = c r % r
  let d := q.lcm r
  have hd : 0 < d := Nat.lcm_pos hq hr
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hdY : (d : ℝ) ≤ Y := (Nat.cast_le.mpr (Nat.lcm_le_mul hq hr)).trans
    (by simpa using hqr)
  have hc : S.card ≤ ⌊Y⌋₊ / d + 1 := by
    rw [← card_range (⌊Y⌋₊ / d + 1)]
    refine card_le_card_of_injOn (fun n => n / d) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro n hn m hm he
      obtain ⟨_, hq₁, hr₁⟩ := mem_filter.mp hn
      obtain ⟨_, hq₂, hr₂⟩ := mem_filter.mp hm
      have hm' : n % d = m % d := Nat.modEq_and_modEq_iff_modEq_lcm.mp
        ⟨hq₁.trans hq₂.symm, hr₁.trans hr₂.symm⟩
      change n / d = m / d at he
      have h := Nat.div_add_mod n d
      rw [hm', he, Nat.div_add_mod] at h
      exact h.symm
  calc
    _ = ∑ _n ∈ S, (1 : ℝ) := by
      unfold S; rw [sum_filter]
      refine sum_congr rfl fun n _ => ?_
      unfold hits; split_ifs <;> simp_all only [one_mul, mul_zero, zero_mul] <;> tauto
    _ ≤ Y / d + Y / d := by
      rw [sum_const, nsmul_eq_mul, mul_one]
      refine (Nat.cast_le.mpr hc).trans ?_
      rw [Nat.cast_add, Nat.cast_one]
      exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right
        (Nat.floor_le (hd'.le.trans hdY)) hd'.le)) ((one_le_div hd').mpr hdY)
    _ = _ := by unfold d; ring

lemma lcm_row {q R : ℕ} (hq : 1 ≤ q) (hR : 1 ≤ R) (Q : Finset ℕ) (hs : Q ⊆ Icc 1 R) :
    ∑ r ∈ Q, 1 / (q.lcm r : ℝ) ≤ tau q / q * (1 + Real.log R) := by
  let index (r : ℕ) := (q.gcd r, r / q.gcd r)
  let f (t : ℕ × ℕ) : ℝ := 1 / (q : ℝ) * (1 / t.2)
  have he (r : ℕ) : (index r).1 * (index r).2 = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)
  have hinj : Set.InjOn index Q := fun r _ s _ hrs => by rw [← he r, hrs, he]
  have hsub : Q.image index ⊆ q.divisors ×ˢ Icc 1 R := by
    intro t ht
    obtain ⟨r, hr, rfl⟩ := mem_image.mp ht
    have hr' := mem_Icc.mp (hs hr)
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, by omega⟩,
      mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hr'.1 (Nat.gcd_dvd_right q r))
        (Nat.gcd_pos_of_pos_left _ hq), (Nat.div_le_self _ _).trans hr'.2⟩⟩
  calc
    _ = ∑ t ∈ Q.image index, f t := by
      rw [sum_image hinj]
      refine sum_congr rfl fun r hr => ?_
      have hmul : q.lcm r = q * (index r).2 := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_left r hq)
        rw [Nat.gcd_mul_lcm, mul_left_comm _ q, show q.gcd r * (index r).2 = r from he r]
      rw [hmul, Nat.cast_mul, one_div, mul_inv]
      simp [f]
    _ ≤ ∑ t ∈ q.divisors ×ˢ Icc 1 R, f t :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold f; positivity
    _ = tau q / q * (∑ n ∈ Icc 1 R, 1 / (n : ℝ)) := by
      rw [sum_product]
      simp only [f, ← mul_sum, sum_const, nsmul_eq_mul, tau]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by unfold tau; positivity)
      simpa using harmonic_majorant hR 0

theorem multiplicity_second {Y : ℝ} {R : ℕ} (hR : 1 ≤ R) (hRY : (R : ℝ) ^ 2 ≤ Y)
    {Q : Finset ℕ} (hs : Q ⊆ Icc 1 R) (c : ℕ → ℕ) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, multiplicity Q c n ^ 2 ≤ 2 * Y * (1 + Real.log R) ^ 3 := by
  have hy := (sq_nonneg (R : ℝ)).trans hRY
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hR : 1 ≤ (R : ℝ))
  calc
    _ = ∑ q ∈ Q, ∑ r ∈ Q, ∑ n ∈ Icc 1 ⌊Y⌋₊, hits c n q * hits c n r := by
      simp only [multiplicity, sq, sum_mul]
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ q ∈ Q, 2 * Y * (∑ r ∈ Q, 1 / (q.lcm r : ℝ)) := by
      refine sum_le_sum fun q hq => ?_
      rw [mul_sum]
      refine sum_le_sum fun r hr => double_hits c (mem_Icc.mp (hs hq)).1 (mem_Icc.mp (hs hr)).1 ?_
      refine le_trans ?_ hRY
      rw [sq]
      gcongr
      · exact (mem_Icc.mp (hs hq)).2
      · exact (mem_Icc.mp (hs hr)).2
    _ ≤ ∑ q ∈ Q, 2 * Y * (tau q / q * (1 + Real.log R)) :=
      sum_le_sum fun q hq => mul_le_mul_of_nonneg_left (lcm_row (mem_Icc.mp (hs hq)).1 hR Q hs)
        (by positivity)
    _ ≤ 2 * Y * ((1 + Real.log R) ^ 2 * (1 + Real.log R)) := by
      rw [← mul_sum, ← sum_mul]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold tau; positivity)).trans ?_
      simpa using harmonic_majorant hR 1
    _ = _ := by ring

theorem tau_moment {Y : ℝ} (hy : 1 ≤ Y) (k : ℕ) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, tau n ^ k ≤ Y * (1 + Real.log Y) ^ (2 ^ k : ℕ) := by
  have hn := Nat.le_floor (by simpa using hy : ((1 : ℕ) : ℝ) ≤ Y)
  have hy' : 0 ≤ Y := by linarith
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hn : 1 ≤ (⌊Y⌋₊ : ℝ))
  calc
    _ ≤ Y * (∑ n ∈ Icc 1 ⌊Y⌋₊, tau n ^ k / n) := by
      rw [mul_sum]
      refine sum_le_sum fun n h => ?_
      obtain ⟨h₁, h₂⟩ := mem_Icc.mp h
      have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr h₁
      rw [← mul_div_assoc, le_div_iff₀ hn', mul_comm]
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr h₂).trans (Nat.floor_le hy'))
        (by unfold tau; positivity)
    _ ≤ Y * (1 + Real.log ⌊Y⌋₊) ^ (2 ^ k : ℕ) := mul_le_mul_of_nonneg_left (harmonic_majorant hn k) hy'
    _ ≤ _ := by
      have hpos : 0 < (⌊Y⌋₊ : ℝ) := Nat.cast_pos.mpr hn
      gcongr
      exact Nat.floor_le hy'

theorem ap_divisor_moment {Y : ℝ} {R : ℕ} (hR : 1 ≤ R) (hRY : (R : ℝ) ^ 2 ≤ Y)
    {Q : Finset ℕ} (hs : Q ⊆ Icc 1 R) (c : ℕ → ℕ) :
    ∑ q ∈ Q, ∑ n ∈ Icc 1 ⌊Y⌋₊ with n % q = c q % q, tau n ^ 3 ≤
      3 * Y * (1 + Real.log Y) ^ 64 := by
  have hr : 1 ≤ (R : ℝ) := Nat.one_le_cast.mpr hR
  have hr' : (R : ℝ) ≤ Y := le_trans (by nlinarith : (R : ℝ) ≤ (R : ℝ) ^ 2) hRY
  have hy := hr.trans hr'
  have hl := Real.log_nonneg hr
  have hly := Real.log_nonneg hy
  calc
    _ = ∑ n ∈ Icc 1 ⌊Y⌋₊, multiplicity Q c n * tau n ^ 3 := by
      simp only [sum_filter, multiplicity, sum_mul, hits, ite_mul, one_mul, zero_mul]
      exact sum_comm
    _ ≤ ∑ n ∈ Icc 1 ⌊Y⌋₊, (multiplicity Q c n ^ 2 + tau n ^ 6) := by
      refine sum_le_sum fun n _ => ?_
      nlinarith [sq_nonneg (multiplicity Q c n - tau n ^ 3), sq_nonneg (tau n ^ 3)]
    _ ≤ 2 * Y * (1 + Real.log R) ^ 3 + Y * (1 + Real.log Y) ^ 64 := by
      rw [sum_add_distrib]
      exact add_le_add (multiplicity_second hR hRY hs c) (tau_moment hy 6)
    _ ≤ 2 * Y * (1 + Real.log Y) ^ 64 + Y * (1 + Real.log Y) ^ 64 := by
      have hr0 : 0 < (R : ℝ) := by linarith
      have hy0 : 0 < Y := by linarith
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (pow_le_pow_left₀ (by positivity) (add_le_add_right
        (Real.log_le_log hr0 hr') 1) 3).trans (pow_le_pow_right₀ (by linarith) (by norm_num))
    _ = _ := by ring

end
end Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
