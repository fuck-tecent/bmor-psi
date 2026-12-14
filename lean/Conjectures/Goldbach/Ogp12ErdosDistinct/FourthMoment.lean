import Conjectures.Goldbach.Ogp12ErdosDistinct.Progressions

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
noncomputable section

def simultaneous (Y : ℝ) (S : Finset ℕ) (c : ℕ → ℕ) :=
  (Icc 1 ⌊Y⌋₊).filter fun n => ∀ q ∈ S, n % q = c q % q

lemma simultaneous_bound {Y : ℝ} (S : Finset ℕ) (c : ℕ → ℕ) {d : ℕ} (hd : 0 < d)
    (hdy : (d : ℝ) ≤ Y) (hl : ∀ n m, (∀ q ∈ S, Nat.ModEq q n m) → Nat.ModEq d n m) :
    ((simultaneous Y S c).card : ℝ) ≤ 2 * Y / d := by
  have h : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  have hc : (simultaneous Y S c).card ≤ ⌊Y⌋₊ / d + 1 := by
    rw [← card_range (⌊Y⌋₊ / d + 1)]
    refine card_le_card_of_injOn (fun n => n / d) ?_ ?_
    · intro n hn
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp hn).1).2))
    · intro n hn m hm he
      have he' : n % d = m % d := hl n m fun q hq =>
        ((mem_filter.mp hn).2 q hq).trans ((mem_filter.mp hm).2 q hq).symm
      change n / d = m / d at he
      have hc := Nat.div_add_mod n d
      rw [he, he', Nat.div_add_mod] at hc
      exact hc.symm
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add, Nat.cast_one, two_mul, add_div]
  exact add_le_add (Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le (h.le.trans hdy)) h.le))
    ((one_le_div h).mpr hdy)

def common (t : (ℕ × ℕ) × (ℕ × ℕ)) := (t.1.1.lcm t.1.2).lcm (t.2.1.lcm t.2.2)

def quad (Q : Finset ℕ) := (Q ×ˢ Q) ×ˢ (Q ×ˢ Q)

def matchFour (c : ℕ → ℕ) (n : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ)) :=
  (hits c n t.1.1 * hits c n t.1.2) * (hits c n t.2.1 * hits c n t.2.2)

lemma common_range {Y : ℝ} {R : ℕ} (hr : (R : ℝ) ^ 4 ≤ Y)
    {Q : Finset ℕ} (hs : Q ⊆ Icc 1 R) {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : t ∈ quad Q) :
    common t ∈ Icc 1 ⌊Y⌋₊ := by
  have hpair {p : ℕ × ℕ} (hp : p ∈ Q ×ˢ Q) : 1 ≤ p.1.lcm p.2 ∧ p.1.lcm p.2 ≤ R ^ 2 := by
    obtain ⟨ha, hb⟩ := mem_product.mp hp
    obtain ⟨ha, ha'⟩ := mem_Icc.mp (hs ha)
    obtain ⟨hb, hb'⟩ := mem_Icc.mp (hs hb)
    exact ⟨Nat.lcm_pos ha hb, (Nat.lcm_le_mul ha hb).trans (by rw [sq]; exact Nat.mul_le_mul ha' hb')⟩
  obtain ⟨hp, hp'⟩ := hpair (mem_product.mp ht).1
  obtain ⟨hq, hq'⟩ := hpair (mem_product.mp ht).2
  refine mem_Icc.mpr ⟨Nat.lcm_pos hp hq, (Nat.lcm_le_mul hp hq).trans ((Nat.mul_le_mul hp' hq').trans ?_)⟩
  apply Nat.le_floor; push_cast; exact le_trans (le_of_eq (by ring)) hr

lemma common_bound {Y : ℝ} {t : (ℕ × ℕ) × (ℕ × ℕ)} (ht : common t ∈ Icc 1 ⌊Y⌋₊)
    (hy : 1 ≤ Y) (c : ℕ → ℕ) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, matchFour c n t ≤ 2 * Y / common t := by
  let S : Finset ℕ := {t.1.1, t.1.2, t.2.1, t.2.2}
  obtain ⟨hp, hu⟩ := mem_Icc.mp ht
  have hle := (Nat.cast_le.mpr hu).trans (Nat.floor_le (by linarith : 0 ≤ Y))
  refine le_trans ?_ (simultaneous_bound S c hp hle ?_)
  · refine le_of_eq (Eq.trans (b := ∑ _n ∈ simultaneous Y S c, (1 : ℝ)) ?_ (by simp))
    rw [simultaneous, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    simp only [S, forall_mem_insert, mem_singleton, forall_eq, matchFour, hits]
    split_ifs <;> simp_all only [one_mul, mul_zero, zero_mul] <;> tauto
  · intro n m hm
    simp only [common, ← Nat.modEq_and_modEq_iff_modEq_lcm]
    exact ⟨⟨hm _ (by simp [S]), hm _ (by simp [S])⟩, hm _ (by simp [S]), hm _ (by simp [S])⟩

lemma common_fiber (Q : Finset ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ((quad Q).filter fun t => common t = d).card ≤ d.divisors.card ^ 4 := by
  have hs : ((quad Q).filter fun t => common t = d) ⊆ quad d.divisors := by
    intro t ht
    have he := (mem_filter.mp ht).2
    have hn : common t ≠ 0 := by omega
    rw [← he]
    have hdiv (a b : ℕ) (h : a.lcm b ∣ common t) : (a, b) ∈ (common t).divisors ×ˢ (common t).divisors :=
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_left _ _).trans h, hn⟩,
        Nat.mem_divisors.mpr ⟨(Nat.dvd_lcm_right _ _).trans h, hn⟩⟩
    exact mem_product.mpr ⟨hdiv _ _ (Nat.dvd_lcm_left _ _), hdiv _ _ (Nat.dvd_lcm_right _ _)⟩
  refine (card_le_card hs).trans_eq ?_
  simp only [quad, card_product]; ring

theorem multiplicity_fourth {Y : ℝ} {R : ℕ} (hy : 1 ≤ Y) (hr : (R : ℝ) ^ 4 ≤ Y)
    {Q : Finset ℕ} (hs : Q ⊆ Icc 1 R) (c : ℕ → ℕ) :
    ∑ n ∈ Icc 1 ⌊Y⌋₊, multiplicity Q c n ^ 4 ≤ 2 * Y * (1 + Real.log Y) ^ 16 := by
  have hy' : 0 < Y := by linarith
  have hn : 1 ≤ ⌊Y⌋₊ := Nat.le_floor (by simpa using hy)
  have hn' : 1 ≤ (⌊Y⌋₊ : ℝ) := Nat.one_le_cast.mpr hn
  have hl := Real.log_nonneg hn'
  have he (n : ℕ) : multiplicity Q c n ^ 4 = ∑ t ∈ quad Q, matchFour c n t := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, sq, sq]
    simp only [quad, matchFour, sum_product, ← mul_sum, ← sum_mul, multiplicity]
  simp_rw [he]
  rw [sum_comm]
  refine (sum_le_sum fun t ht => common_bound (common_range hr hs ht) hy c).trans ?_
  rw [← sum_fiberwise_of_maps_to (fun t ht => common_range hr hs ht) (fun t => 2 * Y / common t)]
  calc
    _ ≤ 2 * Y * (∑ d ∈ Icc 1 ⌊Y⌋₊, tau d ^ 4 / d) := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      have heq : ∑ t ∈ quad Q with common t = d, 2 * Y / common t =
          ∑ _t ∈ quad Q with common _t = d, 2 * Y / d := by
        refine sum_congr rfl fun t ht => ?_
        rw [(mem_filter.mp ht).2]
      rw [heq, sum_const, nsmul_eq_mul, ← mul_div_assoc, mul_comm _ (2 * Y), mul_div_assoc]
      gcongr
      unfold tau; exact_mod_cast common_fiber Q (mem_Icc.mp hd).1
    _ ≤ 2 * Y * (1 + Real.log ⌊Y⌋₊) ^ 16 := mul_le_mul_of_nonneg_left (harmonic_majorant hn 4) (by positivity)
    _ ≤ _ := by
      have hpos : 0 < (⌊Y⌋₊ : ℝ) := by linarith
      gcongr; exact Nat.floor_le hy'.le

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
