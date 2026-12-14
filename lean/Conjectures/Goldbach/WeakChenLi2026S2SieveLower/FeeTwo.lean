import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.FeeBad
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.TailCard

/-! With two labels, a failed packing confines both the smaller label and
the remaining slack to short intervals. Mark the larger label to use the
triangular moment on each of these fibres. -/

open Finset
noncomputable section
namespace Wang2.Tail

private theorem pack_two {t y A : ℝ}
    (hA : 0.02397 ≤ A) (hA' : A ≤ 0.41747) (hy : y ≤ 0.16182)
    (hΔ : 0 ≤ 0.58002 - y - 3*t)
    (hh : 0.1602 ≤ y + 2*(0.58002 - y - 3*t)) :
    Sort.fits (t ::ₘ t ::ₘ {y}) A (0.58002 - A) 0.1602 0.17745 := by
  by_cases h₁ : A < t
  · refine ⟨0, t ::ₘ {t}, {y}, 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [zero_add, add_zero, Multiset.cons_add, Multiset.singleton_add,
        Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero] <;> linarith
  by_cases h₂ : A < 2*t
  · refine ⟨{t}, {t}, {y}, 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [add_zero, Multiset.cons_add, Multiset.singleton_add,
        Multiset.sum_singleton, Multiset.sum_zero] <;> linarith
  refine ⟨t ::ₘ {t}, 0, {y}, 0, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [zero_add, add_zero, Multiset.cons_add, Multiset.singleton_add,
      Multiset.sum_cons, Multiset.sum_singleton, Multiset.sum_zero] <;> linarith

variable {P : Finset ℕ} {x w : ℕ → ℝ} {F : Finset ℕ → ℝ}

private def smallTwo (P : Finset ℕ) (x : ℕ → ℝ) :=
  P.filter fun p => 0.139 ≤ x p ∧ x p ≤ 0.146

private def largeTwo (P : Finset ℕ) (x : ℕ → ℝ) (p : ℕ) :=
  P.filter fun q => x p ≤ x q ∧ 0 ≤ 0.58002 - 3*x p - x q ∧
    2*(0.58002 - 3*x p - x q) ≤ 0.0174

private theorem select_two (hm : Measure P x w 0.16182) {s : Finset ℕ}
    (h : s.card = 2 ∧ Bad P x w F s) :
    ∃ e : Σ _ : ℕ, ℕ, e ∈ (smallTwo P x).sigma (largeTwo P x) ∧ s = {e.1,e.2} ∧
      F s ≤ w e.1 * (w e.2 * fee (x e.1) (0.58002 - 3*x e.1 - x e.2)) := by
  obtain ⟨hc,hs,_,_,p,hp,hmin,_,hΔ,_,⟨A,hA,hA',hfail⟩,hf⟩ := h
  obtain ⟨q,hq⟩ := card_eq_one.mp (show (s.erase p).card = 1 by
    rw [card_erase_of_mem hp, hc])
  have hpq : p ∉ ({q} : Finset ℕ) := by rw [← hq]; exact notMem_erase _ _
  have he : s = {p,q} := by rw [← hq, insert_erase hp]
  have hqs : q ∈ s := by rw [he]; simp
  have ht := hmin q hqs
  have hcap := hm.cap q (hs hqs)
  have hmset : s.val.map x = x p ::ₘ {x q} := by
    rw [he, insert_val_of_notMem hpq]
    simp
  rw [hmset] at hfail
  have hsum : (∑ i ∈ s, x i) = x p + x q := by rw [he, sum_insert hpq, sum_singleton]
  rw [hsum] at hΔ
  have hgap : 0 ≤ 0.58002 - x q - 3*x p := by linarith
  have hh : x q + 2*(0.58002 - x q - 3*x p) < 0.1602 :=
    lt_of_not_ge (fun hh => hfail (pack_two hA hA' hcap hgap hh))
  refine ⟨⟨p,q⟩, mem_sigma.mpr ⟨mem_filter.mpr ⟨hs hp, ?_, ?_⟩,
    mem_filter.mpr ⟨hs hqs, ht, ?_, ?_⟩⟩, he, ?_⟩
  · linarith only [hh,hcap,hgap]
  · linarith only [ht,hgap]
  · linarith only [hgap]
  · linarith only [hh,ht]
  · rw [hsum, show 0.58002 - (x p + x q) - 2*x p = 0.58002 - 3*x p - x q by ring,
      he, prod_insert hpq, prod_singleton, mul_assoc] at hf
    simpa only [he] using hf

private theorem large_two_bound (hm : Measure P x w 0.16182) {p : ℕ}
    (hp : p ∈ smallTwo P x) :
    (∑ q ∈ largeTwo P x p, w q * fee (x p) (0.58002 - 3*x p - x q)) ≤ x p / 4 := by
  obtain ⟨_,ht,_⟩ := mem_filter.mp hp
  have ht' : 0 < x p := by linarith
  have hτ : x p - 0.0174 ≤ x p := by linarith
  have hw : width (x p - 0.0174) (x p) ≤ 0.064 := by
    unfold width
    rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
    linarith
  apply le_of_mul_le_mul_left _ ht'
  calc
    _ ≤ ∑ q ∈ largeTwo P x p, w q * x q * fee (x p) (0.58002 - 3*x p - x q) := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hqp,hpq,hgap,_⟩ := mem_filter.mp hq
      rw [← mul_assoc, mul_comm (x p)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpq (hm.nn q hqp))
        (fee_nonneg ht'.le hgap)
    _ ≤ charge (width (x p - 0.0174) (x p)) := by
      apply marked_fee hm (filter_subset _ P) (by linarith) hτ (by linarith)
      intro q hq
      obtain ⟨_,h₁,h₂,h₃⟩ := mem_filter.mp hq
      exact ⟨h₁,h₂,by linarith⟩
    _ ≤ charge 0.064 := charge_mono (width_nonneg ht'.le hτ) hw
    _ ≤ x p * (x p / 4) := by
      unfold charge
      nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 0.139) ht]

theorem two : Estimate 2 0.0018 := by
  intro P Fs x w F hm h
  choose! j hj using fun s hs => select_two hm (h s hs)
  calc
    _ ≤ ∑ p ∈ smallTwo P x, ∑ q ∈ largeTwo P x p,
        w p * (w q * fee (x p) (0.58002 - 3*x p - x q)) := by
      rw [sum_sigma' (smallTwo P x) (largeTwo P x)]
      refine sum_inj_le j (fun s hs => (hj s hs).1) ?_ ?_ (fun s hs => (hj s hs).2.2)
      · intro s hs u hu he
        rw [(hj s hs).2.1, (hj u hu).2.1, he]
      · rintro ⟨p,q⟩ hpq
        obtain ⟨hp,hq⟩ := mem_sigma.mp hpq
        obtain ⟨hp',ht,_⟩ := mem_filter.mp hp
        obtain ⟨hq',_,hgap,_⟩ := mem_filter.mp hq
        exact mul_nonneg (hm.nn p hp') (mul_nonneg (hm.nn q hq') (fee_nonneg
          (le_trans (by norm_num) ht) hgap))
    _ ≤ (∑ p ∈ smallTwo P x, w p * x p) / 4 := by
      rw [sum_div]
      refine sum_le_sum fun p hp => ?_
      rw [← mul_sum, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (large_two_bound hm hp) (hm.nn p (mem_filter.mp hp).1)
    _ ≤ _ := by
      have hmoment := hm.moment 0.139 0.146 (by norm_num) (by norm_num) (by norm_num)
      unfold smallTwo
      linarith

end Wang2.Tail
