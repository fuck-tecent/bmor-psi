import Mathlib

/-!
Removing one prime replaces only multiples of that prime. Changing the
harmonic cutoff from K/p to K costs bounded mass, which disappears
after division by log K. Iterate the resulting one-prime recurrence.
-/

noncomputable section
namespace Twist117
open Finset Filter Topology
open scoped Classical

def a (S : Finset ℕ) (u : ℕ → ℂ) (n : ℕ) := ∏ p ∈ S, u p ^ n.factorization p
def Z (S : Finset ℕ) (u : ℕ → ℂ) := ∏ p ∈ S, ((p:ℂ)-1)/((p:ℂ)-u p)
def H (S : Finset ℕ) (u : ℕ → ℂ) (K : ℕ) := ∑ n ∈ Icc 1 K, a S u n/(n:ℂ)
def delta (S : Finset ℕ) (u : ℕ → ℂ) (p K : ℕ) := H S u (K/p) - H S u K

lemma a_norm {S : Finset ℕ} {u : ℕ → ℂ} (hu : ∀ p ∈ S, ‖u p‖ = 1) (n : ℕ) : ‖a S u n‖ = 1 := by
  rw [a,norm_prod]
  exact prod_eq_one fun p hp => by rw [norm_pow,hu p hp,one_pow]

lemma a_mul (S : Finset ℕ) (u : ℕ → ℂ) {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    a S u (p*n) = (if p ∈ S then u p else 1)*a S u n := by
  unfold a
  simp_rw [Nat.factorization_mul hp.ne_zero (Nat.ne_of_gt hn),Finsupp.add_apply,pow_add]
  rw [prod_mul_distrib]
  congr 1
  simp [hp.factorization,Finsupp.single_apply,prod_ite_eq]


lemma rec_sum (S : Finset ℕ) (u : ℕ → ℂ) {p : ℕ} (hp : p.Prime) (hps : p ∉ S) (K : ℕ) :
    (p:ℂ) * (H (insert p S) u K - H S u K) =
    u p * H (insert p S) u (K/p) - H S u (K/p) := by
  unfold H
  rw [← sum_sub_distrib, mul_sum, mul_sum, ← sum_sub_distrib]
  rw [← sum_filter_of_ne (p:=fun n => p ∣ n) (s:=Icc 1 K)]
  · symm
    refine Finset.sum_bij (fun n _ => p*n) ?_ ?_ ?_ ?_
    · intro n hn
      obtain ⟨hl,hh⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hp.pos hl,
        (mul_comm p n).le.trans ((Nat.le_div_iff_mul_le hp.pos).mp hh)⟩,dvd_mul_right _ _⟩
    · intro n _ m _ h
      exact Nat.mul_left_cancel hp.pos h
    · intro n hn
      obtain ⟨hn,m,hm⟩ := mem_filter.mp hn
      obtain ⟨hl,hh⟩ := mem_Icc.mp hn
      refine ⟨m,mem_Icc.mpr ⟨?_,(Nat.le_div_iff_mul_le hp.pos).mpr ?_⟩,hm.symm⟩
      · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hm; omega)
      · rw [mul_comm,← hm]; exact hh
    · intro n hn
      have h := (mem_Icc.mp hn).1
      rw [a_mul _ _ hp h, a_mul _ _ hp h, ite_eq_left (mem_insert_self _ _), ite_eq_right hps,
        one_mul,Nat.cast_mul]
      have ht : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hs : (n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt h)
      field_simp
  · intro n _ hn
    by_contra h
    exact hn (by simp [a,prod_insert hps,Nat.factorization_eq_zero_of_not_dvd h])

lemma delta_bound {S : Finset ℕ} {u : ℕ → ℂ} (hu : ∀ p ∈ S, ‖u p‖ = 1)
    {p : ℕ} (hp : p.Prime) (K : ℕ) : ‖delta S u p K‖ ≤ p := by
  have hsub : Icc 1 (K/p) ⊆ Icc 1 K := Icc_subset_Icc le_rfl (Nat.div_le_self K p)
  rw [delta,norm_sub_rev,H,H,← sum_sdiff_eq_sub hsub]
  calc
    _ ≤ ∑ n ∈ Icc 1 K \ Icc 1 (K/p), ‖a S u n/(n:ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc 1 K, 1/((K/p:ℕ)+1:ℝ) := by
      refine (sum_le_sum (g:=fun _ => 1/((K/p:ℕ)+1:ℝ)) ?_).trans
        (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity))
      intro n hn
      change n ∈ Icc 1 K \ Icc 1 (K/p) at hn
      simp only [Finset.mem_sdiff,Finset.mem_Icc] at hn
      have hb : K/p+1 ≤ n := by omega
      rw [norm_div,a_norm hu,Complex.norm_natCast]
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast hb
    _ ≤ p := by
      rw [sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel,mul_one_div,
        div_le_iff₀ (by positivity)]
      exact_mod_cast (Nat.lt_mul_div_succ K hp.pos).le

lemma delta_lim {S : Finset ℕ} {u : ℕ → ℂ} (hu : ∀ p ∈ S, ‖u p‖ = 1)
    {p : ℕ} (hp : p.Prime) :
    Tendsto (fun K : ℕ => delta S u p K/(Real.log K:ℂ)) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hd : Tendsto (fun K : ℕ => (p:ℝ)/Real.log K) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hd
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 2] with K hk
  have hpos := Real.log_pos (show 1 < (K:ℝ) by exact_mod_cast (by omega : 1 < K))
  rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hpos.le]
  exact div_le_div_of_nonneg_right (delta_bound hu hp K) hpos.le

lemma harm_lim :
    Tendsto (fun K : ℕ => (harmonic K:ℝ)/Real.log K) atTop (𝓝 1) := by
  have h0 := Real.tendsto_harmonic_sub_log.div_atTop
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  simpa only [zero_add] using (show Tendsto (fun K : ℕ => (harmonic K:ℝ)/Real.log K) atTop (𝓝 (0+1)) from by
    apply (h0.add_const 1).congr'
    filter_upwards [eventually_ge_atTop 2] with K hK
    have hl := (Real.log_pos (show 1 < (K:ℝ) by exact_mod_cast (by omega : 1 < K))).ne'
    dsimp only [Function.comp_apply]
    field_simp
    ring)

lemma H_lim (S : Finset ℕ) (u : ℕ → ℂ) (hs : ∀ p ∈ S, p.Prime) (hu : ∀ p ∈ S, ‖u p‖ = 1) :
    Tendsto (fun K : ℕ => H S u K/(Real.log K:ℂ)) atTop (𝓝 (Z S u)) := by
  induction S using Finset.induction_on with
  | empty =>
    have h := Complex.continuous_ofReal.continuousAt.tendsto.comp harm_lim
    simpa [Function.comp_def,H,Z,a,harmonic_eq_sum_Icc] using h
  | @insert p S hps ih =>
    have hp := hs p (mem_insert_self p S)
    have hpu := hu p (mem_insert_self p S)
    have hv : ∀ q ∈ S, ‖u q‖ = 1 := fun q hq => hu q (mem_insert_of_mem hq)
    have hh := ih (fun q hq => hs q (mem_insert_of_mem hq)) hv
    have hne : (p:ℂ)-u p ≠ 0 := by
      intro h
      have he := congrArg norm (sub_eq_zero.mp h)
      rw [Complex.norm_natCast,hpu] at he
      exact (ne_of_gt (show 1 < (p:ℝ) by exact_mod_cast hp.one_lt)) he
    have hl := (((hh.const_mul ((p:ℂ)-1)).add ((delta_lim hu hp).const_mul (u p))).sub
      (delta_lim hv hp)).div_const ((p:ℂ)-u p)
    rw [Z,prod_insert hps,div_mul_eq_mul_div]
    rw [mul_zero,add_zero,sub_zero] at hl
    apply hl.congr'
    filter_upwards with K
    rw [div_eq_iff hne]
    unfold delta
    simp only [div_eq_mul_inv]
    linear_combination -(Real.log K:ℂ)⁻¹ * rec_sum S u hp hps K

lemma dist_eq (u : ℕ → ℂ) {S : Finset ℕ} (hu : ∀ p ∈ S, ‖u p‖ = 1) (K : ℕ) :
    (∑ n ∈ Icc 1 K, ‖1-a S u n‖ ^ 2 / (n:ℝ)) =
      2*(harmonic K:ℝ) - 2*(H S u K).re := by
  rw [H,harmonic_eq_sum_Icc,Rat.cast_sum,Complex.re_sum,mul_sum,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro n _
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq,a_norm hu,norm_one,
    one_mul,Complex.conj_re,← Complex.ofReal_natCast,Complex.div_ofReal_re,
    Rat.cast_inv,Rat.cast_natCast]
  ring

theorem main (S : Finset ℕ) (hs : ∀ p ∈ S, p.Prime) (u : ℕ → ℂ) (hu : ∀ p ∈ S, ‖u p‖ = 1) :
    Tendsto (fun K : ℕ => (∑ n ∈ Icc 1 K, ‖1-a S u n‖^2/(n:ℝ))/Real.log K)
      atTop (𝓝 (2-2*(Z S u).re)) := by
  have hl := Complex.continuous_re.continuousAt.tendsto.comp (H_lim S u hs hu)
  have hd := (harm_lim.const_mul 2).sub (hl.const_mul 2)
  rw [mul_one] at hd
  apply hd.congr'
  filter_upwards with K
  rw [dist_eq u hu,Function.comp_apply,Complex.div_ofReal_re]
  ring

end Twist117
end

theorem Conjectures.TriangleLogSaving.Am117a :
open MeasureTheory in
open scoped Classical in
∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
 ∀ u : ℕ → ℂ, (∀ p ∈ S, ‖u p‖ = 1) →
 let a := fun n : ℕ => ∏ p ∈ S, u p ^ n.factorization p
 let Z := ∏ p ∈ S, ((p:ℂ)-1)/((p:ℂ)-u p)
 Filter.Tendsto (fun K : ℕ =>
   (∑ n ∈ Finset.Icc 1 K, ‖1-a n‖^2/(n:ℝ))/Real.log K)
 Filter.atTop (nhds (2-2*Z.re)) := by
  exact Twist117.main

