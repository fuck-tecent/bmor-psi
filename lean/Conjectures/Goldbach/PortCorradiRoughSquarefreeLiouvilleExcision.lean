import Mathlib

-- Corrádi–Kátai excision estimate of Yongkang Li et al.
-- Independent argument for general bounded weights with the stronger factor one.

open Finset ArithmeticFunction

namespace CorradiExcision

def smooth (z n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => p ≤ z), p ^ (n.factorization p)

def rough (z n : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ z), p ^ (n.factorization p)

lemma split_at (z : ℕ) {n : ℕ} (hn : 0 < n) : smooth z n * rough z n = n := by
  unfold smooth rough
  rw [prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm

lemma large {p z n : ℕ} (hp : p.Prime) (hd : p ∣ rough z n) : z < p := by
  obtain ⟨q,hq,hpow⟩ := (hp.prime.dvd_finsetProd_iff
    (fun t => t ^ n.factorization t)).mp hd
  obtain ⟨hmem,hgt⟩ := mem_filter.mp hq
  have heq := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactors hmem)).mp
    (hp.dvd_of_dvd_pow hpow)
  exact heq.symm ▸ lt_of_not_ge hgt

-- Each discarded integer belongs to a set of multiples of a large square.
lemma count {h z : ℕ} (hz : 0 < z) (T : Finset ℕ)
    (hT : ∀ n ∈ T, (0 < n ∧ n < h) ∧ ¬ Squarefree (rough z n)) :
    (T.card : ℝ) ≤ (h : ℝ) / z := by
  let P := Ioc z (max z h)
  let D := fun p : ℕ => (Ioc 0 h).filter (fun n => p ^ 2 ∣ n)
  have hsub : T ⊆ P.biUnion D := by
    intro n hn
    obtain ⟨⟨hn0,hnh⟩,hnr⟩ := hT n hn
    rw [Nat.squarefree_iff_prime_squarefree] at hnr
    push Not at hnr
    obtain ⟨p,hp,hd⟩ := hnr
    have hpz := large hp (dvd_trans (dvd_mul_right p p) hd)
    have hr : rough z n ∣ n := ⟨smooth z n, by rw [mul_comm, split_at z hn0]⟩
    have hpn := dvd_trans hd hr
    have hph : p ≤ h := (Nat.le_of_dvd hn0 ((dvd_mul_right p p).trans hpn)).trans hnh.le
    exact mem_biUnion.mpr ⟨p, mem_Ioc.mpr ⟨hpz, hph.trans (le_max_right _ _)⟩,
      mem_filter.mpr ⟨mem_Ioc.mpr ⟨hn0,hnh.le⟩, by rw [sq]; exact hpn⟩⟩
  have hbound := (card_le_card hsub).trans card_biUnion_le
  calc
    _ ≤ ((∑ p ∈ P, (D p).card : ℕ) : ℝ) := by exact_mod_cast hbound
    _ ≤ ∑ p ∈ P, (h : ℝ) * ((p : ℝ)^2)⁻¹ := by
      rw [Nat.cast_sum]
      refine sum_le_sum fun p _ => ?_
      dsimp [D]
      rw [Nat.Ioc_filter_dvd_card_eq_div, ← div_eq_mul_inv, ← Nat.cast_pow]
      exact Nat.cast_div_le
    _ ≤ (h : ℝ) * (z : ℝ)⁻¹ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left
        ((sum_Ioc_inv_sq_le_sub hz.ne' (le_max_left z h)).trans
          (sub_le_self _ (by positivity))) (by positivity)
    _ = _ := (div_eq_mul_inv _ _).symm


lemma weighted {h z : ℕ} (hz : 0 < z) (S : Finset ℕ) (hS : S ⊆ Ioo 0 h)
    (w : ℕ → ℝ) (hw : ∀ n, |w n| ≤ 1) :
    |(∑ n ∈ S, (liouville n : ℝ) * w n) -
      (∑ n ∈ S, (liouville (smooth z n) : ℝ) * (moebius (rough z n) : ℝ) * w n)| ≤
      (h : ℝ) / z := by
  classical
  let T := S.filter fun n => ¬ Squarefree (rough z n)
  let E := fun n : ℕ => (liouville n : ℝ) * w n -
    (liouville (smooth z n) : ℝ) * (moebius (rough z n) : ℝ) * w n
  have hT : ∀ n ∈ T, (0 < n ∧ n < h) ∧ ¬ Squarefree (rough z n) := by
    intro n hn
    obtain ⟨hmem,hsq⟩ := mem_filter.mp hn
    exact ⟨mem_Ioo.mp (hS hmem), hsq⟩
  have restrict : ∑ n ∈ T, E n = ∑ n ∈ S, E n := by
    refine sum_subset (filter_subset _ _) ?_
    intro n hn hnot
    have hsq : Squarefree (rough z n) := by
      by_contra hbad
      exact hnot (mem_filter.mpr ⟨hn,hbad⟩)
    have hsplit := split_at z (mem_Ioo.mp (hS hn)).1
    have hl : liouville n = liouville (smooth z n) * moebius (rough z n) := by
      rw [moebius_apply_of_squarefree hsq, ← liouville_apply hsq.ne_zero,
        ← liouville_apply_mul, hsplit]
    dsimp [E]
    rw [hl, Int.cast_mul, sub_self]
  rw [← sum_sub_distrib]
  change |∑ n ∈ S, E n| ≤ _
  rw [← restrict]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ T, (1 : ℝ) := by
      refine sum_le_sum fun n hn => ?_
      obtain ⟨⟨hn0,_⟩,hsq⟩ := hT n hn
      dsimp [E]
      rw [moebius_eq_zero_of_not_squarefree hsq, Int.cast_zero, mul_zero, zero_mul,
        sub_zero, abs_mul, liouville_apply hn0.ne']
      simpa using hw n
    _ = (T.card : ℝ) := by simp
    _ ≤ _ := count hz T hT

end CorradiExcision

theorem Conjectures.Goldbach.PortCorradiRoughSquarefreeLiouvilleExcision : (by
  classical
  exact
    ∀ (h z : ℕ), 4 ≤ z →
      ∀ (S : Finset ℕ), S ⊆ Finset.Ioo 0 h → ∀ (F : ℕ → ℝ), (∀ v, |F v| ≤ 1) →
      let smoothPart := fun n : ℕ =>
        ∏ p ∈ n.primeFactors.filter (fun p => p ≤ z), p ^ (n.factorization p)
      let roughPart := fun n : ℕ =>
        ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ≤ z), p ^ (n.factorization p)
      |(∑ n' ∈ S, (ArithmeticFunction.liouville n' : ℝ) * F (h - n')) -
       (∑ n' ∈ S, (ArithmeticFunction.liouville (smoothPart n') : ℝ) *
         (ArithmeticFunction.moebius (roughPart n') : ℝ) * F (h - n'))| ≤
        2 * (h : ℝ) / (z : ℝ)) := by
  classical
  intro h z hz S hS F hF
  have hb := CorradiExcision.weighted (h := h) (z := z) (by omega) S hS
    (fun n => F (h - n)) (fun n => hF _)
  refine hb.trans ?_
  exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) h]) (by positivity)
