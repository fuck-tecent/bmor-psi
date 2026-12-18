import Mathlib

namespace PolytorusBound

open Finset

variable {ν X : Type}

noncomputable def mon (m : ν →₀ ℕ) (z : ν → ℂ) : ℂ :=
  ∏ i ∈ m.support, z i ^ m i

lemma mon_mul (m : ν →₀ ℕ) (g z : ν → ℂ) :
    mon m (fun i => g i * z i) = mon m g * mon m z := by
  simp only [mon, mul_pow, prod_mul_distrib]

lemma mon_unit (m : ν →₀ ℕ) {g : ν → ℂ} (hg : ∀ i, ‖g i‖ = 1) :
    ‖mon m g‖ = 1 := by
  simp [mon, norm_prod, norm_pow, hg]

lemma root {n m : ℕ} (h : n < m) : ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ m = -(u ^ n) := by
  have hp := Nat.sub_pos_of_lt h
  obtain ⟨u, hu⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℂ) hp
  refine ⟨u, (pow_left_inj₀ (norm_nonneg u) zero_le_one hp.ne').mp ?_, ?_⟩
  · rw [← norm_pow, hu, norm_neg, norm_one, one_pow]
  · calc
      u ^ m = u ^ (m - n) * u ^ n := by rw [← pow_add, Nat.sub_add_cancel h.le]
      _ = -(u ^ n) := by rw [hu, neg_one_mul]

lemma separate {d e : ν →₀ ℕ} (hne : e ≠ d) :
    ∃ g : ν → ℂ, (∀ i, ‖g i‖ = 1) ∧ mon e g = -mon d g := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, e i ≠ d i := by
    by_contra! he
    exact hne (Finsupp.ext he)
  obtain ⟨u, hu, hup⟩ : ∃ u : ℂ, ‖u‖ = 1 ∧ u ^ e i = -(u ^ d i) := by
    rcases hi.lt_or_gt with h | h
    · obtain ⟨u, hu, hv⟩ := root h
      exact ⟨u, hu, by rw [hv, neg_neg]⟩
    · exact root h
  let g : ν → ℂ := fun j => if j = i then u else 1
  have heval (m : ν →₀ ℕ) : mon m g = u ^ m i := by
    unfold mon
    simp only [g, ite_pow, one_pow, prod_ite_eq']
    split
    · rfl
    · next h => rw [Finsupp.notMem_support_iff.mp h, pow_zero]
  refine ⟨g, ?_, by rw [heval, heval, hup]⟩
  intro j
  unfold g
  split <;> simp [hu]


noncomputable def val (s : Finset (ν →₀ ℕ)) (a : X → (ν →₀ ℕ) → ℂ)
    (z : ν → ℂ) (x : X) : ℂ := ∑ m ∈ s, a x m * mon m z

lemma eliminate [DecidableEq ν] (s : Finset (ν →₀ ℕ)) (a : X → (ν →₀ ℕ) → ℂ)
    (d e : ν →₀ ℕ) (g z : ν → ℂ) (he : mon e g = -mon d g) (x : X) :
    val (s.erase e) (fun x m => (mon d g + mon m g) * a x m) z x =
      mon d g * val s a z x + val s a (fun i => g i * z i) x := by
  unfold val
  rw [sum_erase s (a := e) (by simp [he]),
    mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro m _
  rw [mon_mul]
  ring

variable [Fintype X]

lemma extract (r : ν → ℝ) (d : ν →₀ ℕ) (w : ν → ℂ)
    (hw : ∀ i, ‖w i‖ = Real.exp (r i))
    (s : Finset (ν →₀ ℕ)) (hd : d ∈ s) (a : X → (ν →₀ ℕ) → ℂ) (C : ℝ)
    (H : ∀ z : ν → ℂ, (∀ i, ‖z i‖ = Real.exp (r i)) →
      ∑ x, ‖val s a z x‖ ≤ C) :
    ∑ x, ‖a x d * mon d w‖ ≤ C := by
  classical
  induction s using Finset.strongInductionOn generalizing a C with
  | _ s ih =>
    by_cases hs : ∃ e ∈ s, e ≠ d
    · obtain ⟨e, he, hne⟩ := hs
      obtain ⟨g, hg, heq⟩ := separate hne
      let b : X → (ν →₀ ℕ) → ℂ := fun x m => (mon d g + mon m g) * a x m
      have hb (z : ν → ℂ) (hz : ∀ i, ‖z i‖ = Real.exp (r i)) :
          ∑ x, ‖val (s.erase e) b z x‖ ≤ C + C := by
        have hgz : ∀ i, ‖g i * z i‖ = Real.exp (r i) := by
          intro i
          rw [norm_mul, hg, one_mul, hz]
        refine le_trans ?_ (add_le_add (H z hz) (H _ hgz))
        rw [← sum_add_distrib]
        apply sum_le_sum
        intro x _
        unfold b
        rw [eliminate s a d e g z heq x]
        exact (norm_add_le _ _).trans_eq (by rw [norm_mul, mon_unit d hg, one_mul])
      have h := ih (s.erase e) (erase_ssubset he) (mem_erase.mpr ⟨hne.symm, hd⟩) b (C + C) hb
      have hdbl (x : X) : ‖b x d * mon d w‖ = 2 * ‖a x d * mon d w‖ := by
        unfold b
        rw [← two_mul, mul_assoc, mul_assoc, norm_mul, norm_mul (mon d g),
          mon_unit d hg, one_mul, Complex.norm_ofNat]
      simp_rw [hdbl] at h
      rw [← mul_sum, ← two_mul] at h
      exact le_of_mul_le_mul_left h (by norm_num)
    · have hsd : s = {d} := by
        push Not at hs
        exact eq_singleton_iff_unique_mem.mpr ⟨hd, hs⟩
      simpa only [hsd, val, sum_singleton] using H w hw

lemma cauchy (P : X → MvPolynomial ν ℂ) (r : ν → ℝ) (C : ℝ) (d : ν →₀ ℕ)
    (H : ∀ z : ν → ℂ, (∀ j : ν, ‖z j‖ = Real.exp (r j)) →
      ∑ x, ‖MvPolynomial.eval z (P x)‖ ≤ C) :
    Real.exp (d.sum (fun j k => (k : ℝ) * r j)) * ∑ x, ‖(P x).coeff d‖ ≤ C := by
  classical
  let s := insert d (univ.biUnion fun x => (P x).support)
  let w : ν → ℂ := fun i => Real.exp (r i)
  have hw (i : ν) : ‖w i‖ = Real.exp (r i) := by
    simp [w]
  have hw' : ‖mon d w‖ = Real.exp (d.sum (fun j k => (k : ℝ) * r j)) := by
    simp only [mon, norm_prod, norm_pow, hw, Finsupp.sum, Real.exp_sum, Real.exp_nat_mul]
  rw [← hw', mul_sum]
  have hv (z : ν → ℂ) (x : X) :
      MvPolynomial.eval z (P x) = val s (fun x m => (P x).coeff m) z x := by
    rw [MvPolynomial.eval_eq]
    unfold val mon
    apply sum_subset
    · intro m hm
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨x, mem_univ _, hm⟩)
    · intro m _ hm
      rw [not_iff_not.mpr MvPolynomial.mem_support_iff, not_ne_iff] at hm
      rw [hm, zero_mul]
  simp_rw [hv] at H
  have h := extract r d w hw s (mem_insert_self _ _) (fun x m => (P x).coeff m) C H
  simpa only [norm_mul, mul_comm] using h

end PolytorusBound

theorem Conjectures.Goldbach.PolytorusCauchyAndInterlacedCholeskyResidues : ((∀ (ν X : Type) [Fintype X] (P : X → MvPolynomial ν ℂ) (r : ν → ℝ) (C : ℝ) (d : ν →₀ ℕ),
  (∀ z : ν → ℂ, (∀ j : ν, ‖z j‖ = Real.exp (r j)) →
    (Finset.univ : Finset X).sum (fun x => ‖MvPolynomial.eval z (P x)‖) ≤ C) →
  Real.exp (d.sum (fun j k => (k : ℝ) * r j)) *
    (Finset.univ : Finset X).sum (fun x => ‖(P x).coeff d‖) ≤ C) ∧
(∀ (k : ℕ) (a b : Fin k → ℝ),
  (∀ i : Fin k, a i < b i) →
  (∀ i j : Fin k, i < j → b i < a j) →
  ∀ i : Fin k,
    0 < (b i - a i) * ((Finset.univ.erase i : Finset (Fin k)).prod (fun j => (b i - a j) / (b i - b j))) ∧
    0 < (b i - a i) *
        ((Finset.univ.filter (fun j : Fin k => j < i)).prod (fun j => (b i - a j) / (b i - b j))) *
        ((Finset.univ.filter (fun j : Fin k => i < j)).prod (fun j => (b j - b i) / (a j - b i))) ∧
    0 < (b i - a i) *
        ((Finset.univ.filter (fun j : Fin k => j < i)).prod (fun j => (a i - a j) / (a i - b j))) *
        ((Finset.univ.filter (fun j : Fin k => i < j)).prod (fun j => (b j - a i) / (a j - a i))))) := by
  constructor
  · intro ν X inst
    exact PolytorusBound.cauchy
  intro k a b hab hsep i
  have hlen := sub_pos.mpr (hab i)
  have hleft (j : Fin k) (h : j < i) : 0 < (b i - a j) / (b i - b j) := by
    have hji := (hsep j i h).trans (hab i)
    exact div_pos (sub_pos.mpr ((hab j).trans hji)) (sub_pos.mpr hji)
  refine ⟨mul_pos hlen (Finset.prod_pos ?_), mul_pos (mul_pos hlen (Finset.prod_pos ?_))
    (Finset.prod_pos ?_), mul_pos (mul_pos hlen (Finset.prod_pos ?_)) (Finset.prod_pos ?_)⟩
  · intro j hj
    rcases (Finset.mem_erase.mp hj).1.lt_or_gt with h | h
    · exact hleft j h
    · have hij := hsep i j h
      exact div_pos_of_neg_of_neg (sub_neg.mpr hij) (sub_neg.mpr (hij.trans (hab j)))
  · intro j hj
    exact hleft j (Finset.mem_filter.mp hj).2
  · intro j hj
    have hij := hsep i j (Finset.mem_filter.mp hj).2
    exact div_pos (sub_pos.mpr (hij.trans (hab j))) (sub_pos.mpr hij)
  · intro j hj
    have hji := hsep j i (Finset.mem_filter.mp hj).2
    exact div_pos (sub_pos.mpr ((hab j).trans hji)) (sub_pos.mpr hji)
  · intro j hj
    have hij := (hab i).trans (hsep i j (Finset.mem_filter.mp hj).2)
    exact div_pos (sub_pos.mpr (hij.trans (hab j))) (sub_pos.mpr hij)
