import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.CRTPattern

/-! Uniform cost of the exceptional differences of up to thirty-two roots. -/

noncomputable section
namespace ShortAP.CRT
open Filter Finset
open scoped BigOperators Classical

variable {X B : ℕ} {η ε : ℝ} {ν : ℤ → ℝ} {E : Finset ℤ}
variable {ι κ ρ : Type}

def badProb (P : ℤ → ℤ → Prop) (E : Finset ℤ) : ℝ :=
  𝔼 n ∈ E, 𝔼 m ∈ E, if P n m then (0:ℝ) else 1

theorem badProb_le_sum [Fintype ι] (P : ι → ℤ → ℤ → Prop) :
    badProb (fun n m => ∀ i, P i n m) E ≤ ∑ i, badProb (P i) E := by
  simp only [badProb,← expect_sum_comm]
  refine expect_le_expect fun n _ => expect_le_expect fun m _ => ?_
  have h0 (i : ι) (_ : i ∈ univ) : (0:ℝ) ≤ if P i n m then 0 else 1 := by
    split <;> norm_num
  split
  · exact sum_nonneg h0
  next h =>
    push Not at h
    obtain ⟨i,hi⟩ := h
    exact le_trans (le_of_eq (ite_eq_right hi).symm) (single_le_sum h0 (mem_univ i))

theorem union_bound [Fintype ι] (hi : Fintype.card ι ≤ 32) (P : ι → ι → ℤ → ℤ → Prop)
    (hp : ∀ i j, badProb (P i j) E ≤ 1 / (L X:ℝ)^100) :
    badProb (fun n m => ∀ i j, P i j n m) E ≤ 32^2 * (1 / (L X:ℝ)^100) := by
  refine (badProb_le_sum (fun i n m => ∀ j, P i j n m)).trans ?_
  apply (sum_le_sum fun i _ => (badProb_le_sum (P i)).trans
    (sum_le_sum fun j _ => hp i j)).trans
  rw [sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul,← mul_assoc,← sq]
  gcongr
  exact_mod_cast hi

theorem prob_good {P : ℤ → ℤ → Prop} (h : ∀ n m, P n m) :
    badProb P E ≤ 1 / (L X:ℝ)^100 := by
  simp only [badProb,h,ite_true,expect_const_zero]
  positivity

theorem Stage.shift_gap (st : Stage X B η ε ν) (he : Wide X B E) (F : ℤ → ℤ → ℤ)
    (hF : ∀ n ∈ E, ∀ m ∈ E, |F n m| ≤ 100*(X:ℤ))
    (hf : (∀ n ∈ E, Set.InjOn (F n) (E : Set ℤ)) ∨
      (∀ m ∈ E, Set.InjOn (fun n => F n m) (E : Set ℤ))) :
    badProb (fun n m => EulerGood X η (F n m)) E ≤ 1 / (L X:ℝ)^100 := by
  rcases hf with hf|hf
  · exact st.tails E E he.many F hf hF
  · rw [badProb,expect_comm]
    exact st.tails E E he.many (fun m n => F n m) hf fun m hm n hn => hF n hn m hm

namespace Pattern

def roots (p : Pattern ι) (q : Pattern κ) (r : Pattern ρ) (n m : ℤ) :
    ι ⊕ κ ⊕ ρ → ℤ :=
  Sum.elim (fun i => -p.a i) (Sum.elim (fun i => n+q.a i) (fun i => m+r.a i))

theorem roots_size {p : Pattern ι} {q : Pattern κ} {r : Pattern ρ}
    (hp : p.Good X η) (hq : q.Good X η) (hr : r.Good X η)
    (he : Wide X B E) {n m : ℤ} (hn : n ∈ E) (hm : m ∈ E) (i : ι ⊕ κ ⊕ ρ) :
    |roots p q r n m i| ≤ 8*(X:ℤ) := by
  rcases i with i|i|i
  · simp [roots, abs_neg]
    linarith [hp.size i]
  · exact (abs_add_le _ _).trans (by linarith [he.sub n hn,hq.size i])
  · exact (abs_add_le _ _).trans (by linarith [he.sub m hm,hr.size i])

theorem roots_prob (st : Stage X B η ε ν) (he : Wide X B E)
    {p : Pattern ι} {q : Pattern κ} {r : Pattern ρ}
    (hp : p.Good X η) (hq : q.Good X η) (hr : r.Good X η)
    (i j : ι ⊕ κ ⊕ ρ) :
    badProb (fun n m => i ≠ j → EulerGood X η
      (roots p q r n m i - roots p q r n m j)) E ≤ 1 / (L X:ℝ)^100 := by
  by_cases hij : i = j
  · exact prob_good fun _ _ h => (h hij).elim
  simp only [Ne,hij,not_false_eq_true,true_implies]
  have hF (n : ℤ) (hn : n ∈ E) (m : ℤ) (hm : m ∈ E) :
      |roots p q r n m i - roots p q r n m j| ≤ 100*(X:ℤ) := by
    refine (abs_sub _ _).trans ?_
    linarith [roots_size hp hq hr he hn hm i,roots_size hp hq hr he hn hm j]
  rcases i with i|i|i <;> rcases j with j|j|j
  · exact prob_good fun _ _ => by
      simpa only [roots, Sum.elim_inl, neg_sub_neg] using
        hp.diff j i (fun h => hij (by rw [h]))
  · refine st.shift_gap he _ hF (.inr ?_)
    intro m _ n _ n' _ h
    simp only [roots,Sum.elim_inl,Sum.elim_inr] at h
    omega
  · refine st.shift_gap he _ hF (.inl ?_)
    intro n _ m _ m' _ h
    simp only [roots,Sum.elim_inl,Sum.elim_inr] at h
    omega
  · refine st.shift_gap he _ hF (.inr ?_)
    intro m _ n _ n' _ h
    simp only [roots,Sum.elim_inl,Sum.elim_inr] at h
    omega
  · exact prob_good fun _ _ => by
      simpa only [roots,Sum.elim_inl,Sum.elim_inr,add_sub_add_left_eq_sub] using
        hq.diff i j (fun h => hij (by rw [h]))
  · refine st.shift_gap he _ hF (.inl ?_)
    intro n _ m _ m' _ h
    simp only [roots,Sum.elim_inl,Sum.elim_inr] at h
    omega
  · refine st.shift_gap he _ hF (.inl ?_)
    intro n _ m _ m' _ h
    simp only [roots,Sum.elim_inl,Sum.elim_inr] at h
    omega
  · refine st.shift_gap he _ hF (.inl ?_)
    intro n _ m _ m' _ h
    simp only [roots,Sum.elim_inl,Sum.elim_inr] at h
    omega
  · exact prob_good fun _ _ => by
      simpa only [roots,Sum.elim_inl,Sum.elim_inr,add_sub_add_left_eq_sub] using
        hr.diff i j (fun h => hij (by rw [h]))

end Pattern
end ShortAP.CRT
