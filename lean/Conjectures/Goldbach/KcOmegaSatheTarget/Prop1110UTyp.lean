import Mathlib
import Conjectures.Goldbach.KcOmegaChainPattern
import Conjectures.Goldbach.KcOmegaSatheTarget.Prop1110

/-!
# Case (1) of Section 11.9: the weight equals `1` at good integers (KOD)

If `e` hits index blocks `[a_i, b_i]` (`i < k`) separated by gaps of at least `3`, then `e` is
typical (Step 0 of the proof of Proposition 11.10). If moreover `Ω(e) = r`, `(e, N) = 1`, `e` is
not divisible by the square of a mark, and `q > N^λ` is a prime with `q ≥ P⁺(e)`, then
`W(e q) = 1` (Lemma 11.9 with Lemma 2.3(ii), via `KcOmegaChainPattern`).
-/

namespace KcSatheTarget

namespace U1110

namespace KOD

noncomputable section

open Finset
open scoped Classical

/-- the indices hit by `n` -/
def Hn (lam0 : ℝ) (N B n : ℕ) : Finset ℕ :=
  (Finset.Icc 1 B).filter (fun i => 1 ≤ omegaI lam0 N i n)

/-- the greedy indices `g_1(n) < g_2(n) < ...` (shifted to start at `0`) -/
def gr (lam0 : ℝ) (N B n : ℕ) (t : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) (sInf {h : ℕ | h ∈ Hn lam0 N B n})
    (fun _ gt => sInf {h : ℕ | h ∈ Hn lam0 N B n ∧ gt + 3 ≤ h}) t

lemma gr_zero (lam0 : ℝ) (N B n : ℕ) : gr lam0 N B n 0 = sInf {h : ℕ | h ∈ Hn lam0 N B n} := rfl

lemma gr_succ (lam0 : ℝ) (N B n t : ℕ) :
    gr lam0 N B n (t + 1) = sInf {h : ℕ | h ∈ Hn lam0 N B n ∧ gr lam0 N B n t + 3 ≤ h} := rfl

lemma zero_not_mem_Hn (lam0 : ℝ) (N B n : ℕ) : 0 ∉ Hn lam0 N B n := by
  intro h
  have := Finset.mem_Icc.mp (Finset.mem_filter.mp h).1
  omega

lemma gr_step (lam0 : ℝ) (N B n t : ℕ) (hmem : gr lam0 N B n (t + 1) ∈ Hn lam0 N B n) :
    gr lam0 N B n t + 3 ≤ gr lam0 N B n (t + 1) := by
  let S : Set ℕ := {h : ℕ | h ∈ Hn lam0 N B n ∧ gr lam0 N B n t + 3 ≤ h}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hz : gr lam0 N B n (t + 1) = 0 := by
      rw [gr_succ]
      change sInf S = 0
      rw [hemp, Nat.sInf_empty]
    rw [hz] at hmem
    exact zero_not_mem_Hn lam0 N B n hmem
  have h := Nat.sInf_mem hne
  rw [gr_succ]
  exact h.2

/-- Step 0: hitting `k` index blocks separated by gaps `≥ 3` makes `n` typical. -/
lemma typical_of_blocks (lam0 : ℝ) (N B n k : ℕ) (a b : ℕ → ℕ)
    (hgap : ∀ i, i + 1 < k → b i + 3 ≤ a (i + 1))
    (hhit : ∀ i, i < k → ∃ h ∈ Hn lam0 N B n, a i ≤ h ∧ h ≤ b i) :
    ∀ i, i < k → gr lam0 N B n i ∈ Hn lam0 N B n ∧ gr lam0 N B n i ≤ b i := by
  intro i
  induction i with
  | zero =>
    intro hk
    obtain ⟨h, hh, _, hhb⟩ := hhit 0 hk
    have hne : ({h : ℕ | h ∈ Hn lam0 N B n} : Set ℕ).Nonempty := ⟨h, hh⟩
    refine ⟨?_, ?_⟩
    · rw [gr_zero]; exact Nat.sInf_mem hne
    · rw [gr_zero]; exact le_trans (Nat.sInf_le hh) hhb
  | succ i ih =>
    intro hk
    obtain ⟨_, hib⟩ := ih (by omega)
    obtain ⟨h, hh, hah, hhb⟩ := hhit (i + 1) hk
    have hg := hgap i hk
    have hmemS : h ∈ ({h : ℕ | h ∈ Hn lam0 N B n ∧ gr lam0 N B n i + 3 ≤ h} : Set ℕ) :=
      ⟨hh, by omega⟩
    refine ⟨?_, ?_⟩
    · rw [gr_succ]; exact (Nat.sInf_mem ⟨h, hmemS⟩).1
    · rw [gr_succ]; exact le_trans (Nat.sInf_le hmemS) hhb

lemma gr_add (lam0 : ℝ) (N B n k : ℕ)
    (hall : ∀ i ∈ Finset.range k, gr lam0 N B n i ∈ Hn lam0 N B n) :
    ∀ d i, i + d < k → gr lam0 N B n i + 3 * d ≤ gr lam0 N B n (i + d) := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hid
    have h1 := ih i (by omega)
    have hmem := hall (i + d + 1) (Finset.mem_range.mpr (by omega))
    have h2 := gr_step lam0 N B n (i + d) hmem
    rw [show i + (d + 1) = i + d + 1 by ring]
    omega

/-- the pattern of a typical integer is a chain -/
lemma pattern_mem_chains (lam0 : ℝ) (N B n k : ℕ)
    (hall : ∀ i ∈ Finset.range k, gr lam0 N B n i ∈ Hn lam0 N B n) :
    (Finset.range k).image (gr lam0 N B n) ∈ chains k B := by
  have hmono : ∀ i j, i < j → j < k → gr lam0 N B n i + 3 ≤ gr lam0 N B n j := by
    intro i j hij hjk
    have h := gr_add lam0 N B n k hall (j - i) i (by omega)
    rw [show i + (j - i) = j by omega] at h
    omega
  have hinj : Set.InjOn (gr lam0 N B n) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hmono i j h hj; omega
    · have := hmono j i h hi; omega
  unfold chains
  rw [Finset.mem_filter, Finset.mem_powersetCard]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp (hall i hi)).1
  · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  · intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rcases lt_trichotomy i j with h | h | h
    · have := hmono i j h hj'; right; omega
    · exact absurd (by rw [h]) hxy
    · have := hmono j i h hi'; left; omega

/-- the indicator of the typical integers with pattern `J` -/
def PhiU (lam0 : ℝ) (N B k : ℕ) (J : Finset ℕ) (n : ℕ) : ℕ :=
  if (∀ i ∈ Finset.range k, gr lam0 N B n i ∈ Hn lam0 N B n) ∧
      (Finset.range k).image (gr lam0 N B n) = J then 1 else 0

lemma sum_PhiU (lam0 : ℝ) (N B n k : ℕ)
    (hall : ∀ i ∈ Finset.range k, gr lam0 N B n i ∈ Hn lam0 N B n) :
    (∑ J ∈ chains k B, (PhiU lam0 N B k J n : ℝ)) = 1 := by
  have h : ∀ J ∈ chains k B, (PhiU lam0 N B k J n : ℝ) =
      if (Finset.range k).image (gr lam0 N B n) = J then 1 else 0 := by
    intro J _
    unfold PhiU
    by_cases hJ : (Finset.range k).image (gr lam0 N B n) = J
    · rw [if_pos ⟨hall, hJ⟩, if_pos hJ]; norm_num
    · rw [if_neg (fun h => hJ h.2), if_neg hJ]; norm_num
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq, if_pos (pattern_mem_chains lam0 N B n k hall)]

/-! ## The largest prime factor of `c q` -/

lemma Pplus_mul_prime {c q : ℕ} (hc : c ≠ 0) (hq : q.Prime) (hcq : ∀ p ∈ c.primeFactors, p ≤ q) :
    Pplus (c * q) = q := by
  have hmem : q ∈ (c * q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hq, dvd_mul_left q c, mul_ne_zero hc hq.ne_zero⟩
  have hne : (c * q).primeFactors.Nonempty := ⟨q, hmem⟩
  unfold Pplus
  rw [dif_pos hne]
  apply le_antisymm
  · apply Finset.max'_le
    intro p hp
    rw [Nat.primeFactors_mul hc hq.ne_zero, Finset.mem_union] at hp
    rcases hp with hp | hp
    · exact hcq p hp
    · rw [Nat.Prime.primeFactors hq, Finset.mem_singleton] at hp; omega
  · exact Finset.le_max' _ _ hmem

lemma cardFactors_prod_primes' {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ)
    (h : ∀ i ∈ s, (f i).Prime) : ArithmeticFunction.cardFactors (∏ i ∈ s, f i) = s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    have hpa := h a (Finset.mem_insert_self a t)
    have hne : (∏ i ∈ t, f i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i hi => (h i (Finset.mem_insert_of_mem hi)).ne_zero
    rw [Finset.prod_insert ha, ArithmeticFunction.cardFactors_mul hpa.ne_zero hne,
      ArithmeticFunction.cardFactors_apply_prime hpa,
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)), Finset.card_insert_of_notMem ha]
    ring

/-- the elements of `A_J`: products of one mark from each interval of `J` -/
lemma AJ_spec (lam0 : ℝ) (N k B : ℕ) (J : Finset ℕ) (hJ : J ∈ chains k B) (a : ℕ)
    (ha : a ∈ AJ lam0 N J) :
    a ≠ 0 ∧ ArithmeticFunction.cardFactors a = k ∧
      ∀ p, p.Prime → p ∣ a → ∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ markP lam0 N i := by
  unfold chains at hJ
  rw [Finset.mem_filter, Finset.mem_powersetCard] at hJ
  obtain ⟨⟨hJsub, hJcard⟩, _⟩ := hJ
  unfold AJ at ha
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp ha
  have hfm : ∀ j : J, f j ∈ markP lam0 N j := fun j => Fintype.mem_piFinset.mp hf j
  have hfp : ∀ j : J, (f j).Prime := fun j => (Finset.mem_filter.mp (hfm j)).2.1
  refine ⟨?_, ?_, ?_⟩
  · exact Finset.prod_ne_zero_iff.mpr fun j _ => (hfp j).ne_zero
  · rw [cardFactors_prod_primes' Finset.univ f (fun j _ => hfp j), Finset.card_univ,
      Fintype.card_coe, hJcard]
  · intro p hp hpa
    obtain ⟨j, _, hpj⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hpa
    have hpeq : p = f j := (Nat.prime_dvd_prime_iff_eq hp (hfp j)).mp hpj
    have hjB := Finset.mem_Icc.mp (hJsub j.2)
    exact ⟨j, hjB.1, hjB.2, hpeq ▸ hfm j⟩

lemma mark_le (lam0 : ℝ) (hlam0 : 0 ≤ lam0) (N B i p : ℕ) (hiB : i ≤ B)
    (hp : p ∈ markP lam0 N i) : (p : ℝ) ≤ Real.exp (((2:ℕ)^B : ℝ) * lam0) := by
  have h1 : (p : ℝ) ≤ Real.exp (((2:ℕ)^i : ℝ) * lam0) := (Finset.mem_filter.mp hp).2.2.2.1
  refine le_trans h1 (Real.exp_le_exp.mpr ?_)
  have : (((2:ℕ)^i : ℕ) : ℝ) ≤ (((2:ℕ)^B : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_le_pow_right (by norm_num) hiB
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast this) hlam0

/-- Case (1): the weight equals `1`. -/
theorem Wfun_eq_one (flat : Bool) (lam lam0 : ℝ) (N B k r e q : ℕ)
    (hN : N ≠ 0) (hlam0 : 1 ≤ lam0) (hk : 1 ≤ k) (hkB : k ≤ B)
    (hmark : Real.exp (((2:ℕ)^B : ℝ) * lam0) < (N : ℝ) ^ lam)
    (hq : q.Prime) (hqN : (N : ℝ) ^ lam < (q : ℝ))
    (he : e ≠ 0) (heq : ∀ p ∈ e.primeFactors, p ≤ q)
    (hΩ : ArithmeticFunction.cardFactors e = r) (hcop : Nat.Coprime e N)
    (hsq : flat = true → Squarefree e)
    (hns : ∀ p : ℕ, (∃ i, 1 ≤ i ∧ i ≤ B ∧ p ∈ markP lam0 N i) → ¬ p ^ 2 ∣ e)
    (htyp : ∀ i ∈ Finset.range k, gr lam0 N B e i ∈ Hn lam0 N B e) :
    Wfun flat lam lam0 N B k r (e * q) = 1 := by
  have hcp := (Conjectures.Goldbach.KcOmegaChainPattern (N : ℤ) lam0 B k
    (by exact_mod_cast hN) hlam0 hk hkB) e (Nat.one_le_iff_ne_zero.mpr he)
  have hlam0' : 0 ≤ lam0 := by linarith
  -- for each chain, the inner sum is `Φ_J(e)`
  have hinner : ∀ J ∈ chains k B,
      (∑ a ∈ (AJ lam0 N J).filter (fun a => a ∣ e * q),
          cLam lam N (cStar flat lam0 N B k r J) (e * q / a)) = (PhiU lam0 N B k J e : ℝ) := by
    intro J hJ
    have h2 : (∑ a ∈ (AJ lam0 N J).filter (fun a => a ∣ e), gJ lam0 N B J (e / a)) =
        (PhiU lam0 N B k J e : ℝ) := (hcp.2.1 J hJ).2.2 hns
    rw [← h2]
    have hfilt : (AJ lam0 N J).filter (fun a => a ∣ e * q) = (AJ lam0 N J).filter (fun a => a ∣ e) := by
      apply Finset.filter_congr
      intro a ha
      obtain ⟨_, _, hpa⟩ := AJ_spec lam0 N k B J hJ a ha
      have hcopq : Nat.Coprime a q := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hq]
        intro hqa
        obtain ⟨i, _, hiB, hmi⟩ := hpa q hq hqa
        have := mark_le lam0 hlam0' N B i q hiB hmi
        linarith
      exact ⟨fun h => hcopq.dvd_of_dvd_mul_right h, fun h => Dvd.dvd.mul_right h q⟩
    rw [hfilt]
    refine Finset.sum_congr rfl fun a ha => ?_
    obtain ⟨haJ, hae⟩ := Finset.mem_filter.mp ha
    obtain ⟨ha0, haΩ, _⟩ := AJ_spec lam0 N k B J hJ a haJ
    obtain ⟨c, rfl⟩ := hae
    have hc0 : c ≠ 0 := by rintro rfl; simp at he
    have hdiv1 : a * c * q / a = c * q := by
      rw [mul_assoc]; exact Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)
    have hdiv2 : a * c / a = c := Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha0)
    rw [hdiv1, hdiv2]
    have hcq : ∀ p ∈ c.primeFactors, p ≤ q := by
      intro p hp
      apply heq p
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        Dvd.dvd.mul_left (Nat.dvd_of_mem_primeFactors hp) a, he⟩
    have hPp := Pplus_mul_prime hc0 hq hcq
    unfold cLam
    rw [hPp, if_pos hqN, Nat.mul_div_cancel _ hq.pos]
    unfold cStar
    have hΩc : ArithmeticFunction.cardFactors c + k = r := by
      rw [← hΩ, ArithmeticFunction.cardFactors_mul ha0 hc0, haΩ]; ring
    have hcopc : Nat.Coprime c N := Nat.Coprime.coprime_dvd_left (dvd_mul_left c a) hcop
    rw [if_pos ⟨hΩc, hcopc⟩]
    cases flat
    · simp
    · have hsqc : Squarefree c := (hsq rfl).of_mul_right
      simp [hsqc]
  unfold Wfun
  rw [Finset.sum_congr rfl hinner]
  exact sum_PhiU lam0 N B e k htyp

end

end KOD

end U1110

end KcSatheTarget
