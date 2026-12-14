import Conjectures.Goldbach.KcOmegaNestedSieveBound.Definitions
import Conjectures.Goldbach.KcOmegaNestedSieveBound.BetaTail

namespace KcNestedSieve

open Finset
open scoped BigOperators Classical

noncomputable section

def degree {α : Type*} [Fintype α] (n : α → ℕ) : ℕ := ∑ i, n i

lemma WindowHyp.increment_nonneg {b : ℤ} {K : ℕ} {x C : ℝ}
    {W Wp : ℕ → Finset ℕ} {v : ℕ → ℝ} (h : WindowHyp b K x C W Wp v)
    (i : Box K) : 0 ≤ increment v i := by
  have hi := mem_Icc.mp i.property
  unfold increment
  split_ifs with h7
  · exact h.nonneg 7 (mem_Icc.mpr ⟨le_rfl, by omega⟩)
  · have hmem : (i : ℕ) - 1 ∈ Icc 7 (K - 1) := mem_Icc.mpr ⟨by omega, by omega⟩
    have hle := h.mono_v _ hmem
    rwa [show (i : ℕ) - 1 + 1 = i by omega, ← sub_nonneg] at hle

lemma sum_increment_Icc (v : ℕ → ℝ) {K : ℕ} (hK : 7 ≤ K) :
    (∑ k ∈ Icc 7 K, increment v k) = v K := by
  induction K, hK using Nat.le_induction with
  | base => simp [increment]
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, increment, if_neg (by omega),
      show k + 1 - 1 = k by omega]
    ring

lemma sum_increment {K : ℕ} (hK : 7 ≤ K) (v : ℕ → ℝ) :
    (∑ i : Box K, increment v i) = v K := by
  change (∑ i ∈ (Icc 7 K).attach, increment v (i : ℕ)) = v K
  rw [Finset.sum_attach, sum_increment_Icc v hK]

lemma prob_nonneg {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {t : ℝ} (ht : t ≤ 1) (m : ℕ) (n : ι → ℕ) :
    0 ≤ (m.factorial : ℝ) / ((∏ i, ((n i).factorial : ℝ)) *
      ((m - degree n).factorial : ℝ)) * (∏ i, w i ^ n i) * (1 - t) ^ (m - degree n) := by
  have h : 0 ≤ 1 - t := sub_nonneg.mpr ht
  exact mul_nonneg (mul_nonneg (by positivity)
    (prod_nonneg fun i _ => pow_nonneg (hw i) _)) (pow_nonneg h _)

lemma probabilityTerm_nonneg {m K : ℕ} {v : ℕ → ℝ}
    (hv : ∀ i : Box K, 0 ≤ increment v i) (ht : v K ≤ 1) (n : Box K → ℕ) :
    0 ≤ probabilityTerm m v n :=
  prob_nonneg (ι := Box K) hv ht m n

lemma sum_segment {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℝ) (s : ℕ) :
    (∑ n ∈ piAntidiag (univ : Finset α) s,
      (s.factorial : ℝ) / (∏ i, ((n i).factorial : ℝ)) * ∏ i, v i ^ n i) =
    (∑ i, v i) ^ s := by
  rw [Finset.sum_pow_eq_sum_piAntidiag (univ : Finset α) v s]
  apply sum_congr rfl
  intro n hn
  have hspec := Nat.multinomial_spec (s := (univ : Finset α)) (f := n)
  rw [(mem_piAntidiag.mp hn).1] at hspec
  have hcast : (∏ i, ((n i).factorial : ℝ)) *
        (Nat.multinomial (univ : Finset α) n : ℝ) = (s.factorial : ℝ) := by
    exact_mod_cast hspec
  have hprod : (∏ i, ((n i).factorial : ℝ)) ≠ 0 := by positivity
  rw [← hcast, mul_comm (∏ i, ((n i).factorial : ℝ)), mul_div_cancel_right₀ _ hprod]

lemma boxes_fiber {m K s : ℕ} (hsm : s ≤ m) :
    (boxes m K).filter (fun n => degree n = s) = piAntidiag (univ : Finset (Box K)) s := by
  ext n
  simp only [mem_filter, mem_piAntidiag, mem_univ, implies_true, and_true]
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  rw [boxes, Fintype.mem_piFinset]
  intro i
  change degree n = s at h
  have hn : n i ≤ degree n := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact mem_range.mpr (by omega)

lemma prob_layer {m K s : ℕ} (hsm : s ≤ m) (v : ℕ → ℝ)
    (ht : (∑ i : Box K, increment v i) = v K) :
    (∑ n ∈ (boxes m K).filter (fun n => degree n = s), probabilityTerm m v n) =
      (m.choose s : ℝ) * (v K) ^ s * (1 - v K) ^ (m - s) := by
  rw [boxes_fiber hsm]
  have hfac : (m.choose s : ℝ) * (s.factorial : ℝ) * ((m - s).factorial : ℝ) =
      (m.factorial : ℝ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hsm
  calc
    (∑ n ∈ piAntidiag (univ : Finset (Box K)) s, probabilityTerm m v n) =
        ∑ n ∈ piAntidiag (univ : Finset (Box K)) s,
          (m.choose s : ℝ) *
            ((s.factorial : ℝ) / (∏ i : Box K, ((n i).factorial : ℝ)) *
              ∏ i : Box K, increment v i ^ n i) * (1 - v K) ^ (m - s) := by
      refine sum_congr rfl fun n hn => ?_
      unfold probabilityTerm
      rw [(mem_piAntidiag.mp hn).1, ← hfac]
      have hp : (∏ i : Box K, ((n i).factorial : ℝ)) ≠ 0 := by positivity
      have hf : ((m - s).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    _ = _ := by rw [← sum_mul, ← mul_sum, sum_segment (fun i : Box K => increment v i), ht]

lemma prob_total (m K : ℕ) (v : ℕ → ℝ)
    (ht : (∑ i : Box K, increment v i) = v K) :
    (∑ n ∈ (boxes m K).filter (fun n => degree n ≤ m), probabilityTerm m v n) = 1 := by
  have hsplit := sum_fiberwise_of_maps_to (s := (boxes m K).filter (fun n => degree n ≤ m))
    (t := range (m + 1)) (g := degree)
    (fun n hn => mem_range.mpr (by have := (mem_filter.mp hn).2; omega)) (probabilityTerm m v)
  rw [← hsplit]
  calc
    _ = ∑ s ∈ range (m + 1), (m.choose s : ℝ) * (v K) ^ s * (1 - v K) ^ (m - s) := by
      refine sum_congr rfl fun s hs => ?_
      have hs' : s ≤ m := by have := mem_range.mp hs; omega
      rw [← prob_layer hs' v ht]
      apply sum_congr _ (fun _ _ => rfl)
      ext n
      simp only [mem_filter]
      grind
    _ = 1 := by
      have h := add_pow (v K) (1 - v K) m
      rw [show v K + (1 - v K) = 1 by ring, one_pow] at h
      exact (sum_congr rfl (fun s _ => by ring)).trans h.symm

lemma trueBeta_complement (m K : ℕ) (v : ℕ → ℝ)
    (ht : (∑ i : Box K, increment v i) = v K) :
    1 - trueBeta m K v =
      ∑ n ∈ (boxes m K).filter (fun n => degree n ≤ m ∧ ¬ crosses n),
        probabilityTerm m v n := by
  rw [← prob_total m K v ht, trueBeta, sum_filter, sum_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  change ((if degree n ≤ m then probabilityTerm m v n else 0) -
    (if crosses n ∧ degree n ≤ m then probabilityTerm m v n else 0)) = _
  by_cases hc : crosses n <;> by_cases hs : degree n ≤ m <;> simp [hc, hs]

lemma trueBeta_le_one {m K : ℕ} {v : ℕ → ℝ} (ht : (∑ i : Box K, increment v i) = v K)
    (hn : ∀ i : Box K, 0 ≤ increment v i) (hv : v K ≤ 1) : trueBeta m K v ≤ 1 := by
  apply sub_nonneg.mp
  rw [trueBeta_complement m K v ht]
  exact sum_nonneg fun n _ => probabilityTerm_nonneg hn hv n

lemma no_cross_short {K : ℕ} {n : Box K → ℕ} (hn : degree n ≤ 6) : ¬ crosses n := by
  rintro ⟨k, hk⟩
  have hk7 := (mem_Icc.mp k.property).1
  have hsum : (∑ i : Box K, if (i : ℕ) ≤ k then n i else 0) ≤ degree n := by
    exact sum_le_sum fun i _ => by split_ifs <;> omega
  omega

lemma overflow_degree {m K : ℕ} {n : Box K → ℕ} (hn : n ∈ boxes m K)
    (hcross : crosses n) (hdeg : m < degree n) : max 8 (m + 1) ≤ degree n := by
  rw [max_le_iff]
  refine ⟨?_, by omega⟩
  by_contra h
  have hsum : degree n ≤ 7 := by omega
  obtain ⟨k, hk⟩ := hcross
  have hk7 := (mem_Icc.mp k.property).1
  have hle : (∑ i : Box K, if (i : ℕ) ≤ k then n i else 0) ≤ degree n := by
    exact sum_le_sum fun i _ => by split_ifs <;> omega
  have hk_eq : (k : ℕ) = 7 := by omega
  have hsingle : (∑ i : Box K, if (i : ℕ) ≤ k then n i else 0) = n k := by
    rw [sum_eq_single k]
    · simp
    · intro i _ hi
      have hi7 := (mem_Icc.mp i.property).1
      have : ¬ (i : ℕ) ≤ (k : ℕ) := by
        intro hle
        apply hi
        exact Subtype.ext (by omega)
      simp [this]
    · simp
  have hcap := mem_range.mp ((Fintype.mem_piFinset.mp hn) k)
  omega

lemma prob_complement_lower (m K : ℕ) (v : ℕ → ℝ) (hm : 7 ≤ m)
    (hv : ∀ i : Box K, 0 ≤ increment v i) (ht0 : 0 ≤ v K) (ht1 : v K ≤ 1 / 2)
    (ht : (∑ i : Box K, increment v i) = v K) :
    127 * v K ^ m ≤ 1 - trueBeta m K v := by
  have hn (n : Box K → ℕ) : 0 ≤ probabilityTerm m v n :=
    probabilityTerm_nonneg hv (by linarith) _
  rw [trueBeta_complement m K v ht]
  have hlayers : (∑ s ∈ range 7, (m.choose s : ℝ) * v K ^ s * (1 - v K) ^ (m - s)) =
      ∑ n ∈ (boxes m K).filter (fun n => degree n < 7), probabilityTerm m v n := by
    rw [← sum_fiberwise_of_maps_to (s := (boxes m K).filter (fun n => degree n < 7))
      (t := range 7) (g := degree) (fun n hn => mem_range.mpr (mem_filter.mp hn).2)]
    refine sum_congr rfl fun s hs => ?_
    have hs' := mem_range.mp hs
    rw [← prob_layer (show s ≤ m by omega) v ht]
    apply sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [mem_filter]
    grind
  calc
    127 * v K ^ m =
        ∑ s ∈ range 7, (Nat.choose 7 s : ℝ) * v K ^ m := by
      rw [← sum_mul]
      norm_num [Finset.sum_range_succ, Nat.choose]
    _ ≤ ∑ s ∈ range 7, (m.choose s : ℝ) * v K ^ s * (1 - v K) ^ (m - s) := by
      refine sum_le_sum fun s hs => ?_
      have hs₀ := mem_range.mp hs
      have hc : (Nat.choose 7 s : ℝ) ≤ (m.choose s : ℝ) := by
        exact_mod_cast Nat.choose_le_choose s hm
      have hp : v K ^ m ≤ v K ^ s * (1 - v K) ^ (m - s) := by
        conv_lhs => rw [← Nat.add_sub_of_le (show s ≤ m by omega), pow_add]
        gcongr
        linarith
      exact (mul_le_mul hc hp (pow_nonneg ht0 _) (Nat.cast_nonneg _)).trans_eq (mul_assoc _ _ _).symm
    _ = _ := hlayers
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => hn n
      intro n h
      have hd := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨(mem_filter.mp h).1, by omega, no_cross_short (by omega)⟩

lemma overflow_layer_bound {m K s : ℕ} (hs : m < s) (v : ℕ → ℝ)
    (hv : ∀ i : Box K, 0 ≤ increment v i) (ht : (∑ i : Box K, increment v i) = v K)
    (A : Finset (Box K → ℕ)) (hA : ∀ n ∈ A, degree n = s) :
    (∑ n ∈ A, probabilityTerm m v n) ≤ factorialTerm m (v K) s := by
  have hsub : A ⊆ piAntidiag (univ : Finset (Box K)) s := by
    intro n hn
    exact mem_piAntidiag.mpr ⟨hA n hn, fun _ _ => mem_univ _⟩
  calc
    (∑ n ∈ A, probabilityTerm m v n) ≤
        ∑ n ∈ piAntidiag (univ : Finset (Box K)) s,
          (m.factorial : ℝ) / (∏ i : Box K, ((n i).factorial : ℝ)) *
            ∏ i : Box K, increment v i ^ n i := by
      calc
        _ = ∑ n ∈ A, (m.factorial : ℝ) / (∏ i : Box K, ((n i).factorial : ℝ)) *
            ∏ i : Box K, increment v i ^ n i := by
          refine sum_congr rfl fun n hn => ?_
          have hzero : m - (∑ i, n i) = 0 := by
            change m - degree n = 0
            rw [hA n hn, Nat.sub_eq_zero_of_le hs.le]
          unfold probabilityTerm
          rw [hzero]
          simp only [Nat.factorial_zero, Nat.cast_one, mul_one, pow_zero]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => by
          exact mul_nonneg (by positivity) (prod_nonneg fun i _ => pow_nonneg (hv i) _)
    _ = factorialTerm m (v K) s := by
      rw [factorialTerm, ← ht, ← sum_segment (fun i : Box K => increment v i) s, mul_sum]
      refine sum_congr rfl fun n _ => ?_
      have hs' : (s.factorial : ℝ) ≠ 0 := by positivity
      have hp : (∏ i : Box K, ((n i).factorial : ℝ)) ≠ 0 := by positivity
      field_simp

lemma beta_overflow_bound (m K : ℕ) (v : ℕ → ℝ)
    (hv : ∀ i : Box K, 0 ≤ increment v i) (ht : (∑ i : Box K, increment v i) = v K) :
    beta m K v - trueBeta m K v ≤
      ∑ k ∈ range (Fintype.card (Box K) * m + 1),
        factorialTerm m (v K) (max 8 (m + 1) + k) := by
  let A := (boxes m K).filter (fun n => crosses n ∧ m < degree n)
  have hA : beta m K v - trueBeta m K v = ∑ n ∈ A, probabilityTerm m v n := by
    unfold beta trueBeta A
    rw [← sum_sub_distrib, sum_filter]
    refine sum_congr rfl fun n _ => ?_
    change ((if crosses n then probabilityTerm m v n else 0) -
      (if crosses n ∧ degree n ≤ m then probabilityTerm m v n else 0)) =
      (if crosses n ∧ m < degree n then probabilityTerm m v n else 0)
    by_cases hc : crosses n
    · by_cases hs : degree n ≤ m
      · simp only [hc, hs, not_lt_of_ge hs, true_and, ite_true, ite_false, sub_self]
      · simp only [hc, hs, Nat.lt_of_not_ge hs, true_and, ite_true, ite_false, sub_zero]
    · simp only [hc, false_and, ite_false, sub_zero]
  let l := max 8 (m + 1)
  have hlo (n : Box K → ℕ) (hn : n ∈ A) : l ≤ degree n :=
    overflow_degree (mem_filter.mp hn).1 (mem_filter.mp hn).2.1 (mem_filter.mp hn).2.2
  have hmaps : ∀ n ∈ A, degree n - l ∈ range (Fintype.card (Box K) * m + 1) := by
    intro n hn
    have hbox : n ∈ boxes m K := (mem_filter.mp hn).1
    have hupper : degree n ≤ Fintype.card (Box K) * m := by
      calc
        degree n ≤ ∑ _i : Box K, m := by
          exact sum_le_sum fun i _ => by
            have hi := mem_range.mp ((Fintype.mem_piFinset.mp hbox) i)
            omega
        _ = _ := by simp
    exact mem_range.mpr (by omega)
  rw [hA, ← sum_fiberwise_of_maps_to hmaps (probabilityTerm m v)]
  refine sum_le_sum fun k _ => overflow_layer_bound (s := l + k) (by dsimp [l]; omega) v hv ht _ ?_
  intro n hn
  have hl := hlo n (mem_filter.mp hn).1
  have hk := (mem_filter.mp hn).2
  omega

theorem beta_comparison (m K : ℕ) (v : ℕ → ℝ)
    (hv : ∀ i : Box K, 0 ≤ increment v i) (ht0 : 0 ≤ v K) (ht1 : v K ≤ 1 / 2)
    (ht : (∑ i : Box K, increment v i) = v K) :
    (39979 / 10000 : ℝ) * (1 - trueBeta m K v) ≤ 4 * (1 - beta m K v) := by
  have h := beta_overflow_bound m K v hv ht
  have hratio : beta m K v - trueBeta m K v ≤
      (21 / 40000 : ℝ) * (1 - trueBeta m K v) := by
    by_cases hm : 7 ≤ m
    · have hl : max 8 (m + 1) = m + 1 := max_eq_right (by omega)
      rw [hl] at h
      have hb := h.trans (factorial_overflow_large m _ hm ht0 ht1)
      have hp := prob_complement_lower m K v hm hv ht0 ht1 ht
      have ht_pow : 0 ≤ v K ^ m := pow_nonneg ht0 _
      linarith
    · have hl : max 8 (m + 1) = 8 := max_eq_left (by omega)
      rw [hl] at h
      have hb := h.trans (factorial_overflow_small m _ (by omega) ht0 ht1)
      have hzero : trueBeta m K v = 0 := by
        unfold trueBeta
        refine sum_eq_zero fun n _ => ?_
        change (if crosses n ∧ degree n ≤ m then probabilityTerm m v n else 0) = 0
        by_cases hd : degree n ≤ m
        · exact if_neg (fun h => no_cross_short (by omega) h.1)
        · exact if_neg (fun h => hd h.2)
      rw [hzero]
      linarith
  linarith

end
end KcNestedSieve

