import Mathlib

namespace KcOmegaBetahatV2Proof

open Finset

private noncomputable def dividedPower (x : ℝ) (j : ℕ) : ℝ := x ^ j / (j.factorial : ℝ)

private theorem conv (a b : ℝ) (s : ℕ) :
    (∑ i ∈ range (s + 1), dividedPower a i * dividedPower b (s - i)) = dividedPower (a + b) s := by
  unfold dividedPower
  rw [add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have his : i ≤ s := by simpa using hi
  rw [Nat.cast_choose ℝ his]
  have hf : ∀ k : ℕ, (k.factorial : ℝ) ≠ 0 := fun k => by positivity
  field_simp [hf]

private theorem transition (a b : ℝ) (f : ℕ → ℝ) (s : ℕ) :
    (∑ i ∈ range (s + 1), dividedPower a i * ∑ q ∈ range (s - i + 1), dividedPower b q * f (i + q)) =
      ∑ i ∈ range (s + 1), dividedPower (a + b) i * f i := by
  let term := fun i j : ℕ => dividedPower a i * (dividedPower b (j - i) * f j)
  calc
    _ = ∑ i ∈ Ico 0 (s + 1), ∑ j ∈ Ico i (s + 1), term i j := by
      rw [Nat.Ico_zero_eq_range]
      apply sum_congr rfl
      intro i hi
      have his : i ≤ s := by simpa using hi
      rw [mul_sum, sum_Ico_eq_sum_range, show s + 1 - i = s - i + 1 by omega]
      apply sum_congr rfl
      intro q hq
      simp [term]
    _ = ∑ j ∈ Ico 0 (s + 1), ∑ i ∈ Ico 0 (j + 1), term i j :=
      sum_Ico_Ico_comm 0 (s + 1) term
    _ = _ := by
      simp only [Nat.Ico_zero_eq_range, term, ← mul_assoc, ← sum_mul, conv]

-- With l cells remaining and h entries assigned, choose the count in the next cell.
private noncomputable def suffixSum (g : ℕ → ℝ) (n : ℕ) : ℕ → ℕ → ℝ
  | 0, h => (1 - g n) ^ (n - h) / ((n - h).factorial : ℝ)
  | l + 1, h => ∑ q ∈ range (n - (l + 1) - h + 1),
      ((g (n - (l + 1) + 1) - g (n - (l + 1))) ^ q / (q.factorial : ℝ)) *
        suffixSum g n l (h + q)

-- At cell m + s, sum over the counts i already assigned above the starting value m.
private noncomputable def layer (g : ℕ → ℝ) (n m s : ℕ) : ℝ :=
  ∑ i ∈ range (s + 1), dividedPower (g (m + s)) i * suffixSum g n (n - (m + s)) (m + i)

-- Merging consecutive divided powers accounts for every summand except the new diagonal.
private theorem layer_step (g : ℕ → ℝ) (n m s : ℕ) (hs : m + s < n) :
    layer g n m (s + 1) = layer g n m s +
      dividedPower (g (m + (s + 1))) (s + 1) * suffixSum g n (n - (m + (s + 1))) (m + (s + 1)) := by
  unfold layer
  rw [sum_range_succ]
  apply congrArg (· + _)
  symm
  let f := fun i => suffixSum g n (n - (m + (s + 1))) (m + i)
  calc
    _ = ∑ i ∈ range (s + 1), dividedPower (g (m + s)) i *
        ∑ q ∈ range (s - i + 1),
          dividedPower (g (m + (s + 1)) - g (m + s)) q * f (i + q) := by
      apply sum_congr rfl
      intro i hi
      apply congrArg (dividedPower (g (m + s)) i * ·)
      have hlen : n - (m + s) = (n - (m + (s + 1))) + 1 := by omega
      rw [hlen, suffixSum]
      have hpos : n - (n - (m + (s + 1)) + 1) = m + s := by omega
      rw [hpos, show m + s - (m + i) = s - i by omega]
      apply sum_congr rfl
      intro q _
      simp only [dividedPower, f, Nat.add_assoc]
    _ = _ := by
      rw [transition]
      have ha : g (m + s) + (g (m + (s + 1)) - g (m + s)) = g (m + (s + 1)) := by ring
      rw [ha]

private theorem layer_total (g : ℕ → ℝ) (n m s : ℕ) (hs : m + s ≤ n) :
    layer g n m s = suffixSum g n (n - m) m +
      ∑ i ∈ Icc 1 s, dividedPower (g (m + i)) i * suffixSum g n (n - (m + i)) (m + i) := by
  induction s with
  | zero => simp [layer, dividedPower]
  | succ s ih =>
    rw [layer_step g n m s (by omega), ih (by omega), sum_Icc_succ_top (by omega)]
    ring

private theorem layer_end (g : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n) :
    layer g n m (n - m) = dividedPower 1 (n - m) := by
  have hpos : m + (n - m) = n := by omega
  unfold layer
  rw [hpos, Nat.sub_self]
  calc
    _ = ∑ i ∈ range (n - m + 1), dividedPower (g n) i * dividedPower (1 - g n) (n - m - i) := by
      apply sum_congr rfl
      intro i _
      simp only [suffixSum, dividedPower, Nat.sub_sub]
    _ = _ := by rw [conv, show g n + (1 - g n) = 1 by ring]

private noncomputable def diagonal (g : ℕ → ℝ) (n d : ℕ) : ℝ :=
  (d.factorial : ℝ) * suffixSum g n d (n - d)

private theorem diagonal_zero (g : ℕ → ℝ) (n : ℕ) : diagonal g n 0 = 1 := by simp [diagonal, suffixSum]

private theorem diagonal_balance (g : ℕ → ℝ) (n d : ℕ) (hd : d ≤ n) :
    diagonal g n d = 1 - ∑ i ∈ Icc 1 d,
      (d.choose i : ℝ) * (g (n - d + i)) ^ i * diagonal g n (d - i) := by
  let m := n - d
  have hmd : n - m = d := by dsimp [m]; omega
  have hsum := layer_total g n m d (by dsimp [m]; omega)
  have hend := layer_end g n m (by dsimp [m]; omega)
  rw [hmd] at hend hsum
  rw [hend] at hsum
  have hmul := congrArg (fun x : ℝ => (d.factorial : ℝ) * x) hsum
  rw [mul_add, mul_sum] at hmul
  have hone : (d.factorial : ℝ) * dividedPower 1 d = 1 := by
    simp [dividedPower, Nat.factorial_ne_zero]
  rw [hone] at hmul
  change (d.factorial : ℝ) * suffixSum g n d m = _
  rw [eq_sub_iff_add_eq]
  refine Eq.trans ?_ hmul.symm
  apply congrArg ((d.factorial : ℝ) * suffixSum g n d m + ·)
  apply sum_congr rfl
  intro i hi
  have hi' := (mem_Icc.mp hi).2
  have htail : n - (m + i) = d - i := by dsimp [m]; omega
  have hidx : n - (d - i) = m + i := by dsimp [m]; omega
  rw [diagonal, htail, hidx, Nat.cast_choose ℝ hi']
  dsimp [dividedPower, m]
  have hf : ((d - i).factorial : ℝ) ≠ 0 := by positivity
  field_simp

private def initialSum{l : ℕ} (v : Fin l → ℕ) (r : ℕ) : ℕ :=
  ∑ j ∈ univ.filter (fun j : Fin l => j.val < r), v j

private lemma initialSum_cons {l : ℕ} (u : Fin l → ℕ) (q r : ℕ) :
    initialSum (Fin.cons q u) (r+1) = q + initialSum u r := by
  simp [initialSum, Finset.sum_filter, Fin.sum_univ_succ]

private def admissible (n m h : ℕ) {l : ℕ} (v : Fin l → ℕ) : Prop :=
  h + ∑ i, v i ≤ n ∧ ∀ r < l, h + initialSum v (r+1) ≤ m+r

private lemma admissible_cons (n m h : ℕ) {l : ℕ} (q : ℕ) (u : Fin l → ℕ) :
    admissible n m h (Fin.cons q u) ↔ h+q ≤ m ∧ admissible n (m+1) (h+q) u := by
  unfold admissible
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, initialSum_cons]
  constructor
  · rintro ⟨hs, ht⟩
    have h0 := ht 0 (by omega)
    simp [initialSum] at h0
    refine ⟨h0, by omega, ?_⟩
    intro r hr
    have h1 := ht (r+1) (by omega)
    omega
  · rintro ⟨h0, hs, ht⟩
    refine ⟨by omega, ?_⟩
    intro r hr
    cases r with
    | zero => simpa [initialSum] using h0
    | succ r =>
      have h1 := ht r (by omega)
      omega

private noncomputable def vectorWeight (g : ℕ → ℝ) (n m h : ℕ) {l : ℕ} (v : Fin l → ℕ) : ℝ :=
  (∏ i, ((g (m+1+i.val) - g (m+i.val))^(v i) / (Nat.factorial (v i) : ℝ))) *
    ((1-g n)^(n-(h + ∑ i, v i)) / (Nat.factorial (n-(h + ∑ i, v i)) : ℝ))

private lemma vectorWeight_cons (g : ℕ → ℝ) (n m h : ℕ) {l : ℕ} (q : ℕ) (u : Fin l → ℕ) :
    vectorWeight g n m h (Fin.cons q u) =
      ((g (m+1)-g m)^q / (Nat.factorial q : ℝ)) * vectorWeight g n (m+1) (h+q) u := by
  unfold vectorWeight
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Nat.add_zero, Fin.val_succ]
  simp only [Nat.add_left_comm, Nat.add_comm, mul_assoc]

private def vectorBox (n l : ℕ) := Fintype.piFinset (fun _ : Fin l => range (n+1))

private lemma vectorBox_cons (n l : ℕ) (A : (Fin (l+1) → ℕ) → ℝ) :
    ∑ v ∈ vectorBox n (l+1), A v =
    ∑ q ∈ range (n+1), ∑ u ∈ vectorBox n l, A (Fin.cons q u) := by
  classical
  have he := Finset.filter_piFinset_eq_map_consEquiv
    (α := fun _ : Fin (l+1) => ℕ) (fun _ => range (n+1)) (fun _ => True)
  simp only [Finset.filter_true] at he
  unfold vectorBox
  rw [he, Finset.sum_map, Finset.sum_product]
  rfl

private noncomputable def vectorTerm (g : ℕ → ℝ) (n m h : ℕ) {l : ℕ} (v : Fin l → ℕ) : ℝ := by
  classical
  exact if admissible n m h v then vectorWeight g n m h v else 0

private lemma vectorTerm_cons (g : ℕ → ℝ) (n m h : ℕ) {l : ℕ} (q : ℕ) (u : Fin l → ℕ) :
    vectorTerm g n m h (Fin.cons q u) =
      if h+q ≤ m then ((g (m+1)-g m)^q / (Nat.factorial q : ℝ)) *
        vectorTerm g n (m+1) (h+q) u else 0 := by
  classical
  by_cases hc : h+q ≤ m <;> by_cases hu : admissible n (m+1) (h+q) u <;>
    simp [vectorTerm, admissible_cons, hc, hu, vectorWeight_cons]

-- Splitting a vector into its head and tail reproduces the recursion cell by cell.
private lemma suffixSum_vectors_norm (g : ℕ → ℝ) (n l m h : ℕ) (he : m+l=n) (hh : h ≤ m) :
    suffixSum g n l h = ∑ v ∈ vectorBox n l, vectorTerm g n m h v := by
  classical
  induction l generalizing m h with
  | zero =>
    have hn : h ≤ n := by omega
    simp [vectorBox, vectorTerm, admissible, vectorWeight, hn, suffixSum]
  | succ l ih =>
    have hmn : m ≤ n := by omega
    have hm : n-(l+1) = m := by omega
    rw [suffixSum, hm, vectorBox_cons]
    simp_rw [vectorTerm_cons]
    symm
    calc
      _ = ∑ q ∈ range (n+1), if h+q ≤ m then
            (g (m+1)-g m)^q / (Nat.factorial q : ℝ) * suffixSum g n l (h+q) else 0 := by
        apply sum_congr rfl
        intro q hq
        by_cases hc : h+q ≤ m
        · simp only [ite_eq_left hc, ← mul_sum]
          rw [ih (m+1) (h+q) (by omega) (by omega)]
        · simp [hc]
      _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext q
        simp only [mem_filter, mem_range]
        omega

private lemma suffixSum_vectors (g : ℕ → ℝ) (n m : ℕ) (hm : m ≤ n) :
    ((n-m).factorial : ℝ) * suffixSum g n (n-m) m =
      ∑ v ∈ Fintype.piFinset (fun _ : Fin (n-m) => range (n+1)),
        if (∑ i : Fin (n-m), v i) ≤ n-m ∧ (∀ K ∈ Icc (m+1) n,
            ∑ i ∈ univ.filter (fun i : Fin (n-m) => (i : ℕ) < K-m), v i < K-m) then
          ((Nat.factorial (n-m) : ℝ) / ((∏ i : Fin (n-m), (Nat.factorial (v i) : ℝ)) *
              (Nat.factorial (n-m-∑ i : Fin (n-m), v i) : ℝ))) *
            (∏ i : Fin (n-m), (g (m+1+(i : ℕ))-g (m+(i : ℕ)))^(v i)) *
              (1-g n)^(n-m-∑ i : Fin (n-m), v i)
        else 0 := by
  classical
  rw [suffixSum_vectors_norm g n (n-m) m m (by omega) le_rfl, mul_sum]
  apply sum_congr rfl
  intro v hv
  unfold vectorTerm
  have hc : admissible n m m v ↔ (∑ i, v i) ≤ n-m ∧ ∀ K ∈ Icc (m+1) n,
      initialSum v (K-m) < K-m := by
    unfold admissible
    constructor
    · rintro ⟨hs, ht⟩
      refine ⟨by omega, ?_⟩
      intro K hK
      obtain ⟨hk₁, hk₂⟩ := mem_Icc.mp hK
      have hk := ht (K-m-1) (by omega)
      rw [show K-m-1+1 = K-m by omega] at hk
      omega
    · rintro ⟨hs, ht⟩
      refine ⟨by omega, ?_⟩
      intro r hr
      have hk := ht (m+r+1) (mem_Icc.mpr ⟨by omega, by omega⟩)
      rw [show m+r+1-m = r+1 by omega] at hk
      omega
  simp only [initialSum] at hc
  by_cases hgood : admissible n m m v
  · rw [ite_eq_left hgood, ite_eq_left (hc.mp hgood)]
    unfold vectorWeight
    rw [prod_div_distrib]
    rw [show n-(m + ∑ i, v i) = n-m-∑ i, v i by omega]
    ring
  · rw [ite_eq_right hgood, ite_eq_right (mt hc.mpr hgood), mul_zero]

private def recTable (g : ℕ → ℝ) (n : ℕ) : ℕ → ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => 1)
    (fun t row s => if s ≤ t then row s else
      1 - ∑ i ∈ Icc 1 (t + 1),
        (Nat.choose (t + 1) i : ℝ) * (g (n - (t + 1) + i)) ^ i * row (t + 1 - i))

-- Every entry already present in the table equals the corresponding diagonal value.
private theorem recDiagonal (g : ℕ → ℝ) (n : ℕ) (A : ℕ → ℝ) (h0 : A 0 = 1)
    (hstep : ∀ t, t + 1 ≤ n → A (t + 1) = 1 - ∑ i ∈ Icc 1 (t + 1),
      (Nat.choose (t + 1) i : ℝ) * (g (n - (t + 1) + i)) ^ i * A (t + 1 - i))
    (d : ℕ) (hd : d ≤ n) :
    (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1 : ℝ))
      (fun t row s => if s ≤ t then row s else
        1 - ∑ i ∈ Icc 1 (t + 1),
          (Nat.choose (t + 1) i : ℝ) * (g (n - (t + 1) + i)) ^ i * row (t + 1 - i)) d) d =
      A d := by
  have hrow : ∀ k ≤ n, ∀ s ≤ k, recTable g n k s = A s := by
    intro k
    induction k with
    | zero =>
      intro _ s hs
      obtain rfl : s = 0 := by omega
      exact h0.symm
    | succ k ih =>
      intro hk s hs
      change (if s ≤ k then recTable g n k s else
        1 - ∑ i ∈ Icc 1 (k + 1),
          (Nat.choose (k + 1) i : ℝ) * (g (n - (k + 1) + i)) ^ i *
            recTable g n k (k + 1 - i)) = A s
      split_ifs with hsk
      · exact ih (by omega) s hsk
      · obtain rfl : s = k + 1 := by omega
        rw [hstep k hk]
        congr 1
        apply sum_congr rfl
        intro i hi
        have hi' := (mem_Icc.mp hi).1
        rw [ih (by omega) (k + 1 - i) (by omega)]
  exact hrow d hd d le_rfl

end KcOmegaBetahatV2Proof

theorem Conjectures.Goldbach.KcOmegaBetahatSumV2 : (by
  classical
  exact
    let gamma : ℕ → ℝ := fun k => if 7 ≤ k then ((k:ℝ)-6)/(2*(k:ℝ)+4) else 0
    let phi : ℕ → ℕ → ℝ := fun n m => (Nat.rec (motive := fun _ => ℕ → ℝ) (fun _ => (1:ℝ)) (fun t phi s => if s ≤ t then phi s else 1 - ∑ i ∈ Finset.Icc 1 (t+1), (Nat.choose (t+1) i : ℝ) * (gamma (n - (t+1) + i))^i * phi (t+1-i)) (n - m)) (n - m)
    ∀ n : ℕ, 7 ≤ n → ∀ m : ℕ, m ≤ n →
      phi n m = ∑ v ∈ Fintype.piFinset (fun _ : Fin (n - m) => Finset.range (n + 1)),
        if (∑ i : Fin (n - m), v i) ≤ n - m ∧ (∀ K ∈ Finset.Icc (m+1) n, ∑ i ∈ Finset.univ.filter (fun i : Fin (n - m) => (i : ℕ) < K - m), v i < K - m) then
          ((Nat.factorial (n - m) : ℝ) / ((∏ i : Fin (n - m), (Nat.factorial (v i) : ℝ)) * (Nat.factorial (n - m - ∑ i : Fin (n - m), v i) : ℝ))) *
          (∏ i : Fin (n - m), (gamma (m + 1 + (i : ℕ)) - gamma (m + (i : ℕ)))^(v i)) * (1 - gamma n)^(n - m - ∑ i : Fin (n - m), v i)
        else 0) := by
  classical
  intro g _ n _ m hm
  have hrec := KcOmegaBetahatV2Proof.recDiagonal g n (KcOmegaBetahatV2Proof.diagonal g n)
    (KcOmegaBetahatV2Proof.diagonal_zero g n)
    (fun t ht => KcOmegaBetahatV2Proof.diagonal_balance g n (t + 1) ht) (n - m) (by omega)
  refine hrec.trans ?_
  unfold KcOmegaBetahatV2Proof.diagonal
  rw [show n - (n - m) = m by omega]
  rw [KcOmegaBetahatV2Proof.suffixSum_vectors g n m hm]
  apply Finset.sum_congr rfl
  intro v _
  split_ifs <;> rfl
