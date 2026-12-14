import Mathlib
import Conjectures.Goldbach.RedTeamAGeometryProgressionShadow

-- Includes material adapted from Goldbach-Proofs, RedTeamAGeometryProgressionShadow, f1758c5f0dad6ec2f83b2d058f9811c584eaab21.
-- Upstream material released under Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Modified for the pinned Mathlib, with selected proofs revised and source modules combined.

-- HeckeZero
section
namespace HeckeZero
private theorem cut_telescope (f : ℕ → ℝ) (p n : ℕ) :
    (∑ k ∈ Finset.range n, if k < p then f (k + 1) - f k else 0) =
      f (min n p) - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : n < p
    · rw [ite_eq_left h, Nat.min_eq_left (Nat.le_of_lt h),
        Nat.min_eq_left (Nat.succ_le_of_lt h)]
      ring
    · have hn : p ≤ n := by omega
      rw [ite_eq_right h, Nat.min_eq_right hn, Nat.min_eq_right (by omega : p ≤ n + 1)]
      ring
theorem ranked_weight_bound (A : Finset ℕ) (rank : ℕ → ℕ) (s f : ℕ → ℝ) (N : ℕ) (B : ℝ)
    (ha : ∀ p ∈ A, rank p ≤ N) (hf : f 0 = 0) (hm : Monotone f)
    (h : ∀ k < N, |∑ p ∈ A.filter (fun p => k < rank p), s p| ≤ B) :
    |∑ p ∈ A, s p * f (rank p)| ≤ f N * B := by
  classical
  have expand : (∑ p ∈ A, s p * f (rank p)) =
      ∑ k ∈ Finset.range N, (f (k + 1) - f k) *
        (∑ p ∈ A.filter (fun p => k < rank p), s p) := by
    calc
      _ = ∑ p ∈ A, ∑ k ∈ Finset.range N,
          if k < rank p then s p * (f (k + 1) - f k) else 0 := by
        refine Finset.sum_congr rfl fun p hp => ?_
        have hx := cut_telescope f (rank p) N
        rw [Nat.min_eq_right (ha p hp), hf, sub_zero] at hx
        calc
          _ = s p * (∑ k ∈ Finset.range N,
              if k < rank p then f (k + 1) - f k else 0) := by rw [hx]
          _ = _ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : k < rank p <;> simp [hk]
      _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_filter, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hk : k < rank p <;> simp [hk, mul_comm]
  have total (m : ℕ) : (∑ k ∈ Finset.range m, (f (k + 1) - f k)) = f m := by
    induction m with
    | zero => simp [hf]
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [expand]
  calc
    _ ≤ ∑ k ∈ Finset.range N, |(f (k + 1) - f k) *
        (∑ p ∈ A.filter (fun p => k < rank p), s p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range N, (f (k + 1) - f k) * B := by
      refine Finset.sum_le_sum fun k hk => ?_
      have hd : 0 ≤ f (k + 1) - f k := sub_nonneg.mpr (hm (Nat.le_succ k))
      rw [abs_mul, abs_of_nonneg hd]
      exact mul_le_mul_of_nonneg_left (h k (Finset.mem_range.mp hk)) hd
    _ = _ := by rw [← Finset.sum_mul, total]
def prog (l u q r : ℕ) : Finset ℕ := (Finset.Icc l u).filter (fun p => p % q = r)
private theorem sign_sum (S U : Finset ℕ) :
    (∑ p ∈ S, (2 * (if p ∈ U then (1 : ℝ) else 0) - 1)) =
      2 * ((S.filter (fun p => p ∈ U)).card : ℝ) - (S.card : ℝ) := by
  classical
  have hc : (∑ p ∈ S, if p ∈ U then (1 : ℝ) else 0) =
      ((S.filter (fun p => p ∈ U)).card : ℝ) := by
    calc
      _ = ∑ _p ∈ S.filter (fun p => p ∈ U), (1 : ℝ) := by rw [Finset.sum_filter]
      _ = _ := by simp
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hc]
  simp
theorem log_nat_mono : Monotone (fun k : ℕ => Real.log (k : ℝ)) := by
  intro a b hab
  by_cases ha : a = 0
  · subst a
    simp only [Nat.cast_zero, Real.log_zero]
    by_cases hb : b = 0
    · simp [hb]
    · exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ b by omega))
  · exact Real.log_le_log (by exact_mod_cast (show 0 < a by omega)) (by exact_mod_cast hab)
theorem zero_from_window_bounds (E U : Finset ℕ) (n l u q r : ℕ) (C : ℝ)
    (hC : 0 ≤ C) (hn : 4 ≤ n) (hU : U ⊆ E) (hlu : l ≤ u) (hun : u ≤ n)
    (hwin : ∀ l' ≤ u,
      |2 * ((U ∩ prog l' u q r).card : ℝ) - ((E ∩ prog l' u q r).card : ℝ)| ≤
        C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) :
    |∑ p ∈ E ∩ prog l u q r,
      (2 * (if p ∈ U then (1 : ℝ) else 0) - 1) * Real.log p| ≤
      C * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log n) ^ (7 / 8 : ℝ) := by
  classical
  let A := E ∩ prog l u q r
  let B := C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
  have hl : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hD : 0 < (Real.log n) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hl _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have ht (k : ℕ) (hk : k < u) :
      |∑ p ∈ A.filter (fun p => k < p), (2 * (if p ∈ U then (1 : ℝ) else 0) - 1)| ≤ B := by
    let v := max l (k + 1)
    have hsv : A.filter (fun p => k < p) = E ∩ prog v u q r := by
      ext p
      simp only [A, v, prog, Finset.mem_filter, Finset.mem_inter, Finset.mem_Icc, max_le_iff]
      constructor
      · rintro ⟨⟨hE, ⟨⟨ha, hb⟩, hc⟩⟩, hd⟩
        exact ⟨hE, ⟨⟨⟨ha, by omega⟩, hb⟩, hc⟩⟩
      · rintro ⟨hE, ⟨⟨⟨ha, hd⟩, hb⟩, hc⟩⟩
        exact ⟨⟨hE, ⟨⟨ha, hb⟩, hc⟩⟩, by omega⟩
    have hsu : (E ∩ prog v u q r).filter (fun p => p ∈ U) = U ∩ prog v u q r := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_inter]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hU h.1, h.2⟩, h.1⟩⟩
    rw [hsv, sign_sum, hsu]
    exact hwin v (max_le hlu (by omega))
  have ha : ∀ p ∈ A, p ≤ u := by
    intro p hp
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).1).2
  calc
    _ ≤ Real.log u * B :=
      ranked_weight_bound A id (fun p => 2 * (if p ∈ U then (1 : ℝ) else 0) - 1)
        (fun k => Real.log (k : ℝ)) u B ha (by simp) log_nat_mono ht
    _ ≤ Real.log n * B := mul_le_mul_of_nonneg_right (log_nat_mono hun) hB
    _ = C * (n : ℝ) ^ (1 / 4 : ℝ) * ((Real.log n) / (Real.log n) ^ (1 / 8 : ℝ)) := by
      dsimp [B]
      ring
    _ = _ := by
      congr 1
      apply (div_eq_iff hD.ne').mpr
      rw [← Real.rpow_add hl]
      norm_num
end HeckeZero
end

-- HeckeThreshold
section
namespace HeckeZero
theorem all_powers_of_thresholds (A : Finset ℕ) (x s a : ℕ → ℝ)
    (rank : ℕ → ℕ) (M : ℕ) (B : ℝ)
    (ha : StrictMono a) (hzero : a 0 = 0) (hunit : a M ≤ 1) (hB : 0 ≤ B)
    (hr : ∀ p ∈ A, rank p ≤ M) (hx : ∀ p ∈ A, |x p| = a (rank p))
    (hp : ∀ k < M, |∑ p ∈ A.filter (fun p => a (k + 1) ≤ x p), s p| ≤ B)
    (hn : ∀ k < M, |∑ p ∈ A.filter (fun p => x p ≤ -(a (k + 1))), s p| ≤ B) :
    ∀ j : ℕ, 0 < j → |∑ p ∈ A, s p * (x p) ^ j| ≤ 2 * B := by
  classical
  intro j hj
  let P := A.filter (fun p => 0 ≤ x p)
  let Q := A.filter (fun p => ¬ 0 ≤ x p)
  have hnn (i : ℕ) : 0 ≤ a i := hzero ▸ ha.monotone (Nat.zero_le i)
  have hpos (i : ℕ) : 0 < a (i + 1) := hzero ▸ ha (Nat.zero_lt_succ i)
  have hmono : Monotone (fun i => (a i) ^ j) :=
    fun i k hik => pow_le_pow_left₀ (hnn i) (ha.monotone hik) j
  have h0 : (a 0) ^ j = 0 := by rw [hzero, zero_pow (Nat.ne_of_gt hj)]
  have bp (k : ℕ) (hk : k < M) : |∑ p ∈ P.filter (fun p => k < rank p), s p| ≤ B := by
    have he : P.filter (fun p => k < rank p) = A.filter (fun p => a (k + 1) ≤ x p) := by
      ext p
      simp only [P, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hAp, hsign⟩, hkp⟩
        refine ⟨hAp, ?_⟩
        have heq := hx p hAp
        rw [abs_of_nonneg hsign] at heq
        rw [heq]
        exact ha.monotone (by omega)
      · rintro ⟨hAp, hval⟩
        have hsign : 0 ≤ x p := (hpos k).le.trans hval
        have heq := hx p hAp
        rw [abs_of_nonneg hsign] at heq
        rw [heq] at hval
        exact ⟨⟨hAp, hsign⟩, ha.le_iff_le.mp hval⟩
    rw [he]
    exact hp k hk
  have bq (k : ℕ) (hk : k < M) : |∑ p ∈ Q.filter (fun p => k < rank p), s p| ≤ B := by
    have he : Q.filter (fun p => k < rank p) = A.filter (fun p => x p ≤ -(a (k + 1))) := by
      ext p
      simp only [Q, Finset.mem_filter]
      constructor
      · rintro ⟨⟨hAp, hsign⟩, hkp⟩
        have heq := hx p hAp
        rw [abs_of_neg (lt_of_not_ge hsign)] at heq
        have hav : a (k + 1) ≤ a (rank p) := ha.monotone (by omega)
        exact ⟨hAp, by linarith⟩
      · rintro ⟨hAp, hval⟩
        have hsign : x p < 0 := by linarith [hpos k]
        have heq := hx p hAp
        rw [abs_of_neg hsign] at heq
        have hav : a (k + 1) ≤ a (rank p) := by linarith
        exact ⟨⟨hAp, not_le.mpr hsign⟩, ha.le_iff_le.mp hav⟩
    rw [he]
    exact hn k hk
  have hfactor : (a M) ^ j * B ≤ B :=
    mul_le_of_le_one_left hB (pow_le_one₀ (hnn M) hunit)
  have hP := (ranked_weight_bound P rank s (fun i => (a i) ^ j) M B
    (fun p h => hr p (Finset.mem_filter.mp h).1) h0 hmono bp).trans hfactor
  have hQ := (ranked_weight_bound Q rank s (fun i => (a i) ^ j) M B
    (fun p h => hr p (Finset.mem_filter.mp h).1) h0 hmono bq).trans hfactor
  have hsplit : (∑ p ∈ A, s p * (x p) ^ j) =
      (∑ p ∈ P, s p * (a (rank p)) ^ j) +
        (-1 : ℝ) ^ j * (∑ p ∈ Q, s p * (a (rank p)) ^ j) := by
    calc
      _ = (∑ p ∈ P, s p * (x p) ^ j) + (∑ p ∈ Q, s p * (x p) ^ j) :=
        (Finset.sum_filter_add_sum_filter_not A (fun p => 0 ≤ x p) _).symm
      _ = _ := by
        apply congrArg₂ (· + ·)
        · refine Finset.sum_congr rfl fun p hp' => ?_
          obtain ⟨hAp, hsign⟩ := Finset.mem_filter.mp hp'
          have heq := hx p hAp
          rw [abs_of_nonneg hsign] at heq
          rw [heq]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p hq' => ?_
          obtain ⟨hAp, hsign⟩ := Finset.mem_filter.mp hq'
          have heq := hx p hAp
          rw [abs_of_neg (lt_of_not_ge hsign)] at heq
          have hmul : x p = (-1 : ℝ) * a (rank p) := by linarith
          rw [hmul, mul_pow]
          ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_pow]
  simpa only [abs_neg, abs_one, one_pow, one_mul, two_mul] using add_le_add hP hQ
theorem all_powers_of_real_thresholds (A : Finset ℕ) (x s : ℕ → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hx : ∀ p ∈ A, |x p| ≤ 1)
    (hp : ∀ t : ℝ, 0 < t → t ≤ 1 → |∑ p ∈ A.filter (fun p => t ≤ x p), s p| ≤ B)
    (hn : ∀ t : ℝ, 0 < t → t ≤ 1 → |∑ p ∈ A.filter (fun p => x p ≤ -t), s p| ≤ B) :
    ∀ j : ℕ, 0 < j → |∑ p ∈ A, s p * (x p) ^ j| ≤ 2 * B := by
  classical
  let S : Finset ℝ := insert 0 (A.image (fun p => |x p|))
  have hzeroS : (0 : ℝ) ∈ S := Finset.mem_insert_self _ _
  have hS : ∀ v ∈ S, 0 ≤ v ∧ v ≤ 1 := by
    intro v hv
    rcases Finset.mem_insert.mp hv with he | hi
    · subst v
      norm_num
    · obtain ⟨p, hAp, rfl⟩ := Finset.mem_image.mp hi
      exact ⟨abs_nonneg _, hx p hAp⟩
  have hcard : 0 < S.card := Finset.card_pos.mpr ⟨0, hzeroS⟩
  let M := S.card - 1
  have hc : S.card = M + 1 := by dsimp [M]; omega
  let e := S.orderIsoOfFin hc
  let a (k : ℕ) : ℝ := if h : k ≤ M then ↑(e ⟨k, by omega⟩) else 1 + (k : ℝ)
  have hlabel (k : ℕ) (hk : k ≤ M) :
      a k = (e ⟨k, Nat.lt_succ_of_le hk⟩ : ℝ) := by simp [a, hk]
  have hupper (k : ℕ) (hk : k ≤ M) : a k ≤ 1 := by
    rw [hlabel k hk]
    exact (hS _ (e _).property).2
  have ha0 : a 0 = 0 := by
    rw [hlabel 0 (Nat.zero_le _)]
    let z : ↥S := ⟨0, hzeroS⟩
    have hle : (⟨0, by omega⟩ : Fin (M + 1)) ≤ e.symm z := Nat.zero_le _
    have hh := e.monotone hle
    rw [e.apply_symm_apply] at hh
    exact le_antisymm hh (hS _ (e _).property).1
  have ha : StrictMono a := by
    apply strictMono_nat_of_lt_succ
    intro k
    by_cases hs : k + 1 ≤ M
    · rw [hlabel k (by omega), hlabel (k + 1) hs]
      exact e.strictMono (show (⟨k, by omega⟩ : Fin (M + 1)) <
        ⟨k + 1, by omega⟩ from Nat.lt_succ_self k)
    · by_cases hk : k ≤ M
      · have hnext : a (k + 1) = 1 + ((k + 1 : ℕ) : ℝ) := by simp [a, hs]
        rw [hnext]
        have hpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        linarith [hupper k hk]
      · simp [a, hk, hs]
  let rank (p : ℕ) := if h : |x p| ∈ S then (e.symm ⟨|x p|, h⟩).val else 0
  have hmem (p : ℕ) (hpA : p ∈ A) : |x p| ∈ S :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hpA)
  have hr (p : ℕ) (hpA : p ∈ A) : rank p ≤ M := by
    have hv := hmem p hpA
    simp only [rank, dite_eq_left hv]
    exact Nat.le_of_lt_succ (e.symm ⟨|x p|, hv⟩).isLt
  have hrepr (p : ℕ) (hpA : p ∈ A) : |x p| = a (rank p) := by
    have hv := hmem p hpA
    rw [hlabel _ (hr p hpA)]
    have hi : (⟨rank p, by have := hr p hpA; omega⟩ : Fin (M + 1)) =
        e.symm ⟨|x p|, hv⟩ := by
      apply Fin.ext
      simp [rank, hv]
    rw [hi, e.apply_symm_apply]
  have ht (k : ℕ) : 0 < a (k + 1) := ha0 ▸ ha (Nat.zero_lt_succ k)
  exact all_powers_of_thresholds A x s a rank M B ha ha0 (hupper M le_rfl) hB hr hrepr
    (fun k hk => hp _ (ht k) (hupper _ hk)) (fun k hk => hn _ (ht k) (hupper _ hk))
theorem log_moments_of_window_thresholds (A : Finset ℕ) (x s : ℕ → ℝ)
    (u : ℕ) (B : ℝ) (hB : 0 ≤ B) (hu : ∀ p ∈ A, p ≤ u) (hx : ∀ p ∈ A, |x p| ≤ 1)
    (hplus : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ k < u,
      |∑ p ∈ A.filter (fun p => k < p ∧ t ≤ x p), s p| ≤ B)
    (hminus : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ k < u,
      |∑ p ∈ A.filter (fun p => k < p ∧ x p ≤ -t), s p| ≤ B) :
    ∀ j : ℕ, 0 < j →
      |∑ p ∈ A, s p * Real.log p * (x p) ^ j| ≤ 2 * (Real.log u * B) := by
  classical
  have hlog : 0 ≤ Real.log (u : ℝ) := by
    simpa using log_nat_mono (Nat.zero_le u)
  have weighted (P : ℕ → Prop) [DecidablePred P]
      (h : ∀ k < u, |∑ p ∈ A.filter (fun p => k < p ∧ P p), s p| ≤ B) :
      |∑ p ∈ A.filter P, s p * Real.log p| ≤ Real.log u * B := by
    apply ranked_weight_bound (A.filter P) id s (fun k => Real.log (k : ℝ)) u B
      (fun p hp => hu p (Finset.mem_filter.mp hp).1) (by simp) log_nat_mono
    intro k hk
    have hf : (A.filter P).filter (fun p => k < id p) =
        A.filter (fun p => k < p ∧ P p) := by
      ext p
      simp only [Finset.mem_filter, id_eq]
      tauto
    rw [hf]
    exact h k hk
  exact all_powers_of_real_thresholds A x (fun p => s p * Real.log p) (Real.log u * B)
    (mul_nonneg hlog hB) hx
    (fun t ht hu' => weighted (fun p => t ≤ x p) (hplus t ht hu'))
    (fun t ht hu' => weighted (fun p => x p ≤ -t) (hminus t ht hu'))
end HeckeZero
end

-- HeckeFamilies
section
open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
namespace HeckeFamilies
noncomputable def markProg (v : ℕ → ℝ) (J : Set ℝ) (l h q r : ℕ) : Finset ℕ := by
  classical
  exact (prog l h q r).filter (fun k => v k ∈ J)
theorem mem_markProg {v : ℕ → ℝ} {J : Set ℝ} {k l h q r : ℕ} :
    k ∈ markProg v J l h q r ↔ k ∈ prog l h q r ∧ v k ∈ J := by
  classical
  simp [markProg]
theorem markProg_univ (v : ℕ → ℝ) (l h q r : ℕ) :
    markProg v Set.univ l h q r = prog l h q r := by
  classical
  ext k
  simp only [mem_markProg, Set.mem_univ, and_true]
def MarkedRound (C c : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ X Y : Finset ℕ, Y ⊆ X → X ⊆ Finset.range (n + 1) → ∀ vX vY : ℕ → ℝ,
    ∃ ψ : ℕ → ℤ, (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
      X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
      ∀ (J : Set ℝ), J.OrdConnected → ∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
        (|((∑ k ∈ X ∩ markProg vX J l h q r, ψ k : ℤ) : ℝ)|
            ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ c ∧
         |((∑ k ∈ Y ∩ markProg vY J l h q r, ψ k : ℤ) : ℝ)|
            ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) * ((X.card : ℝ) / n) ^ c) ∧
        ((∀ p ∈ X, Nat.Prime p) →
          (|((∑ k ∈ X ∩ markProg vX J l h q r, ψ k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                * ((X.card : ℝ) * Real.log n / n) ^ c ∧
           |((∑ k ∈ Y ∩ markProg vY J l h q r, ψ k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
                * ((X.card : ℝ) * Real.log n / n) ^ c))
def MarkedCore (C : ℝ) (N : ℕ) : Prop :=
  ∀ n ≥ N, ∀ X Y : Finset ℕ, Y ⊆ X → X ⊆ Finset.range (n + 1) → ∀ vX vY : ℕ → ℝ,
    ∃ ε : ℕ → ℤ, (∀ k ∈ X, ε k = 1 ∨ ε k = -1) ∧
      ∀ (J : Set ℝ), J.OrdConnected → ∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
        (|((∑ k ∈ X ∩ markProg vX J l h q r, ε k : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) ∧
         |((∑ k ∈ Y ∩ markProg vY J l h q r, ε k : ℤ) : ℝ)| ≤ C * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
        ((∀ p ∈ X, Nat.Prime p) →
          (|((∑ k ∈ X ∩ markProg vX J l h q r, ε k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) ∧
           |((∑ k ∈ Y ∩ markProg vY J l h q r, ε k : ℤ) : ℝ)|
              ≤ C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)))
def RoundMain (C₂ : ℝ) : Prop :=
  ∀ (n : ℕ) (X Y : Finset ℕ) (ε₀ : ℝ), 256 ≤ n → Y ⊆ X →
      X ⊆ Finset.range (n + 1) → 0 < ε₀ → ε₀ ≤ 1 →
      (∀ (q r : ℕ) (S : Finset ℕ), 0 < q → S ⊆ X → (∀ k ∈ S, k % q = r) →
          (n : ℝ) ^ (1 / 8 : ℝ) ≤ (S.card : ℝ) → (q : ℝ) * (S.card : ℝ) ≤ 2 * ε₀ * n) → ∀ vX vY : ℕ → ℝ,
      ∃ ψ : ℕ → ℤ, (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
        X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
        ∀ (J : Set ℝ), J.OrdConnected → ∀ l h q r : ℕ, 0 < q →
          |((∑ k ∈ X ∩ markProg vX J l h q r, ψ k : ℤ) : ℝ)| ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
            + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
              * (X.card : ℝ) ^ (1 / 8 : ℝ))) ∧
          |((∑ k ∈ Y ∩ markProg vY J l h q r, ψ k : ℤ) : ℝ)| ≤ C₂ * ((n : ℝ) ^ (1 / 8 : ℝ)
            + Real.sqrt (((n : ℝ) ^ (1 / 8 : ℝ)) ^ 3 * (ε₀ ^ (1 / 8 : ℝ)) ^ 2
              * (X.card : ℝ) ^ (1 / 8 : ℝ)))
end HeckeFamilies
end

-- HeckeReflection
section
open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
namespace HeckeFamilies
theorem mem_mark_refl {v : ℕ → ℝ} {J : Set ℝ} {n k l h q r : ℕ}
    (hk : k ≤ n) (hlh : l ≤ h) (hhn : h ≤ n) (hr : r < q) :
    n-k ∈ markProg (fun j => v (n-j)) J (n-h) (n-l) q ((n + (q-r)) % q) ↔
      k ∈ markProg v J l h q r := by
  rw [mem_markProg, mem_markProg, mem_prog_refl hk hlh hhn hr]
  simp only [Nat.sub_sub_self hk]
def Shadow (D : ℝ) (N₀ : ℕ) : Prop :=
  ∀ n ≥ N₀, Even n →
      ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) → ∀ v : ℕ → ℝ,
        ∃ U : Finset ℕ, U ⊆ E ∧ (∀ k ∈ U, n-k ∉ U) ∧
          ∀ (J : Set ℝ), J.OrdConnected → ∀ l h q r : ℕ, l ≤ h → h ≤ n → 0 < q → r < q →
            |2 * ((U ∩ markProg v J l h q r).card:ℝ) - ((E ∩ markProg v J l h q r).card:ℝ)|
                ≤ D*(n:ℝ)^(1/4:ℝ) ∧
              ((∀ p ∈ E, Nat.Prime p) →
                |2 * ((U ∩ markProg v J l h q r).card:ℝ) - ((E ∩ markProg v J l h q r).card:ℝ)|
                  ≤ D*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ))
theorem shadow_of_marked_core {C : ℝ} {N : ℕ} (hC : 0 < C) (hcore : MarkedCore C N) :
    ∃ D : ℝ, 0 < D ∧ ∃ N₀ : ℕ, Shadow D N₀ := by
  classical
  refine ⟨2 * C + 1, by linarith, max N 3, ?_⟩
  intro n hn _ E hE v
  have hnN : n ≥ N := le_trans (le_max_left _ _) hn
  have hn3 : 3 ≤ n := le_trans (le_max_right _ _) hn
  have hEn : ∀ k ∈ E, k ≤ n := fun k hk => by
    have := Finset.mem_range.mp (hE hk); omega
  set X : Finset ℕ := E.filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) with hX
  set Y : Finset ℕ := E.filter (fun k => 2 * k < n ∧ n - k ∈ E) with hY
  have hYX : Y ⊆ X := by
    intro k hk
    simp only [hX, hY, Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, Or.inl hk.2.1⟩
  have hXr : X ⊆ Finset.range (n + 1) := (Finset.filter_subset _ _).trans hE
  obtain ⟨ε, hε, hb⟩ := hcore n hnN X Y hYX hXr v (fun k => v (n-k))
  let χ : ℕ → ℤ := fun k => if 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E) then ε k
     else if n < 2 * k ∧ n - k ∈ E then - ε (n - k) else -1
  have hχ1 : ∀ k, (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → χ k = ε k := by
    intro k h; simp only [χ]; exact ite_eq_left_of_eq_true _ _ (eq_true h)
  have hχ2 : ∀ k, ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → (n < 2 * k ∧ n - k ∈ E) →
      χ k = - ε (n - k) := by
    intro k h h'; simp only [χ]; rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_left_of_eq_true _ _ (eq_true h')]
  have hχ3 : ∀ k, ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) → ¬ (n < 2 * k ∧ n - k ∈ E) →
      χ k = -1 := by
    intro k h h'; simp only [χ]; rw [ite_eq_right_of_eq_false _ _ (eq_false h), ite_eq_right_of_eq_false _ _ (eq_false h')]
  have hεY : ∀ j, j ∈ E → 2 * j < n → ε j = 1 ∨ ε j = -1 := by
    intro j hj h2
    exact hε j (by simp only [hX, Finset.mem_filter]; exact ⟨hj, Or.inl h2⟩)
  have hχpm : ∀ k ∈ E, χ k = 1 ∨ χ k = -1 := by
    intro k hk
    have hkn := hEn k hk
    by_cases c1 : 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)
    · rw [hχ1 k c1]
      exact hε k (by simp only [hX, Finset.mem_filter]; exact ⟨hk, c1⟩)
    · by_cases c2 : n < 2 * k ∧ n - k ∈ E
      · rw [hχ2 k c1 c2]
        rcases hεY (n - k) c2.2 (by omega) with h | h <;> simp [h]
      · rw [hχ3 k c1 c2]; right; rfl
  refine ⟨E.filter (fun k => χ k = 1), Finset.filter_subset _ _, ?_, ?_⟩
  · intro k hk hk'
    simp only [Finset.mem_filter] at hk hk'
    obtain ⟨hkE, hk1⟩ := hk
    obtain ⟨hkE', hk1'⟩ := hk'
    have hkn := hEn k hkE
    have hnk : n - (n - k) = k := by omega
    rcases lt_trichotomy (2 * k) n with h | h | h
    · have e1 : χ k = ε k := hχ1 k (Or.inl h)
      have c1 : ¬ (2 * (n - k) < n ∨ (n < 2 * (n - k) ∧ n - (n - k) ∉ E)) := by
        rw [hnk]; rintro (h' | h')
        · omega
        · exact h'.2 hkE
      have c2 : n < 2 * (n - k) ∧ n - (n - k) ∈ E := by
        rw [hnk]; exact ⟨by omega, hkE⟩
      have e2 := hχ2 (n - k) c1 c2
      rw [hnk] at e2
      rw [e2, ← e1, hk1] at hk1'
      omega
    · have c1 : ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) := by
        rintro (h' | h') <;> omega
      have c2 : ¬ (n < 2 * k ∧ n - k ∈ E) := by
        rintro ⟨h', _⟩; omega
      rw [hχ3 k c1 c2] at hk1
      omega
    · have e1 : χ (n - k) = ε (n - k) := hχ1 (n - k) (Or.inl (by omega))
      have c1 : ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)) := by
        rintro (h' | h')
        · omega
        · exact h'.2 hkE'
      have e2 := hχ2 k c1 ⟨h, hkE'⟩
      rw [e2, ← e1, hk1'] at hk1
      omega
  · intro J hJ l h q r hlh hhn hq hr
    obtain ⟨⟨hX1, _⟩, hp1⟩ := hb J hJ l h q r hlh hhn hq hr
    obtain ⟨⟨_, hY2⟩, hp2⟩ := hb J hJ (n - h) (n - l) q ((n + (q - r)) % q) (by omega) (by omega) hq
      (Nat.mod_lt _ hq)
    set P := markProg v J l h q r with hP
    set P' := markProg (fun k => v (n-k)) J (n - h) (n - l) q ((n + (q - r)) % q) with hP'
    set T := ((E ∩ P).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
      (fun k => ¬ (n < 2 * k ∧ n - k ∈ E)) with hT
    have hTcard : T.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb'
      simp only [hT, Finset.mem_filter, Finset.mem_inter] at ha hb'
      have ha1 := hEn a ha.1.1.1
      have hb1 := hEn b hb'.1.1.1
      have ha2 : 2 * a = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact ha.1.2 (Or.inl h')
        · by_cases hmem : n - a ∈ E
          · exact ha.2 ⟨h', hmem⟩
          · exact ha.1.2 (Or.inr ⟨h', hmem⟩)
      have hb2 : 2 * b = n := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with h' | h'
        · exact hb'.1.2 (Or.inl h')
        · by_cases hmem : n - b ∈ E
          · exact hb'.2 ⟨h', hmem⟩
          · exact hb'.1.2 (Or.inr ⟨h', hmem⟩)
      omega
    have hsum : (∑ k ∈ E ∩ P, χ k) = (∑ k ∈ X ∩ P, ε k) - (∑ k ∈ Y ∩ P', ε k) - (T.card : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (E ∩ P)
        (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))]
      rw [← Finset.sum_filter_add_sum_filter_not
        ((E ∩ P).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E))))
        (fun k => n < 2 * k ∧ n - k ∈ E)]
      have s1 : (∑ k ∈ (E ∩ P).filter (fun k => 2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)), χ k)
          = ∑ k ∈ X ∩ P, ε k := by
        rw [hX, Finset.filter_inter]
        apply Finset.sum_congr rfl
        intro k hk
        exact hχ1 k (Finset.mem_filter.mp hk).2
      have s2 : (∑ k ∈ ((E ∩ P).filter (fun k => ¬ (2 * k < n ∨ (n < 2 * k ∧ n - k ∉ E)))).filter
          (fun k => n < 2 * k ∧ n - k ∈ E), χ k) = - ∑ k ∈ Y ∩ P', ε k := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_nbij' (fun k => n - k) (fun k => n - k) ?_ ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_inter] at hk
          have hkn := hEn k hk.1.1.1
          simp only [hY, Finset.mem_inter, Finset.mem_filter]
          refine ⟨⟨hk.2.2, by omega, ?_⟩, ?_⟩
          · have : n - (n - k) = k := by omega
            rw [this]; exact hk.1.1.1
          · rw [hP', mem_mark_refl hkn hlh hhn hr]; exact hk.1.1.2
        · intro j hj
          simp only [hY, Finset.mem_inter, Finset.mem_filter] at hj
          have hjn := hEn j hj.1.1
          have hnj : n - (n - j) = j := by omega
          simp only [Finset.mem_filter, Finset.mem_inter]
          refine ⟨⟨⟨hj.1.2.2, ?_⟩, ?_⟩, ?_⟩
          · have := (mem_mark_refl (v := v) (J := J) (k := n - j) (n := n) (l := l) (h := h) (q := q) (r := r)
              (by omega) hlh hhn hr).mp
            apply this
            rw [hnj]; exact hj.2
          · rintro (h' | h')
            · omega
            · apply h'.2; rw [hnj]; exact hj.1.1
          · refine ⟨by omega, ?_⟩
            rw [hnj]; exact hj.1.1
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_inter] at hk
          have hkn := hEn k hk.1.1.1
          omega
        · intro j hj
          simp only [hY, Finset.mem_inter, Finset.mem_filter] at hj
          have hjn := hEn j hj.1.1
          omega
        · intro k hk
          simp only [Finset.mem_filter] at hk
          exact hχ2 k hk.1.2 hk.2
      have s3 : (∑ k ∈ T, χ k) = - (T.card : ℤ) := by
        rw [Finset.sum_congr rfl (fun k hk => by
          simp only [hT, Finset.mem_filter] at hk
          exact hχ3 k hk.1.2 hk.2)]
        simp
      rw [s1, s2, s3]; ring
    have hcard : (2 * (((E.filter (fun k => χ k = 1)) ∩ P).card : ℤ) - ((E ∩ P).card : ℤ))
        = ∑ k ∈ E ∩ P, χ k := by
      rw [Finset.filter_inter]
      exact two_card_sub (E ∩ P) χ (fun k hk => hχpm k (Finset.mem_inter.mp hk).1)
    have hreal : (2 * (((E.filter (fun k => χ k = 1)) ∩ P).card : ℝ) - ((E ∩ P).card : ℝ))
        = ((∑ k ∈ X ∩ P, ε k : ℤ) : ℝ) - ((∑ k ∈ Y ∩ P', ε k : ℤ) : ℝ) - (T.card : ℝ) := by
      have := congrArg (fun z : ℤ => (z : ℝ)) (hcard.trans hsum)
      push_cast at this ⊢
      exact this
    have hT1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast hTcard
    have hT0 : (0 : ℝ) ≤ (T.card : ℝ) := by positivity
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have habs : ∀ B : ℝ, |((∑ k ∈ X ∩ P, ε k : ℤ) : ℝ)| ≤ B → |((∑ k ∈ Y ∩ P', ε k : ℤ) : ℝ)| ≤ B →
        |(2 * (((E.filter (fun k => χ k = 1)) ∩ P).card : ℝ) - ((E ∩ P).card : ℝ))| ≤ 2 * B + 1 := by
      intro B h1 h2
      rw [hreal, abs_le]
      have := abs_le.mp h1
      have := abs_le.mp h2
      constructor <;> linarith
    refine ⟨?_, ?_⟩
    · refine (habs _ hX1 hY2).trans ?_
      nlinarith
    · intro hprime
      have hXp : ∀ p ∈ X, Nat.Prime p := fun p hp => hprime p (Finset.mem_filter.mp hp).1
      obtain ⟨hX3, _⟩ := hp1 hXp
      obtain ⟨_, hY4⟩ := hp2 hXp
      refine (habs _ hX3 hY4).trans ?_
      have hlogpos : 0 < Real.log n := Real.log_pos (by linarith [show (3 : ℝ) ≤ n by exact_mod_cast hn3])
      have hLpos : 0 < (Real.log n) ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hlogpos _
      have hL1 : (Real.log n) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
        calc (Real.log n) ^ (1 / 8 : ℝ) ≤ (n : ℝ) ^ (1 / 8 : ℝ) :=
              Real.rpow_le_rpow hlogpos.le (Real.log_le_self (by linarith)) (by norm_num)
          _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
      have h1 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
        rw [le_div_iff₀ hLpos]; linarith
      have e : (2 * C + 1) * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)
          = 2 * (C * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ))
            + (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by ring
      rw [e]; linarith
end HeckeFamilies
end

-- HeckeNormalization
section
namespace HeckeNormalization
noncomputable def frozenTau (p : ℕ) : ℤ :=
  ((Polynomial.X : Polynomial ℤ) *
    (∏ k ∈ Finset.Icc 1 p, (1 - (Polynomial.X : Polynomial ℤ) ^ k) ^ 24)).coeff p
private theorem prod_one_to_eq_range {M : Type*} [CommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∏ k ∈ Finset.Icc 1 n, f k) = ∏ i ∈ Finset.range n, f (i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)) f,
      Finset.prod_range_succ, ih]
theorem frozenTau_eq_range (p : ℕ) :
    frozenTau p = ((Polynomial.X : Polynomial ℤ) *
      (∏ i ∈ Finset.range p, (1 - (Polynomial.X : Polynomial ℤ) ^ (i + 1)) ^ 24)).coeff p := by
  unfold frozenTau
  rw [prod_one_to_eq_range]
theorem normalized_abs_le_one (p : ℕ) (hp : p.Prime)
    (h : frozenTau p ^ 2 ≤ 4 * (p : ℤ) ^ 11) :
    |(frozenTau p : ℝ) / (2 * (p : ℝ) ^ (11 / 2 : ℝ))| ≤ 1 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hR : (frozenTau p : ℝ) ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by exact_mod_cast h
  have hden : 0 < 2 * (p : ℝ) ^ (11 / 2 : ℝ) :=
    mul_pos (by norm_num) (Real.rpow_pos_of_pos hpR _)
  have hpow : ((p : ℝ) ^ (11 / 2 : ℝ)) ^ (2 : ℕ) = (p : ℝ) ^ (11 : ℕ) := by
    calc ((p : ℝ) ^ (11 / 2 : ℝ)) ^ (2 : ℕ)
        = ((p : ℝ) ^ (11 / 2 : ℝ)) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (p : ℝ) ^ ((11 / 2 : ℝ) * 2) := (Real.rpow_mul hpR.le _ _).symm
      _ = (p : ℝ) ^ (11 : ℕ) := by
        rw [show (11 / 2 : ℝ) * 2 = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [abs_div, abs_of_pos hden, div_le_one hden]
  apply (sq_le_sq₀ (abs_nonneg _) hden.le).mp
  rw [sq_abs, mul_pow, hpow]
  simpa only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] using hR
end HeckeNormalization
end

-- HeckeAssembly
section
namespace HeckeAssembly
open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux HeckeFamilies
noncomputable def coefficient (p : ℕ) : ℝ :=
  (HeckeNormalization.frozenTau p : ℝ) / (2 * (p : ℝ) ^ (11 / 2 : ℝ))
private theorem signed_count (E U W : Finset ℕ) (hU : U ⊆ E) :
    (∑ p ∈ E ∩ W, (2 * (if p ∈ U then (1 : ℝ) else 0) - 1)) =
      2 * ((U ∩ W).card : ℝ) - ((E ∩ W).card : ℝ) := by
  classical
  have hcnt : (E ∩ W).filter (fun p => p ∈ U) = U ∩ W := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_inter]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hU h.1, h.2⟩, h.1⟩⟩
  have hsum : (∑ p ∈ E ∩ W, if p ∈ U then (1 : ℝ) else 0) = ((U ∩ W).card : ℝ) := by
    calc
      _ = ∑ _p ∈ (E ∩ W).filter (fun p => p ∈ U), (1 : ℝ) := by rw [Finset.sum_filter]
      _ = _ := by simp [hcnt]
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  simp
private theorem tail_eq_markProg (E : Finset ℕ) (v : ℕ → ℝ) (J : Set ℝ)
    [DecidablePred (fun p : ℕ => v p ∈ J)] (l u q r k : ℕ) :
    (E ∩ prog l u q r).filter (fun p => k < p ∧ v p ∈ J) =
      E ∩ markProg v J (max l (k + 1)) u q r := by
  classical
  ext p
  simp only [Finset.mem_filter, Finset.mem_inter, mem_markProg, prog, Finset.mem_Icc, max_le_iff]
  constructor
  · rintro ⟨⟨hpE, ⟨⟨hl, hu⟩, hr⟩⟩, hk, hJ⟩
    exact ⟨hpE, ⟨⟨⟨⟨hl, by omega⟩, hu⟩, hr⟩, hJ⟩⟩
  · rintro ⟨hpE, ⟨⟨⟨⟨hl, hk⟩, hu⟩, hr⟩, hJ⟩⟩
    exact ⟨⟨hpE, ⟨⟨hl, hu⟩, hr⟩⟩, by omega, hJ⟩
private theorem log_scale (D : ℝ) (n : ℕ) (hl : 0 < Real.log (n : ℝ)) :
    Real.log n * (D * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ)) =
      D * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log n) ^ (7 / 8 : ℝ) := by
  calc
    _ = D * (n : ℝ) ^ (1 / 4 : ℝ) * ((Real.log n) / (Real.log n) ^ (1 / 8 : ℝ)) := by ring
    _ = _ := by
      congr 1
      apply (div_eq_iff (Real.rpow_pos_of_pos hl (1 / 8 : ℝ)).ne').mpr
      rw [← Real.rpow_add hl]
      norm_num
theorem frozen_of_shadow
    (hshadow : ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, Shadow D N)
    (hcoeff : ∀ p : ℕ, p.Prime → |coefficient p| ≤ 1) :
    (by
      classical
      exact
        let tau : ℕ → ℤ := fun j => ((Polynomial.X : Polynomial ℤ) *
          (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j
        let prog := fun (l u q r : ℕ) => (Finset.Icc l u).filter (fun p => p % q=r)
        let x := fun p : ℕ => (tau p:ℝ)/(2*(p:ℝ)^(11/2:ℝ))
        ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ n ≥ N₀, Even n →
          ∀ E : Finset ℕ, E ⊆ Finset.range (n+1) →
            ∃ U : Finset ℕ, U ⊆ E ∧ (∀ p ∈ U, n-p ∉ U) ∧
              ∀ l u q r : ℕ, l ≤ u → u ≤ n → 0 < q → r < q →
                let A := E ∩ prog l u q r
                let err := |2*((U ∩ prog l u q r).card:ℝ)-(A.card:ℝ)|
                err ≤ C*(n:ℝ)^(1/4:ℝ) ∧
                  ((∀ p ∈ E, Nat.Prime p) →
                    err ≤ C*(n:ℝ)^(1/4:ℝ)/(Real.log n)^(1/8:ℝ) ∧
                      ∀ j : ℕ, j ≤ 2*⌊(Real.log n)^(1/8:ℝ)⌋₊ →
                        |∑ p ∈ A, (2*(if p ∈ U then (1:ℝ) else 0)-1)*Real.log p*(x p)^j|
                          ≤ C*(n:ℝ)^(1/4:ℝ)*(Real.log n)^(7/8:ℝ))) := by
  classical
  obtain ⟨D, hD, N, hS⟩ := hshadow
  refine ⟨2 * D, by positivity, max 4 N, le_max_left _ _, ?_⟩
  intro n hn heven E hE
  obtain ⟨U, hU, hpair, hwin⟩ := hS n ((le_max_right 4 N).trans hn) heven E hE coefficient
  refine ⟨U, hU, hpair, ?_⟩
  intro l u q r hlu hun hq hr
  let G := D * (n : ℝ) ^ (1 / 4 : ℝ)
  let B := G / (Real.log n) ^ (1 / 8 : ℝ)
  let A := E ∩ prog l u q r
  let s (p : ℕ) := 2 * (if p ∈ U then (1 : ℝ) else 0) - 1
  have hn4 : 4 ≤ n := (le_max_left 4 N).trans hn
  have hl : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hGn : 0 ≤ G := by dsimp [G]; positivity
  have hBn : 0 ≤ B := div_nonneg hGn (Real.rpow_pos_of_pos hl _).le
  have hw := hwin Set.univ Set.ordConnected_univ l u q r hlu hun hq hr
  simp only [markProg_univ] at hw
  refine ⟨?_, ?_⟩
  · calc
      _ ≤ G := hw.1
      _ ≤ 2 * D * (n : ℝ) ^ (1 / 4 : ℝ) := by dsimp [G] at *; linarith
  intro hprime
  have hb2 : B ≤ 2 * D * (n : ℝ) ^ (1 / 4 : ℝ) / (Real.log n) ^ (1 / 8 : ℝ) := by
    calc
      _ ≤ 2 * B := by linarith
      _ = _ := by dsimp [B, G]; ring
  refine ⟨(hw.2 hprime).trans hb2, ?_⟩
  intro j _
  by_cases hj : j = 0
  · subst j
    have hz := HeckeZero.zero_from_window_bounds E U n l u q r (2 * D)
      (by positivity) hn4 hU hlu hun (fun l' hl' => by
        have hlw := (hwin Set.univ Set.ordConnected_univ l' u q r hl' hun hq hr).2 hprime
        simp only [markProg_univ] at hlw
        exact hlw.trans hb2)
    simpa only [HeckeZero.prog, pow_zero, mul_one] using hz
  · have ht (J : Set ℝ) (hJ : J.OrdConnected) (k : ℕ) (hk : k < u) :
        |∑ p ∈ A.filter (fun p => k < p ∧ coefficient p ∈ J), s p| ≤ B := by
      have hv := (hwin J hJ (max l (k + 1)) u q r (max_le hlu (by omega)) hun hq hr).2 hprime
      change |∑ p ∈ (E ∩ prog l u q r).filter (fun p => k < p ∧ coefficient p ∈ J),
        (2 * (if p ∈ U then (1 : ℝ) else 0) - 1)| ≤ B
      rw [tail_eq_markProg, signed_count _ _ _ hU]
      exact hv
    have hm := HeckeZero.log_moments_of_window_thresholds A coefficient s u B hBn
      (fun p hp => (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).1).2)
      (fun p hp => hcoeff p (hprime p (Finset.mem_inter.mp hp).1))
      (fun t _ _ k hk => ht (Set.Ici t) Set.ordConnected_Ici k hk)
      (fun t _ _ k hk => ht (Set.Iic (-t)) Set.ordConnected_Iic k hk)
      j (Nat.pos_of_ne_zero hj)
    calc
      _ ≤ 2 * (Real.log u * B) := hm
      _ ≤ 2 * (Real.log n * B) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact mul_le_mul_of_nonneg_right (HeckeZero.log_nat_mono hun) hBn
      _ = _ := by
        dsimp only [B, G]
        rw [log_scale D n hl]
        ring
end HeckeAssembly
end

-- HeckeBlockCount
section
namespace HeckeBlockCount
theorem descendants_card_le {α β : Type*} [DecidableEq β]
    (parents : Finset α) (desc : α → Finset β) (t : ℕ)
    (ht : ∀ P ∈ parents, (desc P).card ≤ t) :
    (parents.biUnion desc).card ≤ parents.card * t := by
  calc (parents.biUnion desc).card ≤ ∑ P ∈ parents, (desc P).card := Finset.card_biUnion_le
    _ ≤ ∑ _P ∈ parents, t := Finset.sum_le_sum ht
    _ = parents.card * t := by simp
noncomputable def incidence (s M b : ℝ) : ℝ :=
  s * (2 / b + 8 * M ^ 3 / b ^ 3 + 12 * M ^ 2 / b ^ 2)
theorem scale_incidence (s M t b : ℝ) (hs : 0 ≤ s) (hM : 0 ≤ M) (ht : 1 ≤ t) (hb : 0 < b) :
    incidence s M (t * b) * t ≤ incidence s (M / Real.sqrt t) b := by
  set r := Real.sqrt t
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hr : 1 ≤ r := Real.one_le_sqrt.mpr ht
  have hrpos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hr2 : r ^ 2 = t := Real.sq_sqrt htpos.le
  have h34 : r ^ 3 ≤ t ^ 2 := by
    calc r ^ 3 ≤ r ^ 4 := pow_le_pow_right₀ hr (by norm_num)
      _ = (r ^ 2) ^ 2 := by ring
      _ = t ^ 2 := by rw [hr2]
  have h3 : 8 * M ^ 3 / (t ^ 2 * b ^ 3) ≤ 8 * (M / r) ^ 3 / b ^ 3 := by
    calc 8 * M ^ 3 / (t ^ 2 * b ^ 3) ≤ 8 * M ^ 3 / (r ^ 3 * b ^ 3) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity)
            (mul_le_mul_of_nonneg_right h34 (by positivity))
      _ = 8 * (M / r) ^ 3 / b ^ 3 := by field_simp [hrpos.ne', hb.ne']
  have h2 : 12 * M ^ 2 / (t * b ^ 2) = 12 * (M / r) ^ 2 / b ^ 2 := by
    rw [← hr2]
    field_simp [hrpos.ne', hb.ne']
  unfold incidence
  calc s * (2 / (t * b) + 8 * M ^ 3 / (t * b) ^ 3 + 12 * M ^ 2 / (t * b) ^ 2) * t
      = s * (2 / b + 8 * M ^ 3 / (t ^ 2 * b ^ 3) + 12 * M ^ 2 / (t * b ^ 2)) := by
          field_simp [htpos.ne', hb.ne']
    _ ≤ s * (2 / b + 8 * (M / r) ^ 3 / b ^ 3 + 12 * (M / r) ^ 2 / b ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add (le_refl (2 / b)) h3) h2.le) hs
theorem descendants_incidence {α β : Type*} [DecidableEq β]
    (parents : Finset α) (desc : α → Finset β) (t : ℕ) (s M b : ℝ)
    (ht : 1 ≤ t) (hs : 0 ≤ s) (hM : 0 ≤ M) (hb : 0 < b)
    (hchildren : ∀ P ∈ parents, (desc P).card ≤ t)
    (hparents : (parents.card : ℝ) ≤ incidence s M ((t : ℝ) * b)) :
    ((parents.biUnion desc).card : ℝ) ≤ incidence s (M / Real.sqrt (t : ℝ)) b := by
  calc ((parents.biUnion desc).card : ℝ) ≤ (parents.card : ℝ) * (t : ℝ) := by
        exact_mod_cast descendants_card_le parents desc t hchildren
    _ ≤ incidence s M ((t : ℝ) * b) * (t : ℝ) :=
      mul_le_mul_of_nonneg_right hparents (Nat.cast_nonneg _)
    _ ≤ incidence s (M / Real.sqrt (t : ℝ)) b :=
      scale_incidence s M t b hs hM (by exact_mod_cast ht) hb
theorem indexed_descendants_incidence {α β : Type*} [DecidableEq β]
    (parents : Finset α) (child : α → ℕ → β) (t : ℕ) (s M b : ℝ)
    (ht : 1 ≤ t) (hs : 0 ≤ s) (hM : 0 ≤ M) (hb : 0 < b)
    (hparents : (parents.card : ℝ) ≤ incidence s M ((t : ℝ) * b)) :
    ((parents.biUnion (fun P => (Finset.range t).image (child P))).card : ℝ) ≤
      incidence s (M / Real.sqrt (t : ℝ)) b := by
  apply descendants_incidence parents (fun P => (Finset.range t).image (child P))
    t s M b ht hs hM hb _ hparents
  intro P _
  exact Finset.card_image_le.trans (Finset.card_range t).le
end HeckeBlockCount
end

-- HeckeEntropy
section
open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
namespace HeckeEntropy
theorem gcost_nonneg {K t : ℝ} (hK : 0 ≤ K) (ht : 0 < t) : 0 ≤ gcost K t := by
  unfold gcost
  split
  · positivity
  · apply mul_nonneg hK (Real.log_nonneg _)
    have : 0 < 1 / t := by positivity
    linarith
theorem gcost_scale (a K t : ℝ) : gcost (a * K) t = a * gcost K t := by
  unfold gcost
  split <;> ring
theorem colour_families {ι : Type*} (K : ℝ) (hK : 0 < K) (ent : EntropyProp K)
    (X : Finset ℕ) (I : Finset ι) (F : ι → Finset (Finset ℕ)) (D : ι → Finset ℕ → ℝ)
    (hF : ∀ i ∈ I, ∀ S ∈ F i, S ⊆ X ∧ S.Nonempty ∧ 0 < D i S)
    (hcost : ∑ i ∈ I, ∑ S ∈ F i, gcost K (D i S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ)/5) :
    ∃ ψ : ℕ → ℤ, (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
      X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
      ∀ i ∈ I, ∀ S ∈ F i, |((∑ k ∈ S, ψ k : ℤ) : ℝ)| ≤ D i S := by
  classical
  let U := I.biUnion F
  have sel : ∀ S ∈ U, ∃ i ∈ I, S ∈ F i ∧ ∀ j ∈ I, S ∈ F j → D i S ≤ D j S := by
    intro S hS
    obtain ⟨j,hj,hSj⟩ := Finset.mem_biUnion.mp hS
    have ne : (I.filter (S ∈ F ·)).Nonempty := ⟨j,Finset.mem_filter.mpr ⟨hj,hSj⟩⟩
    obtain ⟨i,hi,hmin⟩ := Finset.exists_min_image (I.filter (S ∈ F ·)) (fun i => D i S) ne
    obtain ⟨hiI,hiS⟩ := Finset.mem_filter.mp hi
    exact ⟨i,hiI,hiS,fun j hj hSj => hmin j (Finset.mem_filter.mpr ⟨hj,hSj⟩)⟩
  choose index hindex hmem hmin using sel
  let tol (S : Finset ℕ) := if h : S ∈ U then D (index S h) S else 1
  let c (i : ι) (S : Finset ℕ) := gcost K (D i S / Real.sqrt (S.card : ℝ))
  have htol : ∀ S ∈ U, S ⊆ X ∧ S.Nonempty ∧ 0 < tol S := by
    intro S hS
    simpa only [tol,dite_eq_left hS] using hF _ (hindex S hS) _ (hmem S hS)
  have c0 : ∀ i ∈ I, ∀ S ∈ F i, 0 ≤ c i S := by
    intro i hi S hS
    obtain ⟨_,hne,hp⟩ := hF i hi S hS
    have hcard : 0 < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
    exact gcost_nonneg hK.le (div_pos hp (Real.sqrt_pos.mpr hcard))
  have e : ∑ S ∈ U, gcost K (tol S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ)/5 := by
    calc ∑ S ∈ U, gcost K (tol S / Real.sqrt (S.card : ℝ))
        ≤ ∑ S ∈ U, ∑ i ∈ I, if S ∈ F i then c i S else 0 := by
          apply Finset.sum_le_sum
          intro S hS
          have hsum := Finset.single_le_sum (s := I)
            (f := fun i => if S ∈ F i then c i S else 0)
            (fun i hi => by split <;> rename_i h <;> first | exact c0 i hi S h | exact le_rfl)
            (hindex S hS)
          simpa only [tol,dite_eq_left hS,ite_eq_left (hmem S hS),c] using hsum
      _ = ∑ i ∈ I, ∑ S ∈ F i, c i S := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i hi
          rw [← Finset.sum_filter]
          congr 1
          ext S
          simp only [Finset.mem_filter]
          exact ⟨And.right,fun h => ⟨Finset.mem_biUnion.mpr ⟨i,hi,h⟩,h⟩⟩
      _ ≤ _ := hcost
  obtain ⟨ψ, hp, hs, hc, hψ⟩ := ent X U tol htol e
  refine ⟨ψ,hp,hs,hc,?_⟩
  intro i hi S hS
  have hm : S ∈ U := Finset.mem_biUnion.mpr ⟨i,hi,hS⟩
  exact (hψ S hm).trans (by simpa only [tol,dite_eq_left hm] using hmin S hm i hi hS)
theorem depth_budget (K W M : ℝ) (hK : 0 < K) (hW : 0 < W) (hM : 0 ≤ M) :
    ∃ D : ℕ → ℝ, (∀ e, 0 < D e) ∧
      (∀ E : ℕ, ∑ e ∈ Finset.range E, D e ≤
        75 * (Real.log (2750 * (W * K) + 3) + 16) *
          Real.sqrt ((11000 * (W * K) + 1) * (M+1))) ∧
      ∀ (s : ℝ) (N : ℕ → ℝ), 0 ≤ s → (∀ e, 0 ≤ N e) →
        (∀ e, N e ≤ HeckeBlockCount.incidence s M ((2 : ℝ)^e)) → ∀ E : ℕ,
        ∑ e ∈ Finset.range E, N e * gcost K (D e / Real.sqrt ((2 : ℝ)^e)) ≤ s / (5 * W) := by
  let A := 2750 * (W*K) + 3
  let T := 11000 * (W*K) + 1
  let μ := T * (M+1)
  have hWK : 0 < W*K := mul_pos hW hK
  have hA : 3 ≤ A := by dsimp [A]; linarith
  have hT : 0 < T := by dsimp [T]; linarith
  have hμ : 0 < μ := mul_pos hT (by linarith)
  obtain ⟨ρ,hr4,hrlo,_⟩ := round_assembly_rho
  have hr : 1 < ρ := by linarith
  have hg : 2*(1+ρ)/(ρ-1) ≤ 25 := by rw [div_le_iff₀ (by linarith)]; linarith
  obtain ⟨x,hx,hx4⟩ := round_assembly_fourth μ hμ
  have hu : ∀ e : ℕ, 0 < x * ρ ^ e := fun e => mul_pos hx (pow_pos (by linarith) _)
  have h4 : ∀ e : ℕ, (2 : ℝ)^e = μ*(x*ρ^e)^4 := by
    intro e
    rw [mul_pow,hx4,← pow_mul,mul_comm e 4,pow_mul,hr4]
    field_simp [hμ.ne']
  let D (e : ℕ) := round_assembly_lam A (x*ρ^e) * Real.sqrt ((2 : ℝ)^e)
  refine ⟨D,fun e => mul_pos (round_assembly_lam_pos A _ hA (hu e)) (by positivity),?_,?_⟩
  · intro E
    have h := round_assembly_Dsum ρ x μ A hr hg hx hμ hA h4 E
    dsimp [D,A,μ,T] at *
    linarith only [h]
  · intro s N hs hN hcount E
    have h := round_assembly_costsum (W*K) A T ρ x μ M s hWK rfl rfl hr hg hx hM rfl hs h4
      N hN hcount E
    apply (le_div_iff₀ (by positivity : 0 < 5*W)).mpr
    have hscale : W * (∑ e ∈ Finset.range E, N e * gcost K (D e / Real.sqrt ((2 : ℝ)^e))) =
        ∑ e ∈ Finset.range E, N e * gcost (W*K) (round_assembly_lam A (x*ρ^e)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      have hsq : 0 < Real.sqrt ((2 : ℝ)^e) := by positivity
      dsimp only [D]
      rw [gcost_scale,mul_div_cancel_right₀ _ hsq.ne']
      ring
    linarith only [hscale,h]
theorem counted_families {ι : Type*} (K : ℝ) (hK : 0 < K) (ent : EntropyProp K)
    (X : Finset ℕ) (I : Finset ι) (F : ι → Finset (Finset ℕ)) (W M : ι → ℝ) (E : ℕ)
    (hW : ∀ i, 0 < W i) (hM : ∀ i, 0 ≤ M i) (hsum : ∑ i ∈ I, (W i)⁻¹ ≤ 1)
    (hF : ∀ i ∈ I, ∀ S ∈ F i, S ⊆ X ∧ ∃ e < E, S.card = 2 ^ e)
    (hN : ∀ i ∈ I, ∀ e : ℕ,
      ((F i).filter (fun S => Nat.log 2 S.card = e)).card ≤
        HeckeBlockCount.incidence (X.card : ℝ) (M i) ((2 : ℝ)^e)) :
    ∃ (D : ι → ℕ → ℝ) (ψ : ℕ → ℤ), (∀ i e, 0 < D i e) ∧
      (∀ i L, ∑ e ∈ Finset.range L, D i e ≤
        75 * (Real.log (2750 * (W i * K) + 3) + 16) *
        Real.sqrt ((11000 * (W i * K) + 1) * (M i+1))) ∧
      (∀ k, ψ k = 0 ∨ ψ k = 1 ∨ ψ k = -1) ∧ (∀ k, ψ k ≠ 0 → k ∈ X) ∧
      X.card ≤ 10 * (X.filter (fun k => ψ k ≠ 0)).card ∧
      ∀ i ∈ I, ∀ S ∈ F i, |((∑ k ∈ S, ψ k : ℤ) : ℝ)| ≤ D i (Nat.log 2 S.card) := by
  classical
  choose D hD hDs hDc using fun i => depth_budget K (W i) (M i) hK (hW i) (hM i)
  let d (i : ι) (S : Finset ℕ) := D i (Nat.log 2 S.card)
  have info : ∀ i ∈ I, ∀ S ∈ F i, S ⊆ X ∧ S.Nonempty ∧ 0 < d i S := by
    intro i hi S hS
    obtain ⟨hsub,e,_,he⟩ := hF i hi S hS
    exact ⟨hsub,Finset.card_pos.mp (he ▸ (by positivity)),hD i _⟩
  have onecost : ∀ i ∈ I, ∑ S ∈ F i, gcost K (d i S / Real.sqrt (S.card : ℝ))
      ≤ (X.card : ℝ) / (5 * W i) := by
    intro i hi
    let f (e : ℕ) := gcost K (D i e / Real.sqrt ((2 : ℝ)^e))
    have hm : ∀ S ∈ F i, Nat.log 2 S.card ∈ Finset.range E := by
      intro S hS
      obtain ⟨_,e,he,her⟩ := hF i hi S hS
      simp only [her,Nat.log_pow (by norm_num : 1 < 2),Finset.mem_range]
      exact he
    calc ∑ S ∈ F i, gcost K (d i S / Real.sqrt (S.card : ℝ))
        = ∑ S ∈ F i, f (Nat.log 2 S.card) := by
          apply Finset.sum_congr rfl
          intro S hS
          obtain ⟨_,e,_,her⟩ := hF i hi S hS
          simp only [d,f,her,Nat.log_pow (by norm_num : 1 < 2),Nat.cast_pow,Nat.cast_ofNat]
      _ = ∑ e ∈ Finset.range E, (((F i).filter (fun S => Nat.log 2 S.card = e)).card : ℝ) * f e := by
          rw [← Finset.sum_fiberwise_of_maps_to hm]
          apply Finset.sum_congr rfl
          intro e _
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_congr rfl (fun S hS => by rw [(Finset.mem_filter.mp hS).2])
      _ ≤ _ := hDc i X.card _ (Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (hN i hi) E
  have budget : ∑ i ∈ I, ∑ S ∈ F i, gcost K (d i S / Real.sqrt (S.card : ℝ)) ≤ (X.card : ℝ)/5 := by
    calc _ ≤ ∑ i ∈ I, (X.card : ℝ)/(5 * W i) := Finset.sum_le_sum onecost
      _ = ((X.card : ℝ)/5) * ∑ i ∈ I, (W i)⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i _
          ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hsum
  obtain ⟨ψ,h1,h2,h3,h4⟩ := colour_families K hK ent X I F d info budget
  exact ⟨D,ψ,hD,hDs,h1,h2,h3,h4⟩
end HeckeEntropy
end

-- HeckeMarked
section
namespace HeckeMarked
open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
private def key (v : ℕ → ℝ) (p : ℕ) : ℝ ×ₗ ℕ := toLex (v p, p)
private theorem key_inj (v : ℕ → ℝ) : Function.Injective (key v) :=
  fun _ _ h => congrArg (fun z : ℝ ×ₗ ℕ => (ofLex z).2) h
private noncomputable def sortedKeys (v : ℕ → ℝ) (S : Finset ℕ) :
    Fin S.card ≃o ↥(S.image (key v)) :=
  (S.image (key v)).orderIsoOfFin (Finset.card_image_of_injective _ (key_inj v))
noncomputable def enumPoint (v : ℕ → ℝ) (S : Finset ℕ) (i : ℕ) : ℕ :=
  if hi : i < S.card then (ofLex ((sortedKeys v S ⟨i, hi⟩).val)).2 else 0
private theorem key_enum (v : ℕ → ℝ) (S : Finset ℕ) (i : ℕ) (hi : i < S.card) :
    key v (enumPoint v S i) = (sortedKeys v S ⟨i, hi⟩).val := by
  obtain ⟨p, _, hp⟩ := Finset.mem_image.mp (sortedKeys v S ⟨i, hi⟩).property
  simp only [enumPoint, dite_eq_left hi, ← hp]
  rfl
theorem enum_inj (v : ℕ → ℝ) (S : Finset ℕ) :
    Set.InjOn (enumPoint v S) (↑(Finset.range S.card) : Set ℕ) := by
  intro i hi j hj hij
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  have hh := congrArg (key v) hij
  rw [key_enum v S i hi', key_enum v S j hj'] at hh
  exact congrArg Fin.val ((sortedKeys v S).injective (Subtype.ext hh))
theorem enum_mem (v : ℕ → ℝ) (S : Finset ℕ) (i : ℕ) (hi : i < S.card) :
    enumPoint v S i ∈ S := by
  obtain ⟨p, hp, hv⟩ := Finset.mem_image.mp (sortedKeys v S ⟨i, hi⟩).property
  exact (key_inj v (hv.trans (key_enum v S i hi).symm)) ▸ hp
theorem enum_image (v : ℕ → ℝ) (S : Finset ℕ) :
    (Finset.range S.card).image (enumPoint v S) = S := by
  apply Finset.eq_of_subset_of_card_le
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    exact enum_mem v S i (Finset.mem_range.mp hi)
  · rw [Finset.card_image_of_injOn (enum_inj v S), Finset.card_range]
theorem enum_mark_mono (v : ℕ → ℝ) (S : Finset ℕ) {i j : ℕ} (hi : i < S.card)
    (hj : j < S.card) (hij : i ≤ j) : v (enumPoint v S i) ≤ v (enumPoint v S j) := by
  have hh : (sortedKeys v S ⟨i, hi⟩).val ≤ (sortedKeys v S ⟨j, hj⟩).val :=
    (sortedKeys v S).monotone (show (⟨i, hi⟩ : Fin S.card) ≤ ⟨j, hj⟩ from hij)
  rw [← key_enum v S i hi, ← key_enum v S j hj] at hh
  exact Prod.Lex.monotone_fst _ _ hh
noncomputable def markedBlock (v : ℕ → ℝ) (S : Finset ℕ) (d j : ℕ) : Finset ℕ :=
  (blk (Finset.range S.card) d j).image (enumPoint v S)
noncomputable def children (v : ℕ → ℝ) (S : Finset ℕ) (d : ℕ) : Finset (Finset ℕ) :=
  (Finset.range (S.card / 2 ^ d)).image (markedBlock v S d)
noncomputable def role_depth_family (v : ℕ → ℝ) (parents : Finset (Finset ℕ)) (h : ℕ) :
    Finset (Finset ℕ) :=
  (parents.filter (fun S => h ≤ Nat.log 2 S.card)).biUnion
    (fun S => children v S (Nat.log 2 S.card - h))
theorem child_subset (v : ℕ → ℝ) (S : Finset ℕ) (d j : ℕ) :
    markedBlock v S d j ⊆ S := by
  intro p hp
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
  exact enum_mem v S i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)
theorem child_card (v : ℕ → ℝ) (S : Finset ℕ) (d j : ℕ)
    (hfull : (j + 1) * 2 ^ d ≤ S.card) : (markedBlock v S d j).card = 2 ^ d := by
  unfold markedBlock
  have hinj : Set.InjOn (enumPoint v S) (↑(blk (Finset.range S.card) d j) : Set ℕ) :=
    (enum_inj v S).mono (Finset.filter_subset _ _)
  rw [Finset.card_image_of_injOn hinj]
  exact dyadic_blocks.1 _ d j (by simpa using hfull)
theorem children_card_le (v : ℕ → ℝ) (S : Finset ℕ) (d : ℕ) :
    (children v S d).card ≤ S.card / 2 ^ d := by
  simpa [children] using (Finset.card_image_le (s := Finset.range (S.card / 2 ^ d))
    (f := markedBlock v S d))
theorem mem_children (v : ℕ → ℝ) (S : Finset ℕ) (d j : ℕ)
    (hfull : (j + 1) * 2 ^ d ≤ S.card) : markedBlock v S d j ∈ children v S d :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr ((Nat.le_div_iff_mul_le (by positivity)).2 hfull))
theorem children_cases {v : ℕ → ℝ} {S T : Finset ℕ} {d : ℕ} (hT : T ∈ children v S d) :
    T ⊆ S ∧ T.card = 2 ^ d := by
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hT
  exact ⟨child_subset v S d j, child_card v S d j
    ((Nat.le_div_iff_mul_le (by positivity)).1 (Finset.mem_range.mp hj))⟩
theorem threshold_decomposition (v : ℕ → ℝ) (S : Finset ℕ) (P : ℝ → Prop) [DecidablePred P]
    (hconv : ∀ {x y z : ℝ}, x ≤ y → y ≤ z → P x → P z → P y) :
    ∃ T : Finset (ℕ × ℕ),
      (∀ p ∈ T, (p.2 + 1) * 2 ^ p.1 ≤ S.card) ∧
      (∀ d : ℕ, (T.filter (fun p => p.1 = d)).card ≤ 2) ∧
      ∀ f : ℕ → ℤ, (∑ k ∈ S.filter (fun k => P (v k)), f k) =
        ∑ p ∈ T, ∑ k ∈ markedBlock v S p.1 p.2, f k := by
  classical
  let R := Finset.range S.card
  let Z := R.filter (fun i => P (v (enumPoint v S i)))
  have himg : Z.image (enumPoint v S) = S.filter (fun k => P (v k)) := by
    ext k
    constructor
    · intro hk
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨hiR, hip⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨enum_mem v S i (Finset.mem_range.mp hiR), hip⟩
    · intro hk
      obtain ⟨hkS, hkp⟩ := Finset.mem_filter.mp hk
      rw [← enum_image v S] at hkS
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hkS
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hkp⟩, rfl⟩
  by_cases hZ : Z.Nonempty
  · let l := Z.min' hZ
    let u := Z.max' hZ
    have hil := Finset.mem_filter.mp (Z.min'_mem hZ)
    have hiu := Finset.mem_filter.mp (Z.max'_mem hZ)
    have hseg : Z = R ∩ Finset.Icc l u := by
      ext i
      constructor
      · intro hi
        exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hi).1,
          Finset.mem_Icc.mpr ⟨Z.min'_le i hi, Z.le_max' i hi⟩⟩
      · intro hi
        obtain ⟨hiR, hir⟩ := Finset.mem_inter.mp hi
        obtain ⟨hli, hiu'⟩ := Finset.mem_Icc.mp hir
        apply Finset.mem_filter.mpr
        refine ⟨hiR, hconv ?_ ?_ hil.2 hiu.2⟩
        · exact enum_mark_mono v S (Finset.mem_range.mp hil.1) (Finset.mem_range.mp hiR) hli
        · exact enum_mark_mono v S (Finset.mem_range.mp hiR) (Finset.mem_range.mp hiu.1) hiu'
    obtain ⟨T, hfull, htwo, hsum⟩ := dyadic_blocks.2 R l u
    refine ⟨T, ?_, htwo, ?_⟩
    · simpa [R] using hfull
    · intro f
      rw [← himg, Finset.sum_image
        (fun i hi j hj h => enum_inj v S (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 h)]
      change (∑ i ∈ Z, f (enumPoint v S i)) = _
      rw [hseg, hsum (fun i => f (enumPoint v S i))]
      refine Finset.sum_congr rfl fun p _ => ?_
      unfold markedBlock
      have hinj : Set.InjOn (enumPoint v S) (↑(blk (Finset.range S.card) p.1 p.2) : Set ℕ) :=
        (enum_inj v S).mono (Finset.filter_subset _ _)
      rw [Finset.sum_image (fun _ hi _ hj h => hinj hi hj h)]
  · refine ⟨∅, by simp, by simp, ?_⟩
    intro f
    rw [← himg, Finset.not_nonempty_iff_eq_empty.mp hZ]
    simp
end HeckeMarked
end

-- HeckeEntropyFamilies
section
open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
open HeckeMarked HeckeBlockCount
namespace HeckeEntropy
noncomputable def parents (ν : ℝ) (V : Finset ℕ) : Finset (Finset ℕ) := by
  classical
  exact V.powerset.filter (round_assembly_P ν V)
theorem parent_mem {ν : ℝ} {V S : Finset ℕ} (hp : round_assembly_P ν V S) : S ∈ parents ν V := by
  classical
  obtain ⟨_,_,_,_,_,_,_,_,_,_,hsub,_⟩ := round_assembly_P_unpack dyadic_blocks ν V S hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hsub,hp⟩
theorem parent_power {ν : ℝ} {V S : Finset ℕ} (hS : S ∈ parents ν V) :
    S.card = 2 ^ Nat.log 2 S.card := by
  classical
  obtain ⟨_,_,_,_,_,_,_,_,he,hlog,_,_⟩ :=
    round_assembly_P_unpack dyadic_blocks ν V S (Finset.mem_filter.mp hS).2
  rwa [hlog]
theorem role_info (v : ℕ → ℝ) (n h : ℕ) (ν : ℝ) (V X : Finset ℕ)
    (hVX : V ⊆ X) (hXn : X ⊆ Finset.range (n+1)) (S : Finset ℕ)
    (hS : S ∈ role_depth_family v (parents ν V) h) :
    S ⊆ X ∧ ∃ e < n+2, S.card = 2^e := by
  classical
  obtain ⟨P,hP,hSP⟩ := Finset.mem_biUnion.mp hS
  obtain ⟨hPar,hh⟩ := Finset.mem_filter.mp hP
  have hPV : P ⊆ V := Finset.mem_powerset.mp (Finset.mem_filter.mp hPar).1
  obtain ⟨hsP,hcard⟩ := children_cases hSP
  refine ⟨hsP.trans (hPV.trans hVX),Nat.log 2 P.card - h,?_,hcard⟩
  have hlog := Nat.log_le_self 2 P.card
  have hpc := Finset.card_le_card ((hPV.trans hVX).trans hXn)
  rw [Finset.card_range] at hpc
  omega
theorem role_count (v : ℕ → ℝ) (P : Finset (Finset ℕ)) (s M : ℝ) (hs : 0 ≤ s) (hM : 0 ≤ M)
    (hpow : ∀ S ∈ P, S.card = 2 ^ Nat.log 2 S.card)
    (hcount : ∀ e : ℕ, (((P.filter (fun S => Nat.log 2 S.card = e)).card : ℕ) : ℝ)
      ≤ incidence s M ((2 : ℝ)^e)) (h e : ℕ) :
    (((role_depth_family v P h).filter (fun S => Nat.log 2 S.card = e)).card : ℝ)
      ≤ incidence s (M / Real.sqrt ((2:ℝ)^h)) ((2:ℝ)^e) := by
  classical
  let Q := P.filter (fun S => Nat.log 2 S.card = h+e)
  have sub : ((role_depth_family v P h).filter (fun S => Nat.log 2 S.card = e)) ⊆
      Q.biUnion (fun S => children v S e) := by
    intro S hS
    obtain ⟨hSf,hSe⟩ := Finset.mem_filter.mp hS
    obtain ⟨T,hT,hST⟩ := Finset.mem_biUnion.mp hSf
    obtain ⟨hTP,hTh⟩ := Finset.mem_filter.mp hT
    have hSc := (children_cases hST).2
    rw [hSc,Nat.log_pow (by norm_num : 1 < 2)] at hSe
    exact Finset.mem_biUnion.mpr ⟨T,Finset.mem_filter.mpr ⟨hTP,by omega⟩,hSe ▸ hST⟩
  have hQ : (Q.card : ℝ) ≤ incidence s M (((2^h : ℕ) : ℝ) * (2:ℝ)^e) := by
    simpa only [Q,pow_add,Nat.cast_pow,Nat.cast_ofNat] using hcount (h+e)
  have hchildren : ∀ T ∈ Q, (children v T e).card ≤ 2^h := by
    intro T hT
    obtain ⟨htp,hte⟩ := Finset.mem_filter.mp hT
    have hh := hpow T htp
    rw [hte,pow_add] at hh
    refine (children_card_le v T e).trans ?_
    rw [hh,Nat.mul_div_cancel _ (by positivity : 0 < 2^e)]
  have hfin := descendants_incidence Q (fun S => children v S e) (2^h) s M ((2:ℝ)^e)
    (Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) _)) hs hM (by positivity) hchildren hQ
  rw [Nat.cast_pow,Nat.cast_ofNat] at hfin
  refine le_trans ?_ hfin
  exact_mod_cast Finset.card_le_card sub
end HeckeEntropy
end

-- HeckeMarkedWindow
section
namespace HeckeMarked
open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
theorem marked_parent_bound (v : ℕ → ℝ) (S : Finset ℕ) (e : ℕ) (hcard : S.card = 2 ^ e)
    (P : ℝ → Prop) [DecidablePred P]
    (hconv : ∀ {x y z : ℝ}, x ≤ y → y ≤ z → P x → P z → P y)
    (f : ℕ → ℤ) (D : ℕ → ℕ → ℝ) (hD : ∀ h d, 0 ≤ D h d)
    (hchild : ∀ d j : ℕ, (j + 1) * 2 ^ d ≤ S.card →
      |((∑ k ∈ markedBlock v S d j, f k : ℤ) : ℝ)| ≤ D (e - d) d) :
    |((∑ k ∈ S.filter (fun k => P (v k)), f k : ℤ) : ℝ)| ≤
      2 * ∑ d ∈ Finset.range (e + 1), D (e - d) d := by
  classical
  obtain ⟨T, hfull, htwo, hsum⟩ := threshold_decomposition v S P hconv
  rw [hsum f, Int.cast_sum]
  have hmap (p : ℕ × ℕ) (hp : p ∈ T) : p.1 ∈ Finset.range (e + 1) := by
    have hpow : 2 ^ p.1 ≤ 2 ^ e := by
      rw [← hcard]
      exact (Nat.le_mul_of_pos_left _ (by omega : 0 < p.2 + 1)).trans (hfull _ hp)
    have hle : p.1 ≤ e := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hle)
  calc
    _ ≤ ∑ p ∈ T, |((∑ k ∈ markedBlock v S p.1 p.2, f k : ℤ) : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ T, D (e - p.1) p.1 :=
      Finset.sum_le_sum fun p hp => hchild p.1 p.2 (hfull p hp)
    _ = ∑ d ∈ Finset.range (e + 1), ∑ p ∈ T.filter (fun p => p.1 = d), D (e - p.1) p.1 :=
      (Finset.sum_fiberwise_of_maps_to hmap _).symm
    _ ≤ ∑ d ∈ Finset.range (e + 1), 2 * D (e - d) d := by
      refine Finset.sum_le_sum fun d _ => ?_
      calc
        _ = ∑ _p ∈ T.filter (fun p => p.1 = d), D (e - d) d :=
          Finset.sum_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        _ = ((T.filter (fun p => p.1 = d)).card : ℝ) * D (e - d) d := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast htwo d) (hD _ _)
    _ = _ := (Finset.mul_sum _ _ _).symm
private theorem diagonal_budget (L H : ℕ) (D : ℕ → ℕ → ℝ) (hD : ∀ h d, 0 ≤ D h d) :
    (∑ e ∈ Finset.range L, if e ≤ H then ∑ d ∈ Finset.range (e + 1), D (e - d) d else 0)
      ≤ ∑ h ∈ Finset.range (H + 1), ∑ d ∈ Finset.range L, D h d := by
  classical
  let R := (Finset.range L).filter (fun e => e ≤ H)
  let V := (R ×ˢ Finset.range L).filter (fun p : ℕ × ℕ => p.2 ≤ p.1)
  have hsum : (∑ p ∈ V, D (p.1 - p.2) p.2) =
      ∑ e ∈ Finset.range L, if e ≤ H then ∑ d ∈ Finset.range (e + 1), D (e - d) d else 0 := by
    rw [← Finset.sum_filter]
    change _ = ∑ e ∈ R, ∑ d ∈ Finset.range (e + 1), D (e - d) d
    simp only [V, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun e he => ?_
    have hel : e < L := Finset.mem_range.mp (Finset.mem_filter.mp he).1
    have heq : (Finset.range L).filter (fun d => d ≤ e) = Finset.range (e + 1) := by
      ext d
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [← Finset.sum_filter, heq]
  let shift (p : ℕ × ℕ) := (p.1 - p.2, p.2)
  have hinfo (p : ℕ × ℕ) (hp : p ∈ V) : p.2 ≤ p.1 ∧ p.1 ≤ H ∧ p.2 < L := by
    obtain ⟨hprod, hle⟩ := Finset.mem_filter.mp hp
    obtain ⟨he, hd⟩ := Finset.mem_product.mp hprod
    exact ⟨hle, (Finset.mem_filter.mp he).2, Finset.mem_range.mp hd⟩
  have hinj : Set.InjOn shift (↑V : Set (ℕ × ℕ)) := by
    rintro ⟨e, d⟩ h1 ⟨e', d'⟩ h2 h
    have ha := (hinfo _ h1).1
    have hb := (hinfo _ h2).1
    change (e - d, d) = (e' - d', d') at h
    have h3 := congrArg Prod.snd h
    have h4 := congrArg Prod.fst h
    simp only at ha hb h3 h4
    congr 1
    omega
  have hmaps : V.image shift ⊆ Finset.range (H + 1) ×ˢ Finset.range L := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨_, h1, h2⟩ := hinfo q hq
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by change q.1 - q.2 < H + 1; omega),
      Finset.mem_range.mpr h2⟩
  rw [← hsum, ← Finset.sum_product']
  exact Finset.sum_le_sum_of_injOn shift hinj hmaps (fun _ _ => le_rfl)
    (fun p _ _ => hD p.1 p.2)
theorem window_bound (n : ℕ) (a : ℝ) (D : ℕ → ℕ → ℝ) (hD : ∀ h d, 0 ≤ D h d)
    (v : ℕ → ℝ) (V : Finset ℕ) (hV : V.card ≤ n + 1) (f : ℕ → ℤ)
    (hf : ∀ k, f k = 0 ∨ f k = 1 ∨ f k = -1)
    (hc : ∀ q r e j : ℕ, 0 < q → a ≤ (2 : ℝ) ^ e →
      (j + 1) * 2 ^ e ≤ (V.filter (fun k => k % q = r)).card →
      let S := blk (V.filter (fun k => k % q = r)) e j
      ∀ d b : ℕ, (b + 1) * 2 ^ d ≤ S.card →
        |((∑ k ∈ markedBlock v S d b, f k : ℤ) : ℝ)| ≤ D (e - d) d)
    (P : ℝ → Prop) [DecidablePred P]
    (hconv : ∀ {x y z : ℝ}, x ≤ y → y ≤ z → P x → P z → P y)
    (l u q r : ℕ) (hq : 0 < q) :
    |((∑ k ∈ (V ∩ prog l u q r).filter (fun k => P (v k)), f k : ℤ) : ℝ)| ≤
      2 * (∑ e ∈ Finset.range (n + 2), if (2 : ℝ) ^ e < a then (2 : ℝ) ^ e else 0) +
        4 * ∑ h ∈ Finset.range (Nat.log 2 (n + 1) + 1), ∑ d ∈ Finset.range (n + 2), D h d := by
  classical
  let H := Nat.log 2 (n + 1)
  let Dl (e : ℕ) := if e ≤ H then 2 * ∑ d ∈ Finset.range (e + 1), D (e - d) d else 0
  let g (k : ℕ) := if P (v k) then f k else 0
  have hDl (e : ℕ) : 0 ≤ Dl e := by
    dsimp [Dl]
    split
    · exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun d _ => hD _ d)
    · exact le_rfl
  have hg (k : ℕ) : g k = 0 ∨ g k = 1 ∨ g k = -1 := by
    by_cases h : P (v k) <;> simp [g, h, hf k]
  have hblk (q' r' e j : ℕ) (hq' : 0 < q') (ha : a ≤ (2 : ℝ) ^ e)
      (hfull : (j + 1) * 2 ^ e ≤ (V.filter (fun k => k % q' = r')).card) :
      |((∑ k ∈ blk (V.filter (fun k => k % q' = r')) e j, g k : ℤ) : ℝ)| ≤ Dl e := by
    let S := blk (V.filter (fun k => k % q' = r')) e j
    have hSc : S.card = 2 ^ e := dyadic_blocks.1 _ _ _ hfull
    have hs : 2 ^ e ≤ n + 1 :=
      (Nat.le_mul_of_pos_left _ (by omega : 0 < j + 1)).trans
        (hfull.trans ((Finset.card_filter_le _ _).trans hV))
    have heH : e ≤ H := (Nat.le_log_iff_pow_le (by decide : 1 < 2) (by omega : n + 1 ≠ 0)).2 hs
    have hh := marked_parent_bound v S e hSc P hconv f D hD (hc q' r' e j hq' ha hfull)
    simpa only [S, g, Dl, ite_eq_left heH, Finset.sum_filter] using hh
  have result := round_assembly_window dyadic_blocks n a Dl hDl g hg V hV hblk l u q r hq
  have hcost : (∑ e ∈ Finset.range (n + 2), Dl e) ≤
      2 * ∑ h ∈ Finset.range (H + 1), ∑ d ∈ Finset.range (n + 2), D h d := by
    have expand : (∑ e ∈ Finset.range (n + 2), Dl e) =
        2 * ∑ e ∈ Finset.range (n + 2),
          if e ≤ H then ∑ d ∈ Finset.range (e + 1), D (e - d) d else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e ≤ H <;> simp [Dl, he]
    rw [expand]
    exact mul_le_mul_of_nonneg_left (diagonal_budget _ _ _ hD) (by norm_num)
  rw [Finset.sum_filter]
  change |((∑ k ∈ V ∩ prog l u q r, g k : ℤ) : ℝ)| ≤ _
  dsimp only [H] at hcost
  linarith
end HeckeMarked
end

-- HeckeDepth
section
open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
namespace HeckeDepth
noncomputable section
private def r : ℝ := 33 / 32
private def d : ℝ := 9 / 8
private def a : ℝ := r^2
private def b : ℝ := a / d
def weight (h : ℕ) : ℝ := 128 * r^h
theorem weight_pos (h : ℕ) : 0 < weight h := by unfold weight r; positivity
theorem weight_budget (H : ℕ) :
    2 * (∑ h ∈ Finset.range H, (weight h)⁻¹) ≤ 1 := by
  have e (h : ℕ) : (weight h)⁻¹ = (1/128 : ℝ) * (32/33 : ℝ)^h := by
    simp only [weight, r, mul_inv_rev, ← inv_pow]
    norm_num
    ring
  simp_rw [e]
  rw [← Finset.mul_sum]
  have h := geom_sum_mul_neg (32/33 : ℝ) H
  have hp : 0 ≤ (32/33 : ℝ)^H := by positivity
  linarith
private theorem depth_decay (h : ℕ) :
    d^h ≤ Real.sqrt (Real.sqrt ((2:ℝ)^h)) := by
  apply Real.le_sqrt_of_sq_le
  apply Real.le_sqrt_of_sq_le
  calc ((d^h) ^ 2) ^ 2 = (d^4)^h := by
         rw [← pow_mul, ← pow_mul, ← pow_mul]
         congr 1
         omega
    _ ≤ (2:ℝ)^h := pow_le_pow_left₀ (by norm_num [d]) (by norm_num [d]) h
private def majorant (K : ℝ) : ℝ := 75 * (2750*128*K+19) * (11000*128*K+1)
private theorem majorant_pos {K : ℝ} (hK : 0<K) : 0 < majorant K := by
  unfold majorant
  positivity
private theorem term_le (h : ℕ) (K M : ℝ) (hK : 0<K) (hM : 0≤M) :
    75 * (Real.log (2750*(weight h*K)+3) + 16) *
       Real.sqrt ((11000*(weight h*K)+1) * (M/Real.sqrt ((2:ℝ)^h)+1))
      ≤ majorant K * (a^h + b^h * Real.sqrt M) := by
  have hr : 1 ≤ r^h := one_le_pow₀ (by norm_num [r])
  have hd : 0 < d^h := pow_pos (by norm_num [d]) _
  have hw := weight_pos h
  have hlog : Real.log (2750*(weight h*K)+3) + 16 ≤ (2750*128*K+19)*r^h := by
    have e := Real.log_le_self (show 0 ≤ 2750*(weight h*K)+3 by positivity)
    unfold weight at *
    nlinarith
  have hr1 : Real.sqrt (11000*(weight h*K)+1) ≤ (11000*128*K+1)*r^h := by
    have hj : 1 ≤ 11000*(weight h*K)+1 := by nlinarith [mul_pos hw hK]
    have e := Real.sqrt_le_self_iff.mpr (Or.inr hj)
    unfold weight at *
    nlinarith
  have hj0 : 0 < Real.sqrt ((2:ℝ)^h) := by positivity
  have hr2 : Real.sqrt (M/Real.sqrt ((2:ℝ)^h)+1) ≤ 1+Real.sqrt M/d^h := by
    have small : Real.sqrt (M/Real.sqrt ((2:ℝ)^h)) ≤ Real.sqrt M/d^h := by
      rw [Real.sqrt_div hM]
      exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hd (depth_decay h)
    have ht : 0 ≤ M/Real.sqrt ((2:ℝ)^h) := by positivity
    have e : Real.sqrt (M/Real.sqrt ((2:ℝ)^h)+1) ≤ 1+Real.sqrt (M/Real.sqrt ((2:ℝ)^h)) := by
      apply (Real.sqrt_le_iff).mpr
      constructor
      · positivity
      · nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg (M/Real.sqrt ((2:ℝ)^h))]
    linarith
  rw [Real.sqrt_mul (by positivity : 0 ≤ 11000*(weight h*K)+1)]
  calc
    _ ≤ (75*((2750*128*K+19)*r^h)) * (((11000*128*K+1)*r^h) * (1+Real.sqrt M/d^h)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hlog (by norm_num)) _ (by positivity) (by positivity)
      exact mul_le_mul hr1 hr2 (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      have ea : a^h = (r^h)^2 := by
        unfold a
        rw [← pow_mul, Nat.mul_comm 2 h, pow_mul]
      rw [show b^h = a^h/d^h from div_pow _ _ _, ea]
      unfold majorant
      ring
private theorem top_scale (n : ℕ) (hn : 256≤n) :
    a^(Nat.log 2 (n+1)+1) ≤ 2*(n:ℝ)^(1/8:ℝ) := by
  let H := Nat.log 2 (n+1)+1
  have hn0 : 0≤(n:ℝ) := by positivity
  have hh : 2^(Nat.log 2 (n+1)) ≤ n+1 := Nat.pow_log_le_self 2 (by omega)
  have hH : (2:ℝ)^H ≤ 2*((n:ℝ)+1) := by
    dsimp [H]
    rw [pow_succ]
    have hcast : (2:ℝ)^(Nat.log 2 (n+1)) ≤ (n:ℝ)+1 := by exact_mod_cast hh
    linarith
  have h8 : (a^H)^8 ≤ (2:ℝ)^H := by
    rw [← pow_mul, Nat.mul_comm H 8, pow_mul]
    exact pow_le_pow_left₀ (by norm_num [a,r]) (by norm_num [a,r]) _
  apply le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by positivity)
  change (a^H)^8 ≤ (2*(n:ℝ)^(1/8:ℝ))^8
  rw [mul_pow, round_assembly_rpow8 _ hn0]
  have hnR : (256:ℝ) ≤ n := by exact_mod_cast hn
  linarith
theorem depth_tolerance (K : ℝ) (hK : 0<K) : ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 256≤n →
    ∀ M : ℝ, 0≤M →
    ∑ h ∈ Finset.range (Nat.log 2 (n+1)+1),
      75*(Real.log (2750*(weight h*K)+3)+16)*
        Real.sqrt ((11000*(weight h*K)+1)*(M/Real.sqrt ((2:ℝ)^h)+1))
       ≤ C*((n:ℝ)^(1/8:ℝ) + Real.sqrt M) := by
  have hmaj := majorant_pos hK
  refine ⟨40*majorant K, by positivity, ?_⟩
  intro n hn M hM
  let H := Nat.log 2 (n+1)+1
  have e1 := geom_sum_mul a H
  have e2 := geom_sum_mul_neg b H
  have h1 : (∑ h ∈ Finset.range H, a^h) ≤ 16*a^H := by
    have hes : a-1 = 65/1024 := by norm_num [a,r]
    rw [hes] at e1
    have hpos : 0≤a^H := pow_nonneg (by norm_num [a,r]) _
    linarith only [e1,hpos]
  have h2 : (∑ h ∈ Finset.range H, b^h) ≤ 20 := by
    have hes : 1-b = 7/128 := by norm_num [b,a,d,r]
    rw [hes] at e2
    have hpos : 0≤b^H := pow_nonneg (by norm_num [b,a,d,r]) _
    linarith only [e2,hpos]
  have ht := top_scale n hn
  change a^H ≤ _ at ht
  calc
    _ ≤ ∑ h ∈ Finset.range H, majorant K * (a^h+b^h*Real.sqrt M) :=
      Finset.sum_le_sum fun h _ => term_le h K M hK hM
    _ = majorant K * ((∑ h ∈ Finset.range H, a^h) + (∑ h ∈ Finset.range H, b^h)*Real.sqrt M) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ majorant K * (40*((n:ℝ)^(1/8:ℝ)+Real.sqrt M)) := by
      apply mul_le_mul_of_nonneg_left _ hmaj.le
      linarith only [h1, ht, mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg M),
        Real.sqrt_nonneg M, Real.rpow_nonneg (by positivity : 0≤(n:ℝ)) (1/8:ℝ)]
    _ = _ := by ring
end
end HeckeDepth
end

-- HeckeEntropyRound
section
open Conjectures.Goldbach.RedTeamAGeometryProgressionShadow_aux
open HeckeMarked HeckeBlockCount HeckeFamilies
namespace HeckeEntropy
theorem round_main_of_depths (K C : ℝ) (hK : 0 < K) (ent : EntropyProp K)
    (wt : ℕ → ℝ) (wpos : ∀ h, 0 < wt h)
    (wbudget : ∀ H, 2 * (∑ h ∈ Finset.range H, (wt h)⁻¹) ≤ 1)
    (wbound : ∀ n : ℕ, 256 ≤ n → ∀ M : ℝ, 0 ≤ M →
      ∑ h ∈ Finset.range (Nat.log 2 (n+1)+1),
        75 * (Real.log (2750 * (wt h * K) + 3) + 16) *
          Real.sqrt ((11000 * (wt h * K) + 1) * ((M / Real.sqrt ((2:ℝ)^h))+1))
      ≤ C * ((n:ℝ)^(1/8:ℝ) + Real.sqrt M)) : RoundMain (12+4*C) := by
  classical
  intro n X Y ε hn hYX hXn hε hε1 hocc vx vy
  let a := (n:ℝ)^(1/8:ℝ)
  let M := a^3 * (ε ^ (1/8:ℝ))^2 * (X.card:ℝ)^(1/8:ℝ)
  have ha : 0 < a := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < n by omega)) _
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let H := Nat.log 2 (n+1)+1
  let I := (Finset.univ : Finset Bool) ×ˢ Finset.range H
  let V (u : Bool) := cond u X Y
  let v (u : Bool) := cond u vx vy
  let F (i : Bool × ℕ) := role_depth_family (v i.1) (parents a (V i.1)) i.2
  let N (i : Bool × ℕ) := M / Real.sqrt ((2:ℝ)^i.2)
  have hVX : ∀ u, V u ⊆ X := by intro u; cases u <;> simp [V,hYX]
  have hbudget : ∑ i ∈ I, (wt i.2)⁻¹ ≤ 1 := by
    simpa [I,Finset.sum_product,Fintype.univ_bool,two_mul] using wbudget H
  have info (i : Bool × ℕ) (_ : i ∈ I) (S : Finset ℕ) (hs : S ∈ F i) :
      S ⊆ X ∧ ∃ e < n+2, S.card = 2^e :=
    role_info (v i.1) n i.2 a (V i.1) X (hVX i.1) hXn S hs
  have count (i : Bool × ℕ) (_ : i ∈ I) (e : ℕ) :
      (((F i).filter (fun S => Nat.log 2 S.card = e)).card : ℝ) ≤
          incidence (X.card:ℝ) (N i) ((2:ℝ)^e) := by
    apply role_count (v i.1) (parents a (V i.1)) (X.card:ℝ) M (Nat.cast_nonneg _) hM
      (fun S hS => parent_power hS) _ i.2 e
    apply round_assembly_level_count dyadic_blocks count_rich n X Y ε hn hYX hXn hε hε1 hocc
    intro S hS
    have h := (Finset.mem_filter.mp hS).2
    cases i with | mk u z => cases u <;> first | exact Or.inr h | exact Or.inl h
  obtain ⟨D,ψ,hD,hDs,hψ,hψs,hcard,hblk⟩ := counted_families K hK ent X I F
    (fun i => wt i.2) N (n+2) (fun i => wpos i.2) (fun i => div_nonneg hM (Real.sqrt_nonneg _))
    hbudget info count
  refine ⟨ψ,hψ,hψs,hcard,?_⟩
  intro J hJ l u q r hq
  have hw (z : Bool) :
      |((∑ k ∈ V z ∩ markProg (v z) J l u q r, ψ k : ℤ) : ℝ)| ≤
        (12+4*C) * (a + Real.sqrt M) := by
    have hVc : (V z).card ≤ n+1 := by
      simpa using Finset.card_le_card ((hVX z).trans hXn)
    have ht (q' r' e j : ℕ) (hq' : 0 < q') (he : a ≤ (2:ℝ)^e)
        (hfull : (j+1)*2^e ≤ ((V z).filter (fun k => k % q' = r')).card) :
        let S := blk ((V z).filter (fun k => k % q' = r')) e j
        ∀ d b : ℕ, (b+1)*2^d ≤ S.card →
          |((∑ k ∈ markedBlock (v z) S d b, ψ k : ℤ) : ℝ)| ≤ D (z,e-d) d := by
      let S := blk ((V z).filter (fun k => k % q' = r')) e j
      have hsc : S.card = 2^e := dyadic_blocks.1 _ e j hfull
      have hlog : Nat.log 2 S.card = e := by rw [hsc,Nat.log_pow (by norm_num)]
      have hp : S ∈ parents a (V z) := parent_mem ⟨e,q',r',j,he,hq',hfull,rfl⟩
      have hsub : S ⊆ V z := Finset.mem_powerset.mp (Finset.mem_filter.mp hp).1
      have hle : e ≤ Nat.log 2 (n+1) := hlog ▸ Nat.log_mono_right ((Finset.card_le_card hsub).trans hVc)
      change ∀ d b : ℕ, (b+1)*2^d ≤ S.card →
        |((∑ k ∈ markedBlock (v z) S d b, ψ k : ℤ) : ℝ)| ≤ D (z,e-d) d
      intro d b hb
      have hd : d ≤ e := by
        apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
        rw [← hsc]
        exact (Nat.le_mul_of_pos_left _ (by omega : 0 < b+1)).trans hb
      have hi : (z,e-d) ∈ I := Finset.mem_product.mpr ⟨Finset.mem_univ _,Finset.mem_range.mpr (by dsimp [H]; omega)⟩
      have hS : markedBlock (v z) S d b ∈ F (z,e-d) := by
        refine Finset.mem_biUnion.mpr ⟨S,Finset.mem_filter.mpr ⟨hp,by rw [hlog]; omega⟩,?_⟩
        rw [hlog,show e-(e-d) = d by omega]
        exact mem_children (v z) S d b hb
      have h := hblk (z,e-d) hi _ hS
      simpa only [child_card (v z) S d b hb,Nat.log_pow (by norm_num : 1 < 2)] using h
    have hwin := window_bound n a (fun h d => D (z,h) d) (fun h d => (hD _ _).le)
      (v z) (V z) hVc ψ hψ ht (fun x => x ∈ J)
      (fun hxy hyz hx hz => hJ.out hx hz ⟨hxy,hyz⟩) l u q r hq
    have hset : ((V z ∩ prog l u q r).filter (fun k => v z k ∈ J)) = V z ∩ markProg (v z) J l u q r := by
      ext k
      simp only [Finset.mem_filter,Finset.mem_inter,mem_markProg,and_assoc]
    rw [hset] at hwin
    have hdepth : ∑ h ∈ Finset.range H, ∑ d ∈ Finset.range (n+2), D (z,h) d
        ≤ C * (a+Real.sqrt M) :=
      (Finset.sum_le_sum (fun h _ => hDs (z,h) (n+2))).trans (wbound n hn M hM)
    have hsmall := round_assembly_smsum a ha (n+2)
    change _ ≤ 2*_ + 4* (∑ h ∈ Finset.range H, ∑ d ∈ Finset.range (n+2), D (z,h) d) at hwin
    nlinarith only [hwin,hdepth,hsmall,Real.sqrt_nonneg M]
  exact ⟨hw true,hw false⟩
theorem marked_round_main : ∃ C₂ : ℝ, 0 < C₂ ∧ RoundMain C₂ := by
  obtain ⟨K,hK,ent⟩ := entropy_coloring
  obtain ⟨C,hC,hbound⟩ := HeckeDepth.depth_tolerance K hK
  exact ⟨12+4*C,by positivity,round_main_of_depths K C hK ent HeckeDepth.weight
    HeckeDepth.weight_pos HeckeDepth.weight_budget hbound⟩
end HeckeEntropy
end
