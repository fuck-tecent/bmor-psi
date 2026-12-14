import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.ChenRay.Rosser.PackedSpec
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.CntStep

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.CntSpec (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.PackedCoarse

open ChenRay.Pack ChenRay.Rosser.Packed Finset

def yselC (side : ℕ) (yt yf : ℕ → ℕ) : ℕ → ℕ := if side = 0 then yt else yf

def srcSC (side i : ℕ) (yt yf : ℕ → ℕ) : ℕ → ℕ :=
  if i % 2 = 0 then (if side = 0 then yf else yt) else (if side = 0 then yt else yf)

def termSC (side cost ma0 : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (i k : ℕ) : ℕ :=
  let maxAcc := if side = 0 then ma0 else ma0 + 1
  if i < maxAcc then
    E.getD i 0 * (if minCapCoarse side (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSC side i yt yf) k else 0)
  else 0

def numCS (s side cost ma0 : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (k : ℕ) : ℕ :=
  yselC side yt yf k * 2 ^ s + ∑ i ∈ range E.length, termSC side cost ma0 E yt yf i k

def outC (s side cost ma0 : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) : ℕ → ℕ :=
  ceilF s (numCS s side cost ma0 E yt yf)

lemma srcPC_pk (W n side i : ℕ) (yt yf : ℕ → ℕ) :
    srcPC side i (pk W (tab yt n)) (pk W (tab yf n)) = pk W (tab (srcSC side i yt yf) n) := by
  unfold srcPC srcSC; split_ifs <;> rfl

lemma termC_eq (W n side cost ma0 : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ)
    (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) (i : ℕ) :
    termC W n side cost ma0 E (pk W (tab yt n)) (pk W (tab yf n)) i =
      pk W (tab (termSC side cost ma0 E yt yf i) n) := by
  have hs : ∀ k < n, srcSC side i yt yf k < 2 ^ W := by
    intro k hk; unfold srcSC; split_ifs
    · exact hf k hk
    · exact ht k hk
    · exact ht k hk
    · exact hf k hk
  unfold termC termSC; dsimp only
  set maxAcc := if side = 0 then ma0 else ma0 + 1
  by_cases h : i < maxAcc
  · simp only [h, ↓reduceIte]
    rw [srcPC_pk, maskGE_shiftT W n _ _ _ hs, pk_tab_smul]
  · simp only [h, ↓reduceIte]; rw [pk_tab_zero]

lemma foldC_eq (W n : ℕ) (P : ℕ → ℕ) (t : ℕ → ℕ → ℕ) (hP : ∀ i, P i = pk W (tab (t i) n))
    (g : ℕ → ℕ) : ∀ m,
    (List.range m).foldl (fun acc i => acc + P i) (pk W (tab g n)) =
      pk W (tab (fun k => g k + ∑ i ∈ range m, t i k) n)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, foldC_eq W n P t hP g m]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hP, ← pk_tab_add]
    congr 1; apply tab_congr; intro k _
    rw [sum_range_succ]; ring

theorem numC_spec (W n s cost ma0 side : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ)
    (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) :
    numC W n s cost ma0 E (pk W (tab yt n)) (pk W (tab yf n)) side =
      pk W (tab (numCS s side cost ma0 E yt yf) n) := by
  unfold numC
  have hinit : (if side = 0 then pk W (tab yt n) else pk W (tab yf n)) * 2 ^ s =
      pk W (tab (fun k => yselC side yt yf k * 2 ^ s) n) := by
    unfold yselC
    split_ifs <;> (rw [mul_comm, pk_tab_smul]; congr 1; apply tab_congr; intro k _; ring)
  rw [hinit, foldC_eq W n _ _ (termC_eq W n side cost ma0 E yt yf ht hf)]
  rfl

lemma yselC_lt {b side k : ℕ} {yt yf : ℕ → ℕ} (h : yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    yselC side yt yf k < 2 ^ b := by
  unfold yselC; split_ifs
  · exact h.1
  · exact h.2

lemma srcSC_lt {b side i k : ℕ} {yt yf : ℕ → ℕ} (h : yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    srcSC side i yt yf k < 2 ^ b := by
  unfold srcSC; split_ifs
  · exact h.2
  · exact h.1
  · exact h.1
  · exact h.2

lemma termSC_le (b side cost ma0 : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (i k : ℕ)
    (hy : ∀ k' ≤ k, yt k' < 2 ^ b ∧ yf k' < 2 ^ b) :
    termSC side cost ma0 E yt yf i k ≤ E.getD i 0 * 2 ^ b := by
  unfold termSC; dsimp only
  set maxAcc := if side = 0 then ma0 else ma0 + 1
  by_cases hi : i < maxAcc
  · simp only [hi, ↓reduceIte]
    have h1 : (if minCapCoarse side (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSC side i yt yf) k else 0)
        ≤ 2 ^ b := by
      split_ifs
      · unfold shiftF; split_ifs
        · exact (srcSC_lt (hy _ (Nat.sub_le _ _))).le
        · exact Nat.zero_le _
      · exact Nat.zero_le _
    exact Nat.mul_le_mul_left (E.getD i 0) h1
  · simp only [hi, ↓reduceIte]; exact Nat.zero_le _

lemma numCS_le (s b side cost ma0 : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (k : ℕ)
    (hy : ∀ k' ≤ k, yt k' < 2 ^ b ∧ yf k' < 2 ^ b) :
    numCS s side cost ma0 E yt yf k ≤ 2 ^ b * 2 ^ s + E.sum * 2 ^ b := by
  unfold numCS
  have h0 : yselC side yt yf k * 2 ^ s ≤ 2 ^ b * 2 ^ s :=
    Nat.mul_le_mul_right _ (yselC_lt (hy k le_rfl)).le
  have h1 : ∑ i ∈ range E.length, termSC side cost ma0 E yt yf i k ≤
      ∑ i ∈ range E.length, (E.getD i 0 * 2 ^ b) :=
    sum_le_sum fun i _ => termSC_le b side cost ma0 E yt yf i k hy
  rw [← sum_mul] at h1
  have h2 := sum_getD_le E E.length
  have h3 := Nat.mul_le_mul_right (2 ^ b) h2
  omega

lemma okC_iff (W s b : ℕ) (E : List ℕ) : okC W s b E = true ↔
    2 ^ b * 2 ^ s + E.sum * 2 ^ b + 2 ^ s ≤ 2 ^ W := by
  simp [okC]

theorem stepC_spec (W n s b cost ma0 : ℕ) (hW : 1 ≤ W) (hsW : s ≤ W) (hbW : b ≤ W)
    (E : List ℕ) (hok : okC W s b E = true) (yt yf : ℕ → ℕ)
    (hy : ∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    stepC W n s cost ma0 E (pk W (tab yt n), pk W (tab yf n)) =
      (pk W (tab (outC s 0 cost ma0 E yt yf) n), pk W (tab (outC s 1 cost ma0 E yt yf) n)) ∧
    ∀ side, ∀ k < n, outC s side cost ma0 E yt yf k < 2 ^ W := by
  rw [okC_iff] at hok
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have ht : ∀ k < n, yt k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).1 hbw
  have hf : ∀ k < n, yf k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).2 hbw
  have hsp := Nat.two_pow_pos s
  set M := 2 ^ b * 2 ^ s + E.sum * 2 ^ b
  have hnb : ∀ side, ∀ k < n, numCS s side cost ma0 E yt yf k ≤ M := fun side k hk =>
    numCS_le s b side cost ma0 E yt yf k (fun k' hk' => hy k' (by omega))
  have hc1 : ∀ side, ∀ k < n, numCS s side cost ma0 E yt yf k + (2 ^ s - 1) < 2 ^ W := by
    intro side k hk; have := hnb side k hk; omega
  have hout : ∀ side, ceilSlots W n s
      (numC W n s cost ma0 E (pk W (tab yt n)) (pk W (tab yf n)) side) =
        pk W (tab (outC s side cost ma0 E yt yf) n) := by
    intro side
    rw [numC_spec W n s cost ma0 side E yt yf ht hf, ceilSlots_eq W n s hW hsW _ (hc1 side)]
    rfl
  refine ⟨?_, ?_⟩
  · unfold stepC; rw [hout, hout]
  · intro side k hk
    unfold outC ceilF
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (hc1 side k hk)

end BuchstabSwitchingK2.FiniteSlabs.PackedCoarse
