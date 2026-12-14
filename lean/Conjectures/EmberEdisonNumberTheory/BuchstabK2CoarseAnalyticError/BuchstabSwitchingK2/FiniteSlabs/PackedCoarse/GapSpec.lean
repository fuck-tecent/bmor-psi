import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.ChenRay.Rosser.PackedSpec
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapStep

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source BuchstabSwitchingK2.FiniteSlabs.PackedCoarse.GapSpec (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace BuchstabSwitchingK2.FiniteSlabs.PackedCoarse

open ChenRay.Pack ChenRay.Rosser.Packed Finset

def yselG (side : ℕ) (yt yf : ℕ → ℕ) : ℕ → ℕ := if side = 0 then yt else yf

def srcSG (side i : ℕ) (yt yf : ℕ → ℕ) : ℕ → ℕ :=
  if i % 2 = 0 then (if side = 0 then yf else yt) else (if side = 0 then yt else yf)

def indSG (sz side ma0 i cost k : ℕ) : ℕ :=
  if indLoG side i cost ≤ k then (if k < indHiG sz side ma0 i cost then 1 else 0) else 0

def termSG (sz s side cost ma0 : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (i k : ℕ) : ℕ :=
  let maxAcc := if side = 0 then ma0 else ma0 + 1
  (if i < maxAcc then
    E.getD i 0 * (if minCapCoarse side (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSG side i yt yf) k else 0)
   else 0) +
  (if i % 2 = side ∧ i ≤ maxAcc then
    E.getD i 0 * 2 ^ s * indSG sz side ma0 i cost k
   else 0)

def numGS (sz s side cost ma0 : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (k : ℕ) : ℕ :=
  yselG side yt yf k * 2 ^ s + ∑ i ∈ range E.length, termSG sz s side cost ma0 E yt yf i k

def outG (sz s side cost ma0 : ℕ) (bp : BinG) (yt yf : ℕ → ℕ) : ℕ → ℕ :=
  ceilF s (fun k => bp.IP * ceilF s (numGS sz s side cost ma0 bp.E yt yf) k)

lemma srcPG_pk (W n side i : ℕ) (yt yf : ℕ → ℕ) :
    srcPG side i (pk W (tab yt n)) (pk W (tab yf n)) = pk W (tab (srcSG side i yt yf) n) := by
  unfold srcPG srcSG; split_ifs <;> rfl

lemma termG_eq (W n s side cost ma0 : ℕ) (hW : 1 ≤ W) (E : List ℕ) (yt yf : ℕ → ℕ)
    (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) (i : ℕ) :
    termG W n s side cost ma0 E (pk W (tab yt n)) (pk W (tab yf n)) i =
      pk W (tab (termSG n s side cost ma0 E yt yf i) n) := by
  have hs : ∀ k < n, srcSG side i yt yf k < 2 ^ W := by
    intro k hk; unfold srcSG; split_ifs
    · exact hf k hk
    · exact ht k hk
    · exact ht k hk
    · exact hf k hk
  unfold termG termSG
  dsimp only
  set maxAcc := if side = 0 then ma0 else ma0 + 1
  have ha : (if i < maxAcc then
      E.getD i 0 * maskGE W (minCapCoarse side (i + 1) cost)
        (shiftT W n ((i + 1) * cost) (srcPG side i (pk W (tab yt n)) (pk W (tab yf n))))
      else 0) =
      pk W (tab (fun k => if i < maxAcc then
        E.getD i 0 * (if minCapCoarse side (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSG side i yt yf) k else 0)
        else 0) n) := by
    split_ifs with h
    · rw [srcPG_pk, maskGE_shiftT W n _ _ _ hs, pk_tab_smul]
    · rw [pk_tab_zero]
  have hb : (if i % 2 = side ∧ i ≤ maxAcc then
      (E.getD i 0 * 2 ^ s) * ind W n (indLoG side i cost) (indHiG n side ma0 i cost)
      else 0) =
      pk W (tab (fun k => if i % 2 = side ∧ i ≤ maxAcc then
        E.getD i 0 * 2 ^ s * indSG n side ma0 i cost k
        else 0) n) := by
    split_ifs with h
    · rw [ind_eq W n _ _ hW, pk_tab_smul]; rfl
    · rw [pk_tab_zero]
  rw [ha, hb, ← pk_tab_add]

lemma foldG_eq (W n : ℕ) (P : ℕ → ℕ) (t : ℕ → ℕ → ℕ) (hP : ∀ i, P i = pk W (tab (t i) n))
    (g : ℕ → ℕ) : ∀ m,
    (List.range m).foldl (fun acc i => acc + P i) (pk W (tab g n)) =
      pk W (tab (fun k => g k + ∑ i ∈ range m, t i k) n)
  | 0 => by simp
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, foldG_eq W n P t hP g m]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [hP, ← pk_tab_add]
    congr 1; apply tab_congr; intro k _
    rw [sum_range_succ]; ring

theorem numG_spec (W n s cost ma0 side : ℕ) (hW : 1 ≤ W) (E : List ℕ) (yt yf : ℕ → ℕ)
    (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) :
    numG W n s cost ma0 E (pk W (tab yt n)) (pk W (tab yf n)) side =
      pk W (tab (numGS n s side cost ma0 E yt yf) n) := by
  unfold numG
  have hinit : (if side = 0 then pk W (tab yt n) else pk W (tab yf n)) * 2 ^ s =
      pk W (tab (fun k => yselG side yt yf k * 2 ^ s) n) := by
    unfold yselG
    split_ifs <;> (rw [mul_comm, pk_tab_smul]; congr 1; apply tab_congr; intro k _; ring)
  rw [hinit, foldG_eq W n _ _ (termG_eq W n s side cost ma0 hW E yt yf ht hf)]
  rfl

lemma yselG_lt {b side k : ℕ} {yt yf : ℕ → ℕ} (h : yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    yselG side yt yf k < 2 ^ b := by
  unfold yselG; split_ifs
  · exact h.1
  · exact h.2

lemma srcSG_lt {b side i k : ℕ} {yt yf : ℕ → ℕ} (h : yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    srcSG side i yt yf k < 2 ^ b := by
  unfold srcSG; split_ifs
  · exact h.2
  · exact h.1
  · exact h.1
  · exact h.2

lemma termSG_le (sz s b side cost ma0 : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (i k : ℕ)
    (hy : ∀ k' ≤ k, yt k' < 2 ^ b ∧ yf k' < 2 ^ b) :
    termSG sz s side cost ma0 E yt yf i k ≤ E.getD i 0 * 2 ^ b + E.getD i 0 * 2 ^ s := by
  unfold termSG; dsimp only
  set maxAcc := if side = 0 then ma0 else ma0 + 1
  have h1 : (if i < maxAcc then
      E.getD i 0 * (if minCapCoarse side (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSG side i yt yf) k else 0)
      else 0) ≤ E.getD i 0 * 2 ^ b := by
    by_cases hi : i < maxAcc
    · simp only [hi, ↓reduceIte]
      have hsh : (if minCapCoarse side (i + 1) cost ≤ k then shiftF ((i + 1) * cost) (srcSG side i yt yf) k else 0) ≤ 2 ^ b := by
        split_ifs
        · unfold shiftF; split_ifs
          · exact (srcSG_lt (hy _ (Nat.sub_le _ _))).le
          · exact Nat.zero_le _
        · exact Nat.zero_le _
      exact Nat.mul_le_mul_left _ hsh
    · simp only [hi, ↓reduceIte]; exact Nat.zero_le _
  have h2 : (if i % 2 = side ∧ i ≤ maxAcc then
      E.getD i 0 * 2 ^ s * indSG sz side ma0 i cost k else 0) ≤ E.getD i 0 * 2 ^ s := by
    by_cases hi : i % 2 = side ∧ i ≤ maxAcc
    · simp only [hi]
      have hind : indSG sz side ma0 i cost k ≤ 1 := by unfold indSG; split_ifs <;> omega
      calc E.getD i 0 * 2 ^ s * indSG sz side ma0 i cost k
          ≤ E.getD i 0 * 2 ^ s * 1 := Nat.mul_le_mul_left _ hind
        _ = E.getD i 0 * 2 ^ s := by ring
    · simp only [hi, ↓reduceIte]; exact Nat.zero_le _
  omega

lemma numGS_le (sz s b side cost ma0 : ℕ) (E : List ℕ) (yt yf : ℕ → ℕ) (k : ℕ)
    (hy : ∀ k' ≤ k, yt k' < 2 ^ b ∧ yf k' < 2 ^ b) :
    numGS sz s side cost ma0 E yt yf k ≤ 2 ^ b * 2 ^ s + E.sum * 2 ^ b + E.sum * 2 ^ s := by
  unfold numGS
  have h0 : yselG side yt yf k * 2 ^ s ≤ 2 ^ b * 2 ^ s :=
    Nat.mul_le_mul_right _ (yselG_lt (hy k le_rfl)).le
  have h1 : ∑ i ∈ range E.length, termSG sz s side cost ma0 E yt yf i k ≤
      ∑ i ∈ range E.length, (E.getD i 0 * 2 ^ b + E.getD i 0 * 2 ^ s) :=
    sum_le_sum fun i _ => termSG_le sz s b side cost ma0 E yt yf i k hy
  rw [sum_add_distrib, ← sum_mul, ← sum_mul] at h1
  have h2 := sum_getD_le E E.length
  have h3 := Nat.mul_le_mul_right (2 ^ b) h2
  have h4 := Nat.mul_le_mul_right (2 ^ s) h2
  omega

lemma okG_iff (W s b : ℕ) (bp : BinG) : okG W s b bp = true ↔
    2 ^ b * 2 ^ s + bp.E.sum * 2 ^ b + bp.E.sum * 2 ^ s + 2 ^ s ≤ 2 ^ W ∧
    bp.IP * ((2 ^ b * 2 ^ s + bp.E.sum * 2 ^ b + bp.E.sum * 2 ^ s) / 2 ^ s + 1) + 2 ^ s ≤ 2 ^ W := by
  simp [okG]

theorem stepG_spec (W n s b cost ma0 : ℕ) (hW : 1 ≤ W) (hsW : s ≤ W) (hbW : b ≤ W)
    (bp : BinG) (hok : okG W s b bp = true) (yt yf : ℕ → ℕ)
    (hy : ∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    stepG W n s cost ma0 bp (pk W (tab yt n), pk W (tab yf n)) =
      (pk W (tab (outG n s 0 cost ma0 bp yt yf) n), pk W (tab (outG n s 1 cost ma0 bp yt yf) n)) ∧
    ∀ side, ∀ k < n, outG n s side cost ma0 bp yt yf k < 2 ^ W := by
  rw [okG_iff] at hok
  obtain ⟨hB1, hB2⟩ := hok
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have ht : ∀ k < n, yt k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).1 hbw
  have hf : ∀ k < n, yf k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).2 hbw
  have hsp := Nat.two_pow_pos s
  set M := 2 ^ b * 2 ^ s + bp.E.sum * 2 ^ b + bp.E.sum * 2 ^ s
  have hnb : ∀ side, ∀ k < n, numGS n s side cost ma0 bp.E yt yf k ≤ M := fun side k hk =>
    numGS_le n s b side cost ma0 bp.E yt yf k (fun k' hk' => hy k' (by omega))
  have hc1 : ∀ side, ∀ k < n, numGS n s side cost ma0 bp.E yt yf k + (2 ^ s - 1) < 2 ^ W := by
    intro side k hk; have := hnb side k hk; omega
  have hc2 : ∀ side, ∀ k < n, bp.IP * ceilF s (numGS n s side cost ma0 bp.E yt yf) k + (2 ^ s - 1) < 2 ^ W := by
    intro side k hk
    have := Nat.mul_le_mul_left bp.IP (ceilF_le s M _ k (hnb side k hk))
    omega
  have hout : ∀ side, ceilSlots W n s (bp.IP * ceilSlots W n s
      (numG W n s cost ma0 bp.E (pk W (tab yt n)) (pk W (tab yf n)) side)) =
        pk W (tab (outG n s side cost ma0 bp yt yf) n) := by
    intro side
    rw [numG_spec W n s cost ma0 side hW bp.E yt yf ht hf, ceilSlots_eq W n s hW hsW _ (hc1 side),
      pk_tab_smul, ceilSlots_eq W n s hW hsW _ (hc2 side)]
    rfl
  refine ⟨?_, ?_⟩
  · unfold stepG; rw [hout, hout]
  · intro side k hk
    unfold outG ceilF
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (hc2 side k hk)

end BuchstabSwitchingK2.FiniteSlabs.PackedCoarse
