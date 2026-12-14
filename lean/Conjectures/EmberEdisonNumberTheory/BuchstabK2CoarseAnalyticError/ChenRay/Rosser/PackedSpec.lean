import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Pack.Ops
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseSnapshotLookup.ChenRay.Rosser.PackedDP
import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.ChenRay.Rosser.GroupBound

/-
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.PackedSpec (9cd39507d69a9b9029674950f834f6fdfc7be926).
Adapted for Goldbach Proofs.
The upstream snapshot records no licence; the SPDX line is to be added before submission.
-/

namespace ChenRay.Rosser.Packed

open ChenRay.Pack Finset

lemma pk_tab_zero (W : ℕ) : ∀ n, pk W (tab (fun _ => 0) n) = 0
  | 0 => rfl
  | n + 1 => by rw [tab_succ, pk_cons, pk_tab_zero W n]; simp

lemma ones_eq (W n : ℕ) (hW : 1 ≤ W) : ones W n = pk W (tab (fun _ => 1) n) := by
  have h2 : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  unfold ones
  rw [← pk_tab_ones W n, Nat.mul_div_cancel_left _ (by omega)]

theorem pk_tab_low (W : ℕ) (f : ℕ → ℕ) (n a : ℕ) (h : ∀ k < n, f k < 2 ^ W) :
    pk W (tab f n) % 2 ^ (W * a) = pk W (tab (fun k => if k < a then f k else 0) n) := by
  rw [pk_mod (fits_tab h), take_tab,
    pk_tab_zero_tail W (fun k => if k < a then f k else 0) (min a n) n
      (fun k h1 _ => by simp only [show ¬ k < a by omega, ↓reduceIte]) (by omega)]
  congr 1; apply tab_congr; intro k hk; simp only [show k < a by omega, ↓reduceIte]

lemma one_lt_two_pow {W : ℕ} (hW : 1 ≤ W) : 1 < 2 ^ W := by
  calc 1 < 2 ^ 1 := by norm_num
    _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW

lemma ind_eq (W n a b : ℕ) (hW : 1 ≤ W) :
    ind W n a b = pk W (tab (fun k => if a ≤ k then (if k < b then 1 else 0) else 0) n) := by
  have h1 : ∀ k < n, (fun _ => (1 : ℕ)) k < 2 ^ W := fun _ _ => one_lt_two_pow hW
  unfold ind maskGE
  rw [ones_eq W n hW, pk_tab_low W _ n b h1]
  apply pk_tab_mask
  intro k _; split_ifs
  · exact one_lt_two_pow hW
  · exact Nat.two_pow_pos W

lemma maskGE_shiftT (W n a t : ℕ) (f : ℕ → ℕ) (hf : ∀ k < n, f k < 2 ^ W) :
    maskGE W a (shiftT W n t (pk W (tab f n))) =
      pk W (tab (fun k => if a ≤ k then shiftF t f k else 0) n) := by
  unfold maskGE shiftT
  rw [pk_tab_shift W f n t hf]
  apply pk_tab_mask
  intro k hk; unfold shiftF; split_ifs
  · exact hf _ (by omega)
  · exact Nat.two_pow_pos W

def Eg (d : StepData) (r : ℕ) : ℕ := d.E.getD r 0

def srcT (yt yf : ℕ → ℕ) (ε : Bool) (r : ℕ) : ℕ → ℕ := if stAfter ε r then yt else yf

def numS (s : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) (k : ℕ) : ℕ :=
  Eg d (passCount d.j d.N ε k) * 2 ^ s +
    ∑ r ∈ range (passCount d.j d.N ε k), Eg d r * srcT yt yf ε r (k - r * d.j)

def termS (s : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) (r k : ℕ) : ℕ :=
  Eg d r * (if thr d.j ε r ≤ k then shiftF (r * d.j) (srcT yt yf ε r) k else 0) +
    (if thr d.j ε r < thr d.j ε (r + 1) then
      Eg d (r + 1) * 2 ^ s * (if thr d.j ε r ≤ k then (if k < thr d.j ε (r + 1) then 1 else 0)
        else 0) else 0)

def clampS (d : StepData) (yt : ℕ → ℕ) (ε : Bool) (k : ℕ) : ℕ :=
  if (!ε && 2 ≤ d.N) = true then Eg d 1 * yt 0 * (if k < d.j then 1 else 0) else 0

lemma src_pk (W n : ℕ) (yt yf : ℕ → ℕ) (ε : Bool) (r : ℕ) :
    (if stAfter ε r then pk W (tab yt n) else pk W (tab yf n)) = pk W (tab (srcT yt yf ε r) n) := by
  unfold srcT; split_ifs <;> rfl

lemma fold_spec (W n s : ℕ) (hW : 1 ≤ W) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool)
    (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) : ∀ m,
    (List.range m).foldl (fun acc r =>
      let src := if stAfter ε r then pk W (tab yt n) else pk W (tab yf n)
      acc + d.E.getD r 0 * maskGE W (thr d.j ε r) (shiftT W n (r * d.j) src)
        + (if thr d.j ε r < thr d.j ε (r + 1) then
            (d.E.getD (r + 1) 0 * 2 ^ s) * ind W n (thr d.j ε r) (thr d.j ε (r + 1)) else 0)) 0
      = pk W (tab (fun k => ∑ r ∈ range m, termS s d yt yf ε r k) n)
  | 0 => by simp [pk_tab_zero]
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, fold_spec W n s hW d yt yf ε ht hf m]
    simp only [List.foldl_cons, List.foldl_nil]
    have hs : ∀ k < n, srcT yt yf ε m k < 2 ^ W := by
      intro k hk; unfold srcT; split_ifs
      · exact ht k hk
      · exact hf k hk
    rw [src_pk, maskGE_shiftT W n _ _ _ hs, pk_tab_smul]
    have hb : (if thr d.j ε m < thr d.j ε (m + 1) then
        (d.E.getD (m + 1) 0 * 2 ^ s) * ind W n (thr d.j ε m) (thr d.j ε (m + 1)) else 0) =
        pk W (tab (fun k => if thr d.j ε m < thr d.j ε (m + 1) then
          Eg d (m + 1) * 2 ^ s * (if thr d.j ε m ≤ k then (if k < thr d.j ε (m + 1) then 1 else 0)
            else 0) else 0) n) := by
      split_ifs with h
      · rw [ind_eq W n _ _ hW, pk_tab_smul]; rfl
      · rw [pk_tab_zero]
    rw [hb, ← pk_tab_add, ← pk_tab_add]
    congr 1; apply tab_congr; intro k _
    rw [sum_range_succ]; unfold termS Eg; ring

theorem numer_spec (W n s : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool)
    (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) :
    numer W n s d (pk W (tab yt n)) (pk W (tab yf n)) ε =
      pk W (tab (fun k => ∑ r ∈ range d.N, termS s d yt yf ε r k + clampS d yt ε k) n) := by
  unfold numer
  simp only
  rw [fold_spec W n s hW d yt yf ε ht hf d.N, pk_tab_add]
  congr 1
  unfold clampS
  split_ifs with h
  · have h0 : pk W (tab yt n) % 2 ^ W = yt 0 := by
      have := pk_tab_slot W yt n ht 0 (by omega)
      simpa using this
    rw [h0, ones_eq W n hW, pk_tab_low W _ n _ (fun _ _ => one_lt_two_pow hW), pk_tab_smul]
    rfl
  · rw [pk_tab_zero]

lemma thr_succ_ge (j : ℕ) (ε : Bool) (r : ℕ) : thr j ε r ≤ thr j ε (r + 1) := by
  rcases ε with _ | _
  · rcases r with _ | _ | r
    · simp [thr]
    · simp [thr]
    · rw [show r + 1 + 1 + 1 = (r + 1) + 2 by omega, show r + 1 + 1 = r + 2 by omega]
      simp only [thr]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
  · rcases r with _ | r
    · simp [thr]
    · simp only [thr]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _

lemma thr_mono (j : ℕ) (ε : Bool) {r r' : ℕ} (h : r ≤ r') : thr j ε r ≤ thr j ε r' := by
  induction r' with
  | zero => have : r = 0 := by omega
            subst this; exact le_rfl
  | succ m ih =>
    rcases Nat.lt_or_eq_of_le h with hl | he
    · exact (ih (by omega)).trans (thr_succ_ge j ε m)
    · rw [he]

lemma mul_le_thr (j : ℕ) (ε : Bool) (r : ℕ) (h : ¬ (ε = false ∧ r = 1)) : r * j ≤ thr j ε r := by
  rcases ε with _ | _
  · rcases r with _ | _ | r
    · simp
    · simp at h
    · simp only [thr]
      have : (r + 2) * j ≤ (2 * ((r + 2) / 2) + 2) * j := Nat.mul_le_mul_right _ (by omega)
      rw [show r + 1 + 1 = r + 2 by omega]; omega
  · rcases r with _ | r
    · simp
    · simp only [thr]
      have : (r + 1) * j ≤ (2 * (r / 2) + 3) * j := Nat.mul_le_mul_right _ (by omega)
      omega

lemma lt_passCount_iff (j N : ℕ) (ε : Bool) (k : ℕ) {r : ℕ} (hr : r < N) :
    r < passCount j N ε k ↔ thr j ε r ≤ k := by
  rw [← pass_iff j r ε k, ← mem_range (n := passCount j N ε k), ← filter_pass_eq j ε k N,
    mem_filter]
  simp [hr]

lemma filter_thr_eq (j N : ℕ) (ε : Bool) (k : ℕ) :
    (range N).filter (fun r => thr j ε r ≤ k) = range (passCount j N ε k) := by
  rw [← filter_pass_eq j ε k N]
  apply filter_congr; intro r _; rw [pass_iff]

lemma termA_sum (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) (k : ℕ) :
    ∑ r ∈ range d.N, Eg d r * (if thr d.j ε r ≤ k then shiftF (r * d.j) (srcT yt yf ε r) k else 0)
      + clampS d yt ε k =
    ∑ r ∈ range (passCount d.j d.N ε k), Eg d r * srcT yt yf ε r (k - r * d.j) := by
  simp only [mul_ite, mul_zero]
  rw [← sum_filter, filter_thr_eq]
  set c := passCount d.j d.N ε k with hc
  have hcN : c ≤ d.N := passCount_le _ _ _ _
  have key : ∀ r ∈ range c, Eg d r * srcT yt yf ε r (k - r * d.j) =
      Eg d r * shiftF (r * d.j) (srcT yt yf ε r) k +
        (if r = 1 then (if (!ε && 2 ≤ d.N) = true then
          Eg d 1 * yt 0 * (if k < d.j then 1 else 0) else 0) else 0) := by
    intro r hr
    rw [mem_range] at hr
    have hthr : thr d.j ε r ≤ k := (lt_passCount_iff d.j d.N ε k (by omega)).1 hr
    by_cases h1 : ε = false ∧ r = 1
    · obtain ⟨rfl, rfl⟩ := h1
      have hN : 2 ≤ d.N := by omega
      have hs : srcT yt yf false 1 = yt := by simp [srcT, stAfter]
      simp only [hs, Bool.not_false, Bool.true_and, decide_eq_true_eq, hN, ↓reduceIte, one_mul,
        shiftF]
      by_cases hk : d.j ≤ k
      · simp [hk, show ¬ k < d.j by omega]
      · simp [hk, show k < d.j by omega, show k - d.j = 0 by omega]
    · have hle : r * d.j ≤ k := (mul_le_thr d.j ε r h1).trans hthr
      have e2 : (if r = 1 then (if (!ε && 2 ≤ d.N) = true then
          Eg d 1 * yt 0 * (if k < d.j then 1 else 0) else 0) else 0) = 0 := by
        by_cases hr1 : r = 1
        · subst hr1
          have hε : ε = true := by cases ε <;> simp_all
          subst hε; simp
        · simp [hr1]
      rw [e2, add_zero]; simp [shiftF, hle]
  rw [sum_congr rfl key, sum_add_distrib, sum_ite_eq' (range c) 1]
  congr 1
  unfold clampS
  by_cases h1c : 1 ∈ range c
  · simp [h1c]
  · simp only [h1c, ↓reduceIte]
    rw [mem_range] at h1c
    split_ifs with h
    · exfalso
      have hεf : ε = false := by cases ε <;> simp_all
      have hN : 2 ≤ d.N := by subst hεf; simpa using h
      have : 1 < c := (lt_passCount_iff d.j d.N ε k (by omega)).2 (by subst hεf; simp [thr])
      omega
    all_goals rfl

lemma termB_sum (s : ℕ) (d : StepData) (ε : Bool) (k : ℕ) (hN : 1 ≤ d.N)
    (hE : Eg d d.N = 0 ∨ k < thr d.j ε d.N) :
    ∑ r ∈ range d.N, (if thr d.j ε r < thr d.j ε (r + 1) then
      Eg d (r + 1) * 2 ^ s * (if thr d.j ε r ≤ k then (if k < thr d.j ε (r + 1) then 1 else 0)
        else 0) else 0) = Eg d (passCount d.j d.N ε k) * 2 ^ s := by
  have hpt : ∀ r, (if thr d.j ε r < thr d.j ε (r + 1) then
      Eg d (r + 1) * 2 ^ s * (if thr d.j ε r ≤ k then (if k < thr d.j ε (r + 1) then 1 else 0)
        else 0) else 0) =
      if thr d.j ε r ≤ k ∧ k < thr d.j ε (r + 1) then Eg d (r + 1) * 2 ^ s else 0 := by
    intro r
    by_cases h : thr d.j ε r ≤ k ∧ k < thr d.j ε (r + 1)
    · simp [h.1, h.2, show thr d.j ε r < thr d.j ε (r + 1) by omega]
    · rw [ite_eq_right_iff.2 (fun h' => (h h').elim)]
      split_ifs <;> simp_all
  simp only [hpt]
  set c := passCount d.j d.N ε k with hc
  have hc1 : 1 ≤ c := one_le_passCount _ _ _ _ hN
  have hcN : c ≤ d.N := passCount_le _ _ _ _
  rw [sum_eq_single (c - 1)]
  · have h1 : thr d.j ε (c - 1) ≤ k := (lt_passCount_iff d.j d.N ε k (by omega)).1 (by omega)
    rw [show c - 1 + 1 = c by omega]
    by_cases hlt : c < d.N
    · have h2 : ¬ thr d.j ε c ≤ k := fun h =>
        absurd ((lt_passCount_iff d.j d.N ε k hlt).2 h) (by omega)
      simp [h1, show k < thr d.j ε c by omega]
    · have hcq : c = d.N := by omega
      rcases hE with h0 | h0
      · rw [hcq, h0]; simp
      · rw [hcq]; simp [hcq ▸ h1, h0]
  · intro r hr hne
    rw [mem_range] at hr
    refine ite_eq_right_iff.2 (fun hh => ?_)
    obtain ⟨h1, h2⟩ := hh
    exfalso
    by_cases hrc : r < c - 1
    · have := (lt_passCount_iff d.j d.N ε k (show r + 1 < d.N by omega)).1 (by omega)
      omega
    · exact absurd ((lt_passCount_iff d.j d.N ε k hr).2 h1) (by omega)
  · intro h; exfalso; exact h (mem_range.2 (by omega))

theorem slot_identity (s : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) (k : ℕ) (hN : 1 ≤ d.N)
    (hE : Eg d d.N = 0 ∨ k < thr d.j ε d.N) :
    ∑ r ∈ range d.N, termS s d yt yf ε r k + clampS d yt ε k = numS s d yt yf ε k := by
  unfold termS numS
  rw [sum_add_distrib, add_right_comm, termA_sum, termB_sum s d ε k hN hE, add_comm]

lemma sum_getD_le : ∀ (E : List ℕ) (m : ℕ), ∑ r ∈ range m, E.getD r 0 ≤ E.sum
  | [], m => by simp
  | a :: as, 0 => by simp
  | a :: as, m + 1 => by
    rw [sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, List.sum_cons]
    have := sum_getD_le as m
    omega

lemma numS_le (s b : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) (k : ℕ)
    (hy : ∀ k', k' ≤ k → yt k' < 2 ^ b ∧ yf k' < 2 ^ b) :
    numS s d yt yf ε k ≤ d.E.sum * 2 ^ b + d.E.sum * 2 ^ s := by
  unfold numS
  set c := passCount d.j d.N ε k
  have h1 : ∑ r ∈ range c, Eg d r * srcT yt yf ε r (k - r * d.j) ≤
      ∑ r ∈ range c, Eg d r * 2 ^ b := by
    apply sum_le_sum; intro r _
    apply Nat.mul_le_mul_left
    have := hy (k - r * d.j) (by omega)
    unfold srcT; split_ifs <;> omega
  have h2 : ∑ r ∈ range c, Eg d r * 2 ^ b ≤ d.E.sum * 2 ^ b := by
    rw [← sum_mul]; exact Nat.mul_le_mul_right _ (sum_getD_le d.E c)
  have h3 : Eg d c ≤ d.E.sum := by
    have := sum_getD_le d.E (c + 1)
    rw [sum_range_succ] at this
    unfold Eg; omega
  have h4 := Nat.mul_le_mul_right (2 ^ s) h3
  omega

lemma ceilF_le (q M : ℕ) (f : ℕ → ℕ) (k : ℕ) (h : f k ≤ M) : ceilF q f k ≤ M / 2 ^ q + 1 := by
  unfold ceilF
  calc (f k + (2 ^ q - 1)) / 2 ^ q ≤ (M + 2 ^ q) / 2 ^ q :=
        Nat.div_le_div_right (by have := Nat.two_pow_pos q; omega)
    _ = M / 2 ^ q + 1 := Nat.add_div_right _ (Nat.two_pow_pos q)

def outS (s : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) : ℕ → ℕ :=
  ceilF s (fun k => d.IP * ceilF s (numS s d yt yf ε) k)

lemma okStep_iff (W n s b : ℕ) (d : StepData) : okStep W n s b d = true ↔
    1 ≤ d.N ∧ (Eg d d.N = 0 ∨ (n ≤ thr d.j true d.N ∧ n ≤ thr d.j false d.N)) ∧
    d.E.sum * 2 ^ b + d.E.sum * 2 ^ s + 2 ^ s ≤ 2 ^ W ∧
    d.IP * ((d.E.sum * 2 ^ b + d.E.sum * 2 ^ s) / 2 ^ s + 1) + 2 ^ s ≤ 2 ^ W := by
  simp [okStep, Eg, and_assoc]

lemma ceilSlots_eq (W n q : ℕ) (hW : 1 ≤ W) (hq : q ≤ W) (f : ℕ → ℕ)
    (h : ∀ k < n, f k + (2 ^ q - 1) < 2 ^ W) :
    ceilSlots W n q (pk W (tab f n)) = pk W (tab (ceilF q f) n) := by
  unfold ceilSlots
  rw [ones_eq W n hW]
  exact pk_tab_ceil W q n f hq h

theorem stepP_spec (W n s b : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (hsW : s ≤ W) (hbW : b ≤ W)
    (d : StepData) (hok : okStep W n s b d = true) (yt yf : ℕ → ℕ)
    (hy : ∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    stepP W n s d (pk W (tab yt n), pk W (tab yf n)) =
      (pk W (tab (outS s d yt yf true) n), pk W (tab (outS s d yt yf false) n)) ∧
    ∀ ε, ∀ k < n, outS s d yt yf ε k < 2 ^ W := by
  rw [okStep_iff] at hok
  obtain ⟨hN, hE, hB1, hB2⟩ := hok
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have ht : ∀ k < n, yt k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).1 hbw
  have hf : ∀ k < n, yf k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).2 hbw
  have hsp := Nat.two_pow_pos s

  have hnum : ∀ ε, numer W n s d (pk W (tab yt n)) (pk W (tab yf n)) ε =
      pk W (tab (numS s d yt yf ε) n) := by
    intro ε
    rw [numer_spec W n s hW hn d yt yf ε ht hf]
    congr 1; apply tab_congr; intro k hk
    apply slot_identity s d yt yf ε k hN
    rcases hE with h0 | ⟨h1, h2⟩
    · exact Or.inl h0
    · right; cases ε <;> omega
  set M := d.E.sum * 2 ^ b + d.E.sum * 2 ^ s
  have hnb : ∀ ε, ∀ k < n, numS s d yt yf ε k ≤ M := fun ε k hk =>
    numS_le s b d yt yf ε k (fun k' hk' => hy k' (by omega))
  have hc1 : ∀ ε, ∀ k < n, numS s d yt yf ε k + (2 ^ s - 1) < 2 ^ W := by
    intro ε k hk; have := hnb ε k hk; omega
  have hc2 : ∀ ε, ∀ k < n, d.IP * ceilF s (numS s d yt yf ε) k + (2 ^ s - 1) < 2 ^ W := by
    intro ε k hk
    have := Nat.mul_le_mul_left d.IP (ceilF_le s M _ k (hnb ε k hk))
    omega
  have hout : ∀ ε, ceilSlots W n s (d.IP * ceilSlots W n s
      (numer W n s d (pk W (tab yt n)) (pk W (tab yf n)) ε)) = pk W (tab (outS s d yt yf ε) n) := by
    intro ε
    rw [hnum, ceilSlots_eq W n s hW hsW _ (hc1 ε), pk_tab_smul,
      ceilSlots_eq W n s hW hsW _ (hc2 ε)]
    rfl
  refine ⟨?_, ?_⟩
  · unfold stepP; rw [hout, hout]
  · intro ε k hk
    unfold outS ceilF
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (hc2 ε k hk)

end ChenRay.Rosser.Packed
