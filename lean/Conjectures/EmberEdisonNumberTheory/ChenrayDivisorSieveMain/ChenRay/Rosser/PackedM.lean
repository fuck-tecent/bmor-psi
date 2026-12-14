import Conjectures.EmberEdisonNumberTheory.BuchstabK2CoarseAnalyticError.ChenRay.Rosser.PackedSound
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Rosser.PackedDom
import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Support.Moments

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.PackedM (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser.Packed

open ChenRay.Pack ChenRay.Support Finset

def numerM (W n : ℕ) (d : StepData) (Yt Yf : ℕ) (ε : Bool) : ℕ :=
  let o := ones W n
  let terms := (List.range d.N).foldl (fun acc r =>
    let src := if stAfter ε r then Yt else Yf
    acc + d.E.getD r 0 * maskGE W (thr d.j ε r) (shiftT W n (r * d.j) src)) 0
  let clamp := if !ε && 2 ≤ d.N then d.E.getD 1 0 * (Yt % 2 ^ W) * (o % 2 ^ (W * d.j)) else 0
  terms + clamp

def stepM (W n s : ℕ) (d : StepData) (Y : ℕ × ℕ) : ℕ × ℕ :=
  (ceilSlots W n s (numerM W n d Y.1 Y.2 true), ceilSlots W n s (numerM W n d Y.1 Y.2 false))

def okStepM (W n s b : ℕ) (d : StepData) : Bool :=
  decide (1 ≤ d.N) && decide (n ≤ thr d.j true d.N) && decide (n ≤ thr d.j false d.N) &&
  decide (d.E.sum * 2 ^ b + 2 ^ s ≤ 2 ^ W)

def runM (W n s b : ℕ) : List StepData → ℕ × ℕ → Option (ℕ × ℕ)
  | [], Y => some Y
  | d :: ds, Y =>
    let Y' := stepM W n s d Y
    if okStepM W n s b d && fitsB W n b Y'.1 && fitsB W n b Y'.2 then runM W n s b ds Y' else none

def numMS (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) (k : ℕ) : ℕ :=
  ∑ r ∈ range (passCount d.j d.N ε k), Eg d r * srcT yt yf ε r (k - r * d.j)

lemma foldM_spec (W n : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool)
    (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) : ∀ m,
    (List.range m).foldl (fun acc r =>
      let src := if stAfter ε r then pk W (tab yt n) else pk W (tab yf n)
      acc + d.E.getD r 0 * maskGE W (thr d.j ε r) (shiftT W n (r * d.j) src)) 0
      = pk W (tab (fun k => ∑ r ∈ range m, Eg d r *
          (if thr d.j ε r ≤ k then shiftF (r * d.j) (srcT yt yf ε r) k else 0)) n)
  | 0 => by simp [pk_tab_zero]
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, foldM_spec W n d yt yf ε ht hf m]
    simp only [List.foldl_cons, List.foldl_nil]
    have hs : ∀ k < n, srcT yt yf ε m k < 2 ^ W := by
      intro k hk; unfold srcT; split_ifs
      · exact ht k hk
      · exact hf k hk
    rw [src_pk, maskGE_shiftT W n _ _ _ hs, pk_tab_smul, ← pk_tab_add]
    congr 1; apply tab_congr; intro k _
    rw [sum_range_succ]; unfold Eg; ring

theorem numerM_spec (W n : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (d : StepData) (yt yf : ℕ → ℕ)
    (ε : Bool) (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) :
    numerM W n d (pk W (tab yt n)) (pk W (tab yf n)) ε = pk W (tab (numMS d yt yf ε) n) := by
  unfold numerM
  simp only
  rw [foldM_spec W n d yt yf ε ht hf d.N]
  have hc : (if (!ε && 2 ≤ d.N) = true then d.E.getD 1 0 * (pk W (tab yt n) % 2 ^ W) *
      (ones W n % 2 ^ (W * d.j)) else 0) = pk W (tab (clampS d yt ε) n) := by
    unfold clampS
    split_ifs with h
    · have h0 : pk W (tab yt n) % 2 ^ W = yt 0 := by
        have := pk_tab_slot W yt n ht 0 (by omega)
        simpa using this
      rw [h0, ones_eq W n hW, pk_tab_low W _ n _ (fun _ _ => one_lt_two_pow hW), pk_tab_smul]
      rfl
    · rw [pk_tab_zero]
  rw [hc, ← pk_tab_add]
  congr 1; apply tab_congr; intro k _
  exact termA_sum d yt yf ε k

lemma numMS_le (b : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) (k : ℕ)
    (hy : ∀ k', k' ≤ k → yt k' < 2 ^ b ∧ yf k' < 2 ^ b) : numMS d yt yf ε k ≤ d.E.sum * 2 ^ b := by
  unfold numMS
  calc ∑ r ∈ range (passCount d.j d.N ε k), Eg d r * srcT yt yf ε r (k - r * d.j)
      ≤ ∑ r ∈ range (passCount d.j d.N ε k), Eg d r * 2 ^ b := by
        apply sum_le_sum; intro r _
        apply Nat.mul_le_mul_left
        have := hy (k - r * d.j) (Nat.sub_le _ _)
        unfold srcT; split_ifs
        · exact this.1.le
        · exact this.2.le
    _ = (∑ r ∈ range (passCount d.j d.N ε k), Eg d r) * 2 ^ b := by rw [sum_mul]
    _ ≤ d.E.sum * 2 ^ b := Nat.mul_le_mul_right _ (sum_getD_le d.E _)

def outMS (s : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) : ℕ → ℕ := ceilF s (numMS d yt yf ε)

theorem stepM_spec (W n s b : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (hsW : s ≤ W) (hbW : b ≤ W)
    (d : StepData) (hok : okStepM W n s b d = true) (yt yf : ℕ → ℕ)
    (hy : ∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    stepM W n s d (pk W (tab yt n), pk W (tab yf n)) =
      (pk W (tab (outMS s d yt yf true) n), pk W (tab (outMS s d yt yf false) n)) ∧
    (∀ ε, ∀ k < n, outMS s d yt yf ε k < 2 ^ W) := by
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have ht : ∀ k < n, yt k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).1 hbw
  have hf : ∀ k < n, yf k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).2 hbw
  unfold okStepM at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨_, _⟩, _⟩, hfit⟩ := hok
  have hs1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
  have hnum : ∀ ε, ∀ k < n, numMS d yt yf ε k + (2 ^ s - 1) < 2 ^ W := by
    intro ε k hk
    have := numMS_le b d yt yf ε k (fun k' hk' => hy k' (by omega))
    omega
  have hout : ∀ ε, ∀ k < n, outMS s d yt yf ε k < 2 ^ W := by
    intro ε k hk
    unfold outMS ceilF
    have h := hnum ε k hk
    calc (numMS d yt yf ε k + (2 ^ s - 1)) / 2 ^ s ≤ numMS d yt yf ε k + (2 ^ s - 1) :=
          Nat.div_le_self _ _
      _ < 2 ^ W := h
  refine ⟨?_, hout⟩
  unfold stepM
  simp only
  rw [numerM_spec W n hW hn d yt yf true ht hf, numerM_spec W n hW hn d yt yf false ht hf,
    ceilSlots_eq W n s hW hsW _ (hnum true), ceilSlots_eq W n s hW hsW _ (hnum false)]
  rfl

structure MDom (n s : ℕ) (d : StepData) (R : Tab → Tab) : Prop where
  nonneg : ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) → ∀ ε k, 0 ≤ R T ε k
  le : ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) → ∀ ε, ∀ k < n,
    R T ε k ≤ MGSE d.j d.N (fun r => (Eg d r : ℝ) / 2 ^ s) T ε k

theorem mgse_le_out (s : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (T : Tab) (ε : Bool) (k : ℕ)
    (hT : ∀ ε', ∀ k' ≤ k, T ε' k' ≤ ((if ε' then yt k' else yf k' : ℕ) : ℝ) / 2 ^ s) :
    MGSE d.j d.N (fun r => (Eg d r : ℝ) / 2 ^ s) T ε k ≤ (outMS s d yt yf ε k : ℝ) / 2 ^ s := by
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  unfold MGSE
  have hX : ∑ r ∈ range (passCount d.j d.N ε k), (Eg d r : ℝ) / 2 ^ s * T (stAfter ε r) (k - r * d.j)
      ≤ (numMS d yt yf ε k : ℝ) / 2 ^ s / 2 ^ s := by
    unfold numMS
    push_cast
    rw [div_div, le_div_iff₀ (by positivity), Finset.sum_mul]
    apply sum_le_sum; intro r _
    have h1 := hT (stAfter ε r) (k - r * d.j) (Nat.sub_le _ _)
    have h2 : ((if stAfter ε r then yt (k - r * d.j) else yf (k - r * d.j) : ℕ) : ℝ) =
        (srcT yt yf ε r (k - r * d.j) : ℝ) := by
      unfold srcT; split_ifs <;> rfl
    rw [h2, le_div_iff₀ hs] at h1
    have hE : (0 : ℝ) ≤ (Eg d r : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left h1 hE
    calc (Eg d r : ℝ) / 2 ^ s * T (stAfter ε r) (k - r * d.j) * (2 ^ s * 2 ^ s)
        = (Eg d r : ℝ) * (T (stAfter ε r) (k - r * d.j) * 2 ^ s) := by field_simp
      _ ≤ _ := this
  have hc1 := div_le_ceilF s (numMS d yt yf ε) k
  unfold outMS
  calc _ ≤ (numMS d yt yf ε k : ℝ) / 2 ^ s / 2 ^ s := hX
    _ ≤ _ := div_le_div_of_nonneg_right hc1 hs.le

theorem runM_sound (W n s b : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (hsW : s ≤ W) (hbW : b ≤ W) :
    ∀ {ds : List StepData} {Rs : List (Tab → Tab)}, List.Forall₂ (MDom n s) ds Rs →
    ∀ (T : Tab) (yt yf : ℕ → ℕ), (∀ ε k, 0 ≤ T ε k) → (∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) →
    (∀ ε, ∀ k < n, T ε k ≤ ((if ε then yt k else yf k : ℕ) : ℝ) / 2 ^ s) →
    ∀ Y, runM W n s b ds (pk W (tab yt n), pk W (tab yf n)) = some Y →
    ∀ ε, ∀ k < n, Rs.foldl (fun T R => R T) T ε k ≤
      (slot W (if ε then Y.1 else Y.2) k : ℝ) / 2 ^ s := by
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  intro ds Rs hD
  induction hD with
  | nil =>
    intro T yt yf _ hy hTy Y hrun ε k hk
    simp only [runM, Option.some.injEq] at hrun
    subst hrun
    have e : ∀ f : ℕ → ℕ, (∀ k < n, f k < 2 ^ W) → slot W (pk W (tab f n)) k = f k :=
      fun f hf => pk_tab_slot W f n hf k hk
    have := hTy ε k hk
    cases ε
    · simp only [List.foldl_nil, Bool.false_eq_true, ↓reduceIte] at this ⊢
      rw [e yf (fun k hk => lt_of_lt_of_le (hy k hk).2 hbw)]; exact this
    · simp only [List.foldl_nil, ↓reduceIte] at this ⊢
      rw [e yt (fun k hk => lt_of_lt_of_le (hy k hk).1 hbw)]; exact this
  | @cons d R ds Rs hd _ ih =>
    intro T yt yf hT0 hy hTy Y hrun
    simp only [runM] at hrun
    split_ifs at hrun with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hok, hf1⟩, hf2⟩ := hc
    obtain ⟨hst, hW'⟩ := stepM_spec W n s b hW hn hsW hbW d hok yt yf hy
    rw [hst] at hf1 hf2 hrun
    simp only at hf1 hf2
    have hz1 := fitsB_spec W n b hW hbW _ (hW' true) hf1
    have hz2 := fitsB_spec W n b hW hbW _ (hW' false) hf2
    rw [List.foldl_cons]
    apply ih (R T) _ _ (hd.nonneg T hT0) (fun k hk => ⟨hz1 k hk, hz2 k hk⟩) _ Y hrun
    intro ε k hk
    refine (hd.le T hT0 ε k hk).trans ?_
    have := mgse_le_out s d yt yf T ε k (fun ε' k' hk' => hTy ε' k' (by omega))
    cases ε <;> simpa using this

def mgroupOk (n s : ℕ) (d : StepData) (mn md : ℕ) : Bool :=
  decide (0 < md) && decide (n ≤ thr d.j true d.N) && decide (n ≤ thr d.j false d.N) &&
  (List.range d.N).all fun r => decide (2 ^ s * mn ^ r ≤ Eg d r * md ^ r * r.factorial)

theorem mdom_group (n s : ℕ) (d : StepData) (mn md : ℕ) (hd : mgroupOk n s d mn md = true)
    (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u) (hm : lsum us ≤ (mn : ℝ) / md) :
    MDom n s d (MstepsDet d.j us) := by
  unfold mgroupOk at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hd
  obtain ⟨⟨⟨hmd, hnt⟩, hnf⟩, hE⟩ := hd
  have hmdR : (0 : ℝ) < md := by exact_mod_cast hmd
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hnn : ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) → ∀ ε k, 0 ≤ MstepsDet d.j us T ε k := by
    intro T hT
    clear hm
    induction us with
    | nil => exact hT
    | cons u us ih =>
      simp only [MstepsDet]
      have hu0 : 0 ≤ u := hu u (by simp)
      exact mstep_nonneg (fun p hp => by simp [det] at hp; rw [hp]; exact hu0)
        (ih (fun v hv => hu v (List.mem_cons_of_mem _ hv)))
  refine ⟨hnn, ?_⟩
  intro T hT ε k hk
  have hpass : pass d.j ε d.N k = false := by
    have hthr : ¬ thr d.j ε d.N ≤ k := by cases ε <;> omega
    by_contra h
    exact hthr ((pass_iff d.j d.N ε k).1 (Bool.eq_true_of_not_eq_false h))
  refine msteps_le_MGSE d.j d.N us _ T hu (fun r hr => ?_) hT ε k hpass
  have hs0 : 0 ≤ lsum us := lsum_nonneg hu
  have h1 : esym us r ≤ ((mn : ℝ) / md) ^ r / r.factorial :=
    (esym_le hu r).trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0 hm r) (by positivity))
  have h2 : ((mn : ℝ) / md) ^ r / r.factorial ≤ (Eg d r : ℝ) / 2 ^ s := by
    have := hE r hr
    have hR : ((2 ^ s * mn ^ r : ℕ) : ℝ) ≤ ((Eg d r * md ^ r * r.factorial : ℕ) : ℝ) := by
      exact_mod_cast this
    push_cast at hR
    rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hs]
    nlinarith [pow_pos hmdR r]
  exact h1.trans h2

end ChenRay.Rosser.Packed
