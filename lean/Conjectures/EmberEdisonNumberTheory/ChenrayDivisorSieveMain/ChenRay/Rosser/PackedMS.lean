import Conjectures.EmberEdisonNumberTheory.ChenrayDivisorSieveMain.ChenRay.Support.Scaled

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Visio-Vanitas/buchstab-switching.
https://github.com/Visio-Vanitas/buchstab-switching
Source ChenRay.Rosser.PackedMS (e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2).
Adapted for Goldbach Proofs.
-/

namespace ChenRay.Rosser.Packed

open ChenRay.Pack ChenRay.Support Finset Real

def numerMS (W n : ℕ) (d : StepData) (Yt Yf : ℕ) (ε : Bool) : ℕ :=
  let o := ones W n
  let terms := (List.range d.N).foldl (fun acc r =>
    let src := if stAfter ε r then Yt else Yf
    acc + d.E.getD r 0 * maskGE W (thr d.j ε r) (shiftT W n (r * d.j) src)) 0
  let clamp := if !ε && 2 ≤ d.N then d.IP * (Yt % 2 ^ W) * (o % 2 ^ (W * d.j)) else 0
  terms + clamp

def stepMS (W n s : ℕ) (d : StepData) (Y : ℕ × ℕ) : ℕ × ℕ :=
  (ceilSlots W n s (numerMS W n d Y.1 Y.2 true), ceilSlots W n s (numerMS W n d Y.1 Y.2 false))

def okStepMS (W n s b : ℕ) (d : StepData) : Bool :=
  decide (2 ≤ d.N) && decide (n ≤ thr d.j true d.N) && decide (n ≤ thr d.j false d.N) &&
  decide ((d.E.sum + d.IP) * 2 ^ b + 2 ^ s ≤ 2 ^ W)

def runMS (W n s b : ℕ) : List StepData → ℕ × ℕ → Option (ℕ × ℕ)
  | [], Y => some Y
  | d :: ds, Y =>
    let Y' := stepMS W n s d Y
    if okStepMS W n s b d && fitsB W n b Y'.1 && fitsB W n b Y'.2 then runMS W n s b ds Y' else none

def clampd (d : StepData) (ε : Bool) (k : ℕ) : Prop := ε = false ∧ k < d.j ∧ 2 ≤ d.N

instance (d : StepData) (ε : Bool) (k : ℕ) : Decidable (clampd d ε k) := by
  unfold clampd; infer_instance

def numMSS (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) (k : ℕ) : ℕ :=
  if clampd d ε k then Eg d 0 * yf k + d.IP * yt 0 else numMS d yt yf ε k

lemma passCount_clamp (d : StepData) (k : ℕ) (hk : k < d.j) (hN : 2 ≤ d.N) :
    passCount d.j d.N false k = 2 := by
  have h1 : 1 < passCount d.j d.N false k := (lt_passCount_iff d.j d.N false k (by omega)).2 (by simp [thr])
  have h2 : ¬ 2 < passCount d.j d.N false k := by
    intro h
    by_cases h3 : 2 < d.N
    · have := (lt_passCount_iff d.j d.N false k h3).1 h
      simp [thr] at this; omega
    · have := passCount_le d.j d.N false k; omega
  omega

theorem numerMS_spec (W n : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (d : StepData) (yt yf : ℕ → ℕ)
    (ε : Bool) (ht : ∀ k < n, yt k < 2 ^ W) (hf : ∀ k < n, yf k < 2 ^ W) :
    numerMS W n d (pk W (tab yt n)) (pk W (tab yf n)) ε = pk W (tab (numMSS d yt yf ε) n) := by
  unfold numerMS
  simp only
  rw [foldM_spec W n d yt yf ε ht hf d.N]
  have hc : (if (!ε && 2 ≤ d.N) = true then d.IP * (pk W (tab yt n) % 2 ^ W) *
      (ones W n % 2 ^ (W * d.j)) else 0) = pk W (tab (fun k =>
        if (!ε && 2 ≤ d.N) = true then d.IP * yt 0 * (if k < d.j then 1 else 0) else 0) n) := by
    split_ifs with h
    · have h0 : pk W (tab yt n) % 2 ^ W = yt 0 := by
        have := pk_tab_slot W yt n ht 0 (by omega)
        simpa using this
      rw [h0, ones_eq W n hW, pk_tab_low W _ n _ (fun _ _ => one_lt_two_pow hW), pk_tab_smul]
    · rw [pk_tab_zero]
  rw [hc, ← pk_tab_add]
  congr 1; apply tab_congr; intro k _
  have hA := termA_sum d yt yf ε k
  unfold numMSS clampd
  unfold clampS at hA
  by_cases hcl : ε = false ∧ k < d.j ∧ 2 ≤ d.N
  · obtain ⟨rfl, hk, hN⟩ := hcl
    have hcond : (!false && decide (2 ≤ d.N)) = true := by simp [hN]
    rw [if_pos (show false = false ∧ k < d.j ∧ 2 ≤ d.N from ⟨rfl, hk, hN⟩), if_pos hcond, if_pos hk]
    rw [if_pos hcond, if_pos hk, passCount_clamp d k hk hN] at hA
    rw [sum_range_succ, sum_range_succ, sum_range_zero] at hA
    have hs0 : srcT yt yf false 0 = yf := by simp [srcT, stAfter]
    have hs1 : srcT yt yf false 1 = yt := by simp [srcT, stAfter]
    rw [hs0, hs1, show k - 1 * d.j = 0 by omega, Nat.zero_mul, Nat.sub_zero] at hA
    unfold Eg at hA ⊢
    linarith
  · simp only [hcl, ↓reduceIte]
    have e : (if (!ε && 2 ≤ d.N) = true then d.IP * yt 0 * (if k < d.j then 1 else 0) else 0) =
        (if (!ε && 2 ≤ d.N) = true then Eg d 1 * yt 0 * (if k < d.j then 1 else 0) else 0) := by
      by_cases hε : ε = false
      · subst hε
        by_cases hN : 2 ≤ d.N
        · have hk : ¬ k < d.j := fun h => hcl ⟨rfl, h, hN⟩
          simp [hk]
        · simp [hN]
      · have : ε = true := by
          cases ε
          · exact absurd rfl hε
          · rfl
        subst this; simp
    rw [e]; exact hA

lemma numMSS_le (b : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) (k : ℕ)
    (hy : ∀ k', k' ≤ k → yt k' < 2 ^ b ∧ yf k' < 2 ^ b) :
    numMSS d yt yf ε k ≤ (d.E.sum + d.IP) * 2 ^ b := by
  unfold numMSS
  split_ifs
  · have h0 : Eg d 0 ≤ d.E.sum := by
      have := sum_getD_le d.E 1; simpa [Eg] using this
    have := (hy k le_rfl).2; have := (hy 0 (Nat.zero_le _)).1
    calc Eg d 0 * yf k + d.IP * yt 0 ≤ d.E.sum * 2 ^ b + d.IP * 2 ^ b := by
          apply add_le_add
          · exact Nat.mul_le_mul h0 (by omega)
          · exact Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  · have := numMS_le b d yt yf ε k hy
    calc numMS d yt yf ε k ≤ d.E.sum * 2 ^ b := this
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

def outMSS (s : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (ε : Bool) : ℕ → ℕ := ceilF s (numMSS d yt yf ε)

theorem stepMS_spec (W n s b : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (hsW : s ≤ W) (hbW : b ≤ W)
    (d : StepData) (hok : okStepMS W n s b d = true) (yt yf : ℕ → ℕ)
    (hy : ∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) :
    stepMS W n s d (pk W (tab yt n), pk W (tab yf n)) =
      (pk W (tab (outMSS s d yt yf true) n), pk W (tab (outMSS s d yt yf false) n)) ∧
    (∀ ε, ∀ k < n, outMSS s d yt yf ε k < 2 ^ W) := by
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  have ht : ∀ k < n, yt k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).1 hbw
  have hf : ∀ k < n, yf k < 2 ^ W := fun k hk => lt_of_lt_of_le (hy k hk).2 hbw
  unfold okStepMS at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨_, _⟩, _⟩, hfit⟩ := hok
  have hnum : ∀ ε, ∀ k < n, numMSS d yt yf ε k + (2 ^ s - 1) < 2 ^ W := by
    intro ε k hk
    have := numMSS_le b d yt yf ε k (fun k' hk' => hy k' (by omega))
    have : 1 ≤ 2 ^ s := Nat.one_le_two_pow
    omega
  have hout : ∀ ε, ∀ k < n, outMSS s d yt yf ε k < 2 ^ W := by
    intro ε k hk
    unfold outMSS ceilF
    exact lt_of_le_of_lt (Nat.div_le_self _ _) (hnum ε k hk)
  refine ⟨?_, hout⟩
  unfold stepMS
  simp only
  rw [numerMS_spec W n hW hn d yt yf true ht hf, numerMS_spec W n hW hn d yt yf false ht hf,
    ceilSlots_eq W n s hW hsW _ (hnum true), ceilSlots_eq W n s hW hsW _ (hnum false)]
  rfl

structure MSDom (n s : ℕ) (d : StepData) (R : Tab → Tab) : Prop where
  nonneg : ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) → ∀ ε k, 0 ≤ R T ε k
  le : ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) → ∀ ε, ∀ k < n,
    R T ε k ≤ MGSEc d.j d.N (fun r => (Eg d r : ℝ) / 2 ^ s) ((d.IP : ℝ) / 2 ^ s) T ε k

theorem mgsec_le_out (s : ℕ) (d : StepData) (yt yf : ℕ → ℕ) (T : Tab) (ε : Bool) (k : ℕ)
    (hT : ∀ ε', ∀ k' ≤ k, T ε' k' ≤ ((if ε' then yt k' else yf k' : ℕ) : ℝ) / 2 ^ s) :
    MGSEc d.j d.N (fun r => (Eg d r : ℝ) / 2 ^ s) ((d.IP : ℝ) / 2 ^ s) T ε k ≤
      (outMSS s d yt yf ε k : ℝ) / 2 ^ s := by
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  unfold MGSEc
  by_cases hc : ε = false ∧ k < d.j ∧ 2 ≤ d.N
  · simp only [hc, and_self, ↓reduceIte]
    obtain ⟨rfl, hk, hN⟩ := hc
    have h1 := hT false k le_rfl
    have h2 := hT true 0 (Nat.zero_le _)
    simp only [Bool.false_eq_true, ↓reduceIte] at h1 h2
    have hc1 := div_le_ceilF s (numMSS d yt yf false) k
    have hn : numMSS d yt yf false k = Eg d 0 * yf k + d.IP * yt 0 := by
      unfold numMSS clampd; simp [hk, hN]
    unfold outMSS
    refine le_trans ?_ (div_le_div_of_nonneg_right hc1 hs.le)
    rw [hn]; push_cast
    have hE : (0 : ℝ) ≤ Eg d 0 := Nat.cast_nonneg _
    have hI : (0 : ℝ) ≤ d.IP := Nat.cast_nonneg _
    rw [le_div_iff₀ hs, le_div_iff₀ hs] at *
    have e1 := mul_le_mul_of_nonneg_left h1 hE
    have e2 := mul_le_mul_of_nonneg_left h2 hI
    calc ((Eg d 0 : ℝ) / 2 ^ s * T false k + (d.IP : ℝ) / 2 ^ s * T true 0) * 2 ^ s * 2 ^ s
        = (Eg d 0 : ℝ) * (T false k * 2 ^ s) + (d.IP : ℝ) * (T true 0 * 2 ^ s) := by
          field_simp
      _ ≤ _ := add_le_add e1 e2
  · simp only [hc, ↓reduceIte]
    have := mgse_le_out s d yt yf T ε k hT
    have e : outMSS s d yt yf ε k = outMS s d yt yf ε k := by
      unfold outMSS outMS ceilF numMSS; simp [clampd, hc]
    rw [e]; exact this

theorem runMS_sound (W n s b : ℕ) (hW : 1 ≤ W) (hn : 1 ≤ n) (hsW : s ≤ W) (hbW : b ≤ W) :
    ∀ {ds : List StepData} {Rs : List (Tab → Tab)}, List.Forall₂ (MSDom n s) ds Rs →
    ∀ (T : Tab) (yt yf : ℕ → ℕ), (∀ ε k, 0 ≤ T ε k) → (∀ k < n, yt k < 2 ^ b ∧ yf k < 2 ^ b) →
    (∀ ε, ∀ k < n, T ε k ≤ ((if ε then yt k else yf k : ℕ) : ℝ) / 2 ^ s) →
    ∀ Y, runMS W n s b ds (pk W (tab yt n), pk W (tab yf n)) = some Y →
    ∀ ε, ∀ k < n, Rs.foldl (fun T R => R T) T ε k ≤
      (slot W (if ε then Y.1 else Y.2) k : ℝ) / 2 ^ s := by
  have hbw : 2 ^ b ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hbW
  intro ds Rs hD
  induction hD with
  | nil =>
    intro T yt yf _ hy hTy Y hrun ε k hk
    simp only [runMS, Option.some.injEq] at hrun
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
    simp only [runMS] at hrun
    split_ifs at hrun with hc
    simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hok, hf1⟩, hf2⟩ := hc
    obtain ⟨hst, hW'⟩ := stepMS_spec W n s b hW hn hsW hbW d hok yt yf hy
    rw [hst] at hf1 hf2 hrun
    simp only at hf1 hf2
    have hz1 := fitsB_spec W n b hW hbW _ (hW' true) hf1
    have hz2 := fitsB_spec W n b hW hbW _ (hW' false) hf2
    rw [List.foldl_cons]
    apply ih (R T) _ _ (hd.nonneg T hT0) (fun k hk => ⟨hz1 k hk, hz2 k hk⟩) _ Y hrun
    intro ε k hk
    refine (hd.le T hT0 ε k hk).trans ?_
    have := mgsec_le_out s d yt yf T ε k (fun ε' k' hk' => hTy ε' k' (by omega))
    cases ε <;> simpa using this

def msgroupOk (n s : ℕ) (d : StepData) (mn md cn cd : ℕ) : Bool :=
  decide (0 < md) && decide (0 < cd) && decide (2 ≤ d.N) && decide (n ≤ thr d.j true d.N) &&
  decide (n ≤ thr d.j false d.N) && decide (2 ^ s * cn ≤ d.IP * cd) &&
  (List.range d.N).all fun r => decide (2 ^ s * mn ^ r ≤ Eg d r * md ^ r * r.factorial)

theorem msdom_group (n s : ℕ) (d : StepData) (mn md cn cd : ℕ) (α : ℝ)
    (hd : msgroupOk n s d mn md cn cd = true) (us : List ℝ) (hu : ∀ u ∈ us, 0 ≤ u)
    (hm : lsum (us.map (· * exp (-α * d.j))) ≤ (mn : ℝ) / md) (hc : lsum us ≤ (cn : ℝ) / cd) :
    MSDom n s d (MstepsDetS α d.j us) := by
  unfold msgroupOk at hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hd
  obtain ⟨⟨⟨⟨⟨⟨hmd, hcd⟩, hN⟩, hnt⟩, hnf⟩, hIP⟩, hE⟩ := hd
  have hmdR : (0 : ℝ) < md := by exact_mod_cast hmd
  have hcdR : (0 : ℝ) < cd := by exact_mod_cast hcd
  have hs : (0 : ℝ) < 2 ^ s := by positivity
  have hnn : ∀ T : Tab, (∀ ε k, 0 ≤ T ε k) → ∀ ε k, 0 ≤ MstepsDetS α d.j us T ε k := by
    intro T hT
    clear hm hc
    induction us with
    | nil => exact hT
    | cons u us ih =>
      simp only [MstepsDetS]
      exact mstepS_nonneg (hu u (by simp)) (ih (fun v hv => hu v (List.mem_cons_of_mem _ hv)))
  refine ⟨hnn, ?_⟩
  intro T hT ε k hk
  have hpass : pass d.j ε d.N k = false := by
    have hthr : ¬ thr d.j ε d.N ≤ k := by cases ε <;> omega
    by_contra h
    exact hthr ((pass_iff d.j d.N ε k).1 (Bool.eq_true_of_not_eq_false h))
  have hu' : ∀ v ∈ us.map (· * exp (-α * d.j)), 0 ≤ v := by
    intro v hv
    simp only [List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    exact mul_nonneg (hu w hw) (exp_pos _).le
  refine msteps_scaled_le d.j d.N hN us _ _ T hu hT (fun r hr => ?_) ?_ ε k hpass
  · have hs0 : 0 ≤ lsum (us.map (· * exp (-α * d.j))) := lsum_nonneg hu'
    have h1 := (esym_le hu' r).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hs0 hm r) (by positivity))
    have h2 : ((mn : ℝ) / md) ^ r / r.factorial ≤ (Eg d r : ℝ) / 2 ^ s := by
      have := hE r hr
      have hR : ((2 ^ s * mn ^ r : ℕ) : ℝ) ≤ ((Eg d r * md ^ r * r.factorial : ℕ) : ℝ) := by
        exact_mod_cast this
      push_cast at hR
      rw [div_pow, div_div, div_le_div_iff₀ (by positivity) hs]
      nlinarith [pow_pos hmdR r]
    exact h1.trans h2
  · have hR : ((2 ^ s * cn : ℕ) : ℝ) ≤ ((d.IP * cd : ℕ) : ℝ) := by exact_mod_cast hIP
    push_cast at hR
    refine hc.trans ?_
    rw [div_le_div_iff₀ hcdR hs]; linarith

end ChenRay.Rosser.Packed
