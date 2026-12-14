import Mathlib

/-!
# Finite Shannon Entropy, Pinsker's Inequality, and Tao's Entropy Decrement Core

Self-contained finite-sample information theory over weighted finite sets `(Ω, w)`:
- Shannon entropy `rvEnt`, conditional entropy `rvCondEnt`, mutual information `rvMutInfo`,
- Gibbs' inequality (`kl_nonneg`) and Pinsker's inequality (`pinsker`),
- Subadditivity, conditioning reduces entropy, and the multi-block entropy decrement
  inequality used in Tao (2016, Forum Math. Pi) for log-averaged two-point Chowla.
-/

namespace Tao2016Chowla

open scoped BigOperators
open Finset Real

noncomputable section

/-! ### Section 1: Scalar log inequalities and Pinsker's inequality -/

private lemma scalar_pinsker_aux (t : ℝ) (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * (t * Real.log t - t + 1) := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · norm_num
  let g : ℝ → ℝ := fun u => (2 * u + 4) * (u * Real.log u - u + 1) - 3 * (u - 1) ^ 2
  let g' : ℝ → ℝ := fun u => (4 * u + 4) * Real.log u - 8 * (u - 1)
  let g'' : ℝ → ℝ := fun u => 4 * Real.log u + 4 / u - 4
  have hg1 : g 1 = 0 := by dsimp [g]; norm_num
  have hg'1 : g' 1 = 0 := by dsimp [g']; norm_num
  have hd1 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt g (g' u) u := by
    intro u hu
    have hne : u ≠ 0 := ne_of_gt hu
    have hlog : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hne
    have h1 : HasDerivAt (fun x => 2 * x + 4) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).add_const (4 : ℝ)
    have h2 : HasDerivAt (fun x => x * Real.log x - x + 1) (Real.log u) u := by
      have hm : HasDerivAt (fun x => x * Real.log x) (1 * Real.log u + u * u⁻¹) u :=
        (hasDerivAt_id u).mul hlog
      have hsub := (hm.sub (hasDerivAt_id u)).add_const (1 : ℝ)
      convert hsub using 1
      · funext x; simp
      · rw [one_mul, mul_inv_cancel₀ hne]; ring
    have h3 : HasDerivAt (fun x => 3 * (x - 1) ^ 2) (6 * (u - 1)) u := by
      have hp : HasDerivAt (fun x => (x - 1) ^ 2) (2 * (u - 1) ^ 1 * 1) u :=
        ((hasDerivAt_id u).sub_const (1 : ℝ)).pow 2
      convert hp.const_mul (3 : ℝ) using 1
      ring
    convert (h1.mul h2).sub h3 using 1
    dsimp [g']
    ring
  have hd2 : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivAt g' (g'' u) u := by
    intro u hu
    have hne : u ≠ 0 := ne_of_gt hu
    have h1 : HasDerivAt (fun x => 4 * x + 4) 4 u := by
      simpa using ((hasDerivAt_id u).const_mul (4 : ℝ)).add_const (4 : ℝ)
    have h2 : HasDerivAt Real.log u⁻¹ u := Real.hasDerivAt_log hne
    have h3 : HasDerivAt (fun x => 8 * (x - 1)) 8 u := by
      simpa using (((hasDerivAt_id u).sub_const (1 : ℝ)).const_mul (8 : ℝ))
    convert (h1.mul h2).sub h3 using 1
    dsimp [g'']
    field_simp [hne]
    ring
  have hg''_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ g'' u := by
    intro u hu
    have hinv : 0 < u⁻¹ := inv_pos.mpr hu
    have hle := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at hle
    dsimp [g'']
    rw [div_eq_mul_inv]
    linarith
  have hg'_mono : MonotoneOn g' (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun u hu => (hd2 u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd2 u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd2 u (interior_subset hu)).deriv]; exact hg''_nn u (interior_subset hu))
  have hgt0 : 0 ≤ g t := by
    rcases le_total t 1 with ht1 | h1t
    · have hanti : AntitoneOn g (Set.Ioc 0 1) := by
        refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) ?_ ?_ ?_
        · intro u hu
          exact (hd1 u hu.1).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Ioc] at hu
          exact (hd1 u hu.1).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Ioc] at hu
          rw [(hd1 u hu.1).deriv, ← hg'1]
          exact hg'_mono hu.1 (by norm_num) hu.2.le
      have := hanti ⟨hpos, ht1⟩ ⟨by norm_num, le_rfl⟩ ht1
      linarith [hg1]
    · have hmono : MonotoneOn g (Set.Ici 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 1) ?_ ?_ ?_
        · intro u hu
          exact (hd1 u (Set.mem_Ioi.mpr (lt_of_lt_of_le zero_lt_one hu))).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Ici] at hu
          exact (hd1 u (Set.mem_Ioi.mpr (lt_trans zero_lt_one hu))).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Ici] at hu
          have hu0 : u ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (lt_trans zero_lt_one hu)
          rw [(hd1 u hu0).deriv, ← hg'1]
          exact hg'_mono (by norm_num) hu0 hu.le
      have := hmono (by norm_num : (1 : ℝ) ∈ Set.Ici 1) h1t h1t
      linarith [hg1]
  dsimp [g] at hgt0
  linarith

/-! ### Section 2: KL divergence and Shannon entropy on finite sets -/

def klDiv {α : Type*} (s : Finset α) (p q : α → ℝ) : ℝ :=
  ∑ x ∈ s, p x * Real.log (p x / q x)

def shannonEnt {α : Type*} (s : Finset α) (p : α → ℝ) : ℝ :=
  - ∑ x ∈ s, p x * Real.log (p x)

lemma klDiv_nonneg {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hsum : ∑ x ∈ s, q x ≤ ∑ x ∈ s, p x)
    (habs : ∀ x ∈ s, q x = 0 → p x = 0) :
    0 ≤ klDiv s p q := by
  have hterm : ∀ x ∈ s, p x - q x ≤ p x * Real.log (p x / q x) := by
    intro x hx
    rcases eq_or_lt_of_le (hp x hx) with hp0 | hppos
    · rw [← hp0, zero_mul, zero_sub]
      linarith [hq x hx]
    · have hqne : q x ≠ 0 := fun h0 => hppos.ne' (habs x hx h0)
      have hqpos : 0 < q x := lt_of_le_of_ne (hq x hx) hqne.symm
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hppos)
      rw [Real.log_div hqpos.ne' hppos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hppos.le
      have hcancel : p x * (q x / p x - 1) = q x - p x := by
        field_simp [hppos.ne']
      rw [hcancel] at hmul
      rw [Real.log_div hppos.ne' hqpos.ne']
      linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_sub_distrib] at hsum_le
  unfold klDiv
  linarith

lemma pinsker {α : Type*} (s : Finset α) (p q : α → ℝ)
    (hp : ∀ x ∈ s, 0 ≤ p x) (hq : ∀ x ∈ s, 0 ≤ q x)
    (hsp : ∑ x ∈ s, p x = 1) (hsq : ∑ x ∈ s, q x = 1)
    (habs : ∀ x ∈ s, q x = 0 → p x = 0) :
    (∑ x ∈ s, |p x - q x|) ^ 2 ≤ 2 * klDiv s p q := by
  let a : α → ℝ := fun x => Real.sqrt ((2 * p x + 4 * q x) / 3)
  let b : α → ℝ := fun x =>
    if 2 * p x + 4 * q x = 0 then 0 else |p x - q x| / Real.sqrt ((2 * p x + 4 * q x) / 3)
  have hab : ∀ x ∈ s, |p x - q x| = a x * b x := by
    intro x hx
    dsimp [a, b]
    split_ifs with h0
    · have hp0 : p x = 0 := by linarith [hp x hx, hq x hx]
      have hq0 : q x = 0 := by linarith [hp x hx, hq x hx]
      simp [hp0, hq0]
    · have hpos : 0 < (2 * p x + 4 * q x) / 3 := by
        have hnn : 0 ≤ 2 * p x + 4 * q x := by linarith [hp x hx, hq x hx]
        have hgt : 0 < 2 * p x + 4 * q x := lt_of_le_of_ne hnn (Ne.symm h0)
        linarith
      have hsne : Real.sqrt ((2 * p x + 4 * q x) / 3) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [mul_div_cancel₀ _ hsne]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq s a b
  have hlhs : ∑ x ∈ s, |p x - q x| = ∑ x ∈ s, a x * b x := Finset.sum_congr rfl hab
  have ha_sum : ∑ x ∈ s, a x ^ 2 = 2 := by
    have ha2 : ∀ x ∈ s, a x ^ 2 = (2 * p x + 4 * q x) / 3 := by
      intro x hx
      dsimp [a]
      exact Real.sq_sqrt (by linarith [hp x hx, hq x hx])
    rw [Finset.sum_congr rfl ha2, ← Finset.sum_div, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, hsp, hsq]
    norm_num
  have hb_term : ∀ x ∈ s, b x ^ 2 ≤ p x * Real.log (p x / q x) - p x + q x := by
    intro x hx
    dsimp [b]
    split_ifs with h0
    · have hp0 : p x = 0 := by linarith [hp x hx, hq x hx]
      have hq0 : q x = 0 := by linarith [hp x hx, hq x hx]
      simp [hp0, hq0]
    · have hpos : 0 < (2 * p x + 4 * q x) / 3 := by
        have hnn : 0 ≤ 2 * p x + 4 * q x := by linarith [hp x hx, hq x hx]
        have hgt : 0 < 2 * p x + 4 * q x := lt_of_le_of_ne hnn (Ne.symm h0)
        linarith
      have hqne : q x ≠ 0 := by
        intro hq0
        have hp0 := habs x hx hq0
        exact h0 (by linarith)
      have hqpos : 0 < q x := lt_of_le_of_ne (hq x hx) hqne.symm
      rw [div_pow, sq_abs, Real.sq_sqrt hpos.le, div_le_iff₀ hpos]
      have hsc := scalar_pinsker_aux (p x / q x) (div_nonneg (hp x hx) hqpos.le)
      have hmul := mul_le_mul_of_nonneg_left hsc hqpos.le
      have hleft : q x * (3 * (p x / q x - 1) ^ 2) = 3 * (p x - q x) ^ 2 / q x := by
        field_simp [hqpos.ne']
      have hright : q x * ((2 * (p x / q x) + 4) * (p x / q x * Real.log (p x / q x) - p x / q x + 1)) =
          (2 * p x + 4 * q x) * (p x * Real.log (p x / q x) - p x + q x) / q x := by
        field_simp [hqpos.ne']
      rw [hleft, hright] at hmul
      have hclear := (div_le_div_iff_of_pos_right hqpos).mp hmul
      linarith
  have hb_sum : ∑ x ∈ s, b x ^ 2 ≤ klDiv s p q := by
    calc
      ∑ x ∈ s, b x ^ 2 ≤ ∑ x ∈ s, (p x * Real.log (p x / q x) - p x + q x) :=
        Finset.sum_le_sum hb_term
      _ = klDiv s p q - (∑ x ∈ s, p x) + (∑ x ∈ s, q x) := by
        unfold klDiv
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = klDiv s p q := by rw [hsp, hsq]; ring
  rw [hlhs]
  calc
    (∑ x ∈ s, a x * b x) ^ 2 ≤ (∑ x ∈ s, a x ^ 2) * (∑ x ∈ s, b x ^ 2) := hcs
    _ = 2 * (∑ x ∈ s, b x ^ 2) := by rw [ha_sum]
    _ ≤ 2 * klDiv s p q := by linarith

lemma shannonEnt_nonneg {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp0 : ∀ x ∈ s, 0 ≤ p x) (hp1 : ∀ x ∈ s, p x ≤ 1) :
    0 ≤ shannonEnt s p := by
  unfold shannonEnt
  rw [neg_nonneg]
  refine Finset.sum_nonpos fun x hx => ?_
  rcases eq_or_lt_of_le (hp0 x hx) with h0 | hpos
  · rw [← h0, zero_mul]
  · exact mul_nonpos_of_nonneg_of_nonpos hpos.le (Real.log_nonpos hpos.le (hp1 x hx))

lemma shannonEnt_le_log_card {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp0 : ∀ x ∈ s, 0 ≤ p x) (hsp : ∑ x ∈ s, p x = 1) (hs : s.Nonempty) :
    shannonEnt s p ≤ Real.log (s.card : ℝ) := by
  have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  let u : α → ℝ := fun _ => (s.card : ℝ)⁻¹
  have hkl : 0 ≤ klDiv s p u := by
    refine klDiv_nonneg s p u hp0 (fun _ _ => by positivity) ?_ (fun x _ hu0 => ?_)
    · rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_pos.ne', hsp]
    · exact absurd hu0 (inv_ne_zero hc_pos.ne')
  have hkl_eq : klDiv s p u = Real.log (s.card : ℝ) - shannonEnt s p := by
    unfold klDiv shannonEnt
    have hterm : ∀ x ∈ s, p x * Real.log (p x / u x) = p x * Real.log (p x) + p x * Real.log (s.card : ℝ) := by
      intro x hx
      rcases eq_or_lt_of_le (hp0 x hx) with h0 | hpos
      · simp [← h0]
      · dsimp [u]
        rw [div_inv_eq_mul, Real.log_mul hpos.ne' hc_pos.ne', mul_add]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsp, one_mul]
    ring
  linarith

/-! ### Section 3: Weighted finite sample spaces and random-variable entropy -/

def push {α : Type*} [DecidableEq α] (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (a : α) : ℝ :=
  ∑ n ∈ Ω.filter (fun n => X n = a), w n

lemma push_nonneg {α : Type*} [DecidableEq α] (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n)
    (X : ℕ → α) (a : α) : 0 ≤ push Ω w X a :=
  Finset.sum_nonneg fun n hn => hw n (Finset.mem_filter.mp hn).1

lemma sum_push {α : Type*} [Fintype α] [DecidableEq α] (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) :
    ∑ a : α, push Ω w X a = ∑ n ∈ Ω, w n := by
  unfold push
  rw [← Finset.sum_fiberwise_of_maps_to (g := X) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]

lemma push_le_one {α : Type*} [Fintype α] [DecidableEq α] (Ω : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1) (X : ℕ → α) (a : α) :
    push Ω w X a ≤ 1 := by
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun n hn _ => hw n hn)

lemma sum_push_pair_snd {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (b : β) :
    ∑ a : α, push Ω w (fun n => (X n, Y n)) (a, b) = push Ω w Y b := by
  unfold push
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Ω.filter (fun n => Y n = b))
    (t := (Finset.univ : Finset α)) (g := X) (f := w) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Prod.mk.injEq]
  tauto

lemma sum_push_pair_fst {α β : Type*} [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (a : α) :
    ∑ b : β, push Ω w (fun n => (X n, Y n)) (a, b) = push Ω w X a := by
  unfold push
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Ω.filter (fun n => X n = a))
    (t := (Finset.univ : Finset β)) (g := Y) (f := w) (fun _ _ => Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun b _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext n
  simp only [Finset.mem_filter, Prod.mk.injEq]
  tauto

lemma push_pair_eq_zero_of_fst {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n)
    (X : ℕ → α) (Y : ℕ → β) {a : α} {b : β} (h0 : push Ω w X a = 0) :
    push Ω w (fun n => (X n, Y n)) (a, b) = 0 := by
  have hsub : Ω.filter (fun n => (X n, Y n) = (a, b)) ⊆ Ω.filter (fun n => X n = a) := by
    intro n hn
    simp only [Finset.mem_filter, Prod.mk.injEq] at hn ⊢
    exact ⟨hn.1, hn.2.1⟩
  have hle : push Ω w (fun n => (X n, Y n)) (a, b) ≤ push Ω w X a :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hw n (Finset.mem_filter.mp hn).1)
  linarith [push_nonneg Ω w hw (fun n => (X n, Y n)) (a, b)]

lemma push_pair_eq_zero_of_snd {α β : Type*} [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n)
    (X : ℕ → α) (Y : ℕ → β) {a : α} {b : β} (h0 : push Ω w Y b = 0) :
    push Ω w (fun n => (X n, Y n)) (a, b) = 0 := by
  have hsub : Ω.filter (fun n => (X n, Y n) = (a, b)) ⊆ Ω.filter (fun n => Y n = b) := by
    intro n hn
    simp only [Finset.mem_filter, Prod.mk.injEq] at hn ⊢
    exact ⟨hn.1, hn.2.2⟩
  have hle : push Ω w (fun n => (X n, Y n)) (a, b) ≤ push Ω w Y b :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n hn _ => hw n (Finset.mem_filter.mp hn).1)
  linarith [push_nonneg Ω w hw (fun n => (X n, Y n)) (a, b)]

def rvEnt {α : Type*} [Fintype α] [DecidableEq α] (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) : ℝ :=
  shannonEnt Finset.univ (push Ω w X)

def rvCondEnt {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) : ℝ :=
  rvEnt Ω w (fun n => (X n, Y n)) - rvEnt Ω w Y

def rvMutInfo {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) : ℝ :=
  rvEnt Ω w X - rvCondEnt Ω w X Y

lemma rvEnt_nonneg {α : Type*} [Fintype α] [DecidableEq α] (Ω : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1) (X : ℕ → α) :
    0 ≤ rvEnt Ω w X :=
  shannonEnt_nonneg _ _ (fun a _ => push_nonneg Ω w hw X a)
    (fun a _ => push_le_one Ω w hw hsum X a)

lemma rvEnt_le_log_card {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1) (X : ℕ → α) :
    rvEnt Ω w X ≤ Real.log (Fintype.card α : ℝ) := by
  have hsp : ∑ a ∈ (Finset.univ : Finset α), push Ω w X a = 1 := by
    rw [sum_push, hsum]
  simpa [rvEnt, Finset.card_univ] using
    shannonEnt_le_log_card Finset.univ (push Ω w X) (fun a _ => push_nonneg Ω w hw X a)
      hsp Finset.univ_nonempty

lemma rvEnt_eq_of_equiv {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (e : α ≃ β) :
    rvEnt Ω w (fun n => e (X n)) = rvEnt Ω w X := by
  unfold rvEnt shannonEnt
  congr 1
  refine Fintype.sum_equiv e.symm _ _ fun b => ?_
  have hp : push Ω w (fun n => e (X n)) b = push Ω w X (e.symm b) := by
    unfold push
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by rw [← h2, Equiv.symm_apply_apply]⟩,
      fun ⟨h1, h2⟩ => ⟨h1, by rw [h2, Equiv.apply_symm_apply]⟩⟩
  rw [hp]

lemma rvEnt_pair_comm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) :
    rvEnt Ω w (fun n => (X n, Y n)) = rvEnt Ω w (fun n => (Y n, X n)) :=
  (rvEnt_eq_of_equiv Ω w (fun n => (X n, Y n)) (Equiv.prodComm α β)).symm

lemma rvEnt_pair_assoc {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (Y : ℕ → β) (Z : ℕ → γ) :
    rvEnt Ω w (fun n => ((X n, Y n), Z n)) = rvEnt Ω w (fun n => (X n, (Y n, Z n))) :=
  (rvEnt_eq_of_equiv Ω w (fun n => ((X n, Y n), Z n)) (Equiv.prodAssoc α β γ)).symm

lemma rvEnt_pair_comp_eq {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (X : ℕ → α) (f : α → β) :
    rvEnt Ω w (fun n => (X n, f (X n))) = rvEnt Ω w X := by
  unfold rvEnt shannonEnt
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (f a)]
  · have hp : push Ω w (fun n => (X n, f (X n))) (a, f a) = push Ω w X a := by
      unfold push
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext n
      simp only [Finset.mem_filter, Prod.mk.injEq]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2, by rw [h2]⟩⟩
    rw [hp]
  · intro b _ hb
    have hp0 : push Ω w (fun n => (X n, f (X n))) (a, b) = 0 := by
      unfold push
      refine Finset.sum_eq_zero fun n hn => ?_
      simp only [Finset.mem_filter, Prod.mk.injEq] at hn
      exact absurd (hn.2.1 ▸ hn.2.2).symm hb
    simp [hp0]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma rvCondEnt_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (X : ℕ → α) (Y : ℕ → β) :
    0 ≤ rvCondEnt Ω w X Y := by
  unfold rvCondEnt rvEnt shannonEnt
  rw [Fintype.sum_prod_type_right]
  have hterm : ∀ b : β,
      push Ω w Y b * Real.log (push Ω w Y b) ≥
        ∑ a : α, push Ω w (fun n => (X n, Y n)) (a, b) *
          Real.log (push Ω w (fun n => (X n, Y n)) (a, b)) := by
    intro b
    have hsum_b := sum_push_pair_snd Ω w X Y b
    have hle : ∀ a : α,
        push Ω w (fun n => (X n, Y n)) (a, b) *
          Real.log (push Ω w (fun n => (X n, Y n)) (a, b)) ≤
        push Ω w (fun n => (X n, Y n)) (a, b) * Real.log (push Ω w Y b) := by
      intro a
      rcases eq_or_lt_of_le (push_nonneg Ω w hw (fun n => (X n, Y n)) (a, b)) with h0 | hpos
      · simp [← h0]
      · have hle_y : push Ω w (fun n => (X n, Y n)) (a, b) ≤ push Ω w Y b := by
          rw [← hsum_b]
          exact Finset.single_le_sum (fun a' _ => push_nonneg Ω w hw _ (a', b)) (Finset.mem_univ a)
        exact mul_le_mul_of_nonneg_left (Real.log_le_log hpos hle_y) hpos.le
    calc
      ∑ a : α, push Ω w (fun n => (X n, Y n)) (a, b) *
          Real.log (push Ω w (fun n => (X n, Y n)) (a, b))
        ≤ ∑ a : α, push Ω w (fun n => (X n, Y n)) (a, b) * Real.log (push Ω w Y b) :=
          Finset.sum_le_sum fun a _ => hle a
      _ = push Ω w Y b * Real.log (push Ω w Y b) := by rw [← Finset.sum_mul, hsum_b]
  have htot := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) => hterm b
  linarith

lemma rvEnt_comp_le {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (X : ℕ → α) (f : α → β) :
    rvEnt Ω w (fun n => f (X n)) ≤ rvEnt Ω w X := by
  have h1 := rvCondEnt_nonneg Ω w hw X (fun n => f (X n))
  unfold rvCondEnt at h1
  rw [rvEnt_pair_comp_eq Ω w X f] at h1
  linarith

lemma rvMutInfo_eq_kl {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (X : ℕ → α) (Y : ℕ → β) :
    rvMutInfo Ω w X Y =
      klDiv Finset.univ (push Ω w (fun n => (X n, Y n)))
        (fun ab => push Ω w X ab.1 * push Ω w Y ab.2) := by
  unfold rvMutInfo rvCondEnt rvEnt shannonEnt klDiv
  have hterm : ∀ ab : α × β,
      push Ω w (fun n => (X n, Y n)) ab *
          Real.log (push Ω w (fun n => (X n, Y n)) ab / (push Ω w X ab.1 * push Ω w Y ab.2)) =
        push Ω w (fun n => (X n, Y n)) ab * Real.log (push Ω w (fun n => (X n, Y n)) ab) -
        push Ω w (fun n => (X n, Y n)) ab * Real.log (push Ω w X ab.1) -
        push Ω w (fun n => (X n, Y n)) ab * Real.log (push Ω w Y ab.2) := by
    intro ⟨a, b⟩
    rcases eq_or_lt_of_le (push_nonneg Ω w hw (fun n => (X n, Y n)) (a, b)) with h0 | hpos
    · simp [← h0]
    · have hpa : push Ω w X a ≠ 0 := fun h => hpos.ne' (push_pair_eq_zero_of_fst Ω w hw X Y h)
      have hpb : push Ω w Y b ≠ 0 := fun h => hpos.ne' (push_pair_eq_zero_of_snd Ω w hw X Y h)
      rw [Real.log_div hpos.ne' (mul_ne_zero hpa hpb), Real.log_mul hpa hpb]
      ring
  rw [Finset.sum_congr rfl fun ab _ => hterm ab]
  simp only [Finset.sum_sub_distrib]
  have hX : ∑ ab : α × β, push Ω w (fun n => (X n, Y n)) ab * Real.log (push Ω w X ab.1) =
      ∑ a : α, push Ω w X a * Real.log (push Ω w X a) := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [← Finset.sum_mul, sum_push_pair_fst]
  have hY : ∑ ab : α × β, push Ω w (fun n => (X n, Y n)) ab * Real.log (push Ω w Y ab.2) =
      ∑ b : β, push Ω w Y b * Real.log (push Ω w Y b) := by
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun b _ => ?_
    dsimp only
    rw [← Finset.sum_mul, sum_push_pair_snd]
  rw [hX, hY]
  ring

lemma rvMutInfo_nonneg {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1)
    (X : ℕ → α) (Y : ℕ → β) :
    0 ≤ rvMutInfo Ω w X Y := by
  rw [rvMutInfo_eq_kl Ω w hw X Y]
  refine klDiv_nonneg _ _ _ (fun _ _ => push_nonneg Ω w hw _ _)
    (fun ab _ => mul_nonneg (push_nonneg Ω w hw X ab.1) (push_nonneg Ω w hw Y ab.2)) ?_ ?_
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, sum_push, hsum, mul_one, sum_push, hsum]
    exact le_rfl
  · rintro ⟨a, b⟩ _ h0
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact push_pair_eq_zero_of_fst Ω w hw X Y ha
    · exact push_pair_eq_zero_of_snd Ω w hw X Y hb

lemma rvEnt_pair_le_add {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1)
    (X : ℕ → α) (Y : ℕ → β) :
    rvEnt Ω w (fun n => (X n, Y n)) ≤ rvEnt Ω w X + rvEnt Ω w Y := by
  have h := rvMutInfo_nonneg Ω w hw hsum X Y
  unfold rvMutInfo rvCondEnt at h
  linarith

/-- Conditioning reduces entropy: `H(X | Y, Z) ≤ H(X | Y)`. -/
lemma rvCondEnt_le_of_pair {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n)
    (X : ℕ → α) (Y : ℕ → β) (Z : ℕ → γ) :
    rvCondEnt Ω w X (fun n => (Y n, Z n)) ≤ rvCondEnt Ω w X Y := by
  -- Equivalent to `∑_{y} p(y) * I(X ; Z | Y = y) ≥ 0`
  let pXYZ : α × β × γ → ℝ := push Ω w (fun n => (X n, (Y n, Z n)))
  let pXY : α × β → ℝ := push Ω w (fun n => (X n, Y n))
  let pYZ : β × γ → ℝ := push Ω w (fun n => (Y n, Z n))
  let pY : β → ℝ := push Ω w Y
  let q : α × β × γ → ℝ := fun ⟨a, b, c⟩ =>
    if pY b = 0 then 0 else pXY (a, b) * pYZ (b, c) / pY b
  have hkl : 0 ≤ klDiv Finset.univ pXYZ q := by
    refine klDiv_nonneg _ _ _ (fun _ _ => push_nonneg Ω w hw _ _) ?_ ?_ ?_
    · rintro ⟨a, b, c⟩ _
      dsimp [q]
      split_ifs
      · exact le_rfl
      · exact div_nonneg (mul_nonneg (push_nonneg Ω w hw _ _) (push_nonneg Ω w hw _ _))
          (push_nonneg Ω w hw _ _)
    · have hsum_q : ∑ x : α × β × γ, q x = ∑ n ∈ Ω, w n := by
        rw [Fintype.sum_prod_type]
        calc
          ∑ a : α, ∑ bc : β × γ, q (a, bc)
            = ∑ b : β, ∑ a : α, ∑ c : γ, q (a, b, c) := by
              simp_rw [Fintype.sum_prod_type]
              rw [Finset.sum_comm]
          _ = ∑ b : β, pY b := by
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hb : pY b = 0
              · simp [q, hb]
              · have h1 : ∀ a : α, ∑ c : γ, q (a, b, c) = pXY (a, b) := by
                  intro a
                  dsimp [q]
                  simp only [hb, ite_false, ← Finset.sum_div, ← Finset.mul_sum]
                  have hs : ∑ c : γ, pYZ (b, c) = pY b := sum_push_pair_fst Ω w Y Z b
                  rw [hs, mul_div_cancel_right₀ _ hb]
                simp_rw [h1]
                exact sum_push_pair_snd Ω w X Y b
          _ = ∑ n ∈ Ω, w n := sum_push Ω w Y
      rw [hsum_q, show ∑ x : α × β × γ, pXYZ x = ∑ n ∈ Ω, w n from sum_push Ω w _]
    · rintro ⟨a, b, c⟩ _ hq0
      dsimp [q] at hq0
      by_cases hb : pY b = 0
      · have hYZ0 : pYZ (b, c) = 0 := push_pair_eq_zero_of_fst Ω w hw Y Z hb
        exact push_pair_eq_zero_of_snd Ω w hw X (fun n => (Y n, Z n)) hYZ0
      · simp only [hb, ite_false, div_eq_zero_iff] at hq0
        rcases hq0 with hmul | hb0
        · rcases mul_eq_zero.mp hmul with hxy | hyz
          · have hsub : Ω.filter (fun n => (X n, (Y n, Z n)) = (a, (b, c))) ⊆
                Ω.filter (fun n => (X n, Y n) = (a, b)) := by
              intro n hn
              simp only [Finset.mem_filter, Prod.mk.injEq] at hn ⊢
              exact ⟨hn.1, hn.2.1, hn.2.2.1⟩
            have hle : pXYZ (a, b, c) ≤ pXY (a, b) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun n hn _ => hw n (Finset.mem_filter.mp hn).1)
            linarith [push_nonneg Ω w hw (fun n => (X n, (Y n, Z n))) (a, b, c)]
          · exact push_pair_eq_zero_of_snd Ω w hw X (fun n => (Y n, Z n)) hyz
        · exact False.elim hb0
  have hkl_eq : klDiv Finset.univ pXYZ q =
      rvCondEnt Ω w X Y - rvCondEnt Ω w X (fun n => (Y n, Z n)) := by
    unfold klDiv rvCondEnt rvEnt shannonEnt
    have hterm : ∀ x : α × β × γ,
        pXYZ x * Real.log (pXYZ x / q x) =
          pXYZ x * Real.log (pXYZ x) - pXYZ x * Real.log (pXY (x.1, x.2.1)) -
          pXYZ x * Real.log (pYZ x.2) + pXYZ x * Real.log (pY x.2.1) := by
      rintro ⟨a, b, c⟩
      rcases eq_or_lt_of_le (push_nonneg Ω w hw (fun n => (X n, (Y n, Z n))) (a, b, c)) with h0 | hpos
      · have h0' : pXYZ (a, b, c) = 0 := h0.symm
        simp [h0']
      · have hyz_ne : pYZ (b, c) ≠ 0 :=
          fun h => hpos.ne' (push_pair_eq_zero_of_snd Ω w hw X (fun n => (Y n, Z n)) h)
        have hy_ne : pY b ≠ 0 :=
          fun h => hyz_ne (push_pair_eq_zero_of_fst Ω w hw Y Z h)
        have hxy_ne : pXY (a, b) ≠ 0 := by
          intro h
          have hsub : Ω.filter (fun n => (X n, (Y n, Z n)) = (a, (b, c))) ⊆
              Ω.filter (fun n => (X n, Y n) = (a, b)) := by
            intro n hn
            simp only [Finset.mem_filter, Prod.mk.injEq] at hn ⊢
            exact ⟨hn.1, hn.2.1, hn.2.2.1⟩
          have hle : pXYZ (a, b, c) ≤ pXY (a, b) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub
              (fun n hn _ => hw n (Finset.mem_filter.mp hn).1)
          linarith
        dsimp [q]
        simp only [hy_ne, ite_false]
        rw [Real.log_div hpos.ne' (div_ne_zero (mul_ne_zero hxy_ne hyz_ne) hy_ne),
          Real.log_div (mul_ne_zero hxy_ne hyz_ne) hy_ne,
          Real.log_mul hxy_ne hyz_ne]
        ring
    rw [Finset.sum_congr rfl fun x _ => hterm x]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have hm1 : ∑ x : α × β × γ, pXYZ x * Real.log (pXY (x.1, x.2.1)) =
        ∑ ab : α × β, pXY ab * Real.log (pXY ab) := by
      have heq := Fintype.sum_equiv (Equiv.prodAssoc α β γ).symm
        (fun x : α × β × γ => pXYZ x * Real.log (pXY (x.1, x.2.1)))
        (fun y : (α × β) × γ => push Ω w (fun n => ((X n, Y n), Z n)) y * Real.log (pXY y.1))
        (fun ⟨a, b, c⟩ => by
          dsimp [pXYZ, push, Equiv.prodAssoc]
          congr 1
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext n; simp only [Finset.mem_filter, Prod.mk.injEq]; tauto)
      rw [heq, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ab _ => ?_
      dsimp only
      rw [← Finset.sum_mul, sum_push_pair_fst]
    have hm2 : ∑ x : α × β × γ, pXYZ x * Real.log (pYZ x.2) =
        ∑ bc : β × γ, pYZ bc * Real.log (pYZ bc) := by
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun bc _ => ?_
      dsimp only
      rw [← Finset.sum_mul, sum_push_pair_snd]
    have hm3 : ∑ x : α × β × γ, pXYZ x * Real.log (pY x.2.1) =
        ∑ b : β, pY b * Real.log (pY b) := by
      rw [Fintype.sum_prod_type_right]
      have h1 : ∀ bc : β × γ, (∑ a : α, pXYZ (a, bc) * Real.log (pY bc.1)) =
          pYZ bc * Real.log (pY bc.1) := by
        intro bc
        rw [← Finset.sum_mul, sum_push_pair_snd]
      simp_rw [h1]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [← Finset.sum_mul, sum_push_pair_fst]
    rw [hm1, hm2, hm3]
    ring
  linarith

/-! ### Section 4: Tao's multi-block entropy decrement inequality and Pinsker bound -/

/-- Exact one-step chain rule inequality:
`I(A ; B) ≤ I(A ; B | C) + I(B ; C)` rearranged as
`I(A ; B) ≤ (H(A | C) - H(A | B, C)) + (H(B) - H(B | C))`. -/
lemma mutInfo_le_cond_add_block {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n)
    (A : ℕ → α) (B : ℕ → β) (C : ℕ → γ) :
    rvMutInfo Ω w A B ≤
      (rvCondEnt Ω w A C - rvCondEnt Ω w A (fun n => (B n, C n))) +
        (rvEnt Ω w B - rvCondEnt Ω w B C) := by
  have h1 := rvCondEnt_le_of_pair Ω w hw B A C
  -- Wait: use symmetry! `H(B | A, C) ≤ H(B | A)` is `H(A, B, C) - H(A, C) ≤ H(A, B) - H(A)`
  -- i.e. `H(A) - H(A, B) + H(B) ≤ H(A, C) - H(A, B, C) + H(B)` = `(H(A|C) - H(A|B,C)) + (H(B) - H(B|C))`!
  unfold rvMutInfo rvCondEnt at h1 ⊢
  have heq1 : rvEnt Ω w (fun n => (B n, (A n, C n))) = rvEnt Ω w (fun n => (A n, (B n, C n))) := by
    let e : β × (α × γ) ≃ α × (β × γ) :=
      { toFun := fun ⟨b, a, c⟩ => (a, b, c)
        invFun := fun ⟨a, b, c⟩ => (b, a, c)
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have h := rvEnt_eq_of_equiv Ω w (fun n => (B n, (A n, C n))) e
    exact h.symm
  have heq2 : rvEnt Ω w (fun n => (B n, A n)) = rvEnt Ω w (fun n => (A n, B n)) :=
    rvEnt_pair_comm Ω w B A
  rw [heq1, heq2] at h1
  linarith

/-- Strengthened telescoping form of Tao's multi-block entropy decrement inequality:
`∑ j : Fin K, I(A ; B j) ≤ (H(A) - H(A | B_0,...,B_{K-1})) + (∑ j, H(B j)) - H(B_0,...,B_{K-1})`. -/
lemma sum_mutInfo_le_ent_decrement_strong {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1)
    (A : ℕ → α) :
    ∀ (K : ℕ) (B : Fin K → ℕ → β),
      ∑ j : Fin K, rvMutInfo Ω w A (B j) ≤
        (rvEnt Ω w A - rvCondEnt Ω w A (fun n => fun j : Fin K => B j n)) +
          (∑ j : Fin K, rvEnt Ω w (B j)) -
          rvEnt Ω w (fun n => fun j : Fin K => B j n)
  | 0, B => by
    have hB0 : (fun n (j : Fin 0) => B j n) = (fun _ (j : Fin 0) => (Fin.elim0 j : β)) := by
      funext n j; exact Fin.elim0 j
    have h0 : rvEnt Ω w (fun _ => fun j : Fin 0 => (Fin.elim0 j : β)) = 0 := by
      have hcard : Fintype.card (Fin 0 → β) = 1 := by simp
      have hle := rvEnt_le_log_card Ω w hw hsum (fun _ => fun j : Fin 0 => (Fin.elim0 j : β))
      have hge := rvEnt_nonneg Ω w hw hsum (fun _ => fun j : Fin 0 => (Fin.elim0 j : β))
      rw [hcard, Nat.cast_one, Real.log_one] at hle
      linarith
    have hA0 : rvEnt Ω w (fun n => (A n, fun j : Fin 0 => (Fin.elim0 j : β))) = rvEnt Ω w A := by
      let e : α × (Fin 0 → β) ≃ α :=
        { toFun := Prod.fst
          invFun := fun a => (a, fun j => Fin.elim0 j)
          left_inv := fun ⟨a, f⟩ => by
            ext
            · rfl
            · exact Fin.elim0 ‹_›
          right_inv := fun _ => rfl }
      have h := rvEnt_eq_of_equiv Ω w (fun n => (A n, fun j : Fin 0 => (Fin.elim0 j : β))) e
      exact h.symm
    unfold rvCondEnt
    have hB0' : (fun n => (A n, fun j : Fin 0 => B j n)) =
        (fun n => (A n, fun j : Fin 0 => (Fin.elim0 j : β))) := by
      funext n
      apply Prod.ext
      · rfl
      · funext j; exact Fin.elim0 j
    rw [hB0', hB0, hA0, h0]
    simp
  | K + 1, B => by
    let B' : Fin K → ℕ → β := fun j => B j.castSucc
    let C : ℕ → (Fin K → β) := fun n j => B' j n
    let Plast : ℕ → β := B (Fin.last K)
    have ih := sum_mutInfo_le_ent_decrement_strong Ω w hw hsum A K B'
    have hstep := mutInfo_le_cond_add_block Ω w hw A Plast C
    let e : (β × (Fin K → β)) ≃ (Fin (K + 1) → β) :=
      { toFun := fun ⟨b, f⟩ => Fin.snoc f b
        invFun := fun g => (g (Fin.last K), fun j => g j.castSucc)
        left_inv := fun ⟨b, f⟩ => by
          ext
          · simp
          · simp
        right_inv := fun g => by
          funext j
          refine Fin.lastCases ?_ ?_ j <;> simp }
    have hpair_eq : rvEnt Ω w (fun n => (Plast n, C n)) =
        rvEnt Ω w (fun n => fun j : Fin (K + 1) => B j n) := by
      have h1 := rvEnt_eq_of_equiv Ω w (fun n => (Plast n, C n)) e
      rw [← h1]
      congr 1
      funext n j
      refine Fin.lastCases ?_ ?_ j <;> simp [e, Plast, C, B']
    have hcond_eq : rvCondEnt Ω w A (fun n => (Plast n, C n)) =
        rvCondEnt Ω w A (fun n => fun j : Fin (K + 1) => B j n) := by
      unfold rvCondEnt
      rw [hpair_eq]
      congr 1
      let eA : (α × (β × (Fin K → β))) ≃ (α × (Fin (K + 1) → β)) :=
        Equiv.prodCongr (Equiv.refl α) e
      have h2 := rvEnt_eq_of_equiv Ω w (fun n => (A n, (Plast n, C n))) eA
      rw [← h2]
      congr 1
      funext n
      ext
      · rfl
      · rename_i j
        refine Fin.lastCases ?_ ?_ j <;> simp [eA, e, Plast, C, B']
    have hsum_split : ∑ j : Fin (K + 1), rvMutInfo Ω w A (B j) =
        (∑ j : Fin K, rvMutInfo Ω w A (B' j)) + rvMutInfo Ω w A Plast :=
      Fin.sum_univ_castSucc (fun j => rvMutInfo Ω w A (B j))
    have hent_split : ∑ j : Fin (K + 1), rvEnt Ω w (B j) =
        (∑ j : Fin K, rvEnt Ω w (B' j)) + rvEnt Ω w Plast :=
      Fin.sum_univ_castSucc (fun j => rvEnt Ω w (B j))
    rw [hsum_split, hent_split]
    rw [hcond_eq] at hstep
    have hBC : rvCondEnt Ω w Plast C =
        rvEnt Ω w (fun n => fun j : Fin (K + 1) => B j n) - rvEnt Ω w C := by
      unfold rvCondEnt
      rw [hpair_eq]
    rw [hBC] at hstep
    linarith only [ih, hstep]

/-- Multi-block entropy decrement (Tao 2016 core): for any `A` and `K` blocks `B : Fin K → ℕ → β`,
`∑ j : Fin K, I(A ; B j) ≤ H(A) + (∑ j, H(B j)) - H(fun n j => B j n)`. -/
lemma sum_mutInfo_le_ent_decrement {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1)
    (A : ℕ → α) (K : ℕ) (B : Fin K → ℕ → β) :
    ∑ j : Fin K, rvMutInfo Ω w A (B j) ≤
      rvEnt Ω w A + (∑ j : Fin K, rvEnt Ω w (B j)) -
        rvEnt Ω w (fun n => fun j : Fin K => B j n) := by
  have h1 := sum_mutInfo_le_ent_decrement_strong Ω w hw hsum A K B
  have h2 := rvCondEnt_nonneg Ω w hw A (fun n => fun j : Fin K => B j n)
  linarith only [h1, h2]

/-- Direct Pinsker bound for bounded test functions `φ : α → β → ℝ` with `|φ a b| ≤ 1`. -/
lemma rvMutInfo_pinsker {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1)
    (A : ℕ → α) (Y : ℕ → β) (φ : α → β → ℝ) (hφ : ∀ a b, |φ a b| ≤ 1) :
    (∑ a : α,
      |(∑ n ∈ Ω.filter (fun n => A n = a), w n * φ a (Y n)) -
        push Ω w A a * (∑ n ∈ Ω, w n * φ a (Y n))|) ^ 2 ≤
      2 * rvMutInfo Ω w A Y := by
  have hrow : ∀ a : α,
      |(∑ n ∈ Ω.filter (fun n => A n = a), w n * φ a (Y n)) -
          push Ω w A a * (∑ n ∈ Ω, w n * φ a (Y n))| ≤
        ∑ b : β, |push Ω w (fun n => (A n, Y n)) (a, b) - push Ω w A a * push Ω w Y b| := by
    intro a
    have h1 : ∑ n ∈ Ω.filter (fun n => A n = a), w n * φ a (Y n) =
        ∑ b : β, push Ω w (fun n => (A n, Y n)) (a, b) * φ a b := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Ω.filter (fun n => A n = a))
        (t := (Finset.univ : Finset β)) (g := Y) (f := fun n => w n * φ a (Y n))
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold push
      rw [Finset.sum_mul]
      have hfilt : (Ω.filter (fun n => A n = a)).filter (fun n => Y n = b) =
          Ω.filter (fun n => (A n, Y n) = (a, b)) := by
        ext n; simp only [Finset.mem_filter, Prod.mk.injEq]; tauto
      rw [hfilt]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hYb : Y n = b := (Prod.mk.inj (Finset.mem_filter.mp hn).2).2
      rw [hYb]
    have h2 : ∑ n ∈ Ω, w n * φ a (Y n) = ∑ b : β, push Ω w Y b * φ a b := by
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Ω)
        (t := (Finset.univ : Finset β)) (g := Y) (f := fun n => w n * φ a (Y n))
        (fun _ _ => Finset.mem_univ _)
      rw [← hfib]
      refine Finset.sum_congr rfl fun b _ => ?_
      unfold push
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.mp hn).2]
    rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc
      |∑ b : β, (push Ω w (fun n => (A n, Y n)) (a, b) * φ a b -
          push Ω w A a * (push Ω w Y b * φ a b))|
        ≤ ∑ b : β, |push Ω w (fun n => (A n, Y n)) (a, b) * φ a b -
            push Ω w A a * (push Ω w Y b * φ a b)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b : β, |push Ω w (fun n => (A n, Y n)) (a, b) - push Ω w A a * push Ω w Y b| := by
          refine Finset.sum_le_sum fun b _ => ?_
          have hfac : push Ω w (fun n => (A n, Y n)) (a, b) * φ a b -
              push Ω w A a * (push Ω w Y b * φ a b) =
              (push Ω w (fun n => (A n, Y n)) (a, b) - push Ω w A a * push Ω w Y b) * φ a b := by
            ring
          rw [hfac, abs_mul]
          calc
            |push Ω w (fun n => (A n, Y n)) (a, b) - push Ω w A a * push Ω w Y b| * |φ a b|
              ≤ |push Ω w (fun n => (A n, Y n)) (a, b) - push Ω w A a * push Ω w Y b| * 1 :=
                mul_le_mul_of_nonneg_left (hφ a b) (abs_nonneg _)
            _ = |push Ω w (fun n => (A n, Y n)) (a, b) - push Ω w A a * push Ω w Y b| := mul_one _
  have hsum_le :
      ∑ a : α, |(∑ n ∈ Ω.filter (fun n => A n = a), w n * φ a (Y n)) -
          push Ω w A a * (∑ n ∈ Ω, w n * φ a (Y n))| ≤
        ∑ ab : α × β, |push Ω w (fun n => (A n, Y n)) ab - push Ω w A ab.1 * push Ω w Y ab.2| := by
    rw [Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun a _ => hrow a
  have hnn : 0 ≤ ∑ a : α, |(∑ n ∈ Ω.filter (fun n => A n = a), w n * φ a (Y n)) -
      push Ω w A a * (∑ n ∈ Ω, w n * φ a (Y n))| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hpin := pinsker (Finset.univ : Finset (α × β))
    (push Ω w (fun n => (A n, Y n)))
    (fun ab => push Ω w A ab.1 * push Ω w Y ab.2)
    (fun _ _ => push_nonneg Ω w hw _ _)
    (fun ab _ => mul_nonneg (push_nonneg Ω w hw A ab.1) (push_nonneg Ω w hw Y ab.2))
    (by rw [sum_push, hsum])
    (by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_push, hsum, mul_one, sum_push, hsum])
    (by
      rintro ⟨a, b⟩ _ h0
      rcases mul_eq_zero.mp h0 with ha | hb
      · exact push_pair_eq_zero_of_fst Ω w hw A Y ha
      · exact push_pair_eq_zero_of_snd Ω w hw A Y hb)
  rw [← rvMutInfo_eq_kl Ω w hw A Y] at hpin
  exact (pow_le_pow_left₀ hnn hsum_le 2).trans hpin

/-- Subadditivity of conditional entropy for a pair: `H(X, Z | Y) ≤ H(X | Y) + H(Z | Y)`. -/
lemma rvCondEnt_pair_le_add {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n)
    (X : ℕ → α) (Z : ℕ → γ) (Y : ℕ → β) :
    rvCondEnt Ω w (fun n => (X n, Z n)) Y ≤ rvCondEnt Ω w X Y + rvCondEnt Ω w Z Y := by
  have h1 := rvCondEnt_le_of_pair Ω w hw Z Y X
  unfold rvCondEnt at h1 ⊢
  have heq1 : rvEnt Ω w (fun n => ((X n, Z n), Y n)) = rvEnt Ω w (fun n => (Z n, (Y n, X n))) := by
    let e : ((α × γ) × β) ≃ (γ × (β × α)) :=
      { toFun := fun ⟨⟨a, c⟩, b⟩ => (c, b, a)
        invFun := fun ⟨c, b, a⟩ => ((a, c), b)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    exact (rvEnt_eq_of_equiv Ω w _ e).symm
  have heq2 : rvEnt Ω w (fun n => (Y n, X n)) = rvEnt Ω w (fun n => (X n, Y n)) :=
    rvEnt_pair_comm Ω w Y X
  rw [heq1, ← heq2]
  linarith

/-- Subadditivity of conditional entropy over a `Finset` of coordinates:
`H((A_i)_{i ∈ s} | Y) ≤ ∑ i ∈ s, H(A_i | Y)`. -/
lemma rvCondEnt_pi_le_sum {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] {β : Type*} [Fintype β] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (_hsum : ∑ n ∈ Ω, w n = 1)
    (A : ∀ i, ℕ → α i) (Y : ℕ → β) :
    ∀ (s : Finset ι),
      rvCondEnt Ω w (fun n (i : ↥s) => A i.1 n) Y ≤ ∑ i ∈ s, rvCondEnt Ω w (A i) Y := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have h0 : rvCondEnt Ω w (fun n (i : ↥(∅ : Finset ι)) => A i.1 n) Y = 0 := by
      unfold rvCondEnt
      let e : ((∀ i : ↥(∅ : Finset ι), α i.1) × β) ≃ β :=
        { toFun := Prod.snd
          invFun := fun b => (fun i => absurd i.2 (Finset.notMem_empty _), b)
          left_inv := fun ⟨f, b⟩ => by
            ext
            · rename_i i; exact absurd i.2 (Finset.notMem_empty _)
            · rfl
          right_inv := fun _ => rfl }
      have he := rvEnt_eq_of_equiv Ω w (fun n => (fun i : ↥(∅ : Finset ι) => A i.1 n, Y n)) e
      rw [← he]
      simp [e]
    rw [h0, Finset.sum_empty]
  | @insert a t ha ih =>
    let e : (α a × (∀ i : ↥t, α i.1)) ≃ (∀ i : ↥(insert a t), α i.1) :=
      { toFun := fun ⟨x, f⟩ i =>
          if h : i.1 = a then cast (congrArg α h.symm) x
          else f ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        invFun := fun g =>
          (g ⟨a, Finset.mem_insert_self a t⟩, fun i => g ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        left_inv := fun ⟨x, f⟩ => by
          apply Prod.ext
          · simp
          · funext i
            have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
            simp [hne]
        right_inv := fun g => by
          funext ⟨i, hi⟩
          by_cases h : i = a
          · subst h; simp
          · simp [h] }
    have heq : rvCondEnt Ω w (fun n (i : ↥(insert a t)) => A i.1 n) Y =
        rvCondEnt Ω w (fun n => (A a n, fun i : ↥t => A i.1 n)) Y := by
      unfold rvCondEnt
      congr 1
      let eY := Equiv.prodCongr e (Equiv.refl β)
      have h1 := rvEnt_eq_of_equiv Ω w
        (fun n => ((A a n, fun i : ↥t => A i.1 n), Y n)) eY
      rw [← h1]
      congr 1
      funext n
      apply Prod.ext
      · funext ⟨i, hi⟩
        dsimp [eY, e]
        by_cases h : i = a
        · subst h; simp
        · simp [h]
      · rfl
    rw [heq, Finset.sum_insert ha]
    exact (rvCondEnt_pair_le_add Ω w hw (A a) (fun n (i : ↥t) => A i.1 n) Y).trans
      (add_le_add le_rfl ih)

/-- Approximate independence inequality for a `Finset` of coordinates:
`∑ i ∈ s, I(A_i ; Y) ≤ (∑ i ∈ s, log |α i| - H((A_i)_{i ∈ s})) + I((A_i)_{i ∈ s} ; Y)`. -/
lemma sum_mutInfo_le_joint_add_deficit {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)] [∀ i, DecidableEq (α i)]
    {β : Type*} [Fintype β] [DecidableEq β]
    (Ω : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ Ω, 0 ≤ w n) (hsum : ∑ n ∈ Ω, w n = 1)
    (A : ∀ i, ℕ → α i) (Y : ℕ → β) (s : Finset ι) :
    ∑ i ∈ s, rvMutInfo Ω w (A i) Y ≤
      ((∑ i ∈ s, Real.log (Fintype.card (α i) : ℝ)) -
        rvEnt Ω w (fun n (i : ↥s) => A i.1 n)) +
      rvMutInfo Ω w (fun n (i : ↥s) => A i.1 n) Y := by
  have hsub := rvCondEnt_pi_le_sum Ω w hw hsum A Y s
  have htop : ∑ i ∈ s, rvEnt Ω w (A i) ≤ ∑ i ∈ s, Real.log (Fintype.card (α i) : ℝ) :=
    Finset.sum_le_sum fun i _ => rvEnt_le_log_card Ω w hw hsum (A i)
  have hmi : ∑ i ∈ s, rvMutInfo Ω w (A i) Y =
      (∑ i ∈ s, rvEnt Ω w (A i)) - ∑ i ∈ s, rvCondEnt Ω w (A i) Y := by
    unfold rvMutInfo
    rw [Finset.sum_sub_distrib]
  rw [hmi]
  unfold rvMutInfo
  linarith

end

end Tao2016Chowla
