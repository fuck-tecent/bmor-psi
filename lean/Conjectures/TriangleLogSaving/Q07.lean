import Mathlib
import Conjectures.Goldbach.ZetaZeroCountExplicit
import Conjectures.Goldbach.GmSmoothingKernelMellin
import Conjectures.Goldbach.GmSmoothedExplicitFormula
import Conjectures.TriangleLogSaving.SD2V2
import Conjectures.TriangleLogSaving.SD3.Density
import Conjectures.TriangleLogSaving.SD3
import Conjectures.TriangleLogSaving.Z01bV2
import Conjectures.TriangleLogSaving.D02aV2
import Conjectures.TriangleLogSaving.D02c
import Conjectures.TriangleLogSaving.D02dV2
import Conjectures.TriangleLogSaving.Z05bV2
import Conjectures.TriangleLogSaving.Z084V2
import Conjectures.TriangleLogSaving.Z05cV2
import Conjectures.TriangleLogSaving.Am05V2

/- Cumulative free-window energy. The patch estimates, dyadic bounds and
   moving majorant are from the verified work of kamyururi in Z05cV2,
   D02dV2 and Am05V2. Here only the total on each free subfamily is used. -/
namespace TriCumQ
noncomputable section
open Finset

section
open MeasureTheory Patch5 TriSD3Local

def Budget (c : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (k : ℝ → ℝ) (C X : ℝ) : Prop :=
  0 ≤ C ∧ ∃ S : ℕ → Finset ℝ,
    (∀ j y, y ∈ S j ↔ y ∈ Set.Icc (t j) (t j+width c t j) ∧ 0 < wt y) ∧
    ∀ Y T : ℝ, X ≤ Y → 10 ≤ T → T ≤ Y →
    ∀ J : Finset ℕ,
    (∀ j ∈ J, t j + width c t j < Y ∧ t j ≤ T ∧ free Y (t j) (t j+width c t j)) →
    (∑ j ∈ J, Q (kernel k (Real.log Y)) (S j) (fun y => wt y * φ j y)) ≤ C*T*Real.log Y

lemma low {c : ℝ} {t : ℕ → ℝ} {φ : ℕ → ℝ → ℝ} {k : ℝ → ℝ} {C X A Y T : ℝ}
    {Γ : Finset ℝ} (hp : Patch c t φ) (hb : Budget c t φ k C X)
    (hA : 0 < A) (hX : X ≤ Y) (hY : 10 ≤ Real.log Y) (hy : 0 < Y)
    (ht : T < Y) (ht10 : 10 ≤ T) (hd : Decay (kernel k (Real.log Y)) A)
    (h : Band wt 0 T Γ) :
    (∑ j ∈ sel c t 0 T, Q (kernel k (Real.log Y)) Γ (fun y => wt y * φ j y)) ≤
      (C+10000000*(5760000*A))*(T*Real.log Y + boxes Y 0 T) := by
  classical
  obtain ⟨hC,S,full,bt⟩ := hb
  let J := sel c t 0 T
  let p := fun j => free Y (t j) (t j+width c t j)
  let G := fun j => Q (kernel k (Real.log Y)) Γ (fun y => wt y * φ j y)
  have hj (j : ℕ) (e : j ∈ J) :
      0 < t j ∧ t j + width c t j ≤ T ∧ t 0 + width c t 0 ≤ t j :=
    (Finset.mem_filter.mp e).2
  have ht0 : 0 < T := by linarith
  have hgood : ∑ j ∈ J.filter p, G j ≤ C*T*Real.log Y := by
    refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (bt Y T hX ht10 ht.le (J.filter p) ?_)
    · intro j e
      obtain ⟨e₁,e₂,e₃⟩ := hj j (mem_filter.mp e).1
      obtain ⟨U,hU,he⟩ := (patch5_block hp hd h e₁ e₂ e₃).1
      have hu : U = S j := Finset.ext fun y => (hU y).trans (full j y).symm
      rw [hu] at he
      exact he
    · intro j e
      obtain ⟨hh,hp'⟩ := mem_filter.mp e
      have hw := hp.toGrid.wpos j
      have hj' := (hj j hh).2.1
      exact ⟨hj'.trans_lt ht, (le_add_of_nonneg_right hw.le).trans hj',hp'⟩
  have hbad : ∑ j ∈ J.filter (fun j => ¬p j), G j ≤
      10000000*(5760000*A)*(T*Real.log Y + boxes Y 0 T) := by
    refine Move5.scalara hp.toGrid Y 0 T (5760000*A) hY hy le_rfl ht0 ht
      (by positivity) _ ?_ G ?_ ?_
    · intro j e
      have hj' := hj j (mem_filter.mp e).1
      exact ⟨hj'.1,hj'.2.1⟩
    · intro j e
      obtain ⟨e₁,e₂,e₃⟩ := hj j (mem_filter.mp e).1
      exact (patch5_block hp hd h e₁ e₂ e₃).2
    · intro j e _ hf
      exact ((mem_filter.mp e).2 hf).elim
  change ∑ j ∈ J, G j ≤ _
  rw [← sum_filter_add_sum_filter_not J p G, add_mul]
  apply add_le_add _ hbad
  rw [mul_assoc] at hgood
  exact hgood.trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (boxes_nn hy ht0.le 0)) hC)

-- Adapted from kamyururi, Conjectures.TriangleLogSaving.Am05V2, Move5.local_bound.
-- The low range now uses the aggregate budget on the selected good intervals.
set_option maxHeartbeats 600000 in
private lemma proposal (rh : RiemannHypothesis) {c : ℝ} {t : ℕ → ℝ}
    {φ : ℕ → ℝ → ℝ} {k : ℝ → ℝ} {C X : ℝ} (hp : Patch c t φ)
    (hk : Window k) (hk' : smooth k)
    (hs : ∀ u : ℝ, u ∉ Set.Icc (-3/10:ℝ) (Real.log 2+3/10) → k u = 0)
    (hm : ∀ u ∈ Set.Icc 0 (Real.log 2), 1 ≤ k u)
    (hC : 0 < C) (hb : Budget c t φ k C X) :
    ∃ D R : ℝ, 0 < D ∧ 2 ≤ R ∧ Move5.Proposal (fun _ => 1) D R := by
  obtain ⟨A,hA,hK⟩ := Patch5.decay hk hk'
  obtain ⟨D,hD,hband⟩ := Patch5.spectrum rh
  obtain ⟨R,hR,hhigh⟩ := Patch5.high rh hk hs A D hA hD
  obtain ⟨E,hE,he⟩ := Patch5.glue hp
  let r := 10 + (t 0 + width c t 0)^2
  have hr : 10 ≤ r := le_add_of_nonneg_right (sq_nonneg _)
  obtain ⟨P,hP,hsmall⟩ := Patch5.modest A r hA (by linarith only [hr])
  let B := P+R+((C+10000000*(5760000*A))+E*A*D*100)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, max 4 (max X (Real.exp 10)), hB,
    (by norm_num : (2:ℝ) ≤ 4).trans (le_max_left _ _), ?_⟩
  intro Y T hY' ht
  obtain ⟨h4,hX,hExp⟩ := (show 4 ≤ Y ∧ X ≤ Y ∧ Real.exp 10 ≤ Y by
    simpa only [max_le_iff] using hY')
  have hY : 2 ≤ Y := by linarith only [h4]
  have hy : 0 < Y := by linarith only [h4]
  have ht0 : 0 < T := by linarith only [ht]
  have hL : 10 ≤ Real.log Y := (Real.le_log_iff_exp_le hy).mpr hExp
  obtain ⟨Γ,hΓ,hq⟩ := hband 0 T le_rfl ht0
  have hd := hK (Real.log Y)
  obtain ⟨hi,hw⟩ := Patch5.globalize hΓ hy hk hm
  refine ⟨hi,hw.trans ?_⟩
  rw [mul_one]
  have hnn : 0 ≤ T*Real.log Y := mul_nonneg ht0.le (by linarith only [hL])
  have hbr : T*Real.log Y ≤ T*Real.log Y+boxes Y 0 T :=
    le_add_of_nonneg_right (Patch5.boxes_nn hy ht0.le 0)
  have hbase : P+R ≤ B := le_add_of_nonneg_right (by positivity)
  by_cases hrt : T ≤ r
  · apply (hsmall _ _ _ _ _ hY ht hrt hd hΓ).trans
    rw [mul_assoc]
    exact mul_le_mul (by linarith only [hbase,hR]) hbr hnn hB.le
  have ht10 := hr.trans (le_of_not_ge hrt)
  have ht2 : 2 ≤ T := by linarith only [ht10]
  rcases lt_or_ge T Y with hty|hyt
  · have hh : (t 0 + width c t 0)^2 ≤ T := by unfold r at hrt; linarith only [hrt]
    have hmul : (C+10000000*(5760000*A))+E*A*D*100 ≤ B :=
      le_add_of_nonneg_left (by positivity)
    refine (he _ _ hd wt 0 T Γ hΓ hh).trans
      (le_trans ?_ (mul_le_mul_of_nonneg_right hmul (hnn.trans hbr)))
    rw [add_mul]
    apply add_le_add (TriCumQ.low hp hb hA hX hL hy hty ht10 hd hΓ)
    calc
      E*A*total wt 0 T Γ ≤ E*A*(D*(100*T)) :=
        mul_le_mul_of_nonneg_left ((hq ht2).trans
          (mul_le_mul_of_nonneg_left (Patch5.logedge ht2) hD.le)) (by positivity)
      _ = E*A*D*100*T := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right ht0.le
        (by linarith only [hL] : 1 ≤ Real.log Y)).trans hbr) (by positivity)
  · apply (hhigh _ _ _ _ h4 hyt hd hΓ (hq ht2)).trans
    rw [mul_assoc]
    exact mul_le_mul (by linarith only [hbase,hP]) hbr hnn hB.le

end

private lemma avg_shift (n k : ℕ) :
    (∑ m ∈ range (n+1), ZLayer.diff ZLayer.err 1 (m-k) * ZLayer.err (n-m)) =
      ZLayer.tri (n-k) := by
  have hz : ZLayer.diff ZLayer.err 1 0 = 0 := by simp [ZLayer.diff]
  have hpad (r : ℕ) (hr : r ≤ k+1) :
      (∑ m ∈ range r, ZLayer.diff ZLayer.err 1 (m-k) * ZLayer.err (n-m)) = 0 := by
    refine sum_eq_zero fun m hm => ?_
    have hm' := mem_range.mp hm
    rw [show m-k = 0 by omega, hz, zero_mul]
  by_cases hkn : k ≤ n
  · have hbox := ZLayer.box_one (n-k)
    rw [ZLayer.box, Nat.cast_one, div_one] at hbox
    rw [← hbox, show n+1 = k+(n-k+1) by omega, sum_range_add, hpad k (by omega), zero_add]
    refine sum_congr rfl ?_
    intro m _
    rw [Nat.add_sub_cancel_left, show n-(k+m) = n-k-m by omega]
  · rw [hpad (n+1) (by omega), show n-k = 0 by omega]
    simp [ZLayer.tri]

private lemma avg_eq (n h : ℕ) :
    (∑ j ∈ Finset.range h, ZLayer.tri (n-j)) / (h : ℝ) = ZLayer.box ZLayer.err n h := by
  have hsum (k : ℕ) : (∑ j ∈ range k, ZLayer.tri (n-j)) =
      ∑ m ∈ range (n+1), ZLayer.diff ZLayer.err k m * ZLayer.err (n-m) := by
    induction k with
    | zero => simp [ZLayer.diff]
    | succ k ih =>
      rw [sum_range_succ, ih, ← avg_shift n k, ← sum_add_distrib]
      refine sum_congr rfl ?_
      intro m _
      simp only [ZLayer.diff, show m-k-1 = m-(k+1) by omega]
      ring
  unfold ZLayer.box
  rw [hsum]

-- Specialize the moving bounds of TriangleLogSaving.Am05V2 at unit
-- weight and retain the individual absolute layers from D02dV2.
private lemma finish (rh : RiemannHypothesis) {D R : ℝ} (hd : 0 < D) (hr : 2 ≤ R)
    (hq : Move5.Proposal (fun _ => 1) D R) :
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
      (∑ i ∈ (Finset.range n).filter (fun i => 2 * 2^i ≤ n),
        |ZLayer.box ZLayer.err n (2^i) - ZLayer.box ZLayer.err n (2*2^i)|) ≤
          C*n*(Real.log n)^2) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → |ZLayer.tri n| ≤ C*n*(Real.log n)^2) := by
  have hl : ∀ x : ℝ, (1:ℝ) ≤ (fun _ : ℝ => (1:ℝ)) x := fun _ => le_rfl
  have hm : Monotone (fun _ : ℝ => (1:ℝ)) := fun _ _ _ => le_rfl
  obtain ⟨A,hA,hbound⟩ := Move5.A_total rh (lam := fun _ => 1) hl hm hd hr hq
  have hb (n : ℕ) (hn : 2 ≤ n) : ZUpper.Moving.bag n ≤ 100*A*n*(Real.log n)^2 := by
    simpa only [mul_one] using Move5.bagBound (fun _ => 1) hl hm hA
      (show (0:ℝ) < 1 by norm_num) hbound (fun _ _ => by norm_num) n hn
  obtain ⟨E,hE,he⟩ := ZUpper.edge (ZUpper.jlarge rh)
  constructor
  · obtain ⟨B,hB,hj⟩ := ZUpper.Moving.dtotal rh
    refine ⟨2500*E + B*(25+100*A), by positivity, ?_⟩
    intro n hn
    obtain ⟨k,hk,hk'⟩ := exists_nat_pow_near (by omega : 1 ≤ n) (by decide : (1:ℕ) < 2)
    have hs : (range n).filter (fun i => 2 * 2^i ≤ n) ⊆ range (k+1) := by
      intro i hi
      have hp := (mem_filter.mp hi).2
      apply mem_range.mpr
      by_contra! hki
      have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hki
      omega
    calc
      _ ≤ ∑ i ∈ range (k+1),
            |ZLayer.box ZLayer.err n (2^i) - ZLayer.box ZLayer.err n (2*2^i)| :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => abs_nonneg _)
      _ ≤ ∑ i ∈ range (k+1), ZLayer.mass ZLayer.err n (2^i)/(2*(2:ℝ)^i) := by
        apply sum_le_sum
        intro i _
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using
          ZLayer.one_step ZLayer.err_zero n (2^i) (by positivity)
      _ ≤ 2500*E*n*Real.log n^2 + B*(25*(n:ℝ)*Real.log n^2 + ZUpper.Moving.bag n) :=
        ZUpper.Moving.levels_bound hn hk hE he hB hj
      _ ≤ 2500*E*n*Real.log n^2 + B*(25*(n:ℝ)*Real.log n^2 + 100*A*n*(Real.log n)^2) :=
        by exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb n hn)) hB.le)
      _ = _ := by ring
  · obtain ⟨W,hW,hw⟩ := ZUpper.Moving.integrated rh hE he
    refine ⟨W*(1+100*A), by positivity, ?_⟩
    intro n hn
    refine (hw n hn).trans ?_
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl (hb n hn)) hW.le).trans_eq ?_
    ring

lemma s_eq (n : ℕ) : (∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a),
    (ArithmeticFunction.vonMangoldt a - 1) * (ArithmeticFunction.vonMangoldt b - 1)) =
    ZLayer.tri n := by
  simp only [ZLayer.tri, ZLayer.ZZ, Finset.mul_sum]

end
end TriCumQ

open TriCumQ


theorem Conjectures.TriangleLogSaving.Q07 : ((
  RiemannHypothesis →
  let ρ : ℝ → ℂ := fun y => (1/2:ℂ)+(y:ℂ)*Complex.I
  let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta (ρ y)
  let full : Set ℝ → Finset ℝ → Prop := fun I Γ =>
    ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x:ℂ))
  ∃ (c : ℝ) (t : ℕ → ℝ) (φ : ℕ → ℝ → ℝ) (k : ℝ → ℝ),
   1 ≤ c ∧ c ≤ 4 ∧ 10 ≤ t 0 ∧
   let l : ℕ → ℝ := fun j => c*Real.sqrt (t j)
   (∀ j, t (j+1) = t j + l j/2) ∧
   (∀ n : ℕ, ContDiff ℝ n k) ∧
   (∀ u : ℝ, 0 ≤ k u ∧ (u ∈ Set.Icc 0 (Real.log 2) → 1 ≤ k u) ∧
     (u ∉ Set.Icc (-3/10:ℝ) (Real.log 2+3/10) → k u = 0)) ∧
   (∀ j, (∀ n : ℕ, ContDiff ℝ n (φ j)) ∧ ∀ u : ℝ,
     0 ≤ φ j u ∧ (u ∉ Set.Icc (t j) (t j+l j) → φ j u = 0) ∧
     |deriv (φ j) u| ≤ 8/l j) ∧
   (∀ u : ℝ, t 0+l 0 ≤ u → HasSum (fun j => φ j u ^ 2) 1) ∧
   ∃ Γ : ℕ → Finset ℝ, (∀ j, full (Set.Icc (t j) (t j+l j)) (Γ j)) ∧
   ∃ C X : ℝ, 0 < C ∧ 16 ≤ X ∧ ∀ x T : ℝ, X ≤ x → 10 ≤ T → T ≤ x →
   let good := fun j : ℕ =>
     let a := t j
     let b := t j+l j
     b < x ∧ a ≤ T ∧ (∀ m : ℕ, 2 ≤ m → ∀ u ∈ Set.Icc a b,
    let d := Real.log (u/(2*Real.pi))/2
    Real.log x ∉ Set.Icc (2*(m:ℝ)*(d-Real.log 16)-Real.log 2-3/10)
      (2*(m:ℝ)*d+(m:ℝ)/2+3/10))
   let W := fun (j : ℕ) (τ : ℝ) => ∑ y ∈ Γ j,
      (((mult y:ℝ)*φ j y:ℝ):ℂ)*e ((Real.log x+τ)*y)
   let P := fun j τ => k τ * ‖W j τ‖^2
   ∀ J : Finset ℕ, (∀ j ∈ J, good j) →
   (∀ j ∈ J, MeasureTheory.Integrable (P j)) ∧
   (∑ j ∈ J, ∫ τ : ℝ, P j τ) ≤ C*T*Real.log x
) →
(
  RiemannHypothesis →
  (
    let z := fun n : ℕ => ArithmeticFunction.vonMangoldt n - (1 : ℝ)
    let S := fun n : ℕ => ∑ a ∈ Finset.Icc 1 n, ∑ b ∈ Finset.Icc 1 (n-a), z a * z b
    let A := fun n h : ℕ => (∑ j ∈ Finset.range h, S (n-j)) / (h : ℝ)
    let L := fun n h : ℕ => A n h - A n (2*h)
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n →
     (∑ i ∈ (Finset.range n).filter (fun i => 2 * 2^i ≤ n), |L n (2^i)|) ≤ C*n*(Real.log n)^2
  ) ∧
  (
    let z : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n - 1
      let S : ℕ → ℝ := fun N =>
        ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N - a), z a * z b
      ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
        |S N| ≤ C * (N : ℝ) * (Real.log (N : ℝ)) ^ 2
  )
)) := by
  intro h rh
  obtain ⟨c,t,φ,k,hc,hc',ht,step,ks,kn,reg,part,S,full,C,X,hC,_,good⟩ := h rh
  have hp : Patch5.Patch c t φ := ⟨⟨hc,hc',ht,step⟩,reg,part⟩
  have hs (u : ℝ) := (kn u).2.2
  have hk : Patch5.Window k := by
    refine ⟨(ks 0).continuous, HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := (-3/10:ℝ)) (b := Real.log 2+3/10)) ?_,fun u => (kn u).1⟩
    intro u hu
    by_contra ho
    exact hu (hs u ho)
  have hb : Budget c t φ k C X := by
    refine ⟨hC.le,S,?_,?_⟩
    · intro j y
      rw [full j y]
      exact and_congr_right fun _ => Nat.cast_pos (α := ℝ) |>.symm
    · intro Y T hY hT htY J hj
      have hsum := (good Y T hY hT htY J hj).2
      apply le_trans _ hsum
      apply le_of_eq
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (Patch5.quad_eq hk (Real.log Y) (S j)
        (fun y => TriSD3Local.wt y * φ j y)).symm
  obtain ⟨D,R,hd,hr,hq⟩ := proposal rh hp hk ks hs (fun u => (kn u).2.1) hC hb
  obtain ⟨hw,hsum⟩ := finish rh hd hr hq
  constructor
  · dsimp only
    simp only [s_eq, avg_eq]
    exact hw
  · dsimp only
    simp only [s_eq]
    exact hsum
