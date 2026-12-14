import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedMass
import Mathlib.Algebra.Order.Chebyshev
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedScale
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedBox
import Conjectures.TwinPrimes.RefinedChenCount1715218.IssuedEnergy
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispDyad
import Conjectures.TwinPrimes.RedTeamSplitSwitchUpper.DispPower

open TwinSwitch.Disp

section PartDispLabels

open Finset
open scoped Classical

namespace ChenSwitch

structure DispLabel where
  q : ℕ
  f : ℕ
  i : ℕ
  r₁ : ℕ
  r₂ : ℕ
  s₂ : ℕ
  deriving DecidableEq

namespace DispLabel

def j (a : DispLabel) : ℕ := a.i - a.f*a.q

def b (a : DispLabel) : ℕ := a.j*a.r₁

def c (a : DispLabel) : ℕ := a.i*a.r₂*a.s₂

def key (a : DispLabel) : ℕ × ℕ × ℕ := (a.f,a.b,a.c)

private def tupleEmbedding : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ ↪ DispLabel where
  toFun a := ⟨a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2⟩
  inj' := by
    rintro ⟨q,f,i,r₁,r₂,s₂⟩ ⟨q',f',i',r₁',r₂',s₂'⟩ h
    simpa only [DispLabel.mk.injEq, Prod.mk.injEq] using h

def window (N Q R S : ℕ) : Finset DispLabel :=
  let P := TwinSwitch.RChenETwo.qWindow Q ×ˢ
    (Icc 1 (2*N/Q) ×ˢ (Icc N (2*N) ×ˢ (Icc R (2*R) ×ˢ (Icc R (2*R) ×ˢ Icc S (2*S)))))
  (P.map tupleEmbedding).filter (fun a => N ≤ a.j)

lemma mem_window {N Q R S : ℕ} {a : DispLabel} :
    a ∈ window N Q R S ↔ a.q ∈ TwinSwitch.RChenETwo.qWindow Q ∧
      a.f ∈ Icc 1 (2*N/Q) ∧ a.i ∈ Icc N (2*N) ∧
      a.r₁ ∈ Icc R (2*R) ∧ a.r₂ ∈ Icc R (2*R) ∧
      a.s₂ ∈ Icc S (2*S) ∧ N ≤ a.j := by
  rcases a with ⟨q,f,i,r₁,r₂,s₂⟩
  simp only [window, mem_filter, mem_map, mem_product]
  constructor
  · rintro ⟨⟨⟨q',f',i',r₁',r₂',s₂'⟩,h,h'⟩,hj⟩
    change DispLabel.mk q' f' i' r₁' r₂' s₂' = _ at h'
    cases h'
    exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2,hj⟩
  · rintro ⟨hq,hf,hi,hr₁,hr₂,hs₂,hj⟩
    refine ⟨⟨(q,f,i,r₁,r₂,s₂),?_,rfl⟩,hj⟩
    simpa only [mem_product] using And.intro hq (And.intro hf (And.intro hi (And.intro hr₁ (And.intro hr₂ hs₂))))

lemma card_window_le {N Q R S : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S) :
    (window N Q R S).card ≤ 96*N^2*R^2*S := by
  have hq : (TwinSwitch.RChenETwo.qWindow Q).card ≤ 3*Q := by
    refine (card_filter_le _ _).trans ?_
    simp
  have hc (V : ℕ) (hV : 1 ≤ V) : (Icc V (2*V)).card ≤ 2*V := by
    simp only [Nat.card_Icc]
    omega
  calc
    _ ≤ (TwinSwitch.RChenETwo.qWindow Q).card * (Icc 1 (2*N/Q)).card *
        (Icc N (2*N)).card * (Icc R (2*R)).card^2 * (Icc S (2*S)).card := by
          apply (card_filter_le _ _).trans
          simp only [card_map,card_product]
          ring_nf
          rfl
    _ ≤ (3*Q)*(2*N/Q)*(2*N)*(2*R)^2*(2*S) := by
      gcongr
      · simp
      · exact hc N hN
      · exact hc R hR
      · exact hc S hS
    _ ≤ 96*N^2*R^2*S := by
      have h := Nat.div_mul_le_self (2*N) Q
      calc
        _ = (Q*(2*N/Q)) * (3*(2*N)*(2*R)^2*(2*S)) := by ring
        _ ≤ (2*N) * (3*(2*N)*(2*R)^2*(2*S)) := by
          apply Nat.mul_le_mul_right
          simpa only [mul_comm] using h
        _ = _ := by ring

def keyWindow (N Q R S : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Icc 1 (2*N/Q) ×ˢ (Icc (N*R) (4*(N*R)) ×ˢ Icc (N*R*S) (8*(N*R*S)))

lemma key_mem_window {N Q R S : ℕ} {a : DispLabel} (ha : a ∈ window N Q R S) :
    a.key ∈ keyWindow N Q R S := by
  obtain ⟨_,hf,hi,hr₁,hr₂,hs₂,hj⟩ := mem_window.mp ha
  obtain ⟨hi₁,hi₂⟩ := mem_Icc.mp hi
  obtain ⟨hr₁,hr₁'⟩ := mem_Icc.mp hr₁
  obtain ⟨hr₂,hr₂'⟩ := mem_Icc.mp hr₂
  obtain ⟨hs₂,hs₂'⟩ := mem_Icc.mp hs₂
  have hj' : a.j ≤ 2*N := (Nat.sub_le a.i (a.f*a.q)).trans hi₂
  change (a.f,a.b,a.c) ∈ _
  unfold keyWindow
  rw [Finset.mem_product, Finset.mem_product]
  refine ⟨hf,mem_Icc.mpr ⟨Nat.mul_le_mul hj hr₁,?_⟩,
    mem_Icc.mpr ⟨Nat.mul_le_mul (Nat.mul_le_mul hi₁ hr₂) hs₂,?_⟩⟩
  · exact (Nat.mul_le_mul hj' hr₁').trans_eq (by ring)
  · exact (Nat.mul_le_mul (Nat.mul_le_mul hi₂ hr₂') hs₂').trans_eq (by ring)

end DispLabel
end ChenSwitch

end PartDispLabels

section PartDispRelabel

open Finset TwinSwitch.RChenETwo
open scoped Classical

namespace ChenSwitch.DispLabel

private def pairWindow (N Q R S : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (qWindow Q ×ˢ (Icc N (2*N) ×ˢ (Icc N (2*N) ×ˢ
    (Icc R (2*R) ×ˢ (Icc R (2*R) ×ˢ Icc S (2*S)))))).filter
    (fun v => v.2.2.1 < v.2.1 ∧ v.2.1 ≡ v.2.2.1 [MOD v.1])

private def labelOfPair (v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : DispLabel :=
  ⟨v.1,(v.2.1-v.2.2.1)/v.1,v.2.1,v.2.2.2.1,v.2.2.2.2.1,v.2.2.2.2.2⟩

private def pairOfLabel (a : DispLabel) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (a.q,a.i,a.j,a.r₁,a.r₂,a.s₂)

private lemma labelOfPair_mem {N Q R S : ℕ} (hQ : 0 < Q)
    {v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hv : v ∈ pairWindow N Q R S) :
    labelOfPair v ∈ window N Q R S := by
  rcases v with ⟨q,i,j,r₁,r₂,s₂⟩
  simp only [pairWindow, mem_filter, mem_product] at hv
  obtain ⟨⟨hq,hi,hj,hr₁,hr₂,hs₂⟩,hji,hmod⟩ := hv
  have hq' := (mem_filter.mp hq).2.1
  have hvdiv : q ∣ i-j := (Nat.modEq_iff_dvd' hji.le).mp hmod.symm
  have he := Nat.div_mul_cancel hvdiv
  have hj' : i-(i-j)/q*q = j := by omega
  have hf : 1 ≤ (i-j)/q := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,zero_mul] at he
    omega
  have hf' : (i-j)/q ≤ 2*N/Q := by
    apply (Nat.le_div_iff_mul_le hQ).mpr
    calc
      _ ≤ (i-j)/q*(2*q) := Nat.mul_le_mul_left _ hq'
      _ = 2*(i-j) := by rw [show (i-j)/q*(2*q) = 2*(((i-j)/q)*q) by ring, he]
      _ ≤ 2*N := by
        have := (mem_Icc.mp hi).2
        have := (mem_Icc.mp hj).1
        omega
  exact mem_window.mpr ⟨hq,mem_Icc.mpr ⟨hf,hf'⟩,hi,hr₁,hr₂,hs₂,
    by simpa only [labelOfPair,DispLabel.j,hj'] using (mem_Icc.mp hj).1⟩

private lemma pairOfLabel_mem {N Q R S : ℕ} (hN : 1 ≤ N) {a : DispLabel}
    (ha : a ∈ window N Q R S) : pairOfLabel a ∈ pairWindow N Q R S := by
  obtain ⟨hq,hf,hi,hr₁,hr₂,hs₂,hj⟩ := mem_window.mp ha
  have hq₀ : 0 < a.q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hf₀ : 0 < a.f := (mem_Icc.mp hf).1
  have hp := Nat.mul_pos hf₀ hq₀
  have ha' : a.j < a.i := by
    unfold j at hj ⊢
    omega
  have hj' : a.j ∈ Icc N (2*N) :=
    mem_Icc.mpr ⟨hj, (Nat.sub_le _ _).trans (mem_Icc.mp hi).2⟩
  have hmod : a.i ≡ a.j [MOD a.q] := by
    apply Nat.ModEq.symm
    apply (Nat.modEq_iff_dvd' ha'.le).mpr
    exact ⟨a.f, by unfold j at hj ⊢; rw [Nat.mul_comm a.q]; omega⟩
  simp only [pairWindow,pairOfLabel,mem_filter,mem_product]
  exact ⟨⟨hq,hi,hj',hr₁,hr₂,hs₂⟩,ha',hmod⟩

private lemma pairOfLabel_labelOfPair {N Q R S : ℕ}
    {v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ} (hv : v ∈ pairWindow N Q R S) :
    pairOfLabel (labelOfPair v) = v := by
  rcases v with ⟨q,i,j,r₁,r₂,s₂⟩
  obtain ⟨hji,hmod⟩ := (mem_filter.mp hv).2
  change j < i at hji
  change i ≡ j [MOD q] at hmod
  have hvdiv : q ∣ i-j := (Nat.modEq_iff_dvd' hji.le).mp hmod.symm
  have he := Nat.div_mul_cancel hvdiv
  have hj' : i-(i-j)/q*q = j := by omega
  simp only [pairOfLabel,labelOfPair,DispLabel.j,hj']

private lemma labelOfPair_pairOfLabel {N Q R S : ℕ} (hN : 1 ≤ N) {a : DispLabel}
    (ha : a ∈ window N Q R S) : labelOfPair (pairOfLabel a) = a := by
  have ha' := mem_window.mp ha
  have hq : 0 < a.q := (mem_Icc.mp (mem_filter.mp ha'.1).1).1
  have hj : 0 < a.j := hN.trans ha'.2.2.2.2.2.2
  have hh : a.i-a.j = a.f*a.q := by
    unfold j at hj ⊢
    omega
  simp only [labelOfPair,pairOfLabel,hh,Nat.mul_div_cancel _ hq]

/-- Reindex the positive difference (i-j) by the exact complementary
factor (f=(i-j)/q). -/
theorem sum_positive_eq {A : Type*} [AddCommMonoid A] {N Q R S : ℕ}
    (hN : 1 ≤ N) (hQ : 0 < Q)
    (G : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → A) :
    (∑ q ∈ qWindow Q, ∑ i ∈ Icc N (2*N), ∑ j ∈ Icc N (2*N),
      if j < i ∧ i ≡ j [MOD q] then
        ∑ r₁ ∈ Icc R (2*R), ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S), G q i j r₁ r₂ s₂
      else 0) =
    ∑ a ∈ window N Q R S, G a.q a.i a.j a.r₁ a.r₂ a.s₂ := by
  calc
    _ = ∑ v ∈ pairWindow N Q R S,
        G v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2 := by
      simp only [pairWindow, sum_filter, sum_product]
      refine sum_congr rfl fun q _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs <;> simp_all
    _ = _ := by
      apply sum_nbij' labelOfPair pairOfLabel (fun _ => labelOfPair_mem hQ)
        (fun _ => pairOfLabel_mem hN)
        (fun _ => pairOfLabel_labelOfPair) (fun _ => labelOfPair_pairOfLabel hN)
      intro v hv
      have h := congrArg (fun v : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => v.2.2.1)
        (pairOfLabel_labelOfPair hv)
      simpa only [pairOfLabel,labelOfPair] using congrArg
        (fun j => G v.1 v.2.1 j v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2) h.symm

end ChenSwitch.DispLabel

end PartDispRelabel

section PartDispFibres

open Finset
open scoped Classical

namespace ChenSwitch.DispLabel

private lemma j_add {a : DispLabel} (h : 0 < a.j) : a.j + a.f*a.q = a.i := by
  unfold j
  have hpos : 0 < a.i-a.f*a.q := h
  omega

private lemma recode_injective {N Q R S : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    {k : ℕ × ℕ × ℕ} : Set.InjOn (fun a : DispLabel => (a.j,a.i,a.r₂))
      ↑((window N Q R S).filter (fun a => a.key = k)) := by
  intro x hx y hy h
  obtain ⟨hxWin,hxKey⟩ := mem_filter.mp (Finset.mem_coe.mp hx)
  obtain ⟨hyWin,hyKey⟩ := mem_filter.mp (Finset.mem_coe.mp hy)
  have hk := hxKey.trans hyKey.symm
  have hf : x.f = y.f := congrArg Prod.fst hk
  have hb : x.j*x.r₁ = y.j*y.r₁ := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) hk
  have hc : x.i*x.r₂*x.s₂ = y.i*y.r₂*y.s₂ := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) hk
  have hj : x.j = y.j := congrArg Prod.fst h
  have hi : x.i = y.i := congrArg (fun z : ℕ × ℕ × ℕ => z.2.1) h
  have hr₂ : x.r₂ = y.r₂ := congrArg (fun z : ℕ × ℕ × ℕ => z.2.2) h
  obtain ⟨_,hfx,hix,_,hr₂x,_,hjx⟩ := mem_window.mp hxWin
  obtain ⟨_,_,_,_,_,_,hjy⟩ := mem_window.mp hyWin
  have hj₀ : 0 < x.j := hN.trans hjx
  have hi₀ : 0 < x.i := hN.trans (mem_Icc.mp hix).1
  have hfx₀ : 0 < x.f := (mem_Icc.mp hfx).1
  have hr₂₀ : 0 < x.r₂ := hR.trans (mem_Icc.mp hr₂x).1
  have h₁ : x.r₁ = y.r₁ := Nat.eq_of_mul_eq_mul_left hj₀ (by simpa only [← hj] using hb)
  have h₂ : x.s₂ = y.s₂ := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hi₀ hr₂₀)
    (by simpa only [← hi,← hr₂] using hc)
  have hq : x.q = y.q := by
    apply Nat.eq_of_mul_eq_mul_left hfx₀
    have hx' := j_add hj₀
    have hy' := j_add (hN.trans hjy)
    rw [hf] at hx' ⊢
    omega
  cases x
  cases y
  simp only [DispLabel.mk.injEq]
  exact ⟨hq,hf,hi,h₁,hr₂,h₂⟩

lemma card_key_fiber_le {N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S)
    {k : ℕ × ℕ × ℕ} (hb : k.2.1.divisors.card ≤ K) (hc : k.2.2.divisors.card ≤ K) :
    ((window N Q R S).filter (fun a => a.key = k)).card ≤ K^3 := by
  calc
    _ ≤ (k.2.1.divisors ×ˢ (k.2.2.divisors ×ˢ k.2.2.divisors)).card := by
      apply card_le_card_of_injOn (fun a : DispLabel => (a.j,a.i,a.r₂)) _ (recode_injective hN hR)
      intro a ha
      obtain ⟨ha,hak⟩ := mem_filter.mp ha
      obtain ⟨_,_,hi,hr₁,hr₂,hs₂,hj⟩ := mem_window.mp ha
      have hb₀ : a.b ≠ 0 := (Nat.mul_pos (hN.trans hj) (hR.trans (mem_Icc.mp hr₁).1)).ne'
      have hc₀ : a.c ≠ 0 := (Nat.mul_pos
        (Nat.mul_pos (hN.trans (mem_Icc.mp hi).1) (hR.trans (mem_Icc.mp hr₂).1))
        (hS.trans (mem_Icc.mp hs₂).1)).ne'
      rw [← hak]
      change (a.j,a.i,a.r₂) ∈ a.b.divisors ×ˢ (a.c.divisors ×ˢ a.c.divisors)
      rw [Finset.mem_product, Finset.mem_product]
      refine ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hb₀⟩, ?_,?_⟩
      · exact Nat.mem_divisors.mpr ⟨(dvd_mul_right _ a.r₂).trans (dvd_mul_right _ a.s₂),hc₀⟩
      · exact Nat.mem_divisors.mpr ⟨(dvd_mul_left a.r₂ a.i).trans (dvd_mul_right _ a.s₂),hc₀⟩
    _ ≤ K^3 := by
      simp only [card_product, pow_succ, pow_zero, one_mul, mul_assoc]
      gcongr

end ChenSwitch.DispLabel

end PartDispFibres

section PartDispCauchy

open Finset
open scoped Classical

namespace ChenSwitch.DispLabel

noncomputable section

private lemma squared_sum_by_key {N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hS : 1 ≤ S) (U : ℕ × ℕ × ℕ → ℂ)
    (hdiv : ∀ k ∈ keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) :
    (∑ a ∈ window N Q R S, ‖U a.key‖^2) ≤
      (K:ℝ)^3 * ∑ k ∈ keyWindow N Q R S, ‖U k‖^2 := by
  rw [← Finset.sum_fiberwise_of_maps_to
    (s := window N Q R S) (t := keyWindow N Q R S) (g := key)
    (fun _ ha => key_mem_window ha)]
  rw [mul_sum]
  apply sum_le_sum
  intro k hk
  have hconst :
      ∑ a ∈ (window N Q R S).filter (fun a => a.key = k), ‖U a.key‖^2 =
        ∑ _a ∈ (window N Q R S).filter (fun a => a.key = k), ‖U k‖^2 := by
    apply sum_congr rfl
    intro a ha
    rw [(mem_filter.mp ha).2]
  rw [hconst, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact_mod_cast card_key_fiber_le hN hR hS (hdiv k hk).1 (hdiv k hk).2

/-- Finite Cauchy–Schwarz after coding the complementary factor and the two
arguments of the Kloosterman sum. -/
theorem norm_sum_square_le {N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R)
    (hS : 1 ≤ S) (w : DispLabel → ℂ) (U : ℕ × ℕ × ℕ → ℂ) {A : ℝ}
    (hw : ∀ a ∈ window N Q R S, ‖w a‖ ≤ A)
    (hdiv : ∀ k ∈ keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) :
    ‖∑ a ∈ window N Q R S, w a * U a.key‖^2 ≤
      (96*(N:ℝ)^2*R^2*S) * A^2 * (K:ℝ)^3 *
        ∑ k ∈ keyWindow N Q R S, ‖U k‖^2 := by
  let z := window N Q R S
  have hnorm : ‖∑ a ∈ z, w a * U a.key‖ ≤ A * ∑ a ∈ z, ‖U a.key‖ := by
    refine (norm_sum_le z _).trans ?_
    rw [mul_sum]
    exact sum_le_sum fun a ha => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hw a ha) (norm_nonneg _)
  have hcard : (z.card:ℝ) ≤ 96*(N:ℝ)^2*R^2*S := by
    exact_mod_cast card_window_le hN hR hS
  have hW := squared_sum_by_key hN hR hS U hdiv
  calc
    _ ≤ (A * ∑ a ∈ z, ‖U a.key‖)^2 := pow_le_pow_left₀ (norm_nonneg _) hnorm _
    _ = A^2 * (∑ a ∈ z, ‖U a.key‖)^2 := by rw [mul_pow]
    _ ≤ A^2 * (z.card * ∑ a ∈ z, ‖U a.key‖^2) := by
      exact mul_le_mul_of_nonneg_left (sq_sum_le_card_mul_sum_sq (s := z) (f := fun a => ‖U a.key‖))
        (sq_nonneg _)
    _ ≤ A^2 * ((96*(N:ℝ)^2*R^2*S) *
        ((K:ℝ)^3 * ∑ k ∈ keyWindow N Q R S, ‖U k‖^2)) := by
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact mul_le_mul hcard hW (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    _ = _ := by ring

end
end ChenSwitch.DispLabel

end PartDispCauchy

section PartDispWFour

open Finset TwinSwitch.RChenETwo
open scoped Classical

namespace ChenSwitch

noncomputable section

/-- The frequency sum before opening the square at a fixed complementary
factor, left argument, and modulus. -/
def wFourInner (S : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ)
    (f b c : ℕ) : ℂ :=
  if b.Coprime c then
    ∑ s ∈ Icc S (2*S), if s.Coprime c then
      v s * ∑ h ∈ freq, g h * phaseInv (b*s) c (2*h*f)
    else 0
  else 0

/-- The unweighted finite square majorized by smoothing the two outer length
intervals. -/
def wFour (N Q R S : ℕ) (freq : Finset ℤ) (v : ℕ → ℂ) (g : ℤ → ℂ) : ℝ :=
  ∑ k ∈ DispLabel.keyWindow N Q R S,
    ‖wFourInner S freq v g k.1 k.2.1 k.2.2‖^2

/-- The positive complementary-factor part after phase separation. The
function (w) contains every weight independent of the selected (s). -/
def separated (N Q R S : ℕ) (freq : Finset ℤ) (w : DispLabel → ℂ)
    (v : ℕ → ℂ) (g : ℤ → ℂ) : ℂ :=
  ∑ a ∈ DispLabel.window N Q R S, w a * wFourInner S freq v g a.f a.b a.c

theorem separated_norm_sq_le {N Q R S K : ℕ} (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S)
    (freq : Finset ℤ) (w : DispLabel → ℂ) (v : ℕ → ℂ) (g : ℤ → ℂ) {A : ℝ}
    (hw : ∀ a ∈ DispLabel.window N Q R S, ‖w a‖ ≤ A)
    (hdiv : ∀ k ∈ DispLabel.keyWindow N Q R S,
      k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) :
    ‖separated N Q R S freq w v g‖^2 ≤
      (96*(N:ℝ)^2*R^2*S) * A^2 * (K:ℝ)^3 * wFour N Q R S freq v g :=
  DispLabel.norm_sum_square_le hN hR hS w
    (fun k => wFourInner S freq v g k.1 k.2.1 k.2.2) hw hdiv

end
end ChenSwitch

end PartDispWFour

section PartDispFourier

open MeasureTheory SwitchSqrt
open scoped FourierTransform

namespace ChenSwitch

noncomputable section

private lemma integral_affine (F : ℝ → ℂ) {A : ℝ} (hA : 0 < A) (c : ℝ) :
    (∫ u : ℝ, F (A * u + c)) = (A⁻¹ : ℝ) • ∫ v : ℝ, F v := by
  rw [Measure.integral_comp_mul_left (fun y => F (y+c)),
    abs_of_nonneg (inv_nonneg.mpr hA.le), integral_add_right_eq_self]

/-- Rescale the physical interval and absorb the reciprocity phase as an
exact translation of the cutoff. -/
theorem bumpHat_affine {D D₀ : ℝ} (hD : 0 < D) (hD₀ : 0 < D₀) (ξ c : ℝ) :
    bumpHat ξ * eC (c*ξ) / (D:ℂ) =
      (1/(D₀:ℂ)) * ∫ u : ℝ, bumpC ((D/D₀)*u+c) * eC (-((D/D₀)*u*ξ)) := by
  let F (u : ℝ) := bumpC u * eC (-((u-c)*ξ))
  have hF : ∫ u : ℝ, F u = bumpHat ξ * eC (c*ξ) := by
    rw [bumpHat, fourier_real_eq_eC, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with u
    dsimp [F]
    rw [show -((u-c)*ξ) = -(u*ξ)+c*ξ by ring, eC_add]
    ring
  have hm : (∫ u : ℝ, bumpC ((D/D₀)*u+c)*eC (-((D/D₀)*u*ξ))) =
      ∫ u : ℝ, F ((D/D₀)*u+c) := by
    apply integral_congr_ae
    filter_upwards with u
    simp [F]
  rw [hm, integral_affine F (div_pos hD hD₀) c, hF, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_div]
  have hDne : (D:ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hD₀ne : (D₀:ℂ) ≠ 0 := by exact_mod_cast hD₀.ne'
  field_simp [hDne,hD₀ne]

lemma bumpFourier_inverse (x : ℝ) :
    bumpC x = ∫ v : ℝ, eC (v*x) * bumpHat v := by
  have h := (bumpC_contDiff.continuous.fourierInv_fourier_eq
    bumpSchwartz.integrable bumpHatSchwartz.integrable)
  exact (congrFun h x).symm.trans (fourierInv_real_eq_eC bumpHat x)

/-- Density after separating the selected modulus column by Fourier inversion. -/
def columnDensity (a c v : ℝ) : ℂ :=
  (a⁻¹:ℝ) • (eC (v*c/a) * bumpHat (v/a))

lemma bumpFourier_affine {a : ℝ} (ha : 0 < a) (c x : ℝ) :
    bumpC (a*x+c) = ∫ v : ℝ, columnDensity a c v * eC (v*x) := by
  unfold columnDensity
  let F (v : ℝ) := eC (v*(a*x+c)) * bumpHat v
  have he : (∫ v : ℝ, (a⁻¹:ℝ) • (eC (v*c/a)*bumpHat (v/a))*eC (v*x)) =
      (a⁻¹:ℝ) • ∫ v : ℝ, F (v/a) := by
    rw [← integral_smul]
    apply integral_congr_ae
    filter_upwards with v
    simp only [Complex.real_smul, F]
    rw [show v/a*(a*x+c) = v*c/a+v*x by field_simp; ring, eC_add]
    ring
  rw [he, Measure.integral_comp_div, abs_of_pos ha, smul_smul, inv_mul_cancel₀ ha.ne', one_smul]
  exact bumpFourier_inverse _

/-- The rescaled kernel vanishes outside a fixed interval in the transform
variable, independently of all the modulus factors. -/
lemma shifted_bump_vanish {d c u : ℝ} (hd : (1/2:ℝ) ≤ d)
    (hd' : d ≤ 48) (hc : 0 ≤ c) (hc' : c ≤ 1/4)
    (hu : u ∉ Set.Icc (1/200:ℝ) 6) :
    bumpC (d*u+c) = 0 := by
  unfold bumpC
  simp only [Set.mem_Icc, not_and_or, not_le] at hu
  rcases hu with hu | hu
  · have hdu : d*u ≤ 48*(1/200:ℝ) := by
      exact (mul_le_mul_of_nonneg_left hu.le (by linarith)).trans
        (mul_le_mul_of_nonneg_right hd' (by norm_num))
    exact_mod_cast bumpFun_eq_zero_of_le (show d*u+c ≤ 1/2 by linarith)
  · have hdu : (1/2:ℝ)*6 ≤ d*u := by
      exact (mul_le_mul_of_nonneg_left hu.le (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hd (by linarith))
    exact_mod_cast bumpFun_eq_zero_of_ge (show 5/2 ≤ d*u+c by linarith)

end
end ChenSwitch

end PartDispFourier

section PartDispDyadFreq

open Finset SwitchSqrt
open scoped Classical

namespace ChenSwitch

noncomputable section

/-- The single compact cutoff whose differences give a smooth partition of the
positive Poisson frequencies. -/
def freqCutoff : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def dyadPhi (x : ℝ) : ℝ := freqCutoff x - freqCutoff (2*x)

lemma freqCutoff_eq_one {x : ℝ} (h : |x| ≤ 1) : freqCutoff x = 1 := by
  apply freqCutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, freqCutoff] using h

lemma freqCutoff_eq_zero {x : ℝ} (h : 2 ≤ |x|) : freqCutoff x = 0 := by
  apply freqCutoff.zero_of_le_dist
  simpa [Real.dist_eq, freqCutoff] using h

lemma abs_freqCutoff_le_one (x : ℝ) : |freqCutoff x| ≤ 1 :=
  (abs_of_nonneg freqCutoff.nonneg).trans_le freqCutoff.le_one

lemma dyadPhi_zero_small {x : ℝ} (h : |x| ≤ (1/2:ℝ)) : dyadPhi x = 0 := by
  have h₂ : |2*x| ≤ 1 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  simp [dyadPhi, freqCutoff_eq_one (h.trans (by norm_num)), freqCutoff_eq_one h₂]

lemma dyadPhi_zero_large {x : ℝ} (h : 2 ≤ |x|) : dyadPhi x = 0 := by
  have h₂ : 2 ≤ |2*x| := by rw [abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)]; linarith
  simp [dyadPhi, freqCutoff_eq_zero h, freqCutoff_eq_zero h₂]

lemma dyadPhi_smooth : ContDiff ℝ (⊤ : ℕ∞) dyadPhi :=
  freqCutoff.contDiff.sub (freqCutoff.contDiff.comp (contDiff_const.mul contDiff_id))

lemma sum_dyadPhi (m : ℕ) {h : ℝ} (hh : 1 ≤ |h|) :
    (∑ j ∈ range (m+1), dyadPhi (h/(2:ℝ)^j)) = freqCutoff (h/(2:ℝ)^m) := by
  induction m with
  | zero =>
    have hh' : 2 ≤ |2*h| := by rw [abs_mul]; norm_num; linarith
    simp [dyadPhi, freqCutoff_eq_zero hh']
  | succ m ih =>
    rw [sum_range_succ, ih]
    unfold dyadPhi
    have hk : 2*(h/(2:ℝ)^(m+1)) = h/(2:ℝ)^m := by rw [pow_succ]; ring
    rw [hk]
    ring

def positiveFreq (H : ℕ) : Finset ℤ := Icc 1 (2*(H:ℤ))

def positiveFreqWeight (H : ℕ) (ω : ℝ) (h : ℤ) : ℂ :=
  (dyadPhi ((h:ℝ)/H):ℂ) * eC ((h:ℝ)*ω)

end
end ChenSwitch

end PartDispDyadFreq

section PartDispRawLocal

open MeasureTheory SwitchSqrt

namespace ChenSwitch

noncomputable section

/-- The Poisson kernel, including the small correction in the reciprocal
phase, expressed using two separated Fourier variables. -/
theorem poisson_kernel_separate {D D₀ M V x c : ℝ} (hD : 0 < D) (hD₀ : 0 < D₀)
    (hV : 0 < V) (hD' : D/D₀ = V*x) (hlo : (1/2:ℝ) ≤ D/D₀) (hhi : D/D₀ ≤ 48)
    (hc : 0 ≤ c) (hc' : c ≤ 1/4) (h : ℤ) :
    bumpHat ((h:ℝ)*M/D) * eC (c*((h:ℝ)*M/D)) / (D:ℂ) =
      (1/(D₀:ℂ)) * ∫ u in Set.Icc (1/200:ℝ) 6,
        ∫ v : ℝ, (columnDensity (u*V) c v * eC (v*x)) * eC (-(h:ℝ)*M*u/D₀) := by
  rw [bumpHat_affine hD hD₀]
  congr 1
  calc
    _ = ∫ u in Set.Icc (1/200:ℝ) 6,
      bumpC ((D/D₀)*u+c) * eC (-((D/D₀)*u*((h:ℝ)*M/D))) := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      rw [shifted_bump_vanish hlo hhi hc hc' hu,zero_mul]
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u hu
      have hu₀ : 0 < u := (by norm_num : (0:ℝ) < 1/200).trans_le hu.1
      have he : -((D/D₀)*u*((h:ℝ)*M/D)) = -(h:ℝ)*M*u/D₀ := by
        field_simp [hD.ne',hD₀.ne']
      dsimp only
      rw [he, integral_mul_const, hD', show (V*x)*u = (u*V)*x by ring,
        bumpFourier_affine (mul_pos hu₀ hV)]

end
end ChenSwitch

end PartDispRawLocal

section PartDispSymm

open SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical

namespace ChenSwitch

noncomputable section

def jointPhase (q t u i j : ℕ) (h : ℤ) : ℂ :=
  eC (2*(h:ℝ)/((q:ℝ)*t*u*i)) * phaseInv (j*t) (i*u) (2*h*compDiv q i j)

private lemma jointPhase_rep {q t u i j : ℕ} (h : ℤ) {μ : ℤ}
    (hμ : (μ:ℝ)/((q:ℝ)*t*u) =
      (2*(compDiv q i j:ℝ)*WeakChen17693.rChen_zmodInvNat (i*u) (j*t))/((i:ℝ)*u) +
      2/((q:ℝ)*t*u*i)) :
    jointPhase q t u i j h = eC ((h:ℝ)*(μ:ℝ)/((q:ℝ)*t*u)) := by
  unfold jointPhase phaseInv
  rw [← eC_add, show (h:ℝ)*(μ:ℝ)/((q:ℝ)*t*u) = (h:ℝ)*((μ:ℝ)/((q:ℝ)*t*u)) by ring, hμ]
  congr 1
  push_cast
  ring

/-- Finite Poisson phases for the two orientations of a CRT pair agree. -/
theorem jointPhase_swap {q t u i j : ℕ} (hq : 0 < q) (ht : 0 < t) (hu : 0 < u)
    (hi : 0 < i) (hj : 0 < j) (hij : i.Coprime j) (htu : t.Coprime u)
    (hit : i.Coprime (q*t)) (hju : j.Coprime (q*u)) (hmod : i ≡ j [MOD q])
    (h : ℤ) : jointPhase q t u i j h = jointPhase q u t j i h := by
  obtain ⟨μ,hμ,hμr⟩ := jointResidue hq ht hu hi hj hij htu hit hju hmod
  obtain ⟨ν,hν,hνr⟩ := jointResidue hq hu ht hj hi hij.symm htu.symm hju hit hmod.symm
  have hw := (hμ μ).mpr Int.ModEq.rfl
  have hμν : μ ≡ ν [ZMOD (q:ℤ)*t*u] := by
    have hh := (hν μ).mp hw.symm
    simpa only [mul_right_comm] using hh
  obtain ⟨k,hk⟩ := hμν.symm.dvd
  have hkR : (μ:ℝ)-(ν:ℝ) = (q:ℝ)*t*u*k := by exact_mod_cast hk
  rw [jointPhase_rep h hμr, jointPhase_rep h hνr]
  have he : (h:ℝ)*μ/((q:ℝ)*t*u) = (h:ℝ)*ν/((q:ℝ)*u*t) + ((h*k:ℤ):ℝ) := by
    have hq' : (q:ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    have ht' : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    have hu' : (u:ℝ) ≠ 0 := by exact_mod_cast hu.ne'
    have hx : (μ:ℝ)/((q:ℝ)*t*u) = (ν:ℝ)/((q:ℝ)*t*u) + k := by
      field_simp [hq',ht',hu']
      linarith only [hkR]
    rw [show (h:ℝ)*(μ:ℝ)/((q:ℝ)*t*u) = (h:ℝ)*((μ:ℝ)/((q:ℝ)*t*u)) by ring, hx]
    push_cast
    ring
  rw [he,eC_add,eC_int,mul_one]

end
end ChenSwitch

end PartDispSymm

section PartDispRaw

open Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

def origWeight (I : Finset ℕ) (Q : ℕ) (ρ σ : ℕ → ℂ) (a : DispLabel) : ℂ :=
  if a.i ∈ I ∧ a.j ∈ I then
    bumpC ((a.q:ℝ)/Q) * ρ a.r₁ * conj (ρ a.r₂) * conj (σ a.s₂)
  else 0

def localModulus (a : DispLabel) (s₁ : ℕ) : ℝ :=
  (a.q:ℝ)*a.r₁*s₁*a.r₂*a.s₂

def poissonCell (M : ℕ) (a : DispLabel) (s₁ : ℕ) (h : ℤ) : ℂ :=
  let D := localModulus a s₁
  bumpHat ((h:ℝ)*M/D) * eC (2*(h:ℝ)/(D*a.i)) / (D:ℂ)

def wordRaw (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) : ℂ :=
  ∑ a ∈ DispLabel.window N Q R S,
    if a.b.Coprime a.c then origWeight I Q ρ σ a *
      ∑ s₁ ∈ Icc S (2*S), if s₁.Coprime a.c then
        σ s₁ * ∑ h ∈ freq, cut h * poissonCell M a s₁ h *
          phaseInv (a.b*s₁) a.c (2*h*a.f)
      else 0
    else 0

lemma coprime_label {i j r₁ r₂ s₁ s₂ : ℕ} (hij : i.Coprime j) :
    (r₁*s₁).Coprime (r₂*s₂) ∧ i.Coprime (r₁*s₁) ∧ j.Coprime (r₂*s₂) ↔
      (j*r₁).Coprime (i*r₂*s₂) ∧ s₁.Coprime (i*r₂*s₂) := by
  have hs := hij.symm
  have hr : i.Coprime r₁ ↔ r₁.Coprime i := ⟨Nat.Coprime.symm, Nat.Coprime.symm⟩
  have hu : i.Coprime s₁ ↔ s₁.Coprime i := ⟨Nat.Coprime.symm, Nat.Coprime.symm⟩
  simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
  tauto

end
end ChenSwitch

end PartDispRaw

section PartDispRawWeights

open Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

def cutJointNZ (M : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) (q t u i j : ℕ) : ℂ :=
  ∑ h ∈ freq, cut h * bumpHat ((h:ℝ)*M/((q:ℝ)*t*u)) / ((q:ℂ)*t*u) *
    jointPhase q t u i j h

lemma cutJointNZ_one (M H : ℕ) :
    cutJointNZ M (freqs H) (fun _ => 1) = jointNZ M H := by
  funext q t u i j
  rw [cutJointNZ,jointNZ,mul_sum]
  refine sum_congr rfl fun h _ => ?_
  simp only [smoothPhase,mul_zero,zero_div,eC_zero,mul_one,one_mul,jointPhase]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

lemma cutJointNZ_swap {q t u i j : ℕ} (hq : 0 < q) (ht : 0 < t) (hu : 0 < u)
    (hi : 0 < i) (hj : 0 < j) (hij : i.Coprime j) (htu : t.Coprime u)
    (hit : i.Coprime (q*t)) (hju : j.Coprime (q*u)) (hmod : i ≡ j [MOD q])
    (M : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    cutJointNZ M freq cut q t u i j = cutJointNZ M freq cut q u t j i := by
  refine sum_congr rfl fun h _ => ?_
  rw [jointPhase_swap hq ht hu hi hj hij htu hit hju hmod,
    mul_right_comm (q:ℝ) (t:ℝ) (u:ℝ),mul_right_comm (q:ℂ) (t:ℂ) (u:ℂ)]

lemma splitWeight_conj (R S : ℕ) (ρ σ : ℕ → ℂ) :
    (fun t => conj (splitWeight R S (fun r s => ρ r*σ s) t)) =
      splitWeight R S (fun r s => conj (ρ r)*conj (σ s)) := by
  funext t
  simp only [splitWeight,map_sum]
  refine sum_congr rfl fun s _ => sum_congr rfl fun r _ => ?_
  split <;> simp

lemma splitWeight_bulk_sum {R S : ℕ} {ρ σ : ℕ → ℂ}
    (hρ : ∀ r, ¬ Odd r → ρ r = 0) (hσ : ∀ s, ¬ Odd s → σ s = 0) (g : ℕ → ℂ) :
    (∑ t ∈ bulkT R S, splitWeight R S (fun r s => ρ r*σ s) t * g t) =
      ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), (ρ r*σ s) * g (r*s) := by
  simp only [splitWeight, sum_mul]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun s hs => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r hr => ?_
  by_cases hro : Odd r
  · by_cases hso : Odd s
    · have hrs : r*s ∈ bulkT R S := by
        obtain ⟨hr₁,hr₂⟩ := mem_Icc.mp hr
        obtain ⟨hs₁,hs₂⟩ := mem_Icc.mp hs
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_le_mul hr₁ hs₁,
          (Nat.mul_le_mul hr₂ hs₂).trans_eq (by ring)⟩,hro.mul hso⟩
      rw [sum_eq_single_of_mem (r*s) hrs]
      · simp
      · intro t _ hne
        simp [hne]
    · simp [hσ s hso]
  · simp [hρ r hro]

lemma splitWeight_bulk_conj_sum {R S : ℕ} {ρ σ : ℕ → ℂ}
    (hρ : ∀ r, ¬ Odd r → ρ r = 0) (hσ : ∀ s, ¬ Odd s → σ s = 0) (g : ℕ → ℂ) :
    (∑ t ∈ bulkT R S, conj (splitWeight R S (fun r s => ρ r*σ s) t) * g t) =
      ∑ r ∈ Icc R (2*R), ∑ s ∈ Icc S (2*S), conj (ρ r*σ s) * g (r*s) := by
  have he := splitWeight_bulk_sum (R:=R) (S:=S) hρ hσ (fun t => conj (g t))
  simpa only [map_sum,map_mul,starRingEnd_self_apply] using congrArg (starRingEnd ℂ) he

/-- Insert the two coprimality indicators on the support of the folded
weights, then unfold both columns. Cancellation inside a product fibre is allowed. -/
lemma positivePair_unfold {R S i j : ℕ} {ρ σ : ℕ → ℂ}
    (hρ : ∀ r, ¬ Odd r → ρ r = 0) (hσ : ∀ s, ¬ Odd s → σ s = 0)
    (hi : ∀ t ∈ bulkT R S, splitWeight R S (fun r s => ρ r*σ s) t ≠ 0 → i.Coprime t)
    (hj : ∀ t ∈ bulkT R S, splitWeight R S (fun r s => ρ r*σ s) t ≠ 0 → j.Coprime t)
    (g : ℕ → ℕ → ℂ) :
    (∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S, if t.Coprime u then
      splitWeight R S (fun r s => ρ r*σ s) t *
        conj (splitWeight R S (fun r s => ρ r*σ s) u) * g t u else 0) =
      ∑ r₁ ∈ Icc R (2*R), ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S), ∑ s₁ ∈ Icc S (2*S),
        (ρ r₁*σ s₁)*conj (ρ r₂*σ s₂) *
          (if (r₁*s₁).Coprime (r₂*s₂) ∧ i.Coprime (r₁*s₁) ∧ j.Coprime (r₂*s₂) then
            g (r₁*s₁) (r₂*s₂) else 0) := by
  let β := splitWeight R S (fun r s => ρ r*σ s)
  let G (t u : ℕ) := if t.Coprime u ∧ i.Coprime t ∧ j.Coprime u then g t u else 0
  calc
    _ = ∑ t ∈ bulkT R S, β t * ∑ u ∈ bulkT R S, conj (β u)*G t u := by
      refine sum_congr rfl fun t ht => ?_
      rw [mul_sum]
      refine sum_congr rfl fun u hu => ?_
      change (if t.Coprime u then β t * conj (β u) * g t u else 0) = _
      by_cases ht' : β t = 0
      · simp [ht']
      by_cases hu' : β u = 0
      · simp [hu']
      unfold G
      by_cases htu : t.Coprime u
      · rw [ite_eq_left htu,ite_eq_left ⟨htu,hi t ht ht',hj u hu hu'⟩,mul_assoc]
      · rw [ite_eq_right htu,ite_eq_right (fun h => htu h.1),mul_zero,mul_zero]
    _ = ∑ r₁ ∈ Icc R (2*R), ∑ s₁ ∈ Icc S (2*S), (ρ r₁*σ s₁) *
        ∑ r₂ ∈ Icc R (2*R), ∑ s₂ ∈ Icc S (2*S),
          conj (ρ r₂*σ s₂) * G (r₁*s₁) (r₂*s₂) := by
      unfold β
      rw [splitWeight_bulk_sum hρ hσ]
      exact sum_congr rfl fun r _ => sum_congr rfl fun s _ =>
        congrArg _ (splitWeight_bulk_conj_sum hρ hσ (G (r*s)))
    _ = _ := by
      refine sum_congr rfl fun r₁ _ => ?_
      simp only [mul_sum,← mul_assoc, G]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm

end
end ChenSwitch

end PartDispRawWeights

section PartDispOrientation

open Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

def positiveBulk (I : Finset ℕ) (β : ℕ → ℂ) (Q R S : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ q ∈ qWindow Q, bumpC ((q:ℝ)/Q) *
    ∑ i ∈ I, ∑ j ∈ I, if j < i ∧ i ≡ j [MOD q] then
      ∑ t ∈ bulkT R S, ∑ u ∈ bulkT R S,
        if t.Coprime u then β t * conj (β u) * g q t u i j else 0
    else 0

/-- The two orientations of the third Poisson sum have the same working
frequency and conjugate modulus weights. -/
lemma bulkSum_split (I : Finset ℕ) (β : ℕ → ℂ) (Q R S : ℕ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ)
    (hs : ∀ q ∈ qWindow Q, ∀ i ∈ I, ∀ j ∈ I, j < i → i ≡ j [MOD q] →
      ∀ t ∈ bulkT R S, ∀ u ∈ bulkT R S, t.Coprime u →
      β t ≠ 0 → β u ≠ 0 → g q t u i j = g q u t j i) :
    bulkSum I β Q R S g =
      positiveBulk I β Q R S g + positiveBulk I (fun t => conj (β t)) Q R S g := by
  rw [bulkSum, positiveBulk, positiveBulk, ← sum_add_distrib]
  apply sum_congr rfl
  intro q hq
  rw [← mul_add]
  congr 1
  conv_rhs => enter [2]; rw [sum_comm]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  by_cases hij : i = j
  · subst j
    simp
  by_cases hji : j < i
  · simp [hij,hji,not_lt.mpr hji.le]
  · have hij' : i < j := lt_of_le_of_ne (le_of_not_gt hji) hij
    by_cases he : i ≡ j [MOD q]
    · rw [ite_eq_left ⟨hij,he⟩, ite_eq_right (show ¬ (j < i ∧ i ≡ j [MOD q]) from fun h => hji h.1),
        zero_add, ite_eq_left ⟨hij',he.symm⟩]
      rw [sum_comm]
      apply sum_congr rfl
      intro t ht
      apply sum_congr rfl
      intro u hu
      by_cases htu : t.Coprime u
      · rw [ite_eq_left htu.symm,ite_eq_left htu]
        by_cases hβt : β t = 0
        · simp [hβt]
        by_cases hβu : β u = 0
        · simp [hβu]
        rw [← hs q hq j hj i hi hij' he.symm t ht u hu htu hβt hβu]
        simp [mul_comm]
      · rw [ite_eq_right (show ¬u.Coprime t from fun h => htu h.symm),ite_eq_right htu]
    · have he' : ¬ j ≡ i [MOD q] := fun h => he h.symm
      simp [he,he']

end
end ChenSwitch

end PartDispOrientation

section PartDispRawBridge

open Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

private def labelledTerm (I : Finset ℕ) (Q S : ℕ) (ρ σ : ℕ → ℂ)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) (q i j r₁ r₂ s₂ : ℕ) : ℂ :=
  if i ∈ I ∧ j ∈ I then
    bumpC ((q:ℝ)/Q) * ∑ s₁ ∈ Icc S (2*S), (ρ r₁*σ s₁)*conj (ρ r₂*σ s₂) *
      (if (r₁*s₁).Coprime (r₂*s₂) ∧ i.Coprime (r₁*s₁) ∧ j.Coprime (r₂*s₂) then
        g q (r₁*s₁) (r₂*s₂) i j else 0)
  else 0

private lemma positiveBulk_open {I : Finset ℕ} {N Q R S : ℕ} {ρ σ : ℕ → ℂ}
    (hN : 1 ≤ N) (hQ : 0 < Q) (hI : I ⊆ Icc N (2*N))
    (hρ : ∀ r, ¬ Odd r → ρ r = 0) (hσ : ∀ s, ¬ Odd s → σ s = 0)
    (hcop : ∀ i ∈ I, ∀ t ∈ bulkT R S, splitWeight R S (fun r s => ρ r*σ s) t ≠ 0 →
      i.Coprime t)
    (g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ) :
    positiveBulk I (splitWeight R S (fun r s => ρ r*σ s)) Q R S g =
      ∑ a ∈ DispLabel.window N Q R S,
        labelledTerm I Q S ρ σ g a.q a.i a.j a.r₁ a.r₂ a.s₂ := by
  rw [← DispLabel.sum_positive_eq hN hQ, positiveBulk]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  refine (sum_congr rfl ?_).trans (sum_subset hI ?_)
  · intro i hi
    rw [mul_sum]
    refine (sum_congr rfl ?_).trans (sum_subset hI ?_)
    · intro j hj
      by_cases h : j < i ∧ i ≡ j [MOD q]
      · rw [ite_eq_left h, ite_eq_left h,
          positivePair_unfold hρ hσ (hcop i hi) (hcop j hj)
            (fun t u => g q t u i j)]
        simp only [labelledTerm, ite_eq_left (And.intro hi hj), mul_sum]
      · rw [ite_eq_right h,ite_eq_right h,mul_zero]
    · intro j _ hj
      simp [labelledTerm,hj]
  · intro i _ hi
    simp [labelledTerm,hi]

lemma compDiv_label {N Q R S : ℕ} (hN : 1 ≤ N)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S) :
    compDiv a.q a.i a.j = (a.f:ℤ) := by
  obtain ⟨hq,_,_,_,_,_,hj⟩ := DispLabel.mem_window.mp ha
  have hq' : 0 < a.q := (mem_Icc.mp (mem_filter.mp hq).1).1
  have hx : a.i-a.j = a.f*a.q := by
    unfold DispLabel.j at hj ⊢
    omega
  have hji : a.j ≤ a.i := Nat.sub_le _ _
  rw [compDiv,← Int.ofNat_sub hji,hx,Nat.cast_mul]
  exact Int.mul_ediv_cancel _ (by positivity)

lemma cutJointNZ_label {N Q R S : ℕ} (hN : 1 ≤ N)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S)
    (M s₁ : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    cutJointNZ M freq cut a.q (a.r₁*s₁) (a.r₂*a.s₂) a.i a.j =
      ∑ h ∈ freq, cut h * poissonCell M a s₁ h *
        phaseInv (a.b*s₁) a.c (2*h*a.f) := by
  refine sum_congr rfl fun h _ => ?_
  simp only [poissonCell,localModulus,jointPhase,compDiv_label hN ha,
    DispLabel.b,DispLabel.c,Nat.cast_mul,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc]
  ring

private lemma labelledTerm_eq {I : Finset ℕ} {N Q R S : ℕ} {ρ σ : ℕ → ℂ}
    (hN : 1 ≤ N) (hp : ∀ i ∈ I, i.Prime)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S)
    (M : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    labelledTerm I Q S ρ σ (cutJointNZ M freq cut) a.q a.i a.j a.r₁ a.r₂ a.s₂ =
      if a.b.Coprime a.c then origWeight I Q ρ σ a *
        ∑ s₁ ∈ Icc S (2*S), if s₁.Coprime a.c then
          σ s₁ * ∑ h ∈ freq, cut h * poissonCell M a s₁ h *
            phaseInv (a.b*s₁) a.c (2*h*a.f)
        else 0
      else 0 := by
  by_cases hI : a.i ∈ I ∧ a.j ∈ I
  · have hij : a.i ≠ a.j := by
      obtain ⟨hq,hf,_,_,_,_,hj⟩ := DispLabel.mem_window.mp ha
      have hpos := Nat.mul_pos (mem_Icc.mp hf).1 (mem_Icc.mp (mem_filter.mp hq).1).1
      unfold DispLabel.j at hj ⊢
      omega
    have hc := (Nat.coprime_primes (hp _ hI.1) (hp _ hI.2)).mpr hij
    have he (s₁ : ℕ) :
        (a.r₁*s₁).Coprime (a.r₂*a.s₂) ∧ a.i.Coprime (a.r₁*s₁) ∧ a.j.Coprime (a.r₂*a.s₂) ↔
          a.b.Coprime a.c ∧ s₁.Coprime a.c := coprime_label hc
    rw [labelledTerm,origWeight,ite_eq_left hI,ite_eq_left hI]
    by_cases hbc : a.b.Coprime a.c
    · rw [ite_eq_left hbc,mul_sum,mul_sum]
      refine sum_congr rfl fun s₁ _ => ?_
      by_cases hsc : s₁.Coprime a.c
      · rw [ite_eq_left ((he s₁).mpr ⟨hbc,hsc⟩),ite_eq_left hsc,
          cutJointNZ_label hN ha,map_mul]
        ring
      · rw [ite_eq_right (fun h => hsc ((he s₁).mp h).2),ite_eq_right hsc,
          mul_zero,mul_zero,mul_zero]
    · rw [ite_eq_right hbc]
      have hz (s₁ : ℕ) := fun h => hbc ((he s₁).mp h).1
      simp only [ite_eq_right (hz _),mul_zero,sum_const_zero]
  · simp only [labelledTerm,origWeight,ite_eq_right hI,zero_mul,ite_self]

/-- Unfold both secondary products in the positive orientation, keeping
the exact integer frequencies and the endpoint weights. -/
theorem positiveBulk_eq_wordRaw {I : Finset ℕ} {N Q R S : ℕ} {ρ σ : ℕ → ℂ}
    (hN : 1 ≤ N) (hQ : 0 < Q) (hI : I ⊆ Icc N (2*N)) (hp : ∀ i ∈ I, i.Prime)
    (hρ : ∀ r, ¬ Odd r → ρ r = 0) (hσ : ∀ s, ¬ Odd s → σ s = 0)
    (hcop : ∀ i ∈ I, ∀ t ∈ bulkT R S, splitWeight R S (fun r s => ρ r*σ s) t ≠ 0 →
      i.Coprime t)
    (M : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    positiveBulk I (splitWeight R S (fun r s => ρ r*σ s)) Q R S (cutJointNZ M freq cut) =
      wordRaw I M N Q R S ρ σ freq cut := by
  rw [positiveBulk_open hN hQ hI hρ hσ hcop,wordRaw]
  exact sum_congr rfl fun _ ha => labelledTerm_eq hN hp ha M freq cut

/-- Both orientations use the same frequency cut. Only the two
secondary column weights must be conjugated on the second copy. -/
theorem bulkSum_eq_wordRaw_add {I : Finset ℕ} {N Q R S : ℕ} {ρ σ : ℕ → ℂ}
    (hN : 1 ≤ N) (hQ : 0 < Q) (hI : I ⊆ Icc N (2*N)) (hp : ∀ i ∈ I, i.Prime)
    (hρ : ∀ r, ¬ Odd r → ρ r = 0) (hσ : ∀ s, ¬ Odd s → σ s = 0)
    (hcop : ∀ i ∈ I, ∀ t ∈ bulkT R S, splitWeight R S (fun r s => ρ r*σ s) t ≠ 0 →
      i.Coprime t) (hq : 3*Q < N) (hRS : 1 ≤ R*S)
    (M : ℕ) (freq : Finset ℤ) (cut : ℤ → ℂ) :
    bulkSum I (splitWeight R S (fun r s => ρ r*σ s)) Q R S (cutJointNZ M freq cut) =
      wordRaw I M N Q R S ρ σ freq cut +
      wordRaw I M N Q R S (fun r => conj (ρ r)) (fun s => conj (σ s)) freq cut := by
  have hq' {q i : ℕ} (hq₀ : q ∈ qWindow Q) (hi : i ∈ I) : i.Coprime q := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hq₀).1
    exact (hp _ hi).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt h₁ ((lt_of_le_of_lt h₂ hq).trans_le (mem_Icc.mp (hI hi)).1))
  have hρ' : ∀ r, ¬ Odd r → conj (ρ r) = 0 := fun r hr => by rw [hρ r hr,map_zero]
  have hσ' : ∀ s, ¬ Odd s → conj (σ s) = 0 := fun s hs => by rw [hσ s hs,map_zero]
  have hcop' : ∀ i ∈ I, ∀ t ∈ bulkT R S,
      splitWeight R S (fun r s => conj (ρ r)*conj (σ s)) t ≠ 0 → i.Coprime t := by
    rw [← splitWeight_conj]
    exact fun i hi t ht ht' => hcop i hi t ht (fun h => ht' (by simp only [h,map_zero]))
  refine (bulkSum_split _ _ _ _ _ _ ?_).trans ?_
  · intro q hq₀ i hi j hj hji hmod t ht u hu htu ht' hu'
    exact cutJointNZ_swap (mem_Icc.mp (mem_filter.mp hq₀).1).1
      (hRS.trans (mem_Icc.mp (mem_filter.mp ht).1).1)
      (hRS.trans (mem_Icc.mp (mem_filter.mp hu).1).1)
      (hp i hi).pos (hp j hj).pos
      ((Nat.coprime_primes (hp i hi) (hp j hj)).mpr hji.ne') htu
      (Nat.coprime_mul_iff_right.mpr ⟨hq' hq₀ hi,hcop i hi t ht ht'⟩)
      (Nat.coprime_mul_iff_right.mpr ⟨hq' hq₀ hj,hcop j hj u hu hu'⟩)
      hmod M freq cut
  · rw [splitWeight_conj,positiveBulk_eq_wordRaw hN hQ hI hp hρ hσ hcop,
      positiveBulk_eq_wordRaw hN hQ hI hp hρ' hσ' hcop']

end
end ChenSwitch

end PartDispRawBridge

section PartDispBoundsFourier

open SwitchSqrt MeasureTheory

namespace ChenSwitch

noncomputable section

private lemma eC_continuous' : Continuous eC := by
  unfold eC
  fun_prop

lemma columnDensity_continuous {a c : ℝ} : Continuous (columnDensity a c) := by
  unfold columnDensity
  exact ((eC_continuous'.comp ((continuous_id.mul_const _).div_const _)).mul
    (bumpHatSchwartz.continuous.comp (continuous_id.div_const _))).const_smul (a⁻¹:ℝ)

lemma columnDensity_integrable {a c x : ℝ} (ha : 0 < a) :
    Integrable (fun v : ℝ => columnDensity a c v * eC (v*x)) := by
  have hb : Integrable (fun v : ℝ => bumpHat (v/a)) :=
    bumpHatSchwartz.integrable.comp_div ha.ne'
  refine (hb.const_mul (((a⁻¹:ℝ):ℂ))).norm.mono' ((columnDensity_continuous.mul
    (eC_continuous'.comp (continuous_id.mul_const x))).aestronglyMeasurable) ?_
  filter_upwards with v
  simp [columnDensity,Complex.real_smul,norm_eC,Complex.norm_real]

lemma columnDensity_decay {A B : ℝ} (hA : 0 < A) (hB : 1 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ ⦃a : ℝ⦄, A ≤ a → a ≤ B → ∀ c v : ℝ,
      ‖columnDensity a c v‖ ≤ C / (1+|v|)^2 := by
  obtain ⟨C,hC,hdec⟩ := bumpHat_decay 2
  refine ⟨C*B^2/A,by positivity,?_⟩
  intro a ha hb c v
  have ha₀ := hA.trans_le ha
  have h1 : 1+|v| ≤ B*(1+|v/a|) := by
    rw [abs_div,abs_of_pos ha₀]
    have hh : |v| ≤ B*(|v|/a) := by
      rw [← mul_div_assoc]
      exact (le_div_iff₀ ha₀).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_right hb (abs_nonneg v)])
    linarith only [hh,hB]
  have hsq : (1+|v|)^2 ≤ B^2*(1+|v/a|)^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hquot : C/(1+|v/a|)^2 ≤ C*B^2/(1+|v|)^2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hsq hC.le
  calc
    _ = a⁻¹ * ‖bumpHat (v/a)‖ := by
      simp [columnDensity, Complex.real_smul, norm_eC, Complex.norm_real, abs_of_pos ha₀]
    _ ≤ A⁻¹ * (C*B^2/(1+|v|)^2) :=
      mul_le_mul (inv_anti₀ hA ha) ((hdec _).trans hquot) (norm_nonneg _) (by positivity)
    _ = _ := by ring

end
end ChenSwitch

end PartDispBoundsFourier

section PartDispAtoms

open Finset MeasureTheory SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

def baseModulus (Q R S : ℕ) : ℝ := (Q:ℝ)*R^2*S^2

def columnScale (Q R S : ℕ) (a : DispLabel) : ℝ :=
  ((a.q:ℝ)/Q) * ((a.r₁:ℝ)/R) * ((a.r₂:ℝ)/R) * ((a.s₂:ℝ)/S)

def reciprocalShift (M : ℕ) (a : DispLabel) : ℝ := 2/((M:ℝ)*a.i)

def transformWindow : Set ℝ := Set.Icc (1/200) 6

def atomSet (N Q R S : ℕ) (freq : Finset ℤ) : Finset (DispLabel × ℕ × ℤ) :=
  (DispLabel.window N Q R S ×ˢ (Icc S (2*S) ×ˢ freq)).filter
    (fun v => v.1.b.Coprime v.1.c ∧ v.2.1.Coprime v.1.c)

lemma mem_atomSet {N Q R S : ℕ} {freq : Finset ℤ} {a : DispLabel} {s₁ : ℕ} {h : ℤ} :
    (a,s₁,h) ∈ atomSet N Q R S freq ↔
      a ∈ DispLabel.window N Q R S ∧ s₁ ∈ Icc S (2*S) ∧ h ∈ freq ∧
      a.b.Coprime a.c ∧ s₁.Coprime a.c := by
  simp [atomSet,and_assoc]

lemma modulus_scale {Q R S : ℕ} {a : DispLabel} (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    (s₁ : ℕ) : localModulus a s₁ / baseModulus Q R S =
      columnScale Q R S a * ((s₁:ℝ)/S) := by
  unfold localModulus baseModulus columnScale
  have hQ' : (Q:ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  have hR' : (R:ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hS' : (S:ℝ) ≠ 0 := by exact_mod_cast hS.ne'
  field_simp [hQ',hR',hS']

lemma dyad_ratio {A a : ℕ} (hA : 0 < A) (ha : a ∈ Icc A (2*A)) :
    1 ≤ (a:ℝ)/A ∧ (a:ℝ)/A ≤ 2 := by
  have h : (0:ℝ) < A := by exact_mod_cast hA
  exact ⟨(le_div_iff₀ h).mpr (by simpa using (show (A:ℝ) ≤ a by exact_mod_cast (mem_Icc.mp ha).1)),
    (div_le_iff₀ h).mpr (by exact_mod_cast (mem_Icc.mp ha).2)⟩

lemma columnScale_bounds {N Q R S : ℕ} (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S)
    {a : DispLabel} (ha : a ∈ DispLabel.window N Q R S) :
    (1/2:ℝ) ≤ columnScale Q R S a ∧ columnScale Q R S a ≤ 24 := by
  obtain ⟨hq,_,_,hr₁,hr₂,hs₂,_⟩ := DispLabel.mem_window.mp ha
  have hql : (1/2:ℝ) ≤ (a.q:ℝ)/Q := by
    apply (le_div_iff₀ (show (0:ℝ) < Q by exact_mod_cast hQ)).mpr
    have h : (Q:ℝ) ≤ 2*a.q := by exact_mod_cast (mem_filter.mp hq).2.1
    linarith only [h]
  have hqh : (a.q:ℝ)/Q ≤ 3 := by
    apply (div_le_iff₀ (show (0:ℝ) < Q by exact_mod_cast hQ)).mpr
    exact_mod_cast (mem_Icc.mp (mem_filter.mp hq).1).2
  have hr₁' := dyad_ratio hR hr₁
  have hr₂' := dyad_ratio hR hr₂
  have hs₂' := dyad_ratio hS hs₂
  constructor
  · unfold columnScale
    calc _ = (1/2:ℝ)*1*1*1 := by ring
         _ ≤ _ := by gcongr <;> first | exact hr₁'.1 | exact hr₂'.1 | exact hs₂'.1
  · unfold columnScale
    calc _ ≤ (3:ℝ)*2*2*2 := by gcongr <;> first | exact hr₁'.2 | exact hr₂'.2 | exact hs₂'.2
         _ = _ := by norm_num

end
end ChenSwitch

end PartDispAtoms

section PartDispIntegral

open Finset MeasureTheory SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

private lemma sum_atoms {A : Type*} [AddCommMonoid A] (N Q R S : ℕ)
    (freq : Finset ℤ) (F : DispLabel → ℕ → ℤ → A) :
    (∑ p ∈ atomSet N Q R S freq, F p.1 p.2.1 p.2.2) =
      ∑ a ∈ DispLabel.window N Q R S, if a.b.Coprime a.c then
        ∑ s ∈ Icc S (2*S), if s.Coprime a.c then ∑ h ∈ freq,F a s h else 0
      else 0 := by
  simp only [atomSet,sum_filter,sum_product]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [ite_eq_left hb]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc]
      exact sum_congr rfl (fun _ _ => ite_eq_left (show a.b.Coprime a.c ∧ s.Coprime a.c from ⟨hb,hc⟩))
    · rw [ite_eq_right hc]
      exact sum_eq_zero (fun _ _ => ite_eq_right (show ¬ (a.b.Coprime a.c ∧ s.Coprime a.c) from fun h => hc h.2))
  · rw [ite_eq_right hb]
    exact sum_eq_zero (fun s _ => sum_eq_zero (fun _ _ => ite_eq_right
      (show ¬ (a.b.Coprime a.c ∧ s.Coprime a.c) from fun h => hb h.1)))


def atomWeight (I : Finset ℕ) (Q : ℕ) (ρ σ : ℕ → ℂ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) : ℂ :=
  origWeight I Q ρ σ a * σ s * cut h * phaseInv (a.b*s) a.c (2*h*a.f)

def atomFourier (I : Finset ℕ) (M Q R S : ℕ) (ρ σ : ℕ → ℂ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) (u v : ℝ) : ℂ :=
  atomWeight I Q ρ σ cut a s h *
    (columnDensity (u*columnScale Q R S a) (reciprocalShift M a) v * eC (v*((s:ℝ)/S))) *
    eC (-(h:ℝ)*M*u/baseModulus Q R S)

private lemma wordRaw_eq_atoms (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) :
    wordRaw I M N Q R S ρ σ freq cut =
      ∑ p ∈ atomSet N Q R S freq, atomWeight I Q ρ σ cut p.1 p.2.1 p.2.2 *
        poissonCell M p.1 p.2.1 p.2.2 := by
  rw [sum_atoms N Q R S freq (fun a s h => atomWeight I Q ρ σ cut a s h * poissonCell M a s h),
    wordRaw]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [ite_eq_left hb,ite_eq_left hb,mul_sum]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc,ite_eq_left hc,mul_sum,mul_sum]
      apply sum_congr rfl
      intro h hh
      unfold atomWeight
      ring
    · rw [ite_eq_right hc,ite_eq_right hc,mul_zero]
  · simp [hb]

private lemma integral_atomFourier_inner
    (I : Finset ℕ) (M Q R S : ℕ) (ρ σ : ℕ → ℂ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) {u : ℝ} (ha : 0 < u*columnScale Q R S a) :
    (∫ v : ℝ,atomFourier I M Q R S ρ σ cut a s h u v) =
      atomWeight I Q ρ σ cut a s h *
        bumpC ((u*columnScale Q R S a)*((s:ℝ)/S) + reciprocalShift M a) *
        eC (-(h:ℝ)*M*u/baseModulus Q R S) := by
  unfold atomFourier
  rw [integral_mul_const, integral_const_mul, ← bumpFourier_affine ha]

private lemma atomFourier_integrable
    (I : Finset ℕ) (M Q R S : ℕ) (ρ σ : ℕ → ℂ) (cut : ℤ → ℂ)
    (a : DispLabel) (s : ℕ) (h : ℤ) {u : ℝ} (ha : 0 < u*columnScale Q R S a) :
    Integrable (fun v : ℝ => atomFourier I M Q R S ρ σ cut a s h u v) :=
  ((columnDensity_integrable ha).const_mul _).mul_const _

def transformed (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (u v : ℝ) : ℂ :=
  separated N Q R S freq
    (fun a => origWeight I Q ρ σ a *
      columnDensity (u*columnScale Q R S a) (reciprocalShift M a) v)
    (fun s => σ s * eC (v*((s:ℝ)/S)))
    (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S))

private lemma transformed_eq_atoms (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (u v : ℝ) :
    transformed I M N Q R S ρ σ freq cut u v =
      ∑ p ∈ atomSet N Q R S freq,
        atomFourier I M Q R S ρ σ cut p.1 p.2.1 p.2.2 u v := by
  rw [sum_atoms N Q R S freq (fun a s h => atomFourier I M Q R S ρ σ cut a s h u v),
    transformed,separated]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [wFourInner,ite_eq_left hb,ite_eq_left hb,mul_sum]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc,ite_eq_left hc,mul_sum,mul_sum]
      apply sum_congr rfl
      intro h hh
      unfold atomFourier atomWeight
      ring
    · rw [ite_eq_right hc,ite_eq_right hc,mul_zero]
  · simp [wFourInner,hb]

private lemma local_atom_separation {M N Q R S : ℕ} (hM : 3 ≤ M) (hN : 3 ≤ N)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) {a : DispLabel} {s : ℕ}
    (ha : a ∈ DispLabel.window N Q R S) (hs : s ∈ Icc S (2*S)) (h : ℤ) :
    poissonCell M a s h = (1/(baseModulus Q R S:ℂ)) *
      ∫ u in transformWindow, ∫ v : ℝ,
        (columnDensity (u*columnScale Q R S a) (reciprocalShift M a) v *
          eC (v*((s:ℝ)/S))) * eC (-(h:ℝ)*M*u/baseModulus Q R S) := by
  have hd₀ : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  obtain ⟨hA,hB⟩ := columnScale_bounds hQ hR hS ha
  obtain ⟨hs₁,hs₂⟩ := dyad_ratio hS hs
  have hScale := modulus_scale hQ hR hS s (a := a)
  have hA' : (1/2:ℝ) ≤ localModulus a s / baseModulus Q R S := by
    rw [hScale]
    calc _ = (1/2:ℝ)*1 := by ring
         _ ≤ _ := by gcongr
  have hB' : localModulus a s / baseModulus Q R S ≤ 48 := by
    rw [hScale]
    calc _ ≤ (24:ℝ)*2 := by gcongr
         _ = _ := by norm_num
  have hd : 0 < localModulus a s :=
    (div_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le hA')).elim And.left
      (fun hz => False.elim ((not_lt_of_ge hd₀.le) hz.2))
  have hi := (mem_Icc.mp (DispLabel.mem_window.mp ha).2.2.1).1
  have hM' : (3:ℝ) ≤ M := by exact_mod_cast hM
  have hi' : (3:ℝ) ≤ a.i := by exact_mod_cast hN.trans hi
  have hShift : reciprocalShift M a ≤ 1/4 := by
    unfold reciprocalShift
    apply (div_le_iff₀ (mul_pos (by linarith) (by linarith))).mpr
    nlinarith only [mul_le_mul hM' hi' (by norm_num) (by linarith)]
  have hp := poisson_kernel_separate hd hd₀ ((by norm_num : (0:ℝ)<1/2).trans_le hA)
    hScale hA' hB' (by unfold reciprocalShift; positivity) hShift h (M := (M:ℝ))
  dsimp only [poissonCell,transformWindow]
  rw [show 2*(h:ℝ)/(localModulus a s*a.i) =
      reciprocalShift M a*((h:ℝ)*M/localModulus a s) by
    unfold reciprocalShift
    have hM₀ : (M:ℝ) ≠ 0 := by linarith
    have hi₀ : (a.i:ℝ) ≠ 0 := by linarith
    field_simp [hM₀,hi₀,hd.ne']]
  exact hp

/-- Convert the exact positive complementary-factor contribution to the
separated Fourier form bounded by the fourth moment. -/
theorem wordRaw_eq_transformed (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ)
    (freq : Finset ℤ) (cut : ℤ → ℂ) (hM : 3 ≤ M) (hN : 3 ≤ N)
    (hQ : 0 < Q) (hR : 0 < R) (hS : 0 < S) :
    wordRaw I M N Q R S ρ σ freq cut =
      (1/(baseModulus Q R S:ℂ)) * ∫ u in transformWindow, ∫ v : ℝ,
        transformed I M N Q R S ρ σ freq cut u v := by
  classical
  let A := atomSet N Q R S freq
  let F (p : DispLabel × ℕ × ℤ) := atomFourier I M Q R S ρ σ cut p.1 p.2.1 p.2.2
  have hsc (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) (u : ℝ) (hu : u ∈ transformWindow) :
      0 < u*columnScale Q R S p.1 := by
    have ha := (mem_atomSet.mp hp).1
    exact mul_pos ((by norm_num : (0:ℝ) < 1/200).trans_le hu.1)
      ((by norm_num : (0:ℝ) < 1/2).trans_le (columnScale_bounds hQ hR hS ha).1)
  have hi (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) (u : ℝ) (hu : u ∈ transformWindow) :
      Integrable (F p u) :=
    atomFourier_integrable I M Q R S ρ σ cut p.1 p.2.1 p.2.2 (hsc p hp u hu)
  have ho (p : DispLabel × ℕ × ℤ) (hp : p ∈ A) :
      IntegrableOn (fun u => ∫ v : ℝ, F p u v) transformWindow := by
    let G (u : ℝ) := atomWeight I Q ρ σ cut p.1 p.2.1 p.2.2 *
        bumpC ((u*columnScale Q R S p.1)*((p.2.1:ℝ)/S) + reciprocalShift M p.1) *
        eC (-(p.2.2:ℝ)*M*u/baseModulus Q R S)
    have hc : Continuous G := by
      unfold G eC
      have hb : Continuous bumpC := bumpC_contDiff.continuous
      fun_prop
    exact hc.integrableOn_Icc.congr_fun (fun u hu =>
      (integral_atomFourier_inner I M Q R S ρ σ cut p.1 p.2.1 p.2.2 (hsc p hp u hu)).symm)
      measurableSet_Icc
  have hsum :
      (∫ u in transformWindow, ∫ v : ℝ, transformed I M N Q R S ρ σ freq cut u v) =
        ∑ p ∈ A, ∫ u in transformWindow, ∫ v : ℝ, F p u v := by
    calc
      _ = ∫ u in transformWindow, ∑ p ∈ A, ∫ v : ℝ, F p u v := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro u hu
        simp only [transformed_eq_atoms]
        exact integral_finsetSum _ (fun p hp => hi p hp u hu)
      _ = _ := integral_finsetSum _ ho
  rw [wordRaw_eq_atoms,hsum,mul_sum]
  apply sum_congr rfl
  intro p hp
  obtain ⟨ha,hs,_⟩ := mem_atomSet.mp hp
  rw [local_atom_separation hM hN hQ hR hS ha hs]
  simp only [F,atomFourier, mul_assoc, integral_const_mul]
  ring

end
end ChenSwitch

end PartDispIntegral

section PartDispWFourBridge

open Finset MeasureTheory SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

def densityMajorant (v : ℝ) : ℝ := ((1+|v|)^2)⁻¹

private lemma majorant_integrable : Integrable densityMajorant := by
  have hh := integrable_inv_one_add_sq
  refine hh.mono' (by unfold densityMajorant; fun_prop) ?_
  filter_upwards with v
  have h : 1+v^2 ≤ (1+|v|)^2 := by
    nlinarith only [sq_abs v, abs_nonneg v]
  have h' := inv_anti₀ (show 0 < 1+v^2 by positivity) h
  simpa [densityMajorant, Real.norm_of_nonneg (show 0 ≤ ((1+|v|)^2)⁻¹ by positivity)] using h'

private lemma origWeight_le {I : Finset ℕ} {N Q R S : ℕ}
    {ρ σ : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hρ : ∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ D)
    (hσ : ∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ D)
    (a : DispLabel) (ha : a ∈ DispLabel.window N Q R S) :
    ‖origWeight I Q ρ σ a‖ ≤ D^3 := by
  have h₁ := hρ a.r₁ (DispLabel.mem_window.mp ha).2.2.2.1
  have h₂ := hρ a.r₂ (DispLabel.mem_window.mp ha).2.2.2.2.1
  have h₃ := hσ a.s₂ (DispLabel.mem_window.mp ha).2.2.2.2.2.1
  unfold origWeight
  split_ifs
  · simp only [norm_mul,RCLike.norm_conj,bumpC,Complex.norm_real,
      Real.norm_of_nonneg (bumpFun_nonneg _),pow_succ,pow_zero,one_mul]
    calc
      _ ≤ 1*D*D*D := by gcongr; exact bumpFun_le_one _
      _ = _ := by ring
  · simp [pow_nonneg hD]

private lemma transformed_norm_le {I : Finset ℕ} {M N Q R S K : ℕ}
    {ρ σ : ℕ → ℂ} {freq : Finset ℤ} {cut : ℤ → ℂ} {D E C : ℝ}
    (hN : 1 ≤ N) (hR : 1 ≤ R) (hS : 1 ≤ S) (hD : 0 ≤ D) (hE : 0 ≤ E) (hC : 0 ≤ C)
    (hρ : ∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ D)
    (hσ : ∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ D)
    (hdiv : ∀ k ∈ DispLabel.keyWindow N Q R S,
      k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K)
    {u v : ℝ} (hden : ∀ a ∈ DispLabel.window N Q R S,
      ‖columnDensity (u*columnScale Q R S a) (reciprocalShift M a) v‖ ≤ C*densityMajorant v)
    (hw : wFour N Q R S freq (fun s => σ s * eC (v*((s:ℝ)/S)))
      (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S)) ≤ E) :
    ‖transformed I M N Q R S ρ σ freq cut u v‖ ≤
      (Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E)*D^3*C)*densityMajorant v := by
  have hden₀ : 0 ≤ densityMajorant v := by unfold densityMajorant; positivity
  have h := separated_norm_sq_le hN hR hS freq
    (fun a => origWeight I Q ρ σ a * columnDensity (u*columnScale Q R S a) (reciprocalShift M a) v)
    (fun s => σ s * eC (v*((s:ℝ)/S)))
    (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S))
    (A := D^3*(C*densityMajorant v))
    (fun a ha => by
      rw [norm_mul]
      exact mul_le_mul (origWeight_le hD hρ hσ a ha) (hden a ha) (norm_nonneg _) (by positivity))
    hdiv
  have hle := h.trans (mul_le_mul_of_nonneg_left hw (by positivity))
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  unfold transformed
  convert hle using 1
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  ring

/-- Uniform estimates on the fourth moment bound the original positive
Poisson contribution after integrating both separating variables. -/
theorem wordRaw_norm_le :
    ∃ C : ℝ, 0 < C ∧
      ∀ {I : Finset ℕ} {M N Q R S K : ℕ}
      {ρ σ : ℕ → ℂ} {freq : Finset ℤ} {cut : ℤ → ℂ} {D E : ℝ},
      3 ≤ M → 3 ≤ N → 0 < Q → 0 < R → 0 < S → 0 ≤ D → 0 ≤ E →
      (∀ r ∈ Icc R (2*R), ‖ρ r‖ ≤ D) → (∀ s ∈ Icc S (2*S), ‖σ s‖ ≤ D) →
      (∀ k ∈ DispLabel.keyWindow N Q R S, k.2.1.divisors.card ≤ K ∧ k.2.2.divisors.card ≤ K) →
      (∀ u ∈ transformWindow, ∀ v : ℝ,
        wFour N Q R S freq (fun s => σ s * eC (v*((s:ℝ)/S)))
          (fun h => cut h * eC (-(h:ℝ)*M*u/baseModulus Q R S)) ≤ E) →
      ‖wordRaw I M N Q R S ρ σ freq cut‖ ≤
        (C*D^3/baseModulus Q R S) * Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E) := by
  obtain ⟨C,hC,hdec⟩ := columnDensity_decay (A := 1/400) (B := 144) (by norm_num) (by norm_num)
  let J := ∫ v : ℝ, densityMajorant v
  have hJ : 0 ≤ J := integral_nonneg fun _ => by unfold densityMajorant; positivity
  refine ⟨6*C*(1+J),by positivity,?_⟩
  intro I M N Q R S K ρ σ freq cut D E hM hN hQ hR hS hD hE hρ hσ hdiv hw
  let G : ℝ := Real.sqrt ((96*(N:ℝ)^2*R^2*S)*(K:ℝ)^3*E)*D^3*C
  have hG : 0 ≤ G := by dsimp [G]; positivity
  have hd₀ : 0 < baseModulus Q R S := by unfold baseModulus; positivity
  have hi (u : ℝ) (hu : u ∈ transformWindow) : ‖∫ v : ℝ,
      transformed I M N Q R S ρ σ freq cut u v‖ ≤ G*J := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (majorant_integrable.const_mul G) ?_
    filter_upwards with v
    refine transformed_norm_le (by omega : 1 ≤ N) hR hS hD hE hC.le hρ hσ hdiv ?_ (hw u hu v)
    intro a ha
    obtain ⟨hlo,hhi⟩ := columnScale_bounds hQ hR hS ha
    have hlo' : (1/400:ℝ) ≤ u*columnScale Q R S a := by
      exact (show (1/400:ℝ) = (1/200)*(1/2) by norm_num).trans_le
        (mul_le_mul hu.1 hlo (by norm_num) (by linarith [hu.1]))
    have hhi' : u*columnScale Q R S a ≤ 144 := by
      exact (mul_le_mul hu.2 hhi (by linarith) (by norm_num)).trans_eq (by norm_num)
    simpa only [densityMajorant,div_eq_mul_inv] using hdec hlo' hhi' (reciprocalShift M a) v
  have ho : ‖∫ u in transformWindow, ∫ v : ℝ, transformed I M N Q R S ρ σ freq cut u v‖ ≤
      (G*J)*(6-1/200) := by
    have hfinite : volume transformWindow < ⊤ := by
      unfold transformWindow
      rw [Real.volume_Icc]
      simp
    have hBound := norm_setIntegral_le_of_norm_le_const_ae'
      (f := fun u => ∫ v : ℝ, transformed I M N Q R S ρ σ freq cut u v)
      hfinite (Filter.Eventually.of_forall hi)
    simpa only [transformWindow, Measure.real, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num : 0 ≤ (6:ℝ)-1/200)] using hBound
  rw [wordRaw_eq_transformed I M N Q R S ρ σ freq cut hM hN hQ hR hS,norm_mul]
  have hinv : ‖1/(baseModulus Q R S:ℂ)‖ = 1/baseModulus Q R S := by
    rw [norm_div,norm_one,Complex.norm_real,Real.norm_of_nonneg hd₀.le]
  rw [hinv]
  refine (mul_le_mul_of_nonneg_left ho (by positivity)).trans ?_
  calc
    _ ≤ (1/baseModulus Q R S)*(G*(1+J)*6) := by gcongr <;> linarith
    _ = _ := by unfold G; ring

end
end ChenSwitch

end PartDispWFourBridge

section PartDispFreqSum

open Finset SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

def freqCut (H : ℕ) (h : ℤ) : ℂ := (dyadPhi ((h:ℝ)/H):ℂ)

def negFreq (H : ℕ) : Finset ℤ := (positiveFreq H).image Neg.neg

lemma dyadPhi_even (x : ℝ) : dyadPhi (-x) = dyadPhi x := by
  unfold dyadPhi
  rw [freqCutoff.neg, show 2*(-x) = -(2*x) by ring,freqCutoff.neg]

lemma freqCut_even (H : ℕ) (h : ℤ) : freqCut H (-h) = freqCut H h := by
  unfold freqCut
  rw [Int.cast_neg,neg_div,dyadPhi_even]

private lemma conj_eC (x : ℝ) : conj (eC x) = eC (-x) := by
  unfold eC
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  push_cast
  ring

lemma phaseInv_neg (b c : ℕ) (a : ℤ) : phaseInv b c (-a) = conj (phaseInv b c a) := by
  unfold phaseInv
  rw [conj_eC]
  congr 1
  push_cast
  ring

lemma wFourInner_negative (S H : ℕ) (σ : ℕ → ℂ) (ω : ℝ) (f b c : ℕ) :
    wFourInner S (negFreq H) σ (fun h => freqCut H h * eC ((h:ℝ)*ω)) f b c =
      conj (wFourInner S (positiveFreq H) (fun s => conj (σ s)) (positiveFreqWeight H ω) f b c) := by
  classical
  unfold wFourInner
  by_cases hc : b.Coprime c
  · rw [ite_eq_left hc, ite_eq_left hc, map_sum]
    apply sum_congr rfl
    intro s hs
    by_cases hsc : s.Coprime c
    · rw [ite_eq_left hsc, ite_eq_left hsc,map_mul,starRingEnd_self_apply,map_sum]
      congr 1
      rw [negFreq,sum_image]
      · apply sum_congr rfl
        intro h hh
        dsimp only [positiveFreqWeight]
        rw [freqCut_even,Int.cast_neg,neg_mul,← conj_eC,
          show 2*(-h)*f = -(2*h*f) by ring,phaseInv_neg]
        simp [freqCut,map_mul]
      · intro x hx y hy h
        exact neg_injective h
    · simp [hsc]
  · simp [hc]

lemma wFour_negative (N Q R S H : ℕ) (σ : ℕ → ℂ) (ω : ℝ) :
    wFour N Q R S (negFreq H) σ (fun h => freqCut H h * eC ((h:ℝ)*ω)) =
      wFour N Q R S (positiveFreq H) (fun s => conj (σ s)) (positiveFreqWeight H ω) := by
  simp only [wFour,wFourInner_negative,RCLike.norm_conj]

lemma freq_partition {H : ℕ} :
    freqs (2*H) = positiveFreq H ∪ negFreq H := by
  ext h
  simp only [freqs,positiveFreq,negFreq,mem_erase,mem_Icc,mem_union,mem_image,Nat.cast_mul,
    Nat.cast_ofNat]
  constructor
  · rintro ⟨hn,hlo,hhi⟩
    by_cases ht : 0 < h
    · exact Or.inl ⟨by omega,hhi⟩
    · exact Or.inr ⟨-h,⟨by omega,by omega⟩,neg_neg h⟩
  · rintro (⟨hlo,hhi⟩|⟨v,⟨hv,hv'⟩,rfl⟩) <;> exact ⟨by omega,by omega,by omega⟩

lemma freq_partition_disjoint (H : ℕ) : Disjoint (positiveFreq H) (negFreq H) := by
  rw [Finset.disjoint_left]
  intro h hp hn
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hn
  have h₁ := (mem_Icc.mp hv).1
  have h₂ := (mem_Icc.mp hp).1
  omega

lemma wordRaw_frequency_split (I : Finset ℕ) (M N Q R S H : ℕ) (ρ σ : ℕ → ℂ) (cut : ℤ → ℂ) :
    wordRaw I M N Q R S ρ σ (freqs (2*H)) cut =
      wordRaw I M N Q R S ρ σ (positiveFreq H) cut +
      wordRaw I M N Q R S ρ σ (negFreq H) cut := by
  rw [freq_partition,wordRaw,wordRaw,wordRaw,← sum_add_distrib]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · simp only [ite_eq_left hb,← mul_add,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · simp only [ite_eq_left hc,sum_union (freq_partition_disjoint H),mul_add]
    · simp only [ite_eq_right hc,zero_add]
  · simp only [ite_eq_right hb,zero_add]

end
end ChenSwitch

end PartDispFreqSum

section PartDispThirdPoisson

open Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenTriangle

noncomputable section

private lemma norm_sum_budget {I : Finset ℕ} {f : ℕ → ℂ} {B D : ℝ}
    (hD : (I.card:ℝ) ≤ D) (hB : 0 ≤ B) (hf : ∀ i ∈ I, ‖f i‖ ≤ B) :
    ‖∑ i ∈ I, f i‖ ≤ D*B := by
  refine (norm_sum_le _ _).trans ((sum_le_sum hf).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hD hB

lemma bulkSum_norm_on {I : Finset ℕ} {N Q R S : ℕ} {β : ℕ → ℂ} {B E : ℝ}
    {g : ℕ → ℕ → ℕ → ℕ → ℕ → ℂ}
    (hsub : I ⊆ Icc N (2*N)) (hn : 0 < N) (ht0 : 1 ≤ R*S) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hβ : ∀ t ∈ bulkT R S, ‖β t‖ ≤ B)
    (hg : ∀ q ∈ qWindow Q, ∀ i ∈ I, ∀ j ∈ I, i ≠ j → i ≡ j [MOD q] →
      ∀ t ∈ bulkT R S, ∀ u ∈ bulkT R S, t.Coprime u →
      β t ≠ 0 → β u ≠ 0 → ‖g q t u i j‖ ≤ E) :
    ‖bulkSum I β Q R S g‖ ≤ 192*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E := by
  have hi : (I.card:ℝ) ≤ 2*(N:ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (show (Icc N (2*N)).card ≤ 2*N by
      rw [Nat.card_Icc]; omega)
  have ht : ((bulkT R S).card:ℝ) ≤ 4*((R*S:ℕ):ℝ) := by
    have hm := ht0
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc (R*S) (4*(R*S))).card ≤ 4*(R*S) by rw [Nat.card_Icc]; omega)
  have hq : ((qWindow Q).card:ℝ) ≤ 3*Q := by
    exact_mod_cast (card_filter_le _ _).trans
      (show (Icc 1 (3*Q)).card ≤ 3*Q by rw [Nat.card_Icc]; omega)
  let E₁ := 4*((R*S:ℕ):ℝ) * (4*((R*S:ℕ):ℝ) * (B*B*E))
  let E₂ := 2*(N:ℝ) * (2*N*E₁)
  have h₁ : 0 ≤ E₁ := by unfold E₁; positivity
  have h₂ : 0 ≤ E₂ := by unfold E₂; positivity
  have he : 192*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2*E = 3*Q*E₂ := by
    unfold E₂ E₁
    ring
  rw [he, bulkSum]
  refine norm_sum_budget hq h₂ fun q hq' => ?_
  rw [norm_mul]
  have hb : ‖bumpC ((q:ℝ)/Q)‖ ≤ 1 := by
    rw [bumpC, Complex.norm_real, Real.norm_of_nonneg (bumpFun_nonneg _)]
    exact bumpFun_le_one _
  refine (mul_le_of_le_one_left (norm_nonneg _) hb).trans ?_
  refine norm_sum_budget hi (by positivity : 0 ≤ 2*(N:ℝ)*E₁) fun i hi' => ?_
  refine norm_sum_budget hi h₁ fun j hj' => ?_
  split_ifs with h
  · refine norm_sum_budget ht (by positivity : 0 ≤ 4*((R*S:ℕ):ℝ) * (B*B*E)) fun t ht' => ?_
    refine norm_sum_budget ht (by positivity : 0 ≤ B*B*E) fun u hu' => ?_
    split_ifs with hc
    · by_cases ht0' : β t = 0
      · simp [ht0']
        positivity
      by_cases hu0' : β u = 0
      · simp [hu0']
        positivity
      rw [norm_mul, norm_mul, RCLike.norm_conj]
      exact mul_le_mul (mul_le_mul (hβ t ht') (hβ u hu') (norm_nonneg _) hB)
        (hg q hq' i hi' j hj' h.1 h.2 t ht' u hu' hc ht0' hu0') (norm_nonneg _) (by positivity)
    · rw [norm_zero]
      positivity
  · rwa [norm_zero]

/-- Uniform truncation in the common modulus and both product moduli. -/
theorem bulk3_poisson_on (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Finset ℕ} {N Q R S K M H : ℕ} {β : ℕ → ℂ} {B : ℝ},
      I ⊆ Icc N (2*N) → (∀ i ∈ I, i.Prime) → 3*Q < N → 1 ≤ R*S →
      (∀ i ∈ I, ∀ t ∈ bulkT R S, β t ≠ 0 → i.Coprime t) →
      1 ≤ M → 3*M ≤ K → 0 ≤ B →
      (∀ t ∈ bulkT R S, ‖β t‖ ≤ B) →
      ‖bulk3 I β K M Q R S - (zero3bulk I β M Q R S +
        (M:ℂ)*bulkSum I β Q R S (jointNZ M H))‖ ≤
        C*B^2*Q*(N:ℝ)^2*((R*S:ℕ):ℝ)^2 * (bulkModulus Q R S/M) *
          (bulkModulus Q R S / (((H+1:ℕ):ℝ)*M))^P := by
  obtain ⟨C,hC,hP⟩ := joint_poisson_bump P
  refine ⟨192*C,by positivity,?_⟩
  intro I N Q R S K M H β B hsub hprime hq_lt ht0 hcop hM hK hB hβ
  rw [bulk3, zero3bulk, bulk_sum_sub]
  have hqcop {i q : ℕ} (hi : i ∈ I) (hq : q ∈ qWindow Q) : i.Coprime q := by
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_filter.mp hq).1
    exact (hprime i hi).coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hlo (hhi.trans_lt (hq_lt.trans_le (mem_Icc.mp (hsub hi)).1)))
  let E := C * (bulkModulus Q R S/M) * (bulkModulus Q R S / (((H+1:ℕ):ℝ)*M))^P
  have hD : 0 ≤ bulkModulus Q R S := by unfold bulkModulus; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  refine le_trans (bulkSum_norm_on hsub (by omega) ht0 hB hE hβ ?_) (le_of_eq ?_)
  · intro q hq i hi j hj hne he t ht u hu htu hnt hnu
    have hq' : 0 < q := (mem_Icc.mp (mem_filter.mp hq).1).1
    have ht' : 0 < t := ht0.trans (mem_Icc.mp (mem_filter.mp ht).1).1
    have hu' : 0 < u := ht0.trans (mem_Icc.mp (mem_filter.mp hu).1).1
    have hi' := Nat.coprime_mul_iff_right.mpr ⟨hqcop hi hq,
      hcop i hi t ht hnt⟩
    have hj' := Nat.coprime_mul_iff_right.mpr ⟨hqcop hj hq,
      hcop j hj u hu hnu⟩
    have hi₀ : 0 < i := (hprime i hi).pos
    have hj₀ : 0 < j := (hprime j hj).pos
    have h := hP q t u i j K H 0 M hq' ht' hu' hi₀ hj₀ (((hprime i hi).coprime_iff_not_dvd.mpr (fun hd => hne (((Nat.dvd_prime (hprime j hj)).mp hd).resolve_left (hprime i hi).ne_one))))
      htu hi' hj' he le_rfl (by exact_mod_cast hM) (by rw [zero_add]; exact_mod_cast hK)
    rw [← joint_poisson_split]
    simp only [sub_zero] at h
    refine h.trans ?_
    have hd := le_bulkModulus hq ht hu
    unfold E
    gcongr
  · unfold E
    ring


end

end ChenTriangle

end PartDispThirdPoisson

section PartDispTruncate

open Finset SwitchSqrt TwinSwitch.RChenETwo TwinSwitch.RChenDisp
open scoped Classical ComplexConjugate

namespace ChenSwitch

noncomputable section

def freqTop (L : ℕ) : ℕ := 2^(Nat.log 2 L+1)

def cutoffWeight (H : ℕ) (h : ℤ) : ℂ := (freqCutoff ((h:ℝ)/H):ℂ)

lemma freqTop_bounds {L : ℕ} (hL : 0 < L) : L < freqTop L ∧ freqTop L ≤ 2*L := by
  exact ⟨Nat.lt_pow_succ_log_self (by decide) L, by
    unfold freqTop
    rw [pow_succ,mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hL.ne')⟩

lemma cutoffWeight_one {H : ℕ} (hH : 0 < H) {h : ℤ} (hh : h ∈ freqs H) :
    cutoffWeight H h = 1 := by
  have hb := mem_Icc.mp (mem_erase.mp hh).2
  have hp : (0:ℝ)<H := by exact_mod_cast hH
  have hr : |(h:ℝ)| ≤ H := abs_le.mpr
    ⟨by exact_mod_cast hb.1,by exact_mod_cast hb.2⟩
  unfold cutoffWeight
  rw [freqCutoff_eq_one (by rwa [abs_div,abs_of_pos hp,div_le_one hp]),Complex.ofReal_one]

lemma cutoffWeight_norm_le (H : ℕ) (h : ℤ) : ‖cutoffWeight H h‖ ≤ 1 := by
  rw [cutoffWeight,Complex.norm_real,Real.norm_eq_abs]
  exact abs_freqCutoff_le_one _

lemma freqs_subset {H K : ℕ} (hHK : H ≤ K) : freqs H ⊆ freqs K := by
  intro h hh
  obtain ⟨hn,hmem⟩ := mem_erase.mp hh
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hmem
  exact mem_erase.mpr ⟨hn,mem_Icc.mpr ⟨by omega,by omega⟩⟩

lemma freq_abs_gt {H : ℕ} {h : ℤ} (hn : h ≠ 0) (hh : h ∉ freqs H) :
    (H:ℝ) < |(h:ℝ)| := by
  by_contra! hg
  obtain ⟨hlo,hhi⟩ := abs_le.mp hg
  exact hh (mem_erase.mpr ⟨hn,mem_Icc.mpr ⟨by exact_mod_cast hlo,by exact_mod_cast hhi⟩⟩)

/-- Between the hard and soft cutoffs there are at most (4H) points, all
with Fourier argument at least (HM/d). -/
theorem cutJointNZ_replace (P : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {H M q t u i j : ℕ}, 0 < H → 0 < M → 0 < q → 0 < t → 0 < u →
      ‖cutJointNZ M (freqs (2*H)) (cutoffWeight H) q t u i j - jointNZ M H q t u i j‖ ≤
        C/(M:ℝ) * (((q:ℝ)*t*u)/((H:ℝ)*M))^P := by
  obtain ⟨C,hC,hdec⟩ := bumpHat_decay (P+1)
  refine ⟨4*C,by positivity,?_⟩
  intro H M q t u i j hH hM hq ht hu
  let d : ℝ := (q:ℝ)*t*u
  have hd : 0 < d := by dsimp [d]; positivity
  have hM' : 0 < (M:ℝ) := by positivity
  have hH' : 0 < (H:ℝ) := by positivity
  let F (h : ℤ) := cutoffWeight H h * bumpHat ((h:ℝ)*M/d) / (d:ℂ) * jointPhase q t u i j h
  have hF : jointNZ M H q t u i j = ∑ h ∈ freqs H,F h := by
    rw [← cutJointNZ_one]
    refine sum_congr rfl fun h hh => ?_
    simp only [F,cutoffWeight_one hH hh,d,Complex.ofReal_mul,Complex.ofReal_natCast]
  have hmem := freqs_subset (show H ≤ 2*H by omega)
  have hbig : cutJointNZ M (freqs (2*H)) (cutoffWeight H) q t u i j =
      ∑ h ∈ freqs (2*H), F h := by
    simp [cutJointNZ,F,d]
  rw [hF,hbig,← sum_sdiff_eq_sub hmem]
  have hCard' : (((freqs (2*H) \ freqs H).card : ℕ) : ℝ) ≤ 4*H := by
    have hh := card_le_card ((sdiff_subset : freqs (2*H) \ freqs H ⊆ freqs (2*H)))
    have hz : (0:ℤ) ∈ Icc (-((2*H:ℕ):ℤ)) ((2*H:ℕ):ℤ) := by simp
    have hb : (freqs (2*H)).card = 4*H := by
      rw [freqs,card_erase_of_mem hz,Int.card_Icc]
      push_cast
      omega
    exact_mod_cast (hh.trans_eq hb)
  have hFle (h : ℤ) (hh : h ∈ freqs (2*H) \ freqs H) :
      ‖F h‖ ≤ C/(d*(H*M/d)^(P+1)) := by
    have hn := (mem_erase.mp (mem_sdiff.mp hh).1).1
    have hlow := freq_abs_gt hn (mem_sdiff.mp hh).2
    have hArg : H*M/d ≤ 1+|(h:ℝ)*M/d| := by
      rw [abs_div,abs_mul,abs_of_pos hM',abs_of_pos hd]
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hlow.le hM'.le) hd.le).trans
        (le_add_of_nonneg_left zero_le_one)
    have hphase : ‖jointPhase q t u i j h‖ = 1 := by
      simp [jointPhase,phaseInv,norm_eC]
    have hbound := hdec ((h:ℝ)*M/d)
    have hB : ‖bumpHat ((h:ℝ)*M/d)‖ ≤ C/(H*M/d)^(P+1) :=
      hbound.trans (div_le_div_of_nonneg_left hC.le (by positivity)
        (pow_le_pow_left₀ (by positivity) hArg _))
    unfold F
    rw [norm_mul,hphase,mul_one,norm_div,Complex.norm_real,Real.norm_of_nonneg hd.le,norm_mul]
    rw [show C/(d*(H*M/d)^(P+1)) = (C/(H*M/d)^(P+1))/d by ring]
    exact div_le_div_of_nonneg_right
      (by simpa only [one_mul] using
        mul_le_mul (cutoffWeight_norm_le _ _) hB (norm_nonneg _) (by norm_num)) hd.le
  calc
    _ ≤ ∑ h ∈ freqs (2*H) \ freqs H, ‖F h‖ := norm_sum_le _ _
    _ ≤ ∑ _h ∈ freqs (2*H) \ freqs H, C/(d*(H*M/d)^(P+1)) := sum_le_sum hFle
    _ ≤ 4*H*(C/(d*(H*M/d)^(P+1))) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hCard' (by positivity)
    _ = _ := by
      rw [pow_succ]
      have hr : (H*M/d : ℝ)⁻¹ = d/(H*M) := inv_div _ _
      rw [div_eq_mul_inv, mul_inv_rev, mul_inv_rev, ← inv_pow, hr]
      change 4*(H:ℝ)*(C*((d/((H:ℝ)*M))*(d/((H:ℝ)*M))^P*d⁻¹)) =
        4*C/(M:ℝ)*(d/((H:ℝ)*M))^P
      field_simp

end
end ChenSwitch

end PartDispTruncate

section PartDispFreqPartition

open Finset SwitchSqrt TwinSwitch.RChenETwo
open scoped Classical

namespace ChenSwitch

noncomputable section

lemma cutoffWeight_eq_sum (j : ℕ) {h : ℤ} (hn : h ≠ 0) :
    cutoffWeight (2^j) h = ∑ k ∈ range (j+1), freqCut (2^k) h := by
  have hr : (1:ℝ) ≤ |(h:ℝ)| := by
    have h₁ : 1 ≤ |h| := by by_contra! hv; obtain ⟨hl,hh⟩ := abs_lt.mp hv; exact hn (by omega)
    exact_mod_cast h₁
  simp only [cutoffWeight,freqCut,Nat.cast_pow,Nat.cast_ofNat,← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (sum_dyadPhi j hr).symm

lemma wordRaw_cutoff_sum (I : Finset ℕ) (M N Q R S : ℕ) (ρ σ : ℕ → ℂ) (j : ℕ) :
    wordRaw I M N Q R S ρ σ (freqs (2*(2^j))) (cutoffWeight (2^j)) =
      ∑ k ∈ range (j+1), wordRaw I M N Q R S ρ σ (freqs (2*(2^k))) (freqCut (2^k)) := by
  simp only [wordRaw]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  by_cases hb : a.b.Coprime a.c
  · rw [ite_eq_left hb]
    simp only [ite_eq_left hb, ← mul_sum]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl
    intro s hs
    by_cases hc : s.Coprime a.c
    · rw [ite_eq_left hc]
      simp only [ite_eq_left hc, ← mul_sum]
      congr 1
      have he (k : ℕ) (hk : k ∈ range (j+1)) :
          ∑ h ∈ freqs (2*(2^k)), freqCut (2^k) h * poissonCell M a s h *
              phaseInv (a.b*s) a.c (2*h*a.f) =
            ∑ h ∈ freqs (2*(2^j)), freqCut (2^k) h * poissonCell M a s h *
              phaseInv (a.b*s) a.c (2*h*a.f) := by
        apply sum_subset (freqs_subset (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
          (Nat.le_of_lt_succ (mem_range.mp hk)))))
        intro h hh hn
        have h' := freq_abs_gt (mem_erase.mp hh).1 hn
        have hp : (0:ℝ) < (2^k : ℕ) := by positivity
        have hh' : (2:ℝ) ≤ |(h:ℝ)/(2^k:ℕ)| := by
          rw [abs_div,abs_of_pos hp]
          apply (le_div_iff₀ hp).mpr
          exact_mod_cast h'.le
        exact mul_eq_zero_of_left (mul_eq_zero_of_left (congrArg Complex.ofReal (dyadPhi_zero_large hh')) _) _
      rw [sum_congr rfl he] 
      rw [sum_comm]
      apply sum_congr rfl
      intro h hh
      rw [cutoffWeight_eq_sum j (mem_erase.mp hh).1]
      simp only [sum_mul]
    · simp only [ite_eq_right hc,sum_const_zero]
  · simp only [ite_eq_right hb,sum_const_zero]

end
end ChenSwitch

end PartDispFreqPartition
