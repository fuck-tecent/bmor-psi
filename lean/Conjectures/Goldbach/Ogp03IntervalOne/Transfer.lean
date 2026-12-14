import Mathlib
import Conjectures.Goldbach.Ogp03IntervalOne.Endpoint
import Conjectures.Goldbach.Ogp03IntervalOne.Signed

open Finset Filter Topology ChowlaPoolTypeI
open scoped Classical
noncomputable section
namespace Ogp

lemma shift_cast {h : ℤ} : (h.natAbs:ℝ) = |(h:ℝ)| := by
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]

theorem interval {both : Bool} {r D K δ ε : ℝ} (hr : 1/2 ≤ r) (rate : Rate both r)
    (hd : 0 < D) (hk : 0 < K) (hd0 : 0 < δ) (hd1 : δ < 1)
    (he : 0 < ε) (he' : ε < 1/2) :
    ∃ C X₀ : ℝ, 0 < C ∧ ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (f g : ℕ → ℂ),
    X₀ ≤ X → Raw f → Raw g → f 1 = 1 → g 1 = 1 →
    let L := Real.log X
    1 ≤ |h| → (|h| : ℝ) ≤ L^K → 1 ≤ q → (q : ℝ) ≤ L^K →
    requireAt both (Large L δ f) (Large L δ g) →
    ∀ a H : ℝ, X ≤ a → a+H ≤ 2*X → X/L^D ≤ H →
    ∀ S : Finset ℕ, (∀ n : ℕ, (a < n ∧ (n : ℝ) < a+H) → n ∈ S) →
    (∀ n ∈ S, a ≤ n ∧ (n : ℝ) ≤ a+H) →
    (q : ℝ)/H * ‖corr S h b q f g‖ ≤ C * L^(-r+ε) := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((nat_estimate hr rate hd hk hd0 hd1 he he').and
    (polylog_small (K:=K) (D:=D)))
  refine ⟨10,N,by norm_num,?_⟩
  intro X h b q f g hx hf hg hf1 hg1 L hh hb hq hq' hm a H ha hend hH S hsi hso
  obtain ⟨hnat,hx1,hl,h4,hs⟩ := hn X hx
  have h4' : 4 ≤ H := h4.trans hH
  have hp : 0 < H := by linarith
  obtain ⟨d,T,rfl,hda,hdt,ht,hT⟩ := interval_eq (hx1.trans ha) h4' S hsi hso
  have ht' : X/L^D/2 ≤ T := (div_le_div_of_nonneg_right hH (by norm_num : (0:ℝ) ≤ 2)).trans ht
  have hcap : ((d+T:ℕ):ℝ) ≤ 3*X := by linarith
  obtain ⟨hh1,hsgn⟩ := sign_split hh
  have hsmall : (h.natAbs:ℝ) ≤ L^K := by rw [shift_cast];exact hb
  have hd1 : 1 ≤ d := Nat.one_le_cast.mp (hx1.trans (ha.trans hda))
  refine pay_final (r:=r) (ε:=ε) (X:=X) hp hq hT hx1 ?_
  rcases hsgn with hpos|hneg
  · rw [hpos,corr_plus _ _ _ _ _ _ hh1]
    exact hnat d T h.natAbs q b f g hd1 hcap ht' hh1 hsmall hq hq' hf hg hf1 hg1 hm
  · have hd' : h.natAbs < d := by
      have hs' : L^K * 4 ≤ X := hs
      exact Nat.cast_lt.mp (show (h.natAbs:ℝ) < d by linarith)
    let a' := d-h.natAbs
    have hw : ∀ n : ℕ, n ∈ Ico a' (a'+T) ↔ 0 < n ∧ n+h.natAbs ∈ Ico d (d+T) := by
      intro n
      simp only [mem_Ico,a']
      omega
    have ha' : 1 ≤ a' := by unfold a'; omega
    have hcap' : ((a'+T:ℕ):ℝ) ≤ 3*X :=
      (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.sub_le _ _) _)).trans hcap
    rw [hneg,corr_minus _ _ _ _ _ _ _ hw]
    exact hnat a' T h.natAbs q (b-h.natAbs) g f ha' hcap' ht' hh1 hsmall hq hq'
      hg hf hg1 hf1 hm.swap

end Ogp
end
