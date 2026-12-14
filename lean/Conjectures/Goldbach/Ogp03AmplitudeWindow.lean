import Mathlib
import Main
import Conjectures.Goldbach.Ogp03AmplitudeWindow.Natural
import Conjectures.Goldbach.Ogp03IntervalOne.Transfer

/-!
SPDX-License-Identifier: Apache-2.0
Use the positive-shift estimate in either orientation. The amplitude is
symmetric, so the same estimate applies after interchanging the inputs.
Interval conversion adapted from Goldbach-Proofs, Ogp03IntervalOne.Transfer.
-/

open Finset Filter Ogp Ogp.Amp
open scoped Classical

set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.Ogp03AmplitudeWindow : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    ∀ D K δ ε : ℝ, 0 < D → 0 < K → 0 < δ → δ < 1 → 0 < ε → ε < 1/2 →
    let θ := 1/2-ε/8
    ∀ κ c : ℝ, 0 < κ → κ < min δ (min (ε/16) ((1-2*θ)/3)) → 2 ≤ c →
    1/2-ε/2 < (θ-κ)*Real.log c/Real.log (8*c) →
    ∃ R : ℕ, ∃ C X₀ : ℝ, 0 < C ∧ ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (f g : ℕ → ℂ),
    X₀ ≤ X → B f → B g → f 1 = 1 → g 1 = 1 →
    let L := Real.log X
    1 ≤ |h| → (|h| : ℝ) ≤ L^K → 1 ≤ q → (q : ℝ) ≤ L^K →
    let M := fun F : ℕ → ℂ => ∀ p : ℕ, Nat.Prime p → Real.exp (L^(1-δ)) < (p : ℝ) → F p = -1
    let band := fun p : ℕ => ∃ i : ℕ, let w := (8*c)^i * L^κ; c*w ≤ L^θ ∧ Real.exp w < (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (c*w)
    let W := fun (a b : ℕ → ℂ) => ∑ p ∈ (Finset.Icc 2 ⌊X⌋₊).filter Nat.Prime, (1-‖a p‖+(if M b ∧ band p then ‖a p‖ else 0))/p
    ∀ a H : ℝ, X ≤ a → a+H ≤ 2*X → X/L^D ≤ H →
    ∀ S : Finset ℕ, (∀ n : ℕ, (a < n ∧ (n : ℝ) < a+H) → n ∈ S) → (∀ n ∈ S, a ≤ n ∧ (n : ℝ) ≤ a+H) →
    (q : ℝ)/H * ‖∑ n ∈ S.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h), f n * g ((n : ℤ)+h).toNat‖ ≤ C*(1+Real.log L)^R * Real.exp (-W f g-W g f)) := by
  classical
  intro B D K δ ε hd hk hd0 hd1 he he' θ κ c hk0 hku hc _
  have hkd := (lt_min_iff.mp hku).1
  have hke := (lt_min_iff.mp (lt_min_iff.mp hku).2).1
  have hgap : 0 < 1/2-κ/4-θ := by unfold θ; linarith
  obtain ⟨R,C,hC,hest⟩ := natural hd hk hd0 hd1 hk0 hkd hc hgap
  obtain ⟨N,hn⟩ := eventually_atTop.mp (hest.and (polylog_small (K:=K) (D:=D)))
  refine ⟨R,2*C,N,by positivity,?_⟩
  intro X h b q f g hx hf hg hf1 hg1 L hh hb hq hq' M band W a H ha hend hH S hsi hso
  let z : Params := ⟨X,δ,θ,κ,c⟩
  have hW (u v : ℕ → ℂ) : W u v = Ogp.Amp.W z u v := (W_eq z u v).symm
  rw [hW f g,hW g f]
  change (q:ℝ)/H * ‖corr S h b q f g‖ ≤ 2*C * (1+z.U)^R * target z f g
  obtain ⟨hnat,hx1,hl,h4,hs⟩ := hn X hx
  have h4' : 4 ≤ H := h4.trans hH
  have hp : 0 < H := by linarith
  obtain ⟨d,T,rfl,hda,hdt,ht,hT⟩ := interval_eq (hx1.trans ha) h4' S hsi hso
  have ht' : X/L^D/2 ≤ T := (div_le_div_of_nonneg_right hH (by norm_num : (0:ℝ) ≤ 2)).trans ht
  have hcap : ((d+T:ℕ):ℝ) ≤ 3*X := by linarith
  obtain ⟨hh1,hsgn⟩ := sign_split hh
  have hsmall : (h.natAbs:ℝ) ≤ L^K := by rw [shift_cast];exact hb
  have hd1 : 1 ≤ d := Nat.one_le_cast.mp (hx1.trans (ha.trans hda))
  change Estimate D K C R z at hnat
  rcases hsgn with hpos|hneg
  · rw [hpos,corr_plus _ _ _ _ _ _ hh1]
    exact normalize (z:=z) hl hC hp hq hT (hnat d T h.natAbs q b f g hd1 hcap ht' hh1 hsmall hq hq' hf hg hf1 hg1)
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
    rw [target_symm z f g]
    exact normalize (z:=z) hl hC hp hq hT (hnat a' T h.natAbs q (b-h.natAbs) g f ha' hcap' ht' hh1 hsmall hq hq'
      hg hf hg1 hf1)
