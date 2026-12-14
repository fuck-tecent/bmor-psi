import Mathlib
import Main
import Conjectures.Goldbach.Ogp03AmplitudeWindow

/-!
SPDX-License-Identifier: Apache-2.0
The amplitude is measured at X in both orientations. Use the natural
estimate before interval conversion and keep the shorter positive range
for a negative shift. Adapted from Goldbach-Proofs, Ogp03PrefixOne.
-/

open Finset Filter Ogp Ogp.Amp
open scoped Classical

set_option maxHeartbeats 600000 in
theorem Conjectures.Goldbach.Ogp03AmplitudePrefix : (by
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
    let H := X
    let S := Finset.Icc 1 ⌊X⌋₊
    (q : ℝ)/H * ‖∑ n ∈ S.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h), f n * g ((n : ℤ)+h).toNat‖ ≤ C*(1+Real.log L)^R * Real.exp (-W f g-W g f)) := by
  classical
  intro B D K δ ε hd hk hd0 hd1 he he' θ κ c hk0 hku hc _
  have hkd := (lt_min_iff.mp hku).1
  have hke := (lt_min_iff.mp (lt_min_iff.mp hku).2).1
  have hgap : 0 < 1/2-κ/4-θ := by unfold θ; linarith
  obtain ⟨R,C,hC,hest⟩ := natural hd hk hd0 hd1 hk0 hkd hc hgap
  obtain ⟨N,hn⟩ := eventually_atTop.mp (hest.and (polylog_small (K:=K) (D:=D)))
  refine ⟨R,2*C,N,by positivity,?_⟩
  intro X h b q f g hx hf hg hf1 hg1 L hh hb hq hq' M band W H S
  let z : Params := ⟨X,δ,θ,κ,c⟩
  have hW (u v : ℕ → ℂ) : W u v = Ogp.Amp.W z u v := (W_eq z u v).symm
  rw [hW f g,hW g f]
  change (q:ℝ)/X * ‖corr (Icc 1 ⌊X⌋₊) h b q f g‖ ≤ 2*C * (1+z.U)^R * target z f g
  obtain ⟨hnat,hx1,hl,h4,hs⟩ := hn X hx
  change Estimate D K C R z at hnat
  have hx0 := zero_lt_one.trans_le hx1
  have hdx : X/L^D ≤ X :=
    div_le_self hx0.le (Real.one_le_rpow hl hd.le)
  have hflo := Nat.floor_le hx0.le
  have hfhi := Nat.lt_floor_add_one X
  have hlen : ((1+⌊X⌋₊:ℕ):ℝ) ≤ 3*X := by push_cast; linarith
  obtain ⟨hh1,hsgn⟩ := sign_split hh
  have hm' : (h.natAbs:ℝ) ≤ L^K := by rw [shift_cast]; exact hb
  have hmax : (⌊X⌋₊:ℝ) ≤ 2*X := by linarith
  have ht : X/L^D/2 ≤ (⌊X⌋₊:ℝ) := by linarith
  rcases hsgn with hpos|hneg
  · have heq : Icc 1 ⌊X⌋₊ = Ico 1 (1+⌊X⌋₊) := by
      ext n
      simp only [mem_Icc,mem_Ico]
      omega
    rw [hpos,corr_plus _ _ _ _ _ _ hh1,heq]
    exact normalize (z:=z) hl hC hx0 hq hmax (hnat 1 ⌊X⌋₊ h.natAbs q b f g le_rfl hlen ht
      hh1 hm' hq hq' hf hg hf1 hg1)
  · let T := ⌊X⌋₊-h.natAbs
    have hw : ∀ n : ℕ, n ∈ Ico 1 (1+T) ↔ 0 < n ∧ n+h.natAbs ∈ Icc 1 ⌊X⌋₊ := by
      intro n
      simp only [T,mem_Ico,mem_Icc]
      omega
    have hl' : T ≤ ⌊X⌋₊ := Nat.sub_le _ _
    have ht' : X/L^D/2 ≤ (T:ℝ) := by
      have hs' : L^K * 4 ≤ X := hs
      have hsmall : h.natAbs ≤ ⌊X⌋₊ := Nat.le_floor (by linarith)
      unfold T
      rw [Nat.cast_sub hsmall]
      linarith
    have hmax' := (Nat.cast_le.mpr hl').trans hmax
    have hlen' := (Nat.cast_le.mpr (Nat.add_le_add_left hl' 1)).trans hlen
    rw [hneg,corr_minus _ _ _ _ _ _ _ hw]
    rw [target_symm z f g]
    exact normalize (z:=z) hl hC hx0 hq hmax' (hnat 1 T h.natAbs q (b-h.natAbs) g f le_rfl hlen' ht'
      hh1 hm' hq hq' hg hf hg1 hf1)
