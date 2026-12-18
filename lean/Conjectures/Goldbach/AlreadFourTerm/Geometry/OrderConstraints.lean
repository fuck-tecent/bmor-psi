import Conjectures.Goldbach.AlreadFourTerm.Geometry.LocalHeightData
import Conjectures.Goldbach.AlpogeResearchOcticBoundary.OPBase

/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 Lean4 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M99644 · DirectionalValuations.OrderReductionHypotheses2 -/
section
noncomputable section
namespace Arithmetic.LevelSeven
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
open Classical
namespace w823902
theorem w295601 {x y: Γ} (hx: x ≠ 0) (hy: y ≠ 0): primrecSucc (x*y) = primrecSucc x+primrecSucc y := by
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.mp hx
  obtain ⟨b, rfl⟩ := WithZero.ne_zero_iff_exists.mp hy
  rw [← WithZero.coe_mul]
  simp only [primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe, toAdd_mul, ofLex_add,
    Prod.snd_add, neg_add]
section
variable {F: Type} [Field F] {w: Valuation F Γ}
theorem w775305 {t: F} (ht: Odd (primrecSucc (w t))) (a b: F) :
    w (a^2+t*b^2) = max (w a^2) (w t*w b^2) := by
  have hL32: w t ≠ 0 := by
    intro h; rw [h] at ht; simp [primrecSucc] at ht
  by_cases ha: a = 0
  · subst ha; simp
  by_cases hb: b = 0
  · subst hb; simp
  have ha' : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  have hb' : w b ≠ 0 := (Valuation.ne_zero_iff w).mpr hb
  rw [Valuation.map_add_of_distinct_val, map_pow, map_mul, map_pow]
  rw [map_pow, map_mul, map_pow]
  intro h
  have h2 := congrArg primrecSucc h
  rw [pow_two, pow_two, w295601 ha' ha', w295601 hL32 (mul_ne_zero hb' hb'), w295601 hb' hb'] at h2
  obtain ⟨k, hk⟩ := ht
  omega
theorem v817012 {x y x' y' : F} (h: w x ≤ w y) (h' : w x' ≤ w y'): w (x*x') ≤ w (y*y') := by
  rw [map_mul, map_mul]; exact mul_le_mul' h h'
theorem w858843 {x y x' y' : F} (h: w x ≤ w y) (hx: x' = x) (hy: y = y'): w x' ≤ w y' := by
  subst hx hy; exact h
theorem w885592 {x y: F} (h: w (x^2) ≤ w (y^2)): w x ≤ w y := by
  rw [map_pow, map_pow] at h
  exact le_of_pow_le_pow_left₀ two_ne_zero zero_le h
theorem w038404 {x y: F} (h: w x ≤ w y): w (x^2) ≤ w (y^2) := by
  rw [map_pow, map_pow]; exact pow_le_pow_left' h 2
theorem v707039 {x y r: F} (hx: w x ≤ w r) (hy: w y ≤ w r): w (x+y) ≤ w r :=
  Valuation.map_add_le w hx hy
def w943200 (w: Valuation F Γ) (r T: F): Prop := w (T^2) ≤ w (2*r^2)
theorem w943200.add {r x y: F} (hx: w943200 w r x) (hy: w943200 w r y): w943200 w r (x+y) := by
  unfold w943200 at *
  rw [map_pow] at *
  rcases le_total (w x) (w y) with h | h
  · exact (pow_le_pow_left' (Valuation.map_add_le w h le_rfl) 2).trans hy
  · exact (pow_le_pow_left' (Valuation.map_add_le w le_rfl h) 2).trans hx
theorem w943200.existsCharZeroIsAlgClosed {r x: F} (hx: w943200 w r x): w943200 w r (-x) := by
  unfold w943200 at *; rwa [neg_sq]
theorem w943200.intermediateFieldGt {r x y: F} (hx: w943200 w r x) (hy: w943200 w r y): w943200 w r (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.existsCharZeroIsAlgClosed
theorem w943200.aevalIff {r: F}: w943200 w r 0 := by
  unfold w943200; simp
theorem w943200.congr {r x y: F} (hx: w943200 w r x) (h: x = y): w943200 w r y := h ▸ hx
end
end w823902
namespace w823902
section
variable {F: Type} [Field F] (w: Valuation F Γ) (δ: F → F)
structure v724991: Prop where
  two: (2: F) ≠ 0
  small: w 2 < 1
  add: ∀ x y, w (δ (x+y) - δ x - δ y) ≤ w 2*max (w x) (w y)
  mul: ∀ x y, w (δ (x*y) - x*δ y - y*δ x) ≤ w 2*(w x*w y)
  prime: w (δ 2 - 2) ≤ w 2*w 2
variable (t: F)
def X (g A B C: F): F := (δ g - 2*A*δ A - 2*t*B*δ B - B^2*δ t) / 2 - C - δ C
def Q (g A B C: F): F := A^2*t*B^2+X δ t g A B C^2
def w070497 (r g A B C: F): Prop :=
  g = A^2+t*B^2+2*C ∧ w (A^2) ≤ w r ∧ w (t*B^2) ≤ w r ∧ w C ≤ w r
variable {w δ t}
theorem v724991.v847862 (H: v724991 w δ): w 2 ≤ w 1 := by rw [map_one]; exact H.small.le
theorem v724991.w542240 (H: v724991 w δ) {x y: F} (h: w x ≤ w y): w (2*x) ≤ w y := by
  rw [map_mul]; exact (mul_le_mul' H.v847862 h).trans (by rw [map_one, one_mul])
theorem v724991.w755921 (H: v724991 w δ) {x y: F} (h: w x ≤ w (2*y)): w (x / 2) ≤ w y := by
  have h2: 0 < w 2 := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff w).mpr H.two
  rw [Valuation.map_div, div_le_iff₀ h2]; rw [map_mul] at h; rwa [mul_comm]
theorem v724991.w717726 (H: v724991 w δ) (x y: F): w (δ (x*y) - x*δ y - y*δ x) ≤ w (2*(x*y)) := by
  rw [map_mul, map_mul]; exact H.mul x y
theorem v724991.w854144 (H: v724991 w δ) (x: F): w (δ (x^2) - 2*x*δ x) ≤ w (2*x^2) := by
  have := H.w717726 x x
  rw [← pow_two] at this
  convert this using 2; ring
theorem v724991.v663444 (H: v724991 w δ) {x y r: F} (hx: w x ≤ w r) (hy: w y ≤ w r) :
    w (δ (x+y) - δ x - δ y) ≤ w (2*r) := by
  rw [map_mul]; exact (H.add x y).trans (mul_le_mul' le_rfl (max_le hx hy))
theorem v724991.w188036 (H: v724991 w δ): w (δ 2 - 2) ≤ w (2*2) := by
  rw [map_mul]; exact H.prime
theorem v724991.w610292 (H: v724991 w δ) {r g A B C: F} (hd: w070497 w t r g A B C) :
    w (X δ t g A B C) ≤ w r := by
  obtain ⟨rfl, hA, hB, hC⟩ := hd
  have h2C: w (2*C) ≤ w r := H.w542240 hC
  have hAB: w (A^2+t*B^2) ≤ w r := v707039 hA hB
  have e: X δ t (A^2+t*B^2+2*C) A B C =
      (δ (A^2+t*B^2+2*C) - δ (A^2+t*B^2) - δ (2*C)) / 2 +
      (δ (A^2+t*B^2) - δ (A^2) - δ (t*B^2)) / 2 +
      (δ (A^2) - 2*A*δ A) / 2+(δ (t*B^2) - t*δ (B^2) - B^2*δ t) / 2 +
      t*(δ (B^2) - 2*B*δ B) / 2+(δ (2*C) - 2*δ C - C*δ 2) / 2 +
      C*(δ 2 - 2) / 2 := by
    unfold X; field_simp [H.two]; ring
  rw [e]
  refine v707039 (v707039 (v707039 (v707039 (v707039 (v707039 ?_ ?_) ?_) ?_) ?_) ?_) ?_
  · exact H.w755921 (H.v663444 hAB h2C)
  · exact H.w755921 (H.v663444 hA hB)
  · exact H.w755921 ((H.w854144 A).trans (v817012 le_rfl hA))
  · exact H.w755921 ((H.w717726 t (B^2)).trans (v817012 le_rfl hB))
  · exact H.w755921 ((v817012 (le_refl (w t)) (H.w854144 B)).trans (w858843 (v817012 le_rfl hB) (by ring) rfl))
  · exact H.w755921 ((H.w717726 2 C).trans (v817012 le_rfl h2C))
  · exact H.w755921 ((v817012 (le_refl (w C)) H.w188036).trans (w858843 (v817012 le_rfl h2C) (by ring) rfl))
end
end w823902
namespace w823902
section
variable {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F} {t: F}
theorem v724991.w022029 (H: v724991 w δ) {x r: F} (h: w (x^2) ≤ w (r^2)): w943200 w r (2*x) := by
  have := v817012 (le_refl (w 2)) (H.w542240 h)
  unfold w943200; exact w858843 this (by ring) rfl
theorem w218320 {x r: F} (h: w (x^2) ≤ w (2*r^2)): w943200 w r x := h
theorem v724991.w898074 (H: v724991 w δ) {k x y r: F} (h: w ((k*x*y)^2) ≤ w (r^2)) :
    w943200 w r (k*(δ (x*y) - x*δ y - y*δ x)) := by
  have h1 := w038404 (v817012 (le_refl (w k)) (H.w717726 x y))
  have h2 := H.w022029 h
  unfold w943200 at *; exact h1.trans (w858843 h2 (by ring) rfl)
theorem v724991.w072507 (H: v724991 w δ) {k x y r: F} (h: w ((k*x*y)^2) ≤ w (2*r^2)) :
    w943200 w r (k*(δ (x*y) - x*δ y - y*δ x) / 2) := by
  have h1 := v817012 (le_refl (w k)) (H.w717726 x y)
  have h2 := w038404 (H.w755921 (w858843 h1 rfl (show k*(2*(x*y)) = 2*(k*x*y) by ring)))
  unfold w943200; exact h2.trans h
theorem v724991.w092574 (H: v724991 w δ) {k x r: F} (h: w ((k*x^2)^2) ≤ w (2*r^2)) :
    w943200 w r (k*(δ (x^2) - 2*x*δ x) / 2) := by
  have h1 := v817012 (le_refl (w k)) (H.w854144 x)
  have h2 := w038404 (H.w755921 (w858843 h1 rfl (show k*(2*x^2) = 2*(k*x^2) by ring)))
  unfold w943200; exact h2.trans h
theorem v724991.w628856 (H: v724991 w δ) {k r: F} (h: w (k^2) ≤ w (r^2)) :
    w943200 w r (k*(δ 2 - 2) / 2) := by
  have h1 := v817012 (le_refl (w k)) H.w188036
  have h2 := w038404 (H.w755921 (w858843 h1 rfl (show k*(2*2) = 2*(2*k) by ring)))
  have h3 := H.w022029 h
  unfold w943200 at *; exact h2.trans h3
theorem v277216 (x y: F): ∃ s, w x ≤ w s ∧ w y ≤ w s ∧ (s = x ∨ s = y) := by
  rcases le_total (w x) (w y) with h | h
  · exact ⟨y, h, le_rfl, Or.inr rfl⟩
  · exact ⟨x, le_rfl, h, Or.inl rfl⟩
theorem v724991.w517930 (H: v724991 w δ) {k x y r: F} (hx: w ((k*x)^2) ≤ w (r^2))
    (hy: w ((k*y)^2) ≤ w (r^2)): w943200 w r (k*(δ (x+y) - δ x - δ y)) := by
  obtain ⟨s, hxs, w336925, hs⟩ := v277216 (w := w) x y
  have h1 := w038404 (v817012 (le_refl (w k)) (H.v663444 hxs w336925))
  have hL12: w ((k*s)^2) ≤ w (r^2) := by rcases hs with rfl | rfl <;> assumption
  have h2 := H.w022029 hL12
  unfold w943200 at *; exact h1.trans (w858843 h2 (by ring) rfl)
theorem v724991.w588856 (H: v724991 w δ) {k x y r: F} (hx: w ((k*x)^2) ≤ w (2*r^2))
    (hy: w ((k*y)^2) ≤ w (2*r^2)): w943200 w r (k*(δ (x+y) - δ x - δ y) / 2) := by
  obtain ⟨s, hxs, w336925, hs⟩ := v277216 (w := w) x y
  have h1 := v817012 (le_refl (w k)) (H.v663444 hxs w336925)
  have h2 := w038404 (H.w755921 (w858843 h1 rfl (show k*(2*s) = 2*(k*s) by ring)))
  have hL12: w ((k*s)^2) ≤ w (2*r^2) := by rcases hs with rfl | rfl <;> assumption
  unfold w943200; exact h2.trans hL12
theorem w943200.le (H: v724991 w δ) {r x: F} (h: w943200 w r x): w x ≤ w r :=
  w885592 (h.trans (H.w542240 le_rfl))
end
end w823902
namespace w823902
section
variable {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F} {t: F}
theorem v724991.drop (H: v724991 w δ) {x y: F} (h: w x ≤ w (2*y)): w x ≤ w y :=
  h.trans (H.w542240 le_rfl)
theorem v724991.v038025 (H: v724991 w δ) (ht: Odd (primrecSucc (w t))) {r A B α β D: F}
    (he: α^2+t*β^2 = 2*D - 2*(A*α) - 2*(t*B*β))
    (hA: w (A^2) ≤ w r) (hB: w (t*B^2) ≤ w r) (hD: w D ≤ w r) :
    w (α^2) ≤ w (2*r) ∧ w (t*β^2) ≤ w (2*r) := by
  have ho := w775305 ht α β
  have hα: w (α^2) ≤ w (α^2+t*β^2) := by rw [ho, map_pow]; exact le_max_left _ _
  have hβ: w (t*β^2) ≤ w (α^2+t*β^2) := by
    rw [ho, map_mul, map_pow]; exact le_max_right _ _
  suffices hS: w (α^2+t*β^2) ≤ w (2*r) from ⟨hα.trans hS, hβ.trans hS⟩
  have key: ∀ u, w (u^2) ≤ w (r*(α^2+t*β^2)) →
      w (α^2+t*β^2) ≤ w (2*u) → w (α^2+t*β^2) ≤ w (2*r) := by
    intro u hu h
    by_cases h0: w (α^2+t*β^2) = 0
    · rw [h0]; exact zero_le
    have h1 := (v817012 h h).trans (w858843 (v817012 (le_refl (w (2*2))) hu) (by ring)
      (show (2: F)*2*(r*(α^2+t*β^2)) = 2*2*r*(α^2+t*β^2) by ring))
    have hL33: w (α^2+t*β^2)*w (α^2+t*β^2) ≤
        w (2*2*r)*w (α^2+t*β^2) := by
      rw [← map_mul, ← map_mul]; exact h1
    exact (le_of_mul_le_mul_right hL33 (zero_lt_iff.mpr h0)).trans
      (w858843 (H.w542240 (le_refl (w (2*r)))) (by ring) rfl)
  have hle: w (α^2+t*β^2) ≤
      max (max (w (2*D)) (w (2*(A*α)))) (w (2*(t*B*β))) := by
    rw [he]; exact (Valuation.map_sub w _ _).trans (max_le_max (Valuation.map_sub w _ _) le_rfl)
  rcases le_max_iff.mp hle with h | h
  · rcases le_max_iff.mp h with h' | h'
    · exact h'.trans (v817012 le_rfl hD)
    · exact key (A*α) (w858843 (v817012 hA hα) (by ring) rfl) h'
  · exact key (t*B*β) (w858843 (v817012 hB hβ) (by ring) rfl) h
theorem v724991.v584265 [CharZero F] (H: v724991 w δ) (ht: Odd (primrecSucc (w t))) {r g A B C A' B' C' : F}
    (h1: w070497 w t r g A B C) (h2: w070497 w t r g A' B' C') :
    w (Q δ t g A' B' C' - Q δ t g A B C) ≤ w (2*r^2) := by
  obtain ⟨hg1, hA, hB, hC⟩ := h1
  have hL22: w070497 w t r g A B C := ⟨hg1, hA, hB, hC⟩
  obtain ⟨hg2, hA', hB', hC'⟩ := h2
  obtain ⟨α, rfl⟩ : ∃ α, A' = A+α := ⟨A' - A, by ring⟩
  obtain ⟨β, rfl⟩ : ∃ β, B' = B+β := ⟨B' - B, by ring⟩
  obtain ⟨D, rfl⟩ : ∃ D, C = C' + D := ⟨C - C', by ring⟩
  have hD: w D ≤ w r := by
    have e: D = (C' + D) - C' := by ring
    rw [e]; exact Valuation.map_sub_le w hC hC'
  have he: α^2+t*β^2 = 2*D - 2*(A*α) - 2*(t*B*β) := by
    linear_combination hg1 - hg2
  obtain ⟨hα, hβ⟩ := H.v038025 ht he hA hB hD
  have hL7: w ((A*α)^2) ≤ w (r^2) := H.drop (w858843 (v817012 hA hα) (by ring) (by ring))
  have hL5: w ((t*B*β)^2) ≤ w (r^2) := H.drop (w858843 (v817012 hB hβ) (by ring) (by ring))
  have hα2: w ((α^2)^2) ≤ w (2*r^2) :=
    H.drop (w858843 (w038404 hα) rfl (by ring))
  have hL13: w ((t*β^2)^2) ≤ w (2*r^2) :=
    H.drop (w858843 (w038404 hβ) rfl (by ring))
  have hU: w943200 w r (2*(A*α)+α^2) := (H.w022029 hL7).add hα2
  have hW: w943200 w r (t*(2*(B*β)+β^2)) :=
    ((H.w022029 hL5).add hL13).congr (by ring)
  have hL18: w (2*(A*α)+α^2) ≤ w (2*r) := v707039 (v817012 le_rfl (w885592 hL7)) hα
  have hL17: w (t*(2*(B*β)+β^2)) ≤ w (2*r) :=
    w858843 (v707039 (v817012 le_rfl (w885592 hL5)) hβ) (by ring) rfl
  have hδ: δ (2*D) = δ (2*(A*α)+α^2+t*(2*(B*β)+β^2)) :=
    congrArg δ (by linear_combination -he)
  have hX: w943200 w r (X δ t g (A+α) (B+β) C' - X δ t g A B (C' + D)) := by
    have e: X δ t g (A+α) (B+β) C' - X δ t g A B (C' + D) =
        A*α+t*B*β +
        -(A+α)*(δ (A+α) - δ A - δ α) +
        -(t*(B+β))*(δ (B+β) - δ B - δ β) +
        1*(δ (C' + D) - δ C' - δ D) +
        -1*(δ (2*D) - 2*δ D - D*δ 2) / 2 +
        -D*(δ 2 - 2) / 2 +
        1*(δ (2*(A*α)+α^2+t*(2*(B*β)+β^2)) - δ (2*(A*α)+α^2) -
          δ (t*(2*(B*β)+β^2))) / 2 +
        1*(δ (A*α) - A*δ α - α*δ A) +
        A*α*(δ 2 - 2) / 2 +
        1*(δ (2*(A*α)) - 2*δ (A*α) - A*α*δ 2) / 2 +
        1*(δ (2*(A*α)+α^2) - δ (2*(A*α)) - δ (α^2)) / 2 +
        1*(δ (α^2) - 2*α*δ α) / 2 +
        1*(δ (t*(2*(B*β)+β^2)) - t*δ (2*(B*β)+β^2) -
          (2*(B*β)+β^2)*δ t) / 2 +
        t*(δ (B*β) - B*δ β - β*δ B) +
        t*(B*β)*(δ 2 - 2) / 2 +
        t*(δ (2*(B*β)) - 2*δ (B*β) - B*β*δ 2) / 2 +
        t*(δ (2*(B*β)+β^2) - δ (2*(B*β)) - δ (β^2)) / 2 +
        t*(δ (β^2) - 2*β*δ β) / 2 := by
      unfold X; linear_combination (1 / 2: F)*hδ
    rw [e]
    repeat' refine w943200.add ?_ ?_
    · exact w218320 (w858843 (v817012 hA hα) (by ring) (by ring))
    · exact w218320 (w858843 (v817012 hB hβ) (by ring) (by ring))
    · exact H.w517930 (w858843 (v817012 hA' hA) (by ring) (by ring))
        (H.drop (w858843 (v817012 hA' hα) (by ring) (by ring)))
    · exact H.w517930 (w858843 (v817012 hB' hB) (by ring) (by ring))
        (H.drop (w858843 (v817012 hB' hβ) (by ring) (by ring)))
    · exact H.w517930 (w858843 (w038404 hC') (by ring) rfl) (w858843 (w038404 hD) (by ring) rfl)
    · exact H.w072507 (w858843 (H.w022029 (w038404 hD)) (by ring) rfl)
    · exact H.w628856 (w858843 (w038404 hD) (by ring) rfl)
    · exact H.w588856 (w858843 hU (by ring) rfl) (w858843 hW (by ring) rfl)
    · exact H.w898074 (w858843 hL7 (by ring) rfl)
    · exact H.w628856 hL7
    · exact H.w072507 (w858843 (H.w022029 hL7) (by ring) rfl)
    · exact H.w588856 (w858843 (H.w022029 hL7) (by ring) rfl) (w858843 hα2 (by ring) rfl)
    · exact H.w092574 (w858843 hα2 (by ring) rfl)
    · exact H.w072507 (w858843 hW (by ring) rfl)
    · exact H.w898074 (w858843 hL5 (by ring) rfl)
    · exact H.w628856 (w858843 hL5 (by ring) rfl)
    · exact H.w072507 (w858843 (H.w022029 hL5) (by ring) rfl)
    · exact H.w588856 (w858843 (H.w022029 hL5) (by ring) rfl) (w858843 hL13 (by ring) rfl)
    · exact H.w092574 (w858843 hL13 (by ring) rfl)
  have hX1 := H.w610292 hL22
  have e: Q δ t g (A+α) (B+β) C' - Q δ t g A B (C' + D) =
      A^2*(t*(2*(B*β)+β^2))+(2*(A*α)+α^2)*(t*B^2) +
      (2*(A*α)+α^2)*(t*(2*(B*β)+β^2)) +
      (X δ t g (A+α) (B+β) C' - X δ t g A B (C' + D))^2 +
      2*X δ t g A B (C' + D)*(X δ t g (A+α) (B+β) C' - X δ t g A B (C' + D)) := by
    unfold Q; ring
  rw [e]
  refine v707039 (v707039 (v707039 (v707039 ?_ ?_) ?_) hX) ?_
  · exact w858843 (v817012 hA hL17) rfl (by ring)
  · exact w858843 (v817012 hL18 hB) rfl (by ring)
  · exact H.drop (w858843 (v817012 hL18 hL17) rfl (by ring))
  · exact w858843 (v817012 (v817012 (le_refl (w 2)) hX1) (w943200.le H hX)) rfl (by ring)
end
end w823902
namespace w823902
section
variable {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F} {t: F}
theorem w070497.mono {s r g A B C: F} (h: w070497 w t s g A B C) (hs: w s ≤ w r): w070497 w t r g A B C :=
  ⟨h.1, h.2.1.trans hs, h.2.2.1.trans hs, h.2.2.2.trans hs⟩
theorem v724991.w128699 (H: v724991 w δ) {k x y r: F} (hx: w ((k*(x - y))^2) ≤ w (r^2))
    (hy: w ((k*y)^2) ≤ w (r^2)): w943200 w r (k*(δ x - δ (x - y) - δ y)) := by
  have := H.w517930 hx hy; rwa [sub_add_cancel] at this
theorem v724991.w339212 (H: v724991 w δ) {r g h a b c a' b' c' : F} (hg: w070497 w t r g a b c)
    (hh: w070497 w t r h a' b' c') :
    w070497 w t r (g+h) (a+a') (b+b') (c+c' - (a*a' + t*(b*b'))) := by
  obtain ⟨rfl, ha, hb, hc⟩ := hg
  obtain ⟨rfl, ha', hb', hc'⟩ := hh
  have hL2: w (a*a') ≤ w r := w885592 (w858843 (v817012 ha ha') (by ring) (by ring))
  have hL4: w (t*(b*b')) ≤ w r := w885592 (w858843 (v817012 hb hb') (by ring) (by ring))
  refine ⟨by ring, ?_, ?_, ?_⟩
  · exact w858843 (v707039 (v707039 ha ha') (H.w542240 hL2)) (by ring) rfl
  · exact w858843 (v707039 (v707039 hb hb') (H.w542240 hL4)) (by ring) rfl
  · exact Valuation.map_sub_le w (v707039 hc hc') (v707039 hL2 hL4)
theorem v724991.w919824 [CharZero F] (H: v724991 w δ) {r g h a b c a' b' c' : F} (hg: w070497 w t r g a b c)
    (hh: w070497 w t r h a' b' c') (hgr: w g ≤ w r) (hL6: w h ≤ w r) :
    w (Q δ t (g+h) (a+a') (b+b') (c+c' - (a*a' + t*(b*b'))) - Q δ t g a b c -
      Q δ t h a' b' c' - g*h - ((δ (g+h) - δ g - δ h) / 2)^2) ≤ w (2*r^2) := by
  have hs := H.w339212 hg hh
  have hL8 := H.w610292 hg
  have hL9 := H.w610292 hh
  have hE: w ((δ (g+h) - δ g - δ h) / 2) ≤ w r := H.w755921 (H.v663444 hgr hL6)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  have hCs := hs.2.2.2
  have hAs := hs.2.1
  have hBs := hs.2.2.1
  have hL2: w (a*a') ≤ w r := w885592 (w858843 (v817012 ha ha') (by ring) (by ring))
  have hL4: w (t*(b*b')) ≤ w r := w885592 (w858843 (v817012 hb hb') (by ring) (by ring))
  have hP: w (a*a' + t*(b*b')) ≤ w r := v707039 hL2 hL4
  set hL1 := X δ t (g+h) (a+a') (b+b') (c+c' - (a*a' + t*(b*b')))
  set hL0 := X δ t g a b c
  set w136728 := X δ t h a' b' c'
  have hL10: w943200 w r (hL1 - (hL0+w136728+((δ (g+h) - δ g - δ h) / 2)+(a*a' + t*(b*b')))) := by
    have e: hL1 - (hL0+w136728+((δ (g+h) - δ g - δ h) / 2)+(a*a' + t*(b*b'))) =
        -(a+a')*(δ (a+a') - δ a - δ a') +
        -(t*(b+b'))*(δ (b+b') - δ b - δ b') +
        -1*(δ (c+c') - δ c - δ c') +
        1*(δ (c+c') - δ (c+c' - (a*a' + t*(b*b'))) - δ (a*a' + t*(b*b'))) +
        1*(δ (a*a' + t*(b*b')) - δ (a*a') - δ (t*(b*b'))) +
        1*(δ (a*a') - a*δ a' - a' * δ a) +
        t*(δ (b*b') - b*δ b' - b' * δ b) +
        1*(δ (t*(b*b')) - t*δ (b*b') - b*b' * δ t) := by
      simp only [hL1, hL0, w136728, X]; ring
    rw [e]
    repeat' refine w943200.add ?_ ?_
    · exact H.w517930 (w858843 (v817012 hAs ha) (by ring) (by ring)) (w858843 (v817012 hAs ha') (by ring) (by ring))
    · exact H.w517930 (w858843 (v817012 hBs hb) (by ring) (by ring)) (w858843 (v817012 hBs hb') (by ring) (by ring))
    · exact H.w517930 (w858843 (w038404 hc) (by ring) rfl) (w858843 (w038404 hc') (by ring) rfl)
    · exact H.w128699 (w858843 (w038404 hCs) (by ring) rfl) (w858843 (w038404 hP) (by ring) rfl)
    · exact H.w517930 (w858843 (w038404 hL2) (by ring) rfl) (w858843 (w038404 hL4) (by ring) rfl)
    · exact H.w898074 (w858843 (w038404 hL2) (by ring) rfl)
    · exact H.w898074 (w858843 (w038404 hL4) (by ring) rfl)
    · exact H.w898074 (w858843 (w038404 hL4) (by ring) rfl)
  have hY: w (hL0+w136728+((δ (g+h) - δ g - δ h) / 2)+(a*a' + t*(b*b'))) ≤ w r := v707039
      (v707039 (v707039 hL8 hL9) hE) hP
  have hL11 := w943200.le H hL10
  have e0: Q δ t (g+h) (a+a') (b+b') (c+c' - (a*a' + t*(b*b'))) - Q δ t g a b c - Q δ
      t h a' b' c' -
      g*h - ((δ (g+h) - δ g - δ h) / 2)^2 = ((a+a')^2*t*(b+b')^2+hL1^2) - (a ^
          2*t*b^2+hL0^2) -
      (a' ^ 2*t*b' ^ 2+w136728^2) - g*h - ((δ (g+h) - δ g - δ h) / 2)^2 := rfl
  have e: ((a+a')^2*t*(b+b')^2+hL1^2) - (a^2*t*b^2+hL0^2) -
      (a' ^ 2*t*b' ^ 2+w136728^2) - g*h - ((δ (g+h) - δ g - δ h) / 2)^2 = (hL1 - (hL0+w136728 +
          ((δ (g+h) - δ g - δ h) / 2)+(a*a' + t*(b*b'))))^2 +
      2*((hL0+w136728+((δ (g+h) - δ g - δ h) / 2)+(a*a' + t*(b*b')))*(hL1 - (hL0+w136728 +
          ((δ (g+h) - δ g - δ h) / 2)+(a*a' + t*(b*b'))))) +
      2*(hL0*w136728+hL0*((δ (g+h) - δ g - δ h) / 2)+hL0*(a*a' + t*(b*b'))+w136728*((δ (g
          + h) - δ g - δ h) / 2)+w136728*(a*a' + t*(b*b'))+((δ (g+h) - δ g - δ h) / 2)*(a
          * a' + t*(b*b'))) +
      2*(t*a^2*(b*b')+t*(a*a')*b^2+3*((a*a')*(t*(b*b'))) +
        t*(a*a')*b' ^ 2+t*a' ^ 2*(b*b') - c*(a' ^ 2+t*b' ^ 2) -
        c' * (a^2+t*b^2) - 2*(c*c')) := by
    linear_combination (-h)*hg' + (-(a^2+t*b^2+2*c))*hh'
  rw [e0, e]
  have hL3: ∀ {x y: F}, w x ≤ w r → w y ≤ w r → w (x*y) ≤ w (r^2) :=
    fun hx hy => w858843 (v817012 hx hy) rfl (by ring)
  have hL23: w (a^2+t*b^2) ≤ w r := v707039 ha hb
  have hL24: w (a' ^ 2+t*b' ^ 2) ≤ w r := v707039 ha' hb'
  refine v707039 (v707039 (v707039 hL10 ?_) ?_) ?_
  · exact v817012 le_rfl (hL3 hY hL11)
  · refine v817012 le_rfl ?_
    refine v707039 (v707039 (v707039 (v707039 (v707039 ?_ ?_) ?_) ?_) ?_) ?_ <;> exact hL3 ‹_› ‹_›
  · refine v817012 le_rfl ?_
    have hL30: w (t*a^2*(b*b')) ≤ w (r^2) :=
      w885592 (w858843 (v817012 (v817012 ha ha) (v817012 hb hb')) (by ring) (by ring))
    have hL27: w (t*a' ^ 2*(b*b')) ≤ w (r^2) :=
      w885592 (w858843 (v817012 (v817012 ha' ha') (v817012 hb hb')) (by ring) (by ring))
    have hL31: w (t*(a*a')*b^2) ≤ w (r^2) := w858843 (hL3 hL2 hb) (by ring) rfl
    have hL25: w (t*(a*a')*b' ^ 2) ≤ w (r^2) := w858843 (hL3 hL2 hb') (by ring) rfl
    refine Valuation.map_sub_le w (Valuation.map_sub_le w (Valuation.map_sub_le w
      (v707039 (v707039 (v707039 (v707039 hL30 hL31) ?_) hL25) hL27) (hL3 hc hL24)) (hL3 hc' hL23)) ?_
    · have h3: w (3: F) ≤ w 1 := by
        rw [show (3: F) = 2+1 by norm_num]; exact v707039 H.v847862 le_rfl
      exact w858843 (v817012 h3 (hL3 hL2 hL4)) rfl (one_mul _)
    · exact H.w542240 (hL3 hc hc')
end
end w823902
namespace w823902
section
variable {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F} {t: F}
theorem v472926 {x y: F} (h: w x ≤ w y): w (-x) ≤ w y := by rwa [Valuation.map_neg]
theorem v724991.w121667 (H: v724991 w δ) {k x r: F} (h: w ((k*x^2)^2) ≤ w (r^2)) :
    w943200 w r (k*(δ (x^2) - 2*x*δ x)) := by
  have h1 := w038404 (v817012 (le_refl (w k)) (H.w854144 x))
  have h2 := H.w022029 h
  unfold w943200 at *; exact h1.trans (w858843 h2 (by ring) rfl)
theorem v724991.w434858 (H: v724991 w δ) {k r: F} (h: w (k^2) ≤ w (r^2)) :
    w943200 w r (k*(δ 2 - 2)) := by
  have h1 := w038404 (v817012 (le_refl (w k)) H.w188036)
  have h2 := H.w022029 h
  unfold w943200 at *; exact h1.trans (w858843 (H.w542240 (H.w542240 h2)) (by ring) rfl)
theorem w418082 {g h a b c a' b' c' : F} (ha: w (a^2) ≤ w g) (hb: w (t*b^2) ≤ w g)
    (hc: w c ≤ w g) (ha' : w (a' ^ 2) ≤ w h) (hb' : w (t*b' ^ 2) ≤ w h) (hc' : w c' ≤ w h) :
    w (t*a^3*b*a' ^ 3*b' + t^2*a^3*b*a' * b' ^ 3 - t*a^2*b^2*a' ^ 2 *
        c' - t*a^2*b^2*a' ^ 2*c' - t^2*a^2*b^2*b' ^ 2*c' - t^2*a^2 *
        b^2*b' ^ 2*c' - t*a^2*b^2*c' ^ 2 - t*a^2*b^2*c' ^ 2 - t*a^2 *
        c*a' ^ 2*b' ^ 2 - t*a^2*c*a' ^ 2*b' ^ 2+t^2*a*b^3*a' ^ 3*b' + t
        ^ 3*a*b^3*a' * b' ^ 3 - t^2*b^2*c*a' ^ 2*b' ^ 2 - t^2*b^2*c*a'
        ^ 2*b' ^ 2 - t*c^2*a' ^ 2*b' ^ 2 - t*c^2*a' ^ 2*b' ^ 2) ≤ w ((g*h)^2)
        := by
  have m0: w (t*a^3*b*a' ^ 3*b') ≤ w ((g*h)^2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) ha) hb) ha') ha') ha') hb') (by ring) (by ring))
  have m1: w (t^2*a^3*b*a' * b' ^ 3) ≤ w ((g*h)^2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) ha) hb) ha') hb') hb') hb') (by ring) (by ring))
  have w066881: w (t*a^2*b^2*a' ^ 2*c') ≤ w ((g*h)^2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) hb) hb) ha') ha') hc') hc') (by ring) (by ring))
  have hL21: w (t^2*a^2*b^2*b' ^ 2*c') ≤ w ((g*h)^2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) hb) hb) hb') hb') hc') hc') (by ring) (by ring))
  have hL15: w (t*a^2*b^2*c' ^ 2) ≤ w ((g*h)^2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) hb) hb) hc') hc') hc') hc') (by ring) (by ring))
  have hL19: w (t*a^2*c*a' ^ 2*b' ^ 2) ≤ w ((g*h)^2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha ha) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have hL26: w (t^2*a*b^3*a' ^ 3*b') ≤ w ((g*h)^2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha hb) hb) hb) ha') ha') ha') hb') (by ring) (by ring))
  have hL29: w (t^3*a*b^3*a' * b' ^ 3) ≤ w ((g*h)^2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 ha hb) hb) hb) ha') hb') hb') hb') (by ring) (by ring))
  have hL20: w (t^2*b^2*c*a' ^ 2*b' ^ 2) ≤ w ((g*h)^2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 hb hb) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  have hL16: w (t*c^2*a' ^ 2*b' ^ 2) ≤ w ((g*h)^2) :=
    w885592 (w858843 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 (v817012 hc hc) hc) hc) ha') ha') hb') hb') (by ring) (by ring))
  exact w858843 (show w ((t*a^3*b*a' ^ 3*b')+(t^2*a^3*b*a' * b' ^ 3)+(-(t*a ^
      2*b^2*a' ^ 2*c'))+(-(t*a^2*b^2*a' ^ 2*c'))+(-(t^2*a^2*b^2 *
      b' ^ 2*c'))+(-(t^2*a^2*b^2*b' ^ 2*c'))+(-(t*a^2*b^2*c' ^ 2)) +
      (-(t*a^2*b^2*c' ^ 2))+(-(t*a^2*c*a' ^ 2*b' ^ 2))+(-(t*a^2*c*a'
      ^ 2*b' ^ 2))+(t^2*a*b^3*a' ^ 3*b')+(t^3*a*b^3*a' * b' ^ 3)+(-(t
      ^ 2*b^2*c*a' ^ 2*b' ^ 2))+(-(t^2*b^2*c*a' ^ 2*b' ^ 2))+(-(t*c^2
      * a' ^ 2*b' ^ 2))+(-(t*c^2*a' ^ 2*b' ^ 2))) ≤ w ((g*h)^2) from
    (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039
        (v707039 (v707039 (v707039 m0 m1) (v472926 w066881)) (v472926 w066881)) (v472926 hL21)) (v472926 hL21)) (v472926
        hL15)) (v472926 hL15)) (v472926 hL19)) (v472926 hL19)) hL26) hL29) (v472926 hL20)) (v472926 hL20)) (v472926 hL16))
        (v472926 hL16))) (by ring) rfl
theorem v724991.w563060 [CharZero F] (H: v724991 w δ) {g h a b c a' b' c' : F} (hg: w070497 w t g g a b c)
    (hh: w070497 w t h h a' b' c') :
    w (Q δ t (g*h) ((a*a')+(t*(b*b'))) ((a*b')+(b*a')) ((((((a^2)+(t*(b^2)))
        * c')+(c*((a' ^ 2)+(t*(b' ^ 2)))))+(2*(c*c'))) - (2*((t*(a*a'))*(b *
        b')))) - g^2*Q δ t h a' b' c' - h^2*Q δ t g a b c -
      ((δ (g*h) - g*δ h - h*δ g) / 2)^2) ≤ w (2*(g*h)^2) := by
  have hL8 := H.w610292 hg
  have hL9 := H.w610292 hh
  have hE: w ((δ (g*h) - g*δ h - h*δ g) / 2) ≤ w (g*h) := H.w755921 (H.w717726 g h)
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  set hL1 := X δ t (g*h) ((a*a')+(t*(b*b'))) ((a*b')+(b*a')) ((((((a^2)+(t*(b ^
      2)))*c')+(c*((a' ^ 2)+(t*(b' ^ 2)))))+(2*(c*c'))) - (2*((t*(a*a'))*(b
      * b'))))
  set hL0 := X δ t g a b c
  set w136728 := X δ t h a' b' c'
  set w842049 := (δ (g*h) - g*δ h - h*δ g) / 2 with w132949
  have hL10: w943200 w (g*h) (hL1 - (g*w136728+h*hL0+w842049)) := by
    have e: hL1 - (g*w136728+h*hL0+w842049) =
        2*(t*a*b*a' * b' + t*a*b*a' * b') +
        (-a*a' + t*b*b')*(δ (a*a') - a*δ a' - a' * δ a) +
        (t*a*a' - t^2*b*b')*(δ (b*b') - b*δ b' - b' * δ b) +
        (-a*a' - t*b*b')*(δ (t*(b*b')) - t*δ (b*b') - (b*b')*δ t) +
        (-a*a' - t*b*b')*(δ ((a*a')+(t*(b*b'))) - δ (a*a') - δ (t*(b*b'))) +
        (-t*a*b' - t*b*a')*(δ (a*b') - a*δ b' - b' * δ a) +
        (-t*a*b' - t*b*a')*(δ (b*a') - b*δ a' - a' * δ b) +
        (-t*a*b' - t*b*a')*(δ ((a*b')+(b*a')) - δ (a*b') - δ (b*a')) +
        (-c')*(δ (a^2) - 2*a*δ a) +
        (-t*c')*(δ (b^2) - 2*b*δ b) +
        (-c')*(δ (t*(b^2)) - t*δ (b^2) - (b^2)*δ t) +
        (-c')*(δ ((a^2)+(t*(b^2))) - δ (a^2) - δ (t*(b^2))) +
        (-1)*(δ (((a^2)+(t*(b^2)))*c') - ((a^2)+(t*(b^2)))*δ c' - c' * δ ((a ^
            2)+(t*(b^2)))) +
        (-c)*(δ (a' ^ 2) - 2*a' * δ a') +
        (-t*c)*(δ (b' ^ 2) - 2*b' * δ b') +
        (-c)*(δ (t*(b' ^ 2)) - t*δ (b' ^ 2) - (b' ^ 2)*δ t) +
        (-c)*(δ ((a' ^ 2)+(t*(b' ^ 2))) - δ (a' ^ 2) - δ (t*(b' ^ 2))) +
        (-1)*(δ (c*((a' ^ 2)+(t*(b' ^ 2)))) - c*δ ((a' ^ 2)+(t*(b' ^ 2))) - ((a' ^ 2)
            + (t*(b' ^ 2)))*δ c) +
        (-1)*(δ ((((a^2)+(t*(b^2)))*c')+(c*((a' ^ 2)+(t*(b' ^ 2))))) - δ (((a ^
            2)+(t*(b^2)))*c') - δ (c*((a' ^ 2)+(t*(b' ^ 2))))) +
        (-1 - 1)*(δ (c*c') - c*δ c' - c' * δ c) +
        (t*a*b*a' * b' - c*c')*(δ 2 - 2) +
        (-1)*(δ (2*(c*c')) - 2*δ (c*c') - (c*c')*δ 2) +
        (-1)*(δ (((((a^2)+(t*(b^2)))*c')+(c*((a' ^ 2)+(t*(b' ^ 2)))))+(2*(c
            * c'))) - δ ((((a^2)+(t*(b^2)))*c')+(c*((a' ^ 2)+(t*(b' ^ 2))))) - δ
            (2*(c*c'))) +
        (b*b' + b*b')*(δ (t*(a*a')) - t*δ (a*a') - (a*a')*δ t) +
        (1+1)*(δ ((t*(a*a'))*(b*b')) - (t*(a*a'))*δ (b*b') - (b*b')*δ (t *
            (a*a'))) +
        (1)*(δ (2*((t*(a*a'))*(b*b'))) - 2*δ ((t*(a*a'))*(b*b')) - ((t*(a *
            a'))*(b*b'))*δ 2) +
        (1)*(δ (((((a^2)+(t*(b^2)))*c')+(c*((a' ^ 2)+(t*(b' ^ 2)))))+(2*(c *
            c'))) - δ ((((((a^2)+(t*(b^2)))*c')+(c*((a' ^ 2)+(t*(b' ^ 2)))))+(2
            * (c*c'))) - (2*((t*(a*a'))*(b*b')))) - δ (2*((t*(a*a'))*(b*b'))))
            := by
      simp only [hL1, hL0, w136728, X, w132949]; rw [hg', hh']; ring
    rw [e]
    repeat' refine w943200.add ?_ ?_
    · exact H.w022029 (w038404 (w858843 (show w ((t*a*b*a' * b')+(t*a*b*a' * b')) ≤ w (g*h)
        from (v707039 (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha')
        hb') (by ring) (by ring))) (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(a^2*a' ^ 2))+(t*a*b*a' * b')) ≤ w (g*h)
        from (v707039 (v472926 (w885592 (x := a^2*a' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 ha ha) ha')
        ha') (by ring) (by ring)))) (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((t*a*b*a' * b')+(-(t^2*b^2*b' ^ 2))) ≤ w (g
        * h) from (v707039 (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb)
        ha') hb') (by ring) (by ring))) (v472926 (w885592 (x := t^2*b^2*b' ^ 2) (y := g*h)
        (w858843 (v817012 (v817012 (v817012 hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(t*a*b*a' * b'))+(-(t^2*b^2*b' ^ 2))) ≤ w
        (g*h) from (v707039 (v472926 (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring)))) (v472926 (w885592 (x := t^2*b^2*b' ^ 2) (y := g
        * h) (w858843 (v817012 (v817012 (v817012 hb hb) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(a^2*a' ^ 2))+(-(t*a*b*a' * b'))) ≤ w (g*h)
        from (v707039 (v472926 (w885592 (x := a^2*a' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 ha ha) ha')
        ha') (by ring) (by ring)))) (v472926 (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012
        (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (w038404 (w858843 (show w ((-(t
        * a*b*a' * b'))+(-(t^2*b^2*b' ^ 2))) ≤ w (g*h) from (v707039 (v472926 (w885592
        (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by
        ring)))) (v472926 (w885592 (x := t^2*b^2*b' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hb hb)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(t*a^2*b' ^ 2))+(-(t*a*b*a' * b'))) ≤ w (g
        * h) from (v707039 (v472926 (w885592 (x := t*a^2*b' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 ha
        ha) hb') hb') (by ring) (by ring)))) (v472926 (w885592 (x := t*a*b*a' * b') (y := g*h)
        (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(t*a*b*a' * b'))+(-(t*b^2*a' ^ 2))) ≤ w (g
        * h) from (v707039 (v472926 (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha
        hb) ha') hb') (by ring) (by ring)))) (v472926 (w885592 (x := t*b^2*a' ^ 2) (y := g*h)
        (w858843 (v817012 (v817012 (v817012 hb hb) ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(t*a^2*b' ^ 2))+(-(t*a*b*a' * b'))) ≤ w (g
        * h) from (v707039 (v472926 (w885592 (x := t*a^2*b' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 ha
        ha) hb') hb') (by ring) (by ring)))) (v472926 (w885592 (x := t*a*b*a' * b') (y := g*h)
        (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring)))))) (by ring) rfl)) (w038404 (w858843 (show
        w ((-(t*a*b*a' * b'))+(-(t*b^2*a' ^ 2))) ≤ w (g*h) from (v707039 (v472926
        (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring)
        (by ring)))) (v472926 (w885592 (x := t*b^2*a' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hb hb)
        ha') ha') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w121667 (w038404 (w858843 (show w ((-(a^2*c'))) ≤ w (g*h) from (v472926 (w885592 (x := a ^
        2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.w121667 (w038404 (w858843 (show w ((-(t*b^2*c'))) ≤ w (g*h) from (v472926 (w885592 (x :=
        t*b^2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(t*b^2*c'))) ≤ w (g*h) from (v472926 (w885592 (x :=
        t*b^2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hb hb) hc') hc') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(a^2*c'))) ≤ w (g*h) from (v472926 (w885592 (x := a ^
        2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by ring) (by ring))))) (by ring)
        rfl)) (w038404 (w858843 (show w ((-(t*b^2*c'))) ≤ w (g*h) from (v472926 (w885592 (x := t*b
        ^ 2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hb hb) hc') hc') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(a^2*c'))+(-(t*b^2*c'))) ≤ w (g*h) from
        (v707039 (v472926 (w885592 (x := a^2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by
        ring) (by ring)))) (v472926 (w885592 (x := t*b^2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w121667 (w038404 (w858843 (show w ((-(c*a' ^ 2))) ≤ w (g*h) from (v472926 (w885592 (x := c *
        a' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.w121667 (w038404 (w858843 (show w ((-(t*c*b' ^ 2))) ≤ w (g*h) from (v472926 (w885592 (x :=
        t*c*b' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(t*c*b' ^ 2))) ≤ w (g*h) from (v472926 (w885592 (x :=
        t*c*b' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) hb') hb') (by ring) (by ring))))) (by
        ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(c*a' ^ 2))) ≤ w (g*h) from (v472926 (w885592 (x := c *
        a' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) ha') ha') (by ring) (by ring))))) (by ring)
        rfl)) (w038404 (w858843 (show w ((-(t*c*b' ^ 2))) ≤ w (g*h) from (v472926 (w885592 (x := t*c
        * b' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) hb') hb') (by ring) (by ring))))) (by ring)
        rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(c*a' ^ 2))+(-(t*c*b' ^ 2))) ≤ w (g*h) from
        (v707039 (v472926 (w885592 (x := c*a' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) ha') ha') (by
        ring) (by ring)))) (v472926 (w885592 (x := t*c*b' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc)
        hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(a^2*c'))+(-(t*b^2*c'))) ≤ w (g*h) from
        (v707039 (v472926 (w885592 (x := a^2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by
        ring) (by ring)))) (v472926 (w885592 (x := t*b^2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hb hb)
        hc') hc') (by ring) (by ring)))))) (by ring) rfl)) (w038404 (w858843 (show w ((-(c*a' ^ 2)) +
        (-(t*c*b' ^ 2))) ≤ w (g*h) from (v707039 (v472926 (w885592 (x := c*a' ^ 2) (y := g*h)
        (w858843 (v817012 (v817012 (v817012 hc hc) ha') ha') (by ring) (by ring)))) (v472926 (w885592 (x := t*c*b' ^
        2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) hb') hb') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(c*c'))+(-(c*c'))) ≤ w (g*h) from (v707039 (v472926
        (w885592 (x := c*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) hc') hc') (by ring) (by ring))))
        (v472926 (w885592 (x := c*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.w434858 (w038404 (w858843 (show w ((t*a*b*a' * b')+(-(c*c'))) ≤ w (g*h) from
        (v707039 (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by
        ring) (by ring))) (v472926 (w885592 (x := c*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) hc')
        hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((-(c*c'))+(-(c*c'))) ≤ w (g*h) from (v707039 (v472926
        (w885592 (x := c*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) hc') hc') (by ring) (by ring))))
        (v472926 (w885592 (x := c*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) hc') hc') (by ring) (by
        ring)))))) (by ring) rfl))
    · exact H.w517930 (w038404 (w858843 (show w ((-(a^2*c'))+(-(t*b^2*c'))+(-(c*a' ^ 2)) +
        (-(t*c*b' ^ 2))) ≤ w (g*h) from (v707039 (v707039 (v707039 (v472926 (w885592 (x := a^2 *
        c') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by ring) (by ring)))) (v472926 (w885592 (x
        := t*b^2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hb hb) hc') hc') (by ring) (by ring)))))
        (v472926 (w885592 (x := c*a' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) ha') ha') (by ring)
        (by ring))))) (v472926 (w885592 (x := t*c*b' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc) hb')
        hb') (by ring) (by ring)))))) (by ring) rfl)) (w038404 (w858843 (show w ((-(c*c'))+(-(c *
        c'))) ≤ w (g*h) from (v707039 (v472926 (w885592 (x := c*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hc
        hc) hc') hc') (by ring) (by ring)))) (v472926 (w885592 (x := c*c') (y := g*h) (w858843 (v817012 (v817012
        (v817012 hc hc) hc') hc') (by ring) (by ring)))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((t*a*b*a' * b')+(t*a*b*a' * b')) ≤ w (g*h)
        from (v707039 (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha')
        hb') (by ring) (by ring))) (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((t*a*b*a' * b')+(t*a*b*a' * b')) ≤ w (g*h)
        from (v707039 (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha')
        hb') (by ring) (by ring))) (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.w898074 (w038404 (w858843 (show w ((t*a*b*a' * b')+(t*a*b*a' * b')) ≤ w (g*h)
        from (v707039 (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha')
        hb') (by ring) (by ring))) (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012
        ha hb) ha') hb') (by ring) (by ring))))) (by ring) rfl))
    · exact H.w128699 (w038404 (w858843 (show w ((a^2*c')+(-(t*a*b*a' * b'))+(-(t*a*b*a'
        * b'))+(t*b^2*c')+(c*a' ^ 2)+(t*c*b' ^ 2)+(c*c')+(c*c')) ≤ w (g *
        h) from (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (v707039 (w885592 (x := a^2*c') (y
        := g*h) (w858843 (v817012 (v817012 (v817012 ha ha) hc') hc') (by ring) (by ring))) (v472926 (w885592 (x := t*a
        * b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring)))))
        (v472926 (w885592 (x := t*a*b*a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by
        ring) (by ring))))) (w885592 (x := t*b^2*c') (y := g*h) (w858843 (v817012 (v817012 (v817012 hb hb) hc')
        hc') (by ring) (by ring)))) (w885592 (x := c*a' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012 hc hc)
        ha') ha') (by ring) (by ring)))) (w885592 (x := t*c*b' ^ 2) (y := g*h) (w858843 (v817012 (v817012 (v817012
        hc hc) hb') hb') (by ring) (by ring)))) (w885592 (x := c*c') (y := g*h) (w858843 (v817012 (v817012 (v817012
        hc hc) hc') hc') (by ring) (by ring)))) (w885592 (x := c*c') (y := g*h) (w858843 (v817012 (v817012 (v817012
        hc hc) hc') hc') (by ring) (by ring))))) (by ring) rfl)) (w038404 (w858843 (show w ((t*a*b *
        a' * b')+(t*a*b*a' * b')) ≤ w (g*h) from (v707039 (w885592 (x := t*a*b*a' * b')
        (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring))) (w885592 (x := t*a*b
        * a' * b') (y := g*h) (w858843 (v817012 (v817012 (v817012 ha hb) ha') hb') (by ring) (by ring))))) (by ring)
        rfl))
  have hY: w (g*w136728+h*hL0+w842049) ≤ w (g*h) :=
    v707039 (v707039 (v817012 le_rfl hL9) (w858843 (v817012 (le_refl (w h)) hL8) rfl (by ring))) hE
  have hL11 := w943200.le H hL10
  have e0: Q δ t (g*h) ((a*a')+(t*(b*b'))) ((a*b')+(b*a')) ((((((a^2)+(t*(b ^
      2)))*c')+(c*((a' ^ 2)+(t*(b' ^ 2)))))+(2*(c*c'))) - (2*((t*(a*a'))*(b
      * b')))) - g^2*Q δ t h a' b' c' - h^2*Q δ t g a b c -
      w842049^2 = (((a*a')+(t*(b*b')))^2*t*((a*b')+(b*a'))^2+hL1^2) - g^2 *
          (a' ^ 2*t*b' ^ 2+w136728^2) -
      h^2*(a^2*t*b^2+hL0^2) - w842049^2 := rfl
  have e: (((a*a')+(t*(b*b')))^2*t*((a*b')+(b*a'))^2+hL1^2) - g^2*(a'
      ^ 2*t*b' ^ 2+w136728^2) -
      h^2*(a^2*t*b^2+hL0^2) - w842049^2 = (hL1 - (g*w136728+h*hL0+w842049))^2 +
      2*((g*w136728+h*hL0+w842049)*(hL1 - (g*w136728+h*hL0+w842049)))+2*(g*w136728*(h*hL0)+g*w136728
          * w842049+h*hL0*w842049) +
      2*(t*a^3*b*a' ^ 3*b' + t^2*a^3*b*a' * b' ^ 3 - t*a^2*b^2*a' ^
          2*c' - t*a^2*b^2*a' ^ 2*c' - t^2*a^2*b^2*b' ^ 2*c' - t^2*a
          ^ 2*b^2*b' ^ 2*c' - t*a^2*b^2*c' ^ 2 - t*a^2*b^2*c' ^ 2 - t *
          a^2*c*a' ^ 2*b' ^ 2 - t*a^2*c*a' ^ 2*b' ^ 2+t^2*a*b^3*a' ^ 3
          * b' + t^3*a*b^3*a' * b' ^ 3 - t^2*b^2*c*a' ^ 2*b' ^ 2 - t^2*b ^
          2*c*a' ^ 2*b' ^ 2 - t*c^2*a' ^ 2*b' ^ 2 - t*c^2*a' ^ 2*b' ^ 2) := by
    linear_combination (-(g+(a^2+t*b^2+2*c))*(a' ^ 2*t*b' ^ 2))*hg' +
      (-(h+(a' ^ 2+t*b' ^ 2+2*c'))*(a^2*t*b^2))*hh'
  rw [e0, e]
  refine v707039 (v707039 (v707039 hL10 ?_) ?_) ?_
  · exact v817012 le_rfl (w858843 (v817012 hY hL11) rfl (by ring))
  · refine v817012 le_rfl (v707039 (v707039 ?_ ?_) ?_)
    · exact w858843 (v817012 (v817012 (le_refl (w g)) hL9) (v817012 (le_refl (w h)) hL8)) rfl (by ring)
    · exact w858843 (v817012 (v817012 (le_refl (w g)) hL9) hE) rfl (by ring)
    · exact w858843 (v817012 (v817012 (le_refl (w h)) hL8) hE) rfl (by ring)
  · exact v817012 le_rfl (w418082 ha hb hc ha' hb' hc')
end
end w823902
namespace w823902
section
variable {F: Type} [Field F] {w: Valuation F Γ} {δ: F → F} {t: F}
theorem v724991.w566145 (H: v724991 w δ) {g h a b c a' b' c' : F} (hg: w070497 w t g g a b c)
    (hh: w070497 w t h h a' b' c'): w070497 w t (g*h) (g*h) ((a*a')+(t*(b*b'))) ((a*b')+(b
        * a')) ((((((a^2)+(t*(b^2)))*c')+(c*((a' ^ 2)+(t*(b' ^ 2)))))+(2*(c *
        c'))) - (2*((t*(a*a'))*(b*b')))) := by
  obtain ⟨hg', ha, hb, hc⟩ := hg
  obtain ⟨hh', ha', hb', hc'⟩ := hh
  refine ⟨by rw [hg', hh']; ring, ?_, ?_, ?_⟩
  · obtain ⟨s, h1, h2, hs⟩ := v277216 (w := w) (a*a') (t*(b*b'))
    refine (w038404 (v707039 h1 h2)).trans ?_
    rcases hs with rfl | rfl
    · exact w858843 (v817012 ha ha') (by ring) rfl
    · exact w858843 (v817012 hb hb') (by ring) rfl
  · obtain ⟨s, h1, h2, hs⟩ := v277216 (w := w) (a*b') (b*a')
    refine (v817012 (le_refl (w t)) (w038404 (v707039 h1 h2))).trans ?_
    rcases hs with rfl | rfl
    · exact w858843 (v817012 ha hb') (by ring) rfl
    · exact w858843 (v817012 hb ha') (by ring) (by ring)
  · have hK: w ((t*(a*a'))*(b*b')) ≤ w (g*h) :=
      w885592 (w858843 (v817012 (v817012 ha ha') (v817012 hb hb')) (by ring) (by ring))
    exact Valuation.map_sub_le w (v707039 (v707039 (v817012 (v707039 ha hb) hc')
      (w858843 (v817012 hc (v707039 ha' hb')) rfl rfl)) (H.w542240 (v817012 hc hc'))) (H.w542240 hK)
end
end w823902
theorem w823902: AevalIdentityCondition_3 := by
  intro K F _ _ _ _ _ w δ t A B C hw hap hodd hL28 hL14
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have h2: ((2: ℕ): F) = 2 := by norm_num
  have H: w823902.v724991 w δ :=
    { two := two_ne_zero
      small := hw
      add := fun x y => by have := hap.add x y; rwa [h2] at this
      mul := fun x y => by have := hap.mul x y; rwa [h2] at this
      prime := by have := hap.prime; rwa [h2] at this }
  have hd: ∀ g, w823902.w070497 w t g g (A g) (B g) (C g) :=
    fun g => ⟨hL28 g, (hL14 g).1, (hL14 g).2.1, (hL14 g).2.2⟩
  refine ⟨fun g => ?_, fun g h => ?_, fun g h => ?_⟩
  · rw [← map_pow]
    exact w823902.v707039 (w823902.w858843 (w823902.v817012 (hd g).2.1 (hd g).2.2.1)
      (by ring) (by ring)) (w823902.w038404 (H.w610292 (hd g)))
  · obtain ⟨r, hgr, hL6, hr⟩ := w823902.v277216 (w := w) g h
    have hs := H.w339212 ((hd g).mono hgr) ((hd h).mono hL6)
    have e1 := H.v584265 hodd hs ((hd (g+h)).mono (w823902.v707039 hgr hL6))
    have e2 := H.w919824 ((hd g).mono hgr) ((hd h).mono hL6) hgr hL6
    have hle: w (2*r^2) ≤ w 2*max (w g) (w h)^2 := by
      rw [map_mul, map_pow]
      rcases hr with rfl | rfl
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_left _ _) 2))
      · exact le_refl _ |>.trans (mul_le_mul' le_rfl (pow_le_pow_left' (le_max_right _ _) 2))
    refine le_trans ?_ hle
    refine w823902.w858843 (w823902.v707039 e1 e2) ?_ rfl
    simp only [lift, w823902.Q, w823902.X]; ring
  · have e1 := H.v584265 hodd (H.w566145 (hd g) (hd h)) (hd (g*h))
    have e2 := H.w563060 (hd g) (hd h)
    have hle: w (2*(g*h)^2) = w 2*(w g*w h)^2 := by
      rw [map_mul, map_pow, map_mul]
    rw [← hle]
    refine w823902.w858843 (w823902.v707039 e1 e2) ?_ rfl
    simp only [lift, w823902.Q, w823902.X]; ring
end Arithmetic.LevelSeven
end
end

/- P.M17826 · DirectionalValuations.Derivation -/
section
noncomputable section
namespace Arithmetic.LevelSeven.DegreeBounds
open Arithmetic.FourTermSeventhPowers Arithmetic.PadicValuationGraphs
open Classical MvPolynomial IntermediateField NumberField Height Module
namespace v738330
theorem w867746 (K L: Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (x: L)
    (hx: IsAlgebraic K x): ∃ c: K, algebraMap K L c = x := by
  have hi: IsIntegral K x := hx.isIntegral
  have hd: (minpoly K x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  have hn: (minpoly K x).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp hn
  exact ⟨c, hc⟩
theorem w058934 (K F L: Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F]
    [Algebra F L] [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L] (hF: IsCurveFunctionField K F) :
    IsCurveFunctionField K L := by
  refine ⟨?_, fun x hx => w867746 K L x hx⟩
  obtain ⟨⟨t, w592256, hfin⟩, -⟩ := hF
  set φ: F →ₐ[K] L := IsScalarTower.toAlgHom K F L with hφ
  have hinj: Function.Injective (algebraMap F L) := (algebraMap F L).injective
  refine ⟨algebraMap F L t, (transcendental_algebraMap_iff hinj).mpr w592256, ?_⟩
  have hL48: IntermediateField.map φ K⟮t⟯ = K⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hmem: ∀ y: K⟮t⟯, φ (y: F) ∈ K⟮algebraMap F L t⟯ := by
    intro y
    rw [← hL48]
    exact (IntermediateField.mem_map _).mpr ⟨y, y.2, rfl⟩
  let e: K⟮t⟯ →+* K⟮algebraMap F L t⟯ :=
    { toFun := fun y => ⟨φ (y: F), hmem y⟩
      map_one' := by ext; simp
      map_mul' := fun y z => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun y z => by ext; simp }
  let _: Algebra K⟮t⟯ K⟮algebraMap F L t⟯ := e.toAlgebra
  have _: IsScalarTower K⟮t⟯ K⟮algebraMap F L t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _: Module.Finite K⟮t⟯ L := Module.Finite.trans F L
  exact Module.Finite.of_restrictScalars_finite K⟮t⟯ K⟮algebraMap F L t⟯ L
theorem w527079 (K F: Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF: IsCurveFunctionField K F)
    (w: Fin 4 → F) :
    ∃ (L: Type) (_: Field L) (_: Algebra F L) (_: Algebra K L) (_: IsScalarTower K F L) (a: Fin 4 → L),
      FiniteDimensional F L ∧ Algebra.adjoin F (Set.range a) = ⊤ ∧ (∀ i, a i^8 = algebraMap F L (w i)) ∧
        IsCurveFunctionField K L := by
  classical
  have hr: ∀ i, ∃ z: AlgebraicClosure F, z^8 = algebraMap F (AlgebraicClosure F) (w i) :=
    fun i => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose r hr using hr
  let E: IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F (Set.range r)
  have hint: ∀ x ∈ Set.range r, IsIntegral F x := fun x _ => Algebra.IsIntegral.isIntegral x
  have: FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  let a: Fin 4 → E := fun i => ⟨r i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, a, inferInstance, ?_,
    fun i => Subtype.ext (hr i), w058934 K F E hF⟩
  apply Subalgebra.map_injective (f := E.val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, IntermediateField.range_val]
  have hra: (E.val ∘ a) = r := rfl
  rw [hra]
  exact (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun x hx => (hint x hx).isAlgebraic)).symm
theorem w188017 {K F: Type} [Field K] [Field F] [Algebra K F] {v: Valuation F Γ}
    (w573381: PlaceImpl K v) (c: K) (hc: c ≠ 0): v (algebraMap K F c) = 1 := by
  have h0: v (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap K F).injective]
    exact hc
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl := w573381.1 (algebraMap K F c)
  have ho := w573381.2 c
  rw [← hx] at hl ho ⊢
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho
theorem w978289 {F: Type} [Field F] {v: Valuation F Γ} (ht: ∃ t, primrecSucc (v t) ≠ 0) :
    ∃ s: F, s ≠ 0 ∧ v s < 1 := by
  obtain ⟨t, ht⟩ := ht
  have hL8: t ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at ht
  have h1: v t ≠ 1 := by
    intro h
    rw [h] at ht
    simp [primrecSucc] at ht
    exact ht rfl
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨t, hL8, h⟩
  · refine ⟨t⁻¹, inv_ne_zero hL8, ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h
theorem w178237 {K F: Type} [Field K] [Field F] [Algebra K F] (hF: IsCurveFunctionField K F) :
    Algebra.trdeg K F = 1 := by
  obtain ⟨⟨t0, w592256, hfin⟩, -⟩ := hF
  have hind: AlgebraicIndependent K (fun _: Unit => t0) :=
    algebraicIndependent_unique_type_iff.mpr w592256
  have halg: Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun _: Unit => t0)) F := by
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact Algebra.IsAlgebraic.of_finite _ _
  have hb := hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  have := hb.cardinalMk_eq_trdeg
  simpa using this.symm
theorem w717312 {K F: Type} [Field K] [Field F] [Algebra K F] {v: Valuation F Γ}
    (w573381: PlaceImpl K v) (g: F) (hg: v g ≤ 1) (x: F)
    (hx: x ∈ Algebra.adjoin K (Set.range fun _: Unit => g)): v x ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨_, rfl⟩ := h
    exact hg
  | algebraMap c =>
    by_cases hc: c = 0
    · simp [hc]
    · exact (w188017 w573381 c hc).le
  | add x y _ _ hx hy => exact (v.map_add x y).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy
theorem w011308 {K F: Type} [Field K] [Field F] [Algebra K F] {v: Valuation F Γ}
    (w573381: PlaceImpl K v) (g: F) (hg: v g ≤ 1) (s: F) (hs: v s ≤ 1)
    (r: Polynomial (Algebra.adjoin K (Set.range fun _: Unit => g))) :
    v (Polynomial.aeval s r) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (w717312 w573381 g hg _ (r.coeff i).2) (pow_le_one' hs i)
theorem w633930 (K F: Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF: IsCurveFunctionField K F)
    (v: Valuation F Γ) (w573381: PlaceImpl K v) (ht: ∃ t, primrecSucc (v t) ≠ 0) (g: F) (hg: v g ≤ 1) :
    ∃ c: K, v (g - algebraMap K F c) < 1 := by
  classical
  by_cases hgt: Transcendental K g
  swap
  · obtain ⟨c, hc⟩ := hF.2 g (not_not.mp hgt)
    exact ⟨c, by simp [hc]⟩
  obtain ⟨s, hs0, hs⟩ := w978289 ht
  have hind: AlgebraicIndependent K (fun _: Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hgt
  have hb: IsTranscendenceBasis K (fun _: Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [w178237 hF]; simp)
  have := hb.isAlgebraic
  obtain ⟨p, hp, hps⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin K (Set.range fun _: Unit => g)) s
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  rw [Polynomial.X_dvd_iff] at hq
  have hqs: Polynomial.aeval s q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hps
    exact (mul_eq_zero.mp hps).resolve_left (pow_ne_zero _ hs0)
  have hsplit := Polynomial.divX_mul_X_add q
  have hc0: ((q.coeff 0: Algebra.adjoin K (Set.range fun _: Unit => g)): F) =
      -(Polynomial.aeval s q.divX*s) := by
    have := congrArg (Polynomial.aeval s) hsplit
    rw [hqs, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa using this
  have hL56: v ((q.coeff 0: Algebra.adjoin K (Set.range fun _: Unit => g)): F) < 1 := by
    rw [hc0, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (w011308 w573381 g hg s hs.le _)) hs
  have hmem: ((q.coeff 0: Algebra.adjoin K (Set.range fun _: Unit => g)): F) ∈
      Algebra.adjoin K {g} := by simpa [Set.range_const] using (q.coeff 0).2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨R, hR⟩ := hmem
  have hR' : Polynomial.aeval g R =
      ((q.coeff 0: Algebra.adjoin K (Set.range fun _: Unit => g)): F) := hR
  have hL42 := (IsAlgClosed.splits R).eq_prod_roots
  have hL5 := congrArg (fun P => v (Polynomial.aeval g P)) hL42
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
    map_multiset_prod, Multiset.map_map] at hL5
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hlc: R.leadingCoeff ≠ 0 := by
    intro h0
    rw [Polynomial.leadingCoeff_eq_zero] at h0
    rw [h0, map_zero] at hR'
    apply hq
    ext
    simpa using hR'.symm
  have hL24: 1 ≤ v (Polynomial.aeval g R) := by
    rw [hL5, w188017 w573381 _ hlc, one_mul]
    apply Multiset.one_le_prod_map
    intro a _
    simpa using hno a
  rw [hR'] at hL24
  exact absurd hL56 (not_lt.mpr hL24)
def w007147 (a: ℤ): Γ :=
  ((Multiplicative.ofAdd (toLex ((0: ℝ), a)): Multiplicative (ℝ ×ₗ ℤ)): Γ)
theorem w503623: w007147 0 = 1 := by
  rfl
theorem w769563 (a b: ℤ): w007147 a*w007147 b = w007147 (a+b) := by
  unfold w007147
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add, Prod.mk_add_mk, add_zero]
theorem w861879 (a b: ℤ): w007147 a ≤ w007147 b ↔ a ≤ b := by
  unfold w007147
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp
theorem w705203 (a: ℤ): primrecSucc (w007147 a) = -a := by
  unfold primrecSucc w007147
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp
theorem w178042 (a: ℤ): logLeNatAbs (w007147 a) = 0 := by
  unfold logLeNatAbs w007147
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp
theorem w615218 {F: Type} [Field F] (v: Valuation F Γ) (w573381: ∀ g, logLeNatAbs (v g) = 0) (g: F)
    (hg: g ≠ 0): v g = w007147 (-primrecSucc (v g)) := by
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hg)
  have h1 := w573381 g
  rw [← hx] at h1 ⊢
  obtain ⟨r, m, rfl⟩ : ∃ (r: ℝ) (m: ℤ), x = Multiplicative.ofAdd (toLex (r, m)) :=
    ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩
  unfold logLeNatAbs at h1
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at h1
  simp only [toAdd_ofAdd, ofLex_toLex] at h1
  subst h1
  unfold primrecSucc
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp [w007147]
theorem w119927 {F: Type} [Field F] (v: Valuation F Γ) (w573381: ∀ g, logLeNatAbs (v g) = 0)
    (g h: F) (hg: g ≠ 0) (hh: h ≠ 0): primrecSucc (v (g*h)) = primrecSucc (v g)+primrecSucc (v h) := by
  rw [map_mul]
  conv_lhs => rw [w615218 v w573381 g hg, w615218 v w573381 h hh]
  rw [w769563, w705203]
  ring
theorem w681402 {F: Type} [Field F] (v: Valuation F Γ): primrecSucc (v 1) = 0 := by
  rw [map_one, ← w503623, w705203, neg_zero]
theorem w193560: primrecSucc (0: Γ) = 0 := by
  unfold primrecSucc
  rw [dif_pos rfl]
def w230598 {F: Type} [Field F] (v: Valuation F Γ) (n: ℤ) (w573381: ∀ g, logLeNatAbs (v g) = 0)
    (hn: 0 < n) (hd: ∀ g, n ∣ primrecSucc (v g)): Valuation F Γ where
  toFun g := if g = 0 then 0 else w007147 (-(primrecSucc (v g) / n))
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero, w681402, Int.zero_ediv, neg_zero, w503623]
  map_mul' g h := by
    by_cases hg: g = 0
    · simp [hg]
    by_cases hh: h = 0
    · simp [hh]
    rw [if_neg hg, if_neg hh, if_neg (mul_ne_zero hg hh), w769563,
      w119927 v w573381 g h hg hh, Int.add_ediv_of_dvd_left (hd g), neg_add]
  map_add_le_max' g h := by
    by_cases hgh: g+h = 0
    · rw [if_pos hgh]
      exact zero_le'
    by_cases hg: g = 0
    · simp [hg]
    by_cases hh: h = 0
    · simp [hh]
    rw [if_neg hgh, if_neg hg, if_neg hh]
    rcases le_max_iff.mp (v.map_add g h) with h1 | h1
    · apply le_max_of_le_left
      rw [w615218 v w573381 (g+h) hgh] at h1
      rw [w615218 v w573381 g hg, w861879] at h1
      rw [w861879, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)
    · apply le_max_of_le_right
      rw [w615218 v w573381 (g+h) hgh] at h1
      rw [w615218 v w573381 h hh, w861879] at h1
      rw [w861879, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)
theorem w039422 {F: Type} [Field F] (v: Valuation F Γ) (n: ℤ)
    (w573381: ∀ g, logLeNatAbs (v g) = 0) (hn: 0 < n) (hd: ∀ g, n ∣ primrecSucc (v g)) (g: F) :
    w230598 v n w573381 hn hd g = if g = 0 then 0 else w007147 (-(primrecSucc (v g) / n)) := rfl
theorem w467105 (K F: Type) [Field K] [Field F] [Algebra K F] (v: Valuation F Γ) (w573381: PlaceImpl K v)
    (ht: ∃ t, primrecSucc (v t) ≠ 0) :
    ∃ v' : Valuation F Γ, PlaceImpl K v' ∧ (∃ t, primrecSucc (v' t) = 1) ∧ ∀ g, v' g ≤ 1 ↔ v g ≤ 1 := by
  obtain ⟨t, ht⟩ := ht
  have hv1 := w573381.1
  let H: AddSubgroup ℤ :=
    { carrier := {m | ∃ g: F, g ≠ 0 ∧ primrecSucc (v g) = m}
      zero_mem' := ⟨1, one_ne_zero, w681402 v⟩
    , add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g*h, mul_ne_zero hg hh, w119927 v hv1 g h hg hh⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, inv_ne_zero hg, ?_⟩
        have := w119927 v hv1 g g⁻¹ hg (inv_ne_zero hg)
        rw [mul_inv_cancel₀ hg, w681402 v] at this
        omega }
  obtain ⟨a, ha⟩ := (AddSubgroup.isAddCyclic_iff_exists_zmultiples_eq_top H).mp (Int.subgroup_cyclic H)
  have hmem: ∀ m, m ∈ H ↔ a ∣ m := fun m => by
    rw [← ha, AddSubgroup.zmultiples_eq_closure, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
  have hL8: t ≠ 0 := by
    rintro rfl
    apply ht
    rw [map_zero, w193560]
  have hL38: primrecSucc (v t) ∈ H := ⟨t, hL8, rfl⟩
  have ha0: a ≠ 0 := by
    rintro rfl
    exact ht (zero_dvd_iff.mp ((hmem _).mp hL38))
  have hn: 0 < |a| := abs_pos.mpr ha0
  have hd: ∀ g, |a| ∣ primrecSucc (v g) := by
    intro g
    by_cases hg: g = 0
    · rw [hg, map_zero, w193560]
      exact dvd_zero _
    · exact (abs_dvd _ _).mpr ((hmem _).mp ⟨g, hg, rfl⟩)
  have hL44: |a| ∈ H := by
    rcases abs_choice a with h | h <;> rw [h]
    · exact (hmem _).mpr dvd_rfl
    · exact (hmem _).mpr (dvd_neg.mpr dvd_rfl)
  obtain ⟨w586492, hg0, w229887⟩ := hL44
  refine ⟨w230598 v |a| hv1 hn hd, ⟨?_, ?_⟩, ⟨w586492, ?_⟩, ?_⟩
  · intro g
    rw [w039422]
    split_ifs
    · unfold logLeNatAbs
      rw [dif_pos rfl]
    · exact w178042 _
  · intro c
    rw [w039422]
    split_ifs
    · exact w193560
    · rw [w705203, neg_neg, w573381.2 c, Int.zero_ediv]
  · rw [w039422, if_neg hg0, w705203, neg_neg, w229887,
      Int.ediv_self (ne_of_gt hn)]
  · intro g
    rw [w039422]
    split_ifs with hg
    · simp [hg]
    · conv_rhs => rw [w615218 v hv1 g hg]
      rw [← w503623, w861879, w861879, neg_nonpos, neg_nonpos,
        Int.ediv_nonneg_iff_of_pos hn]
theorem w579922 (K F L: Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (D: Derivation K F F) :
    ∃ hL0: Derivation K L L, ∀ g, hL0 (algebraMap F L g) = algebraMap F L (D g) := by
  have: CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have: Algebra.IsSeparable F L := inferInstance
  have: Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let φ: Ω[F⁄K] →ₗ[F] L := (Algebra.linearMap F L).comp D.liftKaehlerDifferential
  let ψ: Ω[L⁄K] →ₗ[L] L := (φ.liftBaseChange L).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K F L).symm.toLinearMap
  refine ⟨ψ.compDer (KaehlerDifferential.D K L), fun g => ?_⟩
  simp [ψ, φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
def w913747 (K L: Type) [Field K] [Field L] [Algebra K L] (D: Derivation K L L) :
    IntermediateField K L :=
  { carrier := {x | D x = 0}
    mul_mem' {a b} ha hb := by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
    one_mem' := by simp
  , add_mem' {a b} ha hb := by
      simp only [Set.mem_ofPred_eq] at ha hb ⊢
      rw [map_add, ha, hb, add_zero]
    zero_mem' := by simp
    algebraMap_mem' c := by simp
    inv_mem' a ha := by
      simp only [Set.mem_ofPred_eq] at ha ⊢
      rw [Derivation.leibniz_inv, ha, smul_zero] }
def w370708 (K L: Type) [Field K] [Field L] [Algebra K L] (D: Derivation K L L)
    (S: IntermediateField K L) (hS: ∀ s ∈ S, D s = 0): Derivation S L L :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun m x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, D.leibniz,
          IntermediateField.algebraMap_apply, hS m m.2, smul_zero, add_zero, smul_eq_mul] }
    (fun a b => D.leibniz a b)
theorem w154981 (K L: Type) [Field K] [Field L] [Algebra K L] [CharZero K]
    (D: Derivation K L L) (S: IntermediateField K L) (hS: ∀ s ∈ S, D s = 0) (x: L)
    (hx: IsIntegral S x): D x = 0 := by
  have: CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have: CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  have h0 := (w370708 K L D S hS).map_aeval (minpoly S x) x
  rw [minpoly.aeval, map_zero] at h0
  have hL3 := (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval S x)
  rcases smul_eq_zero.mp h0.symm with h | h
  · exact absurd h hL3
  · exact h
theorem w467097 (K F L: Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t: F)
    (ht: FiniteDimensional K⟮t⟯ F) (hL0: Derivation K L L) (hL12: hL0 (algebraMap F L t) ≠ 0)
    (E: Derivation K L L) (x: L) :
    E x = E (algebraMap F L t) / hL0 (algebraMap F L t)*hL0 x := by
  set c := E (algebraMap F L t) / hL0 (algebraMap F L t)
  set D' : Derivation K L L := E - c • hL0 with hD'
  have hL25: ∀ y, D' y = E y - c*hL0 y := fun y => by
    rw [hD', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  set S := w913747 K L D'
  have hS: ∀ s ∈ S, D' s = 0 := fun s hs => hs
  have htS: t ∈ S.comap (IsScalarTower.toAlgHom K F L) := by
    show D' (algebraMap F L t) = 0
    rw [hL25, div_mul_cancel₀ _ hL12, sub_self]
  have hle: K⟮t⟯ ≤ S.comap (IsScalarTower.toAlgHom K F L) :=
    IntermediateField.adjoin_simple_le_iff.mpr htS
  have hL41: ∀ y: K⟮t⟯, D' (algebraMap F L y) = 0 := fun y => hle y.2
  have hF: ∀ y: F, D' (algebraMap F L y) = 0 := by
    intro y
    have hy: IsIntegral K⟮t⟯ y := IsIntegral.of_finite _ _
    have hyS := IsIntegral.map_of_comp_eq
      (((algebraMap F L).comp (algebraMap K⟮t⟯ F)).codRestrict S fun z => hL41 z)
      (algebraMap F L) (by ext; rfl) hy
    exact w154981 K L D' S hS _ hyS
  have hxS := IsIntegral.map_of_comp_eq ((algebraMap F L).codRestrict S hF) (RingHom.id L)
    (by ext; rfl) (IsIntegral.of_finite F x)
  have := w154981 K L D' S hS _ hxS
  rw [hL25, RingHom.id_apply, sub_eq_zero] at this
  exact this
theorem w672242 (K F L: Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t: F) (ht: FiniteDimensional K⟮t⟯ F)
    (hL0: Derivation K L L) (hL12: hL0 (algebraMap F L t) ≠ 0) (ω: Ω[L⁄K])
    (hω: hL0.liftKaehlerDifferential ω = 0): ω = 0 := by
  by_contra hL3
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero L hL3
  have hL50: φ = (φ.compDer (KaehlerDifferential.D K L) (algebraMap F L t) /
      hL0 (algebraMap F L t)) • hL0.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change φ (KaehlerDifferential.D K L x) = ((_: L) • hL0.liftKaehlerDifferential)
      (KaehlerDifferential.D K L x)
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact w467097 K F L t ht hL0 hL12 (φ.compDer (KaehlerDifferential.D K L)) x
  apply hφ
  rw [hL50, LinearMap.smul_apply, hω, smul_zero]
theorem w024091 (u: Multiplicative (ℝ ×ₗ ℤ)) :
    primrecSucc (u: Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [primrecSucc]
theorem w445721 (u: Multiplicative (ℝ ×ₗ ℤ)) :
    logLeNatAbs (u: Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [logLeNatAbs]
theorem w604628 {γ δ: Γ} (hγ: γ ≠ 0) (hδ: δ ≠ 0) (hL28: logLeNatAbs γ = 0) (hL11: logLeNatAbs δ = 0) :
    γ ≤ δ ↔ primrecSucc δ ≤ primrecSucc γ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [w445721] at hL28 hL11
  rw [w024091, w024091, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, hL28, hL11]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩
theorem w461276 {γ δ: Γ} (hγ: γ ≠ 0) (hδ: δ ≠ 0): primrecSucc (γ*δ) = primrecSucc γ+primrecSucc δ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, w024091, w024091, w024091, toAdd_mul]
  have: (ofLex (Multiplicative.toAdd u+Multiplicative.toAdd v)).2 =
      (ofLex (Multiplicative.toAdd u)).2+(ofLex (Multiplicative.toAdd v)).2 := rfl
  rw [this]
  ring
theorem w698671: logLeNatAbs (1: Γ) = 0 ∧ primrecSucc (1: Γ) = 0 := by
  rw [← WithZero.coe_one, w445721, w024091, toAdd_one]
  exact ⟨rfl, rfl⟩
theorem w896898 {γ: Γ} (hγ: γ ≠ 0) (n: ℕ): primrecSucc (γ^n) = n*primrecSucc γ := by
  induction n with
  | zero => rw [pow_zero, w698671.2]; simp
  | succ n ih =>
    rw [pow_succ, w461276 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring
theorem w164280 (K F: Type) [Field K] [Field F] [Algebra K F] (w: Valuation F Γ)
    (hw: PlaceImpl K w) (g h: F) (hg: 1 < w g): ∃ n: ℕ, w (h / g^n) ≤ 1 := by
  have hg0: g ≠ 0 := by
    rintro rfl
    simp at hg
  have hL18: w g ≠ 0 := (w.ne_zero_iff).2 hg0
  have hL59: primrecSucc (w g) < 0 := by
    have h1 := (w604628 hL18 one_ne_zero (hw.1 g) w698671.1).not.mp (not_le.2 hg)
    rw [w698671.2] at h1
    omega
  by_cases hh: h = 0
  · exact ⟨0, by simp [hh]⟩
  refine ⟨(primrecSucc (w h)).natAbs, ?_⟩
  set n := (primrecSucc (w h)).natAbs with hn
  have hq: h / g^n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hg0)
  have hsplit: primrecSucc (w h) = primrecSucc (w (h / g^n))+n*primrecSucc (w g) := by
    conv_lhs => rw [show h = h / g^n*g^n by rw [div_mul_cancel₀ _ (pow_ne_zero _ hg0)]]
    rw [map_mul, map_pow, w461276 ((w.ne_zero_iff).2 hq) (pow_ne_zero _ hL18),
      w896898 hL18]
  rw [← map_one w, w604628 ((w.ne_zero_iff).2 hq) (by simp) (hw.1 _) (hw.1 _),
    map_one, w698671.2]
  have h1: (n: ℤ)*primrecSucc (w g) ≤ -(n: ℤ) := by nlinarith
  have h2: -(n: ℤ) ≤ primrecSucc (w h) := by
    rw [hn, Int.natCast_natAbs]
    exact neg_abs_le _
  linarith
theorem w719296 (K F: Type) [Field K] [Field F] [Algebra K F] (w: Valuation F Γ)
    (hw: PlaceImpl K w) (ht: ∀ t, primrecSucc (w t) = 0) (g: F): w g ≤ 1 := by
  by_cases hg: g = 0
  · simp [hg]
  rw [← map_one w, w604628 ((w.ne_zero_iff).2 hg) (by simp) (hw.1 _) (hw.1 _), ht, ht]
theorem w567529 (F L: Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (V: ValuationSubring L) (hV: ∀ g, algebraMap F L g ∈ V) (y: L): y ∈ V := by
  let _: Algebra F V := ((algebraMap F L).codRestrict V hV).toAlgebra
  have: IsScalarTower F V L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi: IsIntegral V y := (Algebra.IsIntegral.isIntegral (R := F) y).tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hz]
  exact z.2
theorem w597033 (K F L: Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [FiniteDimensional F L] (x: L) (w: Valuation F Γ) (hw: PlaceImpl K w)
    (hx: ∀ O: ValuationSubring L, (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) (i: ℕ) :
    w ((minpoly F x).coeff i) ≤ 1 := by
  let A := w.valuationSubring
  let _: Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have: IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint: IsIntegral A x := by
    by_contra hn
    have hxR: x ∉ (integralClosure A L).toSubring := fun h =>
      hn ((mem_integralClosure_iff _ _).1 h)
    obtain ⟨V, w410659, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
    have hA: ∀ g, w g ≤ 1 → algebraMap F L g ∈ V := fun g hg =>
      w410659 ((mem_integralClosure_iff A L).2 (isIntegral_algebraMap (x := (⟨g, hg⟩ : A))))
    by_cases hL9: ∀ g, algebraMap F L g ∈ V
    · exact hxV (w567529 F L V hL9 x)
    obtain ⟨w586492, hg0⟩ := not_forall.1 hL9
    refine hxV (hx V fun g => ⟨fun hgV => ?_, hA g⟩)
    by_contra hL32
    obtain ⟨n, hn⟩ := w164280 K F w hw g w586492 (not_le.1 hL32)
    apply hg0
    have hg: g ≠ 0 := by
      rintro rfl
      simp at hL32
    have: algebraMap F L w586492 = algebraMap F L (w586492 / g^n)*algebraMap F L g^n := by
      rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hg)]
    rw [this]
    exact mul_mem (hA _ hn) (pow_mem hgV n)
  have hL37 := minpoly.isIntegrallyClosed_eq_field_fractions' F hint
  rw [hL37, Polynomial.coeff_map]
  exact ((minpoly A x).coeff i).2
theorem w560379 (K F L: Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L]
    (hconst: ∀ g: F, (∀ w: Valuation F Γ, PlaceImpl K w → w g ≤ 1) → ∃ c: K, g = algebraMap K F c) (x: L)
    (hx: ∀ w: Valuation F Γ, PlaceImpl K w → (∃ t, primrecSucc (w t) ≠ 0) → ∀ O: ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) :
    ∃ c: K, x = algebraMap K L c := by
  have hc: ∀ i, ∃ c: K, (minpoly F x).coeff i = algebraMap K F c := fun i =>
    hconst _ fun w hw => by
      by_cases ht: ∃ t, primrecSucc (w t) ≠ 0
      · exact w597033 K F L x w hw (hx w hw ht) i
      · exact w719296 K F w hw (fun t => not_not.1 (not_exists.1 ht t)) _
  have hlift: minpoly F x ∈ Polynomial.lifts (algebraMap K F) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      obtain ⟨c, hc⟩ := hc n
      exact ⟨c, hc.symm⟩
  have hxi: IsIntegral F x := Algebra.IsIntegral.isIntegral x
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hxi)
  have hxK: IsIntegral K x := ⟨q, hqm, by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  exact ⟨c, hc.symm⟩
theorem w643507 (F L: Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (v: Valuation F Γ): ∃ O: ValuationSubring L, ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1 := by
  classical
  let f: v.valuationSubring →+* L := (algebraMap F L).comp v.valuationSubring.subtype
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, fun g => ⟨fun hg => ?_, fun hg => hA ⟨g, hg⟩⟩⟩
  by_contra w573381
  push Not at w573381
  have hg0: g ≠ 0 := by
    rintro rfl
    simp at w573381
  have hinv: v g⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (lt_trans zero_lt_one w573381)).2 w573381 |>.le
  have hu: IsUnit (f.codRestrict A.toSubring hA ⟨g⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap F L g, hg⟩ ?_
    apply Subtype.ext
    simp [f, hg0]
  obtain ⟨y, hy⟩ := (hloc.map_nonunit _ hu).exists_left_inv
  have hyg: (y: F) = g := by
    have h1: (y: F)*g⁻¹ = 1 := by simpa using congrArg Subtype.val hy
    field_simp at h1
    exact h1
  have: v g ≤ 1 := hyg ▸ y.2
  exact absurd w573381 (not_lt.2 this)
theorem w822435 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0) (ho: primrecSucc γ = 0): γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h1: (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [logLeNatAbs] using hl
  have h2: (ofLex (Multiplicative.toAdd x)).2 = 0 := by simpa [primrecSucc] using ho
  have h3: x = 1 := by
    have h4: ofLex (Multiplicative.toAdd x) = (0, 0) := Prod.ext h1 h2
    have h5: Multiplicative.toAdd x = 0 := by
      rw [← toLex_ofLex (Multiplicative.toAdd x), h4]; rfl
    simpa using congrArg Multiplicative.ofAdd h5
  simp [h3]
theorem w743345 (K F: Type) [Field K] [Field F] [Algebra K F] (v: Valuation F Γ)
    (w573381: PlaceImpl K v) (c: K) (hc: c ≠ 0): v (algebraMap K F c) = 1 :=
  w822435 _ ((Valuation.ne_zero_iff v).mpr ((map_ne_zero (algebraMap K F)).mpr hc))
    (w573381.1 _) (w573381.2 c)
theorem w935346 (K F L: Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] (D: Derivation K F F)
    (hL0: Derivation K L L) (hDL: ∀ g, hL0 (algebraMap F L g) = algebraMap F L (D g))
    (v: Valuation F Γ) (w573381: PlaceImpl K v) (hreg: ∀ g, v g ≤ 1 → v (D g) ≤ 1)
    (O: ValuationSubring L) (hO: ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (x: L) (g: F)
    (hg: v g = 1) (hx: x^8 = algebraMap F L g): x ∈ O ∧ hL0 x ∈ O := by
  have hg0: g ≠ 0 := by
    intro h
    simp [h] at hg
  have hx0: x ≠ 0 := by
    rintro rfl
    apply hg0
    apply (algebraMap F L).injective
    simpa using hx.symm
  have hL57: algebraMap F L g ∈ O := (hO g).2 hg.le
  have hL30: x ∈ O := by
    rcases O.mem_or_inv_mem x with h | h
    · exact h
    · have e: x = x^8*x⁻¹^7 := by field_simp
      rw [e, hx]
      exact mul_mem hL57 (pow_mem h 7)
  refine ⟨hL30, ?_⟩
  have w376869: (8: F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
  have hL49: v (8: F) = 1 := by
    rw [w376869]
    exact w743345 K F v w573381 8 (by norm_num)
  have hD: hL0 x = x*algebraMap F L (D g / (8*g)) := by
    have e := hL0.leibniz_pow (a := x) 8
    rw [hx, hDL] at e
    rw [map_div₀, map_mul, ← hx, map_ofNat, e]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_one_sub_one]
    have hL58: (8: L) ≠ 0 := by
      rw [← map_ofNat (algebraMap K L) 8]
      exact (map_ne_zero _).mpr (by norm_num)
    field_simp
    ring
  rw [hD]
  refine mul_mem hL30 ((hO _).2 ?_)
  rw [map_div₀, map_mul, hL49, hg, one_mul, div_one]
  exact hreg g hg.le
theorem w123710 (K F L: Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] (D: Derivation K F F) (hL0: Derivation K L L)
    (hDL: ∀ g, hL0 (algebraMap F L g) = algebraMap F L (D g)) (v: Valuation F Γ) (w573381: PlaceImpl K v)
    (hreg: ∀ g, v g ≤ 1 → v (D g) ≤ 1) (O: ValuationSubring L) (hO: ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1)
    (b: Fin 4 → L) (hb: ∀ i, ∃ g, v g = 1 ∧ b i^8 = algebraMap F L g) (z: L)
    (hz: z ∈ Subring.closure ({x: L | ∃ g: F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    z ∈ O ∧ hL0 z ∈ O := by
  refine Subring.closure_induction (p := fun z _ => z ∈ O ∧ hL0 z ∈ O) ?_ ?_ ?_ ?_ ?_ ?_ hz
  · rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(hO g).2 hg, by rw [hDL]; exact (hO _).2 (hreg g hg)⟩
    · obtain ⟨g, hg, w376869⟩ := hb i
      exact w935346 K F L D hL0 hDL v w573381 hreg O hO (b i) g hg w376869
  · simp only [map_zero]
    exact ⟨zero_mem O, zero_mem O⟩
  · exact ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨add_mem hx1 hy1, by rw [map_add]; exact add_mem hx2 hy2⟩
  · rintro x - ⟨hx1, hx2⟩
    exact ⟨neg_mem hx1, by rw [map_neg]; exact neg_mem hx2⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨mul_mem hx1 hy1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx1 hy2) (mul_mem hy1 hx2)
theorem w103457 (γ: Γ) (h0: γ ≠ 0) (hl: logLeNatAbs γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0: ℝ), -primrecSucc γ)): Multiplicative (ℝ ×ₗ ℤ)): Γ) := by
  obtain ⟨x, rfl⟩ : ∃ x: Multiplicative (ℝ ×ₗ ℤ), γ = x := ⟨_, (WithZero.coe_unzero h0).symm⟩
  unfold logLeNatAbs at hl
  unfold primrecSucc
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg, ← hl]
  rfl
theorem w253008 (a b: ℤ) :
    ((Multiplicative.ofAdd (toLex ((0: ℝ), a)): Multiplicative (ℝ ×ₗ ℤ)): Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0: ℝ), b)): Multiplicative (ℝ ×ₗ ℤ)): Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp
theorem w661204 :
    (1: Γ) = ((Multiplicative.ofAdd (toLex ((0: ℝ), (0: ℤ))): Multiplicative (ℝ ×ₗ ℤ)): Γ) :=
  rfl
theorem w677714 (K F: Type) [Field K] [Field F] [Algebra K F] (v: Valuation F Γ)
    (w573381: PlaceImpl K v) (c: K) (hc: c ≠ 0): v (algebraMap K F c) = 1 := by
  have h0: v (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff v).2 ((map_ne_zero _).2 hc)
  rw [w103457 _ h0 (w573381.1 _), w573381.2 c, neg_zero, w661204]
theorem w733475 (K F: Type) [Field K] [Field F] [Algebra K F] (v: Valuation F Γ)
    (w573381: PlaceImpl K v) (c: K): v (algebraMap K F c) ≤ 1 := by
  by_cases hc: c = 0
  · simp [hc]
  · exact (w677714 K F v w573381 c hc).le
theorem w355456 (K F: Type) [Field K] [Field F] [Algebra K F] (v: Valuation F Γ)
    (w573381: PlaceImpl K v) (π: F) (hπ: primrecSucc (v π) = 1) (x: F) (hx: v x < 1): v (x / π) ≤ 1 := by
  have hL2: v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [primrecSucc] at hπ
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 hL2)]
  by_cases hx0: v x = 0
  · rw [hx0]
    exact zero_le
  rw [w103457 _ hx0 (w573381.1 x)] at hx ⊢
  rw [w103457 _ hL2 (w573381.1 π), hπ, w253008]
  rw [w661204, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex] at hx
  simp at hx
  omega
theorem w815389 (F L: Type) [Field F] [Field L] [Algebra F L] (v: Valuation F Γ)
    (O: ValuationSubring L) (hO: ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g: F) (hg: v g ≤ 1) :
    O.valuation (algebraMap F L g) ≤ 1 :=
  (O.valuation_le_one_iff _).2 ((hO g).2 hg)
theorem w936074 (F L: Type) [Field F] [Field L] [Algebra F L] (v: Valuation F Γ)
    (O: ValuationSubring L) (hO: ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g: F) (hg: v g < 1) :
    O.valuation (algebraMap F L g) < 1 := by
  by_cases hg0: g = 0
  · simp [hg0]
  by_contra h
  rw [not_lt] at h
  have hL17: 0 < O.valuation (algebraMap F L g) := lt_of_lt_of_le zero_lt_one h
  have hinv: algebraMap F L g⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀]
    exact (inv_le_one₀ hL17).2 h
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff v).2 hg0)] at h2
  exact absurd hg (not_lt.2 h2)
theorem w616789 (F L: Type) [Field F] [Field L] [Algebra F L] (v: Valuation F Γ)
    (O: ValuationSubring L) (hO: ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g: F) (hg: v g = 1) :
    O.valuation (algebraMap F L g) = 1 := by
  have hg0: g ≠ 0 := by
    rintro rfl
    simp at hg
  have h1 := w815389 F L v O hO g hg.le
  have h2 := w815389 F L v O hO g⁻¹ (by rw [map_inv₀, hg, inv_one])
  rw [map_inv₀, map_inv₀] at h2
  have hL17: 0 < O.valuation (algebraMap F L g) :=
    (Valuation.pos_iff _).2 ((map_ne_zero _).2 hg0)
  exact le_antisymm h1 ((inv_le_one₀ hL17).1 h2)
theorem w999210 (K F L: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] (v: Valuation F Γ)
    (w573381: PlaceImpl K v) (π: F) (hπ: primrecSucc (v π) = 1)
    (hres: ∀ g, v g ≤ 1 → ∃ c: K, v (g - algebraMap K F c) < 1) (O: ValuationSubring L)
    (hO: ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (S: Subring L)
    (hS: ∀ g, v g ≤ 1 → algebraMap F L g ∈ S) (b: L) (hL47: b ∈ S) (g: F) (hg: v g = 1)
    (hb: b^8 = algebraMap F L g) :
    ∃ (c: K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (b - algebraMap K L c)*s' = algebraMap F L π*z' := by
  obtain ⟨c, hc⟩ := hres g hg.le
  have hc0: c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hg] at hc
    exact lt_irrefl _ hc
  set p: Polynomial K := Polynomial.X^8 - Polynomial.C c with w218842
  have hL45: p.Monic := Polynomial.monic_X_pow_sub_C c (by norm_num)
  have hp := (IsAlgClosed.splits p).eq_prod_roots_of_monic hL45
  have hnd: p.roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C c (by norm_num) hc0)
  have hL21: b^8 - algebraMap K L c = (p.roots.map (fun r => b - algebraMap K L r)).prod := by
    have h := congrArg (Polynomial.aeval b) hp
    rw [map_multiset_prod, Multiset.map_map] at h
    simpa [w218842, Function.comp_def] using h
  have hL33: algebraMap F L (g - algebraMap K F c) = b^8 - algebraMap K L c := by
    rw [map_sub, hb, ← IsScalarTower.algebraMap_apply]
  have hL54 := w936074 F L v O hO _ hc
  have hconst: ∀ r: K, algebraMap K L r ∈ S := fun r => by
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (w733475 K F v w573381 r)
  obtain ⟨w575353, hr0, w875241⟩ : ∃ w575353 ∈ p.roots, O.valuation (b - algebraMap K L w575353) < 1 := by
    by_contra hL9
    simp only [not_exists, not_and, not_lt] at hL9
    have h1: 1 ≤ ((p.roots.map (fun r => b - algebraMap K L r)).map O.valuation).prod := by
      apply Multiset.one_le_prod
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact hL9 r hr
    rw [← map_multiset_prod, ← hL21, ← hL33] at h1
    exact absurd hL54 (not_lt.2 h1)
  refine ⟨w575353, algebraMap F L ((g - algebraMap K F c) / π),
    ((p.roots.erase w575353).map (fun r => b - algebraMap K L r)).prod, ?_, ?_, ?_, ?_⟩
  · exact hS _ (w355456 K F v w573381 π hπ _ hc)
  · apply Subring.multiset_prod_mem
    intro a ha
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 ha
    exact sub_mem hL47 (hconst r)
  · rw [map_multiset_prod]
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have hL3: r ≠ w575353 := ((Multiset.Nodup.mem_erase_iff hnd).1 hr).1
    have h1: O.valuation (algebraMap K L (w575353 - r)) = 1 := by
      rw [IsScalarTower.algebraMap_apply K F L]
      exact w616789 F L v O hO _ (w677714 K F v w573381 _ (sub_ne_zero.2 hL3.symm))
    have heq: b - algebraMap K L r = (b - algebraMap K L w575353)+algebraMap K L (w575353 - r) := by
      rw [map_sub]
      ring
    rw [heq, Valuation.map_add_eq_of_lt_right _ (h1 ▸ w875241), h1]
  · have hL2: π ≠ 0 := by
      rintro rfl
      simp [primrecSucc] at hπ
    rw [Multiset.prod_map_erase (f := fun r => b - algebraMap K L r) hr0, ← hL21, ← hL33, ← map_mul,
      mul_div_cancel₀ _ hL2]
theorem w580627 (K F L: Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] (O: ValuationSubring L) (π: F) (S: Subring L)
    (hconst: ∀ r: K, algebraMap K L r ∈ S) (hL4 hL1: L)
    (h1: ∃ (c: K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (hL4 - algebraMap K L c)*s' = algebraMap F L π*z')
    (h2: ∃ (c: K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (hL1 - algebraMap K L c)*s' = algebraMap F L π*z') (hz2: hL1 ∈ S) :
    (∃ (c: K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (hL4+hL1 - algebraMap K L c)*s' = algebraMap F L π*z') ∧
    (∃ (c: K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (hL4*hL1 - algebraMap K L c)*s' = algebraMap F L π*z') := by
  obtain ⟨c1, w223984, s1, hy1, hs1, hv1, e1⟩ := h1
  obtain ⟨c2, y2, s2, hy2, w344415, hL10, e2⟩ := h2
  have hc1: algebraMap K L c1 ∈ S := hconst c1
  refine ⟨⟨c1+c2, w223984*s2+y2*s1, s1*s2, add_mem (mul_mem hy1 w344415) (mul_mem hy2 hs1),
    mul_mem hs1 w344415, by rw [map_mul, hv1, hL10, one_mul], ?_⟩,
    ⟨c1*c2, w223984*hL1*s2+algebraMap K L c1*y2*s1, s1*s2, ?_, mul_mem hs1 w344415,
      by rw [map_mul, hv1, hL10, one_mul], ?_⟩⟩
  · rw [map_add]
    linear_combination s2*e1+s1*e2
  · exact add_mem (mul_mem (mul_mem hy1 hz2) w344415) (mul_mem (mul_mem hc1 hy2) hs1)
  · rw [map_mul]
    linear_combination hL1*s2*e1+algebraMap K L c1*s1*e2
theorem w469852 (K F L: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v: Valuation F Γ) (w573381: PlaceImpl K v) (π: F) (hπ: primrecSucc (v π) = 1)
    (hres: ∀ g, v g ≤ 1 → ∃ c: K, v (g - algebraMap K F c) < 1) (O: ValuationSubring L)
    (hO: ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (b: Fin 4 → L) (hb: ∀ i, ∃ g, v g = 1 ∧ b i^8 = algebraMap F L g)
    (z: L) (hz: z ∈ Subring.closure ({x: L | ∃ g: F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    ∃ (c: K) (z' s' : L), z' ∈ Subring.closure ({x: L | ∃ g: F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s' ∈ Subring.closure ({x: L | ∃ g: F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧
      O.valuation s' = 1 ∧ (z - algebraMap K L c)*s' = algebraMap F L π*z' := by
  have hS: ∀ g, v g ≤ 1 → algebraMap F L g ∈
      Subring.closure ({x: L | ∃ g: F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) :=
    fun g hg => Subring.subset_closure (Or.inl ⟨g, hg, rfl⟩)
  have hconst: ∀ r: K, algebraMap K L r ∈
      Subring.closure ({x: L | ∃ g: F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) := by
    intro r
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (w733475 K F v w573381 r)
  have hL2: π ≠ 0 := by
    rintro rfl
    simp [primrecSucc] at hπ
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨c, hc⟩ := hres g hg
      refine ⟨c, algebraMap F L ((g - algebraMap K F c) / π), 1,
        hS _ (w355456 K F v w573381 π hπ _ hc), one_mem _, map_one _, ?_⟩
      rw [mul_one, ← map_mul, mul_div_cancel₀ _ hL2, map_sub, ← IsScalarTower.algebraMap_apply]
    · obtain ⟨g, hg, w052579⟩ := hb i
      exact w999210 K F L v w573381 π hπ hres O hO _ hS (b i)
        (Subring.subset_closure (Or.inr ⟨i, rfl⟩)) g hg w052579
  | zero => exact ⟨0, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | one => exact ⟨1, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | add x y hx hy h1 h2 => exact (w580627 K F L O π _ hconst x y h1 h2 hy).1
  | neg x hx h1 =>
    obtain ⟨c, z', s', hz', hs', hv', e⟩ := h1
    refine ⟨-c, -z', s', neg_mem hz', hs', hv', ?_⟩
    rw [map_neg]
    linear_combination -e
  | mul x y hx hy h1 h2 => exact (w580627 K F L O π _ hconst x y h1 h2 hy).2
theorem w134318 (γ δ: Γ) (hγ: γ ≠ 0) (hδ: δ ≠ 0) (hlg: logLeNatAbs γ = 0) (hL11: logLeNatAbs δ = 0)
    (hL16: primrecSucc δ = 1): γ = δ^primrecSucc γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg hL11 hL16 ⊢
  rw [← WithZero.coe_zpow, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_zpow]
  have hy: (ofLex (Multiplicative.toAdd y)).2 = -1 := by omega
  ext
  · simp [hlg, hL11]
  · simp [hy]
theorem w057962 (δ: Γ) (hδ: δ ≠ 0) (hl: logLeNatAbs δ = 0) (hL16: primrecSucc δ = 1): δ < 1 := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl hL16
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have hy: Multiplicative.toAdd y = toLex ((0: ℝ), (-1: ℤ)) := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simp only [ofLex_toLex]; omega
  rw [hy, Prod.Lex.lt_iff]
  right
  simp
theorem w774121 (K F L: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v: Valuation F Γ) (w573381: PlaceImpl K v) (π: F) (hπ: primrecSucc (v π) = 1)
    (hres: ∀ g, v g ≤ 1 → ∃ c: K, v (g - algebraMap K F c) < 1) (w: Fin 4 → F) (hw: ∀ i, w i ≠ 0)
    (w376869: ∀ i, (8: ℤ) ∣ primrecSucc (v (w i))) (a: Fin 4 → L) (ha: ∀ i, a i^8 = algebraMap F L (w i))
    (hgen: Algebra.adjoin F (Set.range a) = ⊤) (O: ValuationSubring L)
    (hO: ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    ∃ b: Fin 4 → L, (∀ i, ∃ g, v g = 1 ∧ b i^8 = algebraMap F L g) ∧ ∀ y ∈ O, ∃ z s: L,
      z ∈ Subring.closure ({x: L | ∃ g: F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s ∈ Subring.closure ({x: L | ∃ g: F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ O.valuation s = 1 ∧ y*s = z := by
  have hlg := w573381.1
  have hL13: v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [primrecSucc] at hπ
  have hL2: π ≠ 0 := fun h => hL13 (by rw [h, map_zero])
  have hL15: v π < 1 := w057962 (v π) hL13 (hlg π) hπ
  have hL5: ∀ g: F, g ≠ 0 → v g = v π^primrecSucc (v g) := fun g hg =>
    w134318 _ _ ((map_ne_zero v).2 hg) hL13 (hlg g) (hlg π) hπ
  have hp0: algebraMap F L π ≠ 0 := (map_ne_zero _).2 hL2
  have hL39: ∀ i, primrecSucc (v (w i)) = 8*(primrecSucc (v (w i)) / 8) := fun i =>
    (Int.mul_ediv_cancel' (w376869 i)).symm
  let b: Fin 4 → L := fun i => a i / algebraMap F L π^(primrecSucc (v (w i)) / 8)
  have hb: ∀ i, ∃ g, v g = 1 ∧ b i^8 = algebraMap F L g := by
    intro i
    refine ⟨w i / π^(8*(primrecSucc (v (w i)) / 8)), ?_, ?_⟩
    · rw [map_div₀, map_zpow₀, ← hL39 i, ← hL5 (w i) (hw i)]
      exact div_self ((map_ne_zero v).2 (hw i))
    · simp only [b, div_pow, ha i, map_div₀, map_zpow₀]
      rw [← zpow_natCast (_^_), ← zpow_mul, mul_comm]
      norm_num
  set S: Subring L := Subring.closure
    ({x: L | ∃ g: F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) with hS
  have hL34: ∀ x ∈ S, x ∈ O := by
    intro x hx
    have hle: S ≤ O.toSubring := by
      rw [hS, Subring.closure_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · exact (hO g).2 hg
      · obtain ⟨g, hg1, w359144⟩ := hb i
        by_cases hL22: b i = 0
        · rw [hL22]
          exact O.zero_mem
        have h1: b i^8 ∈ O := w359144 ▸ (hO g).2 hg1.le
        rcases O.mem_or_inv_mem (b i) with h | h
        · exact h
        · have e: b i = b i^8*(b i)⁻¹^7 := by
            rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ hL22)]
            ring
          show b i ∈ O
          rw [e]
          exact mul_mem h1 (pow_mem h 7)
    exact hle hx
  have hL23: algebraMap F L π ∈ S := Subring.subset_closure (Or.inl ⟨π, hL15.le, rfl⟩)
  have hL27: O.valuation (algebraMap F L π) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO π).2 hL15.le)) fun h => ?_
    have hi: (algebraMap F L π)⁻¹ ∈ O :=
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
    rw [← map_inv₀, hO, map_inv₀] at hi
    have: (1: Γ) ≤ v π := by
      calc (1: Γ) = v π*(v π)⁻¹ := (mul_inv_cancel₀ hL13).symm
        _ ≤ v π := mul_le_of_le_one_right' hi
    exact absurd hL15 (not_lt.2 this)
  have hL19: ∀ c: K, c ≠ 0 → O.valuation (algebraMap K L c) = 1 := by
    intro c hc
    have hc' : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
    have h1: v (algebraMap K F c) = 1 := by rw [hL5 _ hc', w573381.2 c, zpow_zero]
    rw [IsScalarTower.algebraMap_apply K F L]
    apply le_antisymm ((O.valuation_le_one_iff _).2 ((hO _).2 h1.le))
    have hi: (algebraMap F L (algebraMap K F c))⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hO _).2 (by rw [map_inv₀, h1, inv_one])
    rw [← O.valuation_le_one_iff, map_inv₀] at hi
    have hL3: O.valuation (algebraMap F L (algebraMap K F c)) ≠ 0 :=
      (map_ne_zero _).2 ((map_ne_zero _).2 hc')
    calc (1: O.ValueGroup) = O.valuation (algebraMap F L (algebraMap K F c)) *
          (O.valuation (algebraMap F L (algebraMap K F c)))⁻¹ := (mul_inv_cancel₀ hL3).symm
      _ ≤ O.valuation (algebraMap F L (algebraMap K F c)) := mul_le_of_le_one_right' hi
  have hL53: Algebra.adjoin F (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have e: a i = algebraMap F L (π^(primrecSucc (v (w i)) / 8))*b i := by
      simp only [b, map_zpow₀]
      rw [mul_div_cancel₀ _ (zpow_ne_zero _ hp0)]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hrep: ∀ y: L, ∃ n: ℕ, ∃ z0 ∈ S, y*algebraMap F L π^n = z0 := by
    intro y
    have hy: y ∈ Algebra.adjoin F (Set.range b) := hL53 ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨0, x, Subring.subset_closure (Or.inr hx), by simp⟩
    | algebraMap g =>
      by_cases hg: g = 0
      · exact ⟨0, 0, S.zero_mem, by simp [hg]⟩
      refine ⟨(-primrecSucc (v g)).toNat, algebraMap F L (g*π^(-primrecSucc (v g)).toNat),
        Subring.subset_closure (Or.inl ⟨_, ?_, rfl⟩), by simp⟩
      have hL26 := hL5 g hg
      generalize primrecSucc (v g) = m at hL26 ⊢
      rw [map_mul, map_pow, hL26, ← zpow_natCast, ← zpow_add₀ hL13]
      have hm: m+((-m).toNat: ℤ) = ((m+((-m).toNat: ℤ)).toNat: ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
      rw [hm, zpow_natCast]
      exact pow_le_one' hL15.le _
    | add x y _ _ hx hy =>
      obtain ⟨n1, hL4, hL14, e1⟩ := hx
      obtain ⟨w570428, hL1, hz2, e2⟩ := hy
      refine ⟨n1+w570428, hL4*algebraMap F L π^w570428+hL1*algebraMap F L π^n1,
        S.add_mem (S.mul_mem hL14 (S.pow_mem hL23 _)) (S.mul_mem hz2 (S.pow_mem hL23 _)), ?_⟩
      rw [← e1, ← e2]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n1, hL4, hL14, e1⟩ := hx
      obtain ⟨w570428, hL1, hz2, e2⟩ := hy
      refine ⟨n1+w570428, hL4*hL1, S.mul_mem hL14 hz2, ?_⟩
      rw [← e1, ← e2]
      ring
  have hdesc: ∀ n: ℕ, ∀ y ∈ O, ∀ z0 ∈ S, y*algebraMap F L π^n = z0 →
      ∃ z ∈ S, ∃ s ∈ S, O.valuation s = 1 ∧ y*s = z := by
    intro n
    induction n with
    | zero =>
      intro y _ z0 w333658 e
      exact ⟨z0, w333658, 1, S.one_mem, map_one _, by rw [← e]; simp⟩
    | succ n ih =>
      intro y hy z0 w333658 e
      obtain ⟨c, z', s', hz', hs', hs1, hc⟩ := w469852 K F L v w573381 π hπ hres O hO b hb z0 w333658
      have hc0: c = 0 := by
        by_contra hc0
        have h1 := hL19 c hc0
        have e2: algebraMap K L c*s' = z0*s' - algebraMap F L π*z' := by
          rw [← hc]
          ring
        have hy1: O.valuation y ≤ 1 := (O.valuation_le_one_iff _).2 hy
        have hL14: O.valuation z' ≤ 1 := (O.valuation_le_one_iff _).2 (hL34 z' hz')
        have hA: O.valuation (z0*s') < 1 := by
          rw [← e, map_mul, hs1, mul_one, map_mul, map_pow, pow_succ, ← mul_assoc]
          refine lt_of_le_of_lt (mul_le_mul_left (mul_le_one' hy1 (pow_le_one' hL27.le _)) _) ?_
          rwa [one_mul]
        have hB: O.valuation (algebraMap F L π*z') < 1 := by
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' hL14) hL27
        have hC := O.valuation.map_sub (z0*s') (algebraMap F L π*z')
        rw [← e2, map_mul, h1, hs1, one_mul] at hC
        exact absurd (lt_of_le_of_lt hC (max_lt hA hB)) (lt_irrefl _)
      rw [hc0, map_zero, sub_zero] at hc
      have w694113: (y*s')*algebraMap F L π^n = z' := by
        apply mul_left_cancel₀ hp0
        rw [← hc, ← e]
        ring
      obtain ⟨z, hz, s, hs, w497691, w033666⟩ := ih (y*s') (mul_mem hy (hL34 s' hs')) z' hz' w694113
      exact ⟨z, hz, s' * s, S.mul_mem hs' hs, by rw [map_mul, hs1, w497691, one_mul],
        by rw [← w033666]; ring⟩
  refine ⟨b, hb, fun y hy => ?_⟩
  obtain ⟨n, z0, w333658, e⟩ := hrep y
  obtain ⟨z, hz, s, hs, hs1, e'⟩ := hdesc n y hy z0 w333658 e
  exact ⟨z, s, hz, hs, hs1, e'⟩
theorem w467169: primrecSucc (1: Γ) = 0 := by
  unfold primrecSucc
  simp
  rfl
theorem w843031 (γ: Γ) (h: logLeNatAbs γ = 0): γ ≤ 1 ↔ 0 ≤ primrecSucc γ := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [primrecSucc]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  simp only [logLeNatAbs, primrecSucc, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one,
    Prod.Lex.le_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, h, lt_irrefl, true_and, false_or]
  omega
theorem w060405 (K F L: Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (D: Derivation K F F) (hL0: Derivation K L L)
    (hDL: ∀ g, hL0 (algebraMap F L g) = algebraMap F L (D g)) (u: Fin 4 → F) (a: Fin 4 → L)
    (hF: IsCurveFunctionField K F) (hD: PairSpaceCondition D) (hu: ∀ i, u i ≠ 0) (hu0: u 0 = 1)
    (hL20: w985607 K u (fun _ e => 8 ∣ e)) (ha: ∀ i, a i^8 = algebraMap F L (u i))
    (hgen: Algebra.adjoin F (Set.range a) = ⊤) (v: Valuation F Γ) (w573381: PlaceImpl K v) (ht: ∃ t, primrecSucc (v t) ≠ 0)
    (O: ValuationSubring L) (hO: ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    (∀ y ∈ O, hL0 y ∈ O) ∧ O ∈ pointsImpl K L := by
  obtain ⟨v', hv', ⟨π, hπ⟩, hL55⟩ := w467105 K F v w573381 ht
  have hres := w633930 K F hF v' hv' ⟨π, by rw [hπ]; exact one_ne_zero⟩
  have hreg: ∀ g, v' g ≤ 1 → v' (D g) ≤ 1 := hD.reg v' hv'
  have hL6: ∀ g, algebraMap F L g ∈ O ↔ v' g ≤ 1 := fun g => (hO g).trans (hL55 g).symm
  have hA := hL20 v' hv' ⟨π, hπ⟩
  have w376869: ∀ i, (8: ℤ) ∣ primrecSucc (v' (u i)) := by
    intro i
    have hi: (8: ℤ) ∣ primrecSucc (v' (u i)) - primrecSucc (maxCoordinateValuation v' u) := hA i
    have h0: (8: ℤ) ∣ primrecSucc (v' (u 0)) - primrecSucc (maxCoordinateValuation v' u) := hA 0
    rw [hu0, map_one, w467169, zero_sub, dvd_neg] at h0
    simpa using dvd_add hi h0
  obtain ⟨b, hb, hy⟩ := w774121 K F L v' hv' π hπ hres u hu w376869 a ha hgen O hL6
  have hH := fun z hz => w123710 K F L D hL0 hDL v' hv' hreg O hL6 b hb z hz
  have hL35: ∀ s: L, O.valuation s = 1 → s ≠ 0 ∧ s⁻¹ ∈ O := by
    intro s hs
    have hs0: s ≠ 0 := by rintro rfl; simp at hs
    refine ⟨hs0, ?_⟩
    rw [← O.valuation_le_one_iff, map_inv₀, hs, inv_one]
  have hconst: ∀ c: K, algebraMap K L c ∈ O := by
    intro c
    rw [IsScalarTower.algebraMap_apply K F L, hL6, w843031 _ (hv'.1 _), hv'.2 c]
  have hL51: O.valuation (algebraMap F L π) < 1 := by
    have hle: v' π ≤ 1 := (w843031 _ (hv'.1 π)).2 (by rw [hπ]; norm_num)
    have hL43: v' π ≠ 1 := by
      intro h; rw [h, w467169] at hπ; exact zero_ne_one hπ
    have hL2: π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; simp [primrecSucc] at hπ
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hL6 π).2 hle)) fun h => hL43 ?_
    have hinv: v' π⁻¹ ≤ 1 := by
      rw [← hL6, map_inv₀, ← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have h1: v' π*v' π⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hL2, map_one]
    refine le_antisymm hle ?_
    calc (1: Γ) = v' π*v' π⁻¹ := h1.symm
      _ ≤ v' π*1 := mul_le_mul_right hinv _
      _ = v' π := mul_one _
  have hL29: ∀ z ∈ Subring.closure
      ({x: L | ∃ g: F, v' g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b),
      ∃ c: K, O.valuation (z - algebraMap K L c) < 1 := by
    intro z hz
    obtain ⟨c, z', s', hz', -, hs', he⟩ := w469852 K F L v' hv' π hπ hres O hL6 b hb z hz
    refine ⟨c, ?_⟩
    have hL46 := (hH z' hz').1
    have hL10 := congrArg O.valuation he
    rw [map_mul, map_mul, hs', mul_one] at hL10
    rw [hL10]
    calc O.valuation (algebraMap F L π)*O.valuation z'
        ≤ O.valuation (algebraMap F L π)*1 :=
          mul_le_mul_right ((O.valuation_le_one_iff _).2 hL46) _
      _ = O.valuation (algebraMap F L π) := mul_one _
      _ < 1 := hL51
  refine ⟨fun y w598112 => ?_, hconst, fun y w598112 => ?_⟩
  · obtain ⟨z, s, hz, hs, w401429, w336925⟩ := hy y w598112
    obtain ⟨-, hDz⟩ := hH z hz
    obtain ⟨-, hDs⟩ := hH s hs
    obtain ⟨hs0, hsi⟩ := hL35 s w401429
    have hL40: hL0 y = (hL0 z - y*hL0 s)*s⁻¹ := by
      rw [← w336925, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm s,
        mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [hL40]
    exact mul_mem (sub_mem hDz (mul_mem w598112 hDs)) hsi
  · obtain ⟨z, s, hz, hs, w401429, w336925⟩ := hy y w598112
    obtain ⟨hL7, hcz⟩ := hL29 z hz
    obtain ⟨cs, hcs⟩ := hL29 s hs
    have hL52: cs ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero, w401429] at hcs
      exact lt_irrefl _ hcs
    refine ⟨hL7 / cs, ?_⟩
    have hL3: algebraMap K L cs ≠ 0 := (map_ne_zero _).2 hL52
    have e: algebraMap K L hL7 / algebraMap K L cs*algebraMap K L cs = algebraMap K L hL7 :=
      div_mul_cancel₀ _ hL3
    have hL36: (y - algebraMap K L (hL7 / cs))*s =
        (z - algebraMap K L hL7) - algebraMap K L (hL7 / cs)*(s - algebraMap K L cs) := by
      rw [← w336925, map_div₀]
      linear_combination -e
    have hL31 := congrArg O.valuation hL36
    rw [map_mul, w401429, mul_one] at hL31
    rw [hL31]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hcz ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hconst _))) hcs
theorem w025269 (K L: Type) [Field K] [Field L] [Algebra K L] (hL0: Derivation K L L)
    (ω: Ω[L⁄K]) (hω: ω ∈ regularDifferentials K L) (O: ValuationSubring L)
    (hc: ∀ c: K, algebraMap K L c ∈ O) (hO: ∀ y ∈ O, hL0 y ∈ O) :
    hL0.liftKaehlerDifferential ω ∈ O := by
  simp only [regularDifferentials, Submodule.mem_iInf] at hω
  have h := hω O hc
  clear hω
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hL19, u, w204069, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem hL19 (hO u w204069)
  | zero => rw [map_zero]; exact zero_mem O
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul L a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hc a) hx
theorem w752256 (K L: Type) [Field K] [Field L] [Algebra K L] (hL0: Derivation K L L)
    (hinj: ∀ ω: Ω[L⁄K], hL0.liftKaehlerDifferential ω = 0 → ω = 0)
    (hconst: ∀ x: L, (∀ O: ValuationSubring L, (∀ c: K, algebraMap K L c ∈ O) → (∀ y ∈ O, hL0 y ∈ O) →
      x ∈ O) → ∃ c: K, x = algebraMap K L c) :
    functionFieldGenus K L ≤ 1 := by
  classical
  let φ: regularDifferentials K L →ₗ[K] L :=
    (hL0.liftKaehlerDifferential.restrictScalars K).comp (regularDifferentials K L).subtype
  have hφ: ∀ ω, φ ω ∈ K ∙ (1: L) := by
    intro ω
    obtain ⟨c, hc⟩ := hconst _ fun O hc hO => w025269 K L hL0 ω ω.2 O hc hO
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [← Algebra.algebraMap_eq_smul_one]; exact hc.symm⟩
  let ψ := φ.codRestrict (K ∙ (1: L)) hφ
  have hψ: Function.Injective ψ := by
    intro a b hab
    have hab' : hL0.liftKaehlerDifferential (a: Ω[L⁄K]) = hL0.liftKaehlerDifferential b :=
      congrArg Subtype.val hab
    apply Subtype.ext
    have h0 := hinj ((a: Ω[L⁄K]) - b) (by rw [map_sub]; exact sub_eq_zero.2 hab')
    exact sub_eq_zero.1 h0
  unfold functionFieldGenus
  calc finrank K (regularDifferentials K L) ≤ finrank K (K ∙ (1: L)) :=
        LinearMap.finrank_le_finrank_of_injective hψ
    _ ≤ 1 := (finrank_span_singleton one_ne_zero).le
end v738330
theorem w955548: v748001 := by
  intro K F _ _ _ _ _ D u v hC hD hu hu0 hL20 w573381 ht
  obtain ⟨L, _, _, _, _, a, hfin, hgen, ha, hL⟩ := v738330.w527079 K F hC u
  obtain ⟨hL0, hDL⟩ := v738330.w579922 K F L D
  obtain ⟨t0, hL8, w494229⟩ := hC.1
  have hL12: hL0 (algebraMap F L t0) ≠ 0 := by
    rw [hDL]
    intro h
    have h' : D t0 = 0 := (algebraMap F L).injective (by rw [h, map_zero])
    obtain ⟨c, hc⟩ := hD.ker t0 h'
    exact hL8 (hc ▸ isAlgebraic_algebraMap c)
  have hinj := v738330.w672242 K F L t0 w494229 hL0 hL12
  have hK: ∀ (w: Valuation F Γ), PlaceImpl K w → (∃ t, primrecSucc (w t) ≠ 0) → ∀ O: ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → (∀ y ∈ O, hL0 y ∈ O) ∧ O ∈ pointsImpl K L :=
    fun w hw w895881 O hO => v738330.w060405 K F L D hL0 hDL u a hC hD hu hu0 hL20 ha hgen w hw w895881 O hO
  refine ⟨L, inferInstance, inferInstance, IsScalarTower.toAlgHom K F L, a, hL, ?_,
    fun i => by simpa using ha i, ?_⟩
  · refine v738330.w752256 K L hL0 hinj fun x hx => ?_
    refine v738330.w560379 K F L (fun g hg => hD.const g hg) x fun w hw w895881 O hO => ?_
    exact hx O (hK w hw w895881 O hO).2.1 (hK w hw w895881 O hO).1
  · obtain ⟨O, hO⟩ := v738330.w643507 F L v
    exact ⟨O, (hK v w573381 ht O hO).2, fun g => by simpa using hO g⟩
end Arithmetic.LevelSeven.DegreeBounds
end
end
