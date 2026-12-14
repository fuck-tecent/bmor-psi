import Mathlib
import Conjectures.Goldbach.AgocImagQnegFortysevenAllplaneIrreducibleConjecture.Supports

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from andrewli06, AgfImagZnegFourteenIrreducibleAllplaneConjecture.HighPairs.
Source revision ed5f9ad1fae47b9e47e3f3ddefb47291e498e689.
-/


open Finset Filter Topology
open scoped Classical
noncomputable section
namespace Disc47

open Real Residues

namespace Bridge

variable {C : Cl} (E : Bridge C) {H F : Idl} {s P J : Finset Idl}
    {U : Finset (Finset Idl)} {w : Idl → ℝ} {z : R} {x y L D : ℝ}

theorem class_sum (r : R) (hH : H ≠ 0) (hF : F ≠ 0)
    (hs : Primes s) (hc : Good s E.c) (hf : Avoid s F) (hz : Good s z)
    (hh : High U L) (he : ∀ t ∈ U, t ⊆ s)
    (hp : Grouped s P x) (hj : Grouped s J y)
    (hcls : ∀ j ∈ J, cl (F*j) = C) (hw : ∀ p ∈ P, 0 ≤ w p ∧ w p ≤ 10*L)
    (hx : L/3 ≤ x) (hy : L/3 ≤ y) (hm : 395/100*L ≤ x+y)
    (hd : 1 ≤ D) (hL : 1000 ≤ L)
    (hb : ∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t)
    (hi : 2*mass E.I ≤ (2*D)^2) (ht : 2*(mass F * mass E.D) ≤ (2*D)^2)
    (hu : 8*(2*D)^2*(10*L)^2 ≤ width L) (hd' : D ≤ width L) :
    (∑ t ∈ U, toll t * |pairs H r F P J w (Residues.test t z)|) ≤
        mass (E.modH H) * ((exp x)^2 * (exp y)^2 * loss L 1800) := by
  have := red_finite (E.mod_ne hH)
  let := Fintype.ofFinite (O ⧸ E.modH H)
  have h₁ := E.left_good hs hc hp
  have h₂ := E.right_good hs hc hf hj
  have h₃ := Good.mul hs hc hz
  let f (t : Finset Idl) (u : O ⧸ E.modH H) :=
    corr (E.A P H u) (E.B F J H r u) w (fun _ => 1) E.left (E.dual s z) t
  have hex (t : Finset Idl) (ht : t ∈ U) :
      pairs H r F P J w (Residues.test t z) = ∑ u, f t u :=
    E.factor hp.nz (fun j he => ⟨mul_ne_zero hF (hj.nz j he),hcls j he⟩)
      hs h₁ h₂ hc (he t ht) w r z
  rw [sum_congr rfl (show ∀ t ∈ U,
      toll t * |pairs H r F P J w (Residues.test t z)| = toll t * |∑ u, f t u| from
        fun t ht => by rw [hex t ht])]
  refine (sum_triangle U univ toll f (fun t _ => toll_nonneg t)).trans ?_
  have hbound (u : O ⧸ E.modH H) (_ : u ∈ univ) :
      (∑ t ∈ U, toll t * |f t u|) ≤ (exp x)^2 * (exp y)^2 * loss L 1800 := by
    have ha := E.left_short u hd hL hb hi hu (by linarith : 0 ≤ x) hp hw
    have hb' := E.right_short u r hd hL hb ht hF hu (by linarith : 0 ≤ y) hj
    have hg (i : Index) (h : i ∈ E.B F J H r u) : Good s (snd i) := by
      obtain ⟨a,b⟩ := mem_sigma.mp (mem_filter.mp h).1
      exact h₂ _ a _ b
    exact high_corr hh hL hd' hb hx hy hm
      (fun t h i hi => (h₁ i (mem_filter.mp hi).1).sub (he t h))
      (fun t h i hi => (hg i hi).sub (he t h))
      (fun t h i hi => (match_good hs (hg i hi) h₃).sub (he t h))
      (fun t h p hh i hi j hj => match_equal hs (hg i hi) (hg j hj) h₃ (he t h hh))
      ha hb'
  refine (sum_le_sum hbound).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,red_card,mass]

theorem constants (F : Idl) :
    ∃ D : ℝ, 1 ≤ D ∧ (∀ t : ℝ, 0 ≤ t → ((ball t).card:ℝ) ≤ D*t) ∧
      2*mass E.I ≤ (2*D)^2 ∧ 2*(mass F * mass E.D) ≤ (2*D)^2 := by
  obtain ⟨A,hA,h⟩ := ball_count
  let D := max A (max (mass E.I) (mass F * mass E.D))
  have h₀ : A ≤ D := le_max_left _ _
  have h₁ : mass E.I ≤ D := le_max_of_le_right (le_max_left _ _)
  have h₂ : mass F * mass E.D ≤ D := le_max_of_le_right (le_max_right _ _)
  have h₃ : D ≤ (2*D)^2 := by nlinarith
  exact ⟨D,hA.trans h₀, fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_right h₀ ht),
    by nlinarith,by nlinarith⟩

theorem room (hD : 1 ≤ D) :
    ∀ᶠ L : ℝ in atTop, 1000 ≤ L ∧ 8*(2*D)^2*(10*L)^2 ≤ width L ∧ D ≤ width L := by
  filter_upwards [eventually_ge_atTop (4000:ℝ),eventually_ge_atTop D] with L hL ha
  have hl : 1 ≤ L := by linarith
  have hu : 0 < L := by linarith
  have h : L^5 ≤ width L := by
    rw [width,← exp_log (pow_pos hu 5),log_pow]
    exact exp_le_exp.mpr (by push_cast; linarith [log_nonneg hl])
  refine ⟨by linarith,le_trans ?_ h, ha.trans ((le_self_pow₀ hl (by decide)).trans h)⟩
  have h₁ : 8 * (2*D)^2 * (10*L)^2 ≤ 8 * (2*L)^2 * (10*L)^2 := by
    have : 0 < D := by linarith
    gcongr
  refine h₁.trans ?_
  linarith only [mul_le_mul_of_nonneg_right (show 3200 ≤ L by linarith) (by positivity : 0 ≤ L^4)]

end Bridge
end Disc47
