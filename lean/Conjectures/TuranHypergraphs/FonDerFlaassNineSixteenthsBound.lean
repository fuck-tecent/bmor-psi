import Conjectures.TuranHypergraphs.SimplexCubicQuadraticBound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

open Finset
open scoped BigOperators Classical

namespace FonDerFlaassNineSixteenthsAux

private lemma choose_two_int (k : ℕ) :
    (2 : ℤ) * (k.choose 2 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast
    linarith

private lemma choose_three_int (k : ℕ) :
    (6 : ℤ) * (k.choose 3 : ℤ) = (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.choose_succ_succ]
    have h2 := choose_two_int k
    calc
      (6 : ℤ) * ((k.choose 2 + k.choose 3 : ℕ) : ℤ)
          = 3 * ((2 : ℤ) * (k.choose 2 : ℤ)) + (6 : ℤ) * (k.choose 3 : ℤ) := by
            push_cast
            ring
      _ = 3 * ((k : ℤ) * ((k : ℤ) - 1)) + (k : ℤ) * ((k : ℤ) - 1) * ((k : ℤ) - 2) := by
            rw [h2, ih]
      _ = ((k + 1 : ℕ) : ℤ) * (((k + 1 : ℕ) : ℤ) - 1) * (((k + 1 : ℕ) : ℤ) - 2) := by
            push_cast
            ring

private lemma cauchy_schwarz_fin {N : ℕ} (f : Fin N → ℕ) :
    (∑ u : Fin N, f u) ^ 2 ≤ N * ∑ u : Fin N, f u ^ 2 := by
  have h0 : (0 : ℤ) ≤ ∑ u : Fin N, ∑ v : Fin N, ((f u : ℤ) - (f v : ℤ)) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp : ∑ u : Fin N, ∑ v : Fin N, ((f u : ℤ) - (f v : ℤ)) ^ 2 =
      2 * (N : ℤ) * (∑ u : Fin N, (f u : ℤ) ^ 2) - 2 * (∑ u : Fin N, (f u : ℤ)) ^ 2 := by
    have h1 : ∀ u : Fin N, ∑ v : Fin N, ((f u : ℤ) - (f v : ℤ)) ^ 2 =
        (N : ℤ) * (f u : ℤ) ^ 2 - 2 * (f u : ℤ) * (∑ v : Fin N, (f v : ℤ)) +
          ∑ v : Fin N, (f v : ℤ) ^ 2 := by
      intro u
      have hterm : ∑ v : Fin N, ((f u : ℤ) - (f v : ℤ)) ^ 2 =
          ∑ v : Fin N, ((f u : ℤ) ^ 2 - 2 * (f u : ℤ) * (f v : ℤ) + (f v : ℤ) ^ 2) :=
        Finset.sum_congr rfl (fun v _ => by ring)
      rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hZ : ((∑ u : Fin N, f u) ^ 2 : ℤ) ≤ (N : ℤ) * ∑ u : Fin N, (f u : ℤ) ^ 2 := by
    push_cast at hexp ⊢
    linarith
  exact_mod_cast hZ

section Lagrangian

variable {N : ℕ}

private noncomputable def degX (E : Fin N → Fin N → Prop) (x : Fin N → ℚ) (u : Fin N) : ℚ :=
  ∑ v : Fin N, if E u v then x v else 0

private noncomputable def cherX (E : Fin N → Fin N → Prop) (x : Fin N → ℚ) : ℚ :=
  ∑ u : Fin N, x u * (degX E x u) ^ 2

private noncomputable def twoM (E : Fin N → Fin N → Prop) (x : Fin N → ℚ) : ℚ :=
  ∑ u : Fin N, x u * degX E x u

private noncomputable def sixT3 (E : Fin N → Fin N → Prop) (x : Fin N → ℚ) : ℚ :=
  ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N,
    if E u v ∧ E v w ∧ E u w then x u * x v * x w else 0

private noncomputable def L12 (E : Fin N → Fin N → Prop) (x : Fin N → ℚ) : ℚ :=
  12 * cherX E x - 8 * sixT3 E x - 3 * (twoM E x) ^ 2

private noncomputable def supp (x : Fin N → ℚ) : Finset (Fin N) :=
  (Finset.univ : Finset (Fin N)).filter (fun u => x u ≠ 0)

private lemma clique_case (E : Fin N → Fin N → Prop)
    (hE_irr : ∀ u, ¬ E u u)
    (x : Fin N → ℚ) (hx : ∀ u, 0 ≤ x u) (hsum : ∑ u : Fin N, x u = 1)
    (hclique : ∀ a ∈ supp x, ∀ b ∈ supp x, a ≠ b → E a b) :
    4 * L12 E x ≤ 9 := by
  let s2 : ℚ := ∑ u : Fin N, x u ^ 2
  let s3 : ℚ := ∑ u : Fin N, x u ^ 3
  have hdeg : ∀ u : Fin N, x u ≠ 0 → degX E x u = 1 - x u := by
    intro u hu
    have hu_supp : u ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
    have hpt : ∀ v : Fin N, (if E u v then x v else 0) = x v - (if v = u then x v else 0) := by
      intro v
      by_cases hvu : v = u
      · subst hvu
        simp [hE_irr v]
      · by_cases hxv : x v = 0
        · simp [hvu, hxv]
        · have hv_supp : v ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hxv⟩
          have huv : E u v := hclique u hu_supp v hv_supp (Ne.symm hvu)
          simp [hvu, huv]
    dsimp [degX]
    rw [Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_sub_distrib, hsum]
    simp
  have hcher : cherX E x = 1 - 2 * s2 + s3 := by
    have hpt : ∀ u : Fin N, x u * (degX E x u) ^ 2 = x u - 2 * x u ^ 2 + x u ^ 3 := by
      intro u
      by_cases hu : x u = 0
      · simp [hu]
      · rw [hdeg u hu]
        ring
    dsimp [cherX, s2, s3]
    rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hsum]
  have htwoM : twoM E x = 1 - s2 := by
    have hpt : ∀ u : Fin N, x u * degX E x u = x u - x u ^ 2 := by
      intro u
      by_cases hu : x u = 0
      · simp [hu]
      · rw [hdeg u hu]
        ring
    dsimp [twoM, s2]
    rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_sub_distrib, hsum]
  have hsixT3 : sixT3 E x = 1 - 3 * s2 + 2 * s3 := by
    have hpt : ∀ u v w : Fin N,
        (if E u v ∧ E v w ∧ E u w then x u * x v * x w else 0) =
        (if u ≠ v ∧ v ≠ w ∧ u ≠ w then x u * x v * x w else 0) := by
      intro u v w
      by_cases h0 : x u = 0 ∨ x v = 0 ∨ x w = 0
      · rcases h0 with h | h | h <;> simp [h]
      · push Not at h0
        obtain ⟨hu, hv, hw⟩ := h0
        have huS : u ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
        have hvS : v ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
        have hwS : w ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩
        have hiff : (E u v ∧ E v w ∧ E u w) ↔ (u ≠ v ∧ v ≠ w ∧ u ≠ w) := by
          constructor
          · rintro ⟨h1, h2, h3⟩
            exact ⟨fun h => hE_irr u (h ▸ h1), fun h => hE_irr v (h ▸ h2),
              fun h => hE_irr u (h ▸ h3)⟩
          · rintro ⟨h1, h2, h3⟩
            exact ⟨hclique u huS v hvS h1, hclique v hvS w hwS h2, hclique u huS w hwS h3⟩
        simp [hiff]
    have hinner : ∀ u v : Fin N, u ≠ v →
        ∑ w : Fin N, (if u ≠ v ∧ v ≠ w ∧ u ≠ w then x u * x v * x w else 0) =
        x u * x v * (1 - x u - x v) := by
      intro u v huv
      have hwpt : ∀ w : Fin N,
          (if u ≠ v ∧ v ≠ w ∧ u ≠ w then x u * x v * x w else 0) =
          x u * x v * (x w - (if w = u then x w else 0) - (if w = v then x w else 0)) := by
        intro w
        by_cases hwu : w = u
        · subst hwu
          simp [huv]
        · by_cases hwv : w = v
          · subst hwv
            simp [huv, hwu]
          · simp [huv, Ne.symm hwu, Ne.symm hwv, hwu, hwv]
      rw [Finset.sum_congr rfl (fun w _ => hwpt w), ← Finset.mul_sum,
        Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum]
      simp
    have hmid : ∀ u : Fin N,
        ∑ v : Fin N, ∑ w : Fin N, (if u ≠ v ∧ v ≠ w ∧ u ≠ w then x u * x v * x w else 0) =
        x u - 2 * x u ^ 2 - x u * s2 + 2 * x u ^ 3 := by
      intro u
      have hvpt : ∀ v : Fin N,
          (∑ w : Fin N, if u ≠ v ∧ v ≠ w ∧ u ≠ w then x u * x v * x w else 0) =
          x u * x v * (1 - x u - x v) - (if v = u then x u * x v * (1 - x u - x v) else 0) := by
        intro v
        by_cases hvu : v = u
        · subst hvu
          simp
        · rw [hinner u v (Ne.symm hvu)]
          simp [hvu]
      rw [Finset.sum_congr rfl (fun v _ => hvpt v), Finset.sum_sub_distrib]
      have hsub1 : ∑ v : Fin N, (if v = u then x u * x v * (1 - x u - x v) else 0) =
          x u ^ 2 - 2 * x u ^ 3 := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        ring
      have hsub2 : ∑ v : Fin N, x u * x v * (1 - x u - x v) =
          x u * (1 - x u) * (∑ v : Fin N, x v) - x u * (∑ v : Fin N, x v ^ 2) := by
        have : ∀ v : Fin N, x u * x v * (1 - x u - x v) =
            x u * (1 - x u) * x v - x u * x v ^ 2 := fun v => by ring
        rw [Finset.sum_congr rfl (fun v _ => this v), Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.mul_sum]
      rw [hsub1, hsub2, hsum]
      dsimp [s2]
      ring
    dsimp [sixT3]
    calc
      ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N,
          (if E u v ∧ E v w ∧ E u w then x u * x v * x w else 0)
          = ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N,
              (if u ≠ v ∧ v ≠ w ∧ u ≠ w then x u * x v * x w else 0) :=
            Finset.sum_congr rfl (fun u _ =>
              Finset.sum_congr rfl (fun v _ =>
                Finset.sum_congr rfl (fun w _ => hpt u v w)))
      _ = ∑ u : Fin N, (x u - 2 * x u ^ 2 - x u * s2 + 2 * x u ^ 3) :=
            Finset.sum_congr rfl (fun u _ => hmid u)
      _ = 1 - 3 * s2 + 2 * s3 := by
            rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
              ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hsum]
            dsimp [s2, s3]
            ring
  have hsimp := Conjectures.TuranHypergraphs.SimplexCubicQuadraticBound N x hx hsum
  dsimp only at hsimp
  have hL : 4 * L12 E x = 16 - (12 * (1 - s2) ^ 2 + 16 * s3) := by
    dsimp [L12]
    rw [hcher, htwoM, hsixT3]
    ring
  linarith

private lemma shift_convexity (E : Fin N → Fin N → Prop)
    (hE_irr : ∀ u, ¬ E u u)
    (hE_sym : ∀ u v, E u v → E v u)
    (x : Fin N → ℚ) (hx : ∀ u, 0 ≤ x u) (hsum : ∑ u : Fin N, x u = 1)
    (a b : Fin N) (hab : a ≠ b) (hnab : ¬ E a b) :
    let y : ℚ → Fin N → ℚ := fun t u =>
      if u = a then x a + t else if u = b then x b - t else x u
    let yL : Fin N → ℚ := y (- x a)
    let yR : Fin N → ℚ := y (x b)
    (x a + x b) * L12 E x ≤ x b * L12 E yL + x a * L12 E yR := by
  intro y yL yR
  have hnba : ¬ E b a := fun h => hnab (hE_sym b a h)
  let δ : Fin N → ℚ := fun u => (if E u a then 1 else 0) - (if E u b then 1 else 0)
  have hδa : δ a = 0 := by simp [δ, hE_irr a, hnab]
  have hδb : δ b = 0 := by simp [δ, hE_irr b, hnba]
  have hdeg_y : ∀ (t : ℚ) (u : Fin N), degX E (y t) u = degX E x u + δ u * t := by
    intro t u
    have hpt : ∀ v : Fin N, (if E u v then y t v else 0) =
        (if E u v then x v else 0) +
        (if v = a then (if E u a then t else 0) else 0) -
        (if v = b then (if E u b then t else 0) else 0) := by
      intro v
      by_cases hva : v = a
      · subst hva
        simp [y, hab]
        split_ifs <;> ring
      · by_cases hvb : v = b
        · subst hvb
          simp [y, Ne.symm hab]
          split_ifs <;> ring
        · simp [y, hva, hvb]
    dsimp [degX, δ]
    rw [Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  have hcher_comb :
      x b * cherX E yL + x a * cherX E yR - (x a + x b) * cherX E x =
      x a * x b * (x a + x b) * (∑ u : Fin N, x u * δ u ^ 2) := by
    have hpt : ∀ u : Fin N,
        x b * (yL u * (degX E yL u) ^ 2) + x a * (yR u * (degX E yR u) ^ 2) -
          (x a + x b) * (x u * (degX E x u) ^ 2) =
        x a * x b * (x a + x b) * (x u * δ u ^ 2) := by
      intro u
      have hL : degX E yL u = degX E x u + δ u * (- x a) := hdeg_y (- x a) u
      have hR : degX E yR u = degX E x u + δ u * x b := hdeg_y (x b) u
      rw [hL, hR]
      by_cases hua : u = a
      · subst hua
        simp [yL, yR, y, hδa]
        ring
      · by_cases hub : u = b
        · subst hub
          simp [yL, yR, y, Ne.symm hab, hδb]
          ring
        · simp [yL, yR, y, hua, hub]
          ring
    dsimp [cherX]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun u _ => hpt u), ← Finset.mul_sum]
  have hsixT3_comb :
      x b * sixT3 E yL + x a * sixT3 E yR - (x a + x b) * sixT3 E x = 0 := by
    have hpt : ∀ u v w : Fin N,
        x b * (if E u v ∧ E v w ∧ E u w then yL u * yL v * yL w else 0) +
        x a * (if E u v ∧ E v w ∧ E u w then yR u * yR v * yR w else 0) -
        (x a + x b) * (if E u v ∧ E v w ∧ E u w then x u * x v * x w else 0) = 0 := by
      intro u v w
      by_cases htri : E u v ∧ E v w ∧ E u w
      · obtain ⟨huv, hvw, huw⟩ := htri
        simp only [huv, hvw, huw, and_self, ↓reduceIte]
        have hnot_ab : ∀ p q : Fin N, E p q → ¬ (p = a ∧ q = b) ∧ ¬ (p = b ∧ q = a) := by
          intro p q hpq
          exact ⟨fun ⟨h1, h2⟩ => hnab (h1 ▸ h2 ▸ hpq), fun ⟨h1, h2⟩ => hnba (h1 ▸ h2 ▸ hpq)⟩
        have huv_ne : u ≠ v := fun h => hE_irr u (h ▸ huv)
        have hvw_ne : v ≠ w := fun h => hE_irr v (h ▸ hvw)
        have huw_ne : u ≠ w := fun h => hE_irr u (h ▸ huw)
        by_cases hua : u = a
        · have hvb : v ≠ b := fun h => (hnot_ab u v huv).1 ⟨hua, h⟩
          have hwb : w ≠ b := fun h => (hnot_ab u w huw).1 ⟨hua, h⟩
          simp [yL, yR, y, hua, Ne.symm (hua ▸ huv_ne), Ne.symm (hua ▸ huw_ne), hvb, hwb]
          ring
        · by_cases hub : u = b
          · have hva : v ≠ a := fun h => (hnot_ab u v huv).2 ⟨hub, h⟩
            have hwa : w ≠ a := fun h => (hnot_ab u w huw).2 ⟨hub, h⟩
            simp [yL, yR, y, hub, Ne.symm hab, Ne.symm (hub ▸ huv_ne), Ne.symm (hub ▸ huw_ne), hva, hwa]
            ring
          · by_cases hva : v = a
            · have hwb : w ≠ b := fun h => (hnot_ab v w hvw).1 ⟨hva, h⟩
              simp [yL, yR, y, hva, hua, hub, Ne.symm (hva ▸ hvw_ne), hwb]
              ring
            · by_cases hvb : v = b
              · have hwa : w ≠ a := fun h => (hnot_ab v w hvw).2 ⟨hvb, h⟩
                simp [yL, yR, y, hvb, Ne.symm hab, hua, hub, Ne.symm (hvb ▸ hvw_ne), hwa]
                ring
              · by_cases hwa : w = a
                · simp [yL, yR, y, hwa, hua, hub, hva, hvb]
                  ring
                · by_cases hwb : w = b
                  · simp [yL, yR, y, hwb, Ne.symm hab, hua, hub, hva, hvb]
                    ring
                  · simp [yL, yR, y, hua, hub, hva, hvb, hwa, hwb]
                    ring
      · simp [htri]
    dsimp [sixT3]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero (fun u _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero (fun v _ => ?_)
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_eq_zero (fun w _ => hpt u v w)
  let D : ℚ := ∑ u : Fin N, x u * δ u
  have hD_eq : D = degX E x a - degX E x b := by
    have hpt : ∀ u : Fin N, x u * δ u =
        (if E a u then x u else 0) - (if E b u then x u else 0) := by
      intro u
      have hEa : E u a ↔ E a u := ⟨hE_sym u a, hE_sym a u⟩
      have hEb : E u b ↔ E b u := ⟨hE_sym u b, hE_sym b u⟩
      dsimp [δ]
      rw [hEa, hEb]
      split_ifs <;> ring
    dsimp [D, degX]
    rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_sub_distrib]
  have htwoM_y : ∀ t : ℚ, twoM E (y t) = twoM E x + 2 * D * t := by
    intro t
    have hpt : ∀ u : Fin N, y t u * degX E (y t) u =
        x u * degX E x u + x u * δ u * t +
        (if u = a then t * degX E x a else 0) -
        (if u = b then t * degX E x b else 0) := by
      intro u
      rw [hdeg_y t u]
      by_cases hua : u = a
      · subst hua
        simp [y, hab, hδa]
        ring
      · by_cases hub : u = b
        · subst hub
          simp [y, Ne.symm hab, hδb]
          ring
        · simp [y, hua, hub]
          ring
    dsimp [twoM]
    rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_sub_distrib,
      Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Finset.sum_mul, show (∑ u : Fin N, x u * δ u) = D from rfl, hD_eq]
    ring
  have htwoM_comb :
      x b * (twoM E yL) ^ 2 + x a * (twoM E yR) ^ 2 - (x a + x b) * (twoM E x) ^ 2 =
      x a * x b * (x a + x b) * (4 * D ^ 2) := by
    have hL : twoM E yL = twoM E x + 2 * D * (- x a) := htwoM_y (- x a)
    have hR : twoM E yR = twoM E x + 2 * D * x b := htwoM_y (x b)
    rw [hL, hR]
    ring
  have hL12_comb :
      x b * L12 E yL + x a * L12 E yR - (x a + x b) * L12 E x =
      12 * x a * x b * (x a + x b) * ((∑ u : Fin N, x u * δ u ^ 2) - D ^ 2) := by
    dsimp [L12]
    linarith [hcher_comb, hsixT3_comb, htwoM_comb]
  let P : ℚ := ∑ u : Fin N, if E u a ∧ ¬ E u b then x u else 0
  let Q : ℚ := ∑ u : Fin N, if ¬ E u a ∧ E u b then x u else 0
  have hP_nonneg : 0 ≤ P := Finset.sum_nonneg (fun u _ => by split_ifs <;> [exact hx u; exact le_rfl])
  have hQ_nonneg : 0 ≤ Q := Finset.sum_nonneg (fun u _ => by split_ifs <;> [exact hx u; exact le_rfl])
  have hPQ_sum : ∑ u : Fin N, x u * δ u ^ 2 = P + Q := by
    have hpt : ∀ u : Fin N, x u * δ u ^ 2 =
        (if E u a ∧ ¬ E u b then x u else 0) + (if ¬ E u a ∧ E u b then x u else 0) := by
      intro u
      dsimp [δ]
      by_cases ha : E u a <;> by_cases hb : E u b <;> simp [ha, hb]
    rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib]
  have hD_PQ : D = P - Q := by
    have hpt : ∀ u : Fin N, x u * δ u =
        (if E u a ∧ ¬ E u b then x u else 0) - (if ¬ E u a ∧ E u b then x u else 0) := by
      intro u
      dsimp [δ]
      by_cases ha : E u a <;> by_cases hb : E u b <;> simp [ha, hb]
    dsimp [D]
    rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_sub_distrib]
  have hPQ_le_one : P + Q ≤ 1 := by
    rw [← hsum]
    dsimp [P, Q]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum (fun u _ => ?_)
    by_cases ha : E u a <;> by_cases hb : E u b <;> simp [ha, hb, hx u]
  have hquad_nonneg : 0 ≤ (∑ u : Fin N, x u * δ u ^ 2) - D ^ 2 := by
    rw [hPQ_sum, hD_PQ]
    have hident : (P + Q) - (P - Q) ^ 2 = (P + Q) * (1 - (P + Q)) + 4 * P * Q := by ring
    rw [hident]
    have h1 : 0 ≤ (P + Q) * (1 - (P + Q)) := mul_nonneg (by linarith) (by linarith)
    have h2 : 0 ≤ 4 * P * Q := by positivity
    linarith
  have hxa : 0 ≤ x a := hx a
  have hxb : 0 ≤ x b := hx b
  have hcoeff : 0 ≤ 12 * x a * x b * (x a + x b) := by positivity
  have hdiff : 0 ≤ x b * L12 E yL + x a * L12 E yR - (x a + x b) * L12 E x := by
    rw [hL12_comb]
    exact mul_nonneg hcoeff hquad_nonneg
  linarith

private theorem lagrangian_bound (E : Fin N → Fin N → Prop)
    (hE_irr : ∀ u, ¬ E u u) (hE_sym : ∀ u v, E u v → E v u)
    (k : ℕ) :
    ∀ (x : Fin N → ℚ), (supp x).card ≤ k → (∀ u, 0 ≤ x u) → (∑ u : Fin N, x u = 1) →
      4 * L12 E x ≤ 9 := by
  induction k with
  | zero =>
    intro x hcard hx hsum
    have hempty : supp x = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    have hzero : ∀ u : Fin N, x u = 0 := by
      intro u
      by_contra hne
      have : u ∈ supp x := Finset.mem_filter.mpr ⟨Finset.mem_univ u, hne⟩
      rw [hempty] at this
      exact Finset.notMem_empty u this
    have hsum0 : ∑ u : Fin N, x u = 0 := Finset.sum_eq_zero (fun u _ => hzero u)
    linarith
  | succ k ih =>
    intro x hcard hx hsum
    by_cases hcl : ∀ a ∈ supp x, ∀ b ∈ supp x, a ≠ b → E a b
    · exact clique_case E hE_irr x hx hsum hcl
    · push Not at hcl
      obtain ⟨a, haS, b, hbS, hab, hnab⟩ := hcl
      have hxa_ne : x a ≠ 0 := (Finset.mem_filter.mp haS).2
      have hxb_ne : x b ≠ 0 := (Finset.mem_filter.mp hbS).2
      have hxa_pos : 0 < x a := lt_of_le_of_ne (hx a) (Ne.symm hxa_ne)
      have hxb_pos : 0 < x b := lt_of_le_of_ne (hx b) (Ne.symm hxb_ne)
      let y : ℚ → Fin N → ℚ := fun t u =>
        if u = a then x a + t else if u = b then x b - t else x u
      let yL : Fin N → ℚ := y (- x a)
      let yR : Fin N → ℚ := y (x b)
      have hyL_nonneg : ∀ u, 0 ≤ yL u := by
        intro u
        dsimp [yL, y]
        split_ifs
        · linarith
        · linarith
        · exact hx u
      have hyR_nonneg : ∀ u, 0 ≤ yR u := by
        intro u
        dsimp [yR, y]
        split_ifs
        · linarith
        · linarith
        · exact hx u
      have hy_sum : ∀ t : ℚ, ∑ u : Fin N, y t u = 1 := by
        intro t
        have hpt : ∀ u : Fin N, y t u =
            x u + (if u = a then t else 0) - (if u = b then t else 0) := by
          intro u
          by_cases hua : u = a
          · subst hua; simp [y, hab]
          · by_cases hub : u = b
            · subst hub; simp [y, Ne.symm hab]
            · simp [y, hua, hub]
        rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_sub_distrib,
          Finset.sum_add_distrib, hsum]
        simp
      have hsuppL : supp yL ⊆ (supp x).erase a := by
        intro u hu
        have hne : yL u ≠ 0 := (Finset.mem_filter.mp hu).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
        · intro hua
          subst hua
          simp [yL, y] at hne
        · by_cases hub : u = b
          · subst hub; exact hxb_ne
          · have hua : u ≠ a := by
              intro h; subst h; simp [yL, y] at hne
            simpa [yL, y, hua, hub] using hne
      have hsuppR : supp yR ⊆ (supp x).erase b := by
        intro u hu
        have hne : yR u ≠ 0 := (Finset.mem_filter.mp hu).2
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ u, ?_⟩⟩
        · intro hub
          subst hub
          simp [yR, y, Ne.symm hab] at hne
        · by_cases hua : u = a
          · subst hua; exact hxa_ne
          · have hub : u ≠ b := by
              intro h; subst h; simp [yR, y, Ne.symm hab] at hne
            simpa [yR, y, hua, hub] using hne
      have hcardL : (supp yL).card ≤ k := by
        have h1 : (supp yL).card ≤ ((supp x).erase a).card := Finset.card_le_card hsuppL
        rw [Finset.card_erase_of_mem haS] at h1
        omega
      have hcardR : (supp yR).card ≤ k := by
        have h1 : (supp yR).card ≤ ((supp x).erase b).card := Finset.card_le_card hsuppR
        rw [Finset.card_erase_of_mem hbS] at h1
        omega
      have hbL : 4 * L12 E yL ≤ 9 := ih yL hcardL hyL_nonneg (hy_sum (- x a))
      have hbR : 4 * L12 E yR ≤ 9 := ih yR hcardR hyR_nonneg (hy_sum (x b))
      have hconv := shift_convexity E hE_irr hE_sym x hx hsum a b hab hnab
      dsimp only at hconv
      have hmul : (x a + x b) * (4 * L12 E x) ≤ (x a + x b) * 9 := by
        nlinarith
      nlinarith

end Lagrangian

private theorem part1_cubic_bound (N : ℕ) (Γ : Fin N → Fin N → Prop)
    (hirr : ∀ u, ¬ Γ u u)
    (hasym : ∀ u v, Γ u v → ¬ Γ v u) :
    let FDF : Finset (Finset (Fin N)) :=
      ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
        (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
        (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
    let arcs : ℕ :=
      (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p => Γ p.1 p.2)).card
    32 * FDF.card + 16 * arcs ≤ 3 * N ^ 3 := by
  intro FDF arcs
  by_cases hN0 : N = 0
  · subst hN0
    have hF : FDF.card = 0 := by
      have hle : FDF.card ≤ ((Finset.univ : Finset (Fin 0)).powersetCard 3).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at hle
      exact Nat.eq_zero_of_le_zero hle
    have hA : arcs = 0 := by
      dsimp [arcs]
      have hle : (((Finset.univ : Finset (Fin 0)) ×ˢ (Finset.univ : Finset (Fin 0))).filter
          (fun p => Γ p.1 p.2)).card ≤
          ((Finset.univ : Finset (Fin 0)) ×ˢ (Finset.univ : Finset (Fin 0))).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin] at hle
      exact Nat.eq_zero_of_le_zero hle
    simp [hF, hA]
  have hN_pos : 0 < N := Nat.pos_of_ne_zero hN0
  let E : Fin N → Fin N → Prop := fun u v => Γ u v ∨ Γ v u
  have hE_irr : ∀ u, ¬ E u u := fun u h => h.elim (hirr u) (hirr u)
  have hE_sym : ∀ u v, E u v → E v u := fun _ _ h => h.symm
  let All : Finset (Finset (Fin N)) := (Finset.univ : Finset (Fin N)).powersetCard 3
  let Good : Finset (Finset (Fin N)) := All.filter (fun e => ∀ u ∈ e, ∃ v ∈ e, E u v)
  let T3 : Finset (Finset (Fin N)) := All.filter (fun e => ∀ u ∈ e, ∀ v ∈ e, u ≠ v → E u v)
  let Nout : Fin N → Finset (Fin N) := fun v => Finset.univ.filter (fun w => Γ v w)
  let Nund : Fin N → Finset (Fin N) := fun v => Finset.univ.filter (fun w => E v w)
  let dout : Fin N → ℕ := fun v => (Nout v).card
  let d : Fin N → ℕ := fun v => (Nund v).card
  let Ov : Fin N → Finset (Finset (Fin N)) := fun v =>
    ((Nout v).powersetCard 2).image (fun p => insert v p)
  let O : Finset (Finset (Fin N)) := Finset.univ.biUnion Ov
  have hsum_dout : ∑ u : Fin N, dout u = arcs := by
    simp only [arcs, dout, Nout, Finset.card_filter, Finset.sum_product]
  have hsum_d : ∑ u : Fin N, d u = 2 * arcs := by
    have hdeg_split : ∀ u : Fin N, d u = dout u + (Finset.univ.filter (fun w => Γ w u)).card := by
      intro u
      have hu_eq : Nund u = Nout u ∪ Finset.univ.filter (fun w => Γ w u) := by
        ext w
        simp [Nund, Nout, E]
      have hdisj : Disjoint (Nout u) (Finset.univ.filter (fun w => Γ w u)) := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact hasym u w (Finset.mem_filter.mp hw1).2 (Finset.mem_filter.mp hw2).2
      dsimp [d, dout]
      rw [hu_eq, Finset.card_union_of_disjoint hdisj]
    rw [Finset.sum_congr rfl (fun u _ => hdeg_split u), Finset.sum_add_distrib, hsum_dout]
    have hrev : ∑ u : Fin N, (Finset.univ.filter (fun w => Γ w u)).card = arcs := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      simpa only [dout, Nout, Finset.card_filter] using hsum_dout
    rw [hrev]
    ring
  -- Step 1: O.card = ∑ v, (dout v).choose 2
  have hO_card : O.card = ∑ v : Fin N, (dout v).choose 2 := by
    have hdisj_Ov : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin N))) Ov := by
      intro v1 _ v2 _ hne
      change Disjoint (Ov v1) (Ov v2)
      rw [Finset.disjoint_left]
      intro e he1 he2
      simp only [Ov, Finset.mem_image, Finset.mem_powersetCard] at he1 he2
      obtain ⟨p1, ⟨hp1, _⟩, rfl⟩ := he1
      obtain ⟨p2, ⟨hp2, _⟩, heq⟩ := he2
      have hv2_mem : v2 ∈ insert v1 p1 := by rw [← heq]; exact Finset.mem_insert_self v2 p2
      have hv2_p1 : v2 ∈ p1 := (Finset.mem_insert.mp hv2_mem).resolve_left hne.symm
      have hv1_mem : v1 ∈ insert v2 p2 := by rw [heq]; exact Finset.mem_insert_self v1 p1
      have hv1_p2 : v1 ∈ p2 := (Finset.mem_insert.mp hv1_mem).resolve_left hne
      exact hasym v1 v2 (Finset.mem_filter.mp (hp1 hv2_p1)).2 (Finset.mem_filter.mp (hp2 hv1_p2)).2
    have hOv_card : ∀ v : Fin N, (Ov v).card = (dout v).choose 2 := by
      intro v
      dsimp [Ov]
      rw [Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard]
      · intro p1 hp1 p2 hp2 heq
        have hp1_sub : p1 ⊆ Nout v := (Finset.mem_powersetCard.mp hp1).1
        have hp2_sub : p2 ⊆ Nout v := (Finset.mem_powersetCard.mp hp2).1
        have hv1 : v ∉ p1 := fun h => hirr v (Finset.mem_filter.mp (hp1_sub h)).2
        have hv2 : v ∉ p2 := fun h => hirr v (Finset.mem_filter.mp (hp2_sub h)).2
        have h1 : (insert v p1).erase v = p1 := Finset.erase_insert hv1
        have h2 : (insert v p2).erase v = p2 := Finset.erase_insert hv2
        dsimp only at heq
        rw [← h1, ← h2, heq]
    dsimp [O]
    rw [Finset.card_biUnion (fun v1 hv1 v2 hv2 hne => hdisj_Ov hv1 hv2 hne)]
    exact Finset.sum_congr rfl (fun v _ => hOv_card v)
  -- Step 2: Good = FDF ∪ O (disjoint)
  have hmem_O : ∀ e : Finset (Fin N),
      e ∈ O ↔ e ∈ All ∧ ∃ u ∈ e, ∃ v ∈ e, ∃ w ∈ e, Γ u v ∧ Γ u w ∧ v ≠ w := by
    intro e
    constructor
    · intro he
      simp only [O, Ov, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard] at he
      obtain ⟨u, p, ⟨hp_sub, hp_card⟩, rfl⟩ := he
      have hu_not_p : u ∉ p := fun h => hirr u (Finset.mem_filter.mp (hp_sub h)).2
      have hcard : (insert u p).card = 3 := by rw [Finset.card_insert_of_notMem hu_not_p, hp_card]
      obtain ⟨v, w, hvw, rfl⟩ := Finset.card_eq_two.mp hp_card
      have huv : Γ u v := (Finset.mem_filter.mp (hp_sub (by simp))).2
      have huw : Γ u w := (Finset.mem_filter.mp (hp_sub (by simp))).2
      exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩,
        u, by simp, v, by simp, w, by simp, huv, huw, hvw⟩
    · rintro ⟨heAll, u, hu, v, hv, w, hw, huv, huw, hvw⟩
      have hcard : e.card = 3 := (Finset.mem_powersetCard.mp heAll).2
      have huv_ne : u ≠ v := fun h => hirr u (h ▸ huv)
      have huw_ne : u ≠ w := fun h => hirr u (h ▸ huw)
      let p : Finset (Fin N) := {v, w}
      have hp_sub : p ⊆ Nout u := by
        intro x hx
        simp only [p, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw⟩
      have hp_card : p.card = 2 := Finset.card_pair hvw
      have hu_not_p : u ∉ p := by simp [p, huv_ne, huw_ne]
      have he_eq : insert u p = e := by
        refine Finset.eq_of_subset_of_card_le ?_ ?_
        · intro x hx
          simp only [p, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl <;> assumption
        · rw [Finset.card_insert_of_notMem hu_not_p, hp_card, hcard]
      simp only [O, Ov, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_powersetCard]
      exact ⟨u, p, ⟨hp_sub, hp_card⟩, he_eq⟩
  have hGood_eq : Good = FDF ∪ O := by
    ext e
    rw [Finset.mem_union, hmem_O]
    simp only [Good, FDF, All, E, Finset.mem_filter]
    constructor
    · rintro ⟨heAll, hnoiso⟩
      by_cases hout : ∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w
      · exact Or.inl ⟨heAll, hnoiso, hout⟩
      · push Not at hout
        exact Or.inr ⟨heAll, hout⟩
    · rintro (⟨heAll, hnoiso, _⟩ | ⟨heAll, u, hu, v, hv, w, hw, huv, huw, hvw⟩)
      · exact ⟨heAll, hnoiso⟩
      · refine ⟨heAll, ?_⟩
        have hcard : e.card = 3 := (Finset.mem_powersetCard.mp heAll).2
        have huv_ne : u ≠ v := fun h => hirr u (h ▸ huv)
        have huw_ne : u ≠ w := fun h => hirr u (h ▸ huw)
        have he_eq : ({u, v, w} : Finset (Fin N)) = e := by
          refine Finset.eq_of_subset_of_card_le ?_ ?_
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hcard]
            · simp [hvw]
            · simp [huv_ne, huw_ne]
        intro x hx
        rw [← he_eq] at hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact ⟨v, hv, Or.inl huv⟩
        · exact ⟨u, hu, Or.inr huv⟩
        · exact ⟨u, hu, Or.inr huw⟩
  have hdisj_FO : Disjoint FDF O := by
    rw [Finset.disjoint_left]
    intro e heF heO
    obtain ⟨_, u, hu, v, hv, w, hw, huv, huw, hvw⟩ := (hmem_O e).mp heO
    exact hvw ((Finset.mem_filter.mp heF).2.2 u hu v hv w hw huv huw)
  have hGood_card : Good.card = FDF.card + ∑ v : Fin N, (dout v).choose 2 := by
    rw [hGood_eq, Finset.card_union_of_disjoint hdisj_FO, hO_card]
  -- Step 3: ∑ v, (d v).choose 2 = Good.card + 2 * T3.card
  have hcher_double : ∑ v : Fin N, (d v).choose 2 = Good.card + 2 * T3.card := by
    let P : Fin N → Finset (Fin N) → Prop := fun v e => v ∈ e ∧ ∀ w ∈ e, w ≠ v → E v w
    have hway1 : ∑ v : Fin N, ∑ e ∈ All, (if P v e then (1 : ℕ) else 0) =
        ∑ v : Fin N, (d v).choose 2 := by
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Finset.card_filter]
      have hbij : All.filter (P v) = ((Nund v).powersetCard 2).image (fun p => insert v p) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_powersetCard, All, P]
        constructor
        · rintro ⟨⟨_, hcard⟩, hv, hadj⟩
          refine ⟨e.erase v, ⟨?_, ?_⟩, Finset.insert_erase hv⟩
          · intro w hw
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ w,
              hadj w (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1⟩
          · rw [Finset.card_erase_of_mem hv, hcard]
        · rintro ⟨p, ⟨hp_sub, hp_card⟩, rfl⟩
          have hv_not_p : v ∉ p := fun h => hE_irr v (Finset.mem_filter.mp (hp_sub h)).2
          refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self v p, ?_⟩
          · rw [Finset.card_insert_of_notMem hv_not_p, hp_card]
          · intro w hw hne
            have hwp : w ∈ p := (Finset.mem_insert.mp hw).resolve_left hne
            exact (Finset.mem_filter.mp (hp_sub hwp)).2
      rw [hbij, Finset.card_image_of_injOn]
      · rw [Finset.card_powersetCard]
      · intro p1 hp1 p2 hp2 heq
        have hv1 : v ∉ p1 := fun h => hE_irr v (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hp1).1 h)).2
        have hv2 : v ∉ p2 := fun h => hE_irr v (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hp2).1 h)).2
        dsimp only at heq
        rw [← Finset.erase_insert hv1, ← Finset.erase_insert hv2, heq]
    have hway2 : ∑ e ∈ All, ∑ v : Fin N, (if P v e then (1 : ℕ) else 0) =
        Good.card + 2 * T3.card := by
      have he_val : ∀ e ∈ All,
          (∑ v : Fin N, if P v e then (1 : ℕ) else 0) =
          (if e ∈ Good then 1 else 0) + 2 * (if e ∈ T3 then 1 else 0) := by
        intro e heAll
        have hcard : e.card = 3 := (Finset.mem_powersetCard.mp heAll).2
        rw [← Finset.card_filter]
        by_cases heT : e ∈ T3
        · have heG : e ∈ Good := by
            refine Finset.mem_filter.mpr ⟨heAll, fun u hu => ?_⟩
            have hne : (e.erase u).Nonempty := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hu, hcard]; omega)
            obtain ⟨v, hv⟩ := hne
            exact ⟨v, Finset.mem_of_mem_erase hv,
              (Finset.mem_filter.mp heT).2 u hu v (Finset.mem_of_mem_erase hv) (Finset.mem_erase.mp hv).1.symm⟩
          have hfilt : Finset.univ.filter (fun v => P v e) = e := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, P]
            exact ⟨fun h => h.1, fun hv => ⟨hv, fun w hw hne =>
              (Finset.mem_filter.mp heT).2 v hv w hw hne.symm⟩⟩
          rw [hfilt, hcard]
          simp [heG, heT]
        · by_cases heG : e ∈ Good
          · have hnotT : ¬ ∀ u ∈ e, ∀ v ∈ e, u ≠ v → E u v :=
              fun h => heT (Finset.mem_filter.mpr ⟨heAll, h⟩)
            push Not at hnotT
            obtain ⟨x, hx, y, hy, hxy, hnxy⟩ := hnotT
            have hpair_sub : ({x, y} : Finset (Fin N)) ⊆ e := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption
            have hdiff_card : (e \ {x, y}).card = 1 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hpair_sub, hcard, Finset.card_pair hxy]
            obtain ⟨z, hz_diff⟩ := Finset.card_pos.mp (by omega : 0 < (e \ {x, y}).card)
            have hz : z ∈ e := (Finset.mem_sdiff.mp hz_diff).1
            have hz_not : z ∉ ({x, y} : Finset (Fin N)) := (Finset.mem_sdiff.mp hz_diff).2
            have hzx : z ≠ x := fun h => hz_not (by simp [h])
            have hzy : z ≠ y := fun h => hz_not (by simp [h])
            have he_eq : ({x, y, z} : Finset (Fin N)) = e := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl <;> assumption
              · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton, hcard]
                · simp [Ne.symm hzy]
                · simp [hxy, Ne.symm hzx]
            have hxz : E x z := by
              obtain ⟨w, hw, hxw⟩ := (Finset.mem_filter.mp heG).2 x hx
              rw [← he_eq] at hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with hwx | hwy | hwz
              · exact absurd (hwx ▸ hxw) (hE_irr x)
              · exact absurd (hwy ▸ hxw) hnxy
              · exact hwz ▸ hxw
            have hyz : E y z := by
              obtain ⟨w, hw, hyw⟩ := (Finset.mem_filter.mp heG).2 y hy
              rw [← he_eq] at hw
              simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with hwx | hwy | hwz
              · exact absurd (hE_sym y x (hwx ▸ hyw)) hnxy
              · exact absurd (hwy ▸ hyw) (hE_irr y)
              · exact hwz ▸ hyw
            have hfilt : Finset.univ.filter (fun v => P v e) = {z} := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, P]
              constructor
              · rintro ⟨hv, hadj⟩
                rw [← he_eq] at hv
                simp only [Finset.mem_insert, Finset.mem_singleton] at hv
                rcases hv with hvx | hvy | hvz
                · exact absurd (hadj y hy (hvx.symm ▸ hxy.symm)) (hvx ▸ hnxy)
                · exact absurd (hE_sym y x (hvy ▸ hadj x hx (hvy.symm ▸ hxy))) hnxy
                · exact hvz
              · intro hvz
                rw [hvz]
                refine ⟨hz, fun w hw hne => ?_⟩
                rw [← he_eq] at hw
                simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with hwx | hwy | hwz
                · exact hwx.symm ▸ hE_sym x z hxz
                · exact hwy.symm ▸ hE_sym y z hyz
                · exact absurd hwz hne
            rw [hfilt, Finset.card_singleton]
            simp [heG, heT]
          · have hnotG : ¬ ∀ u ∈ e, ∃ v ∈ e, E u v :=
              fun h => heG (Finset.mem_filter.mpr ⟨heAll, h⟩)
            push Not at hnotG
            obtain ⟨u, hu, hiso⟩ := hnotG
            have hfilt : Finset.univ.filter (fun v => P v e) = ∅ := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false, P]
              rintro ⟨hv, hadj⟩
              by_cases hvu : v = u
              · subst hvu
                have hne : (e.erase v).Nonempty :=
                  Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hv, hcard]; omega)
                obtain ⟨w, hw⟩ := hne
                exact hiso w (Finset.mem_of_mem_erase hw)
                  (hadj w (Finset.mem_of_mem_erase hw) (Finset.mem_erase.mp hw).1)
              · exact hiso v hv (hE_sym v u (hadj u hu (Ne.symm hvu)))
            rw [hfilt, Finset.card_empty]
            simp [heG, heT]
      rw [Finset.sum_congr rfl he_val, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hGsub : Good ⊆ All := Finset.filter_subset _ _
      have hTsub : T3 ⊆ All := Finset.filter_subset _ _
      rw [← Finset.card_filter, ← Finset.card_filter]
      have h1 : All.filter (fun e => e ∈ Good) = Good := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hGsub)
      have h2 : All.filter (fun e => e ∈ T3) = T3 := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr hTsub)
      rw [h1, h2]
    rw [← hway1, Finset.sum_comm, hway2]
  -- Step 4: 6 * T3.card = ∑ u, ∑ v, ∑ w, if E u v ∧ E v w ∧ E u w then 1 else 0
  have hT3_ord : 6 * T3.card =
      ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N, if E u v ∧ E v w ∧ E u w then (1 : ℕ) else 0 := by
    have hlhs : 6 * T3.card =
        ∑ e ∈ T3, ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N,
          if u ∈ e ∧ v ∈ e ∧ w ∈ e ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w then (1 : ℕ) else 0 := by
      have hper : ∀ e ∈ T3,
          (∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N,
            if u ∈ e ∧ v ∈ e ∧ w ∈ e ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w then (1 : ℕ) else 0) = 6 := by
        intro e he
        have hcard : e.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
        have hstep1 : ∀ u v : Fin N,
            (∑ w : Fin N, if u ∈ e ∧ v ∈ e ∧ w ∈ e ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w then (1 : ℕ) else 0) =
            if u ∈ e ∧ v ∈ e ∧ u ≠ v then ((e.erase u).erase v).card else 0 := by
          intro u v
          split_ifs with huv
          · rw [← Finset.card_filter]
            congr 1
            ext w
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, huv.1,
              huv.2.1, true_and]
            tauto
          · refine Finset.sum_eq_zero (fun w _ => ?_)
            split_ifs with h
            · exact absurd ⟨h.1, h.2.1, h.2.2.2.1⟩ huv
            · rfl
        rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hstep1 u v))]
        have hstep2 : ∀ u : Fin N,
            (∑ v : Fin N, if u ∈ e ∧ v ∈ e ∧ u ≠ v then ((e.erase u).erase v).card else 0) =
            if u ∈ e then 2 else 0 := by
          intro u
          split_ifs with hu
          · have hpt : ∀ v : Fin N,
                (if u ∈ e ∧ v ∈ e ∧ u ≠ v then ((e.erase u).erase v).card else 0) =
                if v ∈ e.erase u then 1 else 0 := by
              intro v
              by_cases hv : v ∈ e.erase u
              · have hv_ne : v ≠ u := (Finset.mem_erase.mp hv).1
                have hv_e : v ∈ e := (Finset.mem_erase.mp hv).2
                have hcond : u ∈ e ∧ v ∈ e ∧ u ≠ v := ⟨hu, hv_e, hv_ne.symm⟩
                split_ifs
                rw [Finset.card_erase_of_mem hv, Finset.card_erase_of_mem hu, hcard]
              · have hcond : ¬ (u ∈ e ∧ v ∈ e ∧ u ≠ v) := fun h =>
                  hv (Finset.mem_erase.mpr ⟨h.2.2.symm, h.2.1⟩)
                split_ifs
                rfl
            rw [Finset.sum_congr rfl (fun v _ => hpt v), ← Finset.card_filter,
              Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.card_erase_of_mem hu, hcard]
          · refine Finset.sum_eq_zero (fun v _ => ?_)
            split_ifs with h
            · exact absurd h.1 hu
            · rfl
        rw [Finset.sum_congr rfl (fun u _ => hstep2 u)]
        have hstep3 : (∑ u : Fin N, if u ∈ e then (2 : ℕ) else 0) = 2 * e.card := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id,
            Finset.filter_mem_eq_inter, Finset.univ_inter, mul_comm]
        rw [hstep3, hcard]
      rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm]
    rw [hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    by_cases htri : E u v ∧ E v w ∧ E u w
    · obtain ⟨huv, hvw, huw⟩ := htri
      have huv_ne : u ≠ v := fun h => hE_irr u (h ▸ huv)
      have hvw_ne : v ≠ w := fun h => hE_irr v (h ▸ hvw)
      have huw_ne : u ≠ w := fun h => hE_irr u (h ▸ huw)
      let e0 : Finset (Fin N) := {u, v, w}
      have he0_card : e0.card = 3 := by
        dsimp [e0]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hvw_ne]
        · simp [huv_ne, huw_ne]
      have he0_T3 : e0 ∈ T3 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, he0_card⟩, ?_⟩
        intro x hx y hy hxy
        simp only [e0, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hxu | hxv | hxw <;> rcases hy with hyu | hyv | hyw
        · exact absurd (hxu.trans hyu.symm) hxy
        · exact hxu.symm ▸ hyv.symm ▸ huv
        · exact hxu.symm ▸ hyw.symm ▸ huw
        · exact hxv.symm ▸ hyu.symm ▸ hE_sym u v huv
        · exact absurd (hxv.trans hyv.symm) hxy
        · exact hxv.symm ▸ hyw.symm ▸ hvw
        · exact hxw.symm ▸ hyu.symm ▸ hE_sym u w huw
        · exact hxw.symm ▸ hyv.symm ▸ hE_sym v w hvw
        · exact absurd (hxw.trans hyw.symm) hxy
      simp only [huv, hvw, huw, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single e0]
      · simp [e0, huv_ne, hvw_ne, huw_ne]
      · intro e he hne
        have hcond : ¬ (u ∈ e ∧ v ∈ e ∧ w ∈ e ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w) := by
          rintro ⟨hu, hv, hw, _, _, _⟩
          have hcard : e.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp he).1).2
          have hsub : e0 ⊆ e := by
            intro x hx
            simp only [e0, Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl <;> assumption
          exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [he0_card, hcard])).symm
        simp [hcond]
      · intro hnot
        exact absurd he0_T3 hnot
    · simp only [htri, ↓reduceIte]
      refine Finset.sum_eq_zero (fun e he => ?_)
      have hcond : ¬ (u ∈ e ∧ v ∈ e ∧ w ∈ e ∧ u ≠ v ∧ v ≠ w ∧ u ≠ w) := by
        rintro ⟨hu, hv, hw, huv_ne, hvw_ne, huw_ne⟩
        have hcl := (Finset.mem_filter.mp he).2
        exact htri ⟨hcl u hu v hv huv_ne, hcl v hv w hw hvw_ne, hcl u hu w hw huw_ne⟩
      simp [hcond]
  -- Step 5: Evaluate Lagrangian bound at uniform vector x u = 1 / N
  let x : Fin N → ℚ := fun _ => (1 : ℚ) / (N : ℚ)
  have hNq_pos : (0 : ℚ) < (N : ℚ) := Nat.cast_pos.mpr hN_pos
  have hNq_ne : (N : ℚ) ≠ 0 := ne_of_gt hNq_pos
  have hx_nonneg : ∀ u : Fin N, 0 ≤ x u := fun _ => by positivity
  have hx_sum : ∑ u : Fin N, x u = 1 := by
    dsimp [x]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hL_bound : 4 * L12 E x ≤ 9 :=
    lagrangian_bound E hE_irr hE_sym (supp x).card x le_rfl hx_nonneg hx_sum
  have hdegX_val : ∀ u : Fin N, degX E x u = (d u : ℚ) / (N : ℚ) := by
    intro u
    dsimp [degX, x, d, Nund]
    rw [Finset.card_filter]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    split_ifs <;> simp
  have hcherX_val : cherX E x = (∑ u : Fin N, (d u : ℚ) ^ 2) / (N : ℚ) ^ 3 := by
    dsimp [cherX]
    rw [Finset.sum_congr rfl (fun u _ => by rw [hdegX_val u])]
    dsimp [x]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    field_simp
  have htwoM_val : twoM E x = (2 * (arcs : ℚ)) / (N : ℚ) ^ 2 := by
    dsimp [twoM]
    rw [Finset.sum_congr rfl (fun u _ => by rw [hdegX_val u])]
    dsimp [x]
    have hsum_d_Q : (∑ u : Fin N, (d u : ℚ)) = 2 * (arcs : ℚ) := by exact_mod_cast hsum_d
    rw [← hsum_d_Q, Finset.sum_div]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    field_simp
  have hsixT3_val : sixT3 E x = (6 * (T3.card : ℚ)) / (N : ℚ) ^ 3 := by
    have hT3_Q : (6 * (T3.card : ℚ)) =
        ∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N,
          if E u v ∧ E v w ∧ E u w then (1 : ℚ) else 0 := by
      have hcast : ((6 * T3.card : ℕ) : ℚ) =
          ((∑ u : Fin N, ∑ v : Fin N, ∑ w : Fin N,
            if E u v ∧ E v w ∧ E u w then (1 : ℕ) else 0 : ℕ) : ℚ) := by
        exact_mod_cast hT3_ord
      simpa using hcast
    rw [hT3_Q]
    dsimp [sixT3, x]
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl (fun u _ =>
      Finset.sum_congr rfl (fun v _ =>
        Finset.sum_congr rfl (fun w _ => ?_)))
    split_ifs
    · field_simp
    · simp
  -- Step 6: Combine everything in ℚ
  have hCS_Q : (arcs : ℚ) ^ 2 ≤ (N : ℚ) * ∑ u : Fin N, (dout u : ℚ) ^ 2 := by
    have hCS := cauchy_schwarz_fin dout
    rw [hsum_dout] at hCS
    exact_mod_cast hCS
  have hchoose_d : (2 : ℚ) * ∑ u : Fin N, ((d u).choose 2 : ℚ) =
      (∑ u : Fin N, (d u : ℚ) ^ 2) - 2 * (arcs : ℚ) := by
    have h1 : ∀ u : Fin N, (2 : ℚ) * ((d u).choose 2 : ℚ) = (d u : ℚ) ^ 2 - (d u : ℚ) := by
      intro u
      have hZ := choose_two_int (d u)
      have hQ : (2 : ℚ) * ((d u).choose 2 : ℚ) = (d u : ℚ) * ((d u : ℚ) - 1) := by exact_mod_cast hZ
      linarith
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_sub_distrib]
    have hsum_d_Q : (∑ u : Fin N, (d u : ℚ)) = 2 * (arcs : ℚ) := by exact_mod_cast hsum_d
    rw [hsum_d_Q]
  have hchoose_dout : (2 : ℚ) * ∑ u : Fin N, ((dout u).choose 2 : ℚ) =
      (∑ u : Fin N, (dout u : ℚ) ^ 2) - (arcs : ℚ) := by
    have h1 : ∀ u : Fin N, (2 : ℚ) * ((dout u).choose 2 : ℚ) = (dout u : ℚ) ^ 2 - (dout u : ℚ) := by
      intro u
      have hZ := choose_two_int (dout u)
      have hQ : (2 : ℚ) * ((dout u).choose 2 : ℚ) = (dout u : ℚ) * ((dout u : ℚ) - 1) := by exact_mod_cast hZ
      linarith
    rw [Finset.mul_sum, Finset.sum_congr rfl (fun u _ => h1 u), Finset.sum_sub_distrib]
    have hsum_dout_Q : (∑ u : Fin N, (dout u : ℚ)) = (arcs : ℚ) := by exact_mod_cast hsum_dout
    rw [hsum_dout_Q]
  have hGood_Q : (Good.card : ℚ) = (FDF.card : ℚ) + ∑ u : Fin N, ((dout u).choose 2 : ℚ) := by
    exact_mod_cast hGood_card
  have hcher_Q : (∑ u : Fin N, ((d u).choose 2 : ℚ)) = (Good.card : ℚ) + 2 * (T3.card : ℚ) := by
    exact_mod_cast hcher_double
  have hFDF_id : 2 * (FDF.card : ℚ) + (arcs : ℚ) =
      (∑ u : Fin N, (d u : ℚ) ^ 2) - 4 * (T3.card : ℚ) - (∑ u : Fin N, (dout u : ℚ) ^ 2) := by
    linarith [hGood_Q, hcher_Q, hchoose_d, hchoose_dout]
  have hL_scaled : 48 * (∑ u : Fin N, (d u : ℚ) ^ 2) - 192 * (T3.card : ℚ) -
      48 * ((arcs : ℚ) ^ 2 / (N : ℚ)) ≤ 9 * (N : ℚ) ^ 3 := by
    have hmul : (N : ℚ) ^ 3 * (4 * L12 E x) ≤ (N : ℚ) ^ 3 * 9 :=
      mul_le_mul_of_nonneg_left hL_bound (by positivity)
    have hlhs_eq : (N : ℚ) ^ 3 * (4 * L12 E x) =
        48 * (∑ u : Fin N, (d u : ℚ) ^ 2) - 192 * (T3.card : ℚ) -
          48 * ((arcs : ℚ) ^ 2 / (N : ℚ)) := by
      dsimp [L12]
      rw [hcherX_val, hsixT3_val, htwoM_val]
      field_simp
      ring
    linarith
  have hCS_div : (arcs : ℚ) ^ 2 / (N : ℚ) ≤ ∑ u : Fin N, (dout u : ℚ) ^ 2 := by
    rw [div_le_iff₀ hNq_pos]
    linarith
  have hfinal_Q : ((32 * FDF.card + 16 * arcs : ℕ) : ℚ) ≤ ((3 * N ^ 3 : ℕ) : ℚ) := by
    push_cast
    linarith [hFDF_id, hL_scaled, hCS_div]
  exact_mod_cast hfinal_Q

private theorem part2_asymptotic (p q : ℕ) (hq : 0 < q) (hpq : 9 * q < 16 * p) :
    ∃ N0 : ℕ, ∀ (N : ℕ), N0 ≤ N →
      ∀ Γ : Fin N → Fin N → Prop,
        (∀ u, ¬ Γ u u) →
        (∀ u v, Γ u v → ¬ Γ v u) →
        let FDF : Finset (Finset (Fin N)) :=
          ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
            (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
            (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
        q * FDF.card ≤ p * N.choose 3 := by
  refine ⟨48 * p + 3, ?_⟩
  intro N hN Γ hirr hasym FDF
  have h1 := part1_cubic_bound N Γ hirr hasym
  dsimp only [FDF] at h1 ⊢
  have hFDF32 : 32 * FDF.card ≤ 3 * N ^ 3 := by
    dsimp only [FDF]
    omega
  have hchoose : (6 : ℤ) * (N.choose 3 : ℤ) = (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) :=
    choose_three_int N
  have hdiff_ge : (1 : ℤ) ≤ 16 * (p : ℤ) - 9 * (q : ℤ) := by
    have : (9 * q : ℤ) < (16 * p : ℤ) := by exact_mod_cast hpq
    linarith
  have hN_Z : 48 * (p : ℤ) ≤ (N : ℤ) := by
    have : 48 * p ≤ N := by omega
    exact_mod_cast this
  have hN_nonneg : (0 : ℤ) ≤ (N : ℤ) := Int.natCast_nonneg N
  have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) := Int.natCast_nonneg p
  have hpoly : (9 : ℤ) * (q : ℤ) * (N : ℤ) ^ 3 ≤
      16 * (p : ℤ) * (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) := by
    have hbracket : (0 : ℤ) ≤ (16 * (p : ℤ) - 9 * (q : ℤ)) * (N : ℤ) - 48 * (p : ℤ) := by
      nlinarith
    have hident : 16 * (p : ℤ) * (N : ℤ) * ((N : ℤ) - 1) * ((N : ℤ) - 2) -
        9 * (q : ℤ) * (N : ℤ) ^ 3 =
        (N : ℤ) * (((16 * (p : ℤ) - 9 * (q : ℤ)) * (N : ℤ) - 48 * (p : ℤ)) * (N : ℤ) +
          32 * (p : ℤ)) := by ring
    have hnonneg : (0 : ℤ) ≤ (N : ℤ) *
        (((16 * (p : ℤ) - 9 * (q : ℤ)) * (N : ℤ) - 48 * (p : ℤ)) * (N : ℤ) + 32 * (p : ℤ)) :=
      mul_nonneg hN_nonneg (add_nonneg (mul_nonneg hbracket hN_nonneg) (by linarith))
    linarith
  have hFDF_Z : (32 : ℤ) * (FDF.card : ℤ) ≤ 3 * (N : ℤ) ^ 3 := by exact_mod_cast hFDF32
  have hq_nonneg : (0 : ℤ) ≤ (q : ℤ) := Int.natCast_nonneg q
  have h192 : (192 : ℤ) * ((q : ℤ) * (FDF.card : ℤ)) ≤ (192 : ℤ) * ((p : ℤ) * (N.choose 3 : ℤ)) := by
    have hstep1 : (192 : ℤ) * ((q : ℤ) * (FDF.card : ℤ)) ≤ 18 * (q : ℤ) * (N : ℤ) ^ 3 := by
      nlinarith
    have hstep2 : 18 * (q : ℤ) * (N : ℤ) ^ 3 ≤ (192 : ℤ) * ((p : ℤ) * (N.choose 3 : ℤ)) := by
      have : (192 : ℤ) * ((p : ℤ) * (N.choose 3 : ℤ)) =
          32 * (p : ℤ) * ((6 : ℤ) * (N.choose 3 : ℤ)) := by ring
      rw [this, hchoose]
      linarith
    linarith
  have hfinal_Z : ((q * FDF.card : ℕ) : ℤ) ≤ ((p * N.choose 3 : ℕ) : ℤ) := by
    push_cast
    linarith
  exact_mod_cast hfinal_Z

end FonDerFlaassNineSixteenthsAux

theorem Conjectures.TuranHypergraphs.FonDerFlaassNineSixteenthsBound : by
  classical
  exact
    (∀ (N : ℕ) (Γ : Fin N → Fin N → Prop),
      (∀ u, ¬ Γ u u) →
      (∀ u v, Γ u v → ¬ Γ v u) →
      let FDF : Finset (Finset (Fin N)) :=
        ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
          (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
          (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
      let arcs : ℕ :=
        (((Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N))).filter (fun p => Γ p.1 p.2)).card
      32 * FDF.card + 16 * arcs ≤ 3 * N ^ 3) ∧
    (∀ (p q : ℕ), 0 < q → 9 * q < 16 * p →
      ∃ N0 : ℕ, ∀ (N : ℕ), N0 ≤ N →
        ∀ Γ : Fin N → Fin N → Prop,
          (∀ u, ¬ Γ u u) →
          (∀ u v, Γ u v → ¬ Γ v u) →
          let FDF : Finset (Finset (Fin N)) :=
            ((Finset.univ : Finset (Fin N)).powersetCard 3).filter (fun e =>
              (∀ u ∈ e, ∃ v ∈ e, Γ u v ∨ Γ v u) ∧
              (∀ u ∈ e, ∀ v ∈ e, ∀ w ∈ e, Γ u v → Γ u w → v = w))
          q * FDF.card ≤ p * N.choose 3) := by
  refine ⟨?_, ?_⟩
  · intro N Γ hirr hasym
    exact FonDerFlaassNineSixteenthsAux.part1_cubic_bound N Γ hirr hasym
  · intro p q hq hpq
    exact FonDerFlaassNineSixteenthsAux.part2_asymptotic p q hq hpq
