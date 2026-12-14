import Conjectures.Goldbach.BeyondSquareRootDiagonalSummandResidues.Core

/- Coordinates 0 through 5 encode the three independent pairs, 6 is x,
7 and 8 are the two copies of t. The extra shift s permits the same
rows to handle the first factor of each Cauchy inequality. -/
namespace GBDiag.MF

inductive Side where
  | u (i j k : Bool)
  | a (r j k : Bool)
  | b (r i k : Bool)
  | c (r i j : Bool)
  deriving DecidableEq

abbrev Triple := Bool × Bool × Bool
abbrev Right := Bool × Triple
abbrev Row := Side ⊕ Right

structure Shape (F : Type) where
  slope : F
  copy : F
  u : F
  v : F
  w : F

section Forms
variable {F : Type} [CommRing F]

def pick (i : Bool) (x : F) : F := if i then x else 0

def side (h g : F) : Side → Shape F
  | .u i j k => ⟨0, 0, pick i (-h), pick j (-g), pick k (-(h + g))⟩
  | .a r j k => ⟨h, pick r h, 0, pick j (h - g), pick k (-g)⟩
  | .b r i k => ⟨g, pick r g, pick i (g - h), 0, pick k (-h)⟩
  | .c r i j => ⟨h + g, pick r (h + g), pick i g, pick j h, 0⟩

def rside (F : Type) [CommRing F] (r : Right) : Shape F :=
  ⟨1, pick r.1 1, pick r.2.1 1, pick r.2.2.1 1, pick r.2.2.2 1⟩

def vec (W V c h g s : F) : Row → Fin 9 → F
  | .inl r =>
    let l := side h g r
    ![-(W * V * c * l.u), W * V * c * l.u, -(W * V * l.v), W * V * l.v,
      -(W * V * l.w), W * V * l.w, W, W * V * (l.slope - l.copy - s), W * V * l.copy]
  | .inr r =>
    let l := rside F r
    ![-(V * c * l.u), V * c * l.u, -(V * l.v), V * l.v,
      -(V * l.w), V * l.w, 0, V * (1 - l.copy), V * l.copy]

def addr (W V a b h g s : F) (z₁ z₂ z₃ x t t' : F) : Row → F
  | .inl r =>
    let l := side h g r
    W * (x + (l.slope - s) * (V * t + a) + l.copy * (V * (t' - t)) +
      l.u * V * z₁ + l.v * V * z₂ + l.w * V * z₃) + b
  | .inr r =>
    let l := rside F r
    V * (t + l.copy * (t' - t) + l.u * z₁ + l.v * z₂ + l.w * z₃) + a

def form (W V a b c h g s : F) (r : Row) (y : Fin 9 → F) : F :=
  addr W V a b h g s (c * (y 1 - y 0)) (y 3 - y 2) (y 5 - y 4)
    (y 6) (y 7) (y 8) r

def wh (W V : ℕ) : Row → ℕ
  | .inl _ => W
  | .inr _ => V

def plusOne : Row → Bool
  | .inl _ => true
  | .inr _ => false

theorem cast_form (p W V a b c : ℕ) (h g s : ℤ) (r : Row) (y : Fin 9 → ℤ) :
    ((form W V a b c h g s r y : ℤ) : ZMod p) =
      form (F := ZMod p) W V a b c (h : ZMod p) g s r (fun i => (y i : ZMod p)) := by
  cases r with
  | inl r => cases r <;> simp [form, addr, side, pick, apply_ite (Int.cast (R := ZMod p))]
  | inr r => simp [form, addr, rside, pick, apply_ite (Int.cast (R := ZMod p))]

theorem form_eq (W V a b c h g s : F) (r : Row) (y : Fin 9 → F) :
    form W V a b c h g s r y =
      form W V a b c h g s r 0 + ∑ i, y i * vec W V c h g s r i := by
  cases r <;> simp [form, addr, vec, Fin.sum_univ_succ] <;> ring

theorem increment (W V a b c h g s : F) (r : Row) (i : Fin 9) (y : Fin 9 → F) (x : F) :
    form W V a b c h g s r (Function.update y i x) =
      form W V a b c h g s r y + (x - y i) * vec W V c h g s r i := by
  rw [form_eq, form_eq W V a b c h g s r y]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => y j * vec W V c h g s r j) (Finset.mem_univ i)]
  rw [Function.update_self]
  have he : (∑ j ∈ Finset.univ.erase i, Function.update y i x j * vec W V c h g s r j) =
      ∑ j ∈ Finset.univ.erase i, y j * vec W V c h g s r j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [he]
  ring

end Forms

section Rank
variable {F : Type} [Field F]

private theorem pick_iff {x : F} (hx : x ≠ 0) (i j : Bool) :
    pick i x = pick j x ↔ i = j := by
  cases i <;> cases j <;> simp [pick, hx, Ne.symm hx]

private theorem side_inj {h g : F} (hhg : h * g * (h + g) * (h - g) ≠ 0) :
    Function.Injective (side h g) := by
  simp only [mul_ne_zero_iff] at hhg
  obtain ⟨⟨⟨hh,hg⟩,hplus⟩,hsub⟩ := hhg
  have hne := sub_ne_zero.mp hsub
  have hrev := sub_ne_zero.mpr hne.symm
  intro i j he
  cases i <;> cases j <;>
    simp [-neg_add_rev, side, pick_iff hplus, pick_iff hh, pick_iff hg, pick_iff hsub,
      pick_iff hrev, pick_iff (neg_ne_zero.mpr hh), pick_iff (neg_ne_zero.mpr hg),
      pick_iff (neg_ne_zero.mpr hplus), hh, hg, hplus, hne, Ne.symm hh,
      Ne.symm hg, Ne.symm hplus, Ne.symm hne] at he ⊢
  all_goals exact he

private theorem rside_inj : Function.Injective (rside F) := by
  rintro ⟨r,i,j,k⟩ ⟨r',i',j',k'⟩ h
  simpa [rside, pick_iff (one_ne_zero (α := F))] using h

private theorem right_sum (W V c h g s : F) (r : Right) :
    vec W V c h g s (.inr r) 7 + vec W V c h g s (.inr r) 8 = V := by
  simp [vec]
  ring

theorem pivot {W V : F} (c h g s : F) (r : Row)
    (hr : (match r with | .inl _ => W | .inr _ => V) ≠ 0) :
    ∃ i, vec W V c h g s r i ≠ 0 := by
  cases r with
  | inl r => exact ⟨6, hr⟩
  | inr r =>
    by_contra! hall
    exact hr ((right_sum W V c h g s r).symm.trans (by rw [hall, hall, add_zero]))

private theorem eq_left {W V c h g : F} (s : F) (i j : Side)
    (hW : W ≠ 0) (hV : V ≠ 0) (hc : c ≠ 0) (hhg : h * g * (h + g) * (h - g) ≠ 0)
    (he : ∀ k, vec W V c h g s (.inl i) k = vec W V c h g s (.inl j) k) : i = j := by
  have hprod := mul_ne_zero hW hV
  have hu : (side h g i).u = (side h g j).u :=
    mul_left_cancel₀ (mul_ne_zero hprod hc) (he 1)
  have hv : (side h g i).v = (side h g j).v := mul_left_cancel₀ hprod (he 3)
  have hw : (side h g i).w = (side h g j).w := mul_left_cancel₀ hprod (he 5)
  have hb : (side h g i).copy = (side h g j).copy := mul_left_cancel₀ hprod (he 8)
  have ha : (side h g i).slope - (side h g i).copy - s =
      (side h g j).slope - (side h g j).copy - s := mul_left_cancel₀ hprod (he 7)
  rw [hb, sub_left_inj, sub_left_inj] at ha
  apply side_inj hhg
  change Shape.mk (side h g i).slope (side h g i).copy (side h g i).u
    (side h g i).v (side h g i).w = _
  rw [ha, hb, hu, hv, hw]

private theorem eq_right {W V c h g : F} (s : F) (i j : Right)
    (hV : V ≠ 0) (hc : c ≠ 0)
    (he : ∀ k, vec W V c h g s (.inr i) k = vec W V c h g s (.inr j) k) : i = j := by
  have hu : (rside F i).u = (rside F j).u := mul_left_cancel₀ (mul_ne_zero hV hc) (he 1)
  have hv : (rside F i).v = (rside F j).v := mul_left_cancel₀ hV (he 3)
  have hw : (rside F i).w = (rside F j).w := mul_left_cancel₀ hV (he 5)
  have hb : (rside F i).copy = (rside F j).copy := mul_left_cancel₀ hV (he 8)
  apply (rside_inj (F := F))
  change Shape.mk 1 (rside F i).copy (rside F i).u (rside F i).v (rside F i).w = _
  rw [hu, hv, hw, hb]
  rfl

theorem rank_two {W V c h g : F} (s : F) (i j : Row)
    (hi : (match i with | .inl _ => W | .inr _ => V) ≠ 0)
    (hj : (match j with | .inl _ => W | .inr _ => V) ≠ 0)
    (hV : V ≠ 0) (hc : c ≠ 0) (hhg : h * g * (h + g) * (h - g) ≠ 0)
    (hne : i ≠ j) :
    ∃ k l, k ≠ l ∧ vec W V c h g s i k * vec W V c h g s j l -
      vec W V c h g s i l * vec W V c h g s j k ≠ 0 := by
  by_contra! hd
  have he : ∀ k l, vec W V c h g s i k * vec W V c h g s j l =
      vec W V c h g s i l * vec W V c h g s j k := by
    intro k l
    by_cases hk : k = l
    · rw [hk]
    · exact sub_eq_zero.mp (hd k l hk)
  clear hd
  cases i with
  | inl i =>
    change W ≠ 0 at hi
    cases j with
    | inl j =>
      apply hne
      congr 1
      apply eq_left s i j hi hV hc hhg
      intro k
      have hx : W * vec W V c h g s (.inl j) k =
          vec W V c h g s (.inl i) k * W := he 6 k
      rw [mul_comm _ W] at hx
      exact mul_left_cancel₀ hi hx.symm
    | inr j =>
      obtain ⟨k,hk⟩ := pivot (W := W) (V := V) c h g s (.inr j) hj
      have hx : W * vec W V c h g s (.inr j) k =
          vec W V c h g s (.inl i) k * 0 := he 6 k
      exact mul_ne_zero hi hk (hx.trans (mul_zero _))
  | inr i =>
    cases j with
    | inl j =>
      change W ≠ 0 at hj
      obtain ⟨k,hk⟩ := pivot (W := W) (V := V) c h g s (.inr i) hi
      have hx : vec W V c h g s (.inr i) k * W =
          0 * vec W V c h g s (.inl j) k := he k 6
      exact mul_ne_zero hk hj (hx.trans (zero_mul _))
    | inr j =>
      apply hne
      congr 1
      apply eq_right (W := W) (h := h) (g := g) s i j hV hc
      intro k
      have hx := congrArg₂ (· + ·) (he 7 k) (he 8 k)
      rw [← add_mul, ← mul_add, right_sum, right_sum, mul_comm _ V] at hx
      exact mul_left_cancel₀ hV hx.symm

end Rank
end GBDiag.MF
