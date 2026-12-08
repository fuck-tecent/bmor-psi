import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Clean-Room Refutation of Erdos Problem 503

At dimension d = 6, Blokhuis bound is C(6 + 2, 2) = C(8, 2) = 28.
The 27 vertices of the Schlafli polytope (Gosset 2_21) in R^6 lie on the sphere
of radius 4 centered at the origin and form a spherical 2-distance set with
squared pairwise distances 24 and 48 (classical D_5 cross-section 1 + 10 + 16,
as in Lisonek 1997):
  - 1 apex: (0, 0, 0, 0, 0, 4)
  - 10 orthoplex vertices: permutations of (+-2 * sqrt 3, 0, 0, 0, 0) with sixth coordinate -2
  - 16 half-cube vertices: (+-sqrt 3)^5 with even parity of +1 signs and sixth coordinate 1
Adjoining the origin (0, 0, 0, 0, 0, 0) yields 28 distinct points in R^6 whose
every triple determines an isosceles triangle (by equal radius 4 whenever the origin
appears, and by pigeonhole on {24, 48} whenever all three points are distinct on the sphere).
-/

namespace ErdosP503Proof

private abbrev Coord := (Fin 5 → ℤ) × ℤ

private noncomputable def embed (p : Coord) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 (fun i : Fin 6 =>
    if h : i.val < 5 then (p.1 ⟨i.val, h⟩ : ℝ) * Real.sqrt 3 else (p.2 : ℝ))

private lemma embed_castSucc (p : Coord) (i : Fin 5) :
    embed p i.castSucc = (p.1 i : ℝ) * Real.sqrt 3 := by
  change (if h : i.castSucc.val < 5 then (p.1 ⟨i.castSucc.val, h⟩ : ℝ) * Real.sqrt 3
    else (p.2 : ℝ)) = _
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]

private lemma embed_last (p : Coord) :
    embed p (Fin.last 5) = (p.2 : ℝ) := by
  change (if h : (Fin.last 5).val < 5 then (p.1 ⟨(Fin.last 5).val, h⟩ : ℝ) * Real.sqrt 3
    else (p.2 : ℝ)) = _
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]

private def qdist (p q : Coord) : ℤ :=
  3 * (∑ i : Fin 5, (p.1 i - q.1 i) ^ 2) + (p.2 - q.2) ^ 2

private lemma qdist_comm (p q : Coord) : qdist p q = qdist q p := by
  unfold qdist
  congr 1
  · congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  · ring

private lemma dist_sq_embed (p q : Coord) :
    dist (embed p) (embed q) ^ 2 = (qdist p q : ℝ) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_castSucc]
  simp only [Real.dist_eq, sq_abs, embed_castSucc, embed_last]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hterm : ∀ i : Fin 5,
      ((p.1 i : ℝ) * Real.sqrt 3 - (q.1 i : ℝ) * Real.sqrt 3) ^ 2 =
        3 * ((p.1 i : ℝ) - (q.1 i : ℝ)) ^ 2 := by
    intro i
    calc ((p.1 i : ℝ) * Real.sqrt 3 - (q.1 i : ℝ) * Real.sqrt 3) ^ 2
        = ((p.1 i : ℝ) - (q.1 i : ℝ)) ^ 2 * Real.sqrt 3 ^ 2 := by ring
      _ = 3 * ((p.1 i : ℝ) - (q.1 i : ℝ)) ^ 2 := by rw [hsq]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  unfold qdist
  push_cast
  rfl

private lemma dist_eq_of_qdist_eq {p q r s : Coord} (h : qdist p q = qdist r s) :
    dist (embed p) (embed q) = dist (embed r) (embed s) := by
  have hsq : dist (embed p) (embed q) ^ 2 = dist (embed r) (embed s) ^ 2 := by
    rw [dist_sq_embed, dist_sq_embed, h]
  nlinarith [dist_nonneg (x := embed p) (y := embed q),
    dist_nonneg (x := embed r) (y := embed s)]

private lemma embed_injective : Function.Injective embed := by
  intro p q hpq
  have hlast : p.2 = q.2 := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v (Fin.last 5)) hpq
    simp only [embed_last] at h
    exact Int.cast_injective h
  have hfst : p.1 = q.1 := by
    funext i
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 6) => v i.castSucc) hpq
    simp only [embed_castSucc] at h
    have hs : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    exact Int.cast_injective (mul_right_cancel₀ hs h)
  exact Prod.ext hfst hlast

private abbrev SphereIdx := Unit ⊕ ((Fin 5 × Bool) ⊕ (Fin 4 → Bool))
private abbrev PtIdx := Option SphereIdx

private def sgn (b : Bool) : ℤ := if b then 1 else -1

private lemma sgn_sq (b : Bool) : sgn b ^ 2 = 1 := by
  cases b <;> decide

private lemma sgn_injective : Function.Injective sgn := by
  intro a b h
  cases a <;> cases b <;> simp [sgn] at h ⊢

private lemma sgn_sub_sq (a b : Bool) :
    (sgn a - sgn b) ^ 2 = if xor a b then 4 else 0 := by
  cases a <;> cases b <;> decide

private def extBool (g : Fin 4 → Bool) (i : Fin 5) : Bool :=
  if h : i.val < 4 then g ⟨i.val, h⟩
  else xor (g 0) (xor (g 1) (xor (g 2) (g 3)))

private lemma extBool_castSucc (g : Fin 4 → Bool) (i : Fin 4) :
    extBool g i.castSucc = g i := by
  unfold extBool
  simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]

private lemma extBool_last (g : Fin 4 → Bool) :
    extBool g (Fin.last 4) = xor (g 0) (xor (g 1) (xor (g 2) (g 3))) := by
  unfold extBool
  simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]

private def originPt : Coord := (fun _ => 0, 0)
private def apexPt : Coord := (fun _ => 0, 4)

private def orthoPt (k : Fin 5) (b : Bool) : Coord :=
  (fun i => if i = k then 2 * sgn b else 0, -2)

private def demiPt (g : Fin 4 → Bool) : Coord :=
  (fun i => sgn (extBool g i), 1)

private def sphereCoord : SphereIdx → Coord :=
  Sum.elim (fun _ => apexPt) (Sum.elim (fun kb => orthoPt kb.1 kb.2) demiPt)

private def ptCoord : PtIdx → Coord :=
  Option.rec originPt sphereCoord

private lemma sum_ortho_sq (k : Fin 5) (b : Bool) :
    ∑ i : Fin 5, (if i = k then 2 * sgn b else 0) ^ 2 = 4 := by
  rw [Finset.sum_eq_single k]
  · simp only [ite_true]
    calc (2 * sgn b) ^ 2 = 4 * sgn b ^ 2 := by ring
      _ = 4 := by rw [sgn_sq]; ring
  · intro i _ hik
    simp [hik]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

private lemma sum_demi_sq (g : Fin 4 → Bool) :
    ∑ i : Fin 5, sgn (extBool g i) ^ 2 = 5 := by
  simp [sgn_sq]

private lemma qdist_origin_sphere (u : SphereIdx) :
    qdist originPt (sphereCoord u) = 16 := by
  rcases u with ⟨⟩ | (⟨k, b⟩ | g)
  · simp [qdist, sphereCoord, originPt, apexPt]
  · simp only [qdist, sphereCoord, Sum.elim_inr, Sum.elim_inl, originPt, orthoPt, zero_sub,
      neg_sq]
    rw [sum_ortho_sq]
    norm_num
  · simp only [qdist, sphereCoord, Sum.elim_inr, originPt, demiPt, zero_sub, neg_sq]
    rw [sum_demi_sq]
    norm_num

private lemma qdist_apex_ortho (k : Fin 5) (b : Bool) :
    qdist apexPt (orthoPt k b) = 48 := by
  simp only [qdist, apexPt, orthoPt, zero_sub, neg_sq]
  rw [sum_ortho_sq]
  norm_num

private lemma qdist_apex_demi (g : Fin 4 → Bool) :
    qdist apexPt (demiPt g) = 24 := by
  simp only [qdist, apexPt, demiPt, zero_sub, neg_sq]
  rw [sum_demi_sq]
  norm_num

private lemma qdist_ortho_ortho {k1 k2 : Fin 5} {b1 b2 : Bool} (hne : (k1, b1) ≠ (k2, b2)) :
    qdist (orthoPt k1 b1) (orthoPt k2 b2) = 24 ∨
      qdist (orthoPt k1 b1) (orthoPt k2 b2) = 48 := by
  by_cases hk : k1 = k2
  · subst hk
    have hb : b1 ≠ b2 := fun h => hne (Prod.ext rfl h)
    right
    unfold qdist orthoPt
    have hsum : ∑ i : Fin 5,
        ((if i = k1 then 2 * sgn b1 else 0) - (if i = k1 then 2 * sgn b2 else 0)) ^ 2 = 16 := by
      rw [Finset.sum_eq_single k1]
      · simp only [ite_true]
        cases b1 <;> cases b2 <;> first | exact absurd rfl hb | (simp only [sgn]; norm_num)
      · intro i _ hik
        simp [hik]
      · intro hmem
        exact absurd (Finset.mem_univ k1) hmem
    rw [hsum]
    norm_num
  · left
    unfold qdist orthoPt
    have hterm : ∀ i : Fin 5,
        ((if i = k1 then 2 * sgn b1 else 0) - (if i = k2 then 2 * sgn b2 else 0)) ^ 2 =
          (if i = k1 then 2 * sgn b1 else 0) ^ 2 + (if i = k2 then 2 * sgn b2 else 0) ^ 2 := by
      intro i
      by_cases hi : i = k1
      · subst hi
        simp [hk]
      · simp [hi]
    simp_rw [hterm, Finset.sum_add_distrib, sum_ortho_sq]
    norm_num

private lemma qdist_ortho_demi (k : Fin 5) (b : Bool) (g : Fin 4 → Bool) :
    qdist (orthoPt k b) (demiPt g) = 24 ∨
      qdist (orthoPt k b) (demiPt g) = 48 := by
  unfold qdist orthoPt demiPt
  have hterm : ∀ i : Fin 5,
      ((if i = k then 2 * sgn b else 0) - sgn (extBool g i)) ^ 2 =
        (if i = k then (2 * sgn b - sgn (extBool g k)) ^ 2 - 1 else 0) + 1 := by
    intro i
    by_cases hi : i = k
    · subst hi
      simp
    · simp [hi, sgn_sq]
  have hsum : ∑ i : Fin 5,
      ((if i = k then 2 * sgn b else 0) - sgn (extBool g i)) ^ 2 =
        (2 * sgn b - sgn (extBool g k)) ^ 2 + 4 := by
    simp_rw [hterm, Finset.sum_add_distrib]
    have h1 : ∑ i : Fin 5,
        (if i = k then (2 * sgn b - sgn (extBool g k)) ^ 2 - 1 else 0) =
          (2 * sgn b - sgn (extBool g k)) ^ 2 - 1 := by
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [h1]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hsum]
  cases b <;> cases extBool g k <;> simp only [sgn] <;> norm_num

private lemma xor_pair (a1 a2 b1 b2 : Bool) :
    xor (xor a1 b1) (xor a2 b2) = xor (xor a1 a2) (xor b1 b2) := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> rfl

private lemma xor_quad (a1 b1 c1 d1 a2 b2 c2 d2 : Bool) :
    xor (xor a1 (xor b1 (xor c1 d1))) (xor a2 (xor b2 (xor c2 d2))) =
      xor (xor a1 a2) (xor (xor b1 b2) (xor (xor c1 c2) (xor d1 d2))) := by
  rw [xor_pair a1 a2, xor_pair b1 b2, xor_pair c1 c2]

private lemma eq_of_xor_ne_true {a b : Bool} (h : xor a b ≠ true) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd rfl h

private lemma even_hamming_weight (a b c d : Bool)
    (hne : a = true ∨ b = true ∨ c = true ∨ d = true) :
    (if a then (4 : ℤ) else 0) + (if b then 4 else 0) + (if c then 4 else 0) +
      (if d then 4 else 0) + (if xor a (xor b (xor c d)) then 4 else 0) = 8 ∨
    (if a then (4 : ℤ) else 0) + (if b then 4 else 0) + (if c then 4 else 0) +
      (if d then 4 else 0) + (if xor a (xor b (xor c d)) then 4 else 0) = 16 := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    first | exact absurd hne (by decide) | decide

private lemma sum_fin5 (f : Fin 5 → ℤ) :
    ∑ i : Fin 5, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp only [Fin.sum_univ_castSucc, Fin.sum_univ_zero, zero_add]
  rfl

private lemma qdist_demi_demi {g1 g2 : Fin 4 → Bool} (hne : g1 ≠ g2) :
    qdist (demiPt g1) (demiPt g2) = 24 ∨
      qdist (demiPt g1) (demiPt g2) = 48 := by
  unfold qdist demiPt
  simp_rw [sgn_sub_sq, sum_fin5]
  have h0 : extBool g1 0 = g1 0 := extBool_castSucc g1 0
  have h1 : extBool g1 1 = g1 1 := extBool_castSucc g1 1
  have h2 : extBool g1 2 = g1 2 := extBool_castSucc g1 2
  have h3 : extBool g1 3 = g1 3 := extBool_castSucc g1 3
  have h4 : extBool g1 4 = xor (g1 0) (xor (g1 1) (xor (g1 2) (g1 3))) := extBool_last g1
  have k0 : extBool g2 0 = g2 0 := extBool_castSucc g2 0
  have k1 : extBool g2 1 = g2 1 := extBool_castSucc g2 1
  have k2 : extBool g2 2 = g2 2 := extBool_castSucc g2 2
  have k3 : extBool g2 3 = g2 3 := extBool_castSucc g2 3
  have k4 : extBool g2 4 = xor (g2 0) (xor (g2 1) (xor (g2 2) (g2 3))) := extBool_last g2
  rw [h0, h1, h2, h3, h4, k0, k1, k2, k3, k4, xor_quad]
  have hdiff : xor (g1 0) (g2 0) = true ∨ xor (g1 1) (g2 1) = true ∨
      xor (g1 2) (g2 2) = true ∨ xor (g1 3) (g2 3) = true := by
    by_contra hall
    apply hne
    funext i
    rcases i with ⟨v, hv⟩
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl
    · exact eq_of_xor_ne_true (fun h => hall (Or.inl h))
    · exact eq_of_xor_ne_true (fun h => hall (Or.inr (Or.inl h)))
    · exact eq_of_xor_ne_true (fun h => hall (Or.inr (Or.inr (Or.inl h))))
    · exact eq_of_xor_ne_true (fun h => hall (Or.inr (Or.inr (Or.inr h))))
  rcases even_hamming_weight _ _ _ _ hdiff with hw | hw
  · left; rw [hw]; norm_num
  · right; rw [hw]; norm_num

private lemma qdist_sphere_two {u v : SphereIdx} (hne : u ≠ v) :
    qdist (sphereCoord u) (sphereCoord v) = 24 ∨
      qdist (sphereCoord u) (sphereCoord v) = 48 := by
  rcases u with ⟨⟩ | (⟨k1, b1⟩ | g1) <;> rcases v with ⟨⟩ | (⟨k2, b2⟩ | g2)
  · exact absurd rfl hne
  · right; exact qdist_apex_ortho k2 b2
  · left; exact qdist_apex_demi g2
  · right; rw [qdist_comm]; exact qdist_apex_ortho k1 b1
  · exact qdist_ortho_ortho (fun h => hne (by cases h; rfl))
  · exact qdist_ortho_demi k1 b1 g2
  · left; rw [qdist_comm]; exact qdist_apex_demi g1
  · rw [qdist_comm]; exact qdist_ortho_demi k2 b2 g1
  · exact qdist_demi_demi (fun h => hne (by subst h; rfl))

private lemma ptCoord_injective : Function.Injective ptCoord := by
  intro x y hxy
  have hlast : (ptCoord x).2 = (ptCoord y).2 := congrArg Prod.snd hxy
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some v =>
      rcases v with ⟨⟩ | (⟨_, _⟩ | _) <;> simp [ptCoord, sphereCoord, originPt, apexPt,
        orthoPt, demiPt] at hlast
  | some u =>
    cases y with
    | none =>
      rcases u with ⟨⟩ | (⟨_, _⟩ | _) <;> simp [ptCoord, sphereCoord, originPt, apexPt,
        orthoPt, demiPt] at hlast
    | some v =>
      congr 1
      rcases u with ⟨⟩ | (⟨k1, b1⟩ | g1) <;> rcases v with ⟨⟩ | (⟨k2, b2⟩ | g2)
      · rfl
      · simp [ptCoord, sphereCoord, apexPt, orthoPt] at hlast
      · simp [ptCoord, sphereCoord, apexPt, demiPt] at hlast
      · simp [ptCoord, sphereCoord, orthoPt, apexPt] at hlast
      · have hfst : (orthoPt k1 b1).1 = (orthoPt k2 b2).1 := congrArg Prod.fst hxy
        have hk : k1 = k2 := by
          by_contra hne
          have hv := congrFun hfst k1
          simp only [orthoPt, ite_true, hne, ite_false] at hv
          cases b1 <;> simp [sgn] at hv
        subst hk
        have hv := congrFun hfst k1
        simp only [orthoPt, ite_true] at hv
        have hb : b1 = b2 := sgn_injective (by omega)
        subst hb
        rfl
      · simp [ptCoord, sphereCoord, orthoPt, demiPt] at hlast
      · simp [ptCoord, sphereCoord, demiPt, apexPt] at hlast
      · simp [ptCoord, sphereCoord, demiPt, orthoPt] at hlast
      · have hfst : (demiPt g1).1 = (demiPt g2).1 := congrArg Prod.fst hxy
        apply congrArg Sum.inr
        apply congrArg Sum.inr
        funext i
        have hv := congrFun hfst i.castSucc
        simp only [demiPt, extBool_castSucc] at hv
        exact sgn_injective hv

private lemma qdist_isosceles (x y z : PtIdx) :
    qdist (ptCoord x) (ptCoord y) = qdist (ptCoord y) (ptCoord z) ∨
    qdist (ptCoord y) (ptCoord z) = qdist (ptCoord x) (ptCoord z) ∨
    qdist (ptCoord x) (ptCoord y) = qdist (ptCoord x) (ptCoord z) := by
  by_cases hxy : x = y
  · subst hxy; exact Or.inr (Or.inl rfl)
  by_cases hyz : y = z
  · subst hyz; exact Or.inr (Or.inr rfl)
  by_cases hxz : x = z
  · subst hxz; exact Or.inl (qdist_comm _ _)
  cases x with
  | none =>
    cases y with
    | none => exact absurd rfl hxy
    | some v =>
      cases z with
      | none => exact absurd rfl hxz
      | some w =>
        right; right
        exact (qdist_origin_sphere v).trans (qdist_origin_sphere w).symm
  | some u =>
    cases y with
    | none =>
      cases z with
      | none => exact absurd rfl hyz
      | some w =>
        left
        change qdist (sphereCoord u) originPt = qdist originPt (sphereCoord w)
        rw [qdist_comm]
        exact (qdist_origin_sphere u).trans (qdist_origin_sphere w).symm
    | some v =>
      cases z with
      | none =>
        right; left
        change qdist (sphereCoord v) originPt = qdist (sphereCoord u) originPt
        rw [qdist_comm (sphereCoord v), qdist_comm (sphereCoord u)]
        exact (qdist_origin_sphere v).trans (qdist_origin_sphere u).symm
      | some w =>
        have huv : u ≠ v := fun h => hxy (congrArg some h)
        have hvw : v ≠ w := fun h => hyz (congrArg some h)
        have huw : u ≠ w := fun h => hxz (congrArg some h)
        change qdist (sphereCoord u) (sphereCoord v) = qdist (sphereCoord v) (sphereCoord w) ∨
          qdist (sphereCoord v) (sphereCoord w) = qdist (sphereCoord u) (sphereCoord w) ∨
          qdist (sphereCoord u) (sphereCoord v) = qdist (sphereCoord u) (sphereCoord w)
        rcases qdist_sphere_two huv with h1 | h1 <;>
          rcases qdist_sphere_two hvw with h2 | h2 <;>
          rcases qdist_sphere_two huw with h3 | h3 <;>
          rw [h1, h2, h3] <;> decide

private noncomputable def witnessFn (x : PtIdx) : EuclideanSpace ℝ (Fin 6) :=
  embed (ptCoord x)

private noncomputable def witnessSet : Set (EuclideanSpace ℝ (Fin 6)) :=
  Set.range witnessFn

private lemma witness_ncard : witnessSet.ncard = 28 := by
  have hinj : Function.Injective witnessFn := embed_injective.comp ptCoord_injective
  rw [witnessSet, Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card]
  simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_unit, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  norm_num

private lemma witness_isosceles :
    ∀ x ∈ witnessSet, ∀ y ∈ witnessSet, ∀ z ∈ witnessSet,
      dist x y = dist y z ∨ dist y z = dist x z ∨ dist x y = dist x z := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
  rcases qdist_isosceles i j k with h | h | h
  · exact Or.inl (dist_eq_of_qdist_eq h)
  · exact Or.inr (Or.inl (dist_eq_of_qdist_eq h))
  · exact Or.inr (Or.inr (dist_eq_of_qdist_eq h))

end ErdosP503Proof

theorem Conjectures.Cuts.Refuteca05d84b965c8853a3abb940 : ¬ ((
letI := Classical.propDecidable;
let IsIsoscelesSet (d : ℕ) (A : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A,
    dist x y = dist y z ∨ dist y z = dist x z ∨ dist x y = dist x z;
∀ d : ℕ, 3 ≤ d → ∀ A : Set (EuclideanSpace ℝ (Fin d)),
  IsIsoscelesSet d A → A.ncard < (d + 2).choose 2
)) := by
  dsimp only
  intro h
  have hlt := h 6 (by decide) ErdosP503Proof.witnessSet ErdosP503Proof.witness_isosceles
  rw [ErdosP503Proof.witness_ncard] at hlt
  exact absurd hlt (by decide)
