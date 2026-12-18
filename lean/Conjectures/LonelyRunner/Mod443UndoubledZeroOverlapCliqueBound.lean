import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

open Finset Function
open scoped BigOperators

namespace LROverlap

local instance : Fact (Nat.Prime 443) := ⟨by norm_num⟩

abbrev Z := ZMod 443

def fold (d : Nat) : Nat := min d (443-d)
def invs : List Nat := [0, 1, 222, 148, 111, 266, 74, 190, 277, 197, 133, 282, 37, 409, 95, 384, 360, 417, 320, 70, 288, 211, 141, 366, 240, 319, 426, 361, 269, 275, 192, 343, 180, 94, 430, 38, 160, 12, 35, 284, 144, 389, 327, 340, 292, 128, 183, 66, 120, 217, 381, 139, 213, 326, 402, 145, 356, 171, 359, 428, 96, 138, 393, 218, 90, 259, 47, 324, 215, 122, 19, 156, 80, 176, 6, 254, 239, 420, 142, 286, 72, 268, 416, 427, 385, 172, 170, 387, 146, 224, 64, 185, 313, 262, 33, 14, 60, 306, 330, 179, 412, 193, 291, 400, 328, 308, 163, 236, 201, 126, 294, 4, 178, 345, 307, 339, 401, 390, 214, 376, 48, 227, 69, 425, 418, 241, 109, 150, 45, 261, 351, 186, 245, 10, 162, 338, 329, 346, 61, 51, 231, 22, 78, 158, 40, 55, 88, 220, 3, 333, 127, 399, 341, 194, 210, 423, 71, 364, 143, 404, 36, 432, 134, 106, 208, 196, 435, 191, 414, 270, 86, 57, 85, 274, 415, 362, 73, 438, 112, 99, 32, 350, 314, 46, 378, 91, 131, 199, 238, 368, 7, 167, 30, 101, 153, 234, 165, 9, 311, 187, 206, 108, 318, 419, 367, 255, 200, 336, 164, 248, 154, 21, 303, 52, 118, 68, 322, 49, 63, 354, 147, 441]
def inv (p : Nat) : Nat := invs[p]?.getD 0
def ratio (p q : Nat) : Nat := fold ((q * inv p) % 443)
def lb : List Nat := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 3, 4, 3, 3, 3, 3, 2, 3, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 4, 3, 3, 3, 3, 3, 1, 3, 3, 2, 3, 3, 1, 2, 3, 3, 2, 3, 2, 3, 0, 1, 3, 3, 3, 3, 3, 2, 2, 3, 1, 0, 2, 3, 3, 2, 2, 3, 3, 3, 2, 3, 2, 3, 2, 0, 0, 1, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 2, 3, 3, 2, 3, 0, 0, 0, 0, 3, 3, 2, 4, 3, 2, 3, 3, 3, 3, 2, 3, 3, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 3, 2, 3, 2, 3, 3, 1, 0, 0, 0, 0, 0, 3, 3, 2, 3, 3, 2, 2, 3, 3, 3, 3, 3, 3, 2, 4, 0, 2, 2, 3, 3, 3, 2, 3, 2, 3, 1, 0, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 0, 2, 2, 3, 2, 3, 4, 0, 3, 3, 4, 3, 3, 3, 3, 3, 4, 2, 2, 3, 3, 4, 2, 2, 2, 3, 3, 1, 0, 0, 0, 0]
def lower (d : Nat) : Nat := lb[d]?.getD 0
def N0 : Finset Nat := {3, 4, 5, 6, 7, 8, 9, 63, 74, 88, 89, 109, 110, 111, 112, 126, 127, 146, 147, 148, 149, 150, 166, 177, 178, 190, 197, 218, 219, 220}
def N1 : Finset Nat := {3, 4, 5, 6, 7, 8, 9, 49, 55, 63, 64, 73, 74, 88, 89, 90, 109, 110, 111, 112, 126, 127, 145, 146, 147, 148, 149, 150, 166, 176, 177, 178, 190, 197, 217, 218, 219, 220}
def adj (j p q : Nat) : Prop := let y := ratio p q; y ≠ 1 ∧ y ≠ 2 ∧ y ≠ 221 ∧ lower y ≤ j
instance (j p q : Nat) : Decidable (adj j p q) := by unfold adj; infer_instance
def count (d t : Nat) : Nat := ((Finset.range 43).filter (fun x => (d*x+886-t) % 443 < 43)).card
def localOK (d : Nat) : Bool := (List.range 43).all (fun a => decide (lower d ≤ count d ((d*a+1) % 443)))

set_option maxRecDepth 16000 in
private theorem neighCert (j : Fin 2) (d : Fin 222) :
    adj j.val 1 d.val → d.val ≠ 0 → d.val ∈ if j.val = 0 then N0 else N1 := by
  revert j d
  decide +kernel

def color0 (a : Nat) : Fin 3 := (( [(3, 0), (4, 1), (5, 2), (6, 0), (7, 2), (8, 1), (9, 1), (63, 0), (74, 1), (88, 1), (89, 0), (109, 1), (110, 2), (111, 0), (112, 1), (126, 0), (127, 1), (146, 0), (147, 2), (148, 1), (149, 2), (150, 0), (166, 0), (177, 2), (178, 0), (190, 2), (197, 0), (218, 1), (219, 1), (220, 2)] : List (Nat × Fin 3)).lookup a).getD 0
def color1 (a b : Nat) : Fin 3 := (([(670, 0), (671, 1), (673, 2), (674, 0), (675, 0), (721, 0), (754, 1), (776, 0), (793, 2), (813, 1), (814, 0), (842, 0), (883, 1), (885, 0), (893, 1), (894, 0), (895, 0), (1014, 2), (1033, 0), (1035, 1), (1037, 1), (1066, 0), (1108, 1), (1116, 0), (1117, 0), (1174, 1), (1183, 1), (1222, 0), (1256, 2), (1340, 0), (1341, 1), (1442, 0), (1479, 0), (1481, 1), (1508, 1), (1549, 1), (1552, 0), (1603, 0), (1617, 0), (1644, 0), (1663, 1), (1704, 2), (1744, 0), (1751, 0), (1840, 0), (1921, 0), (1925, 0), (1942, 0), (2061, 0), (2188, 0), (2218, 0), (10952, 0), (11025, 1), (11026, 0), (11027, 1), (12321, 0), (12376, 0), (12430, 1), (14050, 0), (14075, 0), (14113, 1), (14133, 1), (14298, 1), (14317, 0), (14320, 1), (14334, 0), (14335, 1), (14354, 0), (14398, 2), (14427, 1), (16280, 0), (16318, 0), (16353, 1), (16354, 0), (16425, 0), (16538, 1), (16539, 0), (16575, 1), (16577, 0), (16594, 0), (16605, 1), (16625, 0), (16648, 1), (19625, 1), (19626, 0), (19646, 1), (19663, 0), (19713, 1), (19714, 2), (19756, 1), (19848, 0), (19905, 0), (19906, 0), (19934, 0), (20089, 1), (20106, 1), (20130, 0), (20146, 0), (20157, 1), (20158, 0), (20198, 1), (24308, 0), (24309, 1), (24310, 2), (24348, 0), (24531, 0), (24532, 1), (24547, 0), (24586, 0), (24637, 0), (24754, 0), (24789, 0), (24790, 0), (24819, 1), (24832, 2), (24862, 1), (25010, 0), (25084, 0), (28099, 0), (28121, 0), (28150, 1), (28162, 1), (28384, 0), (28414, 0), (32337, 0), (32338, 0), (32559, 1), (32560, 1), (32561, 2), (32562, 0), (32631, 0), (32784, 0), (32812, 0), (32831, 0), (33005, 0), (33006, 1), (33022, 0), (33033, 0), (33046, 1), (33053, 0), (33076, 0), (33228, 0), (33256, 0), (33518, 0), (39249, 0), (39250, 1), (39292, 0), (39472, 0), (39484, 0), (42397, 0), (42398, 0), (43952, 0), (48394, 0), (48615, 0), (48616, 1), (48838, 0)] : List (Nat × Fin 3)).lookup (a*222+b)).getD 0

set_option maxRecDepth 16000 in
private theorem colorCert0 : ∀ a ∈ N0, ∀ b ∈ N0, a < b → adj 0 a b → color0 a ≠ color0 b := by decide +kernel
set_option maxRecDepth 16000 in
private theorem colorCert1 : ∀ a ∈ N1, let N := N1.filter (fun b => a < b ∧ adj 1 a b);
    ∀ b ∈ N, ∀ c ∈ N, b < c → adj 1 b c → color1 a b ≠ color1 a c := by decide +kernel

set_option maxRecDepth 16000 in
private theorem verify_inv : ∀ d : Fin 222, 0 < d.val → (d.val * inv d.val) % 443 = 1 := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock0 : ∀ i : Fin 12, localOK (i.val+12*0) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock1 : ∀ i : Fin 12, localOK (i.val+12*1) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock2 : ∀ i : Fin 12, localOK (i.val+12*2) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock3 : ∀ i : Fin 12, localOK (i.val+12*3) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock4 : ∀ i : Fin 12, localOK (i.val+12*4) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock5 : ∀ i : Fin 12, localOK (i.val+12*5) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock6 : ∀ i : Fin 12, localOK (i.val+12*6) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock7 : ∀ i : Fin 12, localOK (i.val+12*7) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock8 : ∀ i : Fin 12, localOK (i.val+12*8) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock9 : ∀ i : Fin 12, localOK (i.val+12*9) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock10 : ∀ i : Fin 12, localOK (i.val+12*10) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock11 : ∀ i : Fin 12, localOK (i.val+12*11) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock12 : ∀ i : Fin 12, localOK (i.val+12*12) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock13 : ∀ i : Fin 12, localOK (i.val+12*13) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock14 : ∀ i : Fin 12, localOK (i.val+12*14) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock15 : ∀ i : Fin 12, localOK (i.val+12*15) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock16 : ∀ i : Fin 12, localOK (i.val+12*16) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock17 : ∀ i : Fin 12, localOK (i.val+12*17) = true := by decide +kernel

set_option maxRecDepth 16000 in
private theorem checkBlock18 : ∀ i : Fin 12, localOK (i.val+12*18) = true := by decide +kernel

private theorem checkAll (d : Fin 222) : localOK d.val = true := by
  have hn : d.val / 12 < 19 := by have := d.isLt; omega
  have hm : d.val % 12 < 12 := Nat.mod_lt _ (by decide)
  interval_cases h : d.val / 12
  · have he : d.val % 12 + 12*0 = d.val := by omega
    simpa only [he] using checkBlock0 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*1 = d.val := by omega
    simpa only [he] using checkBlock1 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*2 = d.val := by omega
    simpa only [he] using checkBlock2 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*3 = d.val := by omega
    simpa only [he] using checkBlock3 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*4 = d.val := by omega
    simpa only [he] using checkBlock4 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*5 = d.val := by omega
    simpa only [he] using checkBlock5 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*6 = d.val := by omega
    simpa only [he] using checkBlock6 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*7 = d.val := by omega
    simpa only [he] using checkBlock7 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*8 = d.val := by omega
    simpa only [he] using checkBlock8 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*9 = d.val := by omega
    simpa only [he] using checkBlock9 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*10 = d.val := by omega
    simpa only [he] using checkBlock10 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*11 = d.val := by omega
    simpa only [he] using checkBlock11 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*12 = d.val := by omega
    simpa only [he] using checkBlock12 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*13 = d.val := by omega
    simpa only [he] using checkBlock13 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*14 = d.val := by omega
    simpa only [he] using checkBlock14 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*15 = d.val := by omega
    simpa only [he] using checkBlock15 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*16 = d.val := by omega
    simpa only [he] using checkBlock16 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*17 = d.val := by omega
    simpa only [he] using checkBlock17 ⟨d.val % 12,hm⟩
  · have he : d.val % 12 + 12*18 = d.val := by omega
    simpa only [he] using checkBlock18 ⟨d.val % 12,hm⟩

private theorem ratio_spec {p q : Nat} (hp0 : 0 < p) (hpl : p < 222) (hp : (p : Z) ≠ 0) :
    ratio p q = fold ((q : Z)/(p : Z)).val := by
  have hv := verify_inv ⟨p,hpl⟩ hp0
  have hh : (inv p : Z)*(p : Z) = 1 := by
    rw [mul_comm, ←Nat.cast_mul]
    exact (ZMod.natCast_eq_natCast_iff (p*inv p) 1 443).mpr hv
  have hi : (inv p : Z) = (p : Z)⁻¹ := calc
    _ = (inv p : Z)*(p : Z)*(p : Z)⁻¹ := by
      rw [mul_assoc,mul_inv_cancel₀ hp,mul_one]
    _ = _ := by rw [hh,one_mul]
  rw [ratio, ← ZMod.val_natCast 443]
  push_cast
  rw [hi, ← div_eq_mul_inv]

private theorem val_fold_neg (z : Z) : fold (-z).val = fold z.val := by
  by_cases hz : z = 0
  · simp [hz]
  let _ : NeZero z := ⟨hz⟩
  have hh := ZMod.val_lt z
  rw [ZMod.val_neg_of_ne_zero z]
  unfold fold
  have hs : 443 - (443 - z.val) = z.val := by omega
  rw [hs, min_comm]

private theorem fold_spec (z : Z) : ((fold z.val : Nat) : Z) = z ∨
    ((fold z.val : Nat) : Z) = -z := by
  have hz := ZMod.val_lt z
  unfold fold
  rcases le_total z.val (443-z.val) with h | h
  · exact Or.inl (by rw [min_eq_left h, ZMod.natCast_zmod_val])
  · exact Or.inr (by rw [min_eq_right h, Nat.cast_sub (by omega), ZMod.natCast_self,
        ZMod.natCast_zmod_val, zero_sub])

private theorem fold_bound {z : Z} (hz : z ≠ 0) : 0 < fold z.val ∧ fold z.val < 222 := by
  have h0 : 0 < z.val := Nat.pos_of_ne_zero (fun h => hz (ZMod.val_eq_zero _ |>.mp h))
  have h1 := ZMod.val_lt z
  unfold fold
  omega

private theorem fold_ratio {x y : Z} (hx : x ≠ 0) :
    ratio (fold x.val) (fold y.val) = fold (y/x).val := by
  have hnx : (fold x.val : Z) ≠ 0 := by
    rcases fold_spec x with h | h <;> simp [h,hx]
  rw [ratio_spec (fold_bound hx).1 (fold_bound hx).2 hnx]
  rcases fold_spec x with h1 | h1 <;> rcases fold_spec y with h2 | h2 <;>
    rw [h1,h2] <;> simp [val_fold_neg, neg_div, div_neg]

abbrev strip (d s : Z) : Finset Z :=
  Finset.univ.filter (fun x => (d*x-s).val < 43)

private theorem strip_shift {d : Z} (hd : d ≠ 0) (s e t : Z) :
    (strip d s ∩ strip e t).card = (strip 1 0 ∩ strip (e/d) (t-(e/d)*s)).card := by
  let eqv : Z ≃ Z := {
    toFun := fun x => d*x-s
    invFun := fun y => (y+s)/d
    left_inv := fun x => by field_simp [hd]; ring
    right_inv := fun y => by field_simp [hd]; ring
  }
  apply Finset.card_equiv eqv
  intro x
  have h : e/d * (d*x-s) - (t-e/d*s) = e*x - t := by field_simp [hd]; ring
  simp [eqv, strip, h]

private theorem reflect_strip (d t : Z) : strip (-d) (-(t+42)) = strip d t := by
  have haux (z : Z) (h : z.val < 43) : ((42:Z)-z).val < 43 := by
    rw [ZMod.val_sub (by change z.val ≤ 42; omega)]
    change 42 - z.val < 43
    omega
  have hh (z : Z) : ((42:Z)-z).val < 43 ↔ z.val < 43 := by
    constructor
    · intro h
      have hk := haux _ h
      have he : (42 : Z) - (42 - z) = z := by ring
      rwa [he] at hk
    · exact haux z
  ext x
  have he : -d*x - -(t+42) = 42 - (d*x-t) := by ring
  simp only [strip, Finset.mem_filter, Finset.mem_univ, true_and, he, hh]

private theorem val_phase (d x t : Nat) (ht : t ≤ 886) :
    ((((d : Z) * (x : Z)) - (t : Z)).val) = (d*x+886-t) % 443 := by
  rw [← ZMod.val_natCast 443]
  congr 1
  rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul]
  have h0 : ((886 : Nat) : Z) = 0 := by decide
  rw [h0, add_zero]

private theorem count_strip (d t : Nat) (ht : t ≤ 886) :
    count d t = (strip 1 0 ∩ strip (d : Z) (t : Z)).card := by
  unfold count
  refine Finset.card_bij (fun x _ => (x : Z)) ?_ ?_ ?_
  · intro x hx
    have h := Finset.mem_filter.mp hx
    have h₁ := Finset.mem_range.mp h.1
    have hxval : (x : Z).val = x := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    simp [strip, hxval, h₁, val_phase d x t ht, h.2]
  · intro x hx y hy hxy
    have hx' := Finset.mem_range.mp (Finset.mem_filter.mp hx).1
    have hy' := Finset.mem_range.mp (Finset.mem_filter.mp hy).1
    have hh := congrArg ZMod.val hxy
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : x < 443),
      Nat.mod_eq_of_lt (by omega : y < 443)] using hh
  · intro z hz
    have h : z.val < 43 ∧ (((d : Z)*z)-(t : Z)).val < 43 := by
      simpa [strip] using hz
    refine ⟨z.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h.1, ?_⟩,
      ZMod.natCast_zmod_val z⟩
    rw [← val_phase d z.val t ht, ZMod.natCast_zmod_val]
    exact h.2

private theorem phase_congr (d t u : Nat) (ht : t ≤ 886) (hu : u ≤ 886)
    (h : t % 443 = u % 443) : count d t = count d u := by
  rw [count_strip d t ht, count_strip d u hu]
  have he : ((t : Nat) : Z) = ((u : Nat) : Z) := (ZMod.natCast_eq_natCast_iff t u 443).mpr h
  rw [he]

private theorem count_nondrop (d t : Nat) (ht : t < 443)
    (h : ∀ x < 43, d*x % 443 ≠ t) : count d t ≤ count d (t+1) := by
  apply Finset.card_le_card
  intro x hx
  have hm := Finset.mem_filter.mp hx
  have hne := h x (Finset.mem_range.mp hm.1)
  have hp : 0 < (d*x+886-t) % 443 := by omega
  exact Finset.mem_filter.mpr ⟨hm.1, by omega⟩

private theorem count_lower_all (d : Nat) (h : localOK d = true) (t : Nat) (ht : t < 443) :
    lower d ≤ count d t := by
  have hcheck (a : Nat) (ha : a < 43) : lower d ≤ count d ((d*a+1) % 443) := by
    have hc := (List.all_eq_true.mp h) a (List.mem_range.mpr ha)
    exact of_decide_eq_true hc
  have hstep : ∀ u : Nat, u < 443 → lower d ≤ count d (u+1) := by
    intro u
    induction u using Nat.strong_induction_on with
    | ind u ih =>
      intro hu
      by_cases hsrc : ∃ a < 43, d*a % 443 = u
      · obtain ⟨a,ha,he⟩ := hsrc
        rw [phase_congr d (u+1) ((d*a+1) % 443) (by omega) (by omega) (by omega)]
        exact hcheck a ha
      · have hu0 : u ≠ 0 := by
          intro he
          subst u
          exact hsrc ⟨0, by decide, by simp⟩
        have hk := ih (u-1) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1 ≤ u)] at hk
        exact hk.trans (count_nondrop d u hu (by
          intro x hx he
          exact hsrc ⟨x,hx,he⟩))
  by_cases hz : t = 0
  · have h443 := hstep 442 (by decide)
    rw [phase_congr d 443 t (by decide) (by omega) (by omega)] at h443
    exact h443
  · have hh := hstep (t-1) (by omega)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hh

private theorem foldEq_imp {x y : Z} (h : fold x.val = fold y.val) : x = y ∨ x = -y := by
  have he := congrArg (fun a : Nat => (a : Z)) h
  rcases fold_spec x with h1 | h1 <;> rcases fold_spec y with h2 | h2 <;>
    rw [h1,h2] at he <;> aesop

private theorem fold_spec' {z : Z} {k : Nat} (h : fold z.val = k) :
    z = (k : Z) ∨ z = -(k : Z) := by
  rcases fold_spec z with he | he
  · exact Or.inl (by rw [← h, he])
  · exact Or.inr (by rw [← h, he, neg_neg])

private theorem fold_lower {q : Z} (hq : q ≠ 0) (s : Z) :
    lower (fold q.val) ≤ (strip 1 0 ∩ strip q s).card := by
  let d := fold q.val
  have hd : d < 222 := (fold_bound hq).2
  have hh (t : Z) : lower d ≤ (strip 1 0 ∩ strip (d : Z) t).card := by
    have h0 := count_lower_all d (checkAll ⟨d,hd⟩) t.val (ZMod.val_lt t)
    rw [count_strip _ _ (by have := ZMod.val_lt t; omega), ZMod.natCast_zmod_val] at h0
    exact h0
  change lower d ≤ _
  rcases fold_spec q with h | h
  · exact h ▸ hh s
  · rw [← reflect_strip q s]
    exact h ▸ hh (-(s+42))

private theorem special_fold {x y : Z} (hx0 : x ≠ 0)
    (h₁ : y ≠ x) (h₂ : y ≠ -x) (h₃ : y ≠ 2*x) (h₄ : y ≠ -(2*x))
    (h₅ : x ≠ 2*y) (h₆ : x ≠ -(2*y)) :
    fold (y/x).val ≠ 1 ∧ fold (y/x).val ≠ 2 ∧ fold (y/x).val ≠ 221 := by
  have hm : (y/x)*x=y := div_mul_cancel₀ _ hx0
  refine ⟨?_,?_,?_⟩
  · intro he
    rcases fold_spec' he with he | he
    · rw [he, Nat.cast_one, one_mul] at hm
      exact h₁ hm.symm
    · rw [he, Nat.cast_one, neg_mul, one_mul] at hm
      exact h₂ hm.symm
  · intro he
    rcases fold_spec' he with he | he
    · rw [he, Nat.cast_ofNat] at hm
      exact h₃ hm.symm
    · rw [he, Nat.cast_ofNat, neg_mul] at hm
      exact h₄ hm.symm
  · intro he
    have hh : (2:Z)*(221:Z) = -1 := by decide
    have H := congrArg (fun z : Z => 2*z) hm
    rcases fold_spec' he with he | he
    · rw [he, Nat.cast_ofNat, ← mul_assoc, hh, neg_mul, one_mul] at H
      exact h₆ (neg_eq_iff_eq_neg.mp H)
    · have hh' : 2 * (-(221 : Z) * x) = x := by
        calc
          _ = -(2 * (221 : Z)) * x := by ring
          _ = x := by rw [hh,neg_neg,one_mul]
      rw [he, Nat.cast_ofNat, hh'] at H
      exact h₅ H

private theorem reg_nonzero {d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ 221) : (d : Z) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
  change d = 0 at hv
  omega

private theorem reg_distinct {p q : Nat} (hp : 1 ≤ p ∧ p ≤ 221)
    (hq : 1 ≤ q ∧ q ≤ 221) (hne : p ≠ q) :
    (p : Z) ≠ (q : Z) ∧ (p : Z) ≠ -(q : Z) := by
  constructor
  · intro h
    apply hne
    have hh := congrArg ZMod.val h
    simpa [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : p < 443),
      Nat.mod_eq_of_lt (by omega : q < 443)] using hh
  · intro h
    have hh : ((p+q : Nat) : Z) = 0 := by simp [Nat.cast_add, h]
    have hv := congrArg ZMod.val hh
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
    change p+q=0 at hv
    omega

private theorem reg_undoubled {p q : Nat} (hq : q ≤ 221)
    (h₁ : (2*p) % 443 ≠ q) (h₂ : (2*p+q) % 443 ≠ 0) :
    (q : Z) ≠ 2*(p : Z) ∧ (q : Z) ≠ -(2*(p : Z)) := by
  constructor
  · intro h
    apply h₁
    have h' : ((2*p : Nat) : Z) = (q : Z) := by
      push_cast
      exact h.symm
    have hv := (ZMod.natCast_eq_natCast_iff (2*p) q 443).mp h'
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : q <443)] using hv
  · intro h
    apply h₂
    have h' : ((2*p+q : Nat) : Z) = 0 := by push_cast; rw [h]; simp
    exact (ZMod.natCast_eq_natCast_iff (2*p+q) 0 443).mp h'

private abbrev stripFin (d : Nat) (t : Fin 443) : Finset (Fin 443) :=
  Finset.univ.filter (fun x => (d*x.val+443-t.val) % 443<43)

private theorem stripFin_eq_card (a b : Nat) (u v : Fin 443) :
    (stripFin a u ∩ stripFin b v).card =
      (strip (a : Z) (u.val : Z) ∩ strip (b : Z) (v.val : Z)).card := by
  apply Finset.card_equiv (ZMod.finEquiv 443).toEquiv
  intro i
  have he : ZMod.finEquiv 443 i = (i.val : Z) := (ZMod.natCast_zmod_val (ZMod.finEquiv 443 i)).symm
  have hshift (a : Nat) (t : Fin 443) :
      (a*i.val+886-t.val) % 443 = (a*i.val+443-t.val) % 443 := by
    have := t.isLt
    omega
  simp [stripFin, strip, he, val_phase a i.val u.val (by have := u.isLt; omega),
    val_phase b i.val v.val (by have := v.isLt; omega), hshift]

private theorem stripFin_lower {a b : Nat} (ha : (a : Z) ≠ 0) (hb : (b : Z) ≠ 0)
    (u v : Fin 443) :
    lower (fold ((b : Z)/(a : Z)).val) ≤ (stripFin a u ∩ stripFin b v).card := by
  rw [stripFin_eq_card, strip_shift ha]
  exact fold_lower (div_ne_zero hb ha) _

private theorem local_bound0 {S : Finset Nat} (hs : S ⊆ N0)
    (he : ∀ a ∈ S, ∀ b ∈ S, a < b → adj 0 a b) : S.card ≤ 3 := by
  have hinj : Set.InjOn color0 (S : Set Nat) := by
    intro a ha b hb hc
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim (colorCert0 a (hs ha) b (hs hb) h (he a ha b hb h) hc)
    · exact h
    · exact False.elim (colorCert0 b (hs hb) a (hs ha) h (he b hb a ha h) hc.symm)
  rw [← card_image_of_injOn hinj]
  exact (card_le_univ _).trans_eq (Fintype.card_fin 3)

private theorem local_bound1 {S : Finset Nat} (hs : S ⊆ N1)
    (he : ∀ a ∈ S, ∀ b ∈ S, a < b → adj 1 a b) : S.card ≤ 4 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hsne
  · simp
  let a := S.min' hsne
  have ha : a ∈ S := min'_mem S hsne
  let T := S.erase a
  let N := N1.filter (fun b => a < b ∧ adj 1 a b)
  have hT : T ⊆ N := by
    intro b hb
    have hb' := mem_erase.mp hb
    have hlt : a < b := lt_of_le_of_ne (min'_le _ _ hb'.2) hb'.1.symm
    exact mem_filter.mpr ⟨hs hb'.2,hlt,he a ha b hb'.2 hlt⟩
  have hinj : Set.InjOn (color1 a) (T : Set Nat) := by
    intro b hb c hc hi
    have hb' := (mem_erase.mp hb).2
    have hc' := (mem_erase.mp hc).2
    rcases lt_trichotomy b c with h | h | h
    · exact False.elim (colorCert1 a (hs ha) b (hT hb) c (hT hc) h (he b hb' c hc' h) hi)
    · exact h
    · exact False.elim (colorCert1 a (hs ha) c (hT hc) b (hT hb) h (he c hc' b hb' h) hi.symm)
  have h : T.card ≤ 3 := by
    rw [← card_image_of_injOn hinj]
    exact (card_le_univ _).trans_eq (Fintype.card_fin 3)
  have hh := card_erase_add_one ha
  change T.card + 1 = S.card at hh
  omega

private abbrev undoubled {n : Nat} (r : Fin n → Nat) : Prop :=
  Function.Injective r ∧ (∀ i, 1 ≤ r i ∧ r i ≤ 221) ∧
    ∀ i j, i ≠ j → (2*r i) % 443 ≠ r j ∧ (2*r i+r j) % 443 ≠ 0

private theorem reg_special {n : Nat} {r : Fin n → Nat} (hr : undoubled r)
    {i j : Fin n} (hij : i ≠ j) :
    fold ((r j : Z)/(r i : Z)).val ≠ 1 ∧ fold ((r j : Z)/(r i : Z)).val ≠ 2 ∧
      fold ((r j : Z)/(r i : Z)).val ≠ 221 := by
  have hijR : r j ≠ r i := fun h => hij (hr.1 h.symm)
  have hdist := reg_distinct (hr.2.1 j) (hr.2.1 i) hijR
  have h₂ := hr.2.2 i j hij
  have h₂' := hr.2.2 j i hij.symm
  have u := reg_undoubled (hr.2.1 j).2 h₂.1 h₂.2
  have u' := reg_undoubled (hr.2.1 i).2 h₂'.1 h₂'.2
  exact special_fold (reg_nonzero (hr.2.1 i).1 (hr.2.1 i).2) hdist.1 hdist.2
    u.1 u.2 u'.1 u'.2

private theorem normalized_bound {n : Nat} (k : Fin 2) (r : Fin (n+1) → Nat)
    (hr : undoubled r) (hlo : ∀ i j, i ≠ j → lower (fold ((r j : Z)/(r i : Z)).val) ≤ k.val) :
    n ≤ k.val+3 := by
  classical
  let z : Fin (n+1) → Z := fun i => (r i : Z)
  have hz (i) : z i ≠ 0 := reg_nonzero (hr.2.1 i).1 (hr.2.1 i).2
  let p : Fin (n+1) → Z := fun i => z i/z 0
  have hp (i) : p i ≠ 0 := div_ne_zero (hz i) (hz 0)
  have hp0 : p 0 = 1 := div_self (hz 0)
  let f : Fin n → Nat := fun i => fold (p i.succ).val
  have hrat (i j : Fin (n+1)) : p j / p i = z j / z i := by
    dsimp [p]
    field_simp [hz i,hz 0]
  have hfi : Function.Injective f := by
    intro i j hij
    by_contra! hne
    have hdis := reg_distinct (hr.2.1 i.succ) (hr.2.1 j.succ)
      (fun he => hne (Fin.succ_injective _ (hr.1 he)))
    rcases foldEq_imp hij with h | h
    · apply hdis.1
      have hh := congrArg (fun a : Z => a * z 0) h
      simpa [p,div_mul_cancel₀ _ (hz 0)] using hh
    · apply hdis.2
      have hh := congrArg (fun a : Z => a * z 0) h
      simpa [p,neg_mul,div_mul_cancel₀ _ (hz 0)] using hh
  let S := univ.image f
  have hSc : S.card = n := by rw [card_image_of_injective _ hfi, card_univ, Fintype.card_fin]
  have hS (i : Fin n) : f i ∈ if k.val = 0 then N0 else N1 := by
    have hg := fold_ratio (hp 0) (y := p i.succ)
    rw [hrat 0 i.succ, hp0] at hg
    change ratio 1 (f i) = _ at hg
    have hh := reg_special hr (show (0 : Fin (n+1)) ≠ i.succ by
      intro he
      have h := congrArg Fin.val he
      simp at h)
    have hL := hlo 0 i.succ (show (0 : Fin (n+1)) ≠ i.succ by
      intro he
      have h := congrArg Fin.val he
      simp at h)
    have hb := fold_bound (hp i.succ)
    have he : adj k.val 1 (f i) := by
      change ratio 1 (f i) ≠ 1 ∧ ratio 1 (f i) ≠ 2 ∧ ratio 1 (f i) ≠ 221 ∧
        lower (ratio 1 (f i)) ≤ k.val
      change ratio 1 (f i) = fold ((z i.succ)/z 0).val at hg
      rw [hg]
      exact ⟨hh.1,hh.2.1,hh.2.2,hL⟩
    exact neighCert k ⟨f i,hb.2⟩ he (Nat.ne_of_gt hb.1)
  have hA : ∀ a ∈ S, ∀ b ∈ S, a < b → adj k.val a b := by
    intro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hb
    have hn : i.succ ≠ j.succ := by
      intro hh
      have he := Fin.succ_injective _ hh
      subst j
      omega
    have hh := fold_ratio (hp i.succ) (y := p j.succ)
    rw [hrat] at hh
    change ratio (f i) (f j) ≠ 1 ∧ ratio (f i) (f j) ≠ 2 ∧ ratio (f i) (f j) ≠ 221 ∧
      lower (ratio (f i) (f j)) ≤ k.val
    change ratio (f i) (f j) = _ at hh
    rw [hh]
    obtain ⟨h1,h2,h3⟩ := reg_special hr hn
    exact ⟨h1,h2,h3,hlo i.succ j.succ hn⟩
  have hsub : S ⊆ if k.val = 0 then N0 else N1 := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact hS i
  by_cases hk : k.val = 0
  · simp only [hk, ite_true] at hsub hA ⊢
    exact hSc ▸ local_bound0 hsub hA
  · have hk' : k.val = 1 := by have := k.isLt; omega
    simp only [hk', Nat.one_ne_zero, ite_false] at hsub hA ⊢
    exact hSc ▸ local_bound1 hsub hA

private theorem forced_pair {n : Nat} (k : Fin 2) (r : Fin (n+1) → Nat) (hr : undoubled r)
    (hn : k.val+3 < n) :
    ∃ i j, i ≠ j ∧ ∀ t₁ t₂ : Fin 443, k.val+1 ≤ (stripFin (r i) t₁ ∩ stripFin (r j) t₂).card := by
  by_contra! h
  apply (not_le_of_gt hn)
  apply normalized_bound k r hr
  intro i j hij
  obtain ⟨t₁,t₂,ht⟩ := h i j hij
  have hs := stripFin_lower (reg_nonzero (hr.2.1 i).1 (hr.2.1 i).2)
    (reg_nonzero (hr.2.1 j).1 (hr.2.1 j).2) t₁ t₂
  omega

open Finset
open scoped BigOperators
private theorem countAsSum {α : Type} (s : Finset α) (P : α → Prop) [DecidablePred P] :
    (s.filter P).card = ∑ x ∈ s, if P x then (1 : ℕ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem pairsAt {I X : Type} [LinearOrder I] [Fintype I] [DecidableEq X]
    (S : I → Finset X) (x : X) :
    (∑ i : I, ∑ j : I, if i < j ∧ x ∈ S i ∧ x ∈ S j then (1 : ℕ) else 0) =
      (univ.filter (fun i : I => x ∈ S i)).card.choose 2 := by
  classical
  let R : Finset I := univ.filter (fun i : I => x ∈ S i)
  let U : Finset (I × I) := (univ : Finset I) ×ˢ (univ : Finset I)
  let P : I × I → Prop := fun t => t.1 < t.2 ∧ x ∈ S t.1 ∧ x ∈ S t.2
  have hU : U.filter P = (R ×ˢ R).filter (fun t => t.1 < t.2) := by
    ext ⟨i,j⟩
    simp [U, P, R, and_comm]
  calc
    _ = ∑ t ∈ U, if P t then (1 : ℕ) else 0 := by rw [Finset.sum_product]
    _ = (U.filter P).card := (countAsSum U P).symm
    _ = _ := by rw [hU]; exact Finset.card_product_filter_lt

private theorem pairDoubleCount {I X : Type} [LinearOrder I] [Fintype I] [Fintype X]
    [DecidableEq X] (S : I → Finset X) :
    (∑ i : I, ∑ j ∈ univ.filter (fun j : I => i < j), (S i ∩ S j).card) =
    ∑ x : X, (univ.filter (fun i : I => x ∈ S i)).card.choose 2 := by
  classical
  let f : I → I → X → ℕ := fun i j x => if i < j ∧ x ∈ S i ∧ x ∈ S j then 1 else 0
  have hcard (i j : I) : ∑ x : X, (if x ∈ S i ∧ x ∈ S j then (1 : ℕ) else 0) =
      (S i ∩ S j).card := by
    rw [← countAsSum]
    simp [← Finset.mem_inter]
  calc
    _ = ∑ i : I, ∑ j : I, ∑ x : X, f i j x := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i < j
      · simp [f,h,hcard]
      · simp [f,h]
    _ = ∑ i : I, ∑ x : X, ∑ j : I, f i j x := by
      exact sum_congr rfl (fun _ _ => sum_comm)
    _ = ∑ x : X, ∑ i : I, ∑ j : I, f i j x := sum_comm
    _ = _ := sum_congr rfl (fun x _ => pairsAt S x)


private def overlapGraph {n : Nat} (r : Fin n → Nat) (t : Fin n → Fin 443) (k : Nat) :
    SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (stripFin (r i) (t i) ∩ stripFin (r j) (t j)).card ≤ k
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Finset.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem overlap_free {n : Nat}
    (r : Fin n → Nat) (t : Fin n → Fin 443) (hr : undoubled r) (k : Fin 2) :
    (overlapGraph r t k.val).CliqueFree (k.val+5) := by
  classical
  intro s hs
  let e : Fin (k.val+4+1) ≃ s :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hs.2)).symm
  let r' : Fin (k.val+4+1) → Nat := fun i => r (e i).val
  have hinj : Function.Injective (fun i => (e i).val) := Subtype.val_injective.comp e.injective
  have hr' : undoubled r' := ⟨hr.1.comp hinj,
    fun i => hr.2.1 (e i).val,
    fun i j hij => hr.2.2 _ _ (fun h => hij (hinj h))⟩
  obtain ⟨i,j,hij,h⟩ := forced_pair k r' hr' (by omega)
  have hwt := h (t (e i).val) (t (e j).val)
  have hrel := hs.1 (e i).property (e j).property (fun h => hij (hinj h))
  change (e i).val ≠ (e j).val ∧
    (stripFin (r (e i).val) (t (e i).val) ∩ stripFin (r (e j).val) (t (e j).val)).card ≤ k.val at hrel
  change k.val+1 ≤ (stripFin (r (e i).val) (t (e i).val) ∩ stripFin (r (e j).val) (t (e j).val)).card at hwt
  omega

private theorem edge_sorted {n : Nat} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ G.Adj p.1 p.2)).card =
      G.edgeFinset.card := by
  classical
  refine Finset.card_bij (fun p _ => s(p.1,p.2)) ?_ ?_ ?_
  · intro p hp
    exact SimpleGraph.mem_edgeFinset.mpr (mem_filter.mp hp).2.2
  · intro p hp q hq h
    rcases Sym2.mk_eq_mk_iff.mp h with h | h
    · exact h
    · exfalso
      have h1 := (mem_filter.mp hp).2.1
      have h2 := (mem_filter.mp hq).2.1
      rw [h] at h1
      exact lt_asymm h1 h2
  · intro e he
    induction e using Sym2.inductionOn with
    | _ a b =>
      have he' : G.Adj a b := SimpleGraph.mem_edgeFinset.mp he
      rcases lt_or_gt_of_ne (G.ne_of_adj he') with h | h
      · exact ⟨(a,b),mem_filter.mpr ⟨mem_univ _,h,he'⟩,rfl⟩
      · exact ⟨(b,a),mem_filter.mpr ⟨mem_univ _,h,he'.symm⟩,Sym2.eq_swap⟩

private theorem coverage_overlap_sum (r : Fin 12 → Nat) (t : Fin 12 → Fin 443)
    (hr : undoubled r) :
    21 ≤ ∑ x : Fin 443, ((Finset.univ.filter (fun i : Fin 12 => x ∈ stripFin (r i) (t i))).card).choose 2 := by
  classical
  let P : Finset (Fin 12 × Fin 12) := univ.filter (fun p => p.1 < p.2)
  let ov : (Fin 12 × Fin 12) → Nat := fun p =>
    (stripFin (r p.1) (t p.1) ∩ stripFin (r p.2) (t p.2)).card
  have hP : P.card = 66 := by
    have h := Finset.card_product_filter_lt (s := (univ : Finset (Fin 12)))
    rw [Finset.univ_product_univ, card_univ, Fintype.card_fin] at h
    exact h
  have hc0 := (overlap_free r t hr ⟨0,by decide⟩).card_edgeFinset_le
  have hc1 := (overlap_free r t hr ⟨1,by decide⟩).card_edgeFinset_le
  have hTur0 : (overlapGraph r t 0).edgeFinset.card ≤ 54 := by
    have ha := SimpleGraph.mul_turanNumber_le (n := 12) (r := 4)
    simp only [Fintype.card_fin] at hc0
    change (overlapGraph r t 0).edgeFinset.card ≤ SimpleGraph.turanNumber 12 4 at hc0
    omega
  have hTur1 : (overlapGraph r t 1).edgeFinset.card ≤ 57 := by
    have ha := SimpleGraph.mul_turanNumber_le (n := 12) (r := 5)
    simp only [Fintype.card_fin] at hc1
    change (overlapGraph r t 1).edgeFinset.card ≤ SimpleGraph.turanNumber 12 5 at hc1
    omega
  have he (k : Nat) : (P.filter (fun p => ov p ≤ k)).card = (overlapGraph r t k).edgeFinset.card := by
    rw [← edge_sorted]
    congr 1
    ext ⟨i,j⟩
    constructor
    · intro h
      have hO := mem_filter.mp h
      have hP := (mem_filter.mp hO.1).2
      exact mem_filter.mpr ⟨mem_univ _,hP,hP.ne,hO.2⟩
    · intro h
      have hh := (mem_filter.mp h).2
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hh.1⟩,hh.2.2⟩
  have h0 : 12 ≤ (P.filter (fun p => ¬ ov p ≤ 0)).card := by
    have hh := card_filter_add_card_filter_not (s := P) (fun p => ov p ≤ 0)
    rw [he, hP] at hh
    omega
  have h1 : 9 ≤ (P.filter (fun p => ¬ ov p ≤ 1)).card := by
    have hh := card_filter_add_card_filter_not (s := P) (fun p => ov p ≤ 1)
    rw [he, hP] at hh
    omega
  have htotal : (P.filter (fun p => ¬ ov p ≤ 0)).card +
      (P.filter (fun p => ¬ ov p ≤ 1)).card ≤ ∑ p ∈ P, ov p := by
    simp only [countAsSum, ← sum_add_distrib]
    apply sum_le_sum
    intro p _
    split <;> split <;> omega
  have hpair : (∑ p ∈ P, ov p) =
      ∑ i : Fin 12, ∑ j ∈ univ.filter (fun j : Fin 12 => i < j),
        (stripFin (r i) (t i) ∩ stripFin (r j) (t j)).card := by
    dsimp [P]
    rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product]
    apply sum_congr rfl
    intro i _
    rw [Finset.sum_filter]
  rw [hpair, pairDoubleCount] at htotal
  omega

private def r4 : Fin 4 → Nat := ![1,3,4,5]
private def t4 : Fin 4 → Fin 443 := ![0,127,257,281]

set_option maxRecDepth 16000 in
private theorem witness4 : undoubled r4 ∧
    ∀ i j : Fin 4, i ≠ j → Disjoint (stripFin (r4 i) (t4 i)) (stripFin (r4 j) (t4 j)) := by
  decide +kernel

end LROverlap

open LROverlap in
theorem Conjectures.LonelyRunner.Mod443UndoubledZeroOverlapCliqueBound : (
by
  classical
  exact
    let Strip : ℕ → Fin 443 → Finset (Fin 443) := fun d s =>
      Finset.univ.filter (fun x : Fin 443 => (d * x.val + 443 - s.val) % 443 < 43)
    let Undoubled : ∀ {n : ℕ}, (Fin n → ℕ) → Prop := fun r =>
      Function.Injective r ∧
      (∀ i, 1 ≤ r i ∧ r i ≤ 221) ∧
      ∀ i j, i ≠ j → (2 * r i) % 443 ≠ r j ∧ (2 * r i + r j) % 443 ≠ 0
    (∃ (r : Fin 4 → ℕ) (t : Fin 4 → Fin 443),
      Undoubled r ∧ ∀ i j : Fin 4, i ≠ j → Disjoint (Strip (r i) (t i)) (Strip (r j) (t j))) ∧
    (∀ r : Fin 5 → ℕ, Undoubled r →
      ∃ i j : Fin 5, i ≠ j ∧ ∀ t₁ t₂ : Fin 443, 1 ≤ (Strip (r i) t₁ ∩ Strip (r j) t₂).card) ∧
    (∀ r : Fin 6 → ℕ, Undoubled r →
      ∃ i j : Fin 6, i ≠ j ∧ ∀ t₁ t₂ : Fin 443, 2 ≤ (Strip (r i) t₁ ∩ Strip (r j) t₂).card) ∧
    (∀ (r : Fin 12 → ℕ) (t : Fin 12 → Fin 443), Undoubled r →
      21 ≤ ∑ x : Fin 443, ((Finset.univ.filter (fun i : Fin 12 => x ∈ Strip (r i) (t i))).card).choose 2)
) := by
  dsimp only
  refine ⟨⟨r4,t4,witness4⟩,?_,?_,?_⟩
  · intro r hr
    exact forced_pair ⟨0,by decide⟩ r hr (by decide)
  · intro r hr
    exact forced_pair ⟨1,by decide⟩ r hr (by decide)
  · intro r t hr
    exact coverage_overlap_sum r t hr
