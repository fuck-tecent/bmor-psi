import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Enclosure
import Conjectures.Goldbach.Estermann1931AdditiveDivisor11over12.Staircase
open Finset
namespace Estermann

def lowerEdge (A x : ℕ) := max x (A/x+1)
def upperEdge (B x : ℕ) := B/x
def innerLow (A l h : ℕ) := max h (A/l+1)
def outerLow (A l h : ℕ) := max l (A/h+1)

theorem edge_enclosure {l x h : ℕ} (hl : 0 < l) (hlx : l ≤ x) (hxh : x ≤ h) (A B : ℕ) :
    Icc (innerLow A l h) (B/h) ⊆ Icc (lowerEdge A x) (upperEdge B x) ∧
    Icc (lowerEdge A x) (upperEdge B x) ⊆ Icc (outerLow A l h) (B/l) := by
  have h1 : A/x ≤ A/l := Nat.div_le_div_left hlx hl
  have h2 : A/h ≤ A/x := Nat.div_le_div_left hxh (by omega)
  have h3 : B/h ≤ B/x := Nat.div_le_div_left hxh (by omega)
  have h4 : B/x ≤ B/l := Nat.div_le_div_left hlx hl
  constructor <;> intro y hy <;>
    simp only [mem_Icc,innerLow,outerLow,lowerEdge,upperEdge, max_le_iff] at * <;> omega

theorem integer_div_bounds {B x : ℕ} (hx : 0 < x) :
    (↑(B/x):ℝ) ≤ (B:ℝ)/x ∧ (B:ℝ)/x < (↑(B/x):ℝ)+1 := by
  have hx' : (0:ℝ)<x := by exact_mod_cast hx
  constructor
  · apply (le_div_iff₀ hx').mpr
    exact_mod_cast Nat.div_mul_le_self B x
  · apply (div_lt_iff₀ hx').mpr
    exact_mod_cast ((Nat.div_lt_iff_lt_mul hx).mp (Nat.lt_succ_self (B/x)))

theorem rounded_reciprocal {X l h B : ℕ} (hX : 0 < X) (hXl : X ≤ l) (hlh : l ≤ h) :
    (↑(B/l):ℝ) - ↑(B/h) ≤ 1 + (B:ℝ)*((h:ℝ)-l)/(X:ℝ)^2 := by
  have hu := (integer_div_bounds (B:=B) (x:=l) (by omega)).1
  have hv := (integer_div_bounds (B:=B) (x:=h) (by omega)).2
  have hr := reciprocal_oscillation (X:=(X:ℝ)) (u:=(l:ℝ)) (v:=(h:ℝ)) (B:=(B:ℝ))
    (by exact_mod_cast hX) (by exact_mod_cast hXl) (by exact_mod_cast hlh) le_rfl (Nat.cast_nonneg _)
  linarith

theorem mass_width {X l h A B : ℕ} (hX : 0 < X) (hXl : X ≤ l) (hlh : l ≤ h) (hAB : A ≤ B) :
    ((Icc (outerLow A l h) (B/l)).card:ℝ) - (Icc (innerLow A l h) (B/h)).card ≤
      2 + ((h:ℝ)-l) + 2*(B:ℝ)*((h:ℝ)-l)/(X:ℝ)^2 := by
  have hl : 0 < l := by omega
  have ha : A/h ≤ A/l := Nat.div_le_div_left hlh hl
  have hb : B/h ≤ B/l := Nat.div_le_div_left hlh hl
  have hn : (Icc (outerLow A l h) (B/l)).card ≤
      (Icc (innerLow A l h) (B/h)).card + (h-l)+(A/l-A/h)+(B/l-B/h) := by
    simp only [Nat.card_Icc, innerLow, outerLow]
    omega
  have hr := (show ((Icc (outerLow A l h) (B/l)).card:ℝ) ≤ _ from
    Nat.cast_le.mpr hn)
  push_cast [Nat.cast_sub hlh, Nat.cast_sub ha, Nat.cast_sub hb] at hr
  have h1 := rounded_reciprocal (B:=A) hX hXl hlh
  have h2 := rounded_reciprocal (B:=B) hX hXl hlh
  have hdiff : 0 ≤ (h:ℝ)-l := sub_nonneg.mpr (by exact_mod_cast hlh)
  have hh : (A:ℝ)*((h:ℝ)-l)/(X:ℝ)^2 ≤ (B:ℝ)*((h:ℝ)-l)/(X:ℝ)^2 := by gcongr
  rw [show 2*(B:ℝ)*((h:ℝ)-l)/(X:ℝ)^2 = 2*((B:ℝ)*((h:ℝ)-l)/(X:ℝ)^2) by ring]
  linarith only [hr,h1,h2,hh]
end Estermann
