import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCommon

/-!
Rational endpoints for the preliminary removal and the single mark.
All interval endpoints are in units of one over 300000, so that one
third and the shorter last interval have exact integer coordinates.
-/
noncomputable section
namespace ChenMass.Grid
open Finset

structure Row where
  z : ℕ
  x : ℕ
  y : ℕ
  r : ℕ

def unit (n : ℕ) : ℝ := (n:ℝ) / 300000

def front (j : ℕ) := 27000 + 30*j
def edge (j : ℕ) := if j < 699 then 30000 + 100*j else if j = 699 then 99840 else 100000

def first (j : ℕ) : Row :=
  ⟨front j - 1, front j, front (j+1), min 134967 (5*(front j - 1))⟩

def cut (j : ℕ) := min 29999 (max 27000 ((130350-edge (j+1))/2))
def level (j : ℕ) := if j < 699 then 169482 else 149667

def second (j : ℕ) : Row :=
  ⟨cut j, edge j, edge (j+1), min 134967 (level j - edge (j+1))⟩

def test (c : Row) : Bool := decide (
  26700 ≤ c.z ∧ c.z ≤ 30000 ∧ c.z < c.x ∧ c.x ≤ c.y ∧ c.y ≤ 100000 ∧
  (c.y ≤ 99840 ∨ c.y+c.r+3 ≤ 149670) ∧ c.y+c.r+3 ≤ 169485 ∧
  3*c.z ≤ 2*c.r ∧ c.r ≤ 5*c.z ∧
  (c.z ≤ 27000 ∨ (c.y+2*c.z ≤ 130350 ∧ c.r+3 ≤ 134970)))

def allTests (f : ℕ → Row) : ℕ → Bool
  | 0 => true
  | n+1 => allTests f n && test (f n)

theorem tests {f : ℕ → Row} {n : ℕ} (h : allTests f n = true) :
    ∀ j < n, test (f j) = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [allTests, Bool.and_eq_true] at h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
    · exact ih h.1 j hlt
    exact h.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem validFirst : ∀ j < 100, test (first j) = true := by
  apply tests
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem validSecond : ∀ j < 700, test (second j) = true := by
  apply tests
  decide +kernel

theorem test_spec {c : Row} (h : test c = true) :
    26700 ≤ c.z ∧ c.z ≤ 30000 ∧ c.z < c.x ∧ c.x ≤ c.y ∧ c.y ≤ 100000 ∧
    (c.y ≤ 99840 ∨ c.y+c.r+3 ≤ 149670) ∧ c.y+c.r+3 ≤ 169485 ∧
    3*c.z ≤ 2*c.r ∧ c.r ≤ 5*c.z ∧
    (c.z ≤ 27000 ∨ (c.y+2*c.z ≤ 130350 ∧ c.r+3 ≤ 134970)) := by
  exact of_decide_eq_true h

def scale (c : Row) : ℝ := (c.r:ℝ) / (c.z:ℝ)

theorem scale_mul {c : Row} (h : test c = true) :
    unit c.z * scale c = unit c.r := by
  have hz : 0 < (c.z:ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 26700) (test_spec h).1)
  unfold unit scale
  field_simp

set_option maxHeartbeats 600000 in
theorem cell {c : Row} (h : test c = true) :
    Cell (unit c.z) (unit c.x) (unit c.y) (unit (c.r+3)) (scale c) := by
  obtain ⟨hz,hz',hx,hy,hc,hm,hd,hr,hr',ha⟩ := test_spec h
  have hp : 0 < (c.z : ℝ) := by exact_mod_cast (by omega : 0 < c.z)
  have hlo : (26700:ℝ) ≤ c.z := by exact_mod_cast hz
  have hhi : (c.z:ℝ) ≤ 30000 := by exact_mod_cast hz'
  have hx' : (c.z:ℝ) < c.x := by exact_mod_cast hx
  have hy' : (c.x:ℝ) ≤ c.y := by exact_mod_cast hy
  have hc' : (c.y:ℝ) ≤ 100000 := by exact_mod_cast hc
  have hd' : (c.y:ℝ)+c.r+3 ≤ 169485 := by exact_mod_cast hd
  have hr₁ : 3*(c.z:ℝ) ≤ 2*c.r := by exact_mod_cast hr
  have hr₂ : (c.r:ℝ) ≤ 5*c.z := by exact_mod_cast hr'
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold unit; linarith
  · unfold unit; linarith
  · unfold unit; linarith
  · unfold unit; linarith
  · unfold unit; linarith
  · rcases hm with hm|hm
    · left
      have : (c.y:ℝ) ≤ 99840 := by exact_mod_cast hm
      unfold unit; linarith
    right
    have : (c.y:ℝ)+c.r+3 ≤ 149670 := by exact_mod_cast hm
    unfold unit; push_cast; linarith
  · unfold unit; push_cast; linarith
  · exact (le_div_iff₀ hp).mpr (by linarith)
  · exact (div_le_iff₀ hp).mpr hr₂
  · rw [scale_mul h]
    unfold unit; push_cast; linarith
  · rcases ha with ha|⟨h₁,h₂⟩
    · left
      have : (c.z:ℝ) ≤ 27000 := by exact_mod_cast ha
      unfold unit; linarith
    right
    have he : (c.y:ℝ)+2*c.z ≤ 130350 := by exact_mod_cast h₁
    have hf : (c.r:ℝ)+3 ≤ 134970 := by exact_mod_cast h₂
    unfold unit; push_cast
    constructor <;> linarith

theorem second_z (j : ℕ) : unit (second j).z < 1/10 := by
  have hc : cut j < 30000 := by unfold cut; omega
  have h : (cut j:ℝ) < 30000 := by exact_mod_cast hc
  change (cut j:ℝ)/300000 < _
  linarith

theorem one_tenth : unit (front 100) = 1/10 := by norm_num [unit,front]
theorem start : unit (front 0) = 9/100 := by norm_num [unit,front]
theorem initial : unit (edge 0) = 1/10 := by norm_num [unit,edge]
theorem last : unit (edge 700) = 1/3 := by norm_num [unit,edge]

end ChenMass.Grid
end
