import Mathlib

section PsTableScope

/- Finite upper bounds for paths of marked primes. Each unit in the table
   denotes 1 / 10^8. A true flag indicates an odd (negative) next step. -/
namespace PS.DP
open Finset
abbrev Table := Bool → ℕ → ℕ → ℕ
def first (odd : Bool) : ℕ := if odd then 120 else 80
def up (x y : ℕ) := (x+y-1)/y
def peak (f : ℕ → ℕ) (l r : ℕ) : ℕ :=
  (Icc (min 143 l) (min 143 r)).sup f
def bcost (f : ℕ → ℕ) (k i : ℕ) :=
  up (peak f (i*(k+1)/(k+1-40)) ((i+1)*k/(k-40))) (k-40)
def scost (f : ℕ → ℕ) (k i : ℕ) :=
  up (peak f ((i*k-5760)/(k-40)) (((i+1)*(k+1)-5760)/(k+1-40))) (k-40)
def dropCost (k : ℕ) :=
  up (100000000*(k+1-120)*(k+1-40)) (80*(k+1-80)*(k-40))
def lockCost (k i : ℕ) :=
  up (100000000*(i+1)*k) (max 1 ((288-i-1)*k-11520)*(k-40))
def oddStep (k i B S : ℕ) : ℕ :=
  let p := i*k
  let q := (143-i)*k
  let r := (287-i)*k
  let v := if k < 160 then dropCost k else max B S
  let v := if 140 ≤ k then min v (max B S) else v
  let v := if 5760 ≤ p ∧ (11520 ≤ p ∨ 28800 ≤ r) then min v S else v
  if 11520 ≤ q ∧ (5760 ≤ p ∨ 34560 ≤ r) then min v B else v
def evenStep (k i B S : ℕ) : ℕ :=
  let v := if k < 120 then max (max B S) (lockCost k i) else max B S
  let v := if 5760 ≤ i*k then min v S else v
  let v := if 11520 ≤ (143-i)*k then min v B else v
  if 23040 ≤ (287-i)*k ∧ k < 120 then min v (lockCost k i) else v
def inc (t : Table) (o : Bool) (k i : ℕ) : ℕ :=
  let f := t (!o) (max (first (!o)) (k-40))
  let B := bcost f k i
  let S := scost f k i
  if o then oddStep k i B S else evenStep k i B S

def rmin (X Y : ℕ) : ℕ := 500-X-Y-2
def rootPeak (f : ℕ → ℕ) (R x : ℕ) :=
  peak f (144*(200-x-1)/(R+1)) (144*(200-x)/(R+1))
def rootNum (t : Table) (X Y : ℕ) :=
  let R := rmin X Y
  let f := t true (max 120 (40*R/(Y+1)))
  if 7*(Y+1) ≤ R then up 1814 (4^(R/(Y+1)-7))
  else if X+1 ≤ 150 then min (rootPeak f R X) (rootPeak f R Y) else rootPeak f R X
def rootFee (t : Table) (X Y : ℕ) :=
  up ((if X < 136 then 32 else 16)*50*rootNum t X Y) (X*Y*rmin X Y)
structure Checked (t : Table) : Prop where
  step : ∀ o k i, first o ≤ k → k < 280 → i < 144 →
    t o (k+1) i + inc t o k i ≤ t o k i
  endrow : ∀ o i, i < 144 → t o 280 i = 1814
  small : ∀ o i, i < 144 → t o 240 i ≤ 4*1814
  start : (∑ Y ∈ Ico 1 136, ∑ X ∈ Ico Y 200, rootFee t X Y) ≤ 3366420

noncomputable section
def col (θ : ℝ) := min 143 ⌊144*θ⌋₊
def row (o : Bool) (u : ℝ) := max (first o) ⌊40*u⌋₊
def pot (t : Table) (o : Bool) (θ u : ℝ) : ℝ :=
  if 7 ≤ u then 1814 / (4:ℝ)^(⌊u⌋₊-7) else (t o (row o u) (col θ) : ℝ)
def AfterOK (θ v : ℝ) : Prop := 1 ≤ θ*v ∨ 4 ≤ (2-θ)*v
def Child (o : Bool) (θ v u : ℝ) : Prop :=
  ((1 ≤ θ*v ∧ u = (θ*v-1)/(v-1)) ∨ (2 ≤ (1-θ)*v ∧ u = θ*v/(v-1))) ∧
  (o = true → AfterOK u (v-1))
def OptionCost (t : Table) (o : Bool) (θ v E : ℝ) : Prop :=
  (∃ u, Child o θ v u ∧ pot t (!o) u (v-1) ≤ E) ∨
  (o = true ∧ v ≤ 4 ∧ 100000000 * Real.log (v-2) ≤ E) ∨
  (o = false ∧ v < 3 ∧ 4 ≤ (2-θ)*v ∧
    100000000 * (θ*v / ((2-θ)*v-2)) ≤ E)
end
end PS.DP

end PsTableScope

section PsMonoScope

/-! The table entries decrease up to the endpoint, where the geometric tail starts. -/

noncomputable section
namespace PS.DP
open Finset

theorem up_le_pay (x y : ℕ) (hy : 0 < y) : (x:ℝ) ≤ (up x y:ℝ) * y := by
  have h : x ≤ up x y * y := by
    rw [up, mul_comm]
    have h₁ := Nat.mod_add_div (x+y-1) y
    have h₂ := Nat.mod_lt (x+y-1) hy
    omega
  exact_mod_cast h

theorem peak_le_pay (f : ℕ → ℕ) (l r : ℕ) (θ : ℝ) (hl : min 143 l ≤ col θ)
    (hr : col θ ≤ min 143 r) : (f (col θ):ℝ) ≤ (peak f l r:ℝ) :=
  Nat.cast_le.mpr (Finset.le_sup (f := f) (mem_Icc.mpr ⟨hl,hr⟩))

theorem pot_nonneg (t : Table) (o : Bool) (θ u : ℝ) : 0 ≤ pot t o θ u := by
  unfold pot
  split <;> positivity

theorem antitone_rows {t : Table} (ht : Checked t) (o : Bool) {i l r : ℕ}
    (hi : i < 144) (hl : first o ≤ l) (hlr : l ≤ r) (hr : r ≤ 280) :
    t o r i ≤ t o l i := by
  induction r, hlr using Nat.le_induction with
  | base => exact le_rfl
  | succ r hle ih =>
    have h := ht.step o r i (hl.trans hle) hr hi
    exact (Nat.le_of_add_right_le h).trans (ih (Nat.le_of_succ_le hr))

private theorem col_lt (θ : ℝ) : col θ < 144 :=
  lt_of_le_of_lt (min_le_left _ _) (by decide)

private theorem row_le_end (o : Bool) {u : ℝ} (hu : u < 7) : row o u ≤ 280 := by
  refine max_le ?_ ?_
  · unfold first
    split <;> decide
  · have h : 40*u ≤ ((280:ℕ):ℝ) := by push_cast; linarith only [hu]
    exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast _)

theorem pot_anti {t : Table} (ht : Checked t) (o : Bool) (θ : ℝ) : Antitone (pot t o θ) := by
  intro u v huv
  by_cases hu : 7 ≤ u
  · simp only [pot, ite_eq_left hu, ite_eq_left (hu.trans huv)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.sub_le_sub_right (Nat.floor_mono huv) 7))
  rw [pot, pot, ite_eq_right hu]
  by_cases hv : 7 ≤ v
  · rw [ite_eq_left hv]
    have hc := antitone_rows ht o (col_lt θ) (le_max_left _ _) (row_le_end o (not_le.mp hu)) le_rfl
    rw [ht.endrow o _ (col_lt θ)] at hc
    refine (div_le_self (by norm_num : (0:ℝ) ≤ 1814)
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4))).trans ?_
    exact_mod_cast hc
  rw [ite_eq_right hv]
  have hr : row o u ≤ row o v :=
    max_le_max le_rfl (Nat.floor_mono (mul_le_mul_of_nonneg_left huv (by norm_num)))
  exact Nat.cast_le.mpr (antitone_rows ht o (col_lt θ) (le_max_left _ _) hr
    (row_le_end o (not_le.mp hv)))

theorem pot_tail {t : Table} (ht : Checked t) (o : Bool) (θ : ℝ) {j : ℕ} {u : ℝ}
    (hu : 6 + (j:ℝ) ≤ u) : pot t o θ u ≤ 4 * 1814 / (4:ℝ)^j := by
  cases j with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at hu
    refine (pot_anti ht o θ hu).trans ?_
    have he : row o 6 = 240 := by
      cases o <;> norm_num [row, first]
    rw [pot, ite_eq_right (by norm_num : ¬(7:ℝ) ≤ 6), he, pow_zero, div_one]
    exact_mod_cast ht.small o _ (col_lt θ)
  | succ j =>
    push_cast at hu
    have h₇ : (7:ℝ) ≤ u := by linarith only [hu, Nat.cast_nonneg (α := ℝ) j]
    have hj : j+7 ≤ ⌊u⌋₊ := Nat.le_floor (by push_cast; linarith only [hu])
    rw [pot, ite_eq_left h₇, pow_succ', mul_div_mul_left _ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (by omega))

end PS.DP
end

end PsMonoScope

section PsChildBoundsScope

/-!
The two child parameters have opposite monotonicity in the parent height.
The natural differences in the second range clip negative endpoints to zero.
-/
noncomputable section
namespace PS.DP

private theorem parent_columns {i : ℕ} {θ : ℝ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hi : i = col θ) : (i:ℝ) ≤ 144*θ ∧ 144*θ ≤ (i:ℝ)+1 := by
  rw [hi, col, Nat.cast_min, Nat.cast_ofNat]
  constructor
  · exact (min_le_right _ _).trans (Nat.floor_le (by positivity))
  · rcases le_total (143:ℝ) (⌊144*θ⌋₊:ℝ) with h|h
    · rw [min_eq_left h]
      linarith
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one _).le

private theorem lower_col {n a d : ℕ} {w : ℝ} (hd : 0 < d)
    (h : (n:ℝ)-a ≤ 144*w*d) : min 143 ((n-a)/d) ≤ col w := by
  refine min_le_min_left 143 ?_
  by_cases ha : a ≤ n
  · apply Nat.le_floor
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < d by positivity)
    have hx : (((n-a)/d:ℕ):ℝ)*d ≤ ((n-a:ℕ):ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (n-a) d
    rw [Nat.cast_sub ha] at hx
    exact hx.trans h
  · simp [Nat.sub_eq_zero_of_le (le_of_not_ge ha)]

private theorem upper_col {n a d : ℕ} {w : ℝ} (hd : 0 < d)
    (h : 144*w*d ≤ (n:ℝ)-a) : col w ≤ min 143 ((n-a)/d) := by
  refine min_le_min_left 143 ?_
  by_cases hw : 0 ≤ 144*w
  · apply (Nat.le_div_iff_mul_le hd).mpr
    have hc := (mul_le_mul_of_nonneg_right (Nat.floor_le hw)
      (show (0:ℝ) ≤ d by positivity)).trans h
    have ha : a ≤ n := by
      have : (a:ℝ) ≤ n := by
        linarith [mul_nonneg hw (show (0:ℝ) ≤ d by positivity)]
      exact_mod_cast this
    rw [← Nat.cast_sub ha] at hc
    exact_mod_cast hc
  · rw [Nat.floor_of_nonpos (le_of_not_ge hw)]
    exact Nat.zero_le _

private theorem child_payment {t : Table} (_ht : Checked t) {o : Bool} {v w : ℝ}
    {l r k : ℕ} (hk : 80 ≤ k) (hk1 : k < 280) (hl : (k:ℝ) ≤ 40*v)
    (hu : 40*v < (k:ℝ)+1) (hlo : min 143 l ≤ col w) (hhi : col w ≤ min 143 r) :
    pot t o w (v-1) ≤
      (up (peak (t o (max (first o) (k-40))) l r) (k-40):ℝ) * ((k:ℝ)-40) := by
  have hb : (80:ℝ) ≤ k := by exact_mod_cast hk
  have hc : (k:ℝ) < 280 := by exact_mod_cast hk1
  have hv : ¬7 ≤ v-1 := by linarith
  have he : ⌊40*(v-1)⌋₊ = k-40 := by
    rw [Nat.floor_eq_iff (by linarith : 0 ≤ 40*(v-1)), Nat.cast_sub (by omega : 40 ≤ k),
      Nat.cast_ofNat]
    constructor <;> linarith
  rw [pot, ite_eq_right hv, row, he]
  refine (peak_le_pay _ l r w hlo hhi).trans ?_
  have h := up_le_pay (peak (t o (max (first o) (k-40))) l r) (k-40) (by omega)
  rw [Nat.cast_sub (by omega : 40 ≤ k), Nat.cast_ofNat] at h
  exact h

theorem bcost_bound {t : Table} (ht : Checked t) {o : Bool} {θ v : ℝ} {k i : ℕ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hi : i = col θ) (hk : first o ≤ k)
    (hk1 : k < 280) (hl : (k:ℝ) ≤ 40*v) (hu : 40*v < (k:ℝ)+1) :
    pot t (!o) (θ*v/(v-1)) (v-1) ≤
      (bcost (t (!o) (max (first (!o)) (k-40))) k i:ℝ) * ((k:ℝ)-40) := by
  have hk0 : 80 ≤ k := by unfold first at hk; split at hk <;> omega
  have hb : (80:ℝ) ≤ k := by exact_mod_cast hk0
  have hv : 0 < v-1 := by linarith
  obtain ⟨hi₀,hi₁⟩ := parent_columns hθ hθ1 hi
  unfold bcost
  refine child_payment ht hk0 hk1 hl hu ?_ ?_
  · refine lower_col (n := i*(k+1)) (a := 0) (by omega : 0 < k+1-40) ?_
    rw [Nat.cast_sub (by omega : 40 ≤ k+1)]
    push_cast
    rw [sub_zero, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hv]
    have h := mul_le_mul_of_nonneg_right hi₀
      (show 0 ≤ ((k:ℝ)+1)*(v-1) by positivity)
    linarith only [h,mul_le_mul_of_nonneg_left hu.le hθ]
  · refine upper_col (n := (i+1)*k) (a := 0) (by omega : 0 < k-40) ?_
    rw [Nat.cast_sub (by omega : 40 ≤ k)]
    push_cast
    rw [sub_zero, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hv]
    have h := mul_le_mul_of_nonneg_right hi₁ (show 0 ≤ (k:ℝ)*(v-1) by positivity)
    linarith only [h,mul_le_mul_of_nonneg_left hl hθ]

theorem scost_bound {t : Table} (ht : Checked t) {o : Bool} {θ v : ℝ} {k i : ℕ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hi : i = col θ) (hk : first o ≤ k)
    (hk1 : k < 280) (hl : (k:ℝ) ≤ 40*v) (hu : 40*v < (k:ℝ)+1) :
    pot t (!o) ((θ*v-1)/(v-1)) (v-1) ≤
      (scost (t (!o) (max (first (!o)) (k-40))) k i:ℝ) * ((k:ℝ)-40) := by
  have hk0 : 80 ≤ k := by unfold first at hk; split at hk <;> omega
  have hb : (80:ℝ) ≤ k := by exact_mod_cast hk0
  have hv : 0 < v-1 := by linarith
  obtain ⟨hi₀,hi₁⟩ := parent_columns hθ hθ1 hi
  unfold scost
  refine child_payment ht hk0 hk1 hl hu ?_ ?_
  · refine lower_col (by omega : 0 < k-40) ?_
    rw [Nat.cast_sub (by omega : 40 ≤ k)]
    push_cast
    rw [← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hv]
    have h := mul_le_mul_of_nonneg_right hi₀ (show 0 ≤ (k:ℝ)*(v-1) by positivity)
    linarith only [h,mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hθ1)]
  · refine upper_col (by omega : 0 < k+1-40) ?_
    rw [Nat.cast_sub (by omega : 40 ≤ k+1)]
    push_cast
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hv]
    have h := mul_le_mul_of_nonneg_right hi₁
      (show 0 ≤ ((k:ℝ)+1)*(v-1) by positivity)
    linarith only [h,mul_le_mul_of_nonneg_left hu.le (sub_nonneg.mpr hθ1)]

end PS.DP
end

end PsChildBoundsScope

section PsRootBoundsScope

/-! Root choices on the mesh of width 1/50. For either assignment of the
first two marks, the extreme column ratios occur at opposite corners. -/

noncomputable section
namespace PS.DP

private theorem root_cols {x y : ℝ} {X Y r : ℕ}
    (hx : X < 200) (hy : Y < 200) (hr : r + X + Y = 498)
    (hxl : (X:ℝ) < 50*x) (hxu : 50*x ≤ (X:ℝ)+1)
    (hyl : (Y:ℝ) < 50*y) (hyu : 50*y ≤ (Y:ℝ)+1) :
    min 143 (144*(200-X-1)/(r+1)) ≤ col ((4-x)/(10-x-y)) ∧
    col ((4-x)/(10-x-y)) ≤ min 143 (144*(200-X)/(r+1)) := by
  have hx' : (X:ℝ)+1 ≤ 200 := by exact_mod_cast hx
  have hy' : (Y:ℝ)+1 ≤ 200 := by exact_mod_cast hy
  have hr' : (r:ℝ)+X+Y = 498 := by exact_mod_cast hr
  have hden : 0 < 10-x-y := by linarith only [hx', hy', hxu, hyu]
  have heq : ((r+1:ℕ):ℝ) = 499-X-Y := by push_cast; linarith only [hr']
  have hl : ((144*(200-X-1):ℕ):ℝ) / ((r+1:ℕ):ℝ) ≤ 144*((4-x)/(10-x-y)) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hden, heq,
      Nat.cast_mul, Nat.cast_sub (show 1 ≤ 200-X by omega), Nat.cast_sub hx.le]
    push_cast
    have hcross := mul_le_mul (show 200-(X:ℝ)-1 ≤ 200-50*x by linarith only [hxu])
      (show 300-50*y ≤ 300-(Y:ℝ) by linarith only [hyl])
      (by linarith only [hy', hyu]) (by linarith only [hx', hxu])
    linarith only [hcross]
  have hu : 144*((4-x)/(10-x-y)) ≤ ((144*(200-X):ℕ):ℝ) / ((r+1:ℕ):ℝ) := by
    rw [← mul_div_assoc, div_le_div_iff₀ hden (by positivity), heq,
      Nat.cast_mul, Nat.cast_sub hx.le]
    push_cast
    have hcross := mul_le_mul (show 200-50*x ≤ 200-(X:ℝ) by linarith only [hxl])
      (show 300-(Y:ℝ)-1 ≤ 300-50*y by linarith only [hyu])
      (by linarith only [hy']) (by linarith only [hx'])
    linarith only [hcross]
  have h₁ := Nat.floor_mono hl
  have h₂ := Nat.floor_mono hu
  rw [Nat.floor_div_eq_div] at h₁ h₂
  exact ⟨min_le_min le_rfl h₁, min_le_min le_rfl h₂⟩

private theorem root_row (r Y : ℕ) :
    row true ((r:ℝ) / ((Y+1:ℕ):ℝ)) = max 120 (40*r/(Y+1)) := by
  rw [row, ← mul_div_assoc, Nat.floor_div_natCast,
      show (40:ℝ)*r = ((40*r:ℕ):ℝ) by push_cast; rfl, Nat.floor_natCast]
  rfl

private theorem root_base
    (t : Table) {x y : ℝ} {X Y r : ℕ}
    (hx : X < 200) (hy : Y < 200) (hr : r + X + Y = 498) (he : rmin X Y = r)
    (hxl : (X:ℝ) < 50*x) (hxu : 50*x ≤ (X:ℝ)+1)
    (hyl : (Y:ℝ) < 50*y) (hyu : 50*y ≤ (Y:ℝ)+1) :
    ∃ z, (z=x ∨ (x ≤ 3 ∧ z=y)) ∧
      pot t true ((4-z)/(10-x-y)) ((r:ℝ)/((Y+1:ℕ):ℝ)) ≤ (rootNum t X Y:ℝ) := by
  let f := t true (max 120 (40*r/(Y+1)))
  have h7 : (7:ℝ) ≤ (r:ℝ)/((Y+1:ℕ):ℝ) ↔ 7*(Y+1) ≤ r := by
    rw [le_div_iff₀ (by positivity)]
    norm_cast
  unfold rootNum
  rw [he]
  dsimp only
  by_cases h : 7*(Y+1) ≤ r
  · refine ⟨x, Or.inl rfl, ?_⟩
    rw [ite_eq_left h, pot, ite_eq_left (h7.mpr h), Nat.floor_div_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    exact_mod_cast up_le_pay 1814 (4^(r/(Y+1)-7)) (by positivity)
  rw [ite_eq_right h]
  have hpot (z : ℝ) : pot t true ((4-z)/(10-x-y)) ((r:ℝ)/((Y+1:ℕ):ℝ)) =
      (f (col ((4-z)/(10-x-y))) : ℝ) := by
    rw [pot, ite_eq_right (mt h7.mp h), root_row]
  have hpx : pot t true ((4-x)/(10-x-y)) ((r:ℝ)/((Y+1:ℕ):ℝ)) ≤ (rootPeak f r X:ℝ) := by
    rw [hpot]
    have hc := root_cols hx hy hr hxl hxu hyl hyu
    exact peak_le_pay f _ _ _ hc.1 hc.2
  by_cases ha : X+1 ≤ 150
  · rw [ite_eq_left ha]
    by_cases hm : rootPeak f r X ≤ rootPeak f r Y
    · rw [min_eq_left hm]
      exact ⟨x, Or.inl rfl, hpx⟩
    · rw [min_eq_right (not_le.mp hm).le]
      have hx3 : x ≤ 3 := by
        have h150 : (X:ℝ)+1 ≤ 150 := by exact_mod_cast ha
        linarith only [hxu,h150]
      refine ⟨y, Or.inr ⟨hx3,rfl⟩, ?_⟩
      rw [hpot, show 10-x-y = 10-y-x by ring]
      have hc := root_cols hy hx (show r + Y + X = 498 by omega) hyl hyu hxl hxu
      exact peak_le_pay f _ _ _ hc.1 hc.2
  · rw [ite_eq_right ha]
    exact ⟨x, Or.inl rfl, hpx⟩

theorem root_choice
    {t : Table} (ht : Checked t) {x y : ℝ} {X Y : ℕ}
    (hy : 1 ≤ Y) (hy1 : Y < 136) (hx : Y ≤ X) (hx1 : X < 200)
    (hxl : (X:ℝ) < 50*x) (hxu : 50*x ≤ (X:ℝ)+1)
    (hyl : (Y:ℝ) < 50*y) (hyu : 50*y ≤ (Y:ℝ)+1) :
    let R := 10-x-y
    ∃ z, (z=x ∨ (x ≤ 3 ∧ z=y)) ∧
      (if x ≤ 68/25 then (32:ℝ) else 16) * pot t true ((4-z)/R) (R/y) / R ≤
        (rootFee t X Y:ℝ) * X * Y := by
  intro R
  let r := rmin X Y
  have hr : r + X + Y = 498 := by unfold r rmin; omega
  have hrpos : 0 < r := by omega
  have hypos : 0 < y := by linarith only [hyl, Nat.cast_nonneg (α := ℝ) Y]
  have hrR : (r:ℝ) ≤ 50*R := by
    have hr' : (r:ℝ)+X+Y = 498 := by exact_mod_cast hr
    unfold R
    linarith only [hr', hxu, hyu]
  have hR : 0 < R := by linarith only [hrR, show (0:ℝ) < r by exact_mod_cast hrpos]
  have hu : (r:ℝ)/((Y+1:ℕ):ℝ) ≤ R/y := by
    rw [div_le_div_iff₀ (by positivity) hypos]
    push_cast
    calc
      _ ≤ 50*R*y := mul_le_mul_of_nonneg_right hrR hypos.le
      _ = R*(50*y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hyu hR.le
  obtain ⟨z, hz, hcap⟩ := root_base t hx1 (by omega) hr rfl hxl hxu hyl hyu
  refine ⟨z, hz, ?_⟩
  have hpot := (pot_anti ht true ((4-z)/R) hu).trans hcap
  let C := if X < 136 then (32:ℕ) else 16
  have hw : (if x ≤ 68/25 then (32:ℝ) else 16) = C := by
    by_cases hX : X < 136
    · have hX' : (X:ℝ)+1 ≤ 136 := by exact_mod_cast hX
      have h : x ≤ 68/25 := by linarith only [hX', hxu]
      simp [C, hX, h]
    · have hX' : (136:ℝ) ≤ X := by exact_mod_cast not_lt.mp hX
      have h : ¬ x ≤ 68/25 := by linarith only [hX', hxl]
      simp [C, hX, h]
  have hcharge : (C:ℝ)*50*rootNum t X Y ≤ (rootFee t X Y:ℝ) * ((X:ℝ)*Y*r) := by
    have hX : 0 < X := hy.trans hx
    have hY : 0 < Y := hy
    have h := up_le_pay (C*50*rootNum t X Y) (X*Y*r) (by positivity)
    simpa only [rootFee, C, r, Nat.cast_mul, Nat.cast_ofNat] using h
  rw [hw, div_le_iff₀ hR]
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 50 by norm_num)
  calc
    _ ≤ (C:ℝ)*rootNum t X Y*50 := by gcongr
    _ = (C:ℝ)*50*rootNum t X Y := by ring
    _ ≤ (rootFee t X Y:ℝ) * ((X:ℝ)*Y*r) := hcharge
    _ ≤ (rootFee t X Y:ℝ) * ((X:ℝ)*Y*(50*R)) := by gcongr
    _ = _ := by ring

end PS.DP
end

end PsRootBoundsScope

section PsTerminalScope

/-! Terminal costs for the two parities of the sieve. -/
namespace PS.DP

private theorem paid_ratio
    {x y k : ℕ} (hy : 0 < y) (hk : 40 < k) :
    (x:ℝ)/y ≤ (up x (y*(k-40)):ℝ) * ((k:ℝ)-40) := by
  rw [div_le_iff₀ (by positivity : (0:ℝ) < y)]
  have hp := up_le_pay x (y*(k-40)) (Nat.mul_pos hy (Nat.sub_pos_of_lt hk))
  rw [Nat.cast_mul,Nat.cast_sub hk.le,Nat.cast_ofNat] at hp
  exact hp.trans_eq (by ring)

private theorem log_cap {x : ℝ} (hx : 1 ≤ x) :
    Real.log x ≤ (x^2 - 1)/(2*x) := by
  have hx' := zero_lt_one.trans_le hx
  refine (Real.self_le_sinh_iff.mpr (Real.log_nonneg hx)).trans_eq ?_
  rw [Real.sinh_eq,Real.exp_neg,Real.exp_log hx']
  field_simp

theorem drop_bound
    {v : ℝ} {k : ℕ} (hk : 120 ≤ k) (hk1 : k < 160)
    (hl : (k:ℝ) ≤ 40*v) (hu : 40*v < (k:ℝ)+1) :
    100000000 * Real.log (v-2) ≤ (dropCost k:ℝ) * ((k:ℝ)-40) := by
  have hk' : 120 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk1' : (k:ℝ) < 160 := by exact_mod_cast hk1
  let x := ((k:ℝ)+1-80)/40
  have hx : 1 ≤ x := by unfold x; linarith
  have hlog := Real.log_le_log (by linarith : 0 < v-2) (by unfold x; linarith : v-2 ≤ x)
  have hp : (0:ℝ) < k+1-80 := by linarith
  unfold dropCost
  refine le_trans ?_ (paid_ratio (by omega) (by omega))
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (show 120 ≤ k+1 by omega),Nat.cast_sub (show 40 ≤ k+1 by omega),
    Nat.cast_sub (show 80 ≤ k+1 by omega)]
  push_cast
  refine (mul_le_mul_of_nonneg_left (hlog.trans (log_cap hx))
    (by norm_num : (0:ℝ) ≤ 100000000)).trans_eq ?_
  unfold x
  field_simp
  ring

private theorem lock_ratio {θ v i k : ℝ} (hθ : 0 ≤ θ) (hi : 144*θ ≤ i+1)
    (hv : 1 ≤ v) (hk : 0 ≤ k) (hl : k ≤ 40*v)
    (ha : 4 ≤ (2-θ)*v) (hd : 0 < (288-i-1)*k-11520) :
    θ*v / ((2-θ)*v-2) ≤ (i+1)*k/((288-i-1)*k-11520) := by
  rw [div_le_div_iff₀ (by linarith) hd]
  have h₁ := mul_nonneg (sub_nonneg.mpr hi) (mul_nonneg hk (sub_nonneg.mpr hv))
  have h₂ := mul_nonneg hθ (sub_nonneg.mpr hl)
  linarith only [h₁,h₂]

theorem lock_bound
    {θ v : ℝ} {k i : ℕ} (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hi : i = col θ)
    (hk : 80 ≤ k) (hk1 : k < 120) (hl : (k:ℝ) ≤ 40*v) (hu : 40*v < (k:ℝ)+1)
    (ha : 4 ≤ (2-θ)*v) :
    100000000 * (θ*v / ((2-θ)*v-2)) ≤ (lockCost k i:ℝ) * ((k:ℝ)-40) := by
  have hk' : 80 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk1' : (k:ℝ)+1 ≤ 120 := by exact_mod_cast (show k+1 ≤ 120 by omega)
  have hv : v ≤ 3 := by linarith
  have hθ' : 144*θ ≤ 96 := by
    linarith [mul_le_mul_of_nonneg_left hv (by linarith : 0 ≤ 2-θ)]
  have hf : ⌊144*θ⌋₊ ≤ 96 := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ 144*θ)).trans hθ'
  rw [col,min_eq_right (show ⌊144*θ⌋₊ ≤ 143 by omega)] at hi
  have hi' : 144*θ ≤ (i:ℝ)+1 := by
    rw [hi]
    exact (Nat.lt_floor_add_one _).le
  have hd : 11520 < (288-i-1)*k :=
    lt_of_lt_of_le (by decide : 11520 < 191*80) (Nat.mul_le_mul (by omega) hk)
  have hd' : 0 < (288-(i:ℝ)-1)*k-11520 := by
    have h : (11520:ℝ) < ((288-i-1:ℕ):ℝ)*k := by exact_mod_cast hd
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one,Nat.cast_ofNat] at h
    exact sub_pos.mpr h
  have h := lock_ratio hθ hi' (by linarith : 1 ≤ v) (Nat.cast_nonneg k) hl ha hd'
  unfold lockCost
  rw [max_eq_right (show 1 ≤ (288-i-1)*k-11520 by omega)]
  refine le_trans ?_ (paid_ratio (by omega) (by omega))
  rw [Nat.cast_sub hd.le,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  rw [mul_assoc (100000000:ℝ),mul_div_assoc (100000000:ℝ)]
  exact mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 100000000)

end PS.DP

end PsTerminalScope

section PsChoicesScope

namespace PS.DP

private def smallOK (o : Bool) (θ v : ℝ) : Prop :=
  1 ≤ θ*v ∧ (o = true → 2 ≤ θ*v ∨ 5 ≤ (2-θ)*v)

private def bigOK (o : Bool) (θ v : ℝ) : Prop :=
  2 ≤ (1-θ)*v ∧ (o = true → 1 ≤ θ*v ∨ 6 ≤ (2-θ)*v)

private lemma small_child {o : Bool} {θ v : ℝ} (hv : 1 < v) (hs : smallOK o θ v) :
    Child o θ v ((θ*v-1)/(v-1)) := by
  refine ⟨Or.inl ⟨hs.1,rfl⟩, fun ho => ?_⟩
  unfold AfterOK
  rw [div_mul_cancel₀ _ (by linarith : v-1 ≠ 0), sub_mul,
    div_mul_cancel₀ _ (by linarith : v-1 ≠ 0)]
  rcases hs.2 ho with h | h
  · exact Or.inl (by linarith only [h])
  · exact Or.inr (by linarith only [h])

private lemma big_child {o : Bool} {θ v : ℝ} (hv : 1 < v) (hb : bigOK o θ v) :
    Child o θ v (θ*v/(v-1)) := by
  refine ⟨Or.inr ⟨hb.1,rfl⟩, fun ho => ?_⟩
  unfold AfterOK
  rw [div_mul_cancel₀ _ (by linarith : v-1 ≠ 0), sub_mul,
    div_mul_cancel₀ _ (by linarith : v-1 ≠ 0)]
  rcases hb.2 ho with h | h
  · exact Or.inl h
  · exact Or.inr (by linarith only [h])

private lemma feasible (o : Bool) (θ : ℝ) {v : ℝ} (hv : 7/2 ≤ v) :
    smallOK o θ v ∨ bigOK o θ v := by
  by_cases hs : 1 ≤ θ*v
  · refine Or.inl ⟨hs, fun _ => ?_⟩
    exact or_iff_not_imp_left.mpr fun h => by linarith only [hv,h]
  · exact Or.inr ⟨by linarith only [hv,hs], fun _ => Or.inr (by linarith only [hv,hs])⟩

private lemma option_mono {t : Table} {o : Bool} {θ v x y : ℝ} (h : x ≤ y)
    (hx : OptionCost t o θ v x) : OptionCost t o θ v y := by
  rcases hx with ⟨u,hc,hp⟩ | ⟨ho,hv,hp⟩ | ⟨ho,hv,ha,hp⟩
  · exact Or.inl ⟨u,hc,hp.trans h⟩
  · exact Or.inr (Or.inl ⟨ho,hv,hp.trans h⟩)
  · exact Or.inr (Or.inr ⟨ho,hv,ha,hp.trans h⟩)

private lemma choose_min {P : ℕ → Prop} {x y : ℕ} {p : Prop} [Decidable p]
    (hx : P x) (hy : p → P y) : P (if p then min x y else x) := by
  by_cases h : p
  · rw [ite_eq_left h]
    rcases le_total x y with hh | hh
    · rwa [min_eq_left hh]
    · rw [min_eq_right hh]
      exact hy h
  · rwa [ite_eq_right h]

private lemma cell_lower {θ v : ℝ} {k i : ℕ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hi : i = col θ) (hl : (k:ℝ) ≤ 40*v) :
    ((i*k : ℕ):ℝ) ≤ 5760*(θ*v) ∧
    (((143-i)*k : ℕ):ℝ) ≤ 5760*((1-θ)*v) ∧
    (((287-i)*k : ℕ):ℝ) ≤ 5760*((2-θ)*v) := by
  have hi0 : i ≤ 143 := by rw [hi]; exact min_le_left _ _
  have hiL : (i:ℝ) ≤ 144*θ := by
    rw [hi]
    exact (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le (by positivity))
  have hiU : 144*θ ≤ (i:ℝ)+1 := by
    rw [hi,col]
    rcases le_total 143 ⌊144*θ⌋₊ with h | h
    · rw [min_eq_left h]
      push_cast
      linarith only [hθ1]
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one _).le
  have hq : ((143-i : ℕ):ℝ) ≤ 144*(1-θ) := by
    rw [Nat.cast_sub hi0]
    push_cast
    linarith only [hiU]
  have hr : ((287-i : ℕ):ℝ) ≤ 144*(2-θ) := by
    rw [Nat.cast_sub (show i ≤ 287 by omega)]
    push_cast
    linarith only [hiU]
  have aux {d : ℕ} {x : ℝ} (hd : (d:ℝ) ≤ 144*x) :
      ((d*k : ℕ):ℝ) ≤ 5760*(x*v) := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hd hl (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hd)).trans_eq (by ring)
  exact ⟨aux hiL,aux hq,aux hr⟩

private lemma grid_ok {q m : ℕ} {x : ℝ} (h : (m:ℝ) ≤ 5760*x) (hg : 5760*q ≤ m) :
    (q:ℝ) ≤ x := by
  have hr : (5760:ℝ)*q ≤ m := by exact_mod_cast hg
  linarith only [h,hr]

private lemma odd_options {P : ℕ → Prop} {k i B S : ℕ} {θ v : ℝ}
    (hl : (k:ℝ) ≤ 40*v) (hp : ((i*k : ℕ):ℝ) ≤ 5760*(θ*v))
    (hq : (((143-i)*k : ℕ):ℝ) ≤ 5760*((1-θ)*v))
    (hr : (((287-i)*k : ℕ):ℝ) ≤ 5760*((2-θ)*v))
    (hs : smallOK true θ v → P S) (hb : bigOK true θ v → P B)
    (hboth : smallOK true θ v ∨ bigOK true θ v → P (max B S))
    (hd : k < 160 → P (dropCost k)) :
    P (oddStep k i B S) := by
  have hh (hk : 140 ≤ k) : P (max B S) := by
    have hk' : (140:ℝ) ≤ k := by exact_mod_cast hk
    exact hboth (feasible true θ (by linarith only [hl,hk']))
  unfold oddStep
  dsimp only
  refine choose_min (choose_min (choose_min ?_ hh) ?_) ?_
  · split
    next hk => exact hd hk
    next hk => exact hh (by omega)
  · rintro ⟨h1,h2|h5⟩
    · exact hs ⟨by simpa using grid_ok (q := 1) hp h1,
        fun _ => Or.inl (by simpa using grid_ok (q := 2) hp h2)⟩
    · exact hs ⟨by simpa using grid_ok (q := 1) hp h1,
        fun _ => Or.inr (by simpa using grid_ok (q := 5) hr h5)⟩
  · rintro ⟨h2,h1|h6⟩
    · exact hb ⟨by simpa using grid_ok (q := 2) hq h2,
        fun _ => Or.inl (by simpa using grid_ok (q := 1) hp h1)⟩
    · exact hb ⟨by simpa using grid_ok (q := 2) hq h2,
        fun _ => Or.inr (by simpa using grid_ok (q := 6) hr h6)⟩

private lemma even_options {P : ℕ → Prop} {k i B S : ℕ} {θ v : ℝ}
    (hl : (k:ℝ) ≤ 40*v) (hp : ((i*k : ℕ):ℝ) ≤ 5760*(θ*v))
    (hq : (((143-i)*k : ℕ):ℝ) ≤ 5760*((1-θ)*v))
    (hr : (((287-i)*k : ℕ):ℝ) ≤ 5760*((2-θ)*v))
    (hs : smallOK false θ v → P S) (hb : bigOK false θ v → P B)
    (hboth : smallOK false θ v ∨ bigOK false θ v → P (max B S))
    (hm : Monotone P) (ha : AfterOK θ v)
    (hc : k < 120 → 4 ≤ (2-θ)*v → P (lockCost k i)) :
    P (evenStep k i B S) := by
  unfold evenStep
  dsimp only
  refine choose_min (choose_min (choose_min ?_ ?_) ?_) ?_
  · split
    next hk =>
      rcases ha with h1 | h4
      · exact hm (le_max_left _ _) (hboth (Or.inl ⟨h1, by simp⟩))
      · exact hm (le_max_right _ _) (hc hk h4)
    next hk =>
      have hk' : (120:ℝ) ≤ k := by exact_mod_cast le_of_not_gt hk
      apply hboth
      by_cases h1 : 1 ≤ θ*v
      · exact Or.inl ⟨h1,by simp⟩
      · exact Or.inr ⟨by linarith only [h1,hl,hk'],by simp⟩
  · intro h1
    exact hs ⟨by simpa using grid_ok (q := 1) hp h1,by simp⟩
  · intro h2
    exact hb ⟨by simpa using grid_ok (q := 2) hq h2,by simp⟩
  · rintro ⟨h4,hk⟩
    exact hc hk (by simpa using grid_ok (q := 4) hr h4)

private lemma finite_from_costs {t : Table} {o : Bool} {θ v : ℝ} {k i B S : ℕ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hi : i = col θ) (hk : first o ≤ k)
    (hl : (k:ℝ) ≤ 40*v) (hu : 40*v < (k:ℝ)+1) (ha : o = false → AfterOK θ v)
    (hB : pot t (!o) (θ*v/(v-1)) (v-1) ≤ (B:ℝ) * ((k:ℝ)-40))
    (hS : pot t (!o) ((θ*v-1)/(v-1)) (v-1) ≤ (S:ℝ) * ((k:ℝ)-40))
    (hD : 120 ≤ k → k < 160 → 100000000 * Real.log (v-2) ≤ (dropCost k:ℝ) * ((k:ℝ)-40))
    (hC : 80 ≤ k → k < 120 → 4 ≤ (2-θ)*v →
       100000000 * (θ*v / ((2-θ)*v-2)) ≤ (lockCost k i:ℝ) * ((k:ℝ)-40)) :
    OptionCost t o θ v
      (((if o then oddStep k i B S else evenStep k i B S : ℕ):ℝ) * ((k:ℝ)-40)) := by
  have hk0 : 80 ≤ k := by unfold first at hk; split at hk <;> omega
  have hk' : (80:ℝ) ≤ k := by exact_mod_cast hk0
  have hv : 1 < v := by linarith only [hk',hl]
  let P := fun x : ℕ => OptionCost t o θ v ((x:ℝ) * ((k:ℝ)-40))
  have hm : Monotone P := fun _ _ h => option_mono
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by linarith only [hk']))
  have hs : smallOK o θ v → P S := fun h =>
    Or.inl ⟨_, small_child hv h, hS⟩
  have hb : bigOK o θ v → P B := fun h =>
    Or.inl ⟨_, big_child hv h, hB⟩
  have hboth : smallOK o θ v ∨ bigOK o θ v → P (max B S) := by
    rintro (h|h)
    · exact hm (le_max_right _ _) (hs h)
    · exact hm (le_max_left _ _) (hb h)
  obtain ⟨hp,hq,hr⟩ := cell_lower hθ hθ1 hi hl
  cases o
  · refine even_options hl hp hq hr hs hb hboth hm (ha rfl) ?_
    intro hh h4
    have h3 : (k:ℝ)+1 ≤ 120 := by exact_mod_cast (show k+1 ≤ 120 by omega)
    exact Or.inr (Or.inr ⟨rfl, by linarith only [hu,h3], h4, hC hk0 hh h4⟩)
  · refine odd_options hl hp hq hr hs hb hboth ?_
    intro hh
    have h4 : (k:ℝ)+1 ≤ 160 := by exact_mod_cast (show k+1 ≤ 160 by omega)
    exact Or.inr (Or.inl ⟨rfl, by linarith only [hu,h4], hD hk hh⟩)

private lemma tail_from_costs {t : Table} {o : Bool} {v : ℝ} {j : ℕ} (θ : Set.Icc (0:ℝ) 1)
    (hv : 7 + (j:ℝ) ≤ v) (h : ∀ u : ℝ, pot t (!o) u (v-1) ≤ 4 * 1814 / (4:ℝ)^j) :
    OptionCost t o θ v (4 * 1814 / (4:ℝ)^j) := by
  have hv' : 7/2 ≤ v := by linarith only [hv,Nat.cast_nonneg (α := ℝ) j]
  have hv1 : 1 < v := by linarith only [hv']
  rcases feasible o θ hv' with hs | hb
  · exact Or.inl ⟨_, small_child hv1 hs, h _⟩
  · exact Or.inl ⟨_, big_child hv1 hb, h _⟩

theorem finite_choice {t : Table} (ht : Checked t) {o : Bool} {θ v : ℝ} {k i : ℕ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hi : i = col θ) (hk : first o ≤ k)
    (hk1 : k < 280) (hl : (k:ℝ) ≤ 40*v) (hu : 40*v < (k:ℝ)+1)
    (ha : o = false → AfterOK θ v) : OptionCost t o θ v ((inc t o k i:ℝ) * ((k:ℝ)-40)) := by
  exact finite_from_costs hθ hθ1 hi hk hl hu ha
    (bcost_bound ht hθ hθ1 hi hk hk1 hl hu)
    (scost_bound ht hθ hθ1 hi hk hk1 hl hu)
    (fun hk0 hk1 => drop_bound hk0 hk1 hl hu)
    (fun hk0 hk1 => lock_bound hθ hθ1 hi hk0 hk1 hl hu)

theorem tail_choice {t : Table} (ht : Checked t) {o : Bool} {θ v : ℝ} {j : ℕ}
    (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (hv : 7 + (j:ℝ) ≤ v) :
    OptionCost t o θ v (4 * 1814 / (4:ℝ)^j) := by
  -- In the geometric tail the bound is uniform in the child column.
  exact tail_from_costs ⟨θ,hθ,hθ1⟩ hv fun u =>
    pot_tail ht (!o) u (by linarith only [hv])

end PS.DP

end PsChoicesScope
