import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
Adapted from Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/e7e6b581bb47c9380d0874cc5c07ac896dbdb2d2/k2/ChenRay/Switched/FixPt.lean
-/

namespace ChenRay.Switched.Fx

/-- The scale. -/
def F : ℕ := 2 ^ 64

lemma F_pos : (0 : ℝ) < F := by unfold F; positivity

def mulU (a b : ℕ) : ℕ := (a * b + F - 1) / F
def mulD (a b : ℕ) : ℕ := a * b / F
def divU (a b : ℕ) : ℕ := (a * F + b - 1) / b
def divD (a b : ℕ) : ℕ := a * F / b

/-- `x / d ≤ ⌈x/d⌉` for naturals. -/
lemma cast_div_ceil (x d : ℕ) (hd : 0 < d) : (x : ℝ) / d ≤ (((x + d - 1) / d : ℕ) : ℝ) := by
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hdR]
  have h : x ≤ (x + d - 1) / d * d := by
    have := Nat.div_add_mod (x + d - 1) d
    have := Nat.mod_lt (x + d - 1) hd
    have : (x + d - 1) / d * d = d * ((x + d - 1) / d) := Nat.mul_comm _ _
    omega
  exact_mod_cast h

lemma cast_div_floor (x d : ℕ) : (((x / d : ℕ)) : ℝ) ≤ (x : ℝ) / d := Nat.cast_div_le

lemma mulU_ge (a b : ℕ) : ((a : ℝ) / F) * ((b : ℝ) / F) ≤ (mulU a b : ℝ) / F := by
  have hF := F_pos
  have h := cast_div_ceil (a * b) F (by unfold F; positivity)
  calc ((a : ℝ) / F) * ((b : ℝ) / F) = ((a * b : ℕ) : ℝ) / F / F := by push_cast; ring
    _ ≤ (mulU a b : ℝ) / F := div_le_div_of_nonneg_right h hF.le

lemma mulD_le (a b : ℕ) : (mulD a b : ℝ) / F ≤ ((a : ℝ) / F) * ((b : ℝ) / F) := by
  have hF := F_pos
  have h := cast_div_floor (a * b) F
  calc (mulD a b : ℝ) / F ≤ ((a * b : ℕ) : ℝ) / F / F := div_le_div_of_nonneg_right h hF.le
    _ = ((a : ℝ) / F) * ((b : ℝ) / F) := by push_cast; ring

lemma divU_ge (a b : ℕ) (hb : 0 < b) : ((a : ℝ) / F) / ((b : ℝ) / F) ≤ (divU a b : ℝ) / F := by
  have hF := F_pos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h := cast_div_ceil (a * F) b hb
  rw [le_div_iff₀ hF]
  calc ((a : ℝ) / F) / ((b : ℝ) / F) * F = ((a * F : ℕ) : ℝ) / b := by
        push_cast; field_simp
    _ ≤ (divU a b : ℝ) := h

lemma divD_le (a b : ℕ) (hb : 0 < b) : (divD a b : ℝ) / F ≤ ((a : ℝ) / F) / ((b : ℝ) / F) := by
  have hF := F_pos
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have h := cast_div_floor (a * F) b
  rw [div_le_iff₀ hF]
  calc (divD a b : ℝ) ≤ ((a * F : ℕ) : ℝ) / b := h
    _ = ((a : ℝ) / F) / ((b : ℝ) / F) * F := by push_cast; field_simp

/-- Real division bounded through natural upper/lower bounds of numerator and denominator. -/
lemma div_le_divU {x y : ℝ} {a b : ℕ} (hx0 : 0 ≤ x) (hx : x ≤ (a : ℝ) / F) (hb : 0 < b)
    (hy : (b : ℝ) / F ≤ y) : x / y ≤ (divU a b : ℝ) / F := by
  have hbR : (0 : ℝ) < (b : ℝ) / F := div_pos (by exact_mod_cast hb) F_pos
  calc x / y ≤ ((a : ℝ) / F) / ((b : ℝ) / F) :=
        div_le_div₀ (hx0.trans hx) hx hbR hy
    _ ≤ _ := divU_ge a b hb

lemma divD_le_div {x y : ℝ} {a b : ℕ} (hx : (a : ℝ) / F ≤ x) (hb : 0 < b)
    (hy : y ≤ (b : ℝ) / F) (hy0 : 0 < y) : (divD a b : ℝ) / F ≤ x / y := by
  have ha0 : (0 : ℝ) ≤ (a : ℝ) / F := div_nonneg (Nat.cast_nonneg _) F_pos.le
  calc (divD a b : ℝ) / F ≤ ((a : ℝ) / F) / ((b : ℝ) / F) := divD_le a b hb
    _ ≤ x / y := div_le_div₀ (ha0.trans hx) hx hy0 hy

lemma mul_le_mulU {x y : ℝ} {a b : ℕ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y) (hx : x ≤ (a : ℝ) / F)
    (hy : y ≤ (b : ℝ) / F) : x * y ≤ (mulU a b : ℝ) / F :=
  (mul_le_mul hx hy hy0 (hx0.trans hx)).trans (mulU_ge a b)

lemma mulD_le_mul {x y : ℝ} {a b : ℕ} (hx : (a : ℝ) / F ≤ x) (hy : (b : ℝ) / F ≤ y) :
    (mulD a b : ℝ) / F ≤ x * y :=
  (mulD_le a b).trans (mul_le_mul hx hy (div_nonneg (Nat.cast_nonneg _) F_pos.le)
    ((div_nonneg (Nat.cast_nonneg _) F_pos.le).trans hx))

/-- `m` squarings, rounding down. -/
def sqD : ℕ → ℕ → ℕ
  | 0, b => b
  | m + 1, b => sqD m (mulD b b)

lemma sqD_le : ∀ (m b : ℕ) {x : ℝ}, (b : ℝ) / F ≤ x → (sqD m b : ℝ) / F ≤ x ^ (2 ^ m)
  | 0, b, x, h => by simpa [sqD] using h
  | m + 1, b, x, h => by
    have h0 : (0 : ℝ) ≤ (b : ℝ) / F := div_nonneg (Nat.cast_nonneg _) F_pos.le
    have h2 : (mulD b b : ℝ) / F ≤ x ^ 2 := by
      rw [sq]; exact mulD_le_mul h h
    have := sqD_le m (mulD b b) h2
    rw [show x ^ 2 ^ (m + 1) = (x ^ 2) ^ 2 ^ m by rw [← pow_mul, pow_succ, mul_comm]]
    simpa [sqD] using this

/-- `(1 + y/2^m)^(2^m) ≤ e^y`. -/
lemma one_add_pow_le_exp (m : ℕ) {y : ℝ} (hy : 0 ≤ y) :
    (1 + y / 2 ^ m) ^ (2 ^ m) ≤ Real.exp y := by
  have h1 : 1 + y / 2 ^ m ≤ Real.exp (y / 2 ^ m) := by
    have := Real.add_one_le_exp (y / 2 ^ m); linarith
  have h0 : 0 ≤ 1 + y / 2 ^ m := by positivity
  calc (1 + y / 2 ^ m) ^ (2 ^ m) ≤ Real.exp (y / 2 ^ m) ^ (2 ^ m) := pow_le_pow_left₀ h0 h1 _
    _ = Real.exp y := by rw [← Real.exp_nat_mul]; push_cast; field_simp

/-- `(1 - y/2^m)^(2^m) ≤ e^{-y}` when `y ≤ 2^m`. -/
lemma one_sub_pow_le_exp (m : ℕ) {y : ℝ} (hy : y ≤ 2 ^ m) :
    (1 - y / 2 ^ m) ^ (2 ^ m) ≤ Real.exp (-y) := by
  have h1 : 1 - y / 2 ^ m ≤ Real.exp (-(y / 2 ^ m)) := by
    have := Real.add_one_le_exp (-(y / 2 ^ m)); linarith
  have h0 : 0 ≤ 1 - y / 2 ^ m := by
    rw [sub_nonneg, div_le_one (by positivity)]; exact hy
  calc (1 - y / 2 ^ m) ^ (2 ^ m) ≤ Real.exp (-(y / 2 ^ m)) ^ (2 ^ m) := pow_le_pow_left₀ h0 h1 _
    _ = Real.exp (-y) := by rw [← Real.exp_nat_mul]; push_cast; field_simp

/-- Number of squarings, `M = 2¹⁶`. -/
def Mx : ℕ := 16

/-- Upper bound of `e^{-y}` from `yN/F ≤ y`. -/
def expNegUp (yN : ℕ) : ℕ :=
  let s := sqD Mx (F + yN / 2 ^ Mx)
  if s = 0 then F else divU F s

/-- Lower bound of `e^{-y}` from `y ≤ yN/F`. -/
def expNegLo (yN : ℕ) : ℕ := sqD Mx (F - (yN + 2 ^ Mx - 1) / 2 ^ Mx)

/-- Upper bound of `e^{x}` from `0 ≤ x ≤ xN/F` (valid when the squaring is positive). -/
def expUp (xN : ℕ) : ℕ := divU F (sqD Mx (F - (xN + 2 ^ Mx - 1) / 2 ^ Mx))

lemma ceil_div_ge (x d : ℕ) (hd : 0 < d) : (x : ℝ) / d ≤ (((x + d - 1) / d : ℕ) : ℝ) :=
  cast_div_ceil x d hd

/-- If `F - ⌈xN/M⌉ > 0` then `(its value)/F ≤ 1 - x/M` for `x ≤ xN/F`. -/
lemma base_sub_le {x : ℝ} {xN : ℕ} (hx : x ≤ (xN : ℝ) / F) :
    ((F - (xN + 2 ^ Mx - 1) / 2 ^ Mx : ℕ) : ℝ) / F ≤ max 0 (1 - x / 2 ^ Mx) := by
  have hF := F_pos
  set c := (xN + 2 ^ Mx - 1) / 2 ^ Mx
  have hc : (xN : ℝ) / (2 ^ Mx : ℕ) ≤ c := ceil_div_ge xN (2 ^ Mx) (by positivity)
  by_cases hle : c ≤ F
  · refine le_trans ?_ (le_max_right _ _)
    rw [Nat.cast_sub hle, sub_div, div_self hF.ne']
    have : x / 2 ^ Mx ≤ (c : ℝ) / F := by
      calc x / 2 ^ Mx ≤ ((xN : ℝ) / F) / 2 ^ Mx := div_le_div_of_nonneg_right hx (by positivity)
        _ = ((xN : ℝ) / (2 ^ Mx : ℕ)) / F := by push_cast; ring
        _ ≤ (c : ℝ) / F := div_le_div_of_nonneg_right hc hF.le
    linarith
  · rw [Nat.sub_eq_zero_of_le (by omega)]; simp

lemma expNegLo_le {y : ℝ} {yN : ℕ} (hy : y ≤ (yN : ℝ) / F) :
    (expNegLo yN : ℝ) / F ≤ Real.exp (-y) := by
  unfold expNegLo
  have hb := base_sub_le hy
  rcases le_total (1 - y / 2 ^ Mx) 0 with h | h
  · rw [max_eq_left h] at hb
    have hb0 : ((F - (yN + 2 ^ Mx - 1) / 2 ^ Mx : ℕ) : ℝ) = 0 := by
      have := div_nonneg (Nat.cast_nonneg (α := ℝ) (F - (yN + 2 ^ Mx - 1) / 2 ^ Mx)) F_pos.le
      have h0 : ((F - (yN + 2 ^ Mx - 1) / 2 ^ Mx : ℕ) : ℝ) / F = 0 := le_antisymm hb this
      rcases div_eq_zero_iff.mp h0 with h' | h'
      · exact h'
      · exact absurd h' F_pos.ne'
    have hz : F - (yN + 2 ^ Mx - 1) / 2 ^ Mx = 0 := by exact_mod_cast hb0
    rw [hz]
    have : sqD Mx 0 = 0 := by
      unfold Mx; simp [sqD, mulD]
    rw [this]; simp [(Real.exp_pos _).le]
  · rw [max_eq_right h] at hb
    have hyM : y ≤ 2 ^ Mx := by
      have : y / 2 ^ Mx ≤ 1 := by linarith
      rwa [div_le_one (by positivity)] at this
    exact (sqD_le Mx _ hb).trans (one_sub_pow_le_exp Mx hyM)

lemma expNegUp_ge {y : ℝ} {yN : ℕ} (hy : (yN : ℝ) / F ≤ y) :
    Real.exp (-y) ≤ (expNegUp yN : ℝ) / F := by
  have hF := F_pos
  have hy0 : 0 ≤ y := le_trans (div_nonneg (Nat.cast_nonneg _) hF.le) hy
  unfold expNegUp
  simp only
  split_ifs with hs
  · rw [div_self hF.ne', Real.exp_le_one_iff]; linarith
  · have hspos : 0 < sqD Mx (F + yN / 2 ^ Mx) := Nat.pos_of_ne_zero hs
    have hb : ((F + yN / 2 ^ Mx : ℕ) : ℝ) / F ≤ 1 + y / 2 ^ Mx := by
      push_cast
      rw [add_div, div_self hF.ne']
      have h1 : ((yN / 2 ^ Mx : ℕ) : ℝ) ≤ (yN : ℝ) / (2 ^ Mx : ℕ) := cast_div_floor _ _
      have h2 : ((yN / 2 ^ Mx : ℕ) : ℝ) / F ≤ y / 2 ^ Mx := by
        calc ((yN / 2 ^ Mx : ℕ) : ℝ) / F ≤ ((yN : ℝ) / (2 ^ Mx : ℕ)) / F :=
              div_le_div_of_nonneg_right h1 hF.le
          _ = ((yN : ℝ) / F) / 2 ^ Mx := by push_cast; ring
          _ ≤ y / 2 ^ Mx := div_le_div_of_nonneg_right hy (by positivity)
      linarith
    have hp := (sqD_le Mx _ hb).trans (one_add_pow_le_exp Mx hy0)
    have hpos : (0 : ℝ) < (sqD Mx (F + yN / 2 ^ Mx) : ℝ) / F :=
      div_pos (by exact_mod_cast hspos) hF
    rw [Real.exp_neg, ← one_div]
    calc 1 / Real.exp y ≤ ((F : ℕ) : ℝ) / F / ((sqD Mx (F + yN / 2 ^ Mx) : ℝ) / F) := by
          rw [div_self hF.ne']; exact one_div_le_one_div_of_le hpos hp
      _ ≤ _ := divU_ge _ _ hspos

lemma expUp_ge {x : ℝ} {xN : ℕ} (_hx0 : 0 ≤ x) (hx : x ≤ (xN : ℝ) / F)
    (hpos : 0 < sqD Mx (F - (xN + 2 ^ Mx - 1) / 2 ^ Mx)) :
    Real.exp x ≤ (expUp xN : ℝ) / F := by
  have hF := F_pos
  unfold expUp
  have hb := base_sub_le hx
  have hposR : (0 : ℝ) < (sqD Mx (F - (xN + 2 ^ Mx - 1) / 2 ^ Mx) : ℝ) / F :=
    div_pos (by exact_mod_cast hpos) hF
  have hb' : ((F - (xN + 2 ^ Mx - 1) / 2 ^ Mx : ℕ) : ℝ) / F ≤ 1 - x / 2 ^ Mx := by
    rcases le_total (1 - x / 2 ^ Mx) 0 with h | h
    · exfalso
      rw [max_eq_left h] at hb
      have hz : ((F - (xN + 2 ^ Mx - 1) / 2 ^ Mx : ℕ) : ℝ) = 0 := by
        have := div_nonneg (Nat.cast_nonneg (α := ℝ) (F - (xN + 2 ^ Mx - 1) / 2 ^ Mx)) hF.le
        rcases div_eq_zero_iff.mp (le_antisymm hb this) with h' | h'
        · exact h'
        · exact absurd h' hF.ne'
      have hz' : F - (xN + 2 ^ Mx - 1) / 2 ^ Mx = 0 := by exact_mod_cast hz
      rw [hz'] at hpos
      have : sqD Mx 0 = 0 := by unfold Mx; simp [sqD, mulD]
      omega
    · rwa [max_eq_right h] at hb
  have hxM : x ≤ 2 ^ Mx := by
    have h0 : 0 ≤ ((F - (xN + 2 ^ Mx - 1) / 2 ^ Mx : ℕ) : ℝ) / F := by positivity
    have : x / 2 ^ Mx ≤ 1 := by linarith
    rwa [div_le_one (by positivity)] at this
  have hp := (sqD_le Mx _ hb').trans (one_sub_pow_le_exp Mx hxM)
  have he : Real.exp x = 1 / Real.exp (-x) := by rw [Real.exp_neg]; simp
  rw [he]
  calc 1 / Real.exp (-x) ≤ ((F : ℕ) : ℝ) / F / ((sqD Mx (F - (xN + 2 ^ Mx - 1) / 2 ^ Mx) : ℝ) / F) := by
        rw [div_self hF.ne']; exact one_div_le_one_div_of_le hposR hp
    _ ≤ _ := divU_ge _ _ hpos

/-! ### Kronecker substitution -/

def pack (X : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: as => a + X * pack X as

def addL : List ℕ → List ℕ → List ℕ
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => (a + b) :: addL u v

def conv : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, B => addL (B.map (a * ·)) (0 :: conv as B)

def dot : List ℕ → List ℕ → ℕ
  | a :: as, g :: gs => a * g + dot as gs
  | _, _ => 0

def dotx (X : ℕ) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | P, g :: gs => (P % X) * g + dotx X (P / X) gs

/-- `Σ_m A_m · Σ_j B_j G_{m+j}`. -/
def tri : List ℕ → List ℕ → List ℕ → ℕ
  | [], _, _ => 0
  | a :: as, B, G => a * dot B G + tri as B G.tail

lemma pack_addL (X : ℕ) : ∀ u v, pack X (addL u v) = pack X u + pack X v
  | [], v => by simp [addL, pack]
  | a :: u, [] => by simp [addL, pack]
  | a :: u, b :: v => by simp only [addL, pack, pack_addL X u v]; ring

lemma pack_map_mul (X a : ℕ) : ∀ B, pack X (B.map (a * ·)) = a * pack X B
  | [] => by simp [pack]
  | b :: B => by simp only [List.map_cons, pack, pack_map_mul X a B]; ring

lemma pack_conv (X : ℕ) : ∀ A B, pack X (conv A B) = pack X A * pack X B
  | [], B => by simp [conv, pack]
  | a :: as, B => by
    simp only [conv, pack_addL, pack_map_mul, pack, pack_conv X as B]; ring

lemma sum_addL : ∀ u v, (addL u v).sum = u.sum + v.sum
  | [], v => by simp [addL]
  | a :: u, [] => by simp [addL]
  | a :: u, b :: v => by simp only [addL, List.sum_cons, sum_addL u v]; ring

lemma sum_conv : ∀ A B, (conv A B).sum = A.sum * B.sum
  | [], B => by simp [conv]
  | a :: as, B => by
    simp only [conv, sum_addL, List.sum_cons, sum_conv as B, zero_add]
    rw [show (B.map (a * ·)).sum = a * B.sum from by
      induction B with
      | nil => simp
      | cons b B ih => simp only [List.map_cons, List.sum_cons, ih]; ring]
    ring

lemma dot_addL : ∀ u v G, dot (addL u v) G = dot u G + dot v G
  | [], v, G => by simp [addL, dot]
  | a :: u, [], G => by cases G <;> simp [addL, dot]
  | a :: u, b :: v, [] => by simp [addL, dot]
  | a :: u, b :: v, g :: G => by simp only [addL, dot, dot_addL u v G]; ring

lemma dot_map_mul (a : ℕ) : ∀ B G, dot (B.map (a * ·)) G = a * dot B G
  | [], G => by simp [dot]
  | b :: B, [] => by simp [dot]
  | b :: B, g :: G => by simp only [List.map_cons, dot, dot_map_mul a B G]; ring

lemma dot_cons_zero (v G : List ℕ) : dot (0 :: v) G = dot v G.tail := by
  cases G with
  | nil => cases v <;> simp [dot]
  | cons g G => simp [dot]

lemma dot_conv : ∀ A B G, dot (conv A B) G = tri A B G
  | [], B, G => by cases G <;> simp [conv, dot, tri]
  | a :: as, B, G => by
    simp only [conv, tri, dot_addL, dot_map_mul, dot_cons_zero, dot_conv as B G.tail]

lemma dotx_zero (X : ℕ) : ∀ G, dotx X 0 G = 0
  | [] => rfl
  | g :: G => by simp [dotx, dotx_zero X G]

lemma dotx_pack (X : ℕ) : ∀ (C G : List ℕ), (∀ c ∈ C, c < X) → dotx X (pack X C) G = dot C G
  | [], G, _ => by cases G <;> simp [pack, dotx, dot, dotx_zero]
  | c :: C, [], _ => by simp [dotx, dot]
  | c :: C, g :: G, h => by
    have hc : c < X := h c (by simp)
    have hX : 0 < X := lt_of_le_of_lt (Nat.zero_le c) hc
    simp only [pack, dotx, dot]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc, Nat.add_mul_div_left _ _ hX,
      Nat.div_eq_of_lt hc, zero_add, dotx_pack X C G (fun x hx => h x (by simp [hx]))]

/-- The Kronecker evaluation of `tri`: valid when `X > ΣA · ΣB`. -/
lemma tri_eq_dotx (X : ℕ) (A B G : List ℕ) (hX : A.sum * B.sum < X) :
    tri A B G = dotx X (pack X A * pack X B) G := by
  rw [← pack_conv, dotx_pack, dot_conv]
  intro c hc
  exact lt_of_le_of_lt ((List.le_sum_of_mem hc).trans (sum_conv A B).le) hX

end ChenRay.Switched.Fx
