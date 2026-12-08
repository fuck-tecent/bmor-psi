
import Conjectures.Erdos.P1066.Pollack
import Mathlib.Order.Filter.AtTopBot.Basic

section

/-!
# Pach–Tóth (1996) `5 / 16` Upper Bound

We formalize the Pach–Tóth `5 / 16` upper bound via an exact alternating glide-reflection
strip of congruent copies of the 16-vertex penny block `B₁₆` in the parity-graded biquadratic
field `ℚ(√3, √M)` (`M = 1940987`, `K = 3M = 5822961`, common integer denominator `D = 12916956`):

* Every vertex has `x = (xb * √3 + xc * √M) / D` and `y = (ya + yd * √K) / D`.
* Consequently, every squared Euclidean distance and every dot product with the glide-axis
  translation vector `τ = T(p₁)` lies in the quadratic subfield `ℚ(√K)` (a single radical `√K`).
* The glide-reflection `T(x, y) = A(x, y) + p₁` is a symmetric orthogonal reflection plus shift
  (`A² = I`, `Aᵀ = A`, `A τ = τ`), so:
  - `T` is an isometry (`dist (T^[k₁] p) (T^[k₂] q) = dist p (T^[k₂ - k₁] q)` for `k₁ ≤ k₂`),
  - only `120` intra-block (`m = 0`) and `256` adjacent-block (`m = 1`) pairs require algebraic
    distance verification,
  - all pairs at block gap `m ≥ 2` satisfy `⟨T^[m] q - p, τ⟩ ≥ 16 ≥ ‖τ‖` (`dist ≥ 1`) via
    Cauchy–Schwarz on the exact glide-axis projection `⟨T^[k] p, τ⟩ = ⟨p, τ⟩ + (k / 2) * ‖τ‖²`.
* Combinatorially, three explicit disjoint-triangle covers of `B₁₆` prove the 1-bit potential
  inequality `|I_k| + ψ(k - 1) ≤ 5 + ψ(k)` where `ψ(k) = 1` iff both output ports `p₁, q₁ ∈ I_k`,
  which telescopes over any `q` blocks to `|I| ≤ 5 * q + 1`.

Main results (strictly `sorri`-free, pure kernel `decide`):
1. `pach_toth_exact (n : ℕ) : g n ≤ 5 * (n / 16) + 1 + n % 16`
2. `pach_toth_eventually (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, (g n : ℝ) ≤ (5 / 16 + ε) * n`
3. `pach_toth (ε : ℝ) (hε : 0 < ε) : ∃ᶠ n in atTop, (g n : ℝ) ≤ (5 / 16 + ε) * n`
   (matching DeepMind `FormalConjectures/ErdosProblems/1066.lean`).
-/

open SimpleGraph Filter

namespace Erdos1066

abbrev ptM : ℤ := 1940987
abbrev ptK : ℤ := 5822961  -- 3 * ptM
abbrev ptD : ℤ := 12916956

/-- Exact integer-scaled coordinates `(xb, xc, ya, yd)` of the 16-vertex Pach–Tóth block `B₁₆`
(with `α` at `t₁ = 1/11` and `β₁` at `t₂ = -1/6` on `x² + 3y² = 1`):
`x = (xb * √3 + xc * √M) / D`, `y = (ya + yd * √K) / D`. -/
def b16Coord (i : Fin 16) : ℤ × ℤ × ℤ × ℤ :=
  match i.1 with
  | 0  => (0,        0,     12916956,  0)     -- b
  | 1  => (0,        0,     25833912,  0)     -- r
  | 2  => (0,        0,     38750868,  0)     -- a
  | 3  => (6458478,  0,     6458478,   0)     -- c1
  | 4  => (6458478,  0,     19375434,  0)     -- c2
  | 5  => (6458478,  0,     32292390,  0)     -- c3
  | 6  => (6458478,  0,     45209346,  0)     -- c4
  | 7  => (11458590, 0,     54792894,  0)     -- t1
  | 8  => (13750308, 0,     42500952,  0)     -- t2
  | 9  => (18750420, 0,     52084500,  0)     -- p1 (output port 1)
  | 10 => (13910568, 0,     5961672,   0)     -- u1
  | 11 => (9936120,  0,     -4968060,  0)     -- u2
  | 12 => (17388210, 0,     -5464866,  0)     -- w
  | 13 => (15845866, 7352,  -366254,   2224)  -- v1
  | 14 => (19166344, 7012,  -602044,   -2564) -- v2
  | _  => (17624000, 14364, 4496568,   -340)  -- q1 (output port 0, index 15)

/-- Exact integer-scaled coordinates of the glide-reflected image `T(B₁₆)`. -/
def b16Coord1 (i : Fin 16) : ℤ × ℤ × ℤ × ℤ :=
  match i.1 with
  | 0  => (18468815, 3591,  40187517, -85)
  | 1  => (18187210, 7182,  28290534, -170)
  | 2  => (17905605, 10773, 16393551, -255)
  | 3  => (24558109, 1923,  45713601, 1753)
  | 4  => (24276504, 5514,  33816618, 1668)
  | 5  => (23994899, 9105,  21919635, 1583)
  | 6  => (23713294, 12696, 10022652, 1498)
  | 7  => (28109645, 15459, 868833,   2825)
  | 8  => (30488379, 12087, 12040269, 3543)
  | 9  => (34884730, 14850, 2886450,  4870)
  | 10 => (31432584, 1932,  45683784, 3828)
  | 11 => (28010255, -1185, 56010405, 2795)
  | 12 => (34884730, -1176, 55980588, 4870)
  | 13 => (34647011, 6837,  55267431, 2199)
  | 14 => (35122449, 6837,  55267431, 7541)
  | _  => (34884730, 14850, 54554274, 4870)

/-- Exact integer-scaled glide-axis vector `τ = T(p₁) = A p₁ + p₁`. -/
def b16TauCoord : ℤ × ℤ × ℤ × ℤ := (34884730, 14850, 2886450, 4870)

/-- Real point decoded from parity-graded integer-scaled coordinates `(xb, xc, ya, yd)`. -/
noncomputable def b16PtOf (c : ℤ × ℤ × ℤ × ℤ) : Plane :=
  let (xb, xc, ya, yd) := c
  !₂[((xb : ℝ) * Real.sqrt 3 + (xc : ℝ) * Real.sqrt (ptM : ℝ)) / (ptD : ℝ),
     ((ya : ℝ) + (yd : ℝ) * Real.sqrt (ptK : ℝ)) / (ptD : ℝ)]

/-- Real coordinates of the base block `B₁₆`. -/
noncomputable def b16Pt (i : Fin 16) : Plane := b16PtOf (b16Coord i)

/-- Real coordinates of the glide-reflected second block `T(B₁₆)`. -/
noncomputable def b16Pt1 (i : Fin 16) : Plane := b16PtOf (b16Coord1 i)

/-- Real glide-axis translation vector `τ = A p₁ + p₁`. -/
noncomputable def b16Tau : Plane := b16PtOf b16TauCoord

/-- Symmetric orthogonal reflection entries `a₀₀, a₀₁` and shift `p₁` for the glide-reflection `T`. -/
noncomputable def b16A00 : ℝ :=
  ((11896983 : ℝ) + (85 : ℝ) * Real.sqrt (ptK : ℝ)) / (ptD : ℝ)

noncomputable def b16A01 : ℝ :=
  ((-281605 : ℝ) * Real.sqrt 3 + (3591 : ℝ) * Real.sqrt (ptM : ℝ)) / (ptD : ℝ)

noncomputable def b16P1x : ℝ := (18750420 : ℝ) * Real.sqrt 3 / (ptD : ℝ)
noncomputable def b16P1y : ℝ := (52084500 : ℝ) / (ptD : ℝ)

/-- Glide-reflection `T(x, y) = A(x, y) + p₁` where `A = [[a₀₀, a₀₁], [a₀₁, -a₀₀]]`. -/
noncomputable def b16Glide (p : Plane) : Plane :=
  !₂[b16A00 * p 0 + b16A01 * p 1 + b16P1x,
     b16A01 * p 0 - b16A00 * p 1 + b16P1y]

private lemma sqrt3_mul_sqrtM :
    Real.sqrt 3 * Real.sqrt (ptM : ℝ) = Real.sqrt (ptK : ℝ) := by
  rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

private lemma sqrt3_mul_sqrtK :
    Real.sqrt 3 * Real.sqrt (ptK : ℝ) = 3 * Real.sqrt (ptM : ℝ) := by
  have h := sqrt3_mul_sqrtM
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  calc Real.sqrt 3 * Real.sqrt (ptK : ℝ)
      = Real.sqrt 3 * (Real.sqrt 3 * Real.sqrt (ptM : ℝ)) := by rw [← h]
    _ = Real.sqrt 3 ^ 2 * Real.sqrt (ptM : ℝ) := by ring
    _ = 3 * Real.sqrt (ptM : ℝ) := by rw [h3]

private lemma sqrtM_mul_sqrtK :
    Real.sqrt (ptM : ℝ) * Real.sqrt (ptK : ℝ) = (ptM : ℝ) * Real.sqrt 3 := by
  have h := sqrt3_mul_sqrtM
  have hM : Real.sqrt (ptM : ℝ) ^ 2 = (ptM : ℝ) := Real.sq_sqrt (by norm_num)
  calc Real.sqrt (ptM : ℝ) * Real.sqrt (ptK : ℝ)
      = Real.sqrt (ptM : ℝ) * (Real.sqrt 3 * Real.sqrt (ptM : ℝ)) := by rw [← h]
    _ = Real.sqrt (ptM : ℝ) ^ 2 * Real.sqrt 3 := by ring
    _ = (ptM : ℝ) * Real.sqrt 3 := by rw [hM]

private lemma b16_orthog : b16A00 ^ 2 + b16A01 ^ 2 = 1 := by
  dsimp only [b16A00, b16A01]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hM : Real.sqrt (ptM : ℝ) ^ 2 = (ptM : ℝ) := Real.sq_sqrt (by norm_num)
  have hK : Real.sqrt (ptK : ℝ) ^ 2 = (ptK : ℝ) := Real.sq_sqrt (by norm_num)
  have h3M := sqrt3_mul_sqrtM
  have hD : ((ptD : ℝ) ^ 2) ≠ 0 := by norm_num
  field_simp
  linear_combination
    (85 : ℝ) ^ 2 * hK + (-281605 : ℝ) ^ 2 * h3 + (3591 : ℝ) ^ 2 * hM +
    2 * (-281605 : ℝ) * 3591 * h3M

private lemma b16Glide_dist (p q : Plane) :
    dist (b16Glide p) (b16Glide q) = dist p q := by
  have hsq : dist (b16Glide p) (b16Glide q) ^ 2 = dist p q ^ 2 := by
    rw [plane_dist_sq, plane_dist_sq]
    change (b16A00 * p 0 + b16A01 * p 1 + b16P1x - (b16A00 * q 0 + b16A01 * q 1 + b16P1x)) ^ 2 +
      (b16A01 * p 0 - b16A00 * p 1 + b16P1y - (b16A01 * q 0 - b16A00 * q 1 + b16P1y)) ^ 2 =
      (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2
    linear_combination ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * b16_orthog
  nlinarith [dist_nonneg (x := b16Glide p) (y := b16Glide q), dist_nonneg (x := p) (y := q)]

private lemma b16Glide_iter_dist (k : ℕ) (p q : Plane) :
    dist (b16Glide^[k] p) (b16Glide^[k] q) = dist p q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', b16Glide_dist, ih]

/-- Exact integer check that `T(ptOf c) = ptOf c'` via `D * c' = A * c + D * p₁`. -/
def b16GlideEqCert (c c' : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (xb, xc, ya, yd) := c
  let (xb', xc', ya', yd') := c'
  decide (11896983 * xb + ptM * 85 * xc + (-281605) * ya + ptM * 3591 * yd + ptD * 18750420 =
            ptD * xb') &&
  decide (11896983 * xc + 3 * 85 * xb + 3591 * ya + 3 * (-281605) * yd = ptD * xc') &&
  decide (3 * (-281605) * xb + ptM * 3591 * xc - (11896983 * ya + ptK * 85 * yd) + ptD * 52084500 =
            ptD * ya') &&
  decide ((-281605) * xc + 3591 * xb - (11896983 * yd + 85 * ya) = ptD * yd')

private lemma b16Glide_ptOf_of_cert {c c' : ℤ × ℤ × ℤ × ℤ} (h : b16GlideEqCert c c' = true) :
    b16Glide (b16PtOf c) = b16PtOf c' := by
  rcases c with ⟨xb, xc, ya, yd⟩
  rcases c' with ⟨xb', xc', ya', yd'⟩
  simp only [b16GlideEqCert, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
  have hr1 : (11896983 : ℝ) * xb + (ptM : ℝ) * 85 * xc + (-281605 : ℝ) * ya +
      (ptM : ℝ) * 3591 * yd + (ptD : ℝ) * 18750420 = (ptD : ℝ) * xb' := by exact_mod_cast h1
  have hr2 : (11896983 : ℝ) * xc + 3 * 85 * (xb : ℝ) + 3591 * ya +
      3 * (-281605 : ℝ) * yd = (ptD : ℝ) * xc' := by exact_mod_cast h2
  have hr3 : 3 * (-281605 : ℝ) * xb + (ptM : ℝ) * 3591 * xc -
      ((11896983 : ℝ) * ya + (ptK : ℝ) * 85 * yd) + (ptD : ℝ) * 52084500 =
      (ptD : ℝ) * ya' := by exact_mod_cast h3
  have hr4 : (-281605 : ℝ) * xc + 3591 * (xb : ℝ) -
      ((11896983 : ℝ) * yd + 85 * (ya : ℝ)) = (ptD : ℝ) * yd' := by exact_mod_cast h4
  have h3s : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hMs : Real.sqrt (ptM : ℝ) ^ 2 = (ptM : ℝ) := Real.sq_sqrt (by norm_num)
  have hKs : Real.sqrt (ptK : ℝ) ^ 2 = (ptK : ℝ) := Real.sq_sqrt (by norm_num)
  have h3M := sqrt3_mul_sqrtM
  have h3K := sqrt3_mul_sqrtK
  have hMK := sqrtM_mul_sqrtK
  ext idx
  fin_cases idx
  · change b16A00 * (((xb : ℝ) * Real.sqrt 3 + (xc : ℝ) * Real.sqrt (ptM : ℝ)) / (ptD : ℝ)) +
      b16A01 * (((ya : ℝ) + (yd : ℝ) * Real.sqrt (ptK : ℝ)) / (ptD : ℝ)) + b16P1x =
      ((xb' : ℝ) * Real.sqrt 3 + (xc' : ℝ) * Real.sqrt (ptM : ℝ)) / (ptD : ℝ)
    dsimp only [b16A00, b16A01, b16P1x]
    have hD : (ptD : ℝ) ≠ 0 := by norm_num
    field_simp
    linear_combination
      Real.sqrt 3 * hr1 + Real.sqrt (ptM : ℝ) * hr2 +
      85 * (xb : ℝ) * h3K + 85 * (xc : ℝ) * hMK +
      (-281605 : ℝ) * (yd : ℝ) * h3K + 3591 * (yd : ℝ) * hMK
  · change b16A01 * (((xb : ℝ) * Real.sqrt 3 + (xc : ℝ) * Real.sqrt (ptM : ℝ)) / (ptD : ℝ)) -
      b16A00 * (((ya : ℝ) + (yd : ℝ) * Real.sqrt (ptK : ℝ)) / (ptD : ℝ)) + b16P1y =
      ((ya' : ℝ) + (yd' : ℝ) * Real.sqrt (ptK : ℝ)) / (ptD : ℝ)
    dsimp only [b16A00, b16A01, b16P1y]
    have hD : (ptD : ℝ) ≠ 0 := by norm_num
    field_simp
    linear_combination
      hr3 + Real.sqrt (ptK : ℝ) * hr4 +
      (-281605 : ℝ) * (xb : ℝ) * h3s + 3591 * (xc : ℝ) * hMs - 85 * (yd : ℝ) * hKs +
      ((-281605 : ℝ) * (xc : ℝ) + 3591 * (xb : ℝ)) * h3M

private lemma b16Glide_b16Pt (i : Fin 16) : b16Glide (b16Pt i) = b16Pt1 i := by
  have h : ∀ j : Fin 16, b16GlideEqCert (b16Coord j) (b16Coord1 j) = true := by decide
  exact b16Glide_ptOf_of_cert (h i)

private lemma b16Tau_eq_glide_p1 :
    b16Tau = b16Glide !₂[b16P1x, b16P1y] := by
  have hcert : b16GlideEqCert (18750420, 0, 52084500, 0) b16TauCoord = true := by decide
  have h := b16Glide_ptOf_of_cert hcert
  have hp1 : b16PtOf (18750420, 0, 52084500, 0) = !₂[b16P1x, b16P1y] := by
    ext idx; fin_cases idx <;> simp [b16PtOf, b16P1x, b16P1y]
  rw [hp1] at h
  exact h.symm

/-- `ℝ²` Euclidean dot product. -/
private noncomputable def dot2 (p q : Plane) : ℝ := p 0 * q 0 + p 1 * q 1

/-- Each glide-reflection step advances `⟨p, τ⟩` by exactly `‖τ‖² / 2`. -/
private lemma dot2_b16Glide_tau (p : Plane) :
    dot2 (b16Glide p) b16Tau = dot2 p b16Tau + dot2 b16Tau b16Tau / 2 := by
  have htx : b16Tau 0 = b16A00 * b16P1x + b16A01 * b16P1y + b16P1x := by
    rw [b16Tau_eq_glide_p1]; rfl
  have hty : b16Tau 1 = b16A01 * b16P1x - b16A00 * b16P1y + b16P1y := by
    rw [b16Tau_eq_glide_p1]; rfl
  have hAtau_x : b16A00 * b16Tau 0 + b16A01 * b16Tau 1 = b16Tau 0 := by
    rw [htx, hty]
    linear_combination b16P1x * b16_orthog
  have hAtau_y : b16A01 * b16Tau 0 - b16A00 * b16Tau 1 = b16Tau 1 := by
    rw [htx, hty]
    linear_combination b16P1y * b16_orthog
  have hptau : b16P1x * b16Tau 0 + b16P1y * b16Tau 1 = dot2 b16Tau b16Tau / 2 := by
    dsimp only [dot2]
    rw [htx, hty]
    linear_combination (-(b16P1x ^ 2 + b16P1y ^ 2) / 2) * b16_orthog
  dsimp only [dot2] at hptau ⊢
  change (b16A00 * p 0 + b16A01 * p 1 + b16P1x) * b16Tau 0 +
      (b16A01 * p 0 - b16A00 * p 1 + b16P1y) * b16Tau 1 =
      p 0 * b16Tau 0 + p 1 * b16Tau 1 + (b16Tau 0 * b16Tau 0 + b16Tau 1 * b16Tau 1) / 2
  linear_combination p 0 * hAtau_x + p 1 * hAtau_y + hptau

private lemma dot2_b16Glide_iter_tau (k : ℕ) (p : Plane) :
    dot2 (b16Glide^[k] p) b16Tau = dot2 p b16Tau + (k : ℝ) * (dot2 b16Tau b16Tau / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', dot2_b16Glide_tau, ih]
    push_cast
    ring

/-- Exact algebraic form of `D² * dist²(ptOf c₁, ptOf c₂) = A + B * √K`. -/
def b16DistSqCoeff (c₁ c₂ : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ :=
  let (xb₁, xc₁, ya₁, yd₁) := c₁
  let (xb₂, xc₂, ya₂, yd₂) := c₂
  let db := xb₁ - xb₂
  let dc := xc₁ - xc₂
  let da := ya₁ - ya₂
  let dd := yd₁ - yd₂
  (3 * db * db + ptM * dc * dc + da * da + ptK * dd * dd,
   2 * db * dc + 2 * da * dd)

private lemma b16_dist_sq_eq (c₁ c₂ : ℤ × ℤ × ℤ × ℤ) :
    (ptD : ℝ) ^ 2 * dist (b16PtOf c₁) (b16PtOf c₂) ^ 2 =
      ((b16DistSqCoeff c₁ c₂).1 : ℝ) + ((b16DistSqCoeff c₁ c₂).2 : ℝ) * Real.sqrt (ptK : ℝ) := by
  rw [plane_dist_sq]
  rcases c₁ with ⟨xb₁, xc₁, ya₁, yd₁⟩
  rcases c₂ with ⟨xb₂, xc₂, ya₂, yd₂⟩
  dsimp only [b16PtOf, b16DistSqCoeff]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hM : Real.sqrt (ptM : ℝ) ^ 2 = (ptM : ℝ) := Real.sq_sqrt (by norm_num)
  have hK : Real.sqrt (ptK : ℝ) ^ 2 = (ptK : ℝ) := Real.sq_sqrt (by norm_num)
  have h3M := sqrt3_mul_sqrtM
  change (ptD : ℝ) ^ 2 *
    ((((xb₁ : ℝ) * Real.sqrt 3 + (xc₁ : ℝ) * Real.sqrt (ptM : ℝ)) / (ptD : ℝ) -
      ((xb₂ : ℝ) * Real.sqrt 3 + (xc₂ : ℝ) * Real.sqrt (ptM : ℝ)) / (ptD : ℝ)) ^ 2 +
     (((ya₁ : ℝ) + (yd₁ : ℝ) * Real.sqrt (ptK : ℝ)) / (ptD : ℝ) -
      ((ya₂ : ℝ) + (yd₂ : ℝ) * Real.sqrt (ptK : ℝ)) / (ptD : ℝ)) ^ 2) = _
  have hD : (ptD : ℝ) ≠ 0 := by norm_num
  push_cast
  field_simp
  linear_combination
    ((xb₁ : ℝ) - xb₂) ^ 2 * h3 +
    ((xc₁ : ℝ) - xc₂) ^ 2 * hM +
    ((yd₁ : ℝ) - yd₂) ^ 2 * hK +
    2 * ((xb₁ : ℝ) - xb₂) * ((xc₁ : ℝ) - xc₂) * h3M

/-- Exact algebraic form of `D² * ⟨ptOf c₁, ptOf c₂⟩ = A + B * √K`. -/
def b16DotCoeff (c₁ c₂ : ℤ × ℤ × ℤ × ℤ) : ℤ × ℤ :=
  let (xb₁, xc₁, ya₁, yd₁) := c₁
  let (xb₂, xc₂, ya₂, yd₂) := c₂
  (3 * xb₁ * xb₂ + ptM * xc₁ * xc₂ + ya₁ * ya₂ + ptK * yd₁ * yd₂,
   xb₁ * xc₂ + xc₁ * xb₂ + ya₁ * yd₂ + yd₁ * ya₂)

private lemma b16_dot_eq (c₁ c₂ : ℤ × ℤ × ℤ × ℤ) :
    (ptD : ℝ) ^ 2 * dot2 (b16PtOf c₁) (b16PtOf c₂) =
      ((b16DotCoeff c₁ c₂).1 : ℝ) + ((b16DotCoeff c₁ c₂).2 : ℝ) * Real.sqrt (ptK : ℝ) := by
  rcases c₁ with ⟨xb₁, xc₁, ya₁, yd₁⟩
  rcases c₂ with ⟨xb₂, xc₂, ya₂, yd₂⟩
  dsimp only [dot2, b16PtOf, b16DotCoeff]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hM : Real.sqrt (ptM : ℝ) ^ 2 = (ptM : ℝ) := Real.sq_sqrt (by norm_num)
  have hK : Real.sqrt (ptK : ℝ) ^ 2 = (ptK : ℝ) := Real.sq_sqrt (by norm_num)
  have h3M := sqrt3_mul_sqrtM
  change (ptD : ℝ) ^ 2 *
    ((((xb₁ : ℝ) * Real.sqrt 3 + (xc₁ : ℝ) * Real.sqrt (ptM : ℝ)) / (ptD : ℝ)) *
     (((xb₂ : ℝ) * Real.sqrt 3 + (xc₂ : ℝ) * Real.sqrt (ptM : ℝ)) / (ptD : ℝ)) +
     (((ya₁ : ℝ) + (yd₁ : ℝ) * Real.sqrt (ptK : ℝ)) / (ptD : ℝ)) *
     (((ya₂ : ℝ) + (yd₂ : ℝ) * Real.sqrt (ptK : ℝ)) / (ptD : ℝ))) = _
  have hD : (ptD : ℝ) ≠ 0 := by norm_num
  push_cast
  field_simp
  linear_combination
    (xb₁ : ℝ) * xb₂ * h3 + (xc₁ : ℝ) * xc₂ * hM + (yd₁ : ℝ) * yd₂ * hK +
    ((xb₁ : ℝ) * xc₂ + (xc₁ : ℝ) * xb₂) * h3M

private lemma sqrtK_bounds :
    (241308 : ℝ) / 100 < Real.sqrt (ptK : ℝ) ∧ Real.sqrt (ptK : ℝ) < (241309 : ℝ) / 100 := by
  have hpos : 0 ≤ Real.sqrt (ptK : ℝ) := Real.sqrt_nonneg _
  have hsq : Real.sqrt (ptK : ℝ) ^ 2 = (5822961 : ℝ) := by
    have hK : (ptK : ℝ) = (5822961 : ℝ) := by norm_num [ptK]
    rw [hK]
    exact Real.sq_sqrt (by norm_num)
  constructor
  · by_contra h
    push Not at h
    have : Real.sqrt (ptK : ℝ) ^ 2 ≤ ((241308 : ℝ) / 100) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self hpos h
    norm_num [hsq] at this
  · by_contra h
    push Not at h
    have : ((241309 : ℝ) / 100) ^ 2 ≤ Real.sqrt (ptK : ℝ) ^ 2 := by
      rw [sq, sq]; exact mul_self_le_mul_self (by norm_num) h
    norm_num [hsq] at this

/-- Sound lower bound on `A + B * √K ≥ c * D²` using `241308/100 < √K < 241309/100`. -/
private lemma sqrtK_ge_of_cert {A B c : ℤ}
    (h : 0 ≤ 100 * (A - c * ptD * ptD) + (if 0 ≤ B then 241308 * B else 241309 * B)) :
    (c : ℝ) * (ptD : ℝ) ^ 2 ≤ (A : ℝ) + (B : ℝ) * Real.sqrt (ptK : ℝ) := by
  obtain ⟨hlo, hhi⟩ := sqrtK_bounds
  set cD2 : ℝ := (c : ℝ) * (ptD : ℝ) ^ 2
  by_cases hB : 0 ≤ B
  · rw [ite_eq_left hB] at h
    have hr : (0 : ℝ) ≤ 100 * ((A : ℝ) - cD2) + 241308 * (B : ℝ) := by
      have h' : (0 : ℝ) ≤ 100 * ((A : ℝ) - (c : ℝ) * (ptD : ℝ) * (ptD : ℝ)) + 241308 * (B : ℝ) := by
        exact_mod_cast h
      dsimp only [cD2]; linarith
    have hBr : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hmul : 241308 * (B : ℝ) ≤ 100 * ((B : ℝ) * Real.sqrt (ptK : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hlo.le hBr
      rw [show 241308 * (B : ℝ) = 100 * ((B : ℝ) * ((241308 : ℝ) / 100)) by ring]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith
  · rw [ite_eq_right hB] at h
    have hr : (0 : ℝ) ≤ 100 * ((A : ℝ) - cD2) + 241309 * (B : ℝ) := by
      have h' : (0 : ℝ) ≤ 100 * ((A : ℝ) - (c : ℝ) * (ptD : ℝ) * (ptD : ℝ)) + 241309 * (B : ℝ) := by
        exact_mod_cast h
      dsimp only [cD2]; linarith
    have hBr : (B : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hB).le
    have hmul : 241309 * (B : ℝ) ≤ 100 * ((B : ℝ) * Real.sqrt (ptK : ℝ)) := by
      have h1 := mul_le_mul_of_nonpos_left hhi.le hBr
      rw [show 241309 * (B : ℝ) = 100 * ((B : ℝ) * ((241309 : ℝ) / 100)) by ring]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith

/-- Sound upper bound on `A + B * √K ≤ c * D²` using `241308/100 < √K < 241309/100`. -/
private lemma sqrtK_le_of_cert {A B c : ℤ}
    (h : 0 ≤ 100 * (c * ptD * ptD - A) - (if 0 ≤ B then 241309 * B else 241308 * B)) :
    (A : ℝ) + (B : ℝ) * Real.sqrt (ptK : ℝ) ≤ (c : ℝ) * (ptD : ℝ) ^ 2 := by
  obtain ⟨hlo, hhi⟩ := sqrtK_bounds
  set cD2 : ℝ := (c : ℝ) * (ptD : ℝ) ^ 2
  by_cases hB : 0 ≤ B
  · rw [ite_eq_left hB] at h
    have hr : (0 : ℝ) ≤ 100 * (cD2 - (A : ℝ)) - 241309 * (B : ℝ) := by
      have h' : (0 : ℝ) ≤ 100 * ((c : ℝ) * (ptD : ℝ) * (ptD : ℝ) - (A : ℝ)) - 241309 * (B : ℝ) := by
        exact_mod_cast h
      dsimp only [cD2]; linarith
    have hBr : (0 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
    have hmul : 100 * ((B : ℝ) * Real.sqrt (ptK : ℝ)) ≤ 241309 * (B : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hhi.le hBr
      rw [show 241309 * (B : ℝ) = 100 * ((B : ℝ) * ((241309 : ℝ) / 100)) by ring]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith
  · rw [ite_eq_right hB] at h
    have hr : (0 : ℝ) ≤ 100 * (cD2 - (A : ℝ)) - 241308 * (B : ℝ) := by
      have h' : (0 : ℝ) ≤ 100 * ((c : ℝ) * (ptD : ℝ) * (ptD : ℝ) - (A : ℝ)) - 241308 * (B : ℝ) := by
        exact_mod_cast h
      dsimp only [cD2]; linarith
    have hBr : (B : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hB).le
    have hmul : 100 * ((B : ℝ) * Real.sqrt (ptK : ℝ)) ≤ 241308 * (B : ℝ) := by
      have h1 := mul_le_mul_of_nonpos_left hlo.le hBr
      rw [show 241308 * (B : ℝ) = 100 * ((B : ℝ) * ((241308 : ℝ) / 100)) by ring]
      exact mul_le_mul_of_nonneg_left h1 (by norm_num)
    linarith

def b16GeOneCert (c₁ c₂ : ℤ × ℤ × ℤ × ℤ) : Bool :=
  let (A, B) := b16DistSqCoeff c₁ c₂
  decide (0 ≤ 100 * (A - 1 * ptD * ptD) + (if 0 ≤ B then 241308 * B else 241309 * B))

private lemma b16_intra_ge_one_cert :
    ∀ i j : Fin 16, i ≠ j → b16GeOneCert (b16Coord i) (b16Coord j) = true := by
  decide

private lemma b16_inter_ge_one_cert :
    ∀ i j : Fin 16, b16GeOneCert (b16Coord i) (b16Coord1 j) = true := by
  decide

private lemma b16_dist_ge_one_of_cert {c₁ c₂ : ℤ × ℤ × ℤ × ℤ} (h : b16GeOneCert c₁ c₂ = true) :
    1 ≤ dist (b16PtOf c₁) (b16PtOf c₂) := by
  simp only [b16GeOneCert, decide_eq_true_eq] at h
  have hge := sqrtK_ge_of_cert h
  rw [Int.cast_one, one_mul] at hge
  have heq := b16_dist_sq_eq c₁ c₂
  have hD2 : (0 : ℝ) < (ptD : ℝ) ^ 2 := by norm_num
  have hsq : 1 ≤ dist (b16PtOf c₁) (b16PtOf c₂) ^ 2 := by nlinarith
  nlinarith [dist_nonneg (x := b16PtOf c₁) (y := b16PtOf c₂)]

lemma b16_dist_eq_one_of_coeff {c₁ c₂ : ℤ × ℤ × ℤ × ℤ}
    (h : b16DistSqCoeff c₁ c₂ = (ptD * ptD, 0)) :
    dist (b16PtOf c₁) (b16PtOf c₂) = 1 := by
  have heq := b16_dist_sq_eq c₁ c₂
  rw [h] at heq
  have hsq : dist (b16PtOf c₁) (b16PtOf c₂) ^ 2 = 1 := by
    have hD2 : ((ptD : ℝ) ^ 2) ≠ 0 := by norm_num
    push_cast at heq
    nlinarith
  nlinarith [dist_nonneg (x := b16PtOf c₁) (y := b16PtOf c₂)]

private lemma b16_tau_norm_sq_bounds :
    40 ≤ dot2 b16Tau b16Tau ∧ dot2 b16Tau b16Tau ≤ 41 := by
  have hlo : 0 ≤ 100 * ((b16DotCoeff b16TauCoord b16TauCoord).1 - 40 * ptD * ptD) +
      (if 0 ≤ (b16DotCoeff b16TauCoord b16TauCoord).2
        then 241308 * (b16DotCoeff b16TauCoord b16TauCoord).2
        else 241309 * (b16DotCoeff b16TauCoord b16TauCoord).2) := by decide
  have hhi : 0 ≤ 100 * (41 * ptD * ptD - (b16DotCoeff b16TauCoord b16TauCoord).1) -
      (if 0 ≤ (b16DotCoeff b16TauCoord b16TauCoord).2
        then 241309 * (b16DotCoeff b16TauCoord b16TauCoord).2
        else 241308 * (b16DotCoeff b16TauCoord b16TauCoord).2) := by decide
  have heq : (ptD : ℝ) ^ 2 * dot2 b16Tau b16Tau =
      ((b16DotCoeff b16TauCoord b16TauCoord).1 : ℝ) +
      ((b16DotCoeff b16TauCoord b16TauCoord).2 : ℝ) * Real.sqrt (ptK : ℝ) :=
    b16_dot_eq b16TauCoord b16TauCoord
  have hg := sqrtK_ge_of_cert hlo
  have hl := sqrtK_le_of_cert hhi
  rw [show ((40 : ℤ) : ℝ) = 40 by norm_num] at hg
  rw [show ((41 : ℤ) : ℝ) = 41 by norm_num] at hl
  have hD2 : (0 : ℝ) < (ptD : ℝ) ^ 2 := by norm_num
  constructor <;> nlinarith

private lemma b16_tau_x_ge_six : 6 ≤ b16Tau 0 := by
  have h3 : (1732 : ℝ) / 1000 < Real.sqrt 3 := by
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    nlinarith [Real.sqrt_nonneg 3]
  have hM : (1393 : ℝ) < Real.sqrt (ptM : ℝ) := by
    have hsq : Real.sqrt (ptM : ℝ) ^ 2 = (1940987 : ℝ) := by
      have hMv : (ptM : ℝ) = (1940987 : ℝ) := by norm_num [ptM]
      rw [hMv]
      exact Real.sq_sqrt (by norm_num)
    by_contra h
    push Not at h
    have : Real.sqrt (ptM : ℝ) ^ 2 ≤ (1393 : ℝ) ^ 2 := by nlinarith [Real.sqrt_nonneg (ptM : ℝ)]
    norm_num [hsq] at this
  change 6 ≤ ((34884730 : ℝ) * Real.sqrt 3 + (14850 : ℝ) * Real.sqrt (ptM : ℝ)) / (ptD : ℝ)
  have hD : (0 : ℝ) < (ptD : ℝ) := by norm_num
  have hDval : (ptD : ℝ) = (12916956 : ℝ) := by norm_num [ptD]
  rw [le_div_iff₀ hD, hDval]
  nlinarith

def b16DotTauCert (i : Fin 16) : Bool :=
  let (A, B) := b16DotCoeff (b16Coord i) b16TauCoord
  decide (0 ≤ 100 * (A - 1 * ptD * ptD) + (if 0 ≤ B then 241308 * B else 241309 * B)) &&
  decide (0 ≤ 100 * (25 * ptD * ptD - A) - (if 0 ≤ B then 241309 * B else 241308 * B))

private lemma b16_dot_tau_bounds (i : Fin 16) :
    1 ≤ dot2 (b16Pt i) b16Tau ∧ dot2 (b16Pt i) b16Tau ≤ 25 := by
  have hcert : ∀ j : Fin 16, b16DotTauCert j = true := by decide
  have hi := hcert i
  simp only [b16DotTauCert, Bool.and_eq_true, decide_eq_true_eq] at hi
  have heq : (ptD : ℝ) ^ 2 * dot2 (b16Pt i) b16Tau =
      ((b16DotCoeff (b16Coord i) b16TauCoord).1 : ℝ) +
      ((b16DotCoeff (b16Coord i) b16TauCoord).2 : ℝ) * Real.sqrt (ptK : ℝ) :=
    b16_dot_eq (b16Coord i) b16TauCoord
  have hg := sqrtK_ge_of_cert hi.1
  have hl := sqrtK_le_of_cert hi.2
  rw [show ((1 : ℤ) : ℝ) = 1 by norm_num, one_mul] at hg
  rw [show ((25 : ℤ) : ℝ) = 25 by norm_num] at hl
  have hD2 : (0 : ℝ) < (ptD : ℝ) ^ 2 := by norm_num
  constructor <;> nlinarith

/-- Cauchy–Schwarz lower bound: if `⟨q - p, τ⟩ ≥ 7` and `‖τ‖² ≤ 41`, then `dist p q ≥ 1`. -/
private lemma dist_ge_one_of_dot_tau {p q : Plane} (hdot : 7 ≤ dot2 q b16Tau - dot2 p b16Tau) :
    1 ≤ dist p q := by
  have htau := b16_tau_norm_sq_bounds.2
  have hcs : ((q 0 - p 0) * b16Tau 0 + (q 1 - p 1) * b16Tau 1) ^ 2 ≤
      ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (b16Tau 0 ^ 2 + b16Tau 1 ^ 2) := by
    have : 0 ≤ ((q 0 - p 0) * b16Tau 1 - (q 1 - p 1) * b16Tau 0) ^ 2 := sq_nonneg _
    nlinarith
  have hdiff : 7 ≤ (q 0 - p 0) * b16Tau 0 + (q 1 - p 1) * b16Tau 1 := by
    dsimp only [dot2] at hdot; linarith
  have htau' : b16Tau 0 ^ 2 + b16Tau 1 ^ 2 ≤ 41 := by
    dsimp only [dot2] at htau; nlinarith
  have hsq : 1 ≤ dist p q ^ 2 := by
    rw [plane_dist_sq]
    have h49 : (49 : ℝ) ≤ ((q 0 - p 0) * b16Tau 0 + (q 1 - p 1) * b16Tau 1) ^ 2 := by nlinarith
    have hnn : 0 ≤ (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by positivity
    have h41 : ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * (b16Tau 0 ^ 2 + b16Tau 1 ^ 2) ≤
        ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) * 41 := mul_le_mul_of_nonneg_left htau' hnn
    have hsym : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 = (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by ring
    linarith
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- **All-pairs admissibility of the infinite alternating Pach–Tóth strip `T^[k](B₁₆)`.** -/
theorem b16_strip_dist_ge_one {k₁ k₂ : ℕ} {i j : Fin 16} (hne : (k₁, i) ≠ (k₂, j)) :
    1 ≤ dist (b16Glide^[k₁] (b16Pt i)) (b16Glide^[k₂] (b16Pt j)) := by
  suffices hle : ∀ (a b : ℕ) (u v : Fin 16), a ≤ b → (a, u) ≠ (b, v) →
      1 ≤ dist (b16Glide^[a] (b16Pt u)) (b16Glide^[b] (b16Pt v)) by
    rcases le_total k₁ k₂ with h | h
    · exact hle k₁ k₂ i j h hne
    · rw [dist_comm]
      exact hle k₂ k₁ j i h (Ne.symm hne)
  intro a b u v hab hne'
  set m := b - a
  have hb : b = a + m := by omega
  rw [hb, Function.iterate_add_apply, b16Glide_iter_dist]
  match m with
  | 0 =>
    have huv : u ≠ v := by
      intro h; apply hne'
      have : a = b := by omega
      simp [this, h]
    exact b16_dist_ge_one_of_cert (b16_intra_ge_one_cert u v huv)
  | 1 =>
    simp only [Function.iterate_one, b16Glide_b16Pt]
    exact b16_dist_ge_one_of_cert (b16_inter_ge_one_cert u v)
  | m' + 2 =>
    apply dist_ge_one_of_dot_tau
    rw [dot2_b16Glide_iter_tau]
    have hu := (b16_dot_tau_bounds u).2
    have hv := (b16_dot_tau_bounds v).1
    have htau := b16_tau_norm_sq_bounds.1
    have hm : (2 : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ m' + 2 by omega)
    nlinarith

/-! ### Combinatorial 1-Bit Potential Lemma on `B₁₆` (Three Disjoint-Triangle Covers) -/

/-- Exact 1-bit potential on a block's independent index set `idx ⊆ Fin 16`:
`ψ(idx) = 1` iff both output ports `p₁ = 9` and `q₁ = 15` lie in `idx`. -/
def b16Psi (idx : Finset (Fin 16)) : ℕ :=
  if (9 : Fin 16) ∈ idx ∧ (15 : Fin 16) ∈ idx then 1 else 0

private lemma b16_tri_card (idx : Finset (Fin 16))
    (hind : ∀ i ∈ idx, ∀ j ∈ idx, b16DistSqCoeff (b16Coord i) (b16Coord j) ≠ (ptD * ptD, 0))
    {a b c : Fin 16}
    (hab : b16DistSqCoeff (b16Coord a) (b16Coord b) = (ptD * ptD, 0))
    (hac : b16DistSqCoeff (b16Coord a) (b16Coord c) = (ptD * ptD, 0))
    (hbc : b16DistSqCoeff (b16Coord b) (b16Coord c) = (ptD * ptD, 0)) :
    (idx ∩ ({a, b, c} : Finset (Fin 16))).card ≤ 1 := by
  classical
  have not_both : ∀ i j : Fin 16,
      b16DistSqCoeff (b16Coord i) (b16Coord j) = (ptD * ptD, 0) → ¬ (i ∈ idx ∧ j ∈ idx) :=
    fun i j hc ⟨hi, hj⟩ => hind i hi j hj hc
  by_cases ha : a ∈ idx
  · have hb : b ∉ idx := fun hb => not_both a b hab ⟨ha, hb⟩
    have hc : c ∉ idx := fun hc => not_both a c hac ⟨ha, hc⟩
    have hsub : idx ∩ {a, b, c} ⊆ {a} := by
      intro x hx
      have hxi := (Finset.mem_inter.mp hx).1
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hxa | hx2
      · rw [hxa]; exact Finset.mem_singleton_self a
      · rcases Finset.mem_insert.mp hx2 with hxb | hx3
        · rw [hxb] at hxi; exact (hb hxi).elim
        · rw [Finset.mem_singleton.mp hx3] at hxi; exact (hc hxi).elim
    exact (Finset.card_le_card hsub).trans (by simp)
  · by_cases hb : b ∈ idx
    · have hc : c ∉ idx := fun hc => not_both b c hbc ⟨hb, hc⟩
      have hsub : idx ∩ {a, b, c} ⊆ {b} := by
        intro x hx
        have hxi := (Finset.mem_inter.mp hx).1
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hxa | hx2
        · rw [hxa] at hxi; exact (ha hxi).elim
        · rcases Finset.mem_insert.mp hx2 with hxb | hx3
          · rw [hxb]; exact Finset.mem_singleton_self b
          · rw [Finset.mem_singleton.mp hx3] at hxi; exact (hc hxi).elim
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : idx ∩ {a, b, c} ⊆ {c} := by
        intro x hx
        have hxi := (Finset.mem_inter.mp hx).1
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hx).2 with hxa | hx2
        · rw [hxa] at hxi; exact (ha hxi).elim
        · rcases Finset.mem_insert.mp hx2 with hxb | hx3
          · rw [hxb] at hxi; exact (hb hxi).elim
          · exact hx3
      exact (Finset.card_le_card hsub).trans (by simp)

/-- Unconditional block bound: `|idx| ≤ 5 + b16Psi idx` for any independent set `idx ⊆ Fin 16`. -/
lemma b16_indep_le_five_add_psi (idx : Finset (Fin 16))
    (hind : ∀ i ∈ idx, ∀ j ∈ idx, b16DistSqCoeff (b16Coord i) (b16Coord j) ≠ (ptD * ptD, 0)) :
    idx.card ≤ 5 + b16Psi idx := by
  classical
  by_cases h9 : (9 : Fin 16) ∈ idx
  · by_cases h15 : (15 : Fin 16) ∈ idx
    · -- Both output ports present: ψ = 1, cover B₁₆ by 5 triangles + {9}
      have hpsi : b16Psi idx = 1 := ite_eq_left ⟨h9, h15⟩
      rw [hpsi]
      set T1 := idx ∩ ({0, 3, 4} : Finset (Fin 16))
      set T2 := idx ∩ ({1, 2, 5} : Finset (Fin 16))
      set T3 := idx ∩ ({6, 7, 8} : Finset (Fin 16))
      set T4 := idx ∩ ({10, 11, 12} : Finset (Fin 16))
      set T5 := idx ∩ ({13, 14, 15} : Finset (Fin 16))
      have hcov : idx ⊆ ({9} : Finset (Fin 16)) ∪ T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5 := by
        have hall : ∀ i : Fin 16, i = 9 ∨
            i ∈ ({0, 3, 4} : Finset (Fin 16)) ∨ i ∈ ({1, 2, 5} : Finset (Fin 16)) ∨
            i ∈ ({6, 7, 8} : Finset (Fin 16)) ∨ i ∈ ({10, 11, 12} : Finset (Fin 16)) ∨
            i ∈ ({13, 14, 15} : Finset (Fin 16)) := by decide
        intro i hi
        rcases hall i with rfl | h | h | h | h | h
        · simp
        · simp [T1, hi, h]
        · simp [T2, hi, h]
        · simp [T3, hi, h]
        · simp [T4, hi, h]
        · simp [T5, hi, h]
      have c1 : T1.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
      have c2 : T2.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
      have c3 : T3.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
      have c4 : T4.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
      have c5 : T5.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
      have u5 := Finset.card_union_le (({9} : Finset (Fin 16)) ∪ T1 ∪ T2 ∪ T3 ∪ T4) T5
      have u4 := Finset.card_union_le (({9} : Finset (Fin 16)) ∪ T1 ∪ T2 ∪ T3) T4
      have u3 := Finset.card_union_le (({9} : Finset (Fin 16)) ∪ T1 ∪ T2) T3
      have u2 := Finset.card_union_le (({9} : Finset (Fin 16)) ∪ T1) T2
      have u1 := Finset.card_union_le ({9} : Finset (Fin 16)) T1
      have hc := Finset.card_le_card hcov
      simp only [Finset.card_singleton] at u1
      omega
    · -- q₁ = 15 ∉ idx: cover B₁₆ \ {15} by 5 disjoint triangles
      set S1 := idx ∩ ({7, 8, 9} : Finset (Fin 16))
      set S2 := idx ∩ ({2, 5, 6} : Finset (Fin 16))
      set S3 := idx ∩ ({0, 1, 4} : Finset (Fin 16))
      set S4 := idx ∩ ({3, 10, 11} : Finset (Fin 16))
      set S5 := idx ∩ ({12, 13, 14} : Finset (Fin 16))
      have hcov : idx ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 := by
        have hall : ∀ i : Fin 16, i = 15 ∨
            i ∈ ({7, 8, 9} : Finset (Fin 16)) ∨ i ∈ ({2, 5, 6} : Finset (Fin 16)) ∨
            i ∈ ({0, 1, 4} : Finset (Fin 16)) ∨ i ∈ ({3, 10, 11} : Finset (Fin 16)) ∨
            i ∈ ({12, 13, 14} : Finset (Fin 16)) := by decide
        intro i hi
        rcases hall i with rfl | h | h | h | h | h
        · exact (h15 hi).elim
        · simp [S1, hi, h]
        · simp [S2, hi, h]
        · simp [S3, hi, h]
        · simp [S4, hi, h]
        · simp [S5, hi, h]
      have c1 : S1.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
      have c2 : S2.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
      have c3 : S3.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
      have c4 : S4.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
      have c5 : S5.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
      have u4 := Finset.card_union_le (S1 ∪ S2 ∪ S3 ∪ S4) S5
      have u3 := Finset.card_union_le (S1 ∪ S2 ∪ S3) S4
      have u2 := Finset.card_union_le (S1 ∪ S2) S3
      have u1 := Finset.card_union_le S1 S2
      have hc := Finset.card_le_card hcov
      omega
  · -- p₁ = 9 ∉ idx: cover B₁₆ \ {9} by 5 disjoint triangles
    set T1 := idx ∩ ({0, 3, 4} : Finset (Fin 16))
    set T2 := idx ∩ ({1, 2, 5} : Finset (Fin 16))
    set T3 := idx ∩ ({6, 7, 8} : Finset (Fin 16))
    set T4 := idx ∩ ({10, 11, 12} : Finset (Fin 16))
    set T5 := idx ∩ ({13, 14, 15} : Finset (Fin 16))
    have hcov : idx ⊆ T1 ∪ T2 ∪ T3 ∪ T4 ∪ T5 := by
      have hall : ∀ i : Fin 16, i = 9 ∨
          i ∈ ({0, 3, 4} : Finset (Fin 16)) ∨ i ∈ ({1, 2, 5} : Finset (Fin 16)) ∨
          i ∈ ({6, 7, 8} : Finset (Fin 16)) ∨ i ∈ ({10, 11, 12} : Finset (Fin 16)) ∨
          i ∈ ({13, 14, 15} : Finset (Fin 16)) := by decide
      intro i hi
      rcases hall i with rfl | h | h | h | h | h
      · exact (h9 hi).elim
      · simp [T1, hi, h]
      · simp [T2, hi, h]
      · simp [T3, hi, h]
      · simp [T4, hi, h]
      · simp [T5, hi, h]
    have c1 : T1.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
    have c2 : T2.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
    have c3 : T3.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
    have c4 : T4.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
    have c5 : T5.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
    have u4 := Finset.card_union_le (T1 ∪ T2 ∪ T3 ∪ T4) T5
    have u3 := Finset.card_union_le (T1 ∪ T2 ∪ T3) T4
    have u2 := Finset.card_union_le (T1 ∪ T2) T3
    have u1 := Finset.card_union_le T1 T2
    have hc := Finset.card_le_card hcov
    omega

/-- Blocked-input bound: if all four input neighbors `{b, a, c1, c4} = {0, 2, 3, 6}` are excluded,
the remaining 12 vertices of `B₁₆` partition into 4 disjoint triangles, so `|idx| ≤ 4`. -/
lemma b16_indep_le_four_of_blocked (idx : Finset (Fin 16))
    (hind : ∀ i ∈ idx, ∀ j ∈ idx, b16DistSqCoeff (b16Coord i) (b16Coord j) ≠ (ptD * ptD, 0))
    (h0 : (0 : Fin 16) ∉ idx) (h2 : (2 : Fin 16) ∉ idx)
    (h3 : (3 : Fin 16) ∉ idx) (h6 : (6 : Fin 16) ∉ idx) :
    idx.card ≤ 4 := by
  classical
  set F1 := idx ∩ ({1, 4, 5} : Finset (Fin 16))
  set F2 := idx ∩ ({7, 8, 9} : Finset (Fin 16))
  set F3 := idx ∩ ({10, 11, 12} : Finset (Fin 16))
  set F4 := idx ∩ ({13, 14, 15} : Finset (Fin 16))
  have hcov : idx ⊆ F1 ∪ F2 ∪ F3 ∪ F4 := by
    have hall : ∀ i : Fin 16, i = 0 ∨ i = 2 ∨ i = 3 ∨ i = 6 ∨
        i ∈ ({1, 4, 5} : Finset (Fin 16)) ∨ i ∈ ({7, 8, 9} : Finset (Fin 16)) ∨
        i ∈ ({10, 11, 12} : Finset (Fin 16)) ∨ i ∈ ({13, 14, 15} : Finset (Fin 16)) := by decide
    intro i hi
    rcases hall i with rfl | rfl | rfl | rfl | h | h | h | h
    · exact (h0 hi).elim
    · exact (h2 hi).elim
    · exact (h3 hi).elim
    · exact (h6 hi).elim
    · simp [F1, hi, h]
    · simp [F2, hi, h]
    · simp [F3, hi, h]
    · simp [F4, hi, h]
  have c1 : F1.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
  have c2 : F2.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
  have c3 : F3.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
  have c4 : F4.card ≤ 1 := b16_tri_card idx hind (by decide) (by decide) (by decide)
  have u3 := Finset.card_union_le (F1 ∪ F2 ∪ F3) F4
  have u2 := Finset.card_union_le (F1 ∪ F2) F3
  have u1 := Finset.card_union_le F1 F2
  have hc := Finset.card_le_card hcov
  omega

/-- Elementary telescoping induction for the 1-bit potential along `q` chained blocks. -/
private lemma telescope_potential (q : ℕ) (a ψ : ℕ → ℕ)
    (h0 : ∀ k < q, a k ≤ 5 + ψ k)
    (hstep : ∀ k, k + 1 < q → a (k + 1) + ψ k ≤ 5 + ψ (k + 1))
    (hpsi : ∀ k < q, ψ k ≤ 1) :
    (∑ k ∈ Finset.range q, a k) ≤ 5 * q + 1 := by
  have hmain : ∀ m ≤ q, (∑ k ∈ Finset.range m, a k) ≤ 5 * m + (if hm : 0 < m then ψ (m - 1) else 0) := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      cases m with
      | zero =>
        simp only [Finset.range_zero, Finset.sum_empty, zero_add, Nat.mul_one, Nat.succ_pos,
          ↓reduceDIte]
        exact h0 0 (by omega)
      | succ m' =>
        have hih := ih (by omega)
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at hih ⊢
        have hs := hstep m' (by omega)
        omega
  have hq := hmain q le_rfl
  by_cases hq0 : 0 < q
  · rw [dite_eq_left hq0] at hq
    have hp := hpsi (q - 1) (by omega)
    omega
  · rw [dite_eq_right hq0] at hq
    omega

private lemma dist_ge_of_x_sep_pt {p q : Plane} (h : 1 ≤ |p 0 - q 0|) : 1 ≤ dist p q := by
  have hsq : 1 ≤ dist p q ^ 2 := by
    rw [plane_dist_sq]
    have : 1 ≤ (p 0 - q 0) ^ 2 := by rw [← sq_abs]; nlinarith
    nlinarith [sq_nonneg (p 1 - q 1)]
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- **Exact Pach–Tóth `5 / 16` Upper Bound for Every `n : ℕ`:**
`g n ≤ 5 * (n / 16) + 1 + n % 16`. -/
theorem pach_toth_exact (n : ℕ) : g n ≤ 5 * (n / 16) + 1 + n % 16 := by
  classical
  set q := n / 16
  set r := n % 16
  have hqr : 16 * q + r = n := by omega
  let pt : (Fin q × Fin 16) ⊕ Fin r → Plane := fun
    | Sum.inl (b, i) => b16Glide^[b.1] (b16Pt i)
    | Sum.inr t      => !₂[-2 - 2 * (t : ℝ), 0]
  have hdist : ∀ a b, a ≠ b → 1 ≤ dist (pt a) (pt b) := by
    rintro (⟨b₁, i₁⟩ | t₁) (⟨b₂, i₂⟩ | t₂) hne
    · refine b16_strip_dist_ge_one ?_
      intro heq
      apply hne
      rcases Prod.mk.inj heq with ⟨hb, hi⟩
      exact congrArg Sum.inl (Prod.ext (Fin.ext hb) hi)
    · rw [dist_comm]
      apply dist_ge_one_of_dot_tau
      rw [dot2_b16Glide_iter_tau]
      have h1 := (b16_dot_tau_bounds i₁).1
      have htau := b16_tau_norm_sq_bounds.1
      have htx := b16_tau_x_ge_six
      have hb1 : (0 : ℝ) ≤ (b₁.1 : ℝ) := Nat.cast_nonneg _
      have ht2 : (0 : ℝ) ≤ (t₂ : ℝ) := Nat.cast_nonneg _
      have hdot_rem : dot2 !₂[-2 - 2 * (t₂ : ℝ), 0] b16Tau = (-2 - 2 * (t₂ : ℝ)) * b16Tau 0 := by
        dsimp only [dot2]; change (-2 - 2 * (t₂ : ℝ)) * b16Tau 0 + 0 * b16Tau 1 = _; ring
      rw [hdot_rem]
      nlinarith
    · apply dist_ge_one_of_dot_tau
      rw [dot2_b16Glide_iter_tau]
      have h2 := (b16_dot_tau_bounds i₂).1
      have htau := b16_tau_norm_sq_bounds.1
      have htx := b16_tau_x_ge_six
      have hb2 : (0 : ℝ) ≤ (b₂.1 : ℝ) := Nat.cast_nonneg _
      have ht1 : (0 : ℝ) ≤ (t₁ : ℝ) := Nat.cast_nonneg _
      have hdot_rem : dot2 !₂[-2 - 2 * (t₁ : ℝ), 0] b16Tau = (-2 - 2 * (t₁ : ℝ)) * b16Tau 0 := by
        dsimp only [dot2]; change (-2 - 2 * (t₁ : ℝ)) * b16Tau 0 + 0 * b16Tau 1 = _; ring
      rw [hdot_rem]
      nlinarith
    · apply dist_ge_of_x_sep_pt
      have htn : (t₁ : ℕ) ≠ (t₂ : ℕ) := fun h => hne (congrArg Sum.inr (Fin.ext h))
      change 1 ≤ |(-2 - 2 * (t₁ : ℝ)) - (-2 - 2 * (t₂ : ℝ))|
      rcases lt_or_gt_of_ne htn with hlt | hgt
      · have : (t₁ : ℝ) + 1 ≤ (t₂ : ℝ) := by exact_mod_cast hlt
        rw [abs_of_pos (by linarith)]; linarith
      · have : (t₂ : ℝ) + 1 ≤ (t₁ : ℝ) := by exact_mod_cast hgt
        rw [abs_of_neg (by linarith)]; linarith
  have hinj : Function.Injective pt := by
    intro a b hab
    by_contra hne
    have h := hdist a b hne
    rw [hab, dist_self] at h
    linarith
  let X : Finset Plane := Finset.univ.image pt
  have hXcard : X.card = n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    omega
  have hXpw : (X : Set Plane).Pairwise (fun x y => 1 ≤ dist x y) := by
    intro x hx y hy hxy
    simp only [Finset.mem_coe, X, Finset.mem_image, Finset.mem_univ, true_and] at hx hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact hdist a b (fun h => hxy (congrArg pt h))
  have hgle := g_le X hXpw
  rw [hXcard] at hgle
  refine le_trans hgle ?_
  refine csSup_le ⟨0, ∅, by simp [SimpleGraph.isNIndepSet_iff]⟩ ?_
  rintro k ⟨s, hs⟩
  rw [← hs.2]
  let idx : Finset ((Fin q × Fin 16) ⊕ Fin r) := Finset.univ.filter (fun a =>
    (⟨pt a, Finset.mem_image_of_mem _ (Finset.mem_univ a)⟩ : (X : Set Plane)) ∈ s)
  have hscard : s.card = idx.card := by
    refine Finset.card_bij (fun x _ => Classical.choose (Finset.mem_image.mp x.2)) ?_ ?_ ?_
    · intro x hx
      have hspec := Classical.choose_spec (Finset.mem_image.mp x.2)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have heq : (⟨pt (Classical.choose (Finset.mem_image.mp x.2)),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : (X : Set Plane)) = x := Subtype.ext hspec.2
      rw [heq]; exact hx
    · intro x₁ _ x₂ _ heq
      have h1 := (Classical.choose_spec (Finset.mem_image.mp x₁.2)).2
      have h2 := (Classical.choose_spec (Finset.mem_image.mp x₂.2)).2
      exact Subtype.ext (by rw [← h1, heq, h2])
    · intro a ha
      have hmem := (Finset.mem_filter.mp ha).2
      have haX : pt a ∈ X := Finset.mem_image_of_mem pt (Finset.mem_univ a)
      refine ⟨⟨pt a, haX⟩, hmem, ?_⟩
      exact hinj (Classical.choose_spec (Finset.mem_image.mp haX)).2
  rw [hscard]
  let blk (b : Fin q) : Finset (Fin 16) := Finset.univ.filter (fun i => Sum.inl (b, i) ∈ idx)
  let rem : Finset (Fin r) := Finset.univ.filter (fun t => Sum.inr t ∈ idx)
  have hblk_ind : ∀ b : Fin q, ∀ i ∈ blk b, ∀ j ∈ blk b,
      b16DistSqCoeff (b16Coord i) (b16Coord j) ≠ (ptD * ptD, 0) := by
    intro b i hi j hj hc
    have hi' := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).2).2
    have hj' := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).2).2
    have hdist1 : dist (pt (Sum.inl (b, i))) (pt (Sum.inl (b, j))) = 1 := by
      simp only [pt, b16Glide_iter_dist]
      exact b16_dist_eq_one_of_coeff hc
    have hne : (⟨pt (Sum.inl (b, i)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : (X : Set Plane)) ≠
        ⟨pt (Sum.inl (b, j)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := by
      intro heq
      have hpt : pt (Sum.inl (b, i)) = pt (Sum.inl (b, j)) := congrArg Subtype.val heq
      rw [hpt, dist_self] at hdist1; linarith
    exact hs.1 hi' hj' hne hdist1
  have hif_excl : ∀ (b : ℕ) (hb : b + 1 < q) (u v : Fin 16),
      b16DistSqCoeff (b16Coord u) (b16Coord1 v) = (ptD * ptD, 0) →
      u ∈ blk ⟨b, by omega⟩ → v ∉ blk ⟨b + 1, hb⟩ := by
    intro b hb u v hc hu hv
    have hu' := (Finset.mem_filter.mp (Finset.mem_filter.mp hu).2).2
    have hv' := (Finset.mem_filter.mp (Finset.mem_filter.mp hv).2).2
    have hdist1 : dist (pt (Sum.inl (⟨b, by omega⟩, u))) (pt (Sum.inl (⟨b + 1, hb⟩, v))) = 1 := by
      simp only [pt]
      rw [Function.iterate_add_apply, b16Glide_iter_dist, Function.iterate_one, b16Glide_b16Pt]
      exact b16_dist_eq_one_of_coeff hc
    have hne : (⟨pt (Sum.inl (⟨b, by omega⟩, u)),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ : (X : Set Plane)) ≠
        ⟨pt (Sum.inl (⟨b + 1, hb⟩, v)), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩ := by
      intro heq
      have hpt : pt (Sum.inl (⟨b, by omega⟩, u)) = pt (Sum.inl (⟨b + 1, hb⟩, v)) :=
        congrArg Subtype.val heq
      rw [hpt, dist_self] at hdist1; linarith
    exact hs.1 hu' hv' hne hdist1
  -- Telescope via the 1-bit potential along the `q` blocks
  let aNat (m : ℕ) : ℕ := if hm : m < q then (blk ⟨m, hm⟩).card else 0
  let ψNat (m : ℕ) : ℕ := if hm : m < q then b16Psi (blk ⟨m, hm⟩) else 0
  have hsum_blk : (∑ b : Fin q, (blk b).card) ≤ 5 * q + 1 := by
    have hsum_eq : (∑ b : Fin q, (blk b).card) = ∑ m ∈ Finset.range q, aNat m := by
      rw [← Fin.sum_univ_eq_sum_range aNat q]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp [aNat, b.isLt]
    rw [hsum_eq]
    refine telescope_potential q aNat ψNat ?_ ?_ ?_
    · intro m hm
      simp only [aNat, ψNat, dite_eq_left hm]
      exact b16_indep_le_five_add_psi (blk ⟨m, hm⟩) (hblk_ind ⟨m, hm⟩)
    · intro m hm
      simp only [aNat, ψNat, dite_eq_left (show m < q by omega), dite_eq_left hm]
      by_cases hboth : (9 : Fin 16) ∈ blk ⟨m, by omega⟩ ∧ (15 : Fin 16) ∈ blk ⟨m, by omega⟩
      · have hpsi1 : b16Psi (blk ⟨m, by omega⟩) = 1 := ite_eq_left hboth
        rw [hpsi1]
        have h0 : (0 : Fin 16) ∉ blk ⟨m + 1, hm⟩ := hif_excl m hm 9 0 (by decide) hboth.1
        have h3 : (3 : Fin 16) ∉ blk ⟨m + 1, hm⟩ := hif_excl m hm 9 3 (by decide) hboth.1
        have h2 : (2 : Fin 16) ∉ blk ⟨m + 1, hm⟩ := hif_excl m hm 15 2 (by decide) hboth.2
        have h6 : (6 : Fin 16) ∉ blk ⟨m + 1, hm⟩ := hif_excl m hm 15 6 (by decide) hboth.2
        have hle4 := b16_indep_le_four_of_blocked (blk ⟨m + 1, hm⟩) (hblk_ind ⟨m + 1, hm⟩) h0 h2 h3 h6
        omega
      · have hpsi0 : b16Psi (blk ⟨m, by omega⟩) = 0 := ite_eq_right hboth
        rw [hpsi0, add_zero]
        exact b16_indep_le_five_add_psi (blk ⟨m + 1, hm⟩) (hblk_ind ⟨m + 1, hm⟩)
    · intro m hm
      simp only [ψNat, dite_eq_left hm, b16Psi]
      split_ifs <;> omega
  have hrem_le : rem.card ≤ r := by
    calc rem.card ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_le_univ _
      _ = r := Finset.card_fin r
  let U : Finset ((Fin q × Fin 16) ⊕ Fin r) :=
    (Finset.univ.biUnion (fun b : Fin q => (blk b).image (fun i => Sum.inl (b, i)))) ∪
    (rem.image Sum.inr)
  have hsub : idx ⊆ U := by
    rintro (⟨b, i⟩ | t) hmem
    · apply Finset.mem_union_left
      exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
        Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hmem⟩, rfl⟩⟩
    · apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, hmem⟩, rfl⟩
  calc idx.card ≤ U.card := Finset.card_le_card hsub
    _ ≤ (Finset.univ.biUnion (fun b : Fin q => (blk b).image (fun i => Sum.inl (b, i)))).card +
        (rem.image Sum.inr).card := Finset.card_union_le _ _
    _ ≤ (∑ b : Fin q, ((blk b).image (fun i => Sum.inl (b, i))).card) + rem.card := by
        gcongr
        · exact Finset.card_biUnion_le
        · exact Finset.card_image_le
    _ ≤ (∑ b : Fin q, (blk b).card) + r := by
        gcongr with b
        exact Finset.card_image_le
    _ ≤ (5 * q + 1) + r := by omega

/-- **Eventually form of Pach–Tóth (1996):**
for every `ε > 0`, eventually `(g n : ℝ) ≤ (5 / 16 + ε) * n`. -/
theorem pach_toth_eventually (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ (5 / 16 + ε) * n := by
  obtain ⟨N, hN⟩ := exists_nat_gt (17 / ε)
  refine Filter.eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
  have hle := pach_toth_exact n
  have hmod : n % 16 < 16 := Nat.mod_lt n (by omega)
  have hdiv : 16 * (n / 16) ≤ n := Nat.mul_div_le n 16
  have hle_r : (g n : ℝ) ≤ 5 * ((n / 16 : ℕ) : ℝ) + 1 + ((n % 16 : ℕ) : ℝ) := by
    exact_mod_cast hle
  have hdiv_r : 16 * ((n / 16 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hdiv
  have hmod_r : ((n % 16 : ℕ) : ℝ) < 16 := by exact_mod_cast hmod
  have hn_r : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h17 : 17 < ε * (n : ℝ) := by
    have h1 : 17 / ε < (n : ℝ) := lt_of_lt_of_le hN hn_r
    linarith [(div_lt_iff₀ hε).mp h1]
  linarith

/-- **Pach–Tóth (1996) Theorem** (exact statement matching DeepMind `FormalConjectures/ErdosProblems/1066.lean`):
for every `ε > 0`, frequently `(g n : ℝ) ≤ (5 / 16 + ε) * n`. -/
theorem pach_toth (ε : ℝ) (hε : 0 < ε) :
    ∃ᶠ n : ℕ in atTop, (g n : ℝ) ≤ (5 / 16 + ε) * n :=
  (pach_toth_eventually ε hε).frequently

end Erdos1066
