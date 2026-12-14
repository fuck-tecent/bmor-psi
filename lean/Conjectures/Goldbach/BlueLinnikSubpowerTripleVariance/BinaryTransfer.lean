import Mathlib
import Conjectures.Goldbach.BlueLinnikSubpowerTripleVariance.BinaryReduction

/- PressureDefs -/
section

/-! Shared definitions for the pressure bound of nonstationary binary powers
(round29 `pressure.md`, equation (1)).  `GBLin.ph` is from `Parseval.lean`.

* `bq h k` is the coefficient of `r ^ k` in the phase-free Fourier coefficient `b_h(r)`
  of the degree-9 Taylor majorant `∑_{k<10} (r cos)^k/k! + 4 r^10/10!`.
* `Mm r i j = b_{2i-j}(r) + [j>0] b_{2i+j}(r)` is the folded transfer matrix.
* `MatrixBound` is the finite matrix inequality (2), with `lam r ≤ exp (2κ r²)`.
* `E c` is the trigonometric polynomial with coefficients `c` on frequencies `-9..9`,
  `T β c` is the transfer (multiply by `E β`, then average over the two half-preimages),
  and `chain β c n` iterates `T (β 1)`, ..., `T (β n)` starting from `c`. -/

namespace GBLin.Pressure

open Finset

def bq (h : ℤ) (k : ℕ) : ℚ :=
  if k < 10 then
    ∑ m ∈ range (k + 1),
      if 2 * (m : ℤ) - k = h then (k.choose m : ℚ) / (2 ^ k * (k.factorial : ℚ)) else 0
  else if k = 10 ∧ h = 0 then 4 / ((10 : ℕ).factorial : ℚ) else 0

noncomputable def bR (h : ℤ) (r : ℝ) : ℝ :=
  ∑ k ∈ range 11, (bq h k : ℝ) * r ^ k

noncomputable def Mm (r : ℝ) (i j : ℕ) : ℝ :=
  bR (2 * (i : ℤ) - j) r + if 0 < j then bR (2 * (i : ℤ) + j) r else 0

def Wq : ℕ → ℚ
  | 0 => 1
  | 1 => 36 / 5
  | 2 => 198
  | 3 => 10500
  | 4 => 1620000
  | 5 => 270000000
  | 6 => 49000000000
  | 7 => 11025000000000
  | 8 => 2480625000000000
  | 9 => 558140625000000000
  | _ => 0

noncomputable def lam (r : ℝ) : ℝ :=
  ∑ k ∈ range 9, (2 * (941 / 2500 : ℝ) * r ^ 2) ^ k / (k.factorial : ℝ)

/-- The finite matrix inequality `M(r)ᵀ W M(r) ≤ lam r • W` on `[0, 4/3]`. -/
def MatrixBound : Prop :=
  ∀ r : ℝ, 0 ≤ r → r ≤ 4 / 3 → ∀ v : ℕ → ℝ,
    ∑ i ∈ range 10, (Wq i : ℝ) * (∑ j ∈ range 10, Mm r i j * v j) ^ 2 ≤
      lam r * ∑ i ∈ range 10, (Wq i : ℝ) * v i ^ 2

/-- Degree-9 Taylor majorant of `exp (Re (s * ph x))`. -/
noncomputable def TB (s : ℂ) (x : ℝ) : ℝ :=
  ∑ k ∈ range 10, (s * GBLin.ph x).re ^ k / (k.factorial : ℝ) +
    4 * ‖s‖ ^ 10 / ((10 : ℕ).factorial : ℝ)

/-- Trigonometric polynomial with frequencies in `[-9, 9]`. -/
noncomputable def E (c : ℤ → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ Icc (-9 : ℤ) 9, c i * GBLin.ph ((i : ℝ) * t)

/-- Transfer: coefficients of `u ↦ (E c (u/2) E β (u/2) + E c ((u+1)/2) E β ((u+1)/2)) / 2`. -/
noncomputable def T (β c : ℤ → ℂ) (m : ℤ) : ℂ :=
  ∑ i ∈ Icc (-9 : ℤ) 9, c i * (if -9 ≤ 2 * m - i ∧ 2 * m - i ≤ 9 then β (2 * m - i) else 0)

noncomputable def chain (β : ℕ → ℤ → ℂ) (c : ℤ → ℂ) : ℕ → ℤ → ℂ
  | 0 => c
  | n + 1 => T (β (n + 1)) (chain β c n)

noncomputable def d0 : ℤ → ℂ := fun i => if i = 0 then 1 else 0

theorem Wq_zero : Wq 0 = 1 := rfl

theorem Wq_nonneg (i : ℕ) : 0 ≤ Wq i := by
  unfold Wq
  split <;> norm_num

end GBLin.Pressure

end

/- PressureComp -/
section

/-! Computable data and kernel-friendly integer algorithms for the finite matrix
certificate (2) of round29 `pressure.md` (adapted from `pressure.py`).

Polynomials are little-endian integer coefficient lists, evaluated by `ev`.
`Qint i j` is a positive integer multiple of the `(i,j)` entry of
`lam r • W - M(r)ᵀ W M(r)`; `Qt` divides row and column `0` by `r`.
On `r = (a + d t) / 6`, `t ∈ [0,1]`, `hcomp` and `bern` give coefficient matrices
in the basis `t^k (1-t)^(20-k)`; `bpsd` is a fraction-free (Bareiss) elimination
check with exact divisibility tests. -/

namespace GBLin.Pressure

/-- Evaluation of a little-endian integer coefficient list. -/
noncomputable def ev : List ℤ → ℝ → ℝ
  | [], _ => 0
  | a :: p, x => (a : ℝ) + x * ev p x

def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => (a + b) :: padd p q

def psmul (c : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: p => c * a :: psmul c p

def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | _ :: _, [] => []
  | a :: p, b :: q => if a = 0 then 0 :: pmul p (b :: q) else padd (psmul a (b :: q)) (0 :: pmul p (b :: q))

/-- `hcomp e a d N p = ∑ₖ pₖ (a + d X)^k e^(N-k)`. -/
def hcomp (e a d : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | N, c :: p => padd [c * e ^ N] (pmul [a, d] (hcomp e a d (N - 1) p))

/-- Pascal rows. -/
def pas : ℕ → List ℕ
  | 0 => [1]
  | n + 1 => List.zipWith (· + ·) (0 :: pas n) (pas n ++ [0])

/-- Coefficients in the basis `t^k (1-t)^(N-k)`: `∑_{l ≤ k} C(N-l, k-l) p_l`. -/
def bern (N : ℕ) (p : List ℤ) : List ℤ :=
  (List.range (N + 1)).map (fun k =>
    ((List.range (k + 1)).map (fun l => (((pas (N - l)).getD (k - l) 0 : ℕ) : ℤ) * p.getD l 0)).sum)

/-- Matrix entry with zero default. -/
def mat (H : List (List ℤ)) (i j : ℕ) : ℤ := (H.getD i []).getD j 0

def symOK (n : ℕ) (H : List (List ℤ)) : Bool :=
  (List.range n).all (fun i => (List.range n).all (fun j => mat H i j == mat H j i))

/-- One Bareiss step: the `n × n` matrix `(a H_{i+1,j+1} - H_{i+1,0} H_{0,j+1}) / p`. -/
def bstep (n : ℕ) (p : ℤ) (H : List (List ℤ)) : List (List ℤ) :=
  (List.range n).map (fun i => (List.range n).map (fun j =>
    (mat H 0 0 * mat H (i + 1) (j + 1) - mat H (i + 1) 0 * mat H 0 (j + 1)) / p))

def bexact (n : ℕ) (p : ℤ) (H : List (List ℤ)) : Bool :=
  (List.range n).all (fun i => (List.range n).all (fun j =>
    (mat H 0 0 * mat H (i + 1) (j + 1) - mat H (i + 1) 0 * mat H 0 (j + 1)) % p == 0))

/-- Positive definiteness test of an `n × n` integer matrix, previous pivot `p`. -/
def bpsd : ℕ → ℤ → List (List ℤ) → Bool
  | 0, _, _ => true
  | n + 1, p, H => decide (0 < mat H 0 0) && bexact n p H && bpsd n (mat H 0 0) (bstep n p H)

def bnumL : List (List ℤ) := [
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2880, 0, 90, 0],
  [0, 0, 0, 0, 0, 0, 40320, 0, 1440, 0, 0],
  [0, 0, 0, 0, 0, 483840, 0, 20160, 0, 360, 0],
  [0, 0, 0, 0, 4838400, 0, 241920, 0, 5040, 0, 0],
  [0, 0, 0, 38707200, 0, 2419200, 0, 60480, 0, 840, 0],
  [0, 0, 232243200, 0, 19353600, 0, 604800, 0, 10080, 0, 0],
  [0, 928972800, 0, 116121600, 0, 4838400, 0, 100800, 0, 1260, 0],
  [1857945600, 0, 464486400, 0, 29030400, 0, 806400, 0, 12600, 0, 2048],
  [0, 928972800, 0, 116121600, 0, 4838400, 0, 100800, 0, 1260, 0],
  [0, 0, 232243200, 0, 19353600, 0, 604800, 0, 10080, 0, 0],
  [0, 0, 0, 38707200, 0, 2419200, 0, 60480, 0, 840, 0],
  [0, 0, 0, 0, 4838400, 0, 241920, 0, 5040, 0, 0],
  [0, 0, 0, 0, 0, 483840, 0, 20160, 0, 360, 0],
  [0, 0, 0, 0, 0, 0, 40320, 0, 1440, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2880, 0, 90, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 180, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
def lintL : List ℤ := [240325927734375000000000000000, 0, 180917358398437500000000000000, 0, 68097293701171875000000000000, 0, 17087880899414062500000000000, 0, 3215939185269726562500000000, 0, 484191803734210031250000000, 0, 60749931641852218587500000, 0, 6533221219998050021810000, 0, 614776116801816507052321]

/-- `5 * Wq i`. -/
def Wint : List ℤ := [5, 36, 990, 52500, 8100000, 1350000000, 245000000000,
  55125000000000, 12403125000000000, 2790703125000000000]

/-- `2^9 * 10!`, the common denominator of `bq`. -/
def Db : ℤ := 1857945600

/-- `1250^8 * 8!`, the common denominator of `lam`. -/
def Dl : ℤ := 240325927734375000000000000000

/-- Row `h` of `bnumL`, i.e. `Db * bq h k` for `k ≤ 10`, valid for `-9 ≤ h ≤ 27`. -/
def brow (h : ℤ) : List ℤ := bnumL.getD (h + 9).toNat []

/-- `Db * Mm r i j` as a polynomial in `r`. -/
def Mint (i j : ℕ) : List ℤ :=
  padd (brow (2 * (i : ℤ) - j)) (if 0 < j then brow (2 * (i : ℤ) + j) else [])

/-- `5 Db² Dl (lam r W_i δ_ij - ∑_h W_h M_hi M_hj)` as a polynomial in `r`. -/
def Qint (i j : ℕ) : List ℤ :=
  padd (if i = j then psmul (Db * Db * Wint.getD i 0) lintL else [])
    (psmul (-Dl) ((List.range 10).foldr
      (fun h acc => padd (psmul (Wint.getD h 0) (pmul (Mint h i) (Mint h j))) acc) []))

def offs (i j : ℕ) : ℕ := (if i = 0 then 1 else 0) + (if j = 0 then 1 else 0)

def Qt (i j : ℕ) : List ℤ := (Qint i j).drop (offs i j)

/-- Global shape checks: dropped coefficients vanish and degrees are at most 20. -/
def globalOK : Bool :=
  (List.range 10).all (fun i => (List.range 10).all (fun j =>
    ((Qint i j).take (offs i j)).all (fun x => x == 0) && decide ((Qt i j).length ≤ 21)))

def cpoly (a d : ℤ) (i j : ℕ) : List ℤ := hcomp 6 a d 20 (Qt i j)

def cmat (a d : ℤ) : List (List (List ℤ)) :=
  (List.range 10).map (fun i => (List.range 10).map (fun j => bern 20 (cpoly a d i j)))

def kmat (B : List (List (List ℤ))) (k : ℕ) : List (List ℤ) :=
  B.map (fun row => row.map (fun p => p.getD k 0))

/-- Certificate on `r ∈ [a/6, (a+d)/6]`. -/
def intervalOK (a d : ℤ) : Bool :=
  (List.range 10).all (fun i => (List.range 10).all (fun j => decide ((cpoly a d i j).length ≤ 21))) &&
  (List.range 21).all (fun k => symOK 10 (kmat (cmat a d) k) && bpsd 10 1 (kmat (cmat a d) k))

end GBLin.Pressure

end

/- PressureKernel -/
section

/-! Kernel evaluation of the finite certificate of `PressureComp`
(round29 `pressure.py` run with `.3764`, reorganized for integer arithmetic:
the subintervals `[0,2/3]`, `[2/3,1]`, `[1,7/6]`, `[7/6,4/3]` of `r`). -/

namespace GBLin.Pressure

theorem globalOK_eq : globalOK = true := by decide +kernel

theorem intervalOK_0 : intervalOK 0 4 = true := by decide +kernel

theorem intervalOK_4 : intervalOK 4 2 = true := by decide +kernel

theorem intervalOK_6 : intervalOK 6 1 = true := by decide +kernel

theorem intervalOK_7 : intervalOK 7 1 = true := by decide +kernel

end GBLin.Pressure

end
