import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

-- Plasma AI, erdos-1017, cf0e7c8e. Apache-2.0. Modified for P1017. See P1017.lean.

-- MiddleE2LargeUniversalFixedPoint
section
namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint
def S : ℤ := 1073741824000
theorem S_pos : (0 : ℤ) < S := by decide
theorem S_posR : (0 : ℝ) < (S : ℝ) := by exact_mod_cast S_pos
structure FI where
  lo : ℤ
  hi : ℤ
def SMem (x : ℝ) (a : FI) : Prop := (a.lo : ℝ) ≤ x * S ∧ x * S ≤ (a.hi : ℝ)
def fl (n d : ℤ) : ℤ := n / d
def ce (n d : ℤ) : ℤ := -((-n) / d)
theorem fl_le {n d : ℤ} (hd : 0 < d) : ((fl n d : ℤ) : ℝ) ≤ (n : ℝ) / d := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ hd']
  exact_mod_cast Int.ediv_mul_le n hd.ne'
theorem le_ce {n d : ℤ} (hd : 0 < d) : (n : ℝ) / d ≤ ((ce n d : ℤ) : ℝ) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  rw [div_le_iff₀ hd']
  have h := Int.ediv_mul_le (-n) hd.ne'
  have h' : ((-n / d * d : ℤ) : ℝ) ≤ ((-n : ℤ) : ℝ) := by exact_mod_cast h
  unfold ce
  push_cast at h' ⊢
  linarith
theorem SMem.of_eq {x y : ℝ} {a : FI} (h : SMem x a) (e : x = y) : SMem y a := e ▸ h
theorem SMem.le {x : ℝ} {a : FI} (h : SMem x a) : a.lo ≤ a.hi := by
  have : (a.lo : ℝ) ≤ a.hi := h.1.trans h.2
  exact_mod_cast this
theorem SMem.neg_of_hi {x : ℝ} {a : FI} (h : SMem x a) (hc : a.hi < 0) : x < 0 := by
  have h1 : (a.hi : ℝ) < 0 := by exact_mod_cast hc
  have : x * S < 0 := h.2.trans_lt h1
  exact neg_of_mul_neg_left this S_posR.le
theorem SMem.pos_of_lo {x : ℝ} {a : FI} (h : SMem x a) (hc : 0 < a.lo) : 0 < x := by
  have h1 : (0 : ℝ) < a.lo := by exact_mod_cast hc
  have : 0 < x * S := h1.trans_le h.1
  exact pos_of_mul_pos_left this S_posR.le
theorem SMem.nonpos_of_hi {x : ℝ} {a : FI} (h : SMem x a) (hc : a.hi ≤ 0) : x ≤ 0 := by
  have h1 : (a.hi : ℝ) ≤ 0 := by exact_mod_cast hc
  have : x * S ≤ 0 := h.2.trans h1
  nlinarith [S_posR]
theorem SMem.hi_nonneg {x : ℝ} {a : FI} (h : SMem x a) (hx : 0 ≤ x) : (0 : ℝ) ≤ a.hi :=
  (mul_nonneg hx S_posR.le).trans h.2
def fpt (Q : ℤ) : FI := ⟨Q, Q⟩
def fint (k : ℤ) : FI := ⟨k * S, k * S⟩
def frat (p d : ℤ) : FI := ⟨fl (p * S) d, ce (p * S) d⟩
def fadd (a b : FI) : FI := ⟨a.lo + b.lo, a.hi + b.hi⟩
def fsub (a b : FI) : FI := ⟨a.lo - b.hi, a.hi - b.lo⟩
def fnsmul (n : ℕ) (a : FI) : FI := ⟨n * a.lo, n * a.hi⟩
def fdivn (a : FI) (n : ℕ) : FI := ⟨fl a.lo n, ce a.hi n⟩
def fmin (a b : FI) : FI := ⟨min a.lo b.lo, min a.hi b.hi⟩
def fmax (a b : FI) : FI := ⟨max a.lo b.lo, max a.hi b.hi⟩
def fmul (a b : FI) : FI :=
  ⟨fl (min (min (a.lo * b.lo) (a.lo * b.hi)) (min (a.hi * b.lo) (a.hi * b.hi))) S,
    ce (max (max (a.lo * b.lo) (a.lo * b.hi)) (max (a.hi * b.lo) (a.hi * b.hi))) S⟩
def fsq (a : FI) : FI :=
  if 0 ≤ a.lo then ⟨fl (a.lo * a.lo) S, ce (a.hi * a.hi) S⟩
  else if a.hi ≤ 0 then ⟨fl (a.hi * a.hi) S, ce (a.lo * a.lo) S⟩
  else ⟨0, ce (max (a.lo * a.lo) (a.hi * a.hi)) S⟩
def frecip (a : FI) : FI := ⟨fl (S * S) a.hi, ce (S * S) a.lo⟩
def fdiv (a b : FI) : FI := fmul a (frecip b)
def isqrtAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, x => x
  | k + 1, n, x =>
    let y := Nat.div (Nat.add x (Nat.div n x)) 2
    cond (Nat.ble x y) x (isqrtAux k n y)
def isqrt (n : ℕ) : ℕ := isqrtAux 64 n (Nat.pow 2 48)
def fsqrt (a : FI) : FI :=
  let l : ℤ := isqrt (a.lo * S).toNat
  let h : ℤ := isqrt (a.hi * S).toNat + 1
  ⟨if 0 ≤ l ∧ l * l ≤ a.lo * S then l else 0,
    if 0 ≤ h ∧ a.hi * S ≤ h * h then h else max S a.hi⟩
theorem mem_fpt (Q : ℤ) : SMem ((Q : ℝ) / S) (fpt Q) := by
  have := S_posR.ne'
  unfold SMem fpt
  dsimp only
  rw [div_mul_cancel₀ _ this]
  exact ⟨le_rfl, le_rfl⟩
theorem mem_fint (k : ℤ) : SMem (k : ℝ) (fint k) := by
  unfold SMem fint
  push_cast
  exact ⟨le_rfl, le_rfl⟩
theorem mem_frat (p d : ℤ) (hd : 0 < d) : SMem ((p : ℝ) / d) (frat p d) := by
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have e : (p : ℝ) / d * S = ((p * S : ℤ) : ℝ) / d := by push_cast; ring
  unfold SMem frat
  dsimp only
  rw [e]
  exact ⟨fl_le hd, le_ce hd⟩
theorem mem_fadd {x y : ℝ} {a b : FI} (hx : SMem x a) (hy : SMem y b) :
    SMem (x + y) (fadd a b) := by
  unfold SMem fadd at *
  push_cast
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
theorem mem_fsub {x y : ℝ} {a b : FI} (hx : SMem x a) (hy : SMem y b) :
    SMem (x - y) (fsub a b) := by
  unfold SMem fsub at *
  push_cast
  constructor <;> nlinarith [hx.1, hx.2, hy.1, hy.2]
theorem mem_fnsmul (n : ℕ) {x : ℝ} {a : FI} (hx : SMem x a) :
    SMem ((n : ℝ) * x) (fnsmul n a) := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  unfold SMem fnsmul at *
  push_cast
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hx.1 hn]
  · nlinarith [mul_le_mul_of_nonneg_left hx.2 hn]
theorem mem_fdivn {x : ℝ} {a : FI} (n : ℕ) (hn : 0 < n) (hx : SMem x a) :
    SMem (x / n) (fdivn a n) := by
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have e : x / n * S = x * S / ((n : ℤ) : ℝ) := by push_cast; ring
  unfold SMem fdivn
  dsimp only
  rw [e]
  constructor
  · exact (fl_le hn').trans (div_le_div_of_nonneg_right hx.1 hnR.le)
  · exact (div_le_div_of_nonneg_right hx.2 hnR.le).trans (le_ce hn')
theorem mem_fmin {x y : ℝ} {a b : FI} (hx : SMem x a) (hy : SMem y b) :
    SMem (min x y) (fmin a b) := by
  unfold SMem fmin at *
  push_cast
  rw [min_mul_of_nonneg _ _ S_posR.le]
  exact ⟨min_le_min hx.1 hy.1, min_le_min hx.2 hy.2⟩
theorem mem_fmax {x y : ℝ} {a b : FI} (hx : SMem x a) (hy : SMem y b) :
    SMem (max x y) (fmax a b) := by
  unfold SMem fmax at *
  push_cast
  rw [max_mul_of_nonneg _ _ S_posR.le]
  exact ⟨max_le_max hx.1 hy.1, max_le_max hx.2 hy.2⟩
theorem corner_bounds {X Y a1 a2 b1 b2 : ℝ} (hx1 : a1 ≤ X) (hx2 : X ≤ a2)
    (hy1 : b1 ≤ Y) (hy2 : Y ≤ b2) :
    min (min (a1 * b1) (a1 * b2)) (min (a2 * b1) (a2 * b2)) ≤ X * Y ∧
      X * Y ≤ max (max (a1 * b1) (a1 * b2)) (max (a2 * b1) (a2 * b2)) := by
  constructor
  · rcases le_total 0 Y with hy0 | hy0
    · have h1 : a1 * Y ≤ X * Y := mul_le_mul_of_nonneg_right hx1 hy0
      rcases le_total 0 a1 with ha0 | ha0
      · have h2 : a1 * b1 ≤ a1 * Y := mul_le_mul_of_nonneg_left hy1 ha0
        exact (min_le_left _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : a1 * b2 ≤ a1 * Y := mul_le_mul_of_nonpos_left hy2 ha0
        exact (min_le_left _ _).trans ((min_le_right _ _).trans (h2.trans h1))
    · have h1 : a2 * Y ≤ X * Y := mul_le_mul_of_nonpos_right hx2 hy0
      rcases le_total 0 a2 with ha0 | ha0
      · have h2 : a2 * b1 ≤ a2 * Y := mul_le_mul_of_nonneg_left hy1 ha0
        exact (min_le_right _ _).trans ((min_le_left _ _).trans (h2.trans h1))
      · have h2 : a2 * b2 ≤ a2 * Y := mul_le_mul_of_nonpos_left hy2 ha0
        exact (min_le_right _ _).trans ((min_le_right _ _).trans (h2.trans h1))
  · rcases le_total 0 Y with hy0 | hy0
    · have h1 : X * Y ≤ a2 * Y := mul_le_mul_of_nonneg_right hx2 hy0
      rcases le_total 0 a2 with ha0 | ha0
      · have h2 : a2 * Y ≤ a2 * b2 := mul_le_mul_of_nonneg_left hy2 ha0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_right _ _))
      · have h2 : a2 * Y ≤ a2 * b1 := mul_le_mul_of_nonpos_left hy1 ha0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_right _ _))
    · have h1 : X * Y ≤ a1 * Y := mul_le_mul_of_nonpos_right hx1 hy0
      rcases le_total 0 a1 with ha0 | ha0
      · have h2 : a1 * Y ≤ a1 * b2 := mul_le_mul_of_nonneg_left hy2 ha0
        exact (h1.trans h2).trans ((le_max_right _ _).trans (le_max_left _ _))
      · have h2 : a1 * Y ≤ a1 * b1 := mul_le_mul_of_nonpos_left hy1 ha0
        exact (h1.trans h2).trans ((le_max_left _ _).trans (le_max_left _ _))
theorem mem_fmul {x y : ℝ} {a b : FI} (hx : SMem x a) (hy : SMem y b) :
    SMem (x * y) (fmul a b) := by
  have hS := S_posR
  obtain ⟨c1, c2⟩ := corner_bounds hx.1 hx.2 hy.1 hy.2
  have e : x * y * S = (x * S) * (y * S) / S := by field_simp
  unfold SMem fmul
  dsimp only
  rw [e]
  constructor
  · refine (fl_le S_pos).trans (div_le_div_of_nonneg_right ?_ hS.le)
    push_cast
    exact c1
  · refine (div_le_div_of_nonneg_right ?_ hS.le).trans (le_ce S_pos)
    push_cast
    exact c2
theorem mem_fsq {x : ℝ} {a : FI} (hx : SMem x a) : SMem (x ^ 2) (fsq a) := by
  have hS := S_posR
  obtain ⟨h1, h2⟩ := hx
  have e : x ^ 2 * S = (x * S) * (x * S) / S := by field_simp
  unfold SMem fsq
  rw [e]
  split_ifs with g1 g2
  · have g1' : (0 : ℝ) ≤ a.lo := by exact_mod_cast g1
    constructor
    · refine (fl_le S_pos).trans (div_le_div_of_nonneg_right ?_ hS.le)
      push_cast
      nlinarith
    · refine (div_le_div_of_nonneg_right ?_ hS.le).trans (le_ce S_pos)
      push_cast
      nlinarith
  · have g2' : (a.hi : ℝ) ≤ 0 := by exact_mod_cast g2
    constructor
    · refine (fl_le S_pos).trans (div_le_div_of_nonneg_right ?_ hS.le)
      push_cast
      nlinarith
    · refine (div_le_div_of_nonneg_right ?_ hS.le).trans (le_ce S_pos)
      push_cast
      nlinarith
  · constructor
    · push_cast
      exact div_nonneg (mul_self_nonneg _) hS.le
    · refine (div_le_div_of_nonneg_right ?_ hS.le).trans (le_ce S_pos)
      push_cast
      rcases le_total 0 (x * S) with h0 | h0
      · exact le_trans (by nlinarith) (le_max_right _ _)
      · exact le_trans (by nlinarith) (le_max_left _ _)
theorem mem_frecip {y : ℝ} {b : FI} (hy : SMem y b) (hb : 0 < b.lo) :
    SMem (1 / y) (frecip b) := by
  have hS := S_posR
  have hb' : (0 : ℝ) < b.lo := by exact_mod_cast hb
  have hY : 0 < y * S := hb'.trans_le hy.1
  have hbh : (0 : ℤ) < b.hi := by
    have : (0 : ℝ) < b.hi := hY.trans_le hy.2
    exact_mod_cast this
  have e : 1 / y * S = ((S * S : ℤ) : ℝ) / (y * S) := by
    have : y ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hY; exact lt_irrefl _ hY
    push_cast
    field_simp
  unfold SMem frecip
  dsimp only
  rw [e]
  have hSS : (0 : ℝ) ≤ ((S * S : ℤ) : ℝ) := by push_cast; positivity
  constructor
  · exact (fl_le hbh).trans (div_le_div_of_nonneg_left hSS hY hy.2)
  · exact (div_le_div_of_nonneg_left hSS hb' hy.1).trans (le_ce hb)
theorem mem_fdiv {x y : ℝ} {a b : FI} (hx : SMem x a) (hy : SMem y b) (hb : 0 < b.lo) :
    SMem (x / y) (fdiv a b) := by
  rw [div_eq_mul_one_div]
  exact mem_fmul hx (mem_frecip hy hb)
theorem mem_fsqrt {x : ℝ} {a : FI} (hx : SMem x a) : SMem (Real.sqrt x) (fsqrt a) := by
  have hS := S_posR
  obtain ⟨h1, h2⟩ := hx
  have e : Real.sqrt x * S = Real.sqrt (x * S * S) := by
    rw [mul_assoc, Real.sqrt_mul' _ (mul_self_nonneg _), Real.sqrt_mul_self hS.le]
  unfold SMem fsqrt
  dsimp only
  rw [e]
  constructor
  · split_ifs with g
    · obtain ⟨g0, gsq⟩ := g
      set l : ℤ := (isqrt (a.lo * S).toNat : ℤ)
      have g0' : (0 : ℝ) ≤ l := by exact_mod_cast g0
      have gsq' : (l : ℝ) * l ≤ a.lo * S := by exact_mod_cast gsq
      rw [← Real.sqrt_mul_self g0']
      exact Real.sqrt_le_sqrt (gsq'.trans (mul_le_mul_of_nonneg_right h1 hS.le))
    · push_cast
      exact Real.sqrt_nonneg _
  · split_ifs with g
    · obtain ⟨g0, gsq⟩ := g
      set h : ℤ := (isqrt (a.hi * S).toNat : ℤ) + 1
      have g0' : (0 : ℝ) ≤ h := by exact_mod_cast g0
      have gsq' : (a.hi : ℝ) * S ≤ h * h := by exact_mod_cast gsq
      rw [← Real.sqrt_mul_self g0']
      exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right h2 hS.le).trans gsq')
    · push_cast
      rcases le_total x 1 with hx1 | hx1
      ·
        rw [← e]
        have : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
        exact (mul_le_of_le_one_left hS.le this).trans (le_max_left _ _)
      · rw [← e]
        have hxx : x ≤ x * x := by nlinarith
        have : Real.sqrt x ≤ x :=
          (Real.sqrt_le_sqrt hxx).trans_eq (Real.sqrt_mul_self (by linarith))
        exact ((mul_le_mul_of_nonneg_right this hS.le).trans h2).trans (le_max_right _ _)
end Erdos1017.MiddleE2LargeUniversal.FixedPoint
end
-- MiddleE2LargeUniversalCertificateChecker
section
namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint
def qOff : ℤ := 168577466368
def qW : ℤ := 46170898432
def aOff : ℤ := 357913941333
def aW : ℤ := 38296791723
def bW : ℤ := 357913941334
def seg (off W : ℤ) (i k : ℕ) : FI :=
  ⟨off + W * i / ((2 ^ k : ℕ) : ℤ), off + W * (i + 1) / ((2 ^ k : ℕ) : ℤ)⟩
structure IBox where
  iq : ℕ
  kq : ℕ
  iA : ℕ
  kA : ℕ
  ib : ℕ
  kb : ℕ
  iu : ℕ
  ku : ℕ
namespace IBox
def qI (B : IBox) : FI := seg qOff qW B.iq B.kq
def AI (B : IBox) : FI := seg aOff aW B.iA B.kA
def bI (B : IBox) : FI := seg 0 bW B.ib B.kb
def uI (B : IBox) : FI := seg 0 bW B.iu B.ku
def split (B : IBox) : IBox × IBox :=
  if B.kq ≤ B.kA ∧ B.kq ≤ B.kb ∧ B.kq ≤ B.ku then
    ({ B with iq := 2 * B.iq, kq := B.kq + 1 }, { B with iq := 2 * B.iq + 1, kq := B.kq + 1 })
  else if B.kA ≤ B.kb ∧ B.kA ≤ B.ku then
    ({ B with iA := 2 * B.iA, kA := B.kA + 1 }, { B with iA := 2 * B.iA + 1, kA := B.kA + 1 })
  else if B.kb ≤ B.ku then
    ({ B with ib := 2 * B.ib, kb := B.kb + 1 }, { B with ib := 2 * B.ib + 1, kb := B.kb + 1 })
  else
    ({ B with iu := 2 * B.iu, ku := B.ku + 1 }, { B with iu := 2 * B.iu + 1, ku := B.ku + 1 })
def root : IBox := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩
end IBox
def rAt (Q : ℤ) : FI := fadd (fadd (fint 1) (fnsmul 7 (fpt Q))) (fmul (fpt Q) (fpt Q))
def ellAt (Q : ℤ) : FI := fdiv (fsub (fint 2) (fpt Q)) (fadd (fint 2) (fpt Q))
def gAt (Q : ℤ) : FI := fdiv (fmul (fpt Q) (fadd (fint 1) (fnsmul 2 (fpt Q)))) (fnsmul 2 (rAt Q))
def yAt (Q : ℤ) : FI := fdiv (fnsmul 9 (fpt Q)) (fnsmul 2 (rAt Q))
def f1At (Q : ℤ) : FI := fdiv (fadd (fpt Q) (fint 2)) (rAt Q)
def f2At (Q : ℤ) : FI := fdiv (fpt Q) (rAt Q)
def pAt (Q : ℤ) : FI := fadd (fadd (fint 1) (fnsmul 4 (fpt Q))) (fnsmul 13 (fmul (fpt Q) (fpt Q)))
def rpAt (Q A : ℤ) : FI :=
  fadd (fsub (fmul (ellAt Q) (fsub (fint 1) (fpt A))) (fpt A)) (gAt Q)
def surAt (Q A : ℤ) : FI :=
  fsub (fdivn (fsub (fadd (fint (-1)) (fnsmul 6 (fpt A)))
    (fmul (fsub (fint 8) (fnsmul 3 (fsub (fint 1) (ellAt Q)))) (fsq (fpt A)))) 3) (gAt Q)
def atOK (Q : ℤ) : Bool :=
  decide (0 < (fadd (fint 2) (fpt Q)).lo) && decide (0 < (fnsmul 2 (rAt Q)).lo) &&
    decide (0 < (rAt Q).lo)
def ellB (q : FI) : FI := ⟨(ellAt q.hi).lo, (ellAt q.lo).hi⟩
def deB (q : FI) : FI := fsub (fint 1) (ellB q)
def gB (q : FI) : FI := ⟨(gAt q.lo).lo, (gAt q.hi).hi⟩
def yB (q : FI) : FI := ⟨(yAt q.lo).lo, (yAt q.hi).hi⟩
def f1B (q : FI) : FI := ⟨(f1At q.hi).lo, (f1At q.lo).hi⟩
def pB (q : FI) : FI := ⟨(pAt q.lo).lo, (pAt q.hi).hi⟩
def f2B (q : FI) : FI := ⟨(f2At q.lo).lo, (f2At q.hi).hi⟩
def hB (q : FI) : FI := fdivn (fmul (fmul (f1B q) (f1B q)) (pB q)) 8
def KB (q : FI) : FI :=
  fmul (frat 9 4) (fmul (fmul (f2B q) (f2B q)) (fsub (fint 1) (fmul q q)))
def RPB (q A : FI) : FI := ⟨(rpAt q.hi A.hi).lo, (rpAt q.lo A.lo).hi⟩
def surB (q A : FI) : FI := ⟨(surAt q.hi A.lo).lo, (surAt q.lo A.hi).hi⟩
def narrowHi (a c : FI) : FI := ⟨a.lo, min a.hi c.hi⟩
def narrowLo (a c : FI) : FI := ⟨max a.lo c.lo, a.hi⟩
def cA (q A b : FI) : FI :=
  narrowHi (narrowHi (narrowHi A (yB q)) (fdivn (fadd (fint 1) b) 3))
    (fdivn (fsub (fint 1) b) 2)
def cb (q A b : FI) : FI :=
  narrowHi (narrowHi (narrowLo b (fsub (fnsmul 3 A) (fint 1))) (fsub (fint 1) (fnsmul 2 A)))
    (fsub A (KB q))
def cu (q A u : FI) : FI :=
  narrowHi (narrowHi (narrowLo u (fdiv (RPB q A) (fnsmul 2 (ellB q))))
    (fsub (fint 1) (fnsmul 2 A)))
    (fsub (fsub (fint 1) (fnsmul 2 (fmul (ellB q) A))) (fnsmul 3 (gB q)))
def empty (a : FI) : Bool := decide (a.hi < a.lo)
def etaF (A b u : FI) : FI := fsub (fsub (fsub (fint 1) A) b) u
def r0F (A : FI) : FI := fsub (fint 1) (fnsmul 2 A)
def RCF (q A b u : FI) : FI :=
  fmin (fadd (fsub (fint 1) (fnsmul 3 A)) b)
    (fdiv (fsub (fsub (fsub (fint 1) u) (fnsmul 2 (fmul (ellB q) A))) (fnsmul 3 (gB q)))
      (ellB q))
def sdenF (q : FI) : FI := fsub (frat 1 5) (deB q)
def scF (q A : FI) : FI := fdiv (surB q A) (sdenF q)
def TF (q A : FI) : FI := fsqrt (scF q A)
def CF (q A b : FI) : FI :=
  fmin (fmin (fsub (r0F A) b) (fsub (fsub A b) (KB q))) (fsub (TF q A) b)
def QF (q A b u : FI) : FI :=
  fmin (fmin (fmul (CF q A b) (etaF A b u)) (fsq (etaF A b u)))
    (fsub (fsub (fsub (hB q) (fsq A)) (fsq b)) (fnsmul 2 (fmul b (etaF A b u))))
def pF (q u : FI) : FI := fsub (yB q) u
def lp0F (q A b u : FI) : FI :=
  fsub (pF q u) (fmin (fdivn (etaF A b u) 2) (fsub (etaF A b u) (CF q A b)))
def vF (q u : FI) : FI := fsub (fsub (fint 1) (fnsmul 2 (hB q))) u
def gapF (q A u : FI) : FI :=
  fmax (fmax (fsub A u) (fadd (fsub (fsub (fint 1) (fnsmul 2 A)) u) (KB q)))
    (fsub (fsub (fsub (fint 1) A) u) (TF q A))
def t0F (q A u : FI) : FI := fdiv (fmax (fint 0) (gapF q A u)) (fnsmul 3 (vF q u))
def lpfF (q A b u : FI) : FI :=
  fmin (fdivn (etaF A b u) 2)
    (fadd (gapF q A u) (fmul (fsub (etaF A b u) (fnsmul 2 (gapF q A u)))
      (fmin (frat 1 2) (t0F q A u))))
def denF (q A b u : FI) : FI := fsub (fnsmul 2 (gapF q A u)) (etaF A b u)
def dgapF (q A : FI) : FI :=
  fmax (fmax (fsub A (yB q)) (fadd (fsub (fsub (fint 1) (fnsmul 2 A)) (yB q)) (KB q)))
    (fsub (fsub (fsub (fint 1) A) (TF q A)) (yB q))
def tfLo (q A b u : FI) : ℤ :=
  if 0 < (denF q A b u).lo then
    (fmax (t0F q A u) (fmax (fint 0) (fdiv (dgapF q A) (denF q A b u)))).lo
  else (t0F q A u).lo
def jointLo (q A b u : FI) : ℤ :=
  (fsub (fsq (fsub (fsub (fsub (fint 1) A) b) (yB q))) (fmul (fsub (yB q) A) (pF q u))).lo -
    ce (max 0 (S - 2 * tfLo q A b u) * (QF q A b u).hi) S
def poleF (q A b u : FI) : FI :=
  fmax (fmax (fsub (fsub (fadd (fnsmul 3 A) b) (fint 1)) (RCF q A b u))
      (fsub (fadd b (KB q)) (RCF q A b u)))
    (fmax (fsub (fsub (fadd A b) (TF q A)) (RCF q A b u)) (fsub (fnsmul 6 A) (fint 2)))
def edenF (q A : FI) : FI := fadd (fmul (fsub (fnsmul 2 (ellB q)) (fint 1)) A) (fnsmul 3 (gB q))
def thetaF (q A : FI) : FI := fsub (fdiv (fnsmul 3 (gB q)) A) (deB q)
def momentF (q A b u : FI) : FI :=
  fsub (fmul (thetaF q A) (fsub A (RCF q A b u))) (fmul (deB q) (pF q u))
def zeropriceF (q A b u : FI) : FI :=
  fsub (gB q) (fmul (fmax (fint 0) (fsub (fint 1) (fnsmul 2 (thetaF q A)))) (RCF q A b u))
def EF (q A b u : FI) : FI :=
  fmul (fmul (fdiv (fmax (fint 0) (fsub A (fnsmul 3 (gB q)))) (edenF q A)) (fsub (r0F A) u))
    (fmax (fint 0) (fsub (fnsmul 2 (ellB q)) (fdiv (RPB q A) u)))
def GF (q A b u : FI) : FI :=
  fadd (fsub (fadd (fdiv (fmul (fmax (fint 0) (fsub (fmul b (ellB q)) (gB q))) (etaF A b u))
    (poleF q A b u)) (fmul (ellB q) (fadd (fsub (RCF q A b u) A) b))) (gB q)) (EF q A b u)
def necFail (q A b u : FI) : Bool :=
  decide ((fsub (yB q) A).hi < 0) || decide ((etaF A b u).hi < 0) ||
    decide ((fsub (r0F A) b).hi < 0) || decide ((fsub (r0F A) u).hi < 0) ||
    decide ((fsub (fnsmul 2 (fmul (ellB q) u)) (RPB q A)).hi < 0) ||
    decide ((RCF q A b u).hi < 0) || decide ((scF q A).hi < 0) ||
    decide ((CF q A b).hi < 0) || decide ((QF q A b u).hi < 0) ||
    decide ((lp0F q A b u).hi < 0) || decide ((vF q u).hi ≤ 0) ||
    (decide (0 < (vF q u).lo) && decide ((fsub (pF q u) (lpfF q A b u)).hi < 0)) ||
    (decide (0 < (vF q u).lo) && decide (0 < jointLo q A b u))
def priceOK (q A b u : FI) : Bool :=
  decide (0 < (poleF q A b u).lo) && decide (0 < u.lo) && decide (0 < (RPB q A).lo) &&
    decide (0 < (edenF q A).lo) && decide (0 < A.lo) &&
    decide (0 < (momentF q A b u).lo) && decide (0 < (zeropriceF q A b u).lo) &&
    decide (0 < (fsub (gB q) (EF q A b u)).lo) && decide ((GF q A b u).hi < 0)
def tests (q A b u : FI) : Bool :=
  decide (0 < (ellB q).lo) && decide (0 < (sdenF q).lo) &&
    (necFail q A b u || priceOK q A b u)
def leafAfter (q A b u : FI) : Bool :=
  let A1 := cA q A b
  let b1 := cb q A1 b
  let u1 := cu q A1 u
  let A2 := cA q A1 b1
  let b2 := cb q A2 b1
  let u2 := cu q A2 u1
  empty A1 || empty b1 || empty u1 || empty A2 || empty b2 || empty u2 || tests q A2 b2 u2
def leafOK (B : IBox) : Bool :=
  atOK B.qI.lo && atOK B.qI.hi && decide (0 < (ellB B.qI).lo) &&
    leafAfter B.qI B.AI B.bI B.uI
def cover : ℕ → IBox → Bool
  | 0, B => leafOK B
  | n + 1, B => leafOK B || (cover n B.split.1 && cover n B.split.2)
end Erdos1017.MiddleE2LargeUniversal.FixedPoint
end
-- MiddleE2LargeUniversalCertificateKernelChecker
section
namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint.Kernel
def zsubNatNat (m n : ℕ) : ℤ :=
  match Nat.sub n m with
  | 0 => .ofNat (Nat.sub m n)
  | k + 1 => .negSucc k
def zadd : ℤ → ℤ → ℤ
  | .ofNat m, .ofNat n => .ofNat (Nat.add m n)
  | .ofNat m, .negSucc n => zsubNatNat m (Nat.succ n)
  | .negSucc m, .ofNat n => zsubNatNat n (Nat.succ m)
  | .negSucc m, .negSucc n => .negSucc (Nat.succ (Nat.add m n))
def zsub : ℤ → ℤ → ℤ
  | .ofNat m, .ofNat n => zsubNatNat m n
  | .ofNat m, .negSucc n => .ofNat (Nat.add m (Nat.succ n))
  | .negSucc m, .ofNat n => Int.negOfNat (Nat.add (Nat.succ m) n)
  | .negSucc m, .negSucc n => zsubNatNat n m
def zmul : ℤ → ℤ → ℤ
  | .ofNat m, .ofNat n => .ofNat (Nat.mul m n)
  | .ofNat m, .negSucc n => Int.negOfNat (Nat.mul m (Nat.succ n))
  | .negSucc m, .ofNat n => Int.negOfNat (Nat.mul (Nat.succ m) n)
  | .negSucc m, .negSucc n => .ofNat (Nat.mul (Nat.succ m) (Nat.succ n))
def zdiv : ℤ → ℤ → ℤ
  | .ofNat m, .ofNat n => .ofNat (Nat.div m n)
  | .ofNat m, .negSucc n => Int.negOfNat (Nat.div m (Nat.succ n))
  | .negSucc _, .ofNat 0 => .ofNat 0
  | .negSucc m, .ofNat (n + 1) => .negSucc (Nat.div m (Nat.succ n))
  | .negSucc m, .negSucc n => .ofNat (Nat.succ (Nat.div m (Nat.succ n)))
def zle : ℤ → ℤ → Bool
  | .ofNat m, .ofNat n => Nat.ble m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.ble n m
def zlt : ℤ → ℤ → Bool
  | .ofNat m, .ofNat n => Nat.blt m n
  | .ofNat _, .negSucc _ => false
  | .negSucc _, .ofNat _ => true
  | .negSucc m, .negSucc n => Nat.blt n m
def zmin (a b : ℤ) : ℤ := cond (zle a b) a b
def zmax (a b : ℤ) : ℤ := cond (zle a b) b a
def fl (n d : ℤ) : ℤ := zdiv n d
def ce (n d : ℤ) : ℤ := Int.neg (zdiv (Int.neg n) d)
def fint (k : ℤ) : FI := ⟨zmul k S, zmul k S⟩
def frat (p d : ℤ) : FI := ⟨fl (zmul p S) d, ce (zmul p S) d⟩
def fadd (a b : FI) : FI := ⟨zadd a.lo b.lo, zadd a.hi b.hi⟩
def fsub (a b : FI) : FI := ⟨zsub a.lo b.hi, zsub a.hi b.lo⟩
def fnsmul (n : ℕ) (a : FI) : FI := ⟨zmul (.ofNat n) a.lo, zmul (.ofNat n) a.hi⟩
def fdivn (a : FI) (n : ℕ) : FI := ⟨fl a.lo (.ofNat n), ce a.hi (.ofNat n)⟩
def fmin (a b : FI) : FI := ⟨zmin a.lo b.lo, zmin a.hi b.hi⟩
def fmax (a b : FI) : FI := ⟨zmax a.lo b.lo, zmax a.hi b.hi⟩
def fmul (a b : FI) : FI :=
  ⟨fl (zmin (zmin (zmul a.lo b.lo) (zmul a.lo b.hi)) (zmin (zmul a.hi b.lo) (zmul a.hi b.hi))) S,
    ce (zmax (zmax (zmul a.lo b.lo) (zmul a.lo b.hi)) (zmax (zmul a.hi b.lo) (zmul a.hi b.hi))) S⟩
def fsq (a : FI) : FI :=
  cond (zle 0 a.lo) ⟨fl (zmul a.lo a.lo) S, ce (zmul a.hi a.hi) S⟩
    (cond (zle a.hi 0) ⟨fl (zmul a.hi a.hi) S, ce (zmul a.lo a.lo) S⟩
      ⟨0, ce (zmax (zmul a.lo a.lo) (zmul a.hi a.hi)) S⟩)
def frecip (a : FI) : FI := ⟨fl (zmul S S) a.hi, ce (zmul S S) a.lo⟩
def fdiv (a b : FI) : FI := fmul a (frecip b)
def fsqrt (a : FI) : FI :=
  let l : ℤ := .ofNat (isqrt (zmul a.lo S).toNat)
  let h : ℤ := zadd (.ofNat (isqrt (zmul a.hi S).toNat)) 1
  ⟨cond (zle 0 l && zle (zmul l l) (zmul a.lo S)) l 0,
    cond (zle 0 h && zle (zmul a.hi S) (zmul h h)) h (zmax S a.hi)⟩
def seg (off W : ℤ) (i k : ℕ) : FI :=
  ⟨zadd off (zdiv (zmul W (.ofNat i)) (.ofNat (Nat.pow 2 k))),
    zadd off (zdiv (zmul W (zadd (.ofNat i) 1)) (.ofNat (Nat.pow 2 k)))⟩
namespace IBox
def qI (B : IBox) : FI := seg qOff qW B.iq B.kq
def AI (B : IBox) : FI := seg aOff aW B.iA B.kA
def bI (B : IBox) : FI := seg 0 bW B.ib B.kb
def uI (B : IBox) : FI := seg 0 bW B.iu B.ku
end IBox
def rAt (Q : ℤ) : FI := fadd (fadd (fint 1) (fnsmul 7 (fpt Q))) (fmul (fpt Q) (fpt Q))
def ellAt (Q : ℤ) : FI := fdiv (fsub (fint 2) (fpt Q)) (fadd (fint 2) (fpt Q))
def gAt (Q : ℤ) : FI := fdiv (fmul (fpt Q) (fadd (fint 1) (fnsmul 2 (fpt Q)))) (fnsmul 2 (rAt Q))
def yAt (Q : ℤ) : FI := fdiv (fnsmul 9 (fpt Q)) (fnsmul 2 (rAt Q))
def f1At (Q : ℤ) : FI := fdiv (fadd (fpt Q) (fint 2)) (rAt Q)
def f2At (Q : ℤ) : FI := fdiv (fpt Q) (rAt Q)
def pAt (Q : ℤ) : FI := fadd (fadd (fint 1) (fnsmul 4 (fpt Q))) (fnsmul 13 (fmul (fpt Q) (fpt Q)))
def rpAt (Q A : ℤ) : FI :=
  fadd (fsub (fmul (ellAt Q) (fsub (fint 1) (fpt A))) (fpt A)) (gAt Q)
def surAt (Q A : ℤ) : FI :=
  fsub (fdivn (fsub (fadd (fint (-1)) (fnsmul 6 (fpt A)))
    (fmul (fsub (fint 8) (fnsmul 3 (fsub (fint 1) (ellAt Q)))) (fsq (fpt A)))) 3) (gAt Q)
def atOK (Q : ℤ) : Bool :=
  zlt 0 (fadd (fint 2) (fpt Q)).lo && zlt 0 (fnsmul 2 (rAt Q)).lo && zlt 0 (rAt Q).lo
def ellB (q : FI) : FI := ⟨(ellAt q.hi).lo, (ellAt q.lo).hi⟩
def deB (q : FI) : FI := fsub (fint 1) (ellB q)
def gB (q : FI) : FI := ⟨(gAt q.lo).lo, (gAt q.hi).hi⟩
def yB (q : FI) : FI := ⟨(yAt q.lo).lo, (yAt q.hi).hi⟩
def f1B (q : FI) : FI := ⟨(f1At q.hi).lo, (f1At q.lo).hi⟩
def pB (q : FI) : FI := ⟨(pAt q.lo).lo, (pAt q.hi).hi⟩
def f2B (q : FI) : FI := ⟨(f2At q.lo).lo, (f2At q.hi).hi⟩
def hB (q : FI) : FI := fdivn (fmul (fmul (f1B q) (f1B q)) (pB q)) 8
def KB (q : FI) : FI :=
  fmul (frat 9 4) (fmul (fmul (f2B q) (f2B q)) (fsub (fint 1) (fmul q q)))
def RPB (q A : FI) : FI := ⟨(rpAt q.hi A.hi).lo, (rpAt q.lo A.lo).hi⟩
def surB (q A : FI) : FI := ⟨(surAt q.hi A.lo).lo, (surAt q.lo A.hi).hi⟩
def narrowHi (a c : FI) : FI := ⟨a.lo, zmin a.hi c.hi⟩
def narrowLo (a c : FI) : FI := ⟨zmax a.lo c.lo, a.hi⟩
def cA (q A b : FI) : FI :=
  narrowHi (narrowHi (narrowHi A (yB q)) (fdivn (fadd (fint 1) b) 3))
    (fdivn (fsub (fint 1) b) 2)
def cb (q A b : FI) : FI :=
  narrowHi (narrowHi (narrowLo b (fsub (fnsmul 3 A) (fint 1))) (fsub (fint 1) (fnsmul 2 A)))
    (fsub A (KB q))
def cu (q A u : FI) : FI :=
  narrowHi (narrowHi (narrowLo u (fdiv (RPB q A) (fnsmul 2 (ellB q))))
    (fsub (fint 1) (fnsmul 2 A)))
    (fsub (fsub (fint 1) (fnsmul 2 (fmul (ellB q) A))) (fnsmul 3 (gB q)))
def empty (a : FI) : Bool := zlt a.hi a.lo
def etaF (A b u : FI) : FI := fsub (fsub (fsub (fint 1) A) b) u
def r0F (A : FI) : FI := fsub (fint 1) (fnsmul 2 A)
def RCF (q A b u : FI) : FI :=
  fmin (fadd (fsub (fint 1) (fnsmul 3 A)) b)
    (fdiv (fsub (fsub (fsub (fint 1) u) (fnsmul 2 (fmul (ellB q) A))) (fnsmul 3 (gB q)))
      (ellB q))
def sdenF (q : FI) : FI := fsub (frat 1 5) (deB q)
def scF (q A : FI) : FI := fdiv (surB q A) (sdenF q)
def TF (q A : FI) : FI := fsqrt (scF q A)
def CF (q A b : FI) : FI :=
  fmin (fmin (fsub (r0F A) b) (fsub (fsub A b) (KB q))) (fsub (TF q A) b)
def QF (q A b u : FI) : FI :=
  fmin (fmin (fmul (CF q A b) (etaF A b u)) (fsq (etaF A b u)))
    (fsub (fsub (fsub (hB q) (fsq A)) (fsq b)) (fnsmul 2 (fmul b (etaF A b u))))
def pF (q u : FI) : FI := fsub (yB q) u
def lp0F (q A b u : FI) : FI :=
  fsub (pF q u) (fmin (fdivn (etaF A b u) 2) (fsub (etaF A b u) (CF q A b)))
def vF (q u : FI) : FI := fsub (fsub (fint 1) (fnsmul 2 (hB q))) u
def gapF (q A u : FI) : FI :=
  fmax (fmax (fsub A u) (fadd (fsub (fsub (fint 1) (fnsmul 2 A)) u) (KB q)))
    (fsub (fsub (fsub (fint 1) A) u) (TF q A))
def t0F (q A u : FI) : FI := fdiv (fmax (fint 0) (gapF q A u)) (fnsmul 3 (vF q u))
def lpfF (q A b u : FI) : FI :=
  fmin (fdivn (etaF A b u) 2)
    (fadd (gapF q A u) (fmul (fsub (etaF A b u) (fnsmul 2 (gapF q A u)))
      (fmin (frat 1 2) (t0F q A u))))
def denF (q A b u : FI) : FI := fsub (fnsmul 2 (gapF q A u)) (etaF A b u)
def dgapF (q A : FI) : FI :=
  fmax (fmax (fsub A (yB q)) (fadd (fsub (fsub (fint 1) (fnsmul 2 A)) (yB q)) (KB q)))
    (fsub (fsub (fsub (fint 1) A) (TF q A)) (yB q))
def tfLo (q A b u : FI) : ℤ :=
  cond (zlt 0 (denF q A b u).lo)
    (fmax (t0F q A u) (fmax (fint 0) (fdiv (dgapF q A) (denF q A b u)))).lo
    (t0F q A u).lo
def jointLo (q A b u : FI) : ℤ :=
  zsub (fsub (fsq (fsub (fsub (fsub (fint 1) A) b) (yB q))) (fmul (fsub (yB q) A) (pF q u))).lo
    (ce (zmul (zmax 0 (zsub S (zmul 2 (tfLo q A b u)))) (QF q A b u).hi) S)
def poleF (q A b u : FI) : FI :=
  fmax (fmax (fsub (fsub (fadd (fnsmul 3 A) b) (fint 1)) (RCF q A b u))
      (fsub (fadd b (KB q)) (RCF q A b u)))
    (fmax (fsub (fsub (fadd A b) (TF q A)) (RCF q A b u)) (fsub (fnsmul 6 A) (fint 2)))
def edenF (q A : FI) : FI := fadd (fmul (fsub (fnsmul 2 (ellB q)) (fint 1)) A) (fnsmul 3 (gB q))
def thetaF (q A : FI) : FI := fsub (fdiv (fnsmul 3 (gB q)) A) (deB q)
def momentF (q A b u : FI) : FI :=
  fsub (fmul (thetaF q A) (fsub A (RCF q A b u))) (fmul (deB q) (pF q u))
def zeropriceF (q A b u : FI) : FI :=
  fsub (gB q) (fmul (fmax (fint 0) (fsub (fint 1) (fnsmul 2 (thetaF q A)))) (RCF q A b u))
def EF (q A _b u : FI) : FI :=
  fmul (fmul (fdiv (fmax (fint 0) (fsub A (fnsmul 3 (gB q)))) (edenF q A)) (fsub (r0F A) u))
    (fmax (fint 0) (fsub (fnsmul 2 (ellB q)) (fdiv (RPB q A) u)))
def GF (q A b u : FI) : FI :=
  fadd (fsub (fadd (fdiv (fmul (fmax (fint 0) (fsub (fmul b (ellB q)) (gB q))) (etaF A b u))
    (poleF q A b u)) (fmul (ellB q) (fadd (fsub (RCF q A b u) A) b))) (gB q)) (EF q A b u)
def necFail (q A b u : FI) : Bool :=
  zlt (fsub (yB q) A).hi 0 || zlt (etaF A b u).hi 0 ||
    zlt (fsub (r0F A) b).hi 0 || zlt (fsub (r0F A) u).hi 0 ||
    zlt (fsub (fnsmul 2 (fmul (ellB q) u)) (RPB q A)).hi 0 ||
    zlt (RCF q A b u).hi 0 || zlt (scF q A).hi 0 ||
    zlt (CF q A b).hi 0 || zlt (QF q A b u).hi 0 ||
    zlt (lp0F q A b u).hi 0 || zle (vF q u).hi 0 ||
    (zlt 0 (vF q u).lo && zlt (fsub (pF q u) (lpfF q A b u)).hi 0) ||
    (zlt 0 (vF q u).lo && zlt 0 (jointLo q A b u))
def priceOK (q A b u : FI) : Bool :=
  zlt 0 (poleF q A b u).lo && zlt 0 u.lo && zlt 0 (RPB q A).lo &&
    zlt 0 (edenF q A).lo && zlt 0 A.lo &&
    zlt 0 (momentF q A b u).lo && zlt 0 (zeropriceF q A b u).lo &&
    zlt 0 (fsub (gB q) (EF q A b u)).lo && zlt (GF q A b u).hi 0
def tests (q A b u : FI) : Bool :=
  zlt 0 (ellB q).lo && zlt 0 (sdenF q).lo &&
    (necFail q A b u || priceOK q A b u)
def leafAfter (q A b u : FI) : Bool :=
  let A1 := cA q A b
  let b1 := cb q A1 b
  let u1 := cu q A1 u
  let A2 := cA q A1 b1
  let b2 := cb q A2 b1
  let u2 := cu q A2 u1
  empty A1 || empty b1 || empty u1 || empty A2 || empty b2 || empty u2 || tests q A2 b2 u2
def leafOK (B : IBox) : Bool :=
  atOK (IBox.qI B).lo && atOK (IBox.qI B).hi && zlt 0 (ellB (IBox.qI B)).lo &&
    leafAfter (IBox.qI B) (IBox.AI B) (IBox.bI B) (IBox.uI B)
theorem zsubNatNat_eq (m n : ℕ) : zsubNatNat m n = Int.subNatNat m n := rfl
theorem zadd_eq (a b : ℤ) : zadd a b = a + b := by
  cases a <;> cases b <;> rfl
theorem zsub_eq (a b : ℤ) : zsub a b = a - b := by
  cases a <;> cases b <;>
    simp [zsub, zsubNatNat_eq, Int.subNatNat_eq_coe, Int.negOfNat_eq, Int.negSucc_eq] <;> omega
theorem zmul_eq (a b : ℤ) : zmul a b = a * b := by
  cases a <;> cases b <;> rfl
theorem zdiv_eq (a b : ℤ) : zdiv a b = a / b := by
  rcases a with m | m <;> rcases b with (_ | n) | n <;> rfl
theorem zle_eq (a b : ℤ) : zle a b = decide (a ≤ b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases a <;> cases b <;> simp [zle] <;> omega
theorem zlt_eq (a b : ℤ) : zlt a b = decide (a < b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  cases a <;> cases b <;> simp [zlt] <;> omega
theorem zmin_eq (a b : ℤ) : zmin a b = min a b := by
  simp only [zmin, zle_eq, Bool.cond_decide]
  rfl
theorem zmax_eq (a b : ℤ) : zmax a b = max a b := by
  simp only [zmax, zle_eq, Bool.cond_decide]
  rfl
theorem fl_eq (n d : ℤ) : fl n d = FixedPoint.fl n d := zdiv_eq n d
theorem ce_eq (n d : ℤ) : ce n d = FixedPoint.ce n d := by
  simp only [ce, FixedPoint.ce, zdiv_eq]
  rfl
theorem fint_eq (k : ℤ) : fint k = FixedPoint.fint k := by
  simp only [fint, FixedPoint.fint, zmul_eq]
theorem frat_eq (p d : ℤ) : frat p d = FixedPoint.frat p d := by
  simp only [frat, FixedPoint.frat, fl_eq, ce_eq, zmul_eq]
theorem fadd_eq (a b : FI) : fadd a b = FixedPoint.fadd a b := by
  simp only [fadd, FixedPoint.fadd, zadd_eq]
theorem fsub_eq (a b : FI) : fsub a b = FixedPoint.fsub a b := by
  simp only [fsub, FixedPoint.fsub, zsub_eq]
theorem fnsmul_eq (n : ℕ) (a : FI) : fnsmul n a = FixedPoint.fnsmul n a := by
  simp only [fnsmul, FixedPoint.fnsmul, zmul_eq, Int.ofNat_eq_natCast]
theorem fdivn_eq (a : FI) (n : ℕ) : fdivn a n = FixedPoint.fdivn a n := by
  simp only [fdivn, FixedPoint.fdivn, fl_eq, ce_eq, Int.ofNat_eq_natCast]
theorem fmin_eq (a b : FI) : fmin a b = FixedPoint.fmin a b := by
  simp only [fmin, FixedPoint.fmin, zmin_eq]
theorem fmax_eq (a b : FI) : fmax a b = FixedPoint.fmax a b := by
  simp only [fmax, FixedPoint.fmax, zmax_eq]
theorem fmul_eq (a b : FI) : fmul a b = FixedPoint.fmul a b := by
  simp only [fmul, FixedPoint.fmul, fl_eq, ce_eq, zmin_eq, zmax_eq, zmul_eq]
theorem fsq_eq (a : FI) : fsq a = FixedPoint.fsq a := by
  simp only [fsq, FixedPoint.fsq, zle_eq, Bool.cond_decide, fl_eq, ce_eq, zmax_eq, zmul_eq]
theorem frecip_eq (a : FI) : frecip a = FixedPoint.frecip a := by
  simp only [frecip, FixedPoint.frecip, fl_eq, ce_eq, zmul_eq]
theorem fdiv_eq (a b : FI) : fdiv a b = FixedPoint.fdiv a b := by
  simp only [fdiv, FixedPoint.fdiv, fmul_eq, frecip_eq]
theorem fsqrt_eq (a : FI) : fsqrt a = FixedPoint.fsqrt a := by
  simp only [fsqrt, FixedPoint.fsqrt, zle_eq, zmax_eq, zadd_eq, zmul_eq, Int.ofNat_eq_natCast,
    ← Bool.decide_and, Bool.cond_decide]
theorem seg_eq (off W : ℤ) (i k : ℕ) : seg off W i k = FixedPoint.seg off W i k := by
  simp only [seg, FixedPoint.seg, zadd_eq, zdiv_eq, zmul_eq, Int.ofNat_eq_natCast]
  rfl
theorem IBox.qI_eq (B : IBox) : IBox.qI B = FixedPoint.IBox.qI B := seg_eq _ _ _ _
theorem IBox.AI_eq (B : IBox) : IBox.AI B = FixedPoint.IBox.AI B := seg_eq _ _ _ _
theorem IBox.bI_eq (B : IBox) : IBox.bI B = FixedPoint.IBox.bI B := seg_eq _ _ _ _
theorem IBox.uI_eq (B : IBox) : IBox.uI B = FixedPoint.IBox.uI B := seg_eq _ _ _ _
theorem rAt_eq (Q : ℤ) : rAt Q = FixedPoint.rAt Q := by
  simp only [rAt, FixedPoint.rAt, fadd_eq, fint_eq, fnsmul_eq, fmul_eq]
theorem ellAt_eq (Q : ℤ) : ellAt Q = FixedPoint.ellAt Q := by
  simp only [ellAt, FixedPoint.ellAt, fdiv_eq, fsub_eq, fadd_eq, fint_eq]
theorem gAt_eq (Q : ℤ) : gAt Q = FixedPoint.gAt Q := by
  simp only [gAt, FixedPoint.gAt, fdiv_eq, fmul_eq, fadd_eq, fint_eq, fnsmul_eq, rAt_eq]
theorem yAt_eq (Q : ℤ) : yAt Q = FixedPoint.yAt Q := by
  simp only [yAt, FixedPoint.yAt, fdiv_eq, fnsmul_eq, rAt_eq]
theorem f1At_eq (Q : ℤ) : f1At Q = FixedPoint.f1At Q := by
  simp only [f1At, FixedPoint.f1At, fdiv_eq, fadd_eq, fint_eq, rAt_eq]
theorem f2At_eq (Q : ℤ) : f2At Q = FixedPoint.f2At Q := by
  simp only [f2At, FixedPoint.f2At, fdiv_eq, rAt_eq]
theorem pAt_eq (Q : ℤ) : pAt Q = FixedPoint.pAt Q := by
  simp only [pAt, FixedPoint.pAt, fadd_eq, fint_eq, fnsmul_eq, fmul_eq]
theorem rpAt_eq (Q A : ℤ) : rpAt Q A = FixedPoint.rpAt Q A := by
  simp only [rpAt, FixedPoint.rpAt, fadd_eq, fsub_eq, fmul_eq, fint_eq, ellAt_eq, gAt_eq]
theorem surAt_eq (Q A : ℤ) : surAt Q A = FixedPoint.surAt Q A := by
  simp only [surAt, FixedPoint.surAt, fsub_eq, fdivn_eq, fadd_eq, fint_eq, fnsmul_eq, fmul_eq,
    fsq_eq, ellAt_eq, gAt_eq]
theorem atOK_eq (Q : ℤ) : atOK Q = FixedPoint.atOK Q := by
  simp only [atOK, FixedPoint.atOK, zlt_eq, fadd_eq, fint_eq, fnsmul_eq, rAt_eq]
theorem ellB_eq (q : FI) : ellB q = FixedPoint.ellB q := by
  simp only [ellB, FixedPoint.ellB, ellAt_eq]
theorem deB_eq (q : FI) : deB q = FixedPoint.deB q := by
  simp only [deB, FixedPoint.deB, fsub_eq, fint_eq, ellB_eq]
theorem gB_eq (q : FI) : gB q = FixedPoint.gB q := by
  simp only [gB, FixedPoint.gB, gAt_eq]
theorem yB_eq (q : FI) : yB q = FixedPoint.yB q := by
  simp only [yB, FixedPoint.yB, yAt_eq]
theorem f1B_eq (q : FI) : f1B q = FixedPoint.f1B q := by
  simp only [f1B, FixedPoint.f1B, f1At_eq]
theorem pB_eq (q : FI) : pB q = FixedPoint.pB q := by
  simp only [pB, FixedPoint.pB, pAt_eq]
theorem f2B_eq (q : FI) : f2B q = FixedPoint.f2B q := by
  simp only [f2B, FixedPoint.f2B, f2At_eq]
theorem hB_eq (q : FI) : hB q = FixedPoint.hB q := by
  simp only [hB, FixedPoint.hB, fdivn_eq, fmul_eq, f1B_eq, pB_eq]
theorem KB_eq (q : FI) : KB q = FixedPoint.KB q := by
  simp only [KB, FixedPoint.KB, fmul_eq, frat_eq, fsub_eq, fint_eq, f2B_eq]
theorem RPB_eq (q A : FI) : RPB q A = FixedPoint.RPB q A := by
  simp only [RPB, FixedPoint.RPB, rpAt_eq]
theorem surB_eq (q A : FI) : surB q A = FixedPoint.surB q A := by
  simp only [surB, FixedPoint.surB, surAt_eq]
theorem narrowHi_eq (a c : FI) : narrowHi a c = FixedPoint.narrowHi a c := by
  simp only [narrowHi, FixedPoint.narrowHi, zmin_eq]
theorem narrowLo_eq (a c : FI) : narrowLo a c = FixedPoint.narrowLo a c := by
  simp only [narrowLo, FixedPoint.narrowLo, zmax_eq]
theorem cA_eq (q A b : FI) : cA q A b = FixedPoint.cA q A b := by
  simp only [cA, FixedPoint.cA, narrowHi_eq, fdivn_eq, fadd_eq, fsub_eq, fint_eq, yB_eq]
theorem cb_eq (q A b : FI) : cb q A b = FixedPoint.cb q A b := by
  simp only [cb, FixedPoint.cb, narrowHi_eq, narrowLo_eq, fsub_eq, fnsmul_eq, fint_eq, KB_eq]
theorem cu_eq (q A u : FI) : cu q A u = FixedPoint.cu q A u := by
  simp only [cu, FixedPoint.cu, narrowHi_eq, narrowLo_eq, fdiv_eq, fsub_eq, fnsmul_eq, fmul_eq,
    fint_eq, ellB_eq, gB_eq, RPB_eq]
theorem empty_eq (a : FI) : empty a = FixedPoint.empty a := by
  simp only [empty, FixedPoint.empty, zlt_eq]
theorem etaF_eq (A b u : FI) : etaF A b u = FixedPoint.etaF A b u := by
  simp only [etaF, FixedPoint.etaF, fsub_eq, fint_eq]
theorem r0F_eq (A : FI) : r0F A = FixedPoint.r0F A := by
  simp only [r0F, FixedPoint.r0F, fsub_eq, fnsmul_eq, fint_eq]
theorem RCF_eq (q A b u : FI) : RCF q A b u = FixedPoint.RCF q A b u := by
  simp only [RCF, FixedPoint.RCF, fmin_eq, fadd_eq, fsub_eq, fdiv_eq, fnsmul_eq, fmul_eq, fint_eq,
    ellB_eq, gB_eq]
theorem sdenF_eq (q : FI) : sdenF q = FixedPoint.sdenF q := by
  simp only [sdenF, FixedPoint.sdenF, fsub_eq, frat_eq, deB_eq]
theorem scF_eq (q A : FI) : scF q A = FixedPoint.scF q A := by
  simp only [scF, FixedPoint.scF, fdiv_eq, surB_eq, sdenF_eq]
theorem TF_eq (q A : FI) : TF q A = FixedPoint.TF q A := by
  simp only [TF, FixedPoint.TF, fsqrt_eq, scF_eq]
theorem CF_eq (q A b : FI) : CF q A b = FixedPoint.CF q A b := by
  simp only [CF, FixedPoint.CF, fmin_eq, fsub_eq, r0F_eq, KB_eq, TF_eq]
theorem QF_eq (q A b u : FI) : QF q A b u = FixedPoint.QF q A b u := by
  simp only [QF, FixedPoint.QF, fmin_eq, fmul_eq, fsq_eq, fsub_eq, fnsmul_eq, CF_eq, etaF_eq,
    hB_eq]
theorem pF_eq (q u : FI) : pF q u = FixedPoint.pF q u := by
  simp only [pF, FixedPoint.pF, fsub_eq, yB_eq]
theorem lp0F_eq (q A b u : FI) : lp0F q A b u = FixedPoint.lp0F q A b u := by
  simp only [lp0F, FixedPoint.lp0F, fsub_eq, fmin_eq, fdivn_eq, pF_eq, etaF_eq, CF_eq]
theorem vF_eq (q u : FI) : vF q u = FixedPoint.vF q u := by
  simp only [vF, FixedPoint.vF, fsub_eq, fnsmul_eq, fint_eq, hB_eq]
theorem gapF_eq (q A u : FI) : gapF q A u = FixedPoint.gapF q A u := by
  simp only [gapF, FixedPoint.gapF, fmax_eq, fadd_eq, fsub_eq, fnsmul_eq, fint_eq, KB_eq, TF_eq]
theorem t0F_eq (q A u : FI) : t0F q A u = FixedPoint.t0F q A u := by
  simp only [t0F, FixedPoint.t0F, fdiv_eq, fmax_eq, fnsmul_eq, fint_eq, gapF_eq, vF_eq]
theorem lpfF_eq (q A b u : FI) : lpfF q A b u = FixedPoint.lpfF q A b u := by
  simp only [lpfF, FixedPoint.lpfF, fmin_eq, fadd_eq, fmul_eq, fsub_eq, fdivn_eq, fnsmul_eq,
    frat_eq, etaF_eq, gapF_eq, t0F_eq]
theorem denF_eq (q A b u : FI) : denF q A b u = FixedPoint.denF q A b u := by
  simp only [denF, FixedPoint.denF, fsub_eq, fnsmul_eq, gapF_eq, etaF_eq]
theorem dgapF_eq (q A : FI) : dgapF q A = FixedPoint.dgapF q A := by
  simp only [dgapF, FixedPoint.dgapF, fmax_eq, fadd_eq, fsub_eq, fnsmul_eq, fint_eq, yB_eq, KB_eq,
    TF_eq]
theorem tfLo_eq (q A b u : FI) : tfLo q A b u = FixedPoint.tfLo q A b u := by
  simp only [tfLo, FixedPoint.tfLo, zlt_eq, Bool.cond_decide, fmax_eq, fdiv_eq, fint_eq, denF_eq,
    t0F_eq, dgapF_eq]
theorem jointLo_eq (q A b u : FI) : jointLo q A b u = FixedPoint.jointLo q A b u := by
  simp only [jointLo, FixedPoint.jointLo, zsub_eq, zmul_eq, zmax_eq, ce_eq, fsub_eq, fsq_eq,
    fmul_eq, fint_eq, yB_eq, pF_eq, tfLo_eq, QF_eq]
theorem poleF_eq (q A b u : FI) : poleF q A b u = FixedPoint.poleF q A b u := by
  simp only [poleF, FixedPoint.poleF, fmax_eq, fadd_eq, fsub_eq, fnsmul_eq, fint_eq, KB_eq, TF_eq,
    RCF_eq]
theorem edenF_eq (q A : FI) : edenF q A = FixedPoint.edenF q A := by
  simp only [edenF, FixedPoint.edenF, fadd_eq, fmul_eq, fsub_eq, fnsmul_eq, fint_eq, ellB_eq,
    gB_eq]
theorem thetaF_eq (q A : FI) : thetaF q A = FixedPoint.thetaF q A := by
  simp only [thetaF, FixedPoint.thetaF, fsub_eq, fdiv_eq, fnsmul_eq, gB_eq, deB_eq]
theorem momentF_eq (q A b u : FI) : momentF q A b u = FixedPoint.momentF q A b u := by
  simp only [momentF, FixedPoint.momentF, fsub_eq, fmul_eq, thetaF_eq, RCF_eq, deB_eq, pF_eq]
theorem zeropriceF_eq (q A b u : FI) : zeropriceF q A b u = FixedPoint.zeropriceF q A b u := by
  simp only [zeropriceF, FixedPoint.zeropriceF, fsub_eq, fmul_eq, fmax_eq, fnsmul_eq, fint_eq,
    gB_eq, thetaF_eq, RCF_eq]
theorem EF_eq (q A b u : FI) : EF q A b u = FixedPoint.EF q A b u := by
  simp only [EF, FixedPoint.EF, fmul_eq, fdiv_eq, fmax_eq, fsub_eq, fnsmul_eq, fint_eq, gB_eq,
    edenF_eq, r0F_eq, ellB_eq, RPB_eq]
theorem GF_eq (q A b u : FI) : GF q A b u = FixedPoint.GF q A b u := by
  simp only [GF, FixedPoint.GF, fadd_eq, fsub_eq, fdiv_eq, fmul_eq, fmax_eq, fint_eq, ellB_eq,
    gB_eq, etaF_eq, poleF_eq, RCF_eq, EF_eq]
theorem necFail_eq (q A b u : FI) : necFail q A b u = FixedPoint.necFail q A b u := by
  simp only [necFail, FixedPoint.necFail, zlt_eq, zle_eq, fsub_eq, fnsmul_eq, fmul_eq, yB_eq,
    etaF_eq, r0F_eq, ellB_eq, RPB_eq, RCF_eq, scF_eq, CF_eq, QF_eq, lp0F_eq, vF_eq, pF_eq,
    lpfF_eq, jointLo_eq]
theorem priceOK_eq (q A b u : FI) : priceOK q A b u = FixedPoint.priceOK q A b u := by
  simp only [priceOK, FixedPoint.priceOK, zlt_eq, fsub_eq, poleF_eq, RPB_eq, edenF_eq,
    momentF_eq, zeropriceF_eq, gB_eq, EF_eq, GF_eq]
theorem tests_eq (q A b u : FI) : tests q A b u = FixedPoint.tests q A b u := by
  simp only [tests, FixedPoint.tests, zlt_eq, ellB_eq, sdenF_eq, necFail_eq, priceOK_eq]
theorem leafAfter_eq (q A b u : FI) : leafAfter q A b u = FixedPoint.leafAfter q A b u := by
  simp only [leafAfter, FixedPoint.leafAfter, cA_eq, cb_eq, cu_eq, empty_eq, tests_eq]
theorem leafOK_eq (B : IBox) : leafOK B = FixedPoint.leafOK B := by
  simp only [leafOK, FixedPoint.leafOK, zlt_eq, atOK_eq, IBox.qI_eq, IBox.AI_eq, IBox.bI_eq,
    IBox.uI_eq, ellB_eq, leafAfter_eq]
end Erdos1017.MiddleE2LargeUniversal.FixedPoint.Kernel
end
-- MiddleE2LargeUniversalCertificateCover
section
namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint
theorem cover_of_split {n : ℕ} {B : IBox} (h1 : cover n B.split.1 = true)
    (h2 : cover n B.split.2 = true) : cover (n + 1) B = true := by
  rw [cover, h1, h2]
  simp
inductive Cert where
  | leaf
  | node (l r : Cert)
def coverC : Cert → ℕ → IBox → Bool
  | .leaf, _, B => Kernel.leafOK B
  | .node _ _, 0, _ => false
  | .node l r, n + 1, B => coverC l n B.split.1 && coverC r n B.split.2
theorem coverC_sound {c : Cert} {n : ℕ} {B : IBox} (h : coverC c n B = true) :
    cover n B = true := by
  induction c generalizing n B with
  | leaf =>
    rw [coverC, Kernel.leafOK_eq] at h
    cases n <;> simp [cover, h]
  | node l r ihl ihr =>
    cases n with
    | zero => simp [coverC] at h
    | succ n =>
      rw [coverC, Bool.and_eq_true] at h
      exact cover_of_split (ihl h.1) (ihr h.2)
end Erdos1017.MiddleE2LargeUniversal.FixedPoint
end

namespace Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
open Erdos1017.MiddleE2LargeUniversal.FixedPoint
def l : Cert := .leaf
def b (x y : Cert) : Cert := .node x y
def s1 : Cert := (b l l)
def s2 : Cert := (b l s1)
def s3 : Cert := (b l s2)
def s4 : Cert := (b s1 s1)
def s5 : Cert := (b l s4)
def s6 : Cert := (b l s5)
def s7 : Cert := (b s1 s3)
def s8 : Cert := (b s3 s1)
def s9 : Cert := (b s3 s3)
def s10 : Cert := (b s1 l)
def s11 : Cert := (b s10 s4)
def s12 : Cert := (b l s11)
def s13 : Cert := (b l s10)
def s14 : Cert := (b l s13)
def s15 : Cert := (b s14 s14)
def s16 : Cert := (b s4 s4)
def s17 : Cert := (b l s16)
def s18 : Cert := (b s17 s17)
def s19 : Cert := (b s18 s18)
def s20 : Cert := (b s1 s10)
def s21 : Cert := (b l s20)
def s22 : Cert := (b s2 l)
def s23 : Cert := (b s1 s2)
def s24 : Cert := (b l s23)
def s25 : Cert := (b s2 s2)
def s26 : Cert := (b l s25)
def s27 : Cert := (b l s21)
def s28 : Cert := (b l s3)
def s29 : Cert := (b l s17)
def s30 : Cert := (b s10 s10)
def s31 : Cert := (b l s30)
def s32 : Cert := (b s2 s4)
def s33 : Cert := (b s1 s22)
def s34 : Cert := (b s33 s33)
def s35 : Cert := (b s22 s1)
def s36 : Cert := (b s22 s22)
def s37 : Cert := (b s5 l)
def s38 : Cert := (b s3 l)
def s39 : Cert := (b s38 s22)
def s40 : Cert := (b s16 l)
def s41 : Cert := (b s30 s30)
def s42 : Cert := (b s41 l)
def s43 : Cert := (b s11 l)
def s44 : Cert := (b s10 s1)
def s45 : Cert := (b s4 s44)
def s46 : Cert := (b s2 s1)
def s47 : Cert := (b s25 s4)
def s48 : Cert := (b s5 s5)
def s49 : Cert := (b s4 l)
def s50 : Cert := (b s1 s4)
def s51 : Cert := (b s13 s13)
def s52 : Cert := (b l s22)
def s53 : Cert := (b s40 s10)
def s54 : Cert := (b s53 s53)
def s55 : Cert := (b s46 s46)
def s56 : Cert := (b s4 s16)
def s57 : Cert := (b s25 s16)
def s58 : Cert := (b s1 s46)
def s59 : Cert := (b s10 s25)
def s60 : Cert := (b s46 s4)
def s61 : Cert := (b s23 s16)
def s62 : Cert := (b s10 s22)
def s63 : Cert := (b s1 s25)
def s64 : Cert := (b s16 s16)
def s65 : Cert := (b s4 s20)
def s66 : Cert := (b s32 s32)
def s67 : Cert := (b l s64)
def s68 : Cert := (b s13 s2)
def s69 : Cert := (b s25 s25)
def s70 : Cert := (b s13 l)
def s71 : Cert := (b s16 s45)
def s72 : Cert := (b s55 l)
def s73 : Cert := (b s10 l)
def s74 : Cert := (b l s73)
def s75 : Cert := (b s20 l)
def s76 : Cert := (b s30 l)
def s77 : Cert := (b s76 s10)
def s78 : Cert := (b l s76)
def s79 : Cert := (b s1 s5)
def s80 : Cert := (b s1 s16)
def s81 : Cert := (b s80 s26)
def s82 : Cert := (b s46 l)
def s83 : Cert := (b s4 s1)
def s84 : Cert := (b s4 s2)
def s85 : Cert := (b s25 l)
def s86 : Cert := (b s5 s2)
def s87 : Cert := (b s12 s2)
def s88 : Cert := (b s16 s64)
def s89 : Cert := (b s3 s2)
def s90 : Cert := (b s4 s25)
def s91 : Cert := (b s1 s13)
def s92 : Cert := (b l s49)
def s93 : Cert := (b s64 s80)
def s94 : Cert := (b s2 s16)
def s95 : Cert := (b s20 s20)
def s96 : Cert := (b s10 s2)
def s97 : Cert := (b s84 s84)
def s98 : Cert := (b s17 s5)
def s99 : Cert := (b s20 s30)
def s100 : Cert := (b s50 s50)
def s101 : Cert := (b s56 s80)
def s102 : Cert := (b s80 s17)
def s103 : Cert := (b s23 s4)
def s104 : Cert := (b s17 s3)
def s105 : Cert := (b s26 s2)
def s106 : Cert := (b s10 s46)
def s107 : Cert := (b s25 s48)
def s108 : Cert := (b s22 s10)
def s109 : Cert := (b s30 s108)
def s110 : Cert := (b s4 s23)
def s111 : Cert := (b s11 s16)
def s112 : Cert := (b s16 s97)
def s113 : Cert := (b s14 s2)
def s114 : Cert := (b s20 s16)
def s115 : Cert := (b s64 l)
def s116 : Cert := (b s4 s10)
def s117 : Cert := (b s44 s30)
def s118 : Cert := (b s116 s16)
def s119 : Cert := (b s16 s55)
def s120 : Cert := (b s76 s72)
def s121 : Cert := (b s16 s30)
def s122 : Cert := (b s40 s121)
def s123 : Cert := (b s40 s40)
def s124 : Cert := (b s17 s2)
def s125 : Cert := (b s46 s22)
def s126 : Cert := (b l s50)
def s127 : Cert := (b s1 s31)
def s128 : Cert := (b s127 s4)
def s129 : Cert := (b s16 s41)
def s130 : Cert := (b s44 s44)
def s131 : Cert := (b s17 s1)
def s132 : Cert := (b l s40)
def s133 : Cert := (b s73 s85)
def s134 : Cert := (b s44 l)
def s135 : Cert := (b l s134)
def s136 : Cert := (b s13 s1)
def s137 : Cert := (b s40 s64)
def s138 : Cert := (b s1 s40)
def s139 : Cert := (b s25 s1)
def s140 : Cert := (b s16 s1)
def s141 : Cert := (b s76 s40)
def s142 : Cert := (b s10 s40)
def s143 : Cert := (b s16 s84)
def s144 : Cert := (b s60 l)
def s145 : Cert := (b s141 s78)
def s146 : Cert := (b s123 s123)
def s147 : Cert := (b s116 l)
def s148 : Cert := (b s78 s1)
def s149 : Cert := (b s148 s148)
def s150 : Cert := (b s149 l)
def s151 : Cert := (b s1 s23)
def s152 : Cert := (b s73 l)
def s153 : Cert := (b s4 s46)
def s154 : Cert := (b s10 s31)
def s155 : Cert := (b s132 s1)
def s156 : Cert := (b l s83)
def s157 : Cert := (b s2 s13)
def s158 : Cert := (b l s80)
def s159 : Cert := (b s1 s30)
def s160 : Cert := (b s16 s25)
def s161 : Cert := (b s84 l)
def s162 : Cert := (b s10 s49)
def s163 : Cert := (b s49 s85)
def s164 : Cert := (b s85 s85)
def s165 : Cert := (b s26 s5)
def s166 : Cert := (b s26 s26)
def s167 : Cert := (b s10 s85)
def s168 : Cert := (b s58 s58)
def s169 : Cert := (b s63 s26)
def s170 : Cert := (b s1 s92)
def s171 : Cert := (b s25 s46)
def s172 : Cert := (b s2 s5)
def s173 : Cert := (b s16 s117)
def s174 : Cert := (b s102 s102)
def s175 : Cert := (b s136 s46)
def s176 : Cert := (b s4 s30)
def s177 : Cert := (b s94 s17)
def s178 : Cert := (b s159 s17)
def s179 : Cert := (b s124 s124)
def s180 : Cert := (b l s116)
def s181 : Cert := (b s97 l)
def s182 : Cert := (b s130 l)
def s183 : Cert := (b s80 s12)
def s184 : Cert := (b s31 s17)
def s185 : Cert := (b s116 s116)
def s186 : Cert := (b s16 s130)
def s187 : Cert := (b s40 s49)
def s188 : Cert := (b s1 s44)
def s189 : Cert := (b l s152)
def s190 : Cert := (b s130 s130)
def s191 : Cert := (b s108 s108)
def s192 : Cert := (b s36 s36)
def s193 : Cert := (b s16 s116)
def s194 : Cert := (b s44 s2)
def s195 : Cert := (b s57 s80)
def s196 : Cert := (b s10 s105)
def s197 : Cert := (b s63 s2)
def s198 : Cert := (b s1 s167)
def s199 : Cert := (b s1 s74)
def s200 : Cert := (b s49 s40)
def s201 : Cert := (b l s46)
def s202 : Cert := (b s80 s5)
def s203 : Cert := (b s16 s4)
def s204 : Cert := (b s31 s2)
def s205 : Cert := (b s73 s40)
def s206 : Cert := (b s56 s17)
def s207 : Cert := (b l s44)
def s208 : Cert := (b s92 s1)
def s209 : Cert := (b s123 s141)
def s210 : Cert := (b s136 s136)
def s211 : Cert := (b s80 s21)
def s212 : Cert := (b s108 s36)
def s213 : Cert := (b s49 s10)
def s214 : Cert := (b s121 s80)
def s215 : Cert := (b s40 s159)
def s216 : Cert := (b s16 s44)
def s217 : Cert := (b s16 s212)
def s218 : Cert := (b s19 s19)
def s219 : Cert := (b s5 s1)
def s220 : Cert := (b s85 s40)
def s221 : Cert := (b s10 s82)
def s222 : Cert := (b s23 s23)
def s223 : Cert := (b l s147)
def s224 : Cert := (b s49 s1)
def s225 : Cert := (b s44 s4)
def s226 : Cert := (b s37 s22)
def s227 : Cert := (b s85 s10)
def s228 : Cert := (b l s84)
def s229 : Cert := (b s204 s86)
def s230 : Cert := (b s182 s40)
def s231 : Cert := (b s124 s131)
def s232 : Cert := (b s17 l)
def s233 : Cert := (b s31 l)
def s234 : Cert := (b s185 l)
def s235 : Cert := (b s10 s5)
def s236 : Cert := (b s10 s219)
def s237 : Cert := (b s2 s44)
def s238 : Cert := (b s63 s5)
def s239 : Cert := (b s114 s17)
def s240 : Cert := (b s111 s17)
def s241 : Cert := (b s80 s2)
def s242 : Cert := (b s12 s1)
def s243 : Cert := (b s21 s1)
def s244 : Cert := (b s80 s3)
def s245 : Cert := (b s64 s17)
def s246 : Cert := (b s26 s1)
def s247 : Cert := (b s76 s1)
def s248 : Cert := (b s40 s1)
def s249 : Cert := (b s232 s232)
end Erdos1017.MiddleE2LargeUniversal.FixedPoint.Cov
