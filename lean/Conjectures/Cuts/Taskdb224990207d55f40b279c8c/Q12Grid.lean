import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Fac0Inputs
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.BridgeAndCheck
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Mesh
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12Reg
import Conjectures.Cuts.Taskdb224990207d55f40b279c8c.Q12KnotsA

noncomputable section
namespace Even4AP.Q12Checks
open Finset Polynomial PrimePowerAP PrimePowerAP.Packing PrimePowerAP.WordOps PrimePowerAP.LaneTools
open PrimePowerAP.BinTransfer PrimePowerAP.HistTile PrimePowerAP.HistBank PrimePowerAP.Mesh
open PrimePowerAP.Registers PrimePowerAP.NodeMoments PrimePowerAP.CellPages PrimePowerAP.KnotGrid
open PrimePowerAP.CubicEnvelope PrimePowerAP.Thresholds PrimePowerAP.Boxes PrimePowerAP.TileEdges
open Even4AP.NodeCertEven Even4AP.CellCheckEven Even4AP.AnalyticTail Even4AP.PeriodEven
open Even4AP.Q12Mesh Even4AP.Q12Reg
open PrimePowerAP.Edges PrimePowerAP.FiniteBand PrimePowerAP.MomentWords
open Conjectures.Goldbach.GmUnsmoothPsiApAux

private abbrev gridCells12 : Nat := 650529

/-- Unpack the four unsigned fields into the knot-grid layout used by the page and class checks. -/
def K12 (p : Nat) : Nat := Even4AP.Q12KnotsA.K12 p

-- ============================================================================
-- 1. Cubic page verification at q = 12, R = 2^20 (10,165 pages, depth 14)
-- ============================================================================
def baseline12 (s : Reg) (upper : Bool) : ℤ :=
  let r : ℤ := (Even4AP.rate 12 : ℕ)
  let j : ℤ := Even4AP.capBin 12
  let b := Boxes.sub ⟨j, j + 1⟩ (Boxes.point r)
  let offsets := Boxes.times ((cap : ℤ) * Center.F) (Boxes.add (Boxes.times s.mass b) ⟨s.ll, s.lu⟩)
  if upper then offsets.lo else offsets.hi

def model12 (s : Reg) (upper : Bool) (x j sh : ℤ) : ℤ :=
  let r : ℤ := (Even4AP.rate 12 : ℕ)
  let f : ℤ := fac 12
  let h : ℤ := Rank.numerator
  let d : ℤ := Even4AP.allowance 12
  if upper then f * sh + 840 * h * (x * (s.iu * (j + 1 - r)) - baseline12 s true) + 840 * f * (s.nz * d + 13) * (j + 1)
  else f * sh + 840 * h * (x * (s.il * (j - r)) - baseline12 s false) - 840 * f * s.nz * d * (j + 1)

def staticPart12 (t : TableExt12) (x j : ℕ) : Boxes.Box :=
  let s := t.data (x / cap)
  enclosureEven 12 j s.nz ⟨0, 0⟩ (centerUse (Even4AP.rate 12) cap x j (Even4AP.capBin 12) s)

private theorem splitBox12 {a x j : ℕ} (t : TableExt12) (hx : x ≤ 12000000000000) (hj : logBin (Even4AP.rate 12) x = j) :
    (boxEven 12 a x).lo = (fac 12 : ℤ) * (ShortInt.shortBox (Even4AP.rate 12) 12 cap a j).lo + (staticPart12 t x j).lo ∧
    (boxEven 12 a x).hi = (fac 12 : ℤ) * (ShortInt.shortBox (Even4AP.rate 12) 12 cap a j).hi + (staticPart12 t x j).hi := by
  have hb : x / cap ≤ 12000 := Nat.div_le_div_right hx
  let s := record (Even4AP.rate 12) (x / cap)
  have cen : centerUse (Even4AP.rate 12) cap x j (Even4AP.capBin 12) s = Center.center (Even4AP.rate 12) cap x := by
    rw [← hj, ← pin_constants12.2.1]; exact Registers.center_use (Even4AP.rate 12) cap x
  have nz : s.nz = (Long.nonzeroDivs cap x).card := Registers.nz_use (Even4AP.rate 12) cap x
  simp only [boxEven, hj, staticPart12, t.correct _ hb]
  change _ = _ + (enclosureEven 12 j s.nz ⟨0, 0⟩ (centerUse (Even4AP.rate 12) cap x j (Even4AP.capBin 12) s)).lo ∧
    _ = _ + (enclosureEven 12 j s.nz ⟨0, 0⟩ (centerUse (Even4AP.rate 12) cap x j (Even4AP.capBin 12) s)).hi
  rw [cen, nz]
  simp only [enclosureEven, mul_zero, zero_add]
  constructor <;> ring

private theorem model12_eq (t : TableExt12) {x j : ℕ} (hx : x / cap ≤ 12000) (which : Bool) (sh : ℤ)
    {s : Reg} (r : t.data (x / cap) = s) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model12 s which x j sh = (fac 12 : ℤ) * sh + (if which then (staticPart12 t x j).hi else (staticPart12 t x j).lo) := by
  have pos : (0 : ℤ) ≤ x := Int.natCast_nonneg _
  have cp : (0 : ℤ) ≤ (cap : ℤ) * Center.F := by decide
  cases which <;>
    simp only [model12, staticPart12, r, enclosureEven, Registers.centerUse, baseline12,
      Boxes.sub, Boxes.add, Boxes.neg, Boxes.point, Boxes.posProd, Boxes.times,
      il, iu, cp, pos, ite_true, ite_false, Bool.false_eq_true, mul_zero, zero_add] <;> ring

private theorem model12_mono (s : Reg) (upper : Bool) (x y j sh : ℤ)
    (xy : x ≤ y) (lj : ((Even4AP.rate 12 : ℕ) : ℤ) ≤ j) (il : 0 ≤ s.il) (iu : 0 ≤ s.iu) :
    model12 s upper x j sh ≤ model12 s upper y j sh := by
  have h : (0 : ℤ) ≤ 840 * Rank.numerator := by positivity
  have left := mul_le_mul_of_nonneg_right xy (mul_nonneg il (sub_nonneg.mpr lj))
  have right := mul_le_mul_of_nonneg_right xy (mul_nonneg iu (show 0 ≤ j + 1 - ((Even4AP.rate 12 : ℕ) : ℤ) by omega))
  cases upper <;> simp only [model12, Bool.false_eq_true, ite_false, ite_true]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right left (baseline12 s false)) h]
  · linarith only [mul_le_mul_of_nonneg_left (sub_le_sub_right right (baseline12 s true)) h]

def margin12 (sd : ℤ) (s : Reg) (upper : Bool) (l u short : Line) (start i : ℤ) : ℤ :=
  let d : ℤ := den 12
  let h : ℤ := (12 : ℕ).totient
  let r : ℤ := (Even4AP.rate 12 : ℕ)
  let j := start + 4 * i
  let cost := sd * (j + 5)
  let budget := d * h * CubicEnvelope.val l i * r
  if upper then budget - (h * model12 s true (CubicEnvelope.val u i) (j + 4) (CubicEnvelope.val short i) - CubicEnvelope.val l i * d) * cost
  else budget - (CubicEnvelope.val u i * d - h * model12 s false (CubicEnvelope.val l i) j (CubicEnvelope.val short i)) * cost

def nodeTerms12 (s : Reg) (upper : Bool) (x sh : Line) (start : ℤ) : Quad :=
  let f : ℤ := fac 12
  let H : ℤ := 840 * Rank.numerator
  let R : ℤ := (Even4AP.rate 12 : ℕ)
  let offset : ℤ := if upper then start + 5 else start + 1
  let j : ℤ := if upper then (start + 5) - R else start - R
  let w := H * (if upper then s.iu else s.il)
  let correction : ℤ := if upper then 840 * f * (s.nz * (Even4AP.allowance 12 : ℤ) + 13)
    else -(840 * f * s.nz * (Even4AP.allowance 12))
  ⟨f * sh.first + w * x.first * j - H * baseline12 s upper + correction * offset,
   f * sh.step + w * (4 * x.first + x.step * j) + 4 * correction,
   4 * w * x.step⟩

def coefficientsAt12 (sd : ℤ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) : Coeff :=
  let d : ℤ := den 12
  let h : ℤ := (12 : ℕ).totient
  let budget := d * h * ((Even4AP.rate 12 : ℕ) : ℤ)
  let j := start + 5
  let v := nodeTerms12 s upper (if upper then u else l) sh start
  let r := if upper then (⟨h * v.a - l.first * d, h * v.b - l.step * d, h * v.c⟩ : Quad)
    else ⟨u.first * d - h * v.a, u.step * d - h * v.b, -(h * v.c)⟩
  ⟨6 * (budget * l.first - sd * j * r.a),
   6 * (budget * l.step - sd * (j * r.b + 4 * r.a)),
   -(6 * sd * (j * r.c + 4 * r.b)),
   -(6 * sd * 4 * r.c)⟩

private theorem coefficientsAt12_eq (sd : ℤ) (s : Reg) (upper : Bool) (l u sh : Line) (j i : ℤ) :
    polynomial (coefficientsAt12 sd s upper l u sh j) i = 6 * margin12 sd s upper l u sh j i := by
  cases upper <;>
    simp only [polynomial, coefficientsAt12, nodeTerms12, margin12, model12,
      CubicEnvelope.val, ite_true, ite_false, Bool.false_eq_true] <;> congr 1 <;> ring

def cubicTest12 (sd : ℤ) (s : Reg) (upper : Bool) (l u sh : Line) (start : ℤ) (n : ℕ) : Bool :=
  decide (0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ lower (coefficientsAt12 sd s upper l u sh start) n)

private theorem cubicTest12_ok {n i : ℕ} (sd : ℤ) (s : Reg) (u : Bool) (l h sh : Line) (j : ℤ)
    (hi : i ≤ n) (ok : cubicTest12 sd s u l h sh j n = true) :
    0 ≤ s.il ∧ 0 ≤ s.iu ∧ 0 ≤ margin12 sd s u l h sh j i := by
  obtain ⟨small, big, v⟩ := of_decide_eq_true ok
  have z := v.trans (lower_le _ (Int.natCast_nonneg i) (by exact_mod_cast hi))
  rw [coefficientsAt12_eq] at z
  exact ⟨small, big, by omega⟩

def first12 (s : ℕ) : ℕ := node12 s - 1
def last12 (s n : ℕ) : ℕ := node12 s + 1 + n * upStep12 (node12 (s + n))
def lowerLine12 (s : ℕ) : Line := ⟨(first12 s : ℤ), (downStep12 (node12 s) : ℤ)⟩
def upperLine12 (s n : ℕ) : Line :=
  let e : ℤ := upStep12 (node12 (s + n))
  ⟨(node12 s : ℤ) + 1 + e, e⟩

def rows12 (d : ℕ → Reg) (s n : ℕ) (p : Reg → Bool) : Bool :=
  (List.range n).all fun i => p (d (s + i))

def rangeTests12 (K : ℕ → ℕ) (t : TableExt12) (s n : ℕ) : Bool :=
  let lo := first12 s
  let sd : ℤ := Even4AP.slabDen lo
  let up := last12 s n
  let start := lo / cap
  let stop := up / cap
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ up ≤ 12000000000000 ∧ (Even4AP.rate 12 : ℕ) ≤ Even4AP.nodeBin 12 s) &&
    (List.range (stop + 1 - start)).all (fun i =>
      cubicTest12 sd (t.data (start + i)) false (lowerLine12 s) (upperLine12 s n) (RangeEnvelope.shortLine K s false) (Even4AP.nodeBin 12 s) (n - 1) &&
      cubicTest12 sd (t.data (start + i)) true (lowerLine12 s) (upperLine12 s n) (RangeEnvelope.shortLine K s true) (Even4AP.nodeBin 12 s) (n - 1))

def fastRangeTests12 (K : ℕ → ℕ) (t : TableExt12) (s n : ℕ) : Bool :=
  ClassProduct.force (value12 (Even4AP.nodeBin 12 s)) fun a =>
  ClassProduct.force (value12 (Even4AP.nodeBin 12 (s + n))) fun b =>
  ClassProduct.force (downStep12 a) fun d =>
  ClassProduct.force (upStep12 b) fun e =>
  ClassProduct.force (K (s / 64)) fun v =>
  let lo := a - 1
  ClassProduct.force (Even4AP.slabDen lo) fun sdN =>
  let sd : ℤ := sdN
  let top := a + 1 + n * e
  let l : Line := ⟨lo, d⟩
  let u : Line := ⟨(a : ℤ) + 1 + e, e⟩
  let start := lo / cap
  let stop := top / cap
  let j := Even4AP.nodeBin 12 s
  decide (Nat.mod s 64 + n ≤ 64 ∧ 3 ≤ lo ∧ top ≤ 12000000000000 ∧ (Even4AP.rate 12 : ℕ) ≤ j) &&
    rows12 t.data start (stop + 1 - start) (fun reg =>
      cubicTest12 sd reg false l u (CombinedPage.affine v (Nat.mod s 64) false) j (n - 1) &&
      cubicTest12 sd reg true l u (CombinedPage.affine v (Nat.mod s 64) true) j (n - 1))

theorem fastRangeTests12_eq (K : ℕ → ℕ) (t : TableExt12) (s n : ℕ) :
    fastRangeTests12 K t s n = rangeTests12 K t s n := by
  have hva : value12 (Even4AP.nodeBin 12 s) = node12 s := value12_eq _
  have hvb : value12 (Even4AP.nodeBin 12 (s + n)) = node12 (s + n) := value12_eq _
  simp only [fastRangeTests12, rangeTests12, rows12, ClassProduct.force_eq, hva, hvb,
    first12, last12, lowerLine12, upperLine12, RangeEnvelope.shortLine, CombinedPage.affine]
  rfl

def extent12 (p : ℕ) : ℕ := min 64 (gridCells12 - 64 * p)
def pageTest12 (K : ℕ → ℕ) (t : TableExt12) (p n : ℕ) : Bool :=
  (List.range n).all fun j => fastRangeTests12 K t (64 * (p + j)) (extent12 (p + j))
abbrev PageOK12 (K : ℕ → ℕ) (t : TableExt12) (p n : ℕ) : Prop :=
  ∀ j, p ≤ j → j < p + n → rangeTests12 K t (64 * j) (extent12 j) = true

theorem page_ok12 {p n : ℕ} {K : ℕ → ℕ} {t : TableExt12} (ok : pageTest12 K t p n = true) : PageOK12 K t p n := by
  intro j lo hi
  have v := List.all_eq_true.mp ok (j - p) (List.mem_range.mpr (by omega))
  simpa only [fastRangeTests12_eq, Nat.add_sub_of_le lo] using v

theorem page_join12 {s n m : ℕ} {K : ℕ → ℕ} {t : TableExt12}
    (l : PageOK12 K t s n) (r : PageOK12 K t (s + n) m) : PageOK12 K t s (n + m) := by
  intro i lo hi
  by_cases small : i < s + n
  · exact l i lo small
  · exact r i (by omega) (by omega)

noncomputable def checked12 (a i : ℕ) : Prop :=
  let l := node12 i
  let u := node12 (i + 1)
  3 ≤ l ∧ l ≤ u ∧ u ≤ 12000000000000 ∧
    testEven (Even4AP.slabDen l) (12 : ℕ).totient (den 12) (Even4AP.rate 12 : ℕ) (logBin (Even4AP.rate 12) u) l u
      (boxEven 12 a l).lo (boxEven 12 a u).hi = true

structure Certificate12 (i low high : ℕ) : Prop where
  valid : ∀ a,
    ((low : ℤ) - bias ≤ (ShortInt.shortBox (Even4AP.rate 12) 12 cap a (Even4AP.nodeBin 12 i)).lo) →
    ((ShortInt.shortBox (Even4AP.rate 12) 12 cap a (Even4AP.nodeBin 12 (i + 1))).hi ≤ (high : ℤ) - bias) →
    checked12 a i

private theorem test_mono12 {sd h d r j l u f a b sl su cl cu : ℤ}
    (hf : 0 ≤ f) (hh : 0 ≤ h) (hj : 0 ≤ sd * (j + 1)) (lo : a ≤ sl) (hi : su ≤ b)
    (ok : testEven sd h d r j l u (f * a + cl) (f * b + cu) = true) :
    testEven sd h d r j l u (f * sl + cl) (f * su + cu) = true := by
  simp only [testEven, decide_eq_true_eq] at ok ⊢
  have p1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left lo hf) hh
  have p2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hi hf) hh
  exact ⟨(mul_le_mul_of_nonneg_right (by linarith only [p1]) hj).trans ok.1,
    (mul_le_mul_of_nonneg_right (by linarith only [p2]) hj).trans ok.2⟩

private theorem shrink_den12 {sd1 sd2 h d r j l u lo hi : ℤ}
    (hs1 : 0 < sd1) (hs12 : sd1 ≤ sd2) (hj : 0 < j + 1) (hr : 0 ≤ d * h * l * r)
    (ok : testEven sd2 h d r j l u lo hi = true) : testEven sd1 h d r j l u lo hi = true := by
  simp only [testEven, decide_eq_true_eq] at ok ⊢
  have hdiff : sd1 * (j + 1) ≤ sd2 * (j + 1) := mul_le_mul_of_nonneg_right hs12 hj.le
  have h1p : 0 < sd1 * (j + 1) := mul_pos hs1 hj
  constructor
  · by_cases hx : 0 ≤ u * d - h * lo
    · exact (mul_le_mul_of_nonneg_left hdiff hx).trans ok.1
    · push_neg at hx; exact (mul_neg_of_neg_of_pos hx h1p).le.trans hr
  · by_cases hy : 0 ≤ h * hi - l * d
    · exact (mul_le_mul_of_nonneg_left hdiff hy).trans ok.2
    · push_neg at hy; exact (mul_neg_of_neg_of_pos hy h1p).le.trans hr

private theorem extremal12 {h d r k l u x y lo actL actU hi : ℤ}
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hr : 0 ≤ r) (hk : 0 ≤ k)
    (lx : l ≤ x) (yu : y ≤ u) (lb : lo ≤ actL) (ub : actU ≤ hi)
    (a : 0 ≤ d * h * l * r - (u * d - h * lo) * k) (b : 0 ≤ d * h * l * r - (h * hi - l * d) * k) :
    (y * d - h * actL) * k ≤ d * h * x * r ∧ (h * actU - x * d) * k ≤ d * h * x * r := by
  have cost := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lx (mul_nonneg hd hh)) hr
  have riskL := mul_le_mul_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_right yu hd) (mul_le_mul_of_nonneg_left lb hh)) hk
  have riskU := mul_le_mul_of_nonneg_right (sub_le_sub (mul_le_mul_of_nonneg_left ub hh) (mul_le_mul_of_nonneg_right lx hd)) hk
  exact ⟨riskL.trans ((sub_nonneg.mp a).trans cost), riskU.trans ((sub_nonneg.mp b).trans cost)⟩

private theorem rangeTests12_sound {s n i : ℕ} (K : ℕ → ℕ) (t : TableExt12)
    (facts : ∀ k ≤ n, EdgeFacts12 (Even4AP.nodeBin 12 (s + k)))
    (ok : rangeTests12 K t s n = true) (hi : i < n) :
    Certificate12 (s + i) (level K false (s + i)) (level K true (s + i)) := by
  simp only [rangeTests12, Bool.and_eq_true_iff, decide_eq_true_eq] at ok
  obtain ⟨⟨inside, ge, top, jb⟩, table⟩ := ok
  let x := node12 (s + i)
  let y := node12 (s + (i + 1))
  let jl := Even4AP.nodeBin 12 (s + i)
  let ju := Even4AP.nodeBin 12 (s + (i + 1))
  have point (k : ℕ) (hk : k ≤ n) := node12_bounds facts k hk
  have left := point i hi.le
  have right := point (i + 1) hi
  have globalRange (k : ℕ) (hk : k ≤ n) : first12 s ≤ node12 (s + k) ∧ node12 (s + k) ≤ last12 s n := by
    have edge := point k hk
    exact ⟨(Nat.le_add_right _ _).trans edge.1, edge.2.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hk) _)⟩
  have A := globalRange i hi.le
  have B := globalRange (i + 1) hi
  have select (z : ℕ) (hz : first12 s ≤ z ∧ z ≤ last12 s n) :=
    List.all_eq_true.mp table (z / cap - first12 s / cap) (List.mem_range.mpr (by
      have low := Nat.div_le_div_right (c := cap) hz.1
      have high := Nat.div_le_div_right (c := cap) hz.2
      omega))
  have testL := select x A
  have testU := select y B
  have qL : first12 s / cap ≤ x / cap := Nat.div_le_div_right A.1
  have qU : first12 s / cap ≤ y / cap := Nat.div_le_div_right B.1
  simp only [Nat.add_sub_of_le qL, Bool.and_eq_true_iff] at testL
  simp only [Nat.add_sub_of_le qU, Bool.and_eq_true_iff] at testU
  obtain ⟨la, lb, lo⟩ := cubicTest12_ok _ _ _ _ _ _ _ (by omega : i ≤ n - 1) testL.1
  obtain ⟨ua, ub, up⟩ := cubicTest12_ok _ _ _ _ _ _ _ (by omega : i ≤ n - 1) testU.2
  have ix : (Even4AP.nodeBin 12 s : ℤ) + 4 * i = (jl : ℤ) := by dsimp [jl, Even4AP.nodeBin]; push_cast; ring
  have ux : (jl : ℤ) + 4 = (ju : ℤ) := by dsimp [jl, ju, Even4AP.nodeBin]; push_cast; ring
  have cost : (jl : ℤ) + 5 = (ju : ℤ) + 1 := by omega
  simp only [margin12, ite_true, Bool.false_eq_true, ite_false, ix, ux, cost, RangeEnvelope.shortLine_eq _ _ inside hi] at lo up
  have lower : CubicEnvelope.val (lowerLine12 s) i ≤ (x : ℤ) := by
    simpa only [lowerLine12, first12, CubicEnvelope.val, Nat.cast_add, Nat.cast_mul, mul_comm (i : ℤ)] using (Int.ofNat_le.mpr left.1)
  have upper : (y : ℤ) ≤ CubicEnvelope.val (upperLine12 s n) i := by
    have z := Int.ofNat_le.mpr right.2; push_cast at z; dsimp [upperLine12, CubicEnvelope.val, y]; linarith only [z]
  have rl : ((Even4AP.rate 12 : ℕ) : ℤ) ≤ jl := by exact_mod_cast jb.trans (show Even4AP.nodeBin 12 s ≤ jl by dsimp [jl, Even4AP.nodeBin]; omega)
  have ru : ((Even4AP.rate 12 : ℕ) : ℤ) ≤ ju := by omega
  have hxdiv : x / cap ≤ 12000 := Nat.div_le_div_right (A.2.trans top)
  have hydiv : y / cap ≤ 12000 := Nat.div_le_div_right (B.2.trans top)
  have l := model12_mono (t.data (x / cap)) false _ _ _ ((level K false (s + i) : ℤ) - bias) lower rl la lb
  have u := model12_mono (t.data (y / cap)) true _ _ _ ((level K true (s + i) : ℤ) - bias) upper ru ua ub
  rw [model12_eq t hxdiv false _ rfl la lb] at l
  rw [model12_eq t hydiv true _ rfl ua ub] at u
  let sdPage : ℤ := Even4AP.slabDen (first12 s)
  have hsdP : 0 ≤ sdPage * ((ju : ℤ) + 1) := by have := Even4AP.slabDen_pos (first12 s); positivity
  have finals := extremal12 (h := ((12 : ℕ).totient : ℤ)) (d := (den 12 : ℤ)) (r := ((Even4AP.rate 12 : ℕ) : ℤ))
    (k := sdPage * ((ju : ℤ) + 1)) (by positivity) (by positivity) (by positivity) hsdP lower upper l u lo up
  have bl : logBin (Even4AP.rate 12) x = jl := (facts i hi.le).bin
  have bu : logBin (Even4AP.rate 12) y = ju := (facts (i + 1) hi).bin
  have xy : x ≤ y := by
    change Edges.up (atIndex seed12 jl).1 ≤ Edges.up (atIndex seed12 ju).1
    rw [(facts i hi.le).edge, (facts (i + 1) hi).edge]
    exact ideal_mono _ (by dsimp [jl, ju, Even4AP.nodeBin]; omega)
  have hanti : Even4AP.slabDen x ≤ Even4AP.slabDen (first12 s) := Even4AP.slabDen_antitone A.1
  have htest0 : testEven sdPage (12 : ℕ).totient (den 12) (Even4AP.rate 12 : ℕ) ju x y
      ((fac 12 : ℤ) * ((level K false (s + i) : ℤ) - bias) + (staticPart12 t x jl).lo)
      ((fac 12 : ℤ) * ((level K true (s + i) : ℤ) - bias) + (staticPart12 t y ju).hi) = true := by
    simp only [testEven, decide_eq_true_eq]; exact finals
  have htest := shrink_den12 (sd1 := (Even4AP.slabDen x : ℤ)) (sd2 := sdPage)
    (by exact_mod_cast Even4AP.slabDen_pos x) (by dsimp only [sdPage]; exact_mod_cast hanti : (Even4AP.slabDen x : ℤ) ≤ sdPage)
    (by positivity : (0 : ℤ) < (ju : ℤ) + 1) (by positivity) htest0
  constructor
  intro a hlo hhi
  have hx_le : x ≤ 12000000000000 := xy.trans (B.2.trans top)
  have hy_le : y ≤ 12000000000000 := B.2.trans top
  have sbl := (splitBox12 (a := a) t hx_le bl).1
  have sbu := (splitBox12 (a := a) t hy_le bu).2
  have hsd_x : (0 : ℤ) ≤ (Even4AP.slabDen x : ℤ) * ((ju : ℤ) + 1) := by have := Even4AP.slabDen_pos x; positivity
  have hok := test_mono12 (by positivity : (0 : ℤ) ≤ fac 12) (by positivity : (0 : ℤ) ≤ (12 : ℕ).totient) hsd_x hlo hhi htest
  refine ⟨ge.trans A.1, xy, hy_le, ?_⟩
  change testEven (Even4AP.slabDen x) (12 : ℕ).totient (den 12) (Even4AP.rate 12 : ℕ) (logBin (Even4AP.rate 12) y) x y (boxEven 12 a x).lo (boxEven 12 a y).hi = true
  rw [bu, sbl, sbu]; exact hok

structure Grid12 where
  lo : ℕ
  hi : ℕ
  cert : ∀ i < gridCells12, Certificate12 i (level K12 false i) (level K12 true i)
  lo_eq : lo = packed 96 gridCells12 (level K12 false)
  hi_eq : hi = packed 96 gridCells12 (level K12 true)

noncomputable def mkGrid12 (all : PageOK12 K12 tableExt12 0 10165)
    (cLo : {v : ℕ // v = cut 96 gridCells12 0 (prefixWords 96 K12 false 14 0 10165)})
    (cHi : {v : ℕ // v = cut 96 gridCells12 0 (prefixWords 96 K12 true 14 0 10165)}) : Grid12 := by
  have hwLo : cLo.val = packed 96 gridCells12 (level K12 false) := by
    rw [cLo.property, prefixWords_eq (by decide : 0 < 96) K12 false 14 0 10165 (by decide), cut_eq]
    · simp
    · intro i _
      exact (bounded K12 false _).trans_le (by decide : limit ≤ 2 ^ 96)
    · decide
  have hwHi : cHi.val = packed 96 gridCells12 (level K12 true) := by
    rw [cHi.property, prefixWords_eq (by decide : 0 < 96) K12 true 14 0 10165 (by decide), cut_eq]
    · simp
    · intro i _
      exact (bounded K12 true _).trans_le (by decide : limit ≤ 2 ^ 96)
    · decide
  have cert (i : ℕ) (hi : i < gridCells12) : Certificate12 i (level K12 false i) (level K12 true i) := by
    let p := i / 64
    let r := Nat.mod i 64
    have hdm : 64 * p + r = i := Nat.div_add_mod i 64
    have hiN : i < 650529 := hi
    have hp : p < 10165 := by dsimp [p]; omega
    have gate := all p (Nat.zero_le _) (by simpa only [Nat.zero_add] using hp)
    have hr : r < extent12 p := by dsimp [r, p, extent12, gridCells12]; omega
    have hfacts (k : ℕ) (hk : k ≤ extent12 p) : EdgeFacts12 (Even4AP.nodeBin 12 (64 * p + k)) :=
      pins12_ok (64 * p + k) (by change 64 * p + k ≤ 650529; dsimp [extent12, gridCells12] at hk; omega)
    have hc := rangeTests12_sound K12 tableExt12 hfacts gate hr
    simpa only [hdm] using hc
  exact ⟨cLo.val, cHi.val, cert, hwLo, hwHi⟩

private abbrev P12 := PageOK12 K12 tableExt12
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v0 : P12 0 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v1 : P12 64 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v2 : P12 128 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v3 : P12 192 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v4 : P12 256 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v5 : P12 320 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v6 : P12 384 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v7 : P12 448 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v8 : P12 512 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v9 : P12 576 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v10 : P12 640 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v11 : P12 704 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v12 : P12 768 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v13 : P12 832 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v14 : P12 896 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v15 : P12 960 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v16 : P12 1024 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v17 : P12 1088 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v18 : P12 1152 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v19 : P12 1216 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v20 : P12 1280 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v21 : P12 1344 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v22 : P12 1408 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v23 : P12 1472 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v24 : P12 1536 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v25 : P12 1600 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v26 : P12 1664 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v27 : P12 1728 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v28 : P12 1792 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v29 : P12 1856 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v30 : P12 1920 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v31 : P12 1984 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v32 : P12 2048 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v33 : P12 2112 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v34 : P12 2176 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v35 : P12 2240 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v36 : P12 2304 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v37 : P12 2368 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v38 : P12 2432 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v39 : P12 2496 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v40 : P12 2560 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v41 : P12 2624 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v42 : P12 2688 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v43 : P12 2752 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v44 : P12 2816 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v45 : P12 2880 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v46 : P12 2944 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v47 : P12 3008 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v48 : P12 3072 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v49 : P12 3136 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v50 : P12 3200 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v51 : P12 3264 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v52 : P12 3328 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v53 : P12 3392 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v54 : P12 3456 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v55 : P12 3520 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v56 : P12 3584 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v57 : P12 3648 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v58 : P12 3712 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v59 : P12 3776 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v60 : P12 3840 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v61 : P12 3904 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v62 : P12 3968 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v63 : P12 4032 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v64 : P12 4096 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v65 : P12 4160 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v66 : P12 4224 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v67 : P12 4288 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v68 : P12 4352 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v69 : P12 4416 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v70 : P12 4480 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v71 : P12 4544 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v72 : P12 4608 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v73 : P12 4672 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v74 : P12 4736 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v75 : P12 4800 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v76 : P12 4864 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v77 : P12 4928 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v78 : P12 4992 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v79 : P12 5056 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v80 : P12 5120 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v81 : P12 5184 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v82 : P12 5248 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v83 : P12 5312 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v84 : P12 5376 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v85 : P12 5440 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v86 : P12 5504 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v87 : P12 5568 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v88 : P12 5632 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v89 : P12 5696 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v90 : P12 5760 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v91 : P12 5824 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v92 : P12 5888 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v93 : P12 5952 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v94 : P12 6016 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v95 : P12 6080 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v96 : P12 6144 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v97 : P12 6208 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v98 : P12 6272 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v99 : P12 6336 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v100 : P12 6400 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v101 : P12 6464 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v102 : P12 6528 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v103 : P12 6592 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v104 : P12 6656 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v105 : P12 6720 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v106 : P12 6784 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v107 : P12 6848 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v108 : P12 6912 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v109 : P12 6976 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v110 : P12 7040 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v111 : P12 7104 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v112 : P12 7168 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v113 : P12 7232 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v114 : P12 7296 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v115 : P12 7360 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v116 : P12 7424 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v117 : P12 7488 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v118 : P12 7552 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v119 : P12 7616 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v120 : P12 7680 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v121 : P12 7744 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v122 : P12 7808 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v123 : P12 7872 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v124 : P12 7936 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v125 : P12 8000 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v126 : P12 8064 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v127 : P12 8128 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v128 : P12 8192 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v129 : P12 8256 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v130 : P12 8320 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v131 : P12 8384 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v132 : P12 8448 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v133 : P12 8512 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v134 : P12 8576 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v135 : P12 8640 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v136 : P12 8704 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v137 : P12 8768 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v138 : P12 8832 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v139 : P12 8896 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v140 : P12 8960 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v141 : P12 9024 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v142 : P12 9088 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v143 : P12 9152 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v144 : P12 9216 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v145 : P12 9280 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v146 : P12 9344 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v147 : P12 9408 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v148 : P12 9472 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v149 : P12 9536 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v150 : P12 9600 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v151 : P12 9664 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v152 : P12 9728 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v153 : P12 9792 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v154 : P12 9856 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v155 : P12 9920 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v156 : P12 9984 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v157 : P12 10048 64 := page_ok12 (by decide +kernel)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem v158 : P12 10112 53 := page_ok12 (by decide +kernel)
private theorem jb0 : P12 0 128 := page_join12 v0 v1
private theorem jb1 : P12 128 128 := page_join12 v2 v3
private theorem jb2 : P12 256 128 := page_join12 v4 v5
private theorem jb3 : P12 384 128 := page_join12 v6 v7
private theorem jb4 : P12 512 128 := page_join12 v8 v9
private theorem jb5 : P12 640 128 := page_join12 v10 v11
private theorem jb6 : P12 768 128 := page_join12 v12 v13
private theorem jb7 : P12 896 128 := page_join12 v14 v15
private theorem jb8 : P12 1024 128 := page_join12 v16 v17
private theorem jb9 : P12 1152 128 := page_join12 v18 v19
private theorem jb10 : P12 1280 128 := page_join12 v20 v21
private theorem jb11 : P12 1408 128 := page_join12 v22 v23
private theorem jb12 : P12 1536 128 := page_join12 v24 v25
private theorem jb13 : P12 1664 128 := page_join12 v26 v27
private theorem jb14 : P12 1792 128 := page_join12 v28 v29
private theorem jb15 : P12 1920 128 := page_join12 v30 v31
private theorem jb16 : P12 2048 128 := page_join12 v32 v33
private theorem jb17 : P12 2176 128 := page_join12 v34 v35
private theorem jb18 : P12 2304 128 := page_join12 v36 v37
private theorem jb19 : P12 2432 128 := page_join12 v38 v39
private theorem jb20 : P12 2560 128 := page_join12 v40 v41
private theorem jb21 : P12 2688 128 := page_join12 v42 v43
private theorem jb22 : P12 2816 128 := page_join12 v44 v45
private theorem jb23 : P12 2944 128 := page_join12 v46 v47
private theorem jb24 : P12 3072 128 := page_join12 v48 v49
private theorem jb25 : P12 3200 128 := page_join12 v50 v51
private theorem jb26 : P12 3328 128 := page_join12 v52 v53
private theorem jb27 : P12 3456 128 := page_join12 v54 v55
private theorem jb28 : P12 3584 128 := page_join12 v56 v57
private theorem jb29 : P12 3712 128 := page_join12 v58 v59
private theorem jb30 : P12 3840 128 := page_join12 v60 v61
private theorem jb31 : P12 3968 128 := page_join12 v62 v63
private theorem jb32 : P12 4096 128 := page_join12 v64 v65
private theorem jb33 : P12 4224 128 := page_join12 v66 v67
private theorem jb34 : P12 4352 128 := page_join12 v68 v69
private theorem jb35 : P12 4480 128 := page_join12 v70 v71
private theorem jb36 : P12 4608 128 := page_join12 v72 v73
private theorem jb37 : P12 4736 128 := page_join12 v74 v75
private theorem jb38 : P12 4864 128 := page_join12 v76 v77
private theorem jb39 : P12 4992 128 := page_join12 v78 v79
private theorem jb40 : P12 5120 128 := page_join12 v80 v81
private theorem jb41 : P12 5248 128 := page_join12 v82 v83
private theorem jb42 : P12 5376 128 := page_join12 v84 v85
private theorem jb43 : P12 5504 128 := page_join12 v86 v87
private theorem jb44 : P12 5632 128 := page_join12 v88 v89
private theorem jb45 : P12 5760 128 := page_join12 v90 v91
private theorem jb46 : P12 5888 128 := page_join12 v92 v93
private theorem jb47 : P12 6016 128 := page_join12 v94 v95
private theorem jb48 : P12 6144 128 := page_join12 v96 v97
private theorem jb49 : P12 6272 128 := page_join12 v98 v99
private theorem jb50 : P12 6400 128 := page_join12 v100 v101
private theorem jb51 : P12 6528 128 := page_join12 v102 v103
private theorem jb52 : P12 6656 128 := page_join12 v104 v105
private theorem jb53 : P12 6784 128 := page_join12 v106 v107
private theorem jb54 : P12 6912 128 := page_join12 v108 v109
private theorem jb55 : P12 7040 128 := page_join12 v110 v111
private theorem jb56 : P12 7168 128 := page_join12 v112 v113
private theorem jb57 : P12 7296 128 := page_join12 v114 v115
private theorem jb58 : P12 7424 128 := page_join12 v116 v117
private theorem jb59 : P12 7552 128 := page_join12 v118 v119
private theorem jb60 : P12 7680 128 := page_join12 v120 v121
private theorem jb61 : P12 7808 128 := page_join12 v122 v123
private theorem jb62 : P12 7936 128 := page_join12 v124 v125
private theorem jb63 : P12 8064 128 := page_join12 v126 v127
private theorem jb64 : P12 8192 128 := page_join12 v128 v129
private theorem jb65 : P12 8320 128 := page_join12 v130 v131
private theorem jb66 : P12 8448 128 := page_join12 v132 v133
private theorem jb67 : P12 8576 128 := page_join12 v134 v135
private theorem jb68 : P12 8704 128 := page_join12 v136 v137
private theorem jb69 : P12 8832 128 := page_join12 v138 v139
private theorem jb70 : P12 8960 128 := page_join12 v140 v141
private theorem jb71 : P12 9088 128 := page_join12 v142 v143
private theorem jb72 : P12 9216 128 := page_join12 v144 v145
private theorem jb73 : P12 9344 128 := page_join12 v146 v147
private theorem jb74 : P12 9472 128 := page_join12 v148 v149
private theorem jb75 : P12 9600 128 := page_join12 v150 v151
private theorem jb76 : P12 9728 128 := page_join12 v152 v153
private theorem jb77 : P12 9856 128 := page_join12 v154 v155
private theorem jb78 : P12 9984 128 := page_join12 v156 v157
private theorem jb79 : P12 0 256 := page_join12 jb0 jb1
private theorem jb80 : P12 256 256 := page_join12 jb2 jb3
private theorem jb81 : P12 512 256 := page_join12 jb4 jb5
private theorem jb82 : P12 768 256 := page_join12 jb6 jb7
private theorem jb83 : P12 1024 256 := page_join12 jb8 jb9
private theorem jb84 : P12 1280 256 := page_join12 jb10 jb11
private theorem jb85 : P12 1536 256 := page_join12 jb12 jb13
private theorem jb86 : P12 1792 256 := page_join12 jb14 jb15
private theorem jb87 : P12 2048 256 := page_join12 jb16 jb17
private theorem jb88 : P12 2304 256 := page_join12 jb18 jb19
private theorem jb89 : P12 2560 256 := page_join12 jb20 jb21
private theorem jb90 : P12 2816 256 := page_join12 jb22 jb23
private theorem jb91 : P12 3072 256 := page_join12 jb24 jb25
private theorem jb92 : P12 3328 256 := page_join12 jb26 jb27
private theorem jb93 : P12 3584 256 := page_join12 jb28 jb29
private theorem jb94 : P12 3840 256 := page_join12 jb30 jb31
private theorem jb95 : P12 4096 256 := page_join12 jb32 jb33
private theorem jb96 : P12 4352 256 := page_join12 jb34 jb35
private theorem jb97 : P12 4608 256 := page_join12 jb36 jb37
private theorem jb98 : P12 4864 256 := page_join12 jb38 jb39
private theorem jb99 : P12 5120 256 := page_join12 jb40 jb41
private theorem jb100 : P12 5376 256 := page_join12 jb42 jb43
private theorem jb101 : P12 5632 256 := page_join12 jb44 jb45
private theorem jb102 : P12 5888 256 := page_join12 jb46 jb47
private theorem jb103 : P12 6144 256 := page_join12 jb48 jb49
private theorem jb104 : P12 6400 256 := page_join12 jb50 jb51
private theorem jb105 : P12 6656 256 := page_join12 jb52 jb53
private theorem jb106 : P12 6912 256 := page_join12 jb54 jb55
private theorem jb107 : P12 7168 256 := page_join12 jb56 jb57
private theorem jb108 : P12 7424 256 := page_join12 jb58 jb59
private theorem jb109 : P12 7680 256 := page_join12 jb60 jb61
private theorem jb110 : P12 7936 256 := page_join12 jb62 jb63
private theorem jb111 : P12 8192 256 := page_join12 jb64 jb65
private theorem jb112 : P12 8448 256 := page_join12 jb66 jb67
private theorem jb113 : P12 8704 256 := page_join12 jb68 jb69
private theorem jb114 : P12 8960 256 := page_join12 jb70 jb71
private theorem jb115 : P12 9216 256 := page_join12 jb72 jb73
private theorem jb116 : P12 9472 256 := page_join12 jb74 jb75
private theorem jb117 : P12 9728 256 := page_join12 jb76 jb77
private theorem jb118 : P12 9984 181 := page_join12 jb78 v158
private theorem jb119 : P12 0 512 := page_join12 jb79 jb80
private theorem jb120 : P12 512 512 := page_join12 jb81 jb82
private theorem jb121 : P12 1024 512 := page_join12 jb83 jb84
private theorem jb122 : P12 1536 512 := page_join12 jb85 jb86
private theorem jb123 : P12 2048 512 := page_join12 jb87 jb88
private theorem jb124 : P12 2560 512 := page_join12 jb89 jb90
private theorem jb125 : P12 3072 512 := page_join12 jb91 jb92
private theorem jb126 : P12 3584 512 := page_join12 jb93 jb94
private theorem jb127 : P12 4096 512 := page_join12 jb95 jb96
private theorem jb128 : P12 4608 512 := page_join12 jb97 jb98
private theorem jb129 : P12 5120 512 := page_join12 jb99 jb100
private theorem jb130 : P12 5632 512 := page_join12 jb101 jb102
private theorem jb131 : P12 6144 512 := page_join12 jb103 jb104
private theorem jb132 : P12 6656 512 := page_join12 jb105 jb106
private theorem jb133 : P12 7168 512 := page_join12 jb107 jb108
private theorem jb134 : P12 7680 512 := page_join12 jb109 jb110
private theorem jb135 : P12 8192 512 := page_join12 jb111 jb112
private theorem jb136 : P12 8704 512 := page_join12 jb113 jb114
private theorem jb137 : P12 9216 512 := page_join12 jb115 jb116
private theorem jb138 : P12 9728 437 := page_join12 jb117 jb118
private theorem jb139 : P12 0 1024 := page_join12 jb119 jb120
private theorem jb140 : P12 1024 1024 := page_join12 jb121 jb122
private theorem jb141 : P12 2048 1024 := page_join12 jb123 jb124
private theorem jb142 : P12 3072 1024 := page_join12 jb125 jb126
private theorem jb143 : P12 4096 1024 := page_join12 jb127 jb128
private theorem jb144 : P12 5120 1024 := page_join12 jb129 jb130
private theorem jb145 : P12 6144 1024 := page_join12 jb131 jb132
private theorem jb146 : P12 7168 1024 := page_join12 jb133 jb134
private theorem jb147 : P12 8192 1024 := page_join12 jb135 jb136
private theorem jb148 : P12 9216 949 := page_join12 jb137 jb138
private theorem jb149 : P12 0 2048 := page_join12 jb139 jb140
private theorem jb150 : P12 2048 2048 := page_join12 jb141 jb142
private theorem jb151 : P12 4096 2048 := page_join12 jb143 jb144
private theorem jb152 : P12 6144 2048 := page_join12 jb145 jb146
private theorem jb153 : P12 8192 1973 := page_join12 jb147 jb148
private theorem jb154 : P12 0 4096 := page_join12 jb149 jb150
private theorem jb155 : P12 4096 4096 := page_join12 jb151 jb152
private theorem jb156 : P12 0 8192 := page_join12 jb154 jb155
private theorem jb157 : P12 0 10165 := page_join12 jb156 jb153

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def gridLo : {v : ℕ // v = cut 96 gridCells12 0 (prefixWords 96 K12 false 14 0 10165)} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
noncomputable def gridHi : {v : ℕ // v = cut 96 gridCells12 0 (prefixWords 96 K12 true 14 0 10165)} := by
  refine ⟨?v, ?c⟩
  case c =>
    conv => rhs; whnf

noncomputable def grid12 : Grid12 := mkGrid12 jb157 gridLo gridHi

end Even4AP.Q12Checks
end

namespace Even4AP.Q12UnitWords

def oneWord (n : Nat) : Nat := ((1 <<< (64*n)) - 1) / ((1 <<< 64) - 1)

def firstRamp (n : Nat) : Nat :=
  ((n <<< (64*n)) - oneWord n) / ((1 <<< 64) - 1)

def rampFrom (width start cut : Nat) : Nat :=
  let skip := min width (cut - start)
  let n := width - skip
  (firstRamp n + oneWord n * (start + skip - cut)) <<< (64*skip)

def fastUnit (width a b m : Nat) : Nat :=
  let start := m*width
  (rampFrom width start 0 + rampFrom width start (a+b)) -
    (rampFrom width start a + rampFrom width start b)

open Even4AP.Q12Fac0A PrimePowerAP.WordOps PrimePowerAP.Packing

private abbrev SignedGetter := List (ℕ × ℕ × Bool) → (ℕ → ℕ → ℕ) → List ℕ → List ℕ → ℕ

private def signedDiag (M mask m : ℕ) : SignedGetter := fun ps mulFn as bs =>
  (ps.map fun e => (if e.2.2 then 2 else 1) *
    ((if m=e.1+e.2.1 then (mulFn (as.getD e.1 0) (bs.getD e.2.1 0) &&& mask) else 0) +
      (if m=e.1+e.2.1+1 then (mulFn (as.getD e.1 0) (bs.getD e.2.1 0) >>> (64*M)) else 0))).sum

def slowUnit12 (k m : ℕ) : ℕ :=
  signedDiag M21 (mask64 M21) m (allPairs (nC k) 9 (nC (k+1))) mulOnes64
    ((List.range (nC k)).map fun i => chunkLen k i)
    ((List.range 9).map fun i => ones 64 (chunkLen 1 i))

def fastUnit12 (k m : ℕ) : ℕ := fastUnit M21 (len12 k) N12 m

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R0 : fastUnit12 1 0 = slowUnit12 1 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R1 : fastUnit12 1 1 = slowUnit12 1 1 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R2 : fastUnit12 1 2 = slowUnit12 1 2 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R3 : fastUnit12 1 3 = slowUnit12 1 3 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R4 : fastUnit12 1 4 = slowUnit12 1 4 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R5 : fastUnit12 1 5 = slowUnit12 1 5 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R6 : fastUnit12 1 6 = slowUnit12 1 6 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R7 : fastUnit12 1 7 = slowUnit12 1 7 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R8 : fastUnit12 1 8 = slowUnit12 1 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R9 : fastUnit12 1 9 = slowUnit12 1 9 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R10 : fastUnit12 1 10 = slowUnit12 1 10 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq1R11 : fastUnit12 1 11 = slowUnit12 1 11 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq2R0 : fastUnit12 2 0 = slowUnit12 2 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq2R1 : fastUnit12 2 1 = slowUnit12 2 1 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq2R2 : fastUnit12 2 2 = slowUnit12 2 2 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq2R3 : fastUnit12 2 3 = slowUnit12 2 3 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq2R4 : fastUnit12 2 4 = slowUnit12 2 4 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq2R5 : fastUnit12 2 5 = slowUnit12 2 5 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq2R6 : fastUnit12 2 6 = slowUnit12 2 6 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq2R7 : fastUnit12 2 7 = slowUnit12 2 7 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq2R8 : fastUnit12 2 8 = slowUnit12 2 8 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq2R9 : fastUnit12 2 9 = slowUnit12 2 9 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq3R0 : fastUnit12 3 0 = slowUnit12 3 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq3R1 : fastUnit12 3 1 = slowUnit12 3 1 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq3R2 : fastUnit12 3 2 = slowUnit12 3 2 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq3R3 : fastUnit12 3 3 = slowUnit12 3 3 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq3R4 : fastUnit12 3 4 = slowUnit12 3 4 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq3R5 : fastUnit12 3 5 = slowUnit12 3 5 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq3R6 : fastUnit12 3 6 = slowUnit12 3 6 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq3R7 : fastUnit12 3 7 = slowUnit12 3 7 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq4R0 : fastUnit12 4 0 = slowUnit12 4 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq4R1 : fastUnit12 4 1 = slowUnit12 4 1 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq4R2 : fastUnit12 4 2 = slowUnit12 4 2 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq4R3 : fastUnit12 4 3 = slowUnit12 4 3 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq4R4 : fastUnit12 4 4 = slowUnit12 4 4 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq4R5 : fastUnit12 4 5 = slowUnit12 4 5 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq5R0 : fastUnit12 5 0 = slowUnit12 5 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq5R1 : fastUnit12 5 1 = slowUnit12 5 1 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq5R2 : fastUnit12 5 2 = slowUnit12 5 2 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq5R3 : fastUnit12 5 3 = slowUnit12 5 3 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq6R0 : fastUnit12 6 0 = slowUnit12 6 0 := by decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem eq6R1 : fastUnit12 6 1 = slowUnit12 6 1 := by decide +kernel

def unitValue : (k m : ℕ) → {v : ℕ // v = slowUnit12 k m}
  | 1, 0 => ⟨fastUnit12 1 0, eq1R0⟩
  | 1, 1 => ⟨fastUnit12 1 1, eq1R1⟩
  | 1, 2 => ⟨fastUnit12 1 2, eq1R2⟩
  | 1, 3 => ⟨fastUnit12 1 3, eq1R3⟩
  | 1, 4 => ⟨fastUnit12 1 4, eq1R4⟩
  | 1, 5 => ⟨fastUnit12 1 5, eq1R5⟩
  | 1, 6 => ⟨fastUnit12 1 6, eq1R6⟩
  | 1, 7 => ⟨fastUnit12 1 7, eq1R7⟩
  | 1, 8 => ⟨fastUnit12 1 8, eq1R8⟩
  | 1, 9 => ⟨fastUnit12 1 9, eq1R9⟩
  | 1, 10 => ⟨fastUnit12 1 10, eq1R10⟩
  | 1, 11 => ⟨fastUnit12 1 11, eq1R11⟩
  | 2, 0 => ⟨fastUnit12 2 0, eq2R0⟩
  | 2, 1 => ⟨fastUnit12 2 1, eq2R1⟩
  | 2, 2 => ⟨fastUnit12 2 2, eq2R2⟩
  | 2, 3 => ⟨fastUnit12 2 3, eq2R3⟩
  | 2, 4 => ⟨fastUnit12 2 4, eq2R4⟩
  | 2, 5 => ⟨fastUnit12 2 5, eq2R5⟩
  | 2, 6 => ⟨fastUnit12 2 6, eq2R6⟩
  | 2, 7 => ⟨fastUnit12 2 7, eq2R7⟩
  | 2, 8 => ⟨fastUnit12 2 8, eq2R8⟩
  | 2, 9 => ⟨fastUnit12 2 9, eq2R9⟩
  | 3, 0 => ⟨fastUnit12 3 0, eq3R0⟩
  | 3, 1 => ⟨fastUnit12 3 1, eq3R1⟩
  | 3, 2 => ⟨fastUnit12 3 2, eq3R2⟩
  | 3, 3 => ⟨fastUnit12 3 3, eq3R3⟩
  | 3, 4 => ⟨fastUnit12 3 4, eq3R4⟩
  | 3, 5 => ⟨fastUnit12 3 5, eq3R5⟩
  | 3, 6 => ⟨fastUnit12 3 6, eq3R6⟩
  | 3, 7 => ⟨fastUnit12 3 7, eq3R7⟩
  | 4, 0 => ⟨fastUnit12 4 0, eq4R0⟩
  | 4, 1 => ⟨fastUnit12 4 1, eq4R1⟩
  | 4, 2 => ⟨fastUnit12 4 2, eq4R2⟩
  | 4, 3 => ⟨fastUnit12 4 3, eq4R3⟩
  | 4, 4 => ⟨fastUnit12 4 4, eq4R4⟩
  | 4, 5 => ⟨fastUnit12 4 5, eq4R5⟩
  | 5, 0 => ⟨fastUnit12 5 0, eq5R0⟩
  | 5, 1 => ⟨fastUnit12 5 1, eq5R1⟩
  | 5, 2 => ⟨fastUnit12 5 2, eq5R2⟩
  | 5, 3 => ⟨fastUnit12 5 3, eq5R3⟩
  | 6, 0 => ⟨fastUnit12 6 0, eq6R0⟩
  | 6, 1 => ⟨fastUnit12 6 1, eq6R1⟩
  | k, m => ⟨slowUnit12 k m, rfl⟩

end Even4AP.Q12UnitWords
