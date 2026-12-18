import Mathlib

/-!
Sine statistics with robust mesoscopic oscillation.

Use empirical frequencies of finite Fourier projection ensembles on separated
blocks, with common diagonal choice for all orders and compact tests. This is
the finite projection argument of H9. Change the last segment to a unit lattice
so that the displacement from the rank of each point is bounded by a block size.

Reserve r points, with r = o(M) but r at least sixteen times the deletion
budget. Keep only the surviving part of its last half as a witness. Equal bins
give a quadratic count of short pairs, and the other lattice interactions are
nonnegative. The remaining cross terms are small by the distance from the
blocks. A positive kernel estimate works even on the arbitrary complement.
Both bounds hold for all sufficiently large M.
-/

noncomputable section
namespace Sine
open Finset Filter MeasureTheory Topology
open scoped Classical

def minor {S : Type} (K : S → S → ℂ) {r : ℕ} (a : Fin r → S) : ℂ :=
  Matrix.det (Matrix.of fun i j => K (a i) (a j))

def corr {S : Type} [Fintype S] (K : S → S → ℂ) (B : ℕ)
    (a : Fin B → S) : ℝ := (minor K a).re / B.factorial

def B (q : ℕ) := q*(q+1)
def T (q : ℕ) := q*B q
def grid (q : ℕ) (x : Fin (T q)) : ℝ := (x.val:ℝ) / ((q:ℝ)+1)
def sinc (t : ℝ) : ℝ :=
  if t = 0 then 1 else Real.sin (Real.pi*t)/(Real.pi*t)
def density (k : ℕ) (u : Fin k → ℝ) :=
  let y : Fin (k+1) → ℝ := Fin.cons 0 u
  Matrix.det (Matrix.of fun i j => sinc (y i - y j))
def pts (M : ℕ) (x : Fin M → ℝ) :=
  Function.Injective x ∧ ∀ i, 0 ≤ x i ∧ x i ≤ M
def W (M : ℕ) (d : ℝ) :=
  Real.cos (4*Real.pi*d) / (1+(d/Real.log M)^2)
def F (M : ℕ) (x : Fin M → ℝ) :=
  (∑ i, ∑ j, W M (x i - x j)) / (M:ℝ)
def test {k : ℕ} (g : (Fin k → ℝ) → ℝ) (u : Fin (k+1) → ℝ) :=
  g (fun j => u j.succ - u 0)
def score {α : Type} [Fintype α] {k : ℕ} (g : (Fin k → ℝ) → ℝ) (x : α → ℝ) :=
  ∑ a ∈ (univ : Finset (Fin (k+1) → α)).filter Function.Injective, test g (x ∘ a)

end Sine
end

noncomputable section
namespace Sine.Spike
open Finset Filter MeasureTheory Topology
open scoped Classical

def line (M r : ℕ) (i : Fin r) : ℝ := (M:ℝ)-r+i.val
def raw {α : Type} [Fintype α] (M : ℕ) (x : α → ℝ) :=
  ∑ i, ∑ j, W M (x i - x j)

end Sine.Spike
end

noncomputable section
namespace Sine.Blocks
open Finset Filter MeasureTheory Topology
open scoped Classical


abbrev Samples (q L : ℕ) := Fin L → Fin (B q) → Fin (T q)
abbrev Main (q L : ℕ) := Fin L × Fin (B q)
abbrev Index (q L r : ℕ) := Main q L ⊕ Fin r

def base {q L : ℕ} (s : Samples q L) (i : Main q L) : ℝ :=
  (i.1.val:ℝ) * B q + grid q (s i.1 i.2)

def joined {q L : ℕ} (s : Samples q L) (M r : ℕ) : Index q L r → ℝ :=
  Sum.elim (base s) (Spike.line M r)

def admissible {q L : ℕ} (s : Samples q L) :=
  ∀ i, Function.Injective (s i)


end Sine.Blocks
end

noncomputable section
namespace Sine.Assembly
open Finset Filter MeasureTheory Topology
open scoped Classical

open Sine.Blocks

lemma raw_equiv {α β : Type} [Fintype α] [Fintype β] (M : ℕ)
    (e : α ≃ β) (x : β → ℝ) :
    Spike.raw M (x ∘ e) = Spike.raw M x := by
  unfold Spike.raw
  refine (sum_congr rfl fun i _ =>
    e.sum_comp (fun j => W M (x (e i) - x j))).trans ?_
  exact e.sum_comp (fun i => ∑ j, W M (x i - x j))

lemma score_equiv {α β : Type} [Fintype α] [Fintype β] {k : ℕ}
    (e : α ≃ β) (g : (Fin k → ℝ) → ℝ) (x : β → ℝ) :
    score g (x ∘ e) = score g x := by
  unfold score
  apply sum_bij (fun a _ => e ∘ a)
  · intro a ha
    exact mem_filter.mpr ⟨mem_univ _, e.injective.comp (mem_filter.mp ha).2⟩
  · intro a _ b _ h
    exact funext fun i => e.injective (congrFun h i)
  · intro b hb
    refine ⟨e.symm ∘ b, mem_filter.mpr ⟨mem_univ _, e.symm.injective.comp (mem_filter.mp hb).2⟩, ?_⟩
    funext i
    exact e.apply_symm_apply _
  · intro _ _
    rfl

lemma sizes {q M L₀ : ℕ} (hq : 2 ≤ q) (_hL : 1 ≤ L₀)
    (hm : 2*q ≤ M) (h1 : q*B q ≤ M) (h2 : 2*(L₀*B q) ≤ M) :
    ∃ L r : ℕ, L₀ ≤ L ∧ L*B q+r = M ∧ M ≤ 2*q*r ∧ q*r ≤ 2*M := by
  let L := (M-M/q) / B q
  let r := M - L*B q
  have hq₀ : 0 < q := by omega
  have hb : 0 < B q := by unfold B; positivity
  have ha : 2*(M/q) ≤ M := (Nat.mul_le_mul_right _ hq).trans (Nat.mul_div_le M q)
  have hL' : L₀ ≤ L := (Nat.le_div_iff_mul_le hb).mpr (by omega)
  have hv : L*B q ≤ M-M/q := Nat.div_mul_le_self _ _
  have hw : M-M/q < (L+1)*B q := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self _)
  have he : L*B q + r = M := by unfold r; omega
  have ht : M/q ≤ r := by omega
  have hg : r ≤ M/q + B q := by rw [Nat.succ_mul] at hw; omega
  have hdiv : M < (M/q+1)*q := (Nat.div_lt_iff_lt_mul hq₀).mp (Nat.lt_succ_self _)
  have hn : 1 ≤ M/q := (Nat.le_div_iff_mul_le hq₀).mpr (by omega)
  refine ⟨L,r,hL',he,?_,?_⟩
  · rw [mul_assoc]
    have hp := Nat.mul_le_mul_left q ht
    rw [Nat.succ_mul, mul_comm (M/q) q] at hdiv
    have hq' : q ≤ q*r := Nat.le_mul_of_pos_right q (by omega)
    omega
  · have hu := Nat.mul_le_mul_left q hg
    rw [mul_add] at hu
    have := Nat.mul_div_le M q
    omega

lemma ratio {M q r : ℕ} (hm : 0 < M) (hq : 0 < q) (h : q*r ≤ 2*M) :
    (r:ℝ)/M ≤ 2/(q:ℝ) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_comm]
  exact_mod_cast h


end Sine.Assembly
end

noncomputable section
namespace Sine.Mesh
open Finset Filter MeasureTheory Topology
open scoped Classical

variable {k : ℕ}

def diff {q : ℕ} (y : Fin (k+1) → Fin (T q)) : Fin k → ℤ :=
  fun j => ((y j.succ).val : ℤ) - ((y 0).val : ℤ)

def copies (q : ℕ) (d : Fin k → ℤ) :=
  (univ : Finset (Fin (k+1) → Fin (T q))).filter fun y => diff y = d

def cell (q : ℕ) (u : Fin k → ℝ) : Fin k → ℤ :=
  fun j => ⌊(q : ℝ) * u j⌋

def position (q : ℕ) (d : Fin k → ℤ) : Fin k → ℝ :=
  fun j => (d j : ℝ)/((q:ℝ)+1)

def shift (q : ℕ) (d : Fin k → ℤ) : Fin (k+1) → ℝ :=
  Fin.cons 0 (fun j => (d j : ℝ)/(q:ℝ))

def fraction (q : ℕ) (d : Fin k → ℤ) : ℝ :=
  ((copies q d).card : ℝ) / T q

lemma length_pos {q : ℕ} (hq : 0 < q) : 0 < T q := by unfold T B; positivity

lemma copies_upper (q : ℕ) (d : Fin k → ℤ) : (copies q d).card ≤ T q := by
  have h : (copies q d).card ≤ (univ : Finset (Fin (T q))).card := by
    apply card_le_card_of_injOn (fun y => y 0) (fun _ _ => mem_univ _)
    intro y hy z hz e
    change y 0 = z 0 at e
    have he := (mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm
    funext i
    cases i using Fin.cases with
    | zero => exact e
    | succ j =>
      have hh := congrFun he j
      unfold diff at hh
      rw [e] at hh
      apply Fin.ext
      omega
  simpa using h

lemma frac_le (q : ℕ) (d : Fin k → ℤ) : fraction q d ≤ 1 := by
  exact div_le_one_of_le₀ (by exact_mod_cast copies_upper q d) (Nat.cast_nonneg _)

lemma copies_lower {q r : ℕ} {d : Fin k → ℤ}
    (hd : ∀ j, |d j| ≤ (r : ℤ)) :
    T q ≤ (copies q d).card + 2*r := by
  let S := Finset.Ico r (T q-r)
  have ht : ∀ x : ℕ, x ∈ S → ∃ y ∈ copies q d, (y 0).val = x := by
    intro x hx
    obtain ⟨hl,hr⟩ := mem_Ico.mp hx
    have hv : ∀ j : Fin k, ∃ b : Fin (T q), (b.val:ℤ) = (x:ℤ) + d j := by
      intro j
      obtain ⟨lo,up⟩ := abs_le.mp (hd j)
      exact ⟨⟨((x:ℤ)+d j).toNat, by omega⟩, by simp only; omega⟩
    choose b hb using hv
    let v : Fin (T q) := ⟨x,by omega⟩
    let y : Fin (k+1) → Fin (T q) := Fin.cons v b
    refine ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
    funext j
    simp only [diff, y, Fin.cons_succ, Fin.cons_zero, v, hb]
    omega
  have h : S.card ≤ (copies q d).card := by
    have hs : S ⊆ (copies q d).image (fun y => (y 0).val) := fun x hx =>
      mem_image.mpr (ht x hx)
    exact (card_le_card hs).trans card_image_le
  unfold S at h
  rw [Nat.card_Ico] at h
  omega

lemma fraction_limit (u : Fin k → ℝ) :
    Tendsto (fun q : ℕ => fraction q (cell q u)) atTop (𝓝 1) := by
  obtain ⟨r,hr⟩ := exists_nat_gt (‖u‖ + 1)
  have hD (q : ℕ) (hq : 1 ≤ q) : ∀ j, |cell q u j| ≤ ((q*r:ℕ):ℤ) := by
    intro j
    have h := norm_le_pi_norm u j
    rw [Real.norm_eq_abs] at h
    have ht : |u j| + 1 ≤ r := by linarith
    have h1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) q)
    have hx : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hq0 : (0:ℝ) ≤ q := by positivity
    have h2 := mul_le_mul_of_nonneg_left (le_abs_self (u j)) hq0
    have h3 := mul_le_mul_of_nonneg_left (neg_le_abs (u j)) hq0
    have hu := Int.floor_le ((q:ℝ)*u j)
    have hv := Int.lt_floor_add_one ((q:ℝ)*u j)
    have : |(⌊(q:ℝ)*u j⌋:ℝ)| ≤ (q:ℝ)*r := abs_le.mpr ⟨by linarith,by linarith⟩
    unfold cell
    exact_mod_cast this
  have hlim : Tendsto (fun q : ℕ => 1 - (2*(r:ℝ))/q) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds.div_atTop (g := fun q : ℕ => (q:ℝ))
        (a := 2*(r:ℝ)) tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
    _ (Eventually.of_forall fun q => frac_le q (cell q u))
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hp : (0:ℝ) < T q := by exact_mod_cast length_pos hq
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q from hq)
  have ht : (T q:ℝ) ≤ ((copies q (cell q u)).card:ℝ) + 2*((q:ℝ)*r) :=
    by exact_mod_cast copies_lower (hD q hq)
  have hh : (q:ℝ)*q ≤ T q := by
    exact_mod_cast Nat.mul_le_mul_left q (show q ≤ B q by unfold B; nlinarith)
  unfold fraction
  rw [le_div_iff₀ hp]
  field_simp
  linarith only [mul_le_mul_of_nonneg_right ht hq0.le,
    mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α := ℝ) r)]


end Sine.Mesh
end

noncomputable section
namespace Sine.Mesh
open Finset Filter MeasureTheory Topology
open scoped Classical

variable {k : ℕ}

def box (q : ℕ) (d : Fin k → ℤ) : Set (Fin k → ℝ) :=
  Set.pi Set.univ fun j => Set.Ico ((d j : ℝ)/q) (((d j : ℝ)+1)/q)

lemma in_box {q : ℕ} (hq : 0 < q) (u : Fin k → ℝ) (d : Fin k → ℤ) :
    u ∈ box q d ↔ cell q u = d := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  unfold box cell
  rw [Set.mem_pi, funext_iff]
  simp only [Set.mem_univ, forall_const, Set.mem_Ico, div_le_iff₀ hp, lt_div_iff₀ hp,
    Int.floor_eq_iff, mul_comm (q:ℝ)]

lemma box_meas (q : ℕ) (d : Fin k → ℤ) : MeasurableSet (box q d) :=
  MeasurableSet.pi Set.countable_univ fun _ _ => measurableSet_Ico

lemma box_vol (q : ℕ) (d : Fin k → ℤ) :
    volume (box q d) = ENNReal.ofReal (1/(q:ℝ)) ^ k := by
  have h (i : Fin k) : ((d i:ℝ)+1)/q - (d i:ℝ)/q = 1/(q:ℝ) := by ring
  unfold box
  rw [Real.volume_pi_Ico (a := fun j => (d j:ℝ)/q) (b := fun j => ((d j:ℝ)+1)/q)]
  simp only [h, prod_const, card_univ, Fintype.card_fin]

def histogram (q : ℕ) (f : (Fin k → ℤ) → ℝ) (u : Fin k → ℝ) :=
  fraction q (cell q u) * f (cell q u)

def piece (q : ℕ) (f : (Fin k → ℤ) → ℝ) (y : Fin (k+1) → Fin (T q)) :=
  (box q (diff y)).indicator (fun _ => f (diff y) / T q)

lemma decomposition {q : ℕ} (hq : 0 < q) (f : (Fin k → ℤ) → ℝ) :
    histogram q f = fun u => ∑ y, piece q f y u := by
  funext u
  have h (y : Fin (k+1) → Fin (T q)) :
      piece q f y u = if diff y = cell q u then f (cell q u)/T q else 0 := by
    by_cases he : diff y = cell q u
    · rw [piece, Set.indicator_of_mem ((in_box hq u _).mpr he.symm), ite_eq_left he, he]
    · rw [piece, Set.indicator_of_notMem (mt (in_box hq u _).mp (Ne.symm he)), ite_eq_right he]
  simp_rw [h]
  rw [← sum_filter, sum_const, nsmul_eq_mul, histogram, fraction, copies]
  ring

lemma integrable_piece (q : ℕ) (f : (Fin k → ℤ) → ℝ) (y : Fin (k+1) → Fin (T q)) :
    Integrable (piece q f y) := by
  unfold piece
  apply (integrable_indicator_iff (box_meas _ _)).mpr
  exact integrableOn_const (by rw [box_vol]; finiteness)

lemma histogram_integrable {q : ℕ} (hq : 0 < q) (f : (Fin k → ℤ) → ℝ) :
    Integrable (histogram q f) := by
  rw [decomposition hq]
  exact integrable_finsetSum _ fun y _ => integrable_piece q f y

lemma histogram_formula {q : ℕ} (hq : 0 < q) (f : (Fin k → ℤ) → ℝ) :
    ∫ u, histogram q f u =
      (∑ y : Fin (k+1) → Fin (T q), f (diff y)) / ((q:ℝ)^k*T q) := by
  rw [decomposition hq, integral_finsetSum _ (fun y _ => integrable_piece q f y), sum_div]
  apply sum_congr rfl
  intro y _
  rw [piece, integral_indicator (box_meas _ _), setIntegral_const, smul_eq_mul,
    measureReal_def, box_vol, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
  rw [div_pow, one_pow]
  ring


end Sine.Mesh
end

noncomputable section
namespace Sine.Kernel
open Finset Filter MeasureTheory Topology
open scoped Classical

def wave (q : ℕ) (x : ℝ) : ℂ :=
  (∑ r ∈ range (B q), Complex.exp
    (((2 * Real.pi * ((r:ℝ)/(B q:ℝ) - 1/2) * x : ℝ) : ℂ) * Complex.I)) / (B q : ℂ)

def K (q : ℕ) (x y : Fin (T q)) : ℂ :=
  wave q (((x.val:ℝ) - (y.val:ℝ)) / q) / (q:ℂ)


end Sine.Kernel
end

noncomputable section
namespace Sine.Mesh
open Finset Filter MeasureTheory Topology
open scoped Classical

open Sine.Kernel
variable {k : ℕ}

def matrixAt (q : ℕ) (d : Fin k → ℤ) : Matrix (Fin (k+1)) (Fin (k+1)) ℂ :=
  Matrix.of fun i j => wave q (shift q d i - shift q d j)

def value (q : ℕ) (g : (Fin k → ℝ) → ℝ) (d : Fin k → ℤ) :=
  g (position q d) * (matrixAt q d).det.re

def targetSum (q : ℕ) (g : (Fin k → ℝ) → ℝ) : ℝ :=
  (∑ y : Fin (k+1) → Fin (T q), (minor (K q) y).re * test g (grid q ∘ y)) / B q

lemma centered {q : ℕ} (y : Fin (k+1) → Fin (T q)) (i : Fin (k+1)) :
    shift q (diff y) i = ((y i).val - ((y 0).val:ℝ)) / q := by
  cases i using Fin.cases with
  | zero => simp [shift]
  | succ j => simp [shift, diff]

lemma eval_test {q : ℕ} (g : (Fin k → ℝ) → ℝ) (y : Fin (k+1) → Fin (T q)) :
    test g (grid q ∘ y) = g (position q (diff y)) := by
  unfold test
  congr 1
  funext j
  simp [grid, position, diff, sub_div]

lemma scaled_matrix {q : ℕ} (hq : 0 < q) (y : Fin (k+1) → Fin (T q)) :
    matrixAt q (diff y) =
      (q:ℂ) • Matrix.of (fun i j => K q (y i) (y j)) := by
  have hq0 : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  ext i j
  simp only [matrixAt, Matrix.of_apply, centered, K, Matrix.smul_apply, smul_eq_mul,
    mul_div_cancel₀ _ hq0, ← sub_div, sub_sub_sub_cancel_right]

lemma scaled_value {q : ℕ} (hq : 0 < q) (g : (Fin k → ℝ) → ℝ)
    (y : Fin (k+1) → Fin (T q)) :
    value q g (diff y) =
      (q:ℝ)^(k+1) * ((minor (K q) y).re * test g (grid q ∘ y)) := by
  rw [value, scaled_matrix hq y, Matrix.det_smul, Fintype.card_fin, eval_test]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  unfold minor
  ring

theorem as_integral {q : ℕ} (hq : 0 < q) (g : (Fin k → ℝ) → ℝ) :
    targetSum q g = ∫ u, histogram q (value q g) u := by
  rw [histogram_formula hq, targetSum]
  simp_rw [scaled_value hq]
  rw [← mul_sum, show (T q:ℝ) = (q:ℝ)*B q by rw [T, Nat.cast_mul], ← mul_assoc, ← pow_succ]
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  exact (mul_div_mul_left _ _ (pow_ne_zero (k+1) hq0.ne')).symm


end Sine.Mesh
end

noncomputable section
namespace Sine.Assembly
open Finset Filter MeasureTheory Topology
open scoped Classical

open Sine.Mesh Sine.Blocks

def regular (M : ℕ) (x : Fin M → ℝ) :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M → Real.log M^2 ≤ b-a →
  let J := Finset.univ.filter (fun i => a ≤ x i ∧ x i < b)
  |(J.card:ℝ)-(b-a)| ≤ 8*Real.sqrt (b-a)*Real.log (Real.log M)

def stable (c : ℝ) (M : ℕ) (x : Fin M → ℝ) :=
  ∀ D : Finset (Fin M), D.card ≤ ⌊(M:ℝ)/Real.sqrt (Real.log M)⌋₊ →
    let S := Finset.univ \ D
    c*Real.sqrt (Real.log M) ≤ (∑ i ∈ S, ∑ j ∈ S, W M (x i - x j)) / (M:ℝ)

def Certified (c : ℝ) (M q : ℕ) (x : Fin M → ℝ) : Prop :=
  pts M x ∧ regular M x ∧ stable c M x ∧
  ∀ k ≤ q, ∀ (g : (Fin k → ℝ) → ℝ) (C : ℝ), 0 ≤ C →
    (∀ u, |g u| ≤ C) → (∀ u, (q:ℝ) ≤ ‖u‖ → g u = 0) →
    (∀ M r, |score g (Spike.line M r)| ≤ (r:ℝ)*C) →
    |score g x/(M:ℝ) - targetSum q g| ≤ (3*C + 2*|targetSum q g|)/q

lemma interpolate {m a r q C x y z : ℝ} (hm : 0 < m) (ha : 0 < a)
    (_hq : 0 < q) (hr : 0 ≤ r) (he : a+r = m) (hc : 0 ≤ C)
    (hd : r/m ≤ 2/q) (hx : |x/a - z| ≤ C/q) (hy : |y| ≤ r*C) :
    |(x+y)/m - z| ≤ (3*C + 2*|z|)/q := by
  have h1 : |a/m * (x/a-z)| ≤ C/q := by
    rw [abs_mul, abs_of_pos (div_pos ha hm)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      ((div_le_one hm).mpr (by linarith))).trans hx
  have h2 : |y/m| ≤ 2/q*C := by
    rw [abs_div, abs_of_pos hm]
    exact (div_le_div_of_nonneg_right hy hm.le).trans
      ((by rw [mul_div_right_comm] : r*C/m = r/m*C).le.trans
        (mul_le_mul_of_nonneg_right hd hc))
  have h3 : |r/m*z| ≤ 2/q*|z| := by
    rw [abs_mul, abs_of_nonneg (div_nonneg hr hm.le)]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have eq : (x+y)/m-z = a/m*(x/a-z) + y/m - r/m*z := by
    subst m
    field_simp
    ring
  rw [eq]
  refine (abs_sub _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3).trans_eq ?_
  ring

def available (c : ℝ) (M q : ℕ) := ∃ x, Certified c M q x

def stage (c : ℝ) (M : ℕ) := Nat.findGreatest (available c M) M

lemma stages {c : ℝ} (hav : ∀ q : ℕ, 2 ≤ q → ∀ᶠ M in atTop, available c M q) :
    Tendsto (stage c) atTop atTop ∧ ∀ᶠ M in atTop, available c M (stage c M) := by
  constructor
  · apply tendsto_atTop.2
    intro k
    let q := max 2 k
    filter_upwards [eventually_ge_atTop q, hav q (le_max_left ..)] with M hM hh
    exact le_trans (le_max_right 2 k) (Nat.le_findGreatest hM hh)
  · filter_upwards [eventually_ge_atTop 2, hav 2 le_rfl] with M hM hh
    exact Nat.findGreatest_spec hM hh

lemma select_points {c : ℝ} (hav : ∀ q : ℕ, 2 ≤ q → ∀ᶠ M in atTop, available c M q) :
    ∃ x : (M : ℕ) → Fin M → ℝ, (∀ M, pts M (x M)) ∧
      ∀ᶠ M in atTop, Certified c M (stage c M) (x M) := by
  have h : ∀ M, ∃ x, pts M x ∧ (available c M (stage c M) → Certified c M (stage c M) x) := by
    intro M
    by_cases hm : available c M (stage c M)
    · obtain ⟨x,hx⟩ := hm
      exact ⟨x,hx.1,fun _ => hx⟩
    · refine ⟨fun i => (i.val:ℝ),⟨?_,?_⟩,fun ht => (hm ht).elim⟩
      · intro i j he
        change (i.val:ℝ) = j.val at he
        exact Fin.ext (by exact_mod_cast he)
      · intro i
        exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr i.isLt.le⟩
  choose x hx using h
  refine ⟨x,fun M => (hx M).1,?_⟩
  filter_upwards [(stages hav).2] with M hm
  exact (hx M).2 hm


end Sine.Assembly
end

noncomputable section
namespace Sine.HD
open Finset Matrix
open scoped Classical

variable {r : ℕ}

theorem split_row (A : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) :
    A.det = A 0 0 * (A.submatrix Fin.succ Fin.succ).det +
      ∑ j : Fin r, A 0 j.succ * (A.updateRow 0 (Pi.single j.succ 1)).det := by
  have hh : A 0 = ∑ j, A 0 j • (Pi.single j (1:ℂ) : Fin (r+1) → ℂ) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  have he : A.det = A.transpose.cramer (A 0) 0 := by
    rw [cramer_transpose_apply,updateRow_eq_self]
  have h0 : (A.updateRow 0 (Pi.single 0 1)).det =
      (A.submatrix Fin.succ Fin.succ).det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ]
    have hs : (A.updateRow 0 (Pi.single 0 1)).submatrix Fin.succ Fin.succ =
        A.submatrix Fin.succ Fin.succ := by
      ext i j
      simp
    simp [hs]
  rw [hh,map_sum,Finset.sum_apply,Fin.sum_univ_succ] at he
  rw [he]
  simp only [cramer_transpose_apply,det_updateRow_smul,h0]

theorem dup_col (A : Matrix (Fin (r+1)) (Fin (r+1)) ℂ) (j : Fin r)
    (h : A 0 j.succ = 1) :
    A.cramer (Fin.cons 0 (fun i : Fin r => A i.succ j.succ)) 0 =
      -(A.submatrix Fin.succ Fin.succ).det := by
  have he : Pi.single 0 1 + Fin.cons 0 (fun i : Fin r => A i.succ j.succ) =
      (fun i => A i j.succ) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [h]
    · simp
  have hz : (A.updateCol 0 (Pi.single 0 1)).det =
      (A.submatrix Fin.succ Fin.succ).det := by
    rw [det_succ_column_zero,Fin.sum_univ_succ]
    have hs : (A.updateCol 0 (Pi.single 0 1)).submatrix Fin.succ Fin.succ =
        A.submatrix Fin.succ Fin.succ := by
      ext i k
      simp
    simp [hs]
  have hv := det_updateCol_eq_zero (M := A) (Fin.succ_ne_zero j)
  rw [← he,det_updateCol_add,hz] at hv
  rw [cramer_apply]
  exact eq_neg_of_add_eq_zero_right hv

variable {S : Type} {b : ℕ} (K : S → S → ℂ) (a : Fin r → S)

def liftMat (z : S) : Matrix (Fin (r+1)) (Fin (r+1)) ℂ :=
  Matrix.of fun i j => K ((Fin.cons z a : Fin (r+1) → S) i) ((Fin.cons z a : Fin (r+1) → S) j)

def colMat (j : Fin r) : Matrix (Fin (r+1)) (Fin (r+1)) ℂ :=
  (liftMat K a (a j)).updateRow 0 (Pi.single j.succ 1)

theorem colMat_tail (j : Fin r) (i k : Fin r) :
    colMat K a j i.succ k.succ = K (a i) (a k) := by
  simp [colMat,liftMat]

theorem colMat_replace (j : Fin r) (z : S) :
    ((liftMat K a z).updateRow 0 (Pi.single j.succ 1)) =
      (colMat K a j).updateCol 0 (Fin.cons 0 (fun i => K (a i) z)) := by
  ext i k
  refine Fin.cases ?_ (fun i => ?_) i
  · refine Fin.cases ?_ (fun k => ?_) k
    · simp [colMat]
    · simp [colMat]
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [liftMat]
  · simp [colMat,liftMat]

theorem col_projection [Fintype S] (hp : ∀ x y, ∑ z, K x z * K z y = K x y)
    (j : Fin r) :
    (∑ z, K z (a j) *
      ((liftMat K a z).updateRow 0 (Pi.single j.succ 1)).det) = -minor K a := by
  let v (z : S) : Fin (r+1) → ℂ := Fin.cons 0 (fun i => K (a i) z)
  have he : (∑ z, K z (a j) • v z) =
      Fin.cons 0 (fun i => colMat K a j i.succ j.succ) := by
    funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [v,Finset.sum_apply]
    simp only [Finset.sum_apply,v,Pi.smul_apply,smul_eq_mul,Fin.cons_succ,colMat_tail]
    simpa only [mul_comm] using hp (a k) (a j)
  calc
    _ = ∑ z, (colMat K a j).cramer (K z (a j) • v z) 0 := by
      refine sum_congr rfl fun z _ => ?_
      rw [colMat_replace,map_smul,Pi.smul_apply,smul_eq_mul,cramer_apply]
    _ = _ := by
      rw [← Finset.sum_apply,← map_sum,he,dup_col _ j (by simp [colMat])]
      have hs : (colMat K a j).submatrix Fin.succ Fin.succ =
          Matrix.of (fun i k => K (a i) (a k)) := by
        ext i k
        exact colMat_tail K a j i k
      rw [hs,minor]

theorem lift_split (z : S) :
    minor K (Fin.cons z a) = K z z * minor K a +
      ∑ j : Fin r, K z (a j) *
        ((liftMat K a z).updateRow 0 (Pi.single j.succ 1)).det := by
  have hs : (liftMat K a z).submatrix Fin.succ Fin.succ =
      Matrix.of (fun i k => K (a i) (a k)) := by
    ext i k
    simp [liftMat]
  have h := split_row (liftMat K a z)
  rw [hs] at h
  simpa only [minor,liftMat,of_apply,Fin.cons_zero,Fin.cons_succ] using h

theorem minor_sum [Fintype S] (ht : (∑ x, K x x) = (b:ℂ))
    (hp : ∀ x y, ∑ z, K x z * K z y = K x y) :
    (∑ z, minor K (Fin.cons z a)) = ((b:ℂ) - r) * minor K a := by
  simp_rw [lift_split]
  rw [sum_add_distrib,← sum_mul,ht,sum_comm]
  simp_rw [col_projection K a hp]
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end Sine.HD
end

noncomputable section
namespace Sine.HD
open Finset
open scoped Classical

variable {S : Type} [Fintype S] {r b n : ℕ} (K : S → S → ℂ)
  (ht : (∑ x, K x x) = (b:ℂ)) (hp : ∀ x y, ∑ z, K x z * K z y = K x y)

omit [Fintype S] in
theorem perm_minor (a : Fin n → S) (e : Equiv.Perm (Fin n)) :
    minor K (a ∘ e) = minor K a :=
  Matrix.det_submatrix_equiv_self e (Matrix.of fun i j => K (a i) (a j))

def moment (i : Fin r → Fin n) (f : (Fin r → S) → ℝ) : ℝ :=
  ∑ a : Fin n → S, (minor K a).re * f (a ∘ i)

theorem moment_eq {i j : Fin r → Fin n}
    (hi : Function.Injective i) (hj : Function.Injective j) (f : (Fin r → S) → ℝ) :
    moment K i f = moment K j f := by
  obtain ⟨e,he⟩ := Equiv.Perm.exists_extending_pair j i hj hi
  unfold moment
  apply Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl S))
  intro a
  change _ = (minor K (a ∘ e)).re * f ((a ∘ e) ∘ j)
  rw [perm_minor,Function.comp_assoc,show ⇑e ∘ j = i from funext he]

theorem cons_sum (F : (Fin (n+1) → S) → ℝ) :
    (∑ a, F a) = ∑ a : Fin n → S, ∑ z, F (Fin.cons z a) := by
  let e : S × (Fin n → S) ≃ (Fin (n+1) → S) := Fin.consEquiv (fun _ => S)
  rw [← e.sum_comp F,Fintype.sum_prod_type_right]
  rfl

include ht hp in
theorem moment_succ (i : Fin r → Fin n) (f : (Fin r → S) → ℝ) :
    moment K (Fin.succ ∘ i) f = ((b:ℝ) - n) * moment K i f := by
  unfold moment
  rw [cons_sum,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  have h (z : S) :
      (Fin.cons z a : Fin (n+1) → S) ∘ (Fin.succ ∘ i) = a ∘ i := by
    funext j
    simp
  simp_rw [h]
  rw [← sum_mul,← mul_assoc]
  have hs := congrArg Complex.reCLM (minor_sum K a ht hp)
  rw [map_sum] at hs
  simp only [Complex.reCLM_apply,Complex.mul_re,Complex.sub_re,Complex.natCast_re,
    Complex.sub_im,Complex.natCast_im,sub_zero,zero_mul] at hs
  rw [hs]

include ht hp in
theorem moment_fixed (f : (Fin r → S) → ℝ) (hn : r ≤ n) (hb : n ≤ b)
    (i : Fin r → Fin n) (hi : Function.Injective i) :
    ((b-n).factorial : ℝ) * moment K i f =
      ((b-r).factorial : ℝ) * (∑ y : Fin r → S, (minor K y).re * f y) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [moment_eq K hi Function.injective_id f]
    rfl
  | succ n hn ih =>
    let j := Fin.castLE hn
    have hj : Function.Injective j := Fin.castLE_injective _
    rw [moment_eq K hi ((Fin.succ_injective n).comp hj) f,moment_succ K ht hp,
      ← mul_assoc,← ih (by omega) j hj]
    have hn' : n ≤ b := by omega
    have hw : (b - (n+1)).factorial * (b-n) = (b-n).factorial := by
      calc
        _ = (b - (n+1) + 1) * (b - (n+1)).factorial := by
          rw [show b-(n+1)+1 = b-n by omega, mul_comm]
        _ = _ := by rw [← Nat.factorial_succ,show b-(n+1)+1 = b-n by omega]
    rw [← Nat.cast_sub hn',← Nat.cast_mul,hw]

theorem inj_count (b r : ℕ) :
    ((univ : Finset (Fin r → Fin b)).filter Function.Injective).card =
      b.descFactorial r := by
  let e : {i : Fin r → Fin b // Function.Injective i} ≃ (Fin r ↪ Fin b) :=
    ⟨fun i => ⟨i.1,i.2⟩, fun i => ⟨i,i.injective⟩,fun _ => rfl,fun _ => rfl⟩
  have he := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_fin] at he
  exact he

end Sine.HD
end

noncomputable section
namespace Sine
open Finset
open scoped Classical

theorem marginal {S : Type} [Fintype S] {b r : ℕ} (K : S → S → ℂ)
    (ht : (∑ x, K x x) = (b:ℂ))
    (hp : ∀ x y, ∑ z, K x z * K z y = K x y)
    (hr : r ≤ b) (f : (Fin r → S) → ℝ) :
    (∑ a : Fin b → S, corr K b a *
      (∑ i ∈ (univ : Finset (Fin r → Fin b)).filter Function.Injective, f (a ∘ i))) =
      ∑ y : Fin r → S, (minor K y).re * f y := by
  let J := (univ : Finset (Fin r → Fin b)).filter Function.Injective
  let m := ∑ y : Fin r → S, (minor K y).re * f y
  have hd : (J.card:ℝ) * ((b-r).factorial : ℝ) = b.factorial := by
    rw [show J.card = b.descFactorial r from HD.inj_count b r,
      mul_comm, ← Nat.cast_mul, Nat.factorial_mul_descFactorial hr]
  have hm (i : Fin r → Fin b) (hi : i ∈ J) :
      (∑ a : Fin b → S, corr K b a * f (a ∘ i)) =
        ((b-r).factorial : ℝ) * m / b.factorial := by
    have he := HD.moment_fixed K ht hp f hr le_rfl i (mem_filter.mp hi).2
    rw [Nat.sub_self,Nat.factorial_zero,Nat.cast_one,one_mul] at he
    unfold HD.moment at he
    unfold corr
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div,he]
  simp_rw [mul_sum]
  rw [sum_comm,sum_congr rfl hm,sum_const,nsmul_eq_mul, ← mul_div_assoc,← mul_assoc,hd]
  exact mul_div_cancel_left₀ m (by exact_mod_cast Nat.factorial_ne_zero b)

theorem corr_sum {S : Type} [Fintype S] {b : ℕ} (K : S → S → ℂ)
    (ht : (∑ x, K x x) = (b:ℂ))
    (hp : ∀ x y, ∑ z, K x z * K z y = K x y) :
    (∑ a : Fin b → S, corr K b a) = 1 := by
  have he := HD.moment_fixed K ht hp (fun _ : Fin 0 → S => 1)
    (Nat.zero_le b) le_rfl (Fin.elim0 : Fin 0 → Fin b)
    (fun i => Fin.elim0 i)
  have h0 (a : Fin 0 → S) : minor K a = 1 := Matrix.det_isEmpty
  simp [HD.moment,h0] at he
  unfold corr
  rw [← sum_div,he, div_self]
  exact_mod_cast Nat.factorial_ne_zero b

theorem corr_zero {S : Type} [Fintype S] {b : ℕ} (K : S → S → ℂ)
    (a : Fin b → S) (ha : ¬ Function.Injective a) : corr K b a = 0 := by
  obtain ⟨i,j,he,hij⟩ := Function.not_injective_iff.mp ha
  have hz : minor K a = 0 := by
    unfold minor
    apply Matrix.det_zero_of_row_eq hij
    funext k
    simp [he]
  simp [corr,hz]

end Sine
end

noncomputable section
namespace Sine.Kernel
open Finset Filter Topology
open scoped Classical
open Complex (I)

theorem b_pos {q : ℕ} (hq : 0 < q) : 0 < B q := by
  unfold B
  positivity

theorem t_pos {q : ℕ} (hq : 0 < q) : 0 < T q := Nat.mul_pos hq (b_pos hq)

def phase (t : ℝ) := Complex.exp ((t:ℂ) * I)

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp only [phase, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_norm (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def tone (q r : ℕ) (x : ℝ) := phase (2 * Real.pi * ((r:ℝ)/(B q:ℝ) - 1/2) * x)

theorem wave_sum (q : ℕ) (x : ℝ) :
    wave q x = (∑ r ∈ range (B q), tone q r x) / (B q:ℂ) := rfl

theorem wave_zero {q : ℕ} (hq : 0 < q) : wave q 0 = 1 := by
  have hb : (B q:ℂ) ≠ 0 := by exact_mod_cast (b_pos hq).ne'
  rw [wave_sum]
  simp [tone,phase_zero,hb]

theorem wave_norm {q : ℕ} (hq : 0 < q) (x : ℝ) : ‖wave q x‖ ≤ 1 := by
  have hb : (0:ℝ) < B q := by exact_mod_cast b_pos hq
  rw [wave_sum,norm_div,Complex.norm_natCast,div_le_iff₀ hb,one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp [tone,phase_norm]

theorem sinc_phase (x : ℝ) :
    (2:ℂ) * x * (Real.sinc x:ℂ) = (phase (-x) - phase x) * I := by
  have h : x * Real.sinc x = Real.sin x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [Real.sinc_of_ne_zero hx,mul_div_cancel₀ _ hx]
  rw [mul_assoc, ← Complex.ofReal_mul,h,Complex.ofReal_sin,Complex.two_sin]
  simp [phase]

theorem sinc_eq (x : ℝ) : sinc x = Real.sinc (Real.pi*x) := by
  by_cases hx : x = 0
  · simp [sinc,hx]
  rw [sinc,ite_eq_right hx,Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hx)]

def correction (t : ℝ) := phase t * (Real.sinc t:ℂ)

theorem correction_mul (t : ℝ) :
    (2:ℂ) * t * correction t = (1 - phase (t+t)) * I := by
  calc
    _ = phase t * ((2:ℂ) * t * (Real.sinc t:ℂ)) := by unfold correction; ring
    _ = _ := by
      rw [sinc_phase, ← mul_assoc, mul_sub,← phase_add,
        ← phase_add,add_neg_cancel,phase_zero]

theorem tone_step (q r : ℕ) (x : ℝ) :
    tone q (r+1) x =
      tone q r x * phase (Real.pi*x / B q + Real.pi*x / B q) := by
  unfold tone
  rw [← phase_add]
  congr 1
  push_cast
  ring

theorem tone_limits {q : ℕ} (hq : 0 < q) (x : ℝ) :
    tone q 0 x = phase (-(Real.pi*x)) ∧ tone q (B q) x = phase (Real.pi*x) := by
  have hb : (B q:ℝ) ≠ 0 := by exact_mod_cast (b_pos hq).ne'
  unfold tone
  constructor
  · congr 1
    push_cast
    ring
  · rw [div_self hb]
    congr 1
    ring

theorem wave_corrected {q : ℕ} (hq : 0 < q) (x : ℝ) :
    wave q x * correction (Real.pi*x / B q) = (sinc x : ℂ) := by
  by_cases hx : x = 0
  · simp [correction,hx,phase_zero,sinc,wave_zero hq]
  let t := Real.pi*x / B q
  have he : ((2:ℂ) * ((Real.pi*x:ℝ):ℂ)) ≠ 0 := by
    exact mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero hx))
  apply mul_left_cancel₀ he
  calc
    _ = (∑ r ∈ range (B q), tone q r x) * ((2:ℂ) * t * correction t) := by
      rw [wave_sum]
      unfold t
      rw [Complex.ofReal_div,Complex.ofReal_natCast]
      ring
    _ = (∑ r ∈ range (B q), (tone q r x - tone q (r+1) x)) * I := by
      rw [correction_mul,← mul_assoc,sum_mul]
      refine congrArg (· * I) (sum_congr rfl fun r _ => ?_)
      rw [mul_sub,mul_one,tone_step]
    _ = _ := by
      rw [sum_range_sub' (fun i => tone q i x),(tone_limits hq x).1,(tone_limits hq x).2,
        sinc_eq,sinc_phase]

theorem B_top : Tendsto (fun q : ℕ => (B q:ℝ)) atTop atTop := by
  refine tendsto_natCast_atTop_atTop.comp (show Tendsto B atTop atTop from ?_)
  apply tendsto_atTop_mono (f := id) _ tendsto_id
  intro q
  exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)

theorem wave_limit {u : ℕ → ℝ} {x : ℝ} (h : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun q : ℕ => wave q (u q)) atTop (𝓝 (sinc x : ℂ)) := by
  have ha : Continuous (fun x => (sinc x:ℂ)) := by
    simp_rw [sinc_eq]
    fun_prop
  have hc : Continuous correction := by unfold correction phase; fun_prop
  have ht : Tendsto (fun q => Real.pi * u q / B q) atTop (𝓝 0) :=
    (h.const_mul Real.pi).div_atTop B_top
  have hd : Tendsto (fun q => correction (Real.pi * u q / B q)) atTop (𝓝 1) := by
    simpa only [Function.comp_def,show correction 0 = 1 by simp [correction,phase_zero]]
      using (hc.tendsto 0).comp ht
  have hh := ((ha.tendsto x).comp h).div hd one_ne_zero
  rw [div_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),hd.eventually_ne one_ne_zero] with q hq hne
  exact (div_eq_iff hne).mpr (wave_corrected hq (u q)).symm

end Sine.Kernel
end

noncomputable section
namespace Sine.Kernel
open Finset
open scoped Classical ComplexConjugate
open Complex (I)

theorem phase_conj (t : ℝ) : conj (phase t) = phase (-t) := by
  unfold phase
  rw [← Complex.exp_conj,map_mul,Complex.conj_I,Complex.conj_ofReal,
    Complex.ofReal_neg,mul_neg,neg_mul]

def root (n : ℕ) (k : ℤ) := Complex.exp ((k:ℂ)/n * (2 * Real.pi * I))

theorem root_ne {n : ℕ} {k : ℤ} (hn : 0 < n)
    (hk : k.natAbs < n) (hz : k ≠ 0) : root n k ≠ 1 := by
  intro h
  obtain ⟨m,he⟩ := Complex.exp_eq_one_iff.mp h
  have hc : (2 * (Real.pi:ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd := (div_eq_iff hn').mp (mul_right_cancel₀ hc he)
  have ht : k = m*n := by exact_mod_cast hd
  apply hz
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (show (n:ℤ) ∣ k from
    ⟨m,ht.trans (mul_comm _ _)⟩) (by simpa using hk)

theorem root_pow {n : ℕ} (hn : 0 < n) (k : ℤ) : root n k ^ n = 1 := by
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [root, ← Complex.exp_nat_mul,← mul_assoc,mul_div_cancel₀ _ hn',
    Complex.exp_int_mul_two_pi_mul_I]

theorem root_sum {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : k.natAbs < n)
    (hz : k ≠ 0) : (∑ z : Fin n, root n k ^ z.val) = 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => root n k ^ i)]
  apply mul_right_cancel₀ (sub_ne_zero.mpr (root_ne hn hk hz))
  rw [geom_sum_mul,root_pow hn,sub_self,zero_mul]

def mode (q : ℕ) (r : Fin (B q)) (x : Fin (T q)) :=
  tone q r.val ((x.val:ℝ) / q)

theorem mode_pair (q : ℕ) (r : Fin (B q)) (x y : Fin (T q)) :
    tone q r.val (((x.val:ℝ) - y.val) / q) = mode q r x * conj (mode q r y) := by
  unfold mode tone
  rw [phase_conj,← phase_add]
  congr 1
  ring

theorem mode_inner (q : ℕ) (r s : Fin (B q)) (z : Fin (T q)) :
    conj (mode q r z) * mode q s z =
      root (T q) ((s.val:ℤ)-r.val) ^ z.val := by
  unfold mode tone
  rw [phase_conj,← phase_add,phase,root,← Complex.exp_nat_mul,
    show (T q:ℂ) = q * (B q:ℂ) from Nat.cast_mul ..]
  congr 1
  push_cast
  ring

theorem orthogonal {q : ℕ} (hq : 0 < q) (r s : Fin (B q)) :
    (∑ z, conj (mode q r z) * mode q s z) =
      if s = r then (T q:ℂ) else 0 := by
  simp_rw [mode_inner]
  by_cases he : s = r
  · simp [he,root]
  have hb : B q ≤ T q := Nat.le_mul_of_pos_left _ hq
  rw [ite_eq_right he]
  exact root_sum (t_pos hq) (by omega) (by omega)

theorem K_modes (q : ℕ) (x y : Fin (T q)) :
    K q x y = (∑ r, mode q r x * conj (mode q r y)) / (T q:ℂ) := by
  rw [K,wave_sum,← Fin.sum_univ_eq_sum_range (fun r =>
    tone q r (((x.val:ℝ) - y.val) / q)), div_div,
    show (T q:ℂ) = q * (B q:ℂ) from Nat.cast_mul ..,mul_comm (q:ℂ)]
  simp_rw [mode_pair]

end Sine.Kernel
end

noncomputable section
namespace Sine.Kernel
open Finset
open scoped Classical ComplexConjugate

theorem trace {q : ℕ} (hq : 0 < q) : (∑ x, K q x x) = (B q : ℂ) := by
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  simp only [K,sub_self,zero_div,wave_zero hq,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [show (T q:ℂ) = q * (B q:ℂ) from Nat.cast_mul ..]
  field_simp

def unscaled (q : ℕ) (x y : Fin (T q)) :=
  ∑ r, mode q r x * conj (mode q r y)

theorem prod_unscaled {q : ℕ} (hq : 0 < q) (x y : Fin (T q)) :
    (∑ z, unscaled q x z * unscaled q z y) = (T q:ℂ) * unscaled q x y := by
  unfold unscaled
  simp_rw [sum_mul]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ s, (mode q r x * conj (mode q s y)) *
        (∑ z, conj (mode q r z) * mode q s z) := by
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun z _ => ?_
      ring
    _ = _ := by
      simp_rw [orthogonal hq]
      simp [mul_comm]

theorem project {q : ℕ} (hq : 0 < q) (x y : Fin (T q)) :
    ∑ z, K q x z * K q z y = K q x y := by
  have ht : (T q:ℂ) ≠ 0 := by exact_mod_cast (t_pos hq).ne'
  have h (i j : Fin (T q)) : K q i j = unscaled q i j / (T q:ℂ) := K_modes _ _ _
  simp_rw [h,div_mul_div_comm]
  rw [← sum_div,prod_unscaled hq]
  field_simp

theorem positive {q : ℕ} (hq : 0 < q) (a : Fin (B q) → Fin (T q)) :
    0 ≤ corr (K q) (B q) a := by
  let A : Matrix (Fin (B q)) (Fin (B q)) ℂ := Matrix.of fun i j => mode q j (a i)
  have hh : Matrix.of (fun i j => K q (a i) (a j)) =
      (T q:ℂ)⁻¹ • (A * A.conjTranspose) := by
    ext i j
    rw [Matrix.of_apply,K_modes,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
      div_eq_mul_inv,mul_comm]
    simp [A, Matrix.conjTranspose_apply]
  have hz : minor (K q) a = (((T q:ℝ)⁻¹ ^ B q * Complex.normSq A.det:ℝ) : ℂ) := by
    rw [minor,hh,Matrix.det_smul,Matrix.det_mul,Matrix.det_conjTranspose,Complex.star_def,
      Complex.mul_conj,Fintype.card_fin]
    push_cast
    rfl
  have ht : (0:ℝ) < T q := by exact_mod_cast t_pos hq
  have hn := Complex.normSq_nonneg A.det
  rw [corr,hz,Complex.ofReal_re]
  positivity

end Sine.Kernel
end

noncomputable section
namespace Sine.Blocks.Rounding
open Finset
open scoped Classical

variable {A : Type} [Fintype A]

theorem fill (p : A → ℝ) (h₀ : ∀ a, 0 ≤ p a) (h₁ : (∑ a, p a) = 1) (L : ℕ) :
    ∃ s : Fin L → A, (∀ i, p (s i) ≠ 0) ∧
      ∀ (f : A → ℝ) (C : ℝ), 0 ≤ C → (∀ a, |f a| ≤ C) →
        |(∑ i, f (s i)) - (L:ℝ) * (∑ a, p a * f a)| ≤
          2 * (Fintype.card A:ℝ) * C := by
  obtain ⟨u,hu⟩ : ∃ u, p u ≠ 0 := by
    by_contra! hn
    simp [hn] at h₁
  let c (a : A) := ⌊(L:ℝ) * p a⌋₊
  let R := L - ∑ a, c a
  let d (a : A) := (L:ℝ)*p a - c a
  have hf (a : A) : (c a : ℝ) ≤ (L:ℝ) * p a :=
    Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (h₀ a))
  have hs : (∑ a, c a) ≤ L := by
    have he := sum_le_sum (s := univ) fun a _ => hf a
    rw [← mul_sum,h₁,mul_one] at he
    exact_mod_cast he
  have hd : (R:ℝ) = ∑ a, d a := by
    unfold R d
    rw [Nat.cast_sub hs,Nat.cast_sum,sum_sub_distrib,← mul_sum,h₁,mul_one]
  let X := (Σ a, Fin (c a)) ⊕ Fin R
  let read : X → A := Sum.elim Sigma.fst (fun _ => u)
  have he : Fintype.card (Fin L) = Fintype.card X := by
    simp [X,Fintype.card_sigma,R,Nat.add_sub_of_le hs]
  let e := Fintype.equivOfCardEq he
  refine ⟨read ∘ e,?_,?_⟩
  · intro i
    change p (read (e i)) ≠ 0
    cases e i with
    | inr _ => exact hu
    | inl y =>
      have h := y.2.isLt
      change p y.1 ≠ 0
      intro hz
      simp [c,hz] at h
  intro f C hC hbound
  have hm : (∑ i, f (read (e i))) = (∑ a, (c a:ℝ) * f a) + (R:ℝ) * f u := by
    rw [e.sum_comp (fun i => f (read i))]
    unfold read X
    simp [Fintype.sum_sum_type,Fintype.sum_sigma,nsmul_eq_mul]
  change |(∑ i, f (read (e i))) - _| ≤ _
  rw [hm,hd,sum_mul,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _a : A, 2*C := by
      refine sum_le_sum fun a _ => ?_
      have hda : |d a| ≤ 1 := by
        rw [abs_of_nonneg (sub_nonneg.mpr (hf a))]
        exact (sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le)
      have hb : |f u - f a| ≤ 2*C :=
        (abs_sub _ _).trans ((add_le_add (hbound u) (hbound a)).trans_eq (two_mul _).symm)
      rw [show (c a:ℝ)*f a + d a*f u - (L:ℝ)*(p a*f a) = d a*(f u - f a) by
            unfold d; ring, abs_mul]
      simpa using mul_le_mul hda hb (abs_nonneg _) zero_le_one
    _ = _ := by rw [sum_const,card_univ,nsmul_eq_mul]; ring

end Sine.Blocks.Rounding
end

noncomputable section
namespace Sine.Blocks
open Finset
open scoped Classical
open Sine.Kernel

namespace Rounding

abbrev Row (q : ℕ) := Fin (B q) → Fin (T q)

theorem score_bound {q k : ℕ} (hq : 0 < q) (hk : k ≤ q)
    {g : (Fin k → ℝ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ u, |g u| ≤ C)
    (a : Row q) : |score g (grid q ∘ a)| ≤ (B q : ℝ)^(q+1) * C := by
  have bound (J : Finset (Fin (k+1) → Fin (B q))) :
      |∑ i ∈ J, test g ((grid q ∘ a) ∘ i)| ≤ (B q : ℝ)^(q+1) * C := by
    have hj : J.card ≤ B q ^ (q+1) := by
      refine (card_le_univ J).trans ?_
      rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_fin]
      exact Nat.pow_le_pow_right (b_pos hq) (Nat.succ_le_succ hk)
    have h' : (J.card:ℝ) ≤ (B q : ℝ)^(q+1) := by exact_mod_cast hj
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ J, C := sum_le_sum fun i _ => hg _
      _ = (J.card:ℝ) * C := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right h' hC
  exact bound _

theorem expected {q k : ℕ} (hq : 0 < q) (hk : k ≤ q)
    (g : (Fin k → ℝ) → ℝ) :
    Mesh.targetSum q g =
      (∑ a : Row q, corr (K q) (B q) a * score g (grid q ∘ a)) / B q := by
  have hr : k+1 ≤ B q :=
    (Nat.succ_le_succ hk).trans (Nat.le_mul_of_pos_left _ hq)
  rw [Mesh.targetSum]
  refine congrArg (fun x : ℝ => x / B q) ?_
  refine (marginal (K q) (Kernel.trace hq) (project hq) hr
    (fun y => test g (grid q ∘ y))).symm.trans ?_
  refine sum_congr ?_ fun a _ => ?_
  · ext b
    simp
  refine congrArg (corr (K q) (B q) a * ·) ?_
  unfold score
  refine sum_congr ?_ fun i _ => ?_
  · ext j
    simp
  rfl

theorem scale_error {q L : ℕ} (hq : 0 < q) (hL : 0 < L)
    (hl : q * 2 * Fintype.card (Row q) * B q ^ (q+1) ≤ L)
    {x y C : ℝ} (hC : 0 ≤ C)
    (he : |x - (L:ℝ) * y| ≤
      2 * (Fintype.card (Row q):ℝ) * ((B q : ℝ)^(q+1) * C)) :
    |x / ((L:ℝ)*B q) - y / B q| ≤ C / q := by
  have h₁ : (0:ℝ) < q := by exact_mod_cast hq
  have h₂ : (0:ℝ) < L := by exact_mod_cast hL
  have h₃ : (0:ℝ) < B q := by exact_mod_cast b_pos hq
  have hb : (q:ℝ) * 2 * Fintype.card (Row q) * (B q:ℝ)^(q+1) ≤ (L:ℝ)*B q := by
    exact_mod_cast hl.trans (Nat.le_mul_of_pos_right _ (b_pos hq))
  rw [show x / ((L:ℝ)*B q) - y / B q = (x - L*y) / ((L:ℝ)*B q) by
      field_simp, abs_div,abs_of_pos (mul_pos h₂ h₃),
    div_le_div_iff₀ (mul_pos h₂ h₃) h₁]
  refine (mul_le_mul_of_nonneg_right he h₁.le).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb hC)
  exact le_of_eq (by ring)

end Rounding

theorem sampling {q : ℕ} (hq : 2 ≤ q) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∃ s : Samples q L,
      admissible s ∧ ∀ k : ℕ, k ≤ q → ∀ (g : (Fin k → ℝ) → ℝ) (C : ℝ),
      0 ≤ C → (∀ u, |g u| ≤ C) →
      |(∑ i, score g (grid q ∘ s i)) / ((L:ℝ)*B q) - Sine.Mesh.targetSum q g| ≤ C / q := by
  have hp : 0 < q := by omega
  let p : Rounding.Row q → ℝ := corr (K q) (B q)
  have hm : (∑ a, p a) = 1 := corr_sum (K q) (Kernel.trace hp) (project hp)
  let R := q * 2 * Fintype.card (Rounding.Row q) * B q ^ (q+1)
  refine ⟨R+1,Nat.succ_pos _,?_⟩
  intro L hl
  obtain ⟨s,hs,he⟩ := Rounding.fill p (positive hp) hm L
  refine ⟨s,?_,?_⟩
  · intro i
    by_contra hn
    exact hs i (corr_zero (K q) (s i) hn)
  intro k hk g C hC hg
  rw [Rounding.expected hp hk g]
  apply Rounding.scale_error hp (Nat.lt_of_lt_of_le (Nat.succ_pos _) hl)
    ((Nat.le_succ R).trans hl) hC
  exact he (fun a => score g (grid q ∘ a)) _ (by positivity)
    (Rounding.score_bound hp hk hC hg)

end Sine.Blocks
end

noncomputable section
namespace Sine.Blocks
open Finset
namespace HJ

variable {q L M r : ℕ} {s : Samples q L}

lemma grid_nonneg (x : Fin (T q)) : 0 ≤ grid q x := by unfold grid; positivity

lemma grid_small (x : Fin (T q)) : grid q x + q < B q := by
  have h : (x.val:ℝ) < T q := by exact_mod_cast x.isLt
  unfold grid
  unfold T B at *
  push_cast at *
  rw [←lt_sub_iff_add_lt,div_lt_iff₀ (by positivity)]
  linarith only [h]

lemma forward {i j : Main q L} (h : i.1 < j.1) :
    base s i + q < base s j := by
  have hle : (i.1.val:ℝ)+1 ≤ j.1.val := by
    exact_mod_cast (show i.1.val+1 ≤ j.1.val from h)
  unfold base
  linarith only [grid_small (s i.1 i.2),grid_nonneg (s j.1 j.2),
    mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α:=ℝ) (B q))]

lemma room (hm : L*B q + r = M) (i : Main q L) :
    base s i + q < (M:ℝ)-r := by
  have he : (L:ℝ)*B q+r = M := by exact_mod_cast hm
  have hle : (i.1.val:ℝ)+1 ≤ L := by
    exact_mod_cast (show i.1.val+1 ≤ L from i.1.isLt)
  unfold base
  linarith only [he,grid_small (s i.1 i.2),
    mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg (α:=ℝ) (B q))]

lemma tail_lo (M r : ℕ) (j : Fin r) : (M:ℝ)-r ≤ Spike.line M r j := by
  unfold Spike.line
  linarith [Nat.cast_nonneg (α:=ℝ) r,Nat.cast_nonneg (α:=ℝ) j.val]

lemma separated (hm : L*B q + r = M) (i : Main q L) (j : Fin r) :
    base s i + q < Spike.line M r j :=
  (room hm i).trans_le (tail_lo M r j)

lemma base_inj (hs : admissible s) : Function.Injective (base s) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ h
  have hij : i = j := by
    rcases lt_trichotomy i j with h₁|h₁|h₁
    · have hf := forward (s:=s) (i:=(i,u)) (j:=(j,v)) h₁
      linarith only [h,hf,Nat.cast_nonneg (α:=ℝ) q]
    · exact h₁
    · have hf := forward (s:=s) (i:=(j,v)) (j:=(i,u)) h₁
      linarith only [h,hf,Nat.cast_nonneg (α:=ℝ) q]
  subst j
  simp only [base,grid,add_right_inj] at h
  have ha := (div_left_inj₀ (show (q:ℝ)+1 ≠ 0 by positivity)).mp h
  have hb : (s i u).val = (s i v).val := by exact_mod_cast ha
  rw [hs i (Fin.ext hb)]

lemma join_inj (hs : admissible s) (hm : L*B q + r = M) :
    Function.Injective (joined s M r) := by
  have hh (i : Main q L) (j : Fin r) : base s i ≠ Spike.line M r j := by
    have := separated (s:=s) hm i j
    linarith [Nat.cast_nonneg (α:=ℝ) q]
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (base_inj hs h)
  · exact (hh i j h).elim
  · exact (hh j i h.symm).elim
  · change Spike.line M r i = Spike.line M r j at h
    unfold Spike.line at h
    have hv : (i.val:ℝ) = j.val := by linarith
    exact congrArg Sum.inr (Fin.ext (by exact_mod_cast hv))

end HJ

theorem fit {q L M r : ℕ} {s : Samples q L} (_hq : 1 ≤ q) (hs : admissible s)
    (hm : L*B q + r = M) :
    (∀ i, base s i ≤ (M:ℝ)-r) ∧ Function.Injective (joined s M r) ∧
    ∀ i, 0 ≤ joined s M r i ∧ joined s M r i ≤ M := by
  have h (i : Main q L) : base s i ≤ (M:ℝ)-r := by
    linarith only [HJ.room (s:=s) hm i,Nat.cast_nonneg (α:=ℝ) q]
  refine ⟨h,HJ.join_inj hs hm,?_⟩
  rintro (i|j)
  · change 0 ≤ base s i ∧ base s i ≤ (M:ℝ)
    exact ⟨add_nonneg (by positivity) (HJ.grid_nonneg _), by
      linarith only [h i,Nat.cast_nonneg (α:=ℝ) r]⟩
  · change 0 ≤ Spike.line M r j ∧ Spike.line M r j ≤ (M:ℝ)
    have hr : (r:ℝ) ≤ M := by exact_mod_cast (show r ≤ M by omega)
    have hj : (j.val:ℝ) < r := by exact_mod_cast j.isLt
    exact ⟨(sub_nonneg.mpr hr).trans (HJ.tail_lo M r j),by unfold Spike.line;linarith⟩

end Sine.Blocks
end

noncomputable section
namespace Sine.Blocks
open Finset
open scoped Classical

namespace HJ
variable {q L M r k : ℕ} {s : Samples q L}

def tag : Index q L r → Option (Fin L) := Sum.elim (fun i => some i.1) (fun _ => none)

lemma mixed (hm : L*B q+r=M) {i j : Index q L r} (h : tag i ≠ tag j) :
    (q:ℝ) ≤ |joined s M r i-joined s M r j| := by
  rcases i with i|i <;> rcases j with j|j
  · change some i.1 ≠ some j.1 at h
    change (q:ℝ) ≤ |base s i - base s j|
    rcases lt_trichotomy i.1 j.1 with h₁|h₁|h₁
    · exact le_trans (by linarith only [forward (s:=s) (i:=i) (j:=j) h₁])
        (neg_le_abs (base s i-base s j))
    · exact (h (congrArg some h₁)).elim
    · exact le_trans (by linarith only [forward (s:=s) (i:=j) (j:=i) h₁])
        (le_abs_self (base s i-base s j))
  · exact le_trans (by linarith only [separated (s:=s) hm i j])
      (neg_le_abs (base s i-Spike.line M r j))
  · exact le_trans (by linarith only [separated (s:=s) hm j i])
      (le_abs_self (Spike.line M r i-base s j))
  · exact (h rfl).elim

lemma constant (hm : L*B q+r=M) {g : (Fin k → ℝ) → ℝ}
    (hg : ∀ x, (q:ℝ) ≤ ‖x‖ → g x = 0) {u : Fin (k+1) → Index q L r}
    (hu : test g (joined s M r ∘ u) ≠ 0) (i : Fin (k+1)) :
    tag (u i) = tag (u 0) := by
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
    by_contra h
    let x := fun i : Fin k => joined s M r (u i.succ)-joined s M r (u 0)
    apply hu
    apply hg x
    have hb := norm_le_pi_norm x j
    rw [Real.norm_eq_abs] at hb
    exact (mixed (s:=s) hm h).trans hb

def part (s : Samples q L) (M r : ℕ) (g : (Fin k → ℝ) → ℝ) (p : Option (Fin L)) :=
  ∑ u ∈ (univ.filter Function.Injective).filter (fun u : Fin (k+1) → Index q L r =>
    tag (u 0) = p), test g (joined s M r ∘ u)

lemma part_sum (s : Samples q L) (M r : ℕ) (g : (Fin k → ℝ) → ℝ) :
    score g (joined s M r) = (∑ i, part s M r g (some i)) + part s M r g none := by
  rw [add_comm,←Fintype.sum_option (part s M r g)]
  refine Eq.trans ?_ (sum_fiberwise
    ((univ : Finset (Fin (k+1) → Index q L r)).filter Function.Injective)
    (fun u => tag (u 0)) (fun u => test g (joined s M r ∘ u))).symm
  unfold score
  apply sum_congr _ (fun _ _ => rfl)
  ext u
  simp only [mem_filter]

lemma part_eq (hm : L*B q+r=M) {g : (Fin k → ℝ) → ℝ}
    (hg : ∀ x, (q:ℝ) ≤ ‖x‖ → g x = 0) (p : Option (Fin L))
    {β : Type} [Fintype β] (e : β → Index q L r) (he : Function.Injective e)
    (hp : ∀ i, tag (e i) = p) (hs : ∀ i, tag i = p → ∃ j, e j=i)
    (x : β → ℝ) (a : ℝ) (hx : ∀ i, joined s M r (e i) = a+x i) :
    part s M r g p = score g x := by
  let f := fun u : Fin (k+1) → β => e ∘ u
  let U := (univ : Finset (Fin (k+1) → β)).filter Function.Injective
  let S := ((univ : Finset (Fin (k+1) → Index q L r)).filter Function.Injective).filter
    (fun u => tag (u 0) = p)
  have hf : Function.Injective f := by
    intro u v huv
    funext i
    exact he (congrFun huv i)
  have hsub : U.image f ⊆ S := by
    intro u hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,he.comp (mem_filter.mp hv).2⟩,hp _⟩
  have hzero (u) (hu : u ∈ S) (hn : u ∉ U.image f) :
      test g (joined s M r ∘ u) = 0 := by
    by_contra hne
    obtain ⟨hu₁,hu₂⟩ := mem_filter.mp hu
    have hi : Function.Injective u := (mem_filter.mp hu₁).2
    choose v hv using fun i => hs (u i) ((constant hm hg hne i).trans hu₂)
    have hv' : Function.Injective v := by
      intro i j hij
      apply hi
      rw [←hv i,←hv j,hij]
    exact hn (mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv'⟩,funext hv⟩)
  calc
    _ = ∑ u ∈ U.image f, test g (joined s M r ∘ u) := (sum_subset hsub hzero).symm
    _ = _ := by
      rw [sum_image hf.injOn]
      apply sum_congr rfl
      intro u _
      unfold test
      apply congrArg g
      funext j
      simp only [Function.comp_apply,f,hx,add_sub_add_left_eq_sub]

end HJ

theorem score_sum {q L M r k : ℕ} {s : Samples q L} (_hq : 1 ≤ q) (hm : L*B q+r=M)
    (g : (Fin k → ℝ) → ℝ) (hg : ∀ x, (q:ℝ) ≤ ‖x‖ → g x = 0) :
    score g (joined s M r) = (∑ i, score g (grid q ∘ s i)) + score g (Spike.line M r) := by
  rw [HJ.part_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro i _
    apply HJ.part_eq hm hg (some i) (fun j => Sum.inl (i,j)) _ _ _ _ ((i.val:ℝ)*B q)
    · intro j
      rfl
    · intro j l h
      exact congrArg Prod.snd (Sum.inl.inj h)
    · intro j
      rfl
    · rintro (⟨j,u⟩|v) h
      · change some j = some i at h
        have := Option.some.inj h
        subst j
        exact ⟨u,rfl⟩
      · cases h
  · apply HJ.part_eq hm hg none Sum.inr Sum.inr_injective (fun _ => rfl) _ _ 0
    · intro j
      exact (zero_add _).symm
    · rintro (u|v) h
      · cases h
      · exact ⟨v,rfl⟩

end Sine.Blocks
end

noncomputable section
namespace Sine.Spike.HF
open Finset Filter

def u (x : ℝ) := x^2/(1+x^2)
def v (x : ℝ) := x/(1+x^2)
def g (x y : ℝ) := (x^2*y^2+2*x*y)/((1+x^2)*(1+y^2))

lemma g_split (x y : ℝ) : g x y = u x*u y + 2*v x*v y := by
  unfold g u v
  field_simp

lemma g_small (x y : ℝ) : ‖g x y‖ < 1 := by
  have h : 0 < (1+x^2)*(1+y^2) := by positivity
  rw [Real.norm_eq_abs,g,abs_lt,lt_div_iff₀ h,div_lt_iff₀ h]
  constructor
  · linarith only [sq_nonneg (x+y),sq_nonneg (x*y)]
  · linarith only [sq_nonneg (x-y)]

lemma expand (x y a b : ℝ) :
    HasSum (fun n : ℕ => (a/(1+x^2))*(b/(1+y^2))*g x y^n) (a*b/(1+(x-y)^2)) := by
  have h : 1-g x y = (1+(x-y)^2)/((1+x^2)*(1+y^2)) := by
    unfold g
    field_simp
    ring
  have ht := (hasSum_geometric_of_norm_lt_one (g_small x y)).mul_left
    ((a/(1+x^2))*(b/(1+y^2)))
  rw [h] at ht
  convert ht using 1
  field_simp

variable {α : Type} [Fintype α]

lemma gram (x : α → ℝ) (n : ℕ) (w : α → ℝ) :
    0 ≤ ∑ i, ∑ j, w i * w j * g (x i) (x j)^n := by
  induction n generalizing w with
  | zero =>
    simp only [pow_zero,mul_one,←mul_sum,←sum_mul]
    exact mul_self_nonneg _
  | succ n ih =>
    refine le_trans (add_nonneg (ih (fun i => w i*u (x i)))
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (ih (fun i => w i*v (x i))))) ?_
    apply le_of_eq
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [pow_succ, g_split]
    ring

lemma gram_sum (x w : α → ℝ) :
    0 ≤ ∑ i, ∑ j, (w i*w j)/(1+(x i-x j)^2) := by
  have hs : HasSum (fun n : ℕ => ∑ i, ∑ j,
      (w i/(1+x i^2))*(w j/(1+x j^2))*g (x i) (x j)^n)
      (∑ i, ∑ j, (w i*w j)/(1+(x i-x j)^2)) := by
    apply hasSum_sum
    intro i _
    apply hasSum_sum
    intro j _
    exact expand _ _ _ _
  exact HasSum.nonneg (fun n => gram x n (fun i => w i/(1+x i^2))) hs

lemma raw_nonneg (M : ℕ) (x : α → ℝ) : 0 ≤ raw M x := by
  let y i := x i / Real.log M
  let a i := 4*Real.pi*x i
  refine (add_nonneg (gram_sum y (fun i => Real.cos (a i)))
    (gram_sum y (fun i => Real.sin (a i)))).trans ?_
  apply le_of_eq
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [←add_div,←Real.cos_sub,W,mul_sub]
  unfold a y
  rw [sub_div]

end Sine.Spike.HF
end

noncomputable section
namespace Sine.Spike
open Finset

private lemma xl_weight {M r : ℕ} (i j : Fin r) :
    W M (line M r i - line M r j) =
      1 / (1 + (((i.val:ℝ) - j.val) / Real.log M)^2) := by
  rw [W, show line M r i - line M r j = (i.val:ℝ) - j.val by unfold line; ring,
    show 4 * Real.pi * ((i.val:ℝ) - j.val) =
      ((2*((i.val:ℤ) - j.val):ℤ):ℝ)*(2*Real.pi) by push_cast; ring,
    Real.cos_int_mul_two_pi]

lemma line_pos (M r : ℕ) (i j : Fin r) :
    0 ≤ W M (line M r i - line M r j) := by
  rw [xl_weight]
  positivity

private lemma xl_close {M r l : ℕ} (hl : (l:ℝ) ≤ Real.log M) (hL : 0 < Real.log M)
    (hp : 0 < l) (i j : Fin r) (h : i.val/l = j.val/l) :
    1/2 ≤ W M (line M r i - line M r j) := by
  have ha := Nat.mod_add_div i.val l
  have hb := Nat.mod_add_div j.val l
  rw [h] at ha
  have hi := Nat.mod_lt i.val hp
  have hj := Nat.mod_lt j.val hp
  have h₁ : (i.val:ℝ) ≤ j.val+(l:ℝ) := by
    exact_mod_cast (show i.val ≤ j.val+l by omega)
  have h₂ : (j.val:ℝ) ≤ i.val+(l:ℝ) := by
    exact_mod_cast (show j.val ≤ i.val+l by omega)
  have h₃ : (((i.val:ℝ)-j.val)/Real.log M)^2 ≤ 1 := by
    have h₄ : |((i.val:ℝ)-j.val)/Real.log M| ≤ 1 := by
      rw [abs_le,le_div_iff₀ hL,div_le_iff₀ hL]
      constructor <;> linarith
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) h₄ 2
  rw [xl_weight]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

private lemma xl_count {s : Finset ℕ} (a : ℕ → ℝ) {r L : ℝ}
    (hL : 0 ≤ L) (hs : (s.card:ℝ)*L ≤ 4*r) (ha : r ≤ 4*∑ i ∈ s, a i) :
    r*L/128 ≤ ∑ i ∈ s, a i * (a i * (1/2)) := by
  have hx : (∑ i ∈ s, (a i * (L/16) - L^2/512)) ≤
      ∑ i ∈ s, a i * (a i * (1/2)) := by
    apply sum_le_sum
    intro i _
    nlinarith only [sq_nonneg (a i - L/16)]
  rw [sum_sub_distrib, ← sum_mul, sum_const, nsmul_eq_mul] at hx
  exact le_trans (by linarith only [mul_le_mul_of_nonneg_right ha hL,
    mul_le_mul_of_nonneg_right hs hL]) hx

theorem retained {M r : ℕ} (hL : 2 ≤ Real.log M) (hr : Real.log M ≤ r)
    (t : Finset (Fin r)) (ht : r ≤ 4*t.card) :
    (r:ℝ)*Real.log M/128 ≤ ∑ i ∈ t, ∑ j ∈ t, W M (line M r i - line M r j) := by
  let l := ⌊Real.log M⌋₊
  have hl : (l:ℝ) ≤ Real.log M := Nat.floor_le (by linarith)
  have hb : Real.log M < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hp : 0 < l := by exact_mod_cast (show (0:ℝ) < l by linarith)
  let g : Fin r → ℕ := fun i => i.val/l
  let s := range (r/l+1)
  let u := fun k => t.filter (fun i => g i = k)
  have hmap : ∀ i ∈ t, g i ∈ s := fun i _ =>
    mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right i.isLt.le))
  have hs : (s.card:ℝ)*Real.log M ≤ 4*r := by
    have hd : ((r/l:ℕ):ℝ)*l ≤ (r:ℝ) := by exact_mod_cast Nat.div_mul_le_self r l
    have he : (l:ℝ) ≤ r := hl.trans hr
    have h₂ : Real.log M ≤ 2*(l:ℝ) := by linarith
    simp only [s, card_range, Nat.cast_add, Nat.cast_one]
    linarith only [hd,he,mul_le_mul_of_nonneg_left h₂
      (show (0:ℝ) ≤ ((r/l:ℕ):ℝ)+1 by positivity)]
  have ha : (r:ℝ) ≤ 4 * ∑ k ∈ s, ((u k).card:ℝ) := by
    have hh : t.card = ∑ k ∈ s, (u k).card :=
      card_eq_sum_card_fiberwise (f := g) (fun i hi => hmap i hi)
    rw [hh] at ht
    exact_mod_cast ht
  refine (xl_count (s := s) (fun k => ((u k).card:ℝ)) (by linarith) hs ha).trans ?_
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_le_sum
  intro k _
  change ((u k).card:ℝ) * (((u k).card:ℝ) * (1/2)) ≤
    ∑ i ∈ u k, ∑ j ∈ t, W M (line M r i - line M r j)
  calc
    _ = ∑ _i ∈ u k, ∑ _j ∈ u k, (1/2:ℝ) := by simp only [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (show u k ⊆ t from
        filter_subset (fun i => g i = k) t)
        (fun j _ _ => line_pos M r i j))
      apply sum_le_sum
      intro j hj
      exact xl_close hl (by linarith) hp i j
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)

end Sine.Spike
end

noncomputable section
namespace Sine.Spike.Guard
open Finset Filter MeasureTheory Topology
open scoped Classical

variable {M r : ℕ}

def bil (x : Fin M → ℝ) (S T : Finset (Fin M)) :=
  ∑ i ∈ S, ∑ j ∈ T, W M (x i - x j)

lemma symm (x : Fin M → ℝ) (S T : Finset (Fin M)) : bil x S T = bil x T S := by
  rw [bil,bil,sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [W,W,←neg_sub (x i) (x j),mul_neg,neg_div,Real.cos_neg,neg_sq]

lemma pos (x : Fin M → ℝ) (S : Finset (Fin M)) : 0 ≤ bil x S S := by
  have h := HF.raw_nonneg M (fun i : ↥S => x i.val)
  apply h.trans_eq
  unfold raw bil
  rw [← sum_coe_sort S (fun i => ∑ j ∈ S, W M (x i - x j))]
  exact sum_congr rfl fun i _ => sum_coe_sort S (fun j => W M (x i - x j))

lemma split (x : Fin M → ℝ) {S T : Finset (Fin M)} (ht : T ⊆ S) :
    bil x S S = bil x (S \ T) (S \ T) + bil x T T + 2*bil x (S \ T) T := by
  have cut (U : Finset (Fin M)) : bil x S U = bil x (S \ T) U + bil x T U :=
    (sum_sdiff ht).symm
  rw [cut S,symm x (S \ T) S,symm x T S,cut,cut,symm x T (S \ T)]
  ring

lemma pair (hL : 0 < Real.log M) (hr : 128*Real.log M^2 ≤ (r:ℝ))
    {a : ℝ} (ha : a ≤ (M:ℝ)-r) (j : Fin r) (hj : r ≤ 2*j.val) :
    -(1/(32*(r:ℝ))) ≤ W M (a - line M r j) := by
  have hr' : (0:ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hd : (r:ℝ)/2 ≤ line M r j - a := by
    have he : (r:ℝ) ≤ 2*(j.val:ℝ) := by exact_mod_cast hj
    unfold line
    linarith
  have hb : 32*(r:ℝ) ≤ 1+((a-line M r j)/Real.log M)^2 := by
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (r:ℝ)/2) hd 2
    have : 32*(r:ℝ) ≤ ((a-line M r j)/Real.log M)^2 := by
      rw [div_pow,le_div_iff₀ (pow_pos hL 2)]
      linarith only [hs,mul_le_mul_of_nonneg_right hr hr'.le]
    linarith
  unfold W
  calc
    _ ≤ -(1/(1+((a-line M r j)/Real.log M)^2)) :=
      neg_le_neg (one_div_le_one_div_of_le (by positivity) hb)
    _ ≤ _ := by
      rw [←neg_div]
      exact div_le_div_of_nonneg_right (Real.neg_one_le_cos _) (by positivity)

lemma cross (hL : 0 < Real.log M) (hr : 128*Real.log M^2 ≤ (r:ℝ))
    (x : Fin M → ℝ) (hx : ∀ i, x i ≤ (M:ℝ)-r ∨ ∃ j, x i = line M r j)
    (U T : Finset (Fin M)) (ht : T.card ≤ r)
    (hT : ∀ i ∈ T, ∃ j : Fin r, x i = line M r j ∧ r ≤ 2*j.val) :
    -((M:ℝ)/32) ≤ bil x U T := by
  have hr' : (0:ℝ) < r := lt_of_lt_of_le (by positivity) hr
  have hu : (U.card:ℝ) ≤ M := by
    exact_mod_cast (show U.card ≤ M by simpa using card_le_univ U)
  calc
    _ ≤ ∑ _ ∈ U, -(1/32:ℝ) := by rw [sum_const,nsmul_eq_mul]; linarith
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      calc
        _ ≤ ∑ _ ∈ T, -(1/(32*(r:ℝ))) := by
          rw [sum_const, nsmul_eq_mul,mul_neg,neg_le_neg_iff,←mul_div_assoc,div_le_iff₀ (by positivity)]
          linarith [show (T.card:ℝ) ≤ r by exact_mod_cast ht]
        _ ≤ _ := by
          apply sum_le_sum
          intro j hj
          obtain ⟨k,hk,hk'⟩ := hT j hj
          rw [hk]
          rcases hx i with hi|⟨l,hi⟩
          · exact pair hL hr hi k hk'
          · rw [hi]
            exact le_trans (by simp) (line_pos M r l k)

end Sine.Spike.Guard
end

noncomputable section
namespace Sine.Spike.Guard
open Finset Filter MeasureTheory Topology
open scoped Classical

lemma mass {M r : ℕ} (hr : 8 ≤ r)
    (f : Fin r → Fin M) (hf : Function.Injective f)
    (D : Finset (Fin M)) (hD : 8*D.card ≤ r) :
    ∃ t : Finset (Fin r), r ≤ 4*t.card ∧ t.image f ⊆ univ \ D ∧
      ∀ j ∈ t, r ≤ 2*j.val := by
  let early := univ.filter (fun j : Fin r => 2*j.val < r)
  let gone := univ.filter (fun j : Fin r => f j ∈ D)
  let t := univ.filter (fun j : Fin r => r ≤ 2*j.val ∧ f j ∉ D)
  have he : early.card ≤ (r+1)/2 := by
    rw [← card_range ((r+1)/2),← card_image_of_injective early Fin.val_injective]
    apply card_le_card
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    have := (mem_filter.mp hj).2
    exact mem_range.mpr (by omega)
  have hg : gone.card ≤ D.card := by
    rw [← card_image_of_injective gone hf]
    apply card_le_card
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp hj).2
  have hu : (univ : Finset (Fin r)) ⊆ early ∪ gone ∪ t := by
    intro j _
    by_cases hj : 2*j.val < r
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,hj⟩))))
    by_cases hd : f j ∈ D
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,hd⟩))))
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,le_of_not_gt hj,hd⟩))
  have hc := (card_le_card hu).trans (card_union_le _ _)
  rw [card_univ,Fintype.card_fin] at hc
  have := card_union_le early gone
  refine ⟨t,by omega,?_,fun j hj => (mem_filter.mp hj).2.1⟩
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  exact mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp hj).2.2⟩

end Sine.Spike.Guard
end

noncomputable section
namespace Sine.Spike.Guard
open Finset Filter MeasureTheory Topology
open scoped Classical

lemma eventually_large :
    ∀ᶠ M : ℕ in atTop, 2 ≤ Real.log M ∧ 256*Real.log M^3 ≤ (M:ℝ) := by
  have hm : Tendsto (fun M : ℕ => (M:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (Real.tendsto_log_atTop.comp hm).eventually (eventually_ge_atTop 2)
  have hp := ((Real.tendsto_pow_log_div_mul_add_atTop 1 0 3 (by norm_num)).comp hm).eventually
    (gt_mem_nhds (by norm_num : (0:ℝ)<1/256))
  filter_upwards [hl,hp,eventually_ge_atTop 1] with M h₁ h₂ h₃
  refine ⟨h₁,?_⟩
  change Real.log M^3/(1*(M:ℝ)+0) < 1/256 at h₂
  rw [one_mul,add_zero,div_lt_iff₀ (show (0:ℝ) < M by exact_mod_cast (show 0 < M by omega))] at h₂
  linarith

lemma scale {L m q r d : ℝ} (hL : 2 ≤ L) (hm : 256*L^3 ≤ m)
    (hq : 1 ≤ q) (hq' : (32*q)^2 ≤ L) (h : m ≤ 2*q*r) (hr : 0 ≤ r)
    (hd : d ≤ m / Real.sqrt L) :
    128*L^2 ≤ r ∧ 8*d ≤ r ∧ (1/16)*Real.sqrt L*m ≤ r*L/128 + 2*(-(m/32)) := by
  have hL₀ : 0 < L := by linarith
  have hn : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hqL : q ≤ L := by nlinarith
  have hs : 32*q ≤ Real.sqrt L := by
    nlinarith [Real.sq_sqrt hL₀.le, Real.sqrt_nonneg L]
  have hs' : 1 ≤ Real.sqrt L := by linarith
  have h₁ : 16*m ≤ Real.sqrt L*r := by
    linarith only [h, mul_le_mul_of_nonneg_right hs hr]
  refine ⟨?_,?_,?_⟩
  · apply (mul_le_mul_iff_right₀ hL₀).mp
    linarith only [hm,h,mul_le_mul_of_nonneg_right hqL hr]
  · have hd' := (le_div_iff₀ (by positivity)).mp hd
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hL₀)
    linarith
  · have hsL := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg L)
    rw [← mul_assoc _ _ r,← sq,Real.sq_sqrt hL₀.le] at hsL
    linarith only [hsL,mul_le_mul_of_nonneg_right hs' hn.le]

end Sine.Spike.Guard
end

noncomputable section
namespace Sine.Spike.Guard
open Finset Filter MeasureTheory Topology
open scoped Classical

open Sine.Blocks Sine.Assembly

lemma energy {M r : ℕ} (hL : 2 ≤ Real.log M) (hr : 128*Real.log M^2 ≤ (r:ℝ))
    (x : Fin M → ℝ) (hx : ∀ i, x i ≤ (M:ℝ)-r ∨ ∃ j, x i = line M r j)
    (f : Fin r → Fin M) (hf : Function.Injective f) (he : ∀ i, x (f i) = line M r i)
    (D : Finset (Fin M)) (hD : 8*D.card ≤ r) :
    (r:ℝ)*Real.log M/128 + 2*(-((M:ℝ)/32)) ≤ bil x (univ \ D) (univ \ D) := by
  have hr' : 8 ≤ r := by exact_mod_cast (show (8:ℝ) ≤ r by nlinarith)
  obtain ⟨t,ht,hts,hjt⟩ := mass hr' f hf D hD
  let S := univ \ D
  let T := t.image f
  have ht' : T.card ≤ r := by
    rw [show T = t.image f from rfl,card_image_of_injective _ hf]
    simpa using card_le_univ t
  have hT (i) (hi : i ∈ T) : ∃ j : Fin r, x i = line M r j ∧ r ≤ 2*j.val := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact ⟨j,he _,hjt _ hj⟩
  have heT : (r:ℝ)*Real.log M/128 ≤ bil x T T := by
    unfold bil T
    simp_rw [sum_image hf.injOn,he]
    exact retained hL (by nlinarith) t ht
  rw [split x hts]
  exact add_le_add (heT.trans (le_add_of_nonneg_left (pos x (S \ T))))
    (mul_le_mul_of_nonneg_left (cross (by linarith) hr x hx (S \ T) T ht' hT) (by norm_num))

theorem robust {q L M r : ℕ} {s : Samples q L} (hq : 1 ≤ q)
    (hL : 2 ≤ Real.log M) (hg : 256*Real.log M^3 ≤ (M:ℝ))
    (hlog : (32*(q:ℝ))^2 ≤ Real.log M) (hm : M ≤ 2*q*r)
    (e : Fin M ≃ Index q L r) (hb : ∀ i, base s i ≤ (M:ℝ)-r) :
    stable (1/16) M (joined s M r ∘ e) := by
  intro D hD
  have hlog' : 0 < Real.log M := by linarith
  have hp : (0:ℝ) < M := lt_of_lt_of_le (by positivity) hg
  have hd : (D.card:ℝ) ≤ (M:ℝ) / Real.sqrt (Real.log M) :=
    (Nat.cast_le.mpr hD).trans (Nat.floor_le (by positivity))
  obtain ⟨hr,hrD,hs⟩ := scale hL hg (show (1:ℝ) ≤ q by exact_mod_cast hq)
    hlog (by exact_mod_cast hm) (Nat.cast_nonneg r) hd
  let f := fun i : Fin r => e.symm (Sum.inr i)
  have hf : Function.Injective f := e.symm.injective.comp Sum.inr_injective
  have he (i) : (joined s M r ∘ e) (f i) = line M r i := by
    simp [f,joined]
  have hx (i) : (joined s M r ∘ e) i ≤ (M:ℝ)-r ∨ ∃ j, (joined s M r ∘ e) i = line M r j := by
    simp only [Function.comp_apply]
    rcases e i with j | j
    · exact Or.inl (hb j)
    · exact Or.inr ⟨j,rfl⟩
  exact (le_div_iff₀ hp).mpr (hs.trans (energy hL hr _ hx f hf he D (by exact_mod_cast hrD)))

end Sine.Spike.Guard
end

noncomputable section
namespace Sine.Blocks.XD
open Finset

variable {q L M r : ℕ}

def pos (i : Main q L) : ℕ := i.1.val * B q + i.2.val
def idx : Index q L r → ℕ := Sum.elim pos (fun j => L*B q + j.val)

lemma pos_before (i : Main q L) {b : ℕ} (h : i.1.val < b) : pos i < b*B q := by
  have hm := Nat.mul_le_mul_right (B q) (show i.1.val+1 ≤ b from h)
  rw [Nat.add_mul,one_mul] at hm
  exact lt_of_lt_of_le (Nat.add_lt_add_left i.2.isLt _) hm

lemma pos_lt {i j : Main q L} (h : i.1 < j.1) : pos i < pos j :=
  (pos_before i h).trans_le (Nat.le_add_right _ _)

lemma pos_inj : Function.Injective (pos (q:=q) (L:=L)) := by
  rintro ⟨i,u⟩ ⟨j,v⟩ he
  have hij : i = j := by
    rcases lt_trichotomy i j with h|h|h
    · exact ((pos_lt (i:=(i,u)) (j:=(j,v)) h).ne he).elim
    · exact h
    · exact ((pos_lt (i:=(j,v)) (j:=(i,u)) h).ne he.symm).elim
  subst j
  have hv : u.val = v.val := Nat.add_left_cancel he
  rw [Fin.ext hv]

lemma idx_inj : Function.Injective (idx (q:=q) (L:=L) (r:=r)) := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (pos_inj he)
  · exact ((pos_before i i.1.isLt).trans_le (Nat.le_add_right _ j.val)).ne he |>.elim
  · exact ((pos_before j j.1.isLt).trans_le (Nat.le_add_right _ i.val)).ne he.symm |>.elim
  · exact congrArg Sum.inr (Fin.ext (Nat.add_left_cancel he))

lemma idx_lt (hm : L*B q + r = M) (i : Index q L r) : idx i < M := by
  rw [←hm]
  cases i with
  | inl u => exact (pos_before u u.1.isLt).trans_le (Nat.le_add_right _ _)
  | inr j => exact Nat.add_lt_add_left j.isLt _

lemma idx_close (s : Samples q L) (hm : L*B q + r = M) (i : Index q L r) :
    |(idx i:ℝ) - joined s M r i| ≤ B q := by
  cases i with
  | inl u =>
    change |(pos u:ℝ)-base s u| ≤ _
    unfold pos base
    push_cast
    have h₁ : (u.2.val:ℝ) < B q := by exact_mod_cast u.2.isLt
    rw [abs_le]
    constructor <;> linarith only [HJ.grid_nonneg (s u.1 u.2),HJ.grid_small (s u.1 u.2),
      Nat.cast_nonneg (α:=ℝ) q,Nat.cast_nonneg (α:=ℝ) u.2.val,h₁]
  | inr j =>
    change |((L*B q + j.val:ℕ):ℝ)-Spike.line M r j| ≤ _
    have he : (L:ℝ)*B q+r=M := by exact_mod_cast hm
    unfold Spike.line
    push_cast
    rw [abs_le]
    constructor <;> linarith only [he,Nat.cast_nonneg (α:=ℝ) (B q)]

end Sine.Blocks.XD
end

noncomputable section
namespace Sine.Blocks
open Finset

namespace XD
variable {M : ℕ}

lemma count_le {f : Fin M → ℕ} (hf : Function.Injective f)
    (S : Finset (Fin M)) {t : ℝ} (ht : 0 ≤ t) (h : ∀ i ∈ S, (f i:ℝ) ≤ t) :
    (S.card:ℝ) ≤ t+1 := by
  have hs : S.card ≤ (range (⌊t⌋₊+1)).card := by
    apply card_le_card_of_injOn f _ hf.injOn
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (h i hi)))
  rw [card_range] at hs
  exact le_trans (by exact_mod_cast hs : (S.card:ℝ) ≤ (⌊t⌋₊:ℝ)+1)
    (add_le_add_left (Nat.floor_le ht) _)

def initial (x : Fin M → ℝ) (t : ℝ) := univ.filter fun i => x i < t

lemma init_bd {f : Fin M → ℕ} (hf : Function.Injective f) (hm : ∀ i, f i < M)
    (x : Fin M → ℝ) {B : ℝ} (hB : 0 ≤ B) (hx : ∀ i, |(f i:ℝ) - x i| ≤ B)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ M) :
    |((initial x t).card:ℝ) - t| ≤ B+1 := by
  rw [abs_le]
  constructor
  · let g i := M - f i
    have hg : Function.Injective g := by
      intro i j he
      apply hf
      have := hm i
      have := hm j
      unfold g at he
      omega
    let R := univ.filter fun i => ¬ x i < t
    have hr : (R.card:ℝ) ≤ M-t+B+1 := by
      apply count_le hg R (by linarith)
      intro i hi
      have h₁ := le_of_not_gt (mem_filter.mp hi).2
      rw [show (g i:ℝ) = (M:ℝ)-f i from Nat.cast_sub (hm i).le]
      linarith only [h₁,(abs_le.mp (hx i)).1]
    have hs : (initial x t).card + R.card = M := by
      rw [initial]
      exact (card_filter_add_card_filter_not (fun i => x i < t)).trans
        (by rw [card_univ,Fintype.card_fin])
    have he : ((initial x t).card:ℝ) + R.card = M := by exact_mod_cast hs
    linarith
  · have hh : ((initial x t).card:ℝ) ≤ t+B+1 := by
      apply count_le hf _ (by linarith)
      intro i hi
      have h₁ : x i < t := (mem_filter.mp hi).2
      linarith only [h₁,(abs_le.mp (hx i)).2]
    linarith

lemma interval_eq (x : Fin M → ℝ) {a b : ℝ} (hab : a ≤ b) :
    (((univ.filter fun i => a ≤ x i ∧ x i < b).card:ℝ)) =
      (initial x b).card - ((initial x a).card:ℝ) := by
  have h : (univ.filter fun i => a ≤ x i ∧ x i < b) = initial x b \ initial x a := by
    ext i
    simp [initial,and_comm]
  have hs : initial x a ⊆ initial x b := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 hab⟩
  rw [h,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]

end XD

theorem counts {q L M r : ℕ} {s : Samples q L} (hq : 2 ≤ q) (hm : L*B q + r = M)
    (hB : (B q:ℝ) ≤ Real.log M) (hL : 1 ≤ Real.log (Real.log M))
    (e : Fin M ≃ Index q L r) (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ M) (hlen : Real.log M^2 ≤ b-a) :
    |(((Finset.univ.filter (fun i => a ≤ joined s M r (e i) ∧ joined s M r (e i) < b)).card:ℝ))-(b-a)|
      ≤ 8*Real.sqrt (b-a)*Real.log (Real.log M) := by
  let x i := joined s M r (e i)
  have hpos : (1:ℝ) ≤ B q := by
    exact_mod_cast (show 1 ≤ B q from Nat.one_le_iff_ne_zero.mpr (by unfold B;positivity))
  have h₁ := XD.init_bd (XD.idx_inj.comp e.injective) (fun i => XD.idx_lt hm (e i))
    x (Nat.cast_nonneg (B q)) (fun i => XD.idx_close s hm (e i)) ha (hab.trans hb)
  have h₂ := XD.init_bd (XD.idx_inj.comp e.injective) (fun i => XD.idx_lt hm (e i))
    x (Nat.cast_nonneg (B q)) (fun i => XD.idx_close s hm (e i)) (ha.trans hab) hb
  have hs : Real.log M ≤ Real.sqrt (b-a) := by
    nlinarith [Real.sqrt_nonneg (b-a),Real.sq_sqrt (sub_nonneg.mpr hab)]
  have hu := mul_le_mul_of_nonneg_left hL (Real.sqrt_nonneg (b-a))
  rw [XD.interval_eq x hab,abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,
    (abs_le.mp h₂).2,hpos,hB,hs,hu]

end Sine.Blocks
end

noncomputable section
namespace Sine.Assembly
open Finset Filter MeasureTheory Topology
open scoped Classical

open Sine.Mesh Sine.Blocks

lemma existence : ∃ c : ℝ, 0 < c ∧ ∀ q : ℕ, 2 ≤ q → ∀ᶠ M in atTop, available c M q := by
  refine ⟨1/16,by norm_num,?_⟩
  intro q hq
  obtain ⟨L₀,hL₀,hS⟩ := sampling hq
  have hlog : Tendsto (fun M : ℕ => Real.log M) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Spike.Guard.eventually_large,eventually_ge_atTop (2*q),eventually_ge_atTop (q*B q),
    eventually_ge_atTop (2*(L₀*B q)), hlog.eventually (eventually_ge_atTop ((32*(q:ℝ))^2)),
    hlog.eventually (eventually_ge_atTop (B q:ℝ)),
    (Real.tendsto_log_atTop.comp hlog).eventually (eventually_ge_atTop 1)]
    with M hH hM hM₁ hM₂ hlogM hB hLL
  obtain ⟨L,r,hL,hm,hr₁,hr₂⟩ := sizes hq hL₀ hM hM₁ hM₂
  obtain ⟨s,hs,hsamp⟩ := hS L hL
  have hq₀ : 0 < q := by omega
  have hL' : 0 < L := by omega
  have hm₀ : 0 < M := by omega
  have hb : 0 < B q := by unfold B; positivity
  obtain ⟨hbound,hi,hfit⟩ := fit hq₀ hs hm
  let e : Fin M ≃ Index q L r := Fintype.equivOfCardEq (by simp [Index,Main,hm])
  refine ⟨joined s M r ∘ e,⟨hi.comp e.injective,fun i => hfit (e i)⟩,?_,?_,?_⟩
  · exact counts (s:=s) hq hm hB hLL e
  · exact Spike.Guard.robust hq₀ hH.1 hH.2 hlogM hr₁ e hbound
  · intro k hk g C hC hg ht hl
    rw [score_equiv,score_sum hq₀ hm g ht]
    exact interpolate (by positivity) (by positivity) (by positivity) (by positivity)
      (by exact_mod_cast hm) hC (ratio hm₀ hq₀ hr₂) (hsamp k hk g C hC hg) (hl M r)

end Sine.Assembly
end

noncomputable section
namespace Sine.Mesh
open Finset Filter MeasureTheory Topology
open scoped Classical

open Sine.Kernel
variable {k : ℕ}

lemma rounding (t : ℝ) :
    Tendsto (fun q : ℕ => (⌊(q:ℝ)*t⌋:ℝ)/(q:ℝ)) atTop (𝓝 t) := by
  have h : Tendsto (fun q : ℕ => t-1/(q:ℝ)) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub
      (tendsto_const_nhds.div_atTop (g := fun q : ℕ => (q:ℝ))
        (a := (1:ℝ)) tendsto_natCast_atTop_atTop)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    have hp : (0:ℝ) < q := by positivity
    rw [le_div_iff₀ hp, sub_mul, div_mul_cancel₀ _ hp.ne']
    linarith [Int.lt_floor_add_one ((q:ℝ)*t)]
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
    rw [div_le_iff₀ (show (0:ℝ) < q by positivity), mul_comm]
    exact Int.floor_le _

lemma position_limit (u : Fin k → ℝ) :
    Tendsto (fun q => position q (cell q u)) atTop (𝓝 u) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have h : Tendsto (fun q : ℕ => 1+1/(q:ℝ)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).add
      (tendsto_const_nhds.div_atTop (g := fun q : ℕ => (q:ℝ))
        (a := (1:ℝ)) tendsto_natCast_atTop_atTop)
  have he := (rounding (u i)).div h one_ne_zero
  rw [div_one] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  unfold position cell
  simp only [Pi.div_apply]
  have hp : (0:ℝ) < q := by positivity
  field_simp

lemma shift_limit (u : Fin k → ℝ) (i : Fin (k+1)) :
    Tendsto (fun q => shift q (cell q u) i) atTop
      (𝓝 ((Fin.cons 0 u : Fin (k+1) → ℝ) i)) := by
  cases i using Fin.cases with
  | zero => simp only [shift, Fin.cons_zero]; exact tendsto_const_nhds
  | succ i => simpa only [shift, cell, Fin.cons_succ] using rounding (u i)

lemma det_limit (u : Fin k → ℝ) :
    Tendsto (fun q => (matrixAt q (cell q u)).det.re) atTop (𝓝 (density k u)) := by
  let y : Fin (k+1) → ℝ := Fin.cons 0 u
  let A := Matrix.of (fun i j => sinc (y i-y j))
  let C := A.map Complex.ofReal
  have he : C.det.re = density k u := by
    have h : C.det = (A.det:ℂ) := (Complex.ofRealHom.map_det A).symm
    rw [h, Complex.ofReal_re]
    rfl
  have ht : Tendsto (fun q => matrixAt q (cell q u)) atTop (𝓝 C) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    exact wave_limit ((shift_limit u i).sub (shift_limit u j))
  rw [← he]
  have hd : Continuous (fun x : Matrix (Fin (k+1)) (Fin (k+1)) ℂ => x.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  exact (hd.tendsto C).comp ht

lemma pointwise {g : (Fin k → ℝ) → ℝ} (hg : Continuous g) (u : Fin k → ℝ) :
    Tendsto (fun q => histogram q (value q g) u) atTop (𝓝 (g u * density k u)) := by
  have h := (fraction_limit u).mul (((hg.tendsto u).comp (position_limit u)).mul (det_limit u))
  rw [one_mul] at h
  exact h


end Sine.Mesh
end

noncomputable section
namespace Sine.Mesh
open Finset Filter MeasureTheory Topology
open scoped Classical

open Sine.Kernel
variable {k : ℕ}

lemma compact_radius (g : (Fin k → ℝ) → ℝ) (hg : HasCompactSupport g) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ u, g u ≠ 0 → ‖u‖ < R := by
  obtain ⟨D,hD⟩ := hg.isCompact.isBounded.exists_norm_le
  refine ⟨|D|+1, by positivity, fun u hu => ?_⟩
  have h := hD u (subset_tsupport g (show u ∈ Function.support g from hu))
  exact lt_of_le_of_lt (h.trans (le_abs_self _)) (lt_add_one _)

lemma radius {q : ℕ} (hq : 0 < q) (u : Fin k → ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hp : ‖position q (cell q u)‖ ≤ R) : ‖u‖ ≤ 2*R+1 := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  refine (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 2*R+1)).mpr fun i => ?_
  have hb := (norm_le_pi_norm (position q (cell q u)) i).trans hp
  rw [Real.norm_eq_abs] at hb ⊢
  unfold position cell at hb
  obtain ⟨ha,hb⟩ := abs_le.mp hb
  rw [le_div_iff₀ (by positivity)] at ha
  rw [div_le_iff₀ (by positivity)] at hb
  have hq0 : (0:ℝ) < q := by linarith
  have h1 := Int.floor_le ((q:ℝ)*u i)
  have h2 := Int.lt_floor_add_one ((q:ℝ)*u i)
  have h3 : R ≤ q*R := by nlinarith
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hq0
    linarith
  · apply le_of_mul_le_mul_left _ hq0
    linarith

lemma det_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℕ, 0 < q → ∀ d : Fin k → ℤ, |(matrixAt q d).det.re| ≤ C := by
  let S := Metric.closedBall (0:ℂ) 1
  have hs : IsCompact (S.matrix : Set (Matrix (Fin (k+1)) (Fin (k+1)) ℂ)) :=
    (isCompact_closedBall (0:ℂ) 1).matrix
  have hc : Continuous (fun A : Matrix (Fin (k+1)) (Fin (k+1)) ℂ => A.det.re) :=
    Complex.continuous_re.comp continuous_id.matrix_det
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|C|,abs_nonneg _,fun q hq d => ?_⟩
  have hm : matrixAt q d ∈ S.matrix := by
    intro i j
    rw [Metric.mem_closedBall, dist_zero_right]
    exact wave_norm hq _
  exact (hC _ hm).trans (le_abs_self _)

theorem limit (g : (Fin k → ℝ) → ℝ) (hc : Continuous g) (hg : HasCompactSupport g) :
    Tendsto (fun q => targetSum q g) atTop (𝓝 (∫ u : Fin k → ℝ, g u * density k u)) := by
  obtain ⟨R,hr,hR⟩ := compact_radius g hg
  obtain ⟨C,hC⟩ := hg.exists_bound_of_continuous hc
  obtain ⟨D,hd,hD⟩ := det_bound k
  let S := Metric.closedBall (0 : Fin k → ℝ) (2*R+1)
  let b := S.indicator (fun _ => C*D)
  have hb : Integrable b := by
    unfold b
    exact (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne)
  have hall : Tendsto (fun q => ∫ u, histogram q (value q g) u) atTop
      (𝓝 (∫ u : Fin k → ℝ, g u * density k u)) := by
    apply tendsto_integral_filter_of_dominated_convergence b _ _ hb
      (Eventually.of_forall (pointwise hc))
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
      exact (histogram_integrable hq _).aestronglyMeasurable
    · filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
      apply Eventually.of_forall
      intro u
      by_cases h : u ∈ S
      · rw [show b u = C*D from Set.indicator_of_mem h _, histogram, value,
          Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg
            (show 0 ≤ fraction q (cell q u) by unfold fraction; positivity)]
        have hh := mul_le_mul (hC (position q (cell q u))) (hD q hq (cell q u))
          (abs_nonneg _) ((norm_nonneg _).trans (hC u))
        exact (mul_le_of_le_one_left (by positivity) (frac_le q (cell q u))).trans hh
      · have hz : g (position q (cell q u)) = 0 := by
          by_contra hn
          have hu := radius hq u hr (hR _ hn).le
          exact h (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))
        rw [show b u = 0 from Set.indicator_of_notMem h _, histogram, value,
          hz, zero_mul, mul_zero, norm_zero]
  refine hall.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with q hq
  exact (as_integral hq g).symm


end Sine.Mesh
end

noncomputable section
namespace Sine.Blocks
open Finset
open scoped Classical
namespace HJ

variable {k M r : ℕ}

def ofs (u : Fin (k+1) → Fin r) (i : Fin k) : ℤ :=
  ((u i.succ).val:ℤ) - (u 0).val

lemma ofs_bound {g : (Fin k → ℝ) → ℝ} {N : ℕ}
    (hN : ∀ x, g x ≠ 0 → ‖x‖ ≤ (N:ℝ))
    {u : Fin (k+1) → Fin r} (hu : test g (Spike.line M r ∘ u) ≠ 0)
    (i : Fin k) : ofs u i ∈ Icc (-(N:ℤ)) N := by
  let x := fun j : Fin k => Spike.line M r (u j.succ) - Spike.line M r (u 0)
  have h : ‖x‖ ≤ (N:ℝ) := hN x hu
  have h₁ : |x i| ≤ (N:ℝ) := by
    have hh := norm_le_pi_norm x i
    rw [Real.norm_eq_abs] at hh
    linarith
  have h₂ : |(ofs u i:ℝ)| ≤ (N:ℝ) := by
    rw [show (ofs u i:ℝ) = x i by unfold ofs x Spike.line;push_cast;ring]
    exact h₁
  rw [mem_Icc,←abs_le]
  exact_mod_cast h₂

lemma sparse {g : (Fin k → ℝ) → ℝ} {N : ℕ} (hN : ∀ x, g x ≠ 0 → ‖x‖ ≤ (N:ℝ))
    (S : Finset (Fin (k+1) → Fin r)) (hS : ∀ u ∈ S, test g (Spike.line M r ∘ u) ≠ 0) :
    S.card ≤ r * (Icc (-(N:ℤ)) N).card^k := by
  let d := Icc (-(N:ℤ)) N
  let code : (↥S) → Fin r × (Fin k → ↥d) := fun u =>
    (u.val 0,fun i => ⟨ofs u.val i,ofs_bound hN (hS _ u.property) i⟩)
  have hi : Function.Injective code := by
    intro u v huv
    have he : u.val 0 = v.val 0 := congrArg Prod.fst huv
    apply Subtype.ext
    funext j
    cases j using Fin.cases with
    | zero => exact he
    | succ j =>
      have hx : ofs u.val j = ofs v.val j :=
        congrArg Subtype.val (congrFun (congrArg Prod.snd huv) j)
      unfold ofs at hx
      rw [he] at hx
      exact Fin.ext (by omega)
  simpa only [Fintype.card_coe,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,d] using
    Fintype.card_le_of_injective code hi

end HJ

theorem line_bound {k : ℕ} (g : (Fin k → ℝ) → ℝ) (hc : Continuous g) (hg : HasCompactSupport g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M r : ℕ, |score g (Spike.line M r)| ≤ (r:ℝ)*C := by
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport g) from hg).isBounded.exists_norm_le
  obtain ⟨U,hU⟩ := (hg.isCompact_range hc).isBounded.exists_norm_le
  obtain ⟨N,hN⟩ := exists_nat_gt R
  have h₁ (x) (hx : g x ≠ 0) : ‖x‖ ≤ (N:ℝ) := by
    linarith only [hN,hR x (subset_tsupport g hx)]
  let d := Icc (-(N:ℤ)) N
  refine ⟨(d.card:ℝ)^k * |U|,by positivity,?_⟩
  intro M r
  let inst : DecidableEq (Fin r) := fun _ _ => Classical.propDecidable _
  let f := fun u : Fin (k+1) → Fin r => test g (Spike.line M r ∘ u)
  let S := (univ.filter Function.Injective).filter fun u => f u ≠ 0
  have hS : S.card ≤ r*d.card^k := HJ.sparse h₁ S (M:=M) fun u hu => (mem_filter.mp hu).2
  have he : (∑ u ∈ S, f u) = score g (Spike.line M r) := by
    apply sum_subset
    · intro u hu
      exact (mem_filter.mp hu).1
    intro u hu hnu
    by_contra hne
    exact hnu (mem_filter.mpr ⟨hu,hne⟩)
  rw [←he]
  calc
    _ ≤ ∑ u ∈ S, |f u| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S, |U| := by
      apply sum_le_sum
      intro u _
      rw [←Real.norm_eq_abs]
      exact (hU (f u) ⟨_,rfl⟩).trans (le_abs_self _)
    _ = (S.card:ℝ)*|U| := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (abs_nonneg _)

end Sine.Blocks
end

noncomputable section
namespace Sine.Assembly
open Finset Filter MeasureTheory Topology
open scoped Classical

open Sine.Mesh Sine.Blocks

theorem global :
    ∃ x : (M : ℕ) → Fin M → ℝ, (∀ M, pts M (x M)) ∧
    (∀ k : ℕ, ∀ g : (Fin k → ℝ) → ℝ, Continuous g → HasCompactSupport g →
      Tendsto (fun M : ℕ => score g (x M) / (M:ℝ))
        atTop (𝓝 (∫ u : Fin k → ℝ, g u * density k u))) ∧
    ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, 16 ≤ N ∧ ∀ M ≥ N, regular M (x M) ∧ stable c M (x M) := by
  obtain ⟨c,hc,hav⟩ := existence
  obtain ⟨x,hx,hev⟩ := select_points hav
  obtain ⟨N,hN⟩ := eventually_atTop.1 hev
  have hfinal (M : ℕ) (hM : max N 16 ≤ M) : regular M (x M) ∧ stable c M (x M) := by
    have h := hN M (le_trans (le_max_left ..) hM)
    exact ⟨h.2.1,h.2.2.1⟩
  refine ⟨x,hx,?_,c,hc,max N 16,le_max_right ..,hfinal⟩
  intro k g hgc hg
  obtain ⟨R,_,hR⟩ := compact_radius g hg
  obtain ⟨U,hU⟩ := hg.exists_bound_of_continuous hgc
  obtain ⟨V,hV,hL⟩ := line_bound g hgc hg
  let C := max U V
  have hC : 0 ≤ C := hV.trans (le_max_right ..)
  have hs := (stages hav).1
  have ht : Tendsto (fun M => targetSum (stage c M) g) atTop
      (𝓝 (∫ u : Fin k → ℝ, g u * density k u)) := (Mesh.limit g hgc hg).comp hs
  have hq : Tendsto (fun M => (stage c M:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hs
  have herr : Tendsto (fun M => (3*C + 2*|targetSum (stage c M) g|)/(stage c M:ℝ))
      atTop (𝓝 0) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul ht.abs)).div_atTop hq
  have hz : Tendsto (fun M => score g (x M)/(M:ℝ) - targetSum (stage c M) g)
      atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr
    filter_upwards [hev, hs.eventually (eventually_ge_atTop k),
      hq.eventually (eventually_ge_atTop R)] with M hM hk hqR
    rw [Real.norm_eq_abs]
    refine hM.2.2.2 k hk g C hC (fun u => (hU u).trans (le_max_left ..)) ?_ ?_
    · intro u hu
      by_contra h
      exact (hR u h).not_ge (le_trans hqR hu)
    · intro m r
      exact (hL m r).trans (mul_le_mul_of_nonneg_left (le_max_right ..) (Nat.cast_nonneg _))
  simpa only [sub_add_cancel,zero_add] using hz.add ht

end Sine.Assembly
end

theorem Conjectures.TriangleLogSaving.Mx10 : (open scoped Classical in
open MeasureTheory Filter Topology in
let pts := fun (M : ℕ) (x : Fin M → ℝ) =>
  Function.Injective x ∧ ∀ i, 0 ≤ x i ∧ x i ≤ M
let W := fun (M : ℕ) (d : ℝ) =>
  Real.cos (4*Real.pi*d) / (1+(d/Real.log M)^2)
let sinc := fun t : ℝ => if t = 0 then 1 else Real.sin (Real.pi*t)/(Real.pi*t)
let density := fun (k : ℕ) (u : Fin k → ℝ) =>
  let y : Fin (k+1) → ℝ := Fin.cons 0 u
  Matrix.det (Matrix.of fun i j => sinc (y i - y j))
let localLaw := fun x : (M : ℕ) → Fin M → ℝ =>
  (∀ (k : ℕ), 1 ≤ k → ∀ g : (Fin k → ℝ) → ℝ, Continuous g → HasCompactSupport g →
    Tendsto (fun M : ℕ =>
      (∑ a ∈ (Finset.univ : Finset (Fin (k+1) → Fin M)).filter Function.Injective,
        g (fun j => x M (a j.succ) - x M (a 0))) / (M:ℝ))
      atTop (𝓝 (∫ u : Fin k → ℝ, g u * density k u)))
let cut := fun M : ℕ => ⌊(M:ℝ)/Real.sqrt (Real.log M)⌋₊
∃ x : (M : ℕ) → Fin M → ℝ, (∀ M ≥ 3, pts M (x M)) ∧ localLaw x ∧
∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ M₀ : ℕ, 16 ≤ M₀ ∧
(∀ M ≥ M₀, ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ M → Real.log M^2 ≤ b-a →
  let J := Finset.univ.filter (fun i => a ≤ x M i ∧ x M i < b)
  |(J.card:ℝ)-(b-a)| ≤ C*Real.sqrt (b-a)*Real.log (Real.log M)) ∧
∀ n : ℕ, ∃ M ≥ max n M₀, ∀ D : Finset (Fin M), D.card ≤ cut M →
  let S := Finset.univ \ D
  c*Real.sqrt (Real.log M) ≤ (∑ i ∈ S, ∑ j ∈ S, W M (x M i - x M j)) / (M:ℝ)) := by
  obtain ⟨x,hx,ht,c,hc,N,hN,h⟩ := Sine.Assembly.global
  refine ⟨x,fun M _ => hx M,?_,8,c,by norm_num,hc,N,hN,fun M hM => (h M hM).1,?_⟩
  · intro k _ g hg hs
    refine (ht k g hg hs).congr' (Filter.Eventually.of_forall fun M => ?_)
    unfold Sine.score Sine.test
    simp only [Function.comp_apply]
    congr!
  · intro n
    exact ⟨max n N,le_rfl,(h _ (le_max_right ..)).2⟩
