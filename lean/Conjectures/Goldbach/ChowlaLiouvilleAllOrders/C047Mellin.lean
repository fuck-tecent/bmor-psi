import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C025MarkedArithmetic
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C034MarkedGraph

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.MarkedArithmetic.SceneBounds
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter
open Chowla.Terminal Chowla.Ladder Chowla.MarkedGraph

variable {a b B C : ℝ} {D : Scene} {j : ℕ}

/-- Numerical conditions extracted from a terminal window, uniformly in all
data which may vary along a scene. -/
structure SceneBounds (D : Scene) (j : ℕ) : Prop where
  large : 100 ≤ log (R D.x)
  rad : 1 ≤ R D.x
  slots : (j:ℝ)+1 ≤ log (R D.x)
  inner : BandBounds D.S D.P D.P ((R D.x)^5)
  outer : BandBounds D.U D.P D.Q ((R D.x)^5)
  separate : Disjoint D.S D.U
  psave : exp (exp (log (R D.x))/log (R D.x)) ≤ D.P
  order : D.P ≤ D.Q
  width : D.Q ≤ D.h
  capQ : 2*(D.Q:ℝ) ≤ exp (exp (4*log (R D.x)))
  capH : (D.h:ℝ) ≤ exp (exp (4*log (R D.x)))
  volume : exp (exp (7*log (R D.x))) * D.Q ≤ D.X

lemma triangle_volume {r : ℝ} (hr : 100 ≤ r) :
    exp (7*r) + exp (2*r) ≤ exp (exp r) := by
  have h₁ : 7*r+1 ≤ exp r := by
    have he := add_one_le_exp (r/2)
    have h' := mul_self_le_mul_self (by linarith only [hr]) he
    rw [← exp_add,add_halves] at h'
    nlinarith only [h',hr]
  have h₂ := exp_le_exp.mpr (show 2*r ≤ 7*r by linarith)
  have h₃ := exp_le_exp.mpr h₁
  rw [exp_add] at h₃
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos (7*r)).le]

lemma prime_separation (w : D.Window a b B C) (hb : 1000000 ≤ b) :
    2*D.P ≤ D.Q := by
  have hp : 0 < (D.P:ℝ) := Nat.cast_pos.mpr (by have := w.posP; omega)
  have hq : 0 < (D.Q:ℝ) := Nat.cast_pos.mpr (by have := w.posQ; omega)
  have hl := mul_le_mul_of_nonneg_right hb (zero_le_one.trans w.scale)
  suffices (2:ℝ)*D.P ≤ D.Q by exact_mod_cast this
  rw [← log_le_log_iff (by positivity) hq,log_mul (by positivity) hp.ne']
  linarith only [hl,w.lowerQ,w.upperP,w.scale,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma of_window (w : D.Window a b B C) (hb : 1000000 ≤ b)
    (hr : 100 ≤ log (R D.x)) (hj : (j:ℝ)+1 ≤ log (R D.x))
    (ha : 1 ≤ a*log (R D.x)) (hB : B ≤ R D.x) (hC : C ≤ R D.x) :
    SceneBounds D j := by
  let R₀ := R D.x
  let r := log R₀
  have hR : 1 ≤ R₀ := w.scale
  have hR0 : 0 < R₀ := zero_lt_one.trans_le hR
  have hr0 : 0 < r := by change 100 ≤ r at hr; linarith only [hr]
  have hp : 0 < (D.P:ℝ) := Nat.cast_pos.mpr (by have := w.posP; omega)
  have hq : 0 < (D.Q:ℝ) := Nat.cast_pos.mpr (by have := w.posQ; omega)
  have hP : 1 ≤ (D.P:ℝ) := by exact_mod_cast (show 1 ≤ D.P by have := w.posP; omega)
  have hH : 1 ≤ R₀^5 := one_le_pow₀ hR
  have hsep := prime_separation w hb
  have hpq : D.P ≤ D.Q := by omega
  have hlen : D.Q ≤ D.h := by
    have he := le_self_pow₀ (show 1 ≤ D.Q by have := w.posQ; omega)
      (show (20:ℕ) ≠ 0 by decide)
    exact he.trans w.length
  have hh : 0 < (D.h:ℝ) := hq.trans_le (Nat.cast_le.mpr hlen)
  have hnorm : R₀*R₀ = exp (2*r) := by
    rw [two_mul,exp_add]
    unfold r
    rw [exp_log hR0]
  have hlogQ : log D.Q ≤ exp (2*r) := by
    rw [← hnorm]
    exact w.upperQ.trans (mul_le_mul_of_nonneg_right hB hR0.le)
  have hlogH : log D.h ≤ exp (2*r) := by
    rw [← hnorm]
    exact w.upper.trans (mul_le_mul_of_nonneg_right hC hR0.le)
  refine ⟨hr,hR,hj,?_,?_,?_,?_,hpq,hlen,?_,?_,?_⟩
  · refine ⟨fun p hp => (Law.mem_primes.mp (w.primes hp)).2,?_,w.massP,hP,le_rfl,hH⟩
    intro p hp
    exact_mod_cast (Law.mem_primes.mp (w.primes hp)).1
  · refine ⟨fun p hp => (Law.mem_primes.mp hp).2,?_,w.massQ,hP,Nat.cast_le.mpr hpq,hH⟩
    intro p hp
    exact_mod_cast (Law.mem_primes.mp hp).1
  · apply disjoint_left.mpr
    intro p hp hq
    exact (Law.mem_primes.mp (w.primes hp)).1.2.not_ge
      (hsep.trans (Law.mem_primes.mp hq).1.1)

  · rw [exp_log hR0,← le_log_iff_exp_le hp]
    apply le_trans _ w.lowerP
    rw [div_le_iff₀ hr0]
    linarith only [mul_le_mul_of_nonneg_left ha hR0.le]
  · rw [← log_le_iff_le_exp (by positivity),log_mul (by norm_num) hq.ne']
    have he : exp (2*r) + 1 ≤ exp (4*r) := by
      have h0 : 1 ≤ exp (2*r) := one_le_exp_iff.mpr (by positivity)
      have h1 : 2 ≤ exp (2*r) := by change 100 ≤ r at hr; linarith only [add_one_le_exp (2*r),hr]
      rw [show 4*r=2*r+2*r by ring,exp_add]
      linarith only [h0,mul_le_mul_of_nonneg_right h1 (exp_pos (2*r)).le]
    change log 2+log D.Q ≤ exp (4*r)
    linarith only [he,hlogQ,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · rw [← log_le_iff_le_exp hh]
    exact hlogH.trans (exp_le_exp.mpr (by change 2*r ≤ 4*r; linarith))
  · apply le_trans _ (Nat.le_ceil D.x)
    have hx := w.large
    rw [← log_le_log_iff (by positivity) (by linarith only [hx]),log_mul
      (by positivity) hq.ne',log_exp]
    have hX : exp (exp r) = log D.x := by
      unfold r R₀
      rw [exp_log hR0]
      exact exp_log (log_pos hx)
    rw [← hX]
    exact (add_le_add le_rfl hlogQ).trans (triangle_volume hr)

theorem scene_bounds (ha : 0 < a) (hb : 1000000 ≤ b) (_hB : b ≤ B)
    (_hC : 0 < C) (j : ℕ) :
    ∀ᶠ D in scenes a b B C j, SceneBounds D j := by
  filter_upwards [window,log_rad_tendsto.eventually_ge_atTop 100,
    log_rad_tendsto.eventually_ge_atTop ((j:ℝ)+1),
    (log_rad_tendsto.const_mul_atTop ha).eventually_ge_atTop 1,
    rad_tendsto.eventually_ge_atTop B,rad_tendsto.eventually_ge_atTop C] with D hw hr hj h₁ h₂ h₃
  exact of_window hw.1 hb hr hj h₁ h₂ h₃

end Chowla.MarkedArithmetic
end
end

-- Chowla.MarkedArithmetic.SceneRange
noncomputable section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open Real Filter
open Chowla.Terminal Chowla.Ladder Chowla.MarkedGraph

variable {a b B C : ℝ} {D : Scene} {i j n : ℕ}

lemma SceneBounds.ranges (h : SceneBounds D j) (hi : i ≤ j+1)
    (hn : exp (exp (7*log (R D.x))) ≤ n)
    {N : ℝ} (hn₀ : 1 ≤ N) (hn₁ : N ≤ 2*D.Q) :
    Range i n D.P 2 ((R D.x)^5) N (log D.h) (log (R D.x)) := by
  have hr : 0 < R D.x := zero_lt_one.trans_le h.rad
  have hp : 1 ≤ (D.P:ℝ) := h.inner.ppos
  have hpq : (D.P:ℝ) ≤ D.Q := Nat.cast_le.mpr h.order
  have hh : 1 ≤ (D.h:ℝ) := hp.trans (hpq.trans (Nat.cast_le.mpr h.width))
  have hi' : (i:ℝ) ≤ (j:ℝ)+1 := by exact_mod_cast hi
  refine ⟨h.large,?_,hp,?_,by norm_num,le_rfl,h.inner.hpos,?_,hn₀,hn₁.trans h.capQ,
    log_nonneg hh,?_,hn⟩
  · linarith only [hi',h.slots,h.large]
  · exact (show (D.P:ℝ) ≤ 2*D.Q by linarith only [hp,hpq]).trans h.capQ
  · have he : (R D.x)^5 = exp (5*log (R D.x)) := by
      rw [show (5:ℝ)=↑(5:ℕ) by norm_num,exp_nat_mul,exp_log hr]
    rw [he]
    exact exp_le_exp.mpr (by linarith only [h.large])
  · exact (log_le_iff_le_exp (zero_lt_one.trans_le hh)).mpr h.capH

lemma SceneBounds.cofactor (h : SceneBounds D j) :
    Range j (length D.X D.Q) D.P 2 ((R D.x)^5) (2*D.P) (log D.h) (log (R D.x)) := by
  have hp := h.inner.ppos
  have hpq : (D.P:ℝ) ≤ D.Q := Nat.cast_le.mpr h.order
  apply h.ranges (by omega) _ (by linarith only [hp]) (by linarith only [hpq])
  have hq : 0 < (D.Q:ℝ) := by linarith only [hp,hpq]
  apply le_trans _ (Nat.le_ceil _)
  rw [le_div_iff₀ hq]
  exact h.volume.trans (by linarith only [Nat.cast_nonneg D.X (α:=ℝ)])

lemma SceneBounds.joint (h : SceneBounds D j) :
    Range (j+1) D.X D.P 2 ((R D.x)^5) (2*D.Q) (log D.h) (log (R D.x)) := by
  have hq := h.inner.ppos.trans (Nat.cast_le.mpr h.order)
  apply h.ranges le_rfl _ (by linarith only [hq]) le_rfl
  exact (le_mul_of_one_le_right (exp_pos _).le hq).trans h.volume

theorem scene_nu (ha : 0 < a) (hb : 1000000 ≤ b) (hB : b ≤ B) (hC : 0 < C) (j : ℕ) :
    ∀ᶠ D in scenes a b B C j, BandBounds D.S D.P D.P ((R D.x)^5) ∧
      exp (exp (log (R D.x))/log (R D.x)) ≤ D.P ∧
      Range j (length D.X D.Q) D.P 2 ((R D.x)^5) (2*D.P) (log D.h) (log (R D.x)) := by
  filter_upwards [scene_bounds ha hb hB hC j] with D h
  exact ⟨h.inner,h.psave,h.cofactor⟩

end Chowla.MarkedArithmetic
end
end

-- Chowla.Mellin.Basic
/-! # Tests of the marked sequence on disjoint integer intervals -/

noncomputable section
open Finset
open scoped ComplexConjugate
namespace Chowla.Mellin

/-- The marked Liouville sequence. -/
def tagged (S T : Finset ℕ) (j n : ℕ) : ℂ :=
  ((L n * Levels.Band.ν S j n * Levels.Band.mark T n : ℝ) : ℂ)

/-- Any family of disjoint subintervals in the observation window. -/
structure Windows {ι : Type*} (A : Finset ι) (B : ι → Finset ℕ) (X : ℝ) : Prop where
  disjoint : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → Disjoint (B i) (B j)
  convex : ∀ i ∈ A, (B i : Set ℕ).OrdConnected
  bounds : ∀ i ∈ A, ∀ n ∈ B i, X ≤ (n:ℝ) ∧ (n:ℝ) ≤ 3*X

/-- Estimate on all intervals and all characters at a given ambient scale. -/
def CharBound (ι : Type*) (S T : Finset ℕ) (j : ℕ) (X Q K τ E : ℝ) : Prop :=
  ∀ (A : Finset ι) (B : ι → Finset ℕ), Windows A B X → A.card * Q^5 ≤ X →
    ∀ (q : ℕ) [NeZero q], (q:ℝ) ≤ K → ∀ χ : DirichletCharacter ℂ q,
      (∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * χ n *
        (n:ℂ)^((τ:ℂ)*Complex.I)‖) ≤ X*E

end Chowla.Mellin
end

-- Chowla.Mellin.Intervals
/-! # Disjoint intervals as one test with few boundary points -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {X Q : ℝ}

def block (X C : ℝ) : Finset ℕ := Icc ⌈X/4⌉₊ ⌊C*X⌋₊

theorem mem_block {n : ℕ} {C : ℝ} (h : 0 ≤ C*X) :
    n ∈ block X C ↔ X/4 ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*X := by
  rw [block, mem_Icc, Nat.ceil_le, Nat.le_floor_iff h]

theorem block_pos {n : ℕ} {C : ℝ} (hX : 0 < X) (hn : n ∈ block X C) :
    0 < n := by
  have h : X/4 ≤ (n:ℝ) := Nat.ceil_le.mp (mem_Icc.mp hn).1
  exact_mod_cast (show (0:ℝ) < n by linarith)

theorem block_size (hX : 0 < X) (C : ℝ) (hC : 0 ≤ C) :
    ((block X C).card:ℝ) ≤ C*X := by
  have h : 0 < ⌈X/4⌉₊ := Nat.ceil_pos.mpr (by positivity)
  have he : (block X C).card ≤ ⌊C*X⌋₊ := by
    rw [block, Nat.card_Icc]; omega
  exact (Nat.cast_le.mpr he).trans (Nat.floor_le (by positivity))

theorem Windows.subset (h : Windows A B X) (hX : 0 < X) {i} (hi : i ∈ A) :
    B i ⊆ block X 8 := by
  intro n hn
  obtain ⟨hl, hu⟩ := h.bounds i hi n hn
  exact (mem_block (by positivity)).mpr ⟨by linarith, by linarith⟩

/-- A single signed sum representing all the absolute interval sums. -/
def test (A : Finset ι) (B : ι → Finset ℕ) (c : ι → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ A, if n ∈ B i then c i else 0

theorem Windows.norm_test (h : Windows A B X) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1)
    (n : ℕ) : ‖test A B c n‖ ≤ 1 := by
  classical
  unfold test
  by_cases hn : ∃ i ∈ A, n ∈ B i
  · obtain ⟨i, hi, hn⟩ := hn
    rw [sum_eq_single_of_mem i hi, ite_eq_left hn]
    · exact hc i
    intro j hj hne
    exact ite_eq_right fun hjn => disjoint_left.mp (h.disjoint j hj i hi hne) hjn hn
  rw [sum_eq_zero (fun i hi => ite_eq_right (show n ∉ B i from fun h' => hn ⟨i,hi,h'⟩))]
  simp

theorem Windows.choose_test (h : Windows A B X) (hX : 0 < X) (a : ℕ → ℂ) :
    ∃ c : ι → ℂ, (∀ i, ‖c i‖ ≤ 1) ∧
      ‖∑ n ∈ block X 8, a n * test A B c n‖ = ∑ i ∈ A, ‖∑ n ∈ B i, a n‖ := by
  let z := fun i => ∑ n ∈ B i, a n
  let c := fun i => conj (z i) / (‖z i‖:ℂ)
  refine ⟨c, fun i => ?_, ?_⟩
  · by_cases hz : z i = 0
    · simp [c,hz]
    simp [c, div_self (norm_ne_zero_iff.mpr hz)]
  have hc (i : ι) : z i * c i = (‖z i‖:ℂ) := by
    by_cases hz : z i = 0
    · simp [hz]
    dsimp only [c]
    rw [← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (by exact_mod_cast norm_ne_zero_iff.mpr hz)]
  have he (i : ι) (hi : i ∈ A) :
      (∑ n ∈ block X 8, a n * (if n ∈ B i then c i else 0)) = (‖z i‖:ℂ) := by
    simp only [mul_ite, mul_zero, ← sum_filter, ← sum_mul]
    rw [show (block X 8).filter (fun n => n ∈ B i) = B i by
      ext n; simpa using and_iff_right_of_imp (show n ∈ B i → n ∈ block X 8 from
        fun hn => h.subset hX hi hn)]
    exact hc i
  simp only [test, mul_sum]
  rw [sum_comm, sum_congr rfl he, ← Complex.ofReal_sum, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

def edge (F : Finset ℕ) (d : ℕ) : Finset ℕ :=
  if h : F.Nonempty then
    Icc (F.min' h - d) (F.min' h + d) ∪ Icc (F.max' h - d) (F.max' h + d)
  else ∅

theorem card_edge (F : Finset ℕ) (d : ℕ) : (edge F d).card ≤ 4*d + 2 := by
  rw [edge]; split
  · refine (card_union_le _ _).trans ?_
    rw [Nat.card_Icc, Nat.card_Icc]
    omega
  simp

theorem edge_stable {F : Finset ℕ} {d n y : ℕ} (h : (F:Set ℕ).OrdConnected)
    (hn : n ∉ edge F d) (hny : n ≤ y+d) (hyn : y ≤ n+d) :
    n ∈ F ↔ y ∈ F := by
  by_cases hf : F.Nonempty
  · rw [edge, dite_eq_left hf] at hn
    have H (k : ℕ) : k ∈ F ↔ F.min' hf ≤ k ∧ k ≤ F.max' hf :=
      ⟨fun hk => ⟨min'_le _ _ hk, le_max' _ _ hk⟩,
       fun hk => h.out (min'_mem _ _) (max'_mem _ _) hk⟩
    rw [H n, H y]
    simp only [mem_union, mem_Icc] at hn
    omega
  simp [Finset.not_nonempty_iff_eq_empty.mp hf]

def edges (A : Finset ι) (B : ι → Finset ℕ) (Q : ℝ) : Finset ℕ :=
  A.biUnion (fun i => edge (B i) ⌊16*Q^2⌋₊)

theorem edges_size (hQ : 1 ≤ Q) (hs : A.card * Q^5 ≤ X) :
    ((edges A B Q).card:ℝ) ≤ 66 * X / Q^3 := by
  have hq : 0 < Q := by linarith
  have hc : (edges A B Q).card ≤ A.card * (4*⌊16*Q^2⌋₊ + 2) :=
    card_biUnion_le_card_mul _ _ _ (fun i _ => card_edge _ _)
  refine (Nat.cast_le.mpr hc).trans ?_
  push_cast
  have hd : 4 * (⌊16*Q^2⌋₊:ℝ) + 2 ≤ 66*Q^2 := by
    nlinarith [Nat.floor_le (show 0 ≤ 16*Q^2 by positivity)]
  refine (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg A.card)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem Windows.stable (h : Windows A B X) (c : ι → ℂ) {n y : ℕ}
    (hn : n ∉ edges A B Q) (hny : |(n:ℝ) - y| ≤ 16*Q^2) :
    test A B c n = test A B c y := by
  have h1 : n ≤ y + ⌊16*Q^2⌋₊ := by
    rw [← Nat.sub_le_iff_le_add']
    by_cases hl : y ≤ n
    · apply Nat.le_floor
      rw [Nat.cast_sub hl]; exact (le_abs_self _).trans hny
    omega
  have h2 : y ≤ n + ⌊16*Q^2⌋₊ := by
    rw [← Nat.sub_le_iff_le_add']
    by_cases hl : n ≤ y
    · apply Nat.le_floor
      rw [Nat.cast_sub hl, ← neg_sub]; exact (neg_le_abs _).trans hny
    omega
  refine sum_congr rfl fun i hi => ?_
  have he : n ∉ edge (B i) ⌊16*Q^2⌋₊ := fun he => hn (mem_biUnion.mpr ⟨i,hi,he⟩)
  simp only [edge_stable (h.convex i hi) he h1 h2]

end Chowla.Mellin
end

-- Chowla.Mellin.Energy
/-! # Weighted Mellin mean squares on the finite grid -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Complex (norm_conj)

theorem shifted_grid_tail (m : ℕ) (τ : ℝ) :
    ∑ z ∈ grid m, tailWeight (τ + time z) ≤ 131072 * (m : ℝ) := by
  rw [grid, sum_product]
  calc
    _ ≤ ∑ _k ∈ range m, (131072 : ℝ) := by
      refine sum_le_sum fun k _ => ?_
      calc
        _ ≤ ∑ l ∈ range m, 16384 * tailWeight ((128*τ + k) - l) := by
          refine sum_le_sum fun l _ => ?_
          have he : τ + time (k,l) = ((128*τ + k) - l) / 128 := by rw [time]; ring
          rw [he]
          unfold tailWeight
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128), ← mul_div_assoc, mul_one,
            div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [abs_nonneg (128*τ + k - l)]
        _ ≤ 131072 := by
          rw [← mul_sum]
          linarith [(range_localBound m).sum_tail (128*τ + k)]
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul, mul_comm]

theorem nat_localBound (S : Finset ℕ) : LocalBound S (fun n => (n:ℝ)) 2 := by
  intro a
  let m := S.sup id + 1
  have hs : S ⊆ range m :=
    fun i hi => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))).trans
    (range_localBound m a)

theorem weighted_energy (S : Finset ℕ) (w : ℕ → ℂ) {Y : ℝ} {m : ℕ}
    (hY : 0 < Y) (hm : Y ≤ (m:ℝ))
    (hS : ∀ n ∈ S, Y/10 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 10*Y) :
    ∑ z ∈ grid m, ‖series S w (fun i => Real.log i) (time z)‖^2 ≤
      10^9 * (m:ℝ)^2 * ∑ n ∈ S, ‖w n‖^2 := by
  let c := (5121 * (m:ℝ))^2
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  let F := fun i j : ℕ => ‖w i‖^2 * (c * tailWeight ((i:ℝ)-j))
  have hF : (∑ i ∈ S, ∑ j ∈ S, F i j) ≤ 10^9 * (m:ℝ)^2 * ∑ n ∈ S, ‖w n‖^2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    dsimp only [F]
    rw [← mul_sum, ← mul_sum, mul_comm _ (‖w i‖^2)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    refine (mul_le_mul_of_nonneg_left ((nat_localBound S).sum_tail (i:ℝ)) hc).trans ?_
    dsimp only [c]
    nlinarith [sq_nonneg (m:ℝ)]
  let f := fun i : ℕ => Real.log i
  have heq : (∑ z ∈ grid m, ‖series S w f (time z)‖ ^ 2) =
      ‖∑ z ∈ grid m, series S w f (time z) * conj (series S w f (time z))‖ := by
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [heq, grid_series]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, (F i j + F j i)/2 := by
      refine norm_sum_le_of_le _ fun i hi => norm_sum_le_of_le _ fun j hj => ?_
      rw [norm_mul, norm_mul, norm_conj, Complex.norm_real,
        Real.norm_of_nonneg (fejer_nonneg _ _)]
      refine (mul_le_mul_of_nonneg_left (kernel_decay_on_scale hY hm (hS i hi) (hS j hj))
        (by positivity : (0:ℝ) ≤ ‖w i‖ * ‖w j‖)).trans ?_
      have htail : tailWeight ((j:ℝ)-i) = tailWeight ((i:ℝ)-j) := by
        rw [tailWeight, tailWeight, abs_sub_comm]
      dsimp only [F]
      rw [htail]
      have hw : ‖w i‖ * ‖w j‖ ≤ (‖w i‖^2 + ‖w j‖^2) / 2 := by
        nlinarith [sq_nonneg (‖w i‖ - ‖w j‖)]
      refine (mul_le_mul_of_nonneg_right hw (mul_nonneg hc (tailWeight_nonneg _))).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      simp only [← sum_div, sum_add_distrib]
      rw [sum_comm (f := fun i j => F j i)]
      linarith only [hF]

end Chowla.Mellin
end

-- Chowla.Mellin.Factors
/-! # Exact cofactorization with an extended convolution -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin
open MarkedArithmetic Levels.Band

variable {Y Q P H X : ℝ} {S T : Finset ℕ} {q j : ℕ}

/-- Truncate only the cofactor variable. -/
def shortMark (T : Finset ℕ) (Y : ℝ) (n : ℕ) : ℝ :=
  (mass T)⁻¹ * ∑ p ∈ T, if p ∣ n ∧ n / p ∈ block Y 4 then (1:ℝ) else 0

/-- The cofactor Dirichlet polynomial has these coefficients. -/
def coeff (S : Finset ℕ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  (L n:ℂ) * χ n * (ν S j n:ℂ) * osc τ (Real.log n)

def extended (S T : Finset ℕ) (Y : ℝ) (j : ℕ)
    (χ : DirichletCharacter ℂ q) (τ : ℝ) (n : ℕ) : ℂ :=
  coeff S j χ τ n * (shortMark T Y n:ℂ)

def primeSum (T : Finset ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  ∑ p ∈ T, χ p * osc τ (Real.log p)

def cofactor (S : Finset ℕ) (Y : ℝ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ) : ℂ :=
  ∑ n ∈ block Y 4, coeff S j χ τ n

theorem nu_nonneg (S : Finset ℕ) (j n : ℕ) : 0 ≤ ν S j n := by
  have h : 0 ≤ mass S := sum_nonneg (fun _ _ => by positivity)
  refine mul_nonneg (by positivity : 0 ≤ (mass S)⁻¹ ^ j) ?_
  exact sum_nonneg (fun _ _ => by split <;> simp)

theorem shortMark_bounds (T : Finset ℕ) (Y : ℝ) (n : ℕ) :
    0 ≤ shortMark T Y n ∧ shortMark T Y n ≤ mark T n := by
  have h : 0 ≤ mass T := sum_nonneg (fun _ _ => by positivity)
  refine ⟨mul_nonneg (inv_nonneg.mpr h) (sum_nonneg (fun _ _ => by split <;> simp)),
    mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => ?_) (inv_nonneg.mpr h)⟩
  split_ifs <;> norm_num
  tauto

theorem coeff_bound (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (j : ℕ)
    (τ : ℝ) {n : ℕ} (hn : 0 < n) : ‖coeff S j χ τ n‖ ≤ ν S j n := by
  have hu : |L n| = 1 := by simp [L,ArithmeticFunction.liouville_apply hn.ne',abs_pow]
  simp only [coeff, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_osc, hu, one_mul,
    mul_one, abs_of_nonneg (nu_nonneg _ _ _)]
  exact mul_le_of_le_one_left (nu_nonneg _ _ _) (χ.norm_le_one _)

theorem extended_bound (χ : DirichletCharacter ℂ q) (S T : Finset ℕ) (Y : ℝ)
    (j : ℕ) (τ : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖extended S T Y j χ τ n‖ ≤ ν S j n * mark T n := by
  obtain ⟨hl,hu⟩ := shortMark_bounds T Y n
  rw [extended, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl]
  exact mul_le_mul (coeff_bound χ S j τ hn) hu hl (nu_nonneg _ _ _)

theorem extended_eq (hT : BandBounds T P Q H) (hY : 0 < Y)
    (S : Finset ℕ) (j : ℕ) (χ : DirichletCharacter ℂ q) (τ : ℝ)
    {n : ℕ} (hn : Q*Y ≤ (n:ℝ) ∧ (n:ℝ) ≤ 3*(Q*Y)) :
    extended S T Y j χ τ n = tagged S T j n * χ n * (n:ℂ)^((τ:ℂ)*Complex.I) := by
  have hq : 0 < Q := by linarith [hT.ppos,hT.ple]
  have hn' : n ≠ 0 := Nat.ne_of_gt (Nat.cast_pos.mp ((mul_pos hq hY).trans_le hn.1))
  have he : shortMark T Y n = mark T n := by
    unfold shortMark mark
    congr 1
    refine sum_congr rfl fun p hp => ?_
    by_cases hd : p ∣ n
    · rw [ite_eq_left hd]
      refine ite_eq_left ⟨hd, ?_⟩
      have hpos : (0:ℝ) < p := Nat.cast_pos.mpr (hT.prime p hp).pos
      obtain ⟨hp₁,hp₂⟩ := hT.span p hp
      have he : (p:ℝ) * (↑(n/p):ℝ) = n := by exact_mod_cast Nat.mul_div_cancel' hd
      rw [mem_block (by positivity)]
      constructor
      · apply le_of_mul_le_mul_left _ hpos
        rw [he]
        nlinarith [hn.1]
      apply le_of_mul_le_mul_left _ hpos
      rw [he]
      nlinarith [hn.2]
    simp [hd]
  rw [extended, he, tagged, coeff, osc_log_nat τ hn']
  push_cast
  ring
end Chowla.Mellin
end

-- Chowla.Mellin.Target
/-! # The uniform periodic and Archimedean estimate -/

noncomputable section
open Finset
namespace Chowla.Mellin
open MarkedArithmetic PrimeTwist

def saving (X : ℝ) := Real.log X ^ ((1:ℝ)/400)

/-- The interval family and each periodic weight may be selected after X.
The Archimedean parameter τ is common to every interval in the family. -/
def Target (ι : Type*) (X C : ℝ) : Prop :=
  ∀ {S : Finset ℕ} {P D Q H K τ : ℝ} {j : ℕ},
    BandBounds S P D H → BandBounds (dyadicPrimes Q) P Q H →
    D ≤ Q → Disjoint S (dyadicPrimes Q) →
    (Real.log X)^44 ≤ Q → Q ≤ X^((1:ℝ)/10) →
    (2*(⌈D⌉₊:ℝ))^j ≤ X^((1:ℝ)/10) →
    3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ saving X →
    1 ≤ K → K < P → K ≤ saving X → |τ| ≤ X^C →
    ∀ {A : Finset ι} {B : ι → Finset ℕ}, Windows A B X → A.card * Q^5 * K ≤ X →
    ∀ (q : ι → ℕ) (ψ : ι → ℕ → ℂ),
      (∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K) →
      (∀ i ∈ A, Function.Periodic (ψ i) (q i)) →
      (∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) →
      ∑ i ∈ A, ‖∑ n ∈ B i, tagged S (dyadicPrimes Q) j n * ψ i n *
        (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤ X*(10^20 / saving X)*K^2

end Chowla.Mellin
end

-- Chowla.Mellin.Spectrum
/-! # Multiplication of prime and cofactor estimates on the finite grid -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {U Q Y t a b : ℝ}

/-- The prime main term is small outside the range of the cofactor estimate. -/
private theorem pointwise_split (hQ : 0 < Q) (hU : 0 < U) (hY : 0 < Y)
    (hb : 0 ≤ b)
    (hp : a ≤ 10^7 * Q * (1/(1+|t|) + 1/U^2))
    (hl : |t| ≤ U^2 → b ≤ 4*Y/U) :
    a*b ≤ 10^8 * (Q*Y/U/(1+|t|) + Q/U^2*b) := by
  have h₁ : 0 ≤ Q*Y/U/(1+|t|) := by positivity
  have h₂ : 0 ≤ Q/U^2*b := by positivity
  refine (mul_le_mul_of_nonneg_right hp hb).trans ?_
  have he : 10^7 * Q * (1/(1+|t|) + 1/U^2) * b =
      10^7 * (Q/(1+|t|)*b + Q/U^2*b) := by ring
  rw [he]
  by_cases ht : |t| ≤ U^2
  · have hl' : Q/(1+|t|)*b ≤ 4*(Q*Y/U/(1+|t|)) :=
      (mul_le_mul_of_nonneg_left (hl ht) (by positivity : 0 ≤ Q/(1+|t|))).trans
        (le_of_eq (by ring))
    linarith only [hl',h₁,h₂]
  have hh' : Q/(1+|t|)*b ≤ Q/U^2*b :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hQ.le (by positivity)
      (by linarith)) hb
  linarith only [hh',h₁,h₂]

theorem spectrum_bound {m : ℕ} (hQ : 0 < Q) (hU : 0 < U) (hY : 0 < Y)
    (hm : (m:ℝ) ≤ 2*Y) (τ : ℝ) (a b : ℝ → ℝ)
    (ha : ∀ t, 0 ≤ a t) (hb : ∀ t, 0 ≤ b t)
    (hp : ∀ z ∈ grid m, a (τ + time z) ≤
      10^7 * Q * (1/(1+|τ + time z|) + 1/U^2))
    (hl : ∀ t, |t| ≤ U^2 → b t ≤ 4*Y/U)
    (he : ∑ z ∈ grid m, (b (τ + time z))^2 ≤ 10^9 * (m:ℝ)^2 * (Y*U^2)) :
    ∑ z ∈ grid m, (a (τ + time z) * b (τ + time z))^2 ≤
      m * (10^16 * (Q*Y)/U)^2 := by
  have h₁ : 0 ≤ 10^17 * (Q*Y/U)^2 := by positivity
  have h₂ : 0 ≤ 10^17 * (Q/U^2)^2 := by positivity
  calc
    _ ≤ ∑ z ∈ grid m, (10^17 * (Q*Y/U)^2 * tailWeight (τ + time z) +
        10^17 * (Q/U^2)^2 * (b (τ + time z))^2) := by
      refine sum_le_sum fun z hz => ?_
      let s := τ + time z
      have h := pointwise_split hQ hU hY (hb s) (hp z hz) (hl s)
      refine (pow_le_pow_left₀ (mul_nonneg (ha s) (hb s)) h 2).trans ?_
      have heq : 10^17 * (Q*Y/U)^2 * tailWeight s + 10^17 * (Q/U^2)^2 * (b s)^2 =
          10^17 * ((Q*Y/U/(1+|s|))^2 + (Q/U^2*b s)^2) := by
        rw [tailWeight, div_pow (Q*Y/U) (1+|s|)]; ring
      rw [heq]
      generalize Q*Y/U/(1+|s|) = x
      generalize Q/U^2*b s = y
      nlinarith [sq_nonneg (x-y), sq_nonneg x, sq_nonneg y]
    _ ≤ 10^17 * (Q*Y/U)^2 * (131072*m) +
        10^17 * (Q/U^2)^2 * (10^9 * (m:ℝ)^2 * (Y*U^2)) := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left (shifted_grid_tail m τ) h₁)
        (mul_le_mul_of_nonneg_left he h₂)
    _ ≤ _ := by
      by_cases h : m = 0
      · simp [h]
      have hm' : (0:ℝ) < m := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h)
      field_simp
      linarith

end Chowla.Mellin
end

-- Chowla.Mellin.Scales
/-! # The common observation scale and the height of the finite grid -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

variable {X C Q U H Y K : ℝ} {j g m : ℕ}

theorem saving_ge (hL : 1 ≤ Real.log X) : 1 ≤ saving X :=
  Real.one_le_rpow hL (by norm_num)

theorem saving_sq (hL : 1 ≤ Real.log X) :
    (saving X)^2 ≤ Real.log X ^ ((1:ℝ)/100) := by
  rw [saving, ← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X)]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem saving_prime (hL : 1 ≤ Real.log X) (hQ : Real.log X ^ 44 ≤ Q) :
    (saving X)^7 ≤ Q := by
  refine le_trans ?_ hQ
  rw [saving, ← Real.rpow_mul_natCast (by linarith : 0 ≤ Real.log X),
    ← Real.rpow_natCast (Real.log X) 44]
  exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem saving_low (hL : 1 ≤ Real.log X) :
    saving X ≤ Real.log X ^ ((1:ℝ)/2) :=
  Real.rpow_le_rpow_of_exponent_le hL (by norm_num)

theorem budget_lower (hH : 1 ≤ H)
    (h : 3*(H*(2+2*((j:ℝ)+1)))^(j+1) ≤ U) :
    H ≤ U ∧ 3*(H*(2+2*(j:ℝ)))^j ≤ U := by
  let a := H*(2+2*((j:ℝ)+1))
  have h₁ : H ≤ a := by
    unfold a
    exact le_mul_of_one_le_right (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) j])
  have h₂ := hH.trans h₁
  have hp : 0 ≤ a^(j+1) := pow_nonneg (zero_le_one.trans h₂) _
  have hh : 0 ≤ H := zero_le_one.trans hH
  constructor
  · refine h₁.trans ?_
    have hle : a ≤ a^(j+1) := by
      simpa using pow_le_pow_right₀ h₂ (show 1 ≤ j+1 by omega)
    exact hle.trans ((le_mul_of_one_le_left hp (by norm_num : (1:ℝ) ≤ 3)).trans h)
  refine le_trans ?_ h
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (by linarith : 2+2*(j:ℝ) ≤ 2+2*((j:ℝ)+1)) hh) j).trans
    (pow_le_pow_right₀ h₂ (by omega))

theorem cofactor_scale (hX : 1 ≤ X) (hQ : 1 ≤ Q) (hQ' : Q ≤ X^((1:ℝ)/10))
    (hg : 1 ≤ g) (hg' : (g:ℝ) ≤ Q) :
    X^((1:ℝ)/2) ≤ X / g / Q ∧ X / g / Q ≤ X := by
  have hx := zero_lt_one.trans_le hX
  have hq := zero_lt_one.trans_le hQ
  have hg₀ : 0 < g := hg
  constructor
  · rw [le_div_iff₀ hq, le_div_iff₀ (by positivity)]
    calc
      _ ≤ X^((1:ℝ)/2) * X^((1:ℝ)/10) * X^((1:ℝ)/10) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hQ' (by positivity)) (hg'.trans hQ')
          (by positivity) (by positivity)
      _ ≤ X := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        exact Real.rpow_le_self_of_one_le hX (by norm_num)
  exact (div_le_self (by positivity) hQ).trans
    (div_le_self hx.le (by exact_mod_cast hg))

theorem grid_height {τ : ℝ} (hX : 2 ≤ X) (hC : 0 ≤ C) (hτ : |τ| ≤ X^C)
    (hY : Y ≤ X) (hm : (m:ℝ) ≤ 2*Y) {z : ℕ × ℕ} (hz : z ∈ grid m) :
    |τ + time z| ≤ X^(C+3) := by
  have hx : 0 < X := by linarith
  obtain ⟨hz₁,hz₂⟩ := mem_product.mp hz
  have h₁ : (z.1:ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hz₁)
  have h₂ : (z.2:ℝ) < m := Nat.cast_lt.mpr (mem_range.mp hz₂)
  have hs : |time z| ≤ 2*X := by
    rw [time, abs_le]
    have h₃ := Nat.cast_nonneg (α := ℝ) z.1
    have h₄ := Nat.cast_nonneg (α := ℝ) z.2
    constructor <;> linarith
  have hc := Real.one_le_rpow (by linarith : 1 ≤ X) hC
  calc
    _ ≤ X^C + 2*X := (abs_add_le _ _).trans (add_le_add hτ hs)
    _ ≤ X^C * X^3 := by
      have h₅ : 1 + 2*X ≤ X^3 := by
        nlinarith [mul_le_mul_of_nonneg_left (show 4 ≤ X^2 by nlinarith) hx.le]
      have h₆ : 2*X ≤ X^C*(2*X) := le_mul_of_one_le_left (by positivity) hc
      linarith only [h₆, mul_le_mul_of_nonneg_left h₅ (zero_le_one.trans hc)]
    _ = X^(C+3) := by rw [Real.rpow_add hx, Real.rpow_ofNat]

end Chowla.Mellin
end

-- Chowla.Mellin.Prime
/-! # Prime polynomial estimate normalized by reciprocal mass -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin
open MarkedArithmetic Levels.Band PrimeTwist Filter

variable {S T : Finset ℕ} {P Q H X U : ℝ}

theorem card_bounds (hT : BandBounds T P Q H) :
    Q / H ≤ (T.card:ℝ) ∧ (mass T)⁻¹ * T.card ≤ 2*Q := by
  have hq : 0 < Q := by linarith [hT.ppos,hT.ple]
  have h := hT.mass_pos
  constructor
  · calc
      _ ≤ Q * mass T := by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hT.mass hq.le
      _ ≤ ∑ _p ∈ T, (1:ℝ) := by
        rw [mass, mul_sum]
        refine sum_le_sum fun p hp => ?_
        have hp' := (hT.prime p hp).pos
        rw [mul_one_div, div_le_iff₀ (by positivity), one_mul]
        exact (hT.span p hp).1
      _ = _ := by simp
  rw [inv_mul_le_iff₀ h]
  calc
    _ = ∑ _p ∈ T, (1:ℝ) := by simp
    _ ≤ mass T * (2*Q) := by
      rw [mass, sum_mul]
      refine sum_le_sum fun p hp => ?_
      have hp' := (hT.prime p hp).pos
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
      exact (hT.span p hp).2.le

theorem card_power_bound (hT : BandBounds T P Q H) (hU : 0 < U)
    (hH : H ≤ U) (hQ : U^7 ≤ Q) :
    (T.card:ℝ)^((2:ℝ)/3) ≤ (T.card:ℝ) / U^2 := by
  have h₀ : 0 < H := zero_lt_one.trans_le hT.hpos
  have hc : U^6 ≤ (T.card:ℝ) := by
    refine le_trans ?_ (card_bounds hT).1
    rw [le_div_iff₀ h₀]
    exact (mul_le_mul_of_nonneg_left hH (by positivity : (0:ℝ) ≤ U^6)).trans
      (by rw [← pow_succ]; exact hQ)
  have hc₃ : U^2 ≤ (T.card:ℝ)^((1:ℝ)/3) := by
    have he : (U^6)^((1:ℝ)/3) = U^2 := by
      rw [← Real.rpow_natCast_mul hU.le]
      norm_num
    exact he.ge.trans (Real.rpow_le_rpow (by positivity) hc (by norm_num))
  rw [le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left hc₃ (by positivity :
    (0:ℝ) ≤ (T.card:ℝ)^((2:ℝ)/3))).trans ?_
  have hc' : (0:ℝ) < T.card := lt_of_lt_of_le (by positivity) hc
  rw [← Real.rpow_add hc', show (2:ℝ)/3 + 1/3 = 1 by norm_num, Real.rpow_one]

/-- Normalized prime polynomial estimate uniformly through polynomial heights. -/
theorem prime_bound (hGRH : ErdosGRH.DirichletLNonvanishingRightOfHalf)
    (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ {P Q H U : ℝ}, BandBounds (dyadicPrimes Q) P Q H →
      0 < U → H ≤ U → U^7 ≤ Q → Real.log X ^ 44 ≤ Q → Q ≤ X →
      ∀ {q : ℕ} [NeZero q], (q:ℝ) ≤ X^C → ∀ (χ : DirichletCharacter ℂ q) (s : ℝ),
        |s| ≤ X^C → (mass (dyadicPrimes Q))⁻¹ * ‖primeSum (dyadicPrimes Q) χ s‖ ≤
          10^7 * Q * (1 / (1 + |s|) + 1 / U^2) := by
  filter_upwards [eventually_norm_twisted_prime_expansion hGRH C hC] with X hX
  intro P Q H U hT hU hH hQ hL hQ' q _ hq χ s hs
  let T := dyadicPrimes Q
  have hm : 0 < mass T := hT.mass_pos
  have hx : 0 < Q := by linarith [hT.ple,hT.ppos]
  have he : primeSum T χ s = ∑ p ∈ T, χ p * (p:ℂ)^((s:ℂ)*Complex.I) := by
    refine sum_congr rfl fun p hp => ?_
    rw [osc_log_nat s (hT.prime p hp).ne_zero]
  have hp : ‖primeSum T χ s‖ ≤
      (T.card:ℝ) * (96 / (1 + |s|) + 576000 / U^2) := by
    rw [he, mul_add]
    refine (hX Q hL hQ' q hq χ s hs).trans (add_le_add ?_ ?_)
    · split
      · exact le_of_eq (by dsimp only [T]; ring)
      positivity
    refine (mul_le_mul_of_nonneg_left (card_power_bound hT hU hH hQ)
      (by norm_num : (0:ℝ) ≤ 576000)).trans ?_
    exact le_of_eq (by dsimp only [T]; ring)
  refine (mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hm.le)).trans ?_
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (card_bounds hT).2 (by positivity :
      (0:ℝ) ≤ 96 / (1 + |s|) + 576000 / U^2)).trans ?_
  field_simp
  nlinarith [abs_nonneg s, sq_nonneg U]

end Chowla.Mellin
end

-- Chowla.Mellin.Nodes
/-! # A finite Mellin grid with an exact partition of unity -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

def node (m j : ℕ) : ℝ := 256 * π * j / m

variable {m k l : ℕ}

private theorem node_eval (m k l j : ℕ) :
    osc (time (k,l)) (node m j) =
      (Complex.exp (2 * (π:ℂ) * Complex.I / m)^k /
       Complex.exp (2 * (π:ℂ) * Complex.I / m)^l)^j := by
  rw [osc, node, time, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
    ← Complex.exp_sub, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem node_sum (hk : k < m) (hl : l < m) :
    (∑ j ∈ range m, osc (time (k,l)) (node m j)) =
      if k = l then (m:ℂ) else 0 := by
  by_cases h : k = l
  · simp [time, h, osc]
  rw [ite_eq_right h]
  simp_rw [node_eval]
  let z := Complex.exp (2 * (π:ℂ) * Complex.I / m)
  have hz : IsPrimitiveRoot z m := Complex.isPrimitiveRoot_exp m (by omega)
  have hne : z^k / z^l ≠ 1 :=
    fun he => h (hz.pow_inj hk hl ((div_eq_one_iff_eq
      (pow_ne_zero l (Complex.exp_ne_zero _))).mp he))
  have hp : (z^k/z^l)^m = 1 := by
    rw [div_pow, pow_right_comm z k m, pow_right_comm z l m, hz.pow_eq_one]
    simp
  exact (mul_eq_zero.mp ((geom_sum_mul (z^k/z^l) m).trans
    (by rw [hp, sub_self]))).resolve_right (sub_ne_zero.mpr hne)

theorem node_sum_dual (hk : k < m) (hl : l < m) :
    wave m (node m k - node m l) = if k = l then (m:ℂ) else 0 := by
  rw [← node_sum hk hl]
  refine sum_congr rfl fun j _ => ?_
  rw [osc, osc, node, node, node, time]
  congr 1
  push_cast
  ring

theorem node_kernel (hk : k < m) (hl : l < m) :
    fejer m (node m k - node m l) = if k = l then (m:ℝ)^2 else 0 := by
  rw [fejer, node_sum_dual hk hl]
  split <;> simp

theorem kernel_sum (m : ℕ) (x : ℝ) :
    (∑ j ∈ range m, fejer m (x - node m j)) = (m:ℝ)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← grid_sum_osc, osc_sub]
  rw [sum_comm, grid, sum_product]
  have he (k) (hk : k ∈ range m) :
      (∑ l ∈ range m, ∑ j ∈ range m, osc (time (k,l)) x *
        conj (osc (time (k,l)) (node m j))) = (m:ℂ) := by
    rw [sum_eq_single_of_mem k hk, ← mul_sum, ← map_sum,
      node_sum (mem_range.mp hk) (mem_range.mp hk)]
    · simp [time, osc]
    intro l hl hne
    rw [← mul_sum, ← map_sum, node_sum (mem_range.mp hk) (mem_range.mp hl)]
    simp [Ne.symm hne]
  rw [sum_congr rfl he, sum_const, card_range]
  simp [nsmul_eq_mul, sq]

theorem coeff_energy (m : ℕ) (w : ℕ → ℂ) (hw : ∀ j ∈ range m, ‖w j‖ ≤ 1) :
    ∑ z ∈ grid m, ‖series (range m) w (node m) (time z)‖ ^ 2 ≤ (m:ℝ)^3 := by
  refine (grid_norm_sq_le m hw (node m)).trans ?_
  have he (k) (hk : k ∈ range m) :
      (∑ l ∈ range m, fejer m (node m k - node m l)) = (m:ℝ)^2 := by
    rw [sum_eq_single_of_mem k hk, node_kernel (mem_range.mp hk) (mem_range.mp hk)]
    · simp
    intro l hl hne
    rw [node_kernel (mem_range.mp hk) (mem_range.mp hl), ite_eq_right hne.symm]
  rw [sum_congr rfl he, sum_const, card_range, nsmul_eq_mul]
  exact le_of_eq (by ring)

end Chowla.Mellin
end

-- Chowla.Mellin.Tail
/-! # Tail of the finite Mellin kernel -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

variable {m j : ℕ} {x Q : ℝ}

private theorem lower_osc_wide (hx : |x| ≤ 128*π + 16) :
    |x| / 512 ≤ ‖osc (1 / 128) x - 1‖ := by
  rw [osc, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hs : |x * (1 / 128) / 2| = |x| / 256 := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 128),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  have hp : 1 / 2 ≤ 2 / π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_four]
  let a := x * (1 / 128) / 2
  have ha : |a| = |x| / 256 := hs
  by_cases h : |a| ≤ π/2
  · have hsin := Real.mul_abs_le_abs_sin h
    change _ ≤ 2 * |Real.sin a|
    linarith only [ha, hsin, mul_le_mul_of_nonneg_right hp (abs_nonneg a), abs_nonneg x]
  have hu : |π - (|a|)| ≤ π/2 := by
    rw [abs_le]
    constructor <;> linarith [Real.pi_gt_three]
  have hsin := Real.mul_abs_le_abs_sin hu
  rw [Real.sin_pi_sub] at hsin
  have hsa : |Real.sin (|a|)| = |Real.sin a| := by
    rcases le_total 0 a with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, Real.sin_neg, abs_neg]
  rw [hsa] at hsin
  change _ ≤ 2 * |Real.sin a|
  linarith only [ha, hsin, hx, Real.pi_gt_three, le_abs_self (π - |a|),
    mul_le_mul_of_nonneg_right hp (abs_nonneg (π - |a|))]

theorem wave_decay_wide (m : ℕ) (hx : |x| ≤ 128*π + 16) :
    ‖wave m x‖ * |x| ≤ 1024 := by
  have hmul : ‖wave m x‖ * ‖osc (1 / 128) x - 1‖ ≤ 2 := by
    rw [← norm_mul, wave_geom, geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow, norm_osc, one_pow, norm_one]
    norm_num
  linarith only [mul_le_mul_of_nonneg_left (lower_osc_wide hx) (norm_nonneg (wave m x)), hmul]

theorem node_bounds (hj : j < m) : 0 ≤ node m j ∧ node m j ≤ 256*π := by
  have hm : 0 < m := by omega
  unfold node
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hj.le) (by positivity))⟩

theorem scaled_bound (m : ℕ) (hQ : 1 ≤ Q) :
    LocalBound (range m) (fun i => (i:ℝ)/Q) (2*Q) := by
  intro a
  have hq : 0 < Q := by linarith
  let U := (range m).filter (fun i : ℕ => a ≤ (i:ℝ)/Q ∧ (i:ℝ)/Q ≤ a+1)
  have hsub : U ⊆ Icc ⌈a*Q⌉₊ (⌈a*Q⌉₊ + ⌊Q⌋₊) := by
    intro i hi
    obtain ⟨_, hl, hu⟩ := mem_filter.mp hi
    have hle := Nat.ceil_le.mpr ((le_div_iff₀ hq).mp hl)
    refine mem_Icc.mpr ⟨hle, Nat.sub_le_iff_le_add'.mp ?_⟩
    apply Nat.le_floor
    rw [Nat.cast_sub hle]
    linarith [(div_le_iff₀ hq).mp hu, Nat.le_ceil (a*Q)]
  have hc := card_le_card hsub
  rw [Nat.card_Icc] at hc
  have hi : U.card ≤ ⌊Q⌋₊ + 1 := by omega
  refine (Nat.cast_le.mpr hi).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  linarith [Nat.floor_le hq.le]

private theorem far_node (hQ : 1 ≤ Q) (hx : |x - 128*π| ≤ 16) (hj : j < m)
    (h : Q ≤ (m:ℝ) * |x - node m j|) :
    fejer m (x - node m j) ≤ (2048 * m / Q)^2 *
      tailWeight (m * x / (256*π*Q) - j/Q) := by
  have hm : 0 < m := by omega
  have hq : 0 < Q := by linarith
  have hb := node_bounds hj
  have hd : |x - node m j| ≤ 128*π + 16 := by
    rw [abs_le] at hx ⊢
    constructor <;> linarith
  have he : |(m:ℝ) * x / (256*π*Q) - j/Q| =
      m * |x - node m j| / (256*π*Q) := by
    rw [show (m:ℝ)*x / (256*π*Q) - j/Q = m*(x-node m j)/(256*π*Q) by
      unfold node; field_simp, abs_div, abs_mul, abs_of_pos (by positivity :
        (0:ℝ) < 256*π*Q), abs_of_pos (by positivity : (0:ℝ) < m)]
  rw [fejer, tailWeight, he, ← mul_div_assoc, mul_one,
    le_div_iff₀ (by positivity), ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  let w := ‖wave m (x - node m j)‖
  have hw : 0 ≤ w := norm_nonneg _
  have hd' : (m:ℝ) * |x - node m j| / (256*π*Q) ≤
      (m:ℝ) * |x - node m j| / Q :=
    div_le_div_of_nonneg_left (by positivity) hq
      (by nlinarith [Real.pi_gt_three])
  refine (mul_le_mul_of_nonneg_left (add_le_add_right hd' 1) hw).trans ?_
  rw [mul_add, mul_one, ← mul_div_assoc, le_div_iff₀ hq, add_mul, div_mul_cancel₀ _ hq.ne']
  linarith only [mul_le_mul_of_nonneg_left h hw,
    mul_le_mul_of_nonneg_left (wave_decay_wide m hd) (Nat.cast_nonneg (α := ℝ) m)]

theorem far_mass (hQ : 1 ≤ Q) (hx : |x - 128*π| ≤ 16) (m : ℕ) :
    (∑ j ∈ (range m).filter (fun j => Q ≤ (m:ℝ) * |x - node m j|),
       fejer m (x - node m j)) ≤ 33554432 * (m:ℝ)^2 / Q := by
  let a : ℝ := m * x / (256*π*Q)
  have hq : 0 < Q := by linarith
  calc
    _ ≤ ∑ j ∈ (range m).filter (fun j => Q ≤ (m:ℝ) * |x - node m j|),
        (2048 * m / Q)^2 * tailWeight (a - j/Q) := by
          refine sum_le_sum fun j hj => ?_
          obtain ⟨hj, h⟩ := mem_filter.mp hj
          exact far_node hQ hx (mem_range.mp hj) h
    _ ≤ ∑ j ∈ range m, (2048 * m / Q)^2 * tailWeight (a - j/Q) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by
        intro i _ _; unfold tailWeight; positivity)
    _ ≤ (2048 * m / Q)^2 * (4 * (2*Q)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left ((scaled_bound m hQ).sum_tail a) (by positivity)
    _ = _ := by field_simp; ring

end Chowla.Mellin
end

-- Chowla.Mellin.Smoothing
/-! # Mellin smoothing and exact finite adjoint -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

/-- Interpolation in logarithmic coordinates. -/
def smooth (m : ℕ) (v : ℕ → ℂ) (x : ℝ) : ℂ :=
  (∑ j ∈ range m, v j * (fejer m (x - node m j) : ℂ)) / (m:ℂ)^2

variable {m : ℕ} {v : ℕ → ℂ} {x Q : ℝ}

theorem smooth_norm (m : ℕ) (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) (x : ℝ) :
    ‖smooth m v x‖ ≤ 1 := by
  by_cases hm : m = 0
  · simp [hm, smooth]
  rw [smooth, norm_div, norm_pow, Complex.norm_natCast,
    div_le_iff₀ (by positivity), one_mul, ← kernel_sum m x]
  refine norm_sum_le_of_le _ fun j hj => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fejer_nonneg _ _)]
  exact mul_le_of_le_one_left (fejer_nonneg _ _) (hv j hj)

theorem smooth_close (hm : 0 < m) (hQ : 1 ≤ Q) (hx : |x - 128*π| ≤ 16)
    (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) {b : ℂ} (hb : ‖b‖ ≤ 1)
    (he : ∀ j ∈ range m, (m:ℝ) * |x - node m j| < Q → v j = b) :
    ‖b - smooth m v x‖ ≤ 67108864 / Q := by
  have hq : 0 < Q := by linarith
  let F := fun j => (b - v j) * (fejer m (x - node m j) : ℂ)
  have heq : b - smooth m v x = (∑ j ∈ range m, F j) / (m:ℂ)^2 := by
    dsimp only [F]
    simp_rw [sub_mul]
    rw [sum_sub_distrib, ← mul_sum, ← Complex.ofReal_sum, kernel_sum,
      Complex.ofReal_pow, Complex.ofReal_natCast, sub_div, mul_div_cancel_right₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne'))]
    rfl
  let R := (range m).filter (fun j => Q ≤ (m:ℝ) * |x - node m j|)
  have hr : (∑ j ∈ R, F j) = ∑ j ∈ range m, F j := by
    refine sum_subset (filter_subset _ _) fun j hj h' => ?_
    have hl : (m:ℝ) * |x - node m j| < Q := lt_of_not_ge fun h =>
      h' (mem_filter.mpr ⟨hj, h⟩)
    simp [F, he j hj hl]
  rw [heq, ← hr, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  calc
    _ ≤ ∑ j ∈ R, 2 * fejer m (x - node m j) := by
      refine norm_sum_le_of_le _ fun j hj => ?_
      dsimp only [F]
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (fejer_nonneg _ _)]
      exact mul_le_mul_of_nonneg_right
        ((norm_sub_le _ _).trans <| by linarith [hv j (mem_filter.mp hj).1])
        (fejer_nonneg _ _)
    _ ≤ 2 * (33554432 * (m:ℝ)^2 / Q) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (far_mass hQ hx m) (by norm_num)
    _ = _ := by ring

variable {ι : Type*}

theorem norm_sum_product_sq_le (S : Finset ι) (a b : ι → ℂ) :
    ‖∑ n ∈ S, a n * b n‖^2 ≤
      (∑ n ∈ S, ‖a n‖^2) * (∑ n ∈ S, ‖b n‖^2) := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S (fun n => a n * b n)) 2).trans ?_
  simp_rw [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq S (fun i => ‖a i‖) (fun i => ‖b i‖)

/-- The discrete interpolation identity only uses the first `m` harmonics. -/
theorem adjoint (m : ℕ) (S : Finset ι) (a : ι → ℂ) (f : ι → ℝ) (v : ℕ → ℂ) :
    (∑ n ∈ S, a n * smooth m v (f n)) =
      (∑ z ∈ grid m, series S a f (time z) *
        conj (series (range m) (fun j => conj (v j)) (node m) (time z))) / (m:ℂ)^2 := by
  rw [grid_series, sum_div]
  refine sum_congr rfl fun n _ => ?_
  simp only [smooth, ← mul_div_assoc, mul_sum, mul_assoc, starRingEnd_self_apply]

theorem adjoint_bound (hm : 0 < m) (S : Finset ι) (a : ι → ℂ) (f : ι → ℝ)
    (hv : ∀ j ∈ range m, ‖v j‖ ≤ 1) {E : ℝ} (hE : 0 ≤ E)
    (h : ∑ z ∈ grid m, ‖series S a f (time z)‖^2 ≤ m*E^2) :
    ‖∑ n ∈ S, a n * smooth m v (f n)‖ ≤ E := by
  rw [adjoint, norm_div, norm_pow, Complex.norm_natCast, div_le_iff₀ (by positivity)]
  have hc := coeff_energy m (fun j => conj (v j)) (by
    intro j hj; rw [Complex.norm_conj]; exact hv j hj)
  apply le_of_sq_le_sq _ (by positivity)
  refine (norm_sum_product_sq_le (grid m) (fun z => series S a f (time z))
    (fun z => conj (series (range m) (fun j => conj (v j)) (node m) (time z)))).trans ?_
  simp_rw [Complex.norm_conj]
  refine (mul_le_mul h hc (by positivity) (by positivity)).trans ?_
  exact le_of_eq (by ring)

end Chowla.Mellin
end

-- Chowla.Mellin.Localization
/-! # Localization on disjoint subintervals by finite Mellin samples -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Real

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {X Q : ℝ} {m : ℕ}

/-- Translate the whole support away from the cut of the Mellin circle. -/
def pos (X : ℝ) (n : ℕ) := 128*π + (Real.log n - Real.log X)

theorem pos_bound (hX : 0 < X) {n : ℕ} (hn : n ∈ block X 8) :
    |pos X n - 128*π| ≤ 16 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast block_pos hX hn
  obtain ⟨hl,hu⟩ := (mem_block (by positivity)).mp hn
  rw [pos, add_sub_cancel_left, abs_le]
  constructor
  · rw [neg_le, neg_sub]
    exact (log_sub_le hX hn').trans ((div_le_iff₀ hn').mpr (by linarith))
  exact (log_sub_le hn' hX).trans ((div_le_iff₀ hX).mpr (by linarith))

theorem common_node (hX : 0 < X) (hQ : 1 ≤ Q) (hm : X ≤ m*Q)
    {n y j : ℕ} (hn : n ∈ block X 8) (hy : y ∈ block X 8)
    (hnj : m * |pos X n - node m j| < Q) (hyj : m * |pos X y - node m j| < Q) :
    |(n:ℝ) - y| ≤ 16*Q^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast block_pos hX hn
  have hy' : (0:ℝ) < y := by exact_mod_cast block_pos hX hy
  have hnm := ((mem_block (by positivity)).mp hn).2
  have hym := ((mem_block (by positivity)).mp hy).2
  have hlog : m * |Real.log n - Real.log y| ≤ 2*Q := by
    rw [show Real.log n - Real.log y = (pos X n - node m j) - (pos X y - node m j)
      by unfold pos; ring]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg m)).trans ?_
    linarith
  refine (abs_sub_le_log hn' hy' hnm hym).trans ?_
  calc
    _ ≤ 8 * (m * Q) * |Real.log n - Real.log y| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by norm_num)) (abs_nonneg _)
    _ ≤ 16*Q^2 := by linarith only [mul_le_mul_of_nonneg_left hlog (by linarith : 0 ≤ Q)]

/-- Label each grid node by the value of the test at any incident integer. -/
theorem Windows.labels (h : Windows A B X) (hX : 0 < X) (hQ : 1 ≤ Q)
    (hm : X ≤ m*Q) {c : ι → ℂ} (hc : ∀ i, ‖c i‖ ≤ 1) :
    ∃ v : ℕ → ℂ, (∀ j ∈ range m, ‖v j‖ ≤ 1) ∧
      ∀ n ∈ block X 8, n ∉ edges A B Q →
        ‖test A B c n - smooth m v (pos X n)‖ ≤ 67108864 / Q := by
  classical
  have hp : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he, hX.not_ge] at hm
  have H (j : ℕ) : ∃ w : ℂ, ‖w‖ ≤ 1 ∧
      ∀ n ∈ block X 8, n ∉ edges A B Q → m * |pos X n - node m j| < Q →
      w = test A B c n := by
    by_cases he : ∃ y ∈ block X 8, m * |pos X y - node m j| < Q
    · obtain ⟨y,hy,hj⟩ := he
      refine ⟨test A B c y, h.norm_test hc _, fun n hn he hnj => ?_⟩
      exact (h.stable c he (common_node hX hQ hm hn hy hnj hj)).symm
    exact ⟨0, by simp, fun n hn _ hnj => (he ⟨n, hn, hnj⟩).elim⟩
  let v := fun j => (H j).choose
  have hv : ∀ j ∈ range m, ‖v j‖ ≤ 1 := fun j _ => (H j).choose_spec.1
  refine ⟨v, hv, fun n hn he => ?_⟩
  exact smooth_close hp hQ (pos_bound hX hn) hv (h.norm_test hc _)
    (fun j _ => (H j).choose_spec.2 n hn he)

theorem sq_error (hX : 0 < X) (hQ : 1 ≤ Q) (hs : A.card * Q^5 ≤ X)
    {g : ℕ → ℂ} (hg : ∀ n, ‖g n‖ ≤ 2)
    (he : ∀ n ∈ block X 8, n ∉ edges A B Q → ‖g n‖ ≤ 67108864 / Q) :
    ∑ n ∈ block X 8, ‖g n‖^2 ≤ 10^18 * X / Q^2 := by
  have hq : 0 < Q := by linarith
  let E := edges A B Q
  calc
    _ ≤ ∑ n ∈ block X 8, ((67108864 / Q)^2 + if n ∈ E then 4 else 0) := by
      refine sum_le_sum fun n hn => ?_
      split
      · exact (pow_le_pow_left₀ (norm_nonneg _) (hg n) 2).trans (by linarith [sq_nonneg (67108864 / Q)])
      · rename_i h'
        rw [add_zero]
        exact pow_le_pow_left₀ (norm_nonneg _) (he n hn h') 2
    _ ≤ (8*X) * (67108864 / Q)^2 + (66 * X / Q^3) * 4 := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hs' : ((block X 8).filter (fun n => n ∈ E)) ⊆ E :=
        fun _ h => (mem_filter.mp h).2
      exact add_le_add (mul_le_mul_of_nonneg_right (block_size hX _ (by norm_num)) (by positivity))
        (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hs')).trans
          (edges_size hQ hs)) (by norm_num))
    _ ≤ _ := by
      field_simp
      linarith

/-- From a weighted spectral estimate to maximal interval sums. -/
theorem Windows.localize (h : Windows A B X) (hX : 0 < X) (hQ : 1 ≤ Q)
    (hs : A.card * Q^5 ≤ X) (hm : X ≤ m*Q) (a : ℕ → ℂ) {U E : ℝ}
    (hU : 0 ≤ U) (hE : 0 ≤ E)
    (ha : ∑ n ∈ block X 8, ‖a n‖^2 ≤ X*U^2)
    (hd : ∑ z ∈ grid m, ‖series (block X 8) a (pos X) (time z)‖^2 ≤ m*E^2) :
    (∑ i ∈ A, ‖∑ n ∈ B i, a n‖) ≤ E + 10^9 * X * U / Q := by
  have hp : 0 < m := Nat.pos_of_ne_zero fun he => by simp [he, hX.not_ge] at hm
  have hq : 0 < Q := by linarith
  obtain ⟨c,hc,he⟩ := h.choose_test hX a
  obtain ⟨v,hv,hv'⟩ := h.labels hX hQ hm hc
  let g := fun n => test A B c n - smooth m v (pos X n)
  have hg (n : ℕ) : ‖g n‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [h.norm_test hc n, smooth_norm m hv (pos X n)]
  have hv'' := sq_error hX hQ hs hg hv'
  have he' : ‖∑ n ∈ block X 8, a n * g n‖ ≤ 10^9 * X * U / Q := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (norm_sum_product_sq_le _ a g).trans
      ((mul_le_mul ha hv'' (by positivity) (by positivity)).trans ?_)
    exact le_of_eq (by ring)
  rw [← he, show (∑ n ∈ block X 8, a n * test A B c n) =
      (∑ n ∈ block X 8, a n * smooth m v (pos X n)) +
      ∑ n ∈ block X 8, a n * g n by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun n _ => by unfold g; ring]
  exact (norm_add_le _ _).trans (add_le_add (adjoint_bound hp _ a _ hv hE hd) he')

end Chowla.Mellin
end

-- Chowla.Mellin.Products
/-! # The finite Mellin transform of the extended marked sequence -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open MarkedArithmetic Levels.Band

variable {Y Q P H D X : ℝ} {S T : Finset ℕ} {q j : ℕ}

theorem nu_mul (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) {p : ℕ} (hp : p ∈ T) (j n : ℕ) :
    ν S j (p*n) = ν S j n := by
  unfold ν Levels.Band.count
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hc : Nat.Coprime (∏ i, (v i : ℕ)) p := by
    refine Nat.Coprime.prod_left fun i _ => ?_
    apply (Nat.coprime_primes (hS.prime _ (v i).property) (hT.prime _ hp)).mpr
    exact fun he => disjoint_left.mp hd (v i).property (he.symm ▸ hp)
  simp only [hc.dvd_mul_left]

theorem coeff_mul (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) {p : ℕ} (hp : p ∈ T) {n : ℕ} (hn : 0 < n)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ) :
    coeff S j χ s (p*n) = -(χ p * osc s (Real.log p)) * coeff S j χ s n := by
  have hp' := (hT.prime _ hp).pos
  rw [coeff, L_mul_prime (hT.prime p hp), nu_mul hS hT hd hp, Nat.cast_mul, map_mul,
    Nat.cast_mul, Real.log_mul (by positivity) (by positivity), osc_add, coeff,
    Complex.ofReal_neg]
  ring

theorem shortMark_sum (hT : BandBounds T P Q H) (hY : 0 < Y) (f : ℕ → ℂ) :
    (∑ n ∈ block (Q*Y) 8, f n * (shortMark T Y n:ℂ)) =
      ((mass T:ℂ))⁻¹ * ∑ p ∈ T, ∑ k ∈ block Y 4, f (p*k) := by
  have hq : 0 < Q := by linarith [hT.ppos,hT.ple]
  simp only [shortMark, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_sum,
    apply_ite Complex.ofReal, Complex.ofReal_one, Complex.ofReal_zero]
  simp_rw [mul_left_comm (f _ : ℂ) ((mass T:ℂ))⁻¹, ← mul_sum]
  congr 1
  simp_rw [mul_sum, mul_ite, mul_one, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [← sum_filter]
  symm
  have hp' := (hT.prime p hp).pos
  refine sum_bij (fun k _ => p*k) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro k hk
    refine mem_filter.mpr ⟨?_,dvd_mul_right _ _, by rwa [Nat.mul_div_cancel_left k hp']⟩
    obtain ⟨hl,hu⟩ := hT.span p hp
    obtain ⟨h1,h2⟩ := (mem_block (by positivity)).mp hk
    rw [mem_block (by positivity), Nat.cast_mul]
    exact ⟨by linarith [mul_le_mul hl h1 (by positivity) (by positivity)],
      by linarith [mul_le_mul hu.le h2 (by positivity) (by positivity)]⟩
  · intro i _ k _ he
    exact Nat.eq_of_mul_eq_mul_left hp' he
  intro n hn
  obtain ⟨_,hd,hk⟩ := mem_filter.mp hn
  exact ⟨n/p,hk,Nat.mul_div_cancel' hd⟩

theorem shortMark_factor (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 0 < Y)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (s : ℝ) :
    (∑ n ∈ block (Q*Y) 8, extended S T Y j χ s n) =
      -((mass T:ℂ))⁻¹ * primeSum T χ s * cofactor S Y j χ s := by
  unfold extended
  rw [shortMark_sum hT hY, primeSum, cofactor, mul_assoc, neg_mul, ← mul_neg, sum_mul,
    ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun p hp => ?_
  rw [mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun n hn => ?_
  rw [coeff_mul hS hT hd hp (block_pos hY hn), neg_mul]

theorem transform_factor (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 0 < Y)
    (j : ℕ) (χ : DirichletCharacter ℂ q) (τ t : ℝ) :
    ‖series (block (Q*Y) 8) (extended S T Y j χ τ) (pos (Q*Y)) t‖ =
      (mass T)⁻¹ * ‖primeSum T χ (τ+t)‖ * ‖cofactor S Y j χ (τ+t)‖ := by
  have he : series (block (Q*Y) 8) (extended S T Y j χ τ) (pos (Q*Y)) t =
      osc t (128*Real.pi - Real.log (Q*Y)) *
      ∑ n ∈ block (Q*Y) 8, extended S T Y j χ (τ+t) n := by
    rw [series, mul_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [show pos (Q*Y) n = (128*Real.pi - Real.log (Q*Y)) + Real.log n by unfold pos; ring,
      osc_add]
    simp only [extended, coeff, osc_add_left]
    ring
  rw [he, shortMark_factor hS hT hd hY, norm_mul, norm_osc, one_mul, norm_mul, norm_mul,
    norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.mass_pos.le]

theorem coeff_series (S : Finset ℕ) (Y : ℝ) (j : ℕ) (χ : DirichletCharacter ℂ q)
    (τ t : ℝ) :
    cofactor S Y j χ (τ+t) =
      series (block Y 4) (coeff S j χ τ) (fun i => Real.log i) t := by
  simp only [cofactor, coeff, osc_add_left, series, mul_assoc]

end Chowla.Mellin
end

-- Chowla.Mellin.Finite
/-! # Maximal interval sums from finite Mellin estimates -/

noncomputable section
open Finset Chowla.PrimeTwist.Spectrum
open scoped ComplexConjugate
namespace Chowla.Mellin

open Levels.Band MarkedArithmetic

variable {S T : Finset ℕ} {P D H Q Y U τ : ℝ} {q j m : ℕ} {ι : Type*}

theorem cofactor_energy (hY : 0 < Y) (hm : Y ≤ (m:ℝ)) (χ : DirichletCharacter ℂ q)
    (τ : ℝ) (hmom : ∑ n ∈ block Y 4, ν S j n ^ 2 ≤ Y*U^2) :
    ∑ z ∈ grid m, ‖cofactor S Y j χ (τ + time z)‖^2 ≤ 10^9 * (m:ℝ)^2 * (Y*U^2) := by
  have hs (n : ℕ) (hn : n ∈ block Y 4) : Y/10 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 10*Y := by
    obtain ⟨hl,hu⟩ := (mem_block (by positivity)).mp hn
    constructor <;> linarith
  simp_rw [coeff_series]
  refine (weighted_energy _ _ hY hm hs).trans
    (mul_le_mul_of_nonneg_left (le_trans ?_ hmom) (by positivity))
  exact sum_le_sum fun i hi => pow_le_pow_left₀ (norm_nonneg _) (coeff_bound χ S j τ
    (block_pos hY hi)) _

theorem windowed_character (hS : BandBounds S P D H) (hT : BandBounds T P Q H)
    (hd : Disjoint S T) (hY : 1 ≤ Y) (hU : 1 ≤ U) (hQ : U^2 ≤ Q)
    (hm : Y ≤ (m:ℝ)) (hm' : (m:ℝ) ≤ 2*Y)
    (χ : DirichletCharacter ℂ q)
    (hmom : ∑ n ∈ block Y 4, ν S j n ^ 2 ≤ Y*U^2)
    (hw : ∑ n ∈ block (Q*Y) 8, (ν S j n * mark T n)^2 ≤ (Q*Y)*U^2)
    (hp : ∀ z ∈ grid m, (mass T)⁻¹ * ‖primeSum T χ (τ + time z)‖ ≤
      10^7 * Q * (1/(1+|τ + time z|) + 1/U^2))
    (hl : ∀ t, |t| ≤ U^2 → ‖cofactor S Y j χ t‖ ≤ 4*Y/U)
    {A : Finset ι} {B : ι → Finset ℕ}
    (win : Windows A B (Q*Y)) (hs : A.card * Q^5 ≤ Q*Y) :
    ∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * χ n *
      (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤ (Q*Y)*(10^20/U) := by
  have hq := hT.ppos.trans hT.ple
  have hq' := zero_lt_one.trans_le hq
  have hy := zero_lt_one.trans_le hY
  have hu := zero_lt_one.trans_le hU
  let a := extended S T Y j χ τ
  have ha : ∑ n ∈ block (Q*Y) 8, ‖a n‖^2 ≤ Q*Y*U^2 := by
    refine le_trans (sum_le_sum fun n hn => ?_) hw
    exact pow_le_pow_left₀ (norm_nonneg _) (extended_bound χ S T Y j τ
      (block_pos (mul_pos hq' hy) hn)) 2
  have he : ∑ z ∈ grid m, ‖series (block (Q*Y) 8) a (pos (Q*Y)) (time z)‖^2 ≤
      m * (10^16 * (Q*Y)/U)^2 := by
    dsimp only [a]
    simp_rw [transform_factor hS hT hd hy]
    exact spectrum_bound hq' hu hy hm' τ (fun s => (mass T)⁻¹ * ‖primeSum T χ s‖)
      (fun s => ‖cofactor S Y j χ s‖)
      (fun s => mul_nonneg (inv_nonneg.mpr hT.mass_pos.le) (norm_nonneg _))
      (fun _ => norm_nonneg _) hp hl (cofactor_energy hy hm χ τ hmom)
  have hx : Q*Y ≤ m*Q := by rw [mul_comm Q]; exact mul_le_mul_of_nonneg_right hm hq'.le
  refine le_trans ?_ ((win.localize (by positivity) hq hs hx a hu.le (by positivity :
    0 ≤ 10^16 * (Q*Y)/U) ha he).trans ?_)
  · apply le_of_eq
    exact sum_congr rfl fun i hi => congrArg norm
      (sum_congr rfl fun n hn => (extended_eq hT hy S j χ τ (win.bounds i hi n hn)).symm)
  field_simp
  linarith

end Chowla.Mellin
end

-- Chowla.PeriodicTwists.Classes
/-! # Dividing a family of intervals by the common divisor of a residue
and its modulus

Every class, including residue zero, is reduced to a unit class. Scaling
the windows preserves their order connectivity and pairwise disjointness.
-/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists
open Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {X : ℝ} {g q : ℕ}

/-- Keep just the multiples of g and then divide them by g. -/
def scaled (g : ℕ) (D : Finset ℕ) : Finset ℕ :=
  (D.filter (g ∣ ·)).image (· / g)

theorem mem_scaled (hg : 0 < g) (D : Finset ℕ) (n : ℕ) :
    n ∈ scaled g D ↔ g*n ∈ D := by
  constructor
  · intro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨hd,hdv⟩ := mem_filter.mp hm
    rwa [Nat.mul_div_cancel' hdv]
  · intro h
    exact mem_image.mpr ⟨g*n,mem_filter.mpr ⟨h,dvd_mul_right _ _⟩,
      Nat.mul_div_cancel_left _ hg⟩

theorem scaled_windows (hg : 0 < g) (h : Windows A B X) :
    Windows A (fun i => scaled g (B i)) (X/g) where
  disjoint := by
    intro i hi j hj hij
    exact disjoint_left.mpr fun n hn hm => disjoint_left.mp (h.disjoint i hi j hj hij)
      ((mem_scaled hg _ n).mp hn) ((mem_scaled hg _ n).mp hm)
  convex := by
    intro i hi
    constructor
    intro a ha b hb n hn
    apply (mem_scaled hg _ n).mpr
    exact (h.convex i hi).out ((mem_scaled hg _ a).mp ha) ((mem_scaled hg _ b).mp hb)
      ⟨Nat.mul_le_mul_left _ hn.1,Nat.mul_le_mul_left _ hn.2⟩
  bounds := by
    intro i hi n hn
    obtain ⟨hl,hu⟩ := h.bounds i hi (g*n) ((mem_scaled hg _ n).mp hn)
    rw [Nat.cast_mul] at hl hu
    have hp : (0:ℝ) < g := Nat.cast_pos.mpr hg
    rw [div_le_iff₀' hp, ← mul_div_assoc, le_div_iff₀' hp]
    exact ⟨hl,hu⟩

def residueSum (D : Finset ℕ) (q a : ℕ) (f : ℕ → ℂ) : ℂ :=
  ∑ n ∈ D, if a ≡ n [MOD q] then f n else 0

theorem residue_scale (D : Finset ℕ) (hg : 0 < g) (m r : ℕ) (f : ℕ → ℂ) :
    residueSum D (g*m) (g*r) f =
      residueSum (scaled g D) m r (fun n => f (g*n)) := by
  rw [residueSum,residueSum,← sum_filter,← sum_filter]
  symm
  refine sum_bij (fun n _ => g*n) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro n hn
    obtain ⟨hd,he⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_scaled hg _ n).mp hd,he.mul_left' _⟩
  · intro n _ k _ h
    exact Nat.eq_of_mul_eq_mul_left hg h
  · intro n hn
    obtain ⟨hd,he⟩ := mem_filter.mp hn
    have hv := (he.dvd_iff (dvd_mul_right g m)).mp (dvd_mul_right g r)
    obtain ⟨k,rfl⟩ := hv
    exact ⟨k,mem_filter.mpr ⟨(mem_scaled hg _ k).mpr hd,he.mul_left_cancel' hg.ne'⟩,rfl⟩

theorem reduced_class (hq : 0 < q) (a : ℕ) :
    ∃ g m r : ℕ, 0 < g ∧ g ≤ q ∧ 0 < m ∧ m ≤ q ∧ Nat.Coprime r m ∧
      q = g*m ∧ a = g*r := by
  let g := a.gcd q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ hq
  have he : g * (q/g) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  refine ⟨g,q/g,a/g,hg,Nat.le_of_dvd hq (Nat.gcd_dvd_right _ _),?_,
    Nat.div_le_self _ _,Nat.coprime_div_gcd_div_gcd hg,he.symm,
    (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm⟩
  by_contra! hz
  rw [Nat.eq_zero_of_le_zero hz,mul_zero] at he
  omega

end Chowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Periods
/-! # Summing over the possible periods and residues

The selected period and even the multiplier may depend arbitrarily on
the individual interval. All choices are dominated by a single finite
sum of absolute values of residue class sums. -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {K R : ℝ} {q : ℕ} {ψ : ℕ → ℂ} {f : ℕ → ℂ}

theorem periodic_sum (D : Finset ℕ) (f : ℕ → ℂ) (hq : 0 < q)
    (hψ : Function.Periodic ψ q) :
    (∑ n ∈ D, f n * ψ n) = ∑ a ∈ range q, residueSum D q a f * ψ a := by
  simp only [residueSum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := range q)]
  refine sum_congr rfl fun n _ => ?_
  have ha (a : ℕ) (h : a ∈ range q) : a ≡ n [MOD q] ↔ n % q = a := by
    rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp h),eq_comm]
  symm
  calc
    _ = ∑ a ∈ range q, if n % q = a then f n * ψ a else 0 := by
      refine sum_congr rfl fun a h => ?_
      simp only [ha _ h]
    _ = _ := by rw [sum_ite_eq, ite_eq_left (mem_range.mpr (Nat.mod_lt n hq)), hψ.map_mod_nat]

theorem periodic_sum_le (D : Finset ℕ) (f : ℕ → ℂ) (hq : 0 < q)
    (hψ : Function.Periodic ψ q) (hb : ∀ n, ‖ψ n‖ ≤ 1) :
    ‖∑ n ∈ D, f n * ψ n‖ ≤ ∑ a ∈ range q, ‖residueSum D q a f‖ := by
  rw [periodic_sum D f hq hψ]
  refine (norm_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hb a)

theorem aggregate_periods (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hclass : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ K → ∀ a : ℕ,
      ∑ i ∈ A, ‖residueSum (B i) q a f‖ ≤ R)
    (q : ι → ℕ) (ψ : ι → ℕ → ℂ)
    (hq : ∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K)
    (hψ : ∀ i ∈ A, Function.Periodic (ψ i) (q i))
    (hb : ∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ n ∈ B i, f n * ψ i n‖ ≤ R*K^2 := by
  let M := ⌊K⌋₊
  let J := Icc 1 M
  let F (i : ι) (q a : ℕ) := ‖residueSum (B i) q a f‖
  have hj (i : ι) (hi : i ∈ A) : q i ∈ J :=
    mem_Icc.mpr ⟨(hq i hi).1, Nat.le_floor (hq i hi).2⟩
  calc
    _ ≤ ∑ i ∈ A, ∑ r ∈ J, ∑ a ∈ range M, F i r a := by
      refine sum_le_sum fun i hi => ?_
      refine (periodic_sum_le _ _ (hq i hi).1 (hψ i hi) (hb i hi)).trans ?_
      have hn (r a : ℕ) : 0 ≤ F i r a := norm_nonneg _
      exact (sum_le_sum_of_subset_of_nonneg (range_mono (mem_Icc.mp (hj i hi)).2)
        (fun a _ _ => hn (q i) a)).trans (single_le_sum
          (fun r _ => sum_nonneg fun a _ => hn r a) (hj i hi))
    _ ≤ ∑ _r ∈ J, ∑ _a ∈ range M, R := by
      rw [sum_comm]
      refine sum_le_sum fun r hr => ?_
      rw [sum_comm]
      exact sum_le_sum fun a _ => hclass r (mem_Icc.mp hr).1
        ((Nat.cast_le.mpr (mem_Icc.mp hr).2).trans (Nat.floor_le hK)) a
    _ = R * (M:ℝ)^2 := by
      have hc : J.card = M := by rw [show J = Icc 1 M from rfl,Nat.card_Icc]; omega
      rw [sum_const,sum_const,hc,card_range,nsmul_eq_mul,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le hK) _) hR

end Chowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Marks
/-! # The effect of dividing by a small common divisor

The marks on the prime bands are unchanged. Both the Liouville factor
and the imaginary power change by unit scalars. -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators

namespace Chowla.PeriodicTwists
open Mellin Levels.Band

variable {S T : Finset ℕ} {g : ℕ} {K : ℝ}

def LargePrimes (S : Finset ℕ) (K : ℝ) : Prop :=
  ∀ p ∈ S, p.Prime ∧ K < p

theorem LargePrimes.coprime (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    {p : ℕ} (hp : p ∈ S) : Nat.Coprime p g := by
  obtain ⟨hprime,hgt⟩ := h p hp
  have hpg : g < p := by exact_mod_cast hg'.trans_lt hgt
  exact hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hg hpg)

theorem LargePrimes.mark_eq (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    (n : ℕ) : mark S (g*n) = mark S n := by
  unfold mark
  congr 1
  refine sum_congr rfl fun p hp => ?_
  simp only [(h.coprime hg hg' hp).dvd_mul_left]

theorem LargePrimes.nu_eq (h : LargePrimes S K) (hg : 0 < g) (hg' : (g:ℝ) ≤ K)
    (j n : ℕ) : ν S j (g*n) = ν S j n := by
  unfold ν Levels.Band.count
  congr 1
  refine sum_congr rfl fun v _ => ?_
  have hc : Nat.Coprime (∏ i, (v i : ℕ)) g :=
    Nat.Coprime.prod_left fun i _ => h.coprime hg hg' (v i).property
  simp only [hc.dvd_mul_left]

def wave (S T : Finset ℕ) (j : ℕ) (τ : ℝ) (n : ℕ) : ℂ :=
  tagged S T j n * (n:ℂ)^((τ:ℂ)*Complex.I)

private def factor (g : ℕ) (τ : ℝ) : ℂ := (L g:ℂ) * (g:ℂ)^((τ:ℂ)*Complex.I)

private theorem factor_norm (hg : 0 < g) (τ : ℝ) : ‖factor g τ‖ = 1 := by
  have hg' : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hu : |L g| = 1 := by simp [L,ArithmeticFunction.liouville_apply hg.ne',abs_pow]
  rw [factor,norm_mul,Complex.norm_real,Real.norm_eq_abs,hu,one_mul,
    ← Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos hg']
  simp

private theorem wave_mul (hS : LargePrimes S K) (hT : LargePrimes T K) (hg : 0 < g)
    (hg' : (g:ℝ) ≤ K) (j : ℕ) (τ : ℝ) (n : ℕ) :
    wave S T j τ (g*n) = factor g τ * wave S T j τ n := by
  have he : L (g*n) = L g * L n := by simp [L,ArithmeticFunction.liouville_apply_mul]
  have hp := Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg (α := ℝ) g)
    (Nat.cast_nonneg (α := ℝ) n) ((τ:ℂ)*Complex.I)
  simp only [Complex.ofReal_natCast] at hp
  simp only [wave, factor, tagged, he, hS.nu_eq hg hg', hT.mark_eq hg hg',
    Complex.ofReal_mul, Nat.cast_mul, hp]
  ring

theorem residue_wave_norm (hS : LargePrimes S K) (hT : LargePrimes T K) (hg : 0 < g)
    (hg' : (g:ℝ) ≤ K) (D : Finset ℕ) (m r j : ℕ) (τ : ℝ) :
    ‖residueSum D (g*m) (g*r) (wave S T j τ)‖ =
      ‖residueSum (scaled g D) m r (wave S T j τ)‖ := by
  rw [residue_scale D hg]
  have he : residueSum (scaled g D) m r (fun n => wave S T j τ (g*n)) =
      factor g τ * residueSum (scaled g D) m r (wave S T j τ) := by
    simp only [residueSum,mul_sum,mul_ite,mul_zero,wave_mul hS hT hg hg']
  rw [he,norm_mul,factor_norm hg,one_mul]

end Chowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Characters
/-! # Uniform bounds for a fixed reduced residue

Multiply by the number of characters before taking absolute values.
After summing over all blocks, orthogonality costs no factor of the
modulus or of the number of characters. -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ}
  {m r : ℕ} [NeZero m] {f : ℕ → ℂ} {R : ℝ}

theorem character_expansion (D : Finset ℕ) (hr : Nat.Coprime r m) (f : ℕ → ℂ) :
    (m.totient:ℂ) * residueSum D m r f =
      ∑ χ : DirichletCharacter ℂ m, χ (r:ZMod m)⁻¹ * ∑ n ∈ D, f n * χ n := by
  have hu := (ZMod.isUnit_iff_coprime r m).mpr hr
  unfold residueSum
  simp only [mul_sum]
  rw [sum_comm (t := D)]
  refine sum_congr rfl fun n _ => ?_
  calc
    _ = (if (r:ZMod m) = (n:ZMod m) then (m.totient:ℂ) else 0) * f n := by
      simp only [ZMod.natCast_eq_natCast_iff]
      split <;> simp
    _ = _ := by
      rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu, sum_mul]
      exact sum_congr rfl fun χ _ => by ring

theorem residue_norm_sum_le (hr : Nat.Coprime r m)
    (hχ : ∀ χ : DirichletCharacter ℂ m,
      ∑ i ∈ A, ‖∑ n ∈ B i, f n * χ n‖ ≤ R) :
    ∑ i ∈ A, ‖residueSum (B i) m r f‖ ≤ R := by
  have hφ : (0:ℝ) < m.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos m))
  have hc : Fintype.card (DirichletCharacter ℂ m) = m.totient := by
    rw [← Nat.card_eq_fintype_card]
    exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ m
  apply (mul_le_mul_iff_right₀ hφ).mp
  rw [mul_sum]
  calc
    _ ≤ ∑ i ∈ A, ∑ χ : DirichletCharacter ℂ m, ‖∑ n ∈ B i, f n * χ n‖ := by
      refine sum_le_sum fun i _ => ?_
      rw [← Complex.norm_natCast, ← norm_mul, character_expansion _ hr]
      refine (norm_sum_le _ _).trans (sum_le_sum fun χ _ => ?_)
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (χ.norm_le_one _)
    _ ≤ ∑ _χ : DirichletCharacter ℂ m, R := by
      rw [sum_comm]
      exact sum_le_sum fun χ _ => hχ χ
    _ = _ := by rw [sum_const,card_univ,hc,nsmul_eq_mul]

end Chowla.PeriodicTwists
end
end

-- Chowla.PeriodicTwists.Bound
/-! # Uniform periodic twists from the character estimate

Divide each residue class by its greatest common divisor with its
period. Orthogonality gives the same bound on each class. The only
loss is the sum over possible moduli and residues. -/

noncomputable section

noncomputable section
open Finset
open scoped BigOperators Classical

namespace Chowla.PeriodicTwists
open Mellin

variable {ι : Type*} {A : Finset ι} {B : ι → Finset ℕ} {S T : Finset ℕ} {j : ℕ}
  {X Q K E τ : ℝ}

theorem single_class_bound (hS : LargePrimes S K) (hT : LargePrimes T K)
    (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hW : Windows A B X)
    (hsize : A.card * Q^5 * K ≤ X)
    (hχ : ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ K → CharBound ι S T j (X/g) Q K τ E)
    (q : ℕ) (hq : 0 < q) (hq' : (q:ℝ) ≤ K) (a : ℕ) :
    ∑ i ∈ A, ‖residueSum (B i) q a (wave S T j τ)‖ ≤ X*E := by
  obtain ⟨g,m,r,hg,hgq,hm,hmq,hr,he,ha⟩ := reduced_class hq a
  have hg' : (g:ℝ) ≤ K := (Nat.cast_le.mpr hgq).trans hq'
  have hm' : (m:ℝ) ≤ K := (Nat.cast_le.mpr hmq).trans hq'
  have hp : (0:ℝ) < g := Nat.cast_pos.mpr hg
  have hcnt : (A.card:ℝ)*Q^5 ≤ X/g :=
    (le_div_iff₀ hp).mpr ((mul_le_mul_of_nonneg_left hg' (by positivity)).trans hsize)
  have hx : 0 ≤ X := (mul_nonneg (by positivity) (hp.le.trans hg')).trans hsize
  let : NeZero m := ⟨hm.ne'⟩
  simp only [he,ha,residue_wave_norm hS hT hg hg']
  refine (residue_norm_sum_le (R := X/g*E) hr ?_).trans ?_
  · intro χ
    have h := hχ g hg hg' A _ (scaled_windows hg hW) hcnt m hm' χ
    simpa only [wave, mul_right_comm (tagged S T j _) _ (χ _)] using h
  · exact mul_le_mul_of_nonneg_right (div_le_self hx (by exact_mod_cast hg)) hE

/-- The periodic multiplier may be selected separately on each window.
In particular this covers all choices of subintervals and periods made
after inspecting a given family of exponential sums. -/
theorem periodic_bound (hS : LargePrimes S K) (hT : LargePrimes T K)
    (hK : 1 ≤ K) (hQ : 0 ≤ Q) (hE : 0 ≤ E) (hW : Windows A B X)
    (hsize : A.card * Q^5 * K ≤ X)
    (hχ : ∀ g : ℕ, 1 ≤ g → (g:ℝ) ≤ K → CharBound ι S T j (X/g) Q K τ E)
    (q : ι → ℕ) (ψ : ι → ℕ → ℂ)
    (hq : ∀ i ∈ A, 0 < q i ∧ (q i : ℝ) ≤ K)
    (hψ : ∀ i ∈ A, Function.Periodic (ψ i) (q i))
    (hb : ∀ i ∈ A, ∀ n, ‖ψ i n‖ ≤ 1) :
    ∑ i ∈ A, ‖∑ n ∈ B i, tagged S T j n * ψ i n * (n:ℂ)^((τ:ℂ)*Complex.I)‖ ≤
      X*E*K^2 := by
  have hk := zero_le_one.trans hK
  have hx : 0 ≤ X := (show 0 ≤ (A.card:ℝ) * Q^5 * K by positivity).trans hsize
  have h := aggregate_periods hk (mul_nonneg hx hE)
    (single_class_bound hS hT hQ hE hW hsize hχ) q ψ hq hψ hb
  simpa only [wave,mul_right_comm (tagged S T j _) _ (ψ _ _)] using h

end Chowla.PeriodicTwists
end
end
