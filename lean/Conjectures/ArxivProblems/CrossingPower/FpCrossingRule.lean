import Conjectures.ArxivProblems.CrossingPower.Defs
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorRateNoFork

/-!
# Stage 1: Word Normal Form & Local-Kernel Extraction (`FpWordTerm`)

Proves:
1. `word_normal_form`: Any word `x ∈ Words A w` over `A ⊆ Packets (FpSquare.stock (ZMod p))`
   is a restriction of `(side₁)^u * (side₂)^v` with `u + v = w`.
2. `term_of_res`: Any restriction of `(side₁)^u * (side₂)^v` onto the canonical target layout
   for `(FpSquare.cross (ZMod p))^w` (with an arbitrary scalar `c : ZMod p`) is represented
   modulo `p` by a `Diagonal.Crossing.Term w` with `e = 0` and entries lifted via `ZMod.val`.
-/

noncomputable section

open scoped BigOperators Classical Pointwise
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice

namespace CharPTensorPrice

section WordNormalForm

private lemma mem_stock_pow {K : Type} [Field K] {w : ℕ} {y : Obj K (Fin 4)}
    (hy : y ∈ (FpSquare.stock K) ^ w) :
    ∃ u v : ℕ, u + v = w ∧ y = (FpSquare.side₁ K) ^ u * (FpSquare.side₂ K) ^ v := by
  induction w generalizing y with
  | zero =>
    rw [pow_zero, Set.mem_one] at hy
    exact ⟨0, 0, rfl, by simp [hy]⟩
  | succ w ih =>
    rw [pow_succ] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨u, v, huv, rfl⟩ := ih ha
    rcases hb with rfl | hb
    · refine ⟨u + 1, v, by omega, ?_⟩
      dsimp only
      rw [pow_succ, mul_right_comm]
    · obtain rfl : b = FpSquare.side₂ K := hb
      refine ⟨u, v + 1, by omega, ?_⟩
      dsimp only
      rw [pow_succ, mul_assoc]

theorem word_normal_form {p : ℕ} [Fact p.Prime] {A : Alpha (ZMod p) (Fin 4)}
    (hA : A ⊆ Packets (FpSquare.stock (ZMod p)))
    {w : ℕ} {x : Obj (ZMod p) (Fin 4)} (hx : x ∈ Words A w) :
    ∃ u v : ℕ, u + v = w ∧
      ((FpSquare.side₁ (ZMod p)) ^ u * (FpSquare.side₂ (ZMod p)) ^ v).Res x := by
  obtain ⟨y, hy, hres⟩ := goods_of_word (words_mono hA hx)
  obtain ⟨u, v, huv, rfl⟩ := mem_stock_pow hy
  exact ⟨u, v, huv, hres⟩

end WordNormalForm

section CanonicalLayouts

open Diagonal.Crossing

def labelEquiv (n : ℕ) : (Fin n → Fin 2) ≃ Label n :=
  Fintype.equivOfCardEq (by simp [Label])

lemma bridge_pow_eq (K : Type) [Field K] (a b : Fin 4) (n : ℕ) :
    (FpSquare.bridge K a b) ^ n = (Raw.edge K a b (Label n)).obj := by
  unfold FpSquare.bridge
  rw [Raw.edge_pow, Raw.edge_equiv K a b (labelEquiv n)]

abbrev CrossX (w : ℕ) := (Label w × Label w) × (Label w × Label w)

abbrev SrcX (u v : ℕ) :=
  ((Label u × Label u) × (Label u × Label u)) ×
  ((Label v × Label v) × (Label v × Label v))

abbrev crossRaw (K : Type) [Field K] (w : ℕ) : Raw K (Fin 4) :=
  (Raw.edge K 0 2 (Label w)).prod (Raw.edge K 1 3 (Label w))

lemma crossRaw_obj (K : Type) [Field K] (w : ℕ) :
    (crossRaw K w).obj = (FpSquare.cross K) ^ w := by
  unfold crossRaw FpSquare.cross
  rw [Raw.prod_obj, Raw.prod_obj, mul_pow, ← bridge_pow_eq, ← bridge_pow_eq]

lemma crossRaw_val (K : Type) [Field K] (w : ℕ) (x₁ x₂ x₃ x₄ : Label w) :
    (crossRaw K w).val ((x₁, x₃), (x₂, x₄)) =
      if x₁ = x₃ ∧ x₂ = x₄ then 1 else 0 := by
  change wire (Label w) K (x₁, x₃) * wire (Label w) K (x₂, x₄) = _
  unfold wire
  split_ifs <;> simp_all

abbrev srcRaw (K : Type) [Field K] (u v : ℕ) : Raw K (Fin 4) :=
  ((Raw.edge K 0 1 (Label u)).prod (Raw.edge K 2 3 (Label u))).prod
    ((Raw.edge K 0 3 (Label v)).prod (Raw.edge K 2 1 (Label v)))

lemma srcRaw_obj (K : Type) [Field K] (u v : ℕ) :
    (srcRaw K u v).obj = (FpSquare.side₁ K) ^ u * (FpSquare.side₂ K) ^ v := by
  unfold srcRaw FpSquare.side₁ FpSquare.side₂
  simp only [Raw.prod_obj, mul_pow, bridge_pow_eq]

def srcDiag {u v : ℕ} (i j : Label u) (a b : Label v) : SrcX u v :=
  (((i, i), (j, j)), ((b, b), (a, a)))

def crossSame {w : ℕ} (z : Label w) : CrossX w :=
  ((z, z), (z, z))

def labelZero (n : ℕ) : Label n :=
  ⟨0, pow_pos (by decide) n⟩

private lemma sum_wire_mul {X K : Type} [Fintype X] [Semiring K] (f : X × X → K) :
    ∑ p : X × X, wire X K p * f p = ∑ x : X, f (x, x) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [wire]

lemma src_val_sum {K : Type} [Field K] {u v : ℕ} (g : (srcRaw K u v).X → K) :
    ∑ y : (srcRaw K u v).X, (srcRaw K u v).val y * g y =
      ∑ i : Label u, ∑ j : Label u, ∑ a : Label v, ∑ b : Label v, g (srcDiag i j a b) := by
  change ∑ y : SrcX u v,
      (wire (Label u) K y.1.1 * wire (Label u) K y.1.2 *
        (wire (Label v) K y.2.1 * wire (Label v) K y.2.2)) * g y = _
  have h2 : ∀ p1 : (Label u × Label u) × (Label u × Label u),
      ∑ p2 : (Label v × Label v) × (Label v × Label v),
        wire (Label v) K p2.1 * (wire (Label v) K p2.2 * g (p1, p2)) =
        ∑ b : Label v, ∑ a : Label v, g (p1, ((b, b), (a, a))) := by
    intro p1
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    rw [sum_wire_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact sum_wire_mul (fun q => g (p1, ((b, b), q)))
  rw [Fintype.sum_prod_type]
  simp_rw [mul_assoc, ← Finset.mul_sum, h2]
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [sum_wire_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sum_wire_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  rfl

private lemma rel_site0 {K : Type} [Field K] (u v w : ℕ)
    (i j : Label u) (a b : Label v) (x₁ x₂ x₃ x₄ : Label w) :
    ((srcRaw K u v).lay.prod (crossRaw K w).lay).rel 0
      (srcDiag i j a b, ((x₁, x₃), (x₂, x₄)))
      (srcDiag i (labelZero u) (labelZero v) b, crossSame x₁) := by
  simp [srcRaw, crossRaw, srcDiag, crossSame, Layout.wire]

private lemma rel_site1 {K : Type} [Field K] (u v w : ℕ)
    (i j : Label u) (a b : Label v) (x₁ x₂ x₃ x₄ : Label w) :
    ((srcRaw K u v).lay.prod (crossRaw K w).lay).rel 1
      (srcDiag i j a b, ((x₁, x₃), (x₂, x₄)))
      (srcDiag i (labelZero u) a (labelZero v), crossSame x₂) := by
  simp [srcRaw, crossRaw, srcDiag, crossSame, Layout.wire]

private lemma rel_site2 {K : Type} [Field K] (u v w : ℕ)
    (i j : Label u) (a b : Label v) (x₁ x₂ x₃ x₄ : Label w) :
    ((srcRaw K u v).lay.prod (crossRaw K w).lay).rel 2
      (srcDiag i j a b, ((x₁, x₃), (x₂, x₄)))
      (srcDiag (labelZero u) j a (labelZero v), crossSame x₃) := by
  simp [srcRaw, crossRaw, srcDiag, crossSame, Layout.wire]

private lemma rel_site3 {K : Type} [Field K] (u v w : ℕ)
    (i j : Label u) (a b : Label v) (x₁ x₂ x₃ x₄ : Label w) :
    ((srcRaw K u v).lay.prod (crossRaw K w).lay).rel 3
      (srcDiag i j a b, ((x₁, x₃), (x₂, x₄)))
      (srcDiag (labelZero u) j (labelZero v) b, crossSame x₄) := by
  simp [srcRaw, crossRaw, srcDiag, crossSame, Layout.wire]

end CanonicalLayouts

section TermExtraction

open Diagonal.Crossing

private lemma abs_val_lt {p : ℕ} [Fact p.Prime] (z : ZMod p) : |(z.val : ℤ)| < p := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  rw [abs_of_nonneg (Int.natCast_nonneg _)]
  exact_mod_cast ZMod.val_lt z

private lemma intCast_val {p : ℕ} [Fact p.Prime] (z : ZMod p) : ((z.val : ℤ) : ZMod p) = z := by
  simp

theorem term_of_res {p : ℕ} [Fact p.Prime] {u v w : ℕ} (huv : u + v = w)
    (c : ZMod p) (g : (crossRaw (ZMod p) w).X → ZMod p)
    (hres : ((FpSquare.side₁ (ZMod p)) ^ u * (FpSquare.side₂ (ZMod p)) ^ v).Res
      (Raw.of (crossRaw (ZMod p) w).lay g).obj) :
    ∃ t : Term w,
      t.e = 0 ∧
      (∀ x a b, |t.t₁ x a b| < p) ∧
      (∀ x a b, |t.t₂ x a b| < p) ∧
      (∀ x a b, |t.t₃ x a b| < p) ∧
      (∀ x a b, |t.t₄ x a b| < p) ∧
      ∀ x₁ x₂ x₃ x₄,
        ((t.contract x₁ x₂ x₃ x₄ : ℤ) : ZMod p) = c * g ((x₁, x₃), (x₂, x₄)) := by
  rw [← srcRaw_obj (ZMod p) u v, Obj.res_obj, Layout.res_iff] at hres
  obtain ⟨k, hk_pure, hk_eq⟩ := hres
  obtain ⟨f, hf_at, hk_prod⟩ := hk_pure.factor_all
  let t₁ : Table w u v := fun x i b => ((c * f 0 (srcDiag i (labelZero u) (labelZero v) b, crossSame x)).val : ℤ)
  let t₂ : Table w u v := fun x i a => ((f 1 (srcDiag i (labelZero u) a (labelZero v), crossSame x)).val : ℤ)
  let t₃ : Table w u v := fun x j a => ((f 2 (srcDiag (labelZero u) j a (labelZero v), crossSame x)).val : ℤ)
  let t₄ : Table w u v := fun x j b => ((f 3 (srcDiag (labelZero u) j (labelZero v) b, crossSame x)).val : ℤ)
  refine ⟨⟨u, v, huv.le, t₁, t₂, t₃, t₄, 0⟩, rfl,
    (fun _ _ _ => abs_val_lt _), (fun _ _ _ => abs_val_lt _),
    (fun _ _ _ => abs_val_lt _), (fun _ _ _ => abs_val_lt _), ?_⟩
  intro x₁ x₂ x₃ x₄
  change _ = c * (Raw.of (crossRaw (ZMod p) w).lay g).val ((x₁, x₃), (x₂, x₄))
  rw [hk_eq, src_val_sum]
  simp only [Term.contract, Int.cast_sum, Int.cast_mul, t₁, t₂, t₃, t₄, intCast_val,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hk_prod, Fin.prod_univ_four]
  have e0 : f 0 (srcDiag i (labelZero u) (labelZero v) b, crossSame x₁) =
      f 0 (srcDiag i j a b, ((x₁, x₃), (x₂, x₄))) :=
    (hf_at 0 _ _ (rel_site0 u v w i j a b x₁ x₂ x₃ x₄)).symm
  have e1 : f 1 (srcDiag i (labelZero u) a (labelZero v), crossSame x₂) =
      f 1 (srcDiag i j a b, ((x₁, x₃), (x₂, x₄))) :=
    (hf_at 1 _ _ (rel_site1 u v w i j a b x₁ x₂ x₃ x₄)).symm
  have e2 : f 2 (srcDiag (labelZero u) j a (labelZero v), crossSame x₃) =
      f 2 (srcDiag i j a b, ((x₁, x₃), (x₂, x₄))) :=
    (hf_at 2 _ _ (rel_site2 u v w i j a b x₁ x₂ x₃ x₄)).symm
  have e3 : f 3 (srcDiag (labelZero u) j (labelZero v) b, crossSame x₄) =
      f 3 (srcDiag i j a b, ((x₁, x₃), (x₂, x₄))) :=
    (hf_at 3 _ _ (rel_site3 u v w i j a b x₁ x₂ x₃ x₄)).symm
  rw [e0, e1, e2, e3]
  ring

end TermExtraction

end CharPTensorPrice

/-!
# Stage 1: Exact Mod-p Crossing Rule (`FpCrossingRule`)

Combines `FpSquare.buy`, `shortEntry`, `PowerComparison.span`, `FpWordTerm`, and
the natural-division exponent bound to prove `CharPTensorPrice.crossing_of_no_nonTree_proved`
completely.
-/


open scoped BigOperators Classical Pointwise
open Filter
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.Transcendence.Schanuel.TensorPrice
open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

namespace CharPTensorPrice

private lemma rpow_half_div_le {D w : ℕ} (hD : 0 < D) (hw : 2 * D ≤ w) :
    (2 : ℝ) ^ (((1 : ℝ) / (2 * D)) * w) ≤ ((2 ^ (w / D) : ℕ) : ℝ) := by
  have h1 : 1 ≤ w / D := Nat.div_pos (by omega) hD
  have hnat : w ≤ 2 * D * (w / D) := by
    have hdiv := Nat.div_add_mod w D
    have hmod : w % D ≤ D := (Nat.mod_lt w hD).le
    calc
      w = D * (w / D) + w % D := hdiv.symm
      _ ≤ D * (w / D) + D := Nat.add_le_add_left hmod _
      _ = D * (w / D + 1) := by ring
      _ ≤ D * (2 * (w / D)) := Nat.mul_le_mul_left D (by omega)
      _ = 2 * D * (w / D) := by ring
  have hreal : ((1 : ℝ) / (2 * D)) * w ≤ ((w / D : ℕ) : ℝ) := by
    have hDpos : (0 : ℝ) < 2 * (D : ℝ) := by positivity
    rw [one_div, inv_mul_le_iff₀ hDpos]
    exact_mod_cast hnat
  calc
    (2 : ℝ) ^ (((1 : ℝ) / (2 * D)) * w) ≤ (2 : ℝ) ^ ((w / D : ℕ) : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hreal
    _ = ((2 ^ (w / D) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      norm_cast

theorem crossing_of_no_nonTree_proved {p : ℕ} [Fact p.Prime]
    (h : ∀ q : Price (ZMod p) (Fin 4), ¬ WireGeometry.NonTree q.d) :
    FpCrossingRule p := by
  have hb := FpSquare.buy (ZMod p) h
  intro D hD
  have hε : (0 : ℝ) < 1 / (2 * (D : ℝ)) := by positivity
  obtain ⟨A, -, hAsub, hdual⟩ := hb 0 (1 / (2 * D)) hε
  filter_upwards [hdual, eventually_ge_atTop (2 * D)] with w hdw hw
  obtain ⟨W, hWcard, hWmem, hWann⟩ :=
    hdw _ (crossRaw (ZMod p) w).lay (crossRaw (ZMod p) w).val (crossRaw_obj (ZMod p) w)
  obtain ⟨c_coeff, hc_eq⟩ := PowerComparison.span
    (fun g : W => g.1) (crossRaw (ZMod p) w).val
    (fun f hf => hWann f (fun x => shortEntry _ (f x)) (fun g hg => hf ⟨g, hg⟩))
  have hterm_exists : ∀ g : W, ∃ t : Diagonal.Crossing.Term w,
      t.e = 0 ∧
      (∀ x a b, |t.t₁ x a b| < p) ∧
      (∀ x a b, |t.t₂ x a b| < p) ∧
      (∀ x a b, |t.t₃ x a b| < p) ∧
      (∀ x a b, |t.t₄ x a b| < p) ∧
      ∀ x₁ x₂ x₃ x₄,
        ((t.contract x₁ x₂ x₃ x₄ : ℤ) : ZMod p) = c_coeff g * g.1 ((x₁, x₃), (x₂, x₄)) := by
    intro g
    obtain ⟨u, v, huv, hres⟩ := word_normal_form hAsub (hWmem g.1 g.2)
    exact term_of_res huv (c_coeff g) g.1 hres
  choose term hterm using hterm_exists
  let e : Fin W.card ≃ W := (Fintype.equivFinOfCardEq (Fintype.card_coe W)).symm
  refine ⟨W.card, fun i => term (e i), ?_, fun i => (hterm (e i)).1,
    fun i => (hterm (e i)).2.1, fun i => (hterm (e i)).2.2.1,
    fun i => (hterm (e i)).2.2.2.1, fun i => (hterm (e i)).2.2.2.2.1, ?_⟩
  · exact Nat.cast_le.mp (hWcard.trans (rpow_half_div_le hD hw))
  · intro x₁ x₂ x₃ x₄
    rw [← crossRaw_val (ZMod p) w x₁ x₂ x₃ x₄, ← hc_eq, Finset.sum_apply,
      e.sum_comp (fun g : W => ((term g).contract x₁ x₂ x₃ x₄ : ZMod p))]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    exact ((hterm g).2.2.2.2.2 x₁ x₂ x₃ x₄).symm

end CharPTensorPrice
