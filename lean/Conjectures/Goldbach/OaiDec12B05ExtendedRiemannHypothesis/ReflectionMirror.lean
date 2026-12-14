import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Analysis.Subadditive
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.AngularRadial
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.PressurePL
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.TensorRateNoFork

/-
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Adapted from OpenAI/math at 0a7d702ba75db81ba09de7600adeefcd637588c1.
Changes: grouped the sources listed below, ported to 4.36.0, and used
explicit proof terms and ordinary mathematical definitions.
-/

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/FrobRead/Cover.lean -/
section

/- # Frobenius coverage

The coverage condition needed for the Frobenius read extraction (`r:frobread`). -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open scoped InnerProductSpace

/- Every momentum beyond a cutoff, after contraction by some power of
the prime, belongs to the region where a read at profile `f` suffices for
an output at site `v`. -/
def FrobCover (q : ℕ) (f : Plane → ℝ) (v : Plane) (A : ℝ) : Prop :=
  ∀ P, A < ⟪v, P⟫_ℝ →
    ∃ n : ℕ, ⟪v, ((q : ℝ) ^ n)⁻¹ • P⟫_ℝ ≤ f (((q : ℝ) ^ n)⁻¹ • P)

lemma FrobCover.mono {q : ℕ} {f g : Plane → ℝ} {v : Plane} {A : ℝ}
    (h : FrobCover q f v A) (hfg : ∀ P, f P ≤ g P) :
    FrobCover q g v A := by
  intro P hP
  obtain ⟨n, hn⟩ := h P hP
  exact ⟨n, hn.trans (hfg _)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/FrobRead/Extraction.lean -/
section

/- # Extracting a basis leg via a tap

Bose to ordinary label-copy extraction by finite interpolation, via a sector kernel.
Used for `r:frobread`. -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Finset Graded

/- Vandermonde inversion, indexed over `ℕ` with explicit finite range for sector kernels.
Compare `OAI.NumberTheory.Transcendence.Shared.Grid.Vandermonde` for the matrix formulation. -/
private lemma vander (k : Type) [Field k] [Finite k] [DecidableEq k] :
    ∃ L : k → ℕ → k, (∀ j n, L j n ≠ 0 → n < Nat.card k) ∧
      ∀ j x, (∑ n ∈ range (Nat.card k), L j n * x ^ n) = if x = j then 1 else 0 := by
  let := Fintype.ofFinite k
  let p (j : k) := Lagrange.basis univ id j
  have hb (j : k) : (p j).natDegree < Nat.card k := by
    unfold p
    rw [Lagrange.natDegree_basis Function.injective_id.injOn (mem_univ j), card_univ,
      Nat.card_eq_fintype_card]
    exact Nat.sub_lt Fintype.card_pos Nat.zero_lt_one
  refine ⟨fun j => (p j).coeff, fun j n h =>
    (Polynomial.le_natDegree_of_ne_zero h).trans_lt (hb j), ?_⟩
  intro j x
  rw [← Polynomial.eval_eq_sum_range' (hb j)]
  split
  · subst x
    exact Lagrange.eval_basis_self Function.injective_id.injOn (mem_univ j)
  · exact Lagrange.eval_basis_of_ne (v := id) (Ne.symm ‹_›) (mem_univ x)

/- Sector-kernel form of extraction. The source carries an extra degree leg
with amplitudes `z^n`; the target instead has `z` as a basis label. -/
private lemma extract_graded [Graded.Law] {k : Type} [Field k] [Finite k]
    {K : Type} [Field K] (P : Pricing k K)
    {L X I Y J : Type} [Finite L] [Finite X] [Finite I] [Finite Y] [Finite J]
    (a : Graded K L X I) (b : Graded K L Y J)
    (z : L → k) (v : Plane)
    (r : Deg X I ≃ Deg Y J × ℕ)
    (hl : b.label = a.label ⊔ View.copy v z)
    (hd : (b.degreeView.prod (View.atom v ℕ)).comap r ≤ a.degreeView)
    (hc : ∀ l d, a.coeff l d = b.coeff l (r d).1 * P.map (z l) ^ (r d).2)
    {η : ℝ} (hs : ∀ d, (r d).2 < Nat.card k → b.score (r d).1 ≤ a.score d + η) :
    b.pressure P.price ≤ a.pressure P.price + η := by
  classical
  obtain ⟨w, hw, hw_eval⟩ := vander k
  let U (d : Deg X I) e j := if (r d).1 = e then w j (r d).2 else 0
  have hn (d e j) (h0 : P.map (U d e j) ≠ 0) : (r d).1 = e ∧ (r d).2 < Nat.card k := by
    have h : U d e j ≠ 0 := by intro hh; apply h0; rw [hh, map_zero]
    rcases eq_or_ne (r d).1 e with h' | h'
    · dsimp only [U] at h
      rw [ite_eq_left h'] at h
      exact ⟨h', hw _ _ h⟩
    · exact (h (ite_eq_right h')).elim
  let ext (e : Deg Y J) (n : ℕ) := r.symm (e, n)
  have hinj (e) : Function.Injective (ext e) :=
    fun _ _ h => congrArg Prod.snd (r.symm.injective h)
  have hf (l e j) :
      Function.support (fun d => a.coeff l d * P.map (U d e j)) ⊆
        (range (Nat.card k)).image (ext e) := by
    intro d h
    obtain ⟨rfl, hlt⟩ := hn d e j (right_ne_zero_of_mul h)
    exact mem_image.mpr ⟨_, mem_range.mpr hlt, r.symm_apply_apply d⟩
  -- The local transform.
  refine (Graded.Law.press P.price).kernel_copy a b P.map P.integral
    id a.label.center (fun _ _ _ h => h) v z ?_ (fun _ => U) ?_
    (fun l e j => (finite_toSet _).subset (hf l e j)) ?_ ?_
  · rw [hl]
    intro _ _ _ h
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  · -- The copy/kernel index and the extra tap degree both live at `v`.
    let W := a.label.center.prod
      (a.degreeView.prod (b.degreeView.prod (View.atom v k)))
    have hp : W.Pure (fun x => if (r x.2.1).1 = x.2.2.1 then (1 : k) else 0) :=
      View.pure_eq b.degreeView_separates
        (fun _ _ _ h => (hd h.2.1).1) (fun _ _ _ h => h.2.2.1)
    have hh : W.Has v (fun x => w x.2.2.2 (r x.2.1).2) :=
      fun _ _ h => congrArg₂ w (h.2.2.2 rfl) ((hd h.2.1).2 rfl)
    refine (hp.mul hh.pure).congr fun x => ?_
    simp only [U, ite_mul, one_mul, zero_mul]
  · intro l e j
    symm
    rw [finsum_eq_single _ (⟨l, rfl⟩ : {l' // id l' = l})
      (fun x hx => (hx (Subtype.ext x.property)).elim)]
    calc
      ∑ᶠ d, a.coeff l d * P.map (U d e j)
          = b.coeff l e * P.map (∑ n ∈ range (Nat.card k), w j n * z l ^ n) := by
        rw [finsum_eq_sum_of_support_subset _ (hf l e j), sum_image (hinj e).injOn,
          map_sum, mul_sum]
        refine sum_congr rfl fun n _ => ?_
        have he : r (ext e n) = (e, n) := r.apply_symm_apply _
        dsimp only [U]
        rw [hc, he, ite_eq_left rfl, mul_assoc, map_mul, map_pow,
          mul_comm _ (P.map (w j n))]
      _ = _ := by rw [hw_eval]; split <;> simp
  · intro l d e j h
    obtain ⟨rfl, hlt⟩ := hn d e j (right_ne_zero_of_mul h)
    exact hs d hlt

variable {k K L X : Type} [Field K]

private lemma coeff_addTap_C (T : Bose K L X) (a : Pair) (z : L → K)
    (t : ℝ) (w : BoseWeight K L X)
    (l : L) (d : Deg X T.I) (n : ℕ) :
    ((T.addTap a (Signal.C z)).graded t w).coeff l (splitTap.symm (d, n)) =
      (T.graded t w).coeff l d * z l ^ n := by
  change MvPowerSeries.coeff d.1
      (w l * (↑((T.addTap a (Signal.C z)).powers
        (d.2.sumElim (Finsupp.single () n)) l) : MvPowerSeries X K)) = _
  rw [powers_addTap, Pi.mul_apply, Pi.pow_apply, Signal.C_apply, ← map_pow,
    MvPolynomial.coe_mul, MvPolynomial.coe_C, ← mul_assoc, MvPowerSeries.coeff_mul_C]
  rfl

variable [Graded.Law] [Field k] [Finite k] [Finite L] [Finite X]

/- Extract a finite basis label at site `v` via a tap there. The error
comes solely from using a negative intercept on this tap. -/
lemma press_copy_le_tap (T : Bose k L X) (P : Pricing k K)
    {t : ℝ} (ht : 0 < t) (w : BoseWeight K L X)
    (z : L → k) (v : Plane) {A : ℝ} (hA : 0 ≤ A) :
    (T.setLabel (T.label ⊔ View.copy v z)).press P t w ≤
      (T.addTap ⟨v, -A⟩ (Signal.C z)).press P t w +
        (A * Nat.card k / t : ℝ) := by
  let pressure (U : Bose K L X) := (U.graded t w).pressure P.price
  change pressure ((T.setLabel (T.label ⊔ View.copy v z)).map P.map) ≤
    pressure ((T.addTap ⟨v, -A⟩ (Signal.C z)).map P.map) + _
  rw [map_addTap, Signal.map_C]
  let r : Deg X (T.I ⊕ Unit) ≃ Deg X T.I × ℕ := splitTap.toEquiv
  refine extract_graded P _ _ z v r rfl ?_ ?_ ?_
  · intro s _ _ h
    exact ⟨⟨h.1, fun i => h.2 (.inl i)⟩, h.2 (.inr ())⟩
  · intro l d
    obtain ⟨⟨e, n⟩, rfl⟩ := r.symm.surjective d
    rw [Equiv.apply_symm_apply]
    exact coeff_addTap_C (T.map P.map) _ _ _ _ _ e n
  · intro d
    obtain ⟨⟨e, n⟩, rfl⟩ := r.symm.surjective d
    rw [Equiv.apply_symm_apply]
    intro hn
    change (T.map P.map).score t e ≤
      ((T.map P.map).addTap ⟨v, -A⟩ (Signal.C (P.map ∘ z))).score t
        (splitTap.symm (e, n)) + _
    erw [score_addTap, add_assoc, le_add_iff_nonneg_right]
    change 0 ≤ n * -A / t + _
    rw [mul_neg, neg_div, add_comm, ← sub_eq_add_neg, sub_nonneg, mul_comm (n : ℝ)]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hn.le) hA) ht.le

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Basic.lean -/
section

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

/- A slope fan with `n` bounded intervals, two tails, and one back half. -/
structure Fan (n : ℕ) where
  /- denominator -/
  x : Plane
  /- numerator -/
  y : Plane
  x_ne_zero : x ≠ 0
  diff_ne (r : ℝ) : y - r • x ≠ 0
  cut : Fin (n+1) → ℝ
  mono : Monotone cut

namespace Fan
variable {n : ℕ} (f : Fan n)

/- Bin indices. -/
inductive Bin (n : ℕ) where
  | back | low | mid (i : Fin n) | high
  deriving DecidableEq, Inhabited

namespace Bin

/- Rank. `0` is back, `1` is low, `n+2` is high. -/
def rank : Bin n → ℕ
  | back => 0
  | low => 1
  | mid i => i.val + 2
  | high => n + 2

lemma rank_lt (i : Bin n) : i.rank < n + 3 := by
  cases i <;> simp [rank]

lemma rank_injective : Function.Injective (Bin.rank (n := n)) := by
  intro i j
  cases i <;> cases j <;> simp [rank] <;> omega

lemma exists_rank (k : ℕ) (hk : k < n + 3) :
    ∃ i : Bin n, i.rank = k := by
  match k with
  | 0 => exact ⟨.back, rfl⟩
  | 1 => exact ⟨.low, rfl⟩
  | k + 2 =>
    by_cases h : k < n
    · exact ⟨.mid ⟨k,h⟩, rfl⟩
    · exact ⟨.high, by rw [rank]; omega⟩

/- Ordering bins by rank. -/
def equiv : Bin n ≃ Fin (n+3) :=
  Equiv.ofBijective (fun i => ⟨i.rank, i.rank_lt⟩) (by
    constructor
    · intro _ _ e; exact rank_injective (congrArg Fin.val e)
    · rintro ⟨k,hk⟩; obtain ⟨i,rfl⟩ := exists_rank k hk; exact ⟨i,rfl⟩)

instance : Fintype (Bin n) := Fintype.ofEquiv _ equiv.symm

@[simp]
theorem card : Fintype.card (Bin n) = n+3 := by
  rw [Fintype.card_congr equiv, Fintype.card_fin]

end Bin

/- The open sectors. -/
def inside : Bin n → Set Plane
  | .back => {P | ⟪f.x, P⟫ < 0}
  | .low => {P | 0 < ⟪f.x, P⟫ ∧ ⟪f.y, P⟫ < f.cut 0 * ⟪f.x, P⟫}
  | .mid i => {P | 0 < ⟪f.x, P⟫ ∧ f.cut i.castSucc * ⟪f.x, P⟫ < ⟪f.y, P⟫ ∧
                     ⟪f.y, P⟫ < f.cut i.succ * ⟪f.x, P⟫}
  | .high => {P | 0 < ⟪f.x, P⟫ ∧ f.cut (Fin.last _) * ⟪f.x, P⟫ < ⟪f.y, P⟫}

/- The closed sectors. -/
def cover : Bin n → Set Plane
  | .back => {P | ⟪f.x, P⟫ ≤ 0}
  | .low => {P | 0 ≤ ⟪f.x, P⟫ ∧ ⟪f.y, P⟫ ≤ f.cut 0 * ⟪f.x, P⟫}
  | .mid i => {P | 0 ≤ ⟪f.x, P⟫ ∧ f.cut i.castSucc * ⟪f.x, P⟫ ≤ ⟪f.y, P⟫ ∧
                     ⟪f.y, P⟫ ≤ f.cut i.succ * ⟪f.x, P⟫}
  | .high => {P | 0 ≤ ⟪f.x, P⟫ ∧ f.cut (Fin.last _) * ⟪f.x, P⟫ ≤ ⟪f.y, P⟫}

end Fan
end OAI.NumberTheory.ExtendedRiemannHypothesis

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Fan/Tree.lean -/
section

/- # Half-space decision trees

Sectors, their sides, and a logarithmic-depth binary search tree that sorts
points into bins. Branches may be taken on the boundaries arbitrarily. -/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

variable {n : ℕ} (f : Fan n)

/- Normal at the `j`-th cut, facing higher slopes. -/
def normal (j : Fin (n + 1)) : Plane :=
  f.y - f.cut j • f.x

lemma normal_ne_zero (j : Fin (n + 1)) : f.normal j ≠ 0 :=
  f.diff_ne _

/- Inner normals defining the sectors. -/
def sides : Bin n → Finset Plane
  | .back => {-f.x}
  | .low => {f.x, -f.normal 0}
  | .mid i => {f.x, f.normal i.castSucc, -f.normal i.succ}
  | .high => {f.x, f.normal (Fin.last _)}

lemma side_ne_zero {i : Bin n} {v : Plane} (hv : v ∈ f.sides i) : v ≠ 0 := by
  intro h
  subst v
  cases i <;> simp [sides, eq_comm (a := (0 : Plane)), f.x_ne_zero, normal_ne_zero] at hv

lemma card_sides (i : Bin n) : (f.sides i).card ≤ 3 := by
  have h (a b : Plane) : ({a, b} : Finset Plane).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  cases i
  · simp [sides]
  · exact (h ..).trans (by decide)
  · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ (h ..))
  · exact (h ..).trans (by decide)

lemma mem_inside_iff {i : Bin n} {P : Plane} :
    P ∈ f.inside i ↔ ∀ v ∈ f.sides i, 0 < ⟪v, P⟫ := by
  cases i <;>
    simp [inside, sides, normal, inner_sub_left, real_inner_smul_left]

lemma mem_cover_iff {i : Bin n} {P : Plane} :
    P ∈ f.cover i ↔ ∀ v ∈ f.sides i, 0 ≤ ⟪v, P⟫ := by
  cases i <;>
    simp [cover, sides, normal, inner_sub_left, real_inner_smul_left]

lemma inside_subset_cover (i : Bin n) : f.inside i ⊆ f.cover i :=
  fun _ hi => f.mem_cover_iff.mpr fun v hv => (f.mem_inside_iff.mp hi v hv).le

/- Binary search certificate: within `d` further decisions, the known
half-planes with inner normals `path` can be enlarged to include all sides
of some bin. -/
inductive Search (f : Fan n) : Finset Plane → ℕ → Prop where
  | leaf {path d} (i : Bin n) (h : f.sides i ⊆ path) : Search f path d
  | branch {path d} (v : Plane) (v0 : v ≠ 0)
      (plus : Search f (insert v path) d)
      (minus : Search f (insert (-v) path) d) :
      Search f path (d + 1)

-- In the front half, number the bins from 0 (low) to n+1 (high).
-- Keep an inclusive interval [a,b] and the two endpoint bounds (when
-- present). These suffice even when cuts coincide.
private lemma front_leaf {d a : ℕ} (ha : a ≤ n + 1) (path : Finset Plane)
    (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n + 1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n + 1), a = j.val → -f.normal j ∈ path) :
    f.Search path d := by
  match a with
  | 0 =>
    apply Search.leaf .low
    simpa [sides, Finset.insert_subset_iff, hx] using hi 0 rfl
  | a + 1 =>
    obtain ha | rfl := lt_or_eq_of_le (Nat.le_of_succ_le_succ ha)
    · let i : Fin n := ⟨a, ha⟩
      apply Search.leaf (.mid i)
      simp [sides, Finset.insert_subset_iff, hx, lo i.castSucc rfl, hi i.succ rfl]
    · apply Search.leaf .high
      simp [sides, Finset.insert_subset_iff, hx, lo (Fin.last _) rfl]

private lemma front_search {d a b : ℕ} (hab : a ≤ b) (hb : b ≤ n + 1)
    (size : b < a + 2 ^ d) (path : Finset Plane) (hx : f.x ∈ path)
    (lo : ∀ j : Fin (n + 1), a = j.val + 1 → f.normal j ∈ path)
    (hi : ∀ j : Fin (n + 1), b = j.val → -f.normal j ∈ path) :
    f.Search path d := by
  induction d generalizing a b path with
  | zero =>
    have e : a = b := by rw [pow_zero] at size; omega
    subst b
    exact f.front_leaf hb path hx lo hi
  | succ d ih =>
    rcases hab.eq_or_lt with rfl | hab
    · exact f.front_leaf hb path hx lo hi
    let j : Fin (n + 1) := ⟨(a + b) / 2, by omega⟩
    rw [pow_succ] at size
    have : j.val = (a + b) / 2 := rfl
    apply Search.branch (f.normal j) (f.normal_ne_zero j)
    · refine ih (a := j.val + 1) (by omega) hb (by omega) _ (Finset.mem_insert_of_mem hx)
        ?_ (fun l h => Finset.mem_insert_of_mem (hi l h))
      intro l hl
      rw [show l = j by omega]
      exact Finset.mem_insert_self ..
    · refine ih (a := a) (b := j.val) (by omega) (by omega) (by omega) _
        (Finset.mem_insert_of_mem hx) (fun l h => Finset.mem_insert_of_mem (lo l h)) ?_
      intro l hl
      rw [show l = j by omega]
      exact Finset.mem_insert_self ..

/- Find a bin by binary cuts: one cut followed by
`d = ceil(log₂(n + 2))` cuts suffice. -/
lemma search (d : ℕ) (hd : n + 2 ≤ 2 ^ d) : f.Search ∅ (d + 1) := by
  apply Search.branch f.x f.x_ne_zero
  · refine f.front_search (Nat.zero_le (n + 1)) le_rfl (by omega) _ (by simp) ?_ ?_ <;>
      intros <;> omega
  · exact .leaf .back (by simp [sides])

lemma covering (P : Plane) : ∃ i, P ∈ f.cover i := by
  suffices ∀ path d, f.Search path d → (∀ v ∈ path, 0 ≤ ⟪v, P⟫) → ∃ i, P ∈ f.cover i by
    exact this _ _ (f.search (n + 2) (Nat.lt_two_pow_self.le)) (by simp)
  intro path d h
  induction h with
  | leaf i hi =>
    exact fun h => ⟨i, f.mem_cover_iff.mpr fun v hv => h v (hi hv)⟩
  | branch v _ _ _ plus minus =>
    intro h
    rcases le_total 0 ⟪v, P⟫ with h' | h'
    · exact plus (by simpa [h'] using h)
    · exact minus (by simpa [h'] using h)

lemma unique {P : Plane} {i j : Bin n} (hi : P ∈ f.inside i) (hj : P ∈ f.cover j) :
    i = j := by
  by_cases bi : i = .back
  · subst i
    have hz : ⟪f.x, P⟫ < 0 := hi
    cases j
    · rfl
    all_goals simp only [cover, Set.mem_ofPred_eq] at hj
    all_goals exact (not_lt_of_ge hj.1 hz).elim
  have hz : 0 < ⟪f.x, P⟫ := by
    cases i
    · exact (bi rfl).elim
    all_goals simp only [inside, Set.mem_ofPred_eq] at hi
    all_goals exact hi.1
  have bj : j ≠ .back := by
    rintro rfl
    exact not_lt_of_ge (show ⟪f.x, P⟫ ≤ 0 from hj) hz
  -- Both in front. Compare the relevant endpoints via monotonicity.
  have m {a b : Fin (n + 1)} (h : a ≤ b) :
      f.cut a * ⟪f.x, P⟫ ≤ f.cut b * ⟪f.x, P⟫ :=
    mul_le_mul_of_nonneg_right (f.mono h) hz.le
  cases i
  · contradiction
  all_goals cases j
  all_goals try exact (bj rfl).elim
  all_goals simp only [inside, cover, Set.mem_ofPred_eq] at hi hj
  · rfl
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2.1)).elim
  · exact (hi.2.not_ge ((m (Fin.zero_le _)).trans hj.2)).elim
  · exact (hi.2.1.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · rename_i i j
    rcases lt_trichotomy i j with h | h | h
    · exact (hi.2.2.not_ge ((m (a := i.succ) (b := j.castSucc) h).trans hj.2.1)).elim
    · rw [h]
    · exact (hi.2.1.not_ge (hj.2.2.trans (m (b := i.castSucc) (a := j.succ) h))).elim
  · exact (hi.2.2.not_ge ((m (Fin.le_last _)).trans hj.2)).elim
  · exact (hi.2.not_ge (hj.2.trans (m (Fin.zero_le _)))).elim
  · exact (hi.2.not_ge (hj.2.2.trans (m (Fin.le_last _)))).elim
  · rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Data.lean -/
section

/- # Mirror geometry

Geometric data of ERH manuscript Theorem `t:mirrorbound`. -/

section

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/- Holding sets `K₀ ⊆ K₁` and controls `S`, with mirror cutoff `T`.
We express support inequalities by elementary inner products, using finiteness of the sets.
`zero_cone` together with `origin` means `K₀` has support zero in this cone.
`same_support` with `subset` means the holding sets have equal support in that cone. -/
structure MirrorData (T : ℝ) (K₀ K₁ S : Finset Plane) : Prop where
  one_le : 1 ≤ T
  origin : 0 ∈ K₀
  subset : K₀ ⊆ K₁
  upper : ∀ x ∈ K₀, 0 ≤ x 1
  zero_cone : ∀ P : Plane, 0 < P 0 → P 1 ≤ -P 0 → ∀ x ∈ K₀, ⟪P,x⟫ ≤ 0
  same_support : ∀ P : Plane, 0 < P 0 → -T * P 0 ≤ P 1 → ∀ x ∈ K₁, ∃ y ∈ K₀, ⟪P,x⟫ ≤ ⟪P,y⟫
  shared : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  axis : ∃ a b : ℝ, a ≤ -T ∧ T ≤ b ∧ !₂[a,0] ∈ S ∧ !₂[b,0] ∈ S ∧
    ∀ x ∈ K₀, x 0 ∈ Set.Icc a b

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Spec.lean -/
section

/- # Mirror bound statement

Interface for the input from ERH manuscript `t:mirrorbound`. We will establish a limit lower
bound in the proof, but expose just the eventual lower bound needed for the digit theorem.
We use a coarse tail estimate (4/T) and allow a further (1/T) loss in going to sufficiently
many finite lanes. -/

noncomputable section

open Filter
open OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/- Permuted vector `b` for reveal. -/
def permuted {q n : ℕ} (p : (Fin n → ZMod q) × Equiv.Perm (Fin n)) : Fin n → ZMod q :=
  p.1 ∘ p.2.symm

/- Independent diagonals with `Y` on `K₁` and the permutation `π` on `S`. -/
def baseView (q n : ℕ) (S K₁ : Finset Plane) :
    View Plane ((Fin n → ZMod q) × Equiv.Perm (Fin n)) :=
  View.copies K₁ Prod.fst ⊔ View.copies S Prod.snd

/- Mirror bound in the form used downstream. -/
def MirrorBound : Prop :=
  ∀ {q : ℕ} [Fact q.Prime] (J : PlanePrice (trivAV (ZMod q)))
    {T : ℝ} {K₀ K₁ S : Finset Plane}, MirrorData T K₀ K₁ S →
    ∀ᶠ (n : ℕ) in atTop,
      n * (Real.log q *
        ((∫ P in {P : Plane | 0 < P 0 ∧ P 0 < P 1}, (P 1 - P 0) ∂angular) - 5 / T)) ≤
      J.center (baseView q n S K₁ ⊔ View.copy !₂[-1,1] permuted) - J.center (baseView q n S K₁)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Depth.lean -/
section

/- # Depth calculus for radial probes

Interface to the depth rules of ERH, ch. 14 (radial probes),
Definition `t:probe-def`. We expose an *algebra model* rather than a
derivation language:

* Splitting is internal to this algebra; no need to keep track of
  successive algebra extensions.
* We require splits only of genuine signals. This suffices here.
* A depth bound passed to the API can be an arbitrary function (not
  necessarily PL or nonnegative). In the semantics we implement,
  realizing `Has x f` to precision ε uses a PL witness dominating
  `f` and 0 up to ε (or the realized signal is zero). This
  allows, e.g., using crude, discontinuous lower bounds in the infimal
  convolution rule.

See the probe-cost interface and its implementation for how this is tied
to actual pressure and finite priced tensors. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor

/- A depth model on signals over labels `E`, for prime `q`. The rules
are all lower bounds for depth. `v.mono h` / `v.add w` etc. are available
for `v`, `w` proofs of `Has`. Note `mul`, `pow` are hypotheses here: they
need not be obvious from the algebraic structure. -/
structure Depth (q : ℕ) (E : Type) where
  A : Type
  [ring : CommRing A]
  [algebra : Algebra (ZMod q) A]
  [nontrivial : Nontrivial A]
  /- Interpret a genuine signal in this model. -/
  ι : (E → ZMod q) →ₐ[ZMod q] A
  /- `Has x f`: signal `x` has depth at least `f`. -/
  Has : A → (Plane → ℝ) → Prop
  zero (f) : Has 0 f
  bottom (x) : Has x 0
  mono {x f g} : Has x f → (∀ P, g P ≤ f P) → Has x g
  sup {x f g} : Has x f → Has x g → Has x (fun P ↦ max (f P) (g P))
  add {x y f g} : Has x f → Has y g → Has (x + y) (fun P ↦ min (f P) (g P))
  smul {x f} : Has x f → ∀ c : ZMod q, Has (c • x) f
  mul {x y f g h} : Has x f → Has y g →
    (∀ U V, h (U + V) ≤ f U + g V) → Has (x * y) h
  pow {x f} : Has x f → ∀ j : ℕ, Has (x ^ (q ^ j)) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P))
  /- Split a genuine signal adding two PL penalties to its current depth,
  so long as at each point at least one penalty is nonpositive. -/
  split {x f} : Has (ι x) f → ∀ g h : PL, (∀ P, min (g P) (h P) ≤ 0) →
    ∃ y, Has y (fun P ↦ f P + g P) ∧ Has (ι x - y) (fun P ↦ f P + h P)

namespace Depth

instance instRing :
    {q : ℕ} → {E : Type} → (self : Depth q E) → CommRing self.A :=
  @ring

instance instAlgebra :
    {q : ℕ} → {E : Type} → (self : Depth q E) → Algebra (ZMod q) self.A :=
  @algebra

instance instNontrivial :
    ∀ {q : ℕ} {E : Type} (self : Depth q E), Nontrivial self.A :=
  @nontrivial

variable {q : ℕ} {E : Type} {d : Depth q E}

instance [Fact q.Prime] : CharP d.A q :=
  charP_of_injective_algebraMap (algebraMap (ZMod q) d.A).injective q

variable {x y : d.A} {f g h : Plane → ℝ}

namespace Has

theorem mono (v : d.Has x f) (h : ∀ P, g P ≤ f P) : d.Has x g := d.mono v h

theorem sup (v : d.Has x f) (w : d.Has x g) : d.Has x (fun P ↦ max (f P) (g P)) := d.sup v w

theorem nonneg (v : d.Has x f) : d.Has x (fun P ↦ max (f P) 0) := v.sup (d.bottom _)

theorem add (v : d.Has x f) (w : d.Has y g) : d.Has (x + y) (fun P ↦ min (f P) (g P)) :=
  d.add v w

theorem add_same (v : d.Has x f) (w : d.Has y f) : d.Has (x + y) f := by
  simpa only [min_self] using v.add w

theorem smul (v : d.Has x f) (c : ZMod q) : d.Has (c • x) f := d.smul v c

theorem neg (v : d.Has x f) : d.Has (-x) f := by simpa using v.smul (-1)

theorem sub (v : d.Has x f) (w : d.Has y g) : d.Has (x - y) (fun P ↦ min (f P) (g P)) := by
  simpa only [sub_eq_add_neg] using v.add w.neg

theorem sub_same (v : d.Has x f) (w : d.Has y f) : d.Has (x - y) f := by
  simpa only [min_self] using v.sub w

theorem mul (v : d.Has x f) (w : d.Has y g)
    (b : ∀ U V, h (U + V) ≤ f U + g V) : d.Has (x * y) h := d.mul v w b

theorem pow (v : d.Has x f) (j : ℕ) :
    d.Has (x ^ (q ^ j)) (fun P ↦ (q : ℝ) ^ j * f (((q : ℝ) ^ j)⁻¹ • P)) := d.pow v j

end Has

theorem sum {i : Type*} {s : Finset i} {x : i → d.A}
    (h : ∀ a ∈ s, d.Has (x a) f) : d.Has (∑ a ∈ s, x a) f :=
  Finset.sum_induction x (d.Has · f) (fun _ _ ↦ Has.add_same) (d.zero f) h

/- Combine finitely many lower bounds on one signal. -/
theorem cover_finset {i : Type*} {s : Finset i} {g : i → Plane → ℝ}
    (h : ∀ a ∈ s, d.Has x (g a))
    (hbound : ∀ P, 0 < f P → ∃ a ∈ s, f P ≤ g a P) : d.Has x f := by
  have : Nonempty {v // d.Has x v} := ⟨⟨_, d.bottom x⟩⟩
  have dir : Directed (· ≤ ·) (fun v : {v // d.Has x v} ↦ v.val) :=
    fun v w ↦ ⟨⟨_, v.2.sup w.2⟩, le_sup_left, le_sup_right⟩
  obtain ⟨v, hv⟩ := dir.finite_le (fun a : s ↦ ⟨_, h _ a.2⟩)
  refine v.2.nonneg.mono fun P ↦ ?_
  rcases le_or_gt (f P) 0 with hf | hf
  · exact le_max_of_le_right hf
  · obtain ⟨a, ha, hga⟩ := hbound P hf
    exact le_max_of_le_left (hga.trans (hv ⟨a, ha⟩ P))

end Depth

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Batch.lean -/
section

/- Radial probe profiles and requests (ERH, Definition `t:probe-def`). -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor Filter Topology

variable {q : ℕ} {E : Type}

/- Bounded nonnegative PL profile vanishing near zero. -/
structure IsProbe (f : PL) : Prop where
  nonneg : ∀ P, 0 ≤ f P
  bounded : ∃ c, ∀ P, f P ≤ c
  vanishes : ∀ᶠ P in 𝓝 0, f P = 0

theorem IsProbe.zero {f : PL} (hf : IsProbe f) : f 0 = 0 :=
  hf.vanishes.self_of_nhds

theorem IsProbe.smul {f : PL} (hf : IsProbe f) {r : ℝ} (hr : 0 ≤ r) : IsProbe (r • f) where
  nonneg P := mul_nonneg hr (hf.nonneg P)
  bounded := hf.bounded.elim fun c hc ↦
    ⟨r * c, fun P ↦ mul_le_mul_of_nonneg_left (hc P) hr⟩
  vanishes := hf.vanishes.mono fun _ h ↦ mul_eq_zero_of_right _ h

/- Probe lists are represented as sets (finite for the purposes of cost).
The primitives use sets so that adding a probe twice is
the same request predicate up to set equality. -/
abbrev Batch (q : ℕ) (E : Type) := Set ((E → ZMod q) × PL)

/- Request that every component of vector signal `x` is probed at profile `f`. -/
def singleBand {i : Type} (x : E → i → ZMod q) (f : PL) : Batch q E :=
  Set.range fun a ↦ ((fun e ↦ x e a), f)

theorem singleBand_mem {i : Type} (x : E → i → ZMod q) (f : PL) (a : i) :
    ((fun e ↦ x e a), f) ∈ singleBand x f := Set.mem_range_self a

/- Batch of genuine probes. This is the hypothesis for costs to apply. -/
structure Good (X : Batch q E) : Prop where
  finite : X.Finite
  probes : ∀ z ∈ X, IsProbe z.2

namespace Good

theorem empty : Good (∅ : Batch q E) :=
  ⟨Set.finite_empty, by simp⟩

theorem insert {X : Batch q E} (hX : Good X) (z : (E → ZMod q) × PL)
    (hz : IsProbe z.2) : Good (insert z X) :=
  ⟨hX.finite.insert z, Set.forall_mem_insert.mpr ⟨hz, hX.probes⟩⟩

theorem union {X Y : Batch q E} (hX : Good X) (hY : Good Y) : Good (X ∪ Y) :=
  ⟨hX.finite.union hY.finite, fun z hz ↦ hz.elim (hX.probes z) (hY.probes z)⟩

theorem subset {X Y : Batch q E} (hX : Good X) (h : Y ⊆ X) : Good Y :=
  ⟨hX.finite.subset h, fun z hz ↦ hX.probes z (h hz)⟩

theorem singleBand {i : Type} [Finite i] (x : E → i → ZMod q)
    {f : PL} (hf : IsProbe f) : Good (singleBand x f) :=
  ⟨Set.finite_range _, by rintro _ ⟨a, rfl⟩; exact hf⟩

end Good
end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Pages.lean -/
section

/- # Shared sites of two pages of the plane

Definitions for ERH manuscript, Chapter on reflection by a controlled permutation
(`t:mirror`). Two abstract copies of the plane called *pages* are identified along a finite
set of *controls* in the closed lower half-plane; the mirror argument forces distance 2
between the two copies of `tip`.

Internally to the mirror proof we use `OAI.NumberTheory.Transcendence`'s `TensorPrice.Price`, in *bits* rather than
the manuscript's *nats*. Thus a wire binary diagonal has price equal to the distance. -/

section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/- Sites of the two pages glued along `S`. -/
abbrev Pages (S : Finset Plane) := Plane ⊕ {x : Plane // x ∉ S}

/- First page inclusion. -/
def page1 (S : Finset Plane) (x : Plane) : Pages S := .inl x

/- Second page inclusion. -/
def page2 (S : Finset Plane) (x : Plane) : Pages S :=
  if h : x ∈ S then .inl x else .inr ⟨x, h⟩

/- Common retraction, folding the two pages onto one. -/
def foldPages {S : Finset Plane} : Pages S → Plane := Sum.elim id Subtype.val

variable {S : Finset Plane} {x : Plane}

lemma page_eq (hx : x ∈ S) : page1 S x = page2 S x := by simp [page1, page2, hx]

lemma page2_of_notMem (hx : x ∉ S) : page2 S x = .inr ⟨x, hx⟩ := by simp [page2, hx]

@[simp] lemma fold_page1 : foldPages (page1 S x) = x := rfl

@[simp] lemma fold_page2 : foldPages (page2 S x) = x := by
  unfold page2; split <;> rfl

/- Site whose two copies are to separate maximally. -/
def tip : Plane := !₂[0,1]

@[simp] lemma tip_zero : tip 0 = 0 := by simp [tip]

@[simp] lemma tip_one : tip 1 = 1 := by simp [tip]

@[simp] lemma norm_tip : ‖tip‖ = 1 := by
  simp [tip, EuclideanSpace.norm_eq, Fin.sum_univ_two]

/- Geometric assumptions on the controls for the first stage of the mirror argument
(achieving distance 2 at `tip`). -/
structure Controls (S : Finset Plane) : Prop where
  origin : 0 ∈ S
  lower : ∀ x ∈ S, x 1 ≤ 0
  nontrivial : (S : Set Plane).Nontrivial

lemma Controls.tip_notMem (h : Controls S) : tip ∉ S := by
  intro ht; have := h.lower _ ht; norm_num at this

/- Width of a finite set of sites. -/
def wid {K X : Type} [Field K] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X) (A : Finset X) :=
  p.width (fun i : A => i.val)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Strip.lean -/
section

/- # Unfolding the strip

Metric part of the ERH manuscript unfolding argument (following Lemma `t:unfold`).
We shorten the proof by applying convexity of *difference of squared distances*
directly in planar coordinates, separately on each page.

For the local-to-global step propagating equality from an interior point,
we use a short adaptation (modified here) of the calculation in the original antipodal lemma
for a global short map.
Here the bound is only on the strips. -/

section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel CAT
open AffineMap Set Filter Topology
open scoped unitInterval

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

section Propagate

variable {E X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MetricSpace X] [Space X]

/- Isometries take segments to chords. -/
private lemma map_line {f : E → X} (hf : Isometry f) (x y : E) (t : I) :
    f (lineMap x y (t : ℝ)) = chord (f x) (f y) t := by
  apply eq_chord
  · rw [hf.dist_eq, hf.dist_eq, dist_lineMap_left, Real.norm_of_nonneg t.2.1]
  · rw [hf.dist_eq, hf.dist_eq, dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]

/- An upper bound on distances in CAT(0) which binds at an interior point binds everywhere
on the region. Convexity of the region is not needed since `f` is defined everywhere. -/
private lemma propagate {f : E → X} (hf : Isometry f)
    {A : Set E} {z : X} {v x₀ : E} (hx₀ : A ∈ 𝓝 x₀)
    (hle : ∀ x ∈ A, dist z (f x) ≤ dist v x) (h₀ : dist z (f x₀) = dist v x₀) :
    ∀ x ∈ A, dist z (f x) = dist v x := by
  intro x hx
  have hex : ∃ y ∈ A, ∃ t ∈ Ioo (0 : ℝ) 1, lineMap y x t = x₀ := by
    -- Extend beyond x₀ on the line. Cf. also Mathlib's
    -- Convex.interior_closure_eq_interior_of_nonempty_interior.
    have he : ∀ᶠ r in 𝓝 (1 : ℝ), lineMap x x₀ r ∈ A :=
      lineMap_continuous.continuousAt (by simpa)
    obtain ⟨r, hr, hy⟩ := he.exists_gt
    have hp : 0 < r := zero_lt_one.trans hr
    refine ⟨_, hy, 1 - r⁻¹, ⟨sub_pos.mpr (inv_lt_one_of_one_lt₀ hr), by simp [hp]⟩, ?_⟩
    rw [lineMap_apply_one_sub, lineMap_lineMap_right, inv_mul_cancel₀ hp.ne', lineMap_apply_one]
  obtain ⟨y, hy, t, ht, rfl⟩ := hex
  have h := cn (f y) (f x) ⟨t, ht.1.le, ht.2.le⟩ z
  rw [← map_line hf, h₀, hf.dist_eq] at h
  have iden : dist v (lineMap y x t) ^ 2 =
      (1 - t) * dist v y ^ 2 + t * dist v x ^ 2 - (1 - t) * t * dist y x ^ 2 := by
    rw [lineMap_apply_module]
    simp only [dist_eq_norm, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
      inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    ring
  refine le_antisymm (hle _ hx) (le_of_sq_le_sq ?_ dist_nonneg)
  apply le_of_mul_le_mul_left _ ht.1
  linear_combination h - iden + mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (hle _ hy) 2) (sub_nonneg.mpr ht.2.le)

end Propagate

/- Vertical reflection (across the horizontal axis). -/
def reflY : Plane ≃ₗᵢ[ℝ] Plane where
  toFun x := !₂[x 0, -x 1]
  invFun x := !₂[x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' a x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    change ‖!₂[x 0, -x 1]‖ = _
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]

@[simp] lemma reflY_zero (x : Plane) : reflY x 0 = x 0 := rfl

@[simp] lemma reflY_one (x : Plane) : reflY x 1 = -x 1 := rfl

@[simp] lemma reflY_symm : reflY.symm = reflY := rfl

@[simp] lemma reflY_reflY (x : Plane) : reflY (reflY x) = x := reflY.left_inv _

lemma reflY_eq {x : Plane} (hx : x 1 = 0) : reflY x = x := by ext i; fin_cases i <;> simp [hx]

/- Vertical strip cut out by the control interval on the axis. -/
def vertical (a b : ℝ) : Set Plane := {x | x 0 ∈ Icc a b}

lemma convex_vertical (a b : ℝ) : Convex ℝ (vertical a b) :=
  (convex_Icc a b).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap

section Strip

variable {X : Type} [MetricSpace X] [Space X] {f g : Plane → X}
  {a b : ℝ}

/- Two isometric planes in a CAT(0) space, sharing two points on the horizontal axis
straddling zero, with distance 2 between the copies of `tip`, give an isometric chart on
the vertical strip over this interval by reflecting the second page vertically. -/
theorem strip_chart (hf : Isometry f) (hg : Isometry g)
    (ha : a < 0) (hb : 0 < b)
    (e₁ : f !₂[a, 0] = g !₂[a, 0]) (e₂ : f !₂[b, 0] = g !₂[b, 0])
    (htip : dist (f tip) (g tip) = 2) :
    ∃ chart : Plane → X,
      (∀ x ∈ vertical a b, ∀ y ∈ vertical a b, dist (chart x) (chart y) = dist x y) ∧
      (∀ x ∈ vertical a b, 0 ≤ x 1 → chart x = f x) ∧
      (∀ x ∈ vertical a b, x 1 ≤ 0 → chart x = g (reflY x)) := by
  let g' := g ∘ reflY
  have hg' : Isometry g' := hg.comp reflY.isometry
  have agree (x : Plane) (hx : x ∈ vertical a b) (h : x 1 = 0) : f x = g' x := by
    simp only [g', Function.comp, reflY_eq h]
    change x 0 ∈ Icc a b at hx
    rw [← segment_eq_Icc (ha.trans hb).le, segment_eq_image_lineMap] at hx
    obtain ⟨t, ht, heq⟩ := hx
    have he : x = lineMap !₂[a, 0] !₂[b, 0] t := by
      rw [lineMap_apply_module] at heq ⊢
      ext i; fin_cases i
      · simpa using heq.symm
      · simp [h]
    rw [he, map_line hf _ _ ⟨t, ht⟩, map_line hg _ _ ⟨t, ht⟩, e₁, e₂]
  let A := vertical a b ∩ {x | 0 ≤ x 1}
  let B := vertical a b ∩ {x | x 1 ≤ 0}
  have short (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ B) :
      dist (f x) (g' y) ≤ dist x y := by
    -- via the intersection with the horizontal axis
    have hc : ContinuousOn (fun t : ℝ => lineMap x y t 1) (Icc 0 1) := by
      simp only [lineMap_apply_module]
      fun_prop
    obtain ⟨t, ht, hz⟩ := intermediate_value_Icc' zero_le_one hc (a := 0) (b := 1)
      (show 0 ∈ Icc _ _ from ⟨by simpa using hy.2, by simpa using hx.2⟩)
    apply (dist_triangle _ (f (lineMap x y t)) _).trans
    rw [hf.dist_eq, agree _ ((convex_vertical _ _).lineMap_mem hx.1 hy.1 ht) hz, hg'.dist_eq,
      dist_left_lineMap, dist_lineMap_right, Real.norm_of_nonneg ht.1,
      Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
    exact le_of_eq (by ring)

  -- Separate propagation from equality at an interior pair.
  have coord (i : Fin 2) : Continuous (fun x : Plane => x i) := by fun_prop
  have hA : A ∈ 𝓝 tip := inter_mem
    ((coord 0).continuousAt (Icc_mem_nhds (by simpa) (by simpa)))
    ((coord 1).continuousAt (Ici_mem_nhds (by simp)))
  have hB : B ∈ 𝓝 (reflY tip) := inter_mem
    ((coord 0).continuousAt (Icc_mem_nhds (by simpa) (by simpa)))
    ((coord 1).continuousAt (Iic_mem_nhds (by simp)))
  have cross₁ : ∀ y ∈ B, dist (f tip) (g' y) = dist tip y := by
    refine propagate hg' hB (short _ (mem_of_mem_nhds hA)) ?_
    have neg : reflY tip = -tip := by ext i; fin_cases i <;> simp
    simp only [g', Function.comp, reflY_reflY, htip]
    rw [neg, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul]
    simp
  have cross (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ B) :
      dist (f x) (g' y) = dist x y := by
    rw [dist_comm, dist_comm x y]
    exact propagate hf hA (fun x hx => by rw [dist_comm, dist_comm y]; exact short x hx y hy)
      (by rw [dist_comm, dist_comm y]; exact cross₁ y hy) x hx

  refine ⟨fun x => if 0 ≤ x 1 then f x else g' x, ?_, fun _ _ h => ite_eq_left h, ?_⟩
  · intro x hx y hy
    dsimp only
    split_ifs with hx' hy' hy'
    · exact hf.dist_eq _ _
    · exact cross x ⟨hx, hx'⟩ y ⟨hy, le_of_not_ge hy'⟩
    · rw [dist_comm, cross y ⟨hy, hy'⟩ x ⟨hx, le_of_not_ge hx'⟩, dist_comm]
    · exact hg'.dist_eq _ _
  · intro x hx h
    dsimp only
    split
    · exact agree x hx (le_antisymm h ‹_›)
    · rfl

end Strip
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/WidthLaw.lean -/
section

/- # Width of finite sets

The interface to TensorRate results on diagonal prices. Widths of finite sets of sites are monotone
and submodular on intersecting sets; pairs give the distance and triples satisfy a
semiperimeter bound. On any convex Euclidean planar region, width is mean width in
the Gaussian normalization (ERH manuscript `t:flat`).

Here and throughout the mirror argument we use the TensorRate `TensorPrice.Price` formalism, on
possibly infinite site sets; the individual tensors remain finite. -/

section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/- Facts about `wid` used in the mirror argument. -/
class WidthLaw : Prop where
  /- Agreement with widths indexed by any finite type. -/
  eq_width {K X I : Type} [Field K] [Finite I] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X)
      (A : Finset X) (f : I → X) (hf : Set.range f = A) :
      wid p A = p.width f
  /- Evaluation on pairs. -/
  pair {K X : Type} [Field K] [DecidableEq X] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X) (x y : X) :
      wid p {x,y} = p.d x y
  /- Semiperimeter upper bound. -/
  triple {K X : Type} [Field K] [DecidableEq X] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X) (x y z : X) :
      wid p {x,y,z} ≤ (p.d x y + p.d y z + p.d z x) / 2
  /- Width is monotone. -/
  mono {K X : Type} [Field K] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X) :
      Monotone (wid p)
  /- Submodularity on intersecting sets. -/
  submod {K X : Type} [Field K] [DecidableEq X] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X)
      {A B : Finset X} (h : (A ∩ B).Nonempty) :
      wid p (A ∪ B) + wid p (A ∩ B) ≤ wid p A + wid p B
  /- Flat law, stated for maps on the whole plane, isometric on a convex region. -/
  flat {K X : Type} [Field K] [DecidableEq X] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X)
      (C : Set Plane) (hC : Convex ℝ C) (f : Plane → X)
      (hf : ∀ x ∈ C, ∀ y ∈ C, p.d (f x) (f y) = dist x y)
      (A : Finset Plane) (hA : (A : Set Plane) ⊆ C) :
      wid p (A.image f) = Flat.width A

namespace WidthLaw

variable [WidthLaw] {K X Y : Type} [Field K] [DecidableEq X] (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X)

/- Width of the image. -/
lemma image (A : Finset Y) (f : Y → X) :
    wid p (A.image f) = wid (p.pull f) A := by
  rw [eq_width p _ (f ∘ (Subtype.val : A → Y)) (by simp [Set.range_comp])]
  unfold wid
  rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.width_pull]

/- Width in the plane. -/
lemma plane_image (f : Plane → X) (hf : ∀ x y, p.d (f x) (f y) = dist x y)
    (A : Finset Plane) :
    wid p (A.image f) = Flat.width A :=
  flat p Set.univ (convex_univ) f (fun x _ y _ => hf x y) A (Set.subset_univ _)

/- Width in the plane. -/
lemma plane (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane) (hp : p.d = dist) (A : Finset Plane) :
    wid p A = Flat.width A := by
  simpa using plane_image p id (by rw [hp]; simp) A

/- Diminishing increments. -/
lemma increment {A B : Finset X} (ha : A.Nonempty) (h : A ⊆ B) (x : X) :
    wid p (insert x B) - wid p B ≤ wid p (insert x A) - wid p A := by
  have hs : A ⊆ insert x A ∩ B := Finset.subset_inter (Finset.subset_insert _ _) h
  have hu : (insert x A ∪ B) = insert x B := by
    rw [Finset.insert_union, Finset.union_eq_right.mpr h]
  have hh := submod p (ha.mono hs)
  rw [hu] at hh
  linarith [mono p hs]

end WidthLaw
end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistSpec.lean -/
section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K : Type} [Field K]

/- Twist price laws not involving the wire witness.

`p` is the starting price and `t` the twist price on the two pages. As for
`p`, prices are in bits and set to zero at zero. `t` is monotone and
subadditive; a nonzero one-page factor contributes exactly its `p` price
when the other factor is nonzero. -/
structure CoreLaws (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane) {S : Finset Plane} (t : Obj K (Pages S) → ℝ) : Prop where
  zero : t 0 = 0
  one : t 1 = 0
  res {x y} : Obj.Res x y → t y ≤ t x
  mul_le (x y) : t (x * y) ≤ t x + t y
  mul_page1 {x y} : x ≠ 0 → y ≠ 0 → t (x * Obj.map (page1 S) y) = t x + p y
  mul_page2 {x y} : x ≠ 0 → y ≠ 0 → t (x * Obj.map (page2 S) y) = t x + p y

/- Additionally, the wire between the two copies of (0,1) achieves the
price of the length-two path via the origin. -/
structure Laws (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane) {S : Finset Plane} (t : Obj K (Pages S) → ℝ)
    : Prop extends CoreLaws p t where
  wire (D : Type) [Finite D] [Nonempty D] :
    t (Raw.edge K (page1 S tip) (page2 S tip) D).obj = 2 * bits D

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate Filter Topology

variable {A : Type}

/- Diagonal sites: old label at `a` (on page 1), also at `b` (on page 2). -/
def double (a : A → Plane) (b : Plane) (S : Finset Plane) : Option A → Pages S :=
  (Option.elim · (page2 S b) (page1 S ∘ a))

/- Mirror tensor: copies of the original word at `a`, of its permutation at `b`,
and of the permutation itself at `S`. -/
abbrev mirrorRaw (K : Type) [Field K] [Finite A]
    (a : A → Plane) (b : Plane) (S : Finset Plane) (D : Type) [Finite D] (n : ℕ) :
    Raw K Plane :=
  stamp (Layout.shared (Option.elim · b a) (Fin n → D))
    (fun (π : Equiv.Perm (Fin n)) x =>
      if ∀ i, x none ∘ π = x (some i) then (1 : K) else 0)
    (Subtype.val : S → Plane)

/- Output of the twist construction needed for the mirror bound: existence of a
twist price satisfying the laws, and the diagonal special case of its limit formula. -/
def Statement : Prop :=
  ∀ {K : Type} [Field K] [Finite K] {S : Finset Plane}, Controls S →
    ∀ (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane), p.d = dist →
      ∃ t : Obj K (Pages S) → ℝ, Laws p t ∧
        ∀ {A : Type} [Finite A] [Nonempty A] (a : A → Plane) (b : Plane), b ∉ S →
          ∀ (D : Type) [Finite D] [Nonempty D],
            Tendsto (fun n => (p (mirrorRaw K a b S D n).obj -
              wid p S * bits (Equiv.Perm (Fin n))) / n) atTop
              (𝓝 (t (Raw.label K (double a b S) D).obj))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/FitUnfoldPages.lean -/
section

/- # Fitting for the two pages

Interface for the second application of the fitting argument: unfold the two pages
so that the two tips achieve maximal possible distance. See the ERH manuscript
section on the unfolding. -/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

/- Given the twist price laws, unfold the two pages as follows (over finite fields
or, more generally, fields which are not number fields). A price on the two-page
space induces the given single-page price on each page; its distance between the
two tips is 2. Additionally, on a chosen nonzero tensor, this fitted price is at
most the twist price. -/
def UnfoldPages : Prop :=
  ∀ {K : Type} [Field K], (¬ NumberField K) →
  ∀ {S : Finset Plane}, Controls S →
    ∀ p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane, p.d = dist →
      ∀ {t : Obj K (Pages S) → ℝ}, Twist.Laws p t →
        ∀ u : Obj K (Pages S), u ≠ 0 →
          ∃ q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K (Pages S),
            q.pull (page1 S) = p ∧ q.pull (page2 S) = p ∧
            q.d (page1 S tip) (page2 S tip) = 2 ∧ q u ≤ t u

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Cross.lean -/
section

/- # Width increment across reflected pages

Given prices on the two-page space with extremal tip separation, use the
isometric strip, the flat law, and the mixed-increment comparison
(ERH manuscript `t:cross`). -/

section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open CAT OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

/- The reveal site on page two. -/
def revealSite : Plane := !₂[-1, 1]

/- Its reflection into the other page. -/
def reflected : Plane := !₂[-1, -1]

lemma reflY_reflected : reflY reflected = revealSite := by
  ext i; fin_cases i <;> simp [reflected, revealSite]

/- Point on the axis used in the mixed increment. -/
def axisSite (T : ℝ) : Plane := !₂[T - 1, 0]

/- The lower bound supplied by the mixed increment: the increment of `axisSite T`
over `K₁`, minus its increment over `K₀` union the reflected reveal site. -/
def mixed (T : ℝ) (K₀ K₁ : Finset Plane) :=
  Flat.width (insert (axisSite T) K₁) - Flat.width K₁ -
    (Flat.width (insert (axisSite T) (insert reflected K₀)) -
      Flat.width (insert reflected K₀))

variable {T : ℝ} {K₀ K₁ S : Finset Plane}

lemma MirrorData.controls (h : MirrorData T K₀ K₁ S) : Controls S := by
  refine ⟨h.shared, h.lower, ?_⟩
  obtain ⟨a, b, ha, hb, ha', hb', -⟩ := h.axis
  refine ⟨_, ha', _, hb', fun he => ?_⟩
  have : a = b := congrArg (fun x : Plane => x 0) he
  linarith [h.one_le]

variable {K : Type} [Field K] [WidthLaw]

/- Mixed increment comparison in a CAT(0) price space with two pages. -/
private lemma mixed_le_of_isometry {X : Type} [MetricSpace X] [Space X] [DecidableEq X]
    (h : MirrorData T K₀ K₁ S) (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X) (hd : p.d = dist)
    {f g : Plane → X} (hf : Isometry f) (hg : Isometry g)
    (hag : ∀ x ∈ S, f x = g x) (htip : dist (f tip) (g tip) = 2) :
    mixed T K₀ K₁ + Flat.width K₁ ≤ wid p (insert (g revealSite) (K₁.image f)) := by
  have hT := h.one_le
  obtain ⟨a, b, ha, hb, ha', hb', hK⟩ := h.axis
  obtain ⟨chart, hd_chart, upper, lower⟩ :=
    strip_chart hf hg (by linarith : a < 0) (by linarith : 0 < b)
      (hag _ ha') (hag _ hb') htip

  -- Width calculations in the unfolded strip.
  have hD : axisSite T ∈ vertical a b := by
    change T - 1 ∈ Set.Icc _ _
    constructor <;> linarith
  have hr : reflected ∈ vertical a b := by
    change -1 ∈ Set.Icc _ _
    constructor <;> linarith
  have hB : ((insert reflected K₀ : Finset Plane) : Set Plane) ⊆ vertical a b := by
    rw [Finset.coe_insert]
    exact Set.insert_subset hr fun _ hx => hK _ hx
  have him : (insert reflected K₀).image chart =
      insert (g revealSite) (K₀.image f) := by
    rw [Finset.image_insert, lower _ hr (by simp [reflected]), reflY_reflected]
    rw [Finset.image_congr (show Set.EqOn chart f K₀ from
      fun _ hx => upper _ (hK _ hx) (h.upper _ hx))]

  have hflat := WidthLaw.flat p _ (convex_vertical a b) chart (by rwa [hd])
  unfold mixed
  rw [← hflat _ hB, ← hflat (insert (axisSite T) (insert reflected K₀))
      (by rw [Finset.coe_insert]; exact Set.insert_subset hD hB),
    Finset.image_insert, him, upper _ hD (by simp [axisSite]),
    ← WidthLaw.plane_image p f (by rw [hd]; exact hf.dist_eq), Finset.image_insert]

  -- Submodularity across the two pages.
  let V := g revealSite
  let D := f (axisSite T)
  have hs : insert V (K₀.image f) ⊆ insert V (K₁.image f) :=
    Finset.insert_subset_insert _ (Finset.image_subset_image h.subset)
  have hm : wid p (insert D (K₁.image f)) ≤ wid p (insert D (insert V (K₁.image f))) :=
    WidthLaw.mono p (Finset.insert_subset_insert _ (Finset.subset_insert _ _))
  linarith only [WidthLaw.increment p (Finset.insert_nonempty _ _) hs D, hm]

/- Mixed increment comparison on `Pages`. -/
theorem mixed_le [PriceHull] (h : MirrorData T K₀ K₁ S)
    (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane) (hd : p.d = dist) (q : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K (Pages S))
    (h₁ : q.pull (page1 S) = p) (h₂ : q.pull (page2 S) = p)
    (htip : q.d (page1 S tip) (page2 S tip) = 2) :
    mixed T K₀ K₁ + Flat.width K₁ ≤
      wid q (insert (page2 S revealSite) (K₁.image (page1 S))) := by
  classical
  obtain ⟨X, _, _, _, r, i, hd', rfl⟩ := PriceHull.hull q
  have iso (j : Plane → Pages S) (hj : (r.pull i).pull j = p) : Isometry (i ∘ j) := by
    apply isometry_iff_dist_eq.mpr
    intro x y
    rw [← hd, ← hj, OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hd']
    rfl
  rw [OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price.d_pull, hd'] at htip
  rw [← WidthLaw.image, Finset.image_insert, Finset.image_image]
  exact mixed_le_of_isometry (g := i ∘ page2 S)
    h r hd' (iso (page1 S) h₁) (iso (page2 S) h₂)
    (fun x hx => congrArg i (page_eq hx)) htip

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/CapacitySpec.lean -/
section

/- # Controlled vectors

Statement of the lower bound needed from ERH manuscript Lemma `t:capacity`, working
(in bits) on the spectral price on one page. -/

section

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

variable {K : Type} [Field K]

/- Control label `c` copied to all sites of `S`, and the vector `v c` at `tip`. -/
def controlled (S : Finset Plane) {m d : Type} [Fintype m] [Finite d]
    (v : m → d → K) : Obj K Plane :=
  (Raw.of ((Layout.shared (Subtype.val : S → Plane) m).prod (Layout.atom tip d))
    (fun z => ∑ c, if z.1 = (fun _ => c) then v c z.2 else 0)).obj

/- Over controls in the lower half-plane, a controlled-vector tensor can approach the
cost of copying the control label plus transmitting the vector from zero to `tip`. This
holds for arbitrarily large vector dimension. -/
def ControlledVectors : Prop :=
  ∀ {K : Type} [Field K], ¬ NumberField K →
  ∀ {S : Finset Plane}, Controls S →
  ∀ p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane, p.d = dist →
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ,
  ∃ (m d : Type) (_ : Fintype m) (_ : Fintype d)
    (_ : Nonempty m) (_ : Nonempty d) (_ : N ≤ Fintype.card d) (v : m → d → K),
    controlled S v ≠ 0 ∧ wid p S * bits m + (1 - ε) * bits d ≤ p (controlled S v)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Capacity

end
end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistTag.lean -/
section

/- # Tagging a family of tensors

Here a “tag” is simply a branch label copied to a set of controls, as in
`TensorRate.stamp`; it has nothing to do with the tags of the arithmetic
bound.

We set up calculus for such tensors. We will use this representation for
twists (tag = choice of permutation) as well as controlled vectors: at each
tag value there is an ordinary tensor (the payload). This is useful e.g. for
products: combine payloads and pair the tags. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K S B X Y I J : Type} [Field K]

/- Tagged tensor coefficients. `t i` is the payload tensor of branch `i`; append copies of
`i` indexed by `B`. -/
def tag (B : Type) (t : I → X → K) : X × (B → I) → K :=
  fun z => ∑ᶠ i, if z.2 = fun _ => i then t i z.1 else 0

lemma tag_formula (t : I → X → K) (x : X) (r : B → I) (b : B) :
    tag B t (x, r) =
      if ∀ a, r a = r b then t (r b) x else 0 := by
  rw [tag, finsum_eq_single _ (r b)]
  · simp only [funext_iff]
  · intro j hj
    exact ite_eq_right fun h => hj (congrFun h b).symm

lemma tag_at_const [Nonempty B] (t : I → X → K) (x : X) (i : I) :
    tag B t (x, fun _ => i) = t i x := by
  simp [tag_formula _ _ _ (Classical.arbitrary B)]

section

variable [Finite X] [Finite Y] [Finite I] [Finite J] [Finite B]

/- Tag a family of payload tensors located on a common layout `L`, placing the tag
at the sites `b`. -/
def tagObj (b : B → S) (L : Layout S X) (t : I → X → K) : Obj K S :=
  (Raw.of (L.prod (Layout.shared b I)) (tag B t)).obj

variable [Nonempty B] (b : B → S) (L : Layout S X) (M : Layout S Y)

lemma tagObj_ne (t : I → X → K) :
    tagObj b L t ≠ 0 ↔ ∃ i, t i ≠ 0 := by
  rw [tagObj, Raw.obj_ne]
  constructor
  · intro h
    by_contra! hn
    apply h
    funext (x, r)
    change tag B t (x, r) = 0
    simp [tag_formula _ _ _ (Classical.arbitrary B), hn]
  · rintro ⟨i, hi⟩ h
    apply hi
    funext x
    simpa [tag_at_const] using show tag B t (x, fun _ => i) = 0 from congrFun h _

section
variable {b L M} {t : I → X → K} {u : I → Y → K}

/- Change payload coordinates, allowed to depend on the tag at each site holding it.
`e` gives the reindexing even for incoherent assignments of the tag copies. -/
lemma tagObj_control (e : (B → I) → X ≃ Y)
    (hloc : ∀ s r r' x x', (∀ c, s = b c → r c = r' c) →
      L.rel s x x' → M.rel s (e r x) (e r' x'))
    (hval : ∀ i x, t i x = u i (e (fun _ => i) x)) :
    tagObj b L t = tagObj b M u := by
  rw [tagObj, tagObj, Raw.obj_eq]
  let f : X × (B → I) ≃ Y × (B → I) :=
    { toFun z := (e z.2 z.1, z.2)
      invFun z := ((e z.2).symm z.1, z.2)
      left_inv := by intro z; simp
      right_inv := by intro z; simp }
  refine Or.inl ⟨f, fun s _ _ h => ⟨hloc s _ _ _ _ h.2 h.1, h.2⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B t (x, r) = tag B u (e r x, r)
  let c := Classical.arbitrary B
  rw [tag_formula _ _ _ c, tag_formula _ _ _ c]
  split
  · next h => rw [hval, show (fun _ => r c) = r from (funext h).symm]
  · rfl

lemma tagObj_congr (e : X ≃ Y) (hloc : L.Local M e)
    (hval : ∀ i x, t i x = u i (e x)) :
    tagObj b L t = tagObj b M u :=
  tagObj_control (fun _ => e) (fun s _ _ _ _ _ h => hloc s h) hval

end

lemma tagObj_reindex (u : J → X → K) (e : I ≃ J) :
    tagObj b L (fun i => u (e i)) = tagObj b L u := by
  rw [tagObj, tagObj, Raw.obj_eq]
  refine Or.inl ⟨(Equiv.refl X).prodCongr (Equiv.arrowCongr (Equiv.refl B) e),
    fun _ _ _ h => ⟨h.1, fun _ hb => congrArg e (h.2 _ hb)⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun i => u (e i)) (x, r) = tag B u (x, fun c => e (r c))
  simp [tag_formula _ _ _ (Classical.arbitrary B)]

lemma tagObj_const (t : X → K) :
    tagObj b L (fun _ : I => t) =
      (Raw.of L t).obj * (Raw.label K b I).obj := by
  rw [tagObj, ← Raw.prod_obj]
  refine congrArg (fun f => (Raw.of (L.prod (Layout.shared b I)) f).obj)
    (show tag B (fun _ : I => t) = tmul t (shared B I K) from ?_)
  funext (x, r)
  let c := Classical.arbitrary B
  have : (∀ i j, r i = r j) ↔ ∀ i, r i = r c :=
    ⟨fun h i => h i c, fun h i j => (h i).trans (h j).symm⟩
  simp [tag_formula _ _ _ c, shared, this]

lemma tagObj_factor (t : I → X → K) (u : Y → K) :
    tagObj b (L.prod M) (fun i => tmul (t i) u) =
      tagObj b L t * (Raw.of M u).obj := by
  rw [tagObj, tagObj, ← Raw.prod_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1.1, z.2), z.1.2)
    invFun z := ((z.1.1, z.2), z.1.2)
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1.1, h.2⟩, h.1.2⟩, ?_⟩
  rintro ⟨⟨x, y⟩, r⟩
  change tag B (fun i => tmul (t i) u) ((x, y), r) = tag B t (x, r) * u y
  simp [tag_formula _ _ _ (Classical.arbitrary B), ite_mul]

lemma tagObj_prod (t : I → X → K) (u : J → Y → K) :
    tagObj b (L.prod M) (fun ij : I × J => tmul (t ij.1) (u ij.2)) =
      tagObj b L t * tagObj b M u := by
  unfold tagObj
  rw [← Raw.prod_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1.1, fun c => (z.2 c).1), (z.1.2, fun c => (z.2 c).2))
    invFun z := ((z.1.1, z.2.1), fun c => (z.1.2 c, z.2.2 c))
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1.1, fun _ e => congrArg Prod.fst (h.2 _ e)⟩,
      ⟨h.1.2, fun _ e => congrArg Prod.snd (h.2 _ e)⟩⟩, ?_⟩
  rintro ⟨⟨x, y⟩, r⟩
  change tag B (fun ij : I × J => tmul (t ij.1) (u ij.2)) ((x, y), r) =
    tag B t (x, fun c => (r c).1) * tag B u (y, fun c => (r c).2)
  simp [tag_formula _ _ _ (Classical.arbitrary B), Prod.ext_iff, forall_and,
    ite_mul, mul_ite, ← ite_and, and_comm]

/- Group branches by first tag component. -/
lemma tagObj_group (t : I → J → X → K) :
    tagObj b L (fun ij : I × J => t ij.1 ij.2) =
      tagObj b (L.prod (Layout.shared b J)) (fun i => tag B (t i)) := by
  rw [tagObj, tagObj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z := ((z.1, fun c => (z.2 c).2), fun c => (z.2 c).1)
    invFun z := (z.1.1, fun c => (z.2 c, z.1.2 c))
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h => ⟨⟨h.1, fun _ e => congrArg Prod.snd (h.2 _ e)⟩,
      fun _ e => congrArg Prod.fst (h.2 _ e)⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun ij : I × J => t ij.1 ij.2) (x, r) =
    tag B (fun i => tag B (t i)) ((x, fun c => (r c).2), fun c => (r c).1)
  simp [tag_formula _ _ _ (Classical.arbitrary B), Prod.ext_iff, forall_and, ← ite_and]

lemma tagObj_pow (t : I → X → K) (N : Type) [Fintype N] :
    tagObj b (Layout.pi (fun _ : N => L)) (fun σ : N → I => tpi (fun n => t (σ n))) =
      (tagObj b L t) ^ Fintype.card N := by
  rw [← Finset.card_univ, ← Finset.prod_const]
  unfold tagObj
  rw [← Raw.pi_obj, Raw.obj_eq]
  refine Or.inl ⟨{
    toFun z n := (z.1 n, fun c => z.2 c n)
    invFun z := (fun n => (z n).1, fun c n => (z n).2 c)
    left_inv _ := rfl
    right_inv _ := rfl },
    fun _ _ _ h n => ⟨h.1 n, fun _ e => congrFun (h.2 _ e) n⟩, ?_⟩
  rintro ⟨x, r⟩
  change tag B (fun σ : N → I => tpi (fun n => t (σ n))) (x, r) =
    ∏ n, tag B t (x n, fun c => r c n)
  let c := Classical.arbitrary B
  rw [tag_formula _ _ _ c]
  split
  · next h =>
      apply Finset.prod_congr rfl
      intro n _
      rw [tag_formula _ _ _ c, ite_eq_left (fun c' => congrFun (h c') n)]
  · next h =>
      simp only [funext_iff, not_forall] at h
      obtain ⟨a, n, h⟩ := h
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ n)
      rw [tag_formula _ _ _ c, ite_eq_right (fun he => h (he a))]

end

variable [Finite Y] [Finite I] [Finite B] [Nonempty B]
variable (b : B → S) (L : Layout S X) (M : Layout S Y)

/- Apply a restriction independent of the tag. -/
lemma tagObj_res [Fintype X] {t : I → X → K} {u : I → Y → K}
    {f : X × Y → K} (hf : (L.prod M).Pure f)
    (h : ∀ i y, u i y = ∑ x, t i x * f (x, y)) :
    (tagObj b L t).Res (tagObj b M u) := by
  let E := Layout.shared b I
  change (L.prod E).Res (tag B t) (M.prod E) (tag B u)
  have he : tag B u = fun z => ∑ x, tag B t (x, z.2) * f (x, z.1) := by
    funext ⟨y, r⟩
    simp only [tag_formula _ _ _ (Classical.arbitrary B)]
    split
    · exact h _ _
    · simp
  rw [he]
  let g (p : (Y × (B → I)) × X) := (p.2, p.1.2)
  let i (p : (Y × (B → I)) × X) := (p.2, p.1.1)
  have hg : ((M.prod E).prod L).Local (L.prod E) g :=
    fun _ _ _ e => ⟨e.2, e.1.2⟩
  have hi : ((M.prod E).prod L).Local (L.prod M) i :=
    fun _ _ _ e => ⟨e.2, e.1.1⟩
  exact Layout.res_pull_contract (tag B t) hg (hf.pull hi)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistShuffle.lean -/
section

/- # Powers with lanes shuffled

The payload of a twist is a tensor power, but with lanes independently
permuted at each site. We implement these permutations for arbitrary
layouts. Importantly the *same* restriction applies before and after
shuffling: the restriction kernel for a power can be constructed to
respect all independent lane permutations. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv

variable {S T N X Y : Type} (L : Layout S X) (M : Layout S Y)

abbrev repeated (L : Layout S X) (N : Type) : Layout S (N → X) :=
  Layout.pi (fun _ => L)

/- Pull a sequence of coordinates back through a site-dependent lane permutation.
Lane `n` receives its `s`-component from lane `π s n`. -/
def pullLanes (π : S → Perm N) (x : N → X) : N → X :=
  fun n => (L.glue (x n) (fun s => x (π s n))).choose

lemma pull_rel (π : S → Perm N) (x : N → X) (s : S) (n : N) :
    L.rel s (pullLanes L π x n) (x (π s n)) :=
  (L.glue (x n) (fun s => x (π s n))).choose_spec s

lemma pull_const (σ : Perm N) (x : N → X) :
    pullLanes L (fun _ => σ) x = x ∘ σ :=
  funext fun _ => L.separate fun _ => pull_rel L _ _ _ _

lemma pull_one (x : N → X) : pullLanes L 1 x = x := pull_const L 1 x

lemma pull_pull (π σ : S → Perm N) (x : N → X) :
    pullLanes L π (pullLanes L σ x) = pullLanes L (σ * π) x := by
  funext n
  apply L.separate
  intro s
  exact L.trans (pull_rel L π _ s n)
    (L.trans (pull_rel L σ x _ _) (L.symm (pull_rel L (σ * π) x s n)))

/- As an equivalence. -/
abbrev pullEquiv (π : S → Perm N) : Perm (N → X) where
  toFun := pullLanes L π
  invFun := pullLanes L π⁻¹
  left_inv x := by rw [pull_pull, mul_inv_cancel, pull_one]
  right_inv x := by rw [pull_pull, inv_mul_cancel, pull_one]

lemma pull_related {π σ : S → Perm N} {x y : N → X} {s : S}
    (h : π s = σ s) (hxy : (repeated L N).rel s x y) :
    (repeated L N).rel s (pullLanes L π x) (pullLanes L σ y) := by
  intro n
  refine L.trans (pull_rel L _ _ _ _) ?_
  rw [h]
  exact L.trans (hxy _) (L.symm (pull_rel L _ _ _ _))

lemma pull_local (π : S → Perm N) :
    (repeated L N).Local (repeated L N) (pullLanes L π) :=
  fun _ _ _ => pull_related L rfl

lemma pull_map (f : S → T) (π : T → Perm N) (x : N → X) :
    pullLanes (L.map f) π x = pullLanes L (π ∘ f) x := by
  funext n
  apply L.separate
  intro s
  exact L.trans (pull_rel (L.map f) π x (f s) n s rfl) (L.symm (pull_rel L _ _ _ _))

lemma pull_prod (π : S → Perm N) (z : N → X × Y) :
    pullLanes (L.prod M) π z = fun n =>
      (pullLanes L π (Prod.fst ∘ z) n, pullLanes M π (Prod.snd ∘ z) n) := by
  funext n
  apply (L.prod M).separate
  intro s
  refine (L.prod M).trans (pull_rel _ _ _ s n) ((L.prod M).symm ?_)
  exact ⟨pull_rel L _ _ s n, pull_rel M _ _ s n⟩

lemma pull_atom (s : S) (π : S → Perm N) (x : N → X) :
    pullLanes (Layout.atom s X) π x = x ∘ π s :=
  funext fun n => pull_rel (Layout.atom s X) π x s n rfl

lemma pull_shared {I : Type} (f : I → S) (π : S → Perm N) (x : N → I → X) (n : N) (i : I) :
    pullLanes (Layout.shared f X) π x n i = x (π (f i) n) i :=
  pull_rel (Layout.shared f X) π x (f i) n i rfl

lemma pull_intertwine {N' : Type} (a : N' → N) {π : S → Perm N} {σ : S → Perm N'}
    (h : ∀ s i, π s (a i) = a (σ s i)) (x : N → X) (i : N') :
    pullLanes L π x (a i) = pullLanes L σ (x ∘ a) i := by
  apply L.separate
  intro s
  refine L.trans (pull_rel L _ _ s _) ?_
  rw [h]
  exact L.symm (pull_rel L σ (x ∘ a) s i)

variable {K : Type} [Field K] [Fintype N]

/- Payload of a lane-shuffled tensor power. -/
def shuffle (t : X → K) (π : S → Perm N) : (N → X) → K :=
  fun x => ∏ n, t (pullLanes L π x n)

lemma shuffle_ne {t : X → K} (ht : t ≠ 0) (π : S → Perm N) :
    shuffle L t π ≠ 0 := by
  obtain ⟨v, hv⟩ : ∃ v, t v ≠ 0 := by
    by_contra! h
    exact ht (funext h)
  obtain ⟨x, hx⟩ : ∃ x, pullLanes L π x = fun _ => v :=
    (pullEquiv L π).surjective _
  intro h
  have hz : ∏ _ : N, t v = 0 := by
    simpa only [shuffle, hx, Pi.zero_apply] using congrFun h x
  exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => hv)) hz

lemma shuffle_pure {t : X → K} (ht : L.Pure t) (π : S → Perm N) (x : N → X) :
    ∏ n, t (pullLanes L π x n) = ∏ n, t (x n) := by
  obtain ⟨b, c, f, hf, e⟩ := ht
  simp only [e, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_comm]
  conv => rhs; rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro s _
  exact Fintype.prod_equiv (π s) _ _ (fun n => hf s _ _ (pull_rel L _ _ _ n))

/- Monotonicity under restriction for the twist construction.

A single restriction works for powers shuffled by every `π`. Therefore
we can apply it in all branches of the tagged tensor, even after merging
some sites via a common map `g`. -/
lemma shuffle_res {t : X → K} {u : Y → K} [Finite X] [Finite Y]
    {B I : Type} [Finite B] [Nonempty B] [Finite I]
    (h : L.Res t M u) (π : I → S → Perm N)
    (g : S → T) (b : B → T) :
    (tagObj b ((repeated L N).map g) (fun i => shuffle L t (π i))).Res
      (tagObj b ((repeated M N).map g) (fun i => shuffle M u (π i))) := by
  let := Fintype.ofFinite X
  rw [Layout.res_iff] at h
  obtain ⟨f, hf, e⟩ := h
  let d (z : (N → X) × (N → Y)) := ∏ n, f (z.1 n, z.2 n)
  -- Power the restriction kernel (as for Layout.res_tpi).
  have hd : ((repeated L N).prod (repeated M N)).Pure d := by
    let v n (z : (N → X) × (N → Y)) := (z.1 n, z.2 n)
    have hv (n) : ((repeated L N).prod (repeated M N)).Local (L.prod M) (v n) :=
      fun _ _ _ r => ⟨r.1 n, r.2 n⟩
    exact Layout.pure_prod (fun n _ => hf.pull (hv n))
  have hmap := hd.map g
  rw [Layout.map_prod] at hmap
  apply tagObj_res _ _ _ hmap
  intro i y
  simp only [shuffle, e, Fintype.prod_sum, Finset.prod_mul_distrib]
  symm
  apply Fintype.sum_equiv (pullEquiv L (π i))
  intro x
  have hxy := (shuffle_pure (L.prod M) hf (π i) (fun n => (x n, y n))).symm
  rw [pull_prod] at hxy
  exact congrArg _ hxy

lemma shuffle_shift (t : X → K) (π σ : S → Perm N) (x : N → X) :
    shuffle L t (σ * π) x = shuffle L t π (pullLanes L σ x) := by
  rw [shuffle, shuffle, pull_pull]

lemma shuffle_const (t : X → K) (σ : Perm N) :
    shuffle L t (fun _ => σ) = tpi (fun _ : N => t) := by
  funext x
  rw [shuffle, pull_const]
  exact Equiv.prod_comp σ (fun n => t (x n))

lemma shuffle_map (t : X → K) (f : S → T) (π : T → Perm N) :
    shuffle (L.map f) t π = shuffle L t (π ∘ f) := by
  funext x
  rw [shuffle, shuffle, pull_map]

/- Separate payloads for a product. -/
lemma shuffle_prod {B I : Type} [Finite B] [Nonempty B] [Finite I] [Finite X] [Finite Y]
    (t : X → K) (u : Y → K)
    (π : I → S → Perm N) (g : S → T) (b : B → T) :
    tagObj b ((repeated (L.prod M) N).map g)
        (fun i => shuffle (L.prod M) (tmul t u) (π i)) =
      tagObj b (((repeated L N).map g).prod ((repeated M N).map g))
        (fun i => tmul (shuffle L t (π i)) (shuffle M u (π i))) := by
  refine tagObj_congr (Equiv.arrowProdEquivProdArrow N (fun _ => X) (fun _ => Y))
    (fun _ _ _ h => ⟨fun _ hs n => (h _ hs n).1, fun _ hs n => (h _ hs n).2⟩) ?_
  intro i z
  simp only [shuffle, pull_prod, tmul_apply, Finset.prod_mul_distrib]
  rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistForm.lean -/
section

/- # Twisted tensor on the plane

For a tensor `U` on two pages and any list of permutations `π`, take
a lane-shuffled power for each member of the list (shuffling at the
second-page unshared sites), then tag by list position on the controls.
Place on the plane.

Here we give the algebra underlying `t:twist`, in particular
* page factors: a tensor factor on either page contributes a plain
  tensor power; for the second page this uses a controlled permutation
  to undo the twist;
* relative permutations: grouping pairs of list choices by their
  relative permutation;
* lane change and block sums. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv

variable {K N I : Type} [Field K] {S : Finset Plane}

/- Control sites. -/
abbrev ctr (S : Finset Plane) : S → Plane := Subtype.val

/- Apply a permutation at second-page unshared sites only. -/
def action (S : Finset Plane) (σ : Perm N) : Pages S → Perm N :=
  Sum.elim (fun _ => 1) (fun _ => σ)

lemma action_mul (σ τ : Perm N) : action S (σ * τ) = action S σ * action S τ := by
  funext s
  cases s
  · exact (one_mul _).symm
  · rfl

lemma action_page1 (σ : Perm N) (x : Plane) : action S σ (page1 S x) = 1 := rfl

lemma action_page2 (σ : Perm N) (x : Plane) :
    action S σ (page2 S x) = if x ∈ S then 1 else σ := by
  split_ifs with h
  · rw [← page_eq h, action_page1]
  · rw [page2_of_notMem h]; rfl

/- Payload layout after placing on the plane. -/
abbrev placed (U : Raw K (Pages S)) (N : Type) : Layout Plane (N → U.X) :=
  (repeated U.lay N).map foldPages

lemma placed_page (f : Plane → Pages S) (hf : Function.LeftInverse foldPages f)
    (V : Raw K Plane) :
    placed (V.map f) N = repeated V.lay N := by
  change (Layout.pi (fun _ : N => V.lay.map f)).map foldPages = _
  simp only [Layout.map_pi, ← Layout.map_comp, hf.id, Layout.map_id]

variable [Fintype N] [Finite I] (π : I → Perm N)

/- Payload for a single permutation. -/
abbrev packet (U : Raw K (Pages S)) (σ : Perm N) : (N → U.X) → K :=
  shuffle U.lay U.val (action S σ)

/- Twist: packets tagged by list position, placed on the plane. -/
def twist (π : I → Perm N) (U : Raw K (Pages S)) : Obj K Plane :=
  tagObj (ctr S) (placed U N) (fun i => packet U (π i))

lemma packet_shift (U : Raw K (Pages S)) (σ τ : Perm N) (x) :
    packet U (σ * τ) x = packet U τ (pullLanes U.lay (action S σ) x) := by
  rw [packet, action_mul, shuffle_shift]

lemma packet_map (f : Plane → Pages S) (V : Raw K Plane) (σ : Perm N) :
    packet (V.map f) σ = shuffle V.lay V.val (action S σ ∘ f) :=
  shuffle_map V.lay _ _ _

variable [Nonempty ↥S]

lemma twist_ne [Nonempty I] {U : Raw K (Pages S)} (h : U.obj ≠ 0) :
    twist π U ≠ 0 :=
  (tagObj_ne _ _ _).mpr ⟨Classical.arbitrary I, shuffle_ne _ (Raw.obj_ne.mp h) _⟩

lemma twist_res {U V : Raw K (Pages S)} (h : U.obj.Res V.obj) :
    (twist π U).Res (twist π V) :=
  shuffle_res _ _ (Obj.res_obj.mp h) _ _ _

lemma twist_prod (U V : Raw K (Pages S)) :
    twist π (U.prod V) =
      tagObj (ctr S) ((placed U N).prod (placed V N))
        (fun i => tmul (packet U (π i)) (packet V (π i))) :=
  shuffle_prod U.lay V.lay _ _ _ _ _

lemma twist_one :
    twist π (Raw.one K (Pages S)) = (Raw.label K (ctr S) I).obj := by
  let V := Raw.one K Plane
  rw [← Raw.map_one (page1 S), twist, placed_page _ (fun _ => fold_page1)]
  simp_rw [packet_map, show ∀ σ : Perm N, action S σ ∘ page1 S = fun _ => 1 from fun _ => rfl,
    shuffle_const]
  rw [tagObj_const]
  change (Raw.pi (fun _ : N => V)).obj * _ = _
  simp [V]

lemma twist_factor1 (U : Raw K (Pages S)) (V : Raw K Plane) :
    twist π (U.prod (V.map (page1 S))) = twist π U * V.obj ^ Fintype.card N := by
  rw [twist_prod, placed_page _ (fun _ => fold_page1)]
  simp_rw [packet_map, show ∀ σ : Perm N, action S σ ∘ page1 S = fun _ => 1 from fun _ => rfl,
    shuffle_const]
  rw [tagObj_factor]
  congr 1
  change (Raw.pi (fun _ : N => V)).obj = _
  simp

lemma twist_factor2 (U : Raw K (Pages S)) (V : Raw K Plane) :
    twist π (U.prod (V.map (page2 S))) = twist π U * V.obj ^ Fintype.card N := by
  let τ (r : S → I) (s : Plane) := if h : s ∈ S then π (r ⟨s,h⟩) else 1
  rw [twist_prod, placed_page _ (fun _ => fold_page2)]
  symm
  rw [show V.obj ^ Fintype.card N = (Raw.pi (fun _ : N => V)).obj by simp]
  change tagObj (ctr S) (placed U N) (fun i => packet U (π i)) *
    (Raw.of (repeated V.lay N) (tpi (fun _ : N => V.val))).obj = _
  rw [← tagObj_factor]
  -- Controlled permutation at shared sites completes to a simultaneous permutation.
  apply tagObj_control (fun r => (Equiv.refl _).prodCongr (pullEquiv V.lay (τ r)))
  · intro s r r' x x' hr h
    have e : τ r s = τ r' s := by
      unfold τ
      split
      · exact congrArg π (hr _ rfl)
      · rfl
    exact ⟨h.1, pull_related _ e h.2⟩
  · intro i z
    refine congrArg (_ * ·) (show tpi _ z.2 =
      packet (V.map (page2 S)) (π i) (pullLanes _ (τ (fun _ => i)) z.2) from ?_)
    rw [packet_map, ← shuffle_shift]
    have e : τ (fun _ => i) * (action S (π i) ∘ page2 S) = fun _ => π i := by
      funext; simp [τ, action_page2]; split <;> simp
    rw [e, shuffle_const]

/- The full permutation list. -/
abbrev full (N : Type) : Perm N → Perm N := id

/- Product of a list twist and a full twist, regrouped by relative permutation.
Each group is isomorphic to the list twist of the product. -/
lemma twist_pair (U V : Raw K (Pages S)) :
    ∃ (X : Type) (_ : Finite X) (L : Layout Plane X) (t : Perm N → X → K),
      twist π U * twist (full N) V = tagObj (ctr S) L t ∧
      ∀ σ, (Raw.of L (t σ)).obj = twist π (U.prod V) := by
  let L := (placed U N).prod (placed V N)
  let t (σ : Perm N) (i : I) := tmul (packet U (π i)) (packet V (σ * π i))
  let e : Perm N × I ≃ I × Perm N := {
    toFun z := (z.2, z.1 * π z.2)
    invFun z := (z.2 * (π z.1)⁻¹, z.1)
    left_inv _ := by simp
    right_inv _ := by simp }
  refine ⟨_, inferInstanceAs (Finite (_ × (S → I))), L.prod (Layout.shared (ctr S) I),
    fun σ => tag S (t σ), ?_, ?_⟩
  · rw [← tagObj_group, twist, twist, ← tagObj_prod, ← tagObj_reindex _ _ _ e]; rfl
  · intro σ
    change tagObj (ctr S) L (t σ) = _
    rw [twist_prod]
    refine tagObj_congr
      ((Equiv.refl _).prodCongr (pullEquiv V.lay (action S σ)))
      (fun s _ _ h => ⟨h.1, ((pull_local V.lay _).map foldPages) s h.2⟩)
      (fun i z => congrArg (_ * ·) (packet_shift V σ (π i) z.2))

variable {M : Type} [Fintype M]

lemma twist_congr (U : Raw K (Pages S)) (e : N ≃ M) :
    twist (full N) U = twist (full M) U := by
  symm
  rw [twist, ← tagObj_reindex _ _ _ e.permCongr, twist]
  refine tagObj_congr (Equiv.arrowCongr e.symm (Equiv.refl _))
    (fun _ _ _ h _ hs n => h _ hs (e n)) ?_
  intro σ x
  have h (s n) :
      action S (e.permCongr σ) s (e n) = e (action S σ s n) := by
    cases s
    · rfl
    · simp [action, Equiv.permCongr_apply]
  symm
  exact Fintype.prod_equiv e _ _ (fun n => congrArg U.val (pull_intertwine _ e h x n).symm)

/- Permutations within blocks. -/
def blocks (N M : Type) : Perm N × Perm M → Perm (N ⊕ M) :=
  fun z => sumCongr z.1 z.2

lemma twist_blocks (U : Raw K (Pages S)) :
    twist (blocks N M) U = twist (full N) U * twist (full M) U := by
  unfold twist
  rw [← tagObj_prod]
  refine tagObj_congr (Equiv.sumArrowEquivProdArrow N M U.X)
    (fun _ _ _ h => ⟨fun _ hs n => h _ hs (.inl n), fun _ hs m => h _ hs (.inr m)⟩) ?_
  intro σ x
  rw [packet, shuffle, Fintype.prod_sum_type, tmul_apply]
  congr 1
  · have h (s n) :
        action S (blocks N M σ) s (.inl n) = .inl (action S σ.1 s n) := by
      cases s <;> rfl
    exact Finset.prod_congr rfl (fun n _ => congrArg U.val (pull_intertwine _ Sum.inl h x n))
  · have h (s m) :
        action S (blocks N M σ) s (.inr m) = .inr (action S σ.2 s m) := by
      cases s <;> rfl
    exact Finset.prod_congr rfl (fun m _ => congrArg U.val (pull_intertwine _ Sum.inr h x m))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistTagPrice.lean -/
section

/- # Pricing a tagged family

* Lower bound for equal-priced payloads: the common price plus the
  price of the tag. This is the uniform-probability instance of `CopyLaw`.
* Upper bound on a union via some member of a partition. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K S B X I : Type} [Field K] [Finite B] [Finite X]

lemma tagObj_eq_stamp [Fintype I] (b : B → S) (L : Layout S X) (t : I → X → K) :
    tagObj b L t = (stamp L t b).obj := by
  unfold stamp tagObj
  congr 2
  funext z
  simp [tag, finsum_eq_sum_of_fintype]

variable [Nonempty B] [Finite I]

/- If each branch is nonzero of price `r`, the tagged tensor costs at
least `r` plus the price of an independent diagonal on `b`. -/
lemma tag_lower [PriceCorrespondence] (copy : CopyLaw) [Nonempty I]
    (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (b : B → S) (L : Layout S X)
    (t : I → X → K) (r : ℝ) (hne : ∀ i, (Raw.of L (t i)).obj ≠ 0)
    (he : ∀ i, p (Raw.of L (t i)).obj = r) :
    p.width b * bits I + r ≤ p (tagObj b L t) := by
  let := Fintype.ofFinite I
  let M := Layout.shared b I
  let d i : (B → I) → K := fun z => if z = fun _ => i then 1 else 0
  let u i := tmul (t i) (d i)
  have hd (i) : (Raw.of M (d i)).obj ≠ 0 :=
    Raw.obj_ne.mpr fun h =>
      one_ne_zero ((show d i (fun _ => i) = 1 from ite_eq_left rfl).symm.trans (congrFun h _))
  have hu (i) : u i ≠ 0 :=
    (Raw.obj_ne (r := (Raw.of L (t i)).prod (Raw.of M (d i)))).mp
      (mul_ne_zero (hne i) (hd i))
  have cost (i) : p (Raw.of (L.prod M) (u i)).obj = r := by
    have hd0 : p (Raw.of M (d i)).obj = 0 :=
      p.pure_cost _ (Layout.pure_eq M.local_id (M.local_const _ _))
    change p ((Raw.of L (t i)).obj * (Raw.of M (d i)).obj) = _
    rw [p.mul (hne i) (hd i), hd0, he, add_zero]
  have atTag (i : I) (z) (hz : u i z ≠ 0) : z.2 = fun _ => i := by
    by_contra h
    exact hz (by simp [u, d, h])
  have read (c) : Reads (L.prod M) u (b c) := by
    intro i j x y hx hy h
    have := h.2 c rfl
    rwa [atTag _ _ hx, atTag _ _ hy] at this
  rw [tagObj_eq_stamp]
  let w := (Fintype.card I : ℝ)⁻¹
  have hc : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have avg (x : ℝ) : ∑ _i : I, w * x = x := by simp [w, hc]
  let q : Rates K S := ⟨_, PriceCorrespondence.rates p⟩
  have h : p.width b * (-(∑ _i : I, w * Real.logb 2 w)) +
      ∑ i, w * p (Raw.of (L.prod M) (u i)).obj ≤ p (stamp L t b).obj :=
    (copy q (L.prod M) u b read).2 (fun _ => w) (fun _ => inv_nonneg.mpr (by positivity))
      (fun i _ => hu i) (by simpa using avg 1)
  simp only [cost, avg] at h
  simpa [w, bits, Nat.card_eq_fintype_card, Real.logb_inv] using h

/- Keep a high-price part of a partition of the tag values, losing at most width
times the log number of parts. The tag alphabet in the conclusion is the part itself. -/
lemma tag_partition {F D : Type} [Finite F] [Nonempty F] [Finite D] [Nonempty D]
    (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K S) (b : B → S) (L : Layout S X)
    (t : I → X → K) (f : I → F) (sites : D → S)
    (hs : (L.prod (Layout.shared b I)).supp ⊆ Set.range sites)
    (hne : tagObj b L t ≠ 0) :
    ∃ a : F,
      tagObj b L (fun i : {i // f i = a} => t i) ≠ 0 ∧
      p (tagObj b L t) ≤
        p (tagObj b L (fun i : {i // f i = a} => t i)) + p.width sites * bits F := by
  let := Fintype.ofFinite F
  let u (a : F) := tag B (fun i => if f i = a then t i else 0)
  let c := Classical.arbitrary B
  have h : tag B t = ∑ a, u a := by
    funext (x, r)
    simp only [u, Finset.sum_apply, tag_formula _ _ _ c]
    split
    · simp [ite_apply]
    · simp
  unfold tagObj at hne ⊢
  rw [h] at hne ⊢
  obtain ⟨a, nz, ha⟩ := p.sum_hit _ _ _ hs hne
  -- The a-tag part pads locally to the summand `u a`.
  let Ia := {i // f i = a}
  let e (z : X × (B → Ia)) : X × (B → I) := (z.1, fun c => z.2 c)
  have he : (L.prod (Layout.shared b Ia)).Local (L.prod (Layout.shared b I)) e :=
    fun _ _ _ h => ⟨h.1, fun _ h' => congrArg Subtype.val (h.2 _ h')⟩
  have inj : Function.Injective e :=
    fun _ _ h => Prod.ext (congrArg (@Prod.fst X (B → I)) h)
      (funext fun c => Subtype.ext (congrFun (congrArg Prod.snd h) c))
  have on (z) : u a (e z) = tag B (fun i : Ia => t i) z := by
    rcases z with ⟨x, r⟩
    simp only [u, e, tag_formula _ _ _ c, Subtype.val_inj, (r c).property, ite_true]
  have off : ∀ z ∉ Set.range e, u a z = 0 := by
    rintro ⟨x, r⟩ hr
    rw [show u a _ = _ from tag_formula _ x r c]
    split
    · next h =>
        split
        · next h' =>
            exact (hr ⟨(x, fun _ => ⟨r c, h'⟩), Prod.ext rfl (funext h).symm⟩).elim
        · rfl
    · rfl
  have res := (tensorClass_eq.mp (tensorClass_embed he inj on off)).1
  exact ⟨a, res.ne nz, ha.trans (by gcongr; exact p.res res)⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/Routing.lean -/
section

/- # Routing labels

If two diagonals share a site, they supply a diagonal on the
union simply by local enforcement of equality. In particular
a tensor on the pair of pages is supplied by a product of two
single-page tensors. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K X I J : Type} [Field K]

/- Joining diagonals by local equality. -/
lemma label_join [Finite I] [Finite J] (f : I → X) (g : J → X)
    (D : Type) [Finite D] {i : I} {j : J} (h : f i = g j) :
    ((Raw.label K f D).obj * (Raw.label K g D).obj).Res
      (Raw.label K (Sum.elim f g) D).obj := by
  let L := Layout.shared (Sum.elim f g) D
  rw [← Raw.prod_obj, Obj.res_obj]
  let u := tmul (shared I D K) (shared J D K)
  let e (x : I ⊕ J → D) := (x ∘ Sum.inl, x ∘ Sum.inr)
  let test (x : I ⊕ J → D) := if x (.inl i) = x (.inr j) then (1 : K) else 0
  have ht : L.At (f i) test := fun _ _ r => by
    unfold test
    rw [r (.inl i) rfl, r (.inr j) h]
  change ((Layout.shared f D).prod (Layout.shared g D)).Res u L (shared (I ⊕ J) D K)
  suffices shared (I ⊕ J) D K = fun x => u (e x) * test x by
    rw [this]
    exact Layout.res_pull_mul _ (fun _ _ _ r =>
      ⟨fun a => r (.inl a), fun b => r (.inr b)⟩) ht.pure
  funext x
  have eq : (∀ a b, x a = x b) ↔
      (∀ a b, x (.inl a) = x (.inl b)) ∧
      (∀ a b, x (.inr a) = x (.inr b)) ∧ x (.inl i) = x (.inr j) := by
    refine ⟨fun g => ⟨fun _ _ => g .., fun _ _ => g .., g ..⟩, ?_⟩
    rintro ⟨g₁, g₂, g₃⟩
    have hh : ∀ a, x a = x (.inl i) :=
      Sum.rec (fun _ => g₁ ..) (fun _ => (g₂ _ j).trans g₃.symm)
    exact fun a b => (hh a).trans (hh b).symm
  simp only [u, e, tmul_apply, shared, eq, test, Function.comp_apply,
    and_assoc, ite_mul, zero_mul, one_mul, ← ite_and]

lemma edge_route (a b c : X) (D : Type) [Finite D] [Nonempty D] :
    ((Raw.edge K a b D).obj * (Raw.edge K c b D).obj).Res (Raw.edge K a c D).obj := by
  simp only [Raw.edge_label]
  refine Obj.Res.trans (label_join _ _ D (i := true) (j := true) ?_) (Raw.label_drop K ?_)
  · rfl
  rintro _ ⟨t, rfl⟩
  cases t
  · exact ⟨.inl false, rfl⟩
  · exact ⟨.inr false, rfl⟩

lemma supply_pages {S : Finset Plane} [Nonempty ↥S] (x : Obj K (Pages S)) :
    ∃ y z, (Obj.map (page1 S) y * Obj.map (page2 S) z).Res x := by
  by_cases hx : x = 0
  · subst x
    exact ⟨1, 1, Obj.Res.zero _⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  have : Nonempty r.X := ⟨(r.exists_ne hx).choose⟩
  let a := Classical.arbitrary ↥S
  have : Finite r.lay.supp := r.lay.finite_supp
  let f : Option r.lay.supp → Plane := (Option.elim · a.val (fun s => foldPages s.val))
  let y := (Raw.label K f r.X).obj
  refine ⟨y, y, ?_⟩
  simp only [y, ← Raw.map_obj, Raw.map_label]
  refine Obj.Res.trans (label_join _ _ _ (i := none) (j := none) ?_) (r.format _ ?_)
  · exact page_eq a.property
  · intro s hs
    cases s with
    | inl b => exact ⟨.inl (some ⟨_, hs⟩), rfl⟩
    | inr b => exact ⟨.inr (some ⟨_, hs⟩), page2_of_notMem b.property⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistCost.lean -/
section

/- # Twist cost at finite lanes

`cost p π` on a nonzero two-page tensor: price after twisting by the
given list `π`, net of an independent diagonal on the controls with
dimension equal to the list length. Here we prove the key inequalities
for `t:twist`:

* list comparison and subadditivity (both from the single argument
  `cost_pair` grouping by relative permutation);
* superadditivity in lane count. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K N I : Type} [Field K] {S : Finset Plane} [Fintype N] [Finite I]
variable (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane) (π : I → Perm N)

/- Cost of list twist, net of independent permutation label.
At zero we set this to zero. -/
def cost (x : Obj K (Pages S)) : ℝ :=
  if x = 0 then 0 else p (twist π (Quotient.out x)) - wid p S * bits I

lemma cost_zero : cost p π (0 : Obj K (Pages S)) = 0 := ite_eq_left rfl

variable [Nonempty ↥S]

lemma cost_eq {U : Raw K (Pages S)} (h : U.obj ≠ 0) :
    cost p π U.obj = p (twist π U) - wid p S * bits I := by
  have hout : (Quotient.out U.obj).obj = U.obj := Quotient.out_eq _
  have he : p (twist π (Quotient.out U.obj)) = p (twist π U) :=
    le_antisymm (p.res (twist_res π (by rw [hout]; exact Obj.Res.refl _))) (p.res (twist_res π (by rw [hout]; exact Obj.Res.refl _)))
  rw [cost, ite_eq_right h, he]

variable [Nonempty I]

lemma cost_one : cost p π (1 : Obj K (Pages S)) = 0 := by
  rw [← Raw.one_obj, cost_eq p π one_ne_zero, twist_one, p.label]
  exact sub_self _

omit [Nonempty I] in
private lemma res_ne {x y : Obj K (Pages S)} (h : x.Res y) (hy : y ≠ 0) :
    cost p π y ≤ cost p π x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  rw [cost_eq p π hy, cost_eq p π (h.ne hy)]
  gcongr
  exact p.res (twist_res π h)

lemma cost_nonneg (x : Obj K (Pages S)) : 0 ≤ cost p π x := by
  obtain rfl | hx := eq_or_ne x 0
  · exact (cost_zero p π).ge
  · simpa only [cost_one] using res_ne p π (Obj.Res.one hx) one_ne_zero

lemma cost_res {x y : Obj K (Pages S)} (h : x.Res y) : cost p π y ≤ cost p π x := by
  obtain rfl | hy := eq_or_ne y 0
  · exact (cost_zero p π).le.trans (cost_nonneg p π x)
  · exact res_ne p π h hy

lemma cost_factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
    {f} (hf : f = page1 S ∨ f = page2 S) :
    cost p π (x * Obj.map f y) = cost p π x + Fintype.card N * p y := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  have h : (U.prod (V.map f)).obj ≠ 0 := by simpa using And.intro hx hy
  have eq : twist π (U.prod (V.map f)) = twist π U * V.obj ^ Fintype.card N := by
    rcases hf with rfl | rfl
    · exact twist_factor1 π U V
    · exact twist_factor2 π U V
  rw [← Raw.map_obj, ← Raw.prod_obj, cost_eq p π h, eq,
    p.mul (twist_ne π hx) (pow_ne_zero _ hy), p.pow, cost_eq p π hx]
  ring

lemma cost_bound (x : Obj K (Pages S)) :
    ∃ C : ℝ, ∀ (N : Type) [Fintype N], cost p (full N) x ≤ Fintype.card N * C := by
  obtain rfl | hx := eq_or_ne x 0
  · exact ⟨0, by simp [cost_zero]⟩
  obtain ⟨y, z, h⟩ := supply_pages x
  obtain ⟨hy, hz⟩ := mul_ne_zero_iff.mp (h.ne hx)
  refine ⟨p y + p z, ?_⟩
  intro M _
  have a := cost_factor (S := S) (y := y) p (full M) one_ne_zero (by simpa using hy) (.inl rfl)
  rw [one_mul, cost_one, zero_add] at a
  apply (cost_res p _ h).trans
  rw [cost_factor _ _ hy (by simpa using hz) (.inr rfl), a, mul_add]

section LaneChange

variable {M : Type} [Fintype M]

lemma cost_congr (x : Obj K (Pages S)) (e : N ≃ M) :
    cost p (full N) x = cost p (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · rw [hx, cost_zero, cost_zero]
  rw [cost_eq _ _ hx, cost_eq _ _ hx, twist_congr U e,
    bits, bits, Nat.card_congr e.permCongr]

lemma cost_blocks (x : Obj K (Pages S)) :
    cost p (blocks N M) x = cost p (full N) x + cost p (full M) x := by
  obtain ⟨U, rfl⟩ := x.exists_rep
  by_cases hx : U.obj = 0
  · simp [hx, cost_zero]
  simp only [cost_eq _ _ hx, twist_blocks]
  rw [p.mul (twist_ne _ hx) (twist_ne _ hx), bits_prod]
  ring

end LaneChange

variable [PriceCorrespondence] (copy : CopyLaw)
include copy

/- Subadditivity with possibly shorter list (or repetitions) in the first factor.
Groups of pairs with the same relative permutation are isomorphic to the list twist
of the product. Apply the price lower bound on such a tagged family. -/
lemma cost_pair (x y : Obj K (Pages S)) :
    cost p π (x * y) ≤ cost p π x + cost p (full N) y := by
  obtain rfl | hx := eq_or_ne x 0
  · simpa [cost_zero] using cost_nonneg p (full N) y
  obtain rfl | hy := eq_or_ne y 0
  · simpa [cost_zero] using cost_nonneg p π x
  obtain ⟨U, rfl⟩ := x.exists_rep
  obtain ⟨V, rfl⟩ := y.exists_rep
  obtain ⟨X, _, L, t, htag, ht⟩ := twist_pair π U V
  have hn : (U.prod V).obj ≠ 0 := mul_ne_zero hx hy
  have h : wid p S * bits (Perm N) + p (twist π (U.prod V)) ≤
      p (twist π U) + p (twist (full N) V) := by
    apply le_trans _ (p.mul_le _ _)
    rw [htag]
    exact tag_lower copy p _ _ _ _
      (fun σ => by rw [ht]; exact twist_ne π hn) (fun σ => congrArg _ (ht σ))
  rw [← Raw.prod_obj, cost_eq _ _ hn, cost_eq _ _ hx, cost_eq _ _ hy]
  linarith only [h]

lemma cost_list_le (x : Obj K (Pages S)) :
    cost p π x ≤ cost p (full N) x := by
  simpa only [one_mul, cost_one, zero_add] using cost_pair p π copy 1 x

lemma cost_add (x : Obj K (Pages S)) (m n : ℕ) :
    cost p (full (Fin m)) x + cost p (full (Fin n)) x ≤ cost p (full (Fin (m + n))) x := by
  rw [← cost_blocks, ← cost_congr p x finSumFinEquiv]
  exact cost_list_le p _ copy x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistLimit.lean -/
section

/- # Twist limit

Fekete's lemma and passage to the limit finish `t:twist`. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

variable {K : Type} [Field K] {S : Finset Plane} (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane)

/- Twist price. -/
def twistPrice (x : Obj K (Pages S)) : ℝ :=
  -sInf ((fun n => -cost p (full (Fin n)) x / n) '' Set.Ici 1)

variable [PriceCorrespondence] [Nonempty ↥S] (copy : CopyLaw)
include copy

/- The net cost per lane tends to the twist price, and is bounded above by it. -/
lemma twistPrice_limit (x : Obj K (Pages S)) :
    Tendsto (fun n => cost p (full (Fin n)) x / n) atTop (𝓝 (twistPrice p x)) ∧
      ∀ n, 0 < n → cost p (full (Fin n)) x / n ≤ twistPrice p x := by
  obtain ⟨C, hC⟩ := cost_bound p x
  have hb : BddBelow (Set.range fun n => -cost p (full (Fin n)) x / n) := by
    refine ⟨min (-C) 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    refine (min_le_left _ _).trans ?_
    dsimp only
    rw [neg_div, neg_le_neg_iff, div_le_iff₀' (by positivity : 0 < (n:ℝ))]
    simpa using hC (Fin n)
  have hs : Subadditive (fun n => -cost p (full (Fin n)) x) := by
    intro m n
    simpa only [← neg_add, neg_le_neg_iff] using cost_add p copy x m n
  rw [show twistPrice p x = -hs.lim by rw [twistPrice, Subadditive.lim]]
  constructor
  · simpa only [neg_div, neg_neg] using (hs.tendsto_lim hb).neg
  · intro n hn
    rw [← neg_le_neg_iff, neg_neg, ← neg_div]
    exact hs.lim_le_div hb hn.ne'

lemma cost_le {N I : Type} [Fintype N] [Nonempty N] [Finite I] [Nonempty I]
    (π : I → Perm N) (x : Obj K (Pages S)) :
    cost p π x ≤ Fintype.card N * twistPrice p x := by
  apply (cost_list_le p π copy x).trans
  rw [cost_congr p x (Fintype.equivFin N)]
  exact (div_le_iff₀' (by positivity)).mp ((twistPrice_limit p copy x).2 _ Fintype.card_pos)

lemma twistPrice_laws : CoreLaws p (twistPrice (S := S) p) := by
  have lim := fun x : Obj K (Pages S) => (twistPrice_limit p copy x).1
  have factor {x : Obj K (Pages S)} {y} (hx : x ≠ 0) (hy : y ≠ 0)
      {f} (hf : f = page1 S ∨ f = page2 S) :
      twistPrice p (x * Obj.map f y) = twistPrice p x + p y := by
    refine tendsto_nhds_unique (lim _) (((lim x).add_const _).congr' ?_)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [cost_factor _ _ hx hy hf, Fintype.card_fin, add_div, mul_div_cancel_left₀]
    positivity
  exact {
    zero := tendsto_nhds_unique (lim _) (by simp [cost_zero])
    one := tendsto_nhds_unique (lim _) (by simp [cost_one])
    res := fun h => le_of_tendsto_of_tendsto' (lim _) (lim _) fun n =>
      div_le_div_of_nonneg_right (cost_res p _ h) (Nat.cast_nonneg _)
    mul_le := fun x y => le_of_tendsto_of_tendsto' (lim _) ((lim x).add (lim y)) fun n => by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (cost_pair p _ copy _ _) (Nat.cast_nonneg _)
    mul_page1 := fun hx hy => factor hx hy (.inl rfl)
    mul_page2 := fun hx hy => factor hx hy (.inr rfl) }

variable {A : Type} [Finite A]

omit copy [PriceCorrespondence] in
/- For a label on two pages the twist is the mirror tensor. -/
lemma twist_mirror (a : A → Plane) (b : Plane) (hb : b ∉ S) (D : Type) [Finite D] (n : ℕ) :
    twist (full (Fin n)) (Raw.label K (double a b S) D) = (mirrorRaw K a b S D n).obj := by
  rw [twist, mirrorRaw, ← tagObj_eq_stamp]
  apply tagObj_congr (Equiv.piComm (fun (_ : Fin n) (_ : Option A) => D))
  · intro s x y h i hi
    have e : s = foldPages (double a b S i) := by
      rw [hi]; cases i <;> simp [double]
    exact funext fun k => h _ e.symm k i rfl
  · intro σ x
    let y := pullLanes (Layout.shared (double a b S) D) (action S σ) x
    change (∏ k, shared (Option A) D K (y k)) = _
    have cond (z : Option A → D) : (∀ i j, z i = z j) ↔ ∀ i, z none = z (some i) := by
      refine ⟨fun h i => h .., fun h i j => ?_⟩
      have h' (i) : z none = z i := by cases i; rfl; exact h _
      exact (h' i).symm.trans (h' j)
    simp only [shared, cond, y, pull_shared, double, Option.elim_none, Option.elim_some,
      Function.comp_apply, action_page1, Perm.one_apply, action_page2, ite_eq_right hb,
      Finset.prod_boole, Finset.mem_univ, forall_true_left, funext_iff]
    exact if_congr forall_comm rfl rfl

lemma mirror_limit (a : A → Plane) (b : Plane) (hb : b ∉ S)
    (D : Type) [Finite D] [Nonempty D] :
    Tendsto (fun n => (p (mirrorRaw K a b S D n).obj -
      wid p S * bits (Equiv.Perm (Fin n))) / n) atTop
      (𝓝 (twistPrice p (Raw.label K (double a b S) D).obj)) :=
  (twistPrice_limit p copy _).1.congr (fun n => by
    rw [cost_eq _ _ (Raw.label_ne _ _ _), twist_mirror _ _ hb])

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistControlled.lean -/
section

/- # Controlled vector tensors and word types

We view a controlled vector as a special case of a tagged tensor.
We describe its powers (vector entries indexed by words, tag words
copied on the controls) and select a type of tag word retaining nearly
the full price. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

variable {K I X N C : Type} [Field K] (S : Finset Plane)

/- Controlled-vector tensor: payload vector at the tip, tag on controls. -/
def cv [Finite I] [Finite X] (v : I → X → K) : Obj K Plane :=
  tagObj (ctr S) (Layout.atom tip X) v

/- Successive lanes of controlled vectors for a list `w` of tag words. -/
def expand [Fintype N] (v : I → X → K) (w : C → N → I) : C → (N → X) → K :=
  fun c => tpi (fun n => v (w c n))

variable [Finite X] [Nonempty ↥S] (v : I → X → K)

lemma cv_pow [Finite I] (N : Type) [Fintype N] :
    cv S (expand v (id : (N → I) → (N → I))) = cv S v ^ Fintype.card N := by
  unfold cv
  rw [← tagObj_pow]
  exact tagObj_congr (Equiv.refl _) (fun _ _ _ h n hs => congrFun (h hs) n) (fun _ _ => rfl)

/- Use the word list in a number of blocks, choosing independently in each. -/
def blocksList (A : Type) (w : C → N → I) : (A → C) → (A × N) → I :=
  fun c an => w (c an.1) an.2

lemma cv_blocks [Finite C] [Fintype N] (A : Type) [Fintype A] (w : C → N → I) :
    cv S (expand v (blocksList A w)) = cv S (expand v w) ^ Fintype.card A := by
  rw [← cv_pow]
  unfold cv
  refine tagObj_congr (Equiv.curry _ _ _) (fun _ _ _ h hs => congrArg _ (h hs)) ?_
  intro c x
  simp only [expand, tpi_apply, Fintype.prod_prod_type]
  rfl

lemma inhabited_of_cv [Finite I] (h : cv S v ≠ 0) : Nonempty I := by
  obtain ⟨i, _⟩ := (tagObj_ne _ _ _).mp h
  exact ⟨i⟩

variable [Finite I]

/- Type fiber. -/
abbrev WordsOf {n : ℕ} (t : I → Fin (n+1)) :=
  {x : Fin n → I // wordType x = t}

/- The controlled-vector power restricted to one type. -/
def cvType {n : ℕ} (t : I → Fin (n+1)) :=
  cv S (expand v (Subtype.val : WordsOf t → Fin n → I))

open Filter

/- Select a high-price type. -/
lemma cv_select (h : cv S v ≠ 0) (p : OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K Plane) {ε : ℝ} (hε : 0 < ε) :
    ∃ (n : ℕ) (_ : 0 < n) (t : I → Fin (n+1)),
      Nonempty (WordsOf t) ∧
      n * (p (cv S v) - ε) ≤ p (cvType S v t) := by
  let sites : Option S → Plane := (Option.elim · tip (ctr S))
  have hw := p.width_nonneg sites
  let δ : ℝ := ε / (1 + p.width sites)
  have hδ : 0 < δ := by unfold δ; positivity
  have he : p.width sites * δ ≤ ε := by
    calc
      _ ≤ (1 + p.width sites) * δ := by linarith
      _ = ε := by unfold δ; field_simp
  obtain ⟨n, hn, hb⟩ := ((eventually_gt_atTop 0).and (eventually_bits_types I hδ)).exists
  let L := Layout.atom tip (Fin n → X)
  let u := expand v (id : (Fin n → I) → _)
  have hu : tagObj (ctr S) L u = cv S v ^ n := by
    simpa only [cv, Fintype.card_fin] using cv_pow S v (Fin n)
  have hs : (L.prod (Layout.shared (ctr S) (Fin n → I))).supp ⊆ Set.range sites := by
    rintro s ⟨_, _, hs⟩
    by_contra h
    exact hs ⟨fun e => (h ⟨none, e.symm⟩).elim, fun i e => (h ⟨some i, e.symm⟩).elim⟩
  obtain ⟨t, hz, ht⟩ := tag_partition p _ _ u wordType _ hs (by rw [hu]; exact pow_ne_zero _ h)
  refine ⟨n, hn, t, inhabited_of_cv S _ hz, ?_⟩
  rw [hu, p.pow] at ht
  have hb' : p.width sites * bits (I → Fin (n+1)) ≤ ε * n := by
    apply (mul_le_mul_of_nonneg_left hb hw).trans
    rw [← mul_assoc]
    gcongr
  change _ ≤ p (cvType S v t) + _ at ht
  linarith only [hb', ht]

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/TwistMatching.lean -/
section

/- # Pairing word choices through a permutation

The payload of a twisted wire is a permutation of lanes between its
ends. We show that applying fixed linear maps from each side can
produce controlled vectors at both ends. Moreover the word choices
at each side are independent. The pair of word choices is used as
the list index so we retain exactly these choices as tags. -/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice
open scoped Classical

open Equiv

variable {K N D I X : Type} [Field K] {S : Finset Plane}

/- Wire between copies of the tip. -/
abbrev spanWire (K : Type) [Field K] (S : Finset Plane) (D : Type) [Finite D] :=
  Raw.edge K (page1 S tip) (page2 S tip) D

section Contract

variable [Fintype N] [Fintype D] (htip : tip ∉ S)
include htip

/- Contract fixed linear forms on the left and right ends of the wire lanes. -/
lemma contract_packet (σ : Perm N) (l r : N → D → K) :
    ∑ z : N → D × D, packet (spanWire K S D) σ z *
      (∏ n, l n (z n).1 * r n (z n).2) =
        ∏ n, ∑ d : D, l n d * r (σ n) d := by
  have h (n) :
      ∑ d : D, l n d * r (σ n) d =
        ∑ z : D × D, wire D K z * (l n z.1 * r (σ n) z.2) := by
    simp [Fintype.sum_prod_type, wire]
  simp_rw [h]
  rw [Fintype.prod_sum]
  let L := Layout.wire (page1 S tip) (page2 S tip) D
  apply Fintype.sum_equiv (pullEquiv L (action S σ))
  intro z
  -- The payloads agree exactly at the permuted coordinates.
  rw [Finset.prod_mul_distrib (f := fun n => wire D K _)]
  apply congrArg (_ * ·)
  have eq (n) : (pullEquiv L (action S σ)) z n = ((z n).1, (z (σ n)).2) := by
    apply Prod.ext
    · exact (pull_rel L (action S σ) z (page1 S tip) n).1 rfl
    · have := (pull_rel L (action S σ) z (page2 S tip) n).2 rfl
      rw [action_page2, ite_eq_right htip] at this
      exact this
  simp only [eq, Finset.prod_mul_distrib]
  rw [Equiv.prod_comp σ (fun n => r n (z n).2)]

/- Suppose we can pick a permutation for each pair of words, so that on
each matched pair of lanes the wire contracts to the outer product of
the desired vectors (using fixed maps `l`, `r`). Then the twist by this
list maps to two copies of the controlled-vector tensor. -/
lemma match_cv {C : Type} [Finite C] [Finite X] [Nonempty ↥S]
    (v : I → X → K) (w : C → N → I) (π : C × C → Perm N)
    (l r : N → X → D → K)
    (h : ∀ c n x y,
      ∑ d : D, l n x d * r (π c n) y d = v (w c.1 n) x * v (w c.2 (π c n)) y) :
    (twist π (spanWire K S D)).Res (cv S (expand v w) ^ 2) := by
  let f (p : (N → D × D) × (N → X) × (N → X)) :=
    ∏ n, l n (p.2.1 n) (p.1 n).1 * r n (p.2.2 n) (p.1 n).2
  -- Payload coordinates are all at the tip after placing.
  let M := Layout.atom tip (N → X)
  have hf : ((placed (spanWire K S D) N).prod (M.prod M)).At tip f := by
    intro p q e
    apply congrArg f
    refine Prod.ext (funext fun n => ?_) (Prod.ext (e.2.1 rfl) (e.2.2 rfl))
    exact Prod.ext ((e.1 _ fold_page1 n).1 rfl) ((e.1 _ fold_page2 n).2 rfl)
  rw [twist, pow_two, cv, ← tagObj_prod]
  refine tagObj_res _ _ _ hf.pure ?_
  rintro c ⟨x, y⟩
  symm
  refine (contract_packet htip (π c) (fun n => l n (x n)) (fun n => r n (y n))).trans ?_
  simp only [h, Finset.prod_mul_distrib, tmul_apply, expand, tpi_apply]
  rw [Equiv.prod_comp (π c) (fun n => v (w c.2 n) (y n))]

end Contract

/- Blocks on each side, indexed by `A`; a word in each block, all of one
fixed type. For each letter `i`, prescribe a permutation on blocks. Pair
the lanes, matching letters, and for each matched pair matching blocks
according to that letter's permutation. -/
lemma lane_pairing {A : Type} {n : ℕ} {t : I → Fin (n+1)} [Nonempty (WordsOf t)]
    (τ : I → Perm A) (left right : A → WordsOf t) :
    ∃ σ : Perm (A × Fin n), ∀ z,
      (right (σ z).1).val (σ z).2 = (left z.1).val z.2 ∧
      (σ z).1 = τ ((left z.1).val z.2) z.1 := by
  -- First order all blocks according to one reference word.
  let base := Classical.arbitrary (WordsOf t)
  choose l hl using fun a => perm_of_wordType_eq ((left a).property.trans base.property.symm)
  choose r hr using fun a => perm_of_wordType_eq (base.property.trans (right a).property.symm)
  -- In this ordering we simply change the block coordinate according
  -- to the common letter at the current within-block position.
  let middle : Perm (A × Fin n) :=
    (Equiv.prodComm ..).trans <|
      ((Equiv.refl _).prodShear (τ ∘ base.val)).trans (Equiv.prodComm ..)
  refine ⟨((Equiv.refl _).prodShear l).trans
    (middle.trans ((Equiv.refl _).prodShear r)), ?_⟩
  rintro ⟨a, j⟩
  rw [← hl]
  exact ⟨hr _ _, rfl⟩

/- Two independent systems of blocks of controlled vectors from a twist
of dimension `2 * card X` wire. For each block at each end choose any
word of the type `t`, with no constraint between choices. -/
lemma systems [Finite K] [Nonempty ↥S] [Finite I] [Finite X] (htip : tip ∉ S)
    (v : I → X → K) {n : ℕ} (t : I → Fin (n+1)) [Nonempty (WordsOf t)] :
    ∃ (A : Type) (_ : Fintype A) (_ : Nonempty A)
      (π : (A → WordsOf t) × (A → WordsOf t) → Perm (A × Fin n)),
      (twist π (spanWire K S (X ⊕ X))).Res ((cvType S v t ^ Fintype.card A) ^ 2) := by
  let := Fintype.ofFinite X
  -- Blocks indexed by all square matrices (so here finite field matters).
  let A := X → X → K
  let := Fintype.ofFinite A
  -- No need for Hall's theorem: paired matrices just have to sum
  -- to the outer product. This gives a manifest bijection per letter.
  let τ (i : I) : Perm A := Equiv.subLeft (fun x y => v i x * v i y)
  choose π hπ using fun c : (A → WordsOf t) × (A → WordsOf t) =>
    lane_pairing τ c.1 c.2
  refine ⟨A, inferInstance, inferInstance, π, ?_⟩
  rw [cvType, ← cv_blocks]
  -- Left and right maps in blocks a,b respectively are [I,a] and [bᵀ,I].
  let δ (x y : X) := if x = y then (1 : K) else 0
  let l (a : A) (x : X) := Sum.elim (δ x) (a x)
  let r (b : A) (y : X) := Sum.elim (fun x => b x y) (δ y)
  have contract (a b : A) (x y : X) :
      ∑ d, l a x d * r b y d = b x y + a x y := by
    simp [Fintype.sum_sum_type, l, r, δ]
  refine match_cv htip _ _ _ (fun z => l z.1) (fun z => r z.1) ?_
  intro c z x y
  simp only [contract, blocksList]
  rw [(hπ c z).1, (hπ c z).2]
  exact sub_add_cancel _ _

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Twist

end

end

/- OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Probes/Integrable.lean -/
section

/- # Probe cost bounds involve convergent integrals

Probe profiles are bounded and vanish near zero, so integrable even
against the limiting measure `radial`. -/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory

theorem IsProbe.integrable {f : PL} (hf : IsProbe f) : Integrable f radial := by
  obtain ⟨c, hc⟩ := hf.bounded
  refine (integrableOn_iff_integrable_of_support_subset Set.Subset.rfl).mp ?_
  refine .of_bound (radial_lt_top ?_) f.continuous.aestronglyMeasurable c
    (.of_forall fun P ↦ ?_)
  · exact hf.vanishes.mono fun _ h ↦ not_not.mpr h
  · simpa only [Real.norm_of_nonneg (hf.nonneg P)] using hc P

theorem IsProbe.integrable_deficit {f : PL} (hf : IsProbe f) {g : Plane → ℝ}
    (hg : Measurable g) (hg0 : ∀ P, 0 ≤ g P) :
    Integrable (fun P ↦ max (f P - g P) 0) radial :=
  hf.integrable.mono_nonneg
    ((f.continuous.measurable.sub hg).max measurable_const).aestronglyMeasurable
    (.of_forall fun _ ↦ le_max_right _ _)
    (.of_forall fun P ↦ max_le (sub_le_self _ (hg0 P)) (hf.nonneg P))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Probes

end

end
