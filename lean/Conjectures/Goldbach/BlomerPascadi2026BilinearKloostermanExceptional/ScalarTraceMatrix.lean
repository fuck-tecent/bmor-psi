import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.GroupedFourthBound
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.AnchoredQuarticTuples
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Trace

section

open scoped BigOperators

namespace BlomerPascadiResearch

def traceCoordinates (q d : ℕ) (t : (Fin 3 → ℤ) × ZMod d) : ZMod d × (ZMod q × ZMod q) :=
  (t.2, ((t.1 0 * t.1 1 * t.1 2 - t.1 0 - t.1 2 : ℤ) : ZMod q),
    ((2 - (t.1 0 + t.1 2) * t.1 1 : ℤ) : ZMod q))

noncomputable def traceClassSum (q d H : ℕ) (s : Finset ((Fin 3 → ℤ) × ZMod d))
    (a : (Fin 3 → ℤ) × ZMod d → ℂ) (w : ℤ → ℂ) : ℂ :=
  ∑ t ∈ s, a t * ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => (h : ZMod d) = t.2),
    w h * (residueJacobi q (((((t.1 0 * t.1 1 * t.1 2 - t.1 0 - t.1 2) * h +
      (2 - (t.1 0 + t.1 2) * t.1 1) : ℤ) : ZMod q)) ^ 2 - 4) : ℂ)

theorem traceClassSum_fourth {q d H : ℕ} [NeZero q] [NeZero d]
    (s : Finset ((Fin 3 → ℤ) × ZMod d)) (a : (Fin 3 → ℤ) × ZMod d → ℂ) (w : ℤ → ℂ)
    (ha : ∀ t ∈ s, ‖a t‖ ≤ 1) :
    ‖traceClassSum q d H s a w‖ ^ 4 ≤ (s.card : ℝ) ^ 2 *
      (∑ y : ZMod d × (ZMod q × ZMod q), (fiberCount s (traceCoordinates q d) y : ℝ) ^ 2) *
      centeredCharacterMoment q d H w := by
  classical
  let V (y : ZMod d × (ZMod q × ZMod q)) :=
    ∑ h ∈ (Finset.Icc (-(H : ℤ)) H).filter (fun h : ℤ => (h : ZMod d) = y.1),
      w h * (residueJacobi q ((y.2.1 * (h : ZMod q) + y.2.2) ^ 2 - 4) : ℂ)
  have hsum : traceClassSum q d H s a w = ∑ t ∈ s, a t * V (traceCoordinates q d t) := by
    unfold traceClassSum V traceCoordinates
    push_cast
    rfl
  have hC : (∑ y, ‖V y‖ ^ 4) = centeredCharacterMoment q d H w := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [hsum, ← hC]
  exact grouped_fourth_bound s _ a V ha

/-- For the four-step trace with multiplier one, only an unweighted triple count
and its collision count remain on the right-hand side. -/
theorem traceClassSum_collision_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q d H : ℕ) [NeZero q] [NeZero d], Squarefree q →
      (¬ 2 ∣ q) → d.Coprime q → d ≤ H →
      ∀ (s : Finset ((Fin 3 → ℤ) × ZMod d)) (a : (Fin 3 → ℤ) × ZMod d → ℂ) (w : ℤ → ℂ),
      (∀ t ∈ s, ‖a t‖ ≤ 1) → (∀ h ∈ Finset.Icc (-(H : ℤ)) H, ‖w h‖ ≤ 1) →
      ‖traceClassSum q d H s a w‖ ^ 4 ≤ (s.card : ℝ) ^ 2 *
        (∑ y : ZMod d × (ZMod q × ZMod q), (fiberCount s (traceCoordinates q d) y : ℝ) ^ 2) *
        (C * (q : ℝ) ^ ε * (d * (q : ℝ) ^ 2 * ((H : ℝ) / d) ^ 2 +
          d * (q : ℝ) * ((H : ℝ) / d) ^ 4)) := by
  obtain ⟨C, hC, hest⟩ := centered_character_fourth_moment hε
  refine ⟨C, hC, ?_⟩
  intro q d H _ _ hq ho hcop hdH s a w ha hw
  exact (traceClassSum_fourth s a w ha).trans
    (mul_le_mul_of_nonneg_left (hest q d H hq ho hcop hdH w hw)
      (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)))

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

/-- Congruences for T^x S T^y S T^z S T^r S equal to a scalar,
in the case of multiplier one required by the frozen task. -/
def scalarTriple (d : ℕ) (γ : ZMod d) (t : (Fin 3 → ℤ) × ZMod d) : Prop :=
  let x : ZMod d := t.1 0
  let y : ZMod d := t.1 1
  let z : ZMod d := t.1 2
  x * y - 1 = -γ ∧ y * z - 1 = -γ ∧ x * y * z - x - z = 0 ∧ y = -γ * t.2

private theorem scalarTriple_coordinates {d : ℕ} {γ : ZMod d} (hγ : γ ^ 2 = 1)
    {t : (Fin 3 → ℤ) × ZMod d} (ht : scalarTriple d γ t) :
    (t.1 0 : ZMod d) * (t.1 1 : ZMod d) = 1 - γ ∧
    (t.1 2 : ZMod d) = -γ * (t.1 0 : ZMod d) ∧ t.2 = -γ * (t.1 1 : ZMod d) := by
  obtain ⟨hxy, hyz, hxyz, hyr⟩ := ht
  refine ⟨?_, ?_, ?_⟩
  · linear_combination hxy
  · linear_combination (t.1 0 : ZMod d) * hyz - hxyz
  · linear_combination γ * hyr - t.2 * hγ

/-- The triple count in terms of the gcd mass of any set of middle shifts. -/
theorem scalar_triple_count_from_middle (d H : ℕ) (J : Finset ℤ) (hd : 0 < d) (hdH : d ≤ H)
    (γ : ZMod d) (hγ : γ ^ 2 = 1) (s : Finset ((Fin 3 → ℤ) × ZMod d))
    (hs : ∀ t ∈ s, t.1 0 ∈ symmetricInterval H ∧ t.1 1 ∈ J ∧
      t.1 2 ∈ symmetricInterval H ∧ scalarTriple d γ t) :
    s.card * d ^ 2 ≤ (9 * H ^ 2) * ∑ y ∈ J, d.gcd y.natAbs := by
  classical
  let X (y : ℤ) := (symmetricInterval H).filter (fun x : ℤ => (x : ZMod d) * (y : ZMod d) = 1 - γ)
  let Z (x : ℤ) := (symmetricInterval H).filter (fun z : ℤ => (z : ZMod d) = -γ * (x : ZMod d))
  let T : Finset (Σ _ : ℤ, Σ _ : ℤ, ℤ) := J.sigma (fun y => (X y).sigma Z)
  let encode (t : (Fin 3 → ℤ) × ZMod d) : Σ _ : ℤ, Σ _ : ℤ, ℤ := ⟨t.1 1, ⟨t.1 0, t.1 2⟩⟩
  have hcard : s.card ≤ ∑ y ∈ J, ∑ x ∈ X y, (Z x).card := by
    calc
      _ ≤ T.card := by
        apply Finset.card_le_card_of_injOn encode
        · intro t ht
          obtain ⟨hx, hy, hz, hsc⟩ := hs t ht
          obtain ⟨hxy, hzx, _⟩ := scalarTriple_coordinates hγ hsc
          exact Finset.mem_sigma.mpr ⟨hy, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨hx, hxy⟩,
            Finset.mem_filter.mpr ⟨hz, hzx⟩⟩⟩
        · intro t ht u hu he
          have hy := congrArg (fun v : Σ _ : ℤ, Σ _ : ℤ, ℤ => v.1) he
          have hx := congrArg (fun v : Σ _ : ℤ, Σ _ : ℤ, ℤ => v.2.1) he
          have hz := congrArg (fun v : Σ _ : ℤ, Σ _ : ℤ, ℤ => v.2.2) he
          change t.1 1 = u.1 1 at hy
          apply Prod.ext
          · funext i
            fin_cases i <;> first | exact hx | exact hy | exact hz
          · rw [(scalarTriple_coordinates hγ (hs t ht).2.2.2).2.2,
              (scalarTriple_coordinates hγ (hs u hu).2.2.2).2.2, hy]
      _ = _ := by simp [T, Finset.card_sigma]
  have hX (y : ℤ) : (X y).card * d ≤ 3 * H * d.gcd y.natAbs := by
    apply linear_fiber_card d H hd hdH y (X y) (Finset.filter_subset ..)
    intro x hx x' hx'
    exact (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hx').2.symm
  have hZ (x : ℤ) : (Z x).card * d ≤ 3 * H := by
    have h := linear_fiber_card d H hd hdH (1 : ℤ) (Z x) (Finset.filter_subset ..) (by
      intro z hz z' hz'
      simpa using (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm)
    simpa using h
  have hinner (y : ℤ) : (∑ x ∈ X y, (Z x).card) * d ^ 2 ≤ 9 * H ^ 2 * d.gcd y.natAbs := by
    calc
      _ = (∑ x ∈ X y, (Z x).card * d) * d := by rw [← Finset.sum_mul]; ring
      _ ≤ (∑ _x ∈ X y, 3 * H) * d := Nat.mul_le_mul_right _ (Finset.sum_le_sum fun x _ => hZ x)
      _ = (3 * H) * ((X y).card * d) := by simp; ring
      _ ≤ (3 * H) * (3 * H * d.gcd y.natAbs) := Nat.mul_le_mul_left _ (hX y)
      _ = _ := by ring
  calc
    _ ≤ (∑ y ∈ J, ∑ x ∈ X y, (Z x).card) * d ^ 2 := Nat.mul_le_mul_right _ hcard
    _ = ∑ y ∈ J, (∑ x ∈ X y, (Z x).card) * d ^ 2 := Finset.sum_mul ..
    _ ≤ ∑ y ∈ J, 9 * H ^ 2 * d.gcd y.natAbs := Finset.sum_le_sum fun y _ => hinner y
    _ = (9 * H ^ 2) * ∑ y ∈ J, d.gcd y.natAbs := (Finset.mul_sum ..).symm

/-- Proposition 4.1 in the multiplier-one case, with explicit divisor loss. -/
theorem scalar_triple_count (d H K : ℕ) (hd : 0 < d) (hdH : d ≤ H)
    (γ : ZMod d) (hγ : γ ^ 2 = 1) (s : Finset ((Fin 3 → ℤ) × ZMod d))
    (hs : ∀ t ∈ s, t.1 0 ∈ symmetricInterval H ∧ t.1 1 ∈ (symmetricInterval K).erase 0 ∧
      t.1 2 ∈ symmetricInterval H ∧ scalarTriple d γ t) :
    s.card * d ^ 2 ≤ 18 * d.divisors.card * H ^ 2 * K := by
  refine (scalar_triple_count_from_middle d H _ hd hdH γ hγ s hs).trans ?_
  calc
    _ ≤ (9 * H ^ 2) * (2 * d.divisors.card * K) :=
      Nat.mul_le_mul_left _ (centered_nonzero_gcd_sum d K hd)
    _ = _ := by ring

end BlomerPascadiResearch

end

section

open scoped BigOperators

namespace BlomerPascadiResearch

def stepMatrix {R : Type*} [CommRing R] (h : R) : Matrix (Fin 2) (Fin 2) R := !![h, -1; 1, 0]

theorem four_step_matrix {R : Type*} [CommRing R] (x y z r : R) :
    stepMatrix x * stepMatrix y * stepMatrix z * stepMatrix r =
      !![(x * y * z - x - z) * r + 1 - x * y, -(x * y * z - x - z);
        (y * z - 1) * r - y, 1 - y * z] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [stepMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem trace_matrix_affine {R : Type*} [CommRing R] (x y z r : R) :
    (stepMatrix x * stepMatrix y * stepMatrix z * stepMatrix r).trace =
      (x * y * z - x - z) * r + (2 - (x + z) * y) := by
  rw [four_step_matrix]
  simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ring

theorem four_step_is_scalar {d : ℕ} (γ : ZMod d) (t : (Fin 3 → ℤ) × ZMod d) :
    stepMatrix (t.1 0 : ZMod d) * stepMatrix (t.1 1 : ZMod d) *
        stepMatrix (t.1 2 : ZMod d) * stepMatrix t.2 = γ • (1 : Matrix (Fin 2) (Fin 2) (ZMod d)) ↔
      scalarTriple d γ t := by
  let x : ZMod d := t.1 0
  let y : ZMod d := t.1 1
  let z : ZMod d := t.1 2
  let r := t.2
  change stepMatrix x * stepMatrix y * stepMatrix z * stepMatrix r = _ ↔
    x * y - 1 = -γ ∧ y * z - 1 = -γ ∧ x * y * z - x - z = 0 ∧ y = -γ * r
  rw [four_step_matrix]
  constructor
  · intro he
    have h (i j : Fin 2) := congrFun (congrFun he i) j
    have h00 := h 0 0
    have h01 := h 0 1
    have h10 := h 1 0
    have h11 := h 1 1
    simp at h00 h01 h10 h11
    have hx : x * y * z - x - z = 0 := by linear_combination -h01
    refine ⟨?_, ?_, hx, ?_⟩
    · rw [hx] at h00
      linear_combination -h00
    · linear_combination -h11
    · linear_combination -h10 - r * h11
  · rintro ⟨hxy, hyz, hx, hr⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp
    · linear_combination r * hx - hxy
    · linear_combination -hx
    · linear_combination r * hyz - hr
    · linear_combination -hyz

end BlomerPascadiResearch

end
