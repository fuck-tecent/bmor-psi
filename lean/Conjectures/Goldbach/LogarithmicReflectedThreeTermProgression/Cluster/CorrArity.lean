import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Poly
import Conjectures.Goldbach.LogarithmicReflectedThreeTermProgression.Cluster.Starts

/- Derived from FixedDiameterClusterPowerExceptions.CorrArity in the same project. -/

/-!
Fixed arities in the correlation estimate, specialized to the interval of
candidate starting points. The repeated pair uses the universal divisor zero.
-/

namespace FixedCluster
open Finset

def CorrBound : Prop :=
  ∀ {ι : Type} [Fintype ι] {D V L U b : ℕ}
    {Z : ι → ℕ} {A : ι → Finset ℤ} {f : ι → ℤ → ℝ} {C ε : ℝ},
    Fintype.card ι ≤ 4 → (∀ i, 1 ≤ Z i) → 1 ≤ C → C ≤ D → 0 ≤ ε → ε ≤ 1 →
    (∀ i, Poly D (Z i) (A i) C ε (f i)) →
    (∀ i j, i ≠ j → ∀ a ∈ A i, ∀ b ∈ A j, (a - b).natAbs ∣ V) →
    let S := (Ioc L U).filter fun n => n % primorial D = b
    let M := ∏ i, Z i
    |(∑ n ∈ S, ∏ i, f i n) - (S.card : ℝ)| ≤
      (S.card : ℝ) * (16 * ε + 16 * (corrEuler D M V (48 * C^4) - 1)) +
        32 * (M : ℝ)^4

private theorem reverse_roots {A B : Finset ℤ} {V : ℕ}
    (hAB : ∀ x ∈ A, ∀ y ∈ B, (x - y).natAbs ∣ V) :
    ∀ y ∈ B, ∀ x ∈ A, (y - x).natAbs ∣ V := by
  intro y hy x hx
  rw [← Int.natAbs_neg, neg_sub]
  exact hAB x hx y hy

private theorem square_repeat (x y : ℝ) : x * y * x * y = (x * y)^2 := by ring

theorem cor1 (hc : CorrBound)
    {D X b Z : ℕ} {A : Finset ℤ} {C ε : ℝ} {f : ℤ → ℝ}
    (hf : Poly D Z A C ε f)
    (hZ : 1 ≤ Z) (hC : 1 ≤ C) (hD : C ≤ D) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    let S := starts X (primorial D) b
    let M := Z
    |(∑ n ∈ S, f n) - (S.card : ℝ)| ≤
      (S.card : ℝ) * (16 * ε + 16 * (corrEuler D M 1 (48 * C^4) - 1)) +
        32 * (M : ℝ)^4 := by
  have hz : ∀ i : Fin 1, 1 ≤ ![Z] i := by
    intro i
    fin_cases i
    exact hZ
  have hp : ∀ i : Fin 1, Poly D (![Z] i) (![A] i) C ε (![f] i) := by
    intro i
    fin_cases i
    exact hf
  have hv : ∀ i j : Fin 1, i ≠ j → ∀ a ∈ ![A] i, ∀ c ∈ ![A] j,
      (a - c).natAbs ∣ 1 := by
    exact fun i j hij => False.elim (hij (Subsingleton.elim i j))
  simpa [starts, Fin.prod_univ_one] using
    (hc (L := X / 3) (U := 2 * X / 5) (b := b) (Z := ![Z]) (A := ![A])
      (f := ![f]) (by simp) hz hC hD he he' hp hv)

theorem cor2 (hc : CorrBound)
    {D X b Z Y V : ℕ} {A B : Finset ℤ} {C ε : ℝ} {f g : ℤ → ℝ}
    (hf : Poly D Z A C ε f) (hg : Poly D Y B C ε g)
    (hZ : 1 ≤ Z) (hY : 1 ≤ Y) (hC : 1 ≤ C) (hD : C ≤ D) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, (a - b).natAbs ∣ V) :
    let S := starts X (primorial D) b
    let M := Z * Y
    |(∑ n ∈ S, f n * g n) - (S.card : ℝ)| ≤
      (S.card : ℝ) * (16 * ε + 16 * (corrEuler D M V (48 * C^4) - 1)) +
        32 * (M : ℝ)^4 := by
  have hz : ∀ i : Fin 2, 1 ≤ ![Z, Y] i := by
    intro i
    fin_cases i <;> first | exact hZ | exact hY
  have hp : ∀ i : Fin 2, Poly D (![Z, Y] i) (![A, B] i) C ε (![f, g] i) := by
    intro i
    fin_cases i <;> first | exact hf | exact hg
  have hv : ∀ i j : Fin 2, i ≠ j → ∀ a ∈ ![A, B] i, ∀ c ∈ ![A, B] j,
      (a - c).natAbs ∣ V := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hij rfl) | exact hAB | exact reverse_roots hAB
  simpa [starts, Fin.prod_univ_two] using
    (hc (L := X / 3) (U := 2 * X / 5) (b := b) (Z := ![Z, Y]) (A := ![A, B])
      (f := ![f, g]) (by simp) hz hC hD he he' hp hv)

theorem cor3 (hc : CorrBound)
    {D X b Z Y V : ℕ} {A B E : Finset ℤ} {C ε : ℝ} {f g h : ℤ → ℝ}
    (hf : Poly D Z A C ε f) (hg : Poly D Y B C ε g) (hh : Poly D Y E C ε h)
    (hZ : 1 ≤ Z) (hY : 1 ≤ Y) (hC : 1 ≤ C) (hD : C ≤ D) (he : 0 ≤ ε) (he' : ε ≤ 1)
    (hAB : ∀ a ∈ A, ∀ b ∈ B, (a - b).natAbs ∣ V)
    (hAE : ∀ a ∈ A, ∀ e ∈ E, (a - e).natAbs ∣ V)
    (hBE : ∀ b ∈ B, ∀ e ∈ E, (b - e).natAbs ∣ V) :
    let S := starts X (primorial D) b
    let M := Z * Y * Y
    |(∑ n ∈ S, f n * g n * h n) - (S.card : ℝ)| ≤
      (S.card : ℝ) * (16 * ε + 16 * (corrEuler D M V (48 * C^4) - 1)) +
        32 * (M : ℝ)^4 := by
  have hz : ∀ i : Fin 3, 1 ≤ ![Z, Y, Y] i := by
    intro i
    fin_cases i <;> first | exact hZ | exact hY
  have hp : ∀ i : Fin 3, Poly D (![Z, Y, Y] i) (![A, B, E] i) C ε (![f, g, h] i) := by
    intro i
    fin_cases i <;> first | exact hf | exact hg | exact hh
  have hv : ∀ i j : Fin 3, i ≠ j → ∀ a ∈ ![A, B, E] i, ∀ c ∈ ![A, B, E] j,
      (a - c).natAbs ∣ V := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact False.elim (hij rfl) | exact hAB | exact reverse_roots hAB
            | exact hAE | exact reverse_roots hAE | exact hBE | exact reverse_roots hBE
  simpa [starts, Fin.prod_univ_three] using
    (hc (L := X / 3) (U := 2 * X / 5) (b := b) (Z := ![Z, Y, Y]) (A := ![A, B, E])
      (f := ![f, g, h]) (by simp) hz hC hD he he' hp hv)

theorem cor4sq (hc : CorrBound)
    {D X b Z Y : ℕ} {A B : Finset ℤ} {C ε : ℝ} {f g : ℤ → ℝ}
    (hf : Poly D Z A C ε f) (hg : Poly D Y B C ε g)
    (hZ : 1 ≤ Z) (hY : 1 ≤ Y) (hC : 1 ≤ C) (hD : C ≤ D) (he : 0 ≤ ε) (he' : ε ≤ 1) :
    let S := starts X (primorial D) b
    let M := Z * Y * Z * Y
    |(∑ n ∈ S, (f n * g n)^2) - (S.card : ℝ)| ≤
      (S.card : ℝ) * (16 * ε + 16 * (corrEuler D M 0 (48 * C^4) - 1)) +
        32 * (M : ℝ)^4 := by
  have hz : ∀ i : Fin 4, 1 ≤ ![Z, Y, Z, Y] i := by
    intro i
    fin_cases i <;> first | exact hZ | exact hY
  have hp : ∀ i : Fin 4, Poly D (![Z, Y, Z, Y] i) (![A, B, A, B] i) C ε (![f, g, f, g] i) := by
    intro i
    fin_cases i <;> first | exact hf | exact hg
  have hv : ∀ i j : Fin 4, i ≠ j → ∀ a ∈ ![A, B, A, B] i, ∀ c ∈ ![A, B, A, B] j,
      (a - c).natAbs ∣ 0 := by
    exact fun _ _ _ _ _ _ _ => dvd_zero _
  simpa [starts, Fin.prod_univ_four, square_repeat] using
    (hc (L := X / 3) (U := 2 * X / 5) (b := b) (Z := ![Z, Y, Z, Y]) (A := ![A, B, A, B])
      (f := ![f, g, f, g]) (by simp) hz hC hD he he' hp hv)

end FixedCluster
