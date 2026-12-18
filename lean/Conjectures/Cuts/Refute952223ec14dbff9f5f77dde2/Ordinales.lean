import Mathlib.SetTheory.Ordinal.Principal

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Ordinales.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Cálculo ordinal de las cotas utilizadas para los intervalos de etiquetas. -/

open Ordinal
open scoped Ordinal
namespace Particion592

universe u

variable {a b c R δ κ σ θ ξ : Ordinal.{u}}

/-- Un número finito de sumandos menores no alcanza una potencia de ω. -/
theorem suma_finita (h : a < ω ^ b) (n : ℕ) : a * n < ω ^ b := by
  induction n with
  | zero => simpa using opow_pos b omega0_pos
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one]
    exact isPrincipal_add_omega0_opow b ih h

theorem absorcion_finita (hk : 0 < κ) (n : ℕ) (hn : 0 < n) :
    (n : Ordinal.{u}) * ω ^ κ = ω ^ κ := by
  have h : 1 ≤ κ := Order.one_le_iff_ne_zero.mpr hk.ne'
  rw [← Ordinal.add_sub_cancel_of_le h, opow_add, opow_one, ← mul_assoc, natCast_mul_omega0 hn]

/-- Para un exponente positivo que no es un punto fijo, queda margen
para cualquier número finito de pasos de bifurcación. -/
theorem margen (h : 0 < ξ) (hne : ξ < ω ^ ξ) (m : ℕ) (θ : Ordinal.{u}) :
    ω ^ θ * (ω * ω ^ ξ) ^ m < ω ^ (θ + ω ^ ξ) := by
  have h₁ : (1 : Ordinal.{u}) < ω ^ ξ := by
    simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr h
  have h₂ : 1 + ξ < ω ^ ξ := isPrincipal_add_omega0_opow ξ h₁ hne
  have hm := suma_finita h₂ m
  rw [show ω * ω ^ ξ = ω ^ (1 + ξ) by rw [opow_add, opow_one],
      ← opow_natCast, ← opow_mul, ← opow_add, opow_lt_opow_iff_right one_lt_omega0]
  exact (add_lt_add_iff_left _).mpr hm

/-- En una lista de sumandos en orden no creciente, el último
sumando ya instalado absorbe cualquier término posterior. -/
theorem intervalo (hs : σ < θ + ω ^ ξ) (hk : κ ≤ ω ^ ξ) :
    σ + κ ≤ θ + ω ^ ξ := by
  rcases lt_or_ge σ θ with h | h
  · exact add_le_add h.le hk
  have hu : σ - θ < ω ^ ξ := by
    rw [← add_lt_add_iff_left θ, Ordinal.add_sub_cancel_of_le h]
    exact hs
  calc
    σ + κ ≤ σ + ω ^ ξ := add_le_add_right hk _
    _ = θ + ω ^ ξ := by
      rw [← Ordinal.add_sub_cancel_of_le h, add_assoc, add_omega0_opow hu]

/-- Cota final del gasto acumulado en los hijos débiles del lema 2. -/
theorem gasto (hθ : 0 < θ) (hk : 0 < κ)
    (ancho : ∀ r, r < θ → r + κ ≤ θ) (hr : R < ω ^ θ) :
    R * ω ^ κ ≤ ω ^ θ := by
  obtain ⟨r,hr',n,hn⟩ := (lt_omega0_opow hθ.ne').mp hr
  have hn' : 0 < n := by
    cases n with
    | zero => simp at hn
    | succ m => exact Nat.succ_pos _
  calc
    R * ω ^ κ ≤ ω ^ r * n * ω ^ κ := mul_le_mul_left hn.le _
    _ = ω ^ (r + κ) := by rw [mul_assoc, absorcion_finita hk _ hn', opow_add]
    _ ≤ ω ^ θ := (opow_le_opow_iff_right one_lt_omega0).mpr (ancho r hr')

theorem gasto_interior (hθ : 0 < θ) (hk : 0 < κ)
    (ancho : ∀ r, r < θ → r + κ ≤ θ) (hR : 0 < R) (hr : R < ω ^ θ)
    (hd : δ < κ) : R * ω ^ δ < ω ^ θ :=
  lt_of_lt_of_le (mul_lt_mul_of_pos_left
    ((opow_lt_opow_iff_right one_lt_omega0).mpr hd) hR) (gasto hθ hk ancho hr)

/-- Una etapa de la cota de bifurcación, antes de tomar la suma en m. -/
theorem paso_binario (h : 0 < a) (δ : Ordinal.{u}) (m : ℕ) :
    a * ω * (1 + δ) + a * m < a * ω * (1 + (δ + 1)) := by
  rw [← add_assoc, mul_add (a * ω) (1 + δ) 1, mul_one, add_lt_add_iff_left]
  exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) h

theorem paso_bloques (h : 0 < R) (θ δ : Ordinal.{u}) (k m : ℕ) :
    ω ^ θ * k + R * ω ^ δ * m <
    ω ^ θ * k + R * ω ^ (δ + 1) := by
  rw [add_lt_add_iff_left, opow_add, opow_one, ← mul_assoc]
  exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) (mul_pos h (opow_pos _ omega0_pos))

/-- Las sumas de exponentes se escriben en el orden de multiplicación
de los tipos de las fibras. Cada elemento de la lista es un descenso. -/
noncomputable def combinar (θ R : Ordinal.{u}) : List ℕ → Ordinal.{u}
  | [] => 0
  | n :: t => combinar θ R t + (ω ^ θ * n + R)

theorem cota_descensos (hr : R < ω ^ θ) (t : List ℕ) :
    combinar θ R t ≤ ω ^ θ * t.sum + R * t.length := by
  induction t with
  | nil => simp [combinar]
  | cons a t ih =>
    rw [combinar, List.sum_cons, List.length_cons, Nat.add_comm a t.sum, Nat.cast_add,
        Nat.cast_succ, mul_add, mul_add R, mul_one]
    refine (add_le_add_left ih _).trans ?_
    cases a with
    | zero => simp [add_assoc]
    | succ n =>
      have h : ω ^ θ ≤ ω ^ θ * (↑(n+1) : Ordinal.{u}) := by
        rw [Nat.cast_succ, mul_add, mul_one]
        exact le_add_self
      have abs := add_of_omega0_opow_le (suma_finita hr t.length) h
      rw [add_assoc, ← add_assoc (R * t.length), abs, ← add_assoc]
      exact add_le_add_right le_add_self _

/-- En el orden positivo, una cabecera adicional por cada hijo no
cambia la potencia al llegar a un residuo épsilon. -/
theorem cabeceras_epsilon (h : ω ^ κ = κ) (θ : Ordinal.{u}) :
    (ω ^ θ + 1) * κ = ω ^ (θ + κ) := by
  have hp : 0 < κ := by rw [← h]; exact opow_pos _ omega0_pos
  have ha : 1 ≤ ω ^ θ := Order.one_le_iff_ne_zero.mpr (opow_pos _ omega0_pos).ne'
  have ht : ω ^ θ + 1 ≤ ω ^ θ * (↑(2 : ℕ) : Ordinal.{u}) := by
    rw [show (↑(2 : ℕ) : Ordinal.{u}) = 1 + 1 by exact_mod_cast (rfl : (2 : ℕ) = 1 + 1),
        mul_add, mul_one]
    exact add_le_add_right ha _
  rw [opow_add, h]
  refine le_antisymm ?_ (mul_le_mul_left le_self_add _)
  calc
    (ω ^ θ + 1) * κ ≤ ω ^ θ * (↑(2 : ℕ) : Ordinal.{u}) * κ := mul_le_mul_left ht _
    _ = ω ^ θ * κ := by
      rw [mul_assoc]
      have h₂ : (↑(2 : ℕ) : Ordinal.{u}) * κ = κ := by
        conv_lhs => rw [← h]
        rw [absorcion_finita hp 2 (by decide), h]
      rw [h₂]


/-- Clausura del cálculo de un producto finito cuando la suma de
los descensos no excede el número k previsto. -/
theorem cota_fibra {k : ℕ} (l : List ℕ) (h : l.sum ≤ k)
    (hr : 0 < R) (hδ : R * ω ^ δ < ω ^ θ) :
    combinar θ (R * ω ^ δ) l < ω ^ θ * k + R * ω ^ (δ + 1) := by
  exact (cota_descensos hδ l).trans_lt <|
    lt_of_le_of_lt (add_le_add_left (mul_le_mul_right (Nat.cast_le.mpr h) _) _)
      (paso_bloques hr θ δ k l.length)

/-- La cota tras procesar un sumando positivo sigue siendo estrictamente
menor que el exponente de la operación completa. -/
theorem margen_bloques (hθ : 0 < θ) (hk : 0 < κ)
    (ancho : ∀ r, r < θ → r + κ ≤ θ) (hr : R < ω ^ θ) (k : ℕ) :
    ω ^ θ * k + R * ω ^ κ < ω ^ (θ + κ) := by
  calc
    _ ≤ ω ^ θ * k + ω ^ θ := add_le_add_right (gasto hθ hk ancho hr) _
    _ = ω ^ θ * ((k+1 : ℕ) : Ordinal.{u}) := by rw [Nat.cast_succ, mul_add, mul_one]
    _ < _ := opow_mul_lt_opow (natCast_lt_omega0 (k+1))
      (lt_add_of_pos_right θ hk)

end Particion592
