import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Propagacion

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Iteracion.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Transferencia y repetición de las cotas de rango

Se encapsula la pérdida estricta en el exponente para que pueda usarse
como hipótesis al iniciar un nuevo sumando.
-/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w
universe u
variable {X : Type u}
variable {r : X → X → Prop} {C : O.{w} → Set X} {cab : X → ℕ}
variable {p : O.{w} → ℕ → Set X → Prop} {κ δ R N A θ ξ : O.{w}} {K k : ℕ} {S : Set X}

def Tope (r : X → X → Prop) (θ : O.{w}) (U : Set X) : Prop := ¬ Alta r (ω^θ+1) U

def Perdida (r : X → X → Prop) (θ : O.{w}) (U : Set X) (P : Set X → Prop) : Prop :=
  ∃ R : O.{w}, 0 < R ∧ R < ω^θ ∧ ∀ T ⊆ U, ¬ P T → ¬ Alta r R T

theorem tope_de_numeracion (f : X → O.{w}) (g : Creciente r S f)
    (h : ∀ x ∈ S, f x < ω^(ω^θ)) : Tope r θ S := by
  intro alto
  have le := alto.cota f _ h g
  exact (not_le_of_gt ((opow_lt_opow_iff_right one_lt_omega0).mpr
      (lt_add_of_pos_right _ zero_lt_one))) le

theorem Perdida.realiza {P : Set X → Prop} {U : Set X} (q : Perdida r θ U P)
    (incl : S ⊆ U) (e : Copia r S (ω^(ω^θ))) : P S := by
  obtain ⟨_,_,pe,falla⟩ := q
  by_contra no
  exact falla S incl no (e.alta.bajar pe.le)

theorem transferencia (e : Esquema r C cab p κ K) (hθ : 0 < θ)
    (hk : 0 < κ) (ancho : ∀ b, b < θ → b + κ ≤ θ)
    (base : Tope r θ (C 0)) (inicio : Perdida r θ (C 0) (p 0 1)) (l : k ≤ K) :
    Perdida r (θ+κ) (C κ) (p κ (k+1)) := by
  obtain ⟨R,hR,pe,imp⟩ := inicio
  have uno : 1 < ω^(θ+κ) := by
    have h : 0 < θ+κ := lt_of_lt_of_le hθ le_self_add
    simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr h
  refine ⟨ω^θ*k+R*ω^κ+1,lt_of_lt_of_le zero_lt_one le_add_self,?_,?_⟩
  · exact isPrincipal_add_omega0_opow _ (margen_bloques hθ hk ancho pe k) uno
  intro T inc mal
  exact muchos_bloques e hθ hk ancho hR pe base imp le_rfl l inc mal

/-- Un solo grupo en el bloque anterior. Esta cota es uniforme para
todos los residuos, incluidos el inicial y el final. -/
theorem un_grupo (e : Esquema r C cab p κ K) (hθ : 0 < θ)
    (hk : 0 < κ) (ancho : ∀ b, b < θ → b + κ ≤ θ)
    (base : Tope r θ (C 0)) (inicio : Perdida r θ (C 0) (p 0 1)) (hd : δ ≤ κ)
    (d : S ⊆ C δ) (no : ¬ p δ 1 S) : Tope r θ S := by
  obtain ⟨R,hR,pe,imp⟩ := inicio
  intro h
  apply muchos_bloques e hθ hk ancho hR pe base imp hd (Nat.zero_le _) d no
  apply h.bajar
  simp only [Nat.cast_zero,mul_zero,zero_add]
  exact add_le_add_left ((mul_le_mul_right
    ((opow_le_opow_iff_right one_lt_omega0).mpr hd) R).trans
    (gasto hθ hk ancho pe)) _

def niveles (b : ℕ → O.{w} → Set X → Prop) (j : ℕ) (δ : O.{w}) : ℕ → Set X → Prop
  | 0 => fun T => T.Nonempty
  | 1 => b j δ
  | 2 => b (j+1) δ
  | _ => fun _ => False

private theorem iterar_crece {L : O.{w}} (hL : 0<L) (N : O.{w}) (m : ℕ) :
    N+1 ≤ iterar N L m := by
  have uno : 1 ≤ L := Order.one_le_iff_ne_zero.mpr hL.ne'
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
    rw [iterar]
    refine ih.trans (le_trans ?_ le_self_add)
    have aux : ∀ Q : O.{w}, Q ≤ Q*ω := fun Q =>
      le_trans (mul_one Q).ge (mul_le_mul_right one_lt_omega0.le _)
    exact (aux _).trans ((mul_one _).ge.trans (mul_le_mul_right uno _))

theorem bifurcaciones (b : ℕ → O.{w} → Set X → Prop)
    (e : ∀ j, Esquema r C cab (niveles b j) (ω^ξ) 1 1)
    (hξ : 0 < ξ) (noFijo : ξ < ω^ξ) (base : Tope r θ (C 0))
    (inicio : ∀ d ≤ ω^ξ, ∀ T ⊆ C d, ¬ b 0 d T → Tope r θ T)
    (m : ℕ) : Perdida r (θ+ω^ξ) (C (ω^ξ)) (b m (ω^ξ)) := by
  have gr := iterar_crece (opow_pos ξ omega0_pos) (ω^θ)
  have pos (j : ℕ) : 0 < iterar (ω^θ) (ω^ξ) j :=
    lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one le_add_self) (gr j)
  refine ⟨_,pos m,margen_iterado hξ noFijo θ m,?_⟩
  suffices q : ∀ j : ℕ, ∀ d ≤ ω^ξ, ∀ T ⊆ C d,
      ¬ b j d T → ¬ Alta r (iterar (ω^θ) (ω^ξ) j) T from q m _ le_rfl
  intro j
  induction j with
  | zero => exact inicio
  | succ j ih =>
    intro d hd T inc falla
    have bajo : ¬ Alta r (iterar (ω^θ) (ω^ξ) j * ω + 1) (C 0) := by
      intro h
      apply base
      apply h.bajar
      exact (gr j).trans (le_trans ((mul_one _).ge.trans
        (mul_le_mul_right one_lt_omega0.le _)) le_self_add)
    have alto := bifurcar (e j) (pos j) ih bajo hd inc falla
    intro h
    apply alto
    apply h.bajar
    rw [iterar]
    have uno : 1 < ω^ξ := by
      simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr hξ
    have ec : 1 + ω^ξ = ω^ξ := add_omega0_opow uno
    have le : 1+d ≤ ω^ξ := ec ▸ add_le_add_right hd 1
    exact add_le_add_left (mul_le_mul_right le _) _

end Particion592.Rangos
