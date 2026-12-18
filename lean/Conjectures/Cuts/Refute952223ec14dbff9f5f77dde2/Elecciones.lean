import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Iteracion

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Elecciones.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Sistemas sin restricciones de altura en un árbol bien fundado
de palabras finitas sin prefijos propios entre palabras completas. -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

abbrev Palabra := List ℕ
abbrev lexN := List.Lex (fun a b : ℕ => a < b)

variable {S T : Set Palabra} {n m : ℕ} {a : O.{w}}

/-- En cada prefijo, o se terminó, o se baja por un primer entero. -/
inductive Bosque : Set Palabra → Prop where
  | terminado {S : Set Palabra} : (∀ s ∈ S, s = []) → Bosque S
  | seguir {S : Set Palabra} : [] ∉ S → (∀ m : ℕ, Bosque (cola S m)) → Bosque S

/-- En los pasos fijos no se usan cortes. En una selección el entero
elegido puede superar cualquier umbral. -/
inductive Cortes : ℕ → Set Palabra → Prop where
  | fin {S : Set Palabra} : S.Nonempty → Cortes 0 S
  | fijo {n m : ℕ} {S : Set Palabra} : Cortes n (cola S m) → Cortes n S
  | elegir {n : ℕ} {S : Set Palabra} (a : ℕ → ℕ) :
      (∀ L, L < a L) → (∀ L, Cortes n (cola S (a L))) → Cortes (n+1) S

private def digito (x : Palabra) : ℕ := x.headD 0

private theorem inicio (e : [] ∉ S) {x : Palabra} (hx : x ∈ S) :
    x = digito x :: x.tail := by
  cases x with
  | nil => exact (e hx).elim
  | cons => rfl

private theorem al_quitar (e : [] ∉ S) (i : T ⊆ S) (h : Alta lexN a (Fibra digito T m)) :
    Alta lexN a (cola S m) := by
  have identificacion : ∀ x ∈ Fibra digito T m, x = m::x.tail := by
    intro x hx
    have j : digito x=m := hx.2
    rw [←j]
    exact inicio e (i hx.1)
  have u := h.imagen (s:=lexN) List.tail (by
    intro x hx y hy g
    rw [identificacion x hx, identificacion y hy] at g
    exact List.lex_cons_iff.mp g)
  refine u.subir ?_
  rintro _ ⟨x,hx,rfl⟩
  change m :: x.tail ∈ S
  rw [← identificacion x hx]
  exact i hx.1

private theorem orden_digito (e : [] ∉ S) (x : Palabra) (hx : x ∈ S)
    (y : Palabra) (hy : y ∈ S) (g : lexN x y) : digito x ≤ digito y := by
  cases x with
  | nil => exact (e hx).elim
  | cons x s =>
    cases y with
    | nil => exact (e hy).elim
    | cons y t =>
      cases g with
      | rel h => exact h.le
      | cons => exact le_rfl

/-- Basta el rango n para obtener n elecciones sucesivas. -/
theorem hay_cortes (f : Bosque S) (i : T ⊆ S) (h : Alta lexN (n:O.{w}) T) : Cortes n T := by
  induction f generalizing T n with
  | @terminado U t =>
    by_cases e : n = 0
    · subst n;exact .fin h.hay
    have a : 0 < (n : O.{w}) := by exact_mod_cast (Nat.pos_of_ne_zero e)
    have b := h.cota (fun _ => 0) (ω^(0:O.{w})) (fun _ _ => opow_pos _ omega0_pos) (by
      intro x hx y hy l
      rw [t x (i hx),t y (i hy)] at l
      cases l)
    exact (not_le_of_gt ((opow_lt_opow_iff_right one_lt_omega0).mpr a) b).elim
  | @seguir U e _ ih =>
    have t : [] ∉ T := fun z => e (i z)
    cases n with
    | zero => exact .fin h.hay
    | succ n =>
      by_cases c : ∀ L, ∃ m > L, Alta lexN (n:O.{w}) (cola T m)
      · choose a ha usando using c
        exact .elegir a ha (fun L => ih (a L) (fun _ x => i x) (usando L))
      push Not at c
      obtain ⟨L,lim⟩ := c
      rcases h.dos_colores {x | digito x ≤ L} with abajo|arriba
      · obtain ⟨m,_,a⟩ := abajo.pocos_colores digito (L+1)
          fun _ hx => Nat.lt_succ_of_le hx.2
        exact .fijo (ih m (fun _ x => i x) (al_quitar t inter_subset_left a))
      · rw [Nat.cast_succ] at arriba
        obtain ⟨m,a⟩ := arriba.suma_numerable digito
          (fun x hx y hy => orden_digito t x hx.1 y hy.1)
        obtain ⟨x,hx⟩ := a.hay
        have alt : ¬ digito x ≤ L := hx.1.2
        have eq : digito x = m := hx.2
        exact (lim m (by omega) (al_quitar t sdiff_subset a)).elim

theorem perdida_cortes {θ : O.{w}} (hθ : 0 < θ) (hn : 0 < n) (f : Bosque S) :
    Perdida lexN θ S (Cortes n) := by
  have h : (n : O.{w}) < ω^θ := by
    have p : 1 ≤ θ := Order.one_le_iff_ne_zero.mpr hθ.ne'
    exact lt_of_lt_of_le (natCast_lt_omega0 n)
      (by simpa using (opow_le_opow_iff_right one_lt_omega0).mpr p)
  exact ⟨n,by exact_mod_cast hn,h,fun _ i no alta => no (hay_cortes f i alta)⟩

end Particion592.Rangos
