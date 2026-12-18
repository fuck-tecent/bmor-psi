import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Rango
import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Ordinales

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Propagacion.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Dos estimaciones por inducción en la etiqueta ordinal

Los campos de Esquema expresan el análisis de una familia de códigos:
la cabecera ordena sus bloques, un sucesor se lee como una lista de
factores y un límite con cabecera fija se proyecta a una etiqueta menor.
Las conclusiones solo requieren estas propiedades del sistema de elecciones.
-/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

universe u
abbrev O := Ordinal.{w}

def Limite (a : O.{w}) := a ≠ 0 ∧ ¬ ∃ b, a = b+1

variable {X : Type u}
variable {r : X → X → Prop} {C : O.{w} → Set X} {cab : X → ℕ}
variable {p : O.{w} → ℕ → Set X → Prop} {κ δ R N A θ : O.{w}} {K k : ℕ} {S : Set X}

structure Esquema (r : X → X → Prop) (C : O.{w} → Set X) (cab : X → ℕ)
    (p : O.{w} → ℕ → Set X → Prop) (κ : O.{w}) (K : ℕ) (L : ℕ := 0) : Prop where
  asim : ∀ {x y}, r x y → r y x → False
  orden : ∀ δ ≤ κ, ∀ x ∈ C δ, ∀ y ∈ C δ, r x y → cab x ≤ cab y
  libre : ∀ δ ≤ κ, ∀ x, p δ 0 {x}
  sucesor : ∀ δ, δ+1 ≤ κ → ∀ k, L ≤ k → k ≤ K → ∀ S ⊆ C (δ+1), ¬ p (δ+1) (k+1) S →
    ∀ m, ∃ f : X → List X,
      (∀ x ∈ Fibra cab S m, ∀ y ∈ Fibra cab S m, r x y → List.Lex r (f x) (f y)) ∧
      Uniforme (f '' Fibra cab S m) (C δ) m ∧
      ¬ Grupos (p δ) (k+1) (f '' Fibra cab S m)
  limite : ∀ δ ≤ κ, Limite δ → ∀ k, L ≤ k → k ≤ K → ∀ S ⊆ C δ, ¬ p δ (k+1) S →
    ∀ m, ∃ d < δ, ∃ f : X → X,
      (∀ x ∈ Fibra cab S m, ∀ y ∈ Fibra cab S m, r x y → r (f x) (f y)) ∧
      f '' Fibra cab S m ⊆ C d ∧ ¬ p d (k+1) (f '' Fibra cab S m)

section Induccion

variable {L : ℕ} (e : Esquema r C cab p κ K L)
include e

theorem al_sucesor {c : O.{w}} (hd : δ+1 ≤ κ) (minimo : L ≤ k) (hk : k ≤ K)
    (hr : 0 < R) (absorbe : ∀ n : ℕ, R*n+N=N)
    (locales : ∀ j ≤ k, ∀ T ⊆ C δ, ¬ p δ (j+1) T → ¬ Alta r (N*j+R) T)
    (margen : ∀ m : ℕ, N*k + R*((m+1 : ℕ) : O.{w}) ≤ c)
    (d : S ⊆ C (δ+1)) (falta : ¬ p (δ+1) (k+1) S) : ¬ Alta r (c+1) S := by
  intro h
  obtain ⟨m,a⟩ := h.suma_numerable cab (fun x hx y hy => e.orden _ hd x (d hx) y (d hy))
  obtain ⟨f,crece,unif,evita⟩ := e.sucesor _ hd _ minimo hk S d falta m
  obtain ⟨x,_⟩ := h.hay
  apply cota_producto x e.asim (p δ) (e.libre _ (le_self_add.trans hd))
    hr absorbe locales unif evita
  exact (a.imagen f crece).bajar (margen m)

theorem al_limite (c : O.{w} → O.{w}) (hd : δ ≤ κ) (hl : Limite δ) (minimo : L ≤ k) (hk : k ≤ K)
    (aumenta : ∀ i < δ, c i < c δ)
    (previo : ∀ i < δ, ∀ T ⊆ C i, ¬ p i (k+1) T → ¬ Alta r (c i+1) T)
    (d : S ⊆ C δ) (falta : ¬ p δ (k+1) S) : ¬ Alta r (c δ+1) S := by
  intro h
  obtain ⟨m,a⟩ := h.suma_numerable cab (fun x hx y hy => e.orden _ hd x (d hx) y (d hy))
  obtain ⟨i,hi,f,crece,inc,mal⟩ := e.limite _ hd hl _ minimo hk S d falta m
  apply previo i hi _ inc mal
  have b : c i + 1 ≤ c δ := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt (aumenta i hi)
  exact (a.imagen f crece).bajar b

end Induccion

private theorem masUno {a b : O.{w}} (h : a < b) : a+1 ≤ b := by
  rw [← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt h

private theorem dosVeces {a : O.{w}} (h : 0 < a) : a+1 ≤ a*(↑(2:ℕ):O.{w}) := by
  have le : 1 ≤ a := Order.one_le_iff_ne_zero.mpr h.ne'
  rw [show (↑(2:ℕ):O.{w}) = 1+1 by exact_mod_cast (rfl : (2:ℕ) = 1+1),
    mul_add, mul_one]
  exact add_le_add_right le _

private theorem aumenta_binario (ha : 0<A) {d δ : O.{w}} (hd : d<δ) :
    A*ω*(1+d)<A*ω*(1+δ) :=
  mul_lt_mul_of_pos_left ((add_lt_add_iff_left _).mpr hd) (mul_pos ha omega0_pos)

private theorem absorbe_binario (A δ : O.{w}) (n : ℕ) :
    A*n + A*ω*(1+δ) = A*ω*(1+δ) := by
  rw [mul_add (A*ω),mul_one,← add_assoc,← mul_add]
  rw [Ordinal.natCast_add_omega0]

/-- Cota de bifurcación. El predicado p δ 1 es el requisito débil
y p δ 2 pide la nueva bifurcación, dentro de un hijo o en la raíz.
Se conserva una unidad de holgura en el exponente. -/
theorem bifurcar (e : Esquema r C cab p κ 1 1) (ha : 0<A)
    (debil : ∀ d ≤ κ, ∀ T ⊆ C d, ¬ p d 1 T → ¬ Alta r A T)
    (base : ¬ Alta r (A*ω+1) (C 0)) (hd : δ ≤ κ)
    (d : S ⊆ C δ) (falta : ¬ p δ 2 S) : ¬ Alta r (A*ω*(1+δ)+1) S := by
  induction δ using WellFoundedLT.induction generalizing S with
  | ind δ ih =>
    by_cases cero : δ=0
    · subst δ
      intro h
      exact base ((by simpa using h : Alta r (A*ω+1) S).subir d)
    by_cases suc : ∃ i, δ=i+1
    · obtain ⟨i,rfl⟩ := suc
      have hi : i < i+1 := lt_add_of_pos_right i zero_lt_one
      refine al_sucesor e (δ:=i) (k:=1) hd le_rfl le_rfl ha (absorbe_binario A i)
        ?_ ?_ d falta
      · intro j hj T inc mal
        cases j with
        | zero => simpa using debil i (hi.le.trans hd) T inc mal
        | succ j =>
          have zero : j=0 := by omega
          subst j
          intro h
          apply ih i hi (hi.le.trans hd) inc mal
          apply h.bajar
          rw [Nat.cast_one,mul_one]
          exact add_le_add_right (Order.one_le_iff_ne_zero.mpr ha.ne') _
      · intro m
        rw [Nat.cast_one,mul_one]
        exact (paso_binario ha i (m+1)).le
    exact al_limite e (fun i => A*ω*(1+i)) hd ⟨cero,suc⟩ (k:=1) le_rfl le_rfl
      (fun _ h => aumenta_binario ha h)
      (fun i h _ => ih i h (h.le.trans hd)) d falta

private theorem paso_con_holgura {g : O.{w}} (hg : 0<g) (m : ℕ) :
    (g+1)*((m+1 : ℕ):O.{w}) < g*ω := by
  apply lt_of_le_of_lt (mul_le_mul_left (dosVeces hg) _)
  rw [mul_assoc,← Ordinal.natCast_mul]
  exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) hg

private theorem producto_cabe {n : ℕ} {d : O.{w}} (hr : 0<R) (m : ℕ) :
    N*n + (R*ω^d+1)*((m+1:ℕ):O.{w}) ≤ N*n + R*ω^(d+1) := by
  rw [opow_add,opow_one,← mul_assoc]
  exact add_le_add_right (paso_con_holgura (mul_pos hr (opow_pos _ omega0_pos)) m).le _

private theorem absorbe_bloques (hθ : 0<θ) (hr : R < ω^θ) (j : ℕ) :
    (R+1)*j+ω^θ=ω^θ := by
  have uno : 1 < ω^θ := by
    simpa using (opow_lt_opow_iff_right one_lt_omega0).mpr hθ
  exact add_omega0_opow (suma_finita (isPrincipal_add_omega0_opow θ hr uno) j)

/-- Propagación de un requisito a k+1 bloques consecutivos distintos
(se permiten bloques omitidos). El índice k cuenta los grupos adicionales. -/
theorem muchos_bloques (e : Esquema r C cab p κ K) (hθ : 0 < θ)
    (hk : 0 < κ) (ancho : ∀ b, b < θ → b + κ ≤ θ)
    (hr : 0<R) (menor : R < ω^θ) (base : ¬ Alta r (ω^θ+1) (C 0))
    (inicio : ∀ T ⊆ C 0, ¬ p 0 1 T → ¬ Alta r R T)
    (hd : δ ≤ κ) (l : k ≤ K) (d : S ⊆ C δ) (falta : ¬ p δ (k+1) S) :
    ¬ Alta r (ω^θ*k + R*ω^δ + 1) S := by
  induction δ using WellFoundedLT.induction generalizing k S with
  | ind δ ih =>
    by_cases cero : δ=0
    · subst δ
      intro h
      cases k with
      | zero =>
        apply inicio _ d falta
        exact h.bajar (by simp)
      | succ k =>
        have u : ω^θ ≤ ω^θ*((k+1 : ℕ):O.{w}) := by
          rw [Nat.cast_succ,mul_add,mul_one]
          exact le_add_self
        apply base
        exact (h.bajar (add_le_add_left (u.trans le_self_add) 1)).subir d
    by_cases suc : ∃ i, δ=i+1
    · obtain ⟨i,rfl⟩ := suc
      have hi : i < i+1 := lt_add_of_pos_right i zero_lt_one
      have hq := gasto_interior hθ hk ancho hr menor (hi.trans_le hd)
      have pos : 0 < R * ω^i + 1 := lt_of_lt_of_le
        (mul_pos hr (opow_pos _ omega0_pos)) le_self_add
      refine al_sucesor e hd (Nat.zero_le _) l pos (absorbe_bloques hθ hq) ?_
        (producto_cabe hr) d falta
      intro j hj T inc mal
      rw [← add_assoc]
      exact ih i hi (hi.le.trans hd) (hj.trans l) inc mal
    apply al_limite e (fun i => ω^θ*k + R*ω^i) hd ⟨cero,suc⟩ (Nat.zero_le _) l _ _ d falta
    · intro i hi
      exact (add_lt_add_iff_left _).mpr
        (mul_lt_mul_of_pos_left ((opow_lt_opow_iff_right one_lt_omega0).mpr hi) hr)
    · exact fun i hi _ => ih i hi (hi.le.trans hd) l

theorem se_realizan (e : Esquema r C cab p κ K) (hθ : 0 < θ)
    (hk : 0 < κ) (ancho : ∀ b, b < θ → b + κ ≤ θ)
    (hr : 0<R) (menor : R < ω^θ) (base : ¬ Alta r (ω^θ+1) (C 0))
    (inicio : ∀ T ⊆ C 0, ¬ p 0 1 T → ¬ Alta r R T)
    (l : k ≤ K) (d : S ⊆ C κ) (c : Copia r S (ω^(ω^(θ+κ)))) : p κ (k+1) S := by
  by_contra no
  exact muchos_bloques e hθ hk ancho hr menor base inicio le_rfl l d no
    (c.alta.bajar (masUno (margen_bloques hθ hk ancho menor k)))

/-- Se empieza en la cota N+1 y cada paso binario da una cota de la forma
A·ω·λ+1. El sumando 1 adicional no afecta al margen final. -/
def iterar (N L : O.{w}) : ℕ → O.{w}
  | 0 => N+1
  | m+1 => iterar N L m * ω * L + 1

private theorem iteracion_le {L : O.{w}} (hp : 0 < L) (θ : O.{w}) (m : ℕ) :
    iterar (ω^θ) L m ≤ ω^θ * (ω * L)^m * (↑(2:ℕ):O.{w}) := by
  induction m with
  | zero => simpa [iterar] using dosVeces (opow_pos θ omega0_pos)
  | succ m ih =>
    rw [iterar,pow_succ,← mul_assoc]
    apply le_trans _ (dosVeces (mul_pos (mul_pos (opow_pos _ omega0_pos)
      (pow_pos (mul_pos omega0_pos hp) m)) (mul_pos omega0_pos hp)))
    refine add_le_add_left ?_ _
    have h2 : (↑(2:ℕ):O.{w})*ω=ω := natCast_mul_omega0 (by decide : 0 < 2)
    calc
      _ ≤ (ω^θ*(ω*L)^m*(↑(2:ℕ):O.{w}))*ω*L :=
        mul_le_mul_left (mul_le_mul_left ih _) _
      _ = _ := by rw [mul_assoc (ω^θ*(ω*L)^m) (↑(2:ℕ):O.{w}),h2,mul_assoc]

theorem margen_iterado {ξ : O.{w}} (h : 0<ξ) (hne : ξ < ω^ξ) (θ : O.{w}) (m : ℕ) :
    iterar (ω^θ) (ω^ξ) m < ω^(θ+ω^ξ) :=
  lt_of_le_of_lt (iteracion_le (opow_pos ξ omega0_pos) θ m) (suma_finita (margen h hne m θ) 2)

end Particion592.Rangos
