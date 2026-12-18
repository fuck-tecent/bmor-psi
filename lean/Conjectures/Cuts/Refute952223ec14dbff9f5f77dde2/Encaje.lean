import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Realizacion

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Encaje.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Composición de las formas que se pueden pedir en las tres bandas. -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

def escalaTres (a b : O.{w}) : Escala.{w} where
  grado d := if d ≤ a then 1 else if d ≤ a+b then 2 else 3
  positivo d := by split <;> first | decide | (split <;> decide)
  mono := by
    intro x y xy
    dsimp
    split
    · split <;> first | decide | (split <;> decide)
    next x1 =>
      have y1 : ¬ y ≤ a := fun h => x1 (xy.trans h)
      simp only [y1,↓reduceIte]
      split
      · split <;> decide
      next x2 =>
        have y2 : ¬ y ≤ a+b := fun h => x2 (xy.trans h)
        simp [y2]

theorem banda1 (a b : O.{w}) : Banda (escalaTres a b) 0 a 1 := by
  intro d _ h
  simp [escalaTres,h]

theorem banda2 (a b : O.{w}) : Banda (escalaTres a b) a b 2 := by
  intro d h u
  have g := lt_add_of_pos_right a h
  have r : a+d ≤ a+b := add_le_add_right u _
  simp [escalaTres,not_le_of_gt g,r]

theorem banda3 (a b c : O.{w}) : Banda (escalaTres a b) (a+b) c 3 := by
  intro d h _
  have g := lt_add_of_pos_right (a+b) h
  have k : a < a+b+d := lt_of_le_of_lt le_self_add g
  simp [escalaTres,not_le_of_gt g,not_le_of_gt k]

def Pide (f : Descenso.{w}) (e : Escala.{w}) (d : O.{w}) (P : Prueba) (M : Objetivo) :=
  ∀ S ⊆ cod f d, P S → Obtener (nivelesCodigo f e d) M S

variable {f : Descenso.{w}} {e : Escala.{w}} {a b c d θ κ : O.{w}} {p n m : ℕ}
variable {P : Prueba} {A : Objetivo} {L : List Objetivo}

theorem pedir_abajo (h : n ≤ m) (le : d ≤ a) :
    Pide f (escalaTres a b) d (Cortes m) (varias n) := by
  have reg := valores_correctos f (escalaTres a b) d
  have eq : (escalaTres a b).grado d=1 := by simp [escalaTres,le]
  rw [eq] at reg
  exact fun _ inc t => obtener_bajo reg inc t h

theorem pedir_bloques (aj : Respeta f θ κ) (ban : Banda e θ κ p)
    (hd : d≤κ) (pet : ∀ M ∈ L, Pide f e θ P M) (len : L.length=n) :
    Pide f e (θ+d) (Reunir f θ P d n) (listaMetas p false L) := by
  subst n
  exact fun _ inc h => tomar_bloques aj ban hd inc h pet

theorem pedir_unico (aj : Respeta f θ κ) (ban : Banda e θ κ p)
    (hd : d≤κ) (pet : Pide f e θ P A) :
    Pide f e (θ+d) (Reunir f θ P d 1) A := by
  have h := pedir_bloques (P:=P) (L:=[A]) aj ban hd
    (by intro M hm; simp at hm;exact hm.symm ▸ pet) (n:=1) rfl
  rwa [lista_una] at h

theorem pedir_hasta (aj : Respeta f θ κ) (ban : Banda e θ κ p)
    (pet : ∀ M ∈ L, Pide f e θ P M) (v : Pide f e θ P .nada) (len : L.length ≤ n) :
    Pide f e (θ+κ) (Reunir f θ P κ n) (listaMetas p false L) := by
  let q := n-L.length
  have ne : ∀ i : ℕ, listaMetas p false (List.replicate i .nada) = .nada := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => simp [List.replicate_succ,listaMetas,ih]
  have r : (L ++ List.replicate q Objetivo.nada).length=n := by
    simp [q];omega
  have h := pedir_bloques (P:=P) aj ban le_rfl (by
    intro M hm
    rcases List.mem_append.mp hm with t|t
    · exact pet M t
    · have eq := (List.mem_replicate.mp t).2
      rw [eq]
      exact v) r
  rw [dividir_metas _ _ (by simp),ne,separar_derecha] at h
  exact h

inductive Figura where
  | hoja (s : List ℕ)
  | nodo (izquierda derecha : Figura)
  deriving DecidableEq

namespace Figura

def una (n : ℕ) := hoja [n]
def altura : Figura → ℕ
  | hoja _ => 0
  | nodo x y => max x.altura y.altura + 1

def apta (ok : List ℕ → Bool) : Figura → Bool
  | hoja s => ok s
  | nodo x y => x.apta ok && y.apta ok

def solicitud (g : List ℕ → Objetivo) (p : ℕ) : Figura → Objetivo
  | hoja s => g s
  | nodo x y => separar p true (x.solicitud g p) (y.solicitud g p)

private theorem rellenar {base : Objetivo → Prop} (v : base .nada) (h : Cabe base p m A)
    (le : m≤n) : Cabe base p n A := by
  have vac (k : ℕ) : Cabe base p k .nada := by
    induction k with
    | zero => exact .hoja v
    | succ k ih => exact .dos ih ih
  induction le with
  | refl => exact h
  | @step n _ ih =>
    have f := Cabe.dos ih (vac n)
    rwa [separar_derecha] at f

private theorem cabe_aux {base : Objetivo → Prop} {ok : List ℕ → Bool} {g : List ℕ → Objetivo}
    (v : base .nada) (buenas : ∀ s, ok s = true → base (g s))
    (x : Figura) (h : x.apta ok=true) (le : x.altura ≤ n) :
    Cabe base p n (x.solicitud g p) := by
  induction x generalizing n with
  | hoja s => exact rellenar v (.hoja (buenas _ h)) (Nat.zero_le _)
  | nodo x y ix iy =>
    simp only [apta,Bool.and_eq_true] at h
    simp only [altura] at le
    cases n with
    | zero => omega
    | succ n => exact .dos (ix h.1 (by omega)) (iy h.2 (by omega))

theorem pedir {W : O.{w} → Prueba} {ok : List ℕ → Bool} {g : List ℕ → Objetivo}
    (aj : Respeta f θ κ) (ban : Banda e θ κ p)
    (v : ∀ i ≤ κ, Pide f e (θ+i) (W i) .nada)
    (buenas : ∀ s, ok s = true → ∀ i ≤ κ, Pide f e (θ+i) (W i) (g s))
    (x : Figura) (h : x.apta ok=true) (le : x.altura ≤ n) :
    Pide f e (θ+κ) (Arboles f θ W n κ) (x.solicitud g p) := by
  let base := fun M => ∀ i ≤ κ, Pide f e (θ+i) (W i) M
  have z := cabe_aux (base:=base) (p:=p) v buenas x h le
  exact fun _ inc t => tomar_arbol aj ban (fun _ r => r) z le_rfl inc t

end Figura

def cabeza (s : List ℕ) : Objetivo := varias (s.headD 0)
def capa (s : List ℕ) : Objetivo := listaMetas 2 false (s.map varias)
def hasta (m : ℕ) (s : List ℕ) : Bool := decide (s.headD 0 ≤ m)
def dieciseis (s : List ℕ) : Bool := decide (s.length≤16) && s.all (· ≤ 16)
def facil (k h : ℕ) (x : Figura) : Bool := x.apta (hasta k) && decide (x.altura ≤ h)

def parte1 (l : List Figura) := listaMetas 2 false (l.map (Figura.solicitud cabeza 1))
def pedido1 (l : List (List Figura)) := listaMetas 3 false (l.map parte1)
def pedido2 (l : List Figura) := listaMetas 3 false (l.map (Figura.solicitud cabeza 2))
def pedido3 (x : Figura) := x.solicitud capa 3

private theorem inicial_ok (f : Descenso.{w}) (a b : O.{w}) (x : Figura) (h : facil 1 4 x=true) :
    Pide f (escalaTres a b) a (Arboles f 0 (fun _ => Cortes 1) 4 a)
      (x.solicitud cabeza 1) := by
  have unos (i : O.{w}) (hi : i≤a) : Pide f (escalaTres a b) (0+i) (Cortes 1) .nada :=
    pedir_abajo (n:=0) (by decide) (by simpa using hi)
  have e := Bool.and_eq_true _ _ |>.mp h
  have q := x.pedir (W:=fun _ => Cortes 1) (g:=cabeza)
    (desde_cero f a) (banda1 a b) unos
    (fun s h i hi => pedir_abajo (of_decide_eq_true h) (by simpa using hi))
    e.1 (of_decide_eq_true e.2)
  rwa [zero_add] at q

def forma1 (l : List (List Figura)) : Bool :=
  decide (l.length=2) && l.all (fun s => decide (s.length=3) && s.all (facil 1 4))

def forma2 (l : List Figura) : Bool :=
  decide (l.length=3) && l.all (facil 3 3)

def forma3 (x : Figura) : Bool := x.apta dieciseis && decide (x.altura≤5)

variable {ξ η ζ : O.{w}}
abbrev tres (ξ η : O.{w}) := escalaTres (ω^ξ) (ω^η)

theorem primer_encaje (t : TresBandas f ξ η ζ) (l : List (List Figura)) (ok : forma1 l=true) :
    Pide f (tres ξ η) (Exponente ξ η ζ) (Primero f ξ η ζ) (pedido1 l) := by
  simp only [forma1,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  unfold Primero pedido1
  apply pedir_bloques t.final (banda3 _ _ _) le_rfl _ (by simpa using ok.1)
  rintro _ h
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp h
  obtain ⟨len,cond⟩ := ok.2 s hs
  unfold parte1
  apply pedir_bloques t.medio (banda2 _ _) le_rfl _ (by simpa using len)
  rintro _ h
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  exact inicial_ok _ _ _ x (cond _ hx)

theorem segundo_encaje (t : TresBandas f ξ η ζ) (l : List Figura) (ok : forma2 l=true) :
    Pide f (tres ξ η) (Exponente ξ η ζ) (Segundo f ξ η ζ) (pedido2 l) := by
  simp only [forma2,facil,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  unfold Segundo pedido2
  apply pedir_bloques t.final (banda3 _ _ _) le_rfl _ (by simpa using ok.1)
  rintro _ u
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp u
  obtain ⟨val,le⟩ := ok.2 _ hx
  refine x.pedir (ok:=hasta 3) t.medio (banda2 _ _) ?_ ?_ val le
  · intro i hi
    exact pedir_unico t.medio (banda2 _ _) hi (pedir_abajo (n:=0) (by decide) le_rfl)
  · intro s h i hi
    exact pedir_unico t.medio (banda2 _ _) hi (pedir_abajo (of_decide_eq_true h) le_rfl)

theorem tercer_encaje (t : TresBandas f ξ η ζ) (x : Figura) (ok : forma3 x=true) :
    Pide f (tres ξ η) (Exponente ξ η ζ) (Tercero f ξ η ζ) (pedido3 x) := by
  have bajo : ∀ l, dieciseis l = true → Pide f (tres ξ η) (ω^ξ+ω^η)
        (Reunir f (ω^ξ) (Cortes 16) (ω^η) 16) (capa l) := by
    intro l h
    simp only [dieciseis,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    apply pedir_hasta t.medio (banda2 _ _) _
      (pedir_abajo (n:=0) (by decide) le_rfl) (by simpa using h.1)
    rintro _ u
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp u
    exact pedir_abajo (h.2 _ hn) le_rfl
  obtain ⟨ok1,ok2⟩ := Bool.and_eq_true _ _ |>.mp ok
  unfold Tercero pedido3
  refine x.pedir (ok:=dieciseis) t.final (banda3 _ _ _) ?_ ?_ ok1 (of_decide_eq_true ok2)
  · intro i hi
    exact pedir_unico t.final (banda3 _ _ _) hi (bajo [] (by decide))
  · intro s h i hi
    exact pedir_unico t.final (banda3 _ _ _) hi (bajo s h)

end Particion592.Rangos
