import Mathlib.Data.List.Basic

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Cronologia.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Condiciones necesarias de un triángulo

Cada pareja tiene una sucesión de tramos alternados. El instante de un
tramo es su último entero. Las alturas dentro de la banda refinada se
sustituyen por sus rangos naturales, con el mismo rango en caso de igualdad.
-/
namespace Particion592.Cronologia

structure Patron where
  bandas : List Nat
  fina : Nat
  menores : List (Nat × Nat)

def primero : Patron :=
  ⟨[4,4,1,2,1,1,1,1,2,1,3,1,2,1,1,1,1,2,1,4,4], 1,
    [(2,6),(4,2),(18,14),(16,18),(7,9),(5,7),(13,11),(15,13)]⟩

def segundo : Patron :=
  ⟨[4,4,1,2,1,2,2,1,3,2,3,1,2,2,1,2,1,4,4], 2,
    [(5,9),(3,5),(13,9),(15,13)]⟩

def tercero : Patron :=
  ⟨[4,4,1,1,1,2,3,2,1,2,3,2,3,2,2,3,1,3,1,2,2,1,3,2,3,1,3,2,1,1,1,4,4], 3,
    [(6,10),(12,6),(26,12),(24,26),(22,24),(15,17)]⟩

-- Los pares 0,1,2 son AB, AC y BC respectivamente.
def actor (e i : Nat) : Nat :=
  match e with
  | 0 => i % 2
  | 1 => 2 * (i % 2)
  | _ => 1 + i % 2

def otro (e i : Nat) : Nat :=
  match e with
  | 0 => if i % 2 == 0 then 1 else 2
  | 1 => if i % 2 == 0 then 0 else 2
  | _ => if i % 2 == 0 then 0 else 1

def Patron.banda (p : Patron) (i : Nat) := p.bandas[i]?.getD 0

/-- Para apoyo se permiten tramos de la misma banda o de una más alta.
Para pertenencia solo se exige que se trate del mismo vértice. -/
def opciones (p : Patron) (apoyo : Bool) (e i : Nat) : List Nat :=
  (List.range p.bandas.length).filter fun j =>
    actor (otro e i) j == actor e i && (!apoyo || decide (p.banda i ≤ p.banda j))

/-- Primero se exige que el tramo opuesto empiece antes del fin de este.
Si hay que comprobar el turno, el extremo derecho debe pertenecer al otro
intervalo. Para el apoyo basta la intersección y la desigualdad de rango. -/
def condicion (p : Patron) (t h : Nat → Nat → Nat) (apoyo : Bool) (e i j : Nat) : Prop :=
  let f := otro e i
  (if j == 0 then True else t f (j-1) < t e i) ∧
  (if apoyo then (if i == 0 then True else t e (i-1) < t f j)
    else ¬ t f j < t e i) ∧
  (if apoyo && p.banda i == p.fina && p.banda j == p.fina then ¬ h f j < h e i else True)

/-- Los tiempos se prolongan crecientemente por encima de la última posición.
Solo se piden contactos para los tres pares y las posiciones indicadas. -/
structure Modelo (p : Patron) where
  t : Nat → Nat → Nat
  h : Nat → Nat → Nat
  crece : ∀ e i, t e i < t e (i+1)
  respeta : ∀ e a b, (a,b) ∈ p.menores → h e a < h e b
  requisito : ∀ a e i, e < 3 → i < p.bandas.length →
    ∃ j ∈ opciones p a e i, condicion p t h a e i j

namespace Modelo
variable {p : Patron}

def vale (s : Modelo p) := condicion p s.t s.h

def descartar (f : Nat → Prop) : List Nat → Prop
  | [] => False
  | j :: l => (¬ f j) → descartar f l

theorem usar {f : Nat → Prop} {l : List Nat} (h : ∃ i ∈ l, f i) :
    descartar f l := by
  induction l with
  | nil => simp at h
  | cons a t ih =>
    intro hn
    apply ih
    obtain ⟨b,hb,hp⟩ := h
    exact ⟨b,(List.mem_cons.mp hb).resolve_left (fun he => hn (he ▸ hp)),hp⟩

theorem salida (s : Modelo p) (a : Bool) (e i : Nat) (he : e < 3) (hi : i < p.bandas.length) :
    descartar (s.vale a e i) (opciones p a e i) :=
  usar (s.requisito a e i he hi)

end Modelo

theorem opuesta {a b c : Nat} (u : ¬ a < b) (v : ¬ b < c) (w : a < c) : False :=
  Nat.not_lt_of_ge (Nat.le_trans (Nat.le_of_not_gt v) (Nat.le_of_not_gt u)) w

end Particion592.Cronologia
