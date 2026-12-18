import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Encaje
import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Pares

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Muestras.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Listas concretas de peticiones para los tres patrones. -/
noncomputable section
open Ordinal Particion592.Cronologia
open scoped Ordinal
namespace Particion592.Rangos
universe w
open Figura

def x1 : List (List Figura) :=
  [[nodo (nodo (una 1) (nodo (una 1) (una 1))) (una 1),una 1,una 0],
   [una 1,nodo (una 1) (nodo (nodo (una 1) (una 1)) (una 1)),una 0]]

def y1 : List (List Figura) :=
  [[una 1,nodo (nodo (nodo (una 1) (una 1)) (una 1))
       (nodo (una 1) (nodo (una 1) (nodo (una 1) (una 1)))),una 1],
   [una 0,una 0,una 0]]

def x2 : List Figura :=
  [nodo (una 3) (una 1),una 1,nodo (una 1) (una 3)]

def y2 : List Figura :=
  [nodo (nodo (nodo (una 1) (una 1)) (una 2))
     (nodo (una 2) (nodo (una 1) (una 1))),una 0,una 0]

def x3 : Figura :=
  nodo (nodo (hoja [3]) (hoja [2])) (nodo (hoja [1])
    (nodo (nodo (nodo (hoja [1,3,1]) (hoja [1])) (hoja [1])) (hoja [3])))

def y3 : Figura :=
  nodo (nodo (hoja [2,1,1,1,1,1]) (hoja [1])) (hoja [1,2,2,2])

theorem aptas1 : forma1 x1 = true ∧ forma1 y1 = true := by decide
theorem aptas2 : forma2 x2 = true ∧ forma2 y2 = true := by decide
theorem aptas3 : forma3 x3 = true ∧ forma3 y3 = true := by decide

def Formato (p : Patron) (n : ℕ) : Prop :=
  2 ≤ n ∧ p.bandas.length=2*n+1 ∧
  4 ≤ p.banda 0 ∧ p.banda 1=p.banda 0 ∧ p.banda (2*n-1)=p.banda 0 ∧ p.banda (2*n)=p.banda 0 ∧
  (∀ q ∈ p.menores, 2 ≤ q.1 ∧ q.1+2 < p.bandas.length ∧
     2 ≤ q.2 ∧ q.2+2 < p.bandas.length ∧ q.1 % 2=q.2 % 2) ∧
  (∀ v ∈ p.bandas, v ≤ p.banda 0)

def nivelesPar (p : Patron) (n d : ℕ) :=
  (List.range (n-d-1)).map fun j => p.banda (2+2*j+d)

def pos (i : ℕ) := (i-2)/2

def ordenPar (p : Patron) (d : ℕ) :=
  (p.menores.filter (fun r => r.1 % 2 == d)).map fun r => (pos r.1,pos r.2)

def Coincide (p : Patron) (n d : ℕ) (v : Valores) :=
  v.map Valor.banda = nivelesPar p n d ∧
    ∀ r ∈ ordenPar p d, (leer v r.2).indice < (leer v r.1).indice

def Suficiente (p : Patron) (n d : ℕ) (a : Objetivo) :=
  a.n=n-d ∧ ∀ t, a.acepta t → Coincide p n d t

theorem formato1 : Formato primero 10 := by unfold Formato;decide
theorem formato2 : Formato segundo 9 := by unfold Formato;decide
theorem formato3 : Formato tercero 16 := by unfold Formato;decide

theorem desunir {v : Valores} {b : ℕ} {q : Bool} {A B : Objetivo}
    (h : (separar b q A B).acepta v) (a : 0<A.n) (c : 0<B.n) :
    ∃ l x r, v=l++x::r ∧ A.acepta l ∧ B.acepta r ∧ x.banda=b ∧
       (q=true → prioridad x l r) := by
  cases A with
  | nada => simp [Objetivo.n] at a
  | pide =>
    cases B with
    | nada => simp [Objetivo.n] at c
    | pide => exact h

theorem una_corte {v : Valores} (h : (varias 1).acepta v) : v=[] :=
  List.length_eq_zero_iff.mp h.1

theorem dos_cortes {v : Valores} (h : (varias 2).acepta v) :
    ∃ x, v=[x] ∧ x.banda=1 := by
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp h.1
  exact ⟨x,rfl,h.2 _ List.mem_cons_self⟩

theorem tres_cortes {v : Valores} (h : (varias 3).acepta v) :
    ∃ x y, v=[x,y] ∧ x.banda=1 ∧ y.banda=1 := by
  have l : v.length=2 := h.1
  cases v with
  | nil => simp at l
  | cons x v =>
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj l)
    exact ⟨x,y,rfl,h.2 _ List.mem_cons_self,h.2 _ (by simp)⟩

end Particion592.Rangos
