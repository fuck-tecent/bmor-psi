import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Separaciones

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Trayecto.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# El valor asignado a cada coordenada de los códigos

El índice del nodo es su posición en preorden. El último valor puede depender
de la continuación. Se conserva de forma explícita como parámetro z.
-/
noncomputable section
open Set Ordinal
namespace Particion592.Rangos
universe w

structure Escala where
  grado : O.{w} → ℕ
  positivo : ∀ d, 1 ≤ grado d
  mono : Monotone grado

abbrev Pintor := ℕ → Valor → Palabra → Valores

def Correcto (g : Pintor) (b : ℕ) (U : Set Palabra) : Prop :=
  ∀ x ∈ U, ∀ p z, Valida (g p z x) x.length b p (p+x.length) z

def juntarHijos (g : Pintor) (a : Valor) (p : ℕ) (z : Valor) : List Palabra → Valores
  | [] => []
  | x :: v => g p (if v=[] then z else a) x ++ juntarHijos g a (p+x.length) z v

variable {n p : ℕ} {f : Descenso.{w}} {d : O.{w}} {x : Palabra} {a z : Valor}
variable {v : List Palabra} {g : Pintor}

theorem largo_positivo (h : v ≠ []) (ok : ∀ x ∈ v, x ∈ cod f d) : 0 < v.flatten.length := by
  cases v with
  | nil => contradiction
  | cons x v =>
    have := List.length_pos_iff.mpr (no_vacia (ok x List.mem_cons_self))
    rw [List.flatten_cons,List.length_append]
    omega

theorem juntos_validos (regla : Correcto g a.banda (cod f d))
    (hb : 1 ≤ a.banda) (hp : a.indice < p) (ok : ∀ x ∈ v, x ∈ cod f d) :
    Valida (juntarHijos g a p z v) v.flatten.length a.banda a.indice
      (p+v.flatten.length) z := by
  induction v generalizing p with
  | nil =>
    refine ⟨rfl,?_,?_⟩ <;> simp
  | cons x v ih =>
    have hv : ∀ y ∈ v, y ∈ cod f d := fun y hy => ok y (List.mem_cons_of_mem x hy)
    have t := regla x (ok x List.mem_cons_self) p (if v=[] then z else a)
    have u := ih (p:=p+x.length) (by omega) hv
    rw [juntarHijos,List.flatten_cons,List.length_append]
    refine Valida.pegar (t.aumentar le_rfl hp.le (by omega))
      (u.aumentar le_rfl le_rfl (by omega)) ?_ ?_
    · intro l
      have e : v≠[] := by rintro rfl; simp at l
      simp only [e,↓reduceIte,En]
      omega
    · intro l
      have e : v=[] := by
        by_contra h
        have := largo_positivo h hv
        omega
      simp [e]

def sobre (f : Descenso.{w}) (b : Escala.{w}) (d : O.{w}) (g : Pintor) : Pintor := fun p z x =>
  let l := hijos f d x
  if l=[] then [z] else
    ⟨1,p⟩ :: juntarHijos g ⟨b.grado (d+1),p⟩ (p+1) z l

def nivelesCodigo (f : Descenso.{w}) (b : Escala.{w}) (d : O.{w}) : Pintor := by
  classical
  exact if h : d=0 then fun _ z _ => [z]
    else if t : ∃ i, d=i+1 then
      sobre f b t.choose (nivelesCodigo f b t.choose)
    else fun p z x => ⟨1,p⟩ ::
      nivelesCodigo f b (f.paso d (cabecera x)) (p+1) z x.tail
termination_by d
decreasing_by
  · exact lt_of_lt_of_eq (lt_add_of_pos_right _ zero_lt_one) t.choose_spec.symm
  · exact f.menor d ⟨h,t⟩ _

variable {b : Escala.{w}}

theorem en_cero_valor (f : Descenso.{w}) (b : Escala.{w}) :
    nivelesCodigo f b 0 = fun _ z _ => [z] := by
  rw [nivelesCodigo];split
  · rfl
  · contradiction

theorem valor_sucesor (f : Descenso.{w}) (b : Escala.{w}) (d : O.{w}) :
    nivelesCodigo f b (d+1) = sobre f b d (nivelesCodigo f b d) := by
  rw [nivelesCodigo]
  split
  · next h => exact ((add_pos_of_right zero_lt_one d).ne' h).elim
  split
  · next h =>
      have eq : Order.succ d = Order.succ h.choose := by
        exact (Order.succ_eq_add_one d).trans
          (h.choose_spec.trans (Order.succ_eq_add_one h.choose).symm)
      have h1 := Order.succ_injective eq
      exact congrArg (fun v => sobre f b v (nivelesCodigo f b v)) h1.symm
  · next h => exact (h ⟨d,rfl⟩).elim

theorem valor_limite (h : Limite d) (p : ℕ) (z : Valor) (x : Palabra) :
    nivelesCodigo f b d p z x = ⟨1,p⟩ ::
      nivelesCodigo f b (f.paso d (cabecera x)) (p+1) z x.tail := by
  rw [nivelesCodigo]
  split
  · exact (h.1 ‹d = 0›).elim
  split
  · exact (h.2 ‹∃ i, d=i+1›).elim
  · rfl

private theorem una_valida {z : Valor} (b n : ℕ) : Valida [z] 1 b n (n+1) z := by
  refine ⟨rfl,?_,?_⟩
  · intro j hj;omega
  · intro j hj;rw [show j=0 by omega];rfl

theorem valores_correctos (f : Descenso.{w}) (b : Escala.{w}) (d : O.{w}) :
    Correcto (nivelesCodigo f b d) (b.grado d) (cod f d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro x hx p z
    by_cases h : d=0
    · subst d
      obtain ⟨a,rfl⟩ := en_cero hx
      rw [en_cero_valor]
      exact una_valida _ _
    by_cases e : ∃ i, d=i+1
    · obtain ⟨i,rfl⟩ := e
      have base := ih i (lt_add_of_pos_right _ zero_lt_one)
      have au : Correcto (nivelesCodigo f b i) (b.grado (i+1)) (cod f i) :=
        fun y hy r t => (base y hy r t).aumentar (b.mono le_self_add) le_rfl le_rfl
      obtain ⟨eq,ok⟩ := hijos_spec hx
      have len : x.length=(hijos f i x).flatten.length+1 := congrArg List.length eq
      rw [valor_sucesor,len]
      unfold sobre
      dsimp only
      split
      · next em =>
        rw [em]
        exact una_valida _ _
      · next ne =>
        have u := juntos_validos (a:=⟨b.grado (i+1),p⟩) (z:=z) (p:=p+1)
          au (b.positivo _) (Nat.lt_succ_self _) ok
        rw [show p+((hijos f i x).flatten.length+1)=p+1+(hijos f i x).flatten.length by omega]
        refine u.prefijo (largo_positivo ne ok) ?_
        exact ⟨le_rfl,b.positivo _,le_rfl,by dsimp;omega⟩
    have l : Limite d := ⟨h,e⟩
    have lt := f.menor _ l (cabecera x)
    have hc := en_limite l hx
    have u := ih _ lt _ hc (p+1) z
    have len : x.length=x.tail.length+1 := by
      have := no_vacia hx
      cases x with
      | nil => contradiction
      | cons => rfl
    rw [valor_limite l,len]
    have w := u.aumentar (b.mono lt.le) (Nat.le_succ p)
      (show p+1+x.tail.length ≤ p+(x.tail.length+1) by omega)
    exact w.prefijo (List.length_pos_iff.mpr (no_vacia hc))
      ⟨le_rfl,b.positivo _,le_rfl,by dsimp;omega⟩

end Particion592.Rangos
