import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Trayecto

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Metas.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Peticiones de grupos y de bifurcaciones
Un requisito no vacío prescribe el número de cortes y una propiedad
de su lista de separaciones. Las uniones con prioridad solo se usan
para dos grupos. En las demás solo se prescribe una banda.
-/
noncomputable section
open Set Ordinal
namespace Particion592.Rangos
universe w

inductive Objetivo where
  | nada
  | pide (n : ℕ) (r : Valores → Prop)

def Objetivo.n : Objetivo → ℕ
  | nada => 0
  | pide n _ => n+1

def Objetivo.acepta : Objetivo → Valores → Prop
  | nada => fun l => l=[]
  | pide _ p => p

def varias : ℕ → Objetivo
  | 0 => .nada
  | n+1 => .pide n (fun l => l.length=n ∧ ∀ x ∈ l, x.banda=1)

def prioridad (x : Valor) (l r : Valores) : Prop :=
  (∀ a ∈ l, x.indice < a.indice) ∧ (∀ a ∈ r, x.indice < a.indice) ∧
  ∀ a ∈ l, ∀ b ∈ r, a.indice < b.indice

def separar (b : ℕ) (f : Bool) : Objetivo → Objetivo → Objetivo
  | .nada, v => v
  | .pide n p, .nada => .pide n p
  | .pide n p, .pide m q => .pide (n+m+1) (fun l =>
       ∃ a z c, l=a++z::c ∧ p a ∧ q c ∧ z.banda=b ∧ (f=true → prioridad z a c))

variable {b n m : ℕ} {f : Bool} {A B C : Objetivo}

@[simp] theorem varias_n (n : ℕ) : (varias n).n=n := by cases n <;> rfl

@[simp] theorem n_separar (A B : Objetivo) : (separar b f A B).n=A.n+B.n := by
  cases A <;> cases B <;> simp [Objetivo.n,separar]; omega

@[simp] theorem separar_derecha (A : Objetivo) : separar b f A .nada=A := by cases A <;> rfl

@[simp] theorem separar_izquierda (A : Objetivo) : separar b f .nada A=A := by rfl

theorem asociar (b : ℕ) (A B C : Objetivo) :
    separar b false (separar b false A B) C =
      separar b false A (separar b false B C) := by
  cases A with
  | nada => rfl
  | pide i p =>
    cases B with
    | nada => simp
    | pide j q =>
      cases C with
      | nada => simp
      | pide k r =>
        simp only [separar]
        congr 1
        · omega
        funext l
        apply propext
        constructor
        · rintro ⟨a,z,c,rfl,⟨u,x,v,rfl,hu,hv,hx,_⟩,hc,hz,_⟩
          exact ⟨u,x,v++z::c,by simp [List.append_assoc],hu,
            ⟨v,z,c,rfl,hv,hc,hz,by simp⟩,hx,by simp⟩
        · rintro ⟨a,z,c,rfl,ha,⟨u,x,v,rfl,hu,hv,hx,_⟩,hz,_⟩
          exact ⟨a++z::u,x,v,by simp [List.append_assoc],
            ⟨a,z,u,rfl,ha,hu,hz,by simp⟩,hv,hx,by simp⟩

def listaMetas (b : ℕ) (f : Bool) : List Objetivo → Objetivo
  | [] => .nada
  | x::l => separar b f x (listaMetas b f l)

@[simp] theorem lista_una (x : Objetivo) : listaMetas b f [x]=x := by simp [listaMetas]

theorem dividir_metas (l r : List Objetivo) (h : f=true → l.length+r.length ≤ 2) :
    listaMetas b f (l++r)=separar b f (listaMetas b f l) (listaMetas b f r) := by
  cases f with
  | false =>
    induction l with
    | nil => rfl
    | cons x l ih =>
      simp only [List.cons_append,listaMetas]
      rw [ih (by simp),asociar]
  | true =>
    cases r with
    | nil => simp [listaMetas]
    | cons y r =>
      cases l with
      | nil => rfl
      | cons x l =>
        have q := h rfl
        simp only [List.length_cons] at q
        have eq : l=[] := List.length_eq_zero_iff.mp (by omega)
        rw [eq,lista_una]
        rfl

theorem aceptar_union {i j : List ℕ} {l r : Valores} {a : Valor}
    (h : A.acepta l) (e : B.acepta r) (hi : i.length=A.n) (hj : j.length=B.n)
    (g : i ≠ [] → j ≠ [] → f=true → prioridad a l r) :
    (separar a.banda f A B).acepta (enlazar i j l r a) := by
  cases A with
  | nada =>
    have eq : i=[] := List.length_eq_zero_iff.mp hi
    simpa [eq,enlazar] using e
  | pide u p =>
    have ne : i≠[] := by rintro rfl; simp [Objetivo.n] at hi
    cases B with
    | nada =>
      have eq : j=[] := List.length_eq_zero_iff.mp hj
      simpa [eq,ne,enlazar] using h
    | pide v q =>
      have ne' : j≠[] := by rintro rfl; simp [Objetivo.n] at hj
      simp only [separar,Objetivo.acepta]
      exact ⟨l,a,r,by simp [enlazar,ne,ne'],h,e,rfl,g ne ne'⟩

def Ajuste (g : Pintor) (A : Objetivo) (x : Palabra) (t : List ℕ) : Prop :=
  ∀ p z, ∃ v, Medidas (g p z x) t v ∧ A.acepta v

def Obtener (g : Pintor) (A : Objetivo) (S : Set Palabra) : Prop :=
  Guion A.n (fun x t => x ∈ S ∧ Ajuste g A x t)

variable {g : Pintor} {S T : Set Palabra}

theorem Obtener.nada (g : Pintor) (h : S.Nonempty) : Obtener g .nada S := by
  obtain ⟨x,hx⟩ := h
  exact ⟨x,hx,fun _ _ => ⟨[],.vacia,rfl⟩⟩

theorem Medidas.largo {x v l} (h : Medidas x l v) : List.length v + 1 = l.length ∨ l=[] := by
  induction h with
  | vacia => exact .inr rfl
  | una => exact .inl rfl
  | mas _ _ ih =>
    simp only [List.length_cons,List.cons_ne_nil,or_false] at *
    omega

theorem obtener_bajo {d : Descenso.{w}} {θ : O.{w}} (reg : Correcto g 1 (cod d θ))
    (incl : S ⊆ cod d θ) (h : Cortes n S) (le : m ≤ n) : Obtener g (varias m) S := by
  unfold Obtener
  rw [varias_n]
  apply (h.menos le).guion.valido
  intro x t len bien hx
  refine ⟨hx,fun p z => ?_⟩
  obtain ⟨v,hv⟩ := Medidas.existen bien.1 (g p z x)
  refine ⟨v,hv,?_⟩
  cases m with
  | zero =>
    have eq := List.length_eq_zero_iff.mp len
    subst t;cases hv;rfl
  | succ m =>
    have l := hv.largo
    have ne : t ≠ [] := by intro e;subst t;simp at len
    have eq := l.resolve_right ne
    refine ⟨by omega,?_⟩
    intro y hy
    have e := hv.limites (reg _ (incl hx) _ _) bien.2 y hy
    unfold En at e
    omega

/-- Para una lista de hijos se conserva, cuando se usa solo uno,
la posición de los índices internos dentro de la porción ocupada. -/
def Fragmento (g : Pintor) (b : ℕ) (A : Objetivo) (unico : Bool) (l : List Palabra)
    (t : List ℕ) : Prop :=
  ∀ (u p : ℕ), u < p → ∀ z,
    ∃ v, Medidas (juntarHijos g ⟨b,u⟩ p z l) t v ∧ A.acepta v ∧
      (unico=true → ∀ a ∈ v, p ≤ a.indice ∧ a.indice < p+l.flatten.length)

def EnHijos (g : Pintor) (b : ℕ) (A : Objetivo) (unico : Bool) (F : Set (List Palabra)) :=
  Guion A.n (fun w t => ∃ l ∈ F, w=l.flatten ∧ Fragmento g b A unico l t)

end Particion592.Rangos
