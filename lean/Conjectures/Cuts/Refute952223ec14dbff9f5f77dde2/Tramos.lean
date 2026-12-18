import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Patrones

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Tramos.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Elecciones alternadas
Un bloque empieza en la coordenada que se elige al responder a un umbral.
La siguiente respuesta puede empezar por encima de toda la porción ya fijada.
-/
noncomputable section
open Set Ordinal
namespace Particion592.Rangos
universe w

abbrev Bloques := List Palabra

inductive Reparte : Palabra → List ℕ → Bloques → Prop where
  | ultimo (x : Palabra) : Reparte x [] [x]
  | paso (p : Palabra) {x t l} : Reparte x t l →
      Reparte (p++x) (p.length::mover p.length t) (p::l)

variable {x y p q : Palabra} {t : List ℕ} {l r v : Bloques} {m n j : ℕ}
variable {P : Senalado} {A B : Bloques → Prop}

theorem Reparte.palabra (h : Reparte x t l) : l.flatten=x := by
  induction h with
  | ultimo => simp
  | paso _ _ ih => simp [ih]

theorem Reparte.cantidad (h : Reparte x t l) : l.length=t.length+1 := by
  induction h with
  | ultimo => rfl
  | paso _ _ ih => simp [mover,ih]

theorem Reparte.antes (h : Reparte x t (q::l)) (p : Palabra) :
    Reparte (p++x) (mover p.length t) ((p++q)::l) := by
  cases h with
  | ultimo => exact .ultimo _
  | paso _ h =>
    simpa only [mover_cons,mover_dos,List.length_append,List.append_assoc]
      using Reparte.paso (p++q) h

def Etapas : ℕ → (Bloques → Prop) → Prop
  | 0, Q => Q []
  | k+1, Q => ∀ N : ℕ, ∃ a > N, ∃ u : Palabra, Etapas k (fun l => Q ((a::u)::l))

theorem Etapas.cambiar (e : Etapas n A) (h : ∀ t, A t → B t) : Etapas n B := by
  induction n generalizing A B with
  | zero => exact h [] e
  | succ n ih =>
    intro N
    obtain ⟨a,ha,u,g⟩ := e N
    exact ⟨a,ha,u,ih g (fun t => h ((a::u)::t))⟩

theorem Etapas.existe (e : Etapas n A) : ∃ t, A t := by
  induction n generalizing A with
  | zero => exact ⟨[],e⟩
  | succ n ih =>
    obtain ⟨a,_,u,g⟩ := e 0
    obtain ⟨t,r⟩ := ih g
    exact ⟨_,r⟩

theorem Guion.organizar (e : Guion n P) :
    ∃ p, Etapas n (fun t => ∃ x i, P x i ∧ Reparte x i (p::t)) := by
  induction n generalizing P with
  | zero =>
    obtain ⟨x,h⟩ := e
    exact ⟨x,x,[],h,.ultimo _⟩
  | succ n ih =>
    obtain ⟨p,g⟩ := e
    refine ⟨p,?_⟩
    intro N
    obtain ⟨a,ha,t⟩ := g N
    obtain ⟨u,r⟩ := ih t
    refine ⟨a,ha,u,r.cambiar ?_⟩
    rintro v ⟨x,i,h,m⟩
    have q := Reparte.paso p (m.antes [a])
    exact ⟨_,_,h,by simpa only [List.singleton_append,List.length_singleton,mover_dos] using q⟩

/-- 'a' y 'b' son las listas de bloques de las dos palabras. -/
inductive Trenza : Bloques → Bloques → Bloques → Prop where
  | vacia : Trenza [] [] []
  | paso {a b t : Bloques} (x : Palabra) : Trenza b a t → Trenza (x::a) b (x::t)

inductive Separados : ℕ → Bloques → Prop where
  | vacio (N : ℕ) : Separados N []
  | bloque {N a : ℕ} {u : Palabra} {l : Bloques} :
      N < a → Separados (a::u).sum l → Separados N ((a::u)::l)

theorem alternar (h : Etapas n A) (g : Etapas m B) (le : m≤n) (lo : n≤m+1) (N : ℕ) :
    ∃ a b t, A a ∧ B b ∧ Trenza a b t ∧ Separados N t := by
  generalize me : n+m=k
  induction k generalizing n m A B N with
  | zero =>
    have e1 : n=0 := by omega
    have e2 : m=0 := by omega
    subst n;subst m
    exact ⟨[],[],[],h,g,.vacia,.vacio _⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨a,ha,u,q⟩ := h N
      obtain ⟨b,c,t,tb,tc,nt,et⟩ := ih g q (by omega) (by omega) (a::u).sum (by omega)
      exact ⟨_,_,_,tc,tb,.paso _ nt,.bloque ha et⟩

def Seleccion (g : Pintor) (M : Objetivo) (S : Set Palabra) (l : Bloques) :=
  l.flatten ∈ S ∧ ∃ i, i.length=M.n ∧ Bien l.flatten.length i ∧
    Ajuste g M l.flatten i ∧ Reparte l.flatten i l

def Listo (g : Pintor) (M : Objetivo) (S : Set Palabra) :=
  ∀ N : ℕ, ∃ a > N, ∃ p : Palabra, Etapas M.n (fun t => Seleccion g M S ((a::p)::t))

variable {f : Descenso.{w}} {e : Escala.{w}} {d : O.{w}} {S : Set Palabra} {M F : Objetivo}
variable {U : Prueba}

theorem preparar (h : Perdida lexN d (cod f d) U) (g : Pide f e d U M)
    (pos : 0<M.n) (hd : 0<d) (s : Completa f d S) :
    Listo (nivelesCodigo f e d) M S := by
  intro N
  obtain ⟨j,q⟩ := h.cabecera_fija (s.recortar hd N)
  have inc : Fibra cabecera (altos S N) j ⊆ cod f d := fun _ u => s.1 u.1.1
  have inicial := g _ inc q
  let R : Senalado := fun x t => x ∈ Fibra cabecera (altos S N) j ∧
    t.length=M.n ∧ Bien x.length t ∧ Ajuste (nivelesCodigo f e d) M x t
  have elec : Guion M.n R :=
    Guion.valido inicial (fun _ _ len bien v => ⟨v.1,len,bien,v.2⟩)
  obtain ⟨p,lp⟩ := elec.organizar
  have no_nil : p≠[] := by
    intro vac
    subst p
    obtain ⟨k,hk⟩ : ∃ k, M.n=k+1 := ⟨M.n-1,by omega⟩
    rw [hk] at lp
    obtain ⟨a,ha,u,v⟩ := lp j
    obtain ⟨_,x,_,r,l⟩ := v.existe
    have w := r.1.2
    rw [← l.palabra] at w
    have eq : a=j := w
    omega
  obtain ⟨a,t,rfl⟩ := List.exists_cons_of_ne_nil no_nil
  obtain ⟨_,x,_,u,v⟩ := lp.existe
  have gt := u.1.1.2
  rw [← v.palabra] at gt
  refine ⟨a,gt,t,lp.cambiar ?_⟩
  rintro l ⟨y,i,hq,o⟩
  unfold Seleccion
  rw [←o.palabra] at hq o
  exact ⟨hq.1.1.1,i,hq.2.1,hq.2.2.1,hq.2.2.2,o⟩

theorem entrelazado {g : Pintor} (a : Listo g M S) (b : Listo g F S)
    (num : M.n=F.n+1) :
    ∃ x y t, Seleccion g M S x ∧ Seleccion g F S y ∧ Trenza x y t ∧ Separados 0 t := by
  obtain ⟨i,hi,p,h⟩ := a 0
  obtain ⟨j,hj,q,k⟩ := b (i::p).sum
  obtain ⟨x,y,t,u,v,l,w⟩ := alternar h k (by omega) (by omega) (j::q).sum
  exact ⟨_,_,_,u,v,.paso _ (.paso _ l),.bloque hi (.bloque hj w)⟩

end Particion592.Rangos
