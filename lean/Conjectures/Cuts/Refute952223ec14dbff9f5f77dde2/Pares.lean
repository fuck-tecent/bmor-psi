import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Interpretacion

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Pares.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Un testigo de color azul usa solamente dos vértices. Se comprueba
que tres testigos de ese mismo patrón producen un registro global. -/
namespace Particion592.Cronologia

structure Vertice where
  presente : Nat → Prop
  banda : Nat → Nat
  prioridad : Nat → Nat

def lado (A B : Vertice) (i : Nat) := if i % 2 = 0 then A else B

def dentro (t : Nat → Nat) (i m : Nat) := (i = 0 ∨ t (i-1)<m) ∧ m ≤ t i

/-- t i es el último entero del tramo i. En cada tramo debe alcanzarse la
banda prescrita y, cuando sea la banda fina, la prioridad prescrita. -/
structure LecturaPar (p : Patron) (A B : Vertice) where
  t : Nat → Nat
  h : Nat → Nat
  distintos : ∀ m, A.presente m → ¬ B.presente m
  crece : ∀ i, t i < t (i+1)
  orden : ∀ i j, (i,j) ∈ p.menores → h i < h j
  ultimo : ∀ i, i < p.bandas.length → (lado A B i).presente (t i)
  cubre : ∀ m, A.presente m ∨ B.presente m → ∃ i < p.bandas.length, m ≤ t i
  letras : ∀ i, i < p.bandas.length → ∀ m, dentro t i m →
    (A.presente m → i % 2=0) ∧ (B.presente m → i % 2=1)
  cota : ∀ i, i < p.bandas.length → ∀ m, (lado A B i).presente m → dentro t i m →
    (lado A B i).banda m ≤ p.banda i ∧
     ((lado A B i).banda m = p.fina → p.banda i = p.fina → (lado A B i).prioridad m ≤ h i)
  testigo : ∀ i, i < p.bandas.length → ∃ m, (lado A B i).presente m ∧ dentro t i m ∧
    (lado A B i).banda m = p.banda i ∧ (lado A B i).prioridad m = h i

def Azul (p : Patron) (A B : Vertice) : Prop := Nonempty (LecturaPar p A B)

private def izq (e : Nat) : Nat := if e < 2 then 0 else 1
private def der (e : Nat) : Nat := if e = 0 then 1 else 2

private def reunir (A B C : Vertice) (j : Nat) : Vertice :=
  match j with
  | 0 => A
  | 1 => B
  | _ => C

private theorem equiv (e i : Nat) :
    actor e i = if i % 2=0 then izq e else der e := by
  have h : i % 2=0 ∨ i % 2=1 := by omega
  match e with
  | 0 => rcases h with h|h <;> simp [actor,izq,der,h]
  | 1 => rcases h with h|h <;> simp [actor,izq,der,h]
  | n+2 => rcases h with h|h <;> simp [actor,izq,der,h]

private theorem presente_en_otro (e i : Nat) :
    actor e i = izq (otro e i) ∨ actor e i = der (otro e i) := by
  have h : i % 2=0 ∨ i % 2=1 := by omega
  match e with
  | 0 => rcases h with h|h <;> simp [otro,actor,izq,der,h]
  | 1 => rcases h with h|h <;> simp [otro,actor,izq,der,h]
  | n+2 => rcases h with h|h <;> simp [otro,actor,izq,der,h]

private theorem actor_cota (e i : Nat) : actor e i < 3 := by
  unfold actor; split <;> omega

private theorem coincide (v : Nat → Vertice) (e i : Nat) :
    v (actor e i) = lado (v (izq e)) (v (der e)) i := by
  rw [equiv]
  unfold lado
  split <;> rfl

variable {p : Patron} {A B C : Vertice}

private def poner (a : LecturaPar p A B) (b : LecturaPar p A C) (c : LecturaPar p B C)
    (e : Nat) : LecturaPar p (reunir A B C (izq e)) (reunir A B C (der e)) :=
  match e with
  | 0 => a
  | 1 => b
  | _+2 => c

private noncomputable def dato (A B C : Vertice) (f : Vertice → Nat → Nat) (m : Nat) : Nat := by
  classical
  exact if A.presente m then f A m else if B.presente m then f B m else f C m

private theorem dato_vale (a : LecturaPar p A B) (b : LecturaPar p A C) (c : LecturaPar p B C)
    (u : Vertice → Nat → Nat) (j : Nat) (hj : j<3) {m : Nat}
    (h : (reunir A B C j).presente m) : dato A B C u m = u (reunir A B C j) m := by
  have e : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases e with rfl|rfl|rfl
  · change A.presente m at h
    simp [dato,h,reunir]
  · change B.presente m at h
    have e : ¬ A.presente m := fun j => a.distintos m j h
    simp [dato,e,h,reunir]
  · change C.presente m at h
    have g : ¬ A.presente m := fun j => b.distintos m j h
    have k : ¬ B.presente m := fun j => c.distintos m j h
    simp [dato,g,k,reunir]

noncomputable def juntar (a : LecturaPar p A B) (b : LecturaPar p A C) (c : LecturaPar p B C) :
    Registro p where
  ocurre j := (reunir A B C j).presente
  banda := dato A B C Vertice.banda
  prioridad := dato A B C Vertice.prioridad
  t e := (poner a b c e).t
  h e := (poner a b c e).h
  crece e := (poner a b c e).crece
  respeta e := (poner a b c e).orden
  extremo e i _ hi := by
    rw [coincide (reunir A B C)]
    exact (poner a b c e).ultimo i hi
  termina e i _ _ m h := by
    apply (poner a b c (otro e i)).cubre m
    rcases presente_en_otro e i with h0|h1
    · left; rw [← h0]; exact h
    · right; rw [← h1]; exact h
  nombre e i _ _ m h j hj u := by
    have y := (poner a b c (otro e i)).letras j hj m u
    rw [equiv (otro e i) j]
    rcases presente_en_otro e i with h0|h1
    · rw [h0] at h ⊢
      simp [y.1 h]
    · rw [h1] at h ⊢
      simp [y.2 h]
  cota e i _ hi m h u := by
    rw [dato_vale a b c _ _ (actor_cota _ _) h,dato_vale a b c _ _ (actor_cota _ _) h]
    rw [coincide (reunir A B C)] at h ⊢
    exact (poner a b c e).cota i hi m h u
  alcanza e i _ hi := by
    obtain ⟨m,h,u,hb,hp⟩ := (poner a b c e).testigo i hi
    rw [← coincide] at h hb hp
    refine ⟨m,h,u,?_⟩
    rw [dato_vale a b c _ _ (actor_cota _ _) h,dato_vale a b c _ _ (actor_cota _ _) h]
    exact ⟨hb,hp⟩

theorem sin_triangulo (prohibido : Registro p → False)
    (u : Azul p A B) (v : Azul p A C) (w : Azul p B C) : False := by
  obtain ⟨a⟩ := u
  obtain ⟨b⟩ := v
  obtain ⟨c⟩ := w
  exact prohibido (juntar a b c)


end Particion592.Cronologia
