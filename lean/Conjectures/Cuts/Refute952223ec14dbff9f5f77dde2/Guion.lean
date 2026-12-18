import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Umbral

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Guion.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Sistemas de elecciones con testigos en las posiciones de los cortes

Se numeran las coordenadas a partir de cero. Un corte en i precede a
la coordenada i. Las elecciones intermedias de un guion pueden depender
de las anteriores. Una continuación puede depender de todo el resultado.
-/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

abbrev Senalado := Palabra → List ℕ → Prop

def mover (n : ℕ) (t : List ℕ) := t.map (n+·)

@[simp] theorem mover_nil (n : ℕ) : mover n [] = [] := rfl
@[simp] theorem mover_cons (n a : ℕ) (t : List ℕ) :
    mover n (a::t) = (n+a)::mover n t := rfl
@[simp] theorem mover_app (n : ℕ) (p q : List ℕ) :
    mover n (p++q) = mover n p ++ mover n q := List.map_append
@[simp] theorem mover_dos (a b : ℕ) (t : List ℕ) :
    mover a (mover b t) = mover (a+b) t := by
  simp [mover,List.map_map,Function.comp_def,Nat.add_assoc]
@[simp] theorem mover_cero (t : List ℕ) : mover 0 t = t := by simp [mover]

def Guion : ℕ → Senalado → Prop
  | 0, R => ∃ x, R x []
  | n+1, R => ∃ p : Palabra, ∀ L, ∃ a > L, Guion n (fun x t =>
        R (p ++ a::x) (p.length :: mover (p.length+1) t))

def Bien (l : ℕ) (t : List ℕ) : Prop :=
  t.Pairwise (· < ·) ∧ ∀ i ∈ t, i < l

variable {n m k : ℕ} {P Q : Senalado} {x y : Palabra} {t : List ℕ}

theorem Bien.mover (h : Bien n t) (d : ℕ) : Bien (d+n) (Rangos.mover d t) := by
  simp only [Bien,Rangos.mover,List.pairwise_map,List.mem_map]
  refine ⟨h.1.imp (fun h => Nat.add_lt_add_left h _),?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact Nat.add_lt_add_left (h.2 _ hz) _

theorem Bien.corte (h : Bien n t) (p : ℕ) : Bien (p+(1+n)) (p::Rangos.mover (p+1) t) := by
  have a := h.mover (p+1)
  rw [← Nat.add_assoc]
  refine ⟨List.pairwise_cons.mpr ⟨?_,a.1⟩,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj
    omega
  intro x hx
  exact (List.mem_cons.mp hx).elim (by intro eq;omega) (a.2 _)

theorem Guion.valido (g : Guion n P) (h : ∀ x t, t.length = n → Bien x.length t →
    P x t → Q x t) : Guion n Q := by
  induction n generalizing P Q with
  | zero =>
    obtain ⟨x,hx⟩ := g
    exact ⟨x,h _ _ rfl (by simp [Bien]) hx⟩
  | succ n ih =>
    obtain ⟨p,lib⟩ := g
    refine ⟨p,fun L => ?_⟩
    obtain ⟨a,ha,resto⟩ := lib L
    refine ⟨a,ha,ih resto ?_⟩
    intro x t len bien u
    exact h _ _ (by simp [Rangos.mover,len]) (by
      rw [List.length_append,List.length_cons,Nat.add_comm x.length]
      exact bien.corte _) u

theorem Guion.cambiar (g : Guion n P) (h : ∀ x t, P x t → Q x t) : Guion n Q :=
  g.valido fun x t _ _ => h x t

theorem Guion.iniciar (p : Palabra)
    (g : Guion n (fun x t => P (p++x) (mover p.length t))) : Guion n P := by
  cases n with
  | zero =>
    obtain ⟨x,h⟩ := g
    exact ⟨p++x,h⟩
  | succ n =>
    obtain ⟨q,f⟩ := g
    refine ⟨p++q,fun L => ?_⟩
    obtain ⟨a,ha,r⟩ := f L
    refine ⟨a,ha,r.cambiar ?_⟩
    intro x t h
    simpa only [List.append_assoc,List.length_append,mover_cons,mover_dos,
      Nat.add_assoc] using h

theorem Guion.seguir (g : Guion n P)
    (h : ∀ x t, P x t → Guion m (fun y v => Q (x++y) (t++mover x.length v))) :
    Guion (n+m) Q := by
  induction n generalizing P Q with
  | zero =>
    obtain ⟨x,u⟩ := g
    rw [Nat.zero_add]
    exact Guion.iniciar x (h x [] u)
  | succ n ih =>
    rw [Nat.succ_add]
    obtain ⟨p,f⟩ := g
    refine ⟨p,fun L => ?_⟩
    obtain ⟨a,ha,r⟩ := f L
    refine ⟨a,ha,ih r ?_⟩
    intro x t u
    refine (h _ _ u).cambiar ?_
    intro y v z
    simpa only [List.append_assoc,List.length_append,List.length_cons,List.cons_append,
      mover_app,mover_dos,Nat.add_assoc,Nat.add_comm x.length 1] using z

theorem Guion.existe (g : Guion n P) : ∃ x t, P x t := by
  induction n generalizing P with
  | zero =>
    obtain ⟨x,h⟩ := g
    exact ⟨x,[],h⟩
  | succ n ih =>
    obtain ⟨p,f⟩ := g
    obtain ⟨a,_,r⟩ := f 0
    obtain ⟨x,t,h⟩ := ih r
    exact ⟨_,_,h⟩

theorem Cortes.guion {S : Set Palabra} (e : Cortes n S) :
    Guion n (fun x _ => x ∈ S) := by
  induction e with
  | fin h => exact h
  | @fijo n m S _ ih => exact Guion.iniciar [m] ih
  | @elegir n S a crece _ ih => exact ⟨[],fun L => ⟨a L,crece L,ih L⟩⟩

theorem Cortes.no_vacio {S : Set Palabra} (h : Cortes n S) : S.Nonempty := by
  obtain ⟨x,_,hx⟩ := h.guion.existe
  exact ⟨x,hx⟩

theorem Cortes.menos {S : Set Palabra} (h : Cortes n S) (le : m ≤ n) : Cortes m S := by
  induction h generalizing m with
  | fin e =>
    have z : m=0 := by omega
    exact z.symm ▸ Cortes.fin e
  | fijo _ ih => exact .fijo (ih le)
  | @elegir n S a gt h ih =>
    cases m with
    | zero =>
      obtain ⟨x,hx⟩ := (h 0).no_vacio
      exact .fin ⟨a 0::x,hx⟩
    | succ m =>
      exact .elegir a gt fun l => ih l (Nat.le_of_succ_le_succ le)

theorem Guion.prefijo_no_vacio {S : Set Palabra} {d : ℕ}
    (inc : ∀ x t, P x t → x ∈ Fibra cabecera S d)
    (g : Guion (n+1) P) :
    ∃ p : Palabra, p ≠ [] ∧ ∀ L, ∃ a > L, Guion n (fun x t =>
        P (p ++ a::x) (p.length :: mover (p.length+1) t)) := by
  obtain ⟨p,hp⟩ := g
  refine ⟨p,?_,hp⟩
  rintro rfl
  obtain ⟨a,ha,q⟩ := hp d
  obtain ⟨x,t,hx⟩ := q.existe
  have eq : a=d := (inc _ _ hx).2
  omega

theorem Perdida.cabecera_fija {f : Descenso.{w}} {d : O.{w}} {S : Set Palabra} {B : Prueba}
    (h : Perdida lexN d (cod f d) B) (c : Completa f d S) :
    ∃ j, B (Fibra cabecera S j) := by
  obtain ⟨R,_,pe,perdida⟩ := h
  have l : R+1 ≤ ω^d := by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt pe
  obtain ⟨j,alta⟩ := (c.2.alta.bajar l).suma_numerable cabecera
    (fun _ hx _ hy => por_cabecera (c.1 hx) (c.1 hy))
  exact ⟨j,by
    by_contra mal
    exact perdida _ (fun _ (hx : _ ∈ Fibra cabecera S j) => c.1 hx.1) mal alta⟩

end Particion592.Rangos
