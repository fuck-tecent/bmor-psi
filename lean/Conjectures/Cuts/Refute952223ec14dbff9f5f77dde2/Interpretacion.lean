import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Cronologia

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Interpretacion.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# De una lista global de coordenadas a las condiciones de tiempo

La misma coordenada posee una sola banda y una sola prioridad, con
independencia del par que la observa. Cada tramo tiene un extremo de
su propio actor, y alcanza el máximo indicado en alguna coordenada.
-/

namespace Particion592.Cronologia

def enTramo (t : Nat → Nat → Nat) (e i m : Nat) : Prop :=
  (i = 0 ∨ t e (i-1) < m) ∧ m ≤ t e i

structure Registro (p : Patron) where
  ocurre : Nat → Nat → Prop
  banda : Nat → Nat
  prioridad : Nat → Nat
  t : Nat → Nat → Nat
  h : Nat → Nat → Nat
  crece : ∀ e i, t e i < t e (i+1)
  respeta : ∀ e a b, (a,b) ∈ p.menores → h e a < h e b
  extremo : ∀ e i, e < 3 → i < p.bandas.length → ocurre (actor e i) (t e i)
  termina : ∀ e i, e < 3 → i < p.bandas.length → ∀ m, ocurre (actor e i) m →
    ∃ j < p.bandas.length, m ≤ t (otro e i) j
  nombre : ∀ e i, e < 3 → i < p.bandas.length → ∀ m, ocurre (actor e i) m →
    ∀ j < p.bandas.length, enTramo t (otro e i) j m → actor (otro e i) j = actor e i
  cota : ∀ e i, e < 3 → i < p.bandas.length → ∀ m, ocurre (actor e i) m →
    enTramo t e i m → banda m ≤ p.banda i ∧
    (banda m = p.fina → p.banda i = p.fina → prioridad m ≤ h e i)
  alcanza : ∀ e i, e < 3 → i < p.bandas.length → ∃ m, ocurre (actor e i) m ∧
    enTramo t e i m ∧ banda m = p.banda i ∧ prioridad m = h e i

private theorem buscar {e m : Nat} {t : Nat → Nat → Nat} (j : Nat) (h : m ≤ t e j) :
    ∃ i ≤ j, enTramo t e i m := by
  induction j with
  | zero => exact ⟨0, Nat.le_refl _, Or.inl rfl, h⟩
  | succ j ih =>
    by_cases p : m ≤ t e j
    · obtain ⟨i,hi,h'⟩ := ih p
      exact ⟨i,Nat.le.step hi,h'⟩
    · exact ⟨j+1, Nat.le_refl _, Or.inr (Nat.lt_of_not_ge p),h⟩

private theorem otro_lt {e i : Nat} (_he : e < 3) : otro e i < 3 := by
  unfold otro
  split <;> split <;> decide

namespace Registro

variable {p : Patron} (r : Registro p)

theorem localizar {e i m : Nat} (he : e < 3) (hi : i < p.bandas.length)
    (h : r.ocurre (actor e i) m) :
    ∃ j < p.bandas.length, enTramo r.t (otro e i) j m ∧ actor (otro e i) j = actor e i := by
  obtain ⟨b,hb,hb'⟩ := r.termina e i he hi m h
  obtain ⟨j,hj,hj'⟩ := buscar b hb'
  have hu := Nat.lt_of_le_of_lt hj hb
  exact ⟨j,hu,hj',r.nombre e i he hi m h j hu hj'⟩

private theorem izq {t : Nat → Nat → Nat} {e i m a : Nat}
    (h : enTramo t e i m) (k : m ≤ a) : if i == 0 then True else t e (i-1) < a := by
  split
  · trivial
  · next hne =>
      have hi := h.1.resolve_left (fun h0 => hne (by simp [h0]))
      exact Nat.lt_of_lt_of_le hi k

def modelo : Modelo p where
  t := r.t
  h := r.h
  crece := r.crece
  respeta := r.respeta
  requisito a e i he hi := by
    cases a with
    | false =>
      obtain ⟨j,hj,hu,eq⟩ := r.localizar he hi (r.extremo e i he hi)
      refine ⟨j,?_,?_⟩
      · simp [opciones,hj,eq]
      · exact ⟨izq hu (Nat.le_refl _),Nat.not_lt_of_ge hu.2,trivial⟩
    | true =>
      obtain ⟨m,hm,ht,hb,hh⟩ := r.alcanza e i he hi
      obtain ⟨j,hj,hu,eq⟩ := r.localizar he hi hm
      have h' : r.ocurre (actor (otro e i) j) m := eq.symm ▸ hm
      obtain ⟨le,imp⟩ := r.cota _ j (otro_lt he) hj m h' hu
      rw [hb] at le
      refine ⟨j,?_,izq hu ht.2,izq ht hu.2,?_⟩
      · simp [opciones,hj,eq,le]
      · simp only [Bool.true_and, Bool.and_eq_true, beq_iff_eq]
        split
        · next h =>
            have h'' := imp (hb.trans h.1) h.2
            rw [hh] at h''
            exact Nat.not_lt_of_ge h''
        · trivial

end Registro

end Particion592.Cronologia
