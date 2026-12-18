import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Ventanas

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Reloj.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Tiempos de los bloques y proyección del orden numérico al par. -/
noncomputable section
open Particion592.Cronologia
namespace Particion592.Rangos
universe w

variable {x y t : Bloques} {p : Palabra} {i j n m N L : ℕ}

def extremo : Palabra → ℕ
  | [] => 0
  | a::u => max a (extremo u)

theorem hasta_extremo (h : i ∈ p) : i ≤ extremo p := by
  induction p with
  | nil => simp at h
  | cons a p ih =>
    rw [extremo]
    rcases List.mem_cons.mp h with rfl|e
    · exact le_max_left _ _
    · exact (ih e).trans (le_max_right _ _)

theorem extremo_suma (p : Palabra) : extremo p ≤ p.sum := by
  induction p with
  | nil => simp [extremo]
  | cons a p ih => rw [extremo,List.sum_cons];omega

theorem extremo_en (h : p≠[]) : extremo p ∈ p := by
  induction p with
  | nil => contradiction
  | cons a p ih =>
    rw [extremo]
    rcases le_total (extremo p) a with l|g
    · rw [max_eq_left l]
      exact List.mem_cons_self
    by_cases e : p=[]
    · simp [e,extremo]
    rw [max_eq_right g]
    exact List.mem_cons_of_mem _ (ih e)

def reloj (L : ℕ) : Bloques → ℕ → ℕ
  | [], i => L+i+1
  | p::_, 0 => extremo p
  | p::l, i+1 => reloj (extremo p) l i

theorem Separados.no_vacio (s : Separados N t) : ∀ p ∈ t, p ≠ [] := by
  induction s with
  | vacio => simp
  | bloque _ _ ih =>
    intro p hp
    rcases List.mem_cons.mp hp with rfl|e
    · simp
    · exact ih _ e

theorem Separados.aumenta (s : Separados N t) (le : L ≤ N) : L < reloj L t 0 := by
  cases s with
  | vacio => simp [reloj]
  | bloque h _ => rw [reloj,extremo];omega

theorem Separados.crece (s : Separados N t) (le : L ≤ N) :
    ∀ i, reloj L t i < reloj L t (i+1) := by
  induction s generalizing L with
  | vacio => intro i; simp [reloj]
  | @bloque N a u l h s ih =>
    intro i
    cases i with
    | zero => exact s.aumenta (extremo_suma _)
    | succ i => exact ih (extremo_suma _) i

theorem reloj_extremo (e : t[i]?=some p) : reloj L t i=extremo p := by
  induction t generalizing L i with
  | nil => simp at e
  | cons x t ih =>
    cases i with
    | zero => simp at e; rw [e];rfl
    | succ i => exact ih e

def OrdenInterno (t : Bloques) := ∀ p ∈ t, p.Pairwise (· < ·)

theorem Separados.en_intervalo (s : Separados N t) (le : L≤N) (ord : OrdenInterno t)
    (e : t[i]?=some p) (u : m ∈ p) : L<m ∧ dentro (reloj L t) i m := by
  induction s generalizing i L with
  | vacio => simp at e
  | @bloque N a v l h _ ih =>
    have gt : L < extremo (a::v) := by rw [extremo];omega
    have fin := hasta_extremo u
    cases i with
    | zero =>
      simp at e
      subst p
      refine ⟨?_,Or.inl rfl,fin⟩
      have y := (List.pairwise_cons.mp (ord _ List.mem_cons_self)).1
      rcases List.mem_cons.mp u with eq|e
      · omega
      · exact (le.trans_lt h).trans (y m e)
    | succ i =>
      obtain ⟨desp,j,k⟩ := ih (extremo_suma _) (fun _ hv => ord _ (List.mem_cons_of_mem _ hv)) e
      refine ⟨gt.trans desp,Or.inr ?_,k⟩
      rcases j with rfl | g
      · exact desp
      cases i with
      | zero => exact desp
      | succ i => exact g

theorem dentro_unico {T : ℕ → ℕ} (h : ∀ i, T i < T (i+1))
    (a : dentro T i m) (b : dentro T j m) : i=j := by
  have creciente := (strictMono_nat_of_lt_succ h).monotone
  rcases lt_trichotomy i j with l|l|l
  · have := creciente (show i ≤ j-1 by omega)
    unfold dentro at *;omega
  · exact l
  · have := creciente (show j ≤ i-1 by omega)
    unfold dentro at *;omega

theorem Trenza.longitud (h : Trenza x y t) : t.length=x.length+y.length := by
  induction h with
  | vacia => rfl
  | paso _ _ ih => simp only [List.length_cons];omega

theorem Trenza.indices (h : Trenza x y t) (i : ℕ) :
    t[2*i]?=x[i]? ∧ t[2*i+1]?=y[i]? := by
  induction h generalizing i with
  | vacia => simp
  | @paso a b t x _ ih =>
    constructor
    · cases i with
      | zero => rfl
      | succ i => rw [show 2*(i+1)=2*i+1+1 by omega];exact (ih i).2
    · exact (ih i).1

def filas (x y : Bloques) (i : ℕ) := if i % 2=0 then x else y

theorem Trenza.fila (h : Trenza x y t) (i : ℕ) :
    t[i]?=(filas x y i)[i/2]? := by
  unfold filas
  split
  · next e =>
    have q := (h.indices (i/2)).1
    rwa [show 2*(i/2)=i by omega] at q
  · next e =>
    have q := (h.indices (i/2)).2
    rwa [show 2*(i/2)+1=i by omega] at q

theorem Trenza.pertenencia (h : Trenza x y t) : p ∈ t ↔ p ∈ x ∨ p ∈ y := by
  induction h with
  | vacia => simp
  | paso _ _ ih => simp only [List.mem_cons,ih];tauto

theorem Trenza.interno (h : Trenza x y t)
    (a : x.flatten.Pairwise (· < ·)) (b : y.flatten.Pairwise (· < ·)) :
    OrdenInterno t := by
  intro p hp
  rcases h.pertenencia.mp hp with hx|hy
  · exact (List.pairwise_flatten.mp a).1 _ hx
  · exact (List.pairwise_flatten.mp b).1 _ hy

theorem Trenza.primero (h : Trenza x y t) (s : Separados 0 t) (ne : y ≠ []) :
    lexN x.flatten y.flatten := by
  cases h with
  | vacia => contradiction
  | paso p h =>
    cases h with
    | vacia => contradiction
    | paso y _ =>
      cases s with
      | @bloque _ a u l _ s =>
        cases s with
        | @bloque _ b v _ g _ =>
          rw [List.sum_cons] at g
          exact .rel (by omega : a < b)

theorem Trenza.aparece (h : Trenza x y t) (u : m ∈ (filas x y i).flatten) :
    ∃ j p, t[j]?=some p ∧ m ∈ p ∧ j % 2=i % 2 := by
  obtain ⟨p,hp,a⟩ := List.mem_flatten.mp u
  obtain ⟨k,eq⟩ := List.mem_iff_getElem?.mp hp
  unfold filas at eq
  split at eq
  · exact ⟨2*k,p,(h.indices k).1.trans eq,a,by omega⟩
  · exact ⟨2*k+1,p,(h.indices k).2.trans eq,a,by omega⟩

theorem Trenza.en_fila (h : Trenza x y t) (e : t[i]?=some p) (u : m ∈ p) :
    m ∈ (filas x y i).flatten := by
  rw [h.fila] at e
  exact List.mem_flatten.mpr ⟨p,List.mem_iff_getElem?.mpr ⟨i/2,e⟩,u⟩

theorem Trenza.localiza (h : Trenza x y t) (s : Separados 0 t) (ord : OrdenInterno t)
    (u : m ∈ (filas x y i).flatten) :
    ∃ j < t.length, j % 2=i % 2 ∧ dentro (reloj 0 t) j m := by
  obtain ⟨j,a,e,g,v⟩ := h.aparece u
  obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp e
  exact ⟨j,hj,v,(s.en_intervalo le_rfl ord e g).2⟩

theorem Trenza.disjuntos (h : Trenza x y t) (s : Separados 0 t) (ord : OrdenInterno t)
    (u : m ∈ x.flatten) (v : m ∈ y.flatten) : False := by
  obtain ⟨i,_,a,hi⟩ := h.localiza (i:=0) s ord u
  obtain ⟨j,_,b,hj⟩ := h.localiza (i:=1) s ord v
  have eq := dentro_unico (s.crece le_rfl) hi hj
  omega

theorem Trenza.en_momento (h : Trenza x y t) (s : Separados 0 t) (ord : OrdenInterno t)
    (e : t[i]?=some p) (u : m ∈ (filas x y i).flatten)
    (a : dentro (reloj 0 t) i m) : m ∈ p := by
  obtain ⟨j,q,g,v,_⟩ := h.aparece u
  have b := (s.en_intervalo le_rfl ord g v).2
  obtain rfl := dentro_unico (s.crece le_rfl) a b
  have ep : q=p := Option.some.inj (g.symm.trans e)
  exact ep ▸ v

end Particion592.Rangos
