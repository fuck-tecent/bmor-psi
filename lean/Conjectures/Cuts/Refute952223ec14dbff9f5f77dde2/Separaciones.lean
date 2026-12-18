import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Guion

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Separaciones.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Separaciones en listas de cortes y concatenación de listas de alturas. -/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

/-- El nodo de menor índice en preorden tiene prioridad mayor. -/
structure Valor where
  banda : ℕ
  indice : ℕ
  deriving DecidableEq, Repr

abbrev Valores := List Valor
def menor (a b : Valor) :=
  a.banda < b.banda ∨ (a.banda = b.banda ∧ b.indice ≤ a.indice)

theorem menor.total (a b : Valor) : menor a b ∨ menor b a := by unfold menor;omega

theorem menor.trans {a b c : Valor} (h : menor a b) (i : menor b c) : menor a c := by
  unfold menor at *;omega

theorem menor.reflexiva (a : Valor) : menor a a := Or.inr ⟨rfl,le_rfl⟩

def leer (v : Valores) (i : ℕ) : Valor := v[i]?.getD ⟨0,0⟩

def En (b u v : ℕ) (x : Valor) :=
  1 ≤ x.banda ∧ x.banda ≤ b ∧ u ≤ x.indice ∧ x.indice < v

structure Valida (t : Valores) (n b u v : ℕ) (z : Valor) : Prop where
  longitud : t.length = n
  interna : ∀ j, j+1<n → En b u v (leer t j)
  ultima : ∀ j, j+1=n → leer t j=z

variable {p q t : Valores} {a z : Valor} {n m i j k b u v : ℕ}

theorem izquierda (p q : Valores) (h : i < p.length) : leer (p++q) i = leer p i := by
  simp only [leer,List.getElem?_append_left h]

theorem derecha (p q : Valores) (i : ℕ) : leer (p++q) (p.length+i) = leer q i := by
  simp only [leer,List.getElem?_append_right (by omega : p.length ≤ p.length+i)]
  rw [Nat.add_sub_cancel_left]

theorem Valida.aumentar {b' u' v' : ℕ} (h : Valida t n b u v z)
    (pb : b ≤ b') (pu : u' ≤ u) (pv : v ≤ v') : Valida t n b' u' v' z := by
  refine ⟨h.longitud, ?_,h.ultima⟩
  intro x hx
  have t1 := h.interna x hx
  unfold En at *
  omega

theorem Valida.pegar (h : Valida p n b u v a) (g : Valida q m b u v z)
    (lim : 0 < m → En b u v a) (eq : m = 0 → a=z) :
    Valida (p++q) (n+m) b u v z := by
  refine ⟨by simp [h.longitud,g.longitud],?_,?_⟩
  · intro j hj
    have hp := h.longitud
    by_cases l : j<n
    · rw [izquierda _ _ (by omega)]
      by_cases s : j+1<n
      · exact h.interna j s
      rw [h.ultima j (by omega)]
      exact lim (by omega)
    obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (by omega : p.length ≤ j)
    rw [hi,derecha]
    exact g.interna i (by omega)
  intro j hj
  have hp := h.longitud
  by_cases l : j<n
  · rw [izquierda _ _ (by omega),h.ultima j (by omega)]
    exact eq (by omega)
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (by omega : p.length ≤ j)
  rw [hi,derecha]
  exact g.ultima _ (by omega)

theorem Valida.prefijo {x : Valor} (h : Valida t n b u v z) (pos : 0 < n)
    (hx : En b u v x) : Valida (x::t) (n+1) b u v z := by
  refine ⟨by simp [h.longitud],?_,?_⟩
  · intro j hj
    cases j with
    | zero => exact hx
    | succ j => exact h.interna j (by omega)
  intro j hj
  cases j with
  | zero => omega
  | succ j => exact h.ultima j (by omega)

def Pico (t : Valores) (i j : ℕ) (z : Valor) : Prop :=
  (∃ k, i ≤ k ∧ k < j ∧ leer t k = z) ∧
  (∀ k, i ≤ k → k < j → menor (leer t k) z)

theorem Pico.cambio {r : ℕ} (h : Pico t i j z)
    (eq : ∀ k, i ≤ k → k < j → leer q (r+k) = leer t k) :
    Pico q (r+i) (r+j) z := by
  obtain ⟨⟨k,ik,kj,hk⟩,d⟩ := h
  refine ⟨⟨r+k,by omega,by omega,(eq k ik kj).trans hk⟩,?_⟩
  intro x hx hy
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (by omega : r ≤ x)
  rw [hc,eq c (by omega) (by omega)]
  exact d _ (by omega) (by omega)

theorem pico_existe (v : Valores) (h : i<j) : ∃ x, Pico v i j x := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i=j
    · subst i
      refine ⟨leer v j,⟨j,le_rfl,by omega,rfl⟩,?_⟩
      intro k lo hi
      rw [show k=j by omega];exact menor.reflexiva _
    obtain ⟨x,⟨k,hk,kj,kx⟩,g⟩ := ih (by omega)
    rcases menor.total x (leer v j) with d|d
    · refine ⟨_,⟨j,by omega,by omega,rfl⟩,?_⟩
      intro l lo hi
      by_cases eq : l=j
      · rw [eq];exact menor.reflexiva _
      exact (g _ lo (by omega)).trans d
    · refine ⟨x,⟨k,hk,by omega,kx⟩,?_⟩
      intro l lo hi
      by_cases eq : l=j
      · rw [eq];exact d
      exact g _ lo (by omega)

/-- Una separación entre dos grupos distintos de hijos se mide en el
nodo que los ha generado. El último valor de la parte izquierda es
precisamente el de esa separación. -/
theorem pico_entre (h : Valida p n a.banda a.indice v a)
    (g : Valida q m a.banda a.indice v z) (hi : i<n) (hj : j<m) :
    Pico (p++q) i (n+j) a := by
  have e := h.longitud
  refine ⟨⟨n-1,by omega,by omega,?_⟩,?_⟩
  · rw [izquierda _ _ (by omega)]
    exact h.ultima _ (by omega)
  intro k _ kj
  by_cases l : k<n
  · rw [izquierda _ _ (by omega)]
    by_cases d : k+1<n
    · have t := h.interna _ d
      unfold menor En at *;omega
    rw [h.ultima _ (by omega)]
    exact menor.reflexiva _
  obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le (by omega : p.length ≤ k)
  rw [hc,derecha]
  have t := g.interna c (by omega)
  unfold menor En at *;omega

inductive Medidas (t : Valores) : List ℕ → Valores → Prop where
  | vacia : Medidas t [] []
  | una (i : ℕ) : Medidas t [i] []
  | mas {i j : ℕ} {v : List ℕ} {z : Valor} {l : Valores} :
      Pico t i j z → Medidas t (j::v) l → Medidas t (i::j::v) (z::l)

variable {l r : List ℕ} {y : Valores}

theorem Medidas.existen (h : l.Pairwise (· < ·)) (t : Valores) : ∃ v, Medidas t l v := by
  induction l with
  | nil => exact ⟨_,.vacia⟩
  | cons i l ih =>
    cases l with
    | nil => exact ⟨_,.una _⟩
    | cons j s =>
      obtain ⟨u,v⟩ := List.pairwise_cons.mp h
      obtain ⟨z,g⟩ := pico_existe t (u _ List.mem_cons_self)
      obtain ⟨w,d⟩ := ih v
      exact ⟨_,.mas g d⟩

theorem Medidas.limites (h : Medidas t l y) (p : Valida t n b u v z)
    (e : ∀ i ∈ l, i < n) : ∀ x ∈ y, En b u v x := by
  induction h with
  | vacia | una => simp
  | @mas i j l a r rango _ ih =>
    intro x hx
    rcases List.mem_cons.mp hx with rfl | k
    · obtain ⟨d,_,dj,eq⟩ := rango.1
      have := e j (by simp)
      rw [← eq]
      exact p.interna _ (by omega)
    · exact ih (fun _ hi => e _ (List.mem_cons_of_mem _ hi)) _ k

theorem Medidas.desplazar (h : Medidas t l y) (n r : ℕ)
    (e : ∀ i ∈ l, i < n) (eq : ∀ i < n, leer q (r+i)=leer t i) :
    Medidas q (mover r l) y := by
  induction h with
  | vacia => exact .vacia
  | una => exact .una _
  | @mas i j v z s g _ ih =>
    have hj := e j (by simp)
    exact .mas (g.cambio (fun x _ hx => eq x (by omega)))
      (ih fun _ h => e _ (List.mem_cons_of_mem _ h))

theorem Medidas.identica (h : Medidas t l y) (n : ℕ)
    (e : ∀ i ∈ l, i < n) (eq : ∀ i < n, leer q i=leer t i) : Medidas q l y := by
  simpa only [mover_cero] using h.desplazar (q:=q) n 0 e (by simpa using eq)

def enlazar (l r : List ℕ) (x y : Valores) (a : Valor) :=
  if l=[] then y else if r=[] then x else x ++ a::y

theorem Medidas.enlazar (hl : Medidas t l p) (hr : Medidas t r q)
    (puente : ∀ i ∈ l, ∀ j ∈ r, Pico t i j a) :
    Medidas t (l++r) (Rangos.enlazar l r p q a) := by
  cases r with
  | nil =>
    cases hr
    have e : l=[] → p=[] := by rintro rfl;cases hl;rfl
    simp only [Rangos.enlazar,List.append_nil]
    split
    · next h => rw [← e h];exact hl
    · simp only [↓reduceIte];exact hl
  | cons j r =>
    induction hl with
    | vacia => exact hr
    | una i =>
      have z := puente _ List.mem_cons_self _ List.mem_cons_self
      simpa [Rangos.enlazar] using Medidas.mas z hr
    | @mas i k l z x h _ ih =>
      have d := ih (fun u hu => puente u (List.mem_cons_of_mem _ hu))
      have g := Medidas.mas h d
      simpa [Rangos.enlazar] using g

theorem Medidas.pegar (hl : Medidas p l t) (hr : Medidas q r y)
    (vp : Valida p n a.banda a.indice v a)
    (vq : Valida q m a.banda a.indice v z)
    (bl : ∀ i ∈ l, i < n) (br : ∀ i ∈ r, i < m) :
    Medidas (p++q) (l++mover n r) (Rangos.enlazar l r t y a) := by
  have h1 := hl.identica (q:=p++q) n bl (fun i hi => izquierda _ _ (by rwa [vp.longitud]))
  have h2 := hr.desplazar (q:=p++q) m n br (by
    intro i _; rw [←vp.longitud,derecha])
  have j := h1.enlazar (a:=a) h2 (by
    intro i hi j hj
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hj
    exact pico_entre vp vq (bl _ hi) (br _ hu))
  have eq : (mover n r=[] ↔ r=[]) := by simp [Rangos.mover]
  simpa only [Rangos.enlazar,eq] using j

end Particion592.Rangos
