import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Reloj

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/ParCompleto.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! De las dos listas de separaciones y la sucesión global de tiempos
al testigo de un par azul. -/
noncomputable section
open Particion592.Cronologia
namespace Particion592.Rangos
universe w

variable {X Y t l : Bloques} {v w s : Valores} {g : Pintor} {p : Patron}
variable {i j r n d : ℕ} {x : Palabra}

def nota (p : Patron) (v : Valores) (i : ℕ) := leer (completo (p.banda 0) v) (i/2)
def alturaPar (p : Patron) (v : Valores) (l : Bloques) (i : ℕ) := l.flatten.length - (nota p v i).indice

private theorem interior (h : Fila p n d g l v) (e : Formato p n) (a : 2 ≤ i)
    (b : i+2 < p.bandas.length) (par : i % 2=d) :
    pos i < v.length ∧ nota p v i = leer v (pos i) := by
  have len := h.tam
  have l1 := e.2.1
  have k : pos i < v.length := by unfold pos;omega
  refine ⟨k,?_⟩
  have q : i/2=pos i+1 := by unfold pos;omega
  simp only [nota,q,leer,completo,List.getElem?_cons_succ,List.getElem?_append_left k]

theorem Fila.banda (h : Fila p n d g l v) (e : Formato p n)
    (hi : i < p.bandas.length) (par : i % 2=d) : (nota p v i).banda = p.banda i := by
  have len := h.tam
  obtain ⟨n2,le,e0,e1,ef,eg,_,_⟩ := (show Formato p n from e)
  by_cases a : i < 2
  · rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · rfl
    · exact e1.symm
  by_cases b : i+2 < p.bandas.length
  · obtain ⟨k,eq⟩ := interior h e (by omega) b par
    have sub := h.encaja.1
    have hz : pos i < n-d-1 := by omega
    have m := congrArg (fun s : List ℕ => s[pos i]?) sub
    have q : 2+2*(pos i)+d = i := by unfold pos;omega
    have x : (List.range (n-d-1))[pos i]? = some (pos i) := by
      rw [List.getElem?_eq_getElem (by simpa using hz)]
      simp
    simp only [List.getElem?_map,nivelesPar,List.getElem?_eq_getElem k,x,Option.map_some,
      Option.some.injEq,q] at m
    simpa only [eq,leer,List.getElem?_eq_getElem k,Option.getD_some] using m
  have u : i/2=v.length+1 := by omega
  have j : p.banda i = p.banda 0 := by
    rcases show i = 2*n - 1 ∨ i=2*n by omega with rfl|rfl <;> assumption
  simp [nota,u,completo,leer,j,libre]

theorem Fila.prioridades (h : Fila p n d g l v) (e : Formato p n)
    (hij : (i,j) ∈ p.menores) (par : i % 2=d) :
    alturaPar p v l i < alturaPar p v l j := by
  obtain ⟨i0,i1,j0,j1,ij⟩ := e.2.2.2.2.2.2.1 _ hij
  have pj : j % 2=d := ij.symm.trans par
  obtain ⟨k,a⟩ := interior h e i0 i1 par
  obtain ⟨_,b⟩ := interior h e j0 j1 pj
  have le : (leer v (pos i)).indice < l.flatten.length := by
    simp only [leer,List.getElem?_eq_getElem k,Option.getD_some]
    exact h.interno _ (List.getElem_mem k)
  have orden : (pos i,pos j) ∈ ordenPar p d := by
    apply List.mem_map.mpr
    exact ⟨(i,j),List.mem_filter.mpr ⟨hij,by simpa⟩,rfl⟩
  have lt : (leer v (pos j)).indice < (leer v (pos i)).indice := h.encaja.2 _ orden
  unfold alturaPar
  rw [a,b]
  change l.flatten.length - (leer v (pos i)).indice < l.flatten.length - (leer v (pos j)).indice
  omega

def perfil (v w : Valores) (i : ℕ) := if i % 2=0 then v else w

theorem segun_fila (a : Fila p n 0 g X v) (b : Fila p n 1 g Y w) (i : ℕ) :
    Fila p n (i % 2) g (filas X Y i) (perfil v w i) := by
  rcases show i % 2=0 ∨ i % 2=1 by omega with h|h
  · simpa only [filas,perfil,h,↓reduceIte] using a
  · simpa [filas,perfil,h] using b

theorem lado_fila (X Y : Bloques) (g : Pintor) (i : ℕ) :
    lado (vertice (p.banda 0) g X.flatten) (vertice (p.banda 0) g Y.flatten) i =
      vertice (p.banda 0) g (filas X Y i).flatten := by
  simp only [lado,filas]
  split <;> rfl

theorem cabe_en_reloj (a : Fila p n 0 g X v) (b : Fila p n 1 g Y w)
    (e : Formato p n) (tr : Trenza X Y t) :
    t.length=p.bandas.length := by
  have q := tr.longitud
  have r := a.tramos
  have l := b.tramos
  have u := e.1
  have z := e.2.1
  omega

theorem juntar_filas (a : Fila p n 0 g X v) (b : Fila p n 1 g Y w)
    (e : Formato p n) (tr : Trenza X Y t) (sp : Separados 0 t)
    (ord : OrdenInterno t) :
    Azul p (vertice (p.banda 0) g X.flatten) (vertice (p.banda 0) g Y.flatten) := by
  let y := fun i => alturaPar p (perfil v w i) (filas X Y i) i
  have len := cabe_en_reloj a b e tr
  have ac (i : ℕ) (hi : i < p.bandas.length) : i < t.length := by rwa [len]
  have h (i : ℕ) (u : Palabra) (hu : t[i]?=some u) :
      Informe (vertice (p.banda 0) g (filas X Y i).flatten) (filas X Y i).flatten.length
        u (nota p (perfil v w i) i) :=
    (segun_fila a b i).alcanza _ _ ((tr.fila i).symm.trans hu)
  have grado (i : ℕ) (hi : i < p.bandas.length) :
      (nota p (perfil v w i) i).banda=p.banda i :=
    (segun_fila a b i).banda e hi rfl
  refine ⟨{
    t := reloj 0 t
    h := y
    distintos := fun _ h1 h2 => tr.disjuntos sp ord h1 h2
    crece := sp.crece le_rfl
    orden := ?_
    ultimo := ?_
    cubre := ?_
    letras := ?_
    cota := ?_
    testigo := ?_
  }⟩
  · intro i j hij
    have eq : i % 2=j % 2 := (e.2.2.2.2.2.2.1 _ hij).2.2.2.2
    have vx : perfil v w j = perfil v w i := by simp only [perfil,eq]
    have vy : filas X Y j = filas X Y i := by simp only [filas,eq]
    simp only [y,vx,vy]
    exact (segun_fila a b i).prioridades e hij rfl
  · intro i hi
    rw [lado_fila]
    have eq := List.getElem?_eq_getElem (ac i hi)
    rw [reloj_extremo eq]
    exact tr.en_fila eq (extremo_en (sp.no_vacio _ (List.getElem_mem (ac i hi))))
  · intro m tm
    rcases tm with ha|hb
    · obtain ⟨i,lt,_,_,u⟩ := tr.localiza (i:=0) sp ord ha
      exact ⟨i,lt.trans_eq len,u⟩
    · obtain ⟨i,lt,_,_,u⟩ := tr.localiza (i:=1) sp ord hb
      exact ⟨i,lt.trans_eq len,u⟩
  · intro i _ m h
    constructor
    · intro hx
      obtain ⟨j,_,a,v⟩ := tr.localiza (i:=0) sp ord hx
      rw [dentro_unico (sp.crece le_rfl) h v]
      exact a
    · intro hy
      obtain ⟨j,_,b,v⟩ := tr.localiza (i:=1) sp ord hy
      rw [dentro_unico (sp.crece le_rfl) h v]
      exact b
  · intro i hi m hx ti
    rw [lado_fila] at hx ⊢
    have eq := List.getElem?_eq_getElem (ac i hi)
    have hu := tr.en_momento sp ord eq hx ti
    obtain ⟨le,cap⟩ := (h i _ eq).acota m hu
    rw [grado i hi] at le cap
    exact ⟨le,fun u v => cap (u.trans v.symm)⟩
  · intro i hi
    have eq := List.getElem?_eq_getElem (ac i hi)
    obtain ⟨m,hm,band,pri⟩ := (h i _ eq).logra
    rw [lado_fila]
    exact ⟨m,tr.en_fila eq hm,(sp.en_intervalo le_rfl ord eq hm).2,band.trans (grado i hi),pri⟩

end Particion592.Rangos
