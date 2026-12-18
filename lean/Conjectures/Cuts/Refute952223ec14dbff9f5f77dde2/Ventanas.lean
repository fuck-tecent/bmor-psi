import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Tramos

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Ventanas.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Intervalos de coordenadas y sus máximos, incluidas las dos
terminaciones libres de una misma palabra. -/
noncomputable section
open Set Ordinal Particion592.Cronologia
namespace Particion592.Rangos
universe w

variable {p q x y : Palabra} {l : Bloques} {s : List ℕ} {v t : Valores}
variable {i j k n m : ℕ}

def bordes (n : ℕ) (s : List ℕ) := 0::(s++[n])

def Contiene (x y : Palabra) (i j : ℕ) : Prop :=
  ∀ a, a ∈ y ↔ ∃ t, i ≤ t ∧ t < j ∧ x[t]? = some a

private theorem comienza (p x : Palabra) : Contiene (p++x) p 0 p.length := by
  intro a
  constructor
  · intro ha
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp ha
    refine ⟨i,Nat.zero_le _,hi,?_⟩
    rw [List.getElem?_append_left hi,List.getElem?_eq_getElem hi,e]
  rintro ⟨i,_,hi,h⟩
  rw [List.getElem?_append_left hi] at h
  exact List.mem_iff_getElem?.mpr ⟨_,h⟩

private theorem agregar (p : Palabra) (h : Contiene x y i j) :
    Contiene (p++x) y (p.length+i) (p.length+j) := by
  intro a
  rw [h a]
  constructor
  · rintro ⟨k,l,r,u⟩
    refine ⟨p.length+k,by omega,by omega,?_⟩
    simpa only [List.getElem?_append_right (by omega : p.length ≤ p.length+k),
      Nat.add_sub_cancel_left] using u
  rintro ⟨k,l,r,u⟩
  rw [List.getElem?_append_right (by omega : p.length ≤ k)] at u
  exact ⟨k-p.length,by omega,by omega,u⟩

theorem Reparte.ventana (h : Reparte x s l) (e : l[k]? = some y) :
    ∃ i j, (bordes x.length s)[k]?=some i ∧
      (bordes x.length s)[k+1]?=some j ∧ Contiene x y i j := by
  induction h generalizing k with
  | ultimo p =>
    cases k with
    | zero =>
      simp at e
      subst y
      exact ⟨0,p.length,rfl,rfl,by simpa using comienza p []⟩
    | succ k => simp at e
  | @paso p x t l h ih =>
    cases k with
    | zero =>
      simp at e
      subst y
      exact ⟨0,p.length,rfl,rfl,comienza p x⟩
    | succ k =>
      obtain ⟨i,j,h1,h2,c⟩ := ih e
      have f : bordes (p++x).length (p.length::mover p.length t) =
          0::mover p.length (bordes x.length t) := by simp [bordes]
      refine ⟨p.length+i,p.length+j,?_,?_,agregar p c⟩
      · rw [f,List.getElem?_cons_succ]
        simp only [mover,List.getElem?_map,h1,Option.map_some]
      · rw [f,List.getElem?_cons_succ]
        simp only [mover,List.getElem?_map,h2,Option.map_some]

theorem Reparte.positivo (h : Reparte x s (p::l)) (hp : p≠[]) : ∀ i ∈ s, 0 < i := by
  have g := List.length_pos_iff.mpr hp
  cases h with
  | ultimo => simp
  | paso _ r =>
    intro i hi
    rcases List.mem_cons.mp hi with rfl|t
    · assumption
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp t
    omega

theorem Medidas.intervalo (h : Medidas t s v)
    (prim : s[k]?=some i) (ult : s[k+1]?=some j) :
    ∃ z, v[k]?=some z ∧ Pico t i j z := by
  induction h generalizing k with
  | vacia => simp at prim
  | una => simp at ult
  | @mas a b t z v g _ ih =>
    cases k with
    | zero =>
      simp at prim ult
      subst i;subst j
      exact ⟨z,rfl,g⟩
    | succ k => exact ih prim ult

def libre (h : ℕ) : Valor := ⟨h,0⟩

variable {H : ℕ}

def extremos (H : ℕ) (v : Valores) := libre H::v.tail

theorem conserva (H : ℕ) (v : Valores) (h : 0 < i) : leer (extremos H v) i = leer v i := by
  cases i with
  | zero => omega
  | succ i => cases v <;> rfl

theorem Medidas.interior (H : ℕ) (h : Medidas t s v) (pos : ∀ i ∈ s, 0 < i) :
    Medidas (extremos H t) s v := by
  induction h with
  | vacia => exact .vacia
  | una => exact .una _
  | @mas i j l a v g _ ih =>
    apply Medidas.mas _ (ih (fun k h => pos k (List.mem_cons_of_mem i h)))
    have gt := pos i List.mem_cons_self
    obtain ⟨⟨k,lo,hi,eq⟩,max⟩ := g
    refine ⟨⟨k,lo,hi,(conserva H _ (by omega)).trans eq⟩,?_⟩
    intro k lo hi
    rw [conserva H _ (gt.trans_le lo)]
    exact max k lo hi

def completo (H : ℕ) (v : Valores) := libre H :: (v++[libre H])

theorem Medidas.con_extremos {b : ℕ} (h : Medidas t s v) (no : s≠[])
    (pos : ∀ i ∈ s, 0 < i) (lim : ∀ i ∈ s, i < n)
    (reg : Valida t n b 0 n (libre H)) (hb : b < H) :
    Medidas (extremos H t) (bordes n s) (completo H v) := by
  have total : ∀ i < n, menor (leer (extremos H t) i) (libre H) := by
    intro i hi
    by_cases e : i=0
    · subst i; exact menor.reflexiva _
    rw [conserva H _ (by omega)]
    by_cases d : i+1=n
    · rw [reg.ultima _ d];exact menor.reflexiva _
    have le := (reg.interna i (by omega)).2.1
    exact Or.inl (by change _ < H;omega)
  have final := (h.interior H pos).enlazar (a:=libre H) (.una n) (by
    intro i hi j hj
    have ej : j=n := List.mem_singleton.mp hj
    subst j
    have l := lim i hi
    have e := pos i hi
    refine ⟨⟨n-1,by omega,by omega,?_⟩,fun k _ hk => total _ hk⟩
    rw [conserva H _ (by omega),reg.ultima _ (by omega)])
  simp only [Rangos.enlazar,no,List.cons_ne_nil,↓reduceIte] at final
  have inicio := (Medidas.una (t:=extremos H t) 0).enlazar (a:=libre H) final (by
    intro i hi j hj
    have ec : i=0 := List.mem_singleton.mp hi
    subst i
    have e : 0 < j ∧ j ≤ n := by
      rcases List.mem_append.mp hj with q|q
      · exact ⟨pos _ q,(lim _ q).le⟩
      · obtain rfl := List.mem_singleton.mp q
        obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil s no
        exact ⟨(pos k hk).trans (lim k hk),le_rfl⟩
    exact ⟨⟨0,le_rfl,e.1,rfl⟩,fun k _ hk => total _ (hk.trans_le e.2)⟩)
  simpa [Rangos.enlazar,bordes,completo] using inicio

def vertice (H : ℕ) (g : Pintor) (x : Palabra) : Vertice :=
  let f := fun m => leer (extremos H (g 0 (libre H) x)) (x.idxOf m)
  { presente := fun m => m ∈ x
    banda := fun m => (f m).banda
    prioridad := fun m => x.length - (f m).indice }

structure Informe (A : Vertice) (w : ℕ) (p : Palabra) (z : Valor) : Prop where
  acota : ∀ m ∈ p, A.banda m ≤ z.banda ∧
    (A.banda m=z.banda → A.prioridad m ≤ w-z.indice)
  logra : ∃ m ∈ p, A.banda m=z.banda ∧ A.prioridad m=w-z.indice

theorem informe_pico {g : Pintor} {z : Valor} (h : x.Pairwise (· < ·))
    (u : Contiene x y i j) (lim : j ≤ x.length)
    (q : Pico (extremos H (g 0 (libre H) x)) i j z) :
    Informe (vertice H g x) x.length y z := by
  have indice : ∀ m k, x[k]?=some m → x.idxOf m=k := by
    intro m k e
    obtain ⟨hk,rfl⟩ := List.getElem?_eq_some_iff.mp e
    exact h.nodup.idxOf_getElem k hk
  constructor
  · intro m hm
    obtain ⟨k,ki,kj,hk⟩ := (u m).mp hm
    have rel := q.2 k ki kj
    simp only [vertice,indice m k hk,menor] at *
    omega
  obtain ⟨k,ki,kj,hk⟩ := q.1
  have le : k < x.length := kj.trans_le lim
  refine ⟨x[k],(u _).mpr ⟨k,ki,kj,List.getElem?_eq_getElem le⟩,?_⟩
  simp only [vertice,h.nodup.idxOf_getElem k le,hk,and_self]

def Regular (H : ℕ) (g : Pintor) (x : Palabra) :=
  x.Pairwise (· < ·) ∧ ∃ b < H, Valida (g 0 (libre H) x) x.length b 0 x.length (libre H)

structure Fila (u : Patron) (n d : ℕ) (g : Pintor) (l : Bloques) (v : Valores) : Prop where
  tramos : l.length=n-d+1
  tam : v.length=n-d-1
  encaja : Coincide u n d v
  interno : ∀ z ∈ v, z.indice < l.flatten.length
  alcanza : ∀ i y, l[i]?=some y →
    Informe (vertice (u.banda 0) g l.flatten) l.flatten.length y (leer (completo (u.banda 0) v) i)

private theorem borde_menor (h : Bien n s) (e : (bordes n s)[i]?=some j) : j ≤ n := by
  have m := List.mem_iff_getElem?.mpr (show ∃ k, (bordes n s)[k]?=some j from ⟨i,e⟩)
  simp [bordes] at m
  rcases m with rfl | hx | rfl
  · exact Nat.zero_le _
  · exact (h.2 _ hx).le
  · exact le_rfl

theorem informar {g : Pintor} {u : Patron} {d : ℕ} {A : Objetivo} {S : Set Palabra}
    (h : Seleccion g A S l) (r : Regular (u.banda 0) g l.flatten) (ok : Suficiente u n d A)
    (vivo : d<n) (inicial : ∀ x ∈ l, x≠[]) : ∃ v, Fila u n d g l v := by
  obtain ⟨_,t,largo,bien,aj,rep⟩ := h
  obtain ⟨v,med,e⟩ := aj 0 (libre (u.banda 0))
  have ne : t≠[] := by
    have := ok.1
    intro ht
    rw [ht,List.length_nil] at largo
    omega
  have positivos : ∀ i ∈ t, 0 < i := by
    cases l with
    | nil =>
      have := rep.cantidad
      simp at this
    | cons x l => exact rep.positivo (inicial _ List.mem_cons_self)
  obtain ⟨b,lim,reg⟩ := r.2
  have g1 := med.con_extremos ne positivos bien.2 reg lim
  refine ⟨v,⟨rep.cantidad.trans (by rw [largo,ok.1]),?_,ok.2 v e,?_,?_⟩⟩
  · have z := med.largo.resolve_right ne
    rw [ok.1] at largo
    omega
  · exact fun x hx => (med.limites reg bien.2 x hx).2.2.2
  intro i y hy
  obtain ⟨a,b,ha,hb,m⟩ := rep.ventana hy
  obtain ⟨z,hz,hu⟩ := g1.intervalo ha hb
  have le := borde_menor bien hb
  have q : leer (completo (u.banda 0) v) i = z := by simp [leer,hz]
  rw [q]
  exact informe_pico r.1 m le hu

end Particion592.Rangos
