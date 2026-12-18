import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Metas

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Grupos.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-! Composición de las elecciones sobre los hijos de un nodo. -/
noncomputable section
open Set Ordinal
namespace Particion592.Rangos
universe w

variable {b m n : ℕ} {g : Pintor} {f : Descenso.{w}} {d : O.{w}} {fina : Bool}
variable {A B : Objetivo} {x : Palabra} {v : List Palabra} {i j : List ℕ}
variable {F : Set (List Palabra)} {U : Set Palabra}

theorem EnHijos.hay {c : Bool} (h : EnHijos g b A c F) : F.Nonempty := by
  obtain ⟨_,_,l,hl,_⟩ := Guion.existe h
  exact ⟨l,hl⟩

private theorem fusionar (reg : Correcto g b (cod f d)) (hb : 1 ≤ b)
    (hx : x ∈ cod f d) (hv : ∀ y ∈ v, y ∈ cod f d)
    (a : Ajuste g A x i) (r : Fragmento g b B (decide (n≤1)) v j)
    (b1 : Bien x.length i) (b2 : Bien v.flatten.length j)
    (li : i.length=A.n) (lj : j.length=B.n)
    (em : m=0 → A.n=0) (en : n=0 → B.n=0)
    (alto : fina = true → m+n ≤ 2) :
    Fragmento g b (separar b fina A B) (decide (m+n≤1)) (x::v) (i++mover x.length j) := by
  intro u p up z
  let nodo := Valor.mk b u
  let fin := if v=[] then z else nodo
  have iz := reg x hx p fin
  have der := juntos_validos (g:=g) (a:=nodo) (z:=z) (p:=p+x.length)
    reg hb (by change u < p+x.length; omega) hv
  obtain ⟨s,ms,ps⟩ := a p fin
  obtain ⟨t,mt,pt,loc⟩ := r u (p+x.length) (by omega) z
  have locs := ms.limites iz b1.2
  have si : Medidas (g p fin x ++ juntarHijos g nodo (p+x.length) z v) i s :=
    ms.identica x.length b1.2 (fun _ h => izquierda _ _ (by rwa [iz.longitud]))
  have sj : Medidas (g p fin x ++ juntarHijos g nodo (p+x.length) z v)
      (mover x.length j) t :=
    mt.desplazar _ _ b2.2 (fun _ _ => by rw [←iz.longitud,derecha])
  have med := si.enlazar (a:=nodo) sj (by
    intro a ha q hq
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hq
    have ne : v ≠ [] := by
      rintro rfl
      have := b2.2 k hk
      simp at this
    have ef : fin=nodo := by simp [fin,ne]
    have iz' : Valida (g p fin x) x.length nodo.banda nodo.indice
        (p+x.length+v.flatten.length) nodo := by
      have x1 := iz.aumentar (b':=nodo.banda) (u':=nodo.indice)
        (v':=p+x.length+v.flatten.length) le_rfl up.le (by omega)
      rw [ef] at x1 ⊢
      exact x1
    exact pico_entre iz' der (b1.2 _ ha) (b2.2 _ hk))
  have miz : i ≠ [] → m ≠ 0 := fun ne h =>
    ne (List.length_eq_zero_iff.mp (li.trans (em h)))
  have mjz : j ≠ [] → n ≠ 0 := fun ne h =>
    ne (List.length_eq_zero_iff.mp (lj.trans (en h)))
  have activa : prioridad nodo s t ∨ ¬ (i ≠ [] ∧ j ≠ [] ∧ fina=true) := by
    by_cases ok : i ≠ [] ∧ j ≠ [] ∧ fina=true
    · have lim := alto ok.2.2
      have := miz ok.1
      have lt := loc (by simp;omega)
      left
      unfold prioridad
      refine ⟨?_,?_,?_⟩
      · intro y hy
        exact up.trans_le (locs _ hy).2.2.1
      · intro y hy
        exact (show u<p+x.length by omega).trans_le (lt _ hy).1
      · intro y hy w hw
        exact (locs _ hy).2.2.2.trans_le (lt _ hw).1
    · exact .inr ok
  have eq : mover x.length j=[] ↔ j=[] := by simp [mover]
  refine ⟨enlazar i j s t nodo, ?_,?_,?_⟩
  · simpa only [juntarHijos,fin,nodo,enlazar,eq] using med
  · exact aceptar_union (a:=nodo) ps pt li lj fun hi hj hf =>
      activa.resolve_right fun no => no ⟨hi,hj,hf⟩
  intro unico l hl
  have lim : m+n≤1 := of_decide_eq_true unico
  rw [List.flatten_cons,List.length_append]
  unfold enlazar at hl
  split at hl
  · have y := loc (by simp;omega) l hl
    omega
  · next ne =>
    have := miz ne
    have zero : n=0 := by omega
    have hj : j=[] := List.length_eq_zero_iff.mp (lj.trans (en zero))
    simp only [hj,↓reduceIte] at hl
    have y := (locs _ hl).2.2
    omega

private theorem unir_guiones (reg : Correcto g b (cod f d)) (hb : 1 ≤ b)
    (legal : ∀ v ∈ F, ∀ x ∈ v, x ∈ cod f d)
    (a : Obtener g A U)
    (r : ∀ y ∈ U, EnHijos g b B (decide (n≤1)) (cola F y))
    (em : m=0 → A.n=0) (en : n=0 → B.n=0)
    (alto : fina = true → m+n ≤ 2) :
    EnHijos g b (separar b fina A B) (decide (m+n≤1)) F := by
  unfold EnHijos
  rw [n_separar]
  have h : Guion A.n (fun x t => x ∈ U ∧ Ajuste g A x t ∧ t.length=A.n ∧ Bien x.length t) :=
    Guion.valido a (fun _ _ len bien e => ⟨e.1,e.2,len,bien⟩)
  apply h.seguir
  rintro x i ⟨hx,ai,li,bi⟩
  apply Guion.valido (r x hx)
  rintro w j lj bj ⟨v,hv,rfl,fv⟩
  have l := legal (x::v) hv
  exact ⟨x::v,hv,rfl,fusionar reg hb (l _ List.mem_cons_self)
    (fun _ hy => l _ (List.mem_cons_of_mem x hy)) ai fv bi bj li lj em en alto⟩

/-- Un requisito asignado a cada grupo se obtiene en la lista completa
si cualquier sublista de requisitos se puede ejecutar dentro de un solo
factor que admita ese número de grupos. -/
theorem eleccion_grupos (reg : Correcto g b (cod f d)) (hb : 1 ≤ b)
    (p : ℕ → Prueba) (gr : Grupos p n F)
    (legal : ∀ v ∈ F, ∀ x ∈ v, x ∈ cod f d)
    (L : List Objetivo) (len : L.length=n) (alt : fina = true → n≤2)
    (dentro : ∀ l : List Objetivo, l.Sublist L → ∀ S ⊆ cod f d, p l.length S →
      Obtener g (listaMetas b fina l) S) :
    EnHijos g b (listaMetas b fina L) (decide (n≤1)) F := by
  induction gr generalizing L with
  | cero ne =>
    have eq := List.length_eq_zero_iff.mp len
    subst L
    obtain ⟨v,hv⟩ := ne
    refine ⟨v.flatten,v,hv,rfl,?_⟩
    intro _ _ _ _
    exact ⟨[],.vacia,rfl,by simp⟩
  | @anexar m n S F e _ ih =>
    let l := L.take m
    let r := L.drop m
    have ll : l.length=m := List.length_take_of_le (by omega)
    have lr : r.length=n := by simp [r,len]
    have der : ∀ x ∈ S, EnHijos g b (listaMetas b fina r) (decide (n≤1)) (cola F x) := by
      intro x hx
      refine ih x hx (fun v hv t ht => legal (x::v) hv t (List.mem_cons_of_mem _ ht))
        r lr (fun hm => by have := alt hm;omega) ?_
      exact fun a u => dentro a (u.trans (List.drop_sublist _ _))
    have inc : S ⊆ cod f d := by
      intro x hx
      obtain ⟨v,hv⟩ := (der x hx).hay
      exact legal (x::v) hv _ List.mem_cons_self
    have iz := dentro l (List.take_sublist _ _) S inc (by rwa [ll])
    have sep : listaMetas b fina L = separar b fina (listaMetas b fina l)
        (listaMetas b fina r) := by
      have z := dividir_metas (b:=b) (f:=fina) l r (fun k => by rw [ll,lr];exact alt k)
      simpa only [l,r,List.take_append_drop] using z
    rw [sep]
    apply unir_guiones reg hb legal iz der _ _ alt
    · intro zm
      rw [List.length_eq_zero_iff.mp (ll.trans zm)];rfl
    · intro zn
      rw [List.length_eq_zero_iff.mp (lr.trans zn)];rfl

end Particion592.Rangos
