import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Grupos

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Realizacion.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Realización de peticiones en los códigos ordinales
-/
noncomputable section
open Set Ordinal
namespace Particion592.Rangos
universe w

variable {f : Descenso.{w}} {θ κ d : O.{w}} {A B : Objetivo} {e : Escala.{w}}
variable {p : O.{w} → ℕ → Prueba} {S : Set Palabra} {x : Palabra}
variable {b m n : ℕ} {fina : Bool} {L : List Objetivo}

private theorem leer_cola (s : Valores) (j : ℕ) : leer s (1+j)=leer s.tail j := by
  cases s with
  | nil => rfl
  | cons => rw [Nat.add_comm];rfl

private theorem cabeceras (h : x ∈ Fibra cabecera S m) (i : S ⊆ cod f d) :
    x=m::x.tail := by
  cases x with
  | nil => exact (no_vacia (i h.1) rfl).elim
  | cons a x =>
    have eq : a=m := h.2
    rw [eq];rfl

private theorem pasar_sucesor (inc : S ⊆ cod f (d+1)) (et : e.grado (d+1)=b)
    (h : EnHijos (nivelesCodigo f e d) b A fina
       (hijos f d '' Fibra cabecera S m)) :
    Obtener (nivelesCodigo f e (d+1)) A S := by
  apply Guion.iniciar [m]
  apply Guion.valido h
  rintro w t _ bien ⟨l,⟨x,hx,rfl⟩,rfl,frag⟩
  have o := (hijos_spec (inc hx.1)).1
  have hm : (hijos f d x).length=m := (hijos_cantidad (inc hx.1)).trans hx.2
  rw [hm] at o
  change m :: (hijos f d x).flatten ∈ S ∧ Ajuste _ _ (m :: (hijos f d x).flatten) _
  rw [← o]
  refine ⟨hx.1,?_⟩
  intro u z
  obtain ⟨v,q,r,_⟩ := frag u (u+1) (Nat.lt_succ_self _) z
  refine ⟨v,?_,r⟩
  apply q.desplazar _ 1 bien.2
  intro j _
  rw [leer_cola,valor_sucesor]
  simp only [sobre,et]
  split
  · next he => rw [he];rfl
  · rfl

private theorem pasar_limite (g : Limite d) (inc : S ⊆ cod f d)
    (h : Obtener (nivelesCodigo f e (f.paso d m)) A (List.tail '' Fibra cabecera S m)) :
    Obtener (nivelesCodigo f e d) A S := by
  apply Guion.iniciar [m]
  apply Guion.valido h
  rintro w t _ bien ⟨⟨x,hx,rfl⟩,q⟩
  change m :: x.tail ∈ S ∧ Ajuste _ _ (m :: x.tail) _
  rw [← cabeceras hx inc]
  refine ⟨hx.1,?_⟩
  intro u z
  obtain ⟨v,hv,ok⟩ := q (u+1) z
  refine ⟨v,?_,ok⟩
  apply hv.desplazar _ 1 bien.2
  intro i _
  rw [leer_cola,valor_limite g,hx.2];rfl

def Banda (e : Escala.{w}) (θ κ : O.{w}) (b : ℕ) :=
  ∀ d, 0<d → d≤κ → e.grado (θ+d) = b

theorem expandir_en_codigo (a : Respeta f θ κ) (banda : Banda e θ κ b)
    (hd : d≤κ) (inc : S ⊆ cod f (θ+d)) (t : Expandir f θ d (fun i _ => p i) n S)
    (len : L.length=n) (alt : fina=true → n≤2)
    (paso : ∀ i, d=i+1 → ∀ l : List Objetivo, l.Sublist L → ∀ T ⊆ cod f (θ+i),
      p i l.length T → Obtener (nivelesCodigo f e (θ+i)) (listaMetas b fina l) T)
    (limite : ∀ i < d, ∀ T ⊆ cod f (θ+i), p i n T →
      Obtener (nivelesCodigo f e (θ+i)) (listaMetas b fina L) T) :
    Obtener (nivelesCodigo f e (θ+d)) (listaMetas b fina L) S := by
  rcases t with ⟨i,_,rfl,m,g⟩|⟨lim,i,lt,m,ec,g⟩
  · have et := banda _ (add_pos_of_right zero_lt_one _) hd
    rw [←add_assoc] at et inc ⊢
    apply pasar_sucesor (m:=m) (fina:=decide (n≤1)) inc et
    have hgr : e.grado (θ+i) ≤ b := (e.mono le_self_add).trans et.le
    have reg : Correcto (nivelesCodigo f e (θ+i)) b (cod f (θ+i)) :=
      fun x hx k z => (valores_correctos _ e _ x hx k z).aumentar hgr le_rfl le_rfl
    apply eleccion_grupos reg ((e.positivo _).trans hgr) (p i) g _ L len alt (paso i rfl)
    rintro _ ⟨x,hx,rfl⟩
    exact (hijos_spec (inc hx.1)).2
  · have lim' := (a d hd lim).1
    apply pasar_limite (m:=m) lim' inc
    rw [ec]
    apply limite i lt _ _ g
    rintro _ ⟨x,hx,rfl⟩
    have q := en_limite lim' (inc hx.1)
    rw [hx.2,ec] at q
    exact q

theorem tomar_bloques {P : Prueba}
    (a : Respeta f θ κ) (banda : Banda e θ κ b) (hd : d≤κ)
    (inc : S ⊆ cod f (θ+d)) (t : Reunir f θ P d L.length S)
    (pet : ∀ M ∈ L, ∀ T ⊆ cod f θ, P T → Obtener (nivelesCodigo f e θ) M T) :
    Obtener (nivelesCodigo f e (θ+d)) (listaMetas b false L) S := by
  induction d using WellFoundedLT.induction generalizing S L with
  | ind d ih =>
    rw [Reunir] at t
    split at t
    · next he =>
      have z := List.length_eq_zero_iff.mp he
      subst L
      exact Obtener.nada _ t
    rcases t with ⟨rfl,uno,h⟩|t
    · obtain ⟨M,rfl⟩ := List.length_eq_one_iff.mp uno
      rw [add_zero] at inc ⊢
      rw [lista_una]
      exact pet M List.mem_cons_self _ inc h
    apply expandir_en_codigo (p:=Reunir f θ P) a banda hd inc t rfl (by simp)
    · intro i hi m hm T sub q
      have lt : i<d := hi.symm ▸ lt_add_of_pos_right _ zero_lt_one
      exact ih i lt (lt.le.trans hd) sub q (fun w hw => pet w (hm.subset hw))
    · exact fun i hi _ sub q => ih i hi (hi.le.trans hd) sub q pet

theorem tomar_bifurcacion {W : O.{w} → Prueba}
    (a : Respeta f θ κ) (banda : Banda e θ κ b)
    (iz : ∀ i ≤ κ, ∀ T ⊆ cod f (θ+i), W i T → Obtener (nivelesCodigo f e (θ+i)) A T)
    (de : ∀ i ≤ κ, ∀ T ⊆ cod f (θ+i), W i T → Obtener (nivelesCodigo f e (θ+i)) B T)
    (hd : d≤κ) (inc : S ⊆ cod f (θ+d)) (t : Reforzar f θ W d S) :
    Obtener (nivelesCodigo f e (θ+d)) (separar b true A B) S := by
  induction d using WellFoundedLT.induction generalizing S with
  | ind d ih =>
    rw [Reforzar] at t
    have eq : separar b true A B = listaMetas b true [A,B] := by simp [listaMetas]
    rw [eq]
    apply expandir_en_codigo (p:=fun i => dos_grados (W i) (Reforzar f θ W i))
      a banda hd inc t rfl (by simp)
    · intro i hi l hl T sub q
      have lt : i<d := hi.symm ▸ lt_add_of_pos_right _ zero_lt_one
      have le := lt.le.trans hd
      rcases List.sublist_cons_iff.mp hl with solo|⟨v,rfl,hv⟩
      · rcases List.sublist_singleton.mp solo with rfl|rfl
        · exact Obtener.nada _ q
        · rw [lista_una];exact de _ le _ sub q
      · rcases List.sublist_singleton.mp hv with rfl|rfl
        · rw [lista_una];exact iz _ le _ sub q
        · rw [←eq];exact ih i lt le sub q
    · intro i hi _ sub q
      rw [←eq]
      exact ih i hi (hi.le.trans hd) sub q

inductive Cabe (base : Objetivo → Prop) (b : ℕ) : ℕ → Objetivo → Prop where
  | hoja {M : Objetivo} : base M → Cabe base b 0 M
  | dos {i : ℕ} {M N : Objetivo} : Cabe base b i M → Cabe base b i N →
      Cabe base b (i+1) (separar b true M N)

theorem tomar_arbol {W : O.{w} → Prueba} {base : Objetivo → Prop}
    (a : Respeta f θ κ) (banda : Banda e θ κ b)
    (pet : ∀ M, base M → ∀ i ≤ κ, ∀ T ⊆ cod f (θ+i), W i T →
      Obtener (nivelesCodigo f e (θ+i)) M T)
    (ar : Cabe base b n A) (hd : d≤κ) (inc : S ⊆ cod f (θ+d))
    (t : Arboles f θ W n d S) : Obtener (nivelesCodigo f e (θ+d)) A S := by
  induction ar generalizing d S with
  | hoja e => exact pet _ e _ hd _ inc t
  | dos _ _ h1 h2 =>
    exact tomar_bifurcacion a banda (fun _ h _ => h1 h)
      (fun _ h _ => h2 h) hd inc t

end Particion592.Rangos
