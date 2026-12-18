import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Elecciones

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Codigos.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Lectura de los códigos ordinales

Se permite el entero 0 y se omite la restricción de crecimiento de los
enteros. Es una familia ambiente. Todos los resultados de extracción se
aplican a cualquier subfamilia, en particular a la de enteros crecientes.
No se necesita cofinalidad para estas cotas superiores.
-/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

structure Descenso where
  paso : O.{w} → ℕ → O.{w}
  menor : ∀ d, Limite d → ∀ m, paso d m < d

inductive Codigo (f : Descenso.{w}) : O.{w} → Palabra → Prop where
  | base (m : ℕ) : Codigo f 0 [m]
  | sucesor {d : O.{w}} (l : List Palabra) : (∀ x ∈ l, Codigo f d x) →
      Codigo f (d+1) (l.length :: l.flatten)
  | limite {d : O.{w}} (h : Limite d) (m : ℕ) {x : Palabra} :
      Codigo f (f.paso d m) x → Codigo f d (m::x)

def cod (f : Descenso.{w}) (a : O.{w}) := {x | Codigo f a x}
def cabecera (x : Palabra) := x.headD 0

variable {f : Descenso.{w}} {d a : O.{w}} {x y : Palabra} {m : ℕ} {S T : Set Palabra}

theorem formas (h : x ∈ cod f d) :
    (d=0 ∧ ∃m, x=[m]) ∨
    (∃ b, d=b+1 ∧ ∃ l : List Palabra, x=l.length::l.flatten ∧ ∀ y ∈ l, y ∈ cod f b) ∨
    (Limite d ∧ ∃ m w, x=m::w ∧ w ∈ cod f (f.paso d m)) := by
  cases h with
  | base m => exact .inl ⟨rfl,m,rfl⟩
  | @sucesor b l u => exact .inr (.inl ⟨b,rfl,l,rfl,u⟩)
  | @limite d h m w u => exact .inr (.inr ⟨h,m,w,rfl,u⟩)

theorem no_vacia (h : x ∈ cod f d) : x ≠ [] := by
  cases h <;> simp

theorem en_cero (h : x ∈ cod f 0) : ∃ m, x=[m] := by
  rcases formas h with r|⟨b,hb,_⟩|r
  · exact r.2
  · exact ((add_pos_of_right zero_lt_one b).ne' hb.symm).elim
  · exact (r.1.1 rfl).elim

theorem en_sucesor (h : x ∈ cod f (d+1)) :
    ∃ l : List Palabra, x=l.length::l.flatten ∧ ∀ y ∈ l, y ∈ cod f d := by
  rcases formas h with r|⟨b,hb,t⟩|r
  · exact ((add_pos_of_right zero_lt_one d).ne' r.1).elim
  · rw [← Order.succ_eq_add_one,← Order.succ_eq_add_one] at hb
    have hd : d=b := Order.succ_injective hb
    exact hd.symm ▸ t
  · exact (r.1.2 ⟨d,rfl⟩).elim

theorem en_limite (g : Limite d) (h : x ∈ cod f d) :
    x.tail ∈ cod f (f.paso d (cabecera x)) := by
  rcases formas h with r|⟨b,hb,_⟩|⟨_,m,w,rfl,hw⟩
  · exact (g.1 r.1).elim
  · exact (g.2 ⟨b,hb⟩).elim
  · exact hw

theorem por_cabecera (hx : x ∈ cod f d) (hy : y ∈ cod f d) (lt : lexN x y) :
    cabecera x ≤ cabecera y := by
  cases x with
  | nil => exact (no_vacia hx rfl).elim
  | cons a l =>
    cases y with
    | nil => exact (no_vacia hy rfl).elim
    | cons b t =>
      cases lt with
      | rel h => exact h.le
      | cons => exact le_rfl

theorem cola_crece {x y : Palabra} (hx : x ∈ cod f d) (hy : y ∈ cod f d)
    (c : cabecera x = cabecera y) (lt : lexN x y) : lexN x.tail y.tail := by
  cases x with
  | nil => exact (no_vacia hx rfl).elim
  | cons a l =>
    cases y with
    | nil => exact (no_vacia hy rfl).elim
    | cons b t =>
      change a=b at c
      subst b
      exact List.lex_cons_iff.mp lt

def Unico (S : Set Palabra) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ u v : Palabra, x++u=y++v → x=y ∧ u=v

private theorem plano_unico (h : Unico S) (l t : List Palabra) (hl : ∀ x ∈ l, x ∈ S)
    (ht : ∀ y ∈ t, y ∈ S) (e : l.length=t.length) (u v : Palabra)
    (r : l.flatten++u=t.flatten++v) : l=t ∧ u=v := by
  induction l generalizing t with
  | nil =>
    cases t with
    | nil => exact ⟨rfl,r⟩
    | cons => simp at e
  | cons x l ih =>
    cases t with
    | nil => simp at e
    | cons y t =>
      simp only [List.flatten_cons,List.append_assoc] at r
      obtain ⟨eq,es⟩ := h x (hl _ List.mem_cons_self) y (ht _ List.mem_cons_self) _ _ r
      obtain ⟨il,iv⟩ := ih t (fun _ q => hl _ (List.mem_cons_of_mem x q))
        (fun _ q => ht _ (List.mem_cons_of_mem y q)) (Nat.succ.inj e) es
      exact ⟨by rw [eq,il],iv⟩

theorem analisis_unico (f : Descenso.{w}) (d : O.{w}) : Unico (cod f d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro x hx y hy u v eq
    by_cases z : d=0
    · subst d
      obtain ⟨a,rfl⟩ := en_cero hx
      obtain ⟨b,rfl⟩ := en_cero hy
      simp only [List.cons_append,List.nil_append,List.cons.injEq] at eq
      exact ⟨by rw [eq.1],eq.2⟩
    by_cases suc : ∃ b, d=b+1
    · obtain ⟨b,rfl⟩ := suc
      obtain ⟨l,rfl,hl⟩ := en_sucesor hx
      obtain ⟨t,rfl,ht⟩ := en_sucesor hy
      simp only [List.cons_append,List.cons.injEq] at eq
      obtain ⟨lt,e⟩ := plano_unico (ih b (lt_add_of_pos_right b zero_lt_one))
        l t hl ht eq.1 u v eq.2
      exact ⟨by rw [lt],e⟩
    have lim : Limite d := ⟨z,suc⟩
    have h1 := en_limite lim hx
    have h2 := en_limite lim hy
    cases x with
    | nil => exact (no_vacia hx rfl).elim
    | cons a x =>
      cases y with
      | nil => exact (no_vacia hy rfl).elim
      | cons b y =>
        simp only [List.cons_append,List.cons.injEq] at eq
        obtain ⟨rfl,ef⟩ := eq
        obtain ⟨g,j⟩ := ih _ (f.menor d lim a) x h1 y h2 u v ef
        exact ⟨by rw [g],j⟩

private theorem compara {u v : Palabra} (h : ∀ a b, x++a=y++b → x=y)
    (e : lexN (x++u) (y++v)) : lexN x y ∨ (x=y ∧ lexN u v) := by
  induction x generalizing y with
  | nil =>
    have g := h y [] (by simp)
    subst y
    exact Or.inr ⟨rfl,e⟩
  | cons a x ih =>
    cases y with
    | nil => have g := h [] (a::x) (by simp);simp at g
    | cons b y =>
      simp only [List.cons_append] at e
      cases e with
      | rel l => exact .inl (.rel l)
      | cons l =>
        have q : ∀ i j, x++i=y++j → x=y := by
          intro i j a
          have g := h i j (by simp [a])
          exact (List.cons.inj g).2
        rcases ih q l with hu|⟨eq,lt⟩
        · exact .inl (.cons hu)
        · exact .inr ⟨by rw [eq],lt⟩

private theorem compara_listas (h : Unico S) (l t : List Palabra) (hl : ∀ x ∈ l, x ∈ S)
    (ht : ∀ y ∈ t, y ∈ S) (e : l.length=t.length)
    (lt : lexN l.flatten t.flatten) : List.Lex lexN l t := by
  induction l generalizing t with
  | nil =>
    cases t with
    | nil => cases lt
    | cons => simp at e
  | cons x l ih =>
    cases t with
    | nil => simp at e
    | cons y t =>
      simp only [List.flatten_cons] at lt
      have k := h _ (hl _ List.mem_cons_self) _ (ht _ List.mem_cons_self)
      rcases compara (fun i j a => (k i j a).1) lt with p|⟨rfl,p⟩
      · exact .rel p
      · exact .cons (ih t (fun _ q => hl _ (List.mem_cons_of_mem x q))
          (fun _ q => ht _ (List.mem_cons_of_mem x q)) (Nat.succ.inj e) p)

def hijos (f : Descenso.{w}) (d : O.{w}) (x : Palabra) : List Palabra := by
  classical
  exact if h : x ∈ cod f (d+1) then (en_sucesor h).choose else []

theorem hijos_spec (h : x ∈ cod f (d+1)) :
    x = (hijos f d x).length :: (hijos f d x).flatten ∧ ∀ t ∈ hijos f d x, t ∈ cod f d := by
  unfold hijos
  split
  · exact (en_sucesor h).choose_spec
  · contradiction

theorem hijos_cantidad (h : x ∈ cod f (d+1)) : (hijos f d x).length = cabecera x := by
  have eq := (hijos_spec h).1
  exact (congrArg cabecera eq).symm

theorem hijos_crecen (hx : x ∈ cod f (d+1)) (hy : y ∈ cod f (d+1))
    (c : cabecera x = cabecera y) (lt : lexN x y) :
    List.Lex lexN (hijos f d x) (hijos f d y) := by
  obtain ⟨e,j⟩ := hijos_spec hx
  obtain ⟨e',j'⟩ := hijos_spec hy
  apply compara_listas (analisis_unico f d) _ _ j j'
    ((hijos_cantidad hx).trans (c.trans (hijos_cantidad hy).symm))
  have q := cola_crece hx hy c lt
  rw [congrArg List.tail e,congrArg List.tail e'] at q
  exact q

def concatenar (S T : Set Palabra) : Set Palabra :=
  {z | ∃ x ∈ S, ∃ y ∈ T, z=x++y}

theorem Bosque.parte (b : Bosque S) (h : T ⊆ S) : Bosque T := by
  induction b generalizing T with
  | terminado u => exact .terminado fun x hx => u x (h hx)
  | seguir e _ ih =>
    exact .seguir (fun hx => e (h hx)) fun m => ih m fun _ x => h x

theorem Bosque.concatenar (b : Bosque S) (c : Bosque T) :
    Bosque (Rangos.concatenar S T) := by
  induction b with
  | terminado u =>
    apply c.parte
    rintro _ ⟨x,hx,y,hy,rfl⟩
    simpa [u x hx] using hy
  | @seguir S e _ ih =>
    apply Bosque.seguir
    · rintro ⟨x,hx,y,hy,eq⟩
      exact e ((List.append_eq_nil_iff.mp eq.symm).1 ▸ hx)
    intro m
    apply (ih m).parte
    rintro z ⟨x,hx,y,hy,eq⟩
    cases x with
    | nil => exact (e hx).elim
    | cons n x =>
      obtain ⟨rfl,g⟩ := List.cons.inj eq
      exact ⟨x,hx,y,hy,g⟩

def planos (S : Set Palabra) (m : ℕ) : Set Palabra :=
  {w | ∃ l : List Palabra, l.length=m ∧ (∀ x ∈ l, x ∈ S) ∧ w=l.flatten}

theorem Bosque.planos (b : Bosque S) (m : ℕ) : Bosque (Rangos.planos S m) := by
  induction m with
  | zero =>
    apply Bosque.terminado
    rintro _ ⟨l,h,_,rfl⟩
    simp [List.length_eq_zero_iff.mp h]
  | succ m ih =>
    apply (b.concatenar ih).parte
    rintro _ ⟨l,h,u,rfl⟩
    cases l with
    | nil => simp at h
    | cons a t =>
      exact ⟨a,u _ List.mem_cons_self,t.flatten,
        ⟨t,Nat.succ.inj h,(fun _ hx => u _ (List.mem_cons_of_mem a hx)),rfl⟩,rfl⟩

theorem bosque_codigos (f : Descenso.{w}) (d : O.{w}) : Bosque (cod f d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    apply Bosque.seguir (fun h => no_vacia h rfl)
    intro m
    by_cases z : d=0
    · subst d
      apply Bosque.terminado
      intro x hx
      obtain ⟨j,h⟩ := en_cero (show m::x ∈ cod f 0 from hx)
      exact (List.cons.inj h).2
    by_cases suc : ∃ a, d=a+1
    · obtain ⟨a,rfl⟩ := suc
      apply ((ih a (lt_add_of_pos_right _ zero_lt_one)).planos m).parte
      intro x hx
      obtain ⟨l,eq,legal⟩ := en_sucesor (show m::x ∈ cod f (a+1) from hx)
      exact ⟨l,(List.cons.inj eq).1.symm,legal,(List.cons.inj eq).2⟩
    have lim : Limite d := ⟨z,suc⟩
    apply (ih _ (f.menor d lim m)).parte
    intro x hx
    exact en_limite lim (show m::x ∈ cod f d from hx)

theorem lex_asim : ∀ {x y}, lexN x y → lexN y x → False := by
  intro x y g h
  have u := List.lex_trans (r := fun a b : ℕ => a < b) (fun h1 h2 => Nat.lt_trans h1 h2) g h
  clear g h
  induction x with
  | nil => cases u
  | cons a x ih =>
    have t := List.lex_cons_iff.mp u
    exact ih t

private def triviales (k : ℕ) (S : Set Palabra) : Prop := k=0 ∧ S.Nonempty

private theorem triviales_cero {n : ℕ} {F : Set (List Palabra)} (h : Grupos triviales n F) :
    n=0 := by
  induction h with
  | cero => rfl
  | anexar h _ ih =>
    obtain ⟨x,hx⟩ := h.2
    rw [ih x hx,h.1,Nat.add_zero]

private theorem tope_cero (f : Descenso.{w}) : Tope lexN (0:O.{w}) (cod f 0) := by
  refine tope_de_numeracion (fun x => (cabecera x : O.{w})) ?_ ?_
  · intro x hx y hy i
    obtain ⟨m,rfl⟩ := en_cero hx
    obtain ⟨n,rfl⟩ := en_cero hy
    cases i with
    | rel h => exact Nat.cast_lt.mpr h
    | cons e => cases e
  · intro x _
    simp

theorem fibra_sucesor (h : Tope lexN d (cod f d)) (m : ℕ) :
    ¬ Alta lexN (ω^(d+1)) (Fibra cabecera (cod f (d+1)) m) := by
  intro a
  have g := a.imagen (s:=List.Lex lexN) (hijos f d) (fun _ hx _ hy =>
    hijos_crecen hx.1 hy.1 (hx.2.trans hy.2.symm))
  have uni : Uniforme (hijos f d '' Fibra cabecera (cod f (d+1)) m) (cod f d) m := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨(hijos_cantidad hx.1).trans hx.2,(hijos_spec hx.1).2⟩
  have absorbe : ∀ i : ℕ, (ω^d+1)*i+(ω^d+1)*ω=(ω^d+1)*ω := by
    intro i
    rw [← mul_add,natCast_add_omega0]
  have lt : (ω^d+1)*((m+1:ℕ):O.{w}) < ω^(d+1) := by
    have q := opow_pos d omega0_pos
    have i : ω^d+1 ≤ ω^d*(↑(2:ℕ):O.{w}) := by
      rw [show (↑(2:ℕ):O.{w}) = 1+1 by exact_mod_cast (rfl : (2:ℕ) = 1+1),mul_add,mul_one]
      exact add_le_add_right (Order.one_le_iff_ne_zero.mpr q.ne') _
    refine lt_of_le_of_lt (mul_le_mul_left i _) ?_
    rw [mul_assoc,← Ordinal.natCast_mul,opow_add,opow_one]
    exact mul_lt_mul_of_pos_left (natCast_lt_omega0 _) q
  apply cota_producto (s:=lexN) [] lex_asim triviales (fun x => ⟨rfl,x,rfl⟩)
    (add_pos_of_right zero_lt_one _) absorbe (k:=0) _ uni _
  · exact g.bajar (by simpa using lt.le)
  · intro j hj S inc _ q
    have z : j=0 := by omega
    subst j
    apply h
    exact (by simpa using q : Alta lexN (ω^d+1) S).subir inc
  · intro q
    have := triviales_cero q
    omega

private theorem tope_sucesor (h : Tope lexN d (cod f d)) :
    Tope lexN (d+1) (cod f (d+1)) := by
  intro alta
  obtain ⟨m,a⟩ := alta.suma_numerable cabecera (fun _ i _ j => por_cabecera i j)
  exact fibra_sucesor h m a

theorem fibra_limite (lim : Limite d) (ih : ∀ b < d, Tope lexN b (cod f b)) (m : ℕ) :
    ¬ Alta lexN (ω^d) (Fibra cabecera (cod f d) m) := by
  intro a
  have b := a.imagen (s:=lexN) List.tail (fun _ hx _ hy =>
    cola_crece hx.1 hy.1 (hx.2.trans hy.2.symm))
  have lt := f.menor d lim m
  apply ih _ lt
  apply (b.bajar (by
    rw [← Order.succ_eq_add_one]
    exact Order.succ_le_of_lt ((opow_lt_opow_iff_right one_lt_omega0).mpr lt))).subir
  rintro _ ⟨x,hx,rfl⟩
  have g : cabecera x=m := hx.2
  rw [← g]
  exact en_limite lim hx.1


theorem tope_codigos (f : Descenso.{w}) (d : O.{w}) : Tope lexN d (cod f d) := by
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    by_cases z : d=0
    · exact z.symm ▸ tope_cero f
    by_cases suc : ∃ a, d=a+1
    · obtain ⟨a,rfl⟩ := suc
      exact tope_sucesor (ih _ (lt_add_of_pos_right _ zero_lt_one))
    have lim : Limite d := ⟨z,suc⟩
    intro h
    obtain ⟨m,a⟩ := h.suma_numerable cabecera (fun _ i _ j => por_cabecera i j)
    exact fibra_limite lim ih m a

theorem fibra_pequena (f : Descenso.{w}) (hd : 0<d) (m : ℕ) :
    ¬ Alta lexN (ω^d) (Fibra cabecera (cod f d) m) := by
  by_cases suc : ∃ i, d=i+1
  · obtain ⟨i,rfl⟩ := suc
    exact fibra_sucesor (tope_codigos f i) m
  exact fibra_limite ⟨hd.ne',suc⟩ (fun i _ => tope_codigos f i) m

end Particion592.Rangos
