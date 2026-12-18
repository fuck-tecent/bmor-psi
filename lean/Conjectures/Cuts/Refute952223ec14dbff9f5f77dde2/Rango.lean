import Mathlib.SetTheory.Ordinal.Principal

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Rango.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Cálculo por bloques para los sistemas de elecciones

Trabajamos con predicados que expresan la existencia de grupos en una
familia ordenada. En esta parte la relación de orden y el conjunto de
códigos son arbitrarios. Alta r a S expresa que S contiene bloques de
rangos menores en sucesión, como en un orden de tipo al menos ω^a.
-/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

universe u v

variable {X : Type u} {Y : Type v}
variable {r : X → X → Prop} {s : Y → Y → Prop}
variable {P Q : Set X → Prop} {S T A B : Set X} {a b : Ordinal.{w}}

def Antes (r : X → X → Prop) (A B : Set X) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, r x y

inductive Cadena (r : X → X → Prop) (P : Set X → Prop) : Set X → ℕ → Prop where
  | cero (S : Set X) : Cadena r P S 0
  | paso {S A B : Set X} {n : ℕ} : A ⊆ S → B ⊆ S → Antes r A B → P A → Cadena r P B n →
      Cadena r P S (n+1)

def Alta (r : X → X → Prop) (a : Ordinal.{w}) (S : Set X) : Prop :=
  S.Nonempty ∧ ∀ b < a, ∀ n, Cadena r (Alta r b) S n
termination_by a

theorem Cadena.subir {n} (h : Cadena r P S n) (i : S ⊆ T) : Cadena r P T n := by
  cases h with
  | cero => exact .cero _
  | paso u v g q l => exact .paso (u.trans i) (v.trans i) g q l

theorem Cadena.cambiar {n} (h : Cadena r P S n) (i : ∀ T, P T → Q T) :
    Cadena r Q S n := by
  induction h with
  | cero => exact .cero _
  | paso u v g q _ ih => exact .paso u v g (i _ q) ih

theorem Alta.hay (h : Alta r a S) : S.Nonempty := by
  rw [Alta] at h
  exact h.1

theorem Alta.bloques (h : Alta r a S) (i : b < a) (n : ℕ) : Cadena r (Alta r b) S n := by
  rw [Alta] at h
  exact h.2 b i n

theorem Alta.subir (h : Alta r a S) (i : S ⊆ T) : Alta r a T := by
  rw [Alta]
  exact ⟨h.hay.mono i, fun _ e n => (h.bloques e n).subir i⟩

theorem Alta.bajar (h : Alta r a S) (i : b ≤ a) : Alta r b S := by
  rw [Alta]
  exact ⟨h.hay, fun _ e n => h.bloques (e.trans_le i) n⟩

theorem Cadena.partir {k} (h : Cadena r P S k) (A : Set X)
    (par : ∀ V, P V → P (V ∩ A) ∨ P (V \ A))
    (m n : ℕ) (e : k=m+n) :
    Cadena r P (S ∩ A) m ∨ Cadena r P (S \ A) n := by
  induction h generalizing m n with
  | cero =>
    have em : m = 0 := by omega
    rw [em]; exact .inl (.cero _)
  | @paso S U V k hU hV antes p _ ih =>
    cases m with
    | zero => exact .inl (.cero _)
    | succ m =>
      cases n with
      | zero => exact .inr (.cero _)
      | succ n =>
        rcases par U p with a | b
        · rcases ih m (n+1) (by omega) with x | y
          · exact Or.inl (.paso (fun _ (hz : _ ∈ U ∩ A) => ⟨hU hz.1,hz.2⟩)
              (fun _ (hz : _ ∈ V ∩ A) => ⟨hV hz.1,hz.2⟩)
              (fun u (hu : u ∈ U ∩ A) v (hv : v ∈ V ∩ A) => antes u hu.1 v hv.1) a x)
          · exact Or.inr (y.subir (fun _ hz => ⟨hV hz.1,hz.2⟩))
        · rcases ih (m+1) n (by omega) with x | y
          · exact Or.inl (x.subir (fun _ hz => ⟨hV hz.1,hz.2⟩))
          · exact Or.inr (.paso (fun _ (hz : _ ∈ U \ A) => ⟨hU hz.1,hz.2⟩)
              (fun _ (hz : _ ∈ V \ A) => ⟨hV hz.1,hz.2⟩)
              (fun u (hu : u ∈ U \ A) v (hv : v ∈ V \ A) => antes u hu.1 v hv.1) b y)

theorem falla (ha : 0 < a) (e : ¬ Alta r a S) :
    ∃ b < a, ∃ n, ¬ Cadena r (Alta r b) S n := by
  by_contra! h
  apply e
  rw [Alta]
  refine ⟨?_,h⟩
  have k := h 0 ha 1
  cases k with
  | paso i _ _ u _ => exact u.hay.mono i

theorem Alta.dos_colores (h : Alta r a S) (A : Set X) :
    Alta r a (S ∩ A) ∨ Alta r a (S \ A) := by
  induction a using WellFoundedLT.induction generalizing S with
  | ind a ih =>
    rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with he | hp
    · subst a
      obtain ⟨x,hx⟩ := h.hay
      by_cases e : x ∈ A
      · left; rw [Alta]; exact ⟨⟨x,hx,e⟩,fun _ hb => (not_lt_zero hb).elim⟩
      · right; rw [Alta]; exact ⟨⟨x,hx,e⟩,fun _ hb => (not_lt_zero hb).elim⟩
    by_contra! f
    obtain ⟨b,hb,m,hm⟩ := falla hp f.1
    obtain ⟨c,hc,n,hn⟩ := falla hp f.2
    have hd := max_lt hb hc
    have g := (h.bloques hd (m+n)).partir A (fun V e => ih _ hd e) m n rfl
    rcases g with i | i
    · exact hm (i.cambiar fun _ h => h.bajar (le_max_left b c))
    · exact hn (i.cambiar fun _ h => h.bajar (le_max_right b c))

def Fibra (f : X → Y) (S : Set X) (y : Y) : Set X := {x | x ∈ S ∧ f x = y}

theorem Alta.pocos_colores (h : Alta r a S) (f : X → ℕ) (n : ℕ) (k : ∀ x ∈ S, f x < n) :
    ∃ j < n, Alta r a (Fibra f S j) := by
  induction n generalizing S with
  | zero =>
    obtain ⟨x,hx⟩ := h.hay
    have := k x hx; omega
  | succ n ih =>
    rcases h.dos_colores {x | f x = n} with u | u
    · exact ⟨n,Nat.lt_succ_self _,u⟩
    · obtain ⟨j,hj,g⟩ := ih u (fun x hx => by
        have := k x hx.1
        have : f x ≠ n := hx.2
        omega)
      exact ⟨j,Nat.lt_succ_of_lt hj,g.subir (fun _ hx => ⟨hx.1.1,hx.2⟩)⟩

/-- El primer bloque grande está confinado a finitas fibras por el
primer elemento del segundo. -/
theorem Alta.suma_numerable (h : Alta r (a+1) S) (f : X → ℕ)
    (hmono : ∀ x ∈ S, ∀ y ∈ S, r x y → f x ≤ f y) : ∃ j, Alta r a (Fibra f S j) := by
  have dos := h.bloques (lt_add_of_pos_right a zero_lt_one) 2
  cases dos with
  | @paso _ U V _ hU hV ant hu cola =>
    cases cola with
    | paso hi _ _ hv _ =>
      obtain ⟨y,hy⟩ := hv.hay
      obtain ⟨j,_,q⟩ := hu.pocos_colores f (f y + 1) fun x hx =>
        Nat.lt_succ_of_le (hmono x (hU hx) y (hV (hi hy)) (ant x hx y (hi hy)))
      exact ⟨j,q.subir (fun _ hz => ⟨hU hz.1,hz.2⟩)⟩

/-- Proyectamos uno de cada dos bloques. Si los extremos de dos
proyecciones coincidiesen, el bloque intermedio quedaría en una fibra. -/
private theorem proyectar (f : X → Y) (asym : ∀ {y z}, s y z → s z y → False)
    (mono : ∀ x ∈ S, ∀ y ∈ S, r x y → f x = f y ∨ s (f x) (f y))
    (noc : ∀ y, ¬ Alta r a (Fibra f S y))
    (e : a ≤ b) (Q : Set Y → Prop)
    (paso : ∀ U, U ⊆ S → Alta r b U → Q (f '' U))
    (n : ℕ) (c : Cadena r (Alta r b) T (2*n)) (inc : T ⊆ S) :
    Cadena s Q (f '' T) n := by
  induction n generalizing T with
  | zero => exact .cero _
  | succ n ih =>
    rw [show 2 * (n+1) = 2*n+1+1 by omega] at c
    cases c with
    | @paso _ U V _ iU iV ant hU cola =>
      cases cola with
      | @paso _ L M _ iL iM ant2 hL resto =>
        refine .paso (image_mono iU) (image_mono (iM.trans iV)) ?_
          (paso U (iU.trans inc) hU) (ih resto ((iM.trans iV).trans inc))
        rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
        have ax := inc (iU hx)
        have az := inc (iV (iM hz))
        rcases mono x ax z az (ant x hx z (iM hz)) with he|h
        · exfalso
          apply noc (f x)
          apply (hL.bajar e).subir
          intro y hy
          have ay := inc (iV (iL hy))
          refine ⟨ay,?_⟩
          rcases mono x ax y ay (ant x hx y (iL hy)) with h1|h1
          · exact h1.symm
          have antes : r y z := ant2 y hy z hz
          rcases mono y ay z az antes with h2|h2
          · exact h2.trans he.symm
          · rw [← he] at h2
            exact (asym h1 h2).elim
        · exact h

theorem Alta.producto (h : Alta r (a+b) S) (f : X → Y)
    (asym : ∀ {y z}, s y z → s z y → False)
    (mono : ∀ x ∈ S, ∀ y ∈ S, r x y → f x = f y ∨ s (f x) (f y))
    (noc : ∀ y, ¬ Alta r a (Fibra f S y)) :
    Alta s b (f '' S) := by
  induction b using WellFoundedLT.induction generalizing S with
  | ind b ih =>
    rw [Alta]
    refine ⟨h.hay.image f,?_⟩
    intro d hd n
    have c := h.bloques ((add_lt_add_iff_left a).2 hd) (2*n)
    refine proyectar f asym mono noc le_self_add _ ?_ n c (Subset.rfl)
    intro U iu hu
    apply ih d hd hu
    · exact fun x hx y hy => mono x (iu hx) y (iu hy)
    · exact fun y fy => noc y (fy.subir (fun _ hz => ⟨iu hz.1,hz.2⟩))

/-- Testigo de un segmento ordinal dentro del conjunto. Los valores de f
por encima de a no se usan. -/
def Copia (r : X → X → Prop) (S : Set X) (a : Ordinal.{w}) : Prop :=
  ∃ f : Ordinal.{w} → X, (∀ i < a, f i ∈ S) ∧ ∀ i j, i < j → j < a → r (f i) (f j)

theorem Copia.bajar (e : Copia r S a) (h : b ≤ a) : Copia r S b := by
  obtain ⟨f,mem,ant⟩ := e
  exact ⟨f,fun i hi => mem i (hi.trans_le h), fun i j k hj => ant i j k (hj.trans_le h)⟩

theorem Copia.separar (e : Copia r S (a+b)) :
    ∃ A B, A ⊆ S ∧ B ⊆ S ∧ Antes r A B ∧ Copia r A a ∧ Copia r B b := by
  obtain ⟨f,mem,ant⟩ := e
  have ayuda : ∀ i, i < b → a+i < a+b := fun _ h => (add_lt_add_iff_left a).mpr h
  refine ⟨f '' Iio a,(fun i => f (a+i)) '' Iio b,?_,?_,?_,?_,?_⟩
  · rintro _ ⟨i,hi,rfl⟩
    exact mem i ((show i < a from hi).trans_le le_self_add)
  · rintro _ ⟨i,hi,rfl⟩
    exact mem (a+i) (ayuda i hi)
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    exact ant i (a+j) ((show i < a from hi).trans_le le_self_add) (ayuda j hj)
  · exact ⟨f, fun i hi => ⟨i,hi,rfl⟩,
      fun i j ij hj => ant i j ij (hj.trans_le le_self_add)⟩
  · exact ⟨fun i => f (a+i),fun i hi => ⟨i,hi,rfl⟩,
      fun i j ij hj => ant _ _ ((add_lt_add_iff_left a).mpr ij) (ayuda j hj)⟩

private theorem mul_n_primero (a : Ordinal.{w}) (n : ℕ) :
    a * ((n+1 : ℕ) : Ordinal.{w}) = a + a * n := by
  rw [Nat.add_comm, Nat.cast_add,Nat.cast_one,mul_add,mul_one]

theorem Copia.alta (e : Copia r S (ω^a)) : Alta r a S := by
  induction a using WellFoundedLT.induction generalizing S with
  | ind a ih =>
    rw [Alta]
    have h : 0 < ω^a := opow_pos _ omega0_pos
    refine ⟨?_,?_⟩
    · obtain ⟨f,mem,_⟩ := e
      exact ⟨f 0,mem _ h⟩
    intro b hb n
    have c := e.bajar (opow_mul_lt_opow (natCast_lt_omega0 n) hb).le
    clear e
    induction n generalizing S with
    | zero => exact .cero _
    | succ m hyp =>
      rw [mul_n_primero] at c
      obtain ⟨_,_,i,j,g,l,r⟩ := c.separar
      exact .paso i j g (ih _ hb l) (hyp r)

def Creciente (r : X → X → Prop) (S : Set X) (f : X → Ordinal.{w}) :=
  ∀ x ∈ S, ∀ y ∈ S, r x y → f x < f y

private theorem medir_cadena {n : ℕ} {f : X → Ordinal.{w}} {lo hi : Ordinal.{w}}
    (medir : ∀ U : Set X, Alta r a U → ∀ i j : Ordinal.{w},
       (∀ x ∈ U, i ≤ f x ∧ f x < j) → Creciente r U f → i + ω^a ≤ j)
    (c : Cadena r (Alta r a) S n) (le : lo ≤ hi)
    (ext : ∀ x ∈ S, lo ≤ f x ∧ f x < hi) (crece : Creciente r S f) :
    lo + ω^a * n ≤ hi := by
  induction c generalizing lo with
  | cero => simpa using le
  | @paso S U V n iU iV ant hU _ ih =>
    have g : Creciente r U f := fun x hx y hy => crece x (iU hx) y (iU hy)
    have e : lo+ω^a ≤ hi := medir U hU lo hi (fun x hx => ext x (iU hx)) g
    rw [mul_n_primero,← add_assoc]
    refine ih e ?_ (fun x hx y hy => crece x (iV hx) y (iV hy))
    intro y hy
    refine ⟨medir U hU lo (f y) ?_ g,(ext y (iV hy)).2⟩
    exact fun x hx => ⟨(ext x (iU hx)).1,crece x (iU hx) y (iV hy) (ant x hx y hy)⟩

/-- Cota inferior para toda numeración creciente en un intervalo ordinal. -/
theorem Alta.medir (h : Alta r a S) (f : X → Ordinal.{w}) (lo hi : Ordinal.{w})
    (ext : ∀ x ∈ S, lo ≤ f x ∧ f x < hi) (crece : Creciente r S f) : lo+ω^a ≤ hi := by
  induction a using WellFoundedLT.induction generalizing S lo hi with
  | ind a ih =>
    obtain ⟨x,hx⟩ := h.hay
    have poss := lt_of_le_of_lt (ext x hx).1 (ext x hx).2
    rcases eq_or_ne a 0 with rfl | e
    · rw [opow_zero,← Order.succ_eq_add_one]
      exact Order.succ_le_of_lt poss
    by_contra! small
    obtain ⟨b,hb,le⟩ := (Ordinal.lt_add_iff (opow_pos _ omega0_pos).ne').mp small
    obtain ⟨d,hd,m,lt⟩ := (lt_omega0_opow e).mp hb
    have h' := medir_cadena (fun U hu i j => ih d hd hu i j)
      (h.bloques hd m) poss.le ext crece
    exact (not_lt_of_ge (h'.trans le)) ((add_lt_add_iff_left lo).mpr lt)

theorem Alta.cota (h : Alta r a S) (f : X → Ordinal.{w}) (hi : Ordinal.{w})
    (ext : ∀ x ∈ S, f x < hi) (crece : Creciente r S f) : ω^a ≤ hi := by
  simpa using h.medir f 0 hi (fun x hx => ⟨zero_le,ext x hx⟩) crece

private theorem mover {n : ℕ} (c : Cadena r P T n) (f : X → Y) {Q : Set Y → Prop}
    (fi : ∀ x ∈ T, ∀ y ∈ T, r x y → s (f x) (f y))
    (g : ∀ A, A ⊆ T → P A → Q (f '' A)) :
    Cadena s Q (f '' T) n := by
  induction c with
  | cero => exact .cero _
  | paso u v sep p _ ih =>
    refine .paso (image_mono u) (image_mono v) ?_ (g _ u p)
      (ih (fun x hx y hy => fi x (v hx) y (v hy)) (fun D i => g D (i.trans v)))
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact fi x (u hx) y (v hy) (sep x hx y hy)

theorem Alta.imagen (h : Alta r a S) (f : X → Y)
    (fi : ∀ x ∈ S, ∀ y ∈ S, r x y → s (f x) (f y)) :
    Alta s a (f '' S) := by
  induction a using WellFoundedLT.induction generalizing S with
  | ind a ih =>
    rw [Alta]
    refine ⟨h.hay.image f, ?_⟩
    intro d hd n
    refine mover (h.bloques hd n) f fi ?_
    exact fun A i hu => ih d hd hu (fun x hx y hy => fi x (i hx) y (i hy))

section Productos

variable {N R : Ordinal.{w}} {k t m : ℕ}
variable {U : Set Y} {F : Set (List Y)}

def cola (F : Set (List Y)) (y : Y) : Set (List Y) := {l | y::l ∈ F}

/-- Un requisito sobre el primer factor y otro sobre la cola elegible
después de cada valor del primero. El grupo 0 no necesita cortes. -/
inductive Grupos (p : ℕ → Set Y → Prop) : ℕ → Set (List Y) → Prop where
  | cero {F : Set (List Y)} : F.Nonempty → Grupos p 0 F
  | anexar {n m : ℕ} {U : Set Y} {F : Set (List Y)} :
      p n U → (∀ y ∈ U, Grupos p m (cola F y)) → Grupos p (n+m) F

private theorem paso_exponentes (le : t ≤ k) (ab : ∀ j : ℕ, R*j + N = N) :
    N*t + R*((m+1 : ℕ) : Ordinal.{w}) + (N*((k-t : ℕ) : Ordinal.{w}) + R)
        ≤ N*k + R*((m+1+1 : ℕ) : Ordinal.{w}) := by
  have h : N * (t : Ordinal.{w}) + N*((k-t : ℕ) : Ordinal.{w}) = N*k := by
    rw [← mul_add, ← Nat.cast_add, Nat.add_sub_of_le le]
  rw [← h, Nat.cast_succ (m+1), mul_add R _ 1,mul_one]
  cases e : k-t with
  | zero => simp [add_assoc]
  | succ u =>
    rw [mul_n_primero N,add_assoc,← add_assoc (R*_) _ _,← add_assoc (R*_) _ _,ab]
    simp only [add_assoc]
    gcongr
    exact le_add_self

def Uniforme (F : Set (List Y)) (U : Set Y) (m : ℕ) :=
  ∀ l ∈ F, l.length = m ∧ ∀ y ∈ l, y ∈ U

private theorem desarmar (h : Uniforme F U (m+1)) (x : List Y) (hx : x ∈ F) (d : Y) :
    x = x.headD d :: x.tail := by
  cases x with
  | nil => have g := (h [] hx).1; simp at g
  | cons => rfl

private theorem inicial (h : Uniforme F U (m+1)) (x : List Y) (hx : x ∈ F) (d : Y) :
    x.headD d ∈ U := by
  apply (h x hx).2
  cases x with
  | nil => have g := (h [] hx).1; simp at g
  | cons => exact List.mem_cons_self

private theorem uniforme_cola (h : Uniforme F U (m+1)) (y : Y) :
    Uniforme (cola F y) U m := by
  intro l hl
  obtain ⟨i,r⟩ := h (y::l) hl
  exact ⟨Nat.succ.inj i, fun x hx => r x (List.mem_cons_of_mem y hx)⟩

private theorem mono_inicial (h : Uniforme F U (m+1)) (d : Y)
    (x : List Y) (hx : x ∈ F) (y : List Y) (hy : y ∈ F) (j : List.Lex s x y) :
    x.headD d = y.headD d ∨ s (x.headD d) (y.headD d) := by
  cases x with
  | nil => have g := (h [] hx).1; simp at g
  | cons x xs =>
    cases y with
    | nil => have g := (h [] hy).1; simp at g
    | cons y ys =>
      cases j with
      | rel u => exact .inr u
      | cons => exact .inl rfl

private theorem sin_cola (h : Uniforme F U 0) (hr : 0 < R) :
    ¬ Alta (List.Lex s) R F := by
  intro e
  apply (not_le_of_gt ((opow_lt_opow_iff_right one_lt_omega0).mpr hr))
  refine e.cota (fun _ => 0) (ω^ (0 : Ordinal.{w})) (fun _ _ => opow_pos _ omega0_pos) ?_
  intro x hx y hy r
  rw [List.length_eq_zero_iff.mp (h x hx).1, List.length_eq_zero_iff.mp (h y hy).1] at r
  cases r

/-- Lema de las fibras para una sucesión finita de factores.
Se paga una sola vez el número total de grupos, salvo un gasto R
por posición. Los factores pueden depender de todo el prefijo. -/
theorem cota_producto (d : Y) (asym : ∀ {y z}, s y z → s z y → False)
    (p : ℕ → Set Y → Prop) (vacio : ∀ y, p 0 {y})
    (hr : 0 < R) (ab : ∀ j : ℕ, R*j + N = N)
    (pequeno : ∀ j ≤ k, ∀ A ⊆ U, ¬ p (j+1) A → ¬ Alta s (N*j+R) A)
    (h : Uniforme F U m) (no : ¬ Grupos p (k+1) F) :
    ¬ Alta (List.Lex s) (N*k+R*((m+1 : ℕ) : Ordinal.{w})) F := by
  classical
  let : Std.Irrefl s := ⟨fun _ he => asym he he⟩
  induction m generalizing F k with
  | zero =>
    intro alta
    exact sin_cola h hr (alta.bajar (by simp))
  | succ m ih =>
    intro alta
    let f := fun x : List Y => x.headD d
    let q := fun y i => Grupos p i (cola F y)
    let c := fun y => Nat.findGreatest (q y) k
    obtain ⟨t,ht,a⟩ := alta.pocos_colores (fun x => c (f x)) (k+1)
      (fun x _ => Nat.lt_succ_of_le (Nat.findGreatest_le _))
    have le := Nat.le_of_lt_succ ht
    let D := Fibra (fun x => c (f x)) F t
    have val : ∀ y ∈ f '' D, Grupos p t (cola F y) ∧ ¬ Grupos p (t+1) (cola F y) := by
      rintro _ ⟨x,hx,rfl⟩
      have eq : c (f x) = t := hx.2
      have ha : f x :: x.tail ∈ F := (desarmar h x hx.1 d) ▸ hx.1
      have ok : q (f x) 0 := Grupos.cero ⟨x.tail,ha⟩
      refine ⟨?_,?_⟩
      · rw [← eq]; exact Nat.findGreatest_spec (Nat.zero_le _) ok
      intro mal
      by_cases g : t+1 ≤ k
      · exact Nat.findGreatest_is_greatest (show c (f x) < t+1 by omega) g mal
      have eg : t=k := by omega
      apply no
      have o : Grupos p (0+(t+1)) F :=
        .anexar (vacio (f x)) (by rintro _ rfl;exact mal)
      simpa [eg] using o
    have proj : Alta s (N*((k-t : ℕ) : Ordinal.{w})+R) (f '' D) := by
      have a' := a.bajar (paso_exponentes le ab (m:=m))
      apply a'.producto f asym
      · exact fun x hx y hy => mono_inicial h d x hx.1 y hy.1
      intro y u
      obtain ⟨z,hz⟩ := u.hay
      have hy : y ∈ f '' D := ⟨z,hz.1,hz.2⟩
      apply ih (k:=t) (fun j hj => pequeno j (hj.trans le)) (uniforme_cola h y) (val y hy).2
      have id : ∀ l ∈ Fibra f D y, l = y :: l.tail := by
        intro l hl
        have eq : f l = y := hl.2
        exact (desarmar h l hl.1.1 d).trans (by rw [← eq])
      have tr := u.imagen (s := List.Lex s) List.tail (by
        intro l hl z hz eq
        rw [id l hl,id z hz] at eq
        exact List.lex_cons_iff.mp eq)
      refine tr.subir ?_
      rintro _ ⟨l,hl,rfl⟩
      change y :: l.tail ∈ F
      exact (id l hl) ▸ hl.1.1
    have hp : p (k-t+1) (f '' D) := by
      by_contra bad
      apply pequeno _ (Nat.sub_le k t) _ ?_ bad proj
      rintro _ ⟨x,hx,rfl⟩
      exact inicial h x hx.1 d
    have g : Grupos p (k-t+1+t) F := .anexar hp (fun y hy => (val y hy).1)
    apply no
    rw [show k-t+1+t=k+1 by omega] at g
    exact g

end Productos

end Particion592.Rangos
