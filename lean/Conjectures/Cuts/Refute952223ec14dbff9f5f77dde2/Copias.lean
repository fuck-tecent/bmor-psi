import Conjectures.Cuts.Refute952223ec14dbff9f5f77dde2.Tres

/-! Adapted from github.com/JoaFoschiatti/erdos-592-lean (commit b6c438f), file lean/Copias.
Changes: module paths, diagnostic commands removed, spacing of modulo operators,
one structure renamed to Objetivo, global options written per declaration. -/

/-!
# Una copia del ordinal en los códigos crecientes

Las aplicaciones que dan la cota inferior se construyen aquí directamente.
Para la existencia de la copia se pide cofinalidad solo en los límites
que se pueden visitar.
-/
noncomputable section
open Set Ordinal
open scoped Ordinal
namespace Particion592.Rangos
universe w

def H (d : O.{w}) : O.{w} := ω^(ω^d)

def CreceDesde (n : ℕ) (x : Palabra) :=
  x.Pairwise (· < ·) ∧ ∀ i ∈ x, n < i

def Fisicos (f : Descenso.{w}) (d : O.{w}) (n : ℕ) :=
  {x | x ∈ cod f d ∧ CreceDesde n x}

def Serie (f : Descenso.{w}) (d : O.{w}) (n m : ℕ) :=
  {x | x ∈ planos (cod f d) m ∧ CreceDesde n x}

def Cofinal (f : Descenso.{w}) (γ : O.{w}) :=
  ∀ d ≤ γ, Limite d → ∀ i < d, ∀ n : ℕ, ∃ m > n, i < f.paso d m

variable {f : Descenso.{w}} {d a b γ : O.{w}} {n m : ℕ} {x y : Palabra} {S : Set Palabra}

private theorem le_suma {i : ℕ} (h : i ∈ x) : i ≤ x.sum := by
  induction x with
  | nil => simp at h
  | cons v l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.mp h with rfl|hx
    · omega
    · have := ih hx; omega

theorem CreceDesde.anexar (h : CreceDesde n x) (e : CreceDesde (n+x.sum) y) :
    CreceDesde n (x++y) := by
  constructor
  · apply List.pairwise_append.mpr
    refine ⟨h.1,e.1,?_⟩
    intro i hi j hj
    have a := le_suma hi
    have b := e.2 j hj
    omega
  · intro i hi
    rcases List.mem_append.mp hi with u|v
    · exact h.2 i u
    · have := e.2 i v;omega

theorem CreceDesde.previo (h : CreceDesde m x) (l : n < m) : CreceDesde n (m::x) := by
  refine ⟨List.pairwise_cons.mpr ⟨h.2,h.1⟩,?_⟩
  intro i hi
  rcases List.mem_cons.mp hi with eq|o
  · exact eq.symm ▸ l
  · exact l.trans (h.2 i o)

theorem lex_izquierda (x : Palabra) {u v : Palabra} (h : lexN u v) :
    lexN (x++u) (x++v) := by
  induction x with
  | nil => exact h
  | cons _ _ ih => exact .cons ih

theorem lex_derecha (h : lexN x y) (un : ∀ a b, x++a=y++b → x=y)
    (u v : Palabra) : lexN (x++u) (y++v) := by
  induction h with
  | @nil a s =>
    have g := un (a::s) [] (by simp)
    simp at g
  | rel g => exact .rel g
  | @cons a l t _ ih =>
    apply List.Lex.cons
    exact ih fun x y e => (List.cons.inj (un x y (by simp [e]))).2

private theorem resto_crece {i j b : O.{w}} (ij : i < j) (e : i/b=j/b) : i % b<j % b := by
  apply (add_lt_add_iff_left (b*(i/b))).mp
  rw [div_add_mod i b,e,div_add_mod j b]
  exact ij

private theorem producto_lex {T : Palabra → Set Palabra} (A : Set Palabra)
    (u : Unico A) (e : Copia lexN A a)
    (v : ∀ x, Copia lexN (T x) b) (pos : 0 < b)
    (regla : ∀ x ∈ A, ∀ y ∈ T x, x++y ∈ S) : Copia lexN S (b*a) := by
  obtain ⟨g,gm,gc⟩ := e
  choose t tm tc using v
  have valido (i : O.{w}) (h : i < b*a) : g (i/b) ∈ A :=
    gm _ ((lt_mul_iff_div_lt pos.ne').mp h)
  refine ⟨fun i => g (i/b) ++ t (g (i/b)) (i % b), ?_,?_⟩
  · intro i hi
    exact regla _ (valido i hi) _ (tm _ _ (mod_lt i pos.ne'))
  intro i j hij hj
  rcases (div_le_left hij.le b).eq_or_lt with eq|lt
  · dsimp only; rw [eq]
    exact lex_izquierda _ (tc _ _ _ (resto_crece hij eq) (mod_lt _ pos.ne'))
  · exact lex_derecha (gc _ _ lt ((lt_mul_iff_div_lt pos.ne').mp hj))
      (fun _ _ eq => (u _ (valido i (hij.trans hj)) _ (valido j hj) _ _ eq).1) _ _

theorem series_lex (h : ∀ n, Copia lexN (Fisicos f d n) (H d)) (m n : ℕ) :
    Copia lexN (Serie f d n m) ((H d)^m) := by
  induction m generalizing n with
  | zero =>
    rw [pow_zero]
    refine ⟨fun _ => [],?_,?_⟩
    · intro _ _
      exact ⟨⟨[],rfl,by simp,rfl⟩,by simp [CreceDesde]⟩
    intro i j ij hj
    have eq : j=0 := Order.lt_one_iff.mp hj
    rw [eq] at ij
    exact (not_lt_zero ij).elim
  | succ m ih =>
    rw [pow_succ]
    refine producto_lex (T:=fun x => Serie f d (n+x.sum) m) (Fisicos f d n)
      ?_ (h n) (fun x => ih (n+x.sum)) (pow_pos (opow_pos _ omega0_pos) _) ?_
    · exact fun x hx y hy => analisis_unico f d x hx.1 y hy.1
    intro x hx y hy
    obtain ⟨l,hl,hu,eq⟩ := hy.1
    refine ⟨⟨x::l,by simp [hl],?_,by simp [eq]⟩,hx.2.anexar hy.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|o
    · exact hx.1
    · exact hu _ o

private def natural (a : O.{w}) : ℕ := by
  classical
  exact if h : a < ω then (lt_omega0.mp h).choose else 0

private theorem natural_eq (h : a < ω) : a = (natural a : O.{w}) := by
  unfold natural
  split
  · exact (lt_omega0.mp h).choose_spec
  · contradiction

private theorem inicial_fisica (f : Descenso.{w}) (n : ℕ) : Copia lexN (Fisicos f 0 n) (H (0:O.{w})) := by
  simp only [H,opow_zero,opow_one]
  refine ⟨fun i => [n+1+natural i],?_,?_⟩
  · intro i _
    refine ⟨Codigo.base _,?_⟩
    simp [CreceDesde]
    omega
  intro i j ij hj
  have lt : natural i < natural j := by
    apply Nat.cast_lt (α:=O.{w}) |>.mp
    rw [← natural_eq (ij.trans hj),← natural_eq hj]
    exact ij
  exact .rel (Nat.add_lt_add_left lt _)

private theorem eleccion_de_cabecera {u : ℕ → O.{w}} {P : ℕ → Set Palabra}
    (regla : ∀ m > n, ∀ x ∈ P m, m::x ∈ S)
    (cop : ∀ m, Copia lexN (P m) (u m))
    (cof : ∀ i < a, ∃ m > n, i < u m) : Copia lexN S a := by
  classical
  choose h mem crece using cop
  let m := fun i => if t : i < a then Nat.find (cof i t) else 0
  have eq (i : O.{w}) (hi : i<a) : m i = Nat.find (cof i hi) := by
    dsimp [m];split
    · rfl
    · contradiction
  have ok (i : O.{w}) (hi : i<a) : n < m i ∧ i < u (m i) := by
    rw [eq i hi]; exact Nat.find_spec (cof i hi)
  refine ⟨fun i => m i :: h (m i) i,?_,?_⟩
  · intro i hi
    exact regla _ (ok i hi).1 _ (mem _ i (ok i hi).2)
  intro i j hij hj
  have le : m i ≤ m j := by
    rw [eq i (hij.trans hj)]
    exact Nat.find_min' (cof i (hij.trans hj)) ⟨(ok j hj).1, hij.trans (ok j hj).2⟩
  rcases le.eq_or_lt with e|l
  · dsimp only; rw [e]; exact .cons (crece _ i j hij (ok j hj).2)
  · exact .rel l

private theorem cof_sucesor (d : O.{w}) (n : ℕ) (i : O.{w}) (hi : i < H (d+1)) :
    ∃ m > n, i < (H d)^m := by
  rw [H,opow_add,opow_one] at hi
  have pos : 0 < ω^d * ω := mul_pos (opow_pos _ omega0_pos) omega0_pos
  obtain ⟨b,hb,k,le⟩ := (lt_omega0_opow pos.ne').mp hi
  obtain ⟨j,hj,hbj⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).mp hb
  obtain ⟨t,rfl⟩ := lt_omega0.mp hj
  refine ⟨n+t+1,by omega,?_⟩
  rw [H,← opow_natCast,← opow_mul]
  have u : (t : O.{w}) ≤ ((n+t+1:ℕ):O.{w}) := Nat.cast_le.mpr (by omega)
  exact le.trans (opow_mul_lt_opow (natCast_lt_omega0 k)
    (hbj.trans_le (mul_le_mul_right u _)))

private theorem cof_limite (h : Cofinal f γ) (le : d ≤ γ) (hd : Limite d)
    (n : ℕ) (i : O.{w}) (hi : i < H d) : ∃ m > n, i < H (f.paso d m) := by
  obtain ⟨v,hv,k,hk⟩ := (lt_omega0_opow (opow_pos d omega0_pos).ne').mp hi
  obtain ⟨b,hb,j,hj⟩ := (lt_omega0_opow hd.1).mp hv
  obtain ⟨m,hm,q⟩ := h _ le hd b hb n
  exact ⟨m,hm,hk.trans (opow_mul_lt_opow (natCast_lt_omega0 k)
    (hj.trans (opow_mul_lt_opow (natCast_lt_omega0 j) q)))⟩

theorem copia_fisica (h : Cofinal f γ) (le : d ≤ γ) (n : ℕ) :
    Copia lexN (Fisicos f d n) (H d) := by
  induction d using WellFoundedLT.induction generalizing n with
  | ind d ih =>
    by_cases z : d=0
    · subst d; exact inicial_fisica f n
    by_cases suc : ∃ a, d=a+1
    · obtain ⟨a,rfl⟩ := suc
      refine eleccion_de_cabecera ?_
        (fun m => series_lex (fun n => ih a (lt_add_of_pos_right _ zero_lt_one)
          (le_self_add.trans le) n) m m) (cof_sucesor a n)
      intro m hm y hy
      obtain ⟨l,rfl,g,rfl⟩ := hy.1
      exact ⟨Codigo.sucesor _ g, hy.2.previo hm⟩
    have lim : Limite d := ⟨z,suc⟩
    refine eleccion_de_cabecera ?_
      (fun m => ih (f.paso d m) (f.menor d lim m)
        ((f.menor d lim m).le.trans le) m)
      (cof_limite h le lim n)
    exact fun m hm _ hy => ⟨Codigo.limite lim m hy.1,hy.2.previo hm⟩

end Particion592.Rangos
