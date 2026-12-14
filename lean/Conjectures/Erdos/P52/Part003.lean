import Mathlib
import Conjectures.Erdos.P52.Part001
import Conjectures.Erdos.P52.Part002

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Arbiter
noncomputable section
open Classical
open Real (log exp)

variable {A : Type*} [CommMonoid A] {J : A → A → A} {r : A → A → Prop}
    {a b x y u v : A}

namespace RealRule
variable {p : A → ℝ} (t : RealRule J r u p)
include t

set_option maxHeartbeats 4000000 in
lemma restrict {q : A → A → Prop} (h : q ≤ r) : RealRule J q u p :=
  { t with order := fun k => t.order (h _ _ k) }

set_option maxHeartbeats 4000000 in
lemma neutral : p 1 = 0 := by simpa using t.times 1 1

set_option maxHeartbeats 4000000 in
lemma power (x : A) (n : ℕ) : p (x^n) = n * p x := by
  induction n with
  | zero => simp [t.neutral]
  | succ n ih => rw [pow_succ,t.times,ih,Nat.cast_succ,add_mul,one_mul]

set_option maxHeartbeats 4000000 in
lemma cap {n : ℕ} (h : r x (u^n)) : p x ≤ n := by
  simpa only [t.power,t.unit,mul_one] using t.order h
end RealRule

set_option maxHeartbeats 4000000 in
lemma strict_unit (s : Rules J r) (e : UnitRules r u) (h : ¬ r a b) : ¬ r u 1 := by
  intro f
  obtain ⟨k,q⟩ := e.cap a
  have g := s.power f k
  rw [one_pow] at g
  exact h (s.pass q (s.pass g (e.one b)))

set_option maxHeartbeats 4000000 in
theorem separate (s : Rules J r) (e : UnitRules r u)
    (h : ∀ p, RealRule J r u p → p a ≤ p b) (m : ℕ) :
    close r (a^m) (b^m*u) := by
  by_contra k
  obtain ⟨p,w,d,c,l,z⟩ := linearly_extend s.closed (close_stable _) k
  have g : r ≤ p := fun _ _ q => w _ _ (s.into q)
  have e' := e.more g
  have t : Ordered J p u := ⟨d,e',c,l,strict_unit d e' z⟩
  have f := t.price.restrict g
  have q := t.price.order ((l _ _).resolve_left z)
  rw [f.times,f.unit,f.power,f.power] at q
  linarith only [q,mul_le_mul_of_nonneg_left (h _ f) (Nat.cast_nonneg (α:=ℝ) m)]

set_option maxHeartbeats 4000000 in
lemma repeat_close (s : Rules J r) {x y z : A} (h : r (x*z) (y*z))
    (n : ℕ) : r (x^n*z) (y^n*z) := by
  induction n with
  | zero => simpa using s.same z
  | succ n ih =>
    rw [pow_succ,pow_succ, mul_assoc, mul_assoc]
    exact s.pass (s.left _ h) (by simpa only [mul_assoc,mul_comm z y] using s.put y ih)

set_option maxHeartbeats 4000000 in
theorem release (s : Rules J r) (e : UnitRules r u)
    (h : ∀ p, RealRule J r u p → p a ≤ p b) (m : ℕ) :
    ∃ L : ℕ, ∀ n : ℕ, r (a^(m*n)) (b^(m*n)*u^(n+L)) := by
  obtain ⟨z,q⟩ := separate s e h m
  obtain ⟨L,f⟩ := e.cap z
  refine ⟨L,fun n => ?_⟩
  rw [pow_mul,pow_mul,pow_add,← mul_assoc,← mul_pow]
  exact s.pass (by simpa using s.left ((a^m)^n) (e.one z))
    (s.pass (repeat_close s q n) (s.left _ f))

end
end Arbiter
end

section
namespace Arbiter
noncomputable section
open Classical
open Real (log exp)

variable {A : Type*} [CommMonoid A] {J : A → A → A} {r : A → A → Prop}
    {a b x y u v : A}

def spectrum (J : A → A → A) (r : A → A → Prop) (u : A) :=
  {p | RealRule J r u p}

set_option maxHeartbeats 4000000 in
lemma closed_all {X I : Type*} [TopologicalSpace X] (P : X → I → Prop)
    (h : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter h

set_option maxHeartbeats 4000000 in
theorem closed_spectrum (J : A → A → A) (r : A → A → Prop) (u : A) :
    IsClosed (spectrum J r u) := by
  have ev (x : A) : Continuous (fun p : A → ℝ => p x) := continuous_apply x
  have h : spectrum J r u = {p : A → ℝ | p u = 1} ∩
      {p | ∀ x, 0 ≤ p x} ∩ {p | ∀ x y, r x y → p x ≤ p y} ∩
      {p | ∀ x y, p (x*y) = p x + p y} ∩ {p | ∀ x y, p (J x y) = max (p x) (p y)} := by
    ext p
    exact ⟨fun q => ⟨⟨⟨⟨q.unit,q.positive⟩,fun _ _ => q.order⟩,q.times⟩,q.either⟩,
      fun ⟨⟨⟨⟨l,g⟩,d⟩,t⟩,f⟩ => ⟨l,g,fun {x y} => d x y,t,f⟩⟩
  rw [h]
  refine ((((isClosed_eq (ev u) continuous_const).inter
    (closed_all _ fun x => isClosed_le continuous_const (ev x))).inter
      (closed_all _ fun x => closed_all _ fun y => ?_)).inter
        (closed_all _ fun x => closed_all _ fun y =>
          isClosed_eq (ev _) ((ev x).add (ev y)))).inter
        (closed_all _ fun x => closed_all _ fun y =>
          isClosed_eq (ev _) ((ev x).max (ev y)))
  by_cases k : r x y
  · simpa only [k,true_implies] using isClosed_le (ev x) (ev y)
  simp [k]

set_option maxHeartbeats 4000000 in
theorem compact_spectrum (J : A → A → A) (e : UnitRules r u) :
    IsCompact (spectrum J r u) := by
  choose b hb using e.cap
  have h := isCompact_univ_pi (fun x => isCompact_Icc (a:=(0:ℝ)) (b:=(b x:ℝ)))
  refine h.of_isClosed_subset (closed_spectrum ..) ?_
  intro p hp
  change RealRule J r u p at hp
  exact Set.mem_pi.mpr (fun x _ => ⟨hp.positive x,hp.cap (hb x)⟩)

end
end Arbiter
end

section
namespace Ledger.Menu
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R T : Type} {A B C D : Menu S} {x y : Tile S} {m n : ℕ}

def Compare (A B : Menu S) :=
  ∀ {R : Type} [Finite R] [Nonempty R] (f : S → R) (C D : Menu R),
    Sim (alt (send f A * C) D) (alt (send f B * C) D)

set_option maxHeartbeats 4000000 in
lemma Refines.compare (h : Refines A B) : Compare A B :=
  fun f C D => Sim.basic (((h.send f).mul (refl C)).alt (refl D))

set_option maxHeartbeats 4000000 in
lemma Compare.send (h : Compare A B) (f : S → R) :
    Compare (Menu.send f A) (Menu.send f B) := by
  intro T _ _ g C D
  rw [send_send,send_send]
  exact h _ C D

set_option maxHeartbeats 4000000 in
lemma Compare.sim [Finite S] [Nonempty S] (h : Compare A B) : Sim A B := by
  have k := h id 1 A
  have t := h id 1 B
  simp only [send_id,mul_one,alt_alt] at k t
  rw [alt_comm] at t
  exact k.trans t

set_option maxHeartbeats 4000000 in
lemma Compare.trans (h : Compare A B) (k : Compare B C) : Compare A C :=
  fun f X Y => (h f X Y).trans (k f X Y)

set_option maxHeartbeats 4000000 in
lemma Compare.put (h : Compare A B) (C : Menu S) : Compare (A*C) (B*C) := by
  intro R _ _ f X Y
  rw [map_mul,map_mul,mul_assoc,mul_assoc]
  exact h _ _ _

set_option maxHeartbeats 4000000 in
lemma Compare.plus (h : Compare A B) (C : Menu S) :
    Compare (alt A C) (alt B C) := by
  intro R _ _ f X Y
  rw [send_alt,send_alt,alt_mul,alt_mul,alt_assoc,alt_assoc]
  exact h _ _ _

set_option maxHeartbeats 4000000 in
lemma compare_alt : Compare (alt A B) C ↔ Compare A C ∧ Compare B C := by
  constructor
  · exact fun h => ⟨Compare.trans (Refines.compare (Refines.incl (A:=A) (B:=alt A B) Finset.subset_union_left)) h,
      Compare.trans (Refines.compare (Refines.incl (A:=B) (B:=alt A B) Finset.subset_union_right)) h⟩
  rintro ⟨h,k⟩
  refine Compare.trans (h.plus B) ?_
  rw [alt_comm]
  intro R _ _ f U V
  simpa only [alt_alt] using k.plus C f U V

set_option maxHeartbeats 4000000 in
lemma rules : Arbiter.Rules alt (Compare (S:=S)) where
  same X := (Refines.refl X).compare
  pass := Compare.trans
  put Z h := h.put Z
  cases X Y Z W := by rw [alt_mul,compare_alt]

set_option maxHeartbeats 4000000 in
lemma compare_one (A : Menu S) : Compare 1 A := by
  apply Refines.compare
  intro x hx
  rw [mem_one.mp hx]
  exact Gives.minimum _

end
end Ledger.Menu
end

section
namespace Ledger.Menu
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R T : Type} {A B C D : Menu S} {x y : Tile S} {m n : ℕ}

variable [Finite S] [Nonempty S]

def base (S : Type) [Finite S] : Menu S := just (Tile.diag (id : S → S) (Fin 2))

set_option maxHeartbeats 4000000 in
lemma compare_cap (A : Menu S) : ∃ n : ℕ, Compare A (base S ^ n) := by
  let M := A.val.sup (fun x => Nat.card x.read.X)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt M (by decide : 1 < (2:ℕ))
  refine ⟨n, Refines.compare ?_⟩
  intro x hx
  rw [base, ← map_pow, gives_just,Tile.diag_power]
  have e := Tile.below_diag (u:=id) x.read (fun s _ => ⟨s,rfl⟩)
  rw [Tile.make_read] at e
  refine le_trans e (Tile.diag_label_le _ ?_)
  rw [Nat.card_fun,Nat.card_fin,Nat.card_fin]
  exact le_trans (Finset.le_sup (f:=fun x : Tile S => Nat.card x.read.X) hx) hn.le

set_option maxHeartbeats 4000000 in
lemma units : Arbiter.UnitRules Compare (base S) := ⟨compare_one,compare_cap⟩

abbrev Price (p : Menu S → ℝ) := Arbiter.RealRule alt Compare (base S) p

end
end Ledger.Menu
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R X Y I J : Type} {P : Board S X} {Q : Board S Y}
    {f : X → ℚ} {g : Y → ℚ} {A B C D : Menu S} {x y : Tile S} {r s : ℝ}

def Built (A : Menu S) (P : Board S X) (f : X → ℚ) : Prop :=
  ∃ U : Pack S, Tile.make U ∈ A.val ∧ U.B.Res U.rat P f

def Expansion (A : Menu S) (P : Board S X) (f : X → ℚ) (r : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → X → ℚ),
    (Fintype.card I:ℝ) ≤ r ∧ (∀ i, Built A P (v i)) ∧ f = ∑ i, v i

namespace Built

set_option maxHeartbeats 4000000 in
lemma pack {U : Pack S} : Built A U.B U.rat ↔ Menu.Gives A (Tile.make U) := by
  constructor
  · rintro ⟨V,k,h⟩
    exact ⟨Tile.make V,k,h⟩
  rintro ⟨y,k,h⟩
  refine ⟨y.read,by simpa using k,?_⟩
  change Tile.make U ≤ Tile.make y.read
  simpa using h

set_option maxHeartbeats 4000000 in
lemma post [Finite X] (h : Built A P f) (k : P.Res f Q g) : Built A Q g := by
  obtain ⟨U,u,w⟩ := h
  exact ⟨U,u,w.trans k⟩

set_option maxHeartbeats 4000000 in
lemma mul (h : Built A P f) (k : Built B Q g) :
    Built (A*B) (P.prod Q) (tmul f g) := by
  obtain ⟨U,u,w⟩ := h
  obtain ⟨V,v,z⟩ := k
  exact ⟨U.pair V,Menu.mem_mul.mpr ⟨_,u,_,v,rfl⟩,by rw [Pack.rat_pair];exact w.tmul z⟩

set_option maxHeartbeats 4000000 in
lemma up (h : Built A P f) (k : Menu.Refines A B) : Built B P f := by
  obtain ⟨U,u,w⟩ := h
  exact (pack.mpr (k _ u)).post w

set_option maxHeartbeats 4000000 in
lemma send (h : Built A P f) (φ : S → R) : Built (Menu.send φ A) (P.map φ) f := by
  obtain ⟨U,u,w⟩ := h
  exact ⟨U.send φ,Finset.mem_image.mpr ⟨_,u,rfl⟩,w.forward φ⟩

set_option maxHeartbeats 4000000 in
lemma pure (A : Menu S) (h : P.Pure f) : Built A P f := by
  have k := (pack (U:=Pack.idle S)).mpr (Menu.Gives.minimum A)
  have l := Board.res_pull_mul (B:=(Pack.idle S).B) (Pack.idle S).rat
    (f:=fun _ : X => ()) (fun _ _ _ _ => trivial) h
  have e : f = fun a => (Pack.idle S).rat () * f a := by
    ext a
    change f a = ((1:ℤ):ℚ) * _
    simp
  apply k.post
  rw [e]
  exact l

set_option maxHeartbeats 4000000 in
lemma scale [Finite X] (h : Built A P f) (c : ℚ) :
    Built A P (fun i => c * f i) := by
  have k := Board.res_pull_mul f (f:=id) (B:=P) (fun _ _ _ h => h) (P.pure_const c)
  simpa only [id,mul_comm _ c] using h.post k

set_option maxHeartbeats 4000000 in
lemma zero (A : Menu S) (P : Board S X) : Built A P 0 := pure _ (P.pure_const 0)

end Built

end
end Ledger
end

section
namespace Ledger.Expansion
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R X Y I J : Type} {P : Board S X} {Q : Board S Y}
    {f : X → ℚ} {g : Y → ℚ} {A B C D : Menu S} {x y : Tile S} {r s : ℝ}

set_option maxHeartbeats 4000000 in
lemma single (h : Built A P f) (hr : 1 ≤ r) :
    Expansion A P f r := ⟨Unit,inferInstance,fun _ => f,by simpa using hr,fun _ => h,by simp⟩

set_option maxHeartbeats 4000000 in
lemma bigger (h : Expansion A P f r) (hr : r ≤ s) : Expansion A P f s := by
  obtain ⟨I,H,v,hv,b,e⟩ := h
  exact ⟨I,H,v,hv.trans hr,b,e⟩

set_option maxHeartbeats 4000000 in
lemma up (h : Expansion A P f r) (k : Menu.Refines A B) : Expansion B P f r := by
  obtain ⟨I,H,v,hv,b,e⟩ := h
  exact ⟨I,H,v,hv,fun i => (b i).up k,e⟩

set_option maxHeartbeats 4000000 in
lemma send (h : Expansion A P f r) (φ : S → R) :
    Expansion (Menu.send φ A) (P.map φ) f r := by
  obtain ⟨I,H,v,hv,b,e⟩ := h
  exact ⟨I,H,v,hv,fun i => (b i).send φ,e⟩

set_option maxHeartbeats 4000000 in
lemma post [Finite X] (h : Expansion A P f r) (k : P.Res f Q g) :
    Expansion A Q g r := by
  let := Fintype.ofFinite X
  obtain ⟨I,H,v,hv,b,rfl⟩ := h
  obtain ⟨q,hq,eq⟩ := (Board.res_iff ..).mp k
  refine ⟨I,H,fun i y => ∑ x, v i x * q (x,y),hv,
    fun i => (b i).post ((Board.res_iff ..).mpr ⟨q,hq,fun _ => rfl⟩),?_⟩
  ext y
  simp only [eq,Finset.sum_apply,Finset.sum_mul]
  rw [Finset.sum_comm]

set_option maxHeartbeats 4000000 in
lemma mul (h : Expansion A P f r) (k : Expansion B Q g s) :
    Expansion (A*B) (P.prod Q) (tmul f g) (r*s) := by
  obtain ⟨I,H,v,hv,b,rfl⟩ := h
  obtain ⟨J,G,w,hw,c,rfl⟩ := k
  refine ⟨I × J,inferInstance,fun i => tmul (v i.1) (w i.2),?_,fun i => (b _).mul (c _),?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul hv hw (by positivity) ((by positivity : (0:ℝ) ≤ Fintype.card I).trans hv)
  ext p
  simp only [Finset.sum_apply,tmul_apply,Fintype.sum_prod_type,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]

set_option maxHeartbeats 4000000 in
lemma diag [Finite J] [Nonempty J] [Finite X] [Nonempty X] (u : J → S) (A : Menu S) :
    Expansion A (Board.shared u X) (shared J X ℚ) (Nat.card X) := by
  let := Fintype.ofFinite X
  refine ⟨X,inferInstance,fun i w => if w = (fun _ => i) then 1 else 0,?_,
    fun _ => Built.pure _ (Board.Pure.one _),shared_decomp⟩
  rw [Nat.card_eq_fintype_card]

end
end Ledger.Expansion
end

section
namespace Ledger.Menu
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R X Y I J : Type} {P : Board S X} {Q : Board S Y}
    {f : X → ℚ} {g : Y → ℚ} {A B C D : Menu S} {x y : Tile S} {r s : ℝ}

def Pieces (A B : Menu S) (r : ℝ) :=
  ∀ U : Pack S, Tile.make U ∈ A.val → Expansion B U.B U.rat r

namespace Pieces

set_option maxHeartbeats 4000000 in
lemma get {U : Pack S} (h : Pieces A B r) (k : Gives A (Tile.make U)) :
    Expansion B U.B U.rat r := by
  obtain ⟨y,ky,hy⟩ := k
  have e : U.Takes y.read := Tile.make_le.mp (by simpa using hy)
  exact (h y.read (by simpa using ky)).post e

set_option maxHeartbeats 4000000 in
lemma choice {U : Pack S} (h : Expansion B U.B U.rat r) :
    Pieces (just (Tile.make U)) B r := by
  intro V hv
  have k := Finset.mem_singleton.mp hv
  exact h.post (Tile.make_le.mp (le_of_eq k))

set_option maxHeartbeats 4000000 in
lemma basic (h : Refines A B) (hr : 1 ≤ r) : Pieces A B r :=
  fun _ k => Expansion.single (Built.pack.mpr (h _ k)) hr

set_option maxHeartbeats 4000000 in
lemma id (A : Menu S) : Pieces A A 1 := basic (Refines.refl A) le_rfl

set_option maxHeartbeats 4000000 in
lemma up (h : Pieces A B r) (k : Refines B C) : Pieces A C r :=
  fun _ g => (h _ g).up k

set_option maxHeartbeats 4000000 in
lemma bigger (h : Pieces A B r) (hr : r ≤ s) : Pieces A B s :=
  fun _ g => (h _ g).bigger hr

set_option maxHeartbeats 4000000 in
lemma send (h : Pieces A B r) (φ : S → R) :
    Pieces (Menu.send φ A) (Menu.send φ B) r := by
  intro W hw
  obtain ⟨z,hz,he⟩ := Finset.mem_image.mp hw
  have e : W.Takes (z.read.send φ) := Tile.make_le.mp (by
    change Tile.make W ≤ Tile.send φ (Tile.make z.read)
    rw [Tile.make_read,he])
  exact ((h z.read (by simpa using hz)).send φ).post e

set_option maxHeartbeats 4000000 in
lemma mul (h : Pieces A B r) (k : Pieces C D s) :
    Pieces (A*C) (B*D) (r*s) := by
  intro W hw
  obtain ⟨u,hu,v,hv,e⟩ := mem_mul.mp hw
  have a := (h u.read (by simpa using hu)).mul (k v.read (by simpa using hv))
  have t : W.Takes (u.read.pair v.read) := Tile.make_le.mp (by
    rw [Tile.make_pair,Tile.make_read,Tile.make_read,e])
  unfold Pack.Takes at t
  rw [Pack.rat_pair] at t
  exact a.post t

set_option maxHeartbeats 4000000 in
lemma power (h : Pieces A B r) (n : ℕ) : Pieces (A^n) (B^n) (r^n) := by
  induction n with
  | zero => simpa only [pow_zero] using id (1 : Menu S)
  | succ n ih => simpa only [pow_succ] using ih.mul h

set_option maxHeartbeats 4000000 in
lemma alt (h : Pieces A C r) (k : Pieces B C r) : Pieces (Menu.alt A B) C r :=
  fun U hx => (Finset.mem_union.mp hx).elim (h U) (k U)

set_option maxHeartbeats 4000000 in
lemma diag [Finite J] [Nonempty J] [Finite X] [Nonempty X] (u : J → S) :
    Pieces (just (Tile.diag u X)) 1 (Nat.card X) := by
  apply choice (U:=Pack.diag u X)
  rw [Pack.diag_rat]
  exact Expansion.diag u _

end Pieces

end
end Ledger.Menu
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

set_option maxHeartbeats 4000000 in
lemma Valid.gather {I : Type} [Fintype I] {F : I → Finset (ℕ × Tile S)}
    (h : ∀ i, Valid (F i) A) : ∃ D, Valid D A ∧ ∀ i, F i ⊆ D := by
  refine ⟨Finset.univ.biUnion F,fun d k => ?_,fun i d k =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,k⟩⟩
  obtain ⟨i,_,g⟩ := Finset.mem_biUnion.mp k
  exact h i _ g

set_option maxHeartbeats 4000000 in
lemma Built.issue {w : X → ℚ} (h : Built (A^n) P w) (hn : 0 < n) :
    ∃ D, Valid D A ∧ ∃ (c : ℝ) (v : X → ℤ),
      |c| ≤ 1 ∧ Outputs D n P v ∧ ∀ i, (w i:ℝ) = c * (v i:ℝ) := by
  obtain ⟨m,v,hv,hc⟩ := clearable w
  have he (i : X) : (w i:ℝ) = (m:ℝ)⁻¹ * (v i:ℝ) := by
    have k := congrArg (fun q : ℚ => (q:ℝ)) (hc i)
    simp only [Rat.cast_intCast,Rat.cast_mul,Rat.cast_natCast] at k
    rw [k,inv_mul_cancel_left₀ (by positivity : (m:ℝ) ≠ 0)]
  have hl : |(m:ℝ)⁻¹| ≤ 1 := by
    rw [abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hv)
  by_cases z : v = 0
  · exact ⟨∅,fun d k => (Finset.notMem_empty d k).elim,(m:ℝ)⁻¹,v,hl,
      by rw [z];exact Outputs.zero ∅ n P,he⟩
  let U : Pack S := ⟨X,P,v,z⟩
  have kg : Built (A^n) U.B U.rat := by
    have e : U.rat = fun i => (m:ℚ) * w i := funext hc
    rw [e]
    exact h.scale _
  let d := (n,Tile.make U)
  refine ⟨{d},?_,(m:ℝ)⁻¹,v,hl,fun _ => Word.take (Finset.mem_singleton.mpr rfl),he⟩
  intro t ht
  rw [Finset.mem_singleton.mp ht]
  exact ⟨hn,Built.pack.mp kg⟩

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

def Combo (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) (f : X → ℤ) (r : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (u : I → ℝ) (v : I → X → ℤ),
    (Fintype.card I:ℝ) ≤ r ∧ (∀ i, |u i| ≤ 1) ∧ (∀ i, Outputs D n P (v i)) ∧
    ∀ j, (f j:ℝ) = ∑ i, u i * (v i j:ℝ)

namespace Combo

set_option maxHeartbeats 4000000 in
lemma unit (h : Outputs D n P f) (hr : 1 ≤ r) : Combo D n P f r :=
  ⟨Unit,inferInstance,fun _ => 1,fun _ => f,by simpa using hr,
    fun _ => by simp,fun _ => h,by simp⟩

set_option maxHeartbeats 4000000 in
lemma zero (P : Board S X) (D : Finset (ℕ × Tile S)) (n : ℕ) (hr : 0 ≤ r) :
    Combo D n P 0 r :=
  ⟨Empty,inferInstance,fun _ => 0,fun _ => 0,by simpa using hr,by simp,by simp,by simp⟩

set_option maxHeartbeats 4000000 in
lemma weaken (h : Combo D n P f r) (hd : D ⊆ E) (hr : r ≤ s) :
    Combo E n P f s := by
  obtain ⟨I,F,u,v,hv,hu,q,e⟩ := h
  exact ⟨I,F,u,v,hv.trans hr,hu,fun i => (q i).mono hd,e⟩

set_option maxHeartbeats 4000000 in
lemma same {U V : Pack S} (h : Combo D n V.B V.x r)
    (e : Tile.make U = Tile.make V) : Combo D n U.B U.x r := by
  obtain ⟨p,k,l⟩ := Tile.make_eq.mp e
  obtain ⟨I,F,u,v,hv,hu,q,w⟩ := h
  exact ⟨I,F,u,fun i => v i ∘ p,hv,hu,fun i => (q i).back k (fun _ => rfl),
    fun j => by rw [l];exact w (p j)⟩

set_option maxHeartbeats 4000000 in
lemma join (h : Combo D n P f r) (k : Combo D m Q g s) :
    Combo D (n+m) (P.prod Q) (tmul f g) (r*s) := by
  obtain ⟨I,F,u,v,hv,hu,q,w⟩ := h
  obtain ⟨J,G,t,z,hz,ht,p,e⟩ := k
  refine ⟨I × J,inferInstance,fun i => u i.1*t i.2,fun i => tmul (v i.1) (z i.2),
    ?_,fun i => ?_,fun i => (q _).join (p _),fun j => ?_⟩
  · rw [Fintype.card_prod,Nat.cast_mul]
    exact mul_le_mul hv hz (by positivity) ((by positivity : (0:ℝ) ≤ Fintype.card I).trans hv)
  · rw [abs_mul]
    exact (mul_le_mul (hu _) (ht _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simp only [tmul_apply,Int.cast_mul,w,e,Fintype.sum_prod_type]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Combo

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

def Pack.Small (U : Pack S) (n : ℕ) := ∀ i, |(U.x i:ℝ)| ≤ box n

set_option maxHeartbeats 4000000 in
lemma Pack.Small.mono {U : Pack S} (h : U.Small a) (k : a ≤ b) : U.Small b :=
  fun i => (h i).trans (Dyad.mono k)

set_option maxHeartbeats 4000000 in
lemma Pack.Small.same {U V : Pack S} (h : U.Small a) (k : Tile.make V = Tile.make U) :
    V.Small a := by
  obtain ⟨e,_,he⟩ := Tile.make_eq.mp k
  intro i
  rw [he]
  exact h _

set_option maxHeartbeats 4000000 in
lemma Pack.Small.pair {U V : Pack S} (h : U.Small a) (k : V.Small b) :
    (U.pair V).Small (a+b) := by
  intro i
  change |((U.x i.1*V.x i.2:ℤ):ℝ)| ≤ _
  rw [Int.cast_mul,abs_mul,add]
  exact mul_le_mul (h _) (k _) (abs_nonneg _) (pos _).le

set_option maxHeartbeats 4000000 in
lemma Pack.bounded (U : Pack S) : ∃ a : ℕ, U.Small a := by
  let := Fintype.ofFinite U.X
  choose k hk using fun i => unbounded |(U.x i:ℝ)|
  exact ⟨Finset.univ.sup k,fun i => (hk i).trans (Dyad.mono (Finset.le_sup (f:=k)
    (Finset.mem_univ i)))⟩

set_option maxHeartbeats 4000000 in
lemma Valid.bound (hd : Valid D A) :
    ∃ C : ℕ, ∀ {n x}, Word D n x → x.read.Small (C*n) := by
  choose k hk using fun x : Tile S => x.read.bounded
  let C := D.sup (fun d => k d.2)
  refine ⟨C,fun {n x} h => ?_⟩
  induction h with
  | nil =>
    have u : (Pack.idle S).Small (C*0) := by
      intro i
      change |((1:ℤ):ℝ)| ≤ _
      simp
    exact u.same (Tile.make_read _)
  | @step m n x y _ l ih =>
    have hy : k y ≤ C := Finset.le_sup (f:=fun d => k d.2) l
    rw [Nat.mul_add]
    exact (ih.pair ((hk y).mono (hy.trans (Nat.le_mul_of_pos_right _ (hd _ l).1)))).same
      (by simp)

set_option maxHeartbeats 4000000 in
lemma Valid.output_bound (hd : Valid D A) :
    ∃ C : ℕ, ∀ {n : ℕ} {X : Type} [Finite X] {P : Board S X} {f : X → ℤ},
      Outputs D n P f → ∀ j, |(f j:ℝ)| ≤ box (C*n) := by
  obtain ⟨C,h⟩ := hd.bound
  refine ⟨C,?_⟩
  intro n X _ P f q j
  by_cases e : f = 0
  · simpa [e] using (pos (C*n)).le
  let U : Pack S := ⟨X,P,f,e⟩
  exact ((h (q e)).same (V:=U) (Tile.make_read _).symm) j

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

set_option maxHeartbeats 4000000 in
lemma Approx.from_real {I : Type} [Fintype I] {u : I → ℝ} {v : I → X → ℤ}
    {k l : ℕ} (hi : (Fintype.card I : ℝ) ≤ r) (hr : r ≤ box k)
    (hu : ∀ i, |u i| ≤ box b) (hv : ∀ i, Outputs D n P (v i))
    (hw : ∀ i j, |(v i j : ℝ)| ≤ box l)
    (he : ∀ j, Close (a+1) (f j) (∑ i, u i * (v i j:ℝ))) :
    Approx D n P f a (a+1+k+l+b+1) r := by
  choose t ht hd using fun i => Dyad.round _ (a+1+k+l) (hu i)
  refine ⟨I,inferInstance,t,v,hi,ht,hv,fun j =>
    merge le_rfl (he j) (sum_bound (hi.trans hr) ?_)⟩
  intro i
  refine ⟨0,?_⟩
  rw [Int.cast_zero,mul_zero,sub_zero,← sub_mul,abs_mul]
  apply (mul_le_mul (hd i) (hw i j) (abs_nonneg _) (inv_pos.mpr (pos _)).le).trans
  rw [add (a+1+k) l,mul_inv_rev,mul_right_comm,inv_mul_cancel₀ (pos l).ne',one_mul]

set_option maxHeartbeats 4000000 in
lemma Combo.approx {k l : ℕ} (h : Combo D n P f r) (a : ℕ) (hr : r ≤ box k)
    (hl : ∀ y : X → ℤ, Outputs D n P y → ∀ j, |(y j:ℝ)| ≤ box l) :
    Approx D n P f a (a+1+k+l+1) r := by
  obtain ⟨I,F,u,v,hi,hu,hv,he⟩ := h
  exact Approx.from_real (u:=u) (b:=0) hi hr (fun i => by simpa using hu i)
    hv (fun i => hl _ (hv i)) (fun j => zero_of_equal _ (he j))

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

set_option maxHeartbeats 4000000 in
lemma Expansion.issue {U : Pack S} (h : Expansion (A^n) U.B U.rat r) (hn : 0 < n) :
    ∃ D, Valid D A ∧ Combo D n U.B U.x r := by
  obtain ⟨I,F,w,hi,hw,he⟩ := h
  choose G hG c v hc hv hk using fun i => (hw i).issue hn
  obtain ⟨D,hD,t⟩ := Valid.gather hG
  refine ⟨D,hD,I,F,c,v,hi,hc,fun i => (hv i).mono (t i),fun j => ?_⟩
  have k := congrArg (fun f : U.X → ℚ => (f j : ℝ)) he
  simp only [Pack.rat,Function.comp_apply,Rat.cast_intCast,Finset.sum_apply,Rat.cast_sum,hk] at k
  exact k

set_option maxHeartbeats 4000000 in
lemma Combo.all (h : ∀ d ∈ D, Combo E (m*d.1) d.2.read.B d.2.read.x (r^d.1))
    {U : Pack S} (k : Word D n (Tile.make U)) :
    Combo E (m*n) U.B U.x (r^n) := by
  generalize he : Tile.make U = x at k
  induction k generalizing U with
  | nil =>
    rw [Nat.mul_zero,pow_zero]
    exact (Combo.unit (Outputs.identity E) le_rfl).same he
  | @step i j x y _ ht ih =>
    have a := ih (U:=x.read) (Tile.make_read _)
    have b := h _ ht
    rw [Nat.mul_add,pow_add]
    exact (a.join b).same (V:=x.read.pair y.read) (by simp [he])

set_option maxHeartbeats 4000000 in
lemma Valid.unite {I : Type*} [Fintype I] {F : I → Finset (ℕ × Tile S)}
    (h : ∀ i, Valid (F i) A) : ∃ D, Valid D A ∧ ∀ i, F i ⊆ D := by
  refine ⟨Finset.univ.biUnion F,fun d k => ?_,fun i d k =>
    Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,k⟩⟩
  obtain ⟨i,_,g⟩ := Finset.mem_biUnion.mp k
  exact h i _ g

set_option maxHeartbeats 4000000 in
lemma Combo.translate (hd : Valid D A) (k : Menu.Pieces A (B^m) r) (hm : 0 < m) :
    ∃ E, Valid E B ∧ ∀ {n : ℕ} {U : Pack S},
      Word D n (Tile.make U) → Combo E (m*n) U.B U.x (r^n) := by
  have h (d : ↥D) : Expansion (B^(m*d.val.1)) d.val.2.read.B d.val.2.read.rat (r^d.val.1) := by
    rw [pow_mul]
    exact (k.power _).get (by simpa using (hd _ d.property).2)
  choose G hG g using fun d => (h d).issue (Nat.mul_pos hm (hd _ d.property).1)
  obtain ⟨E,hE,e⟩ := Valid.unite hG
  exact ⟨E,hE,fun {_ _} => Combo.all (fun d l => (g ⟨d,l⟩).weaken (e _) le_rfl)⟩

set_option maxHeartbeats 4000000 in
lemma Combo.given (hd : Valid D A) (k : Menu.Pieces A (B^m) r) (hm : 0 < m) (hr : 0 ≤ r) :
    ∃ E, Valid E B ∧ ∀ {n : ℕ} {X : Type} [Finite X] {P : Board S X} {f : X → ℤ},
      Outputs D n P f → Combo E (m*n) P f (r^n) := by
  obtain ⟨E,hE,g⟩ := Combo.translate hd k hm
  refine ⟨E,hE,?_⟩
  intro n X _ P f hf
  by_cases t : f = 0
  · rw [t]
    exact Combo.zero P E _ (by positivity)
  exact g (U:=⟨X,P,f,t⟩) (hf t)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

set_option maxHeartbeats 4000000 in
lemma Menu.Pieces.coordinates (A B : Menu S) : ∃ k : ℕ, Pieces A B (box k) := by
  let t (x : Tile S) := Nat.card x.read.X
  obtain ⟨k,hk⟩ := unbounded ↑(A.val.sup t)
  refine ⟨k,fun U h => ?_⟩
  let W := (Tile.make U).read
  have e : U.Rename W := Tile.make_eq.mp (Tile.make_read _).symm
  let := Fintype.ofFinite W.X
  have l : (Fintype.card W.X:ℝ) ≤ box k := by
    apply le_trans _ hk
    exact_mod_cast (show Fintype.card W.X ≤ A.val.sup t from by
      rw [← Nat.card_eq_fintype_card]
      exact Finset.le_sup (f:=t) h)
  apply Expansion.post (P:=W.B) (f:=W.rat) _ e.take
  refine ⟨W.X,inferInstance,fun i j => W.rat i * if j = i then 1 else 0,l,
    fun i => Built.pure B ((W.B.pure_const _).mul (Board.Pure.one _)),?_⟩
  ext j
  simp

set_option maxHeartbeats 4000000 in
lemma Valid.spare (hd : Valid D A) (B : Menu S) :
    ∃ E, Valid E B ∧ ∃ k : ℕ, ∀ {n : ℕ} {X : Type} [Finite X]
      {P : Board S X} {f : X → ℤ}, Outputs D n P f → Combo E n P f (box (k*n)) := by
  obtain ⟨k,hk⟩ := Menu.Pieces.coordinates A B
  have t : Menu.Pieces A (B^1) (box k) := by simpa only [pow_one] using hk
  obtain ⟨E,hE,w⟩ := Combo.given hd t (by decide) (pos k).le
  refine ⟨E,hE,k,?_⟩
  intro n X _ P f q
  rw [Dyad.mul]
  simpa only [one_mul] using w q

set_option maxHeartbeats 4000000 in
lemma Valid.full (hd : Valid D A) (p : Menu.Pieces A (B^m) r) (hm : 0 < m) (hr : 0 ≤ r)
    (hh : Valid E B) :
    ∃ F, Valid F B ∧ E ⊆ F ∧ ∀ {n : ℕ} {X : Type} [Finite X] {P : Board S X} {f : X → ℤ},
      Outputs D n P f → Combo F (m*n) P f (r^n) := by
  obtain ⟨G,hG,w⟩ := Combo.given hd p hm hr
  exact ⟨E ∪ G,hh.union hG,Finset.subset_union_left,
    fun {_ _ _ _ _} q => (w q).weaken Finset.subset_union_right le_rfl⟩

end
end Ledger
end

section
namespace Ledger.Approx
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

set_option maxHeartbeats 4000000 in
lemma attach {k l : ℕ} (q : Approx D n P f (a+1+c) b r)
    (hg : ∀ j, |(g j:ℝ)| ≤ box c) (hs : 0 ≤ s) (hr : r*s ≤ box k)
    (t : ∀ y : X → ℤ, Outputs D n P y → Combo E m (P.prod Q) (tmul y g) s)
    (hl : ∀ y, Outputs E m (P.prod Q) y → ∀ j, |(y j:ℝ)| ≤ box l) :
    Approx E m (P.prod Q) (tmul f g) a (a+1+k+l+b+1) (r*s) := by
  obtain ⟨I,F,u,x,hi,hu,hx,hw⟩ := q
  have w := fun i => t (x i) (hx i)
  unfold Combo at w
  choose J G v y hj hv hy hz using w
  let : ∀ i, Fintype (J i) := G
  refine from_real (I:=Σ i, J i) (u:=fun p => u p.1 * v p.1 p.2)
    (v:=fun p => y p.1 p.2) ?_ hr (fun p => ?_) (fun p => hy p.1 p.2)
      (fun p => hl _ (hy p.1 p.2)) (fun j => ?_)
  · rw [Fintype.card_sigma,Nat.cast_sum]
    calc
      _ ≤ ∑ _ : I, s := Finset.sum_le_sum (fun i _ => hj i)
      _ = (Fintype.card I:ℝ)*s := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hi hs
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hv _ _)).trans (hu _).1
  have h : Short c (g j.2:ℝ) := ⟨hg _,2^c*g j.2,by simp [box]⟩
  have he := (hw j.1).scale h
  rw [Fintype.sum_sigma]
  simp only [mul_assoc,← Finset.mul_sum,← hz]
  simp only [tmul_apply,Int.cast_mul]
  rw [mul_comm (f j.1:ℝ)]
  convert he using 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

end
end Ledger.Approx
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

open Filter
variable {ε δ : ℝ}

def Batches (D : Finset (ℕ × Tile S)) (B : Menu S) (ε : ℝ) (a : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ E, Valid E B ∧ ∃ b : ℕ, ∀ᶠ i : ℕ in atTop,
    ∀ {x : Tile S}, Word D i x → ∀ U : Pack S, Tile.make U = x^m →
      Approx E (m*i) U.B U.x (a*(m*i)) (b*i) (exp (ε*↑(m*i)))

set_option maxHeartbeats 4000000 in
lemma rate_bound (ε : ℝ) : ∃ k : ℕ, ∀ n : ℕ, exp (ε*n) ≤ box (k*n) := by
  obtain ⟨k,hk⟩ := unbounded (exp ε)
  refine ⟨k,fun n => ?_⟩
  rw [mul_comm,Real.exp_nat_mul,Dyad.mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le hk _

set_option maxHeartbeats 4000000 in
lemma rate_tail (he : 0 < ε) (k L : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l j : ℕ, l ≤ n → j ≤ L →
      exp (ε/2*l) * box (k*j) ≤ exp (ε*n) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (log 2*↑(k*L)/(ε/2))
  have h := (div_lt_iff₀ (half_pos he)).mp hN
  filter_upwards [eventually_ge_atTop N] with n hn l j hl hj
  apply le_trans (mul_le_mul_of_nonneg_left (mono (Nat.mul_le_mul_left k hj)) (Real.exp_pos _).le)
  rw [← expo,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (half_pos he).le
  have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (half_pos he).le
  linarith only [h,h₁,h₂]

set_option maxHeartbeats 4000000 in
lemma approx_tail {l : ℕ} (q : Approx D n P f (a+1+c) b r)
    (hd : D ⊆ E) (k : Combo E j Q g s) (hg : ∀ t, |(g t:ℝ)| ≤ box c)
    (hs : 0 ≤ s) (hr : r*s ≤ box i)
    (hl : ∀ y, Outputs E (n+j) (P.prod Q) y → ∀ t, |(y t:ℝ)| ≤ box l) :
    Approx E (n+j) (P.prod Q) (tmul f g) a (a+1+i+l+b+1) (r*s) := by
  refine q.attach hg hs hr (fun y h => ?_) hl
  simpa only [one_mul] using (Combo.unit (h.mono hd) le_rfl).join k

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

open Filter
variable {ε δ : ℝ}

set_option maxHeartbeats 4000000 in
theorem Sim.of_batches (h : ∀ D, Valid D A → ∀ ε : ℝ, 0 < ε → ∀ a, Batches D B ε a) :
    Sim A B := by
  intro D hd ε he a
  obtain ⟨m,hm,E,hE,b,hq⟩ := h D hd _ (half_pos he) (a+1)
  obtain ⟨G,hG,k,hg⟩ := hd.spare B
  let F := E ∪ G
  have hF : Valid F B := hE.union hG
  obtain ⟨l,hl⟩ := hF.output_bound
  obtain ⟨C,hC⟩ := hd.bound
  obtain ⟨K,hK⟩ := rate_bound ε
  obtain ⟨N,hN⟩ := eventually_atTop.1 hq
  obtain ⟨L,hL⟩ := Word.chunks D m hm
  refine ⟨F,hF,a+K+l+b+2,?_⟩
  filter_upwards [eventually_ge_atTop (m*N+(a+C)*L+L+2),rate_tail he k L]
    with n hn ht
  apply run_of_packs (Real.one_le_exp (by positivity))
  intro U hu
  obtain ⟨i,j,y,z,en,ex,p,q,hj⟩ := hL hu
  have hi : N ≤ i := by
    by_contra! ht
    have := Nat.mul_lt_mul_of_pos_left ht hm
    omega
  have r := hN i hi p (y^m).read (Tile.make_read _)
  have w : Combo F j z.read.B z.read.x (box (k*j)) := by
    have zq := (outputs_pack (U:=z.read)).mpr (by simpa using q : Word D j (Tile.make z.read))
    exact (hg zq).weaken Finset.subset_union_right le_rfl
  have hx : Tile.make U = Tile.make ((y^m).read.pair z.read) := by simp [ex]
  have hy : a*n+1+C*j ≤ (a+1)*(m*i) := by
    have h := Nat.mul_le_mul_left (a+C) hj
    rw [Nat.add_mul] at h
    rw [Nat.succ_mul,en,Nat.mul_add]
    omega
  have hr := r.weaken (Finset.Subset.refl E) hy le_rfl le_rfl
  have hz := ht (m*i) j (by omega) hj
  have hp := approx_tail hr (E:=F) Finset.subset_union_left w (hC q)
    (pos _).le (hz.trans (hK n)) (l:=l*n) (fun v hv => hl (P:=(y^m).read.B.prod z.read.B) (f:=v) (n:=n) (by rw [en];exact hv))
  rw [← en] at hp
  refine (hp.weaken (Finset.Subset.refl F) le_rfl ?_ hz).same hx
  have hl : i ≤ m*i := Nat.le_mul_of_pos_left i hm
  have hbi := Nat.mul_le_mul_left b (show i ≤ n by omega)
  simp only [Nat.add_mul]
  omega

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

open Filter
variable {ε δ : ℝ}

namespace Menu

def Raises (A B : Menu S) (m : ℕ) := ∀ x ∈ A.val, Gives B (x^m)

set_option maxHeartbeats 4000000 in
lemma Raises.basic (A : Menu S) (m : ℕ) : Raises A (A^m) m :=
  fun _ h => (Gives.of_mem h).pow _

set_option maxHeartbeats 4000000 in
lemma Raises.alt {C L : Menu S} (h : Raises A B m) (k : Raises C L m) :
    Raises (Menu.alt A C) (Menu.alt B L) m := by
  intro x hx
  exact gives_alt.mpr ((Finset.mem_union.mp hx).imp (h x) (k x))

set_option maxHeartbeats 4000000 in
lemma Raises.mul {C L : Menu S} (h : Raises A B m) (k : Raises C L m) :
    Raises (A*C) (B*L) m := by
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := mem_mul.mp hx
  rw [mul_pow]
  exact (h _ hy).mul (k _ hz)

set_option maxHeartbeats 4000000 in
lemma Raises.power (h : Raises A B m) (n : ℕ) : Raises (A^n) (B^n) m := by
  induction n with
  | zero =>
    intro x hx
    rw [pow_zero] at hx
    rw [mem_one.mp hx,one_pow]
    exact Gives.minimum _
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul h

set_option maxHeartbeats 4000000 in
lemma Raises.get (h : Raises A B m) (g : Gives A x) : Gives B (x^m) := by
  obtain ⟨y,k,l⟩ := g
  exact (h _ k).weaker (Tile.power_mono l m)

end Menu

def raised (D : Finset (ℕ × Tile S)) (m : ℕ) := D.image (fun d => (d.1,d.2^m))

set_option maxHeartbeats 4000000 in
lemma Valid.raised (hd : Valid D A) (h : Menu.Raises A B m) :
    Valid (Ledger.raised D m) B := by
  intro d hd'
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hd'
  exact ⟨(hd _ hv).1,(h.power _).get (hd _ hv).2⟩

set_option maxHeartbeats 4000000 in
lemma Word.raised (h : Word D n x) (m : ℕ) : Word (Ledger.raised D m) n (x^m) := by
  induction h with
  | nil => rw [one_pow];exact nil
  | @step i j x y _ t ih =>
    rw [mul_pow]
    exact ih.step (Finset.mem_image.mpr ⟨_,t,rfl⟩)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

open Filter
variable {ε δ : ℝ}

set_option maxHeartbeats 4000000 in
lemma Approx.convert_cost {U : Pack S} {k l : ℕ} (q : Approx D n U.B U.x (a+1) b r)
    (hs : 0 ≤ s) (hr : r*s ≤ box k)
    (t : ∀ y, Outputs D n U.B y → Combo E m U.B y s)
    (hl : ∀ {Y : Type} [Finite Y] {Q : Board S Y} {y}, Outputs E m Q y →
      ∀ j, |(y j:ℝ)| ≤ box l) :
    Approx E m U.B U.x a (a+1+k+l+b+1) (r*s) := by
  let V := Pack.idle S
  have h : V.Small 0 := by
    intro i
    change |((1:ℤ):ℝ)| ≤ box 0
    simp
  have p : ∀ y, Outputs D n U.B y → Combo E m (U.B.prod V.B) (tmul y V.x) s := by
    intro y hy
    simpa only [Nat.add_zero,mul_one] using
      (t _ hy).join (Combo.unit (Outputs.identity E) le_rfl)
  have a := Approx.attach (c:=0) (a:=a) q h hs hr p (fun _ hv => hl hv)
  exact a.same (V:=U.pair V) (Tile.make_eq.mpr U.pair_idle).symm

set_option maxHeartbeats 4000000 in
lemma rate_split (ε : ℝ) (m i : ℕ) :
    exp (ε/2*m*i) * exp (ε/2*m)^i = exp (ε*↑(m*i)) := by
  rw [← Real.exp_nat_mul,← Real.exp_add,Nat.cast_mul]
  congr 1
  ring

set_option maxHeartbeats 4000000 in
theorem Batches.of_pieces {C L : Menu S} (hd : Valid D A) (he : 0 < ε)
    (hm : 0 < m) (ha : Menu.Raises A C m) (h : Sim C L)
    (k : Menu.Pieces L (B^m) (exp (ε/2*m))) (a : ℕ) :
    Batches D B ε a := by
  obtain ⟨E,hE,b,hb⟩ := h _ (hd.raised ha) (ε/2*m) (by positivity) (a*m+1)
  obtain ⟨F,hF,hg⟩ := Combo.given hE k hm (Real.exp_pos _).le
  obtain ⟨l,hl⟩ := hF.output_bound
  obtain ⟨K,hK⟩ := rate_bound ε
  refine ⟨m,hm,F,hF,a*m+K*m+l*m+b+2,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1] with i hi hp x hx U hu
  have hw : Word (raised D m) i (Tile.make U) := hu.symm ▸ hx.raised m
  have u := hi _ U.B U.x (outputs_pack.mpr hw)
  have ho : a*(m*i)+1 ≤ (a*m+1)*i := by rw [Nat.succ_mul,← Nat.mul_assoc];omega
  have q := u.weaken (Finset.Subset.refl E) ho le_rfl le_rfl
  have ht := hK (m*i)
  rw [← rate_split] at ht
  have v := Approx.convert_cost (U:=U) q (by positivity) ht (fun _ g => hg g)
    (l:=l*(m*i)) (fun {_ _ _ _} => hl)
  rw [rate_split] at v
  refine v.weaken (Finset.Subset.refl F) le_rfl ?_ le_rfl
  simp only [Nat.add_mul,← Nat.mul_assoc]
  omega

end
end Ledger
end

section
namespace Ledger.Menu
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R : Type} {D E : Finset (ℕ × Tile S)} {A B : Menu S}
    {m n i j : ℕ} {x y z : Tile S}

open Dyad
variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ} {a b c d : ℕ} {r s : ℝ}

open Filter
variable {ε δ : ℝ}

set_option maxHeartbeats 4000000 in
lemma Pieces.context {r : ℝ} (h : Pieces A (B^m) r) (hr : 1 ≤ r)
    (f : S → R) (C L : Menu R) :
    Pieces (Menu.alt (Menu.send f A * C^m) (L^m)) ((Menu.alt (Menu.send f B * C) L)^m) r := by
  apply Pieces.alt
  · have t := (h.send f).mul (Pieces.id (C^m))
    rw [map_pow,mul_one,← mul_pow] at t
    exact t.up ((Refines.incl Finset.subset_union_left).pow _)
  exact Pieces.basic ((Refines.incl Finset.subset_union_right).pow m) hr

set_option maxHeartbeats 4000000 in
theorem compare_blocks
    (h : ∀ δ : ℝ, 0 < δ → ∃ (m : ℕ) (L : Menu S),
      0 < m ∧ Compare (A^m) L ∧ Pieces L (B^m) (exp (δ*m))) :
    Compare A B := by
  intro R _ _ f C L
  apply Sim.of_batches
  intro D hd ε he a
  obtain ⟨k,J,hk,t,g⟩ := h _ (half_pos he)
  have w := t f (C^k) (L^k)
  rw [map_pow] at w
  exact Batches.of_pieces hd he hk
    (((Raises.basic _ k).mul (Raises.basic _ k)).alt (Raises.basic _ k))
    w (g.context (Real.one_le_exp (by positivity)) f C L) a

set_option maxHeartbeats 4000000 in
theorem compare_expansions
    (h : ∀ δ : ℝ, 0 < δ → ∃ m : ℕ, 0 < m ∧ Pieces (A^m) (B^m) (exp (δ*m))) :
    Compare A B := by
  apply compare_blocks
  intro δ hδ
  obtain ⟨m,hm,w⟩ := h δ hδ
  exact ⟨m,_,hm,rules.same _,w⟩

variable [Finite S] [Nonempty S]
set_option maxHeartbeats 4000000 in
theorem compare_of_prices (h : ∀ p, Price p → p A ≤ p B) : Compare A B := by
  apply compare_blocks
  intro δ hδ
  obtain ⟨m,hm⟩ := exists_nat_gt (2 * log 2 / δ)
  have hp : 0 < m := by
    have ha := Real.log_pos (by norm_num : (1:ℝ) < 2)
    exact_mod_cast (lt_trans (by positivity) hm : (0:ℝ) < m)
  obtain ⟨L,k⟩ := Arbiter.release rules units h m
  let n := L+1
  refine ⟨m*n,_,Nat.mul_pos hp (Nat.succ_pos L),k n,?_⟩
  have t : Pieces (base S) 1 2 := by
    simpa only [base,Nat.card_fin,Nat.cast_ofNat] using
      (Pieces.diag (X:=Fin 2) (id : S → S))
  have u := (Pieces.id (B^(m*n))).mul (t.power (n+L))
  rw [one_pow,mul_one,one_mul] at u
  apply u.bigger
  change Dyad.box (n+L) ≤ _
  rw [← Dyad.expo,Nat.cast_add,Nat.cast_mul]
  apply Real.exp_le_exp.mpr
  have hl : (L:ℝ) ≤ n := by exact_mod_cast Nat.le_succ L
  nlinarith only [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hδ).mp hm).le (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left hl (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

end
end Ledger.Menu
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S X Y I J : Type} [Finite X] {P : Board S X} {f : X → ℤ}
    {v : I → X → ℤ} {A B : Menu S} {n : ℕ}

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma multi_live (h : ∀ i, v i ≠ 0) (t : Fin n → I) : multi v t ≠ 0 := by
  choose x hx using fun i => Function.ne_iff.mp (h i)
  have he : (∏ i, v (t i) (x (t i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hx (t i))
  exact fun hz => he (congrFun hz (fun i => x (t i)))

def Pack.letter (P : Board S X) (h : f ≠ 0) : Pack S := ⟨X,P,f,h⟩

def Pack.tensor (P : Board S X) (h : ∀ i, v i ≠ 0) (t : Fin n → I) : Pack S :=
  letter (P.pow n) (multi_live h t)

set_option maxHeartbeats 4000000 in
lemma Tile.tensor (P : Board S X) (h : ∀ i, v i ≠ 0) (t : Fin n → I) :
    make (Pack.tensor P h t) = ∏ i, make (Pack.letter P (h (t i))) := by
  induction n with
  | zero =>
    rw [Finset.univ_eq_empty,Finset.prod_empty]
    apply make_eq.mpr
    refine ⟨Equiv.ofUnique (Fin 0 → X) Unit,fun s x y => ?_,fun x => ?_⟩
    · exact ⟨fun _ => trivial,fun _ i => Fin.elim0 i⟩
    change multi v t x = 1
    simp [multi]
  | succ n ih =>
    rw [Fin.prod_univ_succ,← ih (fun i => t i.succ)]
    apply make_eq.mpr
    refine ⟨peel n X,fun s => peel_rel P s,fun x => ?_⟩
    change multi v t x = tmul (v (t 0)) (multi v (fun i : Fin n => t i.succ)) (peel n X x)
    exact Fin.prod_univ_succ (fun i => v (t i) (x i))

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma pow_live (h : f ≠ 0) (n : ℕ) : tpow f n ≠ 0 :=
  multi_live (v:=fun _ : Unit => f) (fun _ => h) (fun _ => ())

def Pack.block (P : Board S X) (h : f ≠ 0) (n : ℕ) : Pack S :=
  letter (P.pow n) (pow_live h n)

set_option maxHeartbeats 4000000 in
lemma Tile.block (P : Board S X) (h : f ≠ 0) (n : ℕ) :
    make (Pack.block P h n) = make (Pack.letter P h)^n := by
  have e := tensor (v:=fun _ : Unit => f) P (fun _ => h) (fun _ : Fin n => ())
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at e
  exact e

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S X Y I J : Type} [Finite X] {P : Board S X} {f : X → ℤ}
    {v : I → X → ℤ} {A B : Menu S} {n : ℕ}

def histogram (t : Fin n → I) (j : I) : Fin (n+1) :=
  ⟨(Finset.univ.filter (fun i => t i = j)).card, Nat.lt_succ_of_le
    ((Finset.card_filter_le ..).trans_eq (by simp))⟩

set_option maxHeartbeats 4000000 in
lemma word_product {M : Type*} [CommMonoid M] [Fintype I]
    (p : I → M) (t : Fin n → I) :
    ∏ i, p (t i) = ∏ j, p j ^ (histogram t j).val := by
  rw [← Finset.prod_fiberwise' Finset.univ t p]
  exact Finset.prod_congr rfl fun j _ => Finset.prod_const _

set_option maxHeartbeats 4000000 in
lemma same_histogram {M : Type*} [CommMonoid M] [Fintype I]
    (p : I → M) {t w : Fin n → I} (h : histogram t = histogram w) :
    ∏ i, p (t i) = ∏ i, p (w i) := by rw [word_product,word_product p w,h]

set_option maxHeartbeats 4000000 in
lemma Menu.choices {p : I → Tile S} (hp : ∀ i, p i ∈ A.val) (t : Fin n → I) :
    ∏ i, p (t i) ∈ (A^n).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ,pow_succ']
    exact mem_mul.mpr ⟨_,hp _,_,ih (fun i => t i.succ),rfl⟩

set_option maxHeartbeats 4000000 in
lemma Menu.subexp {δ : ℝ} (hd : 0 < δ) (r : ℕ) (hr : 0 < r) :
    ∃ n : ℕ, 0 < n ∧ ((n:ℝ)+1)^r ≤ exp (δ*n) := by
  obtain ⟨n,h,hg⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and
    (many_counts (show 0 < δ/r by positivity))).exists
  refine ⟨n,h,(pow_le_pow_left₀ (by positivity) hg r).trans_eq ?_⟩
  rw [← Real.exp_nat_mul]
  congr 1
  have : (r:ℝ) ≠ 0 := by positivity
  field_simp

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S X Y I J : Type} [Finite X] {P : Board S X} {f : X → ℤ}
    {v : I → X → ℤ} {A B : Menu S} {n : ℕ}

set_option maxHeartbeats 4000000 in
lemma Pack.zeros (U : Pack S) (Q : Board S Y) : U.B.Res U.rat Q 0 := by
  let x := Classical.arbitrary U.X
  have t := Board.res_pull_mul U.rat (B:=U.B)
    (f:=fun _ : Y => x) (fun _ _ _ _ => U.B.refl _ _) (Q.pure_const (0:ℚ))
  simp only [mul_zero] at t
  exact t

variable [Fintype I] [Nonempty I] [Finite J] [Nonempty J] {u : J → S}

def sliceWord (v : I → X → ℤ) (d : I → Fin (n+1)) (t : Fin n → I) :
    (Fin n → X) → ℚ :=
  if histogram t = d then Int.cast ∘ multi v t else 0

set_option maxHeartbeats 4000000 in
lemma sliceBuilt (hs : P.supp ⊆ Set.range u) (h : ∀ i, v i ≠ 0)
    (ha : ∀ i, Tile.make (Pack.letter P (h i)) ∈ A.val) (d : I → Fin (n+1)) :
    Built ((A * Menu.just (Tile.diag u I))^n) (P.pow n) (∑ t, sliceWord v d t) := by
  by_cases g : ∃ t : Fin n → I, histogram t = d
  · obtain ⟨w,rfl⟩ := g
    let W := Pack.tensor P h w
    let L := Pack.diag u (Fin n → I)
    have k (t : Fin n → I) : W.B.Res W.rat (P.pow n) (sliceWord v (histogram w) t) := by
      unfold sliceWord
      split
      next e =>
        have a : Tile.make (Pack.tensor P h t) = Tile.make W := by
          unfold W
          rw [Tile.tensor,Tile.tensor]
          exact same_histogram (fun i => Tile.make (Pack.letter P (h i))) e
        exact (Tile.make_eq.mp a).take
      exact W.zeros _
    refine ⟨W.pair L,?_,?_⟩
    · rw [mul_pow,← map_pow,Tile.diag_power]
      refine Menu.mem_mul.mpr ⟨Tile.make W,?_,Tile.make L,Finset.mem_singleton.mpr rfl,rfl⟩
      unfold W
      rw [Tile.tensor]
      exact Menu.choices ha w
    rw [Pack.rat_pair]
    unfold L
    rw [Pack.diag_rat]
    have hp := (P.supp_pow n).trans hs
    exact Board.Res.labels (B:=W.B) hp hp k
  have z (t : Fin n → I) : sliceWord v d t = 0 := by
    simp [sliceWord,show histogram t ≠ d from fun e => g ⟨t,e⟩]
  simp only [z,Finset.sum_const_zero]
  exact Built.zero _ _

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S X Y I J : Type} [Finite X] {P : Board S X} {f : X → ℤ}
    {v : I → X → ℤ} {A B : Menu S} {n : ℕ}

variable [Fintype I] [Nonempty I] [Finite J] [Nonempty J] {u : J → S}

set_option maxHeartbeats 4000000 in
lemma sum_expansion (hs : P.supp ⊆ Set.range u) (h : ∀ i, v i ≠ 0)
    (ha : ∀ i, Tile.make (Pack.letter P (h i)) ∈ A.val) (ht : (∑ i, v i) ≠ 0)
    (n : ℕ) :
    Menu.Pieces ((Menu.just (Tile.make (Pack.letter P ht)))^n)
      ((A * Menu.just (Tile.diag u I))^n) (((n:ℝ)+1)^Fintype.card I) := by
  rw [← map_pow,← Tile.block]
  apply Menu.Pieces.choice
  refine ⟨I → Fin (n+1),inferInstance,fun d => ∑ t, sliceWord v d t,?_,
    sliceBuilt hs h ha,?_⟩
  · simp
  change (Int.cast ∘ tpow (∑ i, v i) n : (Fin n → X) → ℚ) =
    ∑ d : I → Fin (n+1), ∑ t, sliceWord v d t
  rw [multi_sum,Finset.sum_comm]
  apply funext
  intro z
  simp only [Finset.sum_apply,Function.comp_apply,Int.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp [sliceWord,ite_apply]

set_option maxHeartbeats 4000000 in
lemma sum_compare (hs : P.supp ⊆ Set.range u) (h : ∀ i, v i ≠ 0)
    (ha : ∀ i, Tile.make (Pack.letter P (h i)) ∈ A.val) (ht : (∑ i, v i) ≠ 0) :
    Menu.Compare (Menu.just (Tile.make (Pack.letter P ht)))
      (A * Menu.just (Tile.diag u I)) := by
  apply Menu.compare_expansions
  intro δ hd
  obtain ⟨n,hp,hq⟩ := Menu.subexp hd _ (Fintype.card_pos (α:=I))
  exact ⟨n,hp,(sum_expansion hs h ha ht n).bigger hq⟩

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

structure Tariff (S : Type) where
  value : Menu S → ℝ
  positive (A : Menu S) : 0 ≤ value A
  order {A B : Menu S} : Compare A B → value A ≤ value B
  times (A B : Menu S) : value (A*B) = value A + value B
  either (A B : Menu S) : value (alt A B) = max (value A) (value B)

namespace Tariff
instance : CoeFun (Tariff S) (fun _ => Menu S → ℝ) := ⟨value⟩

variable (p : Tariff S)

def fromPrice [Finite S] [Nonempty S] {q : Menu S → ℝ} (h : Price q) : Tariff S :=
  ⟨q,h.positive,h.order,h.times,h.either⟩

set_option maxHeartbeats 4000000 in
lemma normalized [Finite S] [Nonempty S] (h : p (Menu.base S) = 1) :
    Price p.value := ⟨h,p.positive,p.order,p.times,p.either⟩

def pull (φ : R → S) : Tariff R where
  value A := p (send φ A)
  positive _ := p.positive _
  order h := p.order (Compare.send h φ)
  times _ _ := by rw [map_mul,p.times]
  either _ _ := by rw [send_alt,p.either]

def scale (c : ℝ) (h : 0 ≤ c) : Tariff S where
  value A := c * p A
  positive _ := mul_nonneg h (p.positive _)
  order k := mul_le_mul_of_nonneg_left (p.order k) h
  times _ _ := by rw [p.times,mul_add]
  either _ _ := by rw [p.either,mul_max_of_nonneg _ _ h]

@[simp] lemma pull_at (φ : R → S) (A : Menu R) : p.pull φ A = p (send φ A) := rfl
@[simp] lemma scale_at (h : 0 ≤ c) (A : Menu S) : p.scale c h A = c * p A := rfl

@[simp] lemma neutral : p 1 = 0 := by
  have h := p.times 1 1
  rw [one_mul] at h
  linarith

set_option maxHeartbeats 4000000 in
lemma power (A : Menu S) (n : ℕ) : p (A^n) = n * p A := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,p.times,ih,Nat.cast_succ,add_mul,one_mul]

set_option maxHeartbeats 4000000 in
lemma mono (h : Refines A B) : p A ≤ p B := p.order (Refines.compare h)

def tile (x : Tile S) := p (just x)
def cost (U : Pack S) := p.tile (Tile.make U)

set_option maxHeartbeats 4000000 in
lemma tile_pos (x : Tile S) : 0 ≤ p.tile x := p.positive _
set_option maxHeartbeats 4000000 in
lemma cost_pos (U : Pack S) : 0 ≤ p.cost U := p.tile_pos _

@[simp] lemma tile_one : p.tile 1 = 0 := by simp [tile]
set_option maxHeartbeats 4000000 in
lemma tile_mul (x y : Tile S) : p.tile (x*y) = p.tile x + p.tile y := by
  rw [tile,map_mul,p.times]; rfl
set_option maxHeartbeats 4000000 in
lemma tile_pow (x : Tile S) (n : ℕ) : p.tile (x^n) = n*p.tile x := by
  rw [tile,map_pow,p.power]; rfl
set_option maxHeartbeats 4000000 in
lemma cost_mul (U V : Pack S) : p.cost (U.pair V) = p.cost U + p.cost V := p.tile_mul (Tile.make U) (Tile.make V) 

set_option maxHeartbeats 4000000 in
lemma given (h : Gives A x) : p.tile x ≤ p A := by
  apply p.mono
  intro y hy
  rw [show y = x from Finset.mem_singleton.mp hy]
  exact h

set_option maxHeartbeats 4000000 in
lemma tile_mono (h : x ≤ y) : p.tile x ≤ p.tile y := p.given (gives_just.mpr h)
set_option maxHeartbeats 4000000 in
lemma takes (h : U.Takes V) : p.cost U ≤ p.cost V := p.tile_mono (Tile.make_le.mpr h)

end Tariff

end
end Ledger
end

section
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable (p : Tariff S)

set_option maxHeartbeats 4000000 in
lemma attained (A : Menu S) : ∃ x ∈ A.val, p A = p.tile x := by
  suffices h : ∀ D : Finset (Tile S), ∀ B : Menu S, B.val = D →
      ∃ x ∈ B.val, p B = p.tile x from h A.val A rfl
  intro D
  induction D using Finset.induction_on with
  | empty =>
    intro B hB
    exact ((nonempty B).ne_empty hB).elim
  | @insert x D _ ih =>
    intro B hB
    by_cases h : D.Nonempty
    · let C : Menu S := ⟨D,h⟩
      obtain ⟨y,hy,ey⟩ := ih C rfl
      have e : B = alt (just x) C := Subtype.ext (by rw [hB,alt_val,just_val];simp [C])
      rw [e,p.either,ey]
      rcases le_total (p (just x)) (p.tile y) with a|a
      · exact ⟨y,Finset.mem_union_right _ hy,max_eq_right a⟩
      exact ⟨x,Finset.mem_union_left _ (Finset.mem_singleton_self _),max_eq_left a⟩
    have e : B = just x := Subtype.ext (by rw [hB,Finset.not_nonempty_iff_eq_empty.mp h];rfl)
    rw [e]
    exact ⟨x,Finset.mem_singleton_self _,rfl⟩

set_option maxHeartbeats 4000000 in
lemma upper (h : ∀ x ∈ A.val, p.tile x ≤ a) : p A ≤ a := by
  obtain ⟨x,hx,e⟩ := p.attained A
  exact e.le.trans (h _ hx)

set_option maxHeartbeats 4000000 in
lemma of_one (h : x ≤ 1) : p.tile x = 0 :=
  le_antisymm ((p.tile_mono h).trans_eq p.tile_one) (p.tile_pos _)

@[simp] lemma pull_tile (u : R → S) (x : Tile R) :
    (p.pull u).tile x = p.tile (Tile.send u x) := by simp [tile]
@[simp] lemma pull_cost (u : R → S) (U : Pack R) :
    (p.pull u).cost U = p.cost (U.send u) := by simp [cost]
@[simp] lemma scale_tile (h : 0 ≤ c) (x : Tile S) :
    (p.scale c h).tile x = c * p.tile x := rfl
@[simp] lemma scale_cost (h : 0 ≤ c) (U : Pack S) :
    (p.scale c h).cost U = c * p.cost U := rfl

set_option maxHeartbeats 4000000 in
lemma equal {q : Tariff S} (h : ∀ U, p.cost U = q.cost U) (A : Menu S) :
    p A = q A := by
  have e (x : Tile S) : p.tile x = q.tile x :=
    Quotient.inductionOn x fun U => h U
  exact le_antisymm (p.upper (fun x hx => (e x).le.trans (q.given (Gives.of_mem hx))))
    (q.upper (fun x hx => (e x).ge.trans (p.given (Gives.of_mem hx))))

end
end Ledger.Tariff
end

section
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable (p : Tariff S) [Finite X] [Finite Y]
    {P : Board S X} {Q : Board S Y} {f : X → ℤ} {g : Y → ℤ}

def val (P : Board S X) (f : X → ℤ) : WithBot ℝ :=
  if h : f = 0 then ⊥ else ↑(p.cost (Pack.letter P h))

@[simp] lemma dead (P : Board S X) : p.val P 0 = ⊥ := by simp [val]

set_option maxHeartbeats 4000000 in
lemma live (P : Board S X) (h : f ≠ 0) :
    p.val P f = ↑(p.cost (Pack.letter P h)) := by simp [val,h]

set_option maxHeartbeats 4000000 in
lemma known (U : Pack S) : p.val U.B U.x = ↑(p.cost U) := p.live U.B U.live

set_option maxHeartbeats 4000000 in
lemma bottom (P : Board S X) (f : X → ℤ) : p.val P f = ⊥ ↔ f = 0 := by
  by_cases h : f = 0
  · simp [h]
  simp [p.live P h,h]

set_option maxHeartbeats 4000000 in
lemma product (P : Board S X) (Q : Board S Y) (f : X → ℤ) (g : Y → ℤ) :
    p.val (P.prod Q) (tmul f g) = p.val P f + p.val Q g := by
  by_cases h : f = 0
  · rw [h,show tmul (0 : X → ℤ) g = 0 by ext;simp];simp
  by_cases k : g = 0
  · rw [k,show tmul f (0 : Y → ℤ) = 0 by ext;simp];simp
  rw [p.live P h,p.live Q k,← WithBot.coe_add,← p.cost_mul]
  exact p.known ((Pack.letter P h).pair (Pack.letter Q k))

set_option maxHeartbeats 4000000 in
lemma scalar (P : Board S X) (f : X → ℤ) {c : ℤ} (hc : c ≠ 0) :
    p.val P (c • f) = p.val P f := by
  by_cases h : f = 0
  · simp [h]
  have k : c • f ≠ 0 := smul_ne_zero hc h
  let W := Pack.letter P h
  let Z := Pack.letter P k
  have e : Z.rat = fun i => (c:ℚ) * W.rat i := funext (fun i => Int.cast_mul _ _)
  have g : W.rat = fun i => (c:ℚ)⁻¹ * Z.rat i := by
    ext i
    rw [e,inv_mul_cancel_left₀ (Int.cast_ne_zero.mpr hc)]
  have t {M N : Pack S} (l : Built (just (Tile.make M)) N.B N.rat) :
      p.cost N ≤ p.cost M := p.given (Built.pack.mp l)
  rw [p.live _ k,p.live _ h]
  rw [WithBot.coe_eq_coe]
  apply le_antisymm
  · apply t (M:=W) (N:=Z)
    rw [e]
    exact (Built.pack.mpr (gives_just.mpr (le_refl (Tile.make W)))).scale _
  apply t (M:=Z) (N:=W)
  rw [g]
  exact (Built.pack.mpr (gives_just.mpr (le_refl (Tile.make Z)))).scale _

set_option maxHeartbeats 4000000 in
lemma contract (k : P.Res f Q g) : p.val Q g ≤ p.val P f := by
  by_cases h : g = 0
  · simp [h]
  by_cases l : f = 0
  · obtain ⟨w,_,hw⟩ := k
    exact (h (funext fun i => (hw i).trans (by simp [l]))).elim
  rw [p.live _ h,p.live _ l]
  exact WithBot.coe_le_coe.mpr (p.takes (U:=Pack.letter Q h) (V:=Pack.letter P l)
    (k.hom (Int.castRingHom ℚ)))

end
end Ledger.Tariff
end
