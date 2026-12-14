import Mathlib
import Conjectures.Erdos.P52.Part000
import Conjectures.Erdos.P52.Part001

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} [Finite X] [Finite Y] {B : Board S X} {C : Board S Y}
    {x z : X → ℤ} {y : Y → ℤ} {H : Book S} {p n : ℕ} {ρ a b : ℝ}
    {R R' : S → S → Prop} {D : Finset S}

def Tight (H : Book S) (p : ℕ) (ρ : ℝ) (R : S → S → Prop)
    (B : Board S X) (x : X → ℤ) (a : ℝ) :=
  ∀ ε : ℝ, 0 < ε → Ride H p ρ R B x (a+ε)

set_option maxHeartbeats 4000000 in
lemma Ride.close (h : Ride H p ρ R B x a) : Tight H p ρ R B x a :=
  fun _ he => h.mono (le_add_of_nonneg_right he.le)

set_option maxHeartbeats 4000000 in
lemma Plain.close (h : Plain H p ρ B x a) (R : S → S → Prop) :
    Tight H p ρ R B x a := (Ride.plain h).close

namespace Tight

set_option maxHeartbeats 4000000 in
lemma tight (h : ∀ ε : ℝ, 0 < ε → Tight H p ρ R B x (a+ε)) :
    Tight H p ρ R B x a := fun _ he =>
  (h _ (half_pos he) _ (half_pos he)).mono (le_of_eq (by ring))

set_option maxHeartbeats 4000000 in
lemma mono (h : Tight H p ρ R B x a) (e : a ≤ b) : Tight H p ρ R B x b :=
  fun _ he => (h _ he).mono (by gcongr)

set_option maxHeartbeats 4000000 in
lemma more (h : Tight H p ρ R B x a) (hr : ∀ s t, R s t → R' s t) :
    Tight H p ρ R' B x a := fun _ he => (h _ he).more hr

set_option maxHeartbeats 4000000 in
lemma initial (h : H.val B x ≤ ↑a) : Tight H p ρ R B x a :=
  (Plain.initial h p ρ).close R

set_option maxHeartbeats 4000000 in
lemma zero (H : Book S) (p : ℕ) (ρ : ℝ) (R : S → S → Prop) (B : Board S X) (a : ℝ) :
    Tight H p ρ R B 0 a := initial (by rw [H.zero];exact bot_le)

set_option maxHeartbeats 4000000 in
lemma move (h : Tight H p ρ R B x a) (e : B.Res x C y) : Tight H p ρ R C y a :=
  fun _ he => (h _ he).move e

set_option maxHeartbeats 4000000 in
lemma pull (h : Tight H p ρ R B x a) {f : Y → X} (hf : C.Local B f)
    (e : ∀ i, y i = x (f i)) : Tight H p ρ R C y a :=
  h.move (Board.takeAlong hf e)

set_option maxHeartbeats 4000000 in
lemma neg (h : Tight H p ρ R B x a) : Tight H p ρ R B (-x) a := by
  apply h.move
  have hr := Board.res_pull_mul x (f:=id) (C:=B) (fun _ _ _ h => h)
    (B.pure_const (-1:ℤ))
  convert hr using 1
  ext i
  simp

set_option maxHeartbeats 4000000 in
lemma product (h : Tight H p ρ R B x a) (k : Tight H p ρ R C y b) :
    Tight H p ρ R (B.prod C) (tmul x y) (a+b) := fun _ he =>
  ((h _ (half_pos he)).product (k _ (half_pos he))).mono (le_of_eq (by ring))

set_option maxHeartbeats 4000000 in
lemma add (h : Tight H p ρ R B x a) (k : Tight H p ρ R B z a)
    (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R) :
    Tight H p ρ R B (x+z) (a+H.toll D) := fun _ he =>
  ((h _ he).add (k _ he) hD hs hr).mono (le_of_eq (by ring))

set_option maxHeartbeats 4000000 in
lemma power (h : Tight H p ρ R B x a) (n : ℕ) :
    Tight H p ρ R (B.pow n) (tpow x n) (n*a) := by
  by_cases h0 : n = 0
  · subst n
    apply initial
    rw [show tpow x 0 = 1 by ext; simp,H.single]
    simp
  intro ε he
  exact ((h (ε/n) (by positivity)).power n).mono
    (le_of_eq (by rw [mul_add,mul_div_cancel₀ ε (show (n:ℝ) ≠ 0 by positivity)]))

set_option maxHeartbeats 4000000 in
lemma root (hn : 0 < n) (h : Tight H p ρ R (B.pow n) (tpow x n) (n*a)) :
    Tight H p ρ R B x a := fun ε he =>
  Ride.root hn ((h (n*ε) (by positivity)).mono (by rw [mul_add]))

set_option maxHeartbeats 4000000 in
lemma drop {s t : S} (hr : R s t) (J : Type) [Finite J] [Nonempty J]
    (h : Tight H p ρ R (B.prod (Board.wire s t J)) (tmul x (wire J ℤ))
      (a + H.cost s t J)) : Tight H p ρ R B x a := fun _ he =>
  Ride.drop hr J ((h _ he).mono (le_of_eq (by ring)))

end Tight

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X I : Type} [Finite X] [Fintype I] {B : Board S X}
    {H : Book S} {p : ℕ} {ρ a : ℝ} {R : S → S → Prop} {D : Finset S}

set_option maxHeartbeats 4000000 in
lemma Tight.binary (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R)
    (k : ℕ) (f : Fin (2^k) → X → ℤ) (hf : ∀ j, Tight H p ρ R B (f j) a) :
    Tight H p ρ R B (∑ j, f j) (a + k*H.toll D) := by
  induction k with
  | zero => simpa using hf 0
  | succ k ih =>
    have h (f : Fin (2^k + 2^k) → X → ℤ) (hf : ∀ j, Tight H p ρ R B (f j) a) :
        Tight H p ρ R B (∑ j, f j) (a + ((k:ℝ)+1)*H.toll D) := by
      rw [Fin.sum_univ_add,add_mul,one_mul,← add_assoc]
      exact (ih _ (fun i => hf (Fin.castAdd _ i))).add
        (ih _ (fun i => hf (Fin.natAdd _ i))) hD hs hr
    revert f
    rw [pow_succ,mul_two,Nat.cast_succ]
    exact h

set_option maxHeartbeats 4000000 in
lemma Tight.rounded (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R)
    (f : I → X → ℤ) (hf : ∀ j, Tight H p ρ R B (f j) a) :
    Tight H p ρ R B (∑ j, f j) (a+H.width D*log (Fintype.card I)+H.toll D) := by
  let m := Fintype.card I
  have he : Fintype.card I ≤ Fintype.card (Fin (2^(m.log2+1))) := by
    rw [Fintype.card_fin]
    exact Nat.lt_log2_self.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  let g := Function.extend e f 0
  have hg : ∀ i ∉ Set.range e, g i = 0 := fun i hi => Function.extend_apply' _ _ _ hi
  have hh (i : I) : f i = g (e i) := (e.injective.extend_apply f 0 i).symm
  rw [Fintype.sum_of_injective _ e.injective f g hg hh]
  have hk (j) : Tight H p ρ R B (g j) a := by
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      rw [← hh]
      exact hf _
    rw [hg j h]
    exact Tight.zero H p ρ R B a
  have hl : (m.log2:ℝ) * log 2 ≤ log (Fintype.card I) := by
    by_cases h : m = 0
    · change _ ≤ log m
      simp [h]
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) (by exact_mod_cast Nat.log2_self_le h)
  apply (Tight.binary hD hs hr _ g hk).mono
  rw [Nat.cast_succ]
  unfold Book.toll
  linarith only [mul_le_mul_of_nonneg_left hl (H.positive D)]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X I : Type} [Finite X] [Fintype I] {B : Board S X}
    {H : Book S} {p : ℕ} {ρ a : ℝ} {R : S → S → Prop} {D : Finset S}

def multi {n : ℕ} (f : I → X → ℤ) (t : Fin n → I) (z : Fin n → X) :=
  ∏ i, f (t i) (z i)

omit [Finite X] in
set_option maxHeartbeats 4000000 in
lemma multi_sum (f : I → X → ℤ) (n : ℕ) :
    tpow (∑ i, f i) n = ∑ t : Fin n → I, multi f t := by
  ext z
  simp only [tpow_apply, Finset.sum_apply, multi]
  exact Fintype.prod_sum (κ:=fun _ => I) (fun i j => f j (z i))

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma Tight.multi_of {f : I → X → ℤ} (hf : ∀ j, Tight H p ρ R B (f j) a)
    {n : ℕ} (t : Fin n → I) :
    Tight H p ρ R (B.pow n) (multi f t) (n*a) := by
  induction n with
  | zero =>
    apply Tight.initial
    rw [show multi f t = 1 by ext; simp [multi],H.single]
    simp
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_comm ((n:ℝ)*a)]
    refine ((hf (t 0)).product (ih (fun j => t j.succ))).pull
      (f:=peel n X) (fun s z z' => (peel_rel B s z z').mp) ?_
    intro z
    rw [multi,Fin.prod_univ_succ]
    rfl

set_option maxHeartbeats 4000000 in
lemma Tight.sum {f : I → X → ℤ} (hD : D.Nonempty) (hs : B.supp ⊆ D) (hr : Inside D R)
    (hf : ∀ j, Tight H p ρ R B (f j) a) :
    Tight H p ρ R B (∑ j, f j) (a+H.width D*log (Fintype.card I)) := by
  apply Tight.tight
  intro ε he
  obtain ⟨n,hn,h⟩ := ((Filter.eventually_gt_atTop (0:ℕ)).and (big he (H.toll D))).exists
  apply Tight.root hn
  rw [multi_sum]
  have hh := Tight.rounded hD ((B.supp_pow n).trans hs) hr (multi (n:=n) f)
    (fun t => Tight.multi_of hf t)
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow] at hh
  exact hh.mono (by linarith only [h])

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

def Tile (S : Type) := Quotient (Pack.sameSetoid S)

namespace Tile
variable {S R T : Type} {U V : Pack S}

def make (U : Pack S) : Tile S := Quotient.mk _ U

@[simp] theorem make_eq : make U = make V ↔ U.Rename V :=
  ⟨Quotient.exact,fun h => @Quotient.sound _ (Pack.sameSetoid S) U V h⟩

def read (x : Tile S) : Pack S := Quotient.out x

@[simp] theorem make_read (x : Tile S) : make x.read = x := Quotient.out_eq _

set_option maxHeartbeats 4000000 in
lemma cases {P : Tile S → Prop} (x : Tile S) (h : ∀ U, P (make U)) :
    P x := by rw [← make_read x]; exact h _

instance : One (Tile S) := ⟨make (Pack.idle S)⟩

instance : Mul (Tile S) where
  mul := Quotient.lift₂ (fun U V => make (U.pair V))
    (fun _ _ _ _ h k => make_eq.mpr (Pack.Rename.prod h k))

@[simp] lemma make_pair (U V : Pack S) : make (U.pair V) = make U * make V := rfl

@[simp] lemma make_idle (S : Type) : make (Pack.idle S) = 1 := rfl

set_option maxHeartbeats 4000000 in
lemma swap (x y : Tile S) : x*y = y*x := by
  refine Quotient.inductionOn x (fun U => Quotient.inductionOn y (fun V => ?_))
  exact make_eq.mpr (U.pair_swap V)

set_option maxHeartbeats 4000000 in
lemma idle (x : Tile S) : x*1 = x :=
  Quotient.inductionOn x fun U => make_eq.mpr U.pair_idle

instance : CommMonoid (Tile S) where
  mul_assoc x y z := Quotient.inductionOn x (fun U => Quotient.inductionOn y (fun V => Quotient.inductionOn z fun W =>
    make_eq.mpr (U.pair_assoc V W)))
  mul_one := idle
  one_mul x := (swap _ _).trans (idle x)
  mul_comm := swap

def send (f : S → R) : Tile S →* Tile R where
  toFun := Quotient.lift (fun U => make (U.send f))
    (fun _ _ h => make_eq.mpr (Pack.Rename.send h f))
  map_one' := by
    apply (make_eq (U:=(Pack.idle S).send f) (V:=Pack.idle R)).mpr
    exact ⟨Equiv.refl Unit,fun _ _ _ => ⟨fun _ => trivial,fun _ _ _ => trivial⟩,fun _ => rfl⟩
  map_mul' x y := by
    refine Quotient.inductionOn x (fun U => Quotient.inductionOn y (fun V => ?_))
    exact congrArg make (Pack.send_prod f U V)

@[simp] lemma send_make (f : S → R) (U : Pack S) : send f (make U) = make (U.send f) := rfl

@[simp] lemma send_id (x : Tile S) : send id x = x := by
  exact Quotient.inductionOn x fun U => congrArg make U.send_id

set_option maxHeartbeats 4000000 in
lemma send_send (f : S → R) (g : R → T) (x : Tile S) :
    send g (send f x) = send (g ∘ f) x :=
  Quotient.inductionOn x fun U => congrArg make (U.send_send f g)

end Tile

end
end Ledger
end

section
namespace Ledger.Tile
noncomputable section
open Classical
open Real (log exp)

variable {S R : Type} {U V : Pack S} {x y z w : Tile S}

def order : Tile S → Tile S → Prop :=
  Quotient.lift₂ Pack.Takes (fun _ _ _ _ h k => propext
    ⟨fun l => (Pack.Rename.take (Pack.Rename.symm h)).trans
      (l.trans (Pack.Rename.take k)), fun l =>
      (Pack.Rename.take h).trans (l.trans (Pack.Rename.take (Pack.Rename.symm k)))⟩)

instance : Preorder (Tile S) where
  le := order
  le_refl a := Quotient.inductionOn a (fun U => Pack.Takes.refl U)
  le_trans a b c := Quotient.inductionOn a (fun U => Quotient.inductionOn b (fun V => Quotient.inductionOn c (fun W =>
    fun h k => Pack.Takes.trans (U:=U) (V:=V) (W:=W) h k)))

@[simp] lemma make_le : make U ≤ make V ↔ U.Takes V := Iff.rfl

set_option maxHeartbeats 4000000 in
lemma pair_mono (a : x ≤ y) (b : z ≤ w) : x*z ≤ y*w := by
  revert a b
  refine Quotient.inductionOn x (fun U => Quotient.inductionOn y (fun V => Quotient.inductionOn z (fun W => Quotient.inductionOn w (fun L => ?_))))
  exact fun a b => Pack.Takes.prod (U:=U) (V:=V) (W:=W) (Y:=L) a b

set_option maxHeartbeats 4000000 in
lemma scalar (x : Tile S) : 1 ≤ x :=
  Quotient.inductionOn x fun U => Pack.Takes.atom U

set_option maxHeartbeats 4000000 in
lemma enlarge (x y : Tile S) : x ≤ x*y := by
  simpa using pair_mono (le_refl x) (scalar y)

set_option maxHeartbeats 4000000 in
lemma send_mono (f : S → R) (a : x ≤ y) : send f x ≤ send f y := by
  revert a
  exact Quotient.inductionOn x fun U => Quotient.inductionOn y fun V => fun h =>
    Pack.Takes.forward (U:=U) (V:=V) h f

set_option maxHeartbeats 4000000 in
lemma send_le {f : S → R} (hf : Function.Injective f) :
    send f x ≤ send f y ↔ x ≤ y := by
  refine ⟨?_,send_mono f⟩
  exact Quotient.inductionOn x fun U => Quotient.inductionOn y fun V => fun h =>
    Pack.Takes.reflect (U:=U) (V:=V) hf h

set_option maxHeartbeats 4000000 in
lemma power_mono (h : x ≤ y) (n : ℕ) : x^n ≤ y^n := by
  induction n with
  | zero => simp
  | succ n ih => simpa only [pow_succ] using pair_mono ih h

end
end Ledger.Tile
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y J L I K : Type} {B : Board S X} {C : Board S Y}
    {u : J → S}

variable [Finite J] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

def Pack.diag (u : J → S) (X : Type) [Finite X] [Nonempty X] : Pack S :=
  ⟨J → X, Board.shared u X,shared J X ℤ,by
    intro h
    have h' := congrFun h (fun _ => Classical.arbitrary X)
    simp [shared] at h'⟩

def Tile.diag (u : J → S) (X : Type) [Finite X] [Nonempty X] : Tile S :=
  Tile.make (Pack.diag u X)

set_option maxHeartbeats 4000000 in
lemma Pack.diag_rat (u : J → S) (X : Type) [Finite X] [Nonempty X] :
    (Pack.diag u X).rat = shared J X ℚ := by
  ext w
  change ((shared J X ℤ w:ℤ) : ℚ) = _
  simp [shared]

set_option maxHeartbeats 4000000 in
lemma Board.supp_shared (u : J → S) (X : Type) : (Board.shared u X).supp ⊆ Set.range u := by
  rintro s ⟨x,y,h⟩
  by_contra e
  exact h fun i he => False.elim (e ⟨i,he.symm⟩)

namespace Tile
set_option maxHeartbeats 4000000 in
lemma diag_send (u : J → S) (X : Type) [Finite X] [Nonempty X] (f : S → R) :
    send f (diag u X) = diag (f ∘ u) X := by
  apply make_eq.mpr
  refine ⟨Equiv.refl _,fun t x y => ?_,fun _ => rfl⟩
  change (∀ s, f s = t → ∀ i, s = u i → x i = y i) ↔
    (∀ i, t = f (u i) → x i = y i)
  exact ⟨fun h i he => h _ he.symm _ rfl,fun h s hs i he => h i (he ▸ hs.symm)⟩

set_option maxHeartbeats 4000000 in
lemma diag_pair (u : J → S) (X Y : Type) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] :
    diag u X * diag u Y = diag u (X × Y) := by
  apply make_eq.mpr
  let e : (J → X) × (J → Y) ≃ (J → X × Y) :=
    ⟨fun w i => (w.1 i,w.2 i),fun w => (fun i => (w i).1,fun i => (w i).2),
      fun _ => rfl,fun _ => rfl⟩
  refine ⟨e,?_,?_⟩
  · intro s w z
    change ((∀ i, s = u i → w.1 i = z.1 i) ∧ (∀ i, s = u i → w.2 i = z.2 i)) ↔
      ∀ i, s = u i → (w.1 i,w.2 i) = (z.1 i,z.2 i)
    simp only [Prod.mk.injEq,forall_and]
  intro w
  change shared J X ℤ w.1 * shared J Y ℤ w.2 =
    shared J (X × Y) ℤ (fun i => (w.1 i,w.2 i))
  simp only [shared,Prod.mk.injEq,forall_and]
  split_ifs <;> norm_num1 <;> tauto

end Tile

end
end Ledger
end

section
namespace Ledger.Tile
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y J L I K : Type} {B : Board S X} {C : Board S Y}
    {u : J → S}

variable [Finite J] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

set_option maxHeartbeats 4000000 in
lemma diag_eq (e : X ≃ Y) (u : J → S) : diag u X = diag u Y := by
  apply make_eq.mpr
  refine ⟨Equiv.arrowCongr (Equiv.refl _) e,?_,?_⟩
  · intro s w z
    change (∀ i, s = u i → w i = z i) ↔ (∀ i, s = u i → e (w i) = e (z i))
    simp only [e.injective.eq_iff]
  intro w
  change shared J X ℤ w = shared J Y ℤ (fun i => e (w i))
  simp only [shared,e.injective.eq_iff]

set_option maxHeartbeats 4000000 in
lemma diag_power (u : J → S) (X : Type) [Finite X] [Nonempty X] (n : ℕ) :
    diag u X ^ n = diag u (Fin n → X) := by
  induction n with
  | zero =>
    apply make_eq.mpr
    refine ⟨Equiv.ofUnique Unit (J → Fin 0 → X),fun s w z => ?_,fun w => ?_⟩
    · exact ⟨fun _ => by rw [@Subsingleton.elim Unit _ w z]; exact Board.refl _ _ _,fun _ => trivial⟩
    · change 1 = shared J (Fin 0 → X) ℤ _
      simp only [shared]
      split
      · rfl
      next h => exact (h (fun i j => Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [pow_succ',ih,diag_pair]
    exact diag_eq (Fin.consEquiv (fun _ => X)) u

set_option maxHeartbeats 4000000 in
lemma diag_label_le (u : J → S) (h : Nat.card X ≤ Nat.card Y) :
    diag u X ≤ diag u Y := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  simp only [Nat.card_eq_fintype_card] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  apply make_le.mpr
  unfold Pack.Takes
  rw [Pack.diag_rat,Pack.diag_rat]
  let v : (J → X) → (J → Y) := fun w i => e (w i)
  have t : (Board.shared u X).Local (Board.shared u Y) v :=
    fun _ _ _ hx i hi => congrArg e (hx i hi)
  have k : shared J X ℚ = fun w => shared J Y ℚ (v w) := by
    ext w
    simp [shared,v,e.injective.eq_iff]
  rw [k]
  exact Board.res_pull _ t

end
end Ledger.Tile
end

section
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y J L I K : Type} {B : Board S X} {C : Board S Y}
    {u : J → S}

set_option maxHeartbeats 4000000 in
lemma Pure.split_over [Field K] {g : X → K} (h : B.Pure g) {D : Finset S} (hd : B.supp ⊆ D) :
    ∃ (c : K) (v : S → X → K), (∀ s, B.At s (v s)) ∧
      ∀ x, g x = c * ∏ s ∈ D, v s x := by
  by_cases hg : g = 0
  · exact ⟨0,fun _ _ => 1,fun _ _ _ _ => rfl,fun _ => by simp [hg]⟩
  obtain ⟨z,hz⟩ := Function.ne_iff.mp hg
  refine ⟨g z,fun s x => g (B.replace s z x) / g z,?_,fun x =>
    h.pieces hz D x (fun t ht => B.outside (fun l => ht (hd l)) _ _)⟩
  exact fun s x y he => congrArg (fun a => g a / g z) (B.get_eq s z _ _ he)

variable [Finite J] [Nonempty J]

set_option maxHeartbeats 4000000 in
lemma interpolate [Field K] (hu : B.supp ⊆ Set.range u)
    {g : L → X → K} (hg : ∀ i, B.Pure (g i)) :
    ∃ F : X × (J → L) → K, (B.prod (shared u L)).Pure F ∧
      ∀ i x, F (x,fun _ => i) = g i x := by
  let D := (Set.finite_range u).toFinset
  have d : B.supp ⊆ D := fun _ h => Set.Finite.mem_toFinset _ |>.mpr (hu h)
  choose c v ht he using fun i => (hg i).split_over d
  let j := Function.invFun u
  let k := Classical.arbitrary J
  refine ⟨fun w => c (w.2 k) * ∏ s ∈ D, v (w.2 (j s)) s w.1,?_,fun i x => (he i x).symm⟩
  apply Pure.mul
  · apply At.pure (s:=u k)
    exact fun _ _ h => congrArg c (h.2 k rfl)
  refine Pure.prod (f:=fun s (w : X × (J → L)) => v (w.2 (j s)) s w.1) ?_
  intro s hs
  have hsu : s ∈ Set.range u := (Set.finite_range u).mem_toFinset.mp hs
  have hj : u (j s) = s := Function.invFun_eq hsu
  apply At.pure (s:=s)
  intro w w' hw
  dsimp only
  rw [hw.2 (j s) hj.symm]
  exact ht _ s _ _ hw.1

omit [Finite J] in
set_option maxHeartbeats 4000000 in
lemma shared_sum [Fintype (J → L)] [Fintype L] [CommSemiring K] (f : (J → L) → K) :
    ∑ w, Ledger.shared J L K w * f w = ∑ l, f (fun _ => l) := by
  let i := Classical.arbitrary J
  have a (w : J → L) : Ledger.shared J L K w =
      ∑ l : L, if w = (fun _ => l) then 1 else 0 := by
    unfold Ledger.shared
    split
    next h =>
      have hw : w = fun _ => w i := funext fun j => h j i
      conv_rhs => rw [hw]
      have e (l : L) : (fun _ : J => w i) = (fun _ => l) ↔ w i = l :=
        ⟨fun h => congrFun h i,fun h => by rw [h]⟩
      simp [e]
    next h =>
      symm
      apply Finset.sum_eq_zero
      intro l _
      have hne : w ≠ fun _ => l := fun he => h (by rw [he];simp)
      simp [hne]
  simp only [a,Finset.sum_mul,ite_mul,one_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

end
end Ledger.Board
end

section
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y J L I K : Type} {B : Board S X} {C : Board S Y}
    {u : J → S}

variable [Finite J] [Nonempty J] [Fintype L] [Field K]

set_option maxHeartbeats 4000000 in
lemma Res.labels [Finite X] (ha : B.supp ⊆ Set.range u) (hb : C.supp ⊆ Set.range u)
    {f : X → K} {g : L → Y → K} (hg : ∀ i, B.Res f C (g i)) :
    (B.prod (shared u L)).Res (Ledger.tmul f (Ledger.shared J L K)) C (∑ i, g i) := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite J
  choose m hm he using fun i => (res_iff ..).mp (hg i)
  obtain ⟨F,hF,hv⟩ := interpolate ((B.supp_prod C).trans (Set.union_subset ha hb)) hm
  rw [res_iff]
  refine ⟨fun w => F ((w.1.1,w.2),w.1.2),?_,fun y => ?_⟩
  · exact hF.pull (C:=(B.prod (shared u L)).prod C) (u:=fun w => ((w.1.1,w.2),w.1.2))
      (fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩)
  simp only [Fintype.sum_prod_type,tmul_apply,mul_assoc,← Finset.mul_sum,
    shared_sum,hv,Finset.sum_apply,he]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

set_option maxHeartbeats 4000000 in
lemma Res.pure_label {g : L → X → K} (ha : B.supp ⊆ Set.range u)
    (h : ∀ i, B.Pure (g i)) : (shared u L).Res (Ledger.shared J L K) B (∑ i, g i) := by
  let := Fintype.ofFinite J
  obtain ⟨F,hF,hv⟩ := interpolate ha h
  rw [res_iff]
  refine ⟨fun w => F w.swap,hF.pull (u:=Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩),fun y => ?_⟩
  simp only [Finset.sum_apply,shared_sum,Prod.swap_prod_mk,hv]

end
end Ledger.Board
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S R X Y J L I K : Type} {B : Board S X} {C : Board S Y}
    {u : J → S}

variable [Finite J] [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

omit [Finite J] in
set_option maxHeartbeats 4000000 in
lemma shared_decomp [Fintype L] [Nonempty J] [CommSemiring K] :
    shared J L K = ∑ l : L, fun w => if w = (fun _ => l) then 1 else 0 := by
  ext w
  rw [Finset.sum_apply]
  let i := Classical.arbitrary J
  unfold shared
  split
  next h =>
    have hw : w = fun _ => w i := funext fun j => h j i
    conv_rhs => rw [hw]
    have e (l : L) : (fun _ : J => w i) = (fun _ => l) ↔ w i = l :=
      ⟨fun h => congrFun h i,fun h => by rw [h]⟩
    simp [e]
  next h =>
    symm
    apply Finset.sum_eq_zero
    intro l _
    have hne : w ≠ fun _ => l := fun he => h (by rw [he];simp)
    simp [hne]

instance Pack.inhabitedX (U : Pack S) : Nonempty U.X := by
  obtain ⟨x,_⟩ := Function.ne_iff.mp U.live
  exact ⟨x⟩

namespace Tile
set_option maxHeartbeats 4000000 in
lemma diag_sites [Nonempty J] [Finite I] [Nonempty I] {v : I → S}
    (h : Set.range u ⊆ Set.range v) (X : Type) [Finite X] [Nonempty X] :
    diag u X ≤ diag v X := by
  let := Fintype.ofFinite X
  apply make_le.mpr
  unfold Pack.Takes
  rw [Pack.diag_rat,Pack.diag_rat,shared_decomp (J:=J)]
  exact Board.Res.pure_label ((Board.supp_shared u X).trans h) (fun _ => Board.Pure.one _)

set_option maxHeartbeats 4000000 in
lemma below_diag [Nonempty J] (U : Pack S) (h : U.B.supp ⊆ Set.range u) :
    make U ≤ diag u U.X := by
  let := Fintype.ofFinite U.X
  apply make_le.mpr
  unfold Pack.Takes
  rw [Pack.diag_rat]
  let g : U.X → U.X → ℚ := fun i x => U.rat i * if x = i then 1 else 0
  have e : U.rat = ∑ i, g i := by
    ext y
    simp [g]
  rw [e]
  exact Board.Res.pure_label h (fun i => (U.B.pure_const _).mul (Board.Pure.one _))

end Tile

end
end Ledger
end

section
namespace Dyad
noncomputable section
open Classical
open Real (log exp)

def box (n : ℕ) := (2:ℝ)^n
set_option maxHeartbeats 4000000 in
lemma pos (n : ℕ) : 0 < box n := by unfold box; positivity
set_option maxHeartbeats 4000000 in
lemma base (n : ℕ) : 1 ≤ box n := one_le_pow₀ (by norm_num)
@[simp] lemma zero : box 0 = 1 := by simp [box]
@[simp] lemma one : box 1 = 2 := by simp [box]
set_option maxHeartbeats 4000000 in
lemma add (m n : ℕ) : box (m+n) = box m * box n := pow_add .. 
set_option maxHeartbeats 4000000 in
lemma mul (m n : ℕ) : box (m*n) = (box m)^n := pow_mul ..
set_option maxHeartbeats 4000000 in
lemma expo (n : ℕ) : exp (log 2*n) = box n := by
  rw [mul_comm,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rfl

variable {m n k a b : ℕ} {x y z u v : ℝ}
set_option maxHeartbeats 4000000 in
lemma mono (h : m ≤ n) : box m ≤ box n :=
  pow_le_pow_right₀ (by norm_num) h
set_option maxHeartbeats 4000000 in
lemma antitone (h : m ≤ n) : (box n)⁻¹ ≤ (box m)⁻¹ :=
  (inv_le_inv₀ (pos n) (pos m)).mpr (mono h)

set_option maxHeartbeats 4000000 in
lemma unbounded (x : ℝ) : ∃ n : ℕ, x ≤ box n := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt x (by norm_num : (1:ℝ)<2)
  exact ⟨n,hn.le⟩

set_option maxHeartbeats 4000000 in
lemma increase (h : m ≤ n) : ∃ t : ℤ, box n = box m * t := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨2^k,by rw [add];simp [box]⟩

def Short (n : ℕ) (x : ℝ) := |x| ≤ box n ∧ ∃ z : ℤ, box n * x = z

set_option maxHeartbeats 4000000 in
lemma Short.mono (h : Short n x) (hn : n ≤ m) : Short m x := by
  obtain ⟨i,hi⟩ := h.2
  obtain ⟨t,ht⟩ := increase hn
  exact ⟨h.1.trans (Dyad.mono hn),i*t,by rw [Int.cast_mul,ht,← hi];ring⟩

set_option maxHeartbeats 4000000 in
lemma Short.prod (h : Short n x) (g : Short m y) : Short (n+m) (x*y) := by
  obtain ⟨i,hi⟩ := h.2
  obtain ⟨j,hj⟩ := g.2
  refine ⟨?_,i*j,?_⟩
  · rw [abs_mul,add]
    exact mul_le_mul h.1 g.1 (abs_nonneg _) (pos _).le
  rw [add,Int.cast_mul,← hi,← hj]
  ring

set_option maxHeartbeats 4000000 in
lemma Short.one (n : ℕ) : Short n 1 :=
  ⟨by simpa using base n,2^n,by simp [box]⟩

def Close (n : ℕ) (x y : ℝ) :=
  ∃ z : ℤ, |x - y - box n * z| ≤ (box n)⁻¹

set_option maxHeartbeats 4000000 in
lemma Close.refl (n : ℕ) (x : ℝ) : Close n x x :=
  ⟨0,by simpa using (inv_pos.mpr (pos n)).le⟩

set_option maxHeartbeats 4000000 in
lemma Close.mono (h : Close n x y) (k : m ≤ n) : Close m x y := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨t,ht⟩ := increase k
  refine ⟨t*z,?_⟩
  rw [Int.cast_mul,← mul_assoc,← ht]
  exact hz.trans (antitone k)

set_option maxHeartbeats 4000000 in
lemma merge {x y z : ℝ} (ha : m+1 ≤ n)
    (h : Close n x y) (g : Close n y z) : Close m x z := by
  obtain ⟨a,h⟩ := h.mono ha
  obtain ⟨b,g⟩ := g.mono ha
  rw [add,one,mul_inv_rev] at h g
  refine ⟨2*(a+b),?_⟩
  rw [Int.cast_mul,Int.cast_ofNat,Int.cast_add,show
    x-z-box m*(2*(a+b:ℝ)) = (x-y-box m*2*a)+(y-z-box m*2*b) by ring]
  exact (abs_add_le ..).trans ((add_le_add h g).trans (by linarith))

end
end Dyad
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise

def menus (S : Type) : Submonoid (Finset (Tile S)) where
  carrier := {v | v.Nonempty}
  one_mem' := ⟨1,Finset.mem_one.mpr rfl⟩
  mul_mem' := by
    rintro x y ⟨a,ha⟩ ⟨b,hb⟩
    exact ⟨_,Finset.mem_mul.mpr ⟨_,ha,_,hb,rfl⟩⟩

abbrev Menu (S : Type) := ↥(menus S)

namespace Menu
variable {S R T : Type} {A B : Menu S} {x : Tile S}

set_option maxHeartbeats 4000000 in
lemma nonempty (A : Menu S) : A.val.Nonempty := A.property

def alt (A B : Menu S) : Menu S := ⟨A.val ∪ B.val, (nonempty A).mono Finset.subset_union_left⟩

@[simp] lemma alt_val (A B : Menu S) : (alt A B).val = A.val ∪ B.val := rfl
set_option maxHeartbeats 4000000 in
lemma alt_alt (A : Menu S) : alt A A = A := Subtype.ext (Finset.union_idempotent _)
set_option maxHeartbeats 4000000 in
lemma alt_mul (A B C : Menu S) : alt A B * C = alt (A*C) (B*C) :=
  Subtype.ext Finset.union_mul
set_option maxHeartbeats 4000000 in
lemma alt_assoc (A B C : Menu S) : alt (alt A B) C = alt A (alt B C) :=
  Subtype.ext (Finset.union_assoc _ _ _)
set_option maxHeartbeats 4000000 in
lemma alt_comm (A B : Menu S) : alt A B = alt B A := Subtype.ext (Finset.union_comm _ _)

def just : Tile S →* Menu S where
  toFun x := ⟨{x},Finset.singleton_nonempty _⟩
  map_one' := Subtype.ext Finset.singleton_one
  map_mul' _ _ := Subtype.ext (Finset.singleton_mul_singleton _ _).symm

@[simp] lemma just_val (x : Tile S) : (just x).val = {x} := rfl

set_option maxHeartbeats 4000000 in
lemma of_finset (v : Finset (Tile S)) (h : v.Nonempty) : ∃ A : Menu S, A.val = v :=
  ⟨⟨v,h⟩,rfl⟩

def send (f : S → R) : Menu S →* Menu R where
  toFun A := ⟨A.val.image (Tile.send f),(nonempty A).image _⟩
  map_one' := Subtype.ext (by
    change Finset.image _ (1 : Finset (Tile S)) = (1 : Finset (Tile R))
    rw [← Finset.singleton_one,← Finset.singleton_one,Finset.image_singleton,map_one])
  map_mul' _ _ := Subtype.ext (Finset.image_mul _)

@[simp] lemma send_val (f : S → R) (A : Menu S) :
    (send f A).val = A.val.image (Tile.send f) := rfl

@[simp] lemma send_alt (f : S → R) (A B : Menu S) :
    send f (alt A B) = alt (send f A) (send f B) := Subtype.ext (Finset.image_union ..)

@[simp] lemma send_just (f : S → R) (x : Tile S) :
    send f (just x) = just (Tile.send f x) := Subtype.ext (Finset.image_singleton ..)

@[simp] lemma send_id (A : Menu S) : send id A = A := by
  apply Subtype.ext
  ext
  simp

set_option maxHeartbeats 4000000 in
lemma send_send (f : S → R) (g : R → T) (A : Menu S) :
    send g (send f A) = send (g ∘ f) A := by
  apply Subtype.ext
  rw [send_val,send_val,send_val,Finset.image_image]
  exact Finset.image_congr (fun ⦃x⦄ _ => Tile.send_send f g x)

end Menu

end
end Ledger
end

section
namespace Ledger.Menu
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
variable {S R T : Type} {A B C D : Menu S} {x y : Tile S} {m n : ℕ}

def Gives (A : Menu S) (x : Tile S) := ∃ y ∈ A.val, x ≤ y

def Refines (A B : Menu S) := ∀ x ∈ A.val, Gives B x

set_option maxHeartbeats 4000000 in
lemma mem_mul : x ∈ (A*B).val ↔ ∃ y ∈ A.val, ∃ z ∈ B.val, y*z = x :=
  Finset.mem_mul

set_option maxHeartbeats 4000000 in
lemma mem_one : x ∈ (1 : Menu S).val ↔ x = 1 := Finset.mem_one

@[simp] lemma gives_just : Gives (just y) x ↔ x ≤ y := by simp [Gives]

@[simp] lemma gives_alt : Gives (alt A B) x ↔ Gives A x ∨ Gives B x := by
  simp only [Gives,alt_val,Finset.mem_union,or_and_right,exists_or]

set_option maxHeartbeats 4000000 in
lemma Gives.of_mem (h : x ∈ A.val) : Gives A x := ⟨x,h,le_rfl⟩

set_option maxHeartbeats 4000000 in
lemma Gives.weaker (h : Gives A x) (k : y ≤ x) : Gives A y := by
  obtain ⟨t,p,q⟩ := h
  exact ⟨_,p,k.trans q⟩

set_option maxHeartbeats 4000000 in
lemma Gives.minimum (A : Menu S) : Gives A 1 := by
  obtain ⟨t,p⟩ := nonempty A
  exact ⟨_,p,Tile.scalar t⟩

set_option maxHeartbeats 4000000 in
lemma Gives.mul (h : Gives A x) (k : Gives B y) : Gives (A*B) (x*y) := by
  obtain ⟨u,p,q⟩ := h
  obtain ⟨v,a,b⟩ := k
  exact ⟨_,mem_mul.mpr ⟨_,p,_,a,rfl⟩,Tile.pair_mono q b⟩

set_option maxHeartbeats 4000000 in
lemma Gives.pow (h : Gives A x) (n : ℕ) : Gives (A^n) (x^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact minimum _
  | succ n ih => simpa only [pow_succ] using ih.mul h

set_option maxHeartbeats 4000000 in
lemma Gives.up (h : Gives A x) (k : Refines A B) : Gives B x := by
  obtain ⟨u,p,q⟩ := h
  exact (k _ p).weaker q

set_option maxHeartbeats 4000000 in
lemma Gives.send (h : Gives A x) (f : S → R) :
    Gives (Menu.send f A) (Tile.send f x) := by
  obtain ⟨u,p,q⟩ := h
  exact ⟨_, Finset.mem_image.mpr ⟨_,p,rfl⟩,Tile.send_mono f q⟩

set_option maxHeartbeats 4000000 in
lemma Refines.incl (h : A.val ⊆ B.val) : Refines A B :=
  fun _ p => Gives.of_mem (h p)

set_option maxHeartbeats 4000000 in
lemma Refines.refl (A : Menu S) : Refines A A := incl (Finset.Subset.refl _)

set_option maxHeartbeats 4000000 in
lemma Refines.trans (h : Refines A B) (k : Refines B C) : Refines A C :=
  fun x p => (h x p).up k

set_option maxHeartbeats 4000000 in
lemma Refines.alt (h : Refines A B) (k : Refines C D) :
    Refines (Menu.alt A C) (Menu.alt B D) := by
  intro x hx
  exact gives_alt.mpr ((Finset.mem_union.mp hx).imp (h x) (k x))

set_option maxHeartbeats 4000000 in
lemma Refines.mul (h : Refines A B) (k : Refines C D) : Refines (A*C) (B*D) := by
  intro x hx
  obtain ⟨u,l,v,p,rfl⟩ := mem_mul.mp hx
  exact (h _ l).mul (k _ p)

set_option maxHeartbeats 4000000 in
lemma Refines.send (h : Refines A B) (f : S → R) :
    Refines (Menu.send f A) (Menu.send f B) := by
  intro x hx
  obtain ⟨u,l,rfl⟩ := Finset.mem_image.mp hx
  exact (h _ l).send f

set_option maxHeartbeats 4000000 in
lemma Refines.pow (h : Refines A B) (n : ℕ) : Refines (A^n) (B^n) := by
  induction n with
  | zero => rw [pow_zero,pow_zero]; exact refl _
  | succ n ih => simpa only [pow_succ] using ih.mul h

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

def Valid (D : Finset (ℕ × Tile S)) (A : Menu S) :=
  ∀ d ∈ D, 0 < d.1 ∧ Menu.Gives (A^d.1) d.2

inductive Word (D : Finset (ℕ × Tile S)) : ℕ → Tile S → Prop where
  | nil : Word D 0 1
  | step {m n : ℕ} {x y : Tile S} : Word D m x → (n,y) ∈ D → Word D (m+n) (x*y)

set_option maxHeartbeats 4000000 in
lemma Valid.reduce (h : Valid D A) (e : E ⊆ D) : Valid E A :=
  fun _ k => h _ (e k)

set_option maxHeartbeats 4000000 in
lemma Valid.up (h : Valid D A) (e : Menu.Refines A B) : Valid D B :=
  fun d k => ⟨(h d k).1, ((h _ k).2).up (e.pow _)⟩

set_option maxHeartbeats 4000000 in
lemma Valid.union (h : Valid D A) (g : Valid E A) : Valid (D ∪ E) A :=
  fun d k => (Finset.mem_union.mp k).elim (h d) (g d)

namespace Word

set_option maxHeartbeats 4000000 in
lemma atom (d : ℕ × Tile S) (hd : d ∈ D) : Word D d.1 d.2 := by
  simpa using (Word.nil.step (n:=d.1) (y:=d.2) hd)

set_option maxHeartbeats 4000000 in
lemma take (h : (n,x) ∈ D) : Word D n x := atom _ h

set_option maxHeartbeats 4000000 in
lemma mono (h : Word D n x) (e : D ⊆ E) : Word E n x := by
  induction h with
  | nil => exact nil
  | step _ k ih => exact ih.step (e k)

set_option maxHeartbeats 4000000 in
lemma join (h : Word D m x) (g : Word D n y) : Word D (m+n) (x*y) := by
  induction g with
  | nil => simpa
  | step _ k ih => simpa only [mul_assoc,add_assoc] using ih.step k

set_option maxHeartbeats 4000000 in
lemma power (h : Word D n x) (k : ℕ) : Word D (k*n) (x^k) := by
  induction k with
  | zero => simpa using (nil (D:=D))
  | succ k ih => simpa only [Nat.succ_mul,pow_succ] using ih.join h

set_option maxHeartbeats 4000000 in
lemma included (h : Word D n x) (k : ∀ d ∈ D, Word E d.1 d.2) : Word E n x := by
  induction h with
  | nil => exact nil
  | step _ g ih => exact ih.join (k _ g)

set_option maxHeartbeats 4000000 in
lemma given (h : Word D n x) (hd : Valid D A) : Menu.Gives (A^n) x := by
  induction h with
  | nil => exact Menu.Gives.minimum _
  | step _ k ih => rw [pow_add]; exact ih.mul (hd _ k).2

set_option maxHeartbeats 4000000 in
lemma empty (h : Word ∅ n x) : n = 0 ∧ x = 1 := by
  cases h with
  | nil => exact ⟨rfl,rfl⟩
  | step _ k => exact (Finset.notMem_empty _ k).elim

set_option maxHeartbeats 4000000 in
lemma zero (h : Word D 0 x) (hd : Valid D A) : x = 1 := by
  generalize he : 0 = n at h
  cases h with
  | nil => rfl
  | @step m n _ _ _ k =>
    have hp : 0 < n := (hd _ k).1
    omega

set_option maxHeartbeats 4000000 in
lemma extract {d : ℕ × Tile S} (h : Word (insert d D) n x) :
    ∃ (a b : ℕ) (y : Tile S), n = a*d.1+b ∧ x = d.2^a*y ∧ Word D b y := by
  induction h with
  | nil => exact ⟨0,0,1,by simp,by simp,nil⟩
  | @step m i u v _ hi ih =>
    obtain ⟨a,b,y,rfl,rfl,hy⟩ := ih
    rcases Finset.mem_insert.mp hi with l|l
    · subst d
      exact ⟨a+1,b,y,by simp;ring,by simp [pow_succ];ac_rfl,hy⟩
    exact ⟨a,b+i,y*v,by rw [add_assoc],by rw [mul_assoc],hy.step l⟩

end Word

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

namespace Word

set_option maxHeartbeats 4000000 in
theorem chunks (D : Finset (ℕ × Tile S)) (k : ℕ) (hk : 0 < k) :
    ∃ L : ℕ, ∀ {n x}, Word D n x → ∃ (i j : ℕ) (y z : Tile S),
      n = k*i+j ∧ x = y^k*z ∧ Word D i y ∧ Word D j z ∧ j ≤ L := by
  induction D using Finset.induction_on with
  | empty =>
    refine ⟨0,fun h => ?_⟩
    obtain ⟨rfl,rfl⟩ := h.empty
    exact ⟨0,0,1,1,by simp,by simp,nil,nil,le_rfl⟩
  | @insert d D _ ih =>
    obtain ⟨L,hh⟩ := ih
    refine ⟨k*d.1+L,fun {n x} h => ?_⟩
    obtain ⟨a,b,u,hn,hx,hu⟩ := extract h
    obtain ⟨i,j,y,z,rfl,rfl,hy,hz,hl⟩ := hh hu
    have hd := atom d (Finset.mem_insert_self d D)
    refine ⟨(a/k)*d.1+i,(a % k)*d.1+j,d.2^(a/k)*y,d.2^(a % k)*z,?_,?_,
      (hd.power _).join (hy.mono (Finset.subset_insert ..)),
      (hd.power _).join (hz.mono (Finset.subset_insert ..)),?_⟩
    · rw [hn]
      conv_lhs => lhs; lhs; rw [← Nat.mod_add_div a k]
      ring
    · rw [hx,mul_pow,← pow_mul,mul_comm (a/k) k]
      conv_lhs => lhs; rw [← Nat.mod_add_div a k,pow_add]
      ac_rfl
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mod_lt a hk).le) hl

def values (D : Finset (ℕ × Tile S)) (L : ℕ) : Set (ℕ × Tile S) :=
  {t | Word D t.1 t.2 ∧ t.1 ≤ L}

set_option maxHeartbeats 4000000 in
lemma finite_values (hd : Valid D A) (L : ℕ) : (values D L).Finite := by
  induction D using Finset.induction_on with
  | empty =>
    refine (Set.finite_singleton (0,1)).subset ?_
    rintro ⟨n,x⟩ ⟨h,_⟩
    exact Prod.ext h.empty.1 h.empty.2
  | @insert d D _ ih =>
    have hh := ih (hd.reduce (Finset.subset_insert ..))
    let F := fun p : ℕ × (ℕ × Tile S) => (p.1*d.1+p.2.1,d.2^p.1*p.2.2)
    refine (((Set.finite_Iic L).prod hh).image F).subset ?_
    rintro ⟨n,x⟩ ⟨h,hL⟩
    obtain ⟨a,b,v,he,hx,g⟩ := extract h
    have hm : a ≤ a*d.1 := Nat.le_mul_of_pos_right a (hd _ (Finset.mem_insert_self ..)).1
    change n = _ at he
    change n ≤ _ at hL
    exact ⟨⟨a,⟨b,v⟩⟩,⟨show a ≤ L by omega,g,show b ≤ L by omega⟩,Prod.ext he.symm hx.symm⟩

end Word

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

variable {X Y : Type} [Finite X] [Finite Y] {P : Board S X} {Q : Board S Y}
    {f : X → ℤ} {g : Y → ℤ}

def Outputs (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) (f : X → ℤ) :=
  ∀ h : f ≠ 0, Word D n (Tile.make ⟨X,P,f,h⟩)

set_option maxHeartbeats 4000000 in
lemma Outputs.zero (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) :
    Outputs D n P 0 := fun h => (h rfl).elim

@[simp] lemma outputs_pack {U : Pack S} : Outputs D n U.B U.x ↔ Word D n (Tile.make U) :=
  ⟨fun h => h U.live,fun h _ => h⟩

set_option maxHeartbeats 4000000 in
lemma Outputs.mono (h : Outputs D n P f) (hd : D ⊆ E) :
    Outputs E n P f := fun l => (h l).mono hd

set_option maxHeartbeats 4000000 in
lemma Outputs.back (h : Outputs D n Q g) {e : X ≃ Y}
    (he : ∀ s a b, P.rel s a b ↔ Q.rel s (e a) (e b))
    (hf : ∀ x, f x = g (e x)) : Outputs D n P f := by
  intro k
  have l : g ≠ 0 := by
    intro t
    exact k (funext fun x => (hf x).trans (congrFun t _))
  have hr : Pack.Rename (S:=S) ⟨X,P,f,k⟩ ⟨Y,Q,g,l⟩ := ⟨e,he,hf⟩
  rw [Tile.make_eq.mpr hr]
  exact h l

set_option maxHeartbeats 4000000 in
lemma Outputs.join (h : Outputs D n P f) (k : Outputs D m Q g) :
    Outputs D (n+m) (P.prod Q) (tmul f g) := by
  intro l
  have u : f ≠ 0 := by rintro rfl;exact l (by ext; simp)
  have v : g ≠ 0 := by rintro rfl;exact l (by ext; simp)
  exact (h u).join (k v)

set_option maxHeartbeats 4000000 in
lemma Outputs.rename {U V : Pack S} (h : U.Rename V) (f : V.X → ℤ)
    (k : Outputs D n V.B f) : ∃ e : U.X ≃ V.X, (∀ x, U.x x = V.x (e x)) ∧
      Outputs D n U.B (f ∘ e) := by
  obtain ⟨e,a,b⟩ := h
  exact ⟨e,b,k.back (e:=e) a (fun _ => rfl)⟩

set_option maxHeartbeats 4000000 in
lemma Outputs.identity (D : Finset (ℕ × Tile S)) :
    Outputs D 0 (Pack.idle S).B (Pack.idle S).x := outputs_pack.mpr Word.nil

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

def Approx (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) (f : X → ℤ)
    (a b : ℕ) (r : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (u : I → ℝ) (x : I → X → ℤ),
    (Fintype.card I:ℝ) ≤ r ∧ (∀ i, Short b (u i)) ∧ (∀ i, Outputs D n P (x i)) ∧
    ∀ j, Close a (f j) (∑ i, u i * (x i j : ℝ))

namespace Approx

set_option maxHeartbeats 4000000 in
lemma unit (q : Outputs D n P f) (a b : ℕ) (h : 1 ≤ r) :
    Approx D n P f a b r := by
  refine ⟨Unit,inferInstance,fun _ => 1,fun _ => f,by simpa using h,
    fun _ => Short.one _,fun _ => q,fun j => ?_⟩
  simp [Close.refl]

set_option maxHeartbeats 4000000 in
lemma zero (D : Finset (ℕ × Tile S)) (n : ℕ) (P : Board S X) (a b : ℕ)
    (h : 1 ≤ r) : Approx D n P 0 a b r := unit (Outputs.zero D n P) a b h

set_option maxHeartbeats 4000000 in
lemma weaken (h : Approx D n P f a b r) (hd : D ⊆ E) (ha : c ≤ a)
    (hb : b ≤ d) (hr : r ≤ s) :
    Approx E n P f c d s := by
  obtain ⟨I,F,u,x,l,m,p,q⟩ := h
  exact ⟨I,F,u,x,l.trans hr,fun i => (m i).mono hb,fun i => (p i).mono hd,
    fun j => (q j).mono ha⟩

set_option maxHeartbeats 4000000 in
lemma back (h : Approx D n Q g a b r) {e : X ≃ Y}
    (he : ∀ t i j, P.rel t i j ↔ Q.rel t (e i) (e j))
    (hf : ∀ i, f i = g (e i)) :
    Approx D n P f a b r := by
  obtain ⟨I,F,u,x,l,m,p,q⟩ := h
  exact ⟨I,F,u,fun i => x i ∘ e,l,m,fun i => (p i).back he (fun _ => rfl),
    fun j => by rw [hf];exact q (e j)⟩

set_option maxHeartbeats 4000000 in
lemma same {U V : Pack S} (h : Approx D n V.B V.x a b r)
    (e : Tile.make U = Tile.make V) : Approx D n U.B U.x a b r := by
  obtain ⟨i,k,l⟩ := Tile.make_eq.mp e
  exact h.back k l

end Approx

end
end Ledger
end

section
namespace Dyad
noncomputable section
open Classical
open Real (log exp)

variable {m n k : ℕ} {x y a b : ℝ}

set_option maxHeartbeats 4000000 in
lemma Close.scale (h : Close (n+m) x y) (q : Short m a) :
    Close n (a*x) (a*y) := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨w,hw⟩ := q.2
  refine ⟨w*z,?_⟩
  rw [Int.cast_mul,← hw,show a*x-a*y-box n*(box m*a*z) =
    a*(x-y-box (n+m)*z) by rw [add];ring,abs_mul]
  exact (mul_le_mul q.1 hz (abs_nonneg _) (pos _).le).trans
    (by rw [add,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (pos m).ne',one_mul])

set_option maxHeartbeats 4000000 in
lemma sum_bound {I : Type} [Fintype I] {x y : I → ℝ}
    (hc : (Fintype.card I:ℝ) ≤ box k)
    (h : ∀ i, Close (n+k) (x i) (y i)) :
    Close n (∑ i, x i) (∑ i, y i) := by
  unfold Close at h
  choose z hz using h
  refine ⟨(2:ℤ)^k * ∑ i, z i,?_⟩
  have he : box n * (((2:ℤ)^k * ∑ i, z i : ℤ) : ℝ) =
      ∑ i, box (n+k) * z i := by
    rw [← Finset.mul_sum,add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_sum,mul_assoc]
    rfl
  rw [he,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply (Finset.sum_le_sum (fun i _ => hz i)).trans
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  apply (mul_le_mul_of_nonneg_right hc (inv_pos.mpr (pos (n+k))).le).trans
  rw [add,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (pos k).ne',one_mul]

set_option maxHeartbeats 4000000 in
lemma zero_of_equal (n : ℕ) (h : x = y) : Close n x y := h ▸ Close.refl n _

set_option maxHeartbeats 4000000 in
lemma round (x : ℝ) (m : ℕ) {b : ℕ} (h : |x| ≤ box b) :
    ∃ y, Short (m+b+1) y ∧ |x-y| ≤ (box m)⁻¹ := by
  let z := ⌊box m * x⌋
  let y := (z:ℝ)/box m
  have hm := pos m
  have he : box m * y = z := mul_div_cancel₀ _ hm.ne'
  have ha : |x-y| ≤ (box m)⁻¹ := by
    rw [← one_div,le_div_iff₀ hm,mul_comm,← abs_of_pos hm,← abs_mul,
      mul_sub,he,abs_of_nonneg (sub_nonneg.mpr (Int.floor_le _))]
    linarith only [show box m * x < (z:ℝ) + 1 from Int.lt_floor_add_one _]
  refine ⟨y,⟨?_,?_⟩,ha⟩
  · have hb : (box m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (base _)
    calc
      _ ≤ |x| + |x-y| := by simpa using abs_sub (x) (x-y)
      _ ≤ box b + box b := add_le_add h (ha.trans (hb.trans (base b)))
      _ ≤ box (m+b+1) := by rw [add (m+b) 1,one]; linarith [mono (Nat.le_add_left b m)]
  obtain ⟨t,ht⟩ := increase (show m ≤ m+b+1 by omega)
  exact ⟨t*z,by rw [ht,Int.cast_mul,← he];ring⟩

end
end Dyad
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
lemma sub {k : ℕ} (q : Approx D n P f (a+1) b r) (hr : r ≤ box k) (hs : 0 ≤ s)
    (t : ∀ y : X → ℤ, Outputs D n P y → Approx E n P y (a+1+k+b) c s) :
    Approx E n P f a (b+c) (r*s) := by
  obtain ⟨I,F,u,x,hi,hu,hx,hw⟩ := q
  have g := fun i => t (x i) (hx i)
  unfold Approx at g
  choose J G v y hj hv hy hz using g
  let : ∀ i, Fintype (J i) := G
  refine ⟨Σ i, J i, inferInstance, fun w => u w.1 * v w.1 w.2,
    fun w => y w.1 w.2,?_,fun w => (hu w.1).prod (hv w.1 w.2),
    fun w => hy w.1 w.2,fun j => ?_⟩
  · rw [Fintype.card_sigma,Nat.cast_sum]
    calc
      _ ≤ ∑ _ : I, s := Finset.sum_le_sum (fun i _ => hj i)
      _ = (Fintype.card I:ℝ)*s := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hi hs
  rw [Fintype.sum_sigma]
  apply Dyad.merge (le_refl _) (hw j)
  apply Dyad.sum_bound (k:=k) (hi.trans hr)
  intro i
  simp only [mul_assoc,← Finset.mul_sum]
  exact (hz i j).scale (hu i)

set_option maxHeartbeats 4000000 in
lemma natural {U : Pack S} (q : Approx D n U.B U.x a b r)
    (h : x = Tile.make U) :
    Approx D n x.read.B x.read.x a b r :=
  q.same ((Tile.make_read _).trans h)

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

def Run (D E : Finset (ℕ × Tile S)) (n a b : ℕ) (r : ℝ) :=
  ∀ (X : Type) [Finite X] (P : Board S X) (f : X → ℤ),
    Outputs D n P f → Approx E n P f a b r

def Sim (A B : Menu S) : Prop :=
  ∀ D, Valid D A → ∀ ε : ℝ, 0 < ε → ∀ a : ℕ,
  ∃ E, Valid E B ∧ ∃ b : ℕ, ∀ᶠ n : ℕ in atTop, Run D E n (a*n) (b*n) (exp (ε*n))

set_option maxHeartbeats 4000000 in
lemma Sim.basic (h : Menu.Refines A B) : Sim A B := by
  intro D hd ε he a
  refine ⟨D,hd.up h,0,Eventually.of_forall fun n X _ P f t => ?_⟩
  exact Approx.unit t _ _ (Real.one_le_exp (by positivity))

set_option maxHeartbeats 4000000 in
lemma run_of_packs (hr : 1 ≤ r)
    (h : ∀ U : Pack S, Word D n (Tile.make U) → Approx E n U.B U.x a b r) :
    Run D E n a b r := by
  intro X _ P x hx
  by_cases k : x = 0
  · rw [k]
    exact Approx.zero _ _ _ _ _ hr
  exact h ⟨X,P,x,k⟩ (hx k)

set_option maxHeartbeats 4000000 in
lemma Sim.trans {C : Menu S} (h : Sim A B) (k : Sim B C) : Sim A C := by
  intro D hd ε he a
  let δ := min (ε/2) (log 2)
  have hδ : 0 < δ := lt_min (half_pos he) (Real.log_pos (by norm_num))
  obtain ⟨E,hE,b,hb⟩ := h D hd δ hδ (a+1)
  obtain ⟨F,hF,c,hc⟩ := k E hE δ hδ (a+1+1+b)
  refine ⟨F,hF,b+c,?_⟩
  filter_upwards [hb,hc,eventually_ge_atTop 1] with n hn hm hp
  intro X _ Q g hg
  have h₁ : a*n+1 ≤ (a+1)*n := by rw [Nat.succ_mul];omega
  have h₂ : a*n+1+n+b*n ≤ (a+1+1+b)*n := by
    rw [Nat.add_mul,Nat.succ_mul,Nat.succ_mul]
    omega
  have t : exp (δ*n) ≤ box n := by
    rw [← Dyad.expo]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right ..) (by positivity))
  have l := (hn X Q g hg).weaken (Finset.Subset.refl E) h₁ le_rfl le_rfl
  have u := l.sub (s:=exp (δ*n)) (c:=c*n) t (Real.exp_pos _).le (fun y ky =>
    (hm _ Q y ky).weaken (Finset.Subset.refl F) h₂ le_rfl le_rfl)
  rw [Nat.add_mul]
  refine u.weaken (Finset.Subset.refl F) le_rfl le_rfl ?_
  rw [← Real.exp_add,← add_mul]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by
    linarith only [show δ ≤ ε/2 from min_le_left ..]) (by positivity))

end
end Ledger
end

section
namespace Arbiter
noncomputable section
open Classical
open Real (log exp)

variable {A : Type*} [CommMonoid A]

structure Rules (join : A → A → A) (r : A → A → Prop) : Prop where
  same (x : A) : r x x
  pass {x y z : A} : r x y → r y z → r x z
  put {x y : A} (z : A) : r x y → r (x*z) (y*z)
  cases (x y z w : A) : r (join x y * z) w ↔ r (x*z) w ∧ r (y*z) w

def Stable (r : A → A → Prop) : Prop :=
  ∀ {x y z : A}, r (x*z) (y*z) → r x y

def close (r : A → A → Prop) (x y : A) : Prop := ∃ z, r (x*z) (y*z)

def Signed (r : A → A → Prop) (u v x y : A) : Prop :=
  ∃ n : ℕ, r (x*u^n) (y*v^n)

variable {r : A → A → Prop} {J : A → A → A}
namespace Rules
variable (s : Rules J r)
include s

set_option maxHeartbeats 4000000 in
lemma left {x y : A} (z : A) (h : r x y) : r (z*x) (z*y) := by
  simpa only [mul_comm z] using s.put z h

set_option maxHeartbeats 4000000 in
lemma mul {a b x y : A} (hab : r a b) (hx : r x y) : r (a*x) (b*y) :=
  s.pass (s.put x hab) (s.left b hx)

set_option maxHeartbeats 4000000 in
lemma power {a b : A} (h : r a b) (n : ℕ) : r (a^n) (b^n) := by
  induction n with
  | zero => simpa using s.same 1
  | succ n ih => simpa [pow_succ] using s.mul ih h

set_option maxHeartbeats 4000000 in
lemma sup (x y w : A) : r (J x y) w ↔ r x w ∧ r y w := by
  simpa using s.cases x y 1 w

set_option maxHeartbeats 4000000 in
lemma first (x y : A) : r x (J x y) :=
  ((s.sup x y _).mp (s.same _)).1

set_option maxHeartbeats 4000000 in
lemma second (x y : A) : r y (J x y) :=
  ((s.sup x y _).mp (s.same _)).2

set_option maxHeartbeats 4000000 in
lemma into {x y : A} (h : r x y) : close r x y := ⟨1,s.put 1 h⟩

set_option maxHeartbeats 4000000 in
lemma extend (x y z : A) {u : A} (h : r (x*u) (y*u)) :
    r (x*(u*z)) (y*(u*z)) := by simpa only [mul_assoc] using s.put z h

set_option maxHeartbeats 4000000 in
lemma closed : Rules J (close r) where
  same x := s.into (s.same x)
  pass := by
    rintro x y z ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u*v,s.pass (s.extend _ _ v hu) (by rw [mul_comm u v]; exact s.extend _ _ u hv)⟩
  put := by
    rintro x y z ⟨u,h⟩
    refine ⟨u,?_⟩
    simpa only [mul_right_comm _ u z] using s.put z h
  cases := by
    intro x y z w
    constructor
    · rintro ⟨d,h⟩
      rw [mul_assoc,s.cases,← mul_assoc,← mul_assoc] at h
      exact ⟨⟨d,h.1⟩,⟨d,h.2⟩⟩
    rintro ⟨⟨u,h⟩,⟨v,k⟩⟩
    refine ⟨u*v,?_⟩
    rw [mul_assoc,s.cases,← mul_assoc x z (u*v),← mul_assoc y z (u*v)]
    exact ⟨s.extend _ _ v h,by rw [mul_comm u v]; exact s.extend _ _ u k⟩
end Rules

set_option maxHeartbeats 4000000 in
lemma close_stable (r : A → A → Prop) : Stable (close r) := by
  rintro x y z ⟨u,h⟩
  exact ⟨z*u, by simpa only [mul_assoc] using h⟩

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

structure UnitRules (r : A → A → Prop) (u : A) : Prop where
  one (x : A) : r 1 x
  cap (x : A) : ∃ n : ℕ, r x (u^n)

set_option maxHeartbeats 4000000 in
lemma UnitRules.more (h : UnitRules r u) {p : A → A → Prop} (hp : r ≤ p) :
    UnitRules p u where
  one x := hp _ _ (h.one x)
  cap x := by
    obtain ⟨m,k⟩ := h.cap x
    exact ⟨m,hp _ _ k⟩

structure Ordered (J : A → A → A) (r : A → A → Prop) (u : A) : Prop
    extends Rules J r, UnitRules r u where
  stable : Stable r
  linear (x y : A) : r x y ∨ r y x
  strict : ¬ r u 1

def below (r : A → A → Prop) (u x : A) : Set ℝ :=
  {a | ∃ m n : ℕ, 0 < n ∧ r (u^m) (x^n) ∧ a = (m:ℝ)/n}

def grade (r : A → A → Prop) (u x : A) := sSup (below r u x)

namespace Ordered
variable (s : Ordered J r u)
include s

set_option maxHeartbeats 4000000 in
lemma mono_pow (x : A) {m n : ℕ} (h : m ≤ n) : r (x^m) (x^n) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  simpa [pow_add] using s.left (x^m) (s.one (x^k))

set_option maxHeartbeats 4000000 in
lemma pow_bound {m n : ℕ} (h : r (u^m) (u^n)) : m ≤ n := by
  by_contra! e
  have k := s.pass (s.mono_pow u (show n+1 ≤ m from e)) h
  rw [pow_succ'] at k
  exact s.strict (s.stable (z:=u^n) (by simpa using k))

set_option maxHeartbeats 4000000 in
lemma bottom (x : A) : (0:ℝ) ∈ below r u x :=
  ⟨0,1,by decide,by simpa using s.one x,by norm_num⟩

set_option maxHeartbeats 4000000 in
lemma upper {m n : ℕ} (hn : 0 < n) (h : r (x^n) (u^m)) :
    (m:ℝ)/n ∈ upperBounds (below r u x) := by
  rintro z ⟨i,j,hj,f,rfl⟩
  have a := s.power f n
  have b := s.power h j
  rw [← pow_mul,← pow_mul] at a b
  rw [mul_comm j n] at a
  have t := s.pow_bound (s.pass a b)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast t

set_option maxHeartbeats 4000000 in
lemma bounded (x : A) : BddAbove (below r u x) := by
  obtain ⟨l,h⟩ := s.cap x
  exact ⟨_,s.upper (n:=1) (by decide) (by simpa using h)⟩

set_option maxHeartbeats 4000000 in
lemma grade_lo {m n : ℕ} (hn : 0 < n) (h : r (u^m) (x^n)) :
    (m:ℝ) ≤ n * grade r u x := by
  rw [← div_le_iff₀' (show 0 < (n:ℝ) by positivity)]
  exact le_csSup (s.bounded x) ⟨m,n,hn,h,rfl⟩

set_option maxHeartbeats 4000000 in
lemma grade_hi {m n : ℕ} (hn : 0 < n) (h : r (x^n) (u^m)) :
    (n:ℝ) * grade r u x ≤ m := by
  rw [← le_div_iff₀' (show 0 < (n:ℝ) by positivity)]
  exact csSup_le ⟨0,s.bottom x⟩ (fun _ h' => s.upper hn h h')

set_option maxHeartbeats 4000000 in
lemma adjacent (x : A) (n : ℕ) :
    ∃ m : ℕ, r (u^m) (x^n) ∧ r (x^n) (u^(m+1)) := by
  let M := {m : ℕ | r (u^m) (x^n)}
  have hn : M.Nonempty := ⟨0,by simpa [M] using s.one (x^n)⟩
  obtain ⟨l,h⟩ := s.cap (x^n)
  have hb : BddAbove M := ⟨l,fun i e => s.pow_bound (s.pass e h)⟩
  refine ⟨sSup M,Nat.sSup_mem hn hb,?_⟩
  exact (s.linear _ _).resolve_right (fun e =>
    (Nat.not_succ_le_self (sSup M)) (le_csSup hb (show sSup M + 1 ∈ M from e)))

end Ordered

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

structure RealRule (J : A → A → A) (r : A → A → Prop) (u : A) (p : A → ℝ) : Prop where
  unit : p u = 1
  positive (x : A) : 0 ≤ p x
  order {x y : A} : r x y → p x ≤ p y
  times (x y : A) : p (x*y) = p x + p y
  either (x y : A) : p (J x y) = max (p x) (p y)

set_option maxHeartbeats 4000000 in
lemma tiny {a b : ℝ} (h : ∀ n : ℕ, 0 < n → n*a ≤ n*b+2) : a ≤ b := by
  by_contra! g
  obtain ⟨n,e⟩ := exists_nat_gt (2/(a-b))
  have hn : 0 < (n:ℝ) := lt_trans (by exact div_pos (by norm_num) (sub_pos.mpr g)) e
  rw [div_lt_iff₀ (sub_pos.mpr g)] at e
  linarith only [e,h n (by exact_mod_cast hn)]

namespace Ordered
variable (s : Ordered J r u)
include s

set_option maxHeartbeats 4000000 in
lemma increasing (h : r x y) : grade r u x ≤ grade r u y := by
  refine csSup_le_csSup (s.bounded y) ⟨_,s.bottom x⟩ ?_
  rintro z ⟨m,n,hn,q,rfl⟩
  exact ⟨m,n,hn,s.pass q (s.power h n),rfl⟩

set_option maxHeartbeats 4000000 in
lemma bound (x y : A) (n : ℕ) (hn : 0 < n) :
    (n:ℝ)*grade r u (x*y) ≤ n*(grade r u x + grade r u y) + 2 ∧
    (n:ℝ)*(grade r u x + grade r u y) ≤ n*grade r u (x*y) + 2 := by
  obtain ⟨m,h,k⟩ := s.adjacent x n
  obtain ⟨l,q,t⟩ := s.adjacent y n
  have a := s.mul h q
  have b := s.mul k t
  rw [← pow_add,← mul_pow] at a b
  have ea := s.grade_lo hn a
  have eb := s.grade_hi hn b
  have ek := s.grade_hi hn k
  have et := s.grade_hi hn t
  push_cast at ea eb ek et
  constructor
  · linarith only [eb,s.grade_lo hn h,s.grade_lo hn q]
  · linarith only [ea,ek,et]

set_option maxHeartbeats 4000000 in
lemma additive (x y : A) : grade r u (x*y) = grade r u x + grade r u y :=
  le_antisymm (tiny fun n hn => (s.bound x y n hn).1)
    (tiny fun n hn => (s.bound x y n hn).2)

set_option maxHeartbeats 4000000 in
theorem price : RealRule J r u (grade r u) where
  unit := by
    have h := s.same (u^1)
    exact le_antisymm (by simpa using s.grade_hi (n:=1) (by decide) h)
      (by simpa using s.grade_lo (n:=1) (by decide) h)
  positive x := le_csSup (s.bounded x) (s.bottom x)
  order := s.increasing
  times := s.additive
  either x y := by
    refine le_antisymm ?_ (max_le (s.increasing (s.first x y))
      (s.increasing (s.second x y)))
    rcases s.linear x y with h|h
    · exact (s.increasing ((s.sup _ _ _).mpr ⟨h,s.same _⟩)).trans (le_max_right ..)
    exact (s.increasing ((s.sup _ _ _).mpr ⟨s.same _,h⟩)).trans (le_max_left ..)

end Ordered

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

set_option maxHeartbeats 4000000 in
lemma sign_in (u v : A) (h : r a b) : Signed r u v a b :=
  ⟨0,by simpa using h⟩

set_option maxHeartbeats 4000000 in
lemma sign_reverse (r : A → A → Prop) (s : Rules J r) (u v : A) :
    Signed r u v v u := ⟨1,by simpa only [pow_one,mul_comm v u] using s.same (v*u)⟩

set_option maxHeartbeats 4000000 in
lemma sign_stable (h : Stable r) (u v : A) : Stable (Signed r u v) := by
  rintro x y z ⟨n,k⟩
  refine ⟨n,h (z:=z) ?_⟩
  rwa [mul_right_comm x,mul_right_comm y] at k

namespace Rules
variable (s : Rules J r)
include s

set_option maxHeartbeats 4000000 in
lemma later {m n : ℕ} (hu : r u v) (h : r (x*u^m) (y*v^m)) (hn : m ≤ n) :
    r (x*u^n) (y*v^n) := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa only [pow_add,mul_assoc] using s.mul h (s.power hu l)

set_option maxHeartbeats 4000000 in
lemma sign (hu : r u v) : Rules J (Signed r u v) where
  same x := sign_in _ _ (s.same x)
  pass := by
    rintro x y z ⟨m,h⟩ ⟨n,k⟩
    refine ⟨m+n,?_⟩
    have a := s.put (u^n) h
    have b := s.put (v^m) k
    rw [mul_right_comm y] at b
    rw [mul_right_comm z] at b
    simpa only [mul_assoc,pow_add] using s.pass a b
  put := by
    rintro x y z ⟨n,h⟩
    refine ⟨n,?_⟩
    simpa only [mul_right_comm _ _ z] using s.put z h
  cases := by
    intro x y z w
    constructor
    · rintro ⟨n,h⟩
      rw [mul_assoc,s.cases,← mul_assoc x z,← mul_assoc y z] at h
      exact ⟨⟨n,h.1⟩,⟨n,h.2⟩⟩
    rintro ⟨⟨m,h⟩,⟨n,k⟩⟩
    refine ⟨max m n,?_⟩
    rw [mul_assoc,s.cases,← mul_assoc x z,← mul_assoc y z]
    exact ⟨s.later hu h (le_max_left ..),s.later hu k (le_max_right ..)⟩

set_option maxHeartbeats 4000000 in
lemma absorb (hc : Stable r) (u v : A) (m n : ℕ)
    (ha : r (a*u^m) (b*(J u v)^m)) (hb : r (a*v^n) (b*(J u v)^n)) : r a b := by
  induction m generalizing a b n with
  | zero => simpa using ha
  | succ m hi =>
    induction n generalizing a b with
    | zero => simpa using hb
    | succ n hj =>
      apply hc (z:=J u v)
      rw [mul_comm a, s.cases,mul_comm u a,mul_comm v a]
      constructor
      · apply hi (n:=n+1)
        · simpa only [pow_succ',mul_assoc] using ha
        · simpa only [mul_right_comm _ _ u,mul_right_comm _ _ (J u v)] using
            s.mul hb (s.first u v)
      · apply hj
        · simpa only [mul_right_comm _ _ v,mul_right_comm _ _ (J u v)] using
            s.mul ha (s.second u v)
        · simpa only [pow_succ',mul_assoc] using hb

set_option maxHeartbeats 4000000 in
lemma choice (hc : Stable r) (h : ¬r a b) (u v : A) :
    ¬ Signed r u (J u v) a b ∨ ¬ Signed r v (J u v) a b := by
  by_contra! hn
  obtain ⟨⟨m,p⟩,⟨n,q⟩⟩ := hn
  exact h (s.absorb hc u v m n p q)

end Rules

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

def permits (J : A → A → A) (a b : A) : Set (A → A → Prop) :=
  {p | Rules J p ∧ Stable p ∧ ¬p a b}

set_option maxHeartbeats 4000000 in
lemma join_chain {c : Set (A → A → Prop)} (hs : c ⊆ permits J a b)
    (hd : DirectedOn (· ≤ ·) c) (hn : c.Nonempty) :
    (fun x y => ∃ p ∈ c, p x y) ∈ permits J a b := by
  obtain ⟨p,hp⟩ := hn
  refine ⟨⟨fun x => ⟨p,hp,(hs hp).1.same x⟩,?_,?_,?_⟩,?_,?_⟩
  · rintro x y z ⟨s,h,q⟩ ⟨t,g,k⟩
    obtain ⟨d,e,u,v⟩ := hd s h t g
    exact ⟨d,e,(hs e).1.pass (u x y q) (v y z k)⟩
  · rintro x y z ⟨s,h,q⟩
    exact ⟨s,h,(hs h).1.put z q⟩
  · intro x y z w
    constructor
    · rintro ⟨s,h,q⟩
      obtain ⟨r,t⟩ := ((hs h).1.cases _ _ _ _).mp q
      exact ⟨⟨s,h,r⟩,⟨s,h,t⟩⟩
    rintro ⟨⟨s,h,q⟩,⟨t,g,k⟩⟩
    obtain ⟨d,e,u,v⟩ := hd s h t g
    exact ⟨d,e,((hs e).1.cases _ _ _ _).mpr ⟨u _ _ q,v _ _ k⟩⟩
  · rintro x y z ⟨s,h,q⟩
    exact ⟨s,h,(hs h).2.1 q⟩
  · rintro ⟨s,h,q⟩
    exact (hs h).2.2 q

set_option maxHeartbeats 4000000 in
theorem linearly_extend (s : Rules J r) (hc : Stable r) (h : ¬ r a b) :
    ∃ p, r ≤ p ∧ Rules J p ∧ Stable p ∧ (∀ x y : A, p x y ∨ p y x) ∧ ¬p a b := by
  have hr : r ∈ permits J a b := ⟨s,hc,h⟩
  obtain ⟨p,hrp,hp⟩ := zorn_le_nonempty₀ (permits J a b)
    (fun c hs k y hy => ⟨_,join_chain hs k.directedOn ⟨y,hy⟩,
      fun t ht x z q => ⟨t,ht,q⟩⟩) r hr
  obtain ⟨l,g,k⟩ := hp.prop
  refine ⟨p,hrp,l,g,?_,k⟩
  intro x y
  have aux (u v : A) (hu : p u v) (q : ¬ Signed p u v a b) : p v u := by
    have hq : Signed p u v ∈ permits J a b := ⟨l.sign hu,sign_stable g u v,q⟩
    have lim : Signed p u v ≤ p := hp.le_of_ge hq (fun _ _ e => sign_in _ _ e)
    exact lim _ _ (sign_reverse _ l _ _)
  rcases l.choice g k x y with h|h
  · exact Or.inr (l.pass (l.second x y) (aux _ _ (l.first x y) h))
  · exact Or.inl (l.pass (l.first x y) (aux _ _ (l.second x y) h))

end
end Arbiter
end
