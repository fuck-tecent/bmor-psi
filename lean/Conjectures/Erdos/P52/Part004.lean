import Mathlib
import Conjectures.Erdos.P52.Part000
import Conjectures.Erdos.P52.Part001
import Conjectures.Erdos.P52.Part002
import Conjectures.Erdos.P52.Part003

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

set_option maxHeartbeats 4000000 in
lemma slope (h : ∀ n : ℕ, n*a ≤ n*b+c) : a ≤ b := by
  by_contra! g
  obtain ⟨n,hn⟩ := exists_nat_gt (c/(a-b))
  linarith only [h n,(div_lt_iff₀ (sub_pos.mpr g)).mp hn]

variable (p : Tariff S) [Finite J] (u : J → S)

set_option maxHeartbeats 4000000 in
lemma diag_mono [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] {m n : ℕ}
    (h : (m:ℝ)*log (Nat.card X) ≤ (n:ℝ)*log (Nat.card Y)) :
    (m:ℝ)*p.tile (Tile.diag u X) ≤ (n:ℝ)*p.tile (Tile.diag u Y) := by
  rw [← p.tile_pow,← p.tile_pow,Tile.diag_power,Tile.diag_power]
  apply p.tile_mono
  apply Tile.diag_label_le
  rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_fin]
  have h' := Real.exp_le_exp.mpr h
  rw [Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (by exact_mod_cast (Nat.card_pos (α:=X))),
    Real.exp_log (by exact_mod_cast (Nat.card_pos (α:=Y)))] at h'
  exact_mod_cast h'

set_option maxHeartbeats 4000000 in
lemma diag_log (X : Type) [Finite X] [Nonempty X] :
    p.tile (Tile.diag u X) = p.tile (Tile.diag u (Fin 2)) / log 2 * log (Nat.card X) := by
  let e := log (Nat.card X)
  let d := p.tile (Tile.diag u (Fin 2))
  have he : 0 ≤ e := Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=X)))
  have hd : 0 ≤ d := p.tile_pos _
  have h2 : 0 < log 2 := Real.log_pos (by norm_num)
  have h (n : ℕ) :
      (n:ℝ)*p.tile (Tile.diag u X) ≤ n*(d/log 2*e)+d ∧
      (n:ℝ)*(d/log 2*e) ≤ n*p.tile (Tile.diag u X)+d := by
    let k := ⌊(n:ℝ)*e/log 2⌋₊
    have hk : (k:ℝ) ≤ n*e/log 2 := Nat.floor_le (by positivity)
    have hl : n*e/log 2 < k+1 := Nat.lt_floor_add_one _
    have w : log (Nat.card (Fin 2)) = log 2 := by simp
    have q := p.diag_mono u (X:=Fin 2) (Y:=X) (m:=k) (n:=n)
      (by rw [w]; exact (le_div_iff₀ h2).mp hk)
    have t := p.diag_mono u (X:=X) (Y:=Fin 2) (m:=n) (n:=k+1)
      (by rw [w,Nat.cast_succ]; exact ((div_lt_iff₀ h2).mp hl).le)
    rw [Nat.cast_succ] at t
    change (k:ℝ)*d ≤ _ at q
    change _ ≤ ((k:ℝ)+1)*d at t
    simp only [div_eq_mul_inv] at hk hl ⊢
    constructor <;> linarith only [q,t,mul_le_mul_of_nonneg_right hk hd,
      mul_le_mul_of_nonneg_right hl.le hd]
  exact le_antisymm (slope fun n => (h n).1) (slope fun n => (h n).2)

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

variable (p : Tariff S)
def width (D : Finset S) :=
  p.tile (Tile.diag (Subtype.val : ↥D → S) (Fin 2)) / log 2

set_option maxHeartbeats 4000000 in
lemma width_pos (D : Finset S) : 0 ≤ p.width D :=
  div_nonneg (p.tile_pos _) (Real.log_nonneg (by norm_num))

set_option maxHeartbeats 4000000 in
lemma width_mono {D L : Finset S} (h : D.Nonempty) (k : D ⊆ L) :
    p.width D ≤ p.width L := by
  let := h.to_subtype
  let := (h.mono k).to_subtype
  unfold width
  refine div_le_div_of_nonneg_right (p.tile_mono (Tile.diag_sites ?_ _)) (by positivity)
  rintro _ ⟨x,rfl⟩
  exact ⟨⟨x,k x.property⟩,rfl⟩

set_option maxHeartbeats 4000000 in
lemma diag_width [Finite J] [Nonempty J] {D : Finset S} {u : J → S} (e : Set.range u = ↑D)
    (X : Type) [Finite X] [Nonempty X] :
    p.tile (Tile.diag u X) = p.width D * log (Nat.card X) := by
  have t : D.Nonempty := by
    obtain ⟨s,hs⟩ := Set.range_nonempty u
    exact ⟨s,e.le hs⟩
  let := t.to_subtype
  have g : Set.range (Subtype.val : ↥D → S) = Set.range u := by rw [e];exact Subtype.range_val
  rw [p.diag_log]
  unfold width
  have m : p.tile (Tile.diag u (Fin 2)) = p.tile (Tile.diag (Subtype.val : ↥D → S) (Fin 2)) :=
    le_antisymm (p.tile_mono (Tile.diag_sites g.ge _)) (p.tile_mono (Tile.diag_sites g.le _))
  rw [m]

set_option maxHeartbeats 4000000 in
lemma diag_image [Fintype J] [Nonempty J] (u : J → S) (X : Type) [Finite X] [Nonempty X] :
    p.tile (Tile.diag u X) = p.width (Finset.univ.image u) * log (Nat.card X) :=
  p.diag_width (by simp) X

set_option maxHeartbeats 4000000 in
lemma pull_width (φ : R → S) (D : Finset R) (hd : D.Nonempty) :
    (p.pull φ).width D = p.width (D.image φ) := by
  let := hd.to_subtype
  have e : Set.range (φ ∘ (Subtype.val : ↥D → R)) = ↑(D.image φ) := by
    ext s
    simp
  rw [width,p.pull_tile,Tile.diag_send,p.diag_width e]
  simp only [Nat.card_fin,Nat.cast_ofNat]
  exact mul_div_cancel_right₀ _ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne'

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

set_option maxHeartbeats 4000000 in
lemma sum_live [Fintype I] [Nonempty I] {D : Finset S} (hd : D.Nonempty)
    (hs : P.supp ⊆ D) (v : I → X → ℤ) (h : ∀ i, v i ≠ 0)
    (hw : ∀ i, p.val P (v i) ≤ ↑b) :
    p.val P (∑ i, v i) ≤ ↑(b+p.width D*log (Nat.card I)) := by
  by_cases ht : (∑ i, v i) = 0
  · simp [ht]
  let := hd.to_subtype
  let L (i : I) := Tile.make (Pack.letter P (h i))
  let A : Menu S := ⟨Finset.univ.image L,Finset.univ_nonempty.image L⟩
  have e : Set.range (Subtype.val : ↥D → S) = ↑D := Subtype.range_val
  have k : Menu.Compare (Menu.just (Tile.make (Pack.letter P ht)))
      (A * Menu.just (Tile.diag (Subtype.val : ↥D → S) I)) :=
    sum_compare (I:=I) (J:=↥D) (v:=v) (u:=(Subtype.val : ↥D → S)) (P:=P) (hs.trans e.ge) h (A:=A)
    (fun i => Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩) ht
  have hv : p A ≤ b := by
    apply p.upper
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact WithBot.coe_le_coe.mp ((p.live _ (h i)).symm.le.trans (hw i))
  rw [p.live P ht]
  apply WithBot.coe_le_coe.mpr
  apply le_trans (p.order k)
  rw [p.times,← tile,p.diag_width e]
  exact add_le_add_left hv _

set_option maxHeartbeats 4000000 in
lemma total {D : Finset S} (hd : D.Nonempty) (hs : P.supp ⊆ D) (A : Finset I)
    (v : I → X → ℤ) (hw : ∀ i ∈ A, p.val P (v i) ≤ ↑b) :
    p.val P (∑ i ∈ A, v i) ≤ ↑(b+p.width D*log A.card) := by
  let G := A.filter (fun i => v i ≠ 0)
  have t : ∑ i ∈ A, v i = ∑ j : ↥G, v j := by
    rw [Finset.sum_coe_sort G v]
    exact (Finset.sum_subset (Finset.filter_subset ..)
      (fun i hi ht => by simpa [G,hi] using ht)).symm
  rw [t]
  by_cases hg : G.Nonempty
  · let := hg.to_subtype
    refine le_trans (p.sum_live hd hs (fun i : ↥G => v i)
      (fun i => (Finset.mem_filter.mp i.property).2)
      (fun i => hw _ (Finset.mem_filter.mp i.property).1)) (WithBot.coe_le_coe.mpr ?_)
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (Real.log_le_log (by exact_mod_cast hg.card_pos)
        (by exact_mod_cast (Finset.card_filter_le A (fun i => v i ≠ 0)))) (p.width_pos D)) _
  have := Finset.not_nonempty_iff_eq_empty.mp hg
  rw [Finset.sum_coe_sort G v,this,Finset.sum_empty,p.dead]
  exact bot_le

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

set_option maxHeartbeats 4000000 in
lemma pure_free {U : Pack S} (h : U.B.Pure U.rat) : p.cost U = 0 :=
  p.of_one (Menu.gives_just.mp (Built.pack.mp (Built.pure _ h)))

set_option maxHeartbeats 4000000 in
lemma one_site {U : Pack S} {s : S} (h : U.B.supp ⊆ {s}) : p.cost U = 0 := by
  apply p.pure_free
  apply Board.At.pure (s:=s)
  intro i j k
  have t : i = j := by
    apply U.B.detect
    intro z
    by_cases hz : z = s
    · exact hz.symm ▸ k
    exact U.B.outside (fun e => hz (h e)) _ _
  rw [t]

set_option maxHeartbeats 4000000 in
lemma val_single [Subsingleton X] [Nonempty X] (P : Board S X) : p.val P 1 = 0 := by
  rw [p.live P one_ne_zero]
  have k : p.cost (Pack.letter P (one_ne_zero : (1:X → ℤ) ≠ 0)) = 0 := by
    apply p.pure_free
    intro _ _ _
    rfl
  rw [k,WithBot.coe_zero]

def book : Book S where
  width := p.width
  positive := p.width_pos
  val := p.val
  dead := p.bottom
  live P _ h := by
    rw [p.live P h]
    exact WithBot.coe_le_coe.mpr (p.cost_pos _)
  scale P x _ hc := p.scalar P x hc
  contract k := p.contract k
  pair := p.product
  single := p.val_single
  total hd hs _ A v _ h := p.total hd hs A v h

set_option maxHeartbeats 4000000 in
lemma to_book (P : Board S X) (f : X → ℤ) : p.book.val P f = p.val P f := rfl
set_option maxHeartbeats 4000000 in
lemma book_real (U : Pack S) : p.book.real U.B U.x = p.cost U := by
  rw [Book.real,to_book,p.known]
  rfl

set_option maxHeartbeats 4000000 in
lemma book_equal [Fintype J] [Nonempty J] [Nonempty X] (u : J → S) :
    p.book.val (Board.shared u X) (shared J X ℤ) =
      ↑(p.book.width (Finset.univ.image u)*log (Nat.card X)) := by
  exact (p.known (Pack.diag u X)).trans (congrArg (fun a : ℝ => (a : WithBot ℝ))
    (p.diag_image u X))

end
end Ledger.Tariff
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

variable {s t z : S}

def ports (s t : S) : Bool → S
  | false => s
  | true => t

set_option maxHeartbeats 4000000 in
lemma range_ports (s t : S) : Set.range (ports s t) = ↑({s,t} : Finset S) := by
  ext x
  simp [ports,eq_comm]

def Tile.edge (s t : S) (X : Type) [Finite X] [Nonempty X] : Tile S :=
  Tile.make (Pack.line s t X)

set_option maxHeartbeats 4000000 in
lemma Tile.edge_diag (s t : S) (X : Type) [Finite X] [Nonempty X] :
    Tile.edge s t X = Tile.diag (ports s t) X := by
  apply make_eq.mpr
  let e : X × X ≃ (Bool → X) := ⟨fun x b => if b then x.2 else x.1,
    fun w => (w false,w true),fun _ => rfl,fun w => by ext b;cases b <;>rfl⟩
  refine ⟨e,?_,?_⟩
  · intro i x y
    change ((i = s → x.1 = y.1) ∧ (i = t → x.2 = y.2)) ↔
      ∀ b, i = ports s t b → e x b = e y b
    exact ⟨fun h b => by cases b;exact h.1;exact h.2,fun h => ⟨h false,h true⟩⟩
  intro x
  have q : (∀ i j, e x i = e x j) ↔ x.1 = x.2 :=
    ⟨fun h => h false true,fun h i j => by cases i <;> cases j <;> simp [e,h]⟩
  change wire X ℤ x = shared Bool X ℤ (e x)
  simp only [shared,q,wire]

set_option maxHeartbeats 4000000 in
lemma Tile.edge_send (f : S → R) (s t : S) (X : Type) [Finite X] [Nonempty X] :
    Tile.send f (Tile.edge s t X) = Tile.edge (f s) (f t) X := by
  have h : f ∘ ports s t = ports (f s) (f t) := funext fun b => by cases b <;> rfl
  rw [Tile.edge_diag,Tile.edge_diag,Tile.diag_send,h]

namespace Tariff

def gap (p : Tariff S) (s t : S) := p.width {s,t}

variable (p : Tariff S)
set_option maxHeartbeats 4000000 in
lemma gap_pos (s t : S) : 0 ≤ p.gap s t := p.width_pos _
set_option maxHeartbeats 4000000 in
lemma gap_swap (s t : S) : p.gap s t = p.gap t s := by rw [gap,gap,Finset.pair_comm]

set_option maxHeartbeats 4000000 in
lemma edge_cost (s t : S) (X : Type) [Finite X] [Nonempty X] :
    p.tile (Tile.edge s t X) = p.gap s t * log (Nat.card X) := by
  rw [Tile.edge_diag,p.diag_width (range_ports ..)]
  rfl

set_option maxHeartbeats 4000000 in
lemma pull_gap (f : R → S) (s t : R) : (p.pull f).gap s t = p.gap (f s) (f t) := by
  rw [gap,p.pull_width f _ (by simp),gap]
  simp

set_option maxHeartbeats 4000000 in
lemma scale_gap (h : 0 ≤ c) (s t : S) : (p.scale c h).gap s t = c*p.gap s t := by
  simp only [gap,width,scale_tile,mul_div_assoc]

end Tariff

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

variable {s t z : S}

def more {J : Type} (u : J → S) (t : S) : Option J → S
  | none => t
  | some j => u j

set_option maxHeartbeats 4000000 in
lemma more_image (u : J → S) (t : S) :
    Set.range (more u t) = insert t (Set.range u) := by
  ext x
  constructor
  · rintro ⟨_|j,rfl⟩
    · exact Or.inl rfl
    exact Or.inr ⟨_,rfl⟩
  rintro (rfl|⟨j,rfl⟩)
  · exact ⟨none,rfl⟩
  exact ⟨some j,rfl⟩

set_option maxHeartbeats 4000000 in
lemma Tile.attach [Finite J] (u : J → S) (j : J) (t : S)
    (X : Type) [Finite X] [Nonempty X] :
    Tile.diag (more u t) X ≤ Tile.diag u X * Tile.edge (u j) t X := by
  apply Tile.make_le.mpr
  unfold Pack.Takes
  rw [Pack.rat_pair,Pack.diag_rat,Pack.diag_rat]
  let f (w : Option J → X) := (fun i => w (some i),w (some j),w none)
  have h : (Board.shared (more u t) X).Local
      ((Board.shared u X).prod (Board.wire (u j) t X)) f := by
    intro s w z k
    exact ⟨fun i he => k (some i) he,k (some j),k none⟩
  have e : shared (Option J) X ℚ = fun w =>
      tmul (shared J X ℚ) (Pack.line (u j) t X).rat (f w) := by
    ext w
    change shared (Option J) X ℚ w =
      shared J X ℚ (fun i => w (some i)) * ((wire X ℤ (w (some j),w none) : ℤ) : ℚ)
    have iff : (∀ i k, w i = w k) ↔
        (∀ i k, w (some i) = w (some k)) ∧ w (some j) = w none := by
      refine ⟨fun g => ⟨fun _ _ => g _ _,g _ _⟩,fun ⟨a,b⟩ i k => ?_⟩
      cases i <;> cases k
      · rfl
      · exact b.symm.trans (a _ _)
      · exact (a _ _).trans b
      · exact a _ _
    simp only [shared,wire,iff]
    split_ifs <;> norm_num1 <;> tauto
  rw [e]
  exact Board.res_pull _ h

set_option maxHeartbeats 4000000 in
lemma Tariff.attach (p : Tariff S) {D : Finset S} (hs : s ∈ D) (t : S) :
    p.width (insert t D) ≤ p.width D + p.gap t s := by
  let u : ↥D → S := Subtype.val
  let j : ↥D := ⟨s,hs⟩
  let : Nonempty ↥D := ⟨j⟩
  have e : Set.range u = ↑D := Subtype.range_val
  have w : Set.range (more u t) = ↑(insert t D) := by rw [more_image,e,Finset.coe_insert]
  have g := p.tile_mono (Tile.attach u j t (Fin 2))
  rw [p.tile_mul,p.diag_width w,p.diag_width e,p.edge_cost,p.gap_swap (u j),← add_mul] at g
  simp only [Nat.card_fin,Nat.cast_ofNat] at g
  exact le_of_mul_le_mul_right g (Real.log_pos (by norm_num))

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

variable {s t z : S}

variable (p : Tariff S)

@[simp] lemma width_one (s : S) : p.width {s} = 0 := by
  let u : ↥({s} : Finset S) → S := Subtype.val
  let W := Pack.diag u (Fin 2)
  have h : W.B.supp ⊆ {s} := (Board.supp_shared u _).trans (by
    rintro _ ⟨x,rfl⟩
    exact Finset.mem_singleton.mp x.property)
  change p.cost W / log 2 = _
  rw [p.one_site h,zero_div]

@[simp] lemma gap_self (s : S) : p.gap s s = 0 := by simp [gap]

set_option maxHeartbeats 4000000 in
lemma gap_triangle (s t z : S) : p.gap s z ≤ p.gap s t + p.gap t z := by
  have h := p.attach (D:={t,z}) (s:=t) (by simp) s
  have k := p.width_mono (D:={s,z}) (L:={s,t,z}) (by simp) (by grind)
  exact k.trans (h.trans_eq (add_comm ..))

set_option maxHeartbeats 4000000 in
lemma width_star (s : S) (D : Finset S) :
    p.width (insert s D) ≤ ∑ t ∈ D, p.gap t s := by
  induction D using Finset.induction_on with
  | empty => simp
  | @insert t D ht ih =>
    rw [Finset.sum_insert ht,Finset.insert_comm]
    exact (p.attach (Finset.mem_insert_self s D) t).trans
      ((add_le_add_left ih _).trans_eq (add_comm ..))

set_option maxHeartbeats 4000000 in
lemma bound (U : Pack S) {D : Finset S} (hd : D.Nonempty) (hs : U.B.supp ⊆ D) :
    p.cost U ≤ p.width D * log (Nat.card U.X) := by
  let := hd.to_subtype
  have e : Set.range (Subtype.val : ↥D → S) = ↑D := Subtype.range_val
  exact (p.tile_mono (Tile.below_diag (u:=(Subtype.val : ↥D → S)) U (hs.trans e.ge))).trans_eq
    (p.diag_width e U.X)

set_option maxHeartbeats 4000000 in
lemma star (U : Pack S) (s : S) {D : Finset S} (hs : U.B.supp ⊆ D) :
    p.cost U ≤ (∑ t ∈ D, p.gap t s) * log (Nat.card U.X) :=
  (p.bound U (Finset.insert_nonempty s D) (hs.trans (Finset.coe_subset.mpr
    (Finset.subset_insert ..)))).trans (mul_le_mul_of_nonneg_right (p.width_star s D)
      (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=U.X)))))

set_option maxHeartbeats 4000000 in
lemma edge_width (s t : S) : p.tile (Tile.edge s t (Fin 2)) = p.gap s t*log 2 := by
  simpa using p.edge_cost s t (Fin 2)

set_option maxHeartbeats 4000000 in
lemma edge_book (s t : S) (X : Type) [Finite X] [Nonempty X] :
    p.book.cost s t X = p.gap s t*log (Nat.card X) :=
  (p.book_real (Pack.line s t X)).trans (p.edge_cost s t X)

end
end Ledger.Tariff
end

section
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S R T X Y I J : Type} {A B : Menu S} {x y : Tile S}
    {U V : Pack S} {a b c : ℝ}

variable {s t z : S}

set_option maxHeartbeats 4000000 in
lemma relocate [Finite X] [Nonempty X] (P : Board R X) (u : X → ℤ)
    {f g : R → S} (r : R) (h : ∀ i ∈ P.supp, i ≠ r → f i = g i) :
    ((P.map f).prod (wire (f r) (g r) X)).Res
      (tmul u (Ledger.wire X ℤ)) (P.map g) u := by
  let := Fintype.ofFinite X
  let a := Classical.arbitrary X
  let Y := (P.map g).prod (atom (f r) X)
  let L : X × X → X × X × X := fun w =>
    (P.replace r w.1 w.2, w.2, P.replace r a w.1)
  have hl : Y.Local ((P.map f).prod (wire (f r) (g r) X)) L := by
    intro s w z hw
    refine ⟨fun i hi => ?_,hw.2,fun he => P.get_eq r a _ _ (hw.1 r he.symm)⟩
    by_cases e : i = r
    · subst i
      change P.rel r (P.replace r w.1 w.2) (P.replace r z.1 z.2)
      rw [hw.2 hi.symm]
      exact P.trans (P.part ..) (P.symm (P.part ..))
    by_cases k : i ∈ P.supp
    · have hh := hw.1 i ((h i k e).symm.trans hi)
      exact P.trans (P.rest e _ _) (P.trans hh (P.symm (P.rest e _ _)))
    exact P.outside k _ _
  have t := res_pull_contract (tmul u (Ledger.wire X ℤ)) hl (Y.pure_const 1)
  have k (x : X) : P.replace r x (P.replace r a x) = x :=
    replace_eq (P.symm (P.part ..))
  simp only [tmul_apply,L,Ledger.wire,mul_one,mul_ite,mul_zero,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true,k] at t
  exact t

end
end Ledger.Board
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

variable (p : Tariff S) {f g : R → S} (W : Pack R) {D : Finset R}

set_option maxHeartbeats 4000000 in
lemma one_move (r : R) (h : ∀ i ∈ W.B.supp, i ≠ r → f i = g i) :
    (p.pull g).cost W ≤ (p.pull f).cost W + p.gap (f r) (g r)*log (Nat.card W.X) := by
  have hr := W.B.relocate W.x r h
  have t := p.contract hr
  rw [p.product] at t
  change p.val (W.send g).B (W.send g).x ≤ p.val (W.send f).B (W.send f).x +
    p.val (Pack.line (f r) (g r) W.X).B (Pack.line (f r) (g r) W.X).x at t
  rw [p.known,p.known,p.known,
    ← WithBot.coe_add,WithBot.coe_le_coe] at t
  rw [pull_cost,pull_cost,← p.edge_cost]
  exact t

set_option maxHeartbeats 4000000 in
lemma move (h : ∀ i ∈ W.B.supp, i ∉ D → f i = g i) :
    (p.pull g).cost W ≤ (p.pull f).cost W +
      (∑ i ∈ D, p.gap (f i) (g i)) * log (Nat.card W.X) := by
  induction D using Finset.induction_on generalizing g with
  | empty =>
    have e : W.B.map f = W.B.map g := by
      apply Ledger.Board.ext; intro s x y
      exact ⟨fun a i hi => by
        by_cases k : i ∈ W.B.supp
        · exact a i ((h i k (by simp)).trans hi)
        exact W.B.outside k _ _,fun a i hi => by
        by_cases k : i ∈ W.B.supp
        · exact a i ((h i k (by simp)).symm.trans hi)
        exact W.B.outside k _ _⟩
    simp [Pack.send,e]
  | @insert j D hj ih =>
    let z := Function.update g j (f j)
    have a : ∀ i ∈ W.B.supp, i ∉ D → f i = z i := by
      intro i hi hi'
      by_cases t : i = j
      · simp [z,t]
      simp [z,t,h i hi (by simp [t,hi'])]
    have m : ∀ i, i ≠ j → z i = g i := fun i k => Function.update_of_ne k _ _
    have u := p.one_move W (f:=z) (g:=g) j (fun i _ => m i)
    have r := ih a
    have e : (∑ i ∈ D, p.gap (f i) (z i)) = ∑ i ∈ D, p.gap (f i) (g i) :=
      Finset.sum_congr rfl fun i hi => by rw [m i (ne_of_mem_of_not_mem hi hj)]
    rw [e] at r
    rw [show z j = f j from Function.update_self ..] at u
    rw [Finset.sum_insert hj,add_mul]
    linarith only [r,u]

set_option maxHeartbeats 4000000 in
lemma zero_moves (h : ∀ i ∈ W.B.supp, p.gap (f i) (g i) = 0) :
    (p.pull g).cost W = (p.pull f).cost W := by
  let D := W.B.finite_supp.toFinset
  have d (i : R) : i ∈ D ↔ i ∈ W.B.supp := Set.Finite.mem_toFinset _
  have z {u v : R → S} (k : ∀ i ∈ W.B.supp, p.gap (u i) (v i) = 0) :
      (p.pull v).cost W ≤ (p.pull u).cost W := by
    have t := p.move W (f:=u) (g:=v) (D:=D) (fun i hi hn => (hn ((d i).mpr hi)).elim)
    rw [Finset.sum_eq_zero (fun i hi => k i ((d i).mp hi)),zero_mul,add_zero] at t
    exact t
  exact le_antisymm (z h) (z fun i hi => (p.gap_swap ..).trans (h i hi))

end
end Ledger.Tariff
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

set_option maxHeartbeats 4000000 in
lemma Board.map_same {X : Type} {f h : S → R} {P : Board S X}
    (e : ∀ i ∈ P.supp, f i = h i) : P.map f = P.map h := by
  apply Board.ext; intro t x y
  refine ⟨fun k s hs => ?_,fun k s hs => ?_⟩
  · by_cases u : s ∈ P.supp
    · exact k s ((e s u).trans hs)
    exact P.outside u _ _
  by_cases u : s ∈ P.supp
  · exact k s ((e s u).symm.trans hs)
  exact P.outside u _ _

set_option maxHeartbeats 4000000 in
lemma Pack.Rename.support {U V : Pack R} (h : U.Rename V) : U.B.supp ⊆ V.B.supp := by
  obtain ⟨e,k,_⟩ := h
  rintro s ⟨x,y,t⟩
  exact ⟨e x,e y,fun a => t ((k _ _ _).mpr a)⟩

namespace Tile
def Inside (f : S → R) (u : Tile R) := u.read.B.supp ⊆ Set.range f

set_option maxHeartbeats 4000000 in
lemma inside_make {U : Pack R} : Inside f (make U) ↔ U.B.supp ⊆ Set.range f := by
  have e := make_eq.mp (make_read (make U))
  exact ⟨fun h => e.symm.support.trans h,fun h => e.support.trans h⟩

set_option maxHeartbeats 4000000 in
lemma inside (f : S → R) (x : Tile S) : Inside f (send f x) := by
  refine Quotient.inductionOn x (fun U => inside_make.mpr ?_)
  rintro s ⟨x,y,h⟩
  exact Classical.byContradiction fun e => h fun k hk => (e ⟨k,hk⟩).elim

set_option maxHeartbeats 4000000 in
lemma Inside.parts (h : Inside f (u*v)) : Inside f u ∧ Inside f v := by
  have k : (u.read.pair v.read).B.supp ⊆ Set.range f :=
    (inside_make (f:=f)).mp (by simpa using h)
  constructor
  · rintro s ⟨x,y,g⟩
    let z := Classical.arbitrary v.read.X
    exact k ⟨(x,z),(y,z),fun e => g e.1⟩
  rintro s ⟨x,y,g⟩
  let z := Classical.arbitrary u.read.X
  exact k ⟨(z,x),(z,y),fun e => g e.2⟩

set_option maxHeartbeats 4000000 in
lemma retrace (e : Function.LeftInverse g f) (x : Tile S) : send g (send f x) = x := by
  rw [send_send,show g ∘ f = id from funext e,send_id]

set_option maxHeartbeats 4000000 in
lemma Inside.restore (h : Inside f u) (e : Function.LeftInverse g f) :
    send f (send g u) = u := by
  rw [send_send]
  have b : u.read.B.map (f ∘ g) = u.read.B.map id := Board.map_same (by
    intro r hr
    obtain ⟨s,rfl⟩ := h hr
    exact congrArg f (e s))
  have a : u.read.send (f ∘ g) = u.read.send id := by simp only [Pack.send,b]
  have t := congrArg make a
  rw [← send_make,← send_make,make_read,send_id] at t
  exact t

end Tile

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

def sent (f : S → R) (D : Finset (ℕ × Tile S)) := D.image (fun d => (d.1,Tile.send f d.2))

set_option maxHeartbeats 4000000 in
lemma Valid.send (h : Valid D A) (f : S → R) : Valid (sent f D) (Menu.send f A) := by
  intro d hd
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hd
  refine ⟨(h _ hz).1,?_⟩
  rw [← map_pow]
  exact (h _ hz).2.send f

set_option maxHeartbeats 4000000 in
lemma Word.send (h : Word D n x) (f : S → R) : Word (sent f D) n (Tile.send f x) := by
  induction h with
  | nil => rw [map_one];exact nil
  | step _ k ih =>
    rw [map_mul]
    exact ih.step (Finset.mem_image.mpr ⟨_,k,rfl⟩)

set_option maxHeartbeats 4000000 in
lemma Menu.retrace (e : Function.LeftInverse g f) (A : Menu S) :
    Menu.send g (Menu.send f A) = A := by
  rw [send_send,show g ∘ f = id from funext e,send_id]

set_option maxHeartbeats 4000000 in
lemma Approx.unsend {U : Pack S} {a b : ℕ} {r : ℝ}
    (h : Approx E n (U.send f).B (U.send f).x a b r)
    (k : ∀ x : Tile S, Word E n (Tile.send f x) → Word D n x) :
    Approx D n U.B U.x a b r := by
  obtain ⟨I,F,u,v,hi,hu,hv,hz⟩ := h
  exact ⟨I,F,u,v,hi,hu,fun i l => k _ (hv i l),hz⟩

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

def returns (f : S → R) (g : R → S) (E : Finset (ℕ × Tile R)) :=
  sent g (E.filter fun d => Tile.Inside f d.2)

set_option maxHeartbeats 4000000 in
lemma Valid.returns (hd : Valid E C) (e : Function.LeftInverse g f)
    (k : ∀ {n : ℕ} {x : Tile S}, Gives (C^n) (Tile.send f x) → Gives (B^n) x) :
    Valid (Ledger.returns f g E) B := by
  intro d h
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
  obtain ⟨l,i⟩ := Finset.mem_filter.mp hz
  exact ⟨(hd _ l).1,k (by rw [i.restore e];exact (hd _ l).2)⟩

set_option maxHeartbeats 4000000 in
lemma Word.filter_supported (h : Word E n u) (k : Tile.Inside f u) :
    Word (E.filter (fun d => Tile.Inside f d.2)) n u := by
  induction h with
  | nil => exact nil
  | step _ ht ih =>
    exact (ih k.parts.1).step (Finset.mem_filter.mpr ⟨ht,k.parts.2⟩)

set_option maxHeartbeats 4000000 in
lemma Word.returned (h : Word E n (Tile.send f x)) (e : Function.LeftInverse g f) :
    Word (returns f g E) n x := by
  have t := (h.filter_supported (Tile.inside ..)).send g
  rw [Tile.retrace e] at t
  exact t

set_option maxHeartbeats 4000000 in
theorem Sim.descend (h : Sim C L) (e : Function.LeftInverse g f)
    (k : Refines (Menu.send f A) C)
    (t : ∀ {n : ℕ} {x : Tile S}, Gives (L^n) (Tile.send f x) → Gives (B^n) x) :
    Sim A B := by
  intro D hd ε he a
  obtain ⟨E,hE,b,hb⟩ := h _ ((hd.send f).up k) _ he a
  refine ⟨_,hE.returns e t,b,?_⟩
  filter_upwards [hb] with n hn
  refine run_of_packs (Real.one_le_exp (by positivity)) (fun U hu => ?_)
  have w : Outputs (sent f D) n (U.send f).B (U.send f).x := outputs_pack.mpr (hu.send f)
  exact Approx.unsend (U:=U) (f:=f) (hn _ _ _ w) (fun _ hw => hw.returned e)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S J X Y Z W : Type} [Finite J] [Finite X] [Finite Y] [Finite Z] [Finite W]

set_option maxHeartbeats 4000000 in
lemma splice (s t r : S) (J : Type) [Finite J] :
    ((Board.wire s t J).prod (Board.wire t r J)).Res
      (tmul (wire J ℤ) (wire J ℤ)) (Board.wire s r J) (wire J ℤ) := by
  let _ := Fintype.ofFinite J
  let f : (J × J) × J → (J × J) × J × J := fun a => ((a.1.1,a.2),(a.2,a.1.2))
  have h : ((Board.wire s r J).prod (Board.atom t J)).Local
      ((Board.wire s t J).prod (Board.wire t r J)) f :=
    fun _ _ _ e => ⟨⟨e.1.1,e.2⟩,e.2,e.1.2⟩
  convert Board.res_pull_contract (tmul (wire J ℤ) (wire J ℤ)) h (Board.pure_const _ 1) using 1
  ext a
  simp [wire,f,mul_ite]

set_option maxHeartbeats 4000000 in
lemma rearrange (B : Board S X) (C : Board S Y) (D : Board S Z) (E : Board S W)
    (x : X → ℤ) (y : Y → ℤ) (z : Z → ℤ) (w : W → ℤ) :
    ((B.prod C).prod (D.prod E)).Res (tmul (tmul x y) (tmul z w))
      ((B.prod D).prod (C.prod E)) (tmul (tmul x z) (tmul y w)) :=
  Board.takeAlong (f:=fun a => ((a.1.1,a.2.1),a.1.2,a.2.2))
    (fun _ _ _ h => ⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩) (fun _ => mul_mul_mul_comm ..)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

variable {a b : S} {X Y Z : Menu (Option S)}

def bit (a b : S) : Tile S := Tile.edge a b (Fin 2)
def viaA (a : S) := bit (some a) none
def viaB (b : S) := bit none (some b)

set_option maxHeartbeats 4000000 in
lemma bit_send (f : S → R) (a b : S) : Tile.send f (bit a b) = bit (f a) (f b) :=
  Tile.edge_send ..

set_option maxHeartbeats 4000000 in
lemma bit_loop (a : S) : bit a a ≤ 1 := by
  let U := Pack.line a a (Fin 2)
  have h : U.B.Pure U.rat := Board.At.pure (s:=a) (by
    intro x y e
    have k : x = y := Prod.ext (e.1 rfl) (e.2 rfl)
    rw [k])
  exact gives_just.mp (Built.pack.mp (Built.pure _ h))

set_option maxHeartbeats 4000000 in
lemma bit_path (a b c : S) : bit a c ≤ bit a b * bit b c := by
  apply Tile.make_le.mpr
  exact (splice a b c (Fin 2)).hom (Int.castRingHom ℚ)

set_option maxHeartbeats 4000000 in
lemma bit_slack (a b : S) (h : m ≤ n) : bit a b ^ m ≤ bit a b ^ n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add]
  exact Tile.enlarge _ _

def foldAt (a : S) (s : Option S) := s.getD a

set_option maxHeartbeats 4000000 in
lemma backAt (a : S) : Function.LeftInverse (foldAt a) some := fun _ => rfl

set_option maxHeartbeats 4000000 in
lemma small_side {j k r : ℕ} (h : j+k = 2*r)
    (l : Tile.send some y ≤ Tile.send some x * viaA a ^ j * viaB b ^ k) :
    y ≤ x * bit a b ^ r := by
  by_cases q : k ≤ r
  · have t := Tile.send_mono (foldAt a) l
    rw [Tile.retrace (backAt a),map_mul,map_mul,map_pow,map_pow,Tile.retrace (backAt a),
      viaA,viaB,bit_send,bit_send] at t
    have s := Tile.pair_mono (Tile.pair_mono (le_refl x) (Tile.power_mono (bit_loop a) j))
      (bit_slack a b q)
    rw [one_pow,mul_one] at s
    exact t.trans s
  have t := Tile.send_mono (foldAt b) l
  rw [Tile.retrace (backAt b),map_mul,map_mul,map_pow,map_pow,Tile.retrace (backAt b),
    viaA,viaB,bit_send,bit_send] at t
  have s := Tile.pair_mono (Tile.pair_mono (le_refl x) (bit_slack a b (m:=j) (n:=r) (by omega)))
    (Tile.power_mono (bit_loop b) k)
  rw [one_pow,mul_one] at s
  exact t.trans s

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

variable {a b : S} {X Y Z : Menu (Option S)}

def Covers (a b : S) (X : Menu (Option S)) (A : Menu S) :=
  ∀ u ∈ X.val, ∃ (x : Tile S) (j k r : ℕ), j+k = 2*r ∧
    u ≤ Tile.send some x * viaA a^j * viaB b^k ∧ Gives A (x * bit a b^r)

namespace Covers

set_option maxHeartbeats 4000000 in
lemma old (a b : S) (A : Menu S) : Covers a b (Menu.send some A) A := by
  intro u hu
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hu
  exact ⟨x,0,0,0,rfl,by simp,by simpa using Gives.of_mem hx⟩

set_option maxHeartbeats 4000000 in
lemma left (a b : S) : Covers a b (just (viaA a)^2) (just (bit a b)) := by
  rw [← map_pow]
  intro u hu
  rw [show u = _ from Finset.mem_singleton.mp hu]
  exact ⟨1,2,0,1,rfl,by simp,by simp⟩

set_option maxHeartbeats 4000000 in
lemma right (a b : S) : Covers a b (just (viaB b)^2) (just (bit a b)) := by
  rw [← map_pow]
  intro u hu
  rw [show u = _ from Finset.mem_singleton.mp hu]
  exact ⟨1,0,2,1,rfl,by simp,by simp⟩

set_option maxHeartbeats 4000000 in
lemma mul (h : Covers a b X A) (k : Covers a b Y B) : Covers a b (X*Y) (A*B) := by
  intro z hz
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_mul.mp hz
  obtain ⟨x,i,j,r,l,p,g⟩ := h _ hu
  obtain ⟨y,m,n,s,t,q,w⟩ := k _ hv
  refine ⟨x*y,i+m,j+n,r+s,by omega,?_,?_⟩
  · rw [map_mul,pow_add,pow_add]
    exact (Tile.pair_mono p q).trans_eq (by ac_rfl)
  rw [pow_add,← mul_mul_mul_comm]
  exact g.mul w

set_option maxHeartbeats 4000000 in
lemma alt (h : Covers a b X A) (k : Covers a b Y B) :
    Covers a b (Menu.alt X Y) (Menu.alt A B) := by
  intro z hz
  rcases Finset.mem_union.mp hz with p|p
  · obtain ⟨x,i,j,r,l,u,g⟩ := h _ p
    exact ⟨x,i,j,r,l,u,gives_alt.mpr (.inl g)⟩
  obtain ⟨x,i,j,r,l,u,g⟩ := k _ p
  exact ⟨x,i,j,r,l,u,gives_alt.mpr (.inr g)⟩

set_option maxHeartbeats 4000000 in
lemma power (h : Covers a b X A) (m : ℕ) : Covers a b (X^m) (A^m) := by
  induction m with
  | zero => simpa only [map_one,pow_zero] using old a b 1
  | succ n ih => rw [pow_succ,pow_succ];exact ih.mul h

set_option maxHeartbeats 4000000 in
lemma get (h : Covers a b X A) (k : Gives X (Tile.send some x)) : Gives A x := by
  obtain ⟨u,p,l⟩ := k
  obtain ⟨y,i,j,r,t,q,g⟩ := h _ p
  exact g.weaker (small_side t (l.trans q))

end Covers

end
end Ledger
end

section
namespace Ledger.Covers
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

variable {a b : S} {X Y Z : Menu (Option S)}

set_option maxHeartbeats 4000000 in
lemma send_option (f : S → R) (A : Menu S) :
    send (Option.map f) (send some A) = send some (send f A) := by
  rw [send_send,send_send]
  rfl

set_option maxHeartbeats 4000000 in
lemma forward (h : Covers a b X A) (f : S → R) :
    Covers (f a) (f b) (send (Option.map f) X) (send f A) := by
  intro v hv
  obtain ⟨u,p,rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨x,i,j,r,t,q,g⟩ := h _ p
  refine ⟨Tile.send f x,i,j,r,t,?_,?_⟩
  · have l := Tile.send_mono (Option.map f) q
    rw [map_mul,map_mul,map_pow,map_pow,Tile.send_send,viaA,viaB,bit_send,bit_send] at l
    rw [Tile.send_send]
    exact l
  have l := g.send f
  rw [map_mul,map_pow,bit_send] at l
  exact l

set_option maxHeartbeats 4000000 in
theorem descend (h : Covers a b X A) (k : Compare (send some B) X) : Compare B A := by
  intro R _ _ f Y Z
  have l := k (Option.map f) (send some Y) (send some Z)
  rw [send_option,← map_mul,← send_alt] at l
  have v := ((h.forward f).mul (old _ _ Y)).alt (old _ _ Z)
  exact l.descend (backAt (f a)) (Refines.refl _) (fun {n _} => (v.power n).get)

end
end Ledger.Covers
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

variable {a b : S} {X Y Z : Menu (Option S)}

variable {p : Tariff S}

structure Request (a b : S) (p : Tariff S) where
  offer : Menu (Option S)
  cost : Menu S
  budget : Menu S
  fits : Covers a b offer cost
  strict : p cost < p budget

namespace Request
variable (u v : Request a b p)

def passes (q : Menu (Option S) → ℝ) := q u.offer ≤ q (send some u.budget)

def combine : Request a b p where
  offer := alt (u.offer * send some v.budget) (send some u.budget * v.offer)
  cost := alt (u.cost * v.budget) (u.budget * v.cost)
  budget := u.budget * v.budget
  fits := (u.fits.mul (Covers.old a b v.budget)).alt ((Covers.old a b u.budget).mul v.fits)
  strict := by
    simp only [p.either,p.times,max_lt_iff]
    exact ⟨add_lt_add_left u.strict _,add_lt_add_right v.strict _⟩

set_option maxHeartbeats 4000000 in
lemma split [Finite S] {q : Menu (Option S) → ℝ} (h : Price q)
    (k : (u.combine v).passes q) : u.passes q ∧ v.passes q := by
  simp only [passes,combine,map_mul,h.either,h.times,max_le_iff] at k ⊢
  exact ⟨le_of_add_le_add_right k.1,le_of_add_le_add_left k.2⟩

variable (a b p) [Finite S]

set_option maxHeartbeats 4000000 in
lemma collect (t : Menu S) (ht : 0 < p t) (D : Finset (Request a b p)) :
    ∃ v : Request a b p, ∀ q, Price q → v.passes q → ∀ u ∈ D, u.passes q := by
  induction D using Finset.induction_on with
  | empty =>
    exact ⟨⟨_,_,t,Covers.old a b 1,by rw [p.neutral];exact ht⟩,by simp⟩
  | @insert u D _ ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨u.combine v,fun q hq k r hr => ?_⟩
    obtain ⟨l,h⟩ := split u v hq k
    rcases Finset.mem_insert.mp hr with rfl|w
    · exact l
    exact hv q hq h _ w

end Request

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

set_option maxHeartbeats 4000000 in
lemma ratio_order {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hd : 0 ≤ d)
    (h : ∀ m n : ℕ, m*a < n*b → m*c ≤ n*d) : c*b ≤ a*d := by
  apply Tariff.slope (c:=d*b)
  intro m
  let n := ⌊(m:ℝ)*a/b⌋₊
  have k : (n:ℝ) ≤ m*a/b := Nat.floor_le (by positivity)
  have l : m*a/b < n+1 := Nat.lt_floor_add_one _
  have t := h m (n+1) (by rw [Nat.cast_succ];exact (div_lt_iff₀ hb).mp l)
  rw [Nat.cast_succ] at t
  linarith only [mul_le_mul_of_nonneg_right t hb.le,
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hb).mp k) hd]

set_option maxHeartbeats 4000000 in
lemma ratio_eq {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ m n : ℕ, m*a < n*b → m*c ≤ n*d)
    (k : ∀ m n : ℕ, m*b < n*a → m*d ≤ n*c) : c*b = a*d := by
  refine le_antisymm (ratio_order ha hb hd h) ?_
  rcases ha.eq_or_lt with e|t
  · rw [← e,zero_mul];exact mul_nonneg hc hb.le
  simpa only [mul_comm d a,mul_comm b c] using ratio_order hb.le t hc k

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

variable {a b : S} {X Y Z : Menu (Option S)}

variable {p : Tariff S}

def Observes (a b : S) (p : Tariff S) (q : Tariff (Option S)) :=
  ∀ {X A B}, Covers a b X A → p A < p B → q X ≤ q (send some B)

set_option maxHeartbeats 4000000 in
lemma Request.obtain_price [Finite S] (a b : S) (p : Tariff S) (t : Menu S) (ht : 0 < p t) :
    ∃ q : Tariff (Option S), q (base _) = 1 ∧ Observes a b p q := by
  let Bad (u : Request a b p) : Set (Menu (Option S) → ℝ) :=
    {q | q (send some u.budget) < q u.offer}
  have op (u : Request a b p) : IsOpen (Bad u) :=
    isOpen_lt (continuous_apply _) (continuous_apply _)
  let K := Arbiter.spectrum alt Compare (base (Option S))
  have h : ¬ K ⊆ ⋃ u, Bad u := by
    intro h
    obtain ⟨D,hD⟩ := (Arbiter.compact_spectrum alt (units (S:=Option S))).elim_finite_subcover
      Bad op h
    obtain ⟨v,hv⟩ := Request.collect a b p t ht D
    refine (not_le_of_gt v.strict) (p.order (v.fits.descend ?_))
    apply compare_of_prices
    intro q hq
    obtain ⟨u,hu,k⟩ := Set.mem_iUnion₂.mp (hD hq)
    by_contra! l
    exact (not_le_of_gt k) (hv q hq l.le _ hu)
  obtain ⟨q,hq,hg⟩ := Set.not_subset.mp h
  change Price q at hq
  refine ⟨Tariff.fromPrice hq,hq.unit,?_⟩
  intro X A B k l
  exact le_of_not_gt (fun m => hg (Set.mem_iUnion.mpr ⟨⟨X,A,B,k,l⟩,m⟩))

namespace Observes

variable {q : Tariff (Option S)} (h : Observes a b p q)
include h
set_option maxHeartbeats 4000000 in
lemma bound (k : Covers a b X A) (l : 0 < p B) :
    q X * p B ≤ p A * q (send some B) := by
  apply ratio_order (p.positive _) l (q.positive _)
  intro m n hm
  have k' := h (k.power m) (B:=B^n) (by rw [p.power,p.power];exact hm)
  rwa [q.power,map_pow,q.power] at k'

set_option maxHeartbeats 4000000 in
lemma exact_cost (A : Menu S) (l : 0 < p B) :
    q (send some A) * p B = p A * q (send some B) := by
  refine le_antisymm (h.bound (Covers.old _ _ _) l) ?_
  rcases (p.positive A).eq_or_lt with t|t
  · rw [← t,zero_mul]
    exact mul_nonneg (q.positive _) l.le
  rw [mul_comm (p A),mul_comm (q (send some A))]
  exact h.bound (Covers.old a b B) t

end Observes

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
lemma bit_cost (a b : S) : p (just (bit a b)) = p.gap a b * log 2 :=
  p.edge_width _ _

set_option maxHeartbeats 4000000 in
lemma zero_of_gap (s : S) (h : ∀ t, p.gap t s = 0) (A : Menu S) : p A = 0 := by
  obtain ⟨x,_,e⟩ := p.attained A
  rw [e]
  refine Quotient.inductionOn x ?_
  intro W
  have k := p.star W s (D:=W.B.finite_supp.toFinset) (by simp)
  rw [Finset.sum_eq_zero (fun t _ => h t),zero_mul] at k
  exact le_antisymm k (p.cost_pos W)

set_option maxHeartbeats 4000000 in
lemma gap_of_zero (h : ∀ A, p A = 0) (s t : S) : p.gap s t = 0 := by
  have g := p.bit_cost s t
  rw [h] at g
  exact (mul_eq_zero.mp g.symm).resolve_right (Real.log_pos (by norm_num)).ne'

set_option maxHeartbeats 4000000 in
lemma all_zero (s : S) (h : ∀ A, p A = 0) :
    ∃ q : Tariff (Option S), (∀ A, q (send some A) = p A) ∧
      ∀ a b, q.gap (some a) none = p.gap a b / 2 ∧ q.gap none (some b) = p.gap a b / 2 := by
  refine ⟨(p.pull (foldAt s)).scale 0 le_rfl,by simp [h],fun a b => ?_⟩
  simp [scale_gap,p.gap_of_zero h]

end
end Ledger.Tariff
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

variable {a b : S} {X Y Z : Menu (Option S)}

variable {p : Tariff S}

namespace Tariff
set_option maxHeartbeats 4000000 in
lemma ext {q : Tariff S} (h : ∀ A, p A = q A) : p = q := by
  have e : p.value = q.value := funext h
  cases p
  cases q
  simp_all

@[simp] lemma pull_twice (p : Tariff T) (u : S → R) (v : R → T) :
    (p.pull v).pull u = p.pull (v ∘ u) := by
  apply Ledger.Tariff.ext; intro A
  simp only [pull_at,send_send]

@[simp] lemma pull_id (p : Tariff S) : p.pull id = p := by
  apply Ledger.Tariff.ext; intro A
  simp

end Tariff

namespace Observes
variable {q : Tariff (Option S)} (h : Observes a b p q)
include h

set_option maxHeartbeats 4000000 in
lemma positive [Finite S] (hq : q (base _) = 1) (hp : 0 < p B) :
    0 < q (send some B) := by
  by_contra! ht
  have t := le_antisymm ht (q.positive _)
  have zero (A : Menu S) : q.pull some A = 0 := by
    have e := h.exact_cost A hp
    rw [t,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_right hp.ne'
  have k := h.bound (Covers.left a b) hp
  rw [q.power,viaA,q.bit_cost,t,mul_zero] at k
  have l := le_of_mul_le_mul_right (k.trans_eq (zero_mul (p B)).symm) hp
  have e := le_of_mul_le_mul_left (l.trans_eq (mul_zero (↑(2:ℕ):ℝ)).symm) (by norm_num)
  have g := le_of_mul_le_mul_right (e.trans_eq (zero_mul (log 2)).symm)
    (Real.log_pos (by norm_num))
  have d : ∀ x : Option S, q.gap x (some a) = 0 := by
    rintro (_|x)
    · rw [q.gap_swap]
      exact le_antisymm g (q.gap_pos ..)
    rw [← q.pull_gap some]
    exact (q.pull some).gap_of_zero zero _ _
  exact zero_ne_one ((q.zero_of_gap _ d _).symm.trans hq)

set_option maxHeartbeats 4000000 in
lemma normalize (hp : 0 < p B) (hq : 0 < q (send some B)) :
    ∃ r : Tariff (Option S), r.pull some = p ∧
      ∀ {X A}, Covers a b X A → r X ≤ p A := by
  let r := q.scale (p B / q (send some B)) (by positivity)
  refine ⟨r,Tariff.ext (fun A => ?_),fun {X A} k => ?_⟩
  · unfold r
    rw [Tariff.pull_at,Tariff.scale_at,div_mul_eq_mul_div,div_eq_iff hq.ne',mul_comm]
    exact h.exact_cost _ hp
  unfold r
  rw [Tariff.scale_at,div_mul_eq_mul_div,div_le_iff₀ hq,mul_comm]
  exact h.bound k hp
end Observes

end
end Ledger
end

section
namespace Ledger.Tariff
noncomputable section
open Classical
open Real (log exp)

open scoped Pointwise
open Menu
variable {S R T : Type} {f : S → R} {g : R → S} {n m : ℕ} {x y : Tile S}
    {u v : Tile R} {A B : Menu S} {C L : Menu R}
    {D : Finset (ℕ × Tile S)} {E : Finset (ℕ × Tile R)}

variable {a b : S} {X Y Z : Menu (Option S)}

variable {p : Tariff S}

def Mid (p : Tariff S) (a b z : S) :=
  p.gap a z = p.gap a b / 2 ∧ p.gap z b = p.gap a b / 2

set_option maxHeartbeats 4000000 in
lemma Mid.of_le {z : S} (l : p.gap a z ≤ p.gap a b / 2)
    (r : p.gap z b ≤ p.gap a b / 2) : p.Mid a b z := by
  constructor <;> linarith only [l,r,p.gap_triangle a z b]

set_option maxHeartbeats 4000000 in
lemma Mid.map {q : Tariff R} {z : S} (e : q.pull f = p) (h : p.Mid a b z) :
    q.Mid (f a) (f b) (f z) := by
  subst p
  simpa only [Mid,pull_gap] using h

set_option maxHeartbeats 4000000 in
theorem midpoint [Finite S] (p : Tariff S) (a b : S) :
    ∃ q : Tariff (Option S), q.pull some = p ∧ q.Mid (some a) (some b) none := by
  by_cases h : ∀ A, p A = 0
  · obtain ⟨q,hq,hg⟩ := p.all_zero a h
    have t : q.pull some = p := ext hq
    have w := hg a b
    rw [← t,pull_gap] at w
    exact ⟨q,t,w⟩
  simp only [not_forall] at h
  obtain ⟨B,hB⟩ := h
  have hp := lt_of_le_of_ne (p.positive B) (Ne.symm hB)
  obtain ⟨q,hq,t⟩ := Request.obtain_price a b p B hp
  obtain ⟨r,hr,k⟩ := t.normalize hp (t.positive hq hp)
  refine ⟨r,hr,Mid.of_le ?_ ?_⟩
  · have w := k (Covers.left a b)
    rw [r.power,viaA,r.bit_cost,p.bit_cost,← hr,pull_gap,Nat.cast_ofNat,← mul_assoc] at w
    linarith only [le_of_mul_le_mul_right w (Real.log_pos (by norm_num))]
  have w := k (Covers.right a b)
  rw [r.power,viaB,r.bit_cost,p.bit_cost,← hr,pull_gap,Nat.cast_ofNat,← mul_assoc] at w
  linarith only [le_of_mul_le_mul_right w (Real.log_pos (by norm_num))]

end
end Ledger.Tariff
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S R X I : Type} [Finite I] {τ : Tariff S}
    {u : I → R} {W : Pack R}

set_option maxHeartbeats 4000000 in
lemma board_coordinates [Nonempty I] (h : W.B.supp ⊆ Set.range u) :
    ∃ (write : W.X → I → W.X) (read : (I → W.X) → W.X),
      (∀ x, read (write x) = x) ∧
      ∀ f : R → S, (W.B.map f).Local (Board.shared (f ∘ u) W.X) write ∧
        (Board.shared (f ∘ u) W.X).Local (W.B.map f) read := by
  let a := Classical.arbitrary W.X
  let j := Function.invFun u
  let write := fun x i => W.B.replace (u i) a x
  let read := fun w : I → W.X => (W.B.choose a (w ∘ j)).choose
  have hp (w : I → W.X) (s : R) : W.B.rel s (read w) (w (j s)) :=
    (W.B.choose a (w ∘ j)).choose_spec s
  have k {s : R} (e : s ∈ W.B.supp) : u (j s) = s := Function.invFun_eq (h e)
  refine ⟨write,read,fun x => ?_,fun f => ⟨?_,?_⟩⟩
  · apply W.B.detect
    intro s
    by_cases e : s ∈ W.B.supp
    · apply W.B.trans (hp _ s)
      dsimp only [write]
      rw [k e]
      exact W.B.part ..
    exact W.B.outside e _ _
  · intro s x y hx i hi
    exact W.B.get_eq (u i) a x y (hx _ hi.symm)
  intro s x y hx r hr
  by_cases e : r ∈ W.B.supp
  · have g := hx (j r) (by rw [Function.comp_apply,k e,hr])
    apply W.B.trans (hp _ r)
    rw [g]
    exact W.B.symm (hp ..)
  exact W.B.outside e _ _

set_option maxHeartbeats 4000000 in
lemma Tariff.express [Nonempty I] (h : W.B.supp ⊆ Set.range u) :
    ∃ v : (I → W.X) → ℤ, v ≠ 0 ∧ ∀ (q : Tariff S) (f : R → S),
      q.book.val (Board.shared (f ∘ u) W.X) v = ↑((q.pull f).cost W) := by
  obtain ⟨i,j,w,t⟩ := board_coordinates (S:=S) h
  refine ⟨W.x ∘ j,fun e => W.live (funext fun x => ?_),fun q f => ?_⟩
  · simpa only [Function.comp_apply,w,Pi.zero_apply] using congrFun e (i x)
  have e : q.book.val (W.B.map f) W.x = ↑((q.pull f).cost W) := q.known (W.send f)
  rw [← e]
  exact le_antisymm (q.book.val_le_of_pull (t f).2 (fun _ => rfl))
    (q.book.val_le_of_pull (t f).1 (fun x => by simp [w]))

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z R P : Type} [Fintype I] [Finite Z] [Fintype R] [Fintype P]
    {H : Book S} {p : ℕ} {ρ h : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b z : S}

abbrev atSite (s : S) (I : Type) (C : Board S Z) := (Board.atom s I).prod C
abbrev wired (z a b : S) (I R : Type) (C : Board S Z) :=
  atSite z I (C.prod (Board.wire a b R))

def spread (x : I × Z → ℤ) (A : I → I → R → R → ℤ) (u : I × Z × R × R) : ℤ :=
  ∑ j, x (j,u.2.1) * A u.1 j u.2.2.1 u.2.2.2

def gram (L : I → R → P → ℤ) (i j : I) (r s : R) := ∑ t, L i r t * L j s t
def turn (A : I → I → R → R → ℤ) (i j : I) (r s : R) := A i j s r

set_option maxHeartbeats 4000000 in
lemma Tight.left (hx : Tight H p ρ F (atSite a I C) x h)
    (b : S) (A : I → I → R → R → ℤ) :
    Tight H p ρ F (wired a a b I R C) (spread x A) (h + H.cost a b R) := by
  have hw := (Plain.wire H p ρ a b R).close F
  refine (hx.product hw).move ?_
  let M := (wired a a b I R C).prod (Board.atom a (I × R))
  let f : (I × Z × R × R) × (I × R) → (I × Z) × (R × R) :=
    fun u => ((u.2.1,u.1.2.1),u.2.2,u.1.2.2.2)
  let v : (I × Z × R × R) × (I × R) → ℤ :=
    fun u => A u.1.1 u.2.1 u.1.2.2.1 u.2.2
  have hf : M.Local ((atSite a I C).prod (Board.wire a b R)) f :=
    fun _ _ _ h => ⟨⟨fun e => congrArg (@Prod.fst I R) (h.2 e),h.1.2.1⟩,
      fun e => congrArg (@Prod.snd I R) (h.2 e),h.1.2.2.2⟩
  have hv : M.At a v := by
    intro u w e
    dsimp only [v]
    rw [e.1.1 rfl,e.2 rfl,e.1.2.2.1 rfl]
  convert Board.res_pull_contract (tmul x (wire R ℤ)) hf hv.pure using 1
  ext u
  simp [f,v,spread,wire,Fintype.sum_prod_type,mul_ite,ite_mul]

set_option maxHeartbeats 4000000 in
lemma Tight.reverse_ends {y : I × Z × R × R → ℤ}
    (hy : Tight H p ρ F (wired z a b I R C) y h) :
    Tight H p ρ F (wired z b a I R C) (fun u => y (u.1,u.2.1,u.2.2.2,u.2.2.1)) h :=
  hy.pull (f:=fun u => (u.1,u.2.1,u.2.2.2,u.2.2.1))
    (fun _ _ _ e => ⟨e.1,e.2.1,e.2.2.2,e.2.2.1⟩) (fun _ => rfl)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S I Z R P : Type} [Fintype I] [Finite Z] [Fintype R] [Fintype P]
    {H : Book S} {p : ℕ} {ρ h : ℝ} {F : S → S → Prop} {C : Board S Z}
    {x : I × Z → ℤ} {a b z : S}

set_option maxHeartbeats 4000000 in
lemma Tight.send (hx : Tight H p ρ F (atSite b I C) x h)
    (a z : S) (L : I → R → P → ℤ) :
    Tight H p ρ F (wired z a b I R C) (spread x (gram L))
      (h + (H.cost a z R + H.cost z b P)) := by
  have hw := ((Plain.wire H p ρ a z R).product (Plain.wire H p ρ z b P)).close F
  refine (hx.product hw).move ?_
  let E := (Board.atom b (I × P)).prod (Board.atom z (R × P))
  let M := (wired z a b I R C).prod E
  let f : (I × Z × R × R) × (I × P) × R × P → (I × Z) × (R × R) × (P × P) :=
    fun u => ((u.2.1.1,u.1.2.1),(u.1.2.2.1,u.2.2.1),u.2.2.2,u.2.1.2)
  let v : (I × Z × R × R) × (I × P) × R × P → ℤ :=
    fun u => L u.1.1 u.2.2.1 u.2.2.2
  let w : (I × Z × R × R) × (I × P) × R × P → ℤ :=
    fun u => L u.2.1.1 u.1.2.2.2 u.2.1.2
  have hf : M.Local ((atSite b I C).prod ((Board.wire a z R).prod (Board.wire z b P))) f :=
    fun _ _ _ e => ⟨⟨fun h => congrArg (@Prod.fst I P) (e.2.1 h),e.1.2.1⟩,
      ⟨e.1.2.2.1,fun h => congrArg (@Prod.fst R P) (e.2.2 h)⟩,
      fun h => congrArg (@Prod.snd R P) (e.2.2 h),fun h => congrArg (@Prod.snd I P) (e.2.1 h)⟩
  have hv : M.At z v := by
    intro u u' e
    dsimp only [v]
    rw [e.1.1 rfl,e.2.2 rfl]
  have hw' : M.At b w := by
    intro u u' e
    dsimp only [w]
    rw [e.2.1 rfl,e.1.2.2.2 rfl]
  convert Board.res_pull_contract (tmul x (tmul (wire R ℤ) (wire P ℤ)))
    hf (hv.pure.mul hw'.pure) using 1
  ext u
  simp [f,v,w,spread,gram,wire,Fintype.sum_prod_type,mul_ite,ite_mul,Finset.mul_sum]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Finset

abbrev Level (n k : ℕ) := {A : Finset (Fin n) // A.card = k}

namespace Incidence

variable {n k : ℕ} {i j : Fin n} {A B C : Finset (Fin n)}

def parity (i : Fin n) (A : Finset (Fin n)) : ℤ :=
  (-1) ^ (A.filter fun j => j < i).card

set_option maxHeartbeats 4000000 in
lemma parity_self (i : Fin n) (A : Finset (Fin n)) :
    parity i A * parity i A = 1 := by
  unfold parity
  rw [← mul_pow]
  simp

set_option maxHeartbeats 4000000 in
lemma parity_step (hj : j ∉ A) (i : Fin n) :
    parity i (insert j A) = (if j < i then -1 else 1) * parity i A := by
  unfold parity
  rw [filter_insert]
  split
  · have h : j ∉ A.filter (· < i) := fun e => hj (mem_filter.mp e).1
    rw [card_insert_of_notMem h,pow_succ,mul_comm]
  · simp

set_option maxHeartbeats 4000000 in
lemma parity_pair (h : i ≠ j) (hi : i ∉ C) (hj : j ∉ C) :
    parity i (insert j C) * parity j (insert i C) +
      parity j (insert j C) * parity i (insert i C) = 0 := by
  rw [parity_step hj,parity_step hi,parity_step hj,parity_step hi]
  rcases lt_or_gt_of_ne h with h|h
  · simp [h,not_lt.mpr h.le,mul_comm]
  · simp [h,not_lt.mpr h.le,mul_comm]

def upper (i j : Fin n) (A B : Finset (Fin n)) : Prop :=
  i ∉ A ∧ j ∉ B ∧ insert i A = insert j B

def lower (i j : Fin n) (A B : Finset (Fin n)) : Prop :=
  j ∈ A ∧ i ∈ B ∧ A.erase j = B.erase i

set_option maxHeartbeats 4000000 in
lemma upper_witness (h : i ≠ j) (u : upper i j A B) :
    ∃ C, i ∉ C ∧ j ∉ C ∧ A = insert j C ∧ B = insert i C := by
  obtain ⟨ha,hb,hu⟩ := u
  have hj : j ∈ A := (mem_insert.mp (hu.symm ▸ mem_insert_self j B)).resolve_left h.symm
  have hi : i ∈ B := (mem_insert.mp (hu ▸ mem_insert_self i A)).resolve_left h
  have he : A.erase j = B.erase i := by
    ext z
    by_cases s : z = i
    · simp [s,ha]
    by_cases t : z = j
    · simp [t,hb]
    have hz : z ∈ insert i A ↔ z ∈ insert j B := by rw [hu]
    simpa [s,t] using hz
  exact ⟨A.erase j,fun e => ha (mem_erase.mp e).2,notMem_erase _ _,
    (insert_erase hj).symm,by rw [he,insert_erase hi]⟩

set_option maxHeartbeats 4000000 in
lemma lower_witness (u : lower i j A B) :
    ∃ C, i ∉ C ∧ j ∉ C ∧ A = insert j C ∧ B = insert i C := by
  obtain ⟨hj,hi,he⟩ := u
  exact ⟨A.erase j,by rw [he];exact notMem_erase _ _,notMem_erase _ _,
    (insert_erase hj).symm,by rw [he,insert_erase hi]⟩

set_option maxHeartbeats 4000000 in
lemma self_upper (i : Fin n) (A B : Finset (Fin n)) :
    upper i i A B ↔ i ∉ A ∧ A = B := by
  constructor
  · rintro ⟨ha,hb,h⟩
    have e := congrArg (fun S : Finset (Fin n) => S.erase i) h
    exact ⟨ha,by simpa only [erase_insert ha,erase_insert hb] using e⟩
  rintro ⟨h,rfl⟩
  exact ⟨h,h,rfl⟩

set_option maxHeartbeats 4000000 in
lemma self_lower (i : Fin n) (A B : Finset (Fin n)) :
    lower i i A B ↔ i ∈ A ∧ A = B := by
  constructor
  · rintro ⟨ha,hb,h⟩
    have e := congrArg (fun S : Finset (Fin n) => insert i S) h
    exact ⟨ha,by simpa only [insert_erase ha,insert_erase hb] using e⟩
  rintro ⟨h,rfl⟩
  exact ⟨h,h,rfl⟩

set_option maxHeartbeats 4000000 in
theorem relation (i j : Fin n) (A B : Finset (Fin n)) :
    (if upper i j A B then parity i A * parity j B else 0) +
    (if lower i j A B then parity j A * parity i B else 0) =
    (if i = j then (1:ℤ) else 0) * (if A = B then 1 else 0) := by
  by_cases h : i = j
  · subst j
    rw [self_upper,self_lower]
    by_cases e : A = B
    · subst B
      by_cases ha : i ∈ A <;> simp [ha,parity_self]
    simp [e]
  by_cases u : upper i j A B ∨ lower i j A B
  · obtain ⟨C,hi,hj,rfl,rfl⟩ := u.elim (upper_witness h) lower_witness
    have hu : upper i j (insert j C) (insert i C) := by
      simp [upper,h,Ne.symm h,hi,hj,insert_comm]
    have hl : lower i j (insert j C) (insert i C) := by
      simp [lower,erase_insert hi,erase_insert hj]
    rw [ite_eq_left hu,ite_eq_left hl,ite_eq_right h,zero_mul]
    exact parity_pair h hi hj
  simp [not_or.mp u |>.1,not_or.mp u |>.2,h]

end Incidence

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {d c x : ℝ} {n k r s : ℕ}

set_option maxHeartbeats 4000000 in
lemma level_card (n k : ℕ) : Nat.card (Level n k) = n.choose k := by
  rw [Nat.card_eq_fintype_card]
  unfold Level
  rw [Fintype.card_finset_len,Fintype.card_fin]

set_option maxHeartbeats 4000000 in
lemma level_live (h : k ≤ n) : Nonempty (Level n k) := by
  have hh : 0 < Nat.card (Level n k) := by rw [level_card]; exact Nat.choose_pos h
  exact (Nat.card_pos_iff.mp hh).1

set_option maxHeartbeats 4000000 in
lemma level_size_succ {r s : ℕ} :
    (Nat.card (Level (r+s) (r+1)):ℝ) * (r+1) = (Nat.card (Level (r+s) r):ℝ) * s := by
  rw [level_card,level_card]
  exact_mod_cast (show (r+s).choose (r+1) * (r+1) = (r+s).choose r * s by
    rw [Nat.choose_succ_right_eq,Nat.add_sub_cancel_left])

set_option maxHeartbeats 4000000 in
lemma level_size_pred (hr : 0 < r) :
    (Nat.card (Level (r+s) (r-1)):ℝ) * (s+1) = (Nat.card (Level (r+s) r):ℝ) * r := by
  rw [level_card,level_card]
  have h := Nat.choose_succ_right_eq (r+s) (r-1)
  rw [show r-1+1 = r by omega, show r+s-(r-1) = s+1 by omega] at h
  exact_mod_cast h.symm

set_option maxHeartbeats 4000000 in
lemma adjacent_sizes (n : ℕ) (hx : 0 < x) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ n ≤ r+s ∧ (s:ℝ) ≤ x*(r+1) ∧ x*r ≤ s+1 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (1/x)
  let r := m+n+1
  have hr : 1 < x*r := by
    rw [mul_comm]
    exact (div_lt_iff₀ hx).mp (hm.trans_le (Nat.cast_le.mpr (by unfold r;omega)))
  refine ⟨r,⌊x*r⌋₊,by unfold r;omega,Nat.floor_pos.mpr hr.le,by unfold r;omega,?_,
    (Nat.lt_floor_add_one _).le⟩
  linarith only [Nat.floor_le (by positivity : 0 ≤ x*r),hx]

set_option maxHeartbeats 4000000 in
lemma level_logits (hd : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (ha : (s:ℝ) ≤ exp (c/d)*(r+1)) (hb : exp (c/d)*r ≤ s+1) :
    d * log (Nat.card (Level (r+s) (r+1))) ≤
      d * log (Nat.card (Level (r+s) r)) + c ∧
    d * log (Nat.card (Level (r+s) (r-1))) ≤
      d * log (Nat.card (Level (r+s) r)) - c := by
  let L (k : ℕ) : ℝ := Nat.card (Level (r+s) k)
  have hl (k : ℕ) (h : k ≤ r+s) : 0 < L k := by
    unfold L
    rw [level_card]
    exact Nat.cast_pos.mpr (Nat.choose_pos h)
  have h0 := hl r (by omega)
  have a : L (r+1) ≤ L r * exp (c/d) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < r+1)
    rw [mul_assoc (L r)]
    exact (level_size_succ (r:=r) (s:=s)).le.trans (mul_le_mul_of_nonneg_left ha h0.le)
  have b : L (r-1) * exp (c/d) ≤ L r := by
    apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr : (0:ℝ)<r)
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hb (hl (r-1) (by omega)).le).trans
      (level_size_pred (s:=s) hr).le
  have h1 := Real.log_le_log (hl (r+1) (by omega)) a
  have h2 := Real.log_le_log (mul_pos (hl (r-1) (by omega)) (Real.exp_pos _)) b
  rw [Real.log_mul h0.ne' (Real.exp_pos _).ne',Real.log_exp] at h1
  rw [Real.log_mul (hl _ (by omega)).ne' (Real.exp_pos _).ne',Real.log_exp] at h2
  change d*log (L (r+1)) ≤ d*log (L r)+c ∧ d*log (L (r-1)) ≤ d*log (L r)-c
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h1 hd.le,
    mul_le_mul_of_nonneg_left h2 hd.le,mul_div_cancel₀ c hd.ne']

end
end Ledger
end
