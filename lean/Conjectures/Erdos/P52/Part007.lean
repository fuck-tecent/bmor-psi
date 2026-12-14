import Mathlib
import Conjectures.Erdos.P52.Part000
import Conjectures.Erdos.P52.Part001
import Conjectures.Erdos.P52.Part002
import Conjectures.Erdos.P52.Part004
import Conjectures.Erdos.P52.Part005
import Conjectures.Erdos.P52.Part006

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

set_option maxHeartbeats 4000000 in
lemma Isometric.interpolate (h : Isometric p) (f g : I → E) (A : Menu I) (ht : 0 ≤ t) (he : t ≤ 1) :
    p.pull (fun i => f i + t • g i) A ≤ (1-t)*p.pull f A + t*p.pull (fun i => f i + g i) A := by
  let u (r : ℝ) (i : I) := f i + r • g i
  obtain ⟨c,b⟩ := h.interval_bound f g A
  have m (x y : ℝ) (i : I) : u ((x+y)/2) i = (1/2 : ℝ) • (u x i + u y i) := by
    unfold u
    module
  refine convex_interval (G := fun r => p.pull (u r) A) ((p.pull f).positive _) ((p.pull _).positive _)
    ?_ ?_ b (fun x y _ _ _ => h.moving m _ x y) ht he
  · simp [u]
  simp [u]

set_option maxHeartbeats 4000000 in
lemma Isometric.contract (h : Isometric p) (A : Menu E) (ht : 0 ≤ t) (he : t ≤ 1) :
    p.pull (fun a => t • a) A ≤ t*p A := by
  have e : p.pull (fun _ : E => (0:E)) A = 0 :=
    Tariff.zero_of_gap _ 0 (fun i => by rw [Tariff.pull_gap,p.gap_self]) _
  have k := h.interpolate (fun _ : E => (0:E)) id A ht he
  simp only [id_eq,zero_add,e,mul_zero,show (fun i : E => i) = id from rfl,Tariff.pull_id] at k
  exact k

set_option maxHeartbeats 4000000 in
lemma Least.down (h : Least p) (ht : 0 < t) (he : t ≤ 1) (A : Menu E) :
    p.pull (fun a => t • a) A = t*p A := by
  let q := (p.pull (fun a => t • a)).scale t⁻¹ (inv_pos.mpr ht).le
  have m : Isometric q := by
    intro a b
    unfold q
    rw [Tariff.scale_gap,Tariff.pull_gap,h.metric,dist_eq_norm,dist_eq_norm,← smul_sub,
      norm_smul,Real.norm_eq_abs,abs_of_pos ht,inv_mul_cancel_left₀ ht.ne']
  have u : p = q := h.low q m fun B => (inv_mul_le_iff₀ ht).mpr (h.metric.contract B ht.le he)
  have b := congrArg (fun r : Tariff E => r A) u
  change p A = t⁻¹ * p.pull (fun a => t • a) A at b
  rw [b,mul_inv_cancel_left₀ ht.ne']

end
end Ledger
end

section
namespace Ledger.Least
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

variable (h : Least p)
include h

set_option maxHeartbeats 4000000 in
lemma homogeneous (ht : 0 < t) (A : Menu E) :
    p.pull (fun a => t • a) A = t*p A := by
  rcases le_total t 1 with e|e
  · exact h.down ht e A
  let f := fun a : E => t • a
  have b := h.down (inv_pos.mpr ht) (inv_le_one_of_one_le₀ e) (Menu.send f A)
  change ((p.pull (fun a => t⁻¹ • a)).pull f) A = t⁻¹ * p.pull f A at b
  rw [Tariff.pull_twice,show ((fun a : E => t⁻¹ • a) ∘ f) = id from
    funext (fun _ => inv_smul_smul₀ ht.ne' _),Tariff.pull_id] at b
  rw [b,mul_inv_cancel_left₀ ht.ne']

omit [Nonempty I] in
set_option maxHeartbeats 4000000 in
lemma scale (f : I → E) (ht : 0 < t) (A : Menu I) :
    p.pull (fun i => t • f i) A = t*p.pull f A := by
  have b := h.homogeneous ht (Menu.send f A)
  rwa [← Tariff.pull_at, Tariff.pull_twice] at b

set_option maxHeartbeats 4000000 in
lemma subadd (f g : I → E) (A : Menu I) :
    p.pull (fun i => f i + g i) A ≤ p.pull f A + p.pull g A := by
  have k := Tariff.menu_mid (f := f) (g := g) A (fun i => h.metric.mid (f i) (g i))
  rw [h.scale _ (by norm_num : 0 < (1/2 : ℝ))] at k
  linarith only [k]

omit [Nonempty I] in
set_option maxHeartbeats 4000000 in
lemma cost (f : I → E) (ht : 0 < t) (U : Pack I) :
    (p.pull (fun i => t • f i)).cost U = t*(p.pull f).cost U :=
  h.scale f ht _

end
end Ledger.Least
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}
variable {A B D : Finset E} {a b c v : E}

set_option maxHeartbeats 4000000 in
lemma Least.sum_width (h : Least p) (hd : D.Nonempty)
    (f : ∀ z ∈ D, ∃ x ∈ A, ∃ y ∈ B, z = x+y) : p.width D ≤ p.width A + p.width B := by
  let := hd.to_subtype
  choose x hx y hy he using fun z : ↥D => f z z.property
  let X := Finset.univ.image x
  let Y := Finset.univ.image y
  have m : X ⊆ A := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
    exact hx z
  have n : Y ⊆ B := by
    intro t ht
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ht
    exact hy z
  have k := h.subadd x y (Menu.just (Tile.diag (id : ↥D → ↥D) (Fin 2)))
  have r : (fun i => x i + y i) = (Subtype.val : ↥D → E) := funext fun i => (he i).symm
  rw [r] at k
  have u (a : ↥D → E) : p.pull a (Menu.just (Tile.diag (id : ↥D → ↥D) (Fin 2))) =
      p.width (Finset.univ.image a) * log 2 := by
    change (p.pull a).tile _ = _
    rw [p.pull_tile,Tile.diag_send,Function.comp_id,p.diag_image]
    simp
  rw [u,u,u,show Finset.univ.image (Subtype.val : ↥D → E) = D by ext; simp,← add_mul] at k
  apply (le_of_mul_le_mul_right k (Real.log_pos (by norm_num : (1:ℝ)<2))).trans
  exact add_le_add (p.width_mono (Finset.univ_nonempty.image _) m)
    (p.width_mono (Finset.univ_nonempty.image _) n)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [Finite X] {H : Book S} {D : Finset S}
    {B : Board S X} {t : X → ℤ} {W : ℝ} {p e : ℕ}

set_option maxHeartbeats 4000000 in
lemma Book.pure_free (H : Book S) (h : B.Pure t) (s : S) : H.val B t ≤ 0 := by
  let A := Board.atom s Unit
  have hr := Board.res_pull_mul (1 : Unit → ℤ) (B:=A)
    (f:=fun _ => ()) (fun _ _ _ _ _ => rfl) h
  have hi := H.contract hr
  rw [H.single] at hi
  simpa only [Pi.one_apply,one_mul] using hi

set_option maxHeartbeats 4000000 in
lemma Book.card (H : Book S) (hD : D.Nonempty) (hs : B.supp ⊆ D) (x : X → ℤ) :
    H.val B x ≤ ↑(H.width D * log (Nat.card X)) := by
  let _ := Fintype.ofFinite X
  obtain ⟨s,hs'⟩ := hD
  let u : X → X → ℤ := fun i z => x i * (if z = i then 1 else 0)
  have hh (i : X) : B.Pure (u i) :=
    (B.pure_const _).mul (Board.Pure.one B)
  have eq : x = ∑ i, u i := by ext; simp [u,mul_ite]
  have h := H.total ⟨s,hs'⟩ hs Finset.univ u (b:=0)
    (fun i _ => by rw [WithBot.coe_zero];exact H.pure_free (hh i) s)
  rw [← eq,zero_add,Finset.card_univ,← Nat.card_eq_fintype_card] at h
  exact h

def temp (W : ℝ) (e : ℕ) := max (W*e) 1

set_option maxHeartbeats 4000000 in
lemma temp_pos (W : ℝ) (e : ℕ) : 0 < temp W e := zero_lt_one.trans_le (le_max_right _ _)

set_option maxHeartbeats 4000000 in
lemma Plain.divisible (p : ℕ)
    (hs : D.Nonempty) (hl : B.supp ⊆ D) (hw : H.width D ≤ W)
    (hn : Nat.card X ≤ p^e) (y : X → ℤ) :
    Plain H p (temp W e) B ((p:ℤ) • y) 0 := by
  rw [← pow_one (p:ℤ)]
  apply Plain.shift
  refine (H.card hs hl y).trans (WithBot.coe_le_coe.mpr ?_)
  have h1 : log (Nat.card X) ≤ e * log p := by
    by_cases h : Nat.card X = 0
    · rw [h,Nat.cast_zero,Real.log_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
    have hm := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
      (Nat.cast_le.mpr hn : (Nat.card X:ℝ) ≤ (p^e:ℕ))
    rwa [Nat.cast_pow,Real.log_pow] at hm
  rw [rate,Nat.cast_one,one_mul,zero_add]
  refine (mul_le_mul_of_nonneg_left h1 (H.positive D)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right hw
    (Nat.cast_nonneg _)).trans (le_max_left _ _)) (Real.log_natCast_nonneg _)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y I : Type} [Finite X] [Finite Y] {H : Book S} {p : ℕ}
    {F G : S → S → Prop} {ρ a b : ℝ} {D : Finset S} {B : Board S X} {C : Board S Y}
    {x : X → ZMod p} {y : Y → ZMod p} {z : X → ZMod p}

def Lift (H : Book S) (p : ℕ) (ρ : ℝ) (F : S → S → Prop)
    (B : Board S X) (x : X → ZMod p) (a : ℝ) :=
  ∃ t : X → ℤ, Int.cast ∘ t = x ∧ Tight H p ρ F B t a

namespace Lift

set_option maxHeartbeats 4000000 in
lemma mono (h : Lift H p ρ F B x a) (he : a ≤ b) : Lift H p ρ F B x b := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht,h.mono he⟩

set_option maxHeartbeats 4000000 in
lemma more (h : Lift H p ρ F B x a) (hr : ∀ s t, F s t → G s t) :
    Lift H p ρ G B x a := by
  obtain ⟨t,ht,h⟩ := h
  exact ⟨t,ht,h.more hr⟩

set_option maxHeartbeats 4000000 in
lemma zero (H : Book S) (p : ℕ) (ρ : ℝ) (F : S → S → Prop) (B : Board S X) (a : ℝ) :
    Lift H p ρ F B 0 a := ⟨0,by ext;simp,Tight.zero H p ρ F B a⟩

set_option maxHeartbeats 4000000 in
lemma reduce {t : X → ℤ} (h : H.val B t ≤ ↑a) :
    Lift H p ρ F B (Int.cast ∘ t) a := ⟨t,rfl,Tight.initial h⟩

set_option maxHeartbeats 4000000 in
lemma neg (h : Lift H p ρ F B x a) : Lift H p ρ F B (-x) a := by
  obtain ⟨t,rfl,h⟩ := h
  exact ⟨-t,by ext;simp,h.neg⟩

set_option maxHeartbeats 4000000 in
lemma product (h : Lift H p ρ F B x a) (k : Lift H p ρ F C y b) :
    Lift H p ρ F (B.prod C) (tmul x y) (a+b) := by
  obtain ⟨t,rfl,ht⟩ := h
  obtain ⟨u,rfl,hu⟩ := k
  exact ⟨tmul t u,by ext;simp,ht.product hu⟩

set_option maxHeartbeats 4000000 in
lemma power (n : ℕ) (h : Lift H p ρ F B x a) :
    Lift H p ρ F (B.pow n) (tpow x n) (n*a) := by
  obtain ⟨t,rfl,ht⟩ := h
  exact ⟨tpow t n,by ext;simp,ht.power _⟩

set_option maxHeartbeats 4000000 in
lemma add (h : Lift H p ρ F B x a) (k : Lift H p ρ F B z a) (hs : D.Nonempty)
    (hl : B.supp ⊆ D) (hF : Inside D F) :
    Lift H p ρ F B (x+z) (a+H.toll D) := by
  obtain ⟨t,rfl,ht⟩ := h
  obtain ⟨u,rfl,hu⟩ := k
  exact ⟨t+u,by ext;simp,ht.add hu hs hl hF⟩

set_option maxHeartbeats 4000000 in
lemma sum [Fintype I] {v : I → X → ZMod p} (hs : D.Nonempty) (hl : B.supp ⊆ D)
    (hF : Inside D F) (h : ∀ i, Lift H p ρ F B (v i) a) :
    Lift H p ρ F B (∑ i, v i) (a + H.width D * log (Fintype.card I)) := by
  choose t ht hv using h
  refine ⟨∑ i, t i,?_,Tight.sum hs hl hF hv⟩
  funext x
  simp [← ht]

set_option maxHeartbeats 4000000 in
lemma move [Fact p.Prime] (h : Lift H p ρ F B x a) (r : B.Res x C y) :
    Lift H p ρ F C y a := by
  obtain ⟨t,rfl,ht⟩ := h
  let _ := Fintype.ofFinite X
  obtain ⟨f,hf,e⟩ := (Board.res_iff ..).mp r
  obtain ⟨g,hg,rfl⟩ := hf.lift
  refine ⟨fun y => ∑ x, t x * g (x,y),?_,ht.move ((Board.res_iff ..).mpr ⟨g,hg,fun _ => rfl⟩)⟩
  ext i
  simp [e]

set_option maxHeartbeats 4000000 in
lemma line [NormedAddCommGroup S] (hg : Geometric H) (s t : S) (X : Type) [Finite X] :
    Lift H p ρ F (Board.wire s t X) (wire X (ZMod p)) (dist s t * log (Nat.card X)) := by
  rcases isEmpty_or_nonempty X with he|he
  · rw [show wire X (ZMod p) = 0 from Subsingleton.elim ..]
    exact zero ..
  rw [← hg.segment]
  exact ⟨wire X ℤ,by ext; simp [wire],(Plain.wire H p ρ s t X).close F⟩

end Lift

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} {B : Board S X} {D : Finset S} {H : Book S}
  {m n : ℕ} {x y : X → ℤ} {a b g h : ℝ}

set_option maxHeartbeats 4000000 in
lemma divisibility (hi : ∀ z, (m:ℤ) ∣ x z - y z) (n : ℕ) :
    ∀ z, ((m^n:ℕ):ℤ) ∣ early (x-y) y (2*n) (1/2) z := by
  intro z
  rw [early,Finset.sum_apply,Nat.cast_pow]
  refine Finset.dvd_sum fun u hu => ?_
  have hc := (Finset.mem_filter.mp hu).2
  push_cast at hc
  have hn : counts u ≤ n := by
    exact_mod_cast (by linarith : (counts u:ℝ) ≤ n)
  have hs : n ≤ ∑ i, (if u i then 0 else 1 : ℕ) := by
    have he : counts u + ∑ i, (if u i then 0 else 1 : ℕ) = 2*n := by
      rw [counts,← Finset.sum_add_distrib]
      have e : ∀ i, (if u i then 1 else 0 : ℕ) + (if u i then 0 else 1 : ℕ) = 1 :=
        fun i => by split <;> simp
      simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_one]
    omega
  refine (pow_dvd_pow (m:ℤ) hs).trans ?_
  rw [← Finset.prod_pow_eq_pow_sum, strand]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ => ?_
  cases u i <;> simp [coordinate,hi]

set_option maxHeartbeats 4000000 in
lemma pay [Finite X] (hD : D.Nonempty) (hL : B.supp ⊆ D) (hx : H.val B x ≤ ↑h)
    (hy : H.val B y ≤ ↑(h-g)) (hg : 4*H.toll D + 2 ≤ g) (n : ℕ) :
    H.val (B.pow (2*n)) (late (x-y) y (2*n) (1/2)) ≤ ↑(2*(n:ℝ)*h-2*n) := by
  have ht := H.toll_nn D
  have hz := H.add hD hL hx (z:=-y) (by
    rw [H.neg];exact hy.trans (WithBot.coe_le_coe.mpr (by linarith)))
  rw [← sub_eq_add_neg] at hz
  have hy' : H.val B y ≤ ↑(h + H.toll D - g) :=
    hy.trans (WithBot.coe_le_coe.mpr (by linarith))
  refine (late_bound hD hL (by linarith : 0 ≤ g) hz hy' (2*n) (1/2)).trans
    (WithBot.coe_le_coe.mpr ?_)
  push_cast
  linarith only [mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

set_option maxHeartbeats 4000000 in
lemma match_power (hi : ∀ z, (m:ℤ) ∣ x z-y z) (n : ℕ) :
    ∃ z, ((m^n:ℕ):ℤ) • z = tpow x (2*n) + -late (x-y) y (2*n) (1/2) := by
  obtain ⟨z,hz⟩ := div_scalar (divisibility hi n)
  have h := cuts (x-y) y (2*n) (1/2)
  rw [sub_add_cancel,hz] at h
  exact ⟨z,by rw [h,add_neg_cancel_right]⟩

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [Finite X] {H : Book S} {B : Board S X} {D : Finset S}
  {m : ℕ} {x y : X → ℤ} {u d b g θ : ℝ}

set_option maxHeartbeats 4000000 in
lemma Tested.small (ht : Tested H) (hD : D.Nonempty) (hL : B.supp ⊆ D)
    (hm : 0 < m) (hi : ∃ z, (m:ℤ) • z = x + y)
    (hx : Arch x u) (hy : Arch y (u+d)) (hd : 0 ≤ d)
    (hsep : u+θ*d+log 2 ≤ log m - 1)
    (hg : H.toll D ≤ g) (hθ : 2*H.toll D + 1 ≤ θ*g)
    (hp : H.val B y ≤ ↑b) : H.val B x ≤ ↑(b+g) := by
  by_contra! hh
  have hn : x ≠ 0 := by intro e; simp [e] at hh
  rw [H.val_eq_real B hn,WithBot.coe_lt_coe] at hh
  obtain ⟨z,hz⟩ := hi
  obtain ⟨hnz,hcost⟩ := Book.stability hD hL hm hz (H.val_eq_real B hn).ge hp
    (by linarith)
  apply ht B hnz m hm
  intro n
  refine ⟨early x y n θ,late x y n θ,?_,?_,?_⟩
  · rw [← tpow_scale,hz,cuts _ _ _ θ]
  · exact (early_bound hx hy hd n θ).mono (mul_le_mul_of_nonneg_left hsep (Nat.cast_nonneg _))
  have hx' := (H.val_eq_real B hn).le.trans (WithBot.coe_le_coe.mpr hcost)
  have hy' : H.val B y ≤ ↑(H.real B z + H.toll D - g) :=
    hp.trans (WithBot.coe_le_coe.mpr (by linarith))
  exact (late_bound hD hL ((H.toll_nn _).trans hg) hx' hy' n θ).trans
    (WithBot.coe_le_coe.mpr (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)))

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [Finite X] {H : Book S} {B : Board S X} {D : Finset S}
    {x y : X → ℤ} {m : ℕ} {u b : ℝ}

set_option maxHeartbeats 4000000 in
lemma test_parameters {v : ℝ} (hv : 0 ≤ v) (τ : ℝ) :
    ∃ θ G : ℝ, 0 < θ ∧ θ * (2*(v + log 2)) ≤ 1 ∧ τ ≤ G ∧ 2*τ+1 ≤ θ * G := by
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  let θ := 1 / (2*(v + log 2))
  have hp : 0 < θ := by unfold θ; positivity
  refine ⟨θ,max τ ((2*τ+1)/θ),hp,?_,le_max_left ..,?_⟩
  · exact (div_mul_cancel₀ 1 (by positivity : (2*(v + log 2)) ≠ 0)).le
  rw [← div_le_iff₀' hp]
  exact le_max_right ..

set_option maxHeartbeats 4000000 in
theorem Tested.congruence (ht : Tested H) (hD : D.Nonempty) (hL : B.supp ⊆ D)
    (hm : 0 < m) (hi : ∀ i, (m:ℤ) ∣ x i - y i) (hu : 0 ≤ u)
    (hx : Arch x u) (hs : 2*u+4 ≤ log m)
    (hy : H.val B y ≤ ↑b) :
    H.val B x ≤ ↑(b + (4*H.toll D+2)) := by
  by_contra! hh
  have hn : x ≠ 0 := by intro h; simp [h] at hh
  rw [H.val_eq_real B hn,WithBot.coe_lt_coe] at hh
  obtain ⟨v₁,hv₁,hx₁⟩ := Arch.exists_rate (x-y)
  obtain ⟨v₂,_,hy₂⟩ := Arch.exists_rate y
  let v := max v₁ v₂
  have hv : 0 ≤ v := hv₁.trans (le_max_left ..)
  have h₁ : Arch (x-y) v := hx₁.mono (le_max_left ..)
  have h₂ : Arch y v := hy₂.mono (le_max_right ..)
  obtain ⟨θ,G,_,hθ,hG,hθG⟩ := test_parameters hv (H.toll D)
  obtain ⟨n,hN⟩ := exists_nat_gt (max 1 G)
  obtain ⟨hn₁,hn₂⟩ := max_lt_iff.mp hN
  let d := 2 * (n:ℝ) * (v + log 2)
  have hd : 0 ≤ d := by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold d; positivity
  have lo := hx.tpow (2*n)
  have hz : Arch (-late (x-y) y (2*n) (1/2)) (↑(2*n:ℕ)*u+d) := by
    apply Arch.neg
    refine (portion_bound h₁ h₂ _).mono ?_
    unfold d
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hu]
  have ht' := pay hD hL (H.val_le_real B x)
    (y:=y) (g:=4*H.toll D+2) (hy.trans (WithBot.coe_le_coe.mpr (by linarith))) le_rfl n
  have he : ↑(2*n:ℕ)*u+θ*d+log 2 ≤ log (↑(m^n:ℕ)) - 1 := by
    rw [Nat.cast_pow,Real.log_pow]
    unfold d
    push_cast
    linarith only [Real.log_two_lt_d9,hn₁,
      mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_left hθ (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have g := ht.small hD ((B.supp_pow _).trans hL) (pow_pos hm n) (match_power hi n)
    lo hz hd he hG hθG ((H.neg ..).le.trans ht')
  rw [H.power,H.val_eq_real B hn,
    ← WithBot.coe_nsmul,nsmul_eq_mul,WithBot.coe_le_coe] at g
  push_cast at g
  linarith

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Finset
variable {S X : Type} [Finite X] {H : Book S} {B : Board S X} {D : Finset S}
    {x : X → ℤ} {P : Finset ℕ} {g ρ h u : ℝ}

def joins (P : Finset ℕ) (ρ g : ℝ) (n : ℕ) := ∏ p ∈ P, p^order p ρ g n
set_option maxHeartbeats 4000000 in
lemma joins_pos (hp : ∀ p ∈ P, p.Prime) (ρ g : ℝ) (n : ℕ) : 0 < joins P ρ g n :=
  Finset.prod_pos (fun _p h => pow_pos (hp _ h).pos _)

set_option maxHeartbeats 4000000 in
lemma joins_large (hp : ∀ p ∈ P, p.Prime) (hr : 0 < ρ) (g : ℝ) (n : ℕ) :
    (P.card:ℝ)*n*g ≤ 4*ρ*log (joins P ρ g n) := by
  rw [joins,Nat.cast_prod, Real.log_prod (fun p h => Nat.cast_ne_zero.mpr
    (pow_ne_zero _ (hp p h).ne_zero)),Finset.mul_sum]
  have h := Finset.sum_le_sum (s:=P) fun p hi => order_low (g:=g) (hp p hi) hr n
  rw [Finset.sum_const,nsmul_eq_mul,← mul_assoc] at h
  exact h

set_option maxHeartbeats 4000000 in
lemma Plain.combine_primes (hp : ∀ p ∈ P, p.Prime) (hr : 0 < ρ)
    (hD : D.Nonempty) (hL : B.supp ⊆ D) (hg : 0 < g)
    (pa : ∀ p ∈ P, Plain H p ρ B x (h - g)) :
    ∀ᶠ n : ℕ in atTop, ∃ y : (Fin n → X) → ℤ,
      (∀ z, (joins P ρ g n:ℤ) ∣ tpow x n z - y z) ∧
      H.val (B.pow n) y ≤ ↑(n * (h - g/2) + H.width D * log P.card) := by
  have hpa := (Filter.eventually_all_finset P).mpr fun p h =>
    Plain.approximation hg (hp p h) hr hD hL (pa p h)
  filter_upwards [hpa] with n hn
  refine book_crt (m:=fun p => p^order p ρ g n) hD ((B.supp_pow _).trans hL)
    (fun p h => pow_ne_zero _ (hp p h).ne_zero) ?_ hn
  intro p hi q hj h
  exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp _ hi) (hp _ hj)).mpr h)

set_option maxHeartbeats 4000000 in
lemma Tested.mass (t : Tested H) (hp : ∀ p ∈ P, p.Prime) (hr : 0 < ρ)
    (hx : x ≠ 0) (ha : Arch x u) (hu : 0 ≤ u)
    (hD : D.Nonempty) (hL : B.supp ⊆ D) (hg : 0 < g)
    (pa : ∀ p ∈ P, Plain H p ρ B x (H.real B x - g)) :
    (P.card:ℝ)*g ≤ 8*ρ*u := by
  by_contra! hh
  have hsep : 0 < (P.card:ℝ)*g-8*ρ*u := sub_pos.mpr hh
  obtain ⟨n,⟨y,hy,hz⟩,hi,hk⟩ := ((Plain.combine_primes hp hr hD hL hg pa).and
    ((big hsep (16*ρ)).and (big (show 0 < g/2 by positivity)
      (H.width D*log P.card + (4*H.toll D+2))))).exists
  have hm : 2*((n:ℝ)*u) + 4 ≤ log (joins P ρ g n) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 4*ρ)
    linarith only [hi,joins_large hp hr g n]
  have hs := t.congruence hD ((B.supp_pow _).trans hL) (joins_pos hp ρ g n) hy
    (mul_nonneg (Nat.cast_nonneg _) hu) (ha.tpow n) hm hz
  rw [H.power,H.val_eq_real B hx,← WithBot.coe_nsmul,nsmul_eq_mul,
    WithBot.coe_le_coe] at hs
  linarith only [hs,hk]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [NormedAddCommGroup S] [Finite X] {H : Book S} {B : Board S X}
    {x : X → ℤ} {p : ℕ} {ρ a : ℝ} {d : S} {D : Finset S} {P : Finset ℕ}

set_option maxHeartbeats 4000000 in
lemma Ride.peel_direction (h : Ride H p ρ (directed (insert d D)) B x a) :
    ∃ U : Pack S, Parallel d U ∧
      Ride H p ρ (directed D) (B.prod U.B) (tmul x U.x) (a+U.bill H) := by
  induction h with
  | plain hp =>
    exact ⟨Pack.unit d,.unit d,.plain (hp.product ((Pack.unit d).plain _ _ _))⟩
  | @drop _ _ _ _ a s t hr J _ _ _ ih =>
    obtain ⟨U,hu,hU⟩ := ih
    rcases Finset.mem_insert.mp hr with e|e
    · refine ⟨(Pack.line s t J).pair U,.pair (.line e J) hu,?_⟩
      rw [Pack.bill_pair,Pack.bill_line,← add_assoc]
      exact hU.pull (f:=fun z => ((z.1,z.2.1),z.2.2))
        (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩) (fun _ => (mul_assoc ..).symm)
    refine ⟨U,hu,Ride.drop (s:=s) (t:=t) e J ?_⟩
    rw [add_right_comm a]
    refine hU.pull (f:=fun z => ((z.1.1,z.2),z.1.2))
      (fun _ _ _ h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩) ?_
    intro z
    simp only [tmul_apply]
    exact mul_right_comm ..

set_option maxHeartbeats 4000000 in
lemma Ride.common_direction (h : ∀ p ∈ P, Ride H p ρ (directed (insert d D)) B x a) :
    ∃ U : Pack S, Parallel d U ∧
      ∀ p ∈ P, Ride H p ρ (directed D) (B.prod U.B) (tmul x U.x) (a+U.bill H) := by
  induction P using Finset.induction_on with
  | empty => exact ⟨Pack.unit d,.unit d,by simp⟩
  | @insert q P _ ih =>
    obtain ⟨U,hu,hU⟩ := (h q (Finset.mem_insert_self ..)).peel_direction
    obtain ⟨V,hv,hV⟩ := ih fun p hp => h p (Finset.mem_insert_of_mem hp)
    refine ⟨U.pair V,.pair hu hv,fun p hp => ?_⟩
    rw [Pack.bill_pair]
    rcases Finset.mem_insert.mp hp with rfl|hp
    · rw [← add_assoc]
      exact (hU.product (.plain (V.plain _ _ _))).pull
        (f:=fun z => ((z.1,z.2.1),z.2.2)) (fun _ _ _ h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩)
        (fun _ => (mul_assoc ..).symm)
    rw [add_comm (U.bill H),← add_assoc]
    refine ((hV p hp).product (.plain (U.plain _ _ _))).pull
      (f:=fun z => ((z.1,z.2.2),z.2.1)) (fun _ _ _ h => ⟨⟨h.1,h.2.2⟩,h.2.1⟩) ?_
    intro z
    change x z.1 * (U.x z.2.1 * V.x z.2.2) = x z.1 * V.x z.2.2 * U.x z.2.1
    ring

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] {d : S} {U : Pack S} {H : Book S}

set_option maxHeartbeats 4000000 in
lemma Geometric.twice (hg : Geometric H) {s t : S} (ht : t-s = d)
    (J : Type) [Finite J] [Nonempty J] :
    H.cost s (t+d) J = 2*H.cost s t J := by
  have he : t+d-s = (2:ℝ) • (t-s) := by rw [two_smul,← ht]; abel
  rw [hg.segment,hg.segment,dist_comm s (t+d),dist_comm s t,dist_eq_norm,dist_eq_norm,
    he,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_assoc]

set_option maxHeartbeats 4000000 in
lemma Parallel.double (hu : Parallel d U) (hg : Geometric H) :
    ∃ V : Pack S, Parallel (d+d) V ∧ weight V.x = weight U.x ∧ V.bill H = 2*U.bill H ∧
      (U.B.prod (U.B.shift d)).Res (tmul U.x U.x) V.B V.x := by
  induction hu with
  | unit s =>
    refine ⟨Pack.unit s,.unit s,rfl,by simp,?_⟩
    exact Board.takeAlong (f:=fun z => (z,z))
      (fun _ _ _ _ => ⟨fun _ => Subsingleton.elim ..,fun _ => Subsingleton.elim ..⟩)
      (fun _ => (one_mul (1:ℤ)).symm)
  | @line s t ht J _ _ =>
    have h1 : t+d-s = d+d := by rw [← ht]; abel
    refine ⟨Pack.line s (t+d) J,.line h1 J,rfl,hg.twice ht J,?_⟩
    have hh : s+d = t := by rw [← ht]; abel
    change ((Board.wire s t J).prod ((Board.wire s t J).shift d)).Res _ (Board.wire s (t+d) J) _
    rw [Board.shift_wire,hh]
    exact splice s t (t+d) J
  | @pair U V _ _ ih ik =>
    obtain ⟨U',hU,eU,cU,u⟩ := ih
    obtain ⟨V',hV,eV,cV,v⟩ := ik
    refine ⟨U'.pair V',.pair hU hV,?_,?_,?_⟩
    · change weight (tmul U'.x V'.x) = weight (tmul U.x V.x)
      rw [weight_tmul,weight_tmul,eU,eV]
    · rw [Pack.bill_pair,Pack.bill_pair,cU,cV,mul_add]
    exact (rearrange U.B V.B (U.B.shift d) (V.B.shift d) U.x V.x U.x V.x).trans (u.tmul v)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    {H : Book S} {ρ u v g : ℝ} {P : Finset ℕ} {D : Finset S} {d : S}
    {T W : Pack S}

def Pack.shift (T : Pack S) (d : S) : Pack S := ⟨T.X,T.B.shift d,T.x,T.live⟩

def Receives (H : Book S) (ρ : ℝ) (P : Finset ℕ) (D : Finset S) (T : Pack S) (g : ℝ) :=
  ∀ p ∈ P, Ride H p ρ (directed D) T.B T.x (T.bill H - g)

def Mass (H : Book S) (ρ : ℝ) (P : Finset ℕ) (D : Finset S) :=
  ∀ T : Pack S, ∀ u g : ℝ, 0 ≤ u → Arch T.x u → 0 < g →
    Receives H ρ P D T g → (P.card:ℝ)*g ≤ 8*ρ*u

omit [NormedSpace ℝ S] in
set_option maxHeartbeats 4000000 in
lemma Pack.bill_shift (hg : Geometric H) (T : Pack S) (d : S) : (T.shift d).bill H = T.bill H :=
  hg.real T.B T.x d

set_option maxHeartbeats 4000000 in
lemma Receives.double (h : Receives H ρ P D (T.pair W) g)
    (hg : Geometric H) (hw : Parallel d W) :
    ∃ V : Pack S, Parallel (d+d) V ∧ weight V.x = weight W.x ∧
      Receives H ρ P D ((T.pair (T.shift d)).pair V) (2*g) := by
  obtain ⟨V,hv,ev,bv,r⟩ := hw.double hg
  refine ⟨V,hv,ev,fun p hp => ?_⟩
  have a := h p hp
  have b := (a.product (a.shift_sites hg d)).move
    (rearrange T.B W.B (T.B.shift d) (W.B.shift d) T.x W.x T.x W.x)
  have c := b.move ((Board.res_refl _ _).tmul r)
  rw [Pack.bill_pair,Pack.bill_pair,Pack.bill_shift hg,bv]
  apply c.mono
  rw [Pack.bill_pair]
  exact le_of_eq (by ring)

set_option maxHeartbeats 4000000 in
lemma Receives.amplify (h : Receives H ρ P D (T.pair W) g)
    (hg : Geometric H) (hw : Parallel d W) (hm : Mass H ρ P D)
    (hu : 0 ≤ u) (ha : Arch T.x u) (hv : 0 ≤ v) (hb : Arch W.x v) (he : 0 < g)
    (n : ℕ) :
    2^n * ((P.card:ℝ)*g) ≤ 8*ρ*(2^n*u+v) := by
  induction n generalizing T W d u g with
  | zero =>
    rw [pow_zero,one_mul,one_mul]
    exact hm _ _ _ (add_nonneg hu hv) (ha.tmul hb) he h
  | succ n ih =>
    obtain ⟨V,hV,eV,q⟩ := h.double hg hw
    have hh : Arch V.x v := by rw [Arch,eV]; exact hb
    have k := ih q hV (add_nonneg hu hu) (ha.tmul ha) hh (by positivity)
    rw [pow_succ]
    linarith only [k]

set_option maxHeartbeats 4000000 in
lemma Mass.insert (hm : Mass H ρ P D) (hg : Geometric H) (d : S) :
    Mass H ρ P (insert d D) := by
  intro T u g hu ha he h
  obtain ⟨W,hw,z⟩ := Ride.common_direction h
  obtain ⟨v,hv,hb⟩ := Arch.exists_rate W.x
  have q : Receives H ρ P D (T.pair W) g := by
    intro p hp
    rw [Pack.bill_pair,add_sub_right_comm]
    exact z p hp
  by_contra! err
  have pos := sub_pos.mpr err
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (8*ρ*v/(P.card*g-8*ρ*u))
    (by norm_num : (1:ℝ) < 2)
  linarith only [(div_lt_iff₀ pos).mp hn,q.amplify hg hw hm hu ha hv hb he n]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [NormedAddCommGroup S] [Finite X] {H : Book S}
    {B : Board S X} {x : X → ℤ} {ρ u g a : ℝ} {P : Finset ℕ} {p : ℕ}

omit [NormedAddCommGroup S] in
set_option maxHeartbeats 4000000 in
lemma Ride.no_wires {R : S → S → Prop} (h : Ride H p ρ R B x a)
    (hR : ∀ s t, ¬ R s t) : Plain H p ρ B x a := by
  cases h with
  | plain h => exact h
  | drop r _ _ => exact (hR _ _ r).elim

variable [NormedSpace ℝ S]

set_option maxHeartbeats 4000000 in
lemma Tested.directions (t : Tested H) (hg : Geometric H) (hp : ∀ p ∈ P, p.Prime)
    (hr : 0 < ρ) (D : Finset S) : Mass H ρ P D := by
  induction D using Finset.induction_on with
  | empty =>
    intro T u g hu ha he h
    let C := insert (0:S) T.B.finite_supp.toFinset
    have hs : T.B.supp ⊆ C := fun s e => Finset.mem_insert_of_mem
      (T.B.finite_supp.mem_toFinset.mpr e)
    exact t.mass (B:=T.B) hp hr T.live ha hu (Finset.insert_nonempty _ _) hs he
      (fun p h' => (h p h').no_wires (by simp [directed]))
  | insert d _ _ ih => exact ih.insert hg d

set_option maxHeartbeats 4000000 in
lemma Tested.pad_bound (t : Tested H) (hg : Geometric H) (hp : ∀ p ∈ P, p.Prime)
    (hr : 0 < ρ) (hx : x ≠ 0) (hu : 0 ≤ u) (ha : Arch x u) (he : 0 < g)
    {A : Finset S} {R : S → S → Prop} (hR : Inside A R)
    (q : ∀ p ∈ P, Ride H p ρ R B x (H.real B x - g)) :
    (P.card:ℝ)*g ≤ 8*ρ*u := by
  let D := (A ×ˢ A).image fun z => z.2-z.1
  apply t.directions hg hp hr D ⟨X,B,x,hx⟩ u g hu ha he
  intro p h
  exact (q p h).more fun s r e =>
    Finset.mem_image.mpr ⟨(s,r),Finset.mem_product.mpr (hR s r e),rfl⟩

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter
variable {S X : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [Finite X]
    {B : Board S X} {x : X → ℤ} {H : Book S} {ρ : ℝ}
    {R : S → S → Prop} {D : Finset S}

set_option maxHeartbeats 4000000 in
lemma Tested.exceptions (t : Tested H) (hg : Geometric H) (hr : 0 < ρ) (hx : x ≠ 0)
    (hD : Inside D R) {g : ℝ} (he : 0 < g) :
    {p : ℕ | p.Prime ∧ Tight H p ρ R B x (H.real B x-g)}.Finite := by
  obtain ⟨u,hu,ha⟩ := Arch.exists_rate x
  by_contra h
  obtain ⟨n,hn⟩ := exists_nat_gt (8*ρ*u/(g/2))
  obtain ⟨P,hP,hc⟩ := Set.Infinite.exists_subset_card_eq h n
  have a : ∀ p ∈ P, Ride H p ρ R B x (H.real B x-g/2) := fun p hp =>
    ((hP hp).2 _ (half_pos he)).mono (le_of_eq (by ring))
  have hh := t.pad_bound hg (fun p hp => (hP hp).1) hr hx hu ha (half_pos he) hD a
  rw [hc] at hh
  exact (not_le_of_gt ((div_lt_iff₀ (half_pos he)).mp hn)) hh

set_option maxHeartbeats 4000000 in
lemma Tested.available (t : Tested H) (hg : Geometric H) (hr : 0 < ρ) (hx : x ≠ 0)
    (hD : Inside D R) (B : Board S X) :
    ∀ᶠ p : ℕ in atTop, p.Prime →
      ∀ a : ℝ, Tight H p ρ R B x a → H.real B x ≤ a+1 := by
  obtain ⟨N,hN⟩ := (t.exceptions (B:=B) hg hr hx hD (show (0:ℝ)<1 by norm_num)).bddAbove
  filter_upwards [eventually_gt_atTop N] with p hp hq a ha
  by_contra! err
  exact (not_le_of_gt hp) (hN ⟨hq,ha.mono (by linarith only [err])⟩)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} [Finite X] [Finite Y] {H : Book S} {p e n : ℕ}
    {B L R M : Board S X} {D A : Finset S} {F G : S → S → Prop}
    {W a b : ℝ} {x : X → ZMod p} {t : X → ℤ}

set_option maxHeartbeats 4000000 in
lemma Lift.change (h : Lift H p (temp W e) F B (Int.cast ∘ t) a)
    (hs : A.Nonempty) (hl : B.supp ⊆ A) (hF : Inside A F) (hw : H.width A ≤ W)
    (hn : Nat.card X ≤ p^e) (ha : 0 ≤ a) :
    Tight H p (temp W e) F B t (a + H.toll A) := by
  obtain ⟨u,he,hu⟩ := h
  have hd (i : X) : (p:ℤ) ∣ (t-u) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Pi.sub_apply,Int.cast_sub, sub_eq_zero]
    exact (congrFun he i).symm
  obtain ⟨z,hz⟩ := div_scalar hd
  have hi : Plain H p (temp W e) B (t-u) a := hz.symm ▸ (Plain.divisible p hs hl hw hn z).mono ha
  simpa only [sub_add_cancel] using (hi.close F).add hu hs hl hF

variable [NormedAddCommGroup S] [NormedSpace ℝ S]

set_option maxHeartbeats 4000000 in
lemma Lift.midpoint (hg : Geometric H) (w : Walk D n L R M)
    (hx : Lift H p (temp W e) (withinSet D) L x a)
    (hy : Lift H p (temp W e) F R x b)
    (hi : ∀ s t, F s t → withinSet D s t)
    (hs : A.Nonempty) (hl : R.supp ⊆ A) (hF : Inside A F) (hw : H.width A ≤ W)
    (hn : Nat.card X ≤ p^e) (hb : 0 ≤ b) :
    Lift H p (temp W e) (withinSet D) M x ((a+b+H.toll A)/2) := by
  obtain ⟨t,rfl,ht⟩ := hx
  rw [add_assoc]
  exact ⟨t,rfl,hg.midway _ _ _ _ w ht ((hy.change hs hl hF hw hn hb).more hi)⟩

omit [NormedSpace ℝ S] in
set_option maxHeartbeats 4000000 in
lemma Lift.target [Nonempty Y] {s r : S} (hg : Geometric H)
    (hc : ∀ u : ℝ, Tight H p (temp W e) (withinSet D) B t u → H.real B t ≤ u+1)
    (h : Lift H p (temp W e) (withinSet D) (B.prod (Board.wire s r Y))
      (tmul (Int.cast ∘ t) (wire Y (ZMod p))) a)
    (hl : B.supp ⊆ D) (hs : s ∈ D) (hr : r ∈ D) (hw : H.width D ≤ W)
    (hn : Nat.card X * Nat.card Y ^ 2 ≤ p^e) (ha : 0 ≤ a) :
    H.real B t + dist s r * log (Nat.card Y) ≤ a + H.toll D + 1 := by
  have eq : (Int.cast ∘ tmul t (wire Y ℤ) : X × Y × Y → ZMod p) =
      tmul (Int.cast ∘ t) (wire Y (ZMod p)) := by ext; simp [wire]
  rw [← eq] at h
  have hk := h.change ⟨s,hs⟩ ((withinSet.inside D).extra hl ⟨hs,hr⟩ Y) (withinSet.inside D)
    hw (by simpa only [Nat.card_prod,sq] using hn) ha
  have hq := hc (a+H.toll D-H.cost s r Y) (Tight.drop ⟨hs,hr⟩ Y
    (hk.mono (le_of_eq (by ring))))
  rw [hg.segment] at hq
  linarith only [hq]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X Y : Type} {B : Board S X} {C : Board S Y}
    {x : X → ℚ} {y : Y → ℚ} {u : X → ℤ} {v : Y → ℤ} {m n : ℕ}

set_option maxHeartbeats 4000000 in
lemma Clears.pure (h : Clears x m u) (hp : B.Pure x) : B.Pure u := by
  intro s a b
  apply Int.cast_injective (α:=ℚ)
  simp only [Int.cast_mul,h.2]
  rw [mul_mul_mul_comm (m:ℚ) (x a), hp s a b]
  ring

set_option maxHeartbeats 4000000 in
lemma Clears.pair (h : Clears x m u) (k : Clears y n v) :
    Clears (tmul x y) (m*n) (tmul u v) := by
  refine ⟨mul_pos h.1 k.1,fun z => ?_⟩
  simp only [tmul_apply,Int.cast_mul,h.2,k.2,Nat.cast_mul]
  ring

variable [Finite X] [Finite Y]

set_option maxHeartbeats 4000000 in
lemma Clears.transfer (h : Clears x m u) (k : Clears y n v) (e : B.Res x C y) :
    ∃ a : ℤ, a ≠ 0 ∧ ∃ b : ℤ, b ≠ 0 ∧ B.Res (a • u) C (b • v) := by
  let _ := Fintype.ofFinite X
  obtain ⟨f,hf,hx⟩ := (Board.res_iff ..).mp e
  obtain ⟨l,g,hg⟩ := clearable f
  have hm := h.1
  have hn := k.1
  have hl := hg.1
  refine ⟨n,by positivity,(m:ℤ)*l,by positivity, (Board.res_iff ..).mpr ⟨g,hg.pure hf,fun j => ?_⟩⟩
  apply Int.cast_injective (α:=ℚ)
  simp only [Pi.smul_apply,smul_eq_mul,Int.cast_sum,Int.cast_mul,Int.cast_natCast,
    k.2,hx,h.2,hg.2,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 4000000 in
lemma Book.qcontract (H : Book S) (e : B.Res x C y) : H.qval C y ≤ H.qval B x := by
  obtain ⟨a,ha,b,hb,f⟩ := (clears_spec x).transfer (clears_spec y) e
  have k := H.contract f
  rwa [H.scale _ _ ha,H.scale _ _ hb] at k

set_option maxHeartbeats 4000000 in
lemma Book.qpair (H : Book S) (B : Board S X) (C : Board S Y) (x : X → ℚ) (y : Y → ℚ) :
    H.qval (B.prod C) (tmul x y) = H.qval B x + H.qval C y := by
  rw [H.of_clear _ ((clears_spec x).pair (clears_spec y)),H.pair]
  rfl

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {X S Y : Type} {x : X → ℚ} {m : ℕ} {u : X → ℤ}

set_option maxHeartbeats 4000000 in
lemma Clears.power (h : Clears x m u) (n : ℕ) :
    Clears (tpow x n) (m^n) (tpow u n) := by
  refine ⟨pow_pos h.1 n,fun z => ?_⟩
  simp [Int.cast_prod,h.2, Finset.prod_mul_distrib]

set_option maxHeartbeats 4000000 in
lemma Clears.scalar (h : Clears x m u) (q : ℚ) :
    Clears (q • x) (m * q.den) (q.num • u) := by
  refine ⟨mul_pos h.1 q.den_pos,fun z => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,h.2,Nat.cast_mul,← Rat.den_mul_eq_num]
  ring

namespace Book
variable (H : Book S) [Finite X] [Finite Y] {B : Board S X} {C : Board S Y} {y : Y → ℚ}

set_option maxHeartbeats 4000000 in
lemma qscale (B : Board S X) {q : ℚ} (hq : q ≠ 0) (x : X → ℚ) :
    H.qval B (q • x) = H.qval B x := by
  have hn : q.num ≠ 0 := by simpa using hq
  rw [H.of_clear _ ((clears_spec x).scalar q),H.scale _ _ hn]
  rfl

set_option maxHeartbeats 4000000 in
lemma qpow (B : Board S X) (x : X → ℚ) (n : ℕ) :
    H.qval (B.pow n) (tpow x n) = n • H.qval B x := by
  rw [H.of_clear _ ((clears_spec x).power n), H.power]
  rfl

set_option maxHeartbeats 4000000 in
lemma qpull {f : Y → X} (hf : C.Local B f) (he : ∀ i, y i = x (f i)) :
    H.qval C y ≤ H.qval B x := by
  rw [show y = fun i => x (f i) from funext he]
  exact H.qcontract (Board.res_pull x hf)

set_option maxHeartbeats 4000000 in
lemma qwire (s t : S) (J : Type) [Finite J] [Nonempty J] :
    H.qval (Board.wire s t J) (wire J ℚ) = ↑(H.cost s t J) := by
  have e : wire J ℚ = Int.cast ∘ wire J ℤ := by ext; simp [wire,apply_ite (Int.cast : ℤ → ℚ)]
  rw [e,H.qval_int]
  exact H.val_eq_real _ (wire_live J)

end Book

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S X : Type} [NormedAddCommGroup S] [NormedSpace ℝ S] [Finite X]
    {H : Book S} {L R M : Board S X} {D : Finset S} {n : ℕ}

set_option maxHeartbeats 4000000 in
lemma Tested.mid (ht : Tested H) (hg : Geometric H) (w : Walk D n L R M) (x : X → ℤ) :
    H.real M x ≤ (H.real L x+H.real R x)/2 := by
  by_cases hx : x = 0
  · simp [Book.real,hx]
  by_contra! err
  let a := (H.real L x+H.real R x)/2
  have he : 0 < H.real M x - a := sub_pos.mpr err
  have ha := ht.exceptions (B:=M) hg (show (0:ℝ) < 1 from one_pos) hx (withinSet.inside D) he
  obtain ⟨N,hN⟩ := ha.bddAbove
  obtain ⟨p,hp,hq⟩ := Nat.exists_infinite_primes (N+1)
  have h := hg.midway p 1 D n w (Tight.initial (H.val_le_real L x))
    (Tight.initial (H.val_le_real R x))
  have hi : p ≤ N := hN ⟨hq,h.mono (show a ≤ H.real M x-(H.real M x-a) by linarith)⟩
  omega

set_option maxHeartbeats 4000000 in
lemma Tested.qmid (ht : Tested H) (hg : Geometric H) (w : Walk D n L R M) (x : X → ℚ) :
    H.qreal M x ≤ (H.qreal L x+H.qreal R x)/2 := ht.mid hg w (cleared x)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {X S : Type} {e z : X → ℚ} {x y : X → ℤ} {a d b g θ : ℝ}
    {m n : ℕ} {B : Board S X} {D : Finset S} {H : Book S}

set_option maxHeartbeats 4000000 in
lemma Clears.extra (h : Clears e m x) (hn : 0 < n) :
    Clears e (m*n) ((n:ℤ) • x) := by
  refine ⟨mul_pos h.1 hn,fun i => ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,h.2]
  ring

set_option maxHeartbeats 4000000 in
lemma Clears.integral (hx : Clears e m x) (hy : Clears z m y)
    (h : ∀ i, ∃ t : ℤ, (e+z) i = t) :
    ∃ u : X → ℤ, (m:ℤ) • u = x+y := by
  choose u hu using h
  refine ⟨u,funext fun i => Int.cast_injective (α:=ℚ) ?_⟩
  simp only [Pi.smul_apply,smul_eq_mul,Pi.add_apply,Int.cast_mul,Int.cast_add,
    Int.cast_natCast,hx.2,hy.2,← hu,mul_add]

set_option maxHeartbeats 4000000 in
lemma Clears.size [Fintype X] (hx : Clears e m x) (he : ∀ i, |(e i:ℝ)| ≤ exp a)
    (hc : (Fintype.card X:ℝ) ≤ exp (2*d)) :
    Arch x (log m + (a+d)) := by
  have hm : 0 < (m:ℝ) := Nat.cast_pos.mpr hx.1
  have hv (i : X) : |(x i:ℝ)| ≤ m*exp a := by
    have ht := congrArg (Rat.cast : ℚ → ℝ) (hx.2 i)
    push_cast at ht
    rw [ht,abs_mul,abs_of_pos hm]
    exact mul_le_mul_of_nonneg_left (he i) hm.le
  rw [Arch,weight_eq]
  refine le_trans (Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    (sq_le_sq.mpr ((hv i).trans (le_abs_self _))))) ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (le_of_eq ?_)
  rw [show 2*(log m+(a+d)) = 2*d + ((log m+a)+(log m+a)) by ring,
    Real.exp_add,Real.exp_add,Real.exp_add,Real.exp_log hm,sq]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {X S : Type} [Fintype X] {e z : X → ℚ} {u h b : ℝ}
    {B : Board S X} {D : Finset S} {H : Book S}

def Book.extra (H : Book S) (D : Finset S) (u : ℝ) :=
  (2*H.toll D+1) * (32*(u+2)/u)

set_option maxHeartbeats 4000000 in
lemma Book.extra_ge (H : Book S) (D : Finset S) (hu : 0 < u) :
    H.toll D ≤ H.extra D u := by
  have hp : 1 ≤ 32*(u+2)/u := (le_div_iff₀ hu).mpr (by linarith)
  have ht := H.toll_nn D
  unfold extra
  exact le_trans (by linarith : H.toll D ≤ 2*H.toll D+1)
    (le_mul_of_one_le_right (by linarith) hp)

set_option maxHeartbeats 4000000 in
lemma Tested.real_lift (t : Tested H) (hs : D.Nonempty) (hl : B.supp ⊆ D)
    (hu : 0 < u) (hh : 8 ≤ u*h)
    (hc : (Fintype.card X:ℝ) ≤ exp (u*h/4))
    (hi : ∀ x, ∃ y : ℤ, (e+z) x = y)
    (he : ∀ i, |(e i:ℝ)| ≤ exp (-(u*h/2)))
    (hz : ∀ i, |(z i:ℝ)| ≤ exp ((u+2)*2*h))
    (hv : H.qval B z ≤ ↑b) :
    H.qval B e ≤ ↑(b+H.extra D u) := by
  obtain ⟨m,x,hx⟩ := clearable e
  obtain ⟨n,y,hy⟩ := clearable z
  have ha := hx.extra hy.1
  have hb := hy.extra hx.1
  rw [Nat.mul_comm n] at hb
  rw [H.of_clear _ ha]
  rw [H.of_clear _ hb] at hv
  have hh' : 0 < h := pos_of_mul_pos_right (by linarith : 0 < u*h) hu.le
  have hc' : (Fintype.card X:ℝ) ≤ exp (2*(u*h/8)) := hc.trans_eq (by ring_nf)
  refine t.small (θ:=u/(32*(u+2))) (d:=4*(u+2)*h)
    hs hl ha.1 (ha.integral hb hi) (ha.size he hc') ((hb.size hz hc').mono ?_)
    (by positivity) ?_ (H.extra_ge D hu) ?_ hv
  · nlinarith only [hh',hh]
  · rw [show u/(32*(u+2))*(4*(u+2)*h) = u*h/8 by field_simp;ring]
    linarith only [hh,Real.log_two_lt_d9]
  unfold Book.extra
  apply le_of_eq
  field_simp

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]

structure Calibrated (H : Book S) : Prop where
  geom : Geometric H
  test : Tested H
  pair (s t : S) : H.width {s,t} = dist s t
  mono {A D : Finset S} (ha : A.Nonempty) (h : A ⊆ D) : H.width A ≤ H.width D
  attach {D : Finset S} {s : S} (hs : s ∈ D) (t : S) :
    H.width (insert t D) ≤ H.width D + dist t s
  triangle (a b c : S) :
    dist a b + dist b c + dist c a ≤ H.width {a,b,c} + H.width {-a,-b,-c}
  equal {J X : Type} [Fintype J] [Nonempty J] [Finite X] [Nonempty X] (u : J → S) :
    H.val (Board.shared u X) (shared J X ℤ) =
      ↑(H.width (Finset.univ.image u) * log (Nat.card X))

 
structure Source where
  E : Type
  [group : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  offset : E
  axis : E
  unit : ‖axis‖ = 1
  sep : ∀ x : ℝ, 1 ≤ ‖offset + x • axis‖
  book : Book E
  ready : Calibrated book

instance instP52Sourcegroup : (fun {α : Sort _} (_ : α) => α) (@Source.group) := @Source.group
instance instP52Sourcespace : (fun {α : Sort _} (_ : α) => α) (@Source.space) := @Source.space

class Drawing where
  source : Source
  u : source.E
  v : source.E
  one_u : ‖u‖ = 1
  one_v : ‖v‖ = 1
  bend : ℝ

abbrev Plane [f : Drawing] := f.source.E
abbrev width [f : Drawing] := f.source.book.width
abbrev flare [f : Drawing] := f.bend
abbrev axisX [f : Drawing] : Plane := f.u
abbrev axisY [f : Drawing] : Plane := f.v
abbrev charges [f : Drawing] : Book Plane := f.source.book

set_option maxHeartbeats 4000000 in
theorem ready [f : Drawing] : Calibrated charges := f.source.ready

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}

variable {S R X : Type} [Finite X]

set_option maxHeartbeats 4000000 in
lemma Tariff.val_send (p : Tariff S) (f : R → S) (B : Board R X) (x : X → ℤ) :
    p.val (B.map f) x = (p.pull f).val B x := by
  by_cases h : x = 0
  · simp [h]
  rw [p.live _ h,Tariff.live _ _ h,p.pull_cost]
  rfl

omit [NormedSpace ℝ E] [Finite X] in
set_option maxHeartbeats 4000000 in
lemma Board.shift_map (B : Board E X) (d : E) :
    B.shift d = B.map (fun a => a+d) := by
  apply Ledger.Board.ext; intro s x y
  constructor
  · rintro h i rfl
    change B.rel (i + d - d) x y at h
    simpa using h
  exact fun h => h (s-d) (sub_add_cancel _ _)

set_option maxHeartbeats 4000000 in
lemma Isometric.geometric (h : Isometric p) : Geometric p.book := by
  constructor
  · intro Y _ B f d
    have t := h.translate id d
    rw [Tariff.pull_id] at t
    rw [p.to_book,p.to_book,B.shift_map,p.val_send]
    exact congrArg (fun a : Tariff E => a.val B f) t
  intro s t J _ _
  rw [p.edge_book,h]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} {p : Tariff S} {A B I : Finset S}

def Increment (p : Tariff S) :=
  ∀ ⦃I A : Finset S⦄, I.Nonempty → I ⊆ A → ∀ z,
    p.width (insert z A) + p.width I ≤ p.width A + p.width (insert z I)

set_option maxHeartbeats 4000000 in
lemma Increment.union (h : Increment p) (hi : I.Nonempty) (ia : I ⊆ A) (ib : I ⊆ B) :
    p.width (A ∪ B) + p.width I ≤ p.width A + p.width B := by
  have e (D : Finset S) :
      p.width (A ∪ D) + p.width I ≤ p.width A + p.width (I ∪ D) := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert z D _ ih =>
      have k : I ∪ D ⊆ A ∪ D := Finset.union_subset_union ia (Finset.Subset.refl _)
      have t := h (hi.mono Finset.subset_union_left) k z
      rw [Finset.union_insert,Finset.union_insert]
      linarith only [ih,t]
  simpa only [Finset.union_eq_right.mpr ib] using e B

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}
variable {A B D : Finset E} {a b c v : E}

def slide (A : Finset E) (v : E) := A.image fun a => a + v

set_option maxHeartbeats 4000000 in
lemma Isometric.slide_width (h : Isometric p) (ha : A.Nonempty) (v : E) :
    p.width (slide A v) = p.width A := by
  have e := h.translate id v
  rw [Tariff.pull_id] at e
  rw [slide,← p.pull_width _ _ ha]
  exact congrArg (fun q : Tariff E => q.width A) e

set_option maxHeartbeats 4000000 in
lemma Isometric.chain (h : Isometric p) (k : Increment p) (ha : a ∈ A) (v : E) (n : ℕ) :
    ∃ D, A ⊆ D ∧ a + (n:ℝ) • v ∈ D ∧
      p.width D ≤ p.width A + n*(p.width (A ∪ slide A v) - p.width A) := by
  have b : A.Nonempty := ⟨a,ha⟩
  induction n with
  | zero => exact ⟨A,Finset.Subset.refl _,by simpa using ha,by simp⟩
  | succ n ih =>
    obtain ⟨D,s,i,u⟩ := ih
    have g : slide A v ⊆ slide D v := Finset.image_mono (fun a => a+v) s
    have t := k.union (I:=slide A v) (b.image (fun a => a+v)) (A:=A ∪ slide A v) Finset.subset_union_right g
    rw [h.slide_width b,h.slide_width (b.mono s)] at t
    refine ⟨(A ∪ slide A v) ∪ slide D v,Finset.Subset.trans Finset.subset_union_left
      Finset.subset_union_left,Finset.mem_union_right _ ?_,?_⟩
    · refine Finset.mem_image.mpr ⟨_,i,?_⟩
      rw [Nat.cast_succ,add_smul,one_smul,add_assoc]
    rw [Nat.cast_succ]
    linarith only [t,u]

set_option maxHeartbeats 4000000 in
lemma Isometric.add_segment (h : Isometric p) (k : Increment p) (ha : A.Nonempty) (v : E) :
    p.width A + ‖v‖ ≤ p.width (A ∪ slide A v) := by
  obtain ⟨a,ha⟩ := ha
  apply le_sub_iff_add_le'.mp
  apply Tariff.slope (c:=p.width A)
  intro n
  obtain ⟨D,s,i,u⟩ := h.chain k ha v n
  have e : p.gap (a + (n:ℝ) • v) a ≤ p.width D :=
    p.width_mono (Finset.insert_nonempty ..) (Finset.insert_subset i (Finset.singleton_subset_iff.mpr (s ha)))
  rw [h,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,Nat.abs_cast] at e
  exact (e.trans u).trans_eq (add_comm ..)

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Type} [Nonempty I] {p q : Tariff E} {t : ℝ}
variable {A B D : Finset E} {a b c v : E}

def stepSet (A : Finset E) (v : E) := A ∪ slide A v

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma stepSet.mem {z : E} (e : z ∈ stepSet A v) : z ∈ A ∨ ∃ t ∈ A, t+v=z := by
  simpa only [stepSet,slide,Finset.mem_union,Finset.mem_image] using e

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma stepSet.live (h : A.Nonempty) (v : E) : (stepSet A v).Nonempty :=
  h.mono Finset.subset_union_left

def corners (a b c : E) := stepSet (stepSet (stepSet {0} (a-b)) (b-c)) (c-a)

omit [NormedSpace ℝ E] in
set_option maxHeartbeats 4000000 in
lemma corners.sums (a b c : E) (z : E) (e : z ∈ corners a b c) :
    ∃ x ∈ ({a,b,c} : Finset E), ∃ y ∈ ({-a,-b,-c} : Finset E), z = x+y := by
  rcases stepSet.mem e with e₁|⟨_,e₁,rfl⟩ <;>
    rcases stepSet.mem e₁ with e₂|⟨_,e₂,rfl⟩ <;>
    rcases stepSet.mem e₂ with e₃|⟨_,e₃,rfl⟩ <;>
    obtain rfl := Finset.mem_singleton.mp e₃
  · exact ⟨a,by simp,-a,by simp,by abel⟩
  · exact ⟨a,by simp,-b,by simp,by abel⟩
  · exact ⟨b,by simp,-c,by simp,by abel⟩
  · exact ⟨a,by simp,-c,by simp,by abel⟩
  · exact ⟨c,by simp,-a,by simp,by abel⟩
  · exact ⟨c,by simp,-b,by simp,by abel⟩
  · exact ⟨b,by simp,-a,by simp,by abel⟩
  · exact ⟨a,by simp,-a,by simp,by abel⟩

set_option maxHeartbeats 4000000 in
lemma Least.opposite (h : Least p) (k : Increment p) (a b c : E) :
    dist a b + dist b c + dist c a ≤ p.width {a,b,c} + p.width {-a,-b,-c} := by
  have u := Finset.singleton_nonempty (0 : E)
  have v := stepSet.live u (a-b)
  have w := stepSet.live v (b-c)
  apply le_trans _ (h.sum_width (stepSet.live w (c-a)) (corners.sums a b c))
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm]
  have l := h.metric.add_segment k u (a-b)
  have m := h.metric.add_segment k v (b-c)
  have n := h.metric.add_segment k w (c-a)
  rw [p.width_one] at l
  unfold stepSet
  unfold stepSet at m n
  linarith only [l,m,n]

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Polynomial

def node {m : ℕ} (i : Fin (m+1)) := (i.val:ℚ) + 1
set_option maxHeartbeats 4000000 in
lemma node_pos {m : ℕ} (i : Fin (m+1)) : 0 < node i := by unfold node; positivity

set_option maxHeartbeats 4000000 in
lemma extract (m d : ℕ) : ∃ b : Fin (m+1) → ℚ, ∀ n : ℕ, n ≤ m →
    ∑ i, b i * node i ^ n = if d = n then 1 else 0 := by
  let v := @node m
  let D := (Finset.univ : Finset (Fin (m+1)))
  have iv : Set.InjOn v (↑D) := by
    intro i _ j _ e
    apply Fin.ext
    exact_mod_cast add_right_cancel e
  refine ⟨fun i => (Lagrange.basis D v i).coeff d,fun n hn => ?_⟩
  have deg : (X ^ n : ℚ[X]).degree < D.card := by
    rw [degree_X_pow]
    exact_mod_cast (show n < D.card by simpa [D] using Nat.lt_succ_of_le hn)
  have e := congrArg (fun f : ℚ[X] => f.coeff d) (Lagrange.eq_interpolate iv deg)
  simpa only [Lagrange.interpolate_apply,finsetSum_coeff,eval_pow,eval_X,coeff_C_mul,coeff_mul_C,coeff_X_pow,
    mul_comm,D,v] using e.symm

set_option maxHeartbeats 4000000 in
lemma extract_int (m : ℕ) : ∃ b : Fin (2*m+1) → ℚ, ∀ n : ℤ, |n| ≤ m →
    ∑ i, b i * node i ^ n = if n = 0 then 1 else 0 := by
  obtain ⟨a,h⟩ := extract (2*m) m
  refine ⟨fun i => a i * node i ^ m,fun n hn => ?_⟩
  obtain ⟨lo,hi⟩ := abs_le.mp hn
  have e := h (m+n).toNat (by omega)
  have g (i : Fin (2*m+1)) : a i * node i ^ m * node i ^ n = a i * node i ^ (m+n).toNat := by
    rw [mul_assoc,← zpow_natCast,← zpow_add₀ (node_pos i).ne',← zpow_natCast,
      Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ m + n)]
  simp only [g,e,show m = (m+n).toNat ↔ n = 0 by omega]

end
end Ledger
end

section
namespace Ledger.Board
noncomputable section
open Classical
open Real (log exp)

variable {S X J : Type} {P : Board S X} {f g : X → ℤ} {s : S}

def LocalWeight (P : Board S X) (f : X → ℤ) :=
  ∀ s x y, f x + f y = f (P.replace s x y) + f (P.replace s y x)

set_option maxHeartbeats 4000000 in
lemma At.weight (h : P.At s f) : P.LocalWeight f := by
  intro t x y
  by_cases e : s = t
  · subst t
    rw [h _ _ (P.part ..),h _ _ (P.part ..),add_comm]
  rw [h _ _ (P.rest e ..),h _ _ (P.rest e ..)]

set_option maxHeartbeats 4000000 in
lemma LocalWeight.add (a : P.LocalWeight f) (b : P.LocalWeight g) :
    P.LocalWeight (fun x => f x + g x) := by
  intro s x y
  linarith only [a s x y,b s x y]

set_option maxHeartbeats 4000000 in
lemma LocalWeight.sub (a : P.LocalWeight f) (b : P.LocalWeight g) :
    P.LocalWeight (fun x => f x - g x) := by
  intro s x y
  linarith only [a s x y,b s x y]

set_option maxHeartbeats 4000000 in
lemma LocalWeight.sum [Fintype J] {v : J → X → ℤ} (h : ∀ j, P.LocalWeight (v j)) :
    P.LocalWeight (fun x => ∑ j, v j x) := by
  intro s x y
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => h j s x y

set_option maxHeartbeats 4000000 in
lemma LocalWeight.pow (a : P.LocalWeight f) {r : ℚ} (hr : 0 < r) :
    P.Pure (fun x => r ^ f x) := by
  intro s x y
  rw [← zpow_add₀ hr.ne',← zpow_add₀ hr.ne',a s x y]

end
end Ledger.Board
end

section
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

abbrev Cell (I : Type) (q : ℕ) := (I → Fin q) × (I → Fin q) × Fin q
abbrev panel (u : I → S) (z : S) (q : ℕ) :=
  (Board.shared u (Fin q)).prod ((Board.shared u (Fin q)).prod (Board.atom z (Fin q)))

def n (x : Fin q) : ℤ := x.val

def difference (o : I) (v : I → Fin q) : ℤ :=
  (∑ i, n (v i)) - Fintype.card I * n (v o)

def rule (o : I) (a : Cell I q) : ℤ :=
  n a.2.2 - n (a.1 o) - difference o a.2.1

def limit (I : Type) [Fintype I] (q : ℕ) := (1 + Fintype.card I) * q

set_option maxHeartbeats 4000000 in
lemma bounds (o : I) (a : Cell I q) : |rule o a| ≤ limit I q := by
  have l (x : Fin q) : 0 ≤ n x ∧ n x ≤ q := by unfold n; omega
  have b : (∑ i, n (a.2.1 i)) ≤ (Fintype.card I:ℤ)*q := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (l (a.2.1 i)).2)
  have g : 0 ≤ ∑ i, n (a.2.1 i) := Finset.sum_nonneg fun i _ => (l _).1
  have h := mul_le_mul_of_nonneg_left (l (a.2.1 o)).2 (by positivity : 0 ≤ (Fintype.card I:ℤ))
  have r := mul_nonneg (by positivity : 0 ≤ (Fintype.card I:ℤ)) (l (a.2.1 o)).1
  unfold rule difference limit
  push_cast
  apply abs_le.mpr
  constructor <;> linarith only [l a.2.2,l (a.1 o),b,g,h,r]

set_option maxHeartbeats 4000000 in
lemma supp (u : I → S) (z : S) (q : ℕ) : (panel u z q).supp ⊆ Set.range (more u z) := by
  rw [more_image]
  rintro s ⟨a,b,h⟩
  by_contra e
  apply h
  have w (i : I) (hs : s = u i) : False := e (Or.inr ⟨i,hs.symm⟩)
  exact ⟨fun i hs => (w i hs).elim,fun i hs => (w i hs).elim,fun hs => (e (Or.inl hs)).elim⟩

set_option maxHeartbeats 4000000 in
lemma local_rule (u : I → S) (z : S) (q : ℕ) (o : I) :
    (panel u z q).LocalWeight (rule o) := by
  unfold rule difference
  apply Board.LocalWeight.sub
  · apply Board.LocalWeight.sub
    · apply Board.At.weight (s:=z)
      exact fun a b h => congrArg n (h.2.2 rfl)
    apply Board.At.weight (s:=u o)
    exact fun a b h => congrArg n (h.1 o rfl)
  apply Board.LocalWeight.sub
  · apply Board.LocalWeight.sum
    intro i
    apply Board.At.weight (s:=u i)
    exact fun a b h => congrArg n (h.2.1 i rfl)
  apply Board.At.weight (s:=u o)
  intro a b h
  exact congrArg (fun x => Fintype.card I * n x) (h.2.1 o rfl)

end
end Ledger.Copy
end

section
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

def penalty (I : Type) [Fintype I] (q : ℕ) : ℤ := Fintype.card I * (q:ℤ)^2 + 1

def variance (o : I) (v : I → Fin q) : ℤ :=
  (∑ i, (n (v i))^2) - Fintype.card I * (n (v o))^2

def weight (o : I) (a : Cell I q) : ℤ :=
  penalty I q * (n a.2.2 ^ 2 - n (a.1 o) ^ 2 -
    2 * ((∑ i, n (a.1 i) * n (a.2.1 i)) - Fintype.card I * n (a.1 o) * n (a.2.1 o))) +
    variance o a.2.1

set_option maxHeartbeats 4000000 in
lemma score {a : Cell I q} (o : I) (e : ∀ i, a.1 i = a.1 o) (f : rule o a = 0) :
    weight o a = penalty I q * (n a.2.2-n (a.1 o))^2 + variance o a.2.1 := by
  unfold weight
  have t : (∑ i, n (a.1 i) * n (a.2.1 i)) =
      n (a.1 o) * (∑ i, n (a.2.1 i)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [e i]
  rw [t]
  congr 2
  unfold rule difference at f
  linarith only [congrArg (fun r => (2:ℤ) * n (a.1 o) * r) f]

set_option maxHeartbeats 4000000 in
lemma variance_lower (o : I) (v : I → Fin q) : -penalty I q < variance o v := by
  have a : n (v o)^2 ≤ (q:ℤ)^2 := by
    unfold n
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (v o).isLt.le) _
  have b : 0 ≤ ∑ i, n (v i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold variance penalty
  linarith only [b,mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ (Fintype.card I:ℤ))]

set_option maxHeartbeats 4000000 in
lemma variance_eq (o : I) (v : I → Fin q) (e : difference o v = 0) :
    variance o v = ∑ i, (n (v i) - n (v o))^2 := by
  have u (i : I) : (n (v i) - n (v o))^2 = n (v i)^2 + (n (v o))^2 - 2*n (v o)*n (v i) := by ring
  simp only [u,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  unfold difference at e
  rw [sub_eq_zero] at e
  rw [e,variance]
  ring

end
end Ledger.Copy
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
variable {S X I J : Type} {U V : Pack S} {n m : ℕ}
variable [Finite J] [Nonempty J] {P : Board S X} {u : J → S}

set_option maxHeartbeats 4000000 in
lemma Board.LocalWeight.filter {f : X → ℤ} (a : P.LocalWeight f)
    (e : P.supp ⊆ Set.range u) (b : ∀ x, |f x| ≤ m) :
    (Board.shared u (Fin (2*m+1))).Res (Ledger.shared J (Fin (2*m+1)) ℚ)
      P (fun x => if f x = 0 then 1 else 0) := by
  obtain ⟨v,hv⟩ := extract_int m
  let g (i : Fin (2*m+1)) (x : X) := v i * node i ^ f x
  have z : (fun x => if f x = 0 then 1 else 0) = ∑ i, g i := by
    funext x
    rw [Finset.sum_apply]
    exact (hv _ (b x)).symm
  rw [z]
  exact Board.Res.pure_label e (fun i => (P.pure_const (v i)).mul (a.pow (node_pos i)))

omit [Finite J] [Nonempty J] in
set_option maxHeartbeats 4000000 in
lemma Board.Res.weight [Finite I] [Finite X] {Q : Board S I} {f : I → ℚ} {g : X → ℚ}
    (a : Q.Res f P g) {w : X → ℤ} (h : P.LocalWeight w) {r : ℚ} (hr : 0 < r) :
    Q.Res f P (fun x => g x * r ^ w x) :=
  a.trans (Board.res_pull_mul (B:=P) g (f:=id) (fun _ _ _ h => h) (h.pow hr))

end
end Ledger
end
