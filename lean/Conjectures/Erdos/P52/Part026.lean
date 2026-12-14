import Mathlib
import Conjectures.Erdos.P52.Part014
import Conjectures.Erdos.P52.Part015
import Conjectures.Erdos.P52.Part016
import Conjectures.Erdos.P52.Part017
import Conjectures.Erdos.P52.Part024
import Conjectures.Erdos.P52.Part025

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {V : Type} [Finite V] {s w K : ℕ}

set_option maxHeartbeats 4000000 in
lemma leg_bound (h : Nat.card V ≤ K) {leg : Fin s → Dart V} (k : Function.Injective leg) :
    s ≤ 4*K := by
  have b := Nat.card_le_card_of_injective leg k
  rw [Nat.card_prod,Nat.card_fin,Nat.card_fin] at b
  omega

set_option maxHeartbeats 4000000 in
lemma initial (h : Nat.card V ≤ K) (G : Map V) (r : V → LocalRule)
    (hr : ∀ v, (r v).Small w) (leg : Fin s → Dart V) (hi : Function.Injective leg)
    (hf : ∀ i, G.flip (leg i) = leg i) :
    ∃ P : Polygon (5*K+3) w s, P.Small K ∧
      ∀ x, P.eval x = G.partition r leg (encode x) := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (∀ v, (r v).state)
  have hs := leg_bound h hi
  let pos (v : V) := s + (Fintype.equivFin V v).val
  have ip : Function.Injective pos := fun _ _ e =>
    (Fintype.equivFin V).injective (Fin.ext (Nat.add_left_cancel e))
  have bound (v : V) : pos v < 5*K+3 := by
    have a := (Fintype.equivFin V v).isLt
    have hv : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
    unfold pos
    omega
  let Y := Space.family pos (fun v => (r v).state)
  let X := Joint w s Y
  let m (d : Dart V) (x : X.el) := (r d.1).msg (x.2 d.1) d.2
  let b (i : Fin s) (x : X.el) := send (x.1 i)
  have la (v : V) : Local (pos v) (fun x : X.el => x.2 v) := fun _ _ _ => rfl
  have lm (d : Dart V) : Local (pos d.1) (m d) := (la _).post (fun y => (r d.1).msg y d.2)
  have lb (i : Fin s) : Local i.val (b i) := by
    have a : Local i.val (fun x : X.el => x.1 i) := fun _ _ _ => rfl
    exact a.post send
  have c (d : Dart V) : Alphabet (m d) w := by
    let _ := Fintype.ofFinite (r d.1).state
    let z (y) := (r d.1).msg y d.2
    refine ⟨Finset.univ.image z,Finset.card_image_le.trans ?_,fun x =>
      Finset.mem_image_of_mem z (Finset.mem_univ (x.2 d.1))⟩
    rw [Finset.card_univ,Fintype.card_eq_nat_card]
    exact (hr d.1).card
  obtain ⟨W,A,t,k,g⟩ := wireframe G pos leg ip (fun _ => Nat.le_add_right ..) bound hi hf
    (by omega) m lm c b lb
  let f (x : X.el) := ∏ v, (r v).wt (x.2 v)
  have sep : Separable f := by
    intro S x y
    unfold f
    rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun v _ => ((la v).post (r v).wt).separable S x y
  let P : Polygon (5*K+3) w s := ⟨Y,W,fun x => if A x then f x else 0,
    fun S => (sep S).mask A (t S)⟩
  refine ⟨P,⟨?_,?_,g⟩,fun x => ?_⟩
  · rw [Fintype.card_eq_nat_card]
    apply (LocalRule.card_states hr).trans
    rw [mul_comm K w]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w h)
  · intro x
    change |if A x then f x else 0| ≤ _
    split
    · exact (LocalRule.abs_prod_wt hr x.2).trans (one_le_pow₀ (by decide))
    rw [abs_zero]
    positivity
  rw [G.partition_eq]
  change (∑ y : Y.el, if W.Ok (x,y) then (if A (x,y) then f (x,y) else 0) else 0) = _
  apply Finset.sum_congr rfl
  intro y _
  rw [← ite_and]
  exact if_congr (k (x,y)) rfl rfl

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch.Polygon

open Filter

set_option maxHeartbeats 4000000 in
lemma straighten (cross : CrossingRule) (N C A : ℕ) (hn : 0 < N) :
    ∀ᶠ w in atTop, ∀ s, 0 < s → s ≤ N → ∀ P : Polygon N w s,
      P.Small C → P.Approx (A*w) (w/4) := by
  let J := 2*(N*N)
  let cap := N*N*(4*(N*N))
  have hj : 0 < J := by unfold J; positivity
  have big : N*N ≤ J := by unfold J; omega
  filter_upwards [descent cross N J hj big (cap*J+1) C A 4 (by decide),
    eventually_ge_atTop J] with w h hw
  intro s hs sn P a
  apply h s hs sn P a
  calc
    P.energy ≤ N*N*(4*w*(N*N)) := energy_le _ a.load
    _ = cap*w := by unfold cap; ring
    _ ≤ cap*(2*J*(w/J)) := Nat.mul_le_mul_left _ (div_lower _ _ hj hw)
    _ = cap*J*(2*(w/J)) := by ring
    _ < _ := Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _)
      (Nat.mul_pos (by decide) (Nat.div_pos hw hj))

variable {N w s : ℕ}

set_option maxHeartbeats 4000000 in
lemma Approx.count {P : Polygon N w s} {m a b : ℕ} (h : P.Approx m a) (e : a ≤ b) :
    P.Approx m b := by
  obtain ⟨I,i,t,hc,ht,he⟩ := h
  exact ⟨I,i,t,hc.trans (Nat.pow_le_pow_right (by decide) e),ht,he⟩

end SumProductProof.Patch.Polygon

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {l h m b : ℕ} {x : ℤ} {mid lo hi : ℝ}

set_option maxHeartbeats 4000000 in
lemma residual (hx : |x| ≤ 2^b) (hm : b+2 ≤ m)
    (ma : Above (-(l:ℤ)) mid) (mb : Below ((h:ℤ)+b) mid)
    (el : Below (-(l:ℤ)+b) lo) (eh : Above h hi)
    (a : Almost (l+h) x (mid + lo + hi)) :
    ∃ u v : ℤ, |u| ≤ 2^m ∧ |v| ≤ 2^m ∧
      (x:ℝ) = mid + ((2:ℝ)^(-(l:ℤ))*u + (2:ℝ)^(h:ℤ)*v) := by
  obtain ⟨z,hz,small⟩ := a
  let high := hi+z
  let low := (x:ℝ)-mid-high
  have top : Above h high := eh.add (hz.mono (by omega))
  have bot : Above (-(l:ℤ)) low :=
    (((Above.int x).mono (by omega)).sub ma).sub (top.mono (by omega))
  have lv : Below (-(l:ℤ)+b+1) low := by
    convert el.add (small.mono (l := -(l:ℤ)+b) (by omega)) using 1
    dsimp [low,high]
    ring
  have hv : Below ((h:ℤ)+b+1+1) high := by
    have key := ((Below.int hx).mono (l := (h:ℤ)+b) (by omega)).sub mb
    rw [show high = (x:ℝ)-mid-low by dsimp [low];ring]
    exact key.sub (lv.mono (by omega))
  obtain ⟨u,hu,eu⟩ := bot.strip (n := m) (lv.mono (by omega))
  obtain ⟨v,hv,ev⟩ := top.strip (n := m) (hv.mono (by omega))
  refine ⟨u,v,hu,hv,?_⟩
  rw [← eu,← ev]
  unfold low
  ring

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {I : Type} [Fintype I] {b w l h m : ℕ}

abbrev Window (e : I → ℤ) (l h : ℕ) := {i // -(l:ℤ) ≤ e i ∧ e i ≤ h}

set_option maxHeartbeats 4000000 in
lemma clip (x : ℤ) (e : I → ℤ) (f : I → ℝ) (hx : |x| ≤ 2^b)
    (a : ∀ i, Above (e i) (f i)) (u : ∀ i, Below (e i+b) (f i))
    (c : Fintype.card I ≤ 2^w) (size : b+w+2 ≤ m) (ha : Almost (l+h) x (∑ i, f i)) :
    ∃ y z : ℤ, |y| ≤ 2^m ∧ |z| ≤ 2^m ∧
      (x:ℝ) = (∑ i : Window e l h, f i) +
        ((2:ℝ)^(-(l:ℤ))*y + (2:ℝ)^(h:ℤ)*z) := by
  let lo i := if e i < -(l:ℤ) then f i else 0
  let hi i := if (h:ℤ) < e i then f i else 0
  let pick i := if -(l:ℤ) ≤ e i ∧ e i ≤ h then f i else 0
  have eq : (∑ i : Window e l h, f i) = ∑ i, pick i := by
    apply Fintype.sum_of_injective Subtype.val Subtype.val_injective
    · exact fun i g => ite_eq_right fun he => g ⟨⟨_,he⟩,rfl⟩
    · exact fun i => (ite_eq_left i.property).symm
  rw [eq]
  have eq' : (∑ i, f i) = (∑ i, pick i) + (∑ i,lo i) + ∑ i,hi i := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [pick,lo,hi]
    split_ifs <;> first | omega | simp
  rw [eq'] at ha
  refine residual (b := b+w) (hx.trans (pow_le_pow_right₀ (by decide)
    (Nat.le_add_right ..))) size ?_ ?_ ?_ ?_ ha
  · apply Above.sum
    intro i
    unfold pick
    split
    next he => exact (a i).mono he.1
    exact Above.zero _
  · rw [show (h:ℤ)+↑(b+w) = w+((h:ℤ)+b) by omega]
    refine Below.sum (fun i => ?_) c
    unfold pick
    split
    · exact (u i).mono (by omega)
    exact Below.zero _
  · rw [show -(l:ℤ)+↑(b+w) = w+(-(l:ℤ)+b) by omega]
    refine Below.sum (fun i => ?_) c
    unfold lo
    split
    · exact (u i).mono (by omega)
    exact Below.zero _
  apply Above.sum
  intro i
  unfold hi
  split
  · exact (a i).mono (by omega)
  exact Above.zero _

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {K M L H w s : ℕ}

set_option maxHeartbeats 4000000 in
lemma terminal_digits (hs : 0 < s) (hk : s ≤ 4*K) (g : Bdy w s → ℤ)
    (bound : ∀ x, |g x| ≤ 2^(M*w))
    (e : ℤ) (h : e = -((L*w : ℕ) : ℤ) ∨ e = ((H*w : ℕ) : ℤ)) :
    ∃ p : Fin (M*w+1) → Piece s, (∀ i, (p i).Bounds K M L H w) ∧
      ∀ x, (2:ℝ)^e * g x = ∑ i, (p i).term x := by
  obtain ⟨p,width,power,eq⟩ := (wide g hs).expand e _ bound
  have size : 3*(2*w*s)+2*w ≤ 1000*(K+1)*w := calc
    _ ≤ 3*(2*w*(4*K))+2*w := by gcongr
    _ = 24*(K*w)+2*w := by ring
    _ ≤ _ := by rw [mul_assoc 1000,add_mul,one_mul]; omega
  refine ⟨p,fun i => ?_,eq⟩
  have le : (i.val:ℤ) ≤ (M:ℤ)*w := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have lo : 0 ≤ (L:ℤ)*w := by positivity
  have hi : 0 ≤ (H:ℤ)*w := by positivity
  rw [Nat.cast_mul,Nat.cast_mul] at h
  refine ⟨?_,?_,(width i).mono size,?_⟩
  · rw [power,neg_mul];omega
  · rw [power,add_mul];omega
  · rw [power,add_mul,neg_mul]
    intro a b
    exact False.elim (by omega)

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {K M L H w s : ℕ}
variable {N : ℕ} {P : Polygon N w s}

set_option maxHeartbeats 4000000 in
lemma Piece.bound_term {p : Piece s} (h : p.small (1000*w)) (hs : s ≤ 4*K) (x : Bdy w s) :
    Below (p.e + ((12000*K*w : ℕ) : ℤ)) (p.term x) := by
  apply (Below.pow p.e).mul
  apply Below.int
  apply (Map.abs_partition_le _ _ _ _ h).trans
  apply pow_le_pow_right₀ (by decide)
  rw [Nat.card_fin]
  calc
    _ ≤ 1000*w*(12*K) := Nat.mul_le_mul_left _ (p.size.trans (by omega))
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
lemma Piece.central {p : Piece s} (h : p.small (1000*w))
    (m : -((L*w : ℕ):ℤ) ≤ p.e ∧ p.e ≤ ((H*w : ℕ):ℤ)) : p.Bounds K M L H w := by
  simp only [Nat.cast_mul] at m
  refine ⟨by rw [neg_mul];exact m.1,m.2.trans ?_,
    h.mono (Nat.mul_le_mul_right _ (by omega)),fun _ _ => h⟩
  gcongr
  omega

set_option maxHeartbeats 4000000 in
theorem Polygon.Approx.exact_table (a : P.Approx ((L+H)*w) w)
    (h : P.Small K) (hs : 0 < s) (hk : s ≤ 4*K)
    (hm : 12000*K*w+w+2 ≤ M*w) :
    ∃ (J : Type) (_ : Fintype J) (t : J → Piece s),
      Fintype.card J ≤ 2^w+2*(M*w+1) ∧ (∀ j, (t j).Bounds K M L H w) ∧
      ∀ x, (P.eval x : ℝ) = ∑ j, (t j).term x := by
  rw [add_mul] at a
  obtain ⟨I,_,p,hc,width,expansion⟩ := a
  let e (i : I) := (p i).e
  have orig (x) : |P.eval x| ≤ 2^(12000*K*w) :=
    (h.eval_bound x).trans (pow_le_pow_right₀ (by decide) (Nat.mul_le_mul_right _ (by omega)))
  choose low high bl bh eq using fun x =>
    clip (l:=L*w) (h:=H*w) _ e (fun i => (p i).term x) (orig x)
      (fun i => ⟨_,rfl⟩) (fun i => Piece.bound_term (width i) hk x) hc hm (expansion x)
  obtain ⟨u,hu,eu⟩ := terminal_digits (L:=L) (H:=H) hs hk low bl _ (.inl rfl)
  obtain ⟨v,hv,ev⟩ := terminal_digits (L:=L) (H:=H) hs hk high bh _ (.inr rfl)
  let J := Window e (L*w) (H*w)
  refine ⟨_,inferInstance,Sum.elim (fun i : J => p i) (Sum.elim u v),?_,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,two_mul]
    exact Nat.add_le_add_right ((Fintype.card_subtype_le _).trans hc) _
  · rintro (i|i|i)
    · exact Piece.central (width i) i.property
    · exact hu i
    · exact hv i
  intro x
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,eq,eu,ev]
  rfl

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Patch

variable {K M L H s : ℕ}
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)

def Legal (x : Fin s → Signal) := ∀ i, Fits w (x i)

set_option maxHeartbeats 4000000 in
lemma as_boundary {x : Fin s → Signal} (h : Legal w x) :
    ∃ y : Bdy w s, x = encode y :=
  ⟨fun i => (⟨_,(h i).1⟩,⟨_,(h i).2⟩),rfl⟩

def Keeps (v : V) (a : (r v).state) : Prop :=
  ∀ i, (v,i) ∈ Set.range leg → Fits w ((r v).msg a i)

def mask (v : V) : LocalRule :=
  {r v with wt := fun a => if Keeps w r leg v a then (r v).wt a else 0}

set_option maxHeartbeats 4000000 in
lemma mask_small (v : V) {d : ℕ} (h : (r v).Small d) : (mask w r leg v).Small d := by
  refine ⟨h.card,h.fst,h.snd,fun a => ?_⟩
  dsimp [mask]
  split
  · exact h.wt _
  simp

set_option maxHeartbeats 4000000 in
lemma mask_id (h : ∀ v, (r v).Small w) : mask w r leg = r := by
  have all v a : Keeps w r leg v a := fun p _ => ⟨(h v).fst a p,(h v).snd a p⟩
  funext v
  simp [mask,all]

set_option maxHeartbeats 4000000 in
lemma check_ports [Finite V] (G : Map V) (x : Fin s → Signal) :
    G.partition (mask w r leg) leg x =
      if Legal w x then G.partition r leg x else 0 := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite (∀ v, (r v).state)
  let weight (a : ∀ v, (r v).state) :=
    if G.Matched leg x (LocalRule.messages r a) then
      ∏ v, (mask w r leg v).wt (a v) else 0
  have rewrite : G.partition (mask w r leg) leg x = ∑ a, weight a := by
    simp only [Map.partition,finprod_eq_prod_of_fintype]
    change (∑ᶠ a, weight a) = _
    exact finsum_eq_sum_of_fintype _
  rw [rewrite]
  by_cases legal : Legal w x
  · rw [ite_eq_left legal,Map.partition_eq]
    apply Finset.sum_congr rfl
    intro a _
    unfold weight
    split
    next good =>
      apply Finset.prod_congr rfl
      intro v _
      apply ite_eq_left
      rintro p ⟨i,hi⟩
      change Fits w (LocalRule.messages r a (v,p))
      rw [← hi,good.leg]
      exact legal i
    rfl
  rw [ite_eq_right legal]
  obtain ⟨i,h⟩ := not_forall.mp legal
  apply Finset.sum_eq_zero
  intro a _
  unfold weight
  split
  next good =>
    apply Finset.prod_eq_zero (Finset.mem_univ (leg i).1)
    apply ite_eq_right
    intro g
    apply h
    rw [← good.leg]
    exact g (leg i).2 ⟨i,rfl⟩
  rfl

def Piece.filtered (p : Piece s) := {p with rule := mask w p.rule p.leg}

set_option maxHeartbeats 4000000 in
lemma Piece.Bounds.filtered {p : Piece s} (h : p.Bounds K M L H w) :
    (p.filtered w).Bounds K M L H w :=
  ⟨h.lower,h.upper,fun v => mask_small _ _ _ v (h.wide v),
    fun i j v => mask_small _ _ _ v (h.narrow i j v)⟩

end SumProductProof.Patch

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Filter Patch

set_option maxHeartbeats 4000000 in
theorem patch_of_crossing (cross : CrossingRule) : PatchRule := by
  intro K
  let M := 12000*K+6
  refine ⟨M,by omega,fun L H _ _ => ?_⟩
  filter_upwards [Polygon.straighten cross (5*K+3) K (L+H) (by omega),
    eventually_exp (2*M) 2 1 (by decide),eventually_ge_atTop 1] with w straight bound hw
  intro V _ h G r hr s hs leg inj free
  have hk := leg_bound h inj
  obtain ⟨P,hp,tab⟩ := initial h G r hr leg inj free
  have a := (straight s hs (by omega) P hp).count (Nat.div_le_self w 4)
  have slack : 12000*K*w+w+2 ≤ M*w := by unfold M;rw [add_mul];omega
  obtain ⟨J,_,p,hc,width,eq⟩ := a.exact_table hp hs hk slack
  let σ := (Fintype.equivFin J).symm
  refine ⟨_,fun k => (p (σ k)).filtered w,hc.trans ?_,fun k => (width (σ k)).filtered w,?_⟩
  · rw [Nat.div_one,mul_assoc] at bound
    calc
      _ ≤ 2^w+2^w := by omega
      _ = 2^(w+1) := by rw [pow_succ,mul_two]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  intro x
  conv_lhs => rw [← mask_id w r leg hr]
  simp only [Piece.filtered,Piece.eval,check_ports]
  by_cases ok : Legal w x
  · simp only [ite_eq_left ok]
    obtain ⟨y,rfl⟩ := as_boundary w ok
    rw [← tab,eq]
    exact (σ.sum_comp fun i => (p i).term y).symm
  simp [ok]

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof

open Filter First

set_option maxHeartbeats 4000000 in
theorem first_compression (cross : CrossingRule) :
    ∀ᶠ s in Scale.large, ∀ F : Host s, F.Fast →
      ∃ S : Soup s, S.SmallA ∧ S.Bounded ∧ (∃ b : S.Brief, b.Budget) ∧
        ∀ x, Near (1/4) (F.val x) (S.val x) := by
  obtain ⟨_,works⟩ := sharp_compression (patch_of_crossing cross) p₁ z₁ 100
  filter_upwards [Scale.ample_often,works] with s ample run
  intro F hs
  obtain ⟨A,tiny,agree⟩ := panel_of_host hs
  obtain ⟨u,_⟩ := run (fun _ : Unit => A) (fun _ => port_pos s) (fun _ => tiny)
  let P := (library u).tag (narrow u)
  let b := (library u).brief (narrow u)
  exact ⟨P.soup,small_rows P (narrow u).dim,b.bounded,⟨b,b.budget⟩,approx u P agree⟩

end SumProductProof

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

structure Book (s : Scale) where
  A : Soup s
  small : A.SmallA
  fmt : A.Brief
  key : fmt.label.Fast (smallArity s) (s.B 400000)
  coord : fmt.coord.Fast (smallArity s) (s.B 400000)

open First Separator.Fast
variable [s.Ample]
def fromLibrary (B : Library s) (h : Narrow B) : Book s := by
  have names_ok : Nat.clog 2 (names s) ≤ s.B 10010 := by
    rw [← len_fin]
    exact fits s (by omega)
  have c := ((B.code_fast h).prod (stampFast s (w:=smallArity s))).prod fast_port
  have d : Nat.clog 2 (Nat.card B.D) ≤ s.B 2 := Scale.local_log h.dim (by decide)
  have raw := fast_bool.prod ((s.fast_pidCodec (w:=smallArity s)).prod fast_bool)
  exact {
    A := (B.tag h).soup
    small := small_rows _ h.dim
    fmt := B.brief h
    key := (fast_fin _).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
    coord := (raw.sum ((fast_tiny B.D).sum (c.prod c))).mono (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)) }

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

abbrev groupCap (s : Scale) := s.B maxPart
abbrev listDegree : ℕ := maxPart + 300000
abbrev listCap (s : Scale) := s.B listDegree
abbrev width (s : Scale) := s.B 300000
abbrev height (s : Scale) := 2^(shortWidth s)

set_option maxHeartbeats 4000000 in
lemma capacity_slots (s : Scale) : groupCap s * shortWidth s ≤ listCap s := by
  rw [groupCap,shortWidth,← s.B_add]
  exact s.B_mono (by decide)

set_option maxHeartbeats 4000000 in
lemma one_field (s : Scale) : groupCap s ≤ listCap s :=
  s.B_mono (by decide)

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma amount_room (s : Scale) [s.Ample] : listCap s * height s ≤ 2^(width s) := by
  rw [listCap,height,s.B_eq,← pow_add]
  have a : listDegree*s.T ≤ s.B 2 := s.local_small (by decide)
  unfold shortWidth
  exact Nat.pow_le_pow_right (by decide) (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

set_option maxHeartbeats 4000000 in
lemma small_log (s : Scale) [s.Ample] :
    Nat.clog 2 (listCap s+1) ≤ s.B 2 := by
  have e : listCap s + 1 ≤ s.B (listDegree+2) := by
    unfold listCap
    (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
  exact Scale.local_log e (by decide)

set_option maxHeartbeats 4000000 in
lemma max_len (s : Scale) [s.Ample] : width s + 2 ≤ s.B 310000 := by
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

set_option maxHeartbeats 4000000 in
lemma row_support (r : B.A.Row) : supportSize (B.A.charge r) ≤ shortWidth s := by
  rw [B.fmt.entries.spec]
  apply le_trans (supportSize_sum ..)
  refine (Finset.sum_le_card_nsmul _ _ 1 (fun _ _ => supportSize_unit ..)).trans ?_
  simpa [Nat.card_eq_fintype_card] using B.fmt.entries.count

set_option maxHeartbeats 4000000 in
lemma list_support (g : Multiset B.A.Row) :
    supportSize (B.A.charges g) ≤ g.card * shortWidth s := by
  induction g using Multiset.induction_on with
  | empty => simp [Soup.charges]
  | cons r g ih =>
    rw [Soup.charges,Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,add_mul,
      one_mul,add_comm (g.card * _)]
    exact (supportSize_add ..).trans (Nat.add_le_add (B.row_support r) ih)

set_option maxHeartbeats 4000000 in
lemma row_abs (r : B.A.Row) (c : B.A.Coord) :
    (B.A.charge r c).natAbs ≤ shortWidth s * height s := by
  rw [B.fmt.entries.spec,Finset.sum_apply]
  apply le_trans (Int.natAbs_sum_le ..)
  refine (Finset.sum_le_card_nsmul _ _ (height s) ?_).trans ?_
  · intro i _
    unfold postAt
    split
    · exact B.fmt.entries.small i r
    · exact Nat.zero_le _
  rw [Finset.card_univ,← Nat.card_eq_fintype_card,smul_eq_mul]
  exact Nat.mul_le_mul_right _ B.fmt.entries.count

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma group_abs {g : Multiset B.A.Row} (h : g.card ≤ groupCap s) :
    (B.A.exponent g).natAbs ≤ 2^(width s) ∧
    ∀ c, (B.A.charges g c).natAbs ≤ 2^(width s) := by
  have z (g : Multiset B.A.Row) :
      (B.A.exponent g).natAbs ≤ g.card * height s ∧
        ∀ c, (B.A.charges g c).natAbs ≤ g.card * (shortWidth s * height s) := by
    induction g using Multiset.induction_on with
    | empty => simp [Soup.exponent,Soup.charges]
    | cons r g ih =>
      rw [Multiset.card_cons,Nat.succ_mul,Nat.succ_mul]
      constructor
      · rw [Soup.exponent,Multiset.map_cons,Multiset.sum_cons,add_comm]
        exact (Int.natAbs_add_le ..).trans (Nat.add_le_add ih.1 (B.fmt.exp_small r))
      intro c
      rw [Soup.charges,Multiset.map_cons,Multiset.sum_cons,Pi.add_apply,add_comm]
      exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (ih.2 c) (B.row_abs r c))
  refine ⟨(z g).1.trans ((Nat.mul_le_mul_right _ (h.trans (one_field s))).trans (amount_room s)),?_⟩
  intro c
  refine (z g).2 c |>.trans ?_
  rw [← mul_assoc]
  exact (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ h).trans
    (capacity_slots s))).trans (amount_room s)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Slots

variable {I J α β : Type*} [Fintype I]

def contents (v : I → Option α) : Multiset α := ∑ i, (v i).elim 0 (fun a => {a})

set_option maxHeartbeats 4000000 in
lemma mem_contents {v : I → Option α} {a : α} :
    a ∈ contents v ↔ ∃ i, v i = some a := by
  simp only [contents,Multiset.mem_sum,Finset.mem_univ,true_and]
  exact exists_congr fun i => by cases v i <;> simp [eq_comm]

set_option maxHeartbeats 4000000 in
lemma permute [Fintype J] (e : J ≃ I) (v : I → Option α) :
    contents (v ∘ e) = contents v :=
  e.sum_comp (fun i => (v i).elim (0 : Multiset α) (fun a => {a}))

def total [AddCommMonoid β] (f : α → β) : Multiset α →+ β where
  toFun m := (m.map f).sum
  map_zero' := by simp
  map_add' m n := by simp

@[simp] lemma total_apply [AddCommMonoid β] (f : α → β) (m : Multiset α) :
    total f m = (m.map f).sum := rfl

set_option maxHeartbeats 4000000 in
lemma sum_contents [AddCommMonoid β] (f : α → β) (v : I → Option α) :
    ((contents v).map f).sum = ∑ i, (v i).elim 0 f := by
  change total f _ = _
  rw [contents,map_sum]
  exact Finset.sum_congr rfl fun i _ => by cases v i <;> simp

set_option maxHeartbeats 4000000 in
lemma prod_contents [CommMonoid β] (f : α → β) (v : I → Option α) :
    ((contents v).map f).prod = ∏ i, (v i).elim 1 f :=
  sum_contents (β:=Additive β) f v

set_option maxHeartbeats 4000000 in
lemma card_contents (v : I → Option α) : (contents v).card = ∑ i, (v i).elim 0 (fun _ => 1) := by
  rw [contents,Multiset.card_sum]
  exact Finset.sum_congr rfl fun i _ => by cases v i <;> simp

set_option maxHeartbeats 4000000 in
lemma card_le (v : I → Option α) : (contents v).card ≤ Fintype.card I := by
  rw [card_contents]
  refine (Finset.sum_le_sum (g:=fun _ => 1) ?_).trans (by simp)
  intro i _
  cases v i <;> simp

set_option maxHeartbeats 4000000 in
lemma same_totals [AddCommGroup β] (f : Option α → β) {u v : I → Option α}
    (h : contents u = contents v) : ∑ i, f (u i) = ∑ i, f (v i) := by
  let g (a : α) := f (some a) - f none
  have aux (w : I → Option α) :
      ∑ i, f (w i) - ∑ _ : I, f none = ((contents w).map g).sum := by
    rw [sum_contents,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by cases w i <;> simp [g]
  exact sub_left_inj.mp ((aux u).trans (by rw [h,aux]))

end SumProductProof.Slots

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Slots

variable {I J α β : Type*} [Fintype I]

variable [LinearOrder I] [LinearOrder β]

set_option maxHeartbeats 4000000 in
lemma at_cut {a b : I → β} (ha : Monotone a) (hb : Monotone b)
    (e : ∀ f : β → ℤ, ∑ i, f (a i) = ∑ i, f (b i)) (i : I) : b i ≤ a i := by
  by_contra! h
  let f (x : β) : ℤ := if a i < x then 1 else 0
  have u (j) : f (a j) ≤ f (b j) := by
    by_cases t : a i < a j
    · have r := h.trans_le (hb (ha.reflect_lt t).le)
      simp only [f,ite_eq_left t,ite_eq_left r,le_refl]
    · simp only [f,ite_eq_right t]
      split <;> decide
  have g : ∑ j, f (a j) < ∑ j, f (b j) :=
    Finset.sum_lt_sum (fun j _ => u j) ⟨i,Finset.mem_univ i,by simp [f,h]⟩
  exact g.ne (e f)

set_option maxHeartbeats 4000000 in
lemma unique {m : Option α → β} (hm : Function.Injective m) {u v : I → Option α}
    (a : Monotone (m ∘ u)) (b : Monotone (m ∘ v)) (e : contents u = contents v) : u = v := by
  have h (f : β → ℤ) := same_totals (f ∘ m) e
  exact funext fun i => hm (le_antisymm (at_cut b a (fun f => (h f).symm) i) (at_cut a b h i))

set_option maxHeartbeats 4000000 in
lemma fill (m : Multiset α) (n : ℕ) (h : m.card ≤ n) :
    ∃ v : Fin n → Option α, contents v = m := by
  induction m using Multiset.induction_on generalizing n with
  | empty => exact ⟨fun _ => none,by simp [contents]⟩
  | cons a m ih =>
    rw [Multiset.card_cons] at h
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨v,e⟩ := ih n (Nat.le_of_succ_le_succ h)
      refine ⟨Fin.cons (some a) v,?_⟩
      rw [← e]
      simp [contents,Fin.sum_univ_succ]

set_option maxHeartbeats 4000000 in
lemma exists_sorted (key : Option α → β) (m : Multiset α) (h : m.card ≤ Fintype.card I) :
    ∃ v : I → Option α, Monotone (key ∘ v) ∧ contents v = m := by
  obtain ⟨v,e⟩ := fill m _ h
  let p := Tuple.sort (key ∘ v)
  let j := (Fintype.orderIsoFinOfCardEq I rfl).symm
  refine ⟨(v ∘ p) ∘ j.toEquiv, (Tuple.monotone_sort (key ∘ v)).comp j.monotone,?_⟩
  rw [permute,permute,e]

end SumProductProof.Slots

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

variable {C : Type} {m n : ℕ}
abbrev Vector (C : Type) (n m : ℕ) := Fin m → C × Codec.Signed n

def read (v : Vector C n m) : C → ℤ := ∑ i, postAt (v i).1 (v i).2.val
def Canonical [LinearOrder C] (v : Vector C n m) :=
  StrictMono (fun i => (v i).1) ∧ ∀ i, (v i).2.val ≠ 0

set_option maxHeartbeats 4000000 in
lemma read_at {v : Vector C n m} (h : Function.Injective (fun i => (v i).1)) (i) :
    read v (v i).1 = (v i).2.val := by
  rw [read,Finset.sum_apply,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [postAt]
  intro j _ e
  exact ite_eq_right (fun a => e (h a.symm))

set_option maxHeartbeats 4000000 in
lemma read_off (v : Vector C n m) {c : C} (h : ∀ i, c ≠ (v i).1) : read v c = 0 := by
  rw [read,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right (h i)

variable [LinearOrder C] {v : Vector C n m}
set_option maxHeartbeats 4000000 in
lemma Canonical.support (h : Canonical v) (c) :
    read v c ≠ 0 ↔ ∃ i, (v i).1 = c := by
  constructor
  · intro a
    by_contra! b
    exact a (read_off v (fun i => (b i).symm))
  rintro ⟨i,rfl⟩
  rw [read_at h.1.injective]
  exact h.2 i

def Canonical.enumerate (h : Canonical v) : Fin m ≃o {c // read v c ≠ 0} :=
  let f (i : Fin m) := (⟨(v i).1,(h.support _).mpr ⟨i,rfl⟩⟩ : {c // read v c ≠ 0})
  have inc : StrictMono f := fun _ _ e => h.1 e
  have onto : Function.Surjective f := by
    rintro ⟨c,b⟩
    obtain ⟨i,rfl⟩ := (h.support c).mp b
    exact ⟨i,rfl⟩
  { toEquiv := Equiv.ofBijective f ⟨inc.injective,onto⟩
    map_rel_iff' := inc.le_iff_le }

set_option maxHeartbeats 4000000 in
lemma Canonical.size (h : Canonical v) : supportSize (read v) = m :=
  (Nat.card_congr h.enumerate.symm.toEquiv).trans (Nat.card_fin _)

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

variable {C : Type} [LinearOrder C] [Finite C] {m n : ℕ}

omit [Finite C] in
set_option maxHeartbeats 4000000 in
lemma Canonical.sum {v : Vector C n m} (h : Canonical v) [Fintype C] (f : C → ℤ) :
    ∑ i, f (v i).1 = ∑ c, if read v c = 0 then 0 else f c := by
  apply Fintype.sum_of_injective _ h.1.injective
  · intro c e
    exact ite_eq_left (byContradiction fun g => e ((h.support c).mp g))
  intro i
  exact (ite_eq_right ((h.support _).mpr ⟨i,rfl⟩)).symm

set_option maxHeartbeats 4000000 in
lemma Canonical.unique {v w : Vector C n m} (h : Canonical v) (k : Canonical w)
    (e : read v = read w) : v = w := by
  let := Fintype.ofFinite C
  have a (f : C → ℤ) : ∑ i, f (v i).1 = ∑ i, f (w i).1 := by rw [h.sum f,k.sum f,e]
  funext i
  have t := le_antisymm (Slots.at_cut k.1.monotone h.1.monotone (fun f => (a f).symm) i)
    (Slots.at_cut h.1.monotone k.1.monotone a i)
  refine Prod.ext t (Subtype.ext ?_)
  rw [← read_at h.1.injective i,← read_at k.1.injective i,e,t]

set_option maxHeartbeats 4000000 in
lemma canonical_vector (q : C → ℤ) (b : ∀ c, (q c).natAbs ≤ 2^n) :
    ∃ v : Vector C n (supportSize q), Canonical v ∧ read v = q := by
  let U := {c // q c ≠ 0}
  let := Fintype.ofFinite U
  let f := (Fintype.orderIsoFinOfCardEq U (show Fintype.card U = supportSize q from
    Nat.card_eq_fintype_card.symm))
  let v : Vector C n (supportSize q) := fun i => ((f i).1,⟨q (f i).1,b _⟩)
  have a : Canonical v := ⟨fun _ _ h => f.strictMono h,fun i => (f i).2⟩
  refine ⟨v,a,funext fun c => ?_⟩
  by_cases e : q c = 0
  · rw [read_off v,e]
    exact fun i h => (f i).2 ((congrArg q h.symm).trans e)
  obtain ⟨i,hi⟩ := f.surjective ⟨c,e⟩
  have hi' : (v i).1 = c := congrArg Subtype.val hi
  rw [← hi',read_at a.1.injective]

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

abbrev Len (s : Scale) := Fin (listCap s+1)
abbrev Count (s : Scale) := Fin (groupCap s+1)
abbrev Amount (s : Scale) := Signed (width s)
abbrev Core (s : Scale) := Count s × Amount s
instance finiteAmount (s : Scale) : Finite (Amount s) := (signed (width s)).finite_dom

namespace Book
variable (B : Book s)
abbrev Block := B.A.Coord × Amount s
abbrev Vec (m : Len s) := Vector B.A.Coord (width s) m.val
abbrev Header := B.A.Key × Core s
abbrev Field (m : Len s) := B.Header × B.Vec m
abbrev Job := Σ m : Len s, Core s × B.Vec m

def field (k : B.A.Key) (j : B.Job) : B.Field j.1 := ((k,j.2.1),j.2.2)

def ordered {m : Len s} (v : B.Vec m) : Prop :=
  letI := B.fmt.coord.order
  Canonical v

def reports (j : B.Job) (g : Multiset B.A.Row) :=
  B.ordered j.2.2 ∧ j.2.1.1.val = g.card ∧ j.2.1.2.val = B.A.exponent g ∧
    read j.2.2 = B.A.charges g

def pure (k : B.A.Key) (g : Multiset B.A.Row) := ∀ r ∈ g, B.A.key r = k

def describes (k : B.A.Key) (j : B.Job) (g : Multiset B.A.Row) :=
  g ≠ 0 ∧ B.pure k g ∧ B.reports j g

set_option maxHeartbeats 4000000 in
lemma reported_length {j : B.Job} {g : Multiset B.A.Row} (h : B.reports j g) :
    supportSize (B.A.charges g) = j.1.val := by
  let := B.fmt.coord.order
  rw [← h.2.2.2]
  exact Canonical.size h.1
end Book

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

abbrev coreCode (s : Scale) := (fin (groupCap s+1)).prod (signed (width s))
abbrev headCode := B.fmt.label.prod (coreCode s)
abbrev blockCode := B.fmt.coord.prod (signed (width s))
abbrev fieldCode (m : Len s) := B.headCode.prod (Codec.pi fun _ : Fin m.val => B.blockCode)
abbrev terminals (m : Len s) := (B.fieldCode m).len
def wordAt {m : Len s} (f : B.Field m) (i : Fin (B.terminals m)) :=
  (B.fieldCode m).val f ((B.fieldCode m).pos.symm i)

set_option maxHeartbeats 4000000 in
lemma term_count (m : Len s) :
    B.terminals m = B.headCode.len + m.val * B.blockCode.len := by
  rw [terminals,fieldCode,len_prod,Separator.Fast.array_length,Nat.card_fin]

set_option maxHeartbeats 4000000 in
lemma term_pos (m : Len s) : 0 < B.terminals m := by
  rw [B.term_count,headCode,len_prod,coreCode,len_prod,len_signed]
  omega

set_option maxHeartbeats 4000000 in
lemma word_inj {m : Len s} : Function.Injective (B.wordAt (m:=m)) := by
  intro a b e
  apply (B.fieldCode m).inj
  funext j
  obtain ⟨i,rfl⟩ := (B.fieldCode m).pos.symm.surjective j
  exact congrFun e i

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma count_len (s : Scale) [s.Ample] : Nat.clog 2 (groupCap s+1) ≤ s.B 2 :=
  (Nat.clog_mono_right 2 (Nat.succ_le_succ (one_field s))).trans (small_log s)

set_option maxHeartbeats 4000000 in
lemma head_size : B.headCode.len ≤ s.B 350000 := by
  rw [headCode,len_prod,coreCode,len_prod,len_signed,len_fin]
  have a := count_len s
  have c := B.fmt.key_len
  unfold shortWidth at c
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma block_size : B.blockCode.len ≤ s.B 350000 := by
  rw [blockCode,len_prod,len_signed]
  have a := B.fmt.coord_len
  unfold shortWidth at a
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma term_le (m : Len s) :
    B.terminals m ≤ (1+m.val)*s.B 400000 := by
  rw [B.term_count,add_mul,one_mul]
  have h := s.B_mono (show 350000 ≤ 400000 by decide)
  exact Nat.add_le_add (B.head_size.trans h) (Nat.mul_le_mul_left _ (B.block_size.trans h))

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {g : Multiset B.A.Row} {u v : B.Job}

set_option maxHeartbeats 4000000 in
lemma reports_unique (hu : B.reports u g) (hv : B.reports v g) : u = v := by
  have e : u.1 = v.1 := Fin.ext ((B.reported_length hu).symm.trans (B.reported_length hv))
  rcases u with ⟨m,p,a⟩
  rcases v with ⟨l,q,b⟩
  change m = l at e
  subst l
  have count : p.1 = q.1 := Fin.ext (hu.2.1.trans hv.2.1.symm)
  have exp : p.2 = q.2 := Subtype.ext (hu.2.2.1.trans hv.2.2.1.symm)
  let := B.fmt.coord.order
  have eq : a = b := Canonical.unique hu.1 hv.1 (hu.2.2.2.trans hv.2.2.2.symm)
  rw [Prod.ext count exp,eq]

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma summary_of (d : g.card ≤ groupCap s) :
    ∃! j, B.reports j g := by
  let := B.fmt.coord.order
  have len : supportSize (B.A.charges g) ≤ listCap s :=
    (B.list_support g).trans ((Nat.mul_le_mul_right _ d).trans (capacity_slots s))
  obtain ⟨val,rows⟩ := B.group_abs d
  obtain ⟨v,sorted,r⟩ := canonical_vector _ rows
  let u : B.Job := ⟨⟨_,Nat.lt_succ_of_le len⟩,(⟨_,Nat.lt_succ_of_le d⟩,⟨_,val⟩),v⟩
  have hu : B.reports u g := ⟨sorted,rfl,rfl,r⟩
  exact ⟨u,hu,fun _ h => B.reports_unique h hu⟩

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

abbrev Index (s : Scale) := Fin (groupCap s)
abbrev Pad := Index s → Option B.A.Row
abbrev Guess (m : Len s) := B.Field m × B.Pad

abbrev padCode := Codec.pi fun _ : Index s => B.fmt.row.option
abbrev guessCode (m : Len s) := (B.fieldCode m).prod B.padCode
def rank (x : Option B.A.Row) : (Fin (2^B.fmt.row.option.len))ᵒᵈ :=
  OrderDual.toDual (B.fmt.row.option.encNat x)
def sorted (v : B.Pad) := Monotone (B.rank ∘ v)
def job {m : Len s} (f : B.Field m) : B.Job := ⟨m,f.1.2,f.2⟩

def pass {m : Len s} (u : B.Guess m) :=
  B.sorted u.2 ∧ B.describes u.1.1.1 (B.job u.1) (Slots.contents u.2)

abbrev Witness (m : Len s) := {u : B.Guess m // B.pass u}
abbrev witnessCode (m : Len s) := (B.guessCode m).subtype B.pass
def label {m : Len s} (u : B.Witness m) := B.wordAt u.val.1
def weight {m : Len s} (u : B.Witness m) := B.A.weights (Slots.contents u.val.2)

set_option maxHeartbeats 4000000 in
lemma rank_inj : Function.Injective B.rank := B.fmt.row.option.encNat.injective

set_option maxHeartbeats 4000000 in
lemma guess_unique {u v : B.Pad} (a : B.sorted u) (b : B.sorted v)
    (e : Slots.contents u = Slots.contents v) : u = v :=
  Slots.unique B.rank_inj a b e

set_option maxHeartbeats 4000000 in
lemma guess_of (g : Multiset B.A.Row) (h : g.card ≤ groupCap s) :
    ∃ v, B.sorted v ∧ Slots.contents v = g :=
  Slots.exists_sorted (I:=Index s) B.rank g (by simpa [Index] using h)

set_option maxHeartbeats 4000000 in
lemma occupied_size (v : B.Pad) : (Slots.contents v).card ≤ groupCap s :=
  (Slots.card_le v).trans (Fintype.card_fin _).le

set_option maxHeartbeats 4000000 in
lemma job_field (k : B.A.Key) (j : B.Job) : B.job (B.field k j) = j := rfl

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

variable {σ α β : Type} {S : Signals σ} {w k : ℕ} {c : Codec α} {d : Codec β} {x : σ → Option α}

set_option maxHeartbeats 4000000 in
lemma on_ready {f : α → Bool} (b : Bit w c.src k f)
    (a : c.option.Easy w S 0 x) {g : Option α → Bool}
    (e : ∀ r, g (some r) = f r) : Bit w S (k+1) (fun t => g (x t)) := by
  obtain ⟨p,pc,hp⟩ := b.extend_src
  let r (t : σ) (i : c.idx) := c.option.val (x t) (.inr i)
  have u : (Codec.word c.idx).Easy w S 0 r := fun i => a (.inr i)
  have v := Bit.comp (c:=Codec.word c.idx) pc u
  rw [Nat.mul_zero,Nat.zero_add] at v
  have u' := Bit.ite a.isSome.test v (Bit.const (k:=0) (g none))
  rw [Nat.zero_add] at u'
  refine u'.congr ?_
  intro t
  unfold r
  cases x t with
  | none => rfl
  | some z =>
    change (if true = true then p (c.val z) else _) = g (some z)
    simp only [ite_true,hp,e]

set_option maxHeartbeats 4000000 in
lemma optional_digits {f : α → ℤ} (b : Digits w c.src k f)
    (a : c.option.Easy w S 0 x) (z : ℤ) :
    Digits w S (k+1) (fun t => (x t).elim z f) :=
  fun i => on_ready (b i) a (g:=fun u => (u.elim z f).testBit i) (fun _ => rfl)

set_option maxHeartbeats 4000000 in
lemma optional_field {f : α → β} (b : d.Easy w c.src k f)
    (a : c.option.Easy w S 0 x) (z : β) :
    d.Easy w S (k+1) (fun t => (x t).elim z f) :=
  fun i => on_ready (b i) a (g:=fun u => d.val (u.elim z f) i) (fun _ => rfl)

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {σ : Type} {D : Signals σ} {v : σ → B.Pad} {m : Len s} {f : σ → B.Field m}
variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma sorted_test (a : B.padCode.Easy (smallArity s) D 0 v) :
    Test (smallArity s) D (s.B (10^16)) (fun t => B.sorted (v t)) := by
  have r (i j : Index s) :=
    (Test.const (k:=0) (i ≤ j)).imp ((a.apply j).order_le (a.apply i))
  refine ((Test.all (fun i => Test.all (r i))).congr ?_).mono ?_
  · intro t
    exact ⟨fun h _ _ e => h _ _ e,fun h _ _ e => h e⟩
  rw [Nat.card_fin,len_option]
  have u := B.fmt.row_len
  unfold shortWidth at u
  unfold groupCap
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma pure_test {k : σ → B.A.Key}
    (a : B.padCode.Easy (smallArity s) D 0 v)
    (h : B.fmt.label.Easy (smallArity s) D 0 k) :
    Test (smallArity s) D (s.B (10^16)) (fun t => B.pure (k t) (Slots.contents (v t))) := by
  have r (i : Index s) := (a.apply i).isSome.test.imp
    ((optional_field B.fmt.key_bits.some (a.apply i) none).eq h.some)
  refine ((Test.all r).congr ?_).mono ?_
  · intro t
    constructor
    · intro b x hx
      obtain ⟨i,e⟩ := Slots.mem_contents.mp hx
      simpa [e] using b i (by simp [e])
    intro b i _
    have g : ∀ x, v t i = some x → B.A.key x = k t :=
      fun x e => b x (Slots.mem_contents.mpr ⟨i,e⟩)
    rename_i p
    cases e : v t i with
    | none => simp [e] at p
    | some x => exact congrArg some (g x e)
  rw [Nat.card_fin,len_option]
  have u := B.fmt.key_len
  unfold shortWidth at u
  unfold groupCap bitBudget
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

set_option maxHeartbeats 4000000 in
lemma weight_le (u : Option B.A.Row) : (u.elim 1 B.A.weight).natAbs ≤ 1 := by
  cases u with
  | none => exact le_rfl
  | some r =>
    have h := B.A.weight_bound r
    rw [← Int.natCast_natAbs] at h
    exact Int.ofNat_le.mp h

set_option maxHeartbeats 4000000 in
lemma product_le {m : Len s} (u : B.Witness m) : |B.weight u| ≤ 1 := by
  rw [weight,Soup.weights,Slots.prod_contents,Finset.abs_prod]
  apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
  intro i _
  rw [← Int.natCast_natAbs]
  exact Int.ofNat_le.mpr (B.weight_le _)

variable [s.Ample]
set_option maxHeartbeats 4000000 in
lemma weight_digits (m : Len s) :
    Digits (smallArity s) (B.witnessCode m).src (s.B (10^16)) B.weight := by
  have a := (Easy.id (w:=smallArity s) (k:=0) (B.witnessCode m)).val.snd
  have b (i : Index s) := optional_digits B.fmt.wt_bits (a.apply i) 1
  refine ((Digits.prod_sign Finset.univ (fun i _ => b i) (fun _ _ _ => B.weight_le _)).congr ?_).mono ?_
  · intro t
    rw [weight,Soup.weights,Slots.prod_contents]
  rw [Finset.card_univ,Fintype.card_fin]
  unfold groupCap bitBudget
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

abbrev Choice (k : B.A.Key) (j : B.Job) := {g // B.describes k j g}
variable {k : B.A.Key} {j : B.Job}

set_option maxHeartbeats 4000000 in
lemma choice_bound (g : B.Choice k j) : g.val.card ≤ groupCap s :=
  g.property.2.2.2.1.ge.trans (Nat.le_of_lt_succ j.2.1.1.isLt)

def placed (g : B.Choice k j) := (B.guess_of g.val (B.choice_bound g)).choose

set_option maxHeartbeats 4000000 in
lemma placed_ok (g : B.Choice k j) : B.sorted (B.placed g) ∧ Slots.contents (B.placed g) = g.val :=
  (B.guess_of g.val (B.choice_bound g)).choose_spec

def realize (g : B.Choice k j) : B.Witness j.1 :=
  ⟨(B.field k j,B.placed g),⟨(B.placed_ok g).1,by
    change B.describes k (B.job (B.field k j)) (Slots.contents (B.placed g))
    rw [B.job_field,(B.placed_ok g).2]
    exact g.property⟩⟩

set_option maxHeartbeats 4000000 in
lemma realize_inj : Function.Injective (B.realize (k:=k) (j:=j)) := by
  intro a b e
  have h : B.placed a = B.placed b := congrArg (fun t => t.val.2) e
  exact Subtype.ext ((B.placed_ok a).2.symm.trans
    ((congrArg Slots.contents h).trans (B.placed_ok b).2))

instance finiteChoice : Finite (B.Choice k j) :=
  Finite.of_injective _ B.realize_inj

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable (k : B.A.Key) (j : B.Job)
def count := ∑ᶠ g : B.Choice k j, B.A.weights g.val

set_option maxHeartbeats 4000000 in
lemma from_guess (u : B.Witness j.1) (e : B.label u = B.wordAt (B.field k j)) :
    u ∈ Set.range (B.realize (k:=k) (j:=j)) := by
  have f : u.val.1 = B.field k j := B.word_inj e
  have hu := u.property.2
  rw [f,B.job_field] at hu
  let g : B.Choice k j := ⟨Slots.contents u.val.2,hu⟩
  refine ⟨g,Subtype.ext (Prod.ext f.symm ?_)⟩
  exact B.guess_unique (B.placed_ok g).1 u.property.1 (B.placed_ok g).2

set_option maxHeartbeats 4000000 in
lemma count_eq : (∑ᶠ u : B.Witness j.1, if B.label u = B.wordAt (B.field k j)
    then B.weight u else 0) = B.count k j := by
  refine sum_on_support B.realize B.realize_inj ?_ ?_
  · intro g
    rw [ite_eq_left (show B.label (B.realize g) = B.wordAt (B.field k j) from rfl)]
    exact congrArg B.A.weights (B.placed_ok g).2
  intro u h
  apply B.from_guess k j u
  by_contra e
  exact h (ite_eq_right e)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

variable {C I J : Type} [Fintype I] [Fintype J]

def net (d : I → C) (a : I → ℤ) := ∑ i, postAt (d i) (a i)

set_option maxHeartbeats 4000000 in
lemma off (d : I → C) (a : I → ℤ) (c : C) (h : c ∉ Set.range d) : net d a c = 0 := by
  rw [net,Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun e => h ⟨i,e.symm⟩

set_option maxHeartbeats 4000000 in
lemma compare_net (d : I → C) (a : I → ℤ) (e : J → C) (b : J → ℤ) :
    net d a = net e b ↔
    (∀ i, net d a (d i) = net e b (d i)) ∧ (∀ j, net d a (e j) = net e b (e j)) := by
  refine ⟨fun g => by rw [g]; simp,fun h => funext fun c => ?_⟩
  by_cases r : c ∈ Set.range d
  · obtain ⟨i,rfl⟩ := r
    exact h.1 i
  by_cases t : c ∈ Set.range e
  · obtain ⟨j,rfl⟩ := t
    exact h.2 j
  rw [off _ _ _ r,off _ _ _ t]

set_option maxHeartbeats 4000000 in
lemma net_bound (d : I → C) (a : I → ℤ) (c : C) {n : ℕ} (h : ∀ i, (a i).natAbs ≤ n) :
    (net d a c).natAbs ≤ Nat.card I * n := by
  rw [net,Finset.sum_apply]
  apply le_trans (Int.natAbs_sum_le ..)
  refine (Finset.sum_le_card_nsmul _ _ n ?_).trans ?_
  · intro i _
    unfold postAt
    split
    · exact h i
    · exact Nat.zero_le _
  rw [Finset.card_univ,Nat.card_eq_fintype_card,smul_eq_mul]

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

abbrev Address := Index s × B.fmt.entries.I

def location (v : B.Pad) (i : B.Address) :=
  (v i.1).elim (Classical.arbitrary B.A.Coord) (B.fmt.entries.dst i.2)

def value (v : B.Pad) (i : B.Address) := (v i.1).elim 0 (B.fmt.entries.amt i.2)

set_option maxHeartbeats 4000000 in
lemma record_total (v : B.Pad) :
    net (B.location v) (B.value v) = B.A.charges (Slots.contents v) := by
  rw [Soup.charges,Slots.sum_contents,net,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp only [location,value]
  cases v i with
  | none => simp
  | some r => exact (B.fmt.entries.spec r).symm

set_option maxHeartbeats 4000000 in
lemma record_count : Nat.card B.Address ≤ listCap s := by
  rw [Address,Nat.card_prod,Nat.card_fin]
  exact (Nat.mul_le_mul_left _ B.fmt.entries.count).trans (capacity_slots s)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

abbrev wide (s : Scale) := s.B 310000
abbrev readCost (s : Scale) := s.B 1000000
variable {σ C I : Type} {D : Signals σ} {c : Codec C}

structure Visible (s : Scale) (c : Codec C) (D : Signals σ)
    (d : σ → I → C) (a : σ → I → ℤ) : Prop where
  number : Nat.card I ≤ listCap s
  dst : ∀ i, c.Easy (smallArity s) D (readCost s) (fun t => d t i)
  amt : ∀ i, Digits (smallArity s) D (readCost s) (fun t => a t i)
  small : ∀ t i, (a t i).natAbs ≤ 2^(width s)

namespace Visible
variable [s.Ample] [Fintype I] {d : σ → I → C} {a : σ → I → ℤ} (h : Visible s c D d a)
include h
set_option maxHeartbeats 4000000 in
lemma bound (t : σ) (x : C) : (net (d t) (a t) x).natAbs ≤ 2^(wide s) := by
  refine (net_bound _ _ _ (h.small t)).trans ((Nat.mul_le_mul_right _ h.number).trans ?_)
  rw [listCap,s.B_eq,← pow_add]
  have q : listDegree*s.T ≤ s.B 2 := s.local_small (by decide)
  unfold width
  exact Nat.pow_le_pow_right (by decide) (by (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))

set_option maxHeartbeats 4000000 in
lemma access (short : c.len ≤ shortWidth s) {x : σ → C}
    (u : c.Easy (smallArity s) D (readCost s) x) :
    Digits (smallArity s) D (s.B (10^16)) (fun t => net (d t) (a t) (x t)) := by
  have r (i) := Digits.ite (u.eq (h.dst i)) (h.amt i) (.const (k:=0) 0)
  have eq (t) : (∑ i, if x t = d t i then a t i else (0:ℤ)) = net (d t) (a t) (x t) := by
    rw [net,Finset.sum_apply]
    rfl
  refine ((Digits.sum Finset.univ (fun i _ => r i) (wide s)
    (fun t => by rw [eq]; exact h.bound _ _)).congr eq).mono ?_
  rw [Finset.card_univ,← Nat.card_eq_fintype_card]
  have n := h.number
  unfold listCap at n
  unfold shortWidth at short
  unfold readCost wide
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)
end Visible

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second

open Soup Codec
variable {s : Scale}

variable [s.Ample] {σ C I J : Type} [Fintype I] [Fintype J] {D : Signals σ}
  {c : Codec C} {d : σ → I → C} {a : σ → I → ℤ} {e : σ → J → C} {b : σ → J → ℤ}

set_option maxHeartbeats 4000000 in
lemma Visible.compare (u : Visible s c D d a) (v : Visible s c D e b)
    (l : c.len ≤ shortWidth s) :
    Test (smallArity s) D (s.B (10^18)) (fun t => net (d t) (a t) = net (e t) (b t)) := by
  have readout {x : σ → C} (p : c.Easy (smallArity s) D (readCost s) x) :=
    (u.access l p).eq (v.access l p) (wide s) (fun _ => u.bound _ _) (fun _ => v.bound _ _)
  have r := (Test.all (fun i => readout (u.dst i))).and (Test.all (fun i => readout (v.dst i)))
  refine (r.congr (fun _ => (compare_net ..).symm)).mono ?_
  have j := v.number
  have i := u.number
  unfold listCap at j i
  unfold wide
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Second

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {σ : Type} {D : Signals σ} {v : σ → B.Pad} {m : Len s} {f : σ → B.Field m}
variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma records (a : B.padCode.Easy (smallArity s) D 0 v) :
    Visible s B.fmt.coord D (B.location ∘ v) (B.value ∘ v) := by
  refine ⟨B.record_count,?_,?_,?_⟩
  · intro i
    exact (optional_field (B.fmt.entries.slot i.2) (a.apply i.1) _).mono (by
      unfold bitBudget
      (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  · intro i
    exact (optional_digits (B.fmt.entries.bits i.2) (a.apply i.1) 0).mono (by
      unfold bitBudget
      (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide))
  intro t i
  simp only [Function.comp_apply,value]
  cases v t i.1 with
  | none => exact Nat.zero_le _
  | some r =>
    exact (B.fmt.entries.small i.2 r).trans (Nat.pow_le_pow_right (by decide) (s.B_mono (by decide)))

omit [s.Ample] in
set_option maxHeartbeats 4000000 in
lemma packets (b : (B.fieldCode m).Easy (smallArity s) D 0 f) :
    Visible s B.fmt.coord D (fun t i => ((f t).2 i).1)
      (fun t i => ((f t).2 i).2.val) :=
  ⟨by rw [Nat.card_fin]; exact Nat.le_of_lt_succ m.isLt,
    fun i => (b.snd.apply i).fst.mono (Nat.zero_le _),
    fun i => (b.snd.apply i).snd.signed_val.mono (Nat.zero_le _),fun t i => ((f t).2 i).2.property⟩

set_option maxHeartbeats 4000000 in
lemma total_test (a : B.padCode.Easy (smallArity s) D 0 v)
    (b : (B.fieldCode m).Easy (smallArity s) D 0 f) :
    Test (smallArity s) D (s.B (10^18))
      (fun t => read (f t).2 = B.A.charges (Slots.contents (v t))) := by
  refine ((B.packets b).compare (B.records a) B.fmt.coord_len).congr ?_
  intro t
  rw [← B.record_total]
  rfl

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {σ : Type} {D : Signals σ} {v : σ → B.Pad} {m : Len s} {f : σ → B.Field m}
variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma order_test (b : (B.fieldCode m).Easy (smallArity s) D 0 f) :
    Test (smallArity s) D (s.B (10^17)) (fun t => B.ordered (m:=m) (f t).2) := by
  have r (i j : Fin m.val) := (Test.const (k:=0) (i < j)).imp
    ((b.snd.apply i).fst.order_lt (b.snd.apply j).fst)
  have z (i : Fin m.val) := ((b.snd.apply i).snd.signed_val.eq (Digits.const (k:=0) 0)
    (width s) (fun t => ((f t).2 i).2.property) (fun _ => Nat.zero_le _)).not
  refine (((Test.all (fun i => Test.all (r i))).and (Test.all z)).congr ?_).mono ?_
  · intro t
    exact ⟨fun p => ⟨fun _ _ e => p.1 _ _ e,p.2⟩,fun p => ⟨fun _ _ e => p.1 e,p.2⟩⟩
  rw [Nat.card_fin]
  have x : m.val ≤ s.B listDegree := Nat.le_of_lt_succ m.isLt
  have c := B.fmt.coord_len
  unfold shortWidth at c
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {σ : Type} {D : Signals σ} {v : σ → B.Pad} {m : Len s} {f : σ → B.Field m}
variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma card_bound (v : B.Pad) :
    ((Slots.contents v).card : ℤ).natAbs ≤ 2^(width s) := by
  rw [Int.natAbs_natCast]
  exact (B.occupied_size v).trans ((one_field s).trans
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans (amount_room s)))

set_option maxHeartbeats 4000000 in
lemma card_digits (a : B.padCode.Easy (smallArity s) D 0 v) :
    Digits (smallArity s) D (s.B (10^16)) (fun t => ((Slots.contents (v t)).card : ℤ)) := by
  have eq (t) : (∑ i, (v t i).elim (0:ℤ) (fun _ => 1)) = ((Slots.contents (v t)).card : ℤ) := by
    rw [Slots.card_contents,Nat.cast_sum]
    exact Finset.sum_congr rfl (fun j _ => by cases v t j <;> simp)
  have g (i : Index s) :=
    optional_digits (c:=B.fmt.row) (Digits.const (k:=0) 1) (a.apply i) 0
  refine ((Digits.sum Finset.univ (fun i _ => g i) (width s)
    (fun t => by rw [eq]; exact B.card_bound _)).congr eq).mono ?_
  rw [Finset.card_univ,Fintype.card_fin]
  unfold groupCap width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma exp_digits (a : B.padCode.Easy (smallArity s) D 0 v) :
    Digits (smallArity s) D (s.B (10^16)) (fun t => B.A.exponent (Slots.contents (v t))) := by
  have g (i : Index s) := optional_digits B.fmt.exp_bits (a.apply i) 0
  simp only [Soup.exponent,Slots.sum_contents]
  refine (Digits.sum Finset.univ (fun i _ => g i) (width s) ?_).mono ?_
  · intro t
    rw [← Slots.sum_contents]
    exact (B.group_abs (B.occupied_size _)).1
  rw [Finset.card_univ,Fintype.card_fin]
  unfold groupCap width bitBudget
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Second.Book

end
end

section
noncomputable section
open Classical
namespace SumProductProof.Second.Book

open Soup Codec
variable {s : Scale} (B : Book s)

variable {σ : Type} {D : Signals σ} {v : σ → B.Pad} {m : Len s} {f : σ → B.Field m}
variable [s.Ample]

set_option maxHeartbeats 4000000 in
lemma nonempty_test (a : B.padCode.Easy (smallArity s) D 0 v) :
    Test (smallArity s) D (s.B (10^17)) (fun t => Slots.contents (v t) ≠ 0) := by
  have e := (B.card_digits a).eq (Digits.const (k:=0) 0) (width s) (fun t => B.card_bound _)
    (fun _ => Nat.zero_le _)
  refine (e.not.congr (by simp)).mono ?_
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma count_test (a : B.padCode.Easy (smallArity s) D 0 v)
    (b : (B.fieldCode m).Easy (smallArity s) D 0 f) :
    Test (smallArity s) D (s.B (10^17)) (fun t =>
      (f t).1.2.1.val = (Slots.contents (v t)).card) := by
  have e (t) : ((f t).1.2.1.val : ℤ).natAbs ≤ 2^(width s) := by
    rw [Int.natAbs_natCast]
    exact (Nat.le_of_lt_succ (f t).1.2.1.isLt).trans ((one_field s).trans
      ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 2))).trans (amount_room s)))
  refine ((b.fst.snd.fst.fin_val.cast.eq (B.card_digits a) (width s) e
    (fun _ => B.card_bound _)).congr (by simp)).mono ?_
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

set_option maxHeartbeats 4000000 in
lemma exponent_test (a : B.padCode.Easy (smallArity s) D 0 v)
    (b : (B.fieldCode m).Easy (smallArity s) D 0 f) :
    Test (smallArity s) D (s.B (10^17)) (fun t =>
      (f t).1.2.2.val = B.A.exponent (Slots.contents (v t))) := by
  refine (b.fst.snd.snd.signed_val.eq (B.exp_digits a) (width s)
    (fun t => (f t).1.2.2.property) (fun _ => (B.group_abs (B.occupied_size _)).1)).mono ?_
  unfold width
  (apply SumProductProof.Scale.Bpay (s:=s) <;> first | (repeat' first | assumption | exact le_rfl | exact (SumProductProof.Scale.T_lt s).le | with_reducible apply SumProductProof.Scale.Bprod | with_reducible apply SumProductProof.Scale.Bsum | with_reducible apply SumProductProof.Scale.Bpow | exact SumProductProof.Scale.base_size s (by decide)); done | decide)

end SumProductProof.Second.Book

end
end
