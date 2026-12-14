import Mathlib
import Conjectures.Erdos.P52.Part006
import Conjectures.Erdos.P52.Part007

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma const_mul {X : Type} {P : Board S X} {f : X → ℤ} (c : ℤ) (h : P.LocalWeight f) :
    P.LocalWeight (fun x => c * f x) := by
  intro s x y
  rw [← mul_add,← mul_add,h s x y]

set_option maxHeartbeats 4000000 in
lemma local_weight (u : I → S) (z : S) (q : ℕ) (o : I) :
    (panel u z q).LocalWeight (weight o) := by
  unfold weight variance
  apply Board.LocalWeight.add
  · apply const_mul
    apply Board.LocalWeight.sub
    · apply Board.LocalWeight.sub
      · apply Board.At.weight (s:=z)
        intro a b h
        simp only [h.2.2 rfl]
      apply Board.At.weight (s:=u o)
      intro a b h
      simp only [h.1 o rfl]
    apply const_mul
    apply Board.LocalWeight.sub
    · apply Board.LocalWeight.sum
      intro i
      apply Board.At.weight (s:=u i)
      intro a b h
      simp only [h.1 i rfl,h.2.1 i rfl]
    apply Board.At.weight (s:=u o)
    intro a b h
    simp only [h.1 o rfl,h.2.1 o rfl]
  apply Board.LocalWeight.sub
  · apply Board.LocalWeight.sum
    intro i
    apply Board.At.weight (s:=u i)
    intro a b h
    simp only [h.2.1 i rfl]
  apply Board.At.weight (s:=u o)
  intro a b h
  simp only [h.2.1 o rfl]

abbrev Label (I : Type) [Fintype I] (q : ℕ) := Fin (2*limit I q+1)

set_option maxHeartbeats 4000000 in
lemma filter (u : I → S) (z : S) (q : ℕ) (o : I) {r : ℚ} (hr : 0 < r) :
    (Board.shared (more u z) (Label I q)).Res (shared (Option I) (Label I q) ℚ)
      (panel u z q) (fun x => (if rule o x = 0 then 1 else 0) * r ^ weight o x) :=
  ((local_rule u z q o).filter (supp u z q) (bounds o)).weight (local_weight u z q o) hr

end
end Ledger.Copy
end

section
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma n_inj {x y : Fin q} (h : n x = n y) : x = y := by
  apply Fin.ext
  unfold n at h
  exact_mod_cast h

set_option maxHeartbeats 4000000 in
lemma exact_face {a : Cell I q} (o : I) (e : ∀ i, a.1 i = a.1 o) (f : rule o a = 0)
    (h : weight o a ≤ 0) :
    a.2.2 = a.1 o ∧ ∀ i, a.2.1 i = a.2.1 o := by
  rw [score o e f] at h
  have d : a.2.2 = a.1 o := by
    by_contra v
    have m : (n a.2.2 - n (a.1 o))^2 ≠ 0 :=
      pow_ne_zero _ (sub_ne_zero.mpr fun w => v (n_inj w))
    have b : 1 ≤ (n a.2.2 - n (a.1 o))^2 := by
      have := sq_nonneg (n a.2.2 - n (a.1 o))
      omega
    have l : 0 ≤ penalty I q := by unfold penalty; positivity
    linarith only [h,variance_lower o a.2.1,mul_le_mul_of_nonneg_left b l]
  unfold rule at f
  rw [d,sub_self,zero_sub,neg_eq_zero] at f
  rw [d,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,variance_eq o _ f] at h
  refine ⟨d,fun i => n_inj ?_⟩
  have m := Finset.single_le_sum (f:=fun i => (n (a.2.1 i) - n (a.2.1 o))^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith only [m.trans h]

set_option maxHeartbeats 4000000 in
lemma face_zero {a : Cell I q} (o : I) (e : ∀ i, a.1 i = a.1 o)
    (d : a.2.2 = a.1 o) (g : ∀ i, a.2.1 i = a.2.1 o) :
    rule o a = 0 ∧ weight o a = 0 := by
  have u : difference o a.2.1 = 0 := by
    have e' : a.2.1 = fun _ => a.2.1 o := funext g
    unfold difference
    rw [e']
    simp
  have f : rule o a = 0 := by rw [rule,d,u,sub_self,sub_zero]
  refine ⟨f,?_⟩
  rw [score o e f,d,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,
    variance_eq o _ u,Finset.sum_eq_zero]
  intro i _
  simp [g i]

end
end Ledger.Copy
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Menu
open scoped Pointwise
variable {S X I J : Type} {U V : Pack S} {n m : ℕ}

set_option maxHeartbeats 4000000 in
lemma Pack.power_rat (U : Pack S) (n : ℕ) :
    (Pack.block U.B U.live n).rat = tpow U.rat n := by
  funext x
  change Fin n → U.X at x
  change ((tpow U.x n x : ℤ) : ℚ) = tpow U.rat n x
  simp [tpow_apply,Pack.rat]

set_option maxHeartbeats 4000000 in
lemma power_built {P : Board S X} {f : X → ℚ} (h : U.B.Res U.rat P f) (n : ℕ) :
    Built ((just (Tile.make U))^n) (P.pow n) (tpow f n) := by
  refine ⟨Pack.block U.B U.live n,?_,?_⟩
  · rw [← map_pow,Tile.block]
    exact Finset.mem_singleton_self _
  rw [U.power_rat]
  exact h.pow n

set_option maxHeartbeats 4000000 in
lemma monomial_product (a : X → ℚ) (w : X → ℕ) (r : ℚ) (x : Fin n → X) :
    tpow (fun y => a y * r ^ w y) n x = (∏ i, a (x i))*r ^ (∑ i, w (x i)) := by
  simp only [tpow_apply,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum]

set_option maxHeartbeats 4000000 in
lemma initial_product (a : X → ℚ) (w : X → ℕ) (x : Fin n → X) :
    tpow (fun y => a y * if w y = 0 then 1 else 0) n x =
      (∏ i, a (x i))*(if 0 = ∑ i, w (x i) then 1 else 0) := by
  have g (y : X) : (if w y = 0 then 1 else 0 : ℚ) = 0 ^ w y := by
    by_cases h : w y = 0
    · simp [h]
    simp [h,zero_pow h]
  simp only [g,monomial_product]
  by_cases h : ∑ i, w (x i) = 0
  · simp [h]
  simp [Ne.symm h,zero_pow h]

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
variable {S X I J : Type} {U V : Pack S} {n m : ℕ}

structure Degenerates (U V : Pack S) where
  a : V.X → ℚ
  w : V.X → ℕ
  initial (x : V.X) : V.rat x = a x * if w x = 0 then 1 else 0
  restrict (r : ℚ) : 0 < r → U.B.Res U.rat V.B (fun x => a x * r ^ w x)

set_option maxHeartbeats 4000000 in
lemma Degenerates.pieces (h : Degenerates U V) (hw : ∀ x, h.w x ≤ m) (n : ℕ) :
    Pieces ((just (Tile.make V))^n) ((just (Tile.make U))^n) (↑(n*m + 1 : ℕ)) := by
  obtain ⟨b,hb⟩ := extract (n*m) 0
  rw [← map_pow,show Tile.make V ^ n = Tile.make (Pack.block V.B V.live n) from
    (Tile.block V.B V.live n).symm]
  apply Pieces.choice
  rw [V.power_rat]
  refine ⟨Fin (n*m + 1),inferInstance,
    fun i x => b i * tpow (fun y => h.a y * node i ^ h.w y) n x,by simp,
    fun i => (power_built (h.restrict _ (node_pos i)) n).scale _,?_⟩
  change tpow V.rat n = ∑ i : Fin (n*m+1), (fun x : Fin n → V.X =>
    b i * tpow (fun y => h.a y * node i ^ h.w y) n x)
  funext x
  have hu : ∑ i, h.w (x i) ≤ n*m := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hw (x i))
  rw [show V.rat = _ from funext h.initial,initial_product,← hb _ hu,Finset.mul_sum]
  simp only [Finset.sum_apply,monomial_product]
  apply Finset.sum_congr rfl
  intro i _
  ring

set_option maxHeartbeats 4000000 in
lemma linear_bound (n m : ℕ) : (↑(n*m+1 : ℕ):ℝ) ≤ ((n:ℝ)+1)^m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    have a := mul_le_mul_of_nonneg_right ih (by positivity : 0 ≤ (n:ℝ)+1)
    push_cast at a ⊢
    exact le_trans (by nlinarith [show 0 ≤ (m:ℝ)*n*n by positivity]) a

set_option maxHeartbeats 4000000 in
lemma Degenerates.le (h : Degenerates U V) (p : Tariff S) : p.cost V ≤ p.cost U := by
  obtain ⟨m,hm⟩ := (Set.finite_range h.w).bddAbove
  apply p.order
  apply compare_expansions
  intro δ hd
  obtain ⟨n,u,e⟩ := Menu.subexp hd _ (Nat.succ_pos m)
  refine ⟨n,u,(h.pieces (m:=m+1) (fun x => Nat.le_succ_of_le (hm ⟨x,rfl⟩)) n).bigger ?_⟩
  exact (linear_bound n _).trans e

end
end Ledger
end

section
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

variable (e : I → J) (o : I)

abbrev Out (I J : Type) (q : ℕ) := (Option J → Fin q) × (I → Fin q)
def old (a : Out I J q) := fun j => a.1 (some j)
def parts (e : I → J) (a : Out I J q) : Cell I q := (old a ∘ e,a.2,a.1 none)

def coeff (a : Out I J q) : ℚ :=
  shared J (Fin q) ℚ (old a) * if rule o (parts e a) = 0 then 1 else 0

def level (a : Out I J q) := (weight o (parts e a)).toNat

set_option maxHeartbeats 4000000 in
lemma rules (a : Out I J q) (b : coeff e o a ≠ 0) :
    (∀ i j, old a i = old a j) ∧ rule o (parts e a) = 0 := by
  unfold coeff shared at b
  split_ifs at b <;> simp_all
  assumption

set_option maxHeartbeats 4000000 in
lemma first (a : Out I J q) :
    shared (Option J) (Fin q) ℚ a.1 * shared I (Fin q) ℚ a.2 =
      coeff e o a * if level e o a = 0 then 1 else 0 := by
  have k : ((∀ i j, a.1 i = a.1 j) ∧ ∀ i j, a.2 i = a.2 j) ↔
      ((∀ i j, old a i = old a j) ∧ rule o (parts e a) = 0) ∧ level e o a = 0 := by
    constructor
    · rintro ⟨h,v⟩
      obtain ⟨d,w⟩ := face_zero (a:=parts e a) o (fun _ => h _ _) (h _ _) (fun _ => v _ _)
      exact ⟨⟨fun _ _ => h _ _,d⟩,by simp [level,w]⟩
    rintro ⟨⟨h,d⟩,w⟩
    have g := exact_face (a:=parts e a) o (fun _ => h _ _) d (Int.toNat_eq_zero.mp w)
    have l (i : Option J) : a.1 i = old a (e o) := by
      cases i with
      | none => exact g.1
      | some j => exact h _ _
    exact ⟨fun i j => (l i).trans (l j).symm,fun i j => (g.2 i).trans (g.2 j).symm⟩
  simp only [coeff,shared,ite_mul,one_mul,zero_mul,← ite_and,k]

end
end Ledger.Copy
end

section
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

variable (e : I → J) (o : I)

set_option maxHeartbeats 4000000 in
lemma evaluate (a : Out I J q) {r : ℚ} (_hr : 0 < r) :
    coeff e o a * r ^ level e o a =
    shared J (Fin q) ℚ (old a) *
      ((if rule o (parts e a) = 0 then 1 else 0) * r ^ weight o (parts e a)) := by
  rw [← mul_assoc]
  change _ = coeff e o a * r ^ weight o (parts e a)
  by_cases h : coeff e o a = 0
  · simp [h]
  obtain ⟨b,d⟩ := rules e o a h
  have t : 0 ≤ weight o (parts e a) := by
    by_contra! v
    obtain ⟨g,w⟩ := exact_face (a:=parts e a) o (fun _ => b _ _) d v.le
    exact v.ne (face_zero (a:=parts e a) o (fun _ => b _ _) g w).2
  rw [level,← zpow_natCast,Int.toNat_of_nonneg t]

variable [Finite J] [NeZero q] (u : J → S) (z : S)
def input (u : J → S) (e : I → J) (z : S) (q : ℕ) [NeZero q] : Pack S :=
  (Pack.diag u (Fin q)).pair (Pack.diag (more (u ∘ e) z) (Label I q))
def output (u : J → S) (e : I → J) (z : S) (q : ℕ) [NeZero q] : Pack S :=
  (Pack.diag (more u z) (Fin q)).pair (Pack.diag (u ∘ e) (Fin q))

def copy (o : I) : Degenerates (input u e z q) (output u e z q) where
  a := coeff e o
  w := level e o
  initial a := by
    unfold output
    rw [Pack.rat_pair,Pack.diag_rat,Pack.diag_rat]
    exact first e o a
  restrict r hr := by
    unfold input output
    rw [Pack.rat_pair,Pack.diag_rat,Pack.diag_rat]
    have k := (Board.res_refl (Board.shared u (Fin q)) (shared J (Fin q) ℚ)).tmul
      (filter (u ∘ e) z q o hr)
    let f (a : Out I J q) := (old a,parts e a)
    apply k.trans
    have h : ((Board.shared (more u z) (Fin q)).prod (Board.shared (u ∘ e) (Fin q))).Local
        ((Board.shared u (Fin q)).prod (panel (u ∘ e) z q)) f := by
      intro s a b g
      exact ⟨fun j => g.1 (some j),fun i => g.1 (some (e i)),g.2,g.1 none⟩
    change Board.Res _ _ ((Board.shared (more u z) (Fin q)).prod
      (Board.shared (u ∘ e) (Fin q))) (fun a : Out I J q => coeff e o a * r ^ level e o a)
    simp_rw [evaluate e o _ hr]
    exact Board.res_pull _ h

end
end Ledger.Copy
end

section
namespace Ledger.Copy
noncomputable section
open Classical
open Real (log exp)

variable {S I J : Type} [Fintype I] {q : ℕ}

def rate (I : Type) [Fintype I] := 2*(1+Fintype.card I)+1

set_option maxHeartbeats 4000000 in
lemma label_log (I : Type) [Fintype I] (q : ℕ) (h : 0 < q) :
    log (Nat.card (Label I q)) ≤ log (rate I) + log q := by
  have c : Nat.card (Label I q) ≤ rate I * q := by
    simp only [Label,limit,rate,Nat.card_fin,add_mul,one_mul,mul_assoc]
    omega
  have a : 0 < rate I := Nat.succ_pos _
  rw [← Real.log_mul (by positivity) (by positivity),← Nat.cast_mul]
  exact Real.log_le_log (by simp [Label];positivity) (by exact_mod_cast c)

set_option maxHeartbeats 4000000 in
lemma remove_overhead {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ q : ℕ, ∀ [NeZero q], a * log q ≤ b * log q + c*log (Nat.card (Label I q))) :
    a ≤ b + c := by
  have r := Real.log_pos (by norm_num : (1:ℝ)<2)
  apply le_of_mul_le_mul_right _ r
  apply Tariff.slope (c:=c*log (rate I))
  intro n
  have u := h (2^n)
  have v := mul_le_mul_of_nonneg_left (label_log I _ (by positivity : 0 < (2:ℕ)^n)) hc
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at u v
  linarith only [u,v]

end
end Ledger.Copy
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

variable {S : Type} {p : Tariff S} {A B I : Finset S}

set_option maxHeartbeats 4000000 in
theorem Tariff.increment (p : Tariff S) : Increment p := by
  intro I A hi ia z
  let := hi.to_subtype
  let := (hi.mono ia).to_subtype
  let u : ↥A → S := Subtype.val
  let e : ↥I → ↥A := fun i => ⟨i.val,ia i.property⟩
  let o : ↥I := Classical.arbitrary _
  have r : Set.range u = ↑A := Subtype.range_val
  have g : Set.range (u ∘ e) = ↑I := Subtype.range_val
  have l : Set.range (more u z) = ↑(insert z A) := by rw [more_image,r,Finset.coe_insert]
  have k : Set.range (more (u ∘ e) z) = ↑(insert z I) := by rw [more_image,g,Finset.coe_insert]
  apply Copy.remove_overhead (I:=↥I) (p.width_pos _)
  intro q hq
  have t := (Copy.copy (q:=q) e u z o).le p
  unfold Copy.input Copy.output at t
  rw [p.cost_mul,p.cost_mul] at t
  have a (J : Type) [Finite J] [Nonempty J] {D : Finset S} {v : J → S}
      (b : Set.range v = ↑D) (K : Type) [Finite K] [Nonempty K] :
      p.cost (Pack.diag v K) = p.width D * log (Nat.card K) := p.diag_width b K
  rw [a _ l,a _ g,a _ r,a _ k,Nat.card_fin] at t
  rw [add_mul]
  exact t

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

set_option maxHeartbeats 4000000 in
theorem Least.calibrated (h : Least p) (u : Tested p.book) : Calibrated p.book where
  geom := h.metric.geometric
  test := u
  pair := h.metric
  mono a b := p.width_mono a b
  attach {D} {s} hs t := by
    rw [← h.metric]
    exact p.attach hs t
  triangle := h.opposite p.increment
  equal := p.book_equal

def RealTest := ∀ d : Stage, ∀ p : Tariff d.E, Least p → Tested p.book

set_option maxHeartbeats 4000000 in
theorem NonTree.source (h : NonTree) (u : RealTest) : Nonempty Source := by
  obtain ⟨d⟩ := h.plane
  have a : Isometric d.price := d.metric
  obtain ⟨p,k⟩ := a.minimize
  exact ⟨⟨d.E,d.offset,d.axis,d.unit,d.sep,p.book,k.calibrated (u d p k)⟩⟩

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}

namespace Omit
variable [Fintype J] (k : Fintype.card J = n+1)

def rest (k : Fintype.card J = n+1) (j : J) : Fin n ≃ {i : J // i ≠ j} :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,Fintype.card_subtype_compl (fun i => i = j),Fintype.card_subtype_eq,k]
    simp)

def slot (k : Fintype.card J = n+1) (j : J) (i : Fin n) : J := (rest k j i).val

def reorder (k : Fintype.card J = n+1) (j : J) (e : Equiv.Perm J) : Equiv.Perm (Fin n) :=
  (rest k j).trans ((e.subtypeEquiv (p:=fun i => i ≠ j) (q:=fun i => i ≠ e j)
    (fun _ => not_congr e.injective.eq_iff.symm)).trans (rest k (e j)).symm)

include k

set_option maxHeartbeats 4000000 in
lemma action (j : J) (e : Equiv.Perm J) (i : Fin n) :
    slot k (e j) (reorder k j e i) = e (slot k j i) := by
  simp [slot,reorder]

set_option maxHeartbeats 4000000 in
lemma save_one (f : J → ℝ) (j : J) :
    ∑ i, f (slot k j i) = (∑ i, f i) - f j := by
  have h := (rest k j).sum_comp (fun t => f t.val)
  rw [← Finset.sum_subtype (Finset.univ.erase j) (by simp : ∀ x, x ∈ Finset.univ.erase j ↔ x ≠ j)] at h
  exact h.trans (Finset.sum_erase_eq_sub (Finset.mem_univ j))

set_option maxHeartbeats 4000000 in
lemma total (f : J → ℝ) :
    ∑ j, ∑ i, f (slot k j i) = n * ∑ i, f i := by
  simp only [save_one k,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,k,
    nsmul_eq_mul,Nat.cast_succ]
  ring

set_option maxHeartbeats 4000000 in
lemma swaps (X : Type) (p : Tariff X) (x : J → X) (i j : J) :
    ∑ a, p.gap (x (slot k i a)) (x (Equiv.swap i j (slot k i a))) ≤ p.gap (x j) (x i) := by
  let f := fun z => p.gap (x z) (x (Equiv.swap i j z))
  have e := save_one k f i
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ _)] at e
  change (∑ a, f (slot k i a)) ≤ _
  rw [e]
  by_cases t : i = j
  · subst j
    simp [f]
  rw [Finset.sum_eq_single_of_mem j (by simp [Ne.symm t])]
  · simp [f]
  intro b hb h
  simp [f,Equiv.swap_apply_of_ne_of_ne (Finset.mem_erase.mp hb).1 h]
end Omit

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}

def fixed (J : Type) (s : S) : J → S := fun _ => s

set_option maxHeartbeats 4000000 in
lemma Tariff.pull_eq {f g : I → S} (h : ∀ i, p.gap (f i) (g i) = 0) : p.pull f = p.pull g := by
  apply Tariff.ext
  exact p.pull f |>.equal (fun U => (p.zero_moves U (fun i _ => h i)).symm)

structure Bary (p : Tariff S) (J : Type) [Fintype J] (r : Tariff (J → S)) : Prop where
  keep : r.pull (fixed J) = p
  symmetric (x : J → S) (e : Equiv.Perm J) : r.gap x (x ∘ e) = 0
  jensen {I : Type} [Nonempty I] (f : I → J → S) (A : Menu I) :
    Fintype.card J * r.pull f A ≤ ∑ j, p.pull (fun i => f i j) A

namespace Bary
variable [Fintype J] {r : Tariff (J → S)} (h : Bary p J r)
include h

set_option maxHeartbeats 4000000 in
lemma pair (x y : J → S) :
    Fintype.card J * r.gap x y ≤ ∑ j, p.gap (x j) (y j) := by
  have k := h.jensen (ports x y) (Menu.just (Tile.edge false true (Fin 2)))
  change _ * (r.pull _).tile _ ≤ ∑ j, (p.pull (fun i => ports x y i j)).tile _ at k
  simp only [Tariff.edge_width,Tariff.pull_gap,ports,← Finset.sum_mul,← mul_assoc] at k
  exact le_of_mul_le_mul_right k (Real.log_pos (by norm_num))

set_option maxHeartbeats 4000000 in
lemma matched (x y : J → S) (e : Equiv.Perm J) :
    Fintype.card J * r.gap x y ≤ ∑ j, p.gap (x j) (y (e j)) := by
  rw [Tariff.gap_eq (r.gap_self x) (h.symmetric y e)]
  exact h.pair _ _

set_option maxHeartbeats 4000000 in
lemma together [Nonempty J] {x y : J → S} (e : Equiv.Perm J)
    (g : ∀ i, p.gap (x i) (y (e i)) = 0) : r.gap x y = 0 := by
  have u := h.matched x y e
  simp only [g,Finset.sum_const_zero] at u
  exact le_antisymm (by
    apply (mul_le_mul_iff_right₀ (by positivity : 0 < (Fintype.card J:ℝ))).mp
    rwa [mul_zero]) (r.gap_pos ..)
end Bary

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}

variable [Fintype J]
abbrev Family (J S : Type) := (J → S) × J
abbrev col (j : J) (x : J → S) : Family J S := (x,j)

structure Average (p : Tariff S) (J : Type) [Fintype J] (r : Tariff (Family J S)) (d : ℝ) : Prop where
  keep (j : J) : r.pull (col j ∘ fixed J) = p
  perm (x : J → S) (e : Equiv.Perm J) (i : J) :
    r.gap (x ∘ e,i) (x,e i) = 0
  diam (x : J → S) (i j : J) : r.gap (x,i) (x,j) ≤ d*p.gap (x i) (x j)
  jensen {I : Type} [Nonempty I] (f : I → J → S) (A : Menu I) :
    (∑ j, r.pull (fun i => (f i,j)) A) ≤ ∑ j, p.pull (fun i => f i j) A

namespace Average
variable {r : Tariff (Family J S)} {d : ℝ}

set_option maxHeartbeats 4000000 in
lemma first (p : Tariff S) : ∃ r, Average p J r 1 := by
  let e := fun a : Family J S => a.1 a.2
  refine ⟨p.pull e,?_⟩
  constructor
  · intro j
    rw [Tariff.pull_twice]
    exact p.pull_id
  · intro x f i
    rw [Tariff.pull_gap]
    exact p.gap_self _
  · intro x i j
    rw [Tariff.pull_gap,one_mul]
  intro I _ f A
  exact Finset.sum_le_sum fun j _ => by rw [Tariff.pull_twice];exact le_rfl

set_option maxHeartbeats 4000000 in
lemma constants (h : Average p J r d) (s : S) (i j : J) :
    r.gap (fixed J s,i) (fixed J s,j) = 0 := by
  have b := h.diam (fixed J s) i j
  simp only [fixed,p.gap_self,mul_zero] at b
  exact le_antisymm b (r.gap_pos ..)

set_option maxHeartbeats 4000000 in
lemma columns (h : Average p J r d) (x : J → S) (s : S) (l : J) :
    ∑ j, r.gap (x,j) (fixed J s,l) ≤ ∑ j, p.gap (x j) s := by
  have k := h.jensen (ports x (fixed J s)) (Menu.just (Tile.edge false true (Fin 2)))
  change (∑ j, (r.pull _).tile _) ≤ ∑ j, (p.pull _).tile _ at k
  simp only [Tariff.edge_width,Tariff.pull_gap,ports,← Finset.sum_mul] at k
  have t (j : J) : r.gap (x,j) (fixed J s,l) = r.gap (x,j) (fixed J s,j) :=
    Tariff.gap_eq (r.gap_self _) (h.constants ..)
  simp only [t]
  exact le_of_mul_le_mul_right k (Real.log_pos (by norm_num))
end Average

end
end Ledger
end

section
namespace Ledger.Average
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}
open Omit
variable [Fintype J] {r : Tariff (Family J S)} {d : ℝ}
  {z : Tariff (Fin n → Family J S)}
  (h : Average p J r d) (k : Fintype.card J = n+1)
  (a : Bary r (Fin n) z) (b : 2 ≤ n)

def drop (k : Fintype.card J = n+1) (x : Family J S) (i : Fin n) : Family J S :=
  (x.1,slot k x.2 i)

include h k a b

set_option maxHeartbeats 4000000 in
lemma shrink (x : J → S) (i j : J) :
    (z.pull (drop k)).gap (x,i) (x,j) ≤ (d/2) * p.gap (x i) (x j) := by
  let e := Equiv.swap i j
  have t := a.matched (drop k (x,i)) (drop k (x,j)) (reorder k i e)
  have l : e i = j := Equiv.swap_apply_left _ _
  have f (q : Fin n) : slot k j (reorder k i e q) = e (slot k i q) := by
    conv_lhs => arg 2;rw [← l]
    exact action k i e _
  simp only [drop,f] at t
  have u := (swaps k _ r (fun i => (x,i)) i j)
  rw [Tariff.pull_gap]
  have t' := t.trans u
  rw [r.gap_swap (x,j),Fintype.card_fin] at t'
  have l' := mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ n by exact_mod_cast b)
    (z.gap_pos (drop k (x,i)) (drop k (x,j)))
  linarith only [l'.trans (t'.trans (h.diam x i j))]

set_option maxHeartbeats 4000000 in
lemma permutation (x : J → S) (e : Equiv.Perm J) (j : J) :
    (z.pull (drop k)).gap (x ∘ e,j) (x,e j) = 0 := by
  let : NeZero n := ⟨by omega⟩
  rw [Tariff.pull_gap]
  apply a.together (reorder k j e)
  intro i
  simp only [drop,action]
  exact h.perm .. 

set_option maxHeartbeats 4000000 in
lemma preserve (j : J) : (z.pull (drop k)).pull (col j ∘ fixed J) = p := by
  let : NeZero n := ⟨by omega⟩
  rw [Tariff.pull_twice,← h.keep j,← a.keep,Tariff.pull_twice]
  apply Tariff.pull_eq
  intro s
  apply a.together (Equiv.refl _)
  intro i
  exact h.constants ..

end
end Ledger.Average
end

section
namespace Ledger.Average
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}
open Omit
variable [Fintype J] {r : Tariff (Family J S)} {d : ℝ}
  {z : Tariff (Fin n → Family J S)}
  (h : Average p J r d) (k : Fintype.card J = n+1)
  (a : Bary r (Fin n) z) (b : 2 ≤ n)

include h k a b in
set_option maxHeartbeats 4000000 in
lemma update : Average p J (z.pull (drop k)) (d/2) := by
  refine ⟨h.preserve k a b,h.permutation k a b,h.shrink k a b,?_⟩
  intro I _ f A
  let F (j : J) := r.pull (fun i => (f i,j)) A
  have v (j : J) : (n:ℝ) * ((z.pull (drop k)).pull (fun i => (f i,j))) A ≤
      ∑ i, F (slot k j i) := by
    rw [Tariff.pull_twice]
    have t := a.jensen (fun i => drop k (f i,j)) A
    rw [Fintype.card_fin] at t
    exact t
  have s := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => v j)
  rw [← Finset.mul_sum,Omit.total k F] at s
  have hn : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  exact (le_of_mul_le_mul_left s hn).trans (h.jensen f A)

def Makes (J : Type) [Fintype J] : Prop :=
  ∀ (S : Type) [Nonempty S] (p : Tariff S), ∃ r, Bary p J r

include k b in
set_option maxHeartbeats 4000000 in
lemma repeated [Nonempty J] [Nonempty S] (p : Tariff S) (ih : Makes (Fin n)) (m : ℕ) :
    ∃ r, Average p J r ((1/2)^m) := by
  induction m with
  | zero => rw [pow_zero];exact first p
  | succ m old =>
    obtain ⟨r,h⟩ := old
    obtain ⟨z,t⟩ := ih _ r
    rw [pow_succ,mul_one_div]
    exact ⟨_,h.update k t b⟩

set_option maxHeartbeats 4000000 in
lemma limited [Nonempty J] [Nonempty S] {r : ℕ → Tariff (Family J S)} {d : ℕ → ℝ}
    (v : ∀ m, Average p J (r m) (d m)) : Limited r atTop := by
  let s := Classical.arbitrary S
  let l := Classical.arbitrary J
  apply Limited.basepoint (fixed J s,l)
  rintro ⟨x,j⟩
  refine ⟨∑ i, p.gap (x i) s,Eventually.of_forall fun m => ?_⟩
  rw [(r m).gap_swap]
  exact (Finset.single_le_sum (f:=fun i => (r m).gap (x,i) (fixed J s,l))
    (fun _ _ => (r m).gap_pos ..) (Finset.mem_univ j)).trans ((v m).columns x s l)

end
end Ledger.Average
end

section
namespace Ledger.Bary
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}
variable [Fintype J] [Nonempty S]

omit [Nonempty S] in
set_option maxHeartbeats 4000000 in
lemma first (p : Tariff S) (k : Fintype.card J = 1) :
    ∃ r, Bary p J r := by
  let e := (Fintype.equivFinOfCardEq k).symm
  let f := fun x : J → S => x (e 0)
  refine ⟨p.pull f,?_,?_,?_⟩
  · rw [Tariff.pull_twice]
    exact p.pull_id
  · intro x d
    have t : e 0 = d (e 0) := e.symm.injective (Subsingleton.elim _ _)
    rw [Tariff.pull_gap]
    exact (congrArg (fun i => p.gap (x (e 0)) (x i)) t.symm).trans (p.gap_self _)
  intro I _ v A
  rw [← e.sum_comp (fun j => p.pull (fun i => v i j) A),Fin.sum_univ_one,k,Nat.cast_one,
    one_mul,Tariff.pull_twice]
  exact le_rfl

set_option maxHeartbeats 4000000 in
lemma second (p : Tariff S) (k : Fintype.card J = 2) :
    ∃ r, Bary p J r := by
  let e := (Fintype.equivFinOfCardEq k).symm
  let l := fun x : J → S => x (e 0)
  let b := fun x : J → S => x (e 1)
  obtain ⟨r,t,m⟩ := p.many_mids l b
  refine ⟨r.pull Sum.inr,?_,?_,?_⟩
  · rw [Tariff.pull_twice,← t]
    apply Tariff.pull_eq
    intro s
    exact (m (fixed J s)).unique (r.same_mid _)
  · intro x g
    rw [Tariff.pull_gap]
    apply (m x).unique
    have a := m (x ∘ g)
    let v := e.trans (g.trans e.symm)
    have h (i : Fin 2) : g (e i) = e (v i) := by simp [v]
    have d : v 0 ≠ v 1 := v.injective.ne (by decide)
    unfold l b at a ⊢
    simp only [Function.comp_apply,h] at a
    have z : v 0 = 0 ∧ v 1 = 1 ∨ v 0 = 1 ∧ v 1 = 0 := by omega
    rcases z with ⟨f,s⟩|⟨f,s⟩ <;> rw [f,s] at a
    · exact a
    exact a.reverse
  intro I _ v A
  rw [← e.sum_comp (fun j => p.pull (fun i => v i j) A),Fin.sum_univ_two,k,Nat.cast_ofNat]
  have h := Tariff.menu_mid A (fun i => m (v i))
  rw [Tariff.pull_twice]
  rw [← t]
  simp only [Tariff.pull_twice]
  exact (le_div_iff₀' (by norm_num : (0:ℝ)<2)).mp h

end
end Ledger.Bary
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}

namespace Average
variable [Fintype J] [Nonempty J]

set_option maxHeartbeats 4000000 in
lemma advance [Nonempty S] (p : Tariff S) (k : Fintype.card J = n+1)
    (b : 2 ≤ n) (ih : Makes (Fin n)) : ∃ q, Bary p J q := by
  choose r h using repeated k b p ih
  obtain ⟨F,_,g,q,u⟩ := (limited h).select
  let j := Classical.arbitrary J
  have e (x : J → S) (a l : J) : q.gap (x,a) (x,l) = 0 := by
    have t := tendsto_pow_atTop_nhds_zero_of_lt_one
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    have d := le_of_tendsto_of_tendsto (u.gap (x,a) (x,l))
      ((t.mono_left g).mul_const (p.gap (x a) (x l))) (Eventually.of_forall fun m => (h m).diam x a l)
    simpa only [zero_mul] using le_antisymm d (by simpa using q.gap_pos (x,a) (x,l))
  refine ⟨q.pull (col j),?_,?_,?_⟩
  · rw [Tariff.pull_twice]
    exact u.preserves (fun A => Eventually.of_forall fun m => by rw [(h m).keep])
  · intro x d
    rw [Tariff.pull_gap,q.gap_swap]
    have z : q.gap (x ∘ d,j) (x,d j) = 0 :=
      tendsto_nhds_unique_of_eventuallyEq (u.gap ..) tendsto_const_nhds
        (Eventually.of_forall fun m => (h m).perm ..)
    exact (Tariff.gap_eq (q.gap_self (x ∘ d,j)) (e x j (d j))).trans z
  intro I _ f A
  let v := fun (l : J) (i : I) => (f i,l)
  have t (l : J) := (u.pull (v l)) A
  have w := le_of_tendsto (tendsto_finsetSum Finset.univ (fun l _ => t l))
    (Eventually.of_forall fun m => (h m).jensen f A)
  have d (l : J) : q.pull (v l) = q.pull (v j) :=
    Tariff.pull_eq fun i => e (f i) l j
  simp only [d,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at w
  rw [Tariff.pull_twice]
  exact w

set_option maxHeartbeats 4000000 in
theorem all_sizes (n : ℕ) : ∀ (J : Type) [Fintype J] [Nonempty J],
    Fintype.card J = n → Makes J := by
  induction n with
  | zero =>
    intro J _ _ h
    exact (Fintype.card_pos.ne' h).elim
  | succ n ih =>
    intro J _ _ h S _ p
    by_cases a : n = 0
    · exact Bary.first p (by omega)
    by_cases b : n = 1
    · exact Bary.second p (by omega)
    let : NeZero n := ⟨a⟩
    exact advance p h (by omega) (ih (Fin n) (Fintype.card_fin _))
end Average

set_option maxHeartbeats 4000000 in
theorem Tariff.means [Nonempty S] (p : Tariff S) (J : Type) [Fintype J] [Nonempty J] :
    ∃ r, Bary p J r :=
  Average.all_sizes _ J rfl _ p

end
end Ledger
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {U : Pack I}
    {f g : I → S} {δ ε a b c : ℝ}

def Pack.rangeSet (W : Pack I) := W.B.finite_supp.toFinset
@[simp] lemma Pack.mem_rangeSet (W : Pack I) (i : I) : i ∈ W.rangeSet ↔ i ∈ W.B.supp :=
  Set.Finite.mem_toFinset _
def Pack.modulus (W : Pack I) : ℝ := W.rangeSet.card * log (Nat.card W.X)

set_option maxHeartbeats 4000000 in
lemma Pack.modulus_nn (W : Pack I) : 0 ≤ W.modulus :=
  mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (Nat.card_pos (α:=W.X))))

set_option maxHeartbeats 4000000 in
lemma Tariff.motion (p : Tariff S) (W : Pack I) (f g : I → S)
    (h : ∀ i ∈ W.rangeSet, p.gap (f i) (g i) ≤ δ) :
    (p.pull g).cost W ≤ (p.pull f).cost W + W.modulus*δ := by
  have e := p.move W (f:=f) (g:=g) (D:=W.rangeSet) (fun i u v => (v ((W.mem_rangeSet i).mpr u)).elim)
  apply e.trans
  apply add_le_add le_rfl
  have b := Finset.sum_le_sum h
  rw [Finset.sum_const,nsmul_eq_mul] at b
  apply (mul_le_mul_of_nonneg_right b (Real.log_nonneg
    (by exact_mod_cast (Nat.card_pos (α:=W.X)) : (1:ℝ) ≤ Nat.card W.X))).trans_eq
  unfold Pack.modulus
  ring

set_option maxHeartbeats 4000000 in
lemma Tariff.weighted_motion (p : Tariff S) (W : Pack I) (f g : I → S)
    (ha : 0 < a) (h : ∀ i ∈ W.rangeSet, a*p.gap (f i) (g i) ≤ δ) :
    a*(p.pull g).cost W ≤ a*(p.pull f).cost W + W.modulus*δ := by
  have e := p.motion W f g (δ:=δ/a) fun i hi => (le_div_iff₀' ha).mpr (h i hi)
  apply (mul_le_mul_of_nonneg_left e ha.le).trans_eq
  field_simp

set_option maxHeartbeats 4000000 in
lemma Tariff.constant [Nonempty I] (p : Tariff S) (s : S) (A : Menu I) :
    p.pull (fixed I s) A = 0 :=
  Tariff.zero_of_gap _ (Classical.arbitrary I) (fun i => by rw [Tariff.pull_gap];exact p.gap_self _) A

end
end Ledger
end

section
namespace Ledger.Bary
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {U : Pack I}
    {f g : I → S} {δ ε a b c : ℝ}

variable [Fintype J] [Nonempty J] {r : Tariff (J → S)} (h : Bary p J r)
include h

set_option maxHeartbeats 4000000 in
lemma upper [Nonempty I] (u : I → J → S) (A : Menu I)
    (e : ∀ j, p.pull (fun i => u i j) A ≤ a) : r.pull u A ≤ a := by
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<Fintype.card J)).mp
  apply (h.jensen u A).trans
  simpa [fixed] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => e j)

set_option maxHeartbeats 4000000 in
lemma stationary (s : S) (v : J → S) (e : ∀ j, p.gap (v j) s ≤ a) :
    r.gap v (fixed J s) ≤ a := by
  apply (mul_le_mul_iff_right₀ (by positivity : (0:ℝ)<Fintype.card J)).mp
  apply (h.pair ..).trans
  simpa [fixed] using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => e j)

set_option maxHeartbeats 4000000 in
lemma width (u : I → J → S) (A : Finset I) (ha : A.Nonempty) (D : Finset S)
    (e : ∀ i ∈ A, ∀ j, u i j ∈ D) :
    (r.pull u).width A ≤ p.width D := by
  let := ha.to_subtype
  let v := fun i : ↥A => u i.val
  let T := Menu.just (Tile.diag (id : ↥A → ↥A) (Fin 2))
  have l : 0 < log 2 := Real.log_pos (by norm_num)
  rw [Tariff.width,div_le_iff₀ l,Tariff.pull_tile,Tile.diag_send]
  have k : ∀ j, p.pull (fun i => v i j) T ≤ p.width D * log 2 := by
    intro j
    let w := fun i : ↥A => v i j
    have a : Finset.univ.image w ⊆ D := by
      intro s hs
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
      exact e _ i.property _
    change (p.pull w).tile _ ≤ _
    rw [p.pull_tile,Tile.diag_send,Function.comp_id,p.diag_image,Nat.card_fin,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_right (p.width_mono (Finset.univ_nonempty.image _) a) l.le
  have b := h.upper v T k
  change (r.pull v).tile _ ≤ _ at b
  rw [r.pull_tile,Tile.diag_send,Function.comp_id] at b
  exact b

end
end Ledger.Bary
end

section
namespace Ledger
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {S I J R : Type} {p : Tariff S} {q : Tariff R} {n m : ℕ}
variable [Fintype J]

set_option maxHeartbeats 4000000 in
theorem overlap (x y : J → R) : ∃ e : Equiv.Perm J, ∀ i j,
    x i ≠ y (e i) → x j ≠ y (e j) → x i ≠ y (e j) := by
  let M (e : Equiv.Perm J) := Finset.univ.filter fun i => x i = y (e i)
  obtain ⟨e,_,h⟩ := Finset.exists_max_image Finset.univ (fun e => (M e).card)
    Finset.univ_nonempty
  refine ⟨e,fun i j m n t => ?_⟩
  let d := (Equiv.swap i j).trans e
  have k : M e ⊆ M d := by
    intro l hl
    have a := (Finset.mem_filter.mp hl).2
    have b : l ≠ i := fun b => m (b ▸ a)
    have c : l ≠ j := fun c => n (c ▸ a)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simpa only
      [d,Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne b c] using a⟩
  have a : i ∈ M d := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp [d,t]⟩
  exact m (Finset.mem_filter.mp ((Finset.eq_of_subset_of_card_le k (h d (Finset.mem_univ d))).ge a)).2

set_option maxHeartbeats 4000000 in
theorem dual_match {r : Tariff (J → S)} (h : Bary p J r)
    (f : R → S) (x y : J → R) (o : S) :
    ∃ φ : R → ℝ, (∀ z, |φ z| = p.gap (f z) o) ∧
      Fintype.card J * r.gap (f ∘ x) (f ∘ y) ≤ ∑ i, φ (x i) - ∑ i, φ (y i) := by
  obtain ⟨e,u⟩ := overlap x y
  let T (z : R) := ∃ i, z = x i ∧ x i ≠ y (e i)
  let φ (z : R) := if T z then p.gap (f z) o else -p.gap (f z) o
  refine ⟨φ,fun z => ?_,(h.matched _ _ e).trans ?_⟩
  · simp only [φ]
    split <;> simp [abs_of_nonneg (p.gap_pos _ _)]
  rw [← Equiv.sum_comp e (fun i => φ (y i)),← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Function.comp_apply]
  by_cases g : x i = y (e i)
  · simp [g]
  have l : T (x i) := ⟨i,rfl,g⟩
  have m : ¬T (y (e i)) := by
    rintro ⟨j,h',n⟩
    exact u j i n g h'.symm
  simpa only [φ,l,m,↓reduceIte,sub_neg_eq_add,p.gap_swap o _] using
    p.gap_triangle (f (x i)) o (f (y (e i)))

end
end Ledger
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {G : Type} [AddCommGroup G] {v : G} {f : G → ℝ}

set_option maxHeartbeats 4000000 in
lemma walk (h : ∀ x, |f (x+v)-f x| ≤ B) (x : G) (n : ℕ) :
    |f (x+n • v)-f x| ≤ n*B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,← add_assoc,Nat.cast_succ,add_mul,one_mul,add_comm _ B]
    exact (abs_sub_le _ (f (x+n • v)) _).trans (add_le_add (h _) ih)

set_option maxHeartbeats 4000000 in
lemma walk_int (h : ∀ x, |f (x+v)-f x| ≤ B) (x : G) (t : ℤ) :
    |f (x+t • v)-f x| ≤ |(t:ℝ)| * B := by
  rcases le_total 0 t with ht|ht
  · lift t to ℕ using ht
    simpa using walk h x t
  have e := walk h (x+t • v) (-t).toNat
  rw [← natCast_zsmul,Int.toNat_of_nonneg (neg_nonneg.mpr ht),neg_smul,add_neg_cancel_right,abs_sub_comm] at e
  rw [abs_of_nonpos (by exact_mod_cast ht : (t:ℝ) ≤ 0)]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (neg_nonneg.mpr ht),Int.cast_neg] at e
  exact e

set_option maxHeartbeats 4000000 in
lemma series (f : ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, (f (i.val+1) - f i.val)) = f n - f 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (i+1) - f i),Finset.sum_range_sub]

set_option maxHeartbeats 4000000 in
lemma long_step (h : ∀ x, |(f (x+v+v)-f (x+v)) - (f (x+v)-f x)| ≤ B)
    (hb : 0 ≤ B) (x : G) (n : ℕ) :
    |n*(f (x+v) - f x) - (f (x+n • v)-f x)| ≤ n*(n*B) := by
  let u (n : ℕ) := f (x+n • v)
  have t : (∑ i : Fin n, (f (x+v)-f x - (u (i.val+1)-u i.val))) =
      n*(f (x+v)-f x) - (f (x+n • v)-f x) := by
    rw [Finset.sum_sub_distrib,series]
    simp [u,mul_sub]
  rw [← t]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have g (i : Fin n) : |f (x+v)-f x - (u (i.val+1)-u i.val)| ≤ n*B := by
    unfold u
    rw [succ_nsmul,← add_assoc,abs_sub_comm]
    exact (walk (f:=fun y => f (y+v)-f y) h x i.val).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast i.isLt.le) hb)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => g i)

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

abbrev Grid := ℤ × ℤ
abbrev Box (r : ℕ) := Fin r × Fin r
def atGrid {r : ℕ} (b : Box r) : Grid := (b.1.val,b.2.val)
def size (v : Grid) : ℝ := |(v.1:ℝ)| + |(v.2:ℝ)|
def sweep (r : ℕ) (f : Grid → ℝ) (x : Grid) := ∑ b : Box r, f (x+atGrid b)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}

set_option maxHeartbeats 4000000 in
lemma size_nn (v : Grid) : 0 ≤ size v := add_nonneg (abs_nonneg _) (abs_nonneg _)

set_option maxHeartbeats 4000000 in
lemma row (h : ∀ x, |f x| ≤ B) (x v : Grid) (r : ℕ) :
    |∑ i : Fin r, (f (x+v+i.val • v) - f (x+i.val • v))| ≤ 2*B := by
  have e (n : ℕ) : x+v+n • v = x+(n+1) • v := by rw [succ_nsmul',add_assoc]
  simp only [e]
  rw [series (fun n => f (x+n • v)),two_mul]
  exact (abs_sub ..).trans (add_le_add (h _) (h _))

set_option maxHeartbeats 4000000 in
lemma east (h : ∀ x, |f x| ≤ B) (r : ℕ) (x : Grid) :
    |sweep r f (x+(1,0)) - sweep r f x| ≤ r*(2*B) := by
  simp only [sweep,← Finset.sum_sub_distrib,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have g (j : Fin r) := row h (x + (0,(j.val:ℤ))) (1,0) r
  have e (j i : Fin r) : x+(0,(j.val:ℤ))+(1,0)+i.val • ((1,0):Grid) =
      x+(1,0)+atGrid (i,j) := by ext <;> simp [atGrid]
  have u (j i : Fin r) : x+(0,(j.val:ℤ))+i.val • ((1,0):Grid) = x+atGrid (i,j) :=
    by ext <;> simp [atGrid]
  simp only [e,u] at g
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun j _ => g j)

set_option maxHeartbeats 4000000 in
lemma north (h : ∀ x, |f x| ≤ B) (r : ℕ) (x : Grid) :
    |sweep r f (x+(0,1)) - sweep r f x| ≤ r*(2*B) := by
  simp only [sweep,← Finset.sum_sub_distrib,Fintype.sum_prod_type]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have g (i : Fin r) := row h (x + ((i.val:ℤ),0)) (0,1) r
  have e (i j : Fin r) : x+((i.val:ℤ),0)+(0,1)+j.val • ((0,1):Grid) =
      x+(0,1)+atGrid (i,j) := by ext <;> simp [atGrid]
  have u (i j : Fin r) : x+((i.val:ℤ),0)+j.val • ((0,1):Grid) = x+atGrid (i,j) :=
    by ext <;> simp [atGrid]
  simp only [e,u] at g
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _ => g i)

set_option maxHeartbeats 4000000 in
lemma first (h : ∀ x, |f x| ≤ B) (r : ℕ) (x v : Grid) :
    |sweep r f (x+v)-sweep r f x| ≤ size v*(r*(2*B)) := by
  let z := x + v.2 • ((0,1):Grid)
  have e : x+v = z+v.1 • ((1,0):Grid) := by ext <;> simp [z]
  rw [e,size,add_mul]
  exact (abs_sub_le _ (sweep r f z) _).trans
    (add_le_add (walk_int (east h r) z _) (walk_int (north h r) x _))

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}

set_option maxHeartbeats 4000000 in
lemma diff (r : ℕ) (f : Grid → ℝ) (x v : Grid) :
    sweep r f (x+v) - sweep r f x = sweep r (fun y => f (y+v)-f y) x := by
  simp only [sweep,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [add_right_comm x v]

set_option maxHeartbeats 4000000 in
lemma second (h : ∀ y, |f y| ≤ B) (r : ℕ) (v x : Grid) :
    |(sweep r (sweep r f) (x+v+v) - sweep r (sweep r f) (x+v)) -
       (sweep r (sweep r f) (x+v) - sweep r (sweep r f) x)| ≤
        size v * (r * (2 * (size v * (r * (2*B))))) := by
  rw [diff _ _ (x+v) v,diff _ (sweep r f) x v]
  exact first (fun y => first h r y v) _ _ _

abbrev Toss (m r : ℕ) := Fin m × Box r × Box r
def noise (t : Toss m r) := atGrid t.2.1 + atGrid t.2.2
def move (x v : Grid) (t : Toss m r) := x + v + noise t
def jump (x v : Grid) (t : Toss m r) :=
  if t.1.val = 0 then x + m • v + noise t else x + noise t

set_option maxHeartbeats 4000000 in
lemma card (m r : ℕ) : Fintype.card (Toss m r) = m * (r*r*(r*r)) := by
  simp [Toss,Box]

set_option maxHeartbeats 4000000 in
lemma move_sum (m r : ℕ) (f : Grid → ℝ) (x v : Grid) :
    (∑ i : Toss m r, f (move x v i)) = m * sweep r (sweep r f) (x+v) := by
  rw [Fintype.sum_prod_type]
  simp only [move,noise,sweep,Fintype.sum_prod_type,add_assoc,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

set_option maxHeartbeats 4000000 in
lemma jump_sum (r : ℕ) (f : Grid → ℝ) (x v : Grid) (hm : 0 < m) :
    (∑ i : Toss m r, f (jump x v i)) = sweep r (sweep r f) (x + m • v)
      + (m-1:ℝ)*sweep r (sweep r f) x := by
  obtain _|m := m
  · omega
  rw [Fintype.sum_prod_type,Fin.sum_univ_succ]
  simp [jump,noise,sweep,Fintype.sum_prod_type,add_assoc]

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}
variable {S I : Type} {p : Tariff S} {g : Grid → S}
    {q : Tariff (Toss m (r*m) → S)}
    (h : Bary p (Toss m (r*m)) q) (hr : 0 < r) (hm : 0 < m)

def blurred (m r : ℕ) (g : Grid → S) (x : Grid) (t : Toss m (r*m)) := g (x + noise t)
def trial (m r : ℕ) (g : Grid → S) (x v : Grid) := g ∘ (jump (m:=m) (r:=r*m) x v)

set_option maxHeartbeats 4000000 in
lemma discrepancy (l : ∀ y, |f y| ≤ B) (hb : 0 ≤ B) (hm : 0 < m) (r : ℕ) (x v : Grid) :
    (∑ i : Toss m r, f (move x v i)) - ∑ i : Toss m r, f (jump x v i) ≤
      m*(m*(size v * (r * (2 * (size v * (r * (2*B))))))) := by
  have b := size_nn v
  have a := long_step (second l r v) (by positivity) x m
  rw [move_sum,jump_sum _ _ _ _ hm]
  linarith only [(abs_le.mp a).2]

include h hr hm in
set_option maxHeartbeats 4000000 in
lemma couple (o : S) (x v : Grid) (hb : 0 ≤ B)
    (l : ∀ i : Toss m (r*m), p.gap (g (move x v i)) o ≤ B)
    (t : ∀ i : Toss m (r*m), p.gap (g (jump x v i)) o ≤ B) :
    m * q.gap (blurred m r g (x+v)) (trial m r g x v) ≤ 4*(size v)^2*B/r^2 := by
  obtain ⟨φ,hφ,e⟩ := dual_match h g (move x v) (jump x v) o
  let F := fun z => if |φ z| ≤ B then φ z else 0
  have hf (z : Grid) : |F z| ≤ B := by
    unfold F
    split
    · assumption
    simpa using hb
  have a (i : Toss m (r*m)) : φ (move x v i) = F (move x v i) :=
    by simp [F,hφ,l i]
  have b (i : Toss m (r*m)) : φ (jump x v i) = F (jump x v i) :=
    by simp [F,hφ,t i]
  simp only [a,b] at e
  have k := e.trans (discrepancy hf hb hm (r*m) x v)
  rw [card] at k
  push_cast at k
  apply (le_div_iff₀ (by positivity : 0 < (r:ℝ)^2)).mpr
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (m:ℝ)^4*r^2)).mp
  change _ * ((m:ℝ) * q.gap (g ∘ move x v) (g ∘ jump x v) * r^2) ≤ _
  linarith only [k]

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}
variable {S I : Type} {p : Tariff S} {g : Grid → S}
    {q : Tariff (Toss m (r*m) → S)}
    (h : Bary p (Toss m (r*m)) q) (hr : 0 < r) (hm : 0 < m)

set_option maxHeartbeats 4000000 in
lemma trial_bound [Nonempty I] (x : Grid) (v : I → Grid) (A : Menu I)
    (l : ∀ t : Toss m (r*m), p.pull (fun i => g (x + m • v i + noise t)) A ≤ C)
    (hh : Bary p (Toss m (r*m)) q) (hr : 0 < r) (hm : 0 < m) :
    m * q.pull (trial m r g x ∘ v) A ≤ C := by
  have a := hh.jensen (trial m r g x ∘ v) A
  have b : ∀ t : Toss m (r*m), p.pull (fun i => trial m r g x (v i) t) A ≤
      if t.1.val = 0 then C else 0 := by
    intro t
    split
    · rename_i e
      simpa only [trial,Function.comp_apply,jump,e,ite_true] using l t
    · rename_i e
      simp only [trial,Function.comp_apply,jump,e,ite_false]
      exact (p.constant (g (x + noise t)) A).le
  have k := a.trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => b i)
  rw [card,Fintype.sum_prod_type] at k
  obtain _|m := m
  · omega
  rw [Fin.sum_univ_succ] at k
  simp [Box] at k
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < ((r:ℝ)*(m+1))^4)).mp
  simp only [Nat.cast_add,Nat.cast_one,Tariff.pull_at]
  linarith only [k]

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}
variable {S I : Type} {p : Tariff S} {g : Grid → S}
    {q : Tariff (Toss m (r*m) → S)}
    (h : Bary p (Toss m (r*m)) q) (hr : 0 < r) (hm : 0 < m)
variable {M : ℝ}

include h hr hm in
set_option maxHeartbeats 4000000 in
theorem transfer [Nonempty I] (o : S) (x : Grid) (v : I → Grid) (A : Pack I)
    (d : ∀ i ∈ A.rangeSet, size (v i) ≤ M)
    (e : ∀ t : Toss m (r*m), (p.pull (fun i => g (x + m • v i + noise t))).cost A ≤ C)
    (hb : 0 ≤ B) (l : ∀ i ∈ A.rangeSet, ∀ j : Toss m (r*m), p.gap (g (move x (v i) j)) o ≤ B)
    (t : ∀ i ∈ A.rangeSet, ∀ j : Toss m (r*m), p.gap (g (jump x (v i) j)) o ≤ B) :
    m * (q.pull (fun i => blurred m r g (x + v i))).cost A ≤ C + A.modulus*(4*M^2*B/r^2) := by
  have a : (m:ℝ) * (q.pull (trial m r g x ∘ v)).cost A ≤ C :=
    trial_bound x v (Menu.just (Tile.make A)) e h hr hm
  refine le_trans (q.weighted_motion A (trial m r g x ∘ v) _
    (by positivity : 0 < (m:ℝ)) ?_) (add_le_add a le_rfl)
  intro i hi
  rw [q.gap_swap]
  apply (couple h hr hm o x (v i) hb (l i hi) (t i hi)).trans
  have := size_nn (v i)
  gcongr
  exact d i hi

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}
variable {S I : Type} {p : Tariff S} {g : Grid → S}
    {q : Tariff (Toss m (r*m) → S)}
    (h : Bary p (Toss m (r*m)) q) (hr : 0 < r) (hm : 0 < m)

set_option maxHeartbeats 4000000 in
lemma inject_atGrid : Function.Injective (atGrid (r:=n)) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ h
  simpa [atGrid,Fin.ext_iff] using h

def place (n : ℕ) (t : Toss m r) (x : Box n) : Box ((n+r)+r) :=
  (⟨x.1.val+t.2.1.1.val+t.2.2.1.val,by omega⟩,⟨x.2.val+t.2.1.2.val+t.2.2.2.val,by omega⟩)

set_option maxHeartbeats 4000000 in
lemma place_grid (t : Toss m r) (x : Box n) : atGrid (place n t x) = atGrid x + noise t := by
  ext <;> simp [atGrid,place,noise,add_assoc]

set_option maxHeartbeats 4000000 in
lemma translate_sum (t : Toss m r) (n : ℕ) (f : Grid → ℝ) (e : ∀ x, 0 ≤ f x) :
    (∑ i : Box n, f (atGrid i + noise t)) ≤ ∑ i : Box (n+r+r), f (atGrid i) := by
  have k : Function.Injective (place n t) := by
    intro i j h
    apply inject_atGrid
    exact add_right_cancel (show atGrid i + noise t = atGrid j + noise t by
      rw [← place_grid,← place_grid,h])
  rw [show (∑ i : Box n, f (atGrid i + noise t)) =
      ∑ i ∈ Finset.univ.image (place n t), f (atGrid i) by
    rw [Finset.sum_image k.injOn]
    simp only [place_grid]]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => e _)

include h hm hr in
set_option maxHeartbeats 4000000 in
theorem average [Nonempty I] (n : ℕ) (v : I → Grid) (A : Pack I) (f : Grid → S) :
    (∑ i : Box n, (q.pull (fun a => blurred m r f (atGrid i+v a))).cost A) ≤
      ∑ i : Box (n+r*m+r*m), (p.pull (fun a => f (atGrid i+v a))).cost A := by
  let w := fun x => (p.pull (fun a => f (x+v a))).cost A
  have e (i : Box n) :
      (Fintype.card (Toss m (r*m)):ℝ) * (q.pull (fun a => blurred m r f (atGrid i+v a))).cost A ≤
      ∑ j : Toss m (r*m), w (atGrid i + noise j) := by
    have d := h.jensen (fun a => blurred m r f (atGrid i+v a)) (Menu.just (Tile.make A))
    refine d.trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    simp only [blurred,add_right_comm (atGrid i) (v _),w,Tariff.cost,Tariff.tile]
  apply (mul_le_mul_iff_right₀ (by rw [card]; positivity :
    0 < (Fintype.card (Toss m (r*m)):ℝ))).mp
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => e i)).trans
  rw [Finset.sum_comm]
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] using
    Finset.sum_le_sum (s:=Finset.univ) fun j _ =>
      translate_sum (j : Toss m (r*m)) n w (fun x => Tariff.cost_pos _ _)

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}

set_option maxHeartbeats 4000000 in
lemma size_add (u v : Grid) : size (u+v) ≤ size u + size v := by
  simp only [size,Prod.fst_add,Prod.snd_add,Int.cast_add]
  linarith only [abs_add_le (u.1:ℝ) v.1,abs_add_le (u.2:ℝ) v.2]

set_option maxHeartbeats 4000000 in
lemma size_smul (n : ℕ) (v : Grid) : size (n • v) = n * size v := by
  simp [size,abs_mul,mul_add]

set_option maxHeartbeats 4000000 in
lemma size_index (i : Box n) : size (atGrid i) ≤ 2 * n := by
  simp only [size,atGrid,Int.cast_natCast,Nat.abs_cast]
  have a : (i.1.val : ℝ) < n := by exact_mod_cast i.1.isLt
  have b : (i.2.val : ℝ) < n := by exact_mod_cast i.2.isLt
  linarith

set_option maxHeartbeats 4000000 in
lemma size_noise (i : Toss m r) : size (noise i) ≤ 4 * r := by
  apply (size_add _ _).trans
  linarith only [size_index i.2.1,size_index i.2.2]

set_option maxHeartbeats 4000000 in
lemma covers (C : ℝ) : ∃ K : Finset Grid, ∀ x, x ∈ K ↔ size x ≤ C := by
  obtain ⟨a,ha⟩ := exists_int_gt C
  let D := Finset.Icc (-a) a
  refine ⟨(D ×ˢ D).filter fun t => size t ≤ C,fun x => Finset.mem_filter.trans ?_⟩
  refine and_iff_right_of_imp ?_
  intro h
  apply Finset.mem_product.mpr
  have b (z : ℤ) (e : |(z:ℝ)| ≤ C) : z ∈ D := by
    apply Finset.mem_Icc.mpr
    exact_mod_cast abs_le.mp (e.trans ha.le)
  unfold size at h
  exact ⟨b _ (le_trans (le_add_of_nonneg_right (abs_nonneg _)) h),
    b _ (le_trans (le_add_of_nonneg_left (abs_nonneg _)) h)⟩

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Type} {p : Tariff S} {g : Grid → S} {F : Grid →+ E} {K : Finset Grid}

set_option maxHeartbeats 4000000 in
lemma potential (k : K.Nonempty) (hb : 0 ≤ B)
    (bound : ∀ y ∈ K, ∀ z ∈ K, dist (F y) (F z) ≤ p.gap (g y) (g z) + B)
    (u v : Grid) :
    ∃ e : Grid → ℝ, (∀ y, |e y| ≤ B) ∧ ∀ x : Grid, x+u ∈ K → x+v ∈ K →
      dist (F u) (F v) - p.gap (g (x+u)) (g (x+v)) ≤ e (x+v) - e (x+u) := by
  obtain ⟨l,hl,hv⟩ := exists_dual_vector'' ℝ (F u - F v)
  let a := fun (x y : Grid) => l (F y) - p.gap (g y) (g x)
  let b := fun x => K.sup' k (a x)
  let e := fun x => if x ∈ K then b x - l (F x) else 0
  refine ⟨e,?_,?_⟩
  · intro x
    by_cases m : x ∈ K
    · simp only [e,ite_eq_left m]
      apply abs_le.mpr
      constructor
      · have d : a x x ≤ b x := Finset.le_sup' (a x) m
        simp only [a,p.gap_self] at d
        linarith
      rw [sub_le_iff_le_add]
      apply Finset.sup'_le
      intro y hy
      have d := l.le_opNorm (F y - F x)
      rw [Real.norm_eq_abs,map_sub] at d
      have j := ((le_abs_self _).trans d).trans
        (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
      rw [one_mul,← dist_eq_norm] at j
      unfold a
      linarith only [j,bound y hy x m]
    simpa [e,m] using hb
  intro x hx hy
  have d : b (x+u) ≤ b (x+v) + p.gap (g (x+u)) (g (x+v)) := by
    apply Finset.sup'_le
    intro y h
    have c : a (x+v) y ≤ b (x+v) := Finset.le_sup' (a (x+v)) h
    unfold a at c ⊢
    linarith only [c,p.gap_triangle (g y) (g (x+u)) (g (x+v))]
  change l (F u - F v) = ‖F u - F v‖ at hv
  simp only [e,ite_eq_left hx,ite_eq_left hy,dist_eq_norm,← hv,map_sub,map_add]
  linarith only [d]

end
end Ledger.Smooth
end

section
namespace Ledger.Smooth
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {n m r j : ℕ} {B C : ℝ}
variable {f : Grid → ℝ} {x v : Grid}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Type} {p : Tariff S} {g : Grid → S} {F : Grid →+ E} {K : Finset Grid}

set_option maxHeartbeats 4000000 in
lemma drift (k : K.Nonempty) (hb : 0 ≤ B)
    (bound : ∀ y ∈ K, ∀ z ∈ K, dist (F y) (F z) ≤ p.gap (g y) (g z) + B)
    (u v : Grid) (n : ℕ)
    (a : ∀ i : Box n, atGrid i + u ∈ K) (b : ∀ i : Box n, atGrid i + v ∈ K) :
    (∑ i : Box n, (dist (F u) (F v) - p.gap (g (atGrid i+u)) (g (atGrid i+v)))) ≤
       size (v-u) * (n * (2*B)) := by
  obtain ⟨e,m,d⟩ := potential k hb bound u v
  have w := (abs_le.mp (first m n u (v-u))).2
  rw [show u + (v-u) = v by abel] at w
  apply le_trans (Finset.sum_le_sum (s:=Finset.univ) fun i _ => d _ (a i) (b i))
  rw [Finset.sum_sub_distrib]
  simpa only [sweep,add_comm u,add_comm v] using w

end
end Ledger.Smooth
end

section
namespace Ledger.Least
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] {p q : Tariff E} {T : Pack E} {t : ℝ}

set_option maxHeartbeats 4000000 in
theorem finite_tests (h : Least p) (T : Pack E) (ht : 0 < t) :
    ∃ (D : Finset (Pack E)) (L : Finset (E × E)) (δ : ℝ), 0 < δ ∧
      ∀ q : Tariff E, (∀ A ∈ D, q.cost A ≤ p.cost A + δ) →
        (∀ a ∈ L, |q.gap a.1 a.2 - dist a.1 a.2| ≤ δ) → p.cost T ≤ q.cost T + t := by
  by_contra! no
  let J := OrderDual {x : ℝ // 0 < x}
  let : Nonempty J := ⟨⟨1,one_pos⟩⟩
  let I := Finset (Pack E) × Finset (E × E) × J
  choose q u v w using fun i : I => no i.1 i.2.1 i.2.2.val i.2.2.property
  have gap (a b : E) (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ i in atTop, |(q i).gap a b - dist a b| ≤ ε := by
    filter_upwards [eventually_ge_atTop ((∅,{(a,b)},⟨ε,he⟩) : I)] with i hi
    exact (v i (a,b) (hi.2.1 (Finset.mem_singleton_self _))).trans hi.2.2
  have k : Limited q atTop := by
    intro a b
    refine ⟨dist a b + 1,?_⟩
    filter_upwards [gap a b 1 one_pos] with i hi
    linarith only [(abs_le.mp hi).2]
  obtain ⟨G,_,g,r,l⟩ := k.select
  have m : Isometric r := by
    intro a b
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    refine le_antisymm (le_of_forall_pos_le_add ?_) (abs_nonneg _)
    intro ε he
    rw [zero_add]
    exact le_of_tendsto ((l.gap a b).sub_const _).abs ((gap a b ε he).filter_mono g)
  have b (A : Pack E) : r.cost A ≤ p.cost A := by
    apply le_of_forall_pos_le_add
    intro ε he
    apply le_of_tendsto (l.cost A)
    filter_upwards [(eventually_ge_atTop (({A},∅,⟨ε,he⟩) : I)).filter_mono g] with i hi
    exact (u i A (hi.1 (Finset.mem_singleton_self _))).trans (add_le_add le_rfl hi.2.2)
  have e : p = r := by
    apply h.low r m
    intro A
    apply r.upper
    intro x hx
    have z := b x.read
    rw [Tariff.cost,Tariff.cost,Tile.make_read] at z
    exact z.trans (p.given (Menu.Gives.of_mem hx))
  have c : r.cost T + t ≤ p.cost T := le_of_tendsto ((l.cost T).add_const _)
    (Eventually.of_forall fun i => (w i).le)
  rw [← e] at c
  linarith

end
end Ledger.Least
end

section
namespace Ledger.Least
noncomputable section
open Classical
open Real (log exp)

open Filter Topology
variable {E : Type} [NormedAddCommGroup E] {p q : Tariff E} {T : Pack E} {t : ℝ}

set_option maxHeartbeats 4000000 in
theorem deficits (h : Least p) (T : Pack E) (ht : 0 < t) :
    ∃ (D : Finset (Pack E)) (L : Finset (E × E)) (δ A : ℝ), 0 < δ ∧ 0 ≤ A ∧
      ∀ q : Tariff E, (∀ U ∈ D, q.cost U ≤ p.cost U + δ) →
        p.cost T ≤ q.cost T + t + A * ∑ a ∈ L, (dist a.1 a.2 - q.gap a.1 a.2) := by
  obtain ⟨D,L,b,hb,u⟩ := h.finite_tests T (half_pos ht)
  let A := p.cost T / b
  have ha : 0 ≤ A := div_nonneg (p.cost_pos T) hb.le
  let η := min b (t/2 / (A * L.card + 1))
  have e : 0 < η := by unfold η; positivity
  have eb : η ≤ b := min_le_left _ _
  have k : A * (L.card * η) ≤ t/2 := by
    have k := (le_div_iff₀ (by positivity : 0 < A * L.card + 1)).mp
      (min_le_right b (t/2 / (A * L.card + 1)))
    change η * _ ≤ _ at k
    linarith
  let edge := fun a : E × E => (Tile.edge a.1 a.2 (Fin 2)).read
  have r : 0 < log 2 := Real.log_pos (by norm_num)
  refine ⟨D ∪ L.image edge,L,min b (η * log 2),A,by positivity,ha,?_⟩
  intro q H
  have w (a : E × E) (hL : a ∈ L) : 0 ≤ dist a.1 a.2 - q.gap a.1 a.2 + η := by
    have z := (H (edge a) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hL))).trans
      (add_le_add le_rfl (min_le_right _ _))
    simp only [edge,Tariff.cost,Tile.make_read,Tariff.edge_width,h.metric _ _] at z
    rw [← add_mul] at z
    linarith only [(mul_le_mul_iff_left₀ r).mp z]
  let c := fun a : E × E => dist a.1 a.2 - q.gap a.1 a.2 + η
  suffices g : p.cost T ≤ q.cost T + t/2 + A * ∑ a ∈ L, c a by
    simp only [c,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at g
    linarith only [g,k]
  by_cases m : ∀ a ∈ L, |q.gap a.1 a.2 - dist a.1 a.2| ≤ b
  · exact (u q (fun U hU => (H U (Finset.mem_union_left _ hU)).trans
      (add_le_add le_rfl (min_le_left _ _))) m).trans
        (le_add_of_nonneg_right (mul_nonneg ha (Finset.sum_nonneg w)))
  push Not at m
  obtain ⟨a,hl,hg⟩ := m
  have y : b ≤ c a := by
    unfold c
    rcases lt_abs.mp hg with y|y <;> linarith only [y,e,w a hl,eb]
  have z := mul_le_mul_of_nonneg_left (y.trans (Finset.single_le_sum (f:=c) w hl)) ha
  rw [show A*b = p.cost T from div_mul_cancel₀ _ hb.ne'] at z
  linarith only [z,q.cost_pos T,ht]

end
end Ledger.Least
end
