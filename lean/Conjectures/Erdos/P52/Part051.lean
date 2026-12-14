import Mathlib
import Conjectures.Erdos.P52.Part031
import Conjectures.Erdos.P52.Part049
import Conjectures.Erdos.P52.Part050

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace CornerBound
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open FourSites Placement SymbolCost SeparationCost

variable {J I D B V : Type} [Fintype J] [Fintype I] [Fintype D] [Fintype B] [Fintype V]
    {t W a b : ℝ} {g : ℝ} {S : Finset Plane} {p e : ℕ} [Fact p.Prime]

abbrev Box (J I D B V : Type) := (J → D) × (I × (J → D)) × (J → B) × (J → V)

def corners (t : ℝ) (J I D B V : Type) : Board Plane (Box J I D B V) :=
  quad (L t) (M t) (L 0) (M 0) _ _ _ _

def pack {K : Type} (Q : (J → D × B) → I × (J → D × V) → K)
    (z : Box J I D B V) : K :=
  Q (pair z.1 z.2.2.1) (z.2.1.1,pair z.2.1.2 z.2.2.2)

set_option maxHeartbeats 4000000 in
lemma axis (ht : 0 ≤ t) : dist (M 0) (M (2*t)) = 2*t := by
  rw [M,M,vert,zero_sub,abs_neg,abs_of_nonneg (by positivity)]

set_option maxHeartbeats 4000000 in
lemma walk :
    Walk (pads g t) 3
      (quad A (M 0) A (M 0) (J → D) (I × (J → D)) (J → B) (J → V))
      (quad (M (2*t)) (M (2*t)) (M 0) (M 0) _ _ _ _)
      (corners t J I D B V) := by
  have h1 : center A (M (2*t)) = L t := by unfold center A M L pt; module
  have h2 : center (M 0) (M (2*t)) = M t := by unfold center M pt; module
  have h3 : center A (M 0) = L 0 := by unfold center A M L pt; module
  have h : (Board.atom (M 0) (J → V)).supp ⊆ pads g t :=
    (Board.supp_atom ..).trans (Set.singleton_subset_iff.mpr mflat)
  have w := (((Walk.fixed h).push (I:=J → B) apad mflat (h3.symm ▸ lflat)).push (I:=I × (J → D)) mflat mtop (h2.symm ▸ mpad)).push (I:=J → D) apad mtop (h1.symm ▸ lpad)
  rw [h1,h2,h3] at w
  exact w

variable {Q : (J → D × B) → I × (J → D × V) → ZMod p}

set_option maxHeartbeats 4000000 in
lemma on_row (h : Bound a Q) :
    Fits p W e S (quad A (M 0) A (M 0) _ _ _ _) (pack Q) (2*a) := by
  rw [← AM₀]
  refine WireBudget.matrix
    (f:=fun z : Box J I D B V => pair z.1 z.2.2.1)
    (g:=fun z : Box J I D B V => (z.2.1.1,pair z.2.1.2 z.2.2.2)) ?_ ?_ h
  · intro x y e
    exact congrArg₂ pair (e.1 rfl) (e.2.2.1 rfl)
  · intro x y e
    dsimp only
    rw [e.2.1 rfl,e.2.2.2 rfl]

set_option maxHeartbeats 4000000 in
lemma on_col (ht : 0 ≤ t) (h : Bound b (upright Q)) :
    Fits p W e {M 0,M (2*t)} (quad (M (2*t)) (M (2*t)) (M 0) (M 0) _ _ _ _) (pack Q) (2*t*b) := by
  rw [← show dist (M 0) (M (2*t)) * b = 2*t*b by rw [axis ht]]
  refine WireBudget.matrix
    (f:=fun z : Box J I D B V => z.2.2)
    (g:=fun z : Box J I D B V => (z.2.1.1,z.1,z.2.1.2)) ?_ ?_ h
  · exact fun _ _ e => Prod.ext (e.2.2.1 rfl) (e.2.2.2 rfl)
  · intro x y e
    dsimp only
    rw [e.1 rfl,e.2.1 rfl]

set_option maxHeartbeats 4000000 in
theorem both (ht : 0 ≤ t) (hw : 2*t ≤ W) (hn : Nat.card (Box J I D B V) ≤ p^e)
    (ha : Bound a Q) (hb : Bound b (upright Q)) (hb' : 0 ≤ b) :
    Fits p W e (pads g t) (corners t J I D B V) (pack Q) (a + t*(b+log 2)) := by
  let S : Finset Plane := {M 0,M (2*t)}
  have h1 := on_row (W:=W) (e:=e) (S:=pads g t) ha
  have h2 := on_col (W:=W) (e:=e) ht hb
  have hl : (quad (M (2*t)) (M (2*t)) (M 0) (M 0)
      (J → D) (I × (J → D)) (J → B) (J → V)).supp ⊆ S :=
    on_sites (by simp [S]) (by simp [S]) (by simp [S]) (by simp [S])
  have hm : S ⊆ pads g t := by
    intro x hx
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl <;> simp
  have he : charges.width S = 2*t := by unfold S;rw [ready.pair,axis ht]
  have hr := Lift.midpoint ready.geom walk h1 h2 (withinSet.more hm)
    (Finset.insert_nonempty ..) hl (withinSet.inside S) (he.trans_le hw) hn (by positivity)
  rw [Book.toll,he] at hr
  exact hr.mono (le_of_eq (by ring))

end
end CornerBound
end

section
namespace PacketVolume
noncomputable section
open Classical Ledger
open Real (log exp)

open ProbeLists DecodedAction WordSizes
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)

abbrev Rect := CornerBound.Box (Fin n) (Fin N) (Fin d.d) w.B w.V
abbrev Trial (m : ℕ) :=
  SelectedPosition.Trial (Input d) (Column d) (Output d) (Tag N b) d.W d.U m

set_option maxHeartbeats 4000000 in
lemma left : Fintype.card w.B ≤ Fintype.card w.V := by
  obtain ⟨x⟩ := d.inhX
  have hs := (Matrix.rank_mul_le_left w.π (w.F x)).trans (Matrix.rank_le_card_width _)
  rwa [w.pre,Matrix.rank_one] at hs

set_option maxHeartbeats 4000000 in
lemma power_le : Nat.card (DecodedAction.Small d w) ≤ Nat.card (Wide d w) := by
  rw [DecodedAction.Small,Wide,Nat.card_fun,Nat.card_fun]
  exact Nat.pow_le_pow_left (by simpa only [Nat.card_eq_fintype_card] using left d w) _

set_option maxHeartbeats 4000000 in
lemma ordered : size (DecodedAction.Small d w) ≤ size (Wide d w) :=
  Real.log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (power_le d w))

set_option maxHeartbeats 4000000 in
lemma aspect : size (Wide d w) ≤ size (DecodedAction.Small d w) + n*(a:ℝ) := by
  have ha := w.aspect
  have hp : 0 < a := Nat.pos_of_mul_pos_right (Fintype.card_pos.trans_le ha)
  have hq := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_le.mpr ha : (Fintype.card w.V:ℝ) ≤ _)
  rw [Nat.cast_mul,Real.log_mul (by positivity) (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')] at hq
  have hr : log a ≤ a := by
    linarith only [Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr hp)]
  rw [DecodedAction.Small,Wide,power,power,size,size,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans
    (by linarith only [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg n : (0:ℝ) ≤ n)])

def panel := Nat.card (Column d) * (N * Nat.card (Column d))

set_option maxHeartbeats 4000000 in
lemma card_rect : Nat.card (Rect d w) =
    panel d * (Nat.card (DecodedAction.Small d w) * Nat.card (Wide d w)) := by
  unfold Rect CornerBound.Box panel Column DecodedAction.Small Wide
  simp only [Nat.card_prod,Nat.card_fin]
  ring
set_option maxHeartbeats 4000000 in
lemma polynomial {e m : ℕ}
    (he : Fintype.card w.V ≤ p^e) (hc : panel d ≤ p) (hs : Nat.card (Trial d m) ≤ p) :
    Nat.card (Rect d w) ≤ p^(1+e*n*2) ∧
    Nat.card (Trial d m) * Nat.card (DecodedAction.Small d w)^2 ≤ p^(1+e*n*2) := by
  have hx : Nat.card (Wide d w) ≤ p^(e*n) := by
    rw [Wide,Nat.card_fun,Nat.card_fin,Nat.card_eq_fintype_card,pow_mul]
    exact Nat.pow_le_pow_left he n
  have hy := (power_le d w).trans hx
  rw [card_rect,pow_add,pow_one,pow_mul,sq,sq]
  exact ⟨Nat.mul_le_mul hc (Nat.mul_le_mul hy hx),Nat.mul_le_mul hs (Nat.mul_le_mul hy hy)⟩

end
end PacketVolume
end

section
namespace SymbolVolume
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ProbeLists WordSizes ArrayBudget
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)

omit F in
set_option maxHeartbeats 4000000 in
lemma alphabet (X Y : Type) [Nonempty X] [Nonempty Y] [Fintype X] [Fintype Y] :
    log (Fintype.card (X ⊕ Y)) ≤ log 2 + size X + size Y := by
  have h₁ := Fintype.card_pos (α:=X)
  have h₂ := Fintype.card_pos (α:=Y)
  have h : Fintype.card (X ⊕ Y) ≤ 2 * Fintype.card X * Fintype.card Y := by
    rw [Fintype.card_sum]
    nlinarith
  have hl := Real.log_le_log (Nat.cast_pos.mpr Fintype.card_pos)
    (Nat.cast_le.mpr h : (Fintype.card (X ⊕ Y):ℝ) ≤ _)
  simp only [Nat.cast_mul,Nat.cast_ofNat] at hl
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity)] at hl
  simpa only [size,Nat.card_eq_fintype_card] using hl

omit F in
set_option maxHeartbeats 4000000 in
lemma syml : size d.X ≤ (M₀:ℝ)*r := by
  simpa only [size,Nat.card_eq_fintype_card] using d.symbolsL

include s in
set_option maxHeartbeats 4000000 in
lemma symr : size d.Y ≤ (M₀:ℝ)*r*g := by
  simpa only [size,Nat.card_eq_fintype_card,s.size,DyadicPlan.unitSize,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,mul_assoc] using d.symbolsR

include s in
set_option maxHeartbeats 4000000 in
lemma column : log N + n*(log (Fintype.card (d.X ⊕ d.Y))+log 2) ≤
    vertical M₀ n r N g := by
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [alphabet d.X d.Y,syml d,symr d s]

include s in
set_option maxHeartbeats 4000000 in
lemma overhead : StockBounds.debit d g t ≤ ArrayBudget.debit M₀ n r t := by
  have hg : 0 < g := zero_lt_one.trans_le s.far
  have hδ := s.tilt.pos
  change (dist A (L t) + dist A (L (-t)) - 2) * size (Fin n → d.X) +
    (dist (M t) (T g) + dist (M (-t)) (T g) - 2*g) * size (Fin n → d.Y) ≤ _
  have hx : dist A (L t) + dist A (L (-t)) - 2 ≤ flare := by linarith only [s.tilt.left]
  have hy : dist (M t) (T g) + dist (M (-t)) (T g) - 2*g ≤ flare/g := by
    linarith only [s.tilt.right]
  refine (add_le_add (mul_le_mul_of_nonneg_right hx (Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right hy (Real.log_natCast_nonneg _))).trans ?_
  change flare * size (Fin n → d.X) + flare/g * size (Fin n → d.Y) ≤ _
  rw [power,power]
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (syml d) (Nat.cast_nonneg n)) hδ.le)
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (symr d s) (Nat.cast_nonneg n))
      (by positivity : 0 ≤ flare/g))).trans_eq ?_
  unfold ArrayBudget.debit
  field_simp
  ring
include s in
set_option maxHeartbeats 4000000 in
lemma up_pos : 0 ≤ vertical M₀ n r N g := by
  have hg : 0 < g := zero_lt_one.trans_le s.far
  unfold vertical
  exact add_nonneg (Real.log_natCast_nonneg _) (by have := Real.log_pos (by norm_num : (1:ℝ)<2); positivity)

include s in
set_option maxHeartbeats 4000000 in
lemma layers : (dist (M t) (T g)*n + StockBounds.debit d g t)*((m:ℝ)+1)+1 < N := by
  exact lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (overhead d s)) (by positivity)) le_rfl) s.slots

end
end SymbolVolume
end

section
namespace MarkedLift
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open Finset MarkedWords
variable {X B : Type} [Fintype X] [Fintype B] {L : Board Plane X}
    {z : Plane} {S : Finset Plane} {P U C : X → ℤ} {Z : X → ℚ}
    {m : ℕ} {c : ℚ} {h ζ δ b : ℝ}

omit [Fintype X] F in
set_option maxHeartbeats 4000000 in
lemma remainder (x : Space X m) (hd : 0 ≤ δ)
    (hu : ∀ x, |(U x:ℝ)| ≤ exp δ) :
    |((∏ j ∈ univ.erase x.1, U (x.2 j) : ℤ):ℝ)| ≤ exp (m*δ) := by
  rw [Int.cast_prod,abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun j _ => hu (x.2 j))).trans ?_
  rw [prod_const, ← Real.exp_nat_mul,Real.exp_le_exp]
  have h : (univ.erase x.1).card ≤ m :=
    (card_le_univ _).trans (Fintype.card_fin _).le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hd

omit [Fintype X] F in
set_option maxHeartbeats 4000000 in
lemma correction (hi : ∀ x, ∃ t : ℤ, c * (C x : ℚ) + Z x = t)
    (x : Space X m) :
    ∃ t : ℤ, (c • ((Int.cast : ℤ → ℚ) ∘ word U C m) + word ((Int.cast : ℤ → ℚ) ∘ U) Z m) x = (t:ℚ) := by
  obtain ⟨t,ht⟩ := hi (x.2 x.1)
  refine ⟨t * ∏ j ∈ univ.erase x.1, U (x.2 j),?_⟩
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,word,Int.cast_mul,
    Int.cast_prod,← ht]
  ring

set_option maxHeartbeats 4000000 in
lemma marked_price (d : LocalChoice L z (Int.cast ∘ P) (Int.cast ∘ U) Z B)
    (hp : charges.qval L (Int.cast ∘ P) ≤ ↑b) :
    charges.qval (marked z L m) (word (Int.cast ∘ U) Z m) ≤ ↑(m*b) := by
  refine (charges.qcontract (select d m)).trans ?_
  rw [charges.qpow,← nsmul_eq_mul,WithBot.coe_nsmul]
  exact nsmul_le_nsmul_right hp m

set_option maxHeartbeats 4000000 in
lemma bound (d : LocalChoice L z (Int.cast ∘ P) (Int.cast ∘ U) Z B)
    (hs : z ∈ S) (hl : L.supp ⊆ S)
    (hp : charges.qval L (Int.cast ∘ P) ≤ ↑b)
    (hi : ∀ x, ∃ t : ℤ, c * (C x : ℚ) + Z x = t) (hc : c ≠ 0)
    (hd : 0 ≤ δ) (hz : 0 < ζ) (hh : 8 ≤ ζ*h)
    (hm : (m:ℝ)*δ ≤ ζ*h/4)
    (hw : (Fintype.card (Space X m):ℝ) ≤ exp (ζ*h/4))
    (hu : ∀ x, |(U x:ℝ)| ≤ exp δ)
    (he : ∀ x, |(c:ℝ)*(C x:ℝ)| ≤ exp (-(3*ζ*h/4)))
    (hv : ∀ x, |(Z x:ℝ)| ≤ exp ((ζ+2)*h)) :
    charges.qval (marked z L m) (Int.cast ∘ word U C m) ≤ ↑(m*b+charges.extra S ζ) := by
  rw [← charges.qscale _ hc]
  refine Tested.real_lift ready.test ⟨_,hs⟩ (MarkedWords.support hs hl) hz hh hw
    (correction hi) ?_ ?_ (marked_price d hp)
  · intro i
    simp only [Pi.smul_apply,Function.comp_apply,word,smul_eq_mul,Rat.cast_mul,
      Rat.cast_intCast,Int.cast_mul,← mul_assoc,abs_mul _ (((∏ j ∈ univ.erase i.1, U (i.2 j):ℤ):ℝ))]
    refine (mul_le_mul (he _) (remainder i hd hu) (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hm]
  · intro i
    have hpos := pos_of_mul_pos_right (by linarith : 0 < ζ*h) hz.le
    have hr := remainder i hd hu
    rw [Int.cast_prod] at hr
    simp only [word,Rat.cast_mul,Rat.cast_prod,Function.comp_apply,Rat.cast_intCast,abs_mul]
    refine (mul_le_mul (hv _) hr (abs_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hpos,hm,hh]

end
end MarkedLift
end

section
namespace ProbeSizes
noncomputable section
open Classical Ledger
open Real (log exp)
open Finset ListArrays ProbeLists GoodTerms
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable (i : Fin N)

include d in
set_option maxHeartbeats 4000000 in
lemma product_bound (hn : 0 < n) (u z : Column d) :
    |(matrix d i z u : ℝ)| ≤ exp (ζ * d.H i / 4) := by
  have hp : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [matrix,Matrix.of_apply,scalar,Int.cast_prod,Finset.abs_prod]
  refine (prod_le_prod₀ (fun _ _ => abs_nonneg _)
    (fun j _ => d.bound i j (z j) (u j))).trans_eq ?_
  rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  congr 1
  field_simp

set_option maxHeartbeats 4000000 in
lemma symbol_bound (hn : 0 < n) (x : Tile (Input d) (Column d) (Output d)) :
    |((tile (left d) (right d) (matrix d i) x : ℤ) : ℝ)| ≤ exp (ζ*d.H i/4) := by
  unfold tile
  split
  · exact product_bound d i hn ..
  simp only [Int.cast_zero,abs_zero];exact (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
lemma separate (j j' : Option b) (u : d.U) (w : d.W) :
    |(d.S i j u w:ℝ) - (d.S i j' u w:ℝ)| ≤ exp (d.H i) := by
  by_cases e : j = j'
  · rw [e,sub_self,abs_zero];exact (Real.exp_pos _).le
  rcases mul_eq_zero.mp (d.separate i j j' e u w w) with e|e
  · simpa [e] using d.big i j' u w
  simpa [e] using d.big i j u w

set_option maxHeartbeats 4000000 in
lemma first (hn : 0 < n) (x : Cell d) :
    |(target d i x:ℝ)| ≤ exp (ζ*d.H i/4+ζ*d.H i) := by
  rw [distinguished]
  split
  · rw [Int.cast_mul,abs_mul,Real.exp_add]
    exact mul_le_mul (symbol_bound d i hn _) (d.small i _ _) (abs_nonneg _) (Real.exp_pos _).le
  rw [Int.cast_zero,abs_zero]
  exact (Real.exp_pos _).le

set_option maxHeartbeats 4000000 in
lemma earlier {c : ℝ} (hn : 0 < n) (hc : 0 ≤ ζ)
    (h : ∀ j < i, (ζ+2)*d.H j ≤ c) (x : Cell d) :
    |(old d i.val x:ℝ)| ≤ exp c := by
  rw [ordinary]
  split
  · rename_i hj
    rw [Int.cast_mul,Int.cast_sub,abs_mul]
    refine (mul_le_mul (symbol_bound d _ hn _) (separate d _ _ _ _ _) (abs_nonneg _)
      (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    exact le_trans (by nlinarith [d.positive x.2.1.1]) (h x.2.1.1 hj)
  rw [Int.cast_zero,abs_zero]
  exact (Real.exp_pos _).le

end
end ProbeSizes
end

section
namespace ProbeLift
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]
open Finset ListArrays ProbeLists Placement MarkedWords IntegralCombination

variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable (i : Fin N)

def repl (i : Fin N) (j : b) (z : Cell d) : Cell d :=
  (z.1,(i,some j),z.2.2)

def adj (s : b → ℚ) (z : Cell d) : ℚ :=
  if z.2.1 = (i,none) then
    ((tile (left d) (right d) (matrix d i) z.1 : ℤ) : ℚ) *
    ∑ j, s j * ((d.S i (some j) z.2.2.2 z.2.2.1 : ℚ) -
      (d.S i none z.2.2.2 z.2.2.1 : ℚ))
  else 0

def choice (g t : ℝ) (s : b → ℚ) : LocalChoice (disp d g t) (M t)
    (Int.cast ∘ old d (i.val+1)) (Int.cast ∘ old d i.val) (adj d i s) b where
  old z := if z.2.1.1.val < i.val then 1 else 0
  read := repl d i
  weight j z := if z.2.1 = (i,none) then -s j else 0
  atOld := by intro x y e;dsimp only;rw [e.2.1 rfl]
  atWeight := by intro j x y e;dsimp only;rw [e.2.1 rfl]
  atRead := by
    intro j x y e
    exact ⟨e.1,fun _ => rfl,e.2.2⟩
  fixed := by
    intro j r h x
    exact ⟨Board.refl _ _ _,fun e => (h e).elim,Board.refl _ _ _⟩
  coefficient := by
    intro z
    by_cases hz : z.2.1.1.val < i.val
    · simp [ordinary,hz,Nat.lt_succ_of_lt hz]
    simp [ordinary,hz]
  new := by
    intro z
    by_cases hz : z.2.1 = (i,none)
    · simp only [adj,hz,ite_true,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [ordinary,repl]
      ring
    simp [adj,hz]

omit F in
set_option maxHeartbeats 4000000 in
lemma integral {g : b → ℕ} {e : ℕ} (c : Coeff g e)
    (h : ∀ j u w, (g j:ℤ)^e ∣ d.S i (some j) u w) (x : Cell d) :
    ∃ t : ℤ, (denom g e:ℚ)⁻¹ * (target d i x:ℚ) + adj d i c.a x = t := by
  by_cases hx : x.2.1 = (i,none)
  · obtain ⟨z,hz⟩ := c.project (d.S i none x.2.2.2 x.2.2.1)
      (fun j => d.S i (some j) x.2.2.2 x.2.2.1) (fun j => h j _ _)
    refine ⟨tile (left d) (right d) (matrix d i) x.1 * z,?_⟩
    simp only [distinguished,adj,hx,ite_true,Int.cast_mul,← hz]
    ring
  exact ⟨0,by simp [distinguished,adj,hx]⟩

end
end ProbeLift
end

section
namespace AdjustedProbe
noncomputable section
open Classical Ledger
open Real (log exp)
open ProbeSizes ProbeLift IntegralCombination Finset ProbeLists
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable (i : Fin N) {e : ℕ} {f : b → ℕ}

set_option maxHeartbeats 4000000 in
lemma rescale (hn : 0 < n) (hf : ∀ j, 0 < f j)
    (hm : 2*ζ*d.H i ≤ e*log (univ.lcm f : ℕ)) (x : Cell d) :
    |(((denom f e:ℚ)⁻¹ : ℚ):ℝ) * (target d i x:ℝ)| ≤ exp (-(3*ζ*d.H i/4)) := by
  have hp : (0:ℝ) < denom f e := Nat.cast_pos.mpr (denom_pos hf e)
  rw [Rat.cast_inv,Rat.cast_natCast,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left (first d i hn x) (inv_pos.mpr hp).le).trans ?_
  rw [← Real.exp_log (inv_pos.mpr hp),← Real.exp_add,Real.log_inv,log_denom,Real.exp_le_exp]
  linarith only [hm]

set_option maxHeartbeats 4000000 in
lemma coarse (hn : 0 < n) (hz : 0 < ζ) (hc : (Fintype.card b:ℝ) ≤ d.H i)
    (c : Coeff f e) (x : Cell d) : |(adj d i c.a x:ℝ)| ≤ exp ((ζ+2)*d.H i) := by
  rw [adj]
  split
  · rw [Rat.cast_mul,Rat.cast_intCast,abs_mul,Rat.cast_sum]
    refine (mul_le_mul (symbol_bound d i hn _) (show _ ≤ exp (d.H i) * exp (d.H i) from ?_) (abs_nonneg _)
      (Real.exp_pos _).le).trans ?_
    · refine (abs_sum_le_sum_abs ..).trans ?_
      refine (sum_le_sum (g:=fun _ => exp (d.H i)) ?_).trans ?_
      · intro j _
        rw [Rat.cast_mul,Rat.cast_sub,Rat.cast_intCast,Rat.cast_intCast,abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (c.abs_le j)).trans (separate d i ..)
      · rw [sum_const,card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (hc.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)))
          (Real.exp_pos _).le
    · rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
      nlinarith [d.positive i]
  rw [Rat.cast_zero,abs_zero]
  exact (Real.exp_pos _).le

end
end AdjustedProbe
end

section
namespace BoundedLetter
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement MarkedWords ProbeLists IntegralCombination
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {g t : ℝ} {m j : ℕ}
def gap (m : ℕ) (ζ : ℝ) := 1 + 4*m*(ζ+2)/ζ
omit F in
set_option maxHeartbeats 4000000 in
lemma gap_ge (m : ℕ) (hz : 0 < ζ) : 1 ≤ gap m ζ := by
  unfold gap
  exact le_add_of_nonneg_right (by positivity)

omit F in
set_option maxHeartbeats 4000000 in
lemma prior (i : Fin N) (hz : 0 < ζ) (hm : 0 < m) (hs : gap m ζ ≤ Λ)
    (j : Fin N) (hj : j < i) :
    (ζ+2)*d.H j ≤ ζ*d.H i/(4*m) := by
  rw [le_div_iff₀ (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_right hs (d.positive j).le
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans (d.sep j i hj)) hz.le
  unfold gap at h₂
  field_simp at h₂
  nlinarith [mul_pos hz (d.positive j)]

def mark (g t : ℝ) (m : ℕ) := marked (M t) (disp d g t) m
def focal (i : Fin N) (m : ℕ) := word (old d i.val) (target d i) m

set_option maxHeartbeats 4000000 in
lemma support : (mark d g t j).supp ⊆ sites g t :=
  MarkedWords.support mmem ListArrays.support
set_option maxHeartbeats 4000000 in
lemma bound (i : Fin N) (hn : 0 < n) (hz : 0 < ζ)
    (hj : 0 < j) (hm : j ≤ m) (hs : gap m ζ ≤ Λ)
    (hv : WordSizes.threshold b N n m ζ ≤ v) {P : ℝ}
    (hp : charges.qval (disp d g t) (Int.cast ∘ old d (i.val+1)) ≤ ↑P) :
    charges.qval (mark d g t j) (Int.cast ∘ focal d i j) ≤
      ↑(j*P + charges.extra (sites g t) ζ) := by
  obtain ⟨e,f,hf,hf',hm'⟩ := d.factors i
  obtain ⟨c⟩ := exists_coeff hf e
  have h₀ := d.positive i
  have hu := hj.trans_le hm
  obtain ⟨hc,hh,hw⟩ := WordSizes.high d hz i hv
  have hd : (denom f e:ℚ) ≠ 0 := (Nat.cast_pos.mpr (denom_pos hf e)).ne'
  refine MarkedLift.bound (ProbeLift.choice d i g t c.a) mmem ListArrays.support hp
    (ProbeLift.integral d i c hf') (inv_ne_zero hd) (δ:=ζ*d.H i/(4*m)) (by positivity)
    hz hh ?_ (hw _ hj hm) (ProbeSizes.earlier d i hn hz.le (prior d i hz hu hs))
    (AdjustedProbe.rescale d i hn hf hm') (AdjustedProbe.coarse d i hn hz hc c)
  have h : (j:ℝ) ≤ m := by exact_mod_cast hm
  refine (mul_le_mul_of_nonneg_right h (show 0 ≤ ζ*d.H i / (4*m) by positivity)).trans ?_
  exact le_of_eq (by field_simp)

end
end BoundedLetter
end

section
namespace RevealPosition
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ListArrays SelectedPosition WordDeletion
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}

def dir (g t : ℝ) : Fin 4 → Plane := ![A,L t,M t,T g]

set_option maxHeartbeats 4000000 in
lemma covered (g t : ℝ) : Finset.univ.image (dir g t) = sites g t := by
  ext x
  simp [sites,dir,Fin.exists_fin_succ,eq_comm]
  tauto

abbrev Ordered (X D Y Q W U : Type) (m : ℕ) :=
  (Fin 4 → Fin (m+1)) × Index X D Y Q W W × (Fin m → Index X D Y Q W U)

def mix (r : U) (x : Ordered X D Y Q W U m) (j : Fin (m+1)) : Index X D Y Q W U :=
  ((restore (x.1 0) x.2.1.1.1 (fun i => (x.2.2 i).1.1) j,
    restore (x.1 1) x.2.1.1.2.1 (fun i => (x.2.2 i).1.2.1) j,
    restore (x.1 2) x.2.1.1.2.2.1 (fun i => (x.2.2 i).1.2.2.1) j,
    restore (x.1 3) x.2.1.1.2.2.2 (fun i => (x.2.2 i).1.2.2.2) j),
    restore (x.1 2) x.2.1.2.1 (fun i => (x.2.2 i).2.1) j,
    restore (x.1 2) x.2.1.2.2.1 (fun i => (x.2.2 i).2.2.1) j,
    restore (x.1 3) r (fun i => (x.2.2 i).2.2.2) j)

def order (r : U) (x : Ordered X D Y Q W U m) : Trial X D Y Q W U m :=
  ((x.1 0,x.1 2,x.1 3,x.2.1.2.2.2),mix r x)

def stage (g t : ℝ) (X D Y Q W U : Type) (m : ℕ) :
    Board Plane (Ordered X D Y Q W U m) :=
  (Board.shared (dir g t) (Fin (m+1))).prod
    ((layout g t X D Y Q W W).prod ((layout g t X D Y Q W U).pow m))

set_option maxHeartbeats 4000000 in
lemma positions (s : Plane) {x y : Ordered X D Y Q W U m}
    (h : (stage g t X D Y Q W U m).rel s x y) (r : U) :
    (record g t X D Y Q W U m).rel s (order r x) (order r y) := by
  have e (i : Fin 4) (hi : s = dir g t i) := h.1 i hi
  refine ⟨⟨e 0,e 2,e 3,h.2.1.2.2.2⟩,fun j => ?_⟩
  refine ⟨⟨fun a => ?_,fun a => ?_,fun a => ?_,fun a => ?_⟩,
    fun a => ?_,fun a => ?_,fun a => ?_⟩
  · simp only [order,mix,e 0 a,h.2.1.1.1 a,show (fun i => (x.2.2 i).1.1) =
      (fun i => (y.2.2 i).1.1) from funext fun i => (h.2.2 i).1.1 a]
  · simp only [order,mix,e 1 a,h.2.1.1.2.1 a,show (fun i => (x.2.2 i).1.2.1) =
      (fun i => (y.2.2 i).1.2.1) from funext fun i => (h.2.2 i).1.2.1 a]
  · simp only [order,mix,e 2 a,h.2.1.1.2.2.1 a,show (fun i => (x.2.2 i).1.2.2.1) =
      (fun i => (y.2.2 i).1.2.2.1) from funext fun i => (h.2.2 i).1.2.2.1 a]
  · simp only [order,mix,e 3 a,h.2.1.1.2.2.2 a,show (fun i => (x.2.2 i).1.2.2.2) =
      (fun i => (y.2.2 i).1.2.2.2) from funext fun i => (h.2.2 i).1.2.2.2 a]
  · simp only [order,mix,e 2 a,h.2.1.2.1 a,show (fun i => (x.2.2 i).2.1) =
      (fun i => (y.2.2 i).2.1) from funext fun i => (h.2.2 i).2.1 a]
  · simp only [order,mix,e 2 a,h.2.1.2.2.1 a,show (fun i => (x.2.2 i).2.2.1) =
      (fun i => (y.2.2 i).2.2.1) from funext fun i => (h.2.2 i).2.2.1 a]
  · simp only [order,mix,e 3 a,show (fun i => (x.2.2 i).2.2.2) =
      (fun i => (y.2.2 i).2.2.2) from funext fun i => (h.2.2 i).2.2.2 a]
omit F in
set_option maxHeartbeats 4000000 in
lemma equal (r : U) (x : Ordered X D Y Q W U m)
    (h : ∀ i j, x.1 i = x.1 j) :
    tested (x.1 0) (order r x) = x.2.1 ∧ drop (x.1 0) (mix r x) = x.2.2 := by
  constructor
  · simp [tested,keep,order,mix,h 1 0,h 2 0,h 3 0]
  funext j
  simp [drop,mix,h 1 0,h 2 0,h 3 0]

variable [CommSemiring K]
omit F in
set_option maxHeartbeats 4000000 in
lemma result (R : Index X D Y Q W U → K) (I : Index X D Y Q W W → K)
    (r : U) (x : Ordered X D Y Q W U m) (h : ∀ i j, x.1 i = x.1 j) :
    ideal R I m (order r x) = I x.2.1 * tpow R m x.2.2 := by
  unfold ideal
  rw [ite_eq_left (show (order r x).1.1 = (order r x).1.2.2.1 ∧
    (order r x).1.2.1 = (order r x).1.1 from ⟨h 0 3,h 2 0⟩)]
  change I (tested (x.1 0) (order r x)) * tpow R m (drop (x.1 0) (mix r x)) = _
  rw [(equal r x h).1,(equal r x h).2]

end
end RevealPosition
end

section
namespace PositionBonus
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ListArrays SelectedPosition WordDeletion RevealPosition DenseOffsets
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}

def stripe (t : ℝ) : Fin 3 → Plane := ![A,M t,L t]

set_option maxHeartbeats 4000000 in
lemma cover (t : ℝ) : Finset.univ.image (stripe t) = tri t := by
  ext x
  simp [tri,stripe,Fin.exists_fin_succ,eq_comm]

def output (R : Index X D Y Q W U → ℚ) (I : Index X D Y Q W W → ℚ)
    (m : ℕ) : Ordered X D Y Q W U m → ℚ :=
  tmul (shared (Fin 4) (Fin (m+1)) ℚ) (tmul I (tpow R m))

variable (R : Index X D Y Q W U → ℚ) (I : Index X D Y Q W W → ℚ) (C : Code (m+1)) (r : U)

def inputs (p : Ordered X D Y Q W U m × (Fin 3 → C.J)) :=
  (order r p.1,(C.plus (p.1.1 0) (p.2 0),C.plus (p.1.1 1) (p.2 2)),
    (C.minus (p.1.1 2) (p.2 1),C.minus (p.1.1 1) (p.2 2)))

omit F in
set_option maxHeartbeats 4000000 in
lemma compute (p : Ordered X D Y Q W U m × (Fin 3 → C.J)) :
    tmul (output R I m) (shared (Fin 3) C.J ℚ) p =
      tmul (ideal R I m) (tmul (wire (Fin (2*(m+1))) ℚ) (wire (Fin (2*(m+1))) ℚ))
        (inputs C r p) := by
  by_cases h : p.1.1 0 = p.1.1 3 ∧ p.1.1 2 = p.1.1 0
  · have same : (∀ i j, p.1.1 i = p.1.1 j) ↔ p.1.1 0 = p.1.1 1 := by
      refine ⟨fun he => he 0 1,fun he => ?_⟩
      have h' (i : Fin 4) : p.1.1 i = p.1.1 0 := by
        rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
        exacts [rfl,he.symm,h.2,h.1.symm]
      exact fun i j => (h' i).trans (h' j).symm
    simp only [tmul_apply,output,inputs,shared,wire,h.2,ite_mul,one_mul,zero_mul,
      mul_ite,mul_zero,mul_one,← ite_and]
    simp only [and_comm.trans (C.read (p.1.1 0) (p.1.1 1) p.2)]
    by_cases ha : p.1.1 0 = p.1.1 1
    · rw [result R I r p.1 (same.mpr ha)]
      simp [same,ha]
    simp [same,ha]
  have bad : ¬(∀ i j, p.1.1 i = p.1.1 j) := fun hb => h ⟨hb 0 3,hb 2 0⟩
  simp [inputs,output,shared,ideal,RevealPosition.order,h,bad]
variable [Finite X] [Finite D] [Finite Y] [Finite Q] [Finite U] [Finite W]

set_option maxHeartbeats 4000000 in
lemma price_shared {J X : Type} [Fintype J] [Nonempty J] [Finite X] [Nonempty X]
    (u : J → Plane) :
    charges.qval (Board.shared u X) (shared J X ℚ) =
      ↑(width (Finset.univ.image u) * log (Nat.card X)) := by
  have he : shared J X ℚ = Int.cast ∘ shared J X ℤ := by
    funext x
    simp [shared]
  rw [he,charges.qval_int,ready.equal]

include r in
set_option maxHeartbeats 4000000 in
lemma bonus :
    ↑(width (sites g t)*log (↑m+1)) +
      (charges.qval (layout g t X D Y Q W W) I + m • charges.qval (layout g t X D Y Q W U) R) +
      ↑(width (tri t)*log C.J.card) ≤
    charges.qval (record g t X D Y Q W U m) (ideal R I m) +
      ↑(fee t * (log 2 + log (↑m+1))) := by
  let V := Fin (2*(m+1))
  have h : ((stage g t X D Y Q W U m).prod (Board.shared (stripe t) C.J)).Local
      ((record g t X D Y Q W U m).prod
         ((Board.wire A (L t) V).prod (Board.wire (M t) (L t) V))) (inputs C r) := by
    intro s x y e
    refine ⟨positions s e.1 r,⟨?_,?_⟩,?_,?_⟩
    · rintro rfl
      exact congrArg₂ C.plus (e.1.1 0 rfl) (e.2 0 rfl)
    · rintro rfl
      exact congrArg₂ C.plus (e.1.1 1 rfl) (e.2 2 rfl)
    · rintro rfl
      exact congrArg₂ C.minus (e.1.1 2 rfl) (e.2 1 rfl)
    · rintro rfl
      exact congrArg₂ C.minus (e.1.1 1 rfl) (e.2 2 rfl)
  have hu := charges.qpull h (compute R I C r)
  unfold stage output at hu
  simp only [V,charges.qpair,price_shared,charges.qwire,charges.qpow,covered,cover,
    ready.geom.segment,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
    Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_fin,
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : (m:ℝ)+1 ≠ 0)] at hu
  rw [fee,add_mul,WithBot.coe_add]
  exact hu

end
end PositionBonus
end

section
namespace IdealPrice
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ListArrays SelectedPosition DenseOffsets
open Real (sqrt)
variable {K X D Y Q W U B V : Type} {m : ℕ} {g t : ℝ}

def price (g _t u : ℝ) := (dist A (T g)+flare/20)*u - 12*√u - 3*log 2

set_option maxHeartbeats 4000000 in
lemma estimate (ha : Advantage g t) (ht : 0 ≤ t) (hu : t ≤ 1) (m : ℕ) (C : Code (m+1)) :
    price g t (log (↑m+1)) + fee t * (log 2+log (↑m+1)) ≤
      width (sites g t)*log (↑m+1) + width (tri t)*log C.J.card := by
  have hx := C.large
  rw [Nat.cast_add,Nat.cast_one] at hx
  have hw := charges.positive (tri t)
  have hlog : 0 ≤ log (↑m+1) := Real.log_nonneg (by simp)
  unfold price
  linarith only [mul_le_mul_of_nonneg_right ha.saving hlog,
    mul_le_mul_of_nonneg_left hx hw,
    mul_le_mul_of_nonneg_right (cheap ht hu).2 (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)),
    mul_le_mul_of_nonneg_right ((cheap ht hu).1.trans (cheap ht hu).2) (Real.sqrt_nonneg (log (↑m+1)))]
variable [Finite X] [Finite D] [Finite Y] [Finite Q] [Finite U] [Finite W] [Nonempty U]

set_option maxHeartbeats 4000000 in
lemma lower (ha : Advantage g t) (ht : 0 ≤ t) (hu : t ≤ 1)
    (R : Index X D Y Q W U → ℚ) (I : Index X D Y Q W W → ℚ)
    {c d : ℝ} (hr : ↑c ≤ charges.qval (layout g t X D Y Q W U) R)
    (hi : ↑d ≤ charges.qval (layout g t X D Y Q W W) I) (m : ℕ) :
    ↑(m*c+d+price g t (log (↑m+1))) ≤
      charges.qval (record g t X D Y Q W U m) (ideal R I m) := by
  obtain ⟨C⟩ := exists_code (Nat.succ_pos m)
  obtain ⟨r⟩ := ‹Nonempty U›
  have hs := PositionBonus.bonus (g:=g) (t:=t) R I C r
  have hv₀ := nsmul_le_nsmul_right hr m
  rw [← WithBot.coe_nsmul,nsmul_eq_mul] at hv₀
  have hv := (add_le_add (add_le_add le_rfl (add_le_add hi hv₀)) le_rfl).trans hs
  apply WithBot.le_of_add_le_add_right (z:=↑(fee t * (log 2+log (↑m+1)))) WithBot.coe_ne_bot
  refine le_trans ?_ hv
  simp only [← WithBot.coe_add,WithBot.coe_le_coe]
  linarith only [estimate ha ht hu m C]

end
end IdealPrice
end

section
namespace LocalStack
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open ProbeLists SelectedPosition StationaryStack BoundedLetter ArrayBudget Placement
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)

def arena (g t : ℝ) (m : ℕ) : Board Plane (PacketVolume.Trial d m) :=
  record g t _ _ _ _ _ _ _
def goal (i : Fin N) (m : ℕ) : PacketVolume.Trial d m → ℤ :=
  ideal (old d i.val) (identity d i) m

structure Data (g t : ℝ) (m : ℕ) where
  i : Fin N
  q : ℝ
  qpos : 0 ≤ q
  upper : q ≤ level d g t + dist (M t) (T g)*n
  lower : level d g t - debit M₀ n r t ≤ q
  plain : charges.qval (disp d g t) (Int.cast ∘ old d i.val) ≤ ↑q
  word : ∀ j, 0 < j → j ≤ m+1 →
    charges.qval (mark d g t j) (Int.cast ∘ focal d i j) ≤ ↑(j*q + buffer g t ζ)
  live : goal d i m ≠ 0
  ideal : (m:ℝ)*q+(level d g t - debit M₀ n r t)+IdealPrice.price g t (log (↑m+1)) ≤
    charges.qreal (arena d g t m) (Int.cast ∘ goal d i m)

variable
    (D : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)
include s in
set_option maxHeartbeats 4000000 in
theorem obtain_data (hn : 0 < n)
    (hz : 0 < ζ) (hb : 0 ≤ β) (hs : gap (m+1) ζ ≤ Λ)
    (hv : WordSizes.threshold b N n (m+1) ζ ≤ v) :
    Nonempty (Data D g t m) := by
  have hN := SymbolVolume.layers D s
  rw [show (m:ℝ)+1 = ↑(m+1:ℕ) by simp] at hN
  obtain ⟨i,hi,hlo,hup,hp⟩ := at_step D s.far hz hb (Nat.succ_pos m) s.height hN
  let q := cost D g t i.val
  have hu := SymbolVolume.overhead D s
  have he : charges.qval (disp D g t) (Int.cast ∘ old D i.val) = ↑q :=
    charges.qval_eq _ (real_of_lower _ (StockBounds.low_old D t s.far hz hb s.height hi)).1
  have hid := (WithBot.coe_le_coe.mpr
    (sub_le_sub_left hu (level D g t))).trans (StockBounds.low_identity D t s.far i)
  have hy := IdealPrice.lower s.tilt s.nonneg s.small _ _ he.ge hid m
  rw [← WordComparison.cast] at hy
  have hw := real_of_lower _ hy
  refine ⟨i,q,charges.real_nonneg ..,hup,(sub_le_sub_left hu _).trans hlo,
    he.le,?_,by intro e; unfold goal at e; exact hw.1 (by ext; simp [e]),hw.2⟩
  intro j hj hm
  refine (BoundedLetter.bound D i hn hz hj hm hs hv hp).trans (WithBot.coe_le_coe.mpr ?_)
  have hr : (j:ℝ) * (1 / (↑(m+1:ℕ):ℝ)) ≤ 1 := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast hm
  unfold buffer q
  linarith only [hr]

end
end LocalStack
end

section
namespace ResidualTransfer
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open FourSites PacketAction Placement
open scoped Kronecker
variable {K I X Y D Q U W B V : Type} [CommSemiring K] [Fintype U] [Fintype V]
    [Fintype B] [Fintype Y] [Finite X] [Finite D] [Finite I]

def box (E : I → D → D → Matrix V B K) (z : D × (I × D) × B × V) :=
  E z.2.1.1 z.1 z.2.1.2 z.2.2.2 z.2.2.1

set_option maxHeartbeats 4000000 in
lemma send (x : D → X) (y : D → Y) (i : Q → I)
    (E : I → D → D → Matrix V B K) (S : Q → Matrix U W K)
    (Δ : Reader Y B W V U K) (g t : ℝ) :
    ((quad (L t) (M t) (L 0) (M 0) D (I × D) B V).prod
      ((Board.wire A (L t) X).prod ((Board.wire (M t) (T g) (Y × U)).prod
        ((Board.wire A (L 0) B).prod (Board.wire (M 0) (T g) V))))).Res
        (tmul (box E) (tmul (wire X K) (tmul (wire (Y × U) K)
          (tmul (wire B K) (wire V K))))) (disp g t X D Y Q W B)
        (PacketAction.residual x y i E S Δ) := by
  let Aux := (V × U) × (Y × U) × B × V
  let R := Result X D Y Q W B
  let r (p : R × Aux) :=
    ((p.1.1.1.2.1,(i p.1.1.2.1,p.1.1.1.2.2.1),p.2.2.2),
      (p.1.1.1.1,x p.1.1.1.2.1),(p.2.2.1,(p.1.1.1.2.2.2,p.2.1.2)),
      (p.1.2.1,p.2.2.2.1),(p.2.2.2.2,p.2.1.1))
  let s (p : R × Aux) :=
    if p.2.2.1.1 = y p.1.1.1.2.2.1 then S p.1.1.2.1 p.2.2.1.2 p.1.1.2.2.1 else 0
  let d (p : R × Aux) := Δ p.1.1.1.2.2.2 (p.1.2.2,p.1.1.2.2.2) p.2.1
  refine contract (N:=quad (T g) (M t) (L 0) (M 0) (V × U) (Y × U) B V)
    (f:=r) (g:=fun p => s p * d p) ?_
    (Board.Pure.mul (Board.At.pure (s:=M t) ?_) (Board.At.pure (s:=T g) ?_)) ?_
  · intro _ _ _ h
    exact ⟨⟨h.1.1.1.2.1,(fun a => Prod.ext (congrArg i (h.1.1.2.1 a)) (h.1.1.1.2.2.1 a)),
        h.2.2.2⟩,⟨h.1.1.1.1,fun a => congrArg x (h.1.1.1.2.1 a)⟩,
      ⟨h.2.2.1,fun a => by simp only [r,h.1.1.1.2.2.2 a,h.2.1 a]⟩,
      ⟨h.1.2.1,h.2.2.2.1⟩,h.2.2.2.2,fun a => congrArg Prod.fst (h.2.1 a)⟩
  · intro _ _ h
    simp only [s,h.2.2.1 rfl,h.1.1.1.2.2.1 rfl,h.1.1.2.1 rfl,h.1.1.2.2.1 rfl]
  · intro _ _ h
    simp only [d,h.1.1.1.2.2.2 rfl,h.1.2.2 rfl,h.1.1.2.2.2 rfl,h.2.1 rfl]
  · intro z
    simp only [PacketAction.residual,Matrix.mul_apply,Matrix.kroneckerMap_apply,
      Aux,R,tmul_apply,box,r,d,s,Fintype.sum_prod_type,wire,
      Prod.mk.injEq,ite_and,ite_mul,mul_ite,zero_mul,mul_zero,mul_one]
    simp [Finset.sum_ite_irrel]
    split_ifs <;> simp_all [mul_comm,mul_assoc]
variable {p e : ℕ} [Fact p.Prime] {ω c g t : ℝ} [Finite Q] [Finite W]

def fee (g t : ℝ) (X Y B V U : Type) :=
  dist A (L t)*log (Nat.card X) + (dist (M t) (T g)*log (Nat.card (Y × U)) +
    (dist A (L 0)*log (Nat.card B) + dist (M 0) (T g)*log (Nat.card V)))

set_option maxHeartbeats 4000000 in
lemma bound (x : D → X) (y : D → Y) (i : Q → I)
    {E : I → D → D → Matrix V B (ZMod p)} (S : Q → Matrix U W (ZMod p))
    (Δ : Reader Y B W V U (ZMod p))
    (hc : Fits p ω e (pads g t) (quad (L t) (M t) (L 0) (M 0) D (I × D) B V) (box E) c) :
    Fits p ω e (pads g t) (disp g t X D Y Q W B) (PacketAction.residual x y i E S Δ)
      (c+fee g t X Y B V U) :=
  (hc.product ((Lift.line ready.geom A (L t) X).product ((Lift.line ready.geom (M t) (T g) (Y × U)).product
    ((Lift.line ready.geom A (L 0) B).product (Lift.line ready.geom (M 0) (T g) V))))).move (send x y i E S Δ g t)

end
end ResidualTransfer
end

section
namespace ErrorCost
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open ListArrays Placement WordSizes DecodedAction ProbeLists
open ArrayBudget HybridWords
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)

def budget (g t : ℝ) :=
  level d g t + dist A (T g)*size (Wide d w) + dist (M t) (T g)*n - n*gain β r +
    t*(vertical M₀ n r N g + log 2)

def fee (g t : ℝ) :=
  ResidualTransfer.fee g t (Input d) (Output d) (DecodedAction.Small d w) (Wide d w) d.U

omit F in
set_option maxHeartbeats 4000000 in
lemma work_eq : work (Fin n) (Fin d.d × w.B) =
    size (Column d) + size (DecodedAction.Small d w) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  rw [Column,DecodedAction.Small,power,power,work,Fintype.card_fin,
    ← Nat.card_eq_fintype_card,← size,pair]
  ring

set_option maxHeartbeats 4000000 in
lemma fee_eq {g : ℝ} (hg : 1 ≤ g) (t : ℝ) :
    fee d w g t = dist A (L t)*size (Input d) +
      (dist (M t) (T g)*(size (Output d)+size d.U) +
        (size (DecodedAction.Small d w)+g*size (Wide d w))) := by
  have ha : dist A (L 0) = 1 := AL₀
  have hb : dist (M 0) (T g) = g := MT₀ hg
  rw [fee,ResidualTransfer.fee,ha,hb,one_mul,← pair]
  rfl

set_option maxHeartbeats 4000000 in
lemma bound {g : ℝ} (hg : 1 ≤ g) (t : ℝ) :
    work (Fin n) (Fin d.d × w.B) - n*gain β r +
      t*(vertical M₀ n r N g+log 2) + fee d w g t ≤ budget d w g t := by
  have hu : size d.U ≤ n + size d.W := by
    simpa only [size,Nat.card_eq_fintype_card] using d.aspect
  rw [work_eq,fee_eq d w hg,budget,AT hg]
  unfold level floorCost baseCost
  have hv := PacketVolume.ordered d w
  have hy := mul_le_mul_of_nonneg_left hu (dist_nonneg (x:=M t) (y:=T g))
  unfold size at *
  linarith only [hv,hy]

end
end ErrorCost
end

section
namespace DiscrepancyBound
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement PacketCosts ProbeLists
open ArrayBudget HybridWords DecodedAction CornerBound
open ErrorCost (budget)
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ Z β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)
variable {ω : ℝ} {e : ℕ}

include s in
set_option maxHeartbeats 4000000 in
lemma box_bound (ht : 2*t ≤ ω) (hn : Nat.card (PacketVolume.Rect d w) ≤ p^e) :
    Fits p ω e (pads g t) (corners t (Fin n) (Fin N) (Fin d.d) w.B w.V) (pack (errors w))
      (work (Fin n) (Fin d.d × w.B) - n*ArrayBudget.gain β r +
        t*(vertical M₀ n r N g + log 2)) := by
  have : NeZero d.d := ⟨d.dp.ne'⟩
  have hg : 0 < g := zero_lt_one.trans_le s.far
  have hi : log (Fintype.card (Fin N)) ≤ β * Fintype.card (Fin n) * (g*ArrayBudget.rate r-ArrayBudget.rate r)/2 := by
    simpa only [Fintype.card_fin] using s.room
  have hc := PacketCosts.across w (rate_pos r) (mul_nonneg hg.le (rate_pos r))
    s.first s.last hi
  have hd := PacketCosts.up w
  rw [Fintype.card_fin] at hc
  simp only [Fintype.card_fin] at hd
  exact both s.nonneg ht hn hc (hd.mono (SymbolVolume.column d s)) (SymbolVolume.up_pos s)

include s in
set_option maxHeartbeats 4000000 in
lemma one (ht : 2*t ≤ ω) (hn : Nat.card (PacketVolume.Rect d w) ≤ p^e)
    (Δ : Decoder d w) (S : Tag N b → Matrix d.U d.W ℤ) :
    Fits p ω e (pads g t) ((idealDisp d g t).prod (Board.wire A (T g) (DecodedAction.Small d w)))
      (error d w Δ S) (budget d w g t) := by
  have hb := box_bound d w s ht hn
  exact (ResidualTransfer.bound (left d) (right d) Prod.fst (E:=GoodTerms.remainder w)
    (fun q => (S q).map Int.cast) Δ hb).mono (ErrorCost.bound d w s.far t)

end
end DiscrepancyBound
end

section
namespace TestBalance
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement ProbeLists WordComparison WordSizes DecodedAction
open ArrayBudget LocalStack
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)
variable (u : Data d g t m)

include s in
set_option maxHeartbeats 4000000 in
lemma covers :
    ErrorCost.budget d w g t + (m*u.q + buffer g t ζ) + tax g t +
      width (pads g t)*log (↑m+1) ≤
        ((↑m+1)*u.q+buffer g t ζ)+send g (Wide d w) m := by
  have hv := mul_le_mul_of_nonneg_right (Placement.upper s.far s.nonneg)
    (Real.log_nonneg (show (1:ℝ) ≤ ↑m+1 by simp))
  rw [ErrorCost.budget,send]
  unfold size
  linarith only [u.lower,s.cancel,hv]

set_option maxHeartbeats 4000000 in
lemma positive (hz : 0 < ζ) :
    0 ≤ ((↑m+1)*u.q+buffer g t ζ)+send g (Wide d w) m+tax g t := by
  have hw := tax_pos g t
  have hb := buffer_pos hz g t
  have hq := u.qpos
  have hl : 0 ≤ log (↑m+1) := Real.log_nonneg (by simp)
  have hc := Real.log_natCast_nonneg (Nat.card (Wide d w))
  have ht := dist_nonneg (x:=A) (y:=T g)
  unfold send
  positivity

include s in
set_option maxHeartbeats 4000000 in
lemma exceeds :
    ((↑m+1)*u.q+buffer g t ζ)+send g (Wide d w) m+tax g t + tax g t + 1 <
      charges.real (arena d g t m) (goal d u.i m) +
        dist A (T g)*log (Nat.card (DecodedAction.Small d w)) := by
  have hq := u.ideal
  rw [charges.qreal_int] at hq
  have hv := mul_le_mul_of_nonneg_left (PacketVolume.aspect d w)
    (dist_nonneg (x:=A) (y:=T g))
  unfold size at hv
  unfold IdealPrice.price at hq
  unfold send
  linarith only [u.upper,s.win,hq,hv]

end
end TestBalance
end

section
namespace SinglePacket
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement LocalStack ProbeLists
open DecodedAction ArrayBudget TestBalance
open WordComparison (tax send)
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {p : ℕ} [Fact p.Prime]
    (w : PacketWitness.Witness _ _ _ _ _ p d.S none d.R d.left d.right a k l r
      (DyadicPlan.unitSize r h) β)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)
variable (u : Data d g t m) {ω : ℝ} {e : ℕ}

include s in
set_option maxHeartbeats 4000000 in
theorem collision (hz : 0 < ζ) (hb : 0 ≤ β)
    (ht : 2*t ≤ ω) (hw : width (pads g t) ≤ ω)
    (hn : Nat.card (PacketVolume.Rect d w) ≤ p^e)
    (hx : Nat.card (PacketVolume.Trial d m) * Nat.card (DecodedAction.Small d w)^2 ≤ p^e)
    (hh : ∀ a : ℝ, Tight charges p (temp ω e) (withinSet (pads g t))
      (arena d g t m) (goal d u.i m) a →
      charges.real (arena d g t m) (goal d u.i m) ≤ a+1) : False := by
  have : NeZero m := ⟨s.step.ne'⟩
  obtain ⟨Δ,ho,hi⟩ := decoded d w u.i hb
  have her := DiscrepancyBound.one d w s ht hn Δ
  have hf := her (prior d u.i.val)
  have he := her (attach d u.i (d.S u.i none))
  rw [← ho] at hf
  rw [← hi] at he
  have u0 := u.plain
  have u1 := u.word m s.step (by omega)
  have u2 := u.word (m+1) (Nat.succ_pos m) le_rfl
  rw [charges.qval_int] at u0 u1 u2
  have huv := (Lift.power m (Lift.reduce (ρ:=temp ω e) (F:=withinSet (pads g t)) (p:=p) u0)).mono
    (le_add_of_nonneg_right (buffer_pos hz g t))
  have hv := Lift.reduce (ρ:=temp ω e) (F:=withinSet (pads g t)) (p:=p) u1
  have hl := Lift.reduce (ρ:=temp ω e) (F:=withinSet (pads g t)) (p:=p) u2
  rw [Nat.cast_add,Nat.cast_one] at hl
  exact (not_le.mpr (exceeds d w s u))
    (@WordComparison.compare F (Input d) (Column d) (Output d) (Tag N b) d.W d.U
      (DecodedAction.Small d w) (Wide d w) m g t _ _ _ _ _ _ _ _ _
      p e _ ω (ErrorCost.budget d w g t) (m*u.q+buffer g t ζ)
      (((m:ℝ)+1)*u.q+buffer g t ζ) _ (first d w) Δ
      (old d u.i.val) (target d u.i) (identity d u.i) hf he huv hv hl
      (covers d w s u) hh hw hx (positive d w u hz))

end
end SinglePacket
end

section
namespace RationalClash
noncomputable section
open Classical Ledger
open Real (log exp)
variable [F : Drawing]

open Placement LocalStack Filter
variable {b : Type} [Fintype b] {N n M₀ a k l r h : ℕ} {ζ Z β Λ v : ℝ}
    (d : PacketCore.ArrayData b M₀ a k l r h n N ζ ζ β Λ v)
variable {g t : ℝ} {m : ℕ} (s : ArrayBudget.Valid M₀ a k l r h n N m ζ β g t)

include s in
set_option maxHeartbeats 4000000 in
lemma conflict
    (hz : 0 < ζ) (hb : 0 ≤ β) (u : Data d g t m) : False := by
  obtain ⟨e,hev⟩ := d.packets
  let ω := max (2*t) (width (pads g t))
  have hz' := Tested.available ready.test ready.geom (temp_pos ω (1+e*n*2)) u.live
    (withinSet.inside (pads g t)) (arena d g t m)
  obtain ⟨z,hz'⟩ := eventually_atTop.1 hz'
  obtain ⟨p,hp',h,w,hw⟩ :=
    hev (max z (max (PacketVolume.panel d) (Nat.card (PacketVolume.Trial d m))))
  have hx := max_le_iff.mp hp'.le
  have hy := max_le_iff.mp hx.2
  have hP := hz' p hx.1 h.out
  have hd := PacketVolume.polynomial d w hw hy.1 hy.2
  exact SinglePacket.collision d w s u hz hb (le_max_left ..) (le_max_right ..)
    hd.1 hd.2 hP

end
end RationalClash
end

section
namespace DirectRows
noncomputable section
open Classical Ledger
open Real (log exp)

open SpacedRows MatrixSavings IntegerTests PatternModuli FreeRows
open PacketParameters PacketAssembly LocalStack

variable {I : Type} [Fintype I] {m M d A b n s T : ℕ} {θ : ℝ}
    {hk : 2*(8*(b+4+1)+16+(M+m+1)) ≤ Fintype.card I}

set_option maxHeartbeats 4000000 in
theorem compare (src : Source) (ha : 0 < A) (hd : 0 < d) (hn : Large d A n θ)
    (hb : 2 ≤ b) (hbr : b ≤ rdim I m) (hr : rdim I m+1 ≤ 130*b*(d+2))
    (ht : s+1 ≤ T) (hc : ∀ K N : ℕ, 0 < K → ∀ W Λ : ℝ, 0 < W → 1 ≤ Λ →
      Collection hk A n d K N s T θ W Λ) : False := by
  let ι := Fin s
  let B := Pattern I M
  let C := IntegerTests.budget (rdim I m) s
  let ζ := fraction A n
  have hz : 0 < ζ := (fraction_pos n ha).1
  let β : ℝ := 1/((limit ι C:ℝ)+1)
  have hp : 0 < β := by unfold β; positivity
  have hβ : β * limit ι C ≤ 1 := by
    rw [show β = 1/((limit ι C:ℝ)+1) from rfl,one_div,← div_eq_inv_mul]
    exact (div_le_one (by positivity)).mpr (by linarith)
  obtain ⟨r,hrr,h,K,g,t,F,S⟩ := BaseScale.choose src (MatrixRoutes.sizeFactor ι)
    (ratio ι C) (HubRoutes.lowFee ι (loss ι C)) (HubRoutes.roundFee ι (loss ι C))
    (PacketScales.need ι B C) ζ hp
  obtain ⟨k,hk'⟩ := exists_nat_gt ((PacketHeights.budget ι C r h:ℝ)/ζ)
  have hk0 : 0 < k := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hk')
  have hk1 : (PacketHeights.budget ι C r h:ℝ) ≤ ζ*k := by
    rw [mul_comm]
    exact ((div_lt_iff₀ hz).mp hk').le
  let α := SpacedRows.many I M m A n k
  let J₀ := T*Fintype.card α
  have ht' : 0 < T := by omega
  have hj : 0 < J₀ := Nat.mul_pos ht' Fintype.card_pos
  have hf : Fintype.card α ≤ J₀ := Nat.le_mul_of_pos_left _ ht'
  let D := cap I M m A n k s J₀
  have hD : 0 < D := ProbeSamples.ceiling_pos ..
  let j := 2^Fintype.card α*D
  have hA : D ≤ j := Nat.le_mul_of_pos_left _ (by positivity)
  have hj' := hD.trans_le hA
  obtain ⟨q,N,L⟩ := WordLength.choose (ScaleBounds.big S hj')
  have V := ScalePressure.valid S L hz hj'
  let W := max 1 (PacketHeights.floor α k r h)
  let Λ := BoundedLetter.gap (q+1) ζ
  let v := WordSizes.threshold B N j (q+1) ζ
  have hW : 0 < W := lt_max_of_lt_left zero_lt_one
  have hΛ : 1 ≤ Λ := BoundedLetter.gap_ge _ hz
  have rows := tests ha hd hn hb hbr hr hk0 hW hj (dvd_mul_right T (Fintype.card α)) hf
    (hc k N hk0 W Λ hW hΛ)
  have use : allowed α B (WittChart.Dim ι) C D J₀ k N r h ζ Λ := by
    rw [show WittChart.Dim ι = s from Fintype.card_fin _]
    exact rows
  obtain ⟨o⟩ := supply (PacketCore.setup hrr) hj' L.height hD hA hk0 hj hk1 hβ
    (PacketHeights.board_exists α D) use v
  let e := PacketCore.arrays L.height o
  obtain ⟨u⟩ := obtain_data e V hj' hz hp.le le_rfl le_rfl
  exact RationalClash.conflict e V hz hp.le u

end
end DirectRows
end

section
namespace DirectResults
noncomputable section
open Classical Finset Module ErdosSzemeredi.Corollaries.SumProduct
open scoped Pointwise

variable (src : Ledger.Source)
include src

set_option maxHeartbeats 4000000 in
theorem sparse : FreeRows.Sparse := by
  intro d A hd ha θ hθ _
  obtain ⟨n,hp,hn⟩ := MatrixSavings.exists_large d A hθ
  refine ⟨n,hp,?_⟩
  intro M m hm h
  let b := (M+1)^d + d + 16
  have hb : 2 ≤ b := by unfold b; omega
  have : NeZero (128*b) := ⟨by omega⟩
  have hk : 2*(8*(b+4+1)+16+((M+1)^d+m+1)) ≤ Fintype.card (Fin (128*b)) := by
    rw [Fintype.card_fin]
    unfold b
    omega
  obtain ⟨s,T,_,ht,hc⟩ := SpacedRows.collect h hk
  have hu := IntegerTests.dim_arith hb hm
  exact DirectRows.compare src ha hd hn hb hu.1 hu.2 ht hc

set_option maxHeartbeats 4000000 in
theorem short_lists : ListsToMixed.Short := FreeRows.short (sparse src)

set_option maxHeartbeats 4000000 in
theorem bounds : RealSumProduct.Mixed ∧ RealSumProduct.Iterated ∧
    RealSumProduct.Integers ∧ RealSumProduct.ClassicalBound := by
  obtain ⟨_,h,g⟩ := ListsToMixed.asymptotic_both (short_lists src)
  have hm := RealSumProduct.mixed h
  have hi := RealSumProduct.integers hm
  exact ⟨hm,RealSumProduct.iterated g,hi,RealSumProduct.classical_bound hi⟩

set_option maxHeartbeats 4000000 in
theorem mixed :
    ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℝ), (N₀:ℝ) ≤ N →
    (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C) :=
  (bounds src).1

set_option maxHeartbeats 4000000 in
theorem iterated :
    ∀ (d h : ℕ), 2 ≤ h → ∀ (ε : ℝ), 0 < ε → ∃ c : ℕ, 0 < c ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ A : Finset F, A.Nonempty →
    (#A:ℝ)^((h:ℝ)-ε) ≤ (c:ℝ)*max (#(sums h A):ℝ) (#(prods h A):ℝ) :=
  (bounds src).2.1

set_option maxHeartbeats 4000000 in
theorem integers :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (A B C : Finset ℤ) (N : ℝ),
    (N₀:ℝ) ≤ N → (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C) :=
  (bounds src).2.2.1

set_option maxHeartbeats 4000000 in
theorem erdos_szemeredi :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ A : Finset ℤ, N₀ ≤ #A →
    (#A:ℝ)^(2-ε) < max (#(A+A):ℝ) (#(A*A):ℝ) :=
  (bounds src).2.2.2

end
end DirectResults
end

section
namespace IndependentResults
noncomputable section
open Classical
open Finset Module ErdosSzemeredi.Corollaries.SumProduct
open scoped Pointwise

set_option maxHeartbeats 4000000 in
theorem bounds : RealSumProduct.Mixed ∧ RealSumProduct.Iterated ∧
    RealSumProduct.Integers ∧ RealSumProduct.ClassicalBound :=
  source_independent.elim DirectResults.bounds

set_option maxHeartbeats 4000000 in
theorem mixed :
    ∀ (d : ℕ) (ε : ℝ), 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℝ), (N₀:ℝ) ≤ N →
    (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C) :=
  bounds.1

set_option maxHeartbeats 4000000 in
theorem iterated :
    ∀ (d h : ℕ), 2 ≤ h → ∀ (ε : ℝ), 0 < ε → ∃ c : ℕ, 0 < c ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ A : Finset F, A.Nonempty →
    (#A:ℝ)^((h:ℝ)-ε) ≤ (c:ℝ)*max (#(sums h A):ℝ) (#(prods h A):ℝ) :=
  bounds.2.1

set_option maxHeartbeats 4000000 in
theorem integers :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ (A B C : Finset ℤ) (N : ℝ),
    (N₀:ℝ) ≤ N → (A.erase 0).Nonempty → B.Nonempty → (C.erase 0).Nonempty →
    (#A:ℝ) ≤ N → (#B:ℝ) ≤ N → (#C:ℝ) ≤ N →
    (#A:ℝ) * #B * N^(-ε) < #(A+B) ∨ (#A:ℝ) * #C * N^(-ε) < #(A*C) :=
  bounds.2.2.1

set_option maxHeartbeats 4000000 in
theorem erdos_szemeredi :
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ A : Finset ℤ, N₀ ≤ #A →
    (#A:ℝ)^(2-ε) < max (#(A+A):ℝ) (#(A*A):ℝ) :=
  bounds.2.2.2

end
end IndependentResults
end
