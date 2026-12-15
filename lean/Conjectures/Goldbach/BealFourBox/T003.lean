import Mathlib
import Conjectures.Goldbach.BealFourBox.B000
import Conjectures.Goldbach.BealFourBox.B001
import Conjectures.Goldbach.BealFourBox.B002
import Conjectures.Goldbach.BealFourBox.L003
import Conjectures.Goldbach.BealFourBox.N000
import Conjectures.Goldbach.BealFourBox.T001
import Conjectures.Goldbach.BealFourBox.T002
import Conjectures.Goldbach.OaiDec12B05ExtendedRiemannHypothesis.ArithPlace

/-
SPDX-License-Identifier: Apache-2.0
OpenAI/math, d8a83e95f2784780115951f4e26343f0de305676.
Adapted for v4.36.0 by cyanseek; files listed below combined,
scopes and dependencies adjusted, explicit proofs and data.
See https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/LICENSE
-/

-- OAI.NumberTheory.Beal.Degree.Span
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open OAI.Combinatorics
open Matrix Real
variable {K : Type} [Field K] {v : AbsoluteValue K ℝ}
variable {I : Type} {n : ℕ} {S : Subring K}
def Mixes (v : AbsoluteValue K ℝ) (S : Subring K) (G : I → GL (Fin n) K) : Prop :=
  ∀ i, Iso v (G i) ∧ ∀ a b, G i a b ∈ S
abbrev Mixers (v : AbsoluteValue K ℝ) (S : Subring K) (I : Type) (n : ℕ) :=
  {G : I → GL (Fin n) K // Mixes v S G}
theorem Mixes.mul {G H : I → GL (Fin n) K}
    (hg : Mixes v S G) (hv : IsNonarchimedean v) (hh : Mixes v S H) :
    Mixes v S (G * H) :=
  fun i => ⟨(hg i).1.mul hv (hh i).1, fun _ _ => by
    rw [Pi.mul_apply, Units.val_mul, Matrix.mul_apply]
    exact S.sum_mem (fun _ _ => S.mul_mem ((hg i).2 ..) ((hh i).2 ..))⟩
private theorem mat_mem (A : Matrix (Fin n) (Fin n) K) (ha : ∀ a b, A a b ∈ S)
    (d : ℕ) (a b : WeakComposition n d) : Homog.mat d A a b ∈ S := by
  let B : Matrix (Fin n) (Fin n) S := of fun i j => ⟨A i j, ha i j⟩
  change Homog.mat d (B.map S.subtype) a b ∈ S
  rw [← Homog.mat_map, Matrix.map_apply]
  exact (Homog.mat d B a b).property
theorem rep_iso [Fintype I] [DecidableEq I] (O : Subring K)
    (ho : ∀ x, x ∈ O ↔ v x ≤ 1)
    (d : I → ℕ) (G : I → GL (Fin n) K) (hg : ∀ i, Iso v (G i)) :
    Iso v (rep d G) := by
  have h (H : I → GL (Fin n) K) (hh : ∀ i, Size v (H i) 1) : Size v (rep d H) 1 := by
    intro a b
    rw [← ho, rep_apply]
    exact O.prod_mem (fun i _ => mat_mem _ (fun p q => (ho _).mpr (hh i p q)) _ _ _)
  refine ⟨h G (fun i => (hg i).1), ?_⟩
  rw [← map_inv]
  exact h _ (fun i => (hg i).2)
private theorem mixes_involution (hs : ∀ x ∈ S, v x ≤ 1)
    (A : Matrix (Fin n) (Fin n) K) (ha : A*A = 1) (hm : ∀ i j, A i j ∈ S) :
    ∃ G : Mixers v S I n, ∀ i, (G.val i).val = A := by
  let U : GL (Fin n) K := ⟨A,A,ha,ha⟩
  have h : Size v U 1 := fun i j => hs _ (hm i j)
  exact ⟨⟨fun _ => U, fun _ => ⟨⟨h,h⟩,hm⟩⟩, fun _ => rfl⟩
private theorem hub_actions [NeZero n] (hs : ∀ x ∈ S, v x ≤ 1) :
    ∃ G H : Mixers v S I n, (∀ i a, G.val i a 0 = 1) ∧ (∀ i a, H.val i 0 a = 1) := by
  let A : Matrix (Fin n) (Fin n) K :=
    of fun i j =>
      (if 0 = j then 1 + (if i = 0 then 1 else 0) else 0) - (if i = j then 1 else 0)
  have am i j : A i j ∈ S := by
    simp only [A, of_apply]
    apply S.sub_mem
    · split
      · apply S.add_mem S.one_mem
        split <;> simp
      · exact S.zero_mem
    · split <;> simp
  have aa : A*A = 1 := by
    have row j : A 0 j = if 0 = j then 1 else 0 := by by_cases h : 0 = j <;> simp [A,h]
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    conv_lhs => enter [2,k,1]; unfold A; rw [of_apply]
    simp only [sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul, one_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [row]
    simp [A]
  have col i : A i 0 = 1 := by simp [A]
  obtain ⟨G,hg⟩ := mixes_involution (I := I) hs A aa am
  obtain ⟨H,hh⟩ := mixes_involution (I := I) hs Aᵀ
    (by rw [← transpose_mul, aa, transpose_one]) (fun _ _ => am ..)
  exact ⟨G,H,by simp [hg,col], by simp [hh,col]⟩
private theorem diag_action (hv : IsNonarchimedean v)
    (x : I → Fin n → K) (hx : ∀ i j, x i j ∈ S ∧ v (x i j) = 1) :
    ∃ G : Mixers v S I n, ∀ i, (G.val i).val = diagonal (x i) := by
  let D i := dia fun j => Units.mk0 (x i j) (v.pos_iff.mp (by rw [(hx i j).2]; norm_num))
  have hd i : (D i).val = diagonal (x i) := rfl
  refine ⟨⟨D,fun i => ⟨Iso.mk hv ?_ ?_, ?_⟩⟩,hd⟩
  · intro j k
    rw [hd, diagonal_apply]
    split
    · exact (hx i j).2.le
    · simp
  · rw [hd, det_diagonal, map_prod]
    exact Finset.prod_eq_one fun j _ => (hx i j).2
  · intro j k
    rw [hd, diagonal_apply]
    split
    · exact (hx i j).1
    · exact S.zero_mem
variable [Fintype I] [DecidableEq I]
variable (hv : IsNonarchimedean v)
variable (hs : ∀ x ∈ S, v x ≤ 1)
variable {a : ℝ} (ha : 0 < a) (hu : ∃ uniformizer ∈ S, v uniformizer = exp (-a))
variable (d : I → ℕ)
include hv hs ha hu
private theorem select (c : Keys n d → K) {b : ℝ}
    (hc : ∀ (G : I → GL (Fin n) K) (w : Keys n d → K), Mixes v S G →
      (rep d G).val = diagonal w → v (∑ i, c i * w i) ≤ exp b)
    (m : Keys n d) :
    v (c m) ≤ exp (b + 2*a*∑ i, (d i:ℝ)) := by
  rw [← Nat.cast_sum]
  refine interpolate hv hs ha hu (fun i (j : I × Fin n) => (i j.1).val j.2)
    ?_ _ ?_ c ?_ m
  · intro i k h
    exact funext fun j => Subtype.ext (funext fun l => congrFun h (j,l))
  · intro i
    rw [Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun j _ => (i j).property
  · intro x hx
    obtain ⟨G,hg⟩ := diag_action hv (fun i j => x (i,j)) (fun i j => hx (i,j))
    simp_rw [Fintype.prod_prod_type]
    exact hc _ _ G.property (rep_diagonal d _ _ hg)
private theorem pick
    (z : Keys n d → Keys n d → K) {b : ℝ}
    (hz : ∀ G : Mixers v S I n, v (∑ i, ∑ j, z i j * rep d G.val i j) ≤ exp b)
    (m l h : Keys n d) (G H : Mixers v S I n) :
    v (z m l * (rep d G.val m h * rep d H.val h l)) ≤ exp (b + 6*a*∑ i, (d i:ℝ)) := by
  let δ := 2*a*∑ i, (d i:ℝ)
  have row F (hf : Mixes v S F) :
      v (∑ j, z m j * rep d F m j) ≤ exp (b + δ) := by
    refine select hv hs ha hu d (fun i => ∑ j, z i j * rep d F i j) ?_ m
    intro D w hd he
    apply le_trans _ (hz ⟨_, hd.mul hv hf⟩)
    dsimp only
    rw [map_mul, Units.val_mul, he]
    refine le_of_eq (congrArg v (Finset.sum_congr rfl fun i _ => ?_))
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [diagonal_mul, mul_assoc, mul_comm (w i)]
  have col F (hf : Mixes v S F) :
      v (z m l * rep d F m l) ≤ exp (b + δ + δ) := by
    refine select hv hs ha hu d (fun j => z m j * rep d F m j) ?_ l
    intro D w hd he
    apply le_trans _ (row _ (hf.mul hv hd))
    rw [map_mul, Units.val_mul, he]
    simp [mul_assoc]
  rw [show b + 6*a*∑ i, (d i:ℝ) = b + δ + δ + δ by unfold δ; ring]
  refine select hv hs ha hu d (fun i => z m l * (rep d G.val m i * rep d H.val i l)) ?_ h
  intro D w hd he
  apply le_trans _ (col _ (G.property.mul hv (hd.mul hv H.property)))
  rw [map_mul (rep d), map_mul (rep d), Units.val_mul, Units.val_mul, he, Matrix.mul_apply, Finset.mul_sum]
  refine le_of_eq (congrArg v (Finset.sum_congr rfl fun i _ => ?_))
  rw [diagonal_mul]
  ring
theorem rep_span [CharZero K] [NeZero n] {p : ℕ} (hp : p.Prime) (hl : v p < 1)
    {t : ℝ} (ht : 0 < t) :
    SpanTest v (fun G : Mixers v S I n => rep d G.val)
      (∑ i, (6*a*d i - (n*t + d i / t) * log (v p))) := by
  intro z b hz m l
  obtain ⟨G,H,hg,hh⟩ := hub_actions (I := I) (n := n) hs
  let h : Keys n d := fun i => Homog.hub (d i)
  have left : rep d G.val m h = 1 := by
    rw [rep_apply]
    exact Finset.prod_eq_one fun i _ => Homog.toHub _ _ (hg i) _
  have right : exp (∑ i, (n*t + d i / t) * log (v p)) ≤ v (rep d H.val h l) := by
    rw [rep_apply, map_prod, exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    intro i _
    rw [show h i = Homog.hub (d i) from rfl, Homog.fromHub _ _ (hh i)]
    simpa only [Finset.card_univ, Fintype.card_fin, WeakComposition.sum_val] using
      av_multinomial hv hp hl Finset.univ (l i).val ht
  have e := pick hv hs ha hu d z hz m l h G H
  rw [left, one_mul, map_mul] at e
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← add_sub_assoc, exp_sub, le_div_iff₀ (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left right (v.nonneg _)).trans e
end OAI.NumberTheory.Beal.Degree
end
end
end

-- OAI.NumberTheory.Beal.Degree.OrdinaryDeterminant
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Cone Real Matrix
open scoped BigOperators
variable {L : PriceModel} {X I J : Type} {n : ℕ}
theorem close_mul {K : Type} [Field K] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v)
    {M : GL (Fin n) K} (hm : Iso v M) {x y : Fin n → K} {t : ℝ}
    (ht : 0 ≤ t) (h : ∀ r, v (x r - y r) ≤ t) (r : Fin n) :
    v ((M.val *ᵥ x) r - (M.val *ᵥ y) r) ≤ t := by
  rw [← Pi.sub_apply, ← mulVec_sub]
  unfold mulVec dotProduct
  refine av_sum_le hv ht (fun i _ => ?_)
  rw [map_mul]
  exact (mul_le_of_le_one_left (v.nonneg _) (hm.1 _ _)).trans (h i)
namespace Scene
variable [Finite X] (C : Scene L X I J)
def Symmetry (q : ℝ) (S : Subring L.K) : Prop :=
  ∀ (n : ℕ) (G : Mixers L.av S I n),
    ∃ e : Equiv.Perm (Fin n → X), copies C.base n ≤ (copies C.base n).comap e ∧
      ∀ x i r, L.av (((G.val i).val *ᵥ C.data n x i) r - C.data n (e x) i r) ≤ exp (-q)
variable {C} {q : ℝ} {S : Subring L.K} {w : Data L X I n}
variable [Fintype I] [DecidableEq I]
theorem Symmetry.act (h : C.Symmetry q S) (hw : C.Near q w)
    (s : I → J → ℝ) (d : J → I → ℕ) (G : Mixers L.av S I n) :
    ∃ w' : {w : Data L X I n // C.Near q w}, ∃ e : Equiv.Perm (Fin n → X),
      ((C.stage n).c.comap e).Sim L.int (C.stage n).c ∧
      ∀ j x, (block s d w).act (fun j => rep (d j) G.val) j x =
        block s d w'.val j (e x) := by
  obtain ⟨e,he,hg⟩ := h n G
  let m i := (G.val i).val
  let w' : Data L X I n := fun x i => m i *ᵥ w (e.symm x) i
  have ne : C.Near q w' := by
    intro y i r
    obtain ⟨x,rfl⟩ := e.surjective y
    unfold w'
    rw [e.symm_apply_apply, ← sub_add_sub_cancel _ ((m i *ᵥ C.data n x i) r)]
    exact (L.ultra _ _).trans (max_le
      (close_mul L.ultra (G.2 i).1 (exp_pos _).le (hw x i) _) (hg x i r))
  have g := C.stage_gen n
  refine ⟨⟨w',ne⟩,e,(g.le_iff (g.comap e)).mp he,fun j x => ?_⟩
  rw [Lines.act, block_eq, block_eq, rep_action]
  simp [w',m,mulVec_smul]
end Scene
variable [Fintype I] [DecidableEq I] [NeZero n]
def mean (d : I → ℕ) (n : ℕ) [NeZero n] (g : (I → ℕ) → ℝ) : ℝ :=
  𝔼 m : Keys n d, g (parts m 0)
theorem expect_gain (d : I → ℕ) (g : (I → ℕ) → ℝ) (r : Fin n) :
    (𝔼 m : Keys n d, g (parts m r)) = mean d n g := by
  let σ := Equiv.swap 0 r
  let f (m : Keys n d) : Keys n d := fun i =>
    ⟨(m i).val ∘ σ, (Equiv.sum_comp σ (m i).val).trans (m i).property⟩
  have inv : Function.Involutive f := fun m => funext fun i =>
    Subtype.ext (funext fun r => by simp [f,σ])
  refine Fintype.expect_equiv (Function.Involutive.toPerm f inv) _ _ fun m => ?_
  change g (parts m r) = g (parts m (σ 0))
  rw [Equiv.swap_apply_left]
namespace Scene
theorem lcd_mat (d : J → I → ℕ) (g : J → (I → ℕ) → ℝ) (j : J) :
    lcd L.av (mat L g n d j) / Fintype.card (Keys n (d j)) = n * mean (d j) n (g j) := by
  rw [mat, lcd_dia, ← Fintype.expect_eq_sum_div_card]
  simp only [factor, sp_prod]
  rw [Finset.expect_sum_comm]
  simp [sp, expect_gain]
variable [Finite X] [Nonempty X] [Fintype J] [Costs] [CharZero L.K]
variable {C : Scene L X I J} {s : I → J → ℝ} {d : J → I → ℕ}
def loss (n : ℕ) (d : I → ℕ) (a t w : ℝ) : ℝ :=
  (∑ i, (6*a*d i - (n*t + d i / t) * w)) / n
theorem Good.gain {q ε a t : ℝ}
    (h : C.Good s ε n d)
    (hq : 0 < q) {S : Subring L.K} (hs : S ≤ L.int)
    (sym : C.Symmetry q S)
    (ha : 0 < a) (hu : ∃ x ∈ S, L.av x = exp (-a))
    {p : ℕ} (hp : p.Prime) (hl : L.av p < 1)
    (ht : 0 < t)
    (M : J → Leg L X) (g : J → (I → ℕ) → ℝ)
    (load : ∀ j, Load (M j) C.z (net s g j))
    (hm : ∀ j, Monotone (net s g j)) :
    (C.body (C.raw s)).ord - ε +
      ∑ j, (mean (d j) n (g j) - loss n (d j) a t (log (L.av p))) ≤
    (C.body M).ord + budget I C.d C.h q := by
  have nw : C.Near q (C.data n) := by
    intro x i r
    simpa [data] using (exp_pos (-q)).le
  have b := (C.stage n).det
    (fun w : {w : Data L X I n // C.Near q w} => block s d w.val)
    (fun G : Mixers L.av S I n => fun j => rep (d j) G.val)
    (fun G j => rep_iso L.int (fun _ => Iff.rfl) _ _ (fun i => (G.2 i).1))
    (fun w G => sym.act w.2 s d G)
    _ (fun j => rep_span L.ultra (fun _ hx => hs hx) ha hu (d j) hp hl ht)
    (mat L g n d) ⟨_,nw⟩ h
    (fun w => Near.val_bound w.2 hq M load hm d)
  simp_rw [lcd_mat] at b
  have pn : 0 < (n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [← mul_le_mul_iff_right₀ pn, mul_add, Finset.mul_sum]
  simp only [mul_sub (n:ℝ) (mean _ n _), loss, mul_div_cancel₀ _ pn.ne']
  exact b
end Scene
end OAI.NumberTheory.Beal.Degree
end
end
end

-- OAI.NumberTheory.Beal.Degree.Rear
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree.Rear
open Cone Body Real Matrix
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p) (k : LocalModel.ι B)
private theorem action {n : ℕ} (G : GL (Fin n) B)
    (h : Iso L.av G) (m : ∀ r s, G r s ∈ L.S k) :
    ∃ e : Equiv.Perm (Fin n → L.R k), ∀ x r,
      L.av ((G.val *ᵥ (L.lift k ∘ x)) r - L.lift k (e x r)) ≤ L.threshold k := by
  let z x := G.val *ᵥ (L.lift k ∘ x)
  have hz x r : z x r ∈ L.S k := by
    unfold z mulVec dotProduct
    exact (L.S k).sum_mem (fun s _ => (L.S k).mul_mem (m r s) (L.lift_mem (x s)))
  let f x := L.red k ∘ z x
  have hf : Function.Injective f := by
    intro x y he
    funext r
    rw [← L.red_lift (x r), ← L.red_lift (y r),
      L.red_eq_iff (L.lift_mem _) (L.lift_mem _)]
    have b s := (L.red_eq_iff (hz x s) (hz y s)).mp (congrFun he s)
    simpa [z] using close_mul L.ultra h.inv (L.threshold_pos k).le b r
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf), ?_⟩
  intro x r
  exact (L.red_eq_iff (hz x r) (L.lift_mem (f x r))).mp (L.red_lift _).symm
variable {I J : Type} [Fintype I]
def rows (S : I → Sector) : Rows (I → L.R k) where
  ι := I
  tag := S
  α _ := L.R k
  equiv := .refl _
variable (S : I → Sector) (d : Plane) (h : J → Plane) (r : ℝ)
def scene : Scene L.lab (I → L.R k) I J where
  c := view L.lab ((rows L k S).backs r)
  h := h
  z i x := L.lift k (x i)
  d := d
  int _ _ := L.lift_av _
theorem symmetry {q : ℝ} (hq : L.threshold k ≤ exp (-q)) :
    (scene L k S d h r).Symmetry q (L.S k) := by
  intro n G
  choose g hg using fun i => action L k (G.val i) (G.2 i).1 (G.2 i).2
  let c := Equiv.piComm (fun (_ : Fin n) (_ : I) => L.R k)
  let e := c.trans ((Equiv.piCongrRight g).trans c.symm)
  refine ⟨e,?_,fun x i s => (hg i _ s).trans hq⟩
  rw [Scene.copies_base, comap_add, comap_tap]
  apply add_le_add _ (tap_mono _ _ (fun _ _ he => e.injective he))
  simp only [copies, scene, comap_view, ← view_join]
  apply view_mono
  intro a x y he s a' ha i hi
  have ee : c x i = c y i :=
    (g i).injective (funext fun t => he t a' ha i hi)
  exact congrFun ee s
variable [Fintype J]
def front (M : J → Leg L.lab (I → L.R k)) : Body L.lab (I → L.R k) :=
  tap L.lab d id + ∑ j, (M j).atSite (h j)
def cost (M : J → Leg L.lab (I → L.R k)) : ℝ :=
  (front L k d h M).cost (.pi fun i => Env.atom (S i) _)
open Filter Topology
theorem tendsto [Costs] (M : J → Leg L.lab (I → L.R k)) :
    Tendsto (fun r => ((scene L k S d h r).body M).ord - r * (rows L k S).base)
      atTop (𝓝 (cost L k S d h M)) := by
  have hF : (front L k d h M).Sep := (sep_tap _).add_right _
  refine (Costs.tendsto_cost (rows L k S) hF).congr ?_
  intro r
  simp only [Scene.body, Scene.base, scene, backed, front]
  rw [add_comm (_ + _) (view ..), add_assoc]
def oneBody (s : J → ℝ) : Body L.lab (L.R k) :=
  tap L.lab d id + ∑ j, (Leg.power L.lab (L.lab.scl (s j) • L.lift k)).atSite (h j)
theorem cost_raw [Costs] (s : I → J → ℝ) (hs : 0 ≤ s) :
    cost L k S d h ((scene L k S d h r).raw s) =
      ∑ i, (oneBody L k d h (s i)).cost (Env.atom (S i) _) := by
  have hb (i) : (oneBody L k d h (s i)).Sep := (sep_tap _).add_right _
  rw [cost, ← Costs.cost_pi _ hb]
  congr 1
  simp only [front, Scene.raw, Leg.place_sum, oneBody, comap_add, comap_sum, comap_tap,
    Function.id_comp, Leg.comap_atSite, Finset.sum_add_distrib, tap_pi]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Leg.comap_power]
  · rfl
  · exact fun x => L.int.mul_mem (L.lab.scl_mem_int.mpr (hs i j)) (L.lift_av x)
end OAI.NumberTheory.Beal.Degree.Rear
end
end
end

-- OAI.NumberTheory.Beal.Degree.ExposedDeterminant
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open Filter Topology Cone Real
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable {Ω I J : Type} [Fintype I] [Fintype J]
theorem cost_plain [Costs] (u : Ultrafilter Ω) (L : Ω → LocalModel B p) (b : Ω → ℝ)
    (rate : Rate u L b)
    (S : I → Sector) (d : Plane) (h : J → Plane)
    (s : I → J → ℝ) (hs : 0 ≤ s) :
    multiCost u L S d h (plain L b s) =
      ∑ i, oneCost u L b (S i) d h (s i) := by
  unfold multiCost oneCost
  rw [← Asymptotic.mk_sum]
  apply Asymptotic.mk_congr
  apply (eventually_tensor _ _).mpr
  filter_upwards [rate.1.eventually (eventually_ge_atTop 0)] with ω hb
  exact Eventually.of_forall fun k =>
    Rear.cost_raw (L ω) k S d h 0 (fun i j => s i j / b ω)
      (fun i j => div_nonneg (hs i j) hb)
private theorem expose {X : Type} {u : Filter X}
    (A : X → ℝ) {a : ℝ} {f : ℝ → ℝ} (hf : HasDerivAt f (-a) 0) (h0 : f 0 = 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), ∃ r : X → ℝ,
      Tendsto r u (𝓝 (f t)) ∧ ∀ᶠ x in u, -(A x) * t ≤ r x) :
    Tendsto A u (𝓝 a) := by
  rw [tendsto_order]
  constructor
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_right).2 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : 0 < t), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (div_lt_iff₀ hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_iff_left₀ hp).mp (hx.trans_lt hxe))
  · intro b hb
    have e := (tendsto_order.mp hf.tendsto_slope_zero_left).1 _ (neg_lt_neg hb)
    obtain ⟨t, ht, (hp : t < 0), r, hr, he⟩ :=
      (e.and ((eventually_mem_nhdsWithin).and (h.filter_mono nhdsWithin_le_nhds))).exists
    have fh : f t < -b*t := (lt_div_iff_of_neg hp).mp (by simpa [h0,div_eq_inv_mul] using ht)
    filter_upwards [he, (tendsto_order.mp hr).2 _ fh] with x hx hxe
    exact neg_lt_neg_iff.mp ((mul_lt_mul_right_of_neg hp).mp (hx.trans_lt hxe))
structure Trial (B : Type) [Field B] [CharZero B] (p : Nat.Primes)
    (Ω I J : Type) [Fintype J] [DecidableEq J] where
  u : Ultrafilter Ω
  L : Ω → LocalModel B p
  b : Ω → ℝ
  rate : Rate u L b
  S : I → Sector
  d : Plane
  h : J → Plane
  s : I → J → ℝ
  hs : ∀ i j, 0 < s i j
  a : I → J → ℝ
  ex : ∀ i, Exposed u L b (S i) d h (s i) (a i)
namespace Trial
abbrev Sample (B Ω : Type) := (Ω × LocalModel.ι B) × ℝ
abbrev rear : Ultrafilter ℝ := Ultrafilter.of atTop
variable [DecidableEq J] (T : Trial B p Ω I J)
section
omit [Fintype I]
abbrev full : Ultrafilter (Sample B Ω) :=
  tensor (flat B T.u) rear
theorem tendsto_flat :
    Tendsto (fun z : Sample B Ω => z.1) T.full (flat B T.u) := by
  refine tendsto_def.mpr (fun s h => (eventually_tensor ..).mpr ?_)
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun _ => hi
theorem tendsto_outer :
    Tendsto (fun z : Sample B Ω => z.1.1) T.full T.u := by
  refine tendsto_def.mpr (fun s h => (eventually_tensor ..).mpr ((eventually_tensor ..).mpr ?_))
  filter_upwards [h] with i hi
  exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => hi
abbrev zoom (z : Sample B Ω) := T.b z.1.1
theorem large : Tendsto T.zoom T.full atTop := T.rate.1.comp T.tendsto_outer
theorem pos : ∀ᶠ z in T.full, 0 < T.zoom z :=
  T.large.eventually (eventually_gt_atTop 0)
abbrev scores (ω : Ω) : I → J → ℝ := fun i j => T.s i j / T.b ω
end
abbrev scene (z : Sample B Ω) := Rear.scene (T.L z.1.1) z.1.2 T.S T.d T.h z.2
abbrev raw := plain T.L T.b T.s
abbrev cost (M : Legs J I T.L) := multiCost T.u T.L T.S T.d T.h M
def diff (M : Legs J I T.L) (z : Sample B Ω) :=
  ((T.scene z).body (M z.1)).ord - ((T.scene z).body (T.raw z.1)).ord
variable [Costs]
theorem diff_outer (M : Legs J I T.L) :
    Asymptotic.outer _ rear (T.cost M - T.cost T.raw) = Asymptotic.mk T.full (T.diff M) := by
  unfold cost multiCost
  rw [← Asymptotic.mk_sub, ← Asymptotic.pack_const]
  refine Eq.trans ?_ (Asymptotic.pack_mk _ _ (fun i r => T.diff M (i,r)))
  congr 1
  funext i
  symm
  rw [Asymptotic.mk_eq_const]
  have t := Rear.tendsto (T.L i.1) i.2 T.S T.d T.h
  refine (((t (M i)).sub (t (T.raw i))).mono_left (Ultrafilter.of_le _)).congr ?_
  intro r
  exact sub_sub_sub_cancel_right ..
structure Report (I J : Type) where
  n : ℕ
  [nz : NeZero n]
  D : J → I → ℕ
instance instReportNZ {I J : Type} (r : Report I J) : NeZero r.n := r.nz
instance : Nonempty (Report I J) := ⟨⟨1,0⟩⟩
def Valid (r : Sample B Ω → Report I J) : Prop :=
  ∀ᶠ z in T.full, (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) (r z).n (r z).D
theorem valid : ∃ r, T.Valid r := by
  have e : ∀ᶠ z in T.full, ∃ r : Report I J,
      (T.scene z).Good (T.scores z.1.1) (1/T.zoom z) r.n r.D := by
    filter_upwards [T.pos] with z hz
    obtain ⟨n,hn,D,hd⟩ := (T.scene z).good (s := T.scores z.1.1)
      (fun i j => div_nonneg (T.hs i j).le hz.le) (one_div_pos.mpr hz)
    let : NeZero n := ⟨hn.ne'⟩
    exact ⟨⟨n,D⟩,hd⟩
  refine ⟨fun z => Classical.epsilon _, e.mono fun z hz => Classical.epsilon_spec hz⟩
variable {T} {r : Sample B Ω → Report I J}
def Report.frac (r : Report I J) (b : ℝ) (j : J) (i : I) : ℝ :=
  (r.D j i : ℝ)/r.n/b
theorem Valid.scale (hr : T.Valid r) (i : I) (j : J) :
    Tendsto (fun z => (r z).frac (T.zoom z) j i) T.full (𝓝 (T.a i j)) := by
  classical
  obtain ⟨f,hf,h⟩ := T.ex i j
  have h0 : f 0 = 0 := by
    have e := h.self_of_nhds
    simp at e
    exact Asymptotic.const_eq_zero.mp e.symm
  apply expose _ hf h0
  have pos := T.hs i j
  filter_upwards [h, le_mem_nhds (neg_lt_zero.mpr pos)] with t ht ht'
  let s := T.s + Pi.single i (Pi.single j t)
  have hs : 0 ≤ s := by
    intro u v
    have := T.hs u v
    by_cases hi : u = i
    · by_cases hj : v = j
      · subst u v
        simpa [s] using (neg_le_iff_add_nonneg'.mp ht')
      simpa [s,hi,hj] using this.le
    simpa [s,hi] using this.le
  let M := plain T.L T.b s
  have eq : T.cost M - T.cost T.raw = Asymptotic.const _ (f t) := by
    rw [cost, cost, cost_plain _ _ _ T.rate _ _ _ _ hs,
      cost_plain _ _ _ T.rate _ _ _ _ (fun u v => (T.hs u v).le),
      ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simpa [s] using ht
    · intro u _ hu; simp [s,hu]
  have lim : Tendsto (T.diff M) T.full (𝓝 (f t)) := by
    rw [← Asymptotic.mk_eq_const, ← T.diff_outer, eq, Asymptotic.outer_const]
  refine ⟨_, add_zero (f t) ▸ lim.add (T.large.const_div_atTop 1), ?_⟩
  filter_upwards [hr, T.pos] with z hz hp
  dsimp only [diff]
  rw [sub_add, le_sub_iff_add_le']
  have p := hz.perturb (t := fun i j => s i j / T.zoom z)
    (fun i j => div_nonneg (hs i j) hp.le)
  apply le_trans _ p
  refine add_le_add le_rfl ?_
  simp only [scores, zoom, s, Pi.add_apply, add_div, sub_add_cancel_left]
  rw [Finset.sum_comm, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Pi.single_eq_same, Finset.sum_eq_single_of_mem j (Finset.mem_univ _)]
    · rw [Pi.single_eq_same, Report.frac]
      exact le_of_eq (by ring)
    · intro x _ h; simp [h]
  · intro x _ h; simp [h]
variable (T)
abbrev cut (z : Sample B Ω) := 1 / (T.zoom z)^2
abbrev logp (z : Sample B Ω) := log ((T.L z.1.1).av p.val)
def loss (r : Sample B Ω → Report I J) (j : J) (z : Sample B Ω) :=
  Scene.loss (r z).n ((r z).D j) (T.cut z) √(T.zoom z) (T.logp z)
omit [Fintype I] [Costs] in
private theorem squeeze :
    Tendsto (fun z => √(T.zoom z) * T.logp z) T.full (𝓝 0) := by
  obtain ⟨C,hC⟩ := T.rate.2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    ((tendsto_sqrt_atTop.comp T.large).const_div_atTop (-C))
    (tendsto_const_nhds (x := (0:ℝ))) ?_ ?_
  · filter_upwards [T.pos, T.tendsto_outer.eventually hC] with z hz h
    rw [Function.comp_apply, div_le_iff₀' (sqrt_pos.mpr hz),
      ← mul_assoc, mul_self_sqrt hz.le, neg_le]
    simpa only [mul_neg] using h
  · exact Eventually.of_forall fun z => mul_nonpos_of_nonneg_of_nonpos
      (sqrt_nonneg _) (log_nonpos ((T.L _).av_p_pos.le) ((T.L _).av_p_lt.le))
variable {T} in
theorem Valid.loss (hr : T.Valid r) (j : J) :
    Tendsto (T.loss r j) T.full (𝓝 0) := by
  have one (i : I) : Tendsto (fun z =>
      6 / T.zoom z * (r z).frac (T.zoom z) j i -
        (√(T.zoom z) * T.logp z) * (1 + (r z).frac (T.zoom z) j i))
      T.full (𝓝 0) := by
    simpa only [zero_mul, sub_self] using
      ((T.large.const_div_atTop 6).mul (hr.scale i j)).sub
        (T.squeeze.mul ((hr.scale i j).const_add 1))
  have h := tendsto_finsetSum Finset.univ (fun i _ => one i)
  rw [Finset.sum_const_zero] at h
  apply h.congr'
  filter_upwards [T.pos] with z hz
  have hn : 0 < ((r z).n:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [Trial.loss, Scene.loss, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold cut Report.frac
  field_simp
  have eq := sq_sqrt hz.le
  generalize √(T.zoom z) = t at eq ⊢
  rw [← eq]
  ring
omit [Costs] in
theorem wire : Tendsto (fun z => Scene.budget I T.d T.h (T.zoom z)) T.full (𝓝 0) := by
  simpa [Scene.budget] using tendsto_finsetSum Finset.univ
    (fun j _ => tendsto_finsetSum (Finset.univ (α := I)) (fun _ _ =>
      (boseCost_tendsto_atTop (dist T.d (T.h j))).comp T.large))
omit [Costs] [Fintype I] in
private theorem eventually_ok : ∀ᶠ z in T.full,
    let L := T.L z.1.1
    L.threshold z.1.2 ≤ exp (-T.zoom z) ∧
    ∃ x ∈ L.S z.1.2, L.av x = exp (-T.cut z) := by
  refine (eventually_tensor _ _).mpr ((eventually_tensor _ _).mpr ?_)
  filter_upwards [T.rate.1.eventually (eventually_gt_atTop 0)] with ω hb
  obtain ⟨x,hx⟩ := (T.L ω).onto _ (exp_pos (-(1 / (T.b ω)^2)))
  have hxO := (T.L ω).mem_O_of_lt (x := x) (by rw [hx, exp_lt_one_iff, neg_lt_zero]; positivity)
  filter_upwards [(T.L ω).eventually_mem_S hxO,
    (T.L ω).tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-T.b ω)))] with i hi he
  exact Eventually.of_forall fun _ => ⟨he,x,hi,hx⟩
theorem gain [DecidableEq I]
    (M : Legs J I T.L)
    (g : Ω → J → (I → ℕ) → ℝ) (G : J → (ℝ × (I → ℝ)) → ℝ)
    (ct : ∀ j, ContinuousAt (G j) (0, fun i => T.a i j))
    (bonus : Bonus T.u T.L T.b T.s M g)
    (ok : ∀ᶠ ω in T.u, ∀ j,
      Monotone (net (T.scores ω) (g ω) j) ∧
      ∀ (d : I → ℕ) (n : ℕ) [NeZero n],
        G j (1/T.b ω, fun i => (d i:ℝ)/n/T.b ω) ≤ mean d n (g ω j)) :
    Asymptotic.const _ (∑ j, G j (0, fun i => T.a i j)) ≤ T.cost M - T.cost T.raw := by
  obtain ⟨r,hr⟩ := T.valid
  let target j := G j (0, fun i => T.a i j)
  let term j z := G j (1/T.zoom z, (r z).frac (T.zoom z) j) - T.loss r j z
  have lim j : Tendsto (term j) T.full (𝓝 (target j)) := by
    rw [← sub_zero (target j)]
    exact ((ct j).tendsto.comp ((T.large.const_div_atTop 1).prodMk_nhds
      (tendsto_pi_nhds.mpr (fun i => hr.scale i j)))).sub (hr.loss j)
  have t := ((tendsto_finsetSum _ (fun j (_ : j ∈ Finset.univ) => lim j)).sub
    (T.large.const_div_atTop 1)).sub T.wire
  rw [sub_zero, sub_zero] at t
  change Asymptotic.const _ (∑ j, target j) ≤ _
  rw [← Asymptotic.outer_le (v := rear), Asymptotic.outer_const, diff_outer,
    ← Asymptotic.mk_eq_const.mpr t]
  apply Asymptotic.mk_mono
  filter_upwards [hr, T.pos, T.tendsto_flat.eventually bonus, T.tendsto_outer.eventually ok,
    T.eventually_ok] with z hz hp bonus ok he
  rw [diff, sub_le_iff_le_add, sub_add_eq_add_sub, le_sub_iff_add_le,
    sub_add_eq_add_sub, add_comm (∑ _, _), ← sub_add_eq_add_sub]
  let L := T.L z.1.1
  let : CharZero L.lab.K := inferInstanceAs (CharZero B)
  have cut_pos : 0 < T.cut z := by unfold cut; positivity
  have bound := hz.gain hp ((L.S_le_O z.1.2).trans L.O_le_int)
    (Rear.symmetry _ _ _ _ _ _ he.1)
    cut_pos he.2 p.property L.av_p_lt (sqrt_pos.mpr hp) (M z.1) (g z.1.1)
    (fun j => (load_net ..).mpr (bonus j)) (fun j => (ok j).1)
  exact le_trans (add_le_add le_rfl (Finset.sum_le_sum fun j _ => sub_le_sub ((ok j).2 ..)
    le_rfl)) bound
end Trial
end OAI.NumberTheory.Beal.Degree
end
end
end

-- OAI.NumberTheory.Beal.Degree.Penalty
section
noncomputable section
namespace OAI.NumberTheory.Beal.Degree
open OAI.Combinatorics
open Filter Cone Real
variable {B : Type} [Field B] [CharZero B] {p : Nat.Primes}
variable (L : LocalModel B p)
private abbrev model (s : ℝ) (i : LocalModel.ι B) (v : Unit → L.R i) : B :=
  L.lab.scl s * L.lift i (v ())
private theorem model_av {s : ℝ} (hs : 0 ≤ s) (i) (v) :
    L.lab.av (model L s i v) ≤ 1 :=
  L.lab.int.mul_mem (L.lab.scl_mem_int.mpr hs) (L.lift_av _)
private theorem perm {s : ℝ} (hs : 0 ≤ s) (b : ℝ)
    {X : Type} [Finite X] (z : X → B) (hz : ∀ x, L.av (z x) < exp (-s)) :
    ∀ᶠ i in LocalModel.U B, ∃ σ : B → Equiv.Perm (Unit → L.R i),
      ∀ x v, L.av (model L s i v - z x - model L s i (σ (z x) v)) ≤ exp (-b) := by
  let u : B := L.lab.scl s
  have hu : L.av u = exp (-s) := L.lab.av_scl _
  have hzO x : z x / u ∈ L.O := L.mem_O_of_lt (by
    rw [map_div₀, hu, div_lt_one (exp_pos _)]
    exact hz x)
  filter_upwards [eventually_all.mpr (fun x => L.eventually_mem_S (hzO x)),
    L.tendsto_threshold.eventually (ge_mem_nhds (exp_pos (-b)))] with i hi hb
  refine ⟨fun t => Equiv.subRight (fun _ => L.red i (t/u)), fun x v => ?_⟩
  let a := L.lift i (v ())
  let a' := L.lift i (v () - L.red i (z x / u))
  change L.av (u*a - z x - u*a') ≤ _
  rw [show u*a - z x = u * (a - z x/u) by rw [mul_sub, mul_div_cancel₀ _ (L.lab.scl_ne_zero s)],
    ← mul_sub, map_mul]
  refine (mul_le_of_le_one_left (L.av.nonneg _) (L.lab.scl_mem_int.mpr hs)).trans (le_trans ?_ hb)
  rw [← L.red_eq_iff ((L.S i).sub_mem (L.lift_mem _) (hi x)) (L.lift_mem _),
    L.red_sub (L.lift_mem _) (hi x), L.red_lift, L.red_lift]
variable {Ω : Type} {u : Ultrafilter Ω}
omit [Field B] [CharZero B] in
private theorem conclude {c d : Ω → ℝ} {a b : Ω × LocalModel.ι B → ℝ} {t : ℝ}
    (model : Asymptotic.const (flat B u) (-t) ≤ Asymptotic.mk _ a - Asymptotic.mk _ b)
    {err : Ω → ℝ} (he : Tendsto err u (nhds 0))
    (actual : ∀ᶠ ω in u, ∀ᶠ i in LocalModel.U B, c ω + a (ω,i) ≤ d ω + b (ω,i) + err ω) :
    Asymptotic.mk u c ≤ Asymptotic.mk u d + Asymptotic.const u t := by
  rw [show flat B u = tensor u (LocalModel.U B) from rfl] at model
  rw [map_neg, neg_le, neg_sub] at model
  rw [← Asymptotic.outer_le (v := LocalModel.U B), map_add, Asymptotic.outer_const]
  refine le_trans ?_ (add_le_add le_rfl model)
  rw [← add_sub_assoc, le_sub_iff_add_le, ← add_zero (Asymptotic.outer _ _ (Asymptotic.mk u d) + _),
    ← map_zero (Asymptotic.outer u (LocalModel.U B)), ← Asymptotic.mk_eq_zero.mpr he]
  simp only [Asymptotic.outer_mk, ← Asymptotic.mk_add]
  exact Asymptotic.mk_mono ((eventually_tensor ..).mpr actual)
private theorem env (S : Sector) (Y : Type) :
    Env.pi (fun _ : Unit => Env.atom S Y) = Env.atom S (Unit → Y) :=
  Env.ext fun _ _ _ => ⟨fun h e => funext (fun i => h i e), fun h i e => congrFun (h e) i⟩
theorem penaltyTheory [Costs] [Bose] : PenaltyTheory where
  bound {B} _ _ {p} {Ω} u L b rate {X} _ _ A c S Z d h s hd hs pen G ct ok := by
    let t := (h-d)*S.mass/s
    let T : Trial B p Ω Unit Unit := {
      u, L, b, rate
      S _ := S
      d := up d
      h _ := up h
      s _ _ := s
      hs _ _ := hs
      a _ _ := t
      ex _ := exposed u L b S d h rate.1 _ hd hs
    }
    have large := rate.1.eventually (eventually_gt_atTop 0)
    let y (ω : Ω) := model (L ω) (s / b ω)
    let M : Legs Unit Unit L :=
      fun q _ => Leg.series _ (y q.1 q.2) (pen q.1)
    let g (ω : Ω) (_ : Unit) (k : Unit → ℕ) := -pen ω (k ())
    let gmin (q : ℝ × (Unit → ℝ)) := -G (q.1, q.2 ())
    have gain : Asymptotic.const _ (-G (0,t)) ≤ T.cost M - T.cost T.raw := by
      refine le_trans ?_ (T.gain M g (fun _ => gmin) ?_ ?_ ?_)
      · rw [Fintype.sum_unique]
      · intro _
        have f : ContinuousAt (fun q : ℝ × (Unit → ℝ) => (q.1, q.2 ())) (0, fun _ => t) := by fun_prop
        exact (ct.tendsto.comp f).neg
      · apply (eventually_tensor ..).mpr
        filter_upwards [ok,large] with ω hw hb
        obtain ⟨_,_,_,h0,hm,_⟩ := hw
        refine .of_forall fun i _ k => ?_
        simp only [g, neg_neg, Fintype.prod_unique]
        exact (Leg.gen_series (model_av _ (div_nonneg hs.le hb.le) i) h0 hm).mem (k ())
      · filter_upwards [ok,large] with ω hw hb
        obtain ⟨_,_,_,_,hm,hw⟩ := hw
        intro j
        constructor
        · intro k k' h
          simp only [net, Trial.scores, T, Fintype.sum_unique, g]
          exact sub_le_sub (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h _))
            (div_nonneg hs.le hb.le)) (neg_le_neg (hm (h _)))
        · intro d n _
          apply le_trans (neg_le_neg (hw n (d ())))
          rw [← Finset.expect_neg_distrib]
          rw [mean]
          exact (Fintype.expect_equiv (Equiv.piUnique (fun i => WeakComposition n (d i)))
            (fun m : Keys n d => g ω j (parts m 0)) (fun w => -pen ω (w.val 0)) (fun _ => rfl)).ge
    refine conclude gain ((boseCost_tendsto_atTop (dist (up d) (up h))).comp rate.1) ?_
    filter_upwards [ok,large] with ω hw hb
    obtain ⟨hc,ht,hz,h0,hm,_⟩ := hw
    have hs := div_nonneg hs.le hb.le
    filter_upwards [perm (L ω) hs (b ω) (Z ω) hz] with i hi
    obtain ⟨σ,hσ⟩ := hi
    simp only [Trial.raw, plain, Fintype.sum_unique, T, env]
    exact Penalty.transfer _ S hc (fun x => (hz x).le.trans (by simpa using hs)) ht
      (model_av _ hs i) h0 hm hb σ hσ (up d) h
end OAI.NumberTheory.Beal.Degree
end
end

-- OAI.NumberTheory.Beal.Width.Laws
section
section
noncomputable section
open NumberField Filter
open scoped Kronecker
namespace OAI.NumberTheory.Beal
open Cone WindowPrice
def Packet.slice {K : Type} [Field K] {q : ℕ} {A L : Type} (P : Packet K q (A × L))
    (l : L) : Packet K q A :=
  ⟨P.angle, P.stage, fun a => P.leaf (a,l)⟩
namespace Width
abbrev Cost (K : Type) [Field K] : Type 1 :=
  ∀ {X : Type} [Finite X] [Nonempty X] {A : Env X}, Test K A → ℝ
structure Family (K : Type) [Field K] where
  q : ℕ
  angle : Angle
  stage : Stage K q
  leaf : ℕ → Leaf K q
variable {K : Type} [Field K]
namespace Family
variable (F : Family K) {A : Type}
def packet (n : A → ℕ) : Packet K F.q A :=
  ⟨F.angle, F.stage, fun a => F.leaf (n a)⟩
@[simp] theorem packet_angle (n : A → ℕ) : (F.packet n).angle = F.angle := rfl
@[simp] theorem packet_stage (n : A → ℕ) : (F.packet n).stage = F.stage := rfl
@[simp] theorem packet_leaf (n : A → ℕ) (a : A) : (F.packet n).leaf a = F.leaf (n a) := rfl
variable [NumberField K]
structure Good (c : Cost K) (g : Rate) (D : ℕ) (ε : ℝ) : Prop where
  q_lo : g.n 10000000 ≤ F.q
  q_hi : F.q ≤ g.n 100000000
  eta_eq : F.angle.η = g.r (-1000000000)
  dvd_pow : ∃ k : ℕ, (D : 𝓞 K) ∣ F.stage.δ ^ k
  width_zero : (F.leaf 0).width ≤ g.r 10
  width_eq (n : ℕ) : (F.leaf n).width = (F.leaf 0).width + n * Real.log D
  shaped (n : ℕ) : (F.leaf n).Shaped ε
  tame (n : ℕ) : F.stage.Tame (F.leaf n) (g.r 10)
  launch (n : ℕ) (hn : n ≤ g.n 510000) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ g.r 12000) :
    let P := F.packet (fun _ : Unit => n)
    F.angle.ω * F.q *
        (t * 2 * Module.finrank ℚ K * (F.leaf n).width - g.r (-10000)) ≤
      c (P.taps 1 (fun _ => t))
  step {A : Type} [Fintype A] [DecidableEq A] (n : A → ℕ) (B : Matrix A A (𝓞 K)) (hB : IsUnit B)
      (s : A → Multiset (Slot K)) (top : ℝ) (htop : top ≤ g.r 500000)
      (h : A → ℝ) (hh : ∀ a, h a ≤ g.r 500000) :
    let P := F.packet n
    let P' := F.packet (fun a => n a + 1)
    let H := g.r 500000
    c (P.markers s top + P.taps B h) +
        F.angle.ω * F.q * Fintype.card A *
          (H * 2 * Module.finrank ℚ K * Real.log D - g.r (-10000)) ≤
      c (P'.markers s top + P'.taps B h + P'.taps B (fun _ => H) (D^2))
end Family
structure API [NumberField K] (c : Cost K) : Prop where
  slice {q : ℕ} {A L : Type} [Fintype A] [Fintype L] [DecidableEq L]
      (P : Packet K q (A × L)) (s : A → Multiset (Slot K)) (top : ℝ)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) :
    c (P.markers (fun a => s a.1) top + P.taps (B ⊗ₖ 1) (fun a => h a.1)) =
      ∑ l, c ((P.slice l).markers s top + (P.slice l).taps B h)
  slice_reserve {q : ℕ} {A L : Type} [Fintype A] [Fintype L] [DecidableEq L]
      (P : Packet K q (A × L)) (s : A → Multiset (Slot K)) (top : ℝ)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (m : ℕ) :
    c (P.markers (fun a => s a.1) top + P.taps (B ⊗ₖ 1) (fun a => h a.1) +
        P.taps (B ⊗ₖ 1) (fun _ => H) m) =
      ∑ l, c ((P.slice l).markers s top + (P.slice l).taps B h +
        (P.slice l).taps B (fun _ => H) m)
  reserve {q : ℕ} {A : Type} [Fintype A] (P : Packet K q A) (base : Test K P.env)
      (B : Matrix A A (𝓞 K)) (h : A → ℝ) (H : ℝ) (hh : ∀ a, h a ≤ H)
      (m : ℕ) (hm : m ≠ 0) :
    c (base + P.taps B h + P.taps B (fun _ => H) m) ≤ c (base + P.taps B h) +
      P.angle.ω * q * ∑ a, ((H - h a) * (Module.finrank ℚ K * Real.log m))
  eventual (D : ℕ) (hD : 1 < D) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∃ F : Family K, F.Good c g D ε
end Width
end OAI.NumberTheory.Beal
end
end
end

-- OAI.NumberTheory.Beal.Segre.Coefficients
section
section
namespace OAI.NumberTheory.Beal.Segre
variable {n : ℕ} {F : Type*} [NonUnitalNonAssocSemiring F]
def coeff (x : Bool × Fin n → F) (k : ℕ) : F :=
  ∑ i : Fin n, ∑ j : Fin n,
    if (i : ℕ) + (j : ℕ) = k then x (false,i) * x (true,j) else 0
lemma map_coeff {F' : Type*} [NonUnitalNonAssocSemiring F']
    {G : Type*} [FunLike G F F'] [AddMonoidHomClass G F F'] [MulHomClass G F F']
    (f : G) (x : Bool × Fin n → F) (k : ℕ) :
    f (coeff x k) = coeff (fun i => f (x i)) k := by
  simp only [coeff, map_sum, apply_ite f, map_mul, map_zero]
lemma coeff_of_ge (x : Bool × Fin n → F) {k : ℕ} (hk : 2*n-1 ≤ k) :
    coeff x k = 0 :=
  Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
    ite_eq_right (by omega)
end OAI.NumberTheory.Beal.Segre
end
end

-- OAI.NumberTheory.Beal.Segre.Laws
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Segre
open ProbeCalculus Cone Real
abbrev env (g : Angle) (n : ℕ) (R : Type) : Env (Bool × Fin n → R) :=
  Env.pi fun i => Env.atom (g.side i.1) R
lemma typed {g : Angle} {n : ℕ} {R Y : Type} (f : (Bool × Fin n → R) → Y) :
    (env g n R).Typed g.all f :=
  fun _ _ he => congrArg f <| funext fun i => he i (g.side_le i.1)
variable {ι : Type} {u : Ultrafilter ι}
def outputs {L : Series u} (g : Angle) (n : ℕ) {R : ι → Type}
    [∀ i, CommRing (R i)] [∀ i, Finite (R i)]
    (P : Probe L g.all R) : Read L (fun i => env g n (R i)) :=
  Finset.univ.sup fun k : Fin (2*n-1) => P.read fun _ x => coeff x k
def taps (L : Series u) (g : Angle) (n : ℕ) (F : Type) [CommRing F] [Finite F] (h : ℝ) :
    Read L (fun _ => env g n F) :=
  outputs g n (Probe.mask g.mid 0 (up h))
def Saturated (L : Series u) : Prop :=
  ∀ (g : Angle) (n : ℕ) (F : Type) [Field F] [Finite F] (h : ℝ), 0 ≤ h →
    Asymptotic.const u (h * g.ω * log (Nat.card F) *
        (2*(n:ℝ) * (1 - 10*g.η) - √(2*(n:ℝ)))) ≤
      (taps L g n F h).cost
end OAI.NumberTheory.Beal.Segre
end
end
end

-- OAI.NumberTheory.Beal.Width.Sphere
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open NumberField Module Matrix Filter MeasureTheory Real
open scoped Topology Pointwise Kronecker
section Ellipsoid
variable {ι : Type} [Fintype ι]
private theorem count_convex {s : Set (ι → ℝ)} (hk : IsCompact s) (hc : Convex ℝ s)
    (hz : 0 ∈ s) {L : ℝ} (hL : 0 ≤ L) (hv : L < volume.real s) :
    ∀ᶠ t : ℝ in atTop, ∃ S : Finset (ι → ℤ),
      L * t ^ Fintype.card ι < S.card ∧
        ∀ a ∈ S, (fun i => (a i : ℝ)) ∈ t • s := by
  have hm : ∀ ⦃x y : ℝ⦄, 0 < x → x ≤ y → x • s ⊆ y • s := by
    rintro x y hx hxy _ ⟨u, hu, rfl⟩
    have hy := hx.trans_le hxy
    refine ⟨_, hc.smul_mem_of_zero_mem hz hu
      ⟨div_nonneg hx.le hy.le, (div_le_one hy).mpr hxy⟩, ?_⟩
    simp only [smul_smul, mul_div_cancel₀ _ hy.ne']
  have lim := tendsto_card_div_pow_atTop_volume' s hk.isBounded hk.measurableSet
    (hc.addHaar_frontier _) hm
  filter_upwards [eventually_gt_atTop 0, lim.eventually (lt_mem_nhds hv)] with t ht h
  let A := s ∩ t⁻¹ • (Submodule.span ℤ (Set.range (Pi.basisFun ℝ ι)) : Set (ι → ℝ))
  have ha : L * t ^ Fintype.card ι < Nat.card A := (lt_div_iff₀ (pow_pos ht _)).mp h
  have haf := (Nat.card_pos_iff.mp
    (Nat.cast_pos.mp ((mul_nonneg hL (pow_pos ht _).le).trans_lt ha))).2
  let := Fintype.ofFinite A
  have key (x : A) (i : ι) : ∃ n : ℤ, (n : ℝ) = (t • x.1) i := by
    have hx := (Set.mem_inv_smul_set_iff₀ ht.ne' _ _).mp x.2.2
    simpa using ((Pi.basisFun ℝ ι).mem_span_iff_repr_mem ℤ _).mp hx i
  choose a he using key
  have inj : Function.Injective a := by
    intro x y h
    apply Subtype.ext
    exact smul_right_injective _ ht.ne' (funext fun i => by simp only [← he, h])
  refine ⟨Finset.univ.map ⟨a, inj⟩, by simpa [Nat.card_eq_fintype_card] using ha, ?_⟩
  intro z hz
  obtain ⟨x, -, rfl⟩ := Finset.mem_map.mp hz
  exact ⟨x, x.2.1, (funext (he x)).symm⟩
variable [Nonempty ι] [DecidableEq ι]
private theorem volume_ellipsoid {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) {r : ℝ} (hr : 0 ≤ r) :
    volume.real ((toLin' M) ⁻¹' (WithLp.toLp 2 ⁻¹'
      (Metric.closedBall (0 : EuclideanSpace ℝ ι) r))) =
        |M.det|⁻¹ * (r ^ (2 * k) * (π ^ k / k.factorial)) := by
  rw [Measure.real, Measure.addHaar_preimage_linearMap _ (by rwa [LinearMap.det_toLin']),
    LinearMap.det_toLin', abs_inv,
    (PiLp.volume_preserving_toLp ι).measure_preimage measurableSet_closedBall.nullMeasurableSet,
    InnerProductSpace.volume_closedBall_of_dim_even (E := EuclideanSpace ℝ ι)
      (finrank_euclideanSpace.trans hk),
    finrank_euclideanSpace, hk,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hr,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
private theorem count_ellipsoid {M : Matrix ι ι ℝ} (hM : M.det ≠ 0)
    {k : ℕ} (hk : Fintype.card ι = 2 * k) {r : ℝ} (hr : 0 ≤ r)
    {L : ℝ} (hL : 0 ≤ L)
    (hv : L < |M.det|⁻¹ * (r ^ (2 * k) * (π ^ k / k.factorial))) :
    ∀ᶠ t : ℝ in atTop, ∃ S : Finset (ι → ℤ),
      L * t ^ (2 * k) < S.card ∧
        ∀ a ∈ S, ∑ i, ((M *ᵥ fun j => (a j : ℝ)) i) ^ 2 ≤ (t * r) ^ 2 := by
  let e := (M.toLinearEquiv' (M.invertibleOfIsUnitDet (Ne.isUnit hM))).toContinuousLinearEquiv.trans
    (EuclideanSpace.equiv ι ℝ).symm
  let s := e ⁻¹' Metric.closedBall 0 r
  have hk' : IsCompact s := e.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)
  have hc : Convex ℝ s :=
    (convex_closedBall (0 : EuclideanSpace ℝ ι) r).linear_preimage e.toLinearMap
  have hz : 0 ∈ s := by simpa [s] using hr
  rw [← volume_ellipsoid hM hk hr] at hv
  filter_upwards [eventually_gt_atTop 0, count_convex hk' hc hz hL hv] with t ht h
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨S, by rwa [← hk], ?_⟩
  intro a ha
  suffices h : ‖e (fun j => (a j : ℝ))‖ ^ 2 ≤ (t * r) ^ 2 by
    rw [EuclideanSpace.norm_sq_eq] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    exact h
  obtain ⟨x, hx, he⟩ := hs a ha
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [← he, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
  exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) ht.le
end Ellipsoid
variable (K : Type) [Field K] [NumberField K]
open scoped ComplexConjugate
private def fold (z : ℂ) : ℝ := z.re + z.im
private theorem fold_pair (z w : ℂ) :
    ((fold z * fold w : ℝ) : ℂ) + ((fold (conj z) * fold (conj w) : ℝ) : ℂ) =
      conj z * w + conj (conj z) * conj w := by
  apply Complex.ext <;> simp [fold] <;> ring
private theorem sum_fold (x y : K) :
    ((∑ σ : (K →+* ℂ), fold (σ x) * fold (σ y) : ℝ) : ℂ) =
      ∑ σ : (K →+* ℂ), conj (σ x) * σ y := by
  let e := (ComplexEmbedding.involutive_conjugate K).toPerm
  let f (σ : (K →+* ℂ)) := ((fold (σ x) * fold (σ y) : ℝ) : ℂ)
  let g (σ : (K →+* ℂ)) := conj (σ x) * σ y
  rw [Complex.ofReal_sum]
  have h : ∑ σ, (f σ + f (e σ)) = ∑ σ, (g σ + g (e σ)) :=
    Finset.sum_congr rfl fun σ _ => fold_pair (σ x) (σ y)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Equiv.sum_comp e, Equiv.sum_comp e,
    ← two_mul, ← two_mul] at h
  exact mul_left_cancel₀ two_ne_zero h
private theorem sum_fold_sq (x : K) :
    ∑ σ : (K →+* ℂ), fold (σ x) ^ 2 = ∑ σ : (K →+* ℂ), ‖σ x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simpa only [← pow_two, Complex.conj_mul', Complex.ofReal_sum, Complex.ofReal_pow]
    using sum_fold K x x
private def base : Basis (K →+* ℂ) ℤ (𝓞 K) :=
  (RingOfIntegers.basis K).reindex (equivReindex K).symm
private theorem basis_apply (i σ : (K →+* ℂ)) :
    basisMatrix K i σ = σ (base K i) := by
  rw [basisMatrix, of_apply, canonicalEmbedding.latticeBasis_apply, integralBasis_apply,
    base, Basis.reindex_apply]
  rfl
private def Rmat : Matrix (K →+* ℂ) (K →+* ℂ) ℝ :=
  of fun σ i => fold (σ (base K i))
private theorem Rmat_gram [DecidableEq (K →+* ℂ)] :
    Complex.ofRealHom.mapMatrix ((Rmat K)ᵀ * Rmat K) =
      (basisMatrix K)ᵀᴴ * (basisMatrix K)ᵀ := by
  ext1 i j
  change (↑(((Rmat K)ᵀ * Rmat K) i j) : ℂ) = _
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, Matrix.transpose_apply, basis_apply]
  exact sum_fold K (base K i) (base K j)
private theorem Rmat_det [DecidableEq (K →+* ℂ)] :
    |(Rmat K).det| ^ 2 = |(discr K : ℝ)| := by
  have h := congrArg (fun A => ‖det A‖) (Rmat_gram K)
  simp only [← RingHom.map_det, det_mul, det_conjTranspose, det_transpose,
    Complex.ofRealHom_eq_coe, Complex.norm_real, norm_mul, Real.norm_eq_abs,
    norm_star, ← pow_two] at h
  rw [← abs_pow, h, ← norm_pow, ← discr_eq_basisMatrix_det_sq, Complex.norm_intCast]
private theorem Rmat_mulVec (a : (K →+* ℂ) → ℤ) (σ : (K →+* ℂ)) :
    (Rmat K *ᵥ fun i => (a i : ℝ)) σ = fold (σ ((base K).equivFun.symm a)) := by
  let f := ((Complex.reAddGroupHom + Complex.imAddGroupHom).comp
    (σ.comp (algebraMap (𝓞 K) K)).toAddMonoidHom)
  change ∑ i, f (base K i) * (a i : ℝ) = f _
  rw [Basis.equivFun_symm_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_zsmul, zsmul_eq_mul, mul_comm]
private def pack (n : ℕ) : (Fin n × (K →+* ℂ) → ℤ) ↪ (Fin n → 𝓞 K) where
  toFun a i := (base K).equivFun.symm (fun j => a (i, j))
  inj' _ _ h := funext fun (i,j) =>
    congrFun ((base K).equivFun.symm.injective (congrFun h i)) j
private def block (n : ℕ) : Matrix (Fin n × (K →+* ℂ)) (Fin n × (K →+* ℂ)) ℝ :=
  1 ⊗ₖ Rmat K
private theorem block_det [DecidableEq (K →+* ℂ)] (k : ℕ) :
    |(block K (2 * k)).det| = |(discr K : ℝ)| ^ k := by
  rw [block, det_kronecker, det_one, one_pow, one_mul, abs_pow, Fintype.card_fin, pow_mul, Rmat_det]
private theorem block_mulVec {n : ℕ} (a : Fin n × (K →+* ℂ) → ℤ) (i : Fin n) (σ : (K →+* ℂ)) :
    (block K n *ᵥ fun j => (a j : ℝ)) (i, σ) = fold (σ (pack K n a i)) := by
  refine Eq.trans ?_ (Rmat_mulVec K (fun j => a (i, j)) σ)
  simp [block, mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
def sphereTerm : ℝ :=
  OAI.NumberTheory.ABC.logRootDiscriminant K / 2 - log (2 * π * exp 1) / 2
private def normalizedVol (ε : ℝ) (n : ℕ) : ℝ :=
  (exp (2 * ε - 1) * n) ^ n / n.factorial
private theorem tendsto_normalizedVol {ε : ℝ} (hε : 0 < ε) :
    Tendsto (normalizedVol ε) atTop atTop := by
  have pos (n : ℕ) (hn : 0 < n) : 0 < normalizedVol ε n := by
    unfold normalizedVol
    positivity
  have ev : ∀ᶠ n in atTop, 0 < normalizedVol ε n ∧
      exp ε * normalizedVol ε n ≤ normalizedVol ε (n + 1) := by
    have hx : exp ε < exp (2 * ε - 1) * exp 1 := by
      rw [← exp_add, exp_lt_exp, sub_add_cancel, two_mul]
      exact lt_add_of_pos_right _ hε
    filter_upwards [eventually_gt_atTop 0,
      ((tendsto_one_add_div_pow_exp 1).const_mul _).eventually (lt_mem_nhds hx)] with n hn h
    change exp ε < exp (2 * ε - 1) * (1 + 1 / (n : ℝ)) ^ n at h
    refine ⟨pos n hn, (mul_le_mul_of_nonneg_right h.le (pos n hn).le).trans_eq ?_⟩
    rw [normalizedVol, normalizedVol, pow_succ, Nat.factorial_succ,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp
    rw [← mul_pow]
    congr 1
    field_simp
  obtain ⟨N, hN⟩ := eventually_atTop.mp ev
  apply (tendsto_add_atTop_iff_nat N).mp
  refine tendsto_atTop_of_geom_le (hN _ (by omega)).1 (one_lt_exp_iff.mpr hε) (fun n => ?_)
  rw [add_right_comm]
  exact (hN _ (by omega)).2
private theorem abs_discr_pos : 0 < |(discr K : ℝ)| :=
  abs_pos.mpr (by exact_mod_cast discr_ne_zero K)
private def radius (ε : ℝ) (n : ℕ) : ℝ :=
  exp (sphereTerm K + ε) * √(2 * (n : ℝ))
private theorem volume_eq [DecidableEq (K →+* ℂ)] (k : ℕ) (ε : ℝ) :
    |(block K (2 * k)).det|⁻¹ * (radius K ε (k * (finrank ℚ K)) ^ (2 * (k * (finrank ℚ K))) *
      (π ^ (k * (finrank ℚ K)) / (k * (finrank ℚ K)).factorial)) =
      normalizedVol ε (k * (finrank ℚ K)) := by
  have h : |(discr K : ℝ)| ^ k = exp (OAI.NumberTheory.ABC.logRootDiscriminant K) ^ (k * (finrank ℚ K)) := by
    have he : ((finrank ℚ K) : ℝ) ≠ 0 := (Nat.cast_pos.mpr Module.finrank_pos).ne'
    rw [mul_comm k, pow_mul, ← exp_nat_mul, OAI.NumberTheory.ABC.logRootDiscriminant, mul_div_cancel₀ _ he,
      exp_log (abs_discr_pos K)]
  rw [block_det, h, pow_mul _ 2, ← mul_div_assoc, ← mul_div_assoc, ← inv_pow, ← mul_pow,
    ← mul_pow, normalizedVol]
  congr 2
  rw [radius, mul_pow, sq_sqrt (by positivity), ← exp_nat_mul,
    show ((2 : ℕ) : ℝ) * (sphereTerm K + ε) =
      OAI.NumberTheory.ABC.logRootDiscriminant K + (2 * ε - 1) - log (2 * π) by
        rw [sphereTerm, log_mul (by positivity) (exp_ne_zero _), log_exp]; push_cast; ring,
    exp_sub, exp_add, exp_log (by positivity)]
  field_simp
open scoped BigOperators
def ms {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → 𝓞 K) : ℝ :=
  𝔼 i, 𝔼 σ : K →+* ℂ, ‖σ (x i)‖ ^ 2
variable {K} in
theorem ms_eq_sum {n : ℕ} (x : Fin n → 𝓞 K) :
    ms x = (∑ i, ∑ σ : (K →+* ℂ), ‖σ (x i)‖ ^ 2) / (n * (finrank ℚ K)) := by
  simp only [ms, Fintype.expect_eq_sum_div_card, Fintype.card_fin, Embeddings.card,
    ← Finset.sum_div, div_div, mul_comm ((finrank ℚ K) : ℝ)]
private theorem ms_pack {n : ℕ} (a : Fin n × (K →+* ℂ) → ℤ) :
    ms (pack K n a) =
      (∑ i, ((block K n *ᵥ fun j => (a j : ℝ)) i) ^ 2) / (n * (finrank ℚ K)) := by
  rw [ms_eq_sum, Fintype.sum_prod_type]
  simp only [block_mulVec, sum_fold_sq]
theorem exists_sphere_block {ε L : ℝ} (hε : 0 < ε) (hL : 0 ≤ L) :
    ∃ k : ℕ, 0 < k ∧ ∀ᶠ t : ℝ in atTop,
      ∃ S : Finset (Fin (2 * k) → 𝓞 K),
        L * (t ^ (2 * (finrank ℚ K))) ^ k < S.card ∧
          ∀ x ∈ S, ms x ≤ (t * exp (sphereTerm K + ε)) ^ 2 := by
  classical
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  obtain ⟨k, hk, hv⟩ : ∃ k : ℕ, 0 < k ∧ L < normalizedVol ε (k * (finrank ℚ K)) := by
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      ((tendsto_normalizedVol hε).eventually (eventually_gt_atTop L))
    exact ⟨k + 1, Nat.succ_pos _, hk _ ((Nat.le_succ k).trans (Nat.le_mul_of_pos_right _ he))⟩
  refine ⟨k, hk, ?_⟩
  have hM : (block K (2 * k)).det ≠ 0 := abs_pos.mp (by
    rw [block_det]
    exact pow_pos (abs_discr_pos K) _)
  have hd : Fintype.card (Fin (2 * k) × (K →+* ℂ)) = 2 * (k * (finrank ℚ K)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Embeddings.card, mul_assoc]
  have := Fintype.card_pos_iff.mp (hd.symm ▸ show 0 < 2 * (k * (finrank ℚ K)) by positivity)
  rw [← volume_eq K] at hv
  filter_upwards [count_ellipsoid hM hd (by unfold radius; positivity) hL hv] with t h
  obtain ⟨S, hS, hs⟩ := h
  refine ⟨S.map (pack K _), ?_, ?_⟩
  · rwa [Finset.card_map, ← pow_mul, mul_assoc, mul_comm (finrank ℚ K)]
  · intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
    rw [ms_pack, div_le_iff₀ (by positivity)]
    refine (hs a ha).trans_eq ?_
    rw [radius, ← mul_assoc, mul_pow, sq_sqrt (by positivity)]
    simp only [Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
end OAI.NumberTheory.Beal.Width
end
end

-- OAI.NumberTheory.Beal.Width.Shape
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real Matrix Filter
open scoped BigOperators
section Project
open scoped Classical
section
variable {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y]
private def miss (p : X → Y) (y : Y) : ℝ := @ite _ (y ∈ Set.range p) (Classical.propDecidable _) 0 1
private def ker (x y : Y) : ℝ := (if x = y then (Fintype.card Y : ℝ) else 0) - 1
private theorem expect_ker (x : Y) : 𝔼 y, ker x y = 0 := by
  have : Nonempty Y := ⟨x⟩
  rw [Fintype.expect_eq_sum_div_card]
  simp [ker, Finset.sum_sub_distrib]
private theorem correlate_ker (x z : Y) : 𝔼 y, ker x y * ker z y = ker x z := by
  have : Nonempty Y := ⟨x⟩
  simp only [ker.eq_def z, mul_sub, mul_one, Finset.expect_sub_distrib, expect_ker, sub_zero,
    mul_ite, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _),
    mul_div_cancel_right₀ _ (by positivity)]
private theorem miss_le (p : X → Y) :
    𝔼 y, miss p y ≤ 𝔼 x, 𝔼 z, ker (p x) (p z) := by
  calc
    _ ≤ 𝔼 y, (𝔼 x, ker (p x) y) ^ 2 := by
      refine Finset.expect_le_expect (fun y _ => ?_)
      unfold miss
      split
      · exact sq_nonneg _
      · rename_i h
        have hn (x) : p x ≠ y := fun he => h ⟨x, he⟩
        simp [ker, hn]
    _ = _ := by
      simp_rw [pow_two, Finset.expect_mul, Finset.mul_expect]
      rw [Finset.expect_comm]
      refine Finset.expect_congr rfl (fun x _ => ?_)
      rw [Finset.expect_comm]
      simp only [correlate_ker]
private theorem exists_projection {I : Type} [Fintype I] [Nonempty I] (p : I → X → Y)
    (h : ∀ x z, x ≠ z → 𝔼 i, ker (p i x) (p i z) = 0) :
    ∃ i, 𝔼 y, miss (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
  have aux : 𝔼 i, 𝔼 y, miss (p i) y ≤ (Fintype.card Y : ℝ) / Fintype.card X := by
    refine (Finset.expect_le_expect (fun i _ => miss_le (p i))).trans ?_
    rw [Finset.expect_comm]
    refine Finset.expect_le Finset.univ_nonempty (fun x _ => ?_)
    rw [Finset.expect_comm, Fintype.expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [Fintype.sum_eq_single x (fun z hz => h x z (Ne.symm hz))]
    simp [ker]
  simpa using Finset.exists_le_of_expect_le Finset.univ_nonempty aux
omit [Fintype X] [Nonempty X] in
private theorem exists_pair [AddCommGroup Y] {p : X → Y} (h : 𝔼 y, miss p y < 1 / 2)
    (z : Y) : ∃ x y, p x - p y = z := by
  have h₁ : 𝔼 y, (miss p (z + y) + miss p y) < 1 := by
    rw [Finset.expect_add_distrib,
      Fintype.expect_equiv (Equiv.addLeft z) (fun i => miss p (z + i)) (miss p) (fun _ => rfl)]
    exact (add_lt_add h h).trans_eq (add_halves _)
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_expect_lt Finset.univ_nonempty h₁
  unfold miss at hy
  split_ifs at hy with h₁ h₂ <;> try norm_num at hy
  obtain ⟨y', rfl⟩ := h₂
  obtain ⟨x, hx⟩ := h₁
  exact ⟨x, y', sub_eq_iff_eq_add.mpr hx⟩
end
private theorem expect_ker_zero {I Y : Type} [Fintype I] [AddCommGroup I]
    [Fintype Y] [AddCommGroup Y] (f g : I → Y)
    (h : ∀ y, ∃ j, ∀ i, g (i + j) - f (i + j) = g i - f i + y) :
    𝔼 i, ker (f i) (g i) = 0 := by
  have e (y : Y) : 𝔼 i, ker (f i) (g i + y) = 𝔼 i, ker (f i) (g i) := by
    obtain ⟨j, hj⟩ := h y
    refine Fintype.expect_equiv (Equiv.addRight j) _ _ (fun i => ?_)
    have he : f i = g i + y ↔ f (i + j) = g (i + j) := by
      rw [eq_comm, ← sub_eq_zero, add_sub_right_comm, ← hj, sub_eq_zero, eq_comm]
    simp [ker, he]
    split <;> simp_all
  rw [← Fintype.expect_const (ι := Y) (𝔼 i, ker (f i) (g i)),
    ← Finset.expect_congr rfl (fun y _ => e y), Finset.expect_comm]
  have a (i : I) : 𝔼 y, ker (f i) (g i + y) = 0 :=
    (Fintype.expect_equiv (Equiv.addLeft _) _ _ (fun _ => rfl)).trans (expect_ker (f i))
  simp_rw [a, Fintype.expect_const]
private theorem matrix_project {X F : Type} [Fintype X] [Nonempty X] [Field F] [Fintype F]
    {q d : ℕ} (v : X → Fin q → F) (hv : Function.Injective v) :
    ∃ M : Matrix (Fin d) (Fin q) F,
      𝔼 y, miss (fun x => M *ᵥ v x) y ≤ (Fintype.card F : ℝ) ^ d / Fintype.card X := by
  rw [show (Fintype.card F : ℝ) ^ d = Fintype.card (Fin d → F) by simp]
  apply exists_projection
  intro x z h
  apply expect_ker_zero
  obtain ⟨j, hj⟩ := Function.ne_iff.mp (hv.ne h.symm)
  intro y
  let T : Matrix (Fin d) (Fin q) F :=
    of fun i j' => if j' = j then y i / (v z j - v x j) else 0
  have hT : T *ᵥ (v z - v x) = y := by
    funext i
    simpa [mulVec, dotProduct, T, ite_mul] using div_mul_cancel₀ (y i) (sub_ne_zero.mpr hj)
  refine ⟨T, fun M => ?_⟩
  simp only [← mulVec_sub]
  rw [add_mulVec, hT]
end Project
variable {K : Type} [Field K] [NumberField K]
section
def Res (v : FinPlace K) : Type := 𝓞 K ⧸ v.asIdeal
namespace Res
variable (v : FinPlace K)
instance : Field (Res v) := Ideal.Quotient.field _
instance : Fintype (Res v) :=
  @Fintype.ofFinite _ (Ideal.finiteQuotientOfFreeOfNeBot _ v.ne_bot)
theorem card : Fintype.card (Res v) = Ideal.absNorm v.asIdeal :=
  (Nat.card_eq_fintype_card (α := Res v)).symm.trans (Ideal.absNorm_eq_natCard v.asIdeal).symm
def red : 𝓞 K →+* Res v := Ideal.Quotient.mk v.asIdeal
theorem red_surjective : Function.Surjective (red v) := Ideal.Quotient.mk_surjective
theorem red_eq_zero {x : 𝓞 K} : red v x = 0 ↔ x ∈ v.asIdeal := Ideal.Quotient.eq_zero_iff_mem
end Res
end
def start (v : FinPlace K) : ℝ :=
  log (Fintype.card (Res v)) / (2 * (finrank ℚ K))
private theorem start_pow (v : FinPlace K) :
    exp (start v) ^ (2 * (finrank ℚ K)) = Fintype.card (Res v) := by
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  rw [← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, start, mul_div_cancel₀ _ (by positivity),
    exp_log (by positivity)]
private theorem choose_prime {D : ℕ} (hD : 0 < D) {P : ℝ → Prop}
    (h : ∀ᶠ t in atTop, P t) :
    ∃ v : FinPlace K, (D : 𝓞 K) ∉ v.asIdeal ∧ P (exp (start v)) := by
  obtain ⟨t, ht⟩ := eventually_atTop.mp h
  obtain ⟨N, hN⟩ := exists_nat_gt (t ^ (2 * (finrank ℚ K)))
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (D + N + 1)
  have : Fact p.Prime := ⟨hp'⟩
  obtain ⟨v, hv⟩ := Classical.ofNonempty (α := PPlace K p)
  refine ⟨v, ?_, ht _ ?_⟩
  · rw [v.natCast_mem, hv]
    exact fun h => (Nat.le_of_dvd hD h).not_gt (by omega)
  · have le : N ≤ Fintype.card (Res v) := by
      rw [Res.card, v.absNorm_eq, hv]
      exact (show N ≤ p by omega).trans (Nat.le_self_pow (by have := v.f_pos; omega) p)
    by_contra! h
    exact hN.not_ge (by
      calc
        _ ≤ exp (start v) ^ (2 * (finrank ℚ K)) := by rw [start_pow]; exact_mod_cast le
        _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le h.le _)
private theorem vanish_short {v : FinPlace K} {x : 𝓞 K} (hx : Res.red v x = 0)
    {r : ℝ} (h : ∀ σ : (K →+* ℂ), ‖σ x‖ ≤ r) (hr : r < exp (start v) ^ 2) : x = 0 := by
  by_contra hne
  have hn : Algebra.norm ℤ x ≠ 0 := Algebra.norm_ne_zero_iff.mpr hne
  suffices (Ideal.absNorm v.asIdeal : ℝ) < Ideal.absNorm v.asIdeal from (lt_irrefl _ this)
  calc
    _ ≤ |(Algebra.norm ℤ x : ℝ)| := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr hn)
        (by simpa only [Int.natCast_natAbs] using
          Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem ((Res.red_eq_zero v).mp hx)))
    _ = ‖algebraMap ℚ ℂ (Algebra.norm ℚ (x : K))‖ := by
      rw [← Algebra.coe_norm_int, map_intCast, Complex.norm_intCast]
    _ ≤ r ^ (finrank ℚ K) := by
      rw [Algebra.norm_eq_prod_embeddings, norm_prod]
      refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun σ _ => h σ.toRingHom)).trans_eq ?_
      rw [Finset.prod_const, Finset.card_univ, AlgHom.card]
    _ < (exp (start v) ^ 2) ^ (finrank ℚ K) :=
      pow_lt_pow_left₀ hr ((norm_nonneg _).trans (h Classical.ofNonempty)) Module.finrank_pos.ne'
    _ = _ := by rw [← pow_mul, start_pow, Res.card]
variable {q : ℕ}
def embO (σ : (K →+* ℂ)) : 𝓞 K →+* ℂ :=
  σ.comp (algebraMap _ _)
def power (B : ℝ) (x : Fin q → 𝓞 K) : ℝ :=
  𝔼 i, 𝔼 σ : (K →+* ℂ), (1 + (‖embO σ (x i)‖ + B) ^ 2)
def Small (C : ℝ) (x : Fin q → 𝓞 K) : Prop :=
  ∀ i, ∀ σ : (K →+* ℂ), ‖embO σ (x i)‖ ≤ C
omit [NumberField K] in
private theorem Small.sub {C : ℝ} {x y : Fin q → 𝓞 K}
    (hx : Small C x) (hy : Small C y) : Small (2 * C) (x - y) := by
  intro i σ
  rw [Pi.sub_apply, map_sub, two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hx i σ) (hy i σ))
private theorem power_sub {B : ℝ} (hB : 0 ≤ B) (x y : Fin q → 𝓞 K) :
    power B (x - y) ≤ 2 * (power B x + power B y) := by
  have h (z w : ℂ) :
      1 + (‖z - w‖ + B) ^ 2 ≤ 2 * (1 + (‖z‖ + B) ^ 2 + (1 + (‖w‖ + B) ^ 2)) := by
    have e : ‖z - w‖ + B ≤ (‖z‖ + B) + (‖w‖ + B) := by linarith [norm_sub_le z w]
    linarith only [(pow_le_pow_left₀ (by positivity) e 2).trans add_sq_le]
  simp only [power, ← Finset.expect_add_distrib, Finset.mul_expect, Pi.sub_apply, map_sub]
  exact Finset.expect_le_expect fun _ _ => Finset.expect_le_expect fun _ _ => h _ _
private theorem small_of_ms {W : ℝ} (hW : 0 ≤ W) {x : Fin q → 𝓞 K}
    (hx : ms x ≤ W ^ 2) : Small (W * √((q : ℝ) * (finrank ℚ K))) x := by
  intro i σ
  have hq := i.pos
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  rw [ms_eq_sum, div_le_iff₀ (by positivity)] at hx
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, sq_sqrt (by positivity)]
  refine le_trans ?_ hx
  exact (Finset.single_le_sum (f := fun τ : (K →+* ℂ) => ‖τ (x i)‖ ^ 2) (fun _ _ => sq_nonneg _)
    (Finset.mem_univ σ)).trans (Finset.single_le_sum
    (f := fun i => ∑ τ : (K →+* ℂ), ‖τ (x i)‖ ^ 2)
    (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
private theorem power_bound [NeZero q] {C B : ℝ} (hB : 0 ≤ B) {x : Fin q → 𝓞 K}
    (h : Small C x) : power B x ≤ ms x + (1 + B ^ 2 + 2 * C * B) := by
  calc
    _ ≤ 𝔼 i, 𝔼 σ : (K →+* ℂ), (‖embO σ (x i)‖ ^ 2 + (1 + B ^ 2 + 2 * C * B)) := by
      unfold power
      refine Finset.expect_le_expect fun i _ => Finset.expect_le_expect fun σ _ => ?_
      linarith only [mul_le_mul_of_nonneg_right (h i σ) hB]
    _ = _ := by
      rw [Finset.expect_congr rfl (fun _ _ => Finset.expect_add_distrib ..),
        Finset.expect_add_distrib, Fintype.expect_const, Fintype.expect_const]
      rfl
private theorem enlarge {A A' : ℝ} (hA : 0 < A) (h : A < A') (B C : ℝ) :
    ∀ᶠ t in atTop, (t * A) ^ 2 + (1 + B ^ 2 + 2 * (t * C) * B) ≤ (t * A') ^ 2 := by
  have hp := sub_pos.mpr (pow_lt_pow_left₀ h hA.le two_ne_zero)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop ((1 + B ^ 2 + 2 * C * B) / (A' ^ 2 - A ^ 2))] with t ht h
  have ht' := zero_le_one.trans ht
  linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp h) ht',
    le_mul_of_one_le_left (show 0 ≤ 1 + B ^ 2 by positivity) ht]
private structure Candidates (v : FinPlace K) (B L W C : ℝ) (q d : ℕ) where
  X : Type
  [fin : Fintype X]
  vec : X ↪ (Fin q → 𝓞 K)
  size : L * (Fintype.card (Res v) : ℝ) ^ d ≤ Fintype.card X
  small x : Small C (vec x)
  bound x : power B (vec x) ≤ W ^ 2
private instance instCandidatesFin {v : FinPlace K} {B L W C : ℝ} {q d : ℕ}
    (a : Candidates v B L W C q d) : Fintype a.X := a.fin
private theorem exists_candidates {D : ℕ} (hD : 0 < D) {B L ε : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hε : 0 < ε) :
    ∃ (v : FinPlace K), (D : 𝓞 K) ∉ v.asIdeal ∧
    ∃ C : ℝ, 0 ≤ C ∧ 2 * C < exp (start v) ^ 2 ∧
    ∃ k : ℕ, 0 < k ∧
      Nonempty (Candidates v B L (exp (start v) * exp (sphereTerm K + ε)) C (2 * k) k) := by
  obtain ⟨k, hk, hs⟩ := exists_sphere_block K (half_pos hε) hL
  let A := exp (sphereTerm K + ε / 2)
  let C := A * √(((2 * k : ℕ) : ℝ) * (finrank ℚ K))
  have hA : A < exp (sphereTerm K + ε) := exp_lt_exp.mpr (by linarith)
  obtain ⟨v, hv, ht, he, S, hS, hms⟩ := choose_prime (K := K) hD
    ((eventually_gt_atTop (2 * C)).and ((enlarge (exp_pos _) hA B C).and hs))
  let t := exp (start v)
  have hsmall x (hx : x ∈ S) : Small (t * C) x := by
    unfold C
    rw [← mul_assoc]
    exact small_of_ms (by positivity) (hms x hx)
  refine ⟨v, hv, t * C, by positivity, ?_, k, hk, ?_⟩
  · rw [mul_left_comm, pow_two]
    exact mul_lt_mul_of_pos_left ht (exp_pos _)
  · have : NeZero (2 * k) := ⟨by positivity⟩
    exact ⟨{ X := S
             vec := Function.Embedding.subtype _
             size := by rw [Fintype.card_coe, ← start_pow]; exact hS.le
             small := fun x => hsmall _ x.2
             bound := fun x => (power_bound hB (hsmall _ x.2)).trans
               ((add_le_add_left (hms _ x.2) _).trans he) }⟩
section
variable {v : FinPlace K} {B L W C : ℝ} {d : ℕ}
private theorem Candidates.repeatBlock (s : Candidates v B L W C q d)
    (hL : 1 ≤ L) {m : ℕ} (hm : 0 < m) :
    Nonempty (Candidates v B L W C (m * q) (m * d)) := by
  let e : Fin (m * q) ≃ Fin m × Fin q := finProdFinEquiv.symm
  let u (x : Fin m → s.X) (i : Fin (m * q)) := s.vec (x (e i).1) (e i).2
  have hu : Function.Injective u := by
    intro x y h
    funext j
    apply s.vec.injective
    funext k
    simpa [u] using congrFun h (e.symm (j, k))
  refine ⟨⟨_, ⟨u, hu⟩, ?_, fun x i => s.small _ _, ?_⟩⟩
  · rw [mul_comm m d, pow_mul, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    refine (mul_le_mul_of_nonneg_right (le_self_pow₀ hL hm.ne') (by positivity)).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (zero_le_one.trans hL) (by positivity)) s.size _
  · intro x
    have : NeZero m := ⟨hm.ne'⟩
    calc
      _ = 𝔼 j, power B (s.vec (x j)) := by
        unfold power
        rw [← Finset.expect_product' (ι := Fin m), Finset.univ_product_univ]
        exact Fintype.expect_equiv e _ _ (fun _ => rfl)
      _ ≤ _ := Finset.expect_le Finset.univ_nonempty (fun _ _ => s.bound _)
private theorem Candidates.inj_mod (s : Candidates v B L W C q d)
    (hshort : 2 * C < exp (start v) ^ 2) :
    Function.Injective (fun x i => Res.red v (s.vec x i)) := by
  intro x y h
  apply s.vec.injective
  funext i
  exact sub_eq_zero.mp (vanish_short
    (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun h i))
    ((s.small x).sub (s.small y) i) hshort)
private theorem Candidates.encode (s : Candidates v B L W C q d)
    (hB : 0 ≤ B) (hL : 2 < L) (hC : 0 ≤ C) (hshort : 2 * C < exp (start v) ^ 2) :
    ∃ (T : Matrix (Fin d) (Fin q) (Res v))
      (f : (Fin d → Res v) → Fin q → 𝓞 K),
      (∀ y, T *ᵥ (fun i => Res.red v (f y i)) = y) ∧
      (∀ y, Small (2 * C) (f y)) ∧
      𝔼 y, power B (f y) ≤ (1 + 3 * L⁻¹) * W ^ 2 := by
  have hL' := two_pos.trans hL
  have : Nonempty s.X := Fintype.card_pos_iff.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) s.size))
  obtain ⟨T, h⟩ := matrix_project (d := d) _ (s.inj_mod hshort)
  let P (x : Fin q → 𝓞 K) := T *ᵥ (fun i => Res.red v (x i))
  let p (x : s.X) := P (s.vec x)
  have hm : 𝔼 y, miss p y ≤ L⁻¹ := h.trans (by
    rw [← one_div, div_le_div_iff₀ (by positivity) hL', one_mul, mul_comm]
    exact s.size)
  have e (y : Fin d → Res v) :
      ∃ z, P z = y ∧ Small (2 * C) z ∧ power B z ≤ (1 + 3 * miss p y) * W ^ 2 := by
    unfold miss
    by_cases hy : y ∈ Set.range p
    · rw [ite_eq_left hy, mul_zero, add_zero, one_mul]
      obtain ⟨x, rfl⟩ := hy
      exact ⟨s.vec x, rfl, fun i σ => (s.small x i σ).trans (by linarith only [hC]), s.bound x⟩
    · rw [ite_eq_right hy]
      have hl : L⁻¹ < 1 / 2 := by rw [← one_div]; exact one_div_lt_one_div_of_lt two_pos hL
      obtain ⟨a, b, rfl⟩ := exists_pair (hm.trans_lt hl) y
      refine ⟨_, ?_, (s.small a).sub (s.small b), ?_⟩
      · simp only [P, p, Pi.sub_apply, map_sub, ← mulVec_sub]
        rfl
      · exact (power_sub hB _ _).trans (by linarith only [s.bound a, s.bound b])
  choose f hf hsmall hpow using e
  refine ⟨T, f, hf, hsmall, (Finset.expect_le_expect (fun y _ => hpow y)).trans ?_⟩
  rw [← Finset.expect_mul, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
  gcongr
end
variable {v : FinPlace K} {D : ℕ}
structure Shape (v : FinPlace K) (D q : ℕ) where
  d : ℕ
  len : q = 2 * d
  M : Matrix (Fin q) (Fin q) (𝓞 K)
  sig : (Fin d → Res v) → Fin q → 𝓞 K
  target x (i : Fin q) :
    Res.red v ((M *ᵥ sig x) i) = if h : i.val < d then x ⟨i, h⟩ else 0
  sub_dvd x i : (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i
namespace Shape
variable (S : Shape v D q)
def leaf : Leaf K q := ⟨_, S.sig⟩
theorem width (hq : 0 < q) : S.leaf.width = start v := by
  have hd : 0 < S.d := Nat.pos_of_mul_pos_left (S.len ▸ hq)
  have he : 0 < (finrank ℚ K) := Module.finrank_pos
  change log (Fintype.card (Fin S.d → Res v)) / (q * ((finrank ℚ K) : ℝ)) = _
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, log_pow, start]
  rw [show (q : ℝ) = 2 * S.d by exact_mod_cast S.len]
  field_simp
structure Bounds (B ε C : ℝ) : Prop where
  mat i : Small C (S.M i)
  signal x : Small C (S.sig x)
  power_le : 𝔼 x, power B (S.sig x) ≤ exp (start v + sphereTerm K + ε) ^ 2
end Shape
private theorem lift_matrix (h : (D : 𝓞 K) ∉ v.asIdeal) :
    ∃ C : ℝ, ∀ {q d : ℕ} (T : Matrix (Fin d) (Fin q) (Res v)),
      ∃ M : Matrix (Fin q) (Fin q) (𝓞 K),
        (∀ i, Small C (M i)) ∧
        (∀ x i, (D : 𝓞 K) ^ 2 ∣ (M *ᵥ x) i - x i) ∧
        ∀ x (i : Fin q), Res.red v ((M *ᵥ x) i) =
          if h : i.val < d then (T *ᵥ (fun j => Res.red v (x j))) ⟨i, h⟩ else 0 := by
  have hn : (Res.red v (D : 𝓞 K)) ^ 2 ≠ 0 :=
    pow_ne_zero _ (mt (Res.red_eq_zero v).mp h)
  have hlift (y : Res v) : ∃ z, Res.red v z = y ∧ (D : 𝓞 K) ^ 2 ∣ z := by
    obtain ⟨a, ha⟩ := Res.red_surjective v (y / (Res.red v (D : 𝓞 K)) ^ 2)
    exact ⟨_ * a, by rw [map_mul, map_pow, ha, mul_div_cancel₀ _ hn], dvd_mul_right _ _⟩
  choose f hf hdvd using hlift
  obtain ⟨C, hC⟩ := Finite.exists_le fun (x : Res v × (K →+* ℂ)) => ‖embO x.2 (f x.1)‖
  refine ⟨1 + C, fun {q d} T => ?_⟩
  let I : Matrix (Fin q) (Fin q) (𝓞 K) := 1
  let F := of fun i j => f ((if h : (i : Fin q).val < d then T ⟨i, h⟩ j else 0) -
    Res.red v (I i j))
  refine ⟨I + F, fun i j σ => ?_, fun x i => ?_, fun x i => ?_⟩
  · rw [Matrix.add_apply, map_add]
    refine (norm_add_le ..).trans (add_le_add ?_ (hC (_, σ)))
    simp only [I, Matrix.one_apply]
    split <;> simp
  · rw [add_mulVec, show I = 1 from rfl, one_mulVec, Pi.add_apply, add_sub_cancel_left]
    simp only [mulVec, dotProduct, F, of_apply]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_left (hdvd _) _
  · simp only [mulVec, dotProduct, Matrix.add_apply, F, of_apply, map_sum, map_mul, map_add, hf, add_sub_cancel]
    by_cases hi : i.val < d <;> simp only [hi, ↓reduceDIte, zero_mul, Finset.sum_const_zero]
    rfl
theorem exists_shapes (hD : 0 < D) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ (v : FinPlace K) (C : ℝ), 0 ≤ C ∧ ∃ b : ℕ, 0 < b ∧
      ∀ m : ℕ, 0 < m → ∃ S : Shape v D (m * b), S.Bounds B ε C := by
  obtain ⟨L, hL, hLe⟩ : ∃ L : ℝ, 2 < L ∧ 1 + 3 * L⁻¹ ≤ exp ε := by
    have he := one_lt_exp_iff.mpr hε
    obtain ⟨L, hL⟩ := exists_gt (max 2 (3 / (exp ε - 1)))
    obtain ⟨h₂, h₃⟩ := max_lt_iff.mp hL
    refine ⟨L, h₂, ?_⟩
    rw [← div_eq_mul_inv, add_comm, ← le_sub_iff_add_le, div_le_iff₀ (two_pos.trans h₂),
      mul_comm]
    exact ((div_lt_iff₀ (sub_pos.mpr he)).mp h₃).le
  obtain ⟨v, hv, C, hC, hshort, k, hk, ⟨s⟩⟩ :=
    exists_candidates (K := K) hD hB (two_pos.trans hL).le (half_pos hε)
  obtain ⟨R, hR⟩ := lift_matrix hv
  refine ⟨v, max R (2 * C), le_max_of_le_right (by positivity),
    2 * k, by positivity, fun m hm => ?_⟩
  obtain ⟨s'⟩ := s.repeatBlock (one_lt_two.trans hL).le hm
  obtain ⟨T, f, hf, hsmall, hp⟩ := s'.encode hB hL hC hshort
  obtain ⟨M, hM, hdvd, ht⟩ := hR T
  refine ⟨⟨m * k, mul_left_comm .., M, f, fun x i => by rw [ht, hf], hdvd⟩, ?_⟩
  refine ⟨fun i j σ => le_max_of_le_left (hM i j σ),
    fun x i σ => le_max_of_le_right (hsmall x i σ),
    hp.trans ((mul_le_mul_of_nonneg_right hLe (sq_nonneg _)).trans_eq ?_)⟩
  rw [← exp_add, ← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 1
  push_cast
  ring
end OAI.NumberTheory.Beal.Width
end
end

-- OAI.NumberTheory.Beal.Width.Low
section
section
noncomputable section
namespace OAI.NumberTheory.Beal.Width
open NumberField Module OAI.NumberTheory.Transcendence.Arith Real
open IsDedekindDomain
structure Low (K : Type) [Field K] [NumberField K] (D : ℕ) where
  gt : 1 < D
  ι : Type
  [fin : Fintype ι]
  v : ι → FinPlace K
  inj : Function.Injective v
  m : ι → ℕ
  pos : ∀ i, 0 < m i
  factor : Ideal.span {(D : 𝓞 K)} = ∏ i, (v i).asIdeal ^ m i
instance instLowFin {K : Type} [Field K] [NumberField K] {D : ℕ}
    (a : Low K D) : Fintype a.ι := a.fin
variable {K : Type} [Field K] [NumberField K] {D : ℕ}
theorem low_exists (hD : 1 < D) : Nonempty (Low K D) := by
  classical
  let I := Ideal.span {(D : 𝓞 K)}
  have hI : I ≠ 0 := mt Ideal.span_singleton_eq_bot.mp (by exact_mod_cast (by omega : D ≠ 0))
  let m (v : FinPlace K) := (Associates.mk v.asIdeal).count (Associates.mk I).factors
  let s := Set.Finite.toFinset (Ideal.hasFiniteMulSupport hI)
  refine ⟨⟨hD, s, Subtype.val, Subtype.val_injective, fun i => m i, ?_, ?_⟩⟩
  · intro i
    have h : i.val.asIdeal ^ m i ≠ 1 := Set.Finite.mem_toFinset _ |>.mp i.property
    exact Nat.pos_of_ne_zero fun he => h (by rw [he, pow_zero])
  · have h := Ideal.finprod_heightOneSpectrum_factorization hI
    rw [finprod_def, dite_eq_left (Ideal.hasFiniteMulSupport hI), ← Finset.prod_attach] at h
    exact h.symm
namespace Low
variable (L : Low K D)
abbrev prime (i : L.ι) : Ideal (𝓞 K) := (L.v i).asIdeal
abbrev k (i : L.ι) : Type := Res (L.v i)
abbrev red (i : L.ι) : 𝓞 K →+* L.k i := Res.red (L.v i)
theorem prime_inj : Function.Injective L.prime :=
  fun _ _ h => L.inj (HeightOneSpectrum.ext h)
theorem dvd_iff (x : 𝓞 K) : (D : 𝓞 K) ∣ x ↔ ∀ i, x ∈ L.prime i ^ L.m i := by
  rw [← Ideal.mem_span_singleton, L.factor, Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · simp [prime]
  · exact fun _ _ _ _ h => (HeightOneSpectrum.isCoprime_of_ne _ _ (L.inj.ne h)).pow
theorem mem (i : L.ι) : (D : 𝓞 K) ∈ L.prime i ^ L.m i :=
  (L.dvd_iff _).mp dvd_rfl i
theorem prod_card :
    ∏ i, Fintype.card (L.k i) ^ L.m i = D ^ finrank ℚ K := by
  have h := congrArg Ideal.absNorm L.factor
  rw [Ideal.absNorm_span_singleton, Algebra.norm_natCast, RingOfIntegers.rank, Int.natAbs_pow,
    Int.natAbs_natCast, map_prod] at h
  simpa only [k, Res.card, map_pow] using h.symm
theorem crt (n : L.ι → ℕ) (x : L.ι → 𝓞 K) :
    ∃ y, ∀ i, y - x i ∈ L.prime i ^ n i := by
  obtain ⟨y, h⟩ := exists_forall_sub_mem_ideal (s := Finset.univ) L.prime n
    (fun i _ => (L.v i).prime) (fun _ _ _ _ => L.prime_inj.ne) (fun i => x i)
  exact ⟨y, fun _ => h _ (Finset.mem_univ _)⟩
theorem exists_uniformizer : ∃ x, ∀ i, (L.v i).intValuation x = WithZero.exp (-1) := by
  choose x hx using fun i => (L.v i).intValuation_exists_uniformizer
  obtain ⟨y, hy⟩ := L.crt (fun _ => 2) x
  refine ⟨y, fun i => ?_⟩
  rw [← hx i]
  apply Valuation.map_eq_of_sub_lt
  rw [hx i]
  exact (((L.v i).intValuation_le_pow_iff_mem _ 2).mpr (hy i)).trans_lt
    (WithZero.exp_lt_exp.mpr (by decide))
def δ : 𝓞 K := L.exists_uniformizer.choose
theorem val_delta_pow (i : L.ι) (b : ℕ) :
    (L.v i).intValuation (L.δ ^ b) = WithZero.exp (-(b : ℤ)) := by
  rw [δ, map_pow, L.exists_uniformizer.choose_spec]
  simp
theorem delta_pow_mem (i : L.ι) (b : ℕ) : L.δ ^ b ∈ L.prime i ^ b :=
  ((L.v i).intValuation_le_pow_iff_mem ..).mp (L.val_delta_pow i b).le
theorem dvd_delta_pow : ∃ b : ℕ, (D : 𝓞 K) ∣ L.δ ^ b := by
  obtain ⟨b, h⟩ := Finite.exists_le L.m
  exact ⟨b, (L.dvd_iff _).mpr fun i => Ideal.pow_le_pow_right (h i) (L.delta_pow_mem i b)⟩
def Prefix (i : L.ι) (b : ℕ) := 𝓞 K ⧸ (L.prime i ^ (b + 1))
deriving CommRing
instance (i : L.ι) (b : ℕ) : Finite (L.Prefix i b) :=
  Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ (L.v i).ne_bot)
def clip (i : L.ι) (b : ℕ) : 𝓞 K →+* L.Prefix i b := Ideal.Quotient.mk _
theorem clip_zero {i : L.ι} {b : ℕ} {x : 𝓞 K} :
    L.clip i b x = 0 ↔ x ∈ L.prime i ^ (b + 1) :=
  Ideal.Quotient.eq_zero_iff_mem
theorem prefix_char {i : L.ι} {b : ℕ} (hb : b < 2 * L.m i) :
    ((D ^ 2 : ℕ) : L.Prefix i b) = 0 := by
  rw [← map_natCast (L.clip i b), clip_zero, Nat.cast_pow]
  apply Ideal.pow_le_pow_right hb
  rw [two_mul, pow_add, pow_two]
  exact Ideal.mul_mem_mul (L.mem i) (L.mem i)
theorem clip_shift_zero (i : L.ι) (b : ℕ) (x : 𝓞 K) :
    L.clip i b (L.δ ^ b * x) = 0 ↔ L.red i x = 0 := by
  rw [clip_zero, prime, ← HeightOneSpectrum.intValuation_le_pow_iff_mem, map_mul,
    val_delta_pow, Nat.cast_add, neg_add, WithZero.exp_add,
    mul_le_mul_iff_right₀ WithZero.exp_pos, HeightOneSpectrum.intValuation_le_pow_iff_mem,
    pow_one, red, Res.red_eq_zero]
def insertLast (i : L.ι) (b : ℕ) : L.k i →+ L.Prefix i b :=
  (L.red i).toAddMonoidHom.liftOfSurjective (Res.red_surjective _)
    ⟨(L.clip i b).toAddMonoidHom.comp (AddMonoidHom.mulLeft (L.δ ^ b)),
      fun _ => (L.clip_shift_zero i b _).mpr⟩
theorem insertLast_red (i : L.ι) (b : ℕ) (x : 𝓞 K) :
    L.insertLast i b (L.red i x) = L.clip i b (L.δ ^ b * x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply ..
theorem insertLast_inj (i : L.ι) (b : ℕ) : Function.Injective (L.insertLast i b) := by
  rw [injective_iff_map_eq_zero]
  intro y
  obtain ⟨x, rfl⟩ := (Res.red_surjective (L.v i) : Function.Surjective (L.red i)) y
  rw [insertLast_red]
  exact (L.clip_shift_zero ..).mp
def rep (i : L.ι) (y : L.k i) : 𝓞 K := (Res.red_surjective _ y).choose
theorem red_rep (i : L.ι) (y : L.k i) : L.red i (L.rep i y) = y :=
  (Res.red_surjective _ y).choose_spec
def table (z : ∀ i, Fin (L.m i) → L.k i) : 𝓞 K :=
  (L.crt L.m (fun i => ∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i k))).choose
abbrev len (q : ℕ) (i : L.ι) : ℕ := L.m i * q
abbrev Digits (q : ℕ) := ∀ i, Fin (L.len q i) → L.k i
variable {q : ℕ}
def signal (z : L.Digits q) (j : Fin q) : 𝓞 K :=
  L.table (fun i k => z i (finProdFinEquiv (k, j)))
theorem signal_lead (z : L.Digits q) (j : Fin q) (i : L.ι) :
    L.signal z j -
        (∑ k : Fin (L.m i), L.δ ^ k.val * L.rep i (z i (finProdFinEquiv (k, j)))) ∈
      L.prime i ^ L.m i :=
  (L.crt _ _).choose_spec i
theorem bound_signal : ∃ B : ℝ, 0 ≤ B ∧ ∀ {q} (z : L.Digits q), Small B (L.signal z) := by
  obtain ⟨B, h⟩ := Finite.exists_le
    (fun (p : (K →+* ℂ) × (∀ i, Fin (L.m i) → L.k i)) => ‖embO p.1 (L.table p.2)‖)
  exact ⟨max 0 B, le_max_left .., fun z j σ => le_max_of_le_right (h (σ, _))⟩
theorem card_digits : Nat.card (L.Digits q) = (D ^ finrank ℚ K) ^ q := by
  classical
  rw [Digits, Nat.card_eq_fintype_card, Fintype.card_pi, ← L.prod_card, ← Finset.prod_pow]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  rw [Fintype.card_fun, Fintype.card_fin, len, pow_mul]
theorem log_sum :
    ∑ i, L.m i * log (Nat.card (L.k i)) = finrank ℚ K * log D := by
  have h := congrArg (fun n : ℕ => log (n : ℝ)) L.prod_card
  simp only [Nat.cast_prod, Nat.cast_pow] at h
  rw [Real.log_prod (by intros; positivity)] at h
  simpa only [Nat.card_eq_fintype_card, log_pow] using h
end Low
end OAI.NumberTheory.Beal.Width
end
end
end
