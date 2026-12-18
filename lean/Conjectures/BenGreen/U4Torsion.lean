import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

open Finset
namespace TorsionChain
noncomputable section

lemma chain (m : ℕ) : ∃ C : Finset ℕ, 0 ∈ C ∧ 1 ∈ C ∧ m ∈ C ∧
    C.card ≤ 2 * Nat.log 2 m + 2 ∧
    ∀ (H : Type) [AddCommGroup H] (f : ℕ → H), f 0 = 0 →
    (∀ a ∈ C, ∀ b ∈ C, f (a+b) = f a + f b) → f m = m • f 1 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : 2 ≤ m
    · obtain ⟨C,h0,h1,hq,hc,hi⟩ := ih (m/2) (by omega)
      let S := insert m (insert (m/2 + m/2) C)
      have hsub : C ⊆ S := fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx)
      refine ⟨S,hsub h0,hsub h1,mem_insert_self ..,?_,?_⟩
      · rw [Nat.log_of_one_lt_of_le (by decide : 1 < 2) hm]
        have ha := card_insert_le (m/2 + m/2) C
        have hb := card_insert_le m (insert (m/2 + m/2) C)
        unfold S
        omega
      · intro H _ f hf hadd
        have he := hi H f hf (fun a ha b hb => hadd a (hsub ha) b (hsub hb))
        have hd : f (m/2 + m/2) = (m/2 + m/2) • f 1 := by
          rw [hadd _ (hsub hq) _ (hsub hq),he,add_smul]
        rcases show m = m/2 + m/2 ∨ m = m/2 + m/2 + 1 by omega with e|e
        · exact (congrArg f e).trans (hd.trans (congrArg (fun j : ℕ => j • f 1) e.symm))
        · have hu := hadd _ (show m/2 + m/2 ∈ S from mem_insert_of_mem (mem_insert_self ..)) 1 (hsub h1)
          rw [hd,← succ_nsmul] at hu
          exact (congrArg f e).trans (hu.trans (congrArg (fun j : ℕ => j • f 1) e.symm))
    · refine ⟨{0,1},by simp,by simp,?_,?_,?_⟩
      · simp only [mem_insert,mem_singleton]
        omega
      · simp
      · intro H _ f hf _
        rcases show m = 0 ∨ m = 1 by omega with rfl | rfl <;> simp [hf]

variable {p d : ℕ}
abbrev V (p d : ℕ) := Fin d → ZMod p
abbrev W (p d : ℕ) := V p (d+1)

def join (a : ZMod p) (x : V p d) : W p d := Fin.cons a x

@[simp] lemma join_zero (a : ZMod p) (x : V p d) : join a x 0 = a := rfl
@[simp] lemma tail_join (a : ZMod p) (x : V p d) : Fin.tail (join a x) = x :=
  Fin.tail_cons _ _

lemma head_zero (p d : ℕ) [Fact p.Prime] :
    (univ.filter (fun x : W p d => x 0 = 0)).card = p^d := by
  have hc : (univ : Finset (V p d)).card = p^d := by simp [ZMod.card]
  rw [← hc,eq_comm]
  refine card_bij (fun x _ => join 0 x) (fun x _ => by simp) ?_ ?_
  · intro x _ y _ h
    simpa using congrArg (fun z : W p d => Fin.tail z) h
  · intro x hx
    refine ⟨Fin.tail x,mem_univ _,?_⟩
    unfold join
    rw [← (mem_filter.mp hx).2]
    exact Fin.cons_self_tail x

variable [Fact p.Prime] (S : Finset (V p d))

def g (x : W p d) : V p d :=
  if x 0 = 1 ∧ Fin.tail x ∈ S then Fin.tail x else 0

lemma off {x : W p d} (hx : x 0 ≠ 1) : g S x = 0 := ite_eq_right (fun h => hx h.1)

lemma on_set {x : V p d} (h : x ∈ S) : g S (join 1 x) = x := by simp [g,h]

lemma mem_g (h0 : 0 ∈ S) (x : W p d) : g S x ∈ S := by
  unfold g
  split
  · exact (by assumption : x 0 = 1 ∧ Fin.tail x ∈ S).2
  · exact h0

lemma range_g (h0 : 0 ∈ S) : univ.image (g S) = S := by
  ext y
  exact ⟨fun h => by obtain ⟨x,_,rfl⟩ := mem_image.mp h; exact mem_g S h0 x,
    fun h => mem_image.mpr ⟨join 1 y,mem_univ _,on_set S h⟩⟩

def graph := univ.image (fun x : W p d => (x,g S x))
def diffs := (graph S ×ˢ graph S).image (fun z => z.1 - z.2)

lemma lower_nat :
    (p^(d+1) - p^d) * S.card ≤ (diffs S).card := by
  let T := univ.filter (fun x : W p d => ¬x 0 = 0)
  have ht : T.card = p^(d+1) - p^d := by
    have h := card_filter_add_card_filter_not (s := univ) (fun x : W p d => x 0 = 0)
    rw [head_zero,card_univ,show Fintype.card (W p d) = p^(d+1) by simp [ZMod.card]] at h
    unfold T
    omega
  rw [← ht,← card_product]
  apply card_le_card
  rintro ⟨v,y⟩ hv
  obtain ⟨h1,h2⟩ := mem_product.mp hv
  have hv0 : v 0 ≠ 0 := (mem_filter.mp h1).2
  let x := join (1 : ZMod p) y
  have he : (x-v) 0 ≠ 1 := by simp [x,hv0]
  have hm (z : W p d) : (z,g S z) ∈ graph S := mem_image_of_mem _ (mem_univ z)
  refine mem_image.mpr ⟨((x,g S x),x-v,g S (x-v)),mem_product.mpr ⟨hm x,hm _⟩,?_⟩
  exact Prod.ext (sub_sub_cancel _ _) (by change g S x - g S (x-v) = y; rw [off S he,sub_zero]; exact on_set S h2)

omit [Fact p.Prime] in
lemma pair_bound (f : V p d × V p d → V p d) :
    ((S ×ˢ S).image f).card ≤ S.card ^ 2 :=
  card_image_le.trans (by rw [card_product,sq])

lemma upper_nat (h0 : 0 ∈ S) :
    (diffs S).card ≤ p^(d+1) * (S.card + S.card) + p^d * S.card^2 := by
  let T := univ.filter (fun x : W p d => x 0 = 0)
  let A := S ∪ S.image Neg.neg
  let B := (S ×ˢ S).image (fun z => z.1 - z.2)
  have ha : A.card ≤ S.card + S.card := (card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _)
  have hsub : diffs S ⊆ (univ ×ˢ A) ∪ (T ×ˢ B) := by
    rintro z hz
    obtain ⟨⟨a,b⟩,h,rfl⟩ := mem_image.mp hz
    obtain ⟨ha,hb⟩ := mem_product.mp h
    obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    change (x-y,g S x - g S y) ∈ _
    by_cases he : x 0 = y 0
    · refine mem_union_right _ (mem_product.mpr ⟨?_,mem_image.mpr ⟨(g S x,g S y),
        mem_product.mpr ⟨mem_g S h0 x,mem_g S h0 y⟩,rfl⟩⟩)
      exact mem_filter.mpr ⟨mem_univ _,sub_eq_zero.mpr he⟩
    refine mem_union_left _ (mem_product.mpr ⟨mem_univ _,?_⟩)
    by_cases hy : y 0 = 1
    · rw [off S (show x 0 ≠ 1 by rwa [← hy]),zero_sub]
      exact mem_union_right _ (mem_image_of_mem _ (mem_g S h0 y))
    · rw [off S hy,sub_zero]
      exact mem_union_left _ (mem_g S h0 x)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  rw [card_product,card_product,card_univ,show Fintype.card (W p d) = p^(d+1)
    by simp [ZMod.card],show T.card = p^d from head_zero _ _]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ (pair_bound S _))

def Z (x y : W p d) := g S x + g S y - g S (x+y)

lemma z_bound (h0 : 0 ∈ S) :
    (univ.image (fun z : W p d × W p d => Z S z.1 z.2)).card ≤ 2*S.card^2 := by
  let A := (S ×ˢ S).image (fun z => z.1 + z.2)
  let B := (S ×ˢ S).image (fun z => z.1 - z.2)
  rw [two_mul]
  refine le_trans (b := (A ∪ B).card) (card_le_card ?_)
    ((card_union_le _ _).trans (Nat.add_le_add (pair_bound S _) (pair_bound S _)))
  intro z hz
  obtain ⟨⟨x,y⟩,_,rfl⟩ := mem_image.mp hz
  change g S x + g S y - g S (x+y) ∈ _
  by_cases h : (x+y) 0 = 1
  · refine mem_union_right _ (mem_image.mpr ⟨(g S x + g S y,g S (x+y)),
      mem_product.mpr ⟨?_,mem_g S h0 _⟩,rfl⟩)
    by_cases hx : x 0 = 1
    · have hy : y 0 ≠ 1 := by
        rw [Pi.add_apply,hx,add_eq_left] at h
        rw [h]
        exact zero_ne_one
      rw [off S hy,add_zero]
      exact mem_g S h0 x
    · rw [off S hx,zero_add]
      exact mem_g S h0 y
  · rw [off S h,sub_zero]
    exact mem_union_left _ (mem_image.mpr ⟨(g S x,g S y),
      mem_product.mpr ⟨mem_g S h0 x,mem_g S h0 y⟩,rfl⟩)

lemma after_two (a b : V p d) :
    g S (join 1 a + join 1 b) = 0 := by
  apply off
  simp

lemma realizes (h0 : 0 ∈ S) {y : V p d} (hy : y ∈ S) :
    ∃ x z, Z S x z = y := by
  refine ⟨join 1 y,join 1 0,?_⟩
  rw [Z,on_set S hy,on_set S h0,after_two,add_zero,sub_zero]

lemma relation (hp : 5 ≤ p) (h0 : 0 ∈ S) {H : Type} [AddCommGroup H] (u : V p d → H)
    (hu : ∀ x y z, u (Z S x y) + u (Z S (x+y) z) = u (Z S x (y+z)) + u (Z S y z))
    {a b : V p d} (ha : a ∈ S) (hb : b ∈ S) :
    u (a+b) - u 0 = u a - u 0 + (u b - u 0) := by
  have ht : (1 : ZMod p) + 1 ≠ 0 := by
    rw [ne_eq,one_add_one_eq_two,← Nat.cast_ofNat,ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  have hg : g S (join 1 a + join 1 b + join 1 0) = 0 := by
    apply off
    simpa only [Pi.add_apply,join_zero,ne_eq,add_eq_right] using ht
  have h := hu (join 1 a) (join 1 b) (join 1 0)
  simp only [Z,← add_assoc,hg,after_two,on_set S ha,on_set S hb,
    on_set S h0,add_zero,sub_zero] at h
  calc
    _ = (u (a+b) + u 0) - u 0 - u 0 := by abel
    _ = _ := by rw [h]; abel

lemma bounds (h0 : 0 ∈ S) :
    (1 - (p:ℝ)⁻¹) * S.card ≤ ((diffs S).card:ℝ) / p^(d+1) ∧
    ((diffs S).card:ℝ) / p^(d+1) ≤ 2*S.card + (S.card:ℝ)^2/p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hl := lower_nat S
  have hh := upper_nat S h0
  have hn : p^d ≤ p^(d+1) := Nat.pow_le_pow_right hp (Nat.le_succ d)
  have hr : ((p:ℝ)^(d+1) - (p:ℝ)^d) * S.card ≤ (diffs S).card := by
    exact_mod_cast hl
  have hr' : ((diffs S).card:ℝ) ≤ (p:ℝ)^(d+1)*(S.card + (S.card:ℝ)) + (p:ℝ)^d*S.card^2 := by
    exact_mod_cast hh
  constructor
  · rw [le_div_iff₀ (by positivity),pow_succ]
    rw [pow_succ] at hr
    refine le_trans (le_of_eq ?_) hr
    field_simp
  · rw [div_le_iff₀ (by positivity),pow_succ]
    rw [pow_succ] at hr'
    refine le_trans hr' (le_of_eq ?_)
    field_simp
    ring

lemma size_limit {p d m : ℕ} (hp : 5 ≤ p) (hm : m ≤ d*(2*Nat.log 2 p + 2)) :
    (m:ℝ) ≤ (4 / Real.log 2) * d * Real.log p := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl : (2:ℝ) ^ Nat.log 2 p ≤ (p:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : p ≠ 0)
  have hu := Real.log_le_log (by positivity) hl
  rw [Real.log_pow] at hu
  have hk : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) (by exact_mod_cast
    (show 2 ≤ p by omega))
  calc
    (m:ℝ) ≤ (d:ℝ) * (2*(Nat.log 2 p : ℝ) + 2) := by exact_mod_cast hm
    _ ≤ (d:ℝ) * (4 * Real.log p / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [le_div_iff₀ h2]
      linarith
    _ = _ := by ring

end
end TorsionChain
open TorsionChain

theorem Conjectures.BenGreen.U4Torsion : (
by
  classical
  exact
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ d : ℕ, 1 ≤ d →
    let Y := Fin d → ZMod p
    ∃ n : ℕ,
    let V := Fin n → ZMod p
    ∃ g : V → Y,
    let D := Finset.univ.image (fun x : V => (x,g x))
    let M := ((Finset.univ.image g).card : ℝ)
    let R := (((D ×ˢ D).image (fun z => z.1 - z.2)).card : ℝ) / (p : ℝ)^n
    let Z := fun x y => g x + g y - g (x+y)
    M ≤ K*d*Real.log p ∧ (1 - (p : ℝ)⁻¹)*M ≤ R ∧ R ≤ 2*M + M^2/p ∧
    ((Finset.univ.image (fun a : V × V => Z a.1 a.2)).card : ℝ) ≤ 2*M^2 ∧
    (∀ (H : Type) [AddCommGroup H] (u : Y → H),
     (∀ x y z, u (Z x y) + u (Z (x+y) z) = u (Z x (y+z)) + u (Z y z)) →
     ∀ i : Fin d, let e := Pi.single i (1 : ZMod p)
       (∃ x y, Z x y = e) ∧ (∃ x y, Z x y = 0) ∧ p • (u e - u 0) = 0)) := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨4 / Real.log 2, by positivity, ?_⟩
  intro p _ hp d hd Y
  obtain ⟨C,h0,h1,_,hc,hi⟩ := chain p
  let e := fun i : Fin d => (Pi.single i (1 : ZMod p) : Y)
  let S := (univ ×ˢ C).image (fun z : Fin d × ℕ => z.2 • e z.1)
  have hm (i : Fin d) (a : ℕ) (ha : a ∈ C) : a • e i ∈ S :=
    mem_image.mpr ⟨(i,a),mem_product.mpr ⟨mem_univ _,ha⟩,rfl⟩
  have hs : (0 : Y) ∈ S := by simpa using hm ⟨0,hd⟩ 0 h0
  refine ⟨d+1, ?_⟩
  intro V
  refine ⟨g S,?_⟩
  intro D M R Z
  have hr : M = (S.card:ℝ) := by unfold M; rw [range_g S hs]
  rw [hr]
  refine ⟨size_limit hp ?_,(bounds S hs).1,(bounds S hs).2,?_,?_⟩
  · refine card_image_le.trans ?_
    rw [card_product,card_univ,Fintype.card_fin]
    exact Nat.mul_le_mul_left _ hc
  · exact_mod_cast z_bound S hs
  · intro H _ u hu i
    have hei : e i ∈ S := by simpa using hm i 1 h1
    refine ⟨realizes S hs hei,realizes S hs hs,?_⟩
    have he := hi H (fun a => u (a • e i) - u 0) (by simp) (by
      intro a ha b hb
      rw [add_smul]
      exact relation S hp hs u hu (hm i a ha) (hm i b hb))
    rw [ZModModule.char_nsmul_eq_zero p,one_smul,sub_self] at he
    exact he.symm
