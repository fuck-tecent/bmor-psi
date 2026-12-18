import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open Finset
namespace RankRepair
noncomputable section
variable {p : ℕ} [Fact p.Prime]
abbrev Mat (p : ℕ) := Matrix (ZMod p) (ZMod p) (ZMod p)
def spot (i : ZMod p) : Mat p :=
  Matrix.of fun a b => if a = i ∧ b = i then 1 else 0
def seg (a : ZMod p) := ∑ i ∈ range a.val, spot (i : ZMod p)
def defect (a b : ZMod p) := seg a + seg b - seg (a+b) + spot (a+b)

lemma rank_diff {K ι : Type} [Field K] [Fintype ι] (A B : Matrix ι ι K) : (A-B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))
  apply Submodule.finrank_mono
  rintro _ ⟨x,rfl⟩
  rw [Matrix.mulVecLin_apply,Matrix.sub_mulVec,sub_eq_add_neg]
  exact Submodule.add_mem_sup ⟨x,rfl⟩ (Submodule.neg_mem _ ⟨x,rfl⟩)

lemma minus_one (i : ZMod p) : (-spot i).rank = 1 := by
  have he : -spot i = Matrix.diagonal (fun a => if a = i then (-1:ZMod p) else 0) := by
    ext a b
    by_cases h : a = b
    · subst b
      by_cases ha : a = i <;> simp [spot,ha]
    · simp [spot,h,show ¬(a = i ∧ b = i) from
        fun hu => h (hu.1.trans hu.2.symm)]
  rw [he]
  rw [Matrix.rank_diagonal (fun a => if a = i then (-1:ZMod p) else 0),Fintype.card_subtype]
  simp
  exact card_eq_one.mpr ⟨i,by ext x; simp⟩

lemma constant_repair (L : Mat p →ₗ[ZMod p] Mat p) (B : Mat p)
    (h : ∀ a b d, (L (defect a b)+B) + (L (defect (a+b) d)+B) =
      (L (defect a (b+d))+B) + (L (defect b d)+B)) (a b : ZMod p) :
    L (defect a b)+B = L (spot 0)+B := by
  have he (x : ZMod p) : L (spot x) = L (spot 0) := by
    have hh := h x 0 0
    simp [defect,seg] at hh
    exact hh
  have hu (x : ZMod p) : L (seg x) = x • L (spot 0) := by
    unfold seg
    rw [map_sum]
    simp only [he,sum_const,card_range]
    rw [← Nat.cast_smul_eq_nsmul (R := ZMod p),ZMod.natCast_zmod_val]
  rw [defect,map_add,map_sub,map_add,hu,hu,hu,he (a+b),add_smul,sub_self,zero_add]

lemma seg_entry (a i j : ZMod p) :
    seg a i j = if i = j ∧ i.val < a.val then 1 else 0 := by
  rw [seg,Matrix.sum_apply]
  have he (k : ℕ) (hk : k ∈ range a.val) :
      spot (k : ZMod p) i j = if k = i.val then (if i=j then 1 else 0) else 0 := by
    have hv := ZMod.val_natCast_of_lt ((mem_range.mp hk).trans (ZMod.val_lt a))
    by_cases hi : k = i.val
    · subst k
      simp [spot,eq_comm]
    · have hn : i ≠ (k:ZMod p) := fun e => hi (by rw [e,hv])
      simp [spot,hn,hi]
  rw [sum_congr rfl he,sum_ite_eq']
  simp only [mem_range]
  split_ifs <;> grind

variable {k : ℕ}

def band (p k d : ℕ) (i : Fin k) : ZMod p := ↑(d+i.val)

omit [Fact p.Prime] in
lemma band_val {d : ℕ} (h : d+k ≤ p) (i : Fin k) :
    (band p k d i).val = d + i.val := ZMod.val_natCast_of_lt (by omega)

omit [Fact p.Prime] in
lemma band_inj {d : ℕ} (h : d+k ≤ p) : Function.Injective (band p k d) := by
  intro i j hij
  have hh := congrArg ZMod.val hij
  rw [band_val h,band_val h] at hh
  exact Fin.ext (Nat.add_left_cancel hh)

lemma window (hk : 8*k ≤ p) (u v : Fin k) :
    k ≤ (defect (band p k (2*k) u) (band p k (3*k) v) -
         defect (band p k 0 u) (band p k (3*k) v)).rank := by
  let a := band p k 0 u
  let b := band p k (3*k) v
  let c := band p k (2*k) u
  let r := band p k k
  have hi := band_inj (show k+k ≤ p by omega)
  have hr (i : Fin k) : (r i).val = k+i.val := band_val (by omega) i
  have ha : a.val = 0+u.val := band_val (by omega) u
  have hc : c.val = 2*k+u.val := band_val (by omega) u
  have hb : b.val = 3*k+v.val := band_val (by omega) v
  have hab : (a+b).val = a.val+b.val := ZMod.val_add_of_lt (by omega)
  have hcb : (c+b).val = c.val+b.val := ZMod.val_add_of_lt (by omega)
  have he : (defect c b - defect a b).submatrix r r = 1 := by
    ext i j
    have ha' := hr i
    have h₁ : r i ≠ a+b := fun h => by rw [h] at ha'; omega
    have h₂ : r i ≠ c+b := fun h => by rw [h] at ha'; omega
    have h₃ : (r i).val < c.val := by omega
    have h₄ : ¬(r i).val < a.val := by omega
    have h₅ : (r i).val < (c+b).val := by omega
    have h₆ : (r i).val < (a+b).val := by omega
    have hh : r i = r j ↔ i = j := hi.eq_iff
    simp only [Matrix.submatrix_apply,Matrix.sub_apply,defect,Matrix.add_apply,
      seg_entry,spot,Matrix.of_apply,Matrix.one_apply,h₁,h₂,h₃,h₄,h₅,h₆,hh,and_true,and_false,false_and,ite_false]
    split_ifs <;> ring
  have hu := Matrix.rank_submatrix_le (defect c b - defect a b) r r
  rw [he,Matrix.rank_one,Fintype.card_fin] at hu
  exact hu

lemma band_sum {d : ℕ} (hd : d+k ≤ p) (g : ZMod p → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ i : Fin k, g (band p k d i) ≤ ∑ x, g x := by
  rw [← sum_image (band_inj hd).injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => hg x

lemma square_sum {d : ℕ} (hd : d+k ≤ p) (hk : 8*k ≤ p)
    (g : ZMod p → ZMod p → ℝ) (hg : ∀ x y, 0 ≤ g x y) :
    ∑ i : Fin k, ∑ j : Fin k, g (band p k d i) (band p k (3*k) j) ≤ ∑ x, ∑ y, g x y := by
  apply le_trans _ (band_sum hd (fun x => ∑ y, g x y)
    (fun x => sum_nonneg fun y _ => hg x y))
  exact sum_le_sum fun i _ => band_sum (show 3*k+k ≤ p by omega) _ (hg _)

lemma total_cost (hp : 16 ≤ p) (B : Mat p) :
    (1/8192:ℝ) * (p:ℝ)^3 ≤ ∑ a, ∑ b, ((defect a b - B).rank : ℝ) := by
  let k := p/8
  have hk : 8*k ≤ p := by unfold k; omega
  let g (a b : ZMod p) := ((defect a b - B).rank : ℝ)
  have hg (a b) : 0 ≤ g a b := by unfold g; positivity
  have hl (u v : Fin k) : (k:ℝ) ≤
      g (band p k (2*k) u) (band p k (3*k) v) + g (band p k 0 u) (band p k (3*k) v) := by
    have hx := rank_diff (defect (band p k (2*k) u) (band p k (3*k) v)-B)
      (defect (band p k 0 u) (band p k (3*k) v)-B)
    rw [sub_sub_sub_cancel_right] at hx
    unfold g
    exact_mod_cast (window hk u v).trans hx
  have ha := sum_le_sum (s := univ) (fun u _ => sum_le_sum (s := univ) (fun v _ => hl u v))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sum_add_distrib] at ha
  have hb := ha.trans (add_le_add
    (square_sum (show 2*k+k ≤ p by omega) hk g hg)
    (square_sum (show 0+k ≤ p by omega) hk g hg))
  have hpk : (p:ℝ) ≤ 16*(k:ℝ) := by
    exact_mod_cast (show p ≤ 16*k by unfold k; omega)
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ (p:ℝ)) hpk 3
  change _ ≤ ∑ a, ∑ b, g a b
  linarith

end
end RankRepair
open RankRepair

theorem Conjectures.BenGreen.U4Repair : (
by
  classical
  exact
    ∃ c : ℝ, 0 < c ∧ ∃ p₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime], p₀ ≤ p →
    let M := Matrix (ZMod p) (ZMod p) (ZMod p)
    let E := fun i : ZMod p => Matrix.of (fun a b : ZMod p => if a = i ∧ b = i then (1 : ZMod p) else 0)
    let C := fun a : ZMod p => ∑ i ∈ Finset.range a.val, E (i : ZMod p)
    let Z := fun a b => C a + C b - C (a+b) + E (a+b)
    (∀ a b, Matrix.rank (C a + C b - C (a+b) - Z a b) = 1) ∧
    (∀ (L : M →ₗ[ZMod p] M) (B : M),
     let J := fun a b => L (Z a b) + B
     (∀ a b d, J a b + J (a+b) d = J a (b+d) + J b d) →
     c * (p : ℝ)^3 ≤ ∑ a, ∑ b, (Matrix.rank (Z a b - J a b) : ℝ))) := by
  refine ⟨1/8192,by norm_num,16,?_⟩
  intro p _ hp M E C Z
  constructor
  · intro a b
    unfold Z
    rw [sub_add_eq_sub_sub,sub_self,zero_sub]
    exact minus_one _
  · intro L B J h
    have he (a b : ZMod p) : J a b = L (spot 0) + B := constant_repair L B h a b
    simp only [he]
    exact total_cost hp (L (spot 0) + B)
