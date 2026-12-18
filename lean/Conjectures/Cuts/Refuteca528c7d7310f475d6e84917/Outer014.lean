import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer004
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer011
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer013
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src138

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical Matrix

variable {σ I α β Row Col : Type} [Fintype σ] [Fintype I] [DecidableEq I]
variable {p s J : ℕ} [Fact p.Prime] [NeZero s]
variable {r e D d b : ℝ} {A : I → σ → ℤ}
variable {S : Set (σ → W p s (ZMod p))} {z : α → σ → W p s (ZMod p)}
variable {L : β → σ →₀ ℕ} {h : MvPolynomial σ (ZMod p)}
variable {T₁ T₂ : Finset (σ →₀ ℕ)}

abbrev Mask (s p : ℕ) [Fact p.Prime] := G (Fin 4) s (W p s (ZMod p))

def Reads [Fintype Row] (F : Dec (Fin 4) I (ZMod p) Row Col p s D d)
    (b : ℝ) (m : I → Mask s p) (x : Row → ZMod p) (y : Col → ZMod p) : Prop :=
  ∀ J : Finset I, (J.card:ℝ) ≤ b*Fintype.card I →
    ∀ v : I → (Ambient (Fin 4) s p D) → ZMod p, (∀ i ∉ J, v i ∈ (frame (largeMonomials (Fin 4) s p D) (smallMonomials (Fin 4) s p d) (m i)).mulVecLin.range) →
      F *ᵥ wired v x = wired (fun i => tests (largeMonomials (Fin 4) s p D) (smallMonomials (Fin 4) s p d) (ZMod p) *ᵥ v i) y

open Probes

def Robust (A : I → σ → ℤ) (S : Set (σ → W p s (ZMod p)))
    (z : α → σ → W p s (ZMod p)) (L : β → σ →₀ ℕ) (h : MvPolynomial σ (ZMod p))
    (J : ℕ) (T₁ T₂ : Finset (σ →₀ ℕ)) (D d b : ℝ) : Prop :=
  ∀ c : W p s (ZMod p), IsUnit c → ∀ g : I → Mask s p,
    ∃ F : Dec (Fin 4) I (ZMod p) (↥T₁ ⊕ ↥T₂) (α×β) p s D d,
      (∀ a : α×β, Reads F b (shifted c g (polarCenter A (z a.1)))
        (firstProbe T₁ T₂ (center (z a.1)) (L a.2)) (fun a' => if a' = a then 1 else 0)) ∧
      (∀ ζ ∈ S, ∀ k : σ →₀ ℕ, k.degree ≤ J →
        Reads F b (shifted c g (polarCenter A ζ))
          (firstProbe T₁ T₂ (center ζ) k - secondProbe T₁ T₂ h (center ζ) k) 0)

theorem robust_of_polar [Fintype α] [Fintype β]
    (hd : 0 ≤ d) (he : 0 ≤ e) (hDE : s*d + s*e ≤ D)
    (hr : (d+b*D)*Fintype.card I ≤ r)
    (u : PolarWMatrix A S z L h r e J T₁ T₂) :
    Robust A S z L h J T₁ T₂ D d b := by
  obtain ⟨M,hM,ht,ha⟩ := u
  intro c hc g
  obtain ⟨v,hv⟩ := hc.exists_left_inv
  have hs : (s:ℝ)*d ≤ D := (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) he)).trans hDE
  refine ⟨decoder hs v g M,?_,?_⟩
  · intro a
    apply decoder_vector v c hv hd he hs hDE hr g _ (M:=M) hM
    intro a'
    simpa only [apply_ite C,map_one,map_zero] using ht a' a
  · intro ζ hζ k hk
    apply decoder_vector v c hv hd he hs hDE hr g _ (M:=M) hM
    intro a
    simp only [Pi.sub_apply,Pi.zero_apply,map_sub,map_zero,mul_sub,Finset.sum_sub_distrib,
      Jet,sub_zero]
    simpa only [Jet,map_sub] using ha ζ hζ k hk a

end Singmaster.Graph
end

end Src138

section Src139

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial

namespace Probes

abbrev Pair := Fin 2 ⊕ Fin 2
abbrev Source := Option Pair
abbrev Vars (k : ℕ) := Pair ⊕ Option (Fin k)
abbrev Test := Option (Pair ⊕ Bool)

def sx (i : Fin 2) : Source := some (.inl i)
def sy (i : Fin 2) : Source := some (.inr i)
def sg : Source := none
def x {k : ℕ} (i : Fin 2) : Vars k := .inl (.inl i)
def y {k : ℕ} (i : Fin 2) : Vars k := .inl (.inr i)
def theta {k : ℕ} : Vars k := .inr none
def digit {k : ℕ} (i : Fin k) : Vars k := .inr (some i)

def size (n : Fin 2 → ℕ) : Source → ℕ
  | none => 1
  | some (.inl i) => n i
  | some (.inr _) => 1

def rate (l : Fin 2 → ℕ) (η : ℝ) : Source → ℝ
  | none => 1
  | some (.inl i) => (l i:ℝ)⁻¹
  | some (.inr _) => 2*η

def src (l : Fin 2 → ℕ) (η : ℝ) (k : ℕ) : Test → Source → ℝ
  | none => rate l η
  | some (.inl i) => fun z => if z = some i then 1 else 0
  | some (.inr false) => fun z => if z = none then k else 0
  | some (.inr true) => fun z => if z = none then 1 else 0

def tgt (l : Fin 2 → ℕ) (η : ℝ) (k : ℕ) : Test → Vars k → ℝ
  | none => Sum.elim (fun i => rate l η (some i)) (fun _ => (k:ℝ)⁻¹)
  | some (.inl i) => fun z => if z = Sum.inl i then 1 else 0
  | some (.inr false) => fun z => if z = theta then 1 else 0
  | some (.inr true) => Sum.elim (fun _ => 0) (fun i => if i = none then 0 else 1)

def unitCost (l : Fin 2 → ℕ) (k : ℕ) : Test → ℝ
  | none => 1
  | some (.inl (.inl i)) => l i
  | some (.inl (.inr _)) => 1
  | some (.inr false) => k
  | some (.inr true) => 1

def budget (j c : ℕ) : ℝ := 10*(j+c+1:ℝ)

def broad (l : Fin 2 → ℕ) (k j c : ℕ) (i : Test) : ℝ :=
  budget j c * unitCost l k i

def narrow (l : Fin 2 → ℕ) (k j c : ℕ) (i : Test) : ℝ :=
  if i = none then (j:ℝ)-1/2 else broad l k j c i

def substitute (K : Type*) [Field K] (p s k : ℕ) [Fact p.Prime] :
    Source → W p s (WP (Vars k) s K)
  | none => wDigits K p s theta digit
  | some i => wx (Sum.inl i)

def digits (K : Type*) [Field K] (k : ℕ) := digitPoly (σ:=Vars k) K theta digit

end Probes
end Singmaster
end

end Src139

section Src140

noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

private theorem rate_nonneg (l : Fin 2 → ℕ) {η : ℝ} (hη : 0 ≤ η) (r : Source) :
    0 ≤ rate l η r := by
  cases r with
  | none => norm_num [rate]
  | some r => cases r <;> simp [rate] <;> positivity

private theorem rate_le_one (l : Fin 2 → ℕ) (hl : ∀ i, 0 < l i)
    {η : ℝ} (hη : η ≤ 1/2) (r : Source) : rate l η r ≤ 1 := by
  cases r with
  | none => norm_num [rate]
  | some r =>
    cases r with
    | inl i =>
      have h : (1:ℝ) ≤ l i := by exact_mod_cast hl i
      simpa [rate] using inv_le_one_of_one_le₀ h
    | inr i => change 2*η ≤ 1; linarith

theorem tgt_le_one (l : Fin 2 → ℕ) {η : ℝ} (hl : ∀ i, 0 < l i) (hη : η ≤ 1/2)
    {k : ℕ} (hk : 0 < k) (i : Test) (r : Vars k) : tgt l η k i r ≤ 1 := by
  cases i with
  | none =>
    cases r with
    | inl r => exact rate_le_one l hl hη (some r)
    | inr r =>
      have h : (1:ℝ) ≤ k := by exact_mod_cast hk
      exact inv_le_one_of_one_le₀ h
  | some i =>
    cases i with
    | inl a => simp only [tgt]; split <;> norm_num
    | inr a =>
      cases a
      · simp only [tgt]; split <;> norm_num
      · cases r
        · norm_num [tgt]
        · simp only [tgt, Sum.elim_inr]; split <;> norm_num

private theorem tgt_nonneg (l : Fin 2 → ℕ) {η : ℝ} (hη : 0 ≤ η)
    (k : ℕ) (i : Test) (r : Vars k) : 0 ≤ tgt l η k i r := by
  cases i with
  | none =>
    cases r with
    | inl r => exact rate_nonneg l hη (some r)
    | inr r => change 0 ≤ (k:ℝ)⁻¹; positivity
  | some i =>
    cases i with
    | inl a => simp only [tgt]; split <;> norm_num
    | inr a =>
      cases a
      · simp only [tgt]; split <;> norm_num
      · cases r
        · norm_num [tgt]
        · simp only [tgt, Sum.elim_inr]; split <;> norm_num

private theorem src_nonneg (l : Fin 2 → ℕ) {η : ℝ} (hη : 0 ≤ η)
    (k : ℕ) (i : Test) (r : Source) : 0 ≤ src l η k i r := by
  cases i with
  | none => exact rate_nonneg l hη r
  | some i =>
    cases i with
    | inl a => simp only [src]; split <;> norm_num
    | inr a => cases a <;> simp only [src] <;> split <;> positivity

private theorem unitCost_nonneg (l : Fin 2 → ℕ) (k : ℕ) (i : Test) :
    0 ≤ unitCost l k i := by
  cases i with
  | none => norm_num [unitCost]
  | some i =>
    cases i with
    | inl a => cases a <;> simp [unitCost]
    | inr a => cases a <;> simp [unitCost]

private theorem tgt_inl_eq_src (l : Fin 2 → ℕ) (η : ℝ) (k : ℕ) (i : Test) (r : Pair) :
    tgt l η k i (.inl r) = src l η k i (some r) := by
  cases i with
  | none => rfl
  | some i =>
    cases i with
    | inl a => simp [tgt,src]
    | inr a => cases a <;> simp [tgt,src,theta]

private theorem digit_cost_le (l : Fin 2 → ℕ) (η : ℝ) {k : ℕ} (hk : 0 < k)
    (i : Test) (a : Fin k) :
    (a.val:ℝ)*tgt l η k i theta+tgt l η k i (digit a) ≤ src l η k i sg := by
  cases i with
  | none =>
    simp only [tgt,theta,digit,Sum.elim_inr,src,sg,rate]
    rw [← add_one_mul, ← div_eq_mul_inv]
    have hp : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
    apply (div_le_iff₀ hp).mpr
    have hle : ((a.val+1:ℕ):ℝ) ≤ k := Nat.cast_le.mpr a.isLt
    norm_num at hle ⊢
    exact hle
  | some i =>
    cases i with
    | inl r => simp [tgt,src,theta,digit,sg]
    | inr r =>
      cases r
      · simpa [tgt,src,theta,digit,sg] using (Nat.cast_le.mpr a.isLt.le : (a.val:ℝ) ≤ k)
      · simp [tgt,src,theta,digit,sg]

private theorem src_size_le (l n : Fin 2 → ℕ) {η : ℝ} (hη : η ≤ 1/2)
    (hl : ∀ i, 0 < l i) (hn : ∀ i, (n i:ℝ) ≤ (1+η)*l i) (k : ℕ)
    (i : Test) (r : Source) : src l η k i r*(size n r:ℝ) ≤ 2*unitCost l k i := by
  have hnl (i : Fin 2) : (n i:ℝ) ≤ 2*l i :=
    (hn i).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  cases i with
  | none =>
    cases r with
    | none => norm_num [src,rate,size,unitCost]
    | some r =>
      cases r with
      | inl a =>
        change (l a:ℝ)⁻¹*(n a:ℝ) ≤ 2*1
        have hp : 0 < (l a:ℝ) := Nat.cast_pos.mpr (hl a)
        rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ hp]
        simpa using hnl a
      | inr a => simp [src,rate,size,unitCost]; linarith
  | some i =>
    cases i with
    | inl a =>
      by_cases he : r = some a
      · subst r
        cases a
        · simpa [src,size,unitCost] using hnl _
        · norm_num [src,size,unitCost]
      · simp only [src,ite_eq_right he,zero_mul]
        exact mul_nonneg (by norm_num) (unitCost_nonneg l k _)
    | inr a =>
      cases a <;> cases r <;> simp [src,size,unitCost] <;> linarith [Nat.cast_nonneg (α:=ℝ) k]

private theorem route_upper (l n : Fin 2 → ℕ) {η : ℝ} (hη : η ≤ 1/2)
    (hl : ∀ i, 0 < l i) (hn : ∀ i, (n i:ℝ) ≤ (1+η)*l i)
    (k j c : ℕ) (i : Test) :
    (j+c:ℝ)*(∑ r, src l η k i r*(size n r:ℝ)) ≤ broad l k j c i := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun r _ => src_size_le l n hη hl hn k i r)
  have hcard : Fintype.card Source = 5 := by decide
  simp only [Finset.sum_const,Finset.card_univ,hcard,nsmul_eq_mul,Nat.cast_ofNat] at hs
  have hh := mul_le_mul_of_nonneg_left hs (show 0 ≤ (j+c:ℝ) by positivity)
  unfold broad budget
  nlinarith [unitCost_nonneg l k i]

theorem substitute_wRoute (K : Type*) [Field K] (p s k j c : ℕ) [Fact p.Prime]
    [NeZero s] [CharP K p] (l n : Fin 2 → ℕ) (η : ℝ)
    (hk : 0 < k) (hj : 0 < j) (hl : ∀ i, 0 < l i) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1/2)
    (hn : ∀ i, (n i:ℝ) ≤ (1+η)*l i) :
    WRoute j c (size n) sg (rate l η) (substitute K p s k) (digits K k)
      (src l η k) (tgt l η k) (narrow l k j c) (broad l k j c) := by
  refine ⟨?_,?_,?_,?_,?_,src_nonneg l hη₀ k,tgt_nonneg l hη₀ k,?_,?_,
    route_upper l n hη₁ hl hn k j c,?_⟩
  · intro i
    cases i with
    | none => exact wDigits_energy theta digit
    | some i => exact WEnergy.wx
  · intro z i
    cases i with
    | none => exact WJetAdmissible.digitSum z Finset.univ theta Fin.val digit
    | some i => exact WJetAdmissible.wx z _
  · exact wDigits_base_pow theta digit j
  · intro i
    exact digitPoly_deg theta digit _ (digit_cost_le l η hk i)
  · intro i r
    cases r with
    | none => exact wDigits_wDeg theta digit _ (digit_cost_le l η hk i)
    | some r =>
      rw [← tgt_inl_eq_src l η k i r]
      exact WDeg.wx_scaled
  · intro i
    by_cases hi : i = none
    · subst i
      have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
      simp only [narrow,ite_true]
      linarith
    · rw [narrow,ite_eq_right hi]
      exact mul_nonneg (by unfold budget; positivity) (unitCost_nonneg l k i)
  · intro i
    exact mul_nonneg (by unfold budget; positivity) (unitCost_nonneg l k i)
  · intro i
    by_cases hi : i = none
    · subst i
      exact Or.inl ⟨rfl,by simp [narrow]⟩
    · exact Or.inr (by simpa only [narrow,ite_eq_right hi] using route_upper l n hη₁ hl hn k j c i)

end Singmaster.Probes
end

end Src140

section Src141

noncomputable section
namespace Singmaster.Probes

def allow₁ (l : Fin 2 → ℕ) (k j c T : ℕ) (i : Test) : ℝ :=
  if i = none then ((j:ℝ)-1/4)*T else 2*broad l k j c i*T

def allow₂ (l : Fin 2 → ℕ) (k j c T : ℕ) (i : Test) : ℝ :=
  2*broad l k j c i*T

def extra (U l : Fin 2 → ℕ) (η : ℝ) (k J : ℕ) (i : Test) : ℝ :=
  (U 0:ℝ)*(J+1:ℕ)*tgt l η k i (x 0) +
    (U 1:ℝ)*(J+1:ℕ)*tgt l η k i (x 1)

theorem one_le_unitCost {l : Fin 2 → ℕ} {k : ℕ}
    (hl : ∀ i, 0 < l i) (hk : 0 < k) (i : Test) : 1 ≤ unitCost l k i := by
  rcases i with _ | ((a|a)|b)
  · simp [unitCost]
  · change (1:ℝ) ≤ l a
    exact_mod_cast (show 1 ≤ l a from hl a)
  · simp [unitCost]
  · cases b
    · change (1:ℝ) ≤ k
      exact_mod_cast (show 1 ≤ k from hk)
    · simp [unitCost]

theorem src_sg_nonneg_le_unitCost (l : Fin 2 → ℕ) (η : ℝ) (k : ℕ) (i : Test) :
    0 ≤ src l η k i sg ∧ src l η k i sg ≤ unitCost l k i := by
  rcases i with _ | ((a|a)|b)
  · simp [sg,src,rate,unitCost]
  · simp [sg,src,unitCost]
  · simp [sg,src,unitCost]
  · cases b <;> simp [sg,src,unitCost]

theorem extra_le (U l : Fin 2 → ℕ) (η : ℝ) (k J : ℕ)
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (i : Test) :
    extra U l η k J i ≤ 2*((J:ℝ)+1)*unitCost l k i := by
  have h0 (a : Fin 2) : (U a:ℝ) ≤ l a := by exact_mod_cast hU a
  have hpos (a : Fin 2) : (0:ℝ) < l a := by exact_mod_cast hl a
  have hdiv (a : Fin 2) : (U a:ℝ) * (l a:ℝ)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_iff₀ (hpos a),one_mul]
    exact h0 a
  rcases i with _ | ((a|a)|b)
  · simp only [extra,tgt,x,rate,unitCost,Sum.elim_inl,Nat.cast_add,Nat.cast_one,mul_one]
    have h₀ := mul_le_mul_of_nonneg_right (hdiv 0) (show 0 ≤ (J:ℝ)+1 by positivity)
    have h₁ := mul_le_mul_of_nonneg_right (hdiv 1) (show 0 ≤ (J:ℝ)+1 by positivity)
    nlinarith only [h₀,h₁]
  · rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · simp [extra,tgt,x,unitCost]
      have hh := mul_le_mul_of_nonneg_right (h0 0) (show 0 ≤ (J:ℝ)+1 by positivity)
      nlinarith only [hh,mul_nonneg (show 0 ≤ (J:ℝ)+1 by positivity) (hpos 0).le]
    · simp [extra,tgt,x,unitCost]
      have hh := mul_le_mul_of_nonneg_right (h0 1) (show 0 ≤ (J:ℝ)+1 by positivity)
      nlinarith only [hh,mul_nonneg (show 0 ≤ (J:ℝ)+1 by positivity) (hpos 1).le]
  · simp [extra,tgt,x,unitCost]; positivity
  · cases b
    · simp [extra,tgt,x,theta,unitCost]; positivity
    · simp [extra,tgt,x,unitCost]; positivity

private theorem broad_ge_unitCost {l : Fin 2 → ℕ} {k j c : ℕ}
    (hl : ∀ i, 0 < l i) (hk : 0 < k) (i : Test) :
    unitCost l k i ≤ broad l k j c i := by
  exact le_mul_of_one_le_left ((one_le_unitCost hl hk i).trans' zero_le_one)
    (by unfold budget; linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) c])

theorem extra_add_order_le {U l : Fin 2 → ℕ} {η : ℝ} {k j c J : ℕ}
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (hk : 0 < k) (hJ : 1 ≤ J) (i : Test) :
    extra U l η k J i + J ≤ 5*(J:ℝ)*broad l k j c i := by
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have huc := one_le_unitCost hl hk i
  have hE := extra_le U l η k J hl hU i
  have hJE := mul_le_mul_of_nonneg_left huc (Nat.cast_nonneg (α:=ℝ) J)
  have h4 := mul_le_mul_of_nonneg_right hJ' (huc.trans' zero_le_one)
  have h5 := mul_le_mul_of_nonneg_left (broad_ge_unitCost (j:=j) (c:=c) hl hk i)
    (show 0 ≤ 5*(J:ℝ) by positivity)
  nlinarith only [hE,hJE,h4,h5]

private theorem time_ge_seven {j c J T : ℕ} (hT : 40*(J:ℝ)*budget j c ≤ T) :
    7*(J:ℝ) ≤ T := by
  have hB : 1 ≤ budget j c := by unfold budget; linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) c]
  have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ 40*(J:ℝ) by positivity)
  linarith only [h,hT,Nat.cast_nonneg (α:=ℝ) J]

theorem wFirst_add_extra_le_allow₁ {U l : Fin 2 → ℕ} {η : ℝ} {k j c J T : ℕ}
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (hk : 0 < k) (hJ : 1 ≤ J)
    (hT : 40*(J:ℝ)*budget j c ≤ T) (i : Test) :
    wFirst T J (narrow l k j c) (broad l k j c) i + J + extra U l η k J i ≤
      allow₁ l k j c T i := by
  have hE := extra_add_order_le (j:=j) (c:=c) (η:=η) hl hU hk hJ i
  by_cases hi : i = none
  · subst i
    simp only [wFirst,narrow,allow₁,ite_true,broad,unitCost,mul_one] at hE ⊢
    have hN : 0 ≤ (J:ℝ)*budget j c := by unfold budget; positivity
    nlinarith only [hE,hT,hN]
  · simp only [wFirst,narrow,allow₁,hi,ite_false]
    have hb : 0 ≤ broad l k j c i := (broad_ge_unitCost (j:=j) (c:=c) hl hk i).trans'
      ((one_le_unitCost hl hk i).trans' zero_le_one)
    have hprod := mul_le_mul_of_nonneg_right (time_ge_seven hT) hb
    nlinarith only [hE,hprod]

theorem wSecond_add_extra_le_allow₂ {U l : Fin 2 → ℕ} {η : ℝ} {k j c J T : ℕ}
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (hk : 0 < k) (hJ : 1 ≤ J)
    (hT : 40*(J:ℝ)*budget j c ≤ T) (i : Test) :
    wSecond T J j sg (src l η k) (broad l k j c) i + J + extra U l η k J i ≤
      allow₂ l k j c T i := by
  have hE := extra_add_order_le (j:=j) (c:=c) (η:=η) hl hU hk hJ i
  have huc := one_le_unitCost hl hk i
  have hB : (j:ℝ) ≤ budget j c := by unfold budget; linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) c]
  have hsrc := src_sg_nonneg_le_unitCost l η k i
  have hjsrc : (j:ℝ)*src l η k i sg ≤ broad l k j c i :=
    mul_le_mul hB hsrc.2 hsrc.1 (by unfold budget; linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) c])
  have hder := mul_le_mul_of_nonneg_right hjsrc (show 0 ≤ 2*(J:ℝ) by positivity)
  have hb : 0 ≤ broad l k j c i := (broad_ge_unitCost (j:=j) (c:=c) hl hk i).trans'
    (huc.trans' zero_le_one)
  have hprod := mul_le_mul_of_nonneg_right (time_ge_seven hT) hb
  simp only [wSecond,allow₂,Nat.cast_mul,Nat.cast_ofNat]
  nlinarith only [hE,hder,hprod]

theorem extra_add_order_le_allow₁ {U l : Fin 2 → ℕ} {η : ℝ} {k j c J T : ℕ}
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (hk : 0 < k) (hj : 0 < j) (hJ : 1 ≤ J)
    (hT : 40*(J:ℝ)*budget j c ≤ T) (i : Test) :
    extra U l η k J i + J ≤ allow₁ l k j c T i := by
  have h := wFirst_add_extra_le_allow₁ (η:=η) hl hU hk hJ hT i
  have h0 : 0 ≤ wFirst T J (narrow l k j c) (broad l k j c) i := by
    have hb : 0 ≤ broad l k j c i := (broad_ge_unitCost (j:=j) (c:=c) hl hk i).trans'
      ((one_le_unitCost hl hk i).trans' zero_le_one)
    have hn : 0 ≤ narrow l k j c i := by
      unfold narrow
      have h' : (1:ℝ) ≤ j := by exact_mod_cast hj
      split <;> linarith
    unfold wFirst
    positivity
  linarith

theorem extra_add_order_le_allow₂ {U l : Fin 2 → ℕ} {η : ℝ} {k j c J T : ℕ}
    (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i) (hk : 0 < k) (hJ : 1 ≤ J)
    (hT : 40*(J:ℝ)*budget j c ≤ T) (i : Test) :
    extra U l η k J i + J ≤ allow₂ l k j c T i := by
  have h := wSecond_add_extra_le_allow₂ (η:=η) hl hU hk hJ hT i
  have h0 : 0 ≤ wSecond T J j sg (src l η k) (broad l k j c) i := by
    have hb : 0 ≤ broad l k j c i := (broad_ge_unitCost (j:=j) (c:=c) hl hk i).trans'
      ((one_le_unitCost hl hk i).trans' zero_le_one)
    have hs := (src_sg_nonneg_le_unitCost l η k i).1
    unfold wSecond
    positivity
  linarith

end Singmaster.Probes
end

end Src141

section Src142

noncomputable section
namespace Singmaster.Probes
open scoped BigOperators

def supportRadius (j c T : ℕ) : ℕ := 2*10*(j+c+1)*T

def supportScale {k : ℕ} (l : Fin 2 → ℕ) : Vars k → ℕ
  | .inl (.inl i) => l i
  | .inl (.inr _) => 1
  | .inr none => k
  | .inr (some _) => 1

def supportWidth (l : Fin 2 → ℕ) (k j c T : ℕ) (r : Vars k) : ℕ :=
  supportRadius j c T * supportScale l r

private def supportBox (l : Fin 2 → ℕ) (k j c T : ℕ) : Finset (Vars k →₀ ℕ) :=
  Finset.univ.image (fun f : (r : Vars k) → Fin (supportWidth l k j c T r + 1) =>
    Finsupp.equivFunOnFinite.symm fun r => (f r).val)

private theorem mem_supportBox {l : Fin 2 → ℕ} {k j c T : ℕ} {a : Vars k →₀ ℕ} :
    a ∈ supportBox l k j c T ↔ ∀ r, a r ≤ supportWidth l k j c T r := by
  classical
  rw [supportBox, Finset.mem_image]
  constructor
  · rintro ⟨f, -, rfl⟩ r
    simpa using (f r).isLt
  · intro h
    refine ⟨fun r => ⟨a r, Nat.lt_succ_of_le (h r)⟩, Finset.mem_univ _, ?_⟩
    ext r
    simp

def support₁ (l : Fin 2 → ℕ) (η : ℝ) (k j c T : ℕ) : Finset (Vars k →₀ ℕ) := by
  classical
  exact (supportBox l k j c T).filter fun a =>
    ∀ i, Finsupp.weight (tgt l η k i) a ≤ allow₁ l k j c T i

def support₂ (l : Fin 2 → ℕ) (η : ℝ) (k j c T : ℕ) : Finset (Vars k →₀ ℕ) := by
  classical
  exact (supportBox l k j c T).filter fun a =>
    ∀ i, Finsupp.weight (tgt l η k i) a ≤ allow₂ l k j c T i

private def coordinateTest {k : ℕ} : Vars k → Test
  | .inl i => some (.inl i)
  | .inr none => some (.inr false)
  | .inr (some _) => some (.inr true)

private theorem coordinateTest_spec {l : Fin 2 → ℕ} {η : ℝ} {k : ℕ} (r : Vars k) :
    coordinateTest r ≠ none ∧
    unitCost l k (coordinateTest r) = (supportScale l r : ℝ) ∧
    tgt l η k (coordinateTest r) r = 1 ∧ ∀ u, 0 ≤ tgt l η k (coordinateTest r) u := by
  rcases r with (i|(_|r))
  · rcases i with i|i <;> simp [coordinateTest, unitCost, supportScale, tgt]
    all_goals constructor <;> split <;> norm_num
  · simp [coordinateTest, unitCost, supportScale, tgt, theta]
    intro u; split <;> norm_num
  · simp [coordinateTest, unitCost, supportScale, tgt]
    intro u; rcases u with _|(_|u) <;> simp

private theorem mem_supportBox_of_bounds {l : Fin 2 → ℕ} {η : ℝ} {k j c T : ℕ}
    {a : Vars k →₀ ℕ}
    (h : ∀ i ≠ none, Finsupp.weight (tgt l η k i) a ≤ allow₂ l k j c T i) :
    a ∈ supportBox l k j c T := by
  apply mem_supportBox.mpr
  intro r
  obtain ⟨hne, hcost, hself, hn⟩ := coordinateTest_spec (l:=l) (η:=η) r
  have hs : (a r : ℝ) ≤ Finsupp.weight (tgt l η k (coordinateTest r)) a := by
    rw [Finsupp.weight_eq_sum]
    have h' := Finset.single_le_sum (s := (Finset.univ : Finset (Vars k)))
      (f := fun u => a u • tgt l η k (coordinateTest r) u)
      (fun u _ => nsmul_nonneg (hn u) _) (Finset.mem_univ r)
    simpa [hself, nsmul_eq_mul] using h'
  have hc : allow₂ l k j c T (coordinateTest r) = (supportWidth l k j c T r : ℝ) := by
    simp [allow₂, broad, budget, supportWidth, supportRadius, hcost]
    ring
  have hb := hs.trans (h _ hne)
  rw [hc] at hb
  exact_mod_cast hb

theorem mem_support₁ {l : Fin 2 → ℕ} {η : ℝ} {k j c T : ℕ} {a : Vars k →₀ ℕ} :
    a ∈ support₁ l η k j c T ↔ ∀ i, Finsupp.weight (tgt l η k i) a ≤ allow₁ l k j c T i := by
  classical
  rw [support₁, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨mem_supportBox_of_bounds (η:=η) (fun i hi => ?_), h⟩⟩
  simpa [allow₁, allow₂, hi] using h i

theorem mem_support₂ {l : Fin 2 → ℕ} {η : ℝ} {k j c T : ℕ} {a : Vars k →₀ ℕ} :
    a ∈ support₂ l η k j c T ↔ ∀ i, Finsupp.weight (tgt l η k i) a ≤ allow₂ l k j c T i := by
  classical
  rw [support₂, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨mem_supportBox_of_bounds (fun i _ => h i), h⟩⟩

private theorem card_supportBox_le {l : Fin 2 → ℕ} {k j c T : ℕ}
    (hl : ∀ i, 0 < l i) (hk : 0 < k) :
    (supportBox l k j c T).card ≤ (supportRadius j c T + 1)^(k+5)*k*l 0*l 1 := by
  classical
  let B := supportRadius j c T
  have hb : (supportBox l k j c T).card ≤ ∏ r : Vars k, (supportWidth l k j c T r + 1) := by
    unfold supportBox
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_pi]
    simp [Fintype.card_fin]
  refine hb.trans ?_
  have hscale (r : Vars k) : 1 ≤ supportScale l r := by
    rcases r with ((i|i)|(_|i))
    · exact hl i
    · exact le_rfl
    · exact hk
    · exact le_rfl
  calc
    _ ≤ ∏ r : Vars k, (B + 1) * supportScale l r := by
      apply Finset.prod_le_prod
      intro r _
      change B * supportScale l r + 1 ≤ _
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (hscale r) _
    _ = _ := by
      rw [Finset.prod_mul_distrib]
      simp [Fintype.prod_sum_type, Fintype.prod_option, supportScale, Fin.prod_univ_two,
        Fintype.card_sum, Fintype.card_option, B]
      ring

theorem card_support₁_le {l : Fin 2 → ℕ} {η : ℝ} {k j c T : ℕ}
    (hl : ∀ i, 0 < l i) (hk : 0 < k) :
    (support₁ l η k j c T).card ≤ (supportRadius j c T + 1)^(k+5)*k*l 0*l 1 := by
  classical
  unfold support₁
  exact (Finset.card_filter_le _ _).trans (card_supportBox_le hl hk)

theorem card_support₂_le {l : Fin 2 → ℕ} {η : ℝ} {k j c T : ℕ}
    (hl : ∀ i, 0 < l i) (hk : 0 < k) :
    (support₂ l η k j c T).card ≤ (supportRadius j c T + 1)^(k+5)*k*l 0*l 1 := by
  classical
  unfold support₂
  exact (Finset.card_filter_le _ _).trans (card_supportBox_le hl hk)

end Singmaster.Probes
end

end Src142

section Src143

noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {α β : Type}
variable {p s k j c T J : ℕ} [Fact p.Prime] [NeZero s]
variable {n l : Fin 2 → ℕ} {η : ℝ}
variable {U : Fin 2 → Finset K}
variable {z : α → Vars k → W p s K} {m : β → Vars k →₀ ℕ}

structure Plan (l : Fin 2 → ℕ) (η : ℝ) (k j c T J : ℕ) : Prop where
  hl : ∀ i, 0 < l i
  hk : 0 < k
  hj : 0 < j
  hη₀ : 0 ≤ η
  hη₁ : η ≤ 1/2
  hJ : 1 ≤ J
  hT : 40*(J:ℝ)*budget j c ≤ T
  dim : k+5 ≤ T

namespace Plan
variable (r : Plan l η k j c T J)
include r

theorem order : 2*J ≤ T := by
  have hb : (1:ℝ) ≤ budget j c := by
    unfold budget
    linarith [Nat.cast_nonneg (α:=ℝ) j,Nat.cast_nonneg (α:=ℝ) c]
  have hj : 2*(J:ℝ) ≤ T := by
    linarith [mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg (α:=ℝ) J),r.hT,Nat.cast_nonneg (α:=ℝ) J]
  exact_mod_cast hj

theorem nonneg (i : Test) (a : Vars k) : 0 ≤ (tgt l η k) i a := by
  have h := r.hη₀
  rcases i with _ | ((i|i)|b)
  · rcases a with (i|i)|a <;> simp only [tgt,Sum.elim_inl,Sum.elim_inr,rate] <;> positivity
  · simp only [tgt]; split <;> norm_num
  · simp only [tgt]; split <;> norm_num
  · cases b
    · simp only [tgt]; split <;> norm_num
    · rcases a with _|a
      · simp [tgt]
      · simp only [tgt,Sum.elim_inr]; split <;> norm_num

omit [Fact p.Prime] [NeZero s] in
theorem cost :
    T*((j+c:ℝ)*(P p s)) + Fintype.card (Vars k)*(P p s) + (P p s)*(2*J) ≤ (budget j c * T * (P p s)) := by
  have hcard : Fintype.card (Vars k) = k+5 := by
    simp only [Vars,Pair,Fintype.card_sum,Fintype.card_option,Fintype.card_fin]
    omega
  have hdim : (Fintype.card (Vars k) : ℝ) ≤ T := by
    exact_mod_cast (hcard.le.trans r.dim)
  have ho : 2*(J:ℝ) ≤ T := by exact_mod_cast r.order
  have h : T*(j+c:ℝ) + Fintype.card (Vars k) + 2*J ≤ budget j c * T := by
    unfold budget
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (Nat.cast_nonneg (α:=ℝ) j),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (Nat.cast_nonneg (α:=ℝ) c),Nat.cast_nonneg (α:=ℝ) T]
  linarith only [mul_le_mul_of_nonneg_right h (P_nonneg (p:=p) (s:=s))]

theorem ranks (b : α → Vars k → K)
    (hinj : Function.Injective (fun a i => b a (x i)))
    (hU : ∀ a i, b a (x i) ∈ U i)
    (hu : ∀ i, (U i).card ≤ l i)
    (hi : Function.Injective m) (hm : ∀ i, (m i).degree ≤ J)
    (hg : ∀ a, eval (b a) (digits K k) ≠ 0) :
    LinearIndependent K (ordColumns b m 1 (support₁ l η k j c T)).col ∧
    LinearIndependent K (ordColumns b m (digits K k ^ (j*(T-2*J))) (support₂ l η k j c T)).col := by
  have ht := tgt_le_one l r.hl r.hη₁ r.hk
  constructor
  · refine rank_of_fits hinj hU r.nonneg ht ?_ hi hm (fun _ => by rw [map_one]; exact one_ne_zero)
    intro a ha
    exact mem_support₁.mpr (fun i => (ha i).trans
      (extra_add_order_le_allow₁ (η:=η) r.hl hu r.hk r.hj r.hJ r.hT i))
  · refine rank_of_fits hinj hU r.nonneg ht ?_ hi hm ?_
    · intro a ha
      exact mem_support₂.mpr (fun i => (ha i).trans
        (extra_add_order_le_allow₂ (η:=η) r.hl hu r.hk r.hJ r.hT i))
    · intro a
      rw [map_pow]
      exact pow_ne_zero _ (hg a)

variable [CharP K p]
theorem matrix
    (hn : ∀ i, (n i:ℝ) ≤ (1+η)*l i)
    (hz : ∀ a, z a ∈ ((wThrough (substitute K p s k) ⁻¹' (wCenters p s K sx sg sy n))))
    (hinj : Function.Injective (fun a i => center (z a) (x i)))
    (hU : ∀ a i, center (z a) (x i) ∈ U i)
    (hu : ∀ i, (U i).card ≤ l i)
    (hi : Function.Injective m) (hm : ∀ i, (m i).degree ≤ J)
    (h : ∀ a, WProbe (wCenters p s K sx sg sy n) (size n) sg (rate l η) (wThrough (substitute K p s k) (z a)) j c) :
    WMatrix ((wThrough (substitute K p s k) ⁻¹' (wCenters p s K sx sg sy n))) z m (digits K k ^ (j*(T-2*J))) (J*(P p s)) ((budget j c * T * (P p s))+J*(P p s)) J (support₁ l η k j c T) (support₂ l η k j c T) := by
  have hr := substitute_wRoute K p s k j c l n η r.hk r.hj r.hl r.hη₀ r.hη₁ hn
  have hstack := fun a => (h a).stack (by exact le_rfl) (hz a) hr r.hj r.order r.cost
  refine wMatrix_of_stacks hz hinj hU r.nonneg (tgt_le_one l r.hl r.hη₁ r.hk)
    ?_ ?_ hi hm hstack
  · intro a ha
    exact mem_support₁.mpr (fun i => (ha i).trans
      (wFirst_add_extra_le_allow₁ (η:=η) r.hl hu r.hk r.hJ r.hT i))
  · intro a ha
    exact mem_support₂.mpr (fun i => (ha i).trans
      (wSecond_add_extra_le_allow₂ (η:=η) r.hl hu r.hk r.hJ r.hT i))

end Plan
end Singmaster.Probes
end

end Src143

section Src144

noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

def point {R : Type*} {k : ℕ} (X Y : Fin 2 → R) (θ : R) (d : Fin k → R) : Vars k → R
  | .inl (.inl i) => X i
  | .inl (.inr i) => Y i
  | .inr none => θ
  | .inr (some i) => d i

@[simp] theorem point_x {R : Type*} {k : ℕ} (X Y : Fin 2 → R) (θ : R) (d : Fin k → R)
    (i : Fin 2) : point X Y θ d (x i) = X i := rfl
@[simp] theorem point_y {R : Type*} {k : ℕ} (X Y : Fin 2 → R) (θ : R) (d : Fin k → R)
    (i : Fin 2) : point X Y θ d (y i) = Y i := rfl
@[simp] theorem point_theta {R : Type*} {k : ℕ} (X Y : Fin 2 → R) (θ : R) (d : Fin k → R) :
    point X Y θ d theta = θ := rfl
@[simp] theorem point_digit {R : Type*} {k : ℕ} (X Y : Fin 2 → R) (θ : R) (d : Fin k → R)
    (i : Fin k) : point X Y θ d (digit i) = d i := rfl

theorem point_map {R S : Type*} {k : ℕ} (f : R → S)
    (X Y : Fin 2 → R) (θ : R) (d : Fin k → R) :
    f ∘ point X Y θ d = point (f ∘ X) (f ∘ Y) (f θ) (f ∘ d) := by
  funext i
  rcases i with (i|i)|(i|_)
    <;> rfl

theorem eval_point_digitPoly {R : Type*} [CommRing R] {k : ℕ}
    (X Y : Fin 2 → R) (θ : R) (d : Fin k → R) :
    eval (point X Y θ d) (digitPoly (σ:=Vars k) R theta digit) =
      ∑ i : Fin k, θ^i.val * d i := by
  simp only [digitPoly,map_sum,map_mul,map_pow,eval_X,point_theta,point_digit]

theorem eval_point_digits {R : Type*} [Field R] {k : ℕ}
    (X Y : Fin 2 → R) (θ : R) (d : Fin k → R) :
    eval (point X Y θ d) (digits R k) = ∑ i : Fin k, θ^i.val * d i :=
  eval_point_digitPoly X Y θ d

variable {K : Type*} [Field K] {p s k : ℕ} [Fact p.Prime]

@[simp] theorem wThrough_point_sx (X Y : Fin 2 → W p s K) (θ : W p s K) (d : Fin k → W p s K)
    (i : Fin 2) : wThrough (substitute K p s k) (point X Y θ d) (sx i) = X i := by
  exact map_waeval_wx (point X Y θ d) (x i)

@[simp] theorem wThrough_point_sy (X Y : Fin 2 → W p s K) (θ : W p s K) (d : Fin k → W p s K)
    (i : Fin 2) : wThrough (substitute K p s k) (point X Y θ d) (sy i) = Y i := by
  exact map_waeval_wx (point X Y θ d) (y i)

@[simp] theorem wThrough_point_sg (X Y : Fin 2 → W p s K) (θ : W p s K) (d : Fin k → W p s K) :
    wThrough (substitute K p s k) (point X Y θ d) sg = ∑ i : Fin k, θ^i.val * d i := by
  simpa only [wThrough,sg,substitute,point_theta,point_digit] using
    (map_waeval_wDigits (K:=K) (point X Y θ d) theta digit)

theorem wThrough_point_mem_wCenters_iff (n : Fin 2 → ℕ)
    (X Y : Fin 2 → W p s K) (θ : W p s K) (d : Fin k → W p s K) :
    wThrough (substitute K p s k) (point X Y θ d) ∈ wCenters p s K sx sg sy n ↔
      ∀ i : Fin 2, (∏ j : Fin (n i), (X i - (j.val : W p s K))) =
        (∑ j : Fin k, θ^j.val * d j) * Y i := by
  change (∀ i : Fin 2, _) ↔ _
  simp only [wThrough_point_sx,wThrough_point_sy,wThrough_point_sg]

theorem map_falling_eq_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (X G Y : R) (n : ℕ)
    (h : (∏ j : Fin n, (X - (j.val:R))) = G*Y) :
    (∏ j : Fin n, (f X - (j.val:S))) = f G*f Y := by
  simpa only [map_prod,map_sub,map_natCast,map_mul] using congrArg f h

theorem wThrough_point_mem_wCenters_of_map {R : Type*} [CommRing R]
    (F : R →+* W p s K) (n : Fin 2 → ℕ)
    (X Y : Fin 2 → R) (θ G : R) (d : Fin k → R)
    (hG : (∑ j : Fin k, θ^j.val * d j) = G)
    (h : ∀ i : Fin 2, (∏ j : Fin (n i), (X i - (j.val:R))) = G*Y i) :
    wThrough (substitute K p s k) (point (F ∘ X) (F ∘ Y) (F θ) (F ∘ d)) ∈
      wCenters p s K sx sg sy n := by
  rw [wThrough_point_mem_wCenters_iff]
  intro i
  have hG' := congrArg F hG
  simp only [map_sum,map_mul,map_pow] at hG'
  simpa only [Function.comp_apply,hG'] using map_falling_eq_mul F (X i) G (Y i) (n i) (h i)

omit [Field K] in
theorem center_eq_base_of_fixed {R : Type*} [CommRing R] [NeZero s] {σ : Type*}
    (ζ : σ → W p s R) (h : ∀ i, (W.base (ζ i))^p = W.base (ζ i)) :
    Split.center ζ = fun i => W.base (ζ i) := by
  funext i
  have aux (n : ℕ) : (W.base (ζ i))^(p^n) = W.base (ζ i) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ,pow_mul,ih,h i]
  exact aux (s-1)

omit [Field K] in
theorem center_eq_base_of_base_intCast {R : Type*} [CommRing R] [CharP R p] [NeZero s]
    {σ : Type*} (ζ : σ → W p s R) (h : ∀ i, ∃ z : ℤ, W.base (ζ i) = (z:R)) :
    Split.center ζ = fun i => W.base (ζ i) := by
  apply center_eq_base_of_fixed
  intro i
  obtain ⟨z,hz⟩ := h i
  rw [hz]
  simpa only [iterateFrobenius_def,pow_one] using map_intCast (iterateFrobenius R p 1) z

omit [Field K] in
theorem center_eq_base_of_intCast {R : Type*} [CommRing R] [CharP R p] [NeZero s]
    {σ : Type*} (ζ : σ → W p s R) (h : ∀ i, ∃ z : ℤ, ζ i = (z:W p s R)) :
    Split.center ζ = fun i => W.base (ζ i) := by
  apply center_eq_base_of_base_intCast
  intro i
  obtain ⟨z,hz⟩ := h i
  exact ⟨z,by simp only [hz,map_intCast]⟩

omit [Field K] in
theorem center_zmod_eq_base [NeZero s] {σ : Type*} (ζ : σ → W p s (ZMod p)) :
    Split.center ζ = fun i => W.base (ζ i) :=
  center_eq_base_of_base_intCast ζ (fun i => by
    obtain ⟨z,hz⟩ := ZMod.intCast_surjective (W.base (ζ i))
    exact ⟨z,hz.symm⟩)

end Singmaster.Probes
end

end Src144

section Src145

noncomputable section
namespace Singmaster.Probes

abbrev Idx (k r : ℕ) := Vars k → Fin (r+1)

def multi {k r : ℕ} (i : Idx k r) : Vars k →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun v => (i v).val

@[simp] theorem multi_apply {k r : ℕ} (i : Idx k r) (v : Vars k) :
    multi i v = (i v).val := by simp [multi]

theorem multi_injective {k r : ℕ} : Function.Injective (@multi k r) := by
  intro i j h
  funext v
  apply Fin.ext
  simpa using congrArg (fun m : Vars k →₀ ℕ => m v) h

theorem card_vars (k : ℕ) : Fintype.card (Vars k) = k+5 := by simp; omega

theorem multi_degree_le {k r : ℕ} (i : Idx k r) :
    (multi i).degree ≤ (k+5)*r := by
  rw [Finsupp.degree_eq_sum]
  calc
    _ ≤ ∑ _v : Vars k, r := Finset.sum_le_sum fun v _ => by
      simpa using (i v).isLt
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, card_vars, nsmul_eq_mul]; rfl

theorem card_idx (k r : ℕ) : Fintype.card (Idx k r) = (r+1)^(k+5) := by
  rw [Fintype.card_fun, Fintype.card_fin, card_vars]

abbrev Labels (U : Fin 2 → ℕ) := (i : Fin 2) → Fin (U i)

theorem card_labels (U : Fin 2 → ℕ) : Fintype.card (Labels U) = U 0 * U 1 := by
  simp [Fintype.card_pi, Fin.prod_univ_two]

abbrev Dir (U : Fin 2 → ℕ) (k r : ℕ) := Labels U × Idx k r

theorem card_dir (U : Fin 2 → ℕ) (k r : ℕ) :
    Fintype.card (Dir U k r) = U 0 * U 1 * (r+1)^(k+5) := by
  rw [Fintype.card_prod, card_labels, card_idx]

theorem labels_add_injective {R : Type*} [CommRing R] [CharZero R]
    {U : Fin 2 → ℕ} (a : Fin 2 → R) :
    Function.Injective (fun u : Labels U => fun i => a i + ((u i).val : R)) := by
  intro u v h
  funext i
  apply Fin.ext
  exact Nat.cast_injective (R := R) (add_left_cancel (congrFun h i))

theorem labels_add_injective_charP {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    {U : Fin 2 → ℕ} (hU : ∀ i, U i ≤ p) (a : Fin 2 → R) :
    Function.Injective (fun u : Labels U => fun i => a i + ((u i).val : R)) := by
  intro u v h
  funext i
  apply Fin.ext
  have hmod := (CharP.cast_eq_iff_mod_eq R p).mp (add_left_cancel (congrFun h i))
  rwa [Nat.mod_eq_of_lt ((u i).isLt.trans_le (hU i)),
    Nat.mod_eq_of_lt ((v i).isLt.trans_le (hU i))] at hmod

end Singmaster.Probes
end

end Src145

section Src146

noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {p s q t N k J r T θ : ℕ}
variable {a l U : Fin 2 → ℕ} {η : ℝ} {d : Fin k → ℕ}

def lengths (l U : Fin 2 → ℕ) (i : Fin 2) := l i+U i
def threshold (A' : ℕ) := 3*(2+2*((A'+A')*(2*2)+A'+A'))

structure Shape (s q t N : ℕ) (a l U : Fin 2 → ℕ) (η : ℝ) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hη : 0 ≤ η
  hη' : η ≤ 1/2
  hηt : η*t ≤ 1/16
  long : 1200 ≤ l 0
  far : t+wElimCost s q ≤ l 0
  increments : ∀ i, (U i:ℝ) ≤ η*l i
  sorted : lengths l U 0 ≤ lengths l U 1
  problem : ∃ w, threshold (wElimCost s q) < w ∧
    Conflict w N (a 0,l 0) (a 1,l 1)

def LargePrime (s q N : ℕ) (a l U : Fin 2 → ℕ) (p : ℕ) : Prop :=
  N < p ∧ 10*(lengths l U 1)^2 < p ∧
    wElimCost s q * (a 0+a 1+4*(2*l 1)) < p

namespace Shape
variable (h : Shape s q t N a l U η)
include h

theorem strict : l 0 < l 1 := by
  obtain ⟨_,_,hh⟩ := h.problem
  exact hh.2.2.2.1

theorem first (i : Fin 2) : l 0 ≤ l i := by
  fin_cases i
  · exact le_rfl
  · exact h.strict.le

theorem positive (i : Fin 2) : 0 < l i :=
  lt_of_lt_of_le (by decide) (h.long.trans (h.first i))

theorem choose (i : Fin 2) : (a i).choose (l i) = N := by
  obtain ⟨_,_,hh⟩ := h.problem
  fin_cases i
  · exact hh.1.2.2
  · exact hh.2.1.2.2

theorem big (i : Fin 2) : 2*l i ≤ a i := by
  obtain ⟨_,_,hh⟩ := h.problem
  fin_cases i
  · exact hh.1.2.1
  · exact hh.2.1.2.1

theorem value_pos : 0 < N :=
  lt_of_lt_of_le (h.positive 0)
    ((Nat.le_mul_of_pos_left (l 0) (by decide : 0 < 2)).trans
      ((h.big 0).trans ((row_le_choose (h.positive 0) (h.big 0)).trans (h.choose 0).le)))

theorem extra_le (i : Fin 2) : U i ≤ l i := by
  have hs : η ≤ 1 := h.hη'.trans (by norm_num)
  have hh := (h.increments i).trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hs)
  exact_mod_cast hh

theorem bound (i : Fin 2) : lengths l U i ≤ 2*l i := by
  have := h.extra_le i
  unfold lengths; omega

theorem real (i : Fin 2) : (lengths l U i:ℝ) ≤ (1+η)*l i := by
  unfold lengths
  rw [Nat.cast_add,add_mul,one_mul]
  exact add_le_add le_rfl (h.increments i)

theorem small : 2*(wElimCost s q) < lengths l U 0 := by
  obtain ⟨w,hw,hc⟩ := h.problem
  have he : w+2 ≤ l 0 := hc.2.2.1
  unfold threshold at hw
  unfold lengths
  omega

theorem below (hp : LargePrime s q N a l U p) (i : Fin 2) : lengths l U i ≤ p := by
  have h₁ : lengths l U 1 ≤ p := by
    have ht := hp.2.1
    have hsq : lengths l U 1 ≤ (lengths l U 1)^2 :=
      Nat.le_self_pow (by decide) _
    omega
  fin_cases i
  · exact h.sorted.trans h₁
  · exact h₁

theorem site (hp : LargePrime s q N a l U p) :
    WProbeSite p s q t (lengths l U 0) (lengths l U 1) sx sy sg
      (size (lengths l U)) (rate l η) (l 0:ℝ)⁻¹ η := by
  have he : ![lengths l U 0,lengths l U 1] = lengths l U :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  have h0 : 0 < (l 0:ℝ) := by exact_mod_cast h.positive 0
  refine ⟨h.scale,h.ht,h.large,h.hη,h.hηt,?_,?_,le_rfl,?_,fun _ => le_rfl,
    ?_,?_,?_,?_,rfl,?_,?_⟩
  · rw [inv_mul_le_iff₀ h0,mul_one]; exact_mod_cast h.far
  · intro i j hij
    simpa [sx] using hij
  · rw [he]; exact fun _ => le_rfl
  · rw [he]; intro i
    exact (h.long.trans (h.first i)).trans (Nat.le_add_right _ _)
  · rw [he]; exact h.below hp
  · have := h.small
    have := h.below hp 0
    omega
  · have := h.hη
    rintro (_|(i|i)) <;> simp only [rate] <;> positivity
  · intro i
    change (l i:ℝ)⁻¹ ≤ (l 0:ℝ)⁻¹
    simpa only [one_div] using one_div_le_one_div_of_le h0
      (show (l 0:ℝ) ≤ l i by exact_mod_cast h.first i)
  · rw [he]
    intro i
    change (l i:ℝ)⁻¹ * _ ≤ _
    have hi : (0:ℝ) < l i := by exact_mod_cast h.positive i
    rw [inv_mul_le_iff₀ hi,mul_comm (l i:ℝ)]
    exact h.real i

end Shape
end Singmaster.Probes
end

end Src146

section Src147

noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

def truePoint (R : Type*) [CommRing R] (a l U : Fin 2 → ℕ) (θ : ℕ)
    {k : ℕ} (d : Fin k → ℕ) (u : Labels U) : Vars k → R :=
  point (fun i => (a i:R)+(u i).val)
    (fun i => (trueY (a i) (l i) (U i) (u i).val:R)) θ (fun i => (d i:R))

theorem truePoint_map {R S : Type*} [CommRing R] [CommRing S] {k : ℕ}
    (F : R →+* S) (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin k → ℕ) (u : Labels U) :
    F ∘ truePoint R a l U θ d u = truePoint S a l U θ d u := by
  unfold truePoint
  rw [point_map]
  simp only [Function.comp_def,map_add,map_natCast]

theorem eval_truePoint_digits {K : Type*} [Field K] {k : ℕ}
    (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin k → ℕ) (u : Labels U)
    {N : ℕ} (hN : ∑ i : Fin k, θ^i.val*d i = N) :
    eval (truePoint K a l U θ d u) (digits K k) = (N:K) := by
  rw [truePoint,eval_point_digits]
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using
    congrArg (fun x : ℕ => (x : K)) hN

theorem cast_true_falling_eq {R : Type*} [CommRing R] {a l U u N : ℕ}
    (hu : u ≤ U) (ha : l+U ≤ a) (hN : a.choose l = N) :
    (∏ j : Fin (l+U), (((a:R)+u) - (j.val:R))) =
      (N:R) * (trueY a l U u:R) := by
  rw [Fin.prod_univ_eq_prod_range (fun j : ℕ => ((a:R)+u) - (j:R)),
    ← Nat.cast_add, ← Nat.cast_mul, ← trueGrid_factorization hu hN,
    Nat.descFactorial_eq_prod_range,Nat.cast_prod]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Nat.cast_sub (show j ≤ a+u by have := Finset.mem_range.mp hj; omega)]

variable {K : Type*} [Field K] {p s k : ℕ} [Fact p.Prime]

theorem wThrough_truePoint_mem_wCenters (a l U : Fin 2 → ℕ) (θ : ℕ)
    (d : Fin k → ℕ) (u : Labels U) {N : ℕ}
    (hchoose : ∀ i, (a i).choose (l i) = N) (ha : ∀ i, l i + U i ≤ a i)
    (hN : ∑ i : Fin k, θ^i.val*d i = N) :
    wThrough (substitute K p s k) (truePoint (W p s K) a l U θ d u) ∈
      wCenters p s K sx sg sy (fun i => l i+U i) := by
  rw [truePoint,wThrough_point_mem_wCenters_iff]
  have hN' : ∑ i : Fin k, (θ:W p s K)^i.val*(d i : W p s K) = (N:W p s K) := by
    simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using
      congrArg (fun x : ℕ => (x : W p s K)) hN
  rw [hN']
  intro i
  exact cast_true_falling_eq (u i).isLt.le (ha i) (hchoose i)

@[simp] theorem wThrough_truePoint_sx
    (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin k → ℕ) (u : Labels U) (i : Fin 2) :
    wThrough (substitute K p s k) (truePoint (W p s K) a l U θ d u) (sx i) =
      (a i : W p s K) + (u i).val := by simp [truePoint]

@[simp] theorem wThrough_truePoint_sy
    (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin k → ℕ) (u : Labels U) (i : Fin 2) :
    wThrough (substitute K p s k) (truePoint (W p s K) a l U θ d u) (sy i) =
      (trueY (a i) (l i) (U i) (u i).val : W p s K) := by simp [truePoint]

theorem wThrough_truePoint_sg
    (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin k → ℕ) (u : Labels U) {N : ℕ}
    (hN : ∑ i : Fin k, θ^i.val*d i = N) :
    wThrough (substitute K p s k) (truePoint (W p s K) a l U θ d u) sg = (N : W p s K) := by
  rw [truePoint,wThrough_point_sg]
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using
    congrArg (fun x : ℕ => (x : W p s K)) hN

theorem center_truePoint [CharP K p] [NeZero s]
    (a l U : Fin 2 → ℕ) (θ : ℕ) (d : Fin k → ℕ) (u : Labels U) :
    Split.center (truePoint (W p s K) a l U θ d u) = truePoint K a l U θ d u := by
  have hz : ∀ i, ∃ z : ℤ, truePoint (W p s K) a l U θ d u i = (z:W p s K) := by
    intro i
    refine ⟨truePoint ℤ a l U θ d u i, ?_⟩
    exact (congrFun (truePoint_map (Int.castRingHom (W p s K)) a l U θ d u) i).symm
  rw [center_eq_base_of_intCast _ hz]
  exact truePoint_map W.base a l U θ d u

end Singmaster.Probes
end

end Src147
