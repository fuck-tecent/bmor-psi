import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer004
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part000AxisPowers
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part013Pull
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part040Main
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part075Target
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src044

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {σ K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ}

structure WBound (m : σ → ℕ) (d : ℝ) (x : W p s (WP σ s K)) : Prop where
  en : WEnergy (energy p) x
  axis : ∀ i, WDeg (wAxis p i) (d*m i) x

namespace WBound

variable {m : σ → ℕ} {d e : ℝ} {x y : W p s (WP σ s K)}

theorem mono (hx : WBound m d x) (hde : d ≤ e) : WBound m e x :=
  ⟨hx.en, fun i => (hx.axis i).mono (mul_le_mul_of_nonneg_right hde (Nat.cast_nonneg _))⟩

variable [Fact p.Prime]

theorem add (hx : WBound m d x) (hy : WBound m d y) : WBound m d (x+y) :=
  ⟨hx.en.add hy.en, fun i => (hx.axis i).add (hy.axis i)⟩

theorem sub (hx : WBound m d x) (hy : WBound m d y) : WBound m d (x-y) :=
  ⟨hx.en.sub hy.en, fun i => (hx.axis i).sub (hy.axis i)⟩

theorem mul [CharP K p] (hx : WBound m d x) (hy : WBound m e y) :
    WBound m (d+e) (x*y) :=
  ⟨hx.en.mul hy.en, fun i => by rw [add_mul]; exact (hx.axis i).mul (hy.axis i)⟩

omit [Fact p.Prime] in
theorem wx (i : σ) (hi : 1 ≤ m i) :
    WBound m 1 (Witt.wx (p := p) (s := s) (R := K) i) := by
  refine ⟨WEnergy.wx, ?_⟩
  intro j
  have hj : WDeg (wAxis p j) (if i = j then 1 else 0)
      (Witt.wx (p := p) (s := s) (R := K) i) := WDeg.wx_scaled
  apply hj.mono
  split
  next h =>
    subst j
    rw [one_mul]
    exact_mod_cast hi
  next => positivity

theorem map_C (a : W p s K) : WBound m 0 (W.map C a) :=
  ⟨WEnergy.map_C, fun _ => by rw [zero_mul]; exact WDeg.map_C⟩

theorem base [NeZero s] (hx : WBound m d x) (hd : 0 ≤ d) :
    WBox p m d (W.base x) := by
  constructor
  · have h : Deg (energy p) 0 (x.slot 0) := by simpa using hx.en 0
    exact h.mono hd
  · exact fun i => (hx.axis i).slot_zero

theorem adj [NeZero s] [CharP K p] (hx : WBound m d x) (hd : 0 ≤ d) :
    WBound m (s*d) (wAdj x) := by
  refine ⟨wAdj_wEnergy hx.en, ?_⟩
  intro i
  rw [mul_assoc]
  exact wAdj_wDeg (by positivity) (hx.axis i)

set_option maxHeartbeats 500000 in
theorem falling [CharP K p] {ι : Type*} {t : Finset ι}
    (i : σ) (a : ι → W p s K) (hi : t.card ≤ m i) :
    WBound m 1 (∏ j ∈ t, (Witt.wx (p := p) i - W.map C (a j))) := by
  refine ⟨WEnergy.prod (fun _ _ => WEnergy.wx.sub WEnergy.map_C), ?_⟩
  intro k
  have hX : WDeg (wAxis p k) (if i = k then 1 else 0)
      (Witt.wx (p := p) (s := s) (R := K) i) := WDeg.wx_scaled
  have hprod := WDeg.prod (t := t) (c := fun _ => if i = k then (1:ℝ) else 0)
    (z := fun j => Witt.wx (p := p) i - W.map C (a j)) (fun _ _ =>
      hX.sub (WDeg.map_C.mono (by split <;> norm_num)))
  apply hprod.mono
  by_cases hk : i = k
  · subst k
    simpa [Finset.sum_const, nsmul_eq_mul] using (Nat.cast_le.mpr hi : (t.card:ℝ) ≤ m i)
  · simp [hk]

end WBound
end Singmaster
end

end Src044

section Src045

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [DecidableEq σ] [CommRing K]
variable {p s : ℕ} [Fact p.Prime] [NeZero s]
variable {S : Set (σ → W p s K)} {m : σ → ℕ} {i : σ}
variable {a b t : ℕ} {r d e : ℝ} {f g : WP σ s K}

namespace JetFactor

theorem mul (hf : JetFactor S m i a r d f) (hg : JetFactor S m i b r e g) :
    JetFactor S m i (a+b) r (d+e) (f*g) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨F*G,hF.mul hG,?_⟩
  intro z hz
  have h := (hf z hz).mul (hg z hz)
  rw [mul_mul_mul_comm, ← pow_add] at h
  exact h

theorem pow (hf : JetFactor S m i b r d f) (n : ℕ) :
    JetFactor S m i (b*n) r (n*d) (f^n) := by
  obtain ⟨F,hF,hf⟩ := hf
  refine ⟨F^n,hF.pow n,?_⟩
  intro z hz
  have h := (hf z hz).pow n
  rwa [mul_pow, ← pow_mul] at h

theorem weaken (hf : JetFactor S m i b r d f) (hab : a ≤ b) (hi : 1 ≤ m i) :
    JetFactor S m i a r (d+b) f := by
  obtain ⟨F,hF,hf⟩ := hf
  let X₀ : WP σ s K := X (i,(0:Fin s))
  have hX : WBox p m 1 X₀ := by
    simpa [X₀, base_wx] using (WBound.wx (p := p) (s := s) (K := K) i hi).base (show (0:ℝ) ≤ 1 by norm_num)
  have hde : ((b-a : ℕ):ℝ)*1+d ≤ d+(b:ℝ) := by
    have hh : ((b-a : ℕ):ℝ) ≤ (b:ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
    linarith
  refine ⟨X₀^(b-a)*F, ((hX.pow (b-a)).mul hF).mono hde, ?_⟩
  intro z hz
  change Jet z r f (X₀^a * (X₀^(b-a)*F))
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hab]
  exact hf z hz

theorem of_box (hf : WBox p m d f) : JetFactor S m i 0 r d f := by
  refine ⟨f,hf,fun z _ => Jet.of_eq ?_⟩
  simp

theorem base_pow (S : Set (σ → W p s K)) (m : σ → ℕ) (i : σ) (b : ℕ) (r : ℝ) :
    JetFactor S m i b r 0 ((X (i,(0:Fin s)) : WP σ s K)^b) :=
  ⟨1,WBox.one le_rfl,fun _ _ => Jet.of_eq (mul_one _).symm⟩

theorem sub (hf : JetFactor S m i b r d f) (hg : JetFactor S m i b r d g) :
    JetFactor S m i b r d (f-g) := by
  obtain ⟨F,hF,hf⟩ := hf
  obtain ⟨G,hG,hg⟩ := hg
  refine ⟨F-G,by simpa only [sub_eq_add_neg] using hF.add hG.neg,?_⟩
  intro z hz
  rw [mul_sub]
  exact (hf z hz).sub (hg z hz)

theorem mul_weaken (hf : JetFactor S m i a r d f) (hg : JetFactor S m i b r e g)
    (hi : 1 ≤ m i) (ht : t ≤ a+b) :
    JetFactor S m i t r ((d+e)+(a+b:ℕ)) (f*g) :=
  (hf.mul hg).weaken ht hi

end JetFactor
end Singmaster
end

end Src045

section Src046

noncomputable section
namespace Singmaster
open Polynomial

variable {K : Type*} [Field K]

theorem exists_poly_power_expansion (F V : Polynomial K) (hF : 0 < F.natDegree)
    (B : ℕ) (hV : V.natDegree < (B+1)*F.natDegree) :
    ∃ U : ℕ → Polynomial K, (∀ j ≤ B, (U j).natDegree < F.natDegree) ∧
      V = ∑ j ∈ Finset.range (B+1), F^j * U j := by
  have hF0 : F ≠ 0 := by
    intro h; simp [h] at hF
  induction B generalizing V with
  | zero =>
    have h : V.natDegree < F.natDegree := by simpa using hV
    exact ⟨fun _ => V, fun _ _ => h, by simp⟩
  | succ B ih =>
    have hq : (V/F).natDegree < (B+1)*F.natDegree := by
      by_cases hz : V/F = 0
      · simpa [hz] using Nat.mul_pos (Nat.succ_pos B) hF
      · have hVF : F.degree ≤ V.degree := not_lt.mp (fun h =>
          hz ((Polynomial.div_eq_zero_iff hF0).mpr h))
        have hV0 : V ≠ 0 := by
          intro h
          exact hz (by simp [h])
        have hd := Polynomial.degree_add_div hF0 hVF
        rw [Polynomial.degree_eq_natDegree hF0, Polynomial.degree_eq_natDegree hz,
          Polynomial.degree_eq_natDegree hV0, ← Nat.cast_add] at hd
        have hdn : F.natDegree + (V/F).natDegree = V.natDegree := by exact_mod_cast hd
        rw [show B+1+1 = B+1+1 from rfl, Nat.add_mul, Nat.one_mul] at hV
        omega
    obtain ⟨U,hU,he⟩ := ih (V/F) hq
    let T : ℕ → Polynomial K
      | 0 => V % F
      | j+1 => U j
    refine ⟨T,?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact Polynomial.natDegree_mod_lt V hF.ne'
      | succ j => exact hU j (by omega)
    · rw [Finset.sum_range_succ']
      simp only [T, pow_zero, one_mul, pow_succ' F, mul_assoc, ← Finset.mul_sum, ← he]
      simpa [mul_comm] using (EuclideanDomain.div_add_mod V F).symm

theorem exists_X_pow_expansion (F : Polynomial K) (hF : 0 < F.natDegree)
    (h B : ℕ) (hb : h < (B+1)*F.natDegree) :
    ∃ U : ℕ → Polynomial K, (∀ j ≤ B, (U j).natDegree < F.natDegree) ∧
      X^h = ∑ j ∈ Finset.range (B+1), F^j * U j := by
  exact exists_poly_power_expansion F (X^h) hF B (by simpa using hb)

def gridPoly (K : Type*) [Field K] (m : ℕ) : Polynomial K :=
  ∏ j : Fin m, (X - C (j.val:K))

theorem gridPoly_natDegree (K : Type*) [Field K] (m : ℕ) :
    (gridPoly K m).natDegree = m := by
  rw [gridPoly, Polynomial.natDegree_prod _ _ (fun _ _ => (monic_X_sub_C _).ne_zero)]
  simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, mul_one]

theorem gridPoly_pow_natDegree (K : Type*) [Field K] (m P : ℕ) :
    ((gridPoly K m)^P).natDegree = m*P := by
  rw [Polynomial.natDegree_pow,gridPoly_natDegree,Nat.mul_comm]

theorem exists_gridPoly_pow_expansion (m P h B : ℕ) (hm : 0 < m) (hP : 0 < P)
    (hb : h < (B+1)*(m*P)) :
    ∃ U : ℕ → Polynomial K, (∀ j ≤ B, (U j).natDegree < m*P) ∧
      X^h = ∑ j ∈ Finset.range (B+1), ((gridPoly K m)^P)^j * U j := by
  have hh : 0 < ((gridPoly K m)^P).natDegree := by
    rw [gridPoly_pow_natDegree]
    exact Nat.mul_pos hm hP
  simpa only [gridPoly_pow_natDegree] using
    exists_X_pow_expansion ((gridPoly K m)^P) hh h B (by simpa only [gridPoly_pow_natDegree] using hb)

theorem exists_eval_X_pow_expansion {R : Type*} [CommRing R] [Algebra K R]
    (x : R) (F : Polynomial K) (hF : 0 < F.natDegree)
    (h B : ℕ) (hb : h < (B+1)*F.natDegree) :
    ∃ U : ℕ → Polynomial K, (∀ j ≤ B, (U j).natDegree < F.natDegree) ∧
      x^h = ∑ j ∈ Finset.range (B+1), (Polynomial.aeval x F)^j * Polynomial.aeval x (U j) := by
  obtain ⟨U,hU,he⟩ := exists_X_pow_expansion F hF h B hb
  refine ⟨U,hU,?_⟩
  simpa only [map_sum,map_mul,map_pow,Polynomial.aeval_X] using (congrArg (Polynomial.aeval x) he)

theorem exists_eval_gridPoly_pow_expansion {R : Type*} [CommRing R] [Algebra K R]
    (x : R) (m P h B : ℕ) (hm : 0 < m) (hP : 0 < P)
    (hb : h < (B+1)*(m*P)) :
    ∃ U : ℕ → Polynomial K, (∀ j ≤ B, (U j).natDegree < m*P) ∧
      x^h = ∑ j ∈ Finset.range (B+1),
        ((∏ l : Fin m, (x - algebraMap K R (l.val:K)))^P)^j * Polynomial.aeval x (U j) := by
  obtain ⟨U,hU,he⟩ := exists_gridPoly_pow_expansion (K := K) m P h B hm hP hb
  refine ⟨U,hU,?_⟩
  simpa only [gridPoly,map_sum,map_prod,map_sub,map_mul,map_pow,
    Polynomial.aeval_X,Polynomial.aeval_C] using (congrArg (Polynomial.aeval x) he)

end Singmaster
end

end Src046

section Src047

noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC
open Finsupp (weight)
open scoped Classical

def yWt (p : ℕ) {s : ℕ} (i : Count.Slot s) : ℝ :=
  if i.1 = 1 then Witt.wt p i else 0

def slotOutside (D : ℕ) (z : ℝ) : Prop := z < 45/100 * D ∨ 55/100 * D < z

def badXSlots (p s D : ℕ) (L : ℝ) : Finset (Count.Exps s) :=
  (Count.grid p s D L).filter (fun a => slotOutside D (weight (Count.xWt p) a))

def badYSlots (p s D : ℕ) (L : ℝ) : Finset (Count.Exps s) :=
  (Count.grid p s D L).filter (fun a => slotOutside D (weight (yWt p) a))

def badSlots (p s D : ℕ) (L : ℝ) : Finset (Count.Exps s) :=
  badXSlots p s D L ∪ badYSlots p s D L

@[simp] theorem mem_badSlots_iff {p s D : ℕ} {L : ℝ} {a : Count.Exps s} :
    a ∈ badSlots p s D L ↔ a ∈ Count.grid p s D L ∧
      (slotOutside D (weight (Count.xWt p) a) ∨ slotOutside D (weight (yWt p) a)) := by
  simp only [badSlots, badXSlots, badYSlots, Finset.mem_union, Finset.mem_filter]
  exact and_or_left.symm

private def swapSlotsEquiv (s : ℕ) : Count.Slot s ≃ Count.Slot s :=
  (Equiv.swap (0 : Fin 2) 1).prodCongr (Equiv.refl (Fin s))

private def swapExps (s : ℕ) : Count.Exps s ≃+ Count.Exps s :=
  Finsupp.domCongr (swapSlotsEquiv s)

private theorem weight_swap {s : ℕ} (w : Count.Slot s → ℝ) (a : Count.Exps s) :
    weight w (swapExps s a) = weight (fun i => w (swapSlotsEquiv s i)) a := by
  simp only [Finsupp.weight_apply]
  rw [Finsupp.sum_fintype (swapExps s a) (fun i n => n • w i) (by simp),
    Finsupp.sum_fintype a (fun i n => n • w (swapSlotsEquiv s i)) (by simp)]
  rw [← (swapSlotsEquiv s).sum_comp (fun i => (swapExps s a i) • w i)]
  simp only [swapExps, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply,
    Equiv.symm_apply_apply]

private theorem swap_mem_grid {p s D : ℕ} {L : ℝ} {a : Count.Exps s}
    (ha : a ∈ Count.grid p s D L) : swapExps s a ∈ Count.grid p s D L := by
  obtain ⟨ha1,ha2⟩ := Finset.mem_filter.mp ha
  refine Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr ?_, ?_⟩
  · intro i
    rw [swapExps, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]
    exact (Finset.mem_Iic.mp ha1) ((swapSlotsEquiv s).symm i)
  · rw [weight_swap]
    exact ha2

private theorem swap_y {p s : ℕ} (a : Count.Exps s) :
    weight (Count.xWt p) (swapExps s a) = weight (yWt p) a := by
  rw [weight_swap]
  congr 2
  funext i
  obtain ⟨i,j⟩ := i
  fin_cases i <;> simp [swapSlotsEquiv, Count.xWt, yWt, Witt.wt]

private theorem badY_card_le_badX (p s D : ℕ) (L : ℝ) :
    (badYSlots p s D L).card ≤ (badXSlots p s D L).card := by
  apply Finset.card_le_card_of_injOn (swapExps s)
  · intro a ha
    obtain ⟨hg,hbad⟩ := Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    exact ⟨swap_mem_grid hg, by simpa only [swap_y] using hbad⟩
  · exact (swapExps s).injective.injOn

theorem badXSlots_small {p s D : ℕ} {K L M : ℝ} (hK : 1 ≤ K)
    (h : Count.Budget p s D (1/100) K L M) :
    2*K * ((badXSlots p s D L).card : ℝ) < (Count.grid p s D L).card := by
  let T : ℝ := (D:ℝ)^2 / 100
  have hbig := h.big
  have hD : 0 < (D:ℝ) := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hK₀ : 0 ≤ K := by linarith
  let H := Count.grid p s D L
  let F (a : Count.Exps s) := K*(16*(weight (Count.xWt p) a-M)^2)
  have hlow : ∀ a ∈ badXSlots p s D L, (2*K)*T ≤ F a := by
    intro a ha
    have hb := (Finset.mem_filter.mp ha).2
    have hMlow := h.slack
    have hMhi := h.half
    have hdev : (D:ℝ)/25 ≤ |weight (Count.xWt p) a - M| := by
      rcases hb with hb | hb
      · exact le_trans (by linarith) (neg_le_abs _)
      · exact le_trans (by linarith) (le_abs_self _)
    have hsq := (sq_le_sq₀ (by positivity : 0 ≤ (D:ℝ)/25) (abs_nonneg _)).mpr hdev
    rw [sq_abs] at hsq
    have haux : 2*T ≤ 16*(weight (Count.xWt p) a-M)^2 := by
      dsimp [T]
      nlinarith only [hsq, sq_nonneg (D:ℝ)]
    calc
      _ = K*(2*T) := by ring
      _ ≤ F a := mul_le_mul_of_nonneg_left haux hK₀
  have hF0 (a : Count.Exps s) : 0 ≤ F a := by dsimp [F]; positivity
  have hsumLow : ((badXSlots p s D L).card:ℝ) * ((2*K)*T) ≤ ∑ a ∈ H, F a := by
    calc
      _ = ∑ _a ∈ badXSlots p s D L, (2*K)*T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ a ∈ badXSlots p s D L, F a := Finset.sum_le_sum hlow
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun a _ _ => hF0 a)
  have hsumHi : ∑ a ∈ H, F a < (H.card:ℝ)*T := by
    have hg := h.gain
    change 0 < ∑ a ∈ H, ((1/100:ℝ)*D*(D-weight (Witt.wt p) a) - F a) at hg
    rw [Finset.sum_sub_distrib, sub_pos] at hg
    refine hg.trans_le ?_
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro a _
    have hw : 0 ≤ weight (Witt.wt p) a := by
      simp only [Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul, Witt.wt]
      positivity
    dsimp [T]
    nlinarith only [mul_nonneg hD.le hw]
  have hf := hsumLow.trans_lt hsumHi
  rw [← mul_assoc, mul_comm ((badXSlots p s D L).card:ℝ) (2*K)] at hf
  exact lt_of_mul_lt_mul_right hf hT.le

theorem badSlots_small {p s D : ℕ} {K L M : ℝ} (hK : 1 ≤ K)
    (h : Count.Budget p s D (1/100) K L M) :
    K * ((badSlots p s D L).card : ℝ) < (Count.grid p s D L).card := by
  have hc : (badSlots p s D L).card ≤ 2 * (badXSlots p s D L).card := by
    exact (Finset.card_union_le ..).trans (by have := badY_card_le_badX p s D L; omega)
  calc
    _ ≤ K * (2 * ((badXSlots p s D L).card:ℝ)) :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by linarith)
    _ = _ := by ring
    _ < _ := badXSlots_small hK h

theorem exists_slot_concentration {p s D : ℕ} {K : ℝ}
    (hp : 0 < p) (hs : 2 ≤ s) (hK : 1 ≤ K)
    (hscale : 120*K ≤ ((1/100:ℝ)*Real.log s)^2)
    (hD : s^2 * p^(s-1) ≤ D) :
    ∃ L M, 0 ≤ L ∧ L ≤ s*(D:ℝ) ∧ Count.Budget p s D (1/100) K L M ∧
      K*((badSlots p s D L).card:ℝ) < (Count.grid p s D L).card := by
  obtain ⟨L,M,h⟩ := Count.exists_budget hp hs (by norm_num : (0:ℝ)<1/100)
    (by norm_num) hK hscale hD
  have hL : 0 ≤ L := by
    by_contra! hneg
    have hgrid : Count.grid p s D L = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro a ha
      have henergy : 0 ≤ weight (Witt.energy p) a := by
        simp only [Finsupp.weight_apply,Finsupp.sum,nsmul_eq_mul,Witt.energy,Witt.wt]
        positivity
      exact hneg.not_ge (henergy.trans (Finset.mem_filter.mp ha).2)
    have hg := h.gain
    simp [hgrid] at hg
  exact ⟨L,M,hL,h.cutoff,h,badSlots_small hK h⟩

end Singmaster
end

end Src047

section Src048

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]

def wChart (p : ℕ) [Fact p.Prime] :
    WP (Fin 2) s K →ₐ[K] WP (Fin 2) s K :=
  waeval (p := p) ![wx (0 : Fin 2), wx 0 * wx 1]

theorem wAxis_zero_eq_xWt (p s : ℕ) :
    wAxis p (0 : Fin 2) = (Count.xWt p : Fin 2 × Fin s → ℝ) := by
  funext i
  simp only [wAxis, scaledWt, Count.xWt]
  split <;> simp_all

theorem wAxis_one_eq_yWt (p s : ℕ) :
    wAxis p (1 : Fin 2) = (yWt p : Fin 2 × Fin s → ℝ) := by
  funext i
  simp only [wAxis, scaledWt, yWt]
  split <;> simp_all

omit [Fact p.Prime] in
private theorem wx_axis_deg (i j : Fin 2) :
    WDeg (wAxis p i) (if j = i then 1 else 0)
      (wx (p := p) (s := s) (R := K) j) :=
  WDeg.wx_scaled

omit [Fact p.Prime] in
private theorem wx_axis_low (i j : Fin 2) :
    WLow (wAxis p i) (if j = i then 1 else 0)
      (wx (p := p) (s := s) (R := K) j) :=
  WLow.wx_scaled

theorem deg_energy_wChart [CharP K p] {d : ℝ} {f : WP (Fin 2) s K}
    (hf : Deg (energy p) d f) : Deg (energy p) d (wChart p f) := by
  apply hf.waeval_energy
  intro i
  fin_cases i
  · exact WEnergy.wx
  · exact WEnergy.wx.mul WEnergy.wx

private theorem deg_wAxis_wChart (i : Fin 2) {d : ℝ} {f : WP (Fin 2) s K}
    (hf : Deg (wt p) d f) : Deg (wAxis p i) d (wChart p f) := by
  apply hf.waeval_wt
  intro j
  fin_cases i <;> fin_cases j
  · simpa using (wx_axis_deg (p := p) (s := s) (K := K) 0 0)
  · simpa using ((wx_axis_deg (p := p) (s := s) (K := K) 0 0).mul
      (wx_axis_deg (p := p) (s := s) (K := K) 0 1))
  · exact (wx_axis_deg (p := p) (s := s) (K := K) 1 0).mono (by simp)
  · simpa using ((wx_axis_deg (p := p) (s := s) (K := K) 1 0).mul
      (wx_axis_deg (p := p) (s := s) (K := K) 1 1))

theorem deg_xWt_wChart {d : ℝ} {f : WP (Fin 2) s K} (hf : Deg (wt p) d f) :
    Deg (Count.xWt p) d (wChart p f) := by
  rw [← wAxis_zero_eq_xWt p s]
  exact deg_wAxis_wChart 0 hf

theorem deg_yWt_wChart {d : ℝ} {f : WP (Fin 2) s K} (hf : Deg (wt p) d f) :
    Deg (yWt p) d (wChart p f) := by
  rw [← wAxis_one_eq_yWt p s]
  exact deg_wAxis_wChart 1 hf

theorem low_xWt_wChart {d : ℝ} {f : WP (Fin 2) s K} (hf : Low (wt p) d f) :
    Low (Count.xWt p) d (wChart p f) := by
  rw [← wAxis_zero_eq_xWt p s]
  apply hf.waeval_wt
  intro i
  fin_cases i
  · simpa using (wx_axis_low (p := p) (s := s) (K := K) 0 0)
  · simpa using ((wx_axis_low (p := p) (s := s) (K := K) 0 0).mul
      (wx_axis_low (p := p) (s := s) (K := K) 0 1))

theorem waeval_wChart {A : Type*} [CommRing A] [Algebra K A] (G W' : W p s A)
    (f : WP (Fin 2) s K) : waeval ![G,W'] (wChart p f) = waeval ![G,G*W'] f := by
  rw [wChart, algHom_waeval]
  have h : (fun i : Fin 2 => W.map (waeval (R := K) ![G,W'])
      ((![wx (0 : Fin 2), wx 0 * wx 1] : Fin 2 → W p s (WP (Fin 2) s K)) i)) = ![G,G*W'] := by
    funext i
    fin_cases i <;> simp
  rw [h]

end Singmaster
end

end Src048

section Src049

noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC Finset
open Finsupp (weight single)

variable {s p : ℕ} [NeZero s]

def slotTail (m : Count.Exps s) : Count.Exps s := m.filter fun i => i.2 ≠ 0

def slotExtend (x : Count.Exps s) (i j : ℕ) : Count.Exps s :=
  x + single (0, 0) i + single (1, 0) j

theorem slot_reconstruct (m : Count.Exps s) :
    slotExtend (slotTail m) (m (0, 0)) (m (1, 0)) = m := by
  ext ⟨i,j⟩
  by_cases hj : j = 0
  · subst j
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl <;> simp [slotExtend, slotTail]
  simp [slotExtend, slotTail, hj]

theorem slot_extend_energy (x : Count.Exps s) (i j : ℕ) :
    weight (Witt.energy p) (slotExtend x i j) = weight (Witt.energy p) x := by
  simp [slotExtend, Finsupp.weight_single, Witt.energy]

theorem slot_weight_x (m : Count.Exps s) :
    weight (Count.xWt p) m = weight (Count.xWt p) (slotTail m) + (m (0,0):ℝ) := by
  nth_rw 1 [← slot_reconstruct m]
  simp [slotExtend, Finsupp.weight_single, Count.xWt, Witt.wt]

theorem slot_weight_y (m : Count.Exps s) :
    weight (yWt p) m = weight (yWt p) (slotTail m) + (m (1,0):ℝ) := by
  nth_rw 1 [← slot_reconstruct m]
  simp [slotExtend, Finsupp.weight_single, yWt, Witt.wt]

variable {D : ℕ} {L : ℝ}

theorem slot_no_base {x : Count.Exps s} (hx : x ∈ Count.grid p s D L) (i : Fin 2) :
    x (i,0) = 0 := by
  have hxbox := mem_Iic.mp (mem_filter.mp hx).1
  simpa [Count.box_apply] using hxbox (i,0)

theorem slot_recover {x : Count.Exps s} (hx : x ∈ Count.grid p s D L) (i j : ℕ) :
    slotTail (slotExtend x i j) = x ∧
      slotExtend x i j (0,0) = i ∧ slotExtend x i j (1,0) = j := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨a,b⟩
    by_cases hb : b = 0
    · subst b
      simp [slotTail, slot_no_base hx]
    simp [slotTail, slotExtend, hb]
  · simp [slotExtend, slot_no_base hx]
  · simp [slotExtend, slot_no_base hx]

theorem slot_tail_mem_grid (hp : 0 < p) (hL : L ≤ s*(D:ℝ)) {m : Count.Exps s}
    (hm : weight (Witt.energy p) m ≤ L) : slotTail m ∈ Count.grid p s D L := by
  have he : weight (Witt.energy p) (slotTail m) ≤ L := by
    rwa [← slot_extend_energy (slotTail m) (m (0,0)) (m (1,0)), slot_reconstruct]
  refine mem_filter.mpr ⟨mem_Iic.mpr (fun i => ?_), he⟩
  rw [Count.box_apply]
  split
  · rename_i hi
    have hi' : i.2 = 0 := by simpa using hi
    simp [slotTail, hi']
  · rename_i hi
    suffices ((slotTail m) i : ℝ) ≤ s * D by exact_mod_cast this
    have hlow : 1 ≤ Witt.energy p i := one_le_mul_of_one_le_of_one_le
      (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hi))
      (one_le_pow₀ (Nat.one_le_cast.mpr hp))
    have hcoord : ((slotTail m) i : ℝ) * Witt.energy p i ≤ weight (Witt.energy p) (slotTail m) := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype]
      · simp only [nsmul_eq_mul]
        apply single_le_sum _ (mem_univ i)
        intro j _
        unfold Witt.energy Witt.wt
        positivity
      · simp
    exact (le_mul_of_one_le_right (Nat.cast_nonneg _) hlow).trans (hcoord.trans (he.trans hL))

def slotRect (T : Finset (Count.Exps s)) (a b : ℕ) : Finset (Count.Exps s) :=
  (T ×ˢ (range a ×ˢ range b)).image (fun x => slotExtend x.1 x.2.1 x.2.2)

theorem mem_slotRect_iff {T : Finset (Count.Exps s)} (hT : T ⊆ Count.grid p s D L)
    {a b : ℕ} {m : Count.Exps s} :
    m ∈ slotRect T a b ↔ slotTail m ∈ T ∧ m (0,0) < a ∧ m (1,0) < b := by
  rw [slotRect, mem_image]
  constructor
  · rintro ⟨⟨x,i,j⟩,hx,rfl⟩
    obtain ⟨hx,hij⟩ := mem_product.mp hx
    obtain ⟨hi,hj⟩ := mem_product.mp hij
    obtain ⟨hx',hi',hj'⟩ := slot_recover (hT hx) i j
    rw [hx',hi',hj']
    exact ⟨hx,mem_range.mp hi,mem_range.mp hj⟩
  · rintro ⟨hm,hi,hj⟩
    exact ⟨(slotTail m,m (0,0),m (1,0)),
      mem_product.mpr ⟨hm,mem_product.mpr ⟨mem_range.mpr hi,mem_range.mpr hj⟩⟩,
      slot_reconstruct m⟩

theorem slotRect_card {T : Finset (Count.Exps s)} (hT : T ⊆ Count.grid p s D L)
    (a b : ℕ) : (slotRect T a b).card = T.card*a*b := by
  rw [slotRect, card_image_of_injOn, card_product, card_product, card_range, card_range, Nat.mul_assoc]
  rintro ⟨x,i,j⟩ hx ⟨y,i',j'⟩ hy he
  change (x,i,j) ∈ T ×ˢ (range a ×ˢ range b) at hx
  change (y,i',j') ∈ T ×ˢ (range a ×ˢ range b) at hy
  obtain ⟨hx, _⟩ := mem_product.mp hx
  obtain ⟨hy, _⟩ := mem_product.mp hy
  obtain ⟨hx',hi,hj⟩ := slot_recover (hT hx) i j
  obtain ⟨hy',hi',hj'⟩ := slot_recover (hT hy) i' j'
  change slotExtend x i j = slotExtend y i' j' at he
  rw [he] at hx' hi hj
  exact Prod.ext (hx'.symm.trans hy') (Prod.ext (hi.symm.trans hi') (hj.symm.trans hj'))

end Singmaster
end

end Src049

section Src050

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open Finsupp (weight)
open scoped Classical

def slotWindow (s A : ℕ) [NeZero s] (m : Count.Exps s) : Prop :=
  m (0,0) < A ∧ m (1,0) < A

theorem slot_weight_xBase {s : ℕ} [NeZero s] (m : Count.Exps s) :
    weight Count.xBase m = (m (0,0) : ℝ) := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  rw [Finset.sum_eq_single (0,0)]
  · simp [Count.xBase]
  · intro i _ hi
    simp [Count.xBase, hi]
  · simp

theorem slot_weight_add_axes {p s : ℕ} (m : Count.Exps s) :
    weight (wt p) m = weight (Count.xWt p) m + weight (yWt p) m := by
  rw [← weight_add]
  apply congrArg (fun w => weight w m)
  funext i
  obtain ⟨i,j⟩ := i
  fin_cases i <;> simp [Count.xWt,yWt]

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [CharP K p] [NeZero s]

omit [Fact p.Prime] [NeZero s] in
private theorem nonbad_axis {D : ℕ} {L : ℝ} {m : Count.Exps s}
    (hm : m ∈ Count.grid p s D L) (hn : m ∉ badSlots p s D L) :
    (45/100 : ℝ)*D ≤ weight (Count.xWt p) m ∧
    weight (Count.xWt p) m ≤ (55/100 : ℝ)*D ∧
    (45/100 : ℝ)*D ≤ weight (yWt p) m ∧
    weight (yWt p) m ≤ (55/100 : ℝ)*D := by
  rw [mem_badSlots_iff] at hn
  simp only [hm, true_and, slotOutside, not_or, not_lt] at hn
  exact ⟨hn.1.1,hn.1.2,hn.2.1,hn.2.2⟩

theorem low_xBase_wChart_slotWindow {A : ℕ} {L : ℝ} (hA : 0 < A)
    (hL : L ≤ s*((4*A:ℕ):ℝ)) (f : WP (Fin 2) s K) (hf : Deg (energy p) L f)
    (hbad : ∀ m ∈ slotRect (badSlots p s (4*A) L) (7*A) (7*A),
      f.coeff m = 0 ∧ (wChart p (keep (slotWindow s A) f)).coeff m = 0) :
    Low Count.xBase (A:ℝ) (wChart p (keep (slotWindow s A) f)) := by
  let g := keep (slotWindow s A) f
  let F := wChart p g
  have hD : badSlots p s (4*A) L ⊆ Count.grid p s (4*A) L :=
    fun _ hm => (mem_badSlots_iff.mp hm).1
  have hgE : Deg (energy p) L g := hf.keep _
  have hFE : Deg (energy p) L F := deg_energy_wChart hgE
  have hwin (m : Count.Exps s) (hm : m ∈ g.support) :
      (36/10 : ℝ)*A ≤ weight (wt p) m ∧ weight (wt p) m ≤ (64/10 : ℝ)*A := by
    obtain ⟨hmf, hmw⟩ := mem_support_keep.mp hm
    have hgrid := slot_tail_mem_grid (Fact.out : p.Prime).pos hL (hf m hmf)
    have hgood : slotTail m ∉ badSlots p s (4*A) L := by
      intro hb
      have hm' : m ∈ slotRect (badSlots p s (4*A) L) (7*A) (7*A) :=
        (mem_slotRect_iff hD).mpr
          ⟨hb, by have := hmw.1; omega, by have := hmw.2; omega⟩
      exact mem_support_iff.mp hmf (hbad m hm').1
    obtain ⟨hxl,hxu,hyl,hyu⟩ := nonbad_axis hgrid hgood
    rw [slot_weight_add_axes, slot_weight_x, slot_weight_y]
    push_cast at hxl hxu hyl hyu
    have hx : (m (0,0):ℝ) < A := by exact_mod_cast hmw.1
    have hy : (m (1,0):ℝ) < A := by exact_mod_cast hmw.2
    have hx0 : (0:ℝ) ≤ m (0,0) := by positivity
    have hy0 : (0:ℝ) ≤ m (1,0) := by positivity
    constructor <;> linarith
  have hFxL : Low (Count.xWt p) ((36/10 : ℝ)*A) F :=
    low_xWt_wChart (fun m hm => (hwin m hm).1)
  have hFxU : Deg (Count.xWt p) ((64/10 : ℝ)*A) F :=
    deg_xWt_wChart (fun m hm => (hwin m hm).2)
  have hFyU : Deg (yWt p) ((64/10 : ℝ)*A) F :=
    deg_yWt_wChart (fun m hm => (hwin m hm).2)
  intro m hm
  have hgrid := slot_tail_mem_grid (Fact.out : p.Prime).pos hL (hFE m hm)
  have hxl := hFxL m hm
  have hxu := hFxU m hm
  have hyu := hFyU m hm
  change (36/10 : ℝ)*A ≤ weight (Count.xWt p) m at hxl
  change weight (Count.xWt p) m ≤ (64/10 : ℝ)*A at hxu
  change weight (yWt p) m ≤ (64/10 : ℝ)*A at hyu
  rw [slot_weight_x] at hxl hxu
  rw [slot_weight_y] at hyu
  have hx0 : 0 ≤ weight (Count.xWt p) (slotTail m) :=
    weight_nonneg (fun i => by unfold Count.xWt wt; split <;> positivity) _
  have hy0 : 0 ≤ weight (yWt p) (slotTail m) := weight_nonneg
    (fun i => by unfold yWt wt; split <;> positivity) _
  have hA' : (0:ℝ) < A := by exact_mod_cast hA
  have hx7 : m (0,0) < 7*A := by
    exact_mod_cast (show (m (0,0):ℝ) < 7*(A:ℝ) by linarith)
  have hy7 : m (1,0) < 7*A := by
    exact_mod_cast (show (m (1,0):ℝ) < 7*(A:ℝ) by linarith)
  have hgood : slotTail m ∉ badSlots p s (4*A) L := by
    intro hb
    have hm' := (mem_slotRect_iff hD).mpr ⟨hb,hx7,hy7⟩
    exact mem_support_iff.mp hm (hbad m hm').2
  have hxu' := (nonbad_axis hgrid hgood).2.1
  push_cast at hxu'
  show (A:ℝ) ≤ weight Count.xBase m
  rw [slot_weight_xBase]
  linarith

end Singmaster
end

end Src050

section Src051

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {σ K : Type*} [DecidableEq σ] [CommRing K] {p s : ℕ}
variable {f : WP σ s K} {m : σ → ℕ} {d : ℝ}

theorem WBox.keep (hf : WBox p m d f) (P : (σ × Fin s →₀ ℕ) → Prop) :
    WBox p m d (Witt.keep P f) :=
  ⟨hf.en.keep P, fun i => (hf.axis i).keep P⟩

theorem WBox.divMonomial (hf : WBox p m d f) (a : σ × Fin s →₀ ℕ) :
    WBox p m d (MvPolynomial.divMonomial f a) :=
  ⟨(hf.en.divMonomial a).mono (sub_le_self _ (weight_nonneg (energy_nonneg p) a)),
    fun i => ((hf.axis i).divMonomial a).mono (sub_le_self _ (weight_nonneg (wAxis_nonneg i) a))⟩

private theorem single_mul_divMonomial_exact {η : Type*} {f : MvPolynomial η K}
    (i : η) (A : ℕ) (hf : ∀ a ∈ f.support, A ≤ a i) :
    (X i)^A * divMonomial f (Finsupp.single i A) = f := by
  classical
  have he : Function.Injective (fun _ : Unit => i) := fun a b _ => Subsingleton.elim a b
  have h := prod_mul_divAxes (f := f) (b := fun _ : Unit => A) he
    (fun m hm _ => hf m hm)
  simpa [divAxes] using h

theorem WBox.slotWindow_split [NeZero s] {f : WP (Fin 2) s K} {m : Fin 2 → ℕ}
    (hf : WBox p m d f) (A : ℕ) :
    ∃ g h : WP (Fin 2) s K, WBox p m d g ∧ WBox p m d h ∧
      f = Witt.keep (slotWindow s A) f + X (0,0)^A * g + X (1,0)^A * h := by
  classical
  let F₀ := Witt.keep (fun a : Count.Exps s => A ≤ a (0,0)) f
  let F₁ := Witt.keep (fun a : Count.Exps s => a (0,0) < A ∧ A ≤ a (1,0)) f
  let g := MvPolynomial.divMonomial F₀ (Finsupp.single (0,0) A)
  let h := MvPolynomial.divMonomial F₁ (Finsupp.single (1,0) A)
  have hg : X (0,0)^A * g = F₀ :=
    single_mul_divMonomial_exact _ _ (fun a ha => (mem_support_keep.mp ha).2)
  have hh : X (1,0)^A * h = F₁ :=
    single_mul_divMonomial_exact _ _ (fun a ha => (mem_support_keep.mp ha).2.2)
  refine ⟨g,h,(hf.keep _).divMonomial _,(hf.keep _).divMonomial _,?_⟩
  rw [hg,hh]
  ext a
  simp only [F₀,F₁, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_keep, slotWindow]
  by_cases ha : a (0,0) < A <;> by_cases hb : a (1,0) < A <;>
    simp [ha,hb,le_of_not_gt,not_le_of_gt]

private theorem wt_slotTail_le_energy {s p : ℕ} [NeZero s] (a : Count.Exps s) :
    Finsupp.weight (wt p) (slotTail a) ≤ Finsupp.weight (energy p) a := by
  classical
  have hm : Finsupp.weight (wt p) (slotTail a) ≤ Finsupp.weight (energy p) (slotTail a) := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
    apply Finset.sum_le_sum
    rintro ⟨i,j⟩ hj
    rw [slotTail, Finsupp.support_filter, Finset.mem_filter] at hj
    have hj' : j ≠ 0 := hj.2
    have hp : 0 ≤ (p:ℝ)^j.val := pow_nonneg (Nat.cast_nonneg _) _
    have hk : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj' (Fin.ext h))
    have hk' : 1 ≤ (j.val:ℝ) := by exact_mod_cast hk
    apply nsmul_le_nsmul_right
    change (p:ℝ)^j.val ≤ (j.val:ℝ)*(p:ℝ)^j.val
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' hp
  exact hm.trans (weight_monotone (energy_nonneg p) (show slotTail a ≤ a from fun i => by
    rw [slotTail, Finsupp.filter_apply]
    split <;> simp))

theorem deg_wt_keep_slotWindow [NeZero s] {f : WP (Fin 2) s K}
    (hf : Deg (energy p) d f) (A : ℕ) :
    Deg (wt p) (d+2*(A:ℝ)) (Witt.keep (slotWindow s A) f) := by
  intro a ha
  have hs : a ∈ f.support ∧ slotWindow s A a := mem_support_keep.mp ha
  have he : Finsupp.weight (energy p) a ≤ d := hf _ hs.1
  have hwt : Finsupp.weight (wt p) a ≤ d + (a (0,0):ℝ) + (a (1,0):ℝ) := by
    nth_rw 1 [← slot_reconstruct a]
    simp only [slotExtend, map_add, Finsupp.weight_single, nsmul_eq_mul, wt, Fin.val_zero,
      pow_zero, mul_one]
    have htail := (wt_slotTail_le_energy a).trans he
    linarith
  have h₀ : (a (0,0):ℝ) ≤ A := by exact_mod_cast hs.2.1.le
  have h₁ : (a (1,0):ℝ) ≤ A := by exact_mod_cast hs.2.2.le
  exact hwt.trans (by linarith)

end Singmaster
end

end Src051

section Src052

noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]

private theorem slotTail_le_self (a : Count.Exps s) : slotTail a ≤ a := by
  intro i
  rw [slotTail, Finsupp.filter_apply]
  split <;> simp

omit [Fact p.Prime] in

theorem weight_wt_slotTail_le_energy (a : Count.Exps s) :
    Finsupp.weight (wt p) (slotTail a) ≤ Finsupp.weight (energy p) a := by
  classical
  have hm : Finsupp.weight (wt p) (slotTail a) ≤ Finsupp.weight (energy p) (slotTail a) := by
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum]
    apply Finset.sum_le_sum
    rintro ⟨i,j⟩ hj
    rw [slotTail, Finsupp.support_filter, Finset.mem_filter] at hj
    have hk : 1 ≤ j.val := Nat.pos_of_ne_zero (fun h => hj.2 (Fin.ext h))
    have hk' : 1 ≤ (j.val:ℝ) := by exact_mod_cast hk
    apply nsmul_le_nsmul_right
    change (p:ℝ)^j.val ≤ (j.val:ℝ)*(p:ℝ)^j.val
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hk' (pow_nonneg (Nat.cast_nonneg _) _)
  exact hm.trans (weight_monotone (energy_nonneg p) (slotTail_le_self a))

omit [Fact p.Prime] in
theorem WBox.base_exponent_le {f : WP (Fin 2) s K} {m : Fin 2 → ℕ} {C P : ℕ}
    (hf : WBox p m (C*(P:ℝ)) f) {a : Count.Exps s} (ha : a ∈ f.support) (i : Fin 2) :
    a (i,0) ≤ C*P*m i := by
  have h₀ := nsmul_le_weight (wAxis_nonneg (p := p) i) a (i,(0 : Fin s))
  have h₁ := (hf.axis i) a ha
  have he : wAxis p i (i,(0 : Fin s)) = 1 := by simp [wAxis,scaledWt,wt]
  rw [he, nsmul_eq_mul, mul_one] at h₀
  exact_mod_cast h₀.trans h₁

omit [Fact p.Prime] in
theorem WBox.deg_wt_slotTail_monomial {f : WP (Fin 2) s K} {m : Fin 2 → ℕ} {d : ℝ}
    (hf : WBox p m d f) {a : Count.Exps s} (ha : a ∈ f.support) :
    Deg (wt p) d (monomial (slotTail a) (f.coeff a)) :=
  Deg.monomial ((weight_wt_slotTail_le_energy (p := p) a).trans (hf.en a ha))

omit [Fact p.Prime] in
theorem WBox.slotTail_monomial {f : WP (Fin 2) s K} {m : Fin 2 → ℕ} {d : ℝ}
    (hf : WBox p m d f) {a : Count.Exps s} (ha : a ∈ f.support) :
    WBox p m d (monomial (slotTail a) (f.coeff a)) := by
  refine ⟨Deg.monomial ((weight_monotone (energy_nonneg p) (slotTail_le_self a)).trans
    (hf.en a ha)), ?_⟩
  intro i
  exact Deg.monomial ((weight_monotone (wAxis_nonneg i) (slotTail_le_self a)).trans
    (hf.axis i a ha))

omit [Fact p.Prime] in

theorem expand_two_base_slots (f : WP (Fin 2) s K) :
    f = ∑ a ∈ f.support, X (0,0)^(a (0,0)) * X (1,0)^(a (1,0)) *
      monomial (slotTail a) (f.coeff a) := by
  conv_lhs => rw [f.as_sum]
  apply Finset.sum_congr rfl
  intro a ha
  conv_lhs =>
    arg 1
    rw [← slot_reconstruct a, slotExtend]
  rw [monomial_add_single, monomial_add_single]
  ring

omit [Fact p.Prime] in
theorem WBox.deg_scaledWt_slotTail_monomial {f : WP (Fin 2) s K} {m : Fin 2 → ℕ} {d ρ : ℝ}
    (hf : WBox p m d f) {a : Count.Exps s} (ha : a ∈ f.support)
    (v : Fin 2 → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ ρ) :
    Deg (scaledWt p v) (ρ*d) (monomial (slotTail a) (f.coeff a)) := by
  have hρ : 0 ≤ ρ := (hv 0).1.trans (hv 0).2
  apply ((hf.deg_wt_slotTail_monomial ha).scaled hρ).mono_weight
  intro i
  exact mul_le_mul_of_nonneg_right (hv i.1).2 (wt_nonneg p i)

omit [Fact p.Prime] [NeZero s] in

theorem weight_scaledWt_two_axes (v : Fin 2 → ℝ) (a : Count.Exps s) :
    Finsupp.weight (scaledWt p v) a =
      v 0 * Finsupp.weight (Count.xWt p) a + v 1 * Finsupp.weight (yWt p) a := by
  rw [← weight_smul, ← weight_smul, ← weight_add]
  apply congrArg (fun w => Finsupp.weight w a)
  funext ⟨i,j⟩
  fin_cases i <;> simp [scaledWt, Count.xWt, yWt]

end Singmaster
end

end Src052

section Src053

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

def wAxisChunk (K : Type*) [Field K] (s : ℕ) [NeZero s]
    (i : Fin 2) (m P : ℕ) : WP (Fin 2) s K :=
  (∏ j : Fin m, (X (i,0) - C (j.val:K)))^P

variable {K : Type*} [Field K] {p s : ℕ} [NeZero s]

theorem exists_witt_axis_expansion (m n C₀ P : ℕ) (hm : 0 < m) (hn : 0 < n) (hP : 0 < P)
    (F : WP (Fin 2) s K) (hF : WBox p ![m,n] ((C₀:ℝ)*P) F) :
    ∃ U V : Count.Exps s → ℕ → Polynomial K,
      (∀ a ∈ F.support, ∀ j ≤ C₀, (U a j).natDegree < m*P ∧ (V a j).natDegree < n*P) ∧
      F = ∑ a ∈ F.support, ∑ j ∈ Finset.range (C₀+1), ∑ k ∈ Finset.range (C₀+1),
        (wAxisChunk K s 0 m P)^j * (wAxisChunk K s 1 n P)^k *
          (Polynomial.aeval (X (0,0) : WP (Fin 2) s K) (U a j) *
            Polynomial.aeval (X (1,0) : WP (Fin 2) s K) (V a k) *
              monomial (slotTail a) (F.coeff a)) := by
  classical
  have hExp (i : Fin 2) (u : ℕ) (hu : 0 < u) (he : ![m,n] i = u) (a : ↥F.support) :
      ∃ T : ℕ → Polynomial K, (∀ j ≤ C₀, (T j).natDegree < u*P) ∧
        X (i,(0:Fin s))^(a.val (i,0)) =
          ∑ j ∈ Finset.range (C₀+1), (wAxisChunk K s i u P)^j *
            Polynomial.aeval (X (i,(0:Fin s)) : WP (Fin 2) s K) (T j) := by
    have hb := hF.base_exponent_le a.property i
    rw [he] at hb
    have hhu : a.val (i,0) < (C₀+1)*(u*P) := by
      calc
        _ ≤ C₀*P*u := hb
        _ = C₀*(u*P) := by ring
        _ < C₀*(u*P) + u*P := Nat.lt_add_of_pos_right (Nat.mul_pos hu hP)
        _ = _ := by ring
    simpa only [wAxisChunk,algebraMap_eq] using
      (exists_eval_gridPoly_pow_expansion (K := K) (X (i,(0:Fin s)) : WP (Fin 2) s K)
        u P (a.val (i,0)) C₀ hu hP hhu)
  choose U₀ hU₀ hUe using hExp 0 m hm rfl
  choose V₀ hV₀ hVe using hExp 1 n hn rfl
  let U (a : Count.Exps s) (j : ℕ) := if ha : a ∈ F.support then U₀ ⟨a,ha⟩ j else 0
  let V (a : Count.Exps s) (j : ℕ) := if ha : a ∈ F.support then V₀ ⟨a,ha⟩ j else 0
  refine ⟨U,V,?_,?_⟩
  · intro a ha j hj
    simpa only [U,V,dite_eq_left ha] using And.intro (hU₀ ⟨a,ha⟩ j hj) (hV₀ ⟨a,ha⟩ j hj)
  · conv_lhs => rw [expand_two_base_slots F]
    apply Finset.sum_congr rfl
    intro a ha
    rw [hUe ⟨a,ha⟩, hVe ⟨a,ha⟩, Finset.sum_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    simp only [U,V,dite_eq_left ha]
    ring

end Singmaster
end

end Src053

section Src054

noncomputable section
namespace Singmaster

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open OAI.NumberTheory.ABC.Vanishing
open OAI.NumberTheory.ABC.Vanishing.Stability (algHom_binary)

theorem low_of_shear {σ R : Type*} [CommRing R] {r : σ → ℕ} {w v : σ → ℝ}
    {b : σ} {P : MvPolynomial σ R} {d : ℝ}
    (hw : ∀ i, w i = v i + r i * v b) (h : Low v d (Shear.send b r P)) :
    Low w d P := by
  intro m hm
  have hmove : Shear.move b r m ∈ (Shear.send b r P).support := by
    apply mem_support_iff.mpr
    change coeff (Shear.move b r m) (Shear.send b r P) ≠ 0
    rw [Shear.coeff_move_send]
    exact mem_support_iff.mp hm
  refine (h _ hmove).trans_eq ?_
  rw [Shear.move, map_add, Finsupp.weight_single, nsmul_eq_mul,
    show w = v + (v b) • fun i => (r i : ℝ) from funext fun i => (hw i).trans (by
      rw [mul_comm]; rfl),
    Witt.weight_add, Witt.weight_smul, Witt.weight_natCast, mul_comm]

theorem dvd_teich_power {R : Type*} [CommRing R] {p s e k : ℕ} [Fact p.Prime]
    [NeZero s] [CharP R p] (G : W p s R) (hk : s + e ≤ k + 1) :
    G ^ e ∣ W.teich (W.base G) ^ k := by
  apply (Commute.all _ _).pow_dvd_pow_of_sub_pow_eq_zero hk
  exact W.pow_s_eq_zero (by simp)

private inductive ChartVar | g | z | y deriving DecidableEq

private def chartCost {s : ℕ} (i : ChartVar × Fin s) : ℝ :=
  if i.1 = .g ∧ i.2.val = 0 then 1 else 0

private theorem chartCost_nonneg {s : ℕ} (i : ChartVar × Fin s) : 0 ≤ chartCost i := by
  unfold chartCost
  split <;> norm_num

private def chartShear (p : ℕ) {s : ℕ} (i : ChartVar × Fin s) : ℕ :=
  if i.1 = .y then s * p ^ i.2.val else 0

private def chartPack {A : Type*} (G Z Y : A) : ChartVar → A
  | .g => G | .z => Z | .y => Y

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime] [NeZero s]

private theorem low_waeval_chart {σ : Type*} {w : σ → ℝ} {b : ℝ}
    {f : WP (Fin 2) s K} (hw : ∀ i, 0 ≤ w i) (hf : Low Count.xBase b (wChart p f))
    (G Y : W p s (MvPolynomial σ K)) (hG : Low w 1 (W.base G)) :
    Low w b (waeval ![G,G*Y] f) := by
  rw [← waeval_wChart]
  refine Low.aeval hf ?_
  intro i
  unfold Count.xBase
  split
  · subst i
    exact hG
  · exact Low.any hw

private theorem chart_formal_factor [CharP K p] {b : ℝ} {f : WP (Fin 2) s K}
    (hf : Low Count.xBase b (wChart p f)) :
    Low chartCost b (waeval
      ![wx (p := p) (R := K) ChartVar.g * wx ChartVar.z, wx ChartVar.g * wx ChartVar.y] f) := by
  let S := Shear.send (R := K) (ChartVar.z, (0 : Fin s)) (chartShear p)
  apply low_of_shear (b := (ChartVar.z, (0 : Fin s))) (r := chartShear p) (v := chartCost)
  · intro i
    simp [chartCost]
  change Low chartCost b (S (waeval
    ![wx (p := p) (R := K) ChartVar.g * wx ChartVar.z, wx ChartVar.g * wx ChartVar.y] f))
  have hfixed (i : ChartVar) (hi : i ≠ .y) :
      W.map S (wx (p := p) i) = wx i := by
    apply W.ext
    intro j
    rw [W.slot_map, slot_wx, show S (X (i,j)) = _ from Shear.send_X _ _ _]
    simp [chartShear, hi]
  have hshear : W.map S (wx (p := p) ChartVar.y) =
      W.teich (W.base (wx (p := p) (s := s) (R := K) ChartVar.z)) ^ s * wx ChartVar.y := by
    rw [← map_pow]
    apply W.ext
    intro j
    rw [W.slot_map, slot_wx, show S (X (ChartVar.y,j)) = _ from Shear.send_X _ _ _,
      W.slot_teich_mul, ← pow_mul]
    simp [chartShear, base_wx, slot_wx]
  obtain ⟨U,hU⟩ := dvd_teich_power (e := 1) (k := s)
    (wx (p := p) (s := s) (R := K) ChartVar.z) (by omega)
  rw [pow_one] at hU
  rw [algHom_binary, map_mul, map_mul, hfixed .g (by decide), hfixed .z (by decide),
    hshear, hU]
  have hh : wx (p := p) (s := s) (R := K) ChartVar.g *
      (wx ChartVar.z * U * wx ChartVar.y) =
      (wx ChartVar.g * wx ChartVar.z) * (U * wx ChartVar.y) := by simp [mul_assoc]
  rw [hh]
  apply low_waeval_chart chartCost_nonneg hf
  rw [map_mul, base_wx]
  exact (Low.X (by simp [chartCost])).mul_right chartCost_nonneg

theorem low_waeval_mul_pair_of_wChart [CharP K p] {σ : Type*} {w : σ → ℝ}
    {b : ℝ} {f : WP (Fin 2) s K} (hw : ∀ i, 0 ≤ w i)
    (hf : Low Count.xBase b (wChart p f)) (G Z Y : W p s (MvPolynomial σ K))
    (hG : Low w 1 (W.base G)) : Low w b (waeval ![G*Z,G*Y] f) := by
  have h : Low w b (waeval (chartPack G Z Y)
    (waeval ![wx (p := p) (R := K) ChartVar.g * wx ChartVar.z, wx ChartVar.g * wx ChartVar.y] f)) := by
    apply Low.aeval (chart_formal_factor hf)
    rintro ⟨i,j⟩
    cases i with
    | g =>
      change Low w (if ChartVar.g = ChartVar.g ∧ j.val = 0 then 1 else 0) (G.slot j)
      by_cases hj : j = 0
      · subst j
        simpa [W.base_apply] using hG
      · have hj' : j.val ≠ 0 := fun hz => hj (Fin.ext hz)
        simpa [hj'] using (Low.any hw : Low w 0 (G.slot j))
    | z => exact Low.any hw
    | y => exact Low.any hw
  simpa only [algHom_binary, map_mul, map_waeval_wx, chartPack] using h

end Singmaster
end

end Src054
