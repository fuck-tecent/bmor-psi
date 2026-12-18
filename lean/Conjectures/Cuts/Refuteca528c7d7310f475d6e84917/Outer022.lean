import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer002
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer017
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer021
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part111MarkedResult
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src202

section
noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat MeasureTheory
open scoped Classical RealInnerProductSpace

theorem width_mono {s t : Finset Plane} (hs : s.Nonempty) (hst : s ⊆ t) :
    width s ≤ width t := by
  rw [Cap.width_eq, Cap.width_eq]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply integral_mono (Cap.integrable _) (Cap.integrable _)
  intro v
  rw [Cap.support, dite_eq_left hs]
  exact Finset.sup'_le _ _ fun _ h => Cap.le_support (hst h) v

theorem avg_le_soft {I : Type} [Fintype I] [Nonempty I] {w : ℝ} (hw : 0 ≤ w)
    (b : I → ℝ) :
    ↑((∑ i, b i) / Fintype.card I + w * log (Fintype.card I)) ≤ soft w (fun i => ↑(b i)) := by
  have hi : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rcases hw.eq_or_lt with rfl|hp
  · rw [zero_mul, add_zero]
    have h : ∑ _ : I, ((∑ i, b i) / Fintype.card I) ≤ ∑ i, b i := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_div_cancel₀ _ hi.ne']
    obtain ⟨i,_,h⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h
    exact le_trans (WithBot.coe_le_coe.mpr h) (le_soft le_rfl (fun i => ↑(b i)) i)
  rw [← scaleBot_le_scaleBot (inv_pos.mpr hp), ← expBot_le_expBot, expBot_soft hp.ne',
    scaleBot_coe,expBot_coe,mul_add, inv_mul_cancel_left₀ hp.ne',exp_add,exp_log hi]
  simp only [scaleBot_coe,expBot_coe]
  have h := convexOn_exp.map_sum_le (t := Finset.univ)
    (w := fun _ : I => (Fintype.card I : ℝ)⁻¹) (p := fun i => w⁻¹ * b i)
    (fun _ _ => (inv_pos.mpr hi).le)
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hi.ne'])
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul,← Finset.mul_sum] at h
  rw [← le_div_iff₀ hi,div_eq_inv_mul,div_eq_inv_mul,mul_left_comm]
  exact h

lemma ray_end {s : Finset Plane} {a x : Plane} (ha : a ∈ s) (hx : x ≠ a) :
    ∃ z : Plane, (∀ b ∈ s, ‖b‖ ≤ ‖z‖) ∧ dist a x + dist z x = dist a z := by
  obtain ⟨b,_,hb⟩ := Finset.exists_max_image s (fun y => ‖y‖) ⟨a,ha⟩
  let d := x-a
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  let r := (‖b‖ + ‖x‖) / ‖d‖
  have hr : 0 ≤ r := by unfold r; positivity
  let z := x + r • d
  have hz : z-x = r • d := by unfold z; abel
  have ht : z-a = (1+r) • d := by rw [add_smul, one_smul]; unfold z d; abel
  refine ⟨z, fun y hy => (hb y hy).trans ?_, ?_⟩
  · have h := norm_sub_le z x
    rw [hz,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,show r * ‖d‖ = ‖b‖ + ‖x‖ from
      div_mul_cancel₀ _ hd.ne'] at h
    exact le_of_add_le_add_right h
  · rw [dist_comm a x,dist_comm a z,dist_eq_norm,dist_eq_norm,dist_eq_norm,hz,ht,
      norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr,
      abs_of_nonneg (by positivity : 0 ≤ 1+r),add_mul,one_mul]

private lemma detector {K X I : Type} [Zero K] [Nonempty I] {L : Layout Plane X}
    {t : I → X → K} {s : Finset Plane} (block : IsBlock s L t) {a : Plane} (ha : a ∈ s) :
    ∃ f, L.At a f ∧ ∀ i x, t i x ≠ 0 → f x = i := by
  let ok (x : X) (i : I) := ∃ y, L.rel a x y ∧ t i y ≠ 0
  refine ⟨fun x => Classical.epsilon (ok x), ?_, ?_⟩
  · intro x y h
    refine congrArg _ (funext fun i => propext (exists_congr fun z => and_congr_left
      (fun _ => ⟨fun hx => L.trans (L.symm h) hx, fun hy => L.trans h hy⟩)))
  · intro i x h
    obtain ⟨y, hxy, hy⟩ := Classical.epsilon_spec
      (show ∃ i, ok x i from ⟨i, x, L.refl .., h⟩)
    exact block a ha _ _ _ _ (L.symm hxy) hy h

private def Strong (s P : Finset Plane) : Prop :=
  ∀ {K I X : Type} [Field K] [Fintype I] [Nonempty I] [Finite X]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {u : Finset Plane} {L : Layout Plane X} {t : I → X → K} (z : I → ℝ),
    s ⊆ u → L.supp ⊆ ↑(P ∪ u) → IsBlock u L t →
    (∀ i, (z i : WithBot ℝ) ≤ p.val L (t i)) →
    ↑((∑ i, z i) / Fintype.card I + width s * log (Fintype.card I)) ≤ p.val L (∑ i,t i)

private lemma strong_step {s s' P P' : Finset Plane} {a b c : Plane}
    (ha : a ∈ s) (hb : b ∈ s)
    (hset : s' ⊆ insert c s) (hP : P ⊆ insert c P')
    (hgain : width s + (dist a c + dist b c - dist a b) / 2 ≤ width s')
    (h : Strong s' P') : Strong s P := by
  intro K I X _ _ _ _ v p w L t z sw supp block cost
  let M := L.prod (Layout.atom c I)
  let T : X × I → K := (∑ i, t i) ∘ Prod.fst
  let u := fun i => tmul (t i) (fun j : I => if j = i then (1 : K) else 0)
  obtain ⟨f, hf, hf'⟩ := detector block (sw ha)
  obtain ⟨g, hg, hg'⟩ := detector block (sw hb)
  have upper : p.val M (∑ i, u i) ≤ p.val L (∑ i, t i) +
      (↑((dist a c + dist b c - dist a b) / 2 * Real.log (Fintype.card I)) : WithBot ℝ) := by
    have hd : p.val M T ≤ p.val L (∑ i, t i) :=
      p.val_pull_le _ (fun _ _ _ r => r.1)
    refine le_trans ?_ (add_le_add hd le_rfl)
    refine copy_filter_bound (f := f ∘ Prod.fst) (g := g ∘ Prod.fst) (h := Prod.snd) p
      (fun _ _ r => hf _ _ r.1) (fun _ _ r => hg _ _ r.1) (fun _ _ r => r.2 rfl) ?_ ?_
    · rintro ⟨x, j⟩ h
      obtain ⟨i, hi⟩ : ∃ i, t i x ≠ 0 := by
        by_contra! hh
        exact h (by simp [T, hh])
      exact (hf' i x hi).trans (hg' i x hi).symm
    · rintro ⟨x, j⟩
      simp only [Finset.sum_apply, u, T, tmul_apply, Function.comp_apply, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      split
      · rename_i he
        subst j
        refine (Finset.sum_eq_single (f x)
          (fun i _ hi => Classical.byContradiction fun h => hi (hf' i x h).symm)
          (by simp)).symm
      · rename_i he
        exact Classical.byContradiction fun h => he (hf' j x h)
  have suppM : M.supp ⊆ ↑(P' ∪ insert c w) := by
    apply (L.supp_prod _).trans
    refine Set.union_subset (supp.trans ?_) ((Layout.supp_atom ..).trans
      (Set.singleton_subset_iff.mpr (by simp)))
    intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · rcases Finset.mem_insert.mp (hP h) with rfl|h <;> simp [*]
    · simp [h]
  have direct : IsBlock (insert c w) M u := by
    intro z hz i j x y r hx hy
    simp [u] at hx hy
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact hx.1.symm.trans ((r.2 rfl).trans hy.1)
    · exact block _ hz _ _ _ _ r.1 hx.2 hy.2
  have lower := h p z (hset.trans (Finset.insert_subset_insert _ sw)) suppM direct
    (fun i => by simpa only [M, u, p.val_tmul, p.val_delta, add_zero] using cost i)
  refine (WithBot.add_le_add_iff_right (WithBot.coe_ne_bot (a :=
    (dist a c + dist b c - dist a b) / 2 * log (Fintype.card I)))).mp ?_
  refine le_trans ?_ (lower.trans upper)
  rw [←WithBot.coe_add,WithBot.coe_le_coe, add_assoc,←add_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hgain (log_natCast_nonneg _))

private lemma strong_chain {s t P : Finset Plane} {n : ℕ}
    (h : Cap.Chain s t n) (ht : Strong t P) : Strong s P := by
  induction h with
  | refl => exact ht
  | @cons s t u a b c n hs _ ih =>
    refine strong_step hs.left hs.right hs.sub (Finset.subset_insert c P) ?_ (ih ht)
    have hh := hs.exact_gain
    rw [perim3,dist_comm c a] at hh
    linarith only [hh]

private theorem strong_all (s P : Finset Plane) (hs : s.Nonempty) : Strong s P := by
  induction P using Finset.induction_on generalizing s with
  | empty =>
    intro K I X _ _ _ _ v p w L t z sw supp block cost
    rw [Finset.empty_union] at supp
    have hw := hs.mono sw
    rw [p.direct hw supp block]
    refine le_trans ?_ ((avg_le_soft (p.width_nonneg _ hw) z).trans
      (soft_mono (p.width_nonneg _ hw) cost))
    exact WithBot.coe_le_coe.mpr (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (width_mono hs sw) (log_natCast_nonneg _)))
  | @insert x P _ ih =>
    obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image s (fun y => ‖y‖) hs
    obtain ⟨d,hd,hx⟩ : ∃ d : Plane, (∀ b ∈ s, ‖b‖ ≤ ‖d‖) ∧
        dist a x + dist d x = dist a d := by
      rcases eq_or_ne x a with rfl|he
      · exact ⟨x,hmax,by simp⟩
      · exact ray_end ha he
    refine strong_chain (Cap.chain ⟨a,ha⟩ hd) ?_
    refine strong_step (Finset.mem_insert_of_mem ha) (Finset.mem_insert_self d s)
      (Finset.Subset.refl (insert x (insert d s)))
      (Finset.Subset.refl (insert x P)) ?_ (ih _ (Finset.insert_nonempty ..))
    rw [hx,sub_self,zero_div,add_zero]
    exact width_mono (Finset.insert_nonempty ..) (Finset.subset_insert ..)

theorem shared_average {K I X : Type} [Field K] [Fintype I] [Nonempty I] [Finite X]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {s : Finset Plane} {L : Layout Plane X} {t : I → X → K}
    (hs : s.Nonempty) (block : IsBlock s L t) (hn : ∀ i, t i ≠ 0) :
    ↑((∑ i, p.real L (t i)) / Fintype.card I + width s * log (Fintype.card I)) ≤
      p.val L (∑ i,t i) := by
  refine strong_all s (L.finite_supp.toFinset) hs p (fun i => p.real L (t i))
    (Finset.Subset.refl s) ?_ block (fun i => (p.val_eq_real _ (hn i)).ge)
  intro x hx
  exact Finset.mem_union_left _ (L.finite_supp.mem_toFinset.mpr hx)

theorem shared_lower {K I X : Type} [Field K] [Fintype I] [Nonempty I] [Finite X]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    {s : Finset Plane} {L : Layout Plane X} {t : I → X → K} {b : ℝ}
    (hs : s.Nonempty) (block : IsBlock s L t) (hb : ∀ i, (b : WithBot ℝ) ≤ p.val L (t i)) :
    ↑(b + width s * log (Fintype.card I)) ≤ p.val L (∑ i,t i) := by
  have h := strong_all s (L.finite_supp.toFinset) hs p (fun _ : I => b)
    (Finset.Subset.refl s)
    (fun _ hx => Finset.mem_union_left _ (L.finite_supp.mem_toFinset.mpr hx)) block hb
  rw [Finset.sum_const, Finset.card_univ,nsmul_eq_mul,mul_div_cancel_left₀ _ (by positivity)] at h
  exact h

end Singmaster.Price
end
end

end Src202

section Src203

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real
variable {K I X : Type} [Field K] [Fintype I] [Finite X]

private lemma sublinear_log {u w : ℝ} (C : ℕ)
    (h : ∀ n : ℕ, (n : ℝ) * u ≤ w * log (2 * (n : ℝ) * C + 1)) : u ≤ 0 := by
  by_contra! hu
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (|w| * (2 + log (2 * C + 1)) / u))
  obtain ⟨hk1,hk2⟩ := max_lt_iff.mp hk
  have hk0 : 0 < (k : ℝ) := by linarith
  have hk3 : |w| * (2 + log (2 * C + 1)) < (k : ℝ) * u := (div_lt_iff₀ hu).mp hk2
  have h4 := h (k^2)
  push_cast at h4
  have ha : 1 ≤ 2 * (k:ℝ)^2 * C + 1 := by nlinarith [show 0 ≤ (k:ℝ)^2 * C by positivity]
  have hb : 1 ≤ 2 * (C:ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) C]
  have hx : log (2 * (k:ℝ)^2 * C + 1) ≤ k * (2 + log (2 * C + 1)) := by
    have hle : 2 * (k:ℝ)^2 * C + 1 ≤ k^2 * (2 * (C:ℝ) + 1) := by nlinarith
    refine (log_le_log (by positivity) hle).trans ?_
    rw [log_mul (by positivity) (by positivity),log_pow]
    push_cast
    nlinarith [log_le_sub_one_of_pos hk0, log_nonneg hb]
  have h5 := h4.trans (mul_le_mul (le_abs_self w) hx (log_nonneg ha) (abs_nonneg w))
  nlinarith only [h5,mul_lt_mul_of_pos_left hk3 hk0]

private lemma local_fibers (P : PlanePrice (trivAV K))
    {B : Type} [Fintype B] (s : Finset Plane) (hs : s.Nonempty)
    (L : Layout Plane X) (hL : L.supp ⊆ s) (T : X → K) (z : I → Plane)
    (key : X → I → B) (hk : ∀ i, L.At (z i) (fun x => key x i))
    (good : (I → B) → Prop) [DecidablePred good] [DecidableEq I] :
    P.val L (fun x => if good (key x) then T x else 0) ≤
      P.val L T + ↑(Flat.width s * log (Fintype.card (I → B))) := by
  classical
  let f (b : I → B) (i : I) (x : X) : K := if key x i = b i then 1 else 0
  let t (b : I → B) (x : X) := if good b then T x * ∏ i, f b i x else 0
  have eq : (fun x => if good (key x) then T x else 0) = ∑ b, t b := by
    funext x
    rw [Finset.sum_apply, Finset.sum_eq_single (key x)]
    · simp [t,f]
    · intro b _ hb
      have hn : ¬ ∀ i, key x i = b i := fun h => hb (funext h).symm
      simp [t,f,Finset.prod_boole,hn]
    · simp
  rw [eq]
  apply P.val_sum_le hs hL
  intro b
  by_cases hb : good b
  · have h : L.Pure (fun x => ∏ i, f b i x) := by
      apply Layout.pure_prod
      intro i _
      have hf : L.At (z i) (f b i) := by
        intro x y he
        simp [f,hk i x y he]
      exact hf.pure
    have hr := P.val_le_of_res (Layout.res_mul T h)
    simpa [t,hb] using hr
  · have he : t b = 0 := by funext x; simp [t,hb]
    rw [he,P.val_zero]
    exact bot_le

theorem val_zero_face (P : PlanePrice (trivAV K))
    (L : Layout Plane X) (T : X → K) (z : I → Plane) (a : I → X → ℤ)
    (ha : ∀ i, L.At (z i) (a i)) (hn : ∀ x, T x ≠ 0 → 0 ≤ ∑ i, a i x) :
    P.val L (fun x => if (∑ i, a i x) = 0 then T x else 0) ≤ P.val L T := by
  classical
  let U (x : X) : K := if (∑ i, a i x) = 0 then T x else 0
  change P.val L U ≤ P.val L T
  by_cases hu : U = 0
  · rw [hu,P.val_zero]
    exact bot_le
  have ht : T ≠ 0 := by
    intro he
    apply hu
    funext x
    simp [U,he]
  rw [P.val_eq_real L hu,P.val_eq_real L ht,WithBot.coe_le_coe,← sub_nonpos]
  obtain ⟨C,hC⟩ := Finite.bddAbove_range (fun q : I × X => (a q.1 q.2).natAbs)
  have hb (i : I) (x : X) : |a i x| ≤ (C : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact Int.ofNat_le.mpr (hC ⟨(i,x),rfl⟩)
  let s : Finset Plane := insert 0 L.finite_supp.toFinset
  have hs : s.Nonempty := ⟨0,Finset.mem_insert_self ..⟩
  have hL : L.supp ⊆ s := by simp [s]
  apply sublinear_log (w := Flat.width s * Fintype.card I) C
  intro n
  let B := Finset.Icc (-((n:ℤ)*C)) (n*C : ℤ)
  have bc : Fintype.card ↥B = 2*n*C+1 := by
    rw [Fintype.card_coe,Int.card_Icc]
    rw [show 2*n*C+1 = n*C+n*C+1 by ring]
    omega
  have hx (x : Fin n → X) (i : I) : (∑ j, a i (x j)) ∈ B := by
    have hm := Finset.abs_sum_le_sum_abs (fun j => a i (x j)) Finset.univ
    have hm' : |∑ j, a i (x j)| ≤ (n:ℤ) * C := by
      refine hm.trans ?_
      simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => |a i (x j)|)
        (C:ℤ) (fun j _ => hb i (x j))
    exact Finset.mem_Icc.mpr (abs_le.mp hm')
  let key (x : Fin n → X) (i : I) : ↥B := ⟨_,hx x i⟩
  let good (b : I → ↥B) : Prop := (∑ i, (b i : ℤ)) = 0
  have hk (i : I) : (L.pow n).At (z i) (fun x => key x i) := by
    intro x y he
    apply Subtype.ext
    change (∑ j, a i (x j)) = ∑ j, a i (y j)
    exact Finset.sum_congr rfl (fun j _ => ha i _ _ (he j))
  have h := local_fibers P s hs (L.pow n) ((L.supp_pow n).trans hL)
    (tpow T n) z key hk good
  have eq : (fun x => if good (key x) then tpow T n x else 0) = tpow U n := by
    funext x
    change (if (∑ i, ∑ j, a i (x j)) = 0 then ∏ j, T (x j) else 0) =
      ∏ j, if (∑ i, a i (x j)) = 0 then T (x j) else 0
    rw [Finset.prod_ite_zero]
    by_cases he : (∏ j, T (x j)) = 0
    · simp [he]
    · rw [Finset.sum_comm]
      simp only [Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => hn (x j) (Finset.prod_ne_zero_iff.mp he j hj))]
      congr 1
  rw [eq,P.val_tpow,P.val_tpow,P.val_eq_real L hu,P.val_eq_real L ht,
    ← WithBot.coe_nsmul,← WithBot.coe_nsmul,← WithBot.coe_add,WithBot.coe_le_coe,
    nsmul_eq_mul,nsmul_eq_mul,Fintype.card_fun, bc, Nat.cast_pow, log_pow] at h
  push_cast at h
  linarith only [h]

end Singmaster.Price
end

end Src203

section Src204

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open scoped Classical
variable {K I X σ : Type} [Field K] [Fintype I] [Finite X] [Fintype σ]

def orderSq (q : σ →₀ ℕ) : ℤ := ∑ d, (q d : ℤ)^2

lemma dispersion (a : I → σ →₀ ℕ) (q : σ →₀ ℕ)
    (hs : ∑ i, a i = Fintype.card I • q) :
    - (Fintype.card I : ℤ) * orderSq q + ∑ i, orderSq (a i) =
      ∑ i, ∑ d, ((a i d : ℤ) - q d)^2 := by
  unfold orderSq
  rw [Finset.sum_comm, Finset.sum_comm (f := fun (i : I) d => ((a i d : ℤ) - q d)^2),
    Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  have hd : (∑ i, (a i d : ℤ)) = Fintype.card I * (q d : ℤ) := by
    have h := DFunLike.congr_fun hs d
    simp [Finsupp.smul_apply] at h
    exact_mod_cast h
  simp_rw [sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_mul,
    ← Finset.mul_sum,hd, Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

lemma dispersion_zero (a : I → σ →₀ ℕ) (q : σ →₀ ℕ) :
    (∑ i, ∑ d, ((a i d : ℤ) - q d)^2) = 0 ↔ ∀ i, a i = q := by
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  simp only [Finset.mem_univ,forall_true_left,Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ => sq_nonneg _),sq_eq_zero_iff,sub_eq_zero,Int.ofNat_inj]
  exact ⟨fun h i => Finsupp.ext (h i),fun h i d => DFunLike.congr_fun (h i) d⟩

theorem val_equal_orders (P : PlanePrice (trivAV K)) (L : Layout Plane X) (T : X → K)
    (M : Plane) (z : I → Plane) (q : X → σ →₀ ℕ) (a : I → X → σ →₀ ℕ)
    (hq : L.At M q) (ha : ∀ i, L.At (z i) (a i))
    (hs : ∀ x, T x ≠ 0 → ∑ i, a i x = Fintype.card I • q x) :
    P.val L (fun x => if ∀ i, a i x = q x then T x else 0) ≤ P.val L T := by
  let loc : Option I → Plane := fun j => j.elim M z
  let w (j : Option I) (x : X) : ℤ :=
    j.elim (- (Fintype.card I : ℤ) * orderSq (q x)) (fun i => orderSq (a i x))
  have hw : ∀ i, L.At (loc i) (w i) := by
    rintro (_|i) x y h
    · simp [w,hq x y h]
    · simp [w,ha i x y h]
  have he (x : X) (h : T x ≠ 0) :
      ∑ i, w i x = ∑ i, ∑ d, ((a i x d : ℤ) - q x d)^2 := by
    rw [Fintype.sum_option]
    exact dispersion (fun i => a i x) (q x) (hs x h)
  have hn (x : X) (h : T x ≠ 0) : 0 ≤ ∑ i, w i x := by
    rw [he x h]
    exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have eq : (fun x => if ∀ i, a i x = q x then T x else 0) =
      (fun x => if (∑ i, w i x) = 0 then T x else 0) := by
    funext x
    by_cases h : T x = 0
    · simp [h]
    · simp only [he x h,dispersion_zero (fun i => a i x) (q x)]
  rw [eq]
  exact val_zero_face P L T loc w hw hn

end Singmaster.Price
end

end Src204

section Src205

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real
open scoped Classical

variable {K α D E δ A X J : Type} [Field K] [Finite α] [Finite D] [Finite E]
  [Finite δ] [Finite A] [Finite X] [Nonempty α] [Nonempty D] [Nonempty δ]
  (P : PlanePrice (trivAV K))

lemma wire_dist (a b : Plane) (I : Type) [Finite I] [Nonempty I] :
    P.val (Layout.wire a b I) (wire I K) = ↑(dist a b * log (Nat.card I)) := by
  rw [P.val_wire, Flat.Cap.width_pair]

@[simp] lemma map_maskL {S S' : Type} (u : S → S') (A L M T : S) (α D E δ : Type) :
    (maskL A L M T α D E δ).map u = maskL (u A) (u L) (u M) (u T) α D E δ := by
  simp [maskL,Layout.map_prod,Layout.map_atom]

omit [Finite α] [Finite D] [Finite E] [Finite δ] [Nonempty α] [Nonempty D] [Nonempty δ] in
@[simp] lemma map_maskCarrier {R R' : Type} [CommRing R] [CommRing R']
    (u : R →+* R') (f : D → α) (g : E → δ) (B : Matrix E D R) (w : α × D × E × δ) :
    u (maskCarrier f g B w) = maskCarrier f g (B.map u) w := by
  simp only [maskCarrier, Matrix.map_apply]
  split <;> simp

def taggedL (U L M T : Plane) (R : Layout Plane X) (A α D E δ : Type) :=
  (Layout.atom M A).prod ((maskL U L M T α D E δ).prod R)

def coresL (L M T : Plane) (R : Layout Plane X) (A D E δ : Type) :=
  (Layout.atom M A).prod (((Layout.atom L D).prod
    ((Layout.atom M E).prod (Layout.atom T δ))).prod R)

omit [Finite X] in
lemma cores_supp {L M T : Plane} {R : Layout Plane X} {s : Finset Plane}
    (hL : L ∈ s) (hM : M ∈ s) (hT : T ∈ s) (hR : R.supp ⊆ s)
    (A D E δ : Type) : (coresL L M T R A D E δ).supp ⊆ s := by
  unfold coresL
  repeat' first
    | refine (Layout.supp_prod ..).trans (Set.union_subset ?_ ?_)
    | exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hL)
    | exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hM)
    | exact (Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hT)
    | exact hR

def center (g : E → δ) (B : A → Matrix E D K) (v : X → K) :
    A × (D × E × δ) × X → K :=
  fun (i,(x,y,b),r) => (if b = g y then B i y x else 0) * v r

lemma center_upper (L M T : Plane) {R : Layout Plane X}
    (g : E → δ) (B : A → Matrix E D K) {v : X → K} (hv : R.Pure v) :
    P.val (coresL L M T R A D E δ) (center g B v) ≤
      ↑(dist L M * log (Nat.card D) + dist M T * log (Nat.card δ)) := by
  rw [WithBot.coe_add,←wire_dist P,←wire_dist P,←P.val_tmul]
  let := Fintype.ofFinite D
  let F := coresL L M T R A D E δ
  have hr : (F.prod (Layout.atom M D)).Local R (fun u => u.1.2.2) :=
    fun _ _ _ h => h.1.2.2
  have hs : (F.prod (Layout.atom M D)).At M
      (fun u => B u.1.1 u.1.2.1.2.1 u.2) := by
    intro p q h
    exact congrArg₂ (fun i y => B i y p.2) (h.1.1 rfl) (h.1.2.1.2.1 rfl) |>.trans
      (congrArg _ (h.2 rfl))
  refine P.val_le_of_pull_contract (.atom M D)
    (fun ((_,(x,y,b),_),z) => ((x,z),g y,b))
    _ ?_ (hs.pure.mul (hv.pull hr)) (fun _ => trivAV_le_one _) ?_
  · rintro s p q ⟨⟨_,⟨hx,hy,hb⟩,_⟩,hz⟩
    exact ⟨⟨hx,hz⟩,(fun h => congrArg g (hy h)),hb⟩
  · rintro ⟨i,⟨x,y,b⟩,r⟩
    rw [Finset.sum_eq_single x]
    · by_cases h : b = g y
      · simp [tmul,center,wire,h]
      · simp [tmul,center,wire,h,Ne.symm h]
    · intro y _ h
      simp [wire,tmul,Ne.symm h]
    · simp

omit [Nonempty α] in

theorem reattach {S : Type} {F : Layout S X} {U L : S} (f : X → α)
    (hf : F.At L f) (Z : X → K) :
    (F.prod (Layout.wire U L α)).Res (tmul Z (wire α K))
      ((Layout.atom U α).prod F) (fun (a,x) => if a = f x then Z x else 0) := by
  have hg : ((Layout.atom U α).prod F).Local (F.prod (Layout.wire U L α))
      (fun (a,x) => (x,a,f x)) := by
    intro s p q h
    exact ⟨h.2,h.1,fun hs => hf p.2 q.2 (hs ▸ h.2)⟩
  have h := Layout.res_pull (tmul Z (wire α K)) hg
  convert h using 1
  funext ⟨a,x⟩
  simp [tmul,wire]

lemma nodes_upper [Fintype J] (U L M T : Plane) {R : Layout Plane X}
    {s : Finset Plane} (hL : L ∈ s) (hM : M ∈ s) (hT : T ∈ s) (hR : R.supp ⊆ s)
    (f : D → α) (g : E → δ) (B : J → A → Matrix E D K)
    (v : J → X → K) (hv : ∀ j, R.Pure (v j)) :
    P.val (taggedL U L M T R A α D E δ)
      (fun (i,w,r) => ∑ j, maskCarrier f g (B j i) w * v j r) ≤
    ↑(dist U L * log (Nat.card α) + dist L M * log (Nat.card D) +
      dist M T * log (Nat.card δ) + Flat.width s * log (Fintype.card J)) := by
  let Z := ∑ j, center g (B j) (v j)
  have hZ := P.val_sum_le (s := s) ⟨L,hL⟩ (cores_supp hL hM hT hR A D E δ)
    (fun j => center_upper P L M T g (B j) (hv j))
  let F := coresL L M T R A D E δ
  have hf : F.At L (fun x => f x.2.1.1) := by
    intro x y h
    exact congrArg f (h.2.1.1 rfl)
  let h := P.val_le_of_res (reattach (U := U) _ hf Z)
  rw [P.val_tmul, wire_dist] at h
  have hh := h.trans (add_le_add_left hZ _)
  rw [←WithBot.coe_add,←WithBot.coe_add] at hh
  rw [show dist U L * log (Nat.card α) + dist L M * log (Nat.card D) +
      dist M T * log (Nat.card δ) + Flat.width s * log (Fintype.card J) =
    (dist L M * log (Nat.card D) + dist M T * log (Nat.card δ) +
      Flat.width s * log (Fintype.card J)) + dist U L * log (Nat.card α) by ring]
  refine le_trans ?_ hh
  refine P.val_le_of_pull (f := fun (i,(a,x,y,b),r) => (a,i,(x,y,b),r)) ?_ ?_
  · rintro _ _ _ ⟨hi,⟨ha,hx,hy,hb⟩,hr⟩
    exact ⟨ha,hi,⟨hx,hy,hb⟩,hr⟩
  · rintro ⟨i,⟨a,x,y,b⟩,r⟩
    by_cases h : a = f x <;> simp [h,maskCarrier,Z,Finset.sum_apply,center]

theorem cheapU [Fintype J] {l G t : ℝ} (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t)
    {R : Layout Plane X} (hR : R.supp ⊆ ↑(rect l G t)) (f : D → α) (g : E → δ)
    (B : A → Matrix E D K) (Q : A → X → K)
    (c : A → J → K) (v : J → X → K) (hv : ∀ j, R.Pure (v j))
    (he : ∀ i r, Q i r = ∑ j, c i j * v j r)
    {d n : ℝ} (hd : log (Fintype.card J) ≤ d + n) :
    P.val ((Layout.atom (coords l G t .M) A).prod ((carry l G t α D E δ).prod R))
      (fun (i,w,r) => maskCarrier f g (B i) w * Q i r) ≤
    ↑(costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) +
      (l + G + t) * d + (l + G + t) * n) := by
  have hn := nodes_upper P (coords l G t .A) (coords l G t .L)
    (coords l G t .M) (coords l G t .T) (by simp [coords,rect]) (by simp [coords,rect])
    (by simp [coords,rect]) hR f g (fun j i => c i j • B i) v hv
  have eq : (fun (i,w,r) => ∑ j, maskCarrier f g (c i j • B i) w * v j r) =
      (fun (i,w,r) => maskCarrier f g (B i) w * Q i r) := by
    funext ⟨i,w,r⟩
    dsimp only
    rw [he,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [maskCarrier,Matrix.smul_apply,smul_eq_mul]
    split <;> ring
  rw [eq,dist_AL,dist_LM hl,dist_MT,width_rect hl hG ht] at hn
  refine hn.trans (WithBot.coe_le_coe.mpr ?_)
  unfold costAt
  linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ l + G + t)]

end Singmaster.Price
end

end Src205

section Src206

noncomputable section
namespace Singmaster.Price

open MvPolynomial

variable {σ R : Type*} [CommRing R] {J q n : ℕ}

def shiftWeight (δ : σ → R) (h i : σ →₀ ℕ) : R :=
  i.choose h * (i - h).prod (fun j k => δ j ^ k)

theorem shift_exact (a z : σ → R) (h : σ →₀ ℕ) (F : MvPolynomial σ R) :
    (translate a F).coeff h =
      ∑ i ∈ (translate z F).support, (translate z F).coeff i * shiftWeight (a-z) h i := by
  classical
  conv_lhs => rw [← sub_add_cancel a z, ← translate_translate, as_sum (translate z F),
    map_sum, coeff_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [coeff_translate_monomial, shiftWeight]
  ring

theorem shift_mod (I : Ideal R) {a z : σ → R} (hz : ∀ i, a i - z i ∈ I^q)
    (h : σ →₀ ℕ) (hn : n ≤ q * (J+1-h.degree))
    (S : Finset (σ →₀ ℕ)) (hS : ∀ i : σ →₀ ℕ, i.degree ≤ J → i ∈ S)
    (F : MvPolynomial σ R) :
    (translate a F).coeff h -
      ∑ i ∈ S, (translate z F).coeff i * shiftWeight (a-z) h i ∈ I^n := by
  classical
  let P := translate z F
  let Q := ∑ i ∈ S, monomial i (P.coeff i)
  have hQ (i : σ →₀ ℕ) : (P - Q).coeff i ∈ (I^q) ^ (J+1-i.degree) := by
    by_cases h : i.degree ≤ J
    · simp [Q, coeff_monomial_apply, hS _ h]
    · simp [show J+1-i.degree = 0 by omega]
  have hjet := Graph.coeff_translate_mem_pow (I^q) (a-z) hz (J+1) (P - Q) hQ h
  have hcoef : (translate (a-z) Q).coeff h =
      ∑ i ∈ S, P.coeff i * shiftWeight (a-z) h i := by
    unfold Q
    rw [map_sum, coeff_sum_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff_translate_monomial, shiftWeight]
    ring
  rw [map_sub, coeff_sub_apply, hcoef, ← pow_mul, show translate (a-z) P = translate a F by
    rw [show P = translate z F from rfl, translate_translate, sub_add_cancel]] at hjet
  exact Ideal.pow_le_pow_right hn hjet

variable {A B X : Type*}

def rowCoeff [DecidableEq A] (S : Finset (σ →₀ ℕ)) (z : A → σ → R)
    (a : B → σ → R) (r : B → A) (c : B → R) (b : B) (h : σ →₀ ℕ)
    (i : A × ↥S) : R :=
  if i.1 = r b then c b * shiftWeight (a b - z (r b)) h i.2 else 0

theorem weighted_mod [Fintype A] [DecidableEq A]
    (I : Ideal R) (S : Finset (σ →₀ ℕ)) (hS : ∀ i : σ →₀ ℕ, i.degree ≤ J → i ∈ S)
    (z : A → σ → R) (a : B → σ → R) (r : B → A) (c : B → R)
    (b : B) (h : σ →₀ ℕ) (hn : n ≤ q * (J+1-h.degree))
    (hz : ∀ j, a b j - z (r b) j ∈ I^q)
    (U : A → R) (V : R) (hV : V - U (r b) * c b ∈ I^n)
    (F : MvPolynomial σ R) :
    V * (translate (a b) F).coeff h - ∑ i : A × ↥S,
      (U i.1 * (translate (z i.1) F).coeff i.2.val) * rowCoeff S z a r c b h i ∈ I^n := by
  have ht := shift_mod I hz h hn S hS F
  have h1 := Ideal.mul_mem_right ((translate (a b) F).coeff h) _ hV
  have h2 := Ideal.mul_mem_left (I^n) (U (r b) * c b) ht
  have e : (∑ i : A × ↥S, (U i.1 * (translate (z i.1) F).coeff i.2.val) *
      rowCoeff S z a r c b h i) = U (r b) * c b *
      ∑ i ∈ S, (translate (z (r b)) F).coeff i * shiftWeight (a b-z (r b)) h i := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (r b)]
    · rw [← Finset.sum_coe_sort S, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [rowCoeff, ↓reduceIte]
      ring
    · intro j _ hj
      simp [rowCoeff,hj]
    · simp
  rw [e]
  convert (I^n).add_mem h1 h2 using 1
  ring

theorem matching_scalar {D E ι : Type*} [Fintype ι] (I : Ideal R)
    {U V : ι → Matrix E D R} {m : ι → R ⧸ I}
    (hm : ∀ j, IsUnit (m j))
    (hUV : ∀ j, (U j).map (Ideal.Quotient.mk I) =
      m j • ((V j).map (Ideal.Quotient.mk I))) :
    ∃ c : R, ∀ (x : ι → D) (y : ι → E) (η : R),
      (η * ∏ j, V j (y j) (x j)) - (η * ∏ j, U j (y j) (x j)) * c ∈ I := by
  choose μ hμ using fun j => (hm j).exists_right_inv
  obtain ⟨c,hc⟩ := Ideal.Quotient.mk_surjective (I := I) (∏ j, μ j)
  refine ⟨c, fun x y η => Ideal.Quotient.eq.mp ?_⟩
  rw [map_mul, map_prod, map_mul, map_mul, map_prod, hc, mul_assoc,
    ← Finset.prod_mul_distrib]
  apply congrArg
  apply Finset.prod_congr rfl
  intro j _
  have hj := congrArg (fun A => A (y j) (x j)) (hUV j)
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at hj
  rw [hj, mul_right_comm, hμ, one_mul]

end Singmaster.Price
end

end Src206

section Src207

noncomputable section
namespace Singmaster.Price
open MvPolynomial
open scoped Classical

variable {K σ : Type} [Field K] [Infinite K]

def evalMono (S : Finset (σ →₀ ℕ)) (z : σ → K) (i : S) : K :=
  eval z (monomial i.val 1)

private lemma evalMono_span (S : Finset (σ →₀ ℕ)) (u : S → K) :
    u ∈ Submodule.span K (Set.range (evalMono (K := K) S)) := by
  by_contra hu
  obtain ⟨φ,hφ,hker⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  have hlin (w : S → K) : φ w = ∑ i : S, φ (Pi.single i 1) * w i := by
    have hw : w = ∑ i : S, w i • Pi.single i (1 : K) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [hw,map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [map_smul,smul_eq_mul,mul_comm])
  let P : MvPolynomial σ K := ∑ i : S, monomial i.val (φ (Pi.single i 1))
  have hP : P = 0 := by
    apply MvPolynomial.funext
    intro z
    have h : φ (evalMono S z) = 0 := by
      rw [← Submodule.mem_bot K,←hker]
      exact Submodule.mem_map.mpr ⟨_,Submodule.subset_span ⟨z,rfl⟩,rfl⟩
    rw [hlin] at h
    simpa [P,evalMono,eval_monomial] using h
  have hp (i : S) : φ (Pi.single i 1) = 0 := by
    have he := congrArg (coeff i.val) hP
    simp [P,coeff_sum_apply,coeff_monomial_apply] at he
    exact he
  exact hφ (by rw [hlin]; simp [hp])

theorem interpolation (K : Type) [Field K] [Infinite K] (S : Finset (σ →₀ ℕ)) :
    ∃ (J : Type) (_ : Fintype J) (node : J → σ → K)
      (c : (σ → K) → (σ →₀ ℕ) → J → K), Fintype.card J ≤ S.card ∧
      ∀ z h (P : MvPolynomial σ K), P.support ⊆ S →
       (translate z P).coeff h = ∑ j, c z h j * eval (node j) P := by
  obtain ⟨J,node,_,hspan,hli⟩ := exists_linearIndependent' K (evalMono (K := K) S)
  have := hli.finite
  let := Fintype.ofFinite J
  have hcard : Fintype.card J ≤ S.card := by
    simpa [Module.finrank_fintype_fun_eq_card] using hli.fintype_card_le_finrank
  have hall (z : σ → K) (h : σ →₀ ℕ) :
      ∃ c : J → K, ∀ i : S, (translate z (monomial i.val 1)).coeff h =
        ∑ j, c j * eval (node j) (monomial i.val 1) := by
    let f := fun i : S => (translate z (monomial i.val 1)).coeff h
    obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan.symm ▸ evalMono_span S f)
    exact ⟨c,fun i => by simpa [evalMono,f,Finset.sum_apply] using congrFun hc.symm i⟩
  choose c hc using hall
  refine ⟨J,inferInstance,node,c,hcard,?_⟩
  intro z h P hP
  have he : P = ∑ i : S, monomial i.val (P.coeff i.val) := by
    rw [Finset.sum_coe_sort S (fun i => monomial i (P.coeff i))]
    exact P.as_sum.trans (Finset.sum_subset hP (fun i _ hi =>
      by simp [notMem_support_iff.mp hi]))
  rw [he,map_sum,coeff_sum_apply]
  simp_rw [map_sum,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun j (i : S) => c z h j *
    eval (node j) (monomial i.val (P.coeff i.val)))]
  apply Finset.sum_congr rfl
  intro i _
  have he' : monomial i.val (P.coeff i.val) =
      C (P.coeff i.val) * (monomial i.val 1 : MvPolynomial σ K) := by
    rw [C_mul_monomial,mul_one]
  simp_rw [he',map_mul,translate_C,coeff_C_mul_apply,hc z h i,eval_C,Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

end Singmaster.Price
end

end Src207

section Src208

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Finite Y] {H : ColdPrice K}
open Real

variable {L : Layout Plane X} {M : Layout Plane Y} {s : Finset Plane}
  {U : X → K} {T V : Y → K} {a t d ε : ℝ} {v : FinPlace K}

lemma sample_transfer (P : H.Sample (RingHom.id K) t v)
    (ht : 0 < t) (ha : 0 ≤ a)
    (hs : s.Nonempty) (hM : M.supp ⊆ s) (hw : 0 < Flat.width s)
    (he : Flat.width s * exp (-(t * a - d) / Flat.width s) ≤ ε)
    (hi : ∀ x, IsIntegral ℤ (T x)) (hn : T ≠ 0)
    (hV : L.Res U M V) (hE : M.Res T M (T - V))
    (herr : ∀ x, v.abv (T x - V x) ≤ exp (-a))
    (hu : H.val L U ≤ ↑(H.real M T - d)) :
    P.price.real M T - H.real M T ≤ ε - d := by
  have hv (x : Y) : P.av (V x) ≤ 1 := by
    have h := v.isNonarchimedean (T x) (-(T x - V x))
    rw [← sub_eq_add_neg, sub_sub_cancel, map_neg_eq_map] at h
    have h1 : v.abv (V x) ≤ 1 := h.trans (max_le (v.abv_le_one ⟨T x, hi x⟩)
      ((herr x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr ha))))
    rw [av_eq]
    exact Real.rpow_le_one (by positivity) h1 ht.le
  have hV' := (P.upper M hv).trans ((H.val_le_of_res hV).trans hu)
  have hE' := (sample_bound P ht M (T := T - V) herr).trans
    (add_le_add (H.val_le_of_res hE) le_rfl)
  rw [H.val_eq_real _ hn, ← WithBot.coe_add, show H.real M T + t * -a =
    H.real M T - d - (t * a - d) by ring] at hE'
  have h := val_add_small P.price hs hM hw hV' hE' he
  rw [add_sub_cancel, P.price.val_eq_real _ hn, WithBot.coe_le_coe] at h
  linarith

theorem Coherent.transfer (hH : Coherent H) {S : Finset Nat.Primes}
    (ht : 0 < t) (ha : 0 ≤ a)
    (hs : s.Nonempty) (hM : M.supp ⊆ s) (hw : 0 < Flat.width s)
    (he : Flat.width s * exp (-(t * a - d) / Flat.width s) ≤ ε)
    (hgap : t * Price.arch T < S.card * (d - ε))
    (hi : ∀ x, IsIntegral ℤ (T x)) (hn : T ≠ 0)
    (hm : ∀ v : FinPlace K, v.resPrime ∈ S → ∃ V : Y → K,
      L.Res U M V ∧ M.Res T M (T - V) ∧ ∀ x, v.abv (T x - V x) ≤ exp (-a)) :
    U ≠ 0 ∧ H.real M T - H.real L U < d := by
  have hlt : ↑(H.real M T - d) < H.val L U := by
    by_contra! hu
    obtain ⟨P, hP⟩ := hH.product M hn hi (above K S) ht
    change 0 ≤ ∑ v : ↥(above K S), v.val.place.weight *
      ((P v).price.real M T - H.real M T) + t * Price.arch T at hP
    have hb : ∑ v : ↥(above K S), v.val.place.weight *
        ((P v).price.real M T - H.real M T) ≤ S.card * (ε - d) := by
      rw [← sum_weight_above K S, ← Finset.sum_coe_sort (above K S), Finset.sum_mul]
      refine Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ v.val.place.weight_pos.le
      obtain ⟨V,hV,hE,herr⟩ := hm v.val (mem_above.mp v.property)
      exact sample_transfer (P v) ht ha hs hM hw he hi hn hV hE herr hu
    linarith only [hP,hb,hgap]
  have hnU : U ≠ 0 := by
    rintro rfl
    rw [H.val_zero] at hlt
    exact (not_lt_of_ge bot_le) hlt
  rw [H.val_eq_real _ hnU, WithBot.coe_lt_coe] at hlt
  exact ⟨hnU, by linarith⟩

theorem Coherent.cheap_extra (hH : Coherent H) {S : Finset Nat.Primes} {m : ℝ}
    (hm : 1 ≤ m) (ha : 0 < a)
    (hs : s.Nonempty) (hM : M.supp ⊆ s) (hw : 0 < Flat.width s)
    (hgap : 2 * m^2 * (2 * Flat.width s ^ 2 + 1) * Price.arch T < a * S.card)
    (hi : ∀ x, IsIntegral ℤ (T x)) (hn : T ≠ 0)
    (hr : ∀ v : FinPlace K, v.resPrime ∈ S → ∃ V : Y → K,
      L.Res U M V ∧ M.Res T M (T - V) ∧ ∀ x, v.abv (T x - V x) ≤ exp (-a)) :
    U ≠ 0 ∧ m * (H.real M T - H.real L U) < 1 := by
  have hp : 0 < m := zero_lt_one.trans_le hm
  let w := Flat.width s
  let t := m * (2 * w ^ 2 + 1) / a
  have ht : 0 < t := by unfold t; positivity
  have h1 : 2 * m * w ^ 2 ≤ t * a - 1 / m := by
    unfold t
    rw [div_mul_cancel₀ _ ha.ne']
    linarith only [hm, one_div_le_one_div_of_le zero_lt_one hm]
  have hd : 0 < t * a - 1 / m := lt_of_lt_of_le (by unfold w; positivity) h1
  have he : w * exp (-(t * a - 1 / m) / w) ≤ 1 / (2 * m) := by
    apply exp_tail_le hw hd le_rfl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 (by positivity))
    change w^2 ≤ _
    exact le_of_eq (by field_simp)
  have hgap' : t * Price.arch T < S.card * (1 / m - 1 / (2 * m)) := by
    unfold t w
    field_simp
    linarith only [hgap]
  obtain ⟨hu,h⟩ := hH.transfer ht ha.le hs hM hw he hgap' hi hn hr
  exact ⟨hu,(lt_div_iff₀' hp).mp h⟩

lemma local_gap {w B X₀ Λ m R : ℝ}
    (hB : 0 < B) (hX : 0 ≤ X₀)
    (hwide : 80 * (2 * w^2 + 1) < exp (290 * X₀))
    (hm : 0 ≤ m) (hm' : m ≤ exp (100 * X₀) + 1)
    (hr : exp (900 * X₀) ≤ R) (hΛ : Λ ≤ 5 * B) :
    2 * m^2 * (2 * w^2 + 1) * Λ < exp (-410 * X₀) * B / 2 * R := by
  have h : m ≤ 2 * exp (100 * X₀) := by
    linarith only [hm', one_le_exp_iff.mpr (show 0 ≤ 100 * X₀ by positivity)]
  calc
    _ ≤ 2 * m^2 * (2 * w^2 + 1) * (5 * B) :=
      mul_le_mul_of_nonneg_left hΛ (by positivity)
    _ ≤ 2 * (2 * exp (100 * X₀)) ^ 2 * (2 * w^2 + 1) * (5 * B) := by gcongr
    _ = 80 * (2 * w^2 + 1) * (exp (100 * X₀)^2 * B / 2) := by ring
    _ < exp (290 * X₀) * (exp (100 * X₀)^2 * B / 2) :=
      mul_lt_mul_of_pos_right hwide (by positivity)
    _ = exp (-410 * X₀) * B / 2 * exp (900 * X₀) := by
      rw [← mul_div_assoc, ← mul_assoc, sq, ← exp_add, ← exp_add,
        div_mul_eq_mul_div, mul_right_comm (exp _) B _, ← exp_add]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

end Singmaster.Price
end

end Src208

section Src209

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

abbrev Tag (A B : Type) := Option (A ⊕ B)

variable {K X A B : Type} [Field K] {L : Layout Plane X} {M : Plane}

def stackL (L : Layout Plane X) (M : Plane) (A B : Type) : Layout Plane (Tag A B × X) :=
  (Layout.atom M _).prod L

def stack {R : Type} [Zero R] (u : A → X → R) (c : B → X → R) : Tag A B × X → R
  | (none, _) => 0
  | (some (.inl i), x) => u i x
  | (some (.inr j), x) => c j x

section
variable {R R' : Type} [CommRing R] [CommRing R']

@[simp] lemma stack_map (f : R →+* R') (u : A → X → R) (c : B → X → R) :
    f ∘ stack u c = stack (fun a => f ∘ u a) (fun b => f ∘ c b) := by
  funext ⟨i,x⟩
  rcases i with _|(_|_) <;> simp [stack]

lemma stack_sub (u u' : A → X → R) (c c' : B → X → R) :
    stack u c - stack u' c' = stack (u - u') (c - c') := by
  funext ⟨i,x⟩
  rcases i with _|(_|_) <;> simp [stack]

lemma stack_ne_zero (u : A → X → R) {c : B → X → R} (hc : c ≠ 0) : stack u c ≠ 0 := by
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hc
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hj
  exact Function.ne_iff.mpr ⟨(some (.inr j),x),hx⟩

end

theorem stackL_supp {s : Set Plane} (A B : Type) (hL : L.supp ⊆ s) (hm : M ∈ s) :
    (stackL L M A B).supp ⊆ s :=
  (Layout.supp_prod ..).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hm)) hL)

variable [Finite X] [Fintype A] [Finite B]
  {u : A → X → K} {d c e : B → X → K}

theorem marked_stack_diff (H : ColdPrice K) (m : ℕ)
    (h : c = e ∨ c - e = d) :
    H.val (wave (stackL L M A B) M m)
        (markedTensor m (stack u (0 : B → X → K)) (stack (0 : A → X → K) c -
          stack (0 : A → X → K) e)) ≤
      ↑((m : ℝ) * H.real (stackL L M A B) (stack u d)) := by
  classical
  let choose (b : Bool) (tag : Tag A B) : Tag A B :=
    match tag with
    | none => none
    | some (.inl a) => if b then none else some (.inl a)
    | some (.inr j) => if b ∧ c ≠ e then some (.inr j) else none
  refine markedTensor_price_le _ _ _ _ _ _ _ (fun (b,t,x) => (choose b t,x)) ?_ ?_ ?_
  · rintro s ⟨b,t,x⟩ ⟨b',t',x'⟩ ⟨hb,ht,hx⟩
    exact ⟨fun eq => congrArg₂ choose (hb eq) (ht eq), hx⟩
  · rintro ⟨t,x⟩
    rcases t with _|(_|_) <;> simp [stack,choose]
  · rintro ⟨t,x⟩
    rcases t with _|(_|_) <;> simp [stack,choose]
    by_cases he : c = e
    · simp [he]
    rw [ite_eq_right he]
    rw [← h.resolve_left he]
    rfl

def rows (u : A → X → K) (g : B → X → A → K) (b : B) (x : X) : K :=
  ∑ a, u a x * g b x a

theorem stack_res {g : B → X → A → K}
    (hg : ∀ b a, L.At M (fun x => g b x a)) :
    (stackL L M A B).Res (stack u d) (stackL L M A B) (stack u (d + rows u g)) := by
  classical
  let f (z : (Tag A B × X) × Option A) : Tag A B × X :=
    match z.2 with
    | none => z.1
    | some a => (some (.inl a),z.1.2)
  let k (z : (Tag A B × X) × Option A) : K :=
    match z.2, z.1.1 with
    | none, _ => 1
    | some a, some (.inr b) => g b z.1.2 a
    | _, _ => 0
  let N := Layout.atom M (Option A)
  have hf : ((stackL L M A B).prod N).Local (stackL L M A B) f := by
    rintro s ⟨⟨t,x⟩,a⟩ ⟨⟨t',x'⟩,a'⟩ ⟨⟨ht,hx⟩,ha⟩
    constructor
    · intro eq
      obtain rfl : t = t' := ht eq
      obtain rfl : a = a' := ha eq
      cases a <;> rfl
    · cases a <;> cases a' <;> exact hx
  have hk : ((stackL L M A B).prod N).At M k := by
    rintro ⟨⟨t,x⟩,a⟩ ⟨⟨t',x'⟩,a'⟩ ⟨⟨ht,hx⟩,ha⟩
    obtain rfl : t = t' := ht rfl
    obtain rfl : a = a' := ha rfl
    cases a with
    | none => rfl
    | some a =>
      rcases t with _|(_|b)
      · rfl
      · rfl
      · exact hg b a x x' hx
  convert Layout.res_pull_contract (stack u d) hf hk.pure using 1
  funext ⟨t,x⟩
  rw [Fintype.sum_option]
  rcases t with _|(_|b) <;> simp [stack,k,f,rows]

lemma stack_true :
    (stackL L M A B).Res (stack u d) (stackL L M A B) (stack 0 d) := by
  let f (z : Tag A B × X) : Tag A B × X :=
    match z.1 with
    | some (.inr _) => z
    | _ => (none,z.2)
  have hf : (stackL L M A B).Local (stackL L M A B) f := by
    rintro s ⟨t,x⟩ ⟨t',x'⟩ ⟨ht,hx⟩
    constructor
    · intro eq
      obtain rfl : t = t' := ht eq
      rcases t with _|(_|_) <;> rfl
    · rcases t with _|(_|_) <;> rcases t' with _|(_|_) <;> exact hx
  convert Layout.res_pull (stack u d) hf using 1
  funext ⟨t,x⟩
  rcases t with _|(_|_) <;> rfl

lemma stack_residual {g : B → X → A → K}
    (hg : ∀ b a, L.At M (fun x => g b x a)) :
    (stackL L M A B).Res (stack u d) (stackL L M A B)
      (stack u d - stack u (rows u g)) := by
  have hn : ∀ b a, L.At M (fun x => (-g) b x a) :=
    fun b a x y h => congrArg Neg.neg (hg b a x y h)
  have hh : rows u (-g) = -rows u g := by
    funext b x
    simp [rows,Finset.sum_neg_distrib]
  rw [stack_sub, sub_self, sub_eq_add_neg d, ← hh]
  exact (stack_res hn).trans stack_true

omit [Finite X] [Finite B] [Fintype A] in
theorem stack_bound {v : AbsoluteValue K ℝ} {a : ℝ} {x : Tag A B × X}
    (hu : ∀ i x, v (u i x) ≤ Real.exp a) (hd : ∀ j x, v (d j x) ≤ Real.exp a) :
    v (stack u d x) ≤ Real.exp a := by
  rcases x with ⟨_|(i|j),x⟩
  · simpa [stack] using (Real.exp_pos a).le
  · exact hu i x
  · exact hd j x

variable [NumberField K] {H : ColdPrice K}

theorem Coherent.cheap_stack (hH : Coherent H) {S : Finset Nat.Primes}
    {s : Finset Plane} {m a : ℝ}
    (hm : 1 ≤ m) (ha : 0 < a)
    (hL : L.supp ⊆ s) (hM : M ∈ s) (hw : 0 < Flat.width s)
    (hgap : 2 * m^2 * (2 * Flat.width s ^ 2 + 1) * Price.arch (stack u d) < a * S.card)
    (hi : ∀ x, IsIntegral ℤ (stack u d x)) (hn : d ≠ 0)
    (hr : ∀ v : FinPlace K, v.resPrime ∈ S → ∃ g : B → X → A → K,
      (∀ b a, L.At M (fun x => g b x a)) ∧
      ∀ b x, v.abv (d b x - rows u g b x) ≤ Real.exp (-a)) :
    stack u (0 : B → X → K) ≠ 0 ∧
    m * (H.real (stackL L M A B) (stack u d) -
      H.real (stackL L M A B) (stack u 0)) < 1 := by
  refine hH.cheap_extra hm ha ⟨M,hM⟩ (stackL_supp A B hL hM) hw hgap hi
    (stack_ne_zero u hn) ?_
  intro v hv
  obtain ⟨g,hg,he⟩ := hr v hv
  refine ⟨stack u (rows u g), ?_, stack_residual hg, ?_⟩
  · simpa only [zero_add] using
      (stack_res (d := (0 : B → X → K)) (u := u) hg)
  · rintro ⟨_|(i|j),x⟩
    · simpa [stack] using (Real.exp_pos (-a)).le
    · simpa [stack] using (Real.exp_pos (-a)).le
    · exact he j x

omit [Finite X] [Finite B] in

lemma rows_error_of_mem {u : A → X → 𝓞 K} {d : B → X → 𝓞 K}
    {g : B → X → A → 𝓞 K}
    {v : FinPlace K} {n : ℕ} {a : ℝ} (b : B) (x : X)
    (hm : d b x - ∑ i, u i x * g b x i ∈ (v.asIdeal ^ v.e)^n)
    (hn : a ≤ n * Real.log v.resPrime.val) :
    v.abv ((d b x : K) -
      rows (fun i z => (u i z : K)) (fun j z i => (g j z i : K)) b x) ≤ Real.exp (-a) := by
  have h := (mem_ramified_sub_iff v rfl _ _ n).mp hm
  refine le_trans ?_ (Real.exp_le_exp.mpr (neg_le_neg hn))
  simpa [rows] using h

end Singmaster.Price
end

end Src209
