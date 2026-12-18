import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer005
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer007
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer012
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part002Coords
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part027Expand
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part042JetInverse
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part100Reduction
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.LinearAlgebra.Matrix.Nondegenerate
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src126

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial
open scoped BigOperators

variable {σ τ K : Type*} [CommRing K] {p s : ℕ}

private theorem real_weight_sum {η : Type*} [Fintype η] [DecidableEq η]
    (w : η → ℝ) (a : η →₀ ℕ) :
    Finsupp.weight w a = ∑ j, (a j:ℝ)*w j := by
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp only [nsmul_eq_mul]

section Rate
variable [Fintype σ] [DecidableEq σ]

private theorem weight_axis_eq_sum (p : ℕ) (i : σ) (a : σ × Fin s →₀ ℕ) :
    Finsupp.weight (wAxis p i) a = ∑ j, (a (i,j):ℝ)*wt p (i,j) := by
  rw [real_weight_sum, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp [wAxis,scaledWt]
  · intro x _ hxi
    simp [wAxis,scaledWt,hxi]
  · simp

theorem weight_scaledWt_eq_sum_axes (p : ℕ) (w : σ → ℝ) (a : σ × Fin s →₀ ℕ) :
    Finsupp.weight (scaledWt p w) a =
      ∑ i, w i * Finsupp.weight (wAxis p i) a := by
  rw [real_weight_sum,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [weight_axis_eq_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold scaledWt
  ring

theorem WBox.deg_scaledWt_of_rates {m : σ → ℕ} {d : ℝ} {f : WP σ s K}
    (hf : WBox p m d f) (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i) :
    Deg (scaledWt p w) (d * ∑ i, w i*(m i:ℝ)) f := by
  intro a ha
  rw [weight_scaledWt_eq_sum_axes, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ w i * (d*m i) := mul_le_mul_of_nonneg_left (hf.axis i a ha) (hw i)
    _ = _ := by ring

theorem WBox.deg_waeval_scaledWt_of_rates {m : σ → ℕ} {d : ℝ} {f : WP σ s K}
    (hf : WBox p m d f) (w : σ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (v : τ → ℝ) (H : σ → W p s (WP τ s K))
    (hH : ∀ i, WDeg (scaledWt p v) (w i) (H i)) :
    Deg (scaledWt p v) (d * ∑ i, w i*(m i:ℝ)) (waeval H f) :=
  (hf.deg_scaledWt_of_rates w hw).waeval_scaled hH

end Rate

theorem deg_energy_waeval_of_wEnergy {d : ℝ} {f : WP σ s K}
    (hf : Deg (energy p) d f) (H : σ → W p s (WP τ s K))
    (hH : ∀ i, WEnergy (energy p) (H i)) :
    Deg (energy p) d (waeval H f) :=
  hf.waeval_energy hH

theorem WBox.deg_energy_waeval [DecidableEq σ] {m : σ → ℕ} {d : ℝ}
    {f : WP σ s K} (hf : WBox p m d f) (H : σ → W p s (WP τ s K))
    (hH : ∀ i, WEnergy (energy p) (H i)) :
    Deg (energy p) d (waeval H f) :=
  deg_energy_waeval_of_wEnergy hf.en H hH

theorem wDigits_base_pow [Fact p.Prime] [NeZero s] [CharP K p] {k : ℕ}
    (θ : σ) (d : Fin k → σ) (D : ℕ) :
    W.base (wDigits K p s θ d)^(D*p^(s-1)) =
      aeval (Split.basePow (K := K) p s) ((digitPoly K θ d)^D) := by
  rw [Nat.mul_comm D, pow_mul, map_pow]
  congr 1
  simp only [wDigits,digitPoly,map_sum,map_mul,map_pow,base_wx,aeval_X,Split.basePow]
  rw [sum_pow_char_pow]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow]
  congr 1
  rw [← pow_mul, ← pow_mul, mul_comm i.val]

end Singmaster
end

end Src126

section Src127

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

variable {K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
variable {σ τ : Type*}

def WJetAdmissible (ζ : τ → W p s K) (H : W p s (WP τ s K)) : Prop :=
  WLow (wt p) 1 (W.map (shift ζ) H - W.map C (W.map (waeval ζ) H))

namespace WJetAdmissible

variable {ζ : τ → W p s K} {H G : W p s (WP τ s K)}

theorem expandW (ζ : τ → W p s K) (F : MvPolynomial τ (W p s K)) :
    WJetAdmissible ζ (Witt.expandW F) := by
  unfold WJetAdmissible
  rw [map_waeval_expandW_self]
  exact WLow.expandW_shift_sub F ζ

theorem wx (ζ : τ → W p s K) (i : τ) : WJetAdmissible ζ (Witt.wx i) := by
  simpa only [expandW_X] using expandW ζ (X i)

theorem const (ζ : τ → W p s K) (a : W p s K) : WJetAdmissible ζ (W.map C a) := by
  simpa only [expandW_C] using expandW ζ (C a)

theorem zero (ζ : τ → W p s K) : WJetAdmissible ζ 0 := by
  unfold WJetAdmissible
  simp only [map_zero,sub_self]
  exact WLow.zero

theorem one (ζ : τ → W p s K) : WJetAdmissible ζ 1 := by
  unfold WJetAdmissible
  simp only [map_one,sub_self]
  exact WLow.zero

theorem add (hH : WJetAdmissible ζ H) (hG : WJetAdmissible ζ G) :
    WJetAdmissible ζ (H+G) := by
  unfold WJetAdmissible at *
  simp only [map_add,add_sub_add_comm]
  exact hH.add hG

theorem mul (hH : WJetAdmissible ζ H) (hG : WJetAdmissible ζ G) :
    WJetAdmissible ζ (H*G) := by
  unfold WJetAdmissible at *
  simp only [map_mul]
  let H' := W.map (shift ζ) H
  let G' := W.map (shift ζ) G
  let H₀ : W p s (WP τ s K) := W.map C (W.map (waeval ζ) H)
  let G₀ : W p s (WP τ s K) := W.map C (W.map (waeval ζ) G)
  change WLow (wt p) 1 (H'*G' - H₀*G₀)
  rw [show H'*G' - H₀*G₀ = (H'-H₀)*G' + H₀*(G'-G₀) by ring]
  apply WLow.add
  · rw [← add_zero (1:ℝ)]
    exact hH.mul (WLow.any (wt_nonneg p))
  · rw [← zero_add (1:ℝ)]
    exact (WLow.any (wt_nonneg p)).mul hG

theorem pow (hH : WJetAdmissible ζ H) (n : ℕ) : WJetAdmissible ζ (H^n) := by
  induction n with
  | zero => simpa only [pow_zero] using one ζ
  | succ n ih => rw [pow_succ]; exact ih.mul hH

theorem sum {ι : Type*} {S : Finset ι} {F : ι → W p s (WP τ s K)}
    (hF : ∀ i ∈ S, WJetAdmissible ζ (F i)) : WJetAdmissible ζ (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero ζ
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (hF i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj)))

theorem digitSum (ζ : τ → W p s K) {ι : Type*} (S : Finset ι) (θ : τ)
    (e : ι → ℕ) (d : ι → τ) :
    WJetAdmissible ζ (∑ j ∈ S, (Witt.wx θ)^e j * Witt.wx (d j)) :=
  sum fun j _ => ((wx ζ θ).pow (e j)).mul (wx ζ (d j))

end WJetAdmissible

theorem jet_waeval_of_admissible {H : σ → W p s (WP τ s K)} {ζ : τ → W p s K}
    {r : ℝ} {f g : WP σ s K}
    (hH : ∀ i, WJetAdmissible ζ (H i))
    (h : Jet (fun i => W.map (waeval ζ) (H i)) r f g) :
    Jet ζ r (waeval H f) (waeval H g) := by
  unfold Jet at *
  rw [← map_sub, shift_waeval_centered (fun i => W.map (waeval ζ) (H i))]
  exact h.waeval_wt hH

theorem exists_waeval_lowers_jet {K : Type*} [Field K] [CharP K p] :
    ∃ (H : Unit → W p 2 (WP Unit 2 K)) (f : WP Unit 2 K),
      (∀ i, W.map (waeval (0 : Unit → W p 2 K)) (H i) = 0) ∧
      Jet (0 : Unit → W p 2 K) 1 f 0 ∧
      ¬ Jet (0 : Unit → W p 2 K) 1 (waeval H f) (waeval (R := K) H 0) := by
  let H : Unit → W p 2 (WP Unit 2 K) :=
    fun _ => ⟨fun i => if i = 1 then X ((),(0:Fin 2)) else 0⟩
  refine ⟨H,X ((),(1:Fin 2)),?_,?_,?_⟩
  · intro i
    apply W.ext
    intro j
    rw [W.slot_map]
    change waeval (0 : Unit → W p 2 K) (if j = 1 then X ((),(0:Fin 2)) else 0) = _
    split <;> simp
  · simp only [Jet,sub_zero,shift_zero]
    apply High.X
    simpa [wt] using (Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt : (1:ℝ) < p)
  · simp only [Jet,map_zero,sub_zero,shift_zero,waeval_X]
    change ¬ High (wt p) 1 (X ((),(0:Fin 2)) : WP Unit 2 K)
    intro h
    have hr := h (Finsupp.single ((),(0:Fin 2)) 1)
      (by simp [support_X])
    simp [Finsupp.weight_single,wt] at hr

end Singmaster
end

end Src127

section Src128

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial

variable {σ τ ι : Type} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K]
variable {p s j c T J : ℕ} [Fact p.Prime] [NeZero s]
variable {M : σ → ℕ} {w : σ → ℝ} {g : σ}
variable {S : Set (σ → W p s K)} {ζ : τ → W p s K}
variable {H : σ → W p s (WP τ s K)} {G : MvPolynomial τ K}
variable {F L f : WP σ s K}
variable {u : ι → σ → ℝ} {v : ι → τ → ℝ} {e d : ι → ℝ}
variable {E wd : ℝ}

def wThrough (H : σ → W p s (WP τ s K)) (z : τ → W p s K) (i : σ) :=
  W.map (waeval (R:=K) z) (H i)

structure WRoute (j c : ℕ) (M : σ → ℕ) (g : σ) (w : σ → ℝ)
    (H : σ → W p s (WP τ s K)) (G : MvPolynomial τ K)
    (u : ι → σ → ℝ) (v : ι → τ → ℝ) (e d : ι → ℝ) : Prop where
  energy : ∀ i, WEnergy (Witt.energy p) (H i)
  admissible : ∀ z i, WJetAdmissible z (H i)
  base : W.base (H g)^(j*p^(s-1)) = aeval (basePow p s) (G^j)
  raw : ∀ i, Deg (v i) (u i g) G
  scaled : ∀ i r, WDeg (scaledWt p (v i)) (u i r) (H r)
  hu : ∀ i r, 0 ≤ u i r
  hv : ∀ i r, 0 ≤ v i r
  he : ∀ i, 0 ≤ e i
  hd : ∀ i, 0 ≤ d i
  upper : ∀ i, (j+c:ℝ)*(∑ r, u i r*(M r:ℝ)) ≤ d i
  lower : ∀ i, (u i = w ∧ (j:ℝ)-1/2 ≤ e i) ∨
    ((j+c:ℝ)*(∑ r, u i r*(M r:ℝ)) ≤ e i)

def wFirst (T J : ℕ) (e d : ι → ℝ) (i : ι) := T*e i+2*J*d i
def wSecond (T J j : ℕ) (g : σ) (u : ι → σ → ℝ) (d : ι → ℝ) (i : ι) :=
  T*d i+↑(j*(2*J))*u i g

namespace WRoute
variable (r : WRoute j c M g w H G u v e d)
include r

theorem full_deg (i : ι) (h : WBox p M ((j+c:ℝ)*(P p s)) F) :
    Deg (scaledWt p (u i)) (d i*(P p s)) F := by
  refine (h.deg_scaledWt_of_rates (u i) (r.hu i)).mono ?_
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (r.upper i) P_nonneg

theorem cheap_deg (i : ι) (h : WBox p M ((j+c:ℝ)*(P p s)) F)
    (he : Deg (scaledWt p w) (((j:ℝ)-1/2)*(P p s)) F) :
    Deg (scaledWt p (u i)) (e i*(P p s)) F := by
  rcases r.lower i with ⟨hu,hc⟩|hc
  · rw [hu]
    exact he.mono (mul_le_mul_of_nonneg_right hc P_nonneg)
  · refine (h.deg_scaledWt_of_rates (u i) (r.hu i)).mono ?_
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hc P_nonneg

theorem first_deg (i : ι) (h : WBox p M ((j+c:ℝ)*(P p s)) F)
    (he : Deg (scaledWt p w) (((j:ℝ)-1/2)*(P p s)) F)
    (hf : WBox p M ((j+c:ℝ)*(P p s)) f) :
    Deg (scaledWt p (v i)) (wFirst T J e d i*(P p s)) (waeval H (wPhi₁ T J F f)) := by
  have hd := mul_nonneg (r.hd i) (P_nonneg (p:=p) (s:=s))
  have he' := mul_nonneg (r.he i) (P_nonneg (p:=p) (s:=s))
  refine ((deg_scaledWt_wPhi₁ (T:=T) (J:=J) (u i) hd he'
    (r.cheap_deg i h he) (r.full_deg i h) (r.full_deg i hf)).waeval_scaled (r.scaled i)).mono ?_
  unfold wFirst
  exact le_of_eq (by ring)

theorem second_deg (i : ι) (h : WBox p M ((j+c:ℝ)*(P p s)) L) :
    Deg (scaledWt p (v i)) (T*d i*(P p s)) ((waeval H L)^T) := by
  rw [mul_assoc]
  exact ((r.full_deg i h).waeval_scaled (r.scaled i)).pow _

omit [DecidableEq σ] in
theorem second_eq (h : f = X (g,(0:Fin s))^(j*p^(s-1)) * L) :
    (waeval H f)^T = aeval (basePow p s) (G^(j*T)) * (waeval H L)^T := by
  rw [h,map_mul,map_pow,waeval_X,mul_pow,pow_mul G,map_pow,← r.base]
  rfl

variable [Fintype τ] [CharP K p]

theorem encode (hj : 0 < j) (hT : 2*J ≤ T)
    (hw : T*((j+c:ℝ)*(P p s)) + Fintype.card τ*(P p s) + (P p s)*(2*J) ≤ wd)
    (h : WBox p M ((j+c:ℝ)*(P p s)) F)
    (he : Deg (scaledWt p w) (((j:ℝ)-1/2)*(P p s)) F)
    (hf : WBox p M ((j+c:ℝ)*(P p s)) f)
    (hL : WBox p M ((j+c:ℝ)*(P p s)) L)
    (hfL : f = X (g,(0:Fin s))^(j*p^(s-1)) * L) :
    WEncoded p (J*(P p s)) J 1 wd v (wFirst T J e d)
      (C (waeval H (wPhi₁ T J F f))) ∧
    WEncoded p (J*(P p s)) J (G^(j*(T-2*J))) wd v (wSecond T J j g u d)
      (C ((waeval H f)^T)) := by
  have hd : (J:ℝ)*(P p s) < (P p s)*(J+1) := by linarith [P_pos (p:=p) (s:=s)]
  have hp := mul_nonneg (show 0 ≤ (j+c:ℝ) by positivity) (P_nonneg (p:=p) (s:=s))
  constructor
  · have h₁ := wBox_wPhi₁ hp h hf hT
    exact wEncoded_first hd (h₁.deg_energy_waeval H r.energy) r.hv
      (fun i => r.first_deg i h he hf) hw
  · rw [r.second_eq hfL]
    refine wEncoded_second (M:=fun i => T*d i) hj hT hd
      ((hL.deg_energy_waeval H r.energy).pow T) r.hv (fun i => r.second_deg i hL) ?_ hw
    intro i
    unfold wSecond
    rw [add_sub_cancel_left]
    exact (r.raw i).pow _

end WRoute

def WStack (S : Set (τ → W p s K)) (ζ : τ → W p s K)
    (h : MvPolynomial τ K) (D wd : ℝ) (J : ℕ)
    (v : ι → τ → ℝ) (t₁ t₂ : ι → ℝ) : Prop :=
  ∃ (A B : Mixed τ s K) (f : WP τ s K),
    WittDeg p wd A ∧ WittDeg p wd B ∧
    (∀ i, Deg (v i) (t₁ i) A) ∧ (∀ i, Deg (v i) (t₂ i) B) ∧
    waeval ζ f ≠ 0 ∧ ∀ z ∈ S,
      Rect z D J (ordShift (center z) A) (C f) ∧
      Rect z D J (ordShift (center z) (ordinary h * B)) (C f)

variable [Fintype τ] [CharP K p]
theorem WProbe.stack
    (h : WProbe S M g w (wThrough H ζ) j c)
    (hg : 1 ≤ M g) (hz : wThrough H ζ ∈ S)
    (r : WRoute j c M g w H G u v e d)
    (hj : 0 < j) (hT : 2*J ≤ T)
    (hw : T*((j+c:ℝ)*(P p s)) + Fintype.card τ*(P p s) + (P p s)*(2*J) ≤ wd) :
    WStack (wThrough H ⁻¹' S) ζ (G^(j*(T-2*J))) (J*(P p s)) wd J
      v (wFirst T J e d) (wSecond T J j g u d) := by
  obtain ⟨F,f,L,hfL,hF₀,hf₀,hjet,he,hF,hf,hL⟩ := h.pair hg hz
  have hh : c*(P p s) ≤ (j+c:ℝ)*(P p s) :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) P_nonneg
  obtain ⟨⟨A,ha,ha',ha₀⟩,B,hb,hb',hb₀⟩ :=
    r.encode hj hT hw (hF.mono hh) he hf (hL.mono hh) hfL
  refine ⟨A,B,(waeval H f)^T,ha,hb,ha',hb',?_,?_⟩
  · rw [map_pow,algHom_waeval]
    exact pow_ne_zero _ (hf₀.symm ▸ hF₀)
  · intro z hZ
    have hz' := jet_wPhi₁ (P_nonneg (p:=p) (s:=s)) hT (hjet _ hZ)
    have hsubst := jet_waeval_of_admissible (r.admissible z) hz'
    rw [map_pow] at hsubst
    have h₁ := ha₀ z
    have h₂ := hb₀ z
    rw [map_one,one_mul,ordShift_C] at h₁
    rw [ordShift_C] at h₂
    exact ⟨h₁.trans (Rect.C hsubst),h₂⟩

end Singmaster
end

end Src128

section Src129

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Transcendence.PolyAction
open MvPolynomial

theorem deg_of_totalDegree_le {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {J : ℕ} (hJ : f.totalDegree ≤ J)
    {w : σ → ℝ} (hw : ∀ i, w i ≤ 1) : Deg w (J:ℝ) f := by
  exact ((deg_one_nat_iff J).mpr hJ).mono_weight hw

theorem exists_witt_normalization {σ K : Type*} [Field K]
    {p s : ℕ} [Fact p.Prime] (f : WP σ s K) (ζ : σ → W p s K)
    (d : ℝ) (J : ℕ) (x : σ → K) (hf : waeval ζ f ≠ 0)
    (m : σ →₀ ℕ) (hm : m.degree ≤ J) :
    ∃ V : Split.Mixed σ s K, Split.WittDeg p d V ∧
      (∀ w : σ → ℝ, (∀ i, 0 ≤ w i) → (∀ i, w i ≤ 1) → Deg w (J:ℝ) V) ∧
      Split.Rect ζ d J (C f * Split.ordShift x V) (monomial m 1) := by
  obtain ⟨Q,hQ,hinv⟩ := exists_jet_inverse (isUnit_iff_ne_zero.mpr hf) d
  let mon : Mon σ J := ⟨m,hm⟩
  obtain ⟨V,hV,hJ,hrect⟩ := Split.normalizes_witt (J := J) hQ hinv x mon
  exact ⟨V,hV,fun _ _ hw => deg_of_totalDegree_le hJ hw,hrect⟩

end Singmaster
end

end Src129

section Src130

noncomputable section
namespace Singmaster
open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped BigOperators Polynomial Classical

theorem exists_polynomial_selector {K : Type*} [Field K] (S : Finset K)
    (a : K) (J : ℕ) :
    ∃ Q : Polynomial K, Q.natDegree ≤ S.card*(J+1) ∧
      ∀ b ∈ S, (Polynomial.X-Polynomial.C b)^(J+1) ∣
        Q - Polynomial.C (if b=a then 1 else 0) := by
  classical
  let F (b : K) : Polynomial K := (Polynomial.X-Polynomial.C b)^(J+1)
  let I (b : S) : Ideal (Polynomial K) := Ideal.span {F b}
  have hi : Pairwise (Function.onFun IsCoprime I) := by
    intro b c hbc
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (sub_ne_zero.mpr (fun h => hbc (Subtype.ext h))).isUnit).pow
  let z (b : S) : Polynomial K ⧸ I b :=
    Ideal.Quotient.mk (I b) (Polynomial.C (if b.val=a then 1 else 0))
  obtain ⟨qbar,hqbar⟩ := Ideal.quotientInfToPiQuotient_surj hi z
  obtain ⟨q,rfl⟩ := Ideal.Quotient.mk_surjective qbar
  have hq (b : S) : F b ∣ q - Polynomial.C (if b.val=a then 1 else 0) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (congrFun hqbar b))
  let D := ∏ b ∈ S, F b
  have hD : D.Monic := Polynomial.monic_prod_of_monic _ _ (fun b _ => (Polynomial.monic_X_sub_C b).pow _)
  have hdeg : D.natDegree = S.card*(J+1) := by
    rw [Polynomial.natDegree_prod_of_monic S F (fun b _ => (Polynomial.monic_X_sub_C b).pow _)]
    simp [F,Polynomial.natDegree_pow]
  refine ⟨q %ₘ D, ?_, ?_⟩
  · rw [← hdeg]
    apply Polynomial.natDegree_le_of_degree_le
    rw [← Polynomial.degree_eq_natDegree hD.ne_zero]
    exact Polynomial.degree_modByMonic_le q hD
  · intro b hb
    have hd := (Finset.dvd_prod_of_mem F hb).trans (Polynomial.dvd_modByMonic_sub q D)
    have hs := dvd_add hd (hq ⟨b,hb⟩)
    rwa [sub_add_sub_cancel] at hs

def ordTranslate {σ K : Type*} [CommRing K] (x : σ → K) :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval (fun i => X i+C (x i))

def OrdJet {σ K : Type*} [CommRing K] (x : σ → K) (J : ℕ)
    (F G : MvPolynomial σ K) : Prop :=
  ∀ h : σ →₀ ℕ, h.degree ≤ J → (ordTranslate x F).coeff h = (ordTranslate x G).coeff h

private theorem high_pow_variable {σ K : Type*} [CommRing K] (i : σ) (J : ℕ)
    (P : MvPolynomial σ K) : High (fun _ => (1:ℝ)) (J:ℝ) (X i^(J+1)*P) := by
  have hX : High (fun _ : σ => (1:ℝ)) (J:ℝ) (X i^(J+1) : MvPolynomial σ K) := by
    rw [X_pow_eq_monomial]
    apply High.monomial
    rw [Finsupp.weight_single]
    simp [nsmul_eq_mul]
  exact hX.mul_right fun _ => zero_le_one

theorem ordJet_iff_high {σ K : Type*} [CommRing K] {x : σ → K} {J : ℕ}
    {F G : MvPolynomial σ K} :
    OrdJet x J F G ↔ High (fun _ : σ => (1:ℝ)) (J:ℝ) (ordTranslate x (F-G)) := by
  have hw (h : σ →₀ ℕ) : Finsupp.weight (fun _ : σ => (1:ℝ)) h = (h.degree:ℝ) := by
    simp [Finsupp.degree_apply, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]
  constructor
  · intro hj h hh
    rw [hw]
    by_contra! hn
    have he := hj h (by exact_mod_cast hn)
    apply (mem_support_iff.mp hh)
    rw [map_sub,coeff_sub]
    exact sub_eq_zero.mpr he
  · intro hj h hh
    have he := hj.coeff_eq_zero (m := h) (by rw [hw]; exact_mod_cast hh)
    rw [map_sub,coeff_sub,sub_eq_zero] at he
    exact he

theorem OrdJet.mul {σ K : Type*} [CommRing K] {x : σ → K} {J : ℕ}
    {F₁ F₂ G₁ G₂ : MvPolynomial σ K} (hF : OrdJet x J F₁ G₁)
    (hG : OrdJet x J F₂ G₂) : OrdJet x J (F₁*F₂) (G₁*G₂) := by
  rw [ordJet_iff_high] at hF hG ⊢
  rw [show F₁*F₂-G₁*G₂ = (F₁-G₁)*F₂+G₁*(F₂-G₂) by ring, map_add,map_mul,map_mul]
  exact (hF.mul_right fun _ => zero_le_one).add (hG.mul_left fun _ => zero_le_one)

theorem exists_ord_selector {σ K : Type*} [Field K] (i : σ) (S : Finset K)
    (a : K) (J : ℕ) :
    ∃ Q : MvPolynomial σ K,
      (∀ (w : σ → ℝ), (∀ j, 0 ≤ w j) → Deg w (S.card*(J+1:ℕ)*w i) Q) ∧
      ∀ b ∈ S, ∀ x : σ → K, x i = b → OrdJet x J Q (C (if b=a then 1 else 0)) := by
  classical
  obtain ⟨P,hP,hsel⟩ := exists_polynomial_selector S a J
  let A : Polynomial K →ₐ[K] MvPolynomial σ K := Polynomial.aeval (X i : MvPolynomial σ K)
  refine ⟨A P, ?_, ?_⟩
  · intro w hw
    simpa only [Nat.cast_mul] using deg_polynomial_aeval_X w i (hw i) P hP
  · intro b hb x hx
    obtain ⟨R,hR⟩ := hsel b hb
    have he : A P-C (if b=a then 1 else 0) = (X i-C b)^(J+1) * A R := by
      have hr := congrArg A hR
      simpa only [A,map_sub,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,algebraMap_eq]
        using hr
    rw [ordJet_iff_high,he,map_mul,map_pow]
    have ht : ordTranslate x (X i-C b) = X i := by
      simp [ordTranslate, hx, algebraMap_eq]
    rw [ht]
    exact high_pow_variable i J _

end Singmaster
end

end Src130

section Src131

noncomputable section
namespace Singmaster

open MvPolynomial OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt
open scoped Classical

theorem exists_ord_two_axis_selector {α σ K : Type*} [Field K]
    (x : α → σ → K) (j : Fin 2 → σ)
    (hinj : Function.Injective (fun a i => x a (j i)))
    (S : Fin 2 → Finset K) (hS : ∀ a i, x a (j i) ∈ S i) (a : α) (J : ℕ) :
    ∃ Q : MvPolynomial σ K,
      (∀ v : σ → ℝ, (∀ i, 0 ≤ v i) →
        Deg v ((S 0).card*(J+1:ℕ)*v (j 0)+(S 1).card*(J+1:ℕ)*v (j 1)) Q) ∧
      ∀ b, OrdJet (x b) J Q (if b=a then 1 else 0) := by
  classical
  obtain ⟨Q₀,hd₀,hQ₀⟩ := exists_ord_selector (j 0) (S 0) (x a (j 0)) J
  obtain ⟨Q₁,hd₁,hQ₁⟩ := exists_ord_selector (j 1) (S 1) (x a (j 1)) J
  refine ⟨Q₀*Q₁,fun v hv => (hd₀ v hv).mul (hd₁ v hv),?_⟩
  intro b
  have h0 := hQ₀ (x b (j 0)) (hS b 0) (x b) rfl
  have h1 := hQ₁ (x b (j 1)) (hS b 1) (x b) rfl
  have h := h0.mul h1
  by_cases hba : b = a
  · subst b
    simpa using h
  · by_cases h0' : x b (j 0) = x a (j 0)
    · have h1' : x b (j 1) ≠ x a (j 1) := by
        intro hEq
        apply hba
        apply hinj
        exact funext (Fin.forall_fin_two.mpr ⟨h0',hEq⟩)
      simpa [hba,h0',h1'] using h
    · simpa [hba,h0'] using h

theorem ordTranslate_eq_translate {σ K : Type*} [CommRing K] (x : σ → K) :
    ordTranslate x = MvPolynomial.translate x := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [MvPolynomial.translate_X]
  simp [ordTranslate, add_comm]

theorem OrdJet.rect_ordinary {σ K : Type*} [CommRing K] {p s : ℕ} [Fact p.Prime]
    {x : σ → K} {J : ℕ} {Q R : MvPolynomial σ K} (h : OrdJet x J Q R)
    (ζ : σ → W p s K) (d : ℝ) :
    Split.Rect ζ d J (Split.ordShift x (Split.ordinary Q)) (Split.ordShift x (Split.ordinary R)) := by
  intro m hm
  rw [← Split.ordinary_translate, ← Split.ordinary_translate,
    Split.coeff_ordinary, Split.coeff_ordinary]
  apply Jet.of_eq
  rw [← ordTranslate_eq_translate]
  exact congrArg C (h m hm)

end Singmaster
end

end Src131

section Src132

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {s : ℕ}

theorem wPairing_coeff (f : Split.Mixed σ s K) (h : MvPolynomial σ K)
    (T : Finset (σ →₀ ℕ)) (hT : f.support ⊆ T) (x : σ → K) (m : σ →₀ ℕ) :
    ∑ i : ↥T, f.coeff i.val * C ((translate x (h * monomial i.val 1)).coeff m) =
      (Split.ordShift x (Split.ordinary h * f)).coeff m := by
  classical
  have he : f = ∑ i ∈ T, monomial i (f.coeff i) := by
    calc
      f = ∑ i ∈ f.support, monomial i (f.coeff i) := f.as_sum
      _ = _ := Finset.sum_subset hT (fun i _ hi => by
        have hz : f.coeff i = 0 := by
          by_contra hn
          exact hi (mem_support_iff.mpr hn)
        simp [hz])
  rw [Finset.sum_coe_sort T (fun i => f.coeff i * C ((translate x (h * monomial i 1)).coeff m))]
  conv_rhs => rw [he,Finset.mul_sum,map_sum,coeff_sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  have hmon : (Split.ordinary h : Split.Mixed σ s K) * monomial i (f.coeff i) =
      C (f.coeff i) * Split.ordinary (h * monomial i 1) := by
    rw [map_mul,Split.ordinary_monomial,map_one,← mul_assoc,
      mul_comm (C (f.coeff i)),mul_assoc,C_mul_monomial,mul_one]
  conv_rhs => rw [hmon,map_mul,Split.ordShift_C,← Split.ordinary_translate,coeff_C_mul_apply]
  rfl

theorem wPairing_coeff_two_blocks
    (f₁ f₂ : Split.Mixed σ s K) (h₁ h₂ : MvPolynomial σ K)
    (T₁ T₂ : Finset (σ →₀ ℕ)) (hT₁ : f₁.support ⊆ T₁) (hT₂ : f₂.support ⊆ T₂)
    (x : σ → K) (m : σ →₀ ℕ) :
    (∑ i : ↥T₁ ⊕ ↥T₂, Sum.elim
      (fun j => f₁.coeff j.val * C ((translate x (h₁ * monomial j.val 1)).coeff m))
      (fun j => -(f₂.coeff j.val * C ((translate x (h₂ * monomial j.val 1)).coeff m))) i) =
      (Split.ordShift x (Split.ordinary h₁ * f₁ - Split.ordinary h₂ * f₂)).coeff m := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Finset.sum_neg_distrib,← sub_eq_add_neg]
  rw [wPairing_coeff f₁ h₁ T₁ hT₁ x m, wPairing_coeff f₂ h₂ T₂ hT₂ x m, map_sub,MvPolynomial.coeff_sub_apply]

end Singmaster
end

end Src132

section Src133

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {σ ι α β : Type} {K : Type*} [Field K]
variable {p s J : ℕ} [Fact p.Prime] [NeZero s]
variable {h : MvPolynomial σ K} {D wd : ℝ}
variable {v : ι → σ → ℝ} {t₁ t₂ : ι → ℝ}
variable {S : Set (σ → W p s K)} {z : α → σ → W p s K}
variable {m : σ →₀ ℕ} {a : α}
variable {U : Fin 2 → Finset K} {j : Fin 2 → σ}
variable {T₁ T₂ : Finset (σ →₀ ℕ)}

def wSelectCost (U : Fin 2 → Finset K) (j : Fin 2 → σ)
    (J : ℕ) (w : σ → ℝ) : ℝ :=
  (U 0).card*(J+1:ℕ)*w (j 0)+(U 1).card*(J+1:ℕ)*w (j 1)

def WRow (S : Set (σ → W p s K)) (z : α → σ → W p s K)
    (h : MvPolynomial σ K) (D wd : ℝ) (J : ℕ)
    (v : ι → σ → ℝ) (t₁ t₂ : ι → ℝ) (a : α) (m : σ →₀ ℕ) : Prop :=
  ∃ A B : Mixed σ s K,
    WittDeg p wd A ∧ WittDeg p wd B ∧
    (∀ i, Deg (v i) (t₁ i) A) ∧ (∀ i, Deg (v i) (t₂ i) B) ∧
    (∀ b : α, Rect (z b) D J (ordShift (center (z b)) A)
      (if b = a then monomial m 1 else 0)) ∧
    (∀ ζ ∈ S, Rect ζ D J (ordShift (center ζ) A)
      (ordShift (center ζ) (ordinary h * B)))

theorem WStack.row (H : WStack S (z a) h D wd J v t₁ t₂)
    (hz : ∀ b, z b ∈ S)
    (hinj : Function.Injective (fun b i => center (z b) (j i)))
    (hU : ∀ b i, center (z b) (j i) ∈ U i)
    (hv : ∀ i r, 0 ≤ v i r) (hv' : ∀ i r, v i r ≤ 1) (hm : m.degree ≤ J) :
    WRow S z h D (wd+D) J v
      (fun i => t₁ i+J+wSelectCost U j J (v i))
      (fun i => t₂ i+J+wSelectCost U j J (v i)) a m := by
  obtain ⟨A,B,f,ha,hb,ha',hb',hf,hz'⟩ := H
  obtain ⟨V,hV,hV',hnorm⟩ := exists_witt_normalization f (z a) D J (center (z a)) hf m hm
  obtain ⟨Q,hQ,hselect⟩ :=
    exists_ord_two_axis_selector (fun b => center (z b)) j hinj U hU a J
  refine ⟨A*V*ordinary Q,B*V*ordinary Q,?_,?_,?_,?_,?_,?_⟩
  · simpa only [add_zero] using (ha.mul hV).mul (WittDeg.ordinary Q)
  · simpa only [add_zero] using (hb.mul hV).mul (WittDeg.ordinary Q)
  · exact fun i => ((ha' i).mul (hV' _ (hv i) (hv' i))).mul (wDeg_ordinary (hQ _ (hv i)))
  · exact fun i => ((hb' i).mul (hV' _ (hv i) (hv' i))).mul (wDeg_ordinary (hQ _ (hv i)))
  · intro b
    rw [map_mul,map_mul]
    have hsel := (hselect b).rect_ordinary (z b) D
    have hh := ((hz' _ (hz b)).1.mul_right (ordShift (center (z b)) V)).mul hsel
    by_cases hba : b = a
    · subst b
      simp only [ite_true,map_one,mul_one] at hh ⊢
      exact hh.trans hnorm
    · simp only [hba,ite_false,map_zero,mul_zero] at hh ⊢
      exact hh
  · intro ζ hζ
    obtain ⟨h₁,h₂⟩ := hz' ζ hζ
    rw [← mul_assoc (ordinary h),← mul_assoc (ordinary h),map_mul,map_mul,map_mul,map_mul]
    exact ((h₁.trans h₂.symm).mul_right _).mul_right _

end Singmaster
end

end Src133

section Src134

noncomputable section
namespace Singmaster
open MvPolynomial
open scoped Classical

variable {σ K : Type*} [Field K] {α β : Type*}

def ordColumns (x : α → σ → K) (m : β → σ →₀ ℕ)
    (h : MvPolynomial σ K) (T : Finset (σ →₀ ℕ)) : Matrix (↥T) (α×β) K :=
  fun r a => (translate (x a.1) (h * monomial r.val 1)).coeff (m a.2)

private theorem ordinary_pairing (f h : MvPolynomial σ K) (T : Finset (σ →₀ ℕ))
    (hT : f.support ⊆ T) (x : σ → K) (k : σ →₀ ℕ) :
    ∑ r : ↥T, f.coeff r.val * ((translate x (h * monomial r.val 1)).coeff k) =
      (translate x (h*f)).coeff k := by
  classical
  have he : f = ∑ r ∈ T, monomial r (f.coeff r) := by
    calc
      f = ∑ r ∈ f.support, monomial r (f.coeff r) := f.as_sum
      _ = _ := Finset.sum_subset hT (fun a _ ha => by
        have hz : f.coeff a = 0 := by
          by_contra hn
          exact ha (mem_support_iff.mpr hn)
        simp [hz])
  rw [Finset.sum_coe_sort T (fun r => f.coeff r *
    ((translate x (h * monomial r 1)).coeff k))]
  conv_rhs => rw [he,Finset.mul_sum,map_sum,coeff_sum_apply]
  apply Finset.sum_congr rfl
  intro r _
  conv_rhs =>
    rw [← mul_one (f.coeff r), ← C_mul_monomial, ← mul_assoc,
      mul_comm h, mul_assoc,map_mul,translate_C,coeff_C_mul_apply]

private theorem coeff_mul_eq_of_coeff_le_degree {f g h : MvPolynomial σ K}
    (k : σ →₀ ℕ) (he : ∀ t, t.degree ≤ k.degree → f.coeff t = g.coeff t) :
    (h*f).coeff k = (h*g).coeff k := by
  classical
  calc
    _ = ∑ u ∈ Finset.antidiagonal k, h.coeff u.1 * f.coeff u.2 := coeff_mul h f k
    _ = ∑ u ∈ Finset.antidiagonal k, h.coeff u.1 * g.coeff u.2 := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [he]
      have hh := congrArg (⇑(Finsupp.degree)) (Finset.mem_antidiagonal.mp hu)
      rw [map_add] at hh
      omega
    _ = _ := (coeff_mul h g k).symm

theorem ordColumns_col_linearIndependent (x : α → σ → K) (m : β → σ →₀ ℕ)
    (h : MvPolynomial σ K) (T : Finset (σ →₀ ℕ)) (J : ℕ)
    (hm : Function.Injective m) (hJ : ∀ i, (m i).degree ≤ J)
    (hh : ∀ a, eval (x a) h ≠ 0)
    (hsel : ∀ a i, ∃ f : MvPolynomial σ K, f.support ⊆ T ∧
      ∀ b k, k.degree ≤ J → (translate (x b) f).coeff k =
        (if b = a then (monomial (m i) 1 : MvPolynomial σ K) else 0).coeff k) :
    LinearIndependent K (ordColumns x m h T).col := by
  classical
  rw [linearIndependent_iff']
  intro S c hrel
  by_contra! hbad
  obtain ⟨z,hz,hcz⟩ := hbad
  let S' := S.filter (fun z => c z ≠ 0)
  have hn : S'.Nonempty := ⟨z,Finset.mem_filter.mpr ⟨hz,hcz⟩⟩
  obtain ⟨⟨a,i⟩,ha,hamax⟩ := Finset.exists_max_image S' (fun b => (m b.2).degree) hn
  obtain ⟨hai,hcai⟩ := Finset.mem_filter.mp ha
  obtain ⟨f,hfT,hf⟩ := hsel a i
  have hzero : ∑ b ∈ S, c b * (translate (x b.1) (h*f)).coeff (m b.2) = 0 := by
    simp_rw [← ordinary_pairing f h T hfT,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro r _
    have hr := congrFun hrel r
    simp only [Finset.sum_apply, Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Matrix.col] at hr
    have hrr : ∑ b ∈ S, c b * ((translate (x b.1) (h * monomial r.val 1)).coeff (m b.2)) = 0 := hr
    simp_rw [mul_left_comm (c _) (f.coeff _)]
    rw [← Finset.mul_sum,hrr,mul_zero]
  have htest (b : α × β) :
      (translate (x b.1) (h*f)).coeff (m b.2) =
        (translate (x b.1) h * (if b.1 = a then (monomial (m i) 1 : MvPolynomial σ K) else 0)).coeff (m b.2) := by
    rw [map_mul]
    exact coeff_mul_eq_of_coeff_le_degree _ (fun k hk => hf b.1 k (hk.trans (hJ b.2)))
  rw [Finset.sum_eq_single (a,i)] at hzero
  · rw [htest,ite_eq_left rfl] at hzero
    have hdiag : (translate (x a) h * monomial (m i) 1).coeff (m i) = eval (x a) h := by
      have hmon := coeff_mul_monomial (0 : σ →₀ ℕ) (m i) 1 (translate (x a) h)
      simpa only [zero_add,mul_one,← constantCoeff_eq,constantCoeff_translate] using hmon
    change c (a,i) * (translate (x a) h * monomial (m i) 1).coeff (m i) = 0 at hzero
    rw [hdiag] at hzero
    exact (hh a) ((mul_eq_zero.mp hzero).resolve_left hcai)
  · rintro ⟨b,j⟩ hb hne
    by_cases hcz : c (b,j) = 0
    · simp [hcz]
    rw [htest]
    by_cases hba : b = a
    · subst b
      have hjmax : (m j).degree ≤ (m i).degree :=
        hamax (a,j) (Finset.mem_filter.mpr ⟨hb,hcz⟩)
      have hnot : ¬ m i ≤ m j := by
        intro hmono
        obtain ⟨k,hk⟩ := le_iff_exists_add.mp hmono
        have hh' : (m i).degree + k.degree = (m j).degree := by rw [hk,map_add]
        have hk0 : k = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
        have hji : j = i := hm (by simpa only [hk0,add_zero] using hk)
        exact hne (by simp [hji])
      have hmon := coeff_mul_monomial' (m j) (m i) 1 (translate (x a) h)
      have hmon' : (translate (x a) h * monomial (m i) 1).coeff (m j) = 0 := by
        simpa only [hnot,ite_false] using hmon
      change c (a,j) * (translate (x a) h *
        (if a = a then monomial (m i) 1 else 0)).coeff (m j) = 0
      rw [ite_eq_left rfl,hmon',mul_zero]
    · simp [hba]
  · exact fun h => False.elim (h hai)

theorem ordColumns_col_linearIndependent_of_ordJet (x : α → σ → K) (m : β → σ →₀ ℕ)
    (h : MvPolynomial σ K) (T : Finset (σ →₀ ℕ)) (J : ℕ)
    (hm : Function.Injective m) (hJ : ∀ i, (m i).degree ≤ J)
    (hh : ∀ a, eval (x a) h ≠ 0)
    (hsel : ∀ a i, ∃ f : MvPolynomial σ K, f.support ⊆ T ∧ ∀ b,
      OrdJet (x b) J f (if b = a then translate (-x a) (monomial (m i) 1) else 0)) :
    LinearIndependent K (ordColumns x m h T).col := by
  apply ordColumns_col_linearIndependent x m h T J hm hJ hh
  intro a i
  obtain ⟨f,hfT,hf⟩ := hsel a i
  refine ⟨f,hfT,?_⟩
  intro b k hk
  have h := hf b k hk
  rw [ordTranslate_eq_translate] at h
  by_cases hba : b=a
  · subst b
    simpa [translate_translate] using h
  · simpa [hba] using h

end Singmaster
end

end Src134

section Src135

noncomputable section
namespace Singmaster
open MvPolynomial OAI.NumberTheory.ABC.Witt
open scoped Classical

theorem exists_ord_hermite_basis_term {α σ K : Type*} [Field K]
    (x : α → σ → K) (j : Fin 2 → σ)
    (hinj : Function.Injective (fun a i => x a (j i)))
    (S : Fin 2 → Finset K) (hS : ∀ a i, x a (j i) ∈ S i)
    (a : α) (J : ℕ) (m : σ →₀ ℕ) (hm : m.degree ≤ J) :
    ∃ f : MvPolynomial σ K,
      (∀ w : σ → ℝ, (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
        Deg w ((S 0).card*(J+1:ℕ)*w (j 0)+(S 1).card*(J+1:ℕ)*w (j 1)+(J:ℝ)) f) ∧
      ∀ (b : α) (k : σ →₀ ℕ), k.degree ≤ J →
        (translate (x b) f).coeff k =
          if b=a then (monomial m (1:K)).coeff k else 0 := by
  classical
  obtain ⟨Q,hQ,hjet⟩ := exists_ord_two_axis_selector x j hinj S hS a J
  let R := translate (-x a) (monomial m (1:K))
  have hR : R.totalDegree ≤ J :=
    (totalDegree_translate_le _ _).trans ((totalDegree_monomial_le m (1:K)).trans hm)
  refine ⟨Q*R, ?_, ?_⟩
  · intro w hw
    exact (hQ w (fun i => (hw i).1)).mul (deg_of_totalDegree_le hR (fun i => (hw i).2))
  · intro b k hk
    have hrefl : OrdJet (x b) J R R := fun _ _ => rfl
    have h := ((hjet b).mul hrefl) k hk
    rw [ordTranslate_eq_translate] at h
    by_cases hba : b = a
    · subst b
      have htrans : translate (x a) R = monomial m (1:K) := by
        dsimp [R]
        rw [translate_translate, add_neg_cancel, translate_zero]
        rfl
      simpa only [ite_true, one_mul, htrans] using h
    · simpa [hba, map_zero] using h

end Singmaster
end

end Src135

section Src136

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {σ ι α β : Type} {K : Type*} [Field K]
variable {p s J : ℕ} [Fact p.Prime] [NeZero s]
variable {h : MvPolynomial σ K} {D wd : ℝ}
variable {v : ι → σ → ℝ} {t₁ t₂ : ι → ℝ}
variable {S : Set (σ → W p s K)} {z : α → σ → W p s K}
variable {m : σ →₀ ℕ} {a : α}
variable {U : Fin 2 → Finset K} {j : Fin 2 → σ}
variable {T₁ T₂ : Finset (σ →₀ ℕ)}
variable {b : α} {L : β → σ →₀ ℕ}

def Fits (T : Finset (σ →₀ ℕ)) (v : ι → σ → ℝ) (t : ι → ℝ) : Prop :=
  ∀ m, (∀ i, Finsupp.weight (v i) m ≤ t i) → m ∈ T

theorem Fits.subset {R : Type*} [CommSemiring R]
    (h : Fits T₁ v t₁) {f : MvPolynomial σ R}
    (hf : ∀ i, Deg (v i) (t₁ i) f) : f.support ⊆ T₁ :=
  fun m hm => h m (fun i => hf i m hm)

def firstProbe {R : Type*} [CommRing R] (T₁ T₂ : Finset (σ →₀ ℕ))
    (x : σ → R) (k : σ →₀ ℕ) : (↥T₁ ⊕ ↥T₂) → R :=
  Sum.elim (fun i => (translate x (monomial i.val 1)).coeff k) (fun _ => 0)

def secondProbe {R : Type*} [CommRing R] (T₁ T₂ : Finset (σ →₀ ℕ))
    (h : MvPolynomial σ R) (x : σ → R) (k : σ →₀ ℕ) : (↥T₁ ⊕ ↥T₂) → R :=
  Sum.elim (fun _ => 0) (fun i => (translate x (h * monomial i.val 1)).coeff k)

def wPairRow (T₁ T₂ : Finset (σ →₀ ℕ)) (A B : Mixed σ s K) :
    (↥T₁ ⊕ ↥T₂) → WP σ s K :=
  Sum.elim (fun i => A.coeff i.val) (fun i => B.coeff i.val)

omit [NeZero s] in
theorem firstProbe_pair (A B : Mixed σ s K)
    (hA : A.support ⊆ T₁) (x : σ → K) (k : σ →₀ ℕ) :
    ∑ r, wPairRow T₁ T₂ A B r * C (firstProbe T₁ T₂ x k r) =
      (ordShift x A).coeff k := by
  rw [Fintype.sum_sum_type]
  simpa only [wPairRow,firstProbe,Sum.elim_inl,Sum.elim_inr,map_zero,mul_zero,
    Finset.sum_const_zero,add_zero,map_one,one_mul] using wPairing_coeff A 1 T₁ hA x k

omit [NeZero s] in
theorem secondProbe_pair (A B : Mixed σ s K)
    (hB : B.support ⊆ T₂) (x : σ → K) (k : σ →₀ ℕ) :
    ∑ r, wPairRow T₁ T₂ A B r * C (secondProbe T₁ T₂ h x k r) =
      (ordShift x (ordinary h*B)).coeff k := by
  rw [Fintype.sum_sum_type]
  simpa only [wPairRow,secondProbe,Sum.elim_inl,Sum.elim_inr,map_zero,mul_zero,
    Finset.sum_const_zero,zero_add] using wPairing_coeff B h T₂ hB x k

def WMatrix (S : Set (σ → W p s K)) (z : α → σ → W p s K) (L : β → σ →₀ ℕ)
    (h : MvPolynomial σ K) (D wd : ℝ) (J : ℕ) (T₁ T₂ : Finset (σ →₀ ℕ)) : Prop :=
  ∃ G : Matrix (α×β) (↥T₁ ⊕ ↥T₂) (WP σ s K),
    (∀ i r, Deg (wt p) wd (G i r)) ∧
    (∀ i b : α×β, Jet (z b.1) D
      (∑ r, G i r * C (firstProbe T₁ T₂ (center (z b.1)) (L b.2) r))
      (if i = b then 1 else 0)) ∧
    (∀ ζ ∈ S, ∀ k : σ →₀ ℕ, k.degree ≤ J → ∀ i, Jet ζ D
      (∑ r, G i r * C (firstProbe T₁ T₂ (center ζ) k r))
      (∑ r, G i r * C (secondProbe T₁ T₂ h (center ζ) k r)))

theorem wMatrix_of_rows
    (h₁ : Fits T₁ v t₁) (h₂ : Fits T₂ v t₂)
    (hinj : Function.Injective L) (hl : ∀ i, (L i).degree ≤ J)
    (hr : ∀ i : α×β, WRow S z h D wd J v t₁ t₂ i.1 (L i.2)) :
    WMatrix S z L h D wd J T₁ T₂ := by
  unfold WRow at hr
  choose A B hA hB ha hb htrue heq using hr
  refine ⟨fun i => wPairRow T₁ T₂ (A i) (B i),?_,?_,?_⟩
  · rintro i (r|r)
    · exact hA i r.val
    · exact hB i r.val
  · rintro ⟨a,i⟩ ⟨b,r⟩
    rw [firstProbe_pair _ _ (h₁.subset (ha (a,i)))]
    refine (htrue (a,i) b (L r) (hl r)).trans (Jet.of_eq ?_)
    dsimp only
    by_cases hba : b = a
    · subst b
      simp [coeff_monomial_apply,hinj.eq_iff]
    · simp [hba,Ne.symm hba]
  · intro ζ hζ k hk i
    rw [firstProbe_pair _ _ (h₁.subset (ha i)),secondProbe_pair _ _ (h₂.subset (hb i))]
    exact heq i ζ hζ k hk

theorem wMatrix_of_stacks
    (hz : ∀ b, z b ∈ S)
    (hinj : Function.Injective (fun b i => center (z b) (j i)))
    (hU : ∀ b i, center (z b) (j i) ∈ U i)
    (hv : ∀ i r, 0 ≤ v i r) (hv' : ∀ i r, v i r ≤ 1)
    (h₁ : Fits T₁ v (fun i => t₁ i+J+wSelectCost U j J (v i)))
    (h₂ : Fits T₂ v (fun i => t₂ i+J+wSelectCost U j J (v i)))
    (hi : Function.Injective L) (hl : ∀ i, (L i).degree ≤ J)
    (hr : ∀ a, WStack S (z a) h D wd J v t₁ t₂) :
    WMatrix S z L h D (wd+D) J T₁ T₂ :=
  wMatrix_of_rows h₁ h₂ hi hl (fun i => (hr i.1).row hz hinj hU hv hv' (hl i.2))

theorem rank_of_fits {x : α → σ → K}
    (hinj : Function.Injective (fun b i => x b (j i)))
    (hU : ∀ b i, x b (j i) ∈ U i)
    (hv : ∀ i r, 0 ≤ v i r) (hv' : ∀ i r, v i r ≤ 1)
    (hT : Fits T₁ v (fun i => wSelectCost U j J (v i)+J))
    (hi : Function.Injective L) (hl : ∀ i, (L i).degree ≤ J)
    (hh : ∀ a, eval (x a) h ≠ 0) :
    LinearIndependent K (ordColumns x L h T₁).col := by
  apply ordColumns_col_linearIndependent x L h T₁ J hi hl hh
  intro a r
  obtain ⟨f,hd,hf⟩ := exists_ord_hermite_basis_term x j hinj U hU a J (L r) (hl r)
  refine ⟨f,hT.subset (fun i => hd (v i) (fun t => ⟨hv i t,hv' i t⟩)),?_⟩
  intro b k hk
  rw [hf b k hk]
  split <;> simp

end Singmaster
end

end Src136

section Src137

noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {σ I α β : Type} [Fintype σ] [DecidableEq I]
variable {p s J : ℕ} [Fact p.Prime] [NeZero s]
variable {A : I → σ → ℤ}
variable {S : Set (σ → W p s (ZMod p))} {z : α → σ → W p s (ZMod p)}
variable {L : β → σ →₀ ℕ} {h : MvPolynomial σ (ZMod p)}
variable {D E E' d : ℝ} {T₁ T₂ : Finset (σ →₀ ℕ)}

def polarCenter (A : I → σ → ℤ) (z : σ → W p s (ZMod p)) : I → W p s (ZMod p) :=
  fun i => ∑ j, (A i j : W p s (ZMod p)) * z j

def PolarWMatrix (A : I → σ → ℤ) (S : Set (σ → W p s (ZMod p)))
    (z : α → σ → W p s (ZMod p)) (L : β → σ →₀ ℕ) (h : MvPolynomial σ (ZMod p))
    (D d : ℝ) (J : ℕ) (T₁ T₂ : Finset (σ →₀ ℕ)) : Prop :=
  ∃ G : Matrix (α×β) (↥T₁ ⊕ ↥T₂) (WP I s (ZMod p)),
    (∀ a r i, Deg (fun x => if x.1 = i then wt p x else 0) d (G a r)) ∧
    (∀ a b : α×β, Jet (polarCenter A (z b.1)) D
      (∑ r, G a r * C (firstProbe T₁ T₂ (center (z b.1)) (L b.2) r))
      (if a = b then 1 else 0)) ∧
    (∀ ζ ∈ S, ∀ k : σ →₀ ℕ, k.degree ≤ J → ∀ a, Jet (polarCenter A ζ) D
      (∑ r, G a r * C (firstProbe T₁ T₂ (center ζ) k r))
      (∑ r, G a r * C (secondProbe T₁ T₂ h (center ζ) k r)))

theorem polarWMatrix_of_wMatrix (P : Polar.Polarization A p s E' d)
    (hE : 0 ≤ E) (hEE : E ≤ E') (H : WMatrix S z L h D E J T₁ T₂) :
    PolarWMatrix A S z L h D d J T₁ T₂ := by
  obtain ⟨G, hdeg, htrue, heq⟩ := H
  have hsum (a : α×β) (c : (↥T₁ ⊕ ↥T₂) → ZMod p) :
      Deg (wt p) E' (∑ r, G a r * C (c r)) := by
    apply Deg.sum
    intro r _
    rw [mul_comm]
    exact ((hdeg a r).mono hEE).C_mul _
  have hT (a : α×β) (c : (↥T₁ ⊕ ↥T₂) → ZMod p) :
      P.T (∑ r, G a r * C (c r)) = ∑ r, P.T (G a r) * C (c r) := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [mul_comm (G a r), mul_comm (P.T (G a r)), ← smul_eq_C_mul, ← smul_eq_C_mul, map_smul]
  refine ⟨fun a r => P.T (G a r), fun a r i => P.deg (G a r) i, ?_, ?_⟩
  · intro a b
    have hd : Deg (wt p) E' (if a = b then 1 else (0 : WP σ s (ZMod p))) := by
      split
      · exact Deg.one (hE.trans hEE)
      · exact Deg.zero
    have h01 : P.T (if a = b then 1 else 0) = if a = b then 1 else 0 := by
      split <;> simp [P.one]
    unfold polarCenter
    simpa only [ hT, h01] using P.jet (hsum a _) hd (htrue a b)
  · intro ζ hζ k hk a
    unfold polarCenter
    simpa only [ hT] using P.jet (hsum a _) (hsum a _) (heq ζ hζ k hk a)

theorem eventually_polarWMatrix_of_wMatrix [Fintype I] [Nonempty I]
    {q : ℕ} (hq : 2 ≤ q) (hA : Polar.Moments A) :
    ∀ᶠ p : ℕ in Filter.atTop, ∀ [Fact p.Prime]
      (S : Set (σ → W p s (ZMod p))) (z : α → σ → W p s (ZMod p))
      (L : β → σ →₀ ℕ) (h : MvPolynomial σ (ZMod p)) (D E : ℝ)
      (J : ℕ) (T₁ T₂ : Finset (σ →₀ ℕ)),
      0 ≤ E → E ≤ (Fintype.card I : ℝ) * q * (p : ℝ) ^ (s-1) / 10000 →
      WMatrix S z L h D E J T₁ T₂ →
      PolarWMatrix A S z L h D ((s : ℝ) * q * (p : ℝ) ^ (s-1)) J T₁ T₂ := by
  filter_upwards [Polar.polar hA (NeZero.pos s) hq] with p hp
  intro hp' S z L h D E J T₁ T₂ hE hEE H
  obtain ⟨P⟩ := @hp hp'
  exact polarWMatrix_of_wMatrix P hE hEE H

end Singmaster.Probes
end

end Src137
