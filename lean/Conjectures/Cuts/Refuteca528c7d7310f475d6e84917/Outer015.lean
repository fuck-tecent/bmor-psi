import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer001
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer004
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer013
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer014
import Conjectures.Goldbach.OaiDec12B01AbcVariantsLtConstantMul.Part029SlotDefs

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

private alias outerBase_map_zero := map_zero

section Src148

noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {p s q t N k J r T θ : ℕ}
variable {a l U : Fin 2 → ℕ} {η : ℝ} {d : Fin k → ℕ}

def nodes (K : Type*) [Field K] (a U : Fin 2 → ℕ) (i : Fin 2) : Finset K :=
  (Finset.range (U i)).image (fun h : ℕ => (a i:K)+h)

theorem nodes_card_le (K : Type*) [Field K] (a U : Fin 2 → ℕ) (i : Fin 2) :
    (nodes K a U i).card ≤ U i :=
  Finset.card_image_le.trans_eq (Finset.card_range _)

theorem nodes_mem (u : Labels U) (i : Fin 2) :
    (truePoint K a l U θ d) u (x i) ∈ nodes K a U i :=
  Finset.mem_image.mpr ⟨(u i).val,Finset.mem_range.mpr (u i).isLt,rfl⟩

namespace Shape
variable (h : Shape s q t N a l U η)
include h

theorem ranks [CharZero K]
    (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (r₀ : Plan l η k (t+200*q) (wProbeCost s q t) T J)
    (hr : (k+5)*r ≤ J) :
    LinearIndependent K (ordColumns (truePoint K a l U θ d) (@multi k r) 1 (support₁ l η k (t+200*q) (wProbeCost s q t) T)).col ∧
    LinearIndependent K (ordColumns (truePoint K a l U θ d) (@multi k r) (digits K k ^ ((t+200*q)*(T-2*J))) (support₂ l η k (t+200*q) (wProbeCost s q t) T)).col := by
  have hi : Function.Injective (fun u i => (truePoint K a l U θ d) u (x i)) :=
    labels_add_injective (fun i => (a i:K))
  refine r₀.ranks (truePoint K a l U θ d) hi nodes_mem
    (fun i => (nodes_card_le K a U i).trans (h.extra_le i))
    multi_injective (fun i => (multi_degree_le i).trans hr) ?_
  intro u
  rw [eval_truePoint_digits a l U θ d u hN]
  exact Nat.cast_ne_zero.mpr h.value_pos.ne'

variable [Fact p.Prime]
theorem true_centers (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (u : Labels U) : (truePoint (W p s K) a l U θ d) u ∈ ((wThrough (substitute K p s k) ⁻¹' (wCenters p s K sx sg sy (lengths l U)))) :=
  wThrough_truePoint_mem_wCenters a l U θ d u h.choose
    (fun i => (h.bound i).trans (h.big i)) hN

variable [NeZero s] [CharP K p] [PerfectRing K p]

theorem probe (hp : LargePrime s q N a l U p)
    (hN : ∑ i : Fin k, θ^i.val*d i = N) (u : Labels U) :
    WProbe (wCenters p s K sx sg sy (lengths l U)) (size (lengths l U)) sg (rate l η) (wThrough (substitute K p s k) ((truePoint (W p s K) a l U θ d) u)) (t+200*q) (wProbeCost s q t) := by
  obtain ⟨w,hw,hc⟩ := h.problem
  have he : lengths l U = ![lengths l U 0,lengths l U 1] :=
    funext (Fin.forall_fin_two.mpr ⟨rfl,rfl⟩)
  have hi (i : Fin 2) : (u i).val ≤ 2*l 1 := by
    have hle : l i ≤ l 1 := by
      fin_cases i
      · exact h.strict.le
      · exact le_rfl
    exact (u i).isLt.le.trans ((h.extra_le i).trans (by omega))
  have hz (i : Fin 2) : W.base (wThrough (substitute K p s k) ((truePoint (W p s K) a l U θ d) u) (sx i)) = (a i:K)+(u i).val := by
    rw [wThrough_truePoint_sx,map_add,map_natCast,map_natCast]
  have hg : W.base (wThrough (substitute K p s k) ((truePoint (W p s K) a l U θ d) u) sg) ≠ 0 := by
    rw [wThrough_truePoint_sg a l U θ d u hN,map_natCast]
    intro hh
    have hdiv := (CharP.cast_eq_zero_iff K p N).mp hh
    exact (not_le_of_gt hp.1) (Nat.le_of_dvd h.value_pos hdiv)
  have key := (h.site hp).of_conflict (L:=2) hc h.small h.sorted (h.bound 1) hw
    hp.2.1 hp.2.2 (hi 0) (hi 1) (hz 0) (hz 1) hg
  rwa [← he] at key

theorem certificate (hp : LargePrime s q N a l U p)
    (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (r₀ : Plan l η k (t+200*q) (wProbeCost s q t) T J)
    (hr : (k+5)*r ≤ J) :
    WMatrix ((wThrough (substitute K p s k) ⁻¹' (wCenters p s K sx sg sy (lengths l U)))) (truePoint (W p s K) a l U θ d) (@multi k r) (digits K k ^ ((t+200*q)*(T-2*J))) (J*(P p s)) ((budget (t+200*q) (wProbeCost s q t) * T * (P p s))+J*(P p s)) J (support₁ l η k (t+200*q) (wProbeCost s q t) T) (support₂ l η k (t+200*q) (wProbeCost s q t) T) := by
  have hu : ∀ i, U i ≤ p :=
    fun i => (Nat.le_add_left _ _).trans (h.below hp i)
  have hi : Function.Injective (fun u i => center ((truePoint (W p s K) a l U θ d) u) (x i)) := by
    simp only [center_truePoint]
    exact labels_add_injective_charP hu (fun i => (a i:K))
  have hz (u : Labels U) (i : Fin 2) : center ((truePoint (W p s K) a l U θ d) u) (x i) ∈ nodes K a U i := by
    rw [center_truePoint]
    exact nodes_mem u i
  exact r₀.matrix h.real (h.true_centers hN) hi hz
    (fun i => (nodes_card_le K a U i).trans (h.extra_le i))
    multi_injective (fun i => (multi_degree_le i).trans hr) (h.probe hp hN)

end Shape
end Singmaster.Probes
end

end Src148

section Src149

noncomputable section
namespace Singmaster
open OAI.NumberTheory.ABC.Witt

theorem WMatrix.mono {σ α β : Type} {K : Type*} [Field K] {p s J : ℕ}
    [Fact p.Prime] [NeZero s]
    {S : Set (σ → W p s K)} {z : α → σ → W p s K} {L : β → σ →₀ ℕ}
    {h : MvPolynomial σ K} {D d E e : ℝ} {I I' : Finset (σ →₀ ℕ)}
    (u : WMatrix S z L h D E J I I') (hd : d ≤ D) (he : E ≤ e) :
    WMatrix S z L h d e J I I' := by
  obtain ⟨G,hG,ht,ha⟩ := u
  exact ⟨G,fun i r => (hG i r).mono he,
    fun i b => (ht i b).mono hd,fun y hy k hk i => (ha y hy k hk i).mono hd⟩

namespace Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split MvPolynomial
open scoped Classical

variable {K : Type*} [Field K] {p s q t N k J r T θ : ℕ}
variable {a l U : Fin 2 → ℕ} {η : ℝ} {d : Fin k → ℕ}

variable {ρ : ℝ}

def order (ρ : ℝ) (T : ℕ) : ℕ := ⌊ρ*T⌋₊
def sideOrder (k J : ℕ) : ℕ := J/(2*(k+5))

theorem sideOrder_le (k J : ℕ) : (k+5)*sideOrder k J ≤ J :=
  (Nat.mul_le_mul_right _ (show k+5 ≤ 2*(k+5) by omega)).trans (Nat.mul_div_le _ _)

structure Window (j c k T : ℕ) (ρ : ℝ) : Prop where
  positive : 0 < k
  dim : k+5 ≤ T
  small : 40*ρ*budget j c ≤ 1
  large : 2 ≤ ρ*T

theorem Window.margin {j c : ℕ} (u : Window j c k T ρ) :
    ρ/2*T ≤ (order ρ T:ℝ) := by
  unfold order
  linarith [Nat.lt_floor_add_one (ρ*T),u.large]

namespace Shape
variable (h : Shape s q t N a l U η)
include h

theorem plan (u : Window (t+200*q) (wProbeCost s q t) k T ρ) : Plan l η k (t+200*q) (wProbeCost s q t) T (order ρ T) := by
  have ht : 0 < (t+200*q) := by have := h.scale.hq; omega
  refine ⟨h.positive,u.positive,ht,h.hη,h.hη',?_,?_,u.dim⟩
  · exact Nat.le_floor (by push_cast; linarith [u.large])
  · have hh : (order ρ T:ℝ) ≤ ρ*T := Nat.floor_le (by linarith [u.large])
    have hb : 0 ≤ budget (t+200*q) (wProbeCost s q t) := by unfold budget; positivity
    have h₁ := mul_le_mul_of_nonneg_right hh hb
    have h₂ := mul_le_mul_of_nonneg_right u.small (Nat.cast_nonneg (α:=ℝ) T)
    linarith only [h₁,h₂]

theorem ordinary [CharZero K]
    (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (u : Window (t+200*q) (wProbeCost s q t) k T ρ) :
    let J := order ρ T
    let r := sideOrder k J
    LinearIndependent K (ordColumns (truePoint K a l U θ d) (@multi k r) 1 (support₁ l η k (t+200*q) (wProbeCost s q t) T)).col ∧
    LinearIndependent K (ordColumns (truePoint K a l U θ d) (@multi k r) (digits K k ^ ((t+200*q)*(T-2*J))) (support₂ l η k (t+200*q) (wProbeCost s q t) T)).col :=
  h.ranks hN (h.plan u) (sideOrder_le _ _)

theorem prime_certificate [Fact p.Prime] [NeZero s]
    (hp : LargePrime s q N a l U p)
    (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (u : Window (t+200*q) (wProbeCost s q t) k T ρ) :
    let J := order ρ T
    let r := sideOrder k J
    WMatrix (wThrough (substitute (ZMod p) p s k) ⁻¹'
      wCenters p s (ZMod p) sx sg sy (lengths l U))
      (truePoint (W p s (ZMod p)) a l U θ d) (@multi k r)
      (digits (ZMod p) k ^ ((t+200*q)*(T-2*J))) (ρ/2*T*(P p s))
      ((budget (t+200*q) (wProbeCost s q t)+1)*T*(P p s)) J (support₁ l η k (t+200*q) (wProbeCost s q t) T) (support₂ l η k (t+200*q) (wProbeCost s q t) T) := by
  dsimp only
  refine (h.certificate hp hN (h.plan u) (sideOrder_le _ _)).mono ?_ ?_
  · exact mul_le_mul_of_nonneg_right u.margin P_nonneg
  · have horder : order ρ T ≤ T := by have := (h.plan u).order; omega
    have h₁ : (order ρ T:ℝ) ≤ T := by exact_mod_cast horder
    linarith only [mul_le_mul_of_nonneg_right h₁ (P_nonneg (p:=p) (s:=s))]

end Shape
end Probes
end Singmaster
end

end Src149

section Src150

noncomputable section
namespace Singmaster.Probes
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Filter
open scoped Classical

variable {s q t N k T θ : ℕ}
variable {a l U : Fin 2 → ℕ} {η ρ : ℝ} {d : Fin k → ℕ}

theorem eventually_largePrime :
    ∀ᶠ p : ℕ in atTop, LargePrime s q N a l U p := by
  filter_upwards [eventually_ge_atTop
    (N + 10*(lengths l U 1)^2 + wElimCost s q * (a 0+a 1+4*(2*l 1)) + 1)] with p hp
  unfold LargePrime
  omega

theorem exists_sign_moments {Q n : ℕ} (hQ : 2 ≤ Q) (hpow : ∃ b : ℕ, Q = 2^b)
    (hsize : k+5 ≤ Q) (hn : Q^2 ∣ n) :
    ∃ A : Fin n → Vars k → ℤ, (∀ i j, |A i j| = 1) ∧ Polar.Moments A :=
  Polar.signs Q hQ hpow (Vars k) n (card_vars k ▸ hsize) hn

theorem Shape.eventually_polar {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {A : I → Vars k → ℤ} {Q : ℕ} (h : Shape s q t N a l U η)
    (hN : ∑ i : Fin k, θ^i.val*d i = N) (u : Window (t+200*q) (wProbeCost s q t) k T ρ)
    (hQ : 2 ≤ Q) (hA : Polar.Moments A)
    (hbudget : 10000*(budget (t+200*q) (wProbeCost s q t)+1)*(T:ℝ) ≤ (Fintype.card I : ℝ)*Q) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      letI : NeZero s := ⟨by have hs := h.scale.hs; omega⟩
      let J := order ρ T
      let r := sideOrder k J
      PolarWMatrix A (wThrough (substitute (ZMod p) p s k) ⁻¹'
        wCenters p s (ZMod p) sx sg sy (lengths l U))
        (truePoint (W p s (ZMod p)) a l U θ d) (@multi k r)
        (digits (ZMod p) k ^ ((t+200*q)*(T-2*J))) (ρ/2*T*P p s)
        ((s:ℝ)*Q*P p s) J (support₁ l η k (t+200*q) (wProbeCost s q t) T) (support₂ l η k (t+200*q) (wProbeCost s q t) T) := by
  let _ : NeZero s := ⟨by have hs := h.scale.hs; omega⟩
  filter_upwards [eventually_largePrime (s:=s) (q:=q) (N:=N) (a:=a) (l:=l) (U:=U),
    eventually_polarWMatrix_of_wMatrix (α:=Labels U) (β:=Idx k (sideOrder k (order ρ T)))
      (s:=s) hQ hA] with p hp hpolar
  intro hprime
  dsimp only
  have hbd : 0 ≤ (budget (t+200*q) (wProbeCost s q t)+1)*T*P p s := by
    have hz : 0 ≤ budget (t+200*q) (wProbeCost s q t) := by unfold budget; positivity
    exact mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) P_nonneg
  have hb : (budget (t+200*q) (wProbeCost s q t)+1)*T*P p s ≤ (Fintype.card I : ℝ)*Q*(p:ℝ)^(s-1)/10000 := by
    change (budget (t+200*q) (wProbeCost s q t)+1)*T*(p:ℝ)^(s-1) ≤ _
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 10000)).2
    simpa only [mul_assoc, mul_left_comm, mul_comm] using
      mul_le_mul_of_nonneg_right hbudget (pow_nonneg (Nat.cast_nonneg (α:=ℝ) p) (s-1))
  exact @hpolar hprime _ _ _ _ _ _ _ _ _ hbd hb (h.prime_certificate hp hN u)

end Singmaster.Probes
end

end Src150

section Src151

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Filter Probes
open scoped Classical

def cap (s : ℕ) : ℝ := 4 * (s:ℝ)^2

theorem cap_pos (s : ℕ) [NeZero s] : 0 < cap s := by
  unfold cap
  have := NeZero.pos s
  positivity

variable {s q t N k T θ Q : ℕ}
variable {a l U : Fin 2 → ℕ} {η ρ a₀ : ℝ} {d : Fin k → ℕ}

theorem channel_room [NeZero s] (ha : a₀ ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    s*(a₀*x) + s*((s:ℝ)*x) ≤ cap s*x := by
  have hs : (1:ℝ) ≤ s := by exact_mod_cast (NeZero.pos s : 1 ≤ s)
  have hb : (s:ℝ)*a₀ + s*s ≤ cap s := by
    unfold cap
    nlinarith [mul_le_mul_of_nonneg_left (ha.trans hs) (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  simpa only [add_mul,mul_assoc] using mul_le_mul_of_nonneg_right hb hx

theorem channel_total [NeZero s] (a₀ x : ℝ) :
    a₀*x + a₀/cap s*(cap s*x) = 2*a₀*x := by
  rw [←mul_assoc,div_mul_cancel₀ _ (cap_pos s).ne']
  ring

theorem eventually_decoder {I : Type} [Fintype I] [Nonempty I] [DecidableEq I]
    {A : I → Vars k → ℤ} (h : Shape s q t N a l U η)
    (hN : ∑ i : Fin k, θ^i.val*d i = N) (u : Window (t+200*q) (wProbeCost s q t) k T ρ)
    (hQ : 2 ≤ Q) (hA : Polar.Moments A)
    (hbudget : 10000*(budget (t+200*q) (wProbeCost s q t)+1)*(T:ℝ) ≤ (Fintype.card I : ℝ)*Q)
    (ha : 0 < a₀) (ha' : a₀ ≤ 1)
    (hr : 2*a₀*Q*Fintype.card I ≤ ρ/2*T) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      letI : NeZero s := ⟨by have hs := h.scale.hs; omega⟩
      let J := order ρ T
      let r := sideOrder k J
      Robust A (wThrough (substitute (ZMod p) p s k) ⁻¹'
        wCenters p s (ZMod p) sx sg sy (lengths l U))
        (truePoint (W p s (ZMod p)) a l U θ d) (@multi k r)
        (digits (ZMod p) k ^ ((t+200*q)*(T-2*J))) J (support₁ l η k (t+200*q) (wProbeCost s q t) T) (support₂ l η k (t+200*q) (wProbeCost s q t) T)
        (cap s*Q*P p s) (a₀*Q*P p s) (a₀/cap s) := by
  let _ : NeZero s := ⟨by have hs := h.scale.hs; omega⟩
  filter_upwards [h.eventually_polar hN u hQ hA hbudget] with p hp
  intro hprime
  dsimp only
  have h₀ := P_nonneg (p:=p) (s:=s)
  have hx := mul_nonneg (Nat.cast_nonneg (α:=ℝ) Q) h₀
  apply robust_of_polar _ _ _ _ (@hp hprime)
  · exact mul_nonneg (mul_nonneg ha.le (Nat.cast_nonneg _)) h₀
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) h₀
  · simpa only [mul_assoc] using channel_room (s:=s) ha' hx
  · rw [mul_assoc a₀, mul_assoc (cap s),channel_total]
    linarith only [mul_le_mul_of_nonneg_right hr h₀]

end Singmaster.Graph
end

end Src151

section Src152

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open Filter Probes
open scoped Classical

structure Calibration (C ρ γ a₀ : ℝ) : Prop where
  gamma_pos : 0 < γ
  gamma_le : γ ≤ 1
  cost : 40000*(C+1)*γ ≤ 1
  aperture_pos : 0 < a₀
  aperture_le : a₀ ≤ 1/4
  room : 8*a₀ ≤ ρ*γ

variable {C ρ γ a₀ : ℝ} {n Q T : ℕ}
theorem calibrated (hC : 0 ≤ C) (hρ : 0 < ρ) :
    Calibration C ρ (1/(40000*(C+10))) (min 1 (ρ/2*(1/(40000*(C+10))))/4) := by
  have hc : 0 < 40000*(C+10) := by positivity
  refine ⟨by positivity,?_,?_,by positivity,?_,?_⟩
  · rw [div_le_iff₀ hc]; linarith
  · rw [←mul_div_assoc,div_le_iff₀ hc]; linarith
  · gcongr; exact min_le_left _ _
  · linarith only [min_le_right (1:ℝ) (ρ/2*(1/(40000*(C+10))))]

def channels (γ : ℝ) (n T : ℕ) : ℕ := ⌊T / (γ*n)⌋₊

theorem Calibration.scale (hc : Calibration C ρ γ a₀) (hn : 0 < n)
    (ht : 2*γ*n ≤ T) :
    2 ≤ channels γ n T ∧
    10000*(C+1)*T ≤ (n:ℝ)*channels γ n T ∧
    2*a₀*channels γ n T*n ≤ ρ/2*T := by
  have hg : 0 < γ*n := mul_pos hc.gamma_pos (by positivity)
  have h₂ : (2:ℝ) ≤ T/(γ*n) := (le_div_iff₀ hg).mpr (by linarith only [ht])
  have hQ : 2 ≤ channels γ n T := Nat.le_floor (by simpa using h₂)
  have hi : (channels γ n T:ℝ)*(γ*n) ≤ T :=
    (le_div_iff₀ hg).mp (Nat.floor_le (by linarith only [h₂]))
  have hj : (T:ℝ) < ((channels γ n T:ℝ)+1)*(γ*n) :=
    (div_lt_iff₀ hg).mp (Nat.lt_floor_add_one _)
  refine ⟨hQ,?_,?_⟩
  · apply le_of_mul_le_mul_left _ hc.gamma_pos
    have hl := mul_le_mul_of_nonneg_right hc.cost (Nat.cast_nonneg T)
    linarith only [hl,hj,ht]
  · apply le_of_mul_le_mul_left _ hc.gamma_pos
    have hx := mul_le_mul_of_nonneg_right hi hc.aperture_pos.le
    have hy := mul_le_mul_of_nonneg_right hc.room (Nat.cast_nonneg T)
    linarith only [hx,hy,mul_nonneg hc.aperture_pos.le (Nat.cast_nonneg (α:=ℝ) T)]

variable {s q t N k θ : ℕ} {a l U : Fin 2 → ℕ} {η : ℝ} {d : Fin k → ℕ}

theorem sign_decoder (h : Shape s q t N a l U η)
    (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (u : Window (t+200*q) (wProbeCost s q t) k T ρ)
    (hc : Calibration (budget (t+200*q) (wProbeCost s q t)) ρ γ a₀)
    (hn : 0 < n) (hn' : (2^(k+5))^2 ∣ n) (ht : 2*γ*n ≤ T) :
    ∃ A : Fin n → Vars k → ℤ, (∀ i j, |A i j| = 1) ∧
      ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
        letI : NeZero s := ⟨by have hs := h.scale.hs; omega⟩
        let J := order ρ T
        let r := sideOrder k J
        let Q := channels γ n T
        Robust A (wThrough (substitute (ZMod p) p s k) ⁻¹'
          wCenters p s (ZMod p) sx sg sy (lengths l U))
          (truePoint (W p s (ZMod p)) a l U θ d) (@multi k r)
          (digits (ZMod p) k ^ ((t+200*q)*(T-2*J))) J (support₁ l η k (t+200*q) (wProbeCost s q t) T) (support₂ l η k (t+200*q) (wProbeCost s q t) T)
          (cap s*Q*P p s) (a₀*Q*P p s) (a₀/cap s) := by
  have h₂ : k+5 < 2^(k+5) := Nat.lt_two_pow_self
  obtain ⟨A,hA,hm⟩ := exists_sign_moments (by omega) ⟨k+5,rfl⟩ h₂.le hn'
  obtain ⟨hQ,hc₁,hc₂⟩ := hc.scale hn ht
  let _ : NeZero n := ⟨hn.ne'⟩
  refine ⟨A,hA,eventually_decoder h hN u hQ hm ?_ hc.aperture_pos ?_ ?_⟩
  · simpa using hc₁
  · linarith only [hc.aperture_le]
  · simpa using hc₂

end Singmaster.Graph
end

end Src152

section Src153

noncomputable section
namespace Singmaster.Graph
open OAI.NumberTheory.ABC.Witt OAI.NumberTheory.ABC.Split
open scoped Classical Matrix

variable {σ : Type} [Fintype σ] {p s q : ℕ} [Fact p.Prime] [NeZero s] {a : ℝ}

omit [NeZero s] in
theorem degreeCap_cast : (degreeCap s q : ℝ) = cap s * q := by
  simp [degreeCap,cap]

omit [NeZero s] in
theorem card_B_pos (ha : 0 ≤ a) : 0 < Fintype.card (BIndex σ s p q a) := by
  unfold BIndex
  rw [Fintype.card_coe]
  exact smallMonomials_card_pos (by positivity)

theorem card_B_le_V (ha : a ≤ 1/4) :
    Fintype.card (BIndex σ s p q a) ≤ Fintype.card (VIndex σ s p q) := by
  unfold BIndex VIndex
  rw [Fintype.card_coe,Fintype.card_coe]
  exact Finset.card_le_card (std_subset ha)

def dimCap (σ : Type) [Fintype σ] (s : ℕ) (a : ℝ) : ℝ :=
  ((cap s+1)/a)^(W₀ σ s)

theorem card_V_le_B (ha : 0 < a) (hq : W₀ σ s ≤ q) :
    (Fintype.card (VIndex σ s p q):ℝ) ≤ dimCap σ s a * Fintype.card (BIndex σ s p q a) := by
  have h₁ : (0:ℝ) < q := by exact_mod_cast (lt_of_lt_of_le slot_card_pos hq)
  have hc := largeMonomials_card_div_smallMonomials_card_le (σ:=σ) (s:=s) (p:=p) ha h₁ (cap_pos s).le
  rw [div_le_iff₀] at hc
  · unfold BIndex VIndex
    rw [Fintype.card_coe,Fintype.card_coe,degreeCap_cast]
    refine hc.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have hd : (Fintype.card (Slot σ s):ℝ)/q ≤ 1 :=
      (div_le_one h₁).mpr (by exact_mod_cast hq)
    exact pow_le_pow_left₀ (div_nonneg (add_nonneg (cap_pos s).le (by positivity)) ha.le)
      (div_le_div_of_nonneg_right (add_le_add le_rfl hd) ha.le) _
  · exact_mod_cast (smallMonomials_card_pos (d:=a*q*(p:ℝ)^(s-1)) (σ:=σ) (s:=s) (p:=p)
      (by positivity))

theorem card_V_bound :
    Fintype.card (VIndex σ s p q) ≤ (degreeCap s q * p^(s-1) + 1)^(W₀ σ s) := by
  have hm (x : VIndex σ s p q) (i : Slot σ s) :
      x.val i < degreeCap s q * p^(s-1) + 1 := by
    have h := mem_largeMonomials.mp x.property
    rw [Finsupp.weight_eq_sum] at h
    simp only [nsmul_eq_mul] at h
    have ha : (x.val i:ℝ) ≤ (degreeCap s q:ℝ)*(p:ℝ)^(s-1) := by
      refine le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (largeWt_one_le i))
        ((Finset.single_le_sum ?_ (Finset.mem_univ i)).trans h)
      intro j _
      exact mul_nonneg (Nat.cast_nonneg _) (zero_le_one.trans (largeWt_one_le _))
    exact Nat.lt_succ_of_le (by exact_mod_cast ha)
  let f : VIndex σ s p q → Slot σ s → Fin (degreeCap s q * p^(s-1) + 1) :=
    fun x i => ⟨x.val i, hm x i⟩
  have hi : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Finsupp.ext fun i => congrArg Fin.val (congrFun h i))
  simpa only [Fintype.card_fun,Fintype.card_fin,W₀] using Fintype.card_le_of_injective f hi

theorem card_V_pow (hp : degreeCap s q < p) :
    Fintype.card (VIndex σ s p q) ≤ p^(s*W₀ σ s) := by
  have h : degreeCap s q * p^(s-1) < p * p^(s-1) :=
    Nat.mul_lt_mul_of_pos_right hp (by have := (Fact.out : p.Prime).pos; positivity)
  rw [←pow_succ',Nat.sub_add_cancel (NeZero.pos s)] at h
  rw [pow_mul]
  exact card_V_bound.trans (Nat.pow_le_pow_left h _)

variable {I α β : Type} [Fintype I] [DecidableEq I]
variable {A : I → σ → ℤ} {S : Set (σ → W p s (ZMod p))}
variable {z : α → σ → W p s (ZMod p)} {L : β → σ →₀ ℕ}
variable {h : MvPolynomial σ (ZMod p)} {J : ℕ} {T₁ T₂ : Finset (σ →₀ ℕ)}

theorem robust_std (H : Robust A S z L h J T₁ T₂ (cap s*q*P p s) (a*q*P p s) (a/cap s)) :
    Robust A S z L h J T₁ T₂ ((degreeCap s q:ℝ)*(p:ℝ)^(s-1)) (a*q*(p:ℝ)^(s-1)) (a/cap s) := by
  rw [degreeCap_cast]
  exact H

end Singmaster.Graph
end

end Src153

section Src154

noncomputable section
namespace Singmaster.Graph
open MvPolynomial
open scoped Classical
variable {σ τ R : Type*} [CommRing R] {s : ℕ}

theorem trunc_C [NeZero s] (c : R) : trunc s (C (σ:=σ) c) = C c := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_trunc,coeff_C]
  by_cases h : 0 = m
  · subst m; simp [NeZero.pos s]
  · simp [h]

theorem trunc_sub (s : ℕ) (P Q : MvPolynomial σ R) :
    trunc s (P-Q) = trunc s P - trunc s Q := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_sub,coeff_trunc]
  split <;> simp

theorem trunc_add (s : ℕ) (P Q : MvPolynomial σ R) :
    trunc s (P+Q) = trunc s P + trunc s Q := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_add_apply,coeff_trunc]
  split <;> simp

theorem trunc_sum {ι : Type*} (s : ℕ) (S : Finset ι) (P : ι → MvPolynomial σ R) :
    trunc s (∑ i ∈ S, P i) = ∑ i ∈ S, trunc s (P i) := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_sum_apply,coeff_trunc]
  split <;> simp_all

theorem trunc_C_mul (s : ℕ) (c : R) (P : MvPolynomial σ R) :
    trunc s (C c*P) = C c*trunc s P := by
  apply MvPolynomial.ext
  intro m
  simp only [coeff_C_mul_apply,coeff_trunc]
  split <;> simp

theorem trunc_rename (s : ℕ) {e : σ → τ} (he : Function.Injective e) (P : MvPolynomial σ R) :
    trunc s (rename e P) = rename e (trunc s P) := by
  apply MvPolynomial.ext
  intro m
  by_cases h : ∃ n, Finsupp.mapDomain e n = m
  · obtain ⟨n,rfl⟩ := h
    simp only [coeff_trunc,coeff_rename_mapDomain e he, Finsupp.degree_mapDomain]
  · have hx (Q : MvPolynomial σ R) : (rename e Q).coeff m = 0 := by
      by_contra hc
      have hm := mem_support_iff.mpr hc
      rw [support_rename_of_injective he] at hm
      obtain ⟨n,_,hn⟩ := Finset.mem_image.mp hm
      exact h ⟨n,hn⟩
    simp [coeff_trunc,hx]

theorem translate_rename (v : τ → R) (e : σ → τ) (P : MvPolynomial σ R) :
    translate v (rename e P) = rename e (translate (v ∘ e) P) := by
  have h : (translate v).comp (rename e) = (rename e).comp (translate (v ∘ e)) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [translate_X]
  exact DFunLike.congr_fun h P

theorem deg_translate (i : σ) (v : σ → R) (P : MvPolynomial σ R) :
    degreeOf i (translate v P) ≤ degreeOf i P := by
  apply degreeOf_le_iff.mpr
  intro m hm
  have h : hasse m P ≠ 0 := by
    have hj := mem_support_iff.mp hm
    intro e
    change coeff m (translate v P) ≠ 0 at hj
    rw [coeff_translate,e,map_zero] at hj
    contradiction
  obtain ⟨n,hn⟩ := support_nonempty.mpr h
  have hm' := monomial_le_degreeOf i (mem_support_of_mem_support_hasse hn)
  simpa only [Finsupp.add_apply] using (Nat.le_add_left (m i) (n i)).trans hm'

def axis (i j : Fin 2) : Fin 4 := finProdFinEquiv (i,j)
def axisInv (x : Fin 4) : Fin 2 × Fin 2 := finProdFinEquiv.symm x

@[simp] theorem axisInv_axis (i j : Fin 2) : axisInv (axis i j) = (i,j) :=
  finProdFinEquiv.symm_apply_apply _

@[simp] theorem axis_axisInv (x : Fin 4) : axis (axisInv x).1 (axisInv x).2 = x :=
  finProdFinEquiv.apply_symm_apply _

theorem axis_inj (i : Fin 2) : Function.Injective (axis i) :=
  fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

theorem axis_disjoint {i i' : Fin 2} (h : i ≠ i') (j j' : Fin 2) :
    axis i j ≠ axis i' j' :=
  fun e => h (congrArg Prod.fst (finProdFinEquiv.injective e))

theorem deg_axis {i i' : Fin 2} (h : i ≠ i') (j : Fin 2) (P : MvPolynomial (Fin 2) R) :
    degreeOf (axis i j) (rename (axis i') P) = 0 := by
  by_contra hh
  obtain ⟨j',_,hj'⟩ := Finset.mem_image.mp
    (vars_rename (axis i') P (mem_vars_iff_degreeOf_ne_zero.mpr hh))
  exact axis_disjoint h j j' hj'.symm

end Singmaster.Graph
end

end Src154

section Src155

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt
open OAI.NumberTheory.Transcendence.MatrixApprox
open Real (exp)
open scoped Classical

variable {R S K σ : Type} [CommRing R] [CommRing S] [Field K]
variable [Fintype σ] {m ν b p s q E : ℕ}
  [NeZero s] [Fact p.Prime] {a ω : ℝ}

namespace Axis

structure Op (R : Type) where
  num : R
  den : R
  width : ℕ
  coeff : ℕ → R

namespace Op

def mat (A : Op R) (m ν : ℕ) : Matrix (Hermite.Slot m ν) (Hermite.Slot m ν) R :=
  clear A.width A.coeff A.num A.den

def plain (n d : R) : Op R := ⟨n,d,1,fun _ => 1⟩

structure Small (A : Op R) (m ν : ℕ) (T W : ℝ) : Prop where
  den : A.den ≠ 0
  width : 0 < A.width
  start : A.coeff 0 = 1
  trunc : A.width ≤ ν
  nonneg : 0 ≤ T
  size : m ≤ exp T
  numerator : ∀ f : R →+* ℂ, ‖f A.num‖ ≤ exp T
  denominator : ∀ f : R →+* ℂ, ‖f A.den‖ ≤ exp T
  weights : ∀ (f : R →+* ℂ) (l : ℕ), l < A.width → ‖f (A.coeff l)‖ ≤ exp W

theorem design [CharZero K] (f : R →+* K) (hf : Function.Injective f)
    {A : Op R} {T W : ℝ} (h : A.Small m ν T W) :
    Design (A.mat m ν) (W + 6*m*ν*(T+1)) := by
  refine Design.mk' (clear_det f (fun _ _ h' => Fin.ext (Nat.cast_injective h')) ?_
    h.width h.start) (clear_cost h.nonneg h.size h.numerator h.denominator h.weights h.trunc)
  rw [← outerBase_map_zero f]
  exact hf.ne h.den

theorem plain_map (f : R →+* S) {n d : R} {z : S} (hz : f n = f d * z) :
    ((plain n d).mat m ν).map f = (f d)^(m*ν) • Hermite.matrix z := by
  exact clear_simulate f hz (z':=z) (b:=1) (w:=fun _ => 1)
    (by simp) (by intro l hl; obtain rfl : l = 0 := (by omega); simp)

theorem simulate (f : R →+* S) {A : Op R} {n d : R} {u v : S}
    (hA : f A.num = f A.den * u) (hn : f n = f d * v)
    (hd : IsUnit (f d)) (he : IsUnit (f A.den))
    (hz : (v-u)^A.width = 0) (hc : ∀ l < A.width, f (A.coeff l) = (v-u)^l) :
    Models f (A.mat m ν) ((plain n d).mat m ν) := by
  have hh := hd.pow (m*ν)
  refine ⟨f A.den ^ (m*ν) * (↑hh.unit⁻¹:S), (he.pow _).mul (Units.isUnit _),?_⟩
  rw [plain_map f hn,mat,clear_simulate f hA hz hc,smul_smul,mul_assoc]
  have hi : (↑hh.unit⁻¹:S) * f d ^ (m*ν) = 1 := hh.unit.inv_mul
  rw [hi,mul_one]

variable {ε : ℝ}

theorem plain_sends {u : W p s (ZMod p) → G σ s (W p s (ZMod p))}
    (H : Move q m ν a ω u) (f : R →+* ZMod p) {n d : R}
    (z : W p s (ZMod p)) (hz : f n = f d * W.base z) :
    Sends f (fun j => sectionAt q a (u j.1.val)) (fun j => sectionAt q a (u (z+j.1.val)))
      ((plain n d).mat m ν) (loss σ s a ω) := by
  unfold Sends
  rw [plain_map f hz]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul, ← mul_assoc]
  have h : LowRank (loss σ s a ω * m * ν * Fintype.card (BIndex σ s p q a))
      (discrepancy (fun j : Hermite.Slot m ν => sectionAt q a (u j.1.val))
        (fun j => sectionAt q a (u (z+j.1.val))) (Hermite.matrix (W.base z))) := by
    rw [mul_assoc (loss σ s a ω)]
    exact H z
  convert h.smul ((f d)^(m*ν)) using 1
  ext i j
  simp only [discrepancy_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

theorem sends {u : W p s (ZMod p) → G σ s (W p s (ZMod p))}
    (H : Move q m ν a ω u) (f : R →+* ZMod p) {A : Op R}
    (z : W p s (ZMod p)) (hz : f A.num = f A.den * W.base z)
    (ha : 0 < a) (hq : W₀ σ s ≤ q) (hb : A.width ≤ ε*ν) :
    Sends f (fun j => sectionAt q a (u j.1.val)) (fun j => sectionAt q a (u (z+j.1.val)))
      (A.mat m ν) (loss σ s a ω + dimCap σ s a*ε) := by
  unfold Sends
  rw [mat,map_clear_eq f _ _ hz]
  simp only [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
  have h := corrected_leak_rate (x:=fun j : Hermite.Slot m ν => sectionAt q a (u j.1.val))
    (y:=fun j : Fin m => sectionAt q a (u (z+j.val))) (z:=W.base z)
    (r:=loss σ s a ω) (f ∘ A.coeff) (H z) hb (card_V_le_B ha hq)
  convert h.smul ((f A.den)^(m*ν)) using 1
  ext i j
  simp only [discrepancy_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc]

end Op
end Axis
end Singmaster.Transport
end

end Src155

section Src156

noncomputable section
namespace Singmaster.Transport

open Singmaster.Graph
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt
open MvPolynomial
open scoped Classical

variable {σ R S K : Type} [CommRing R] [CommRing S] [Field K]
variable [Fintype σ] [DecidableEq σ] {ν p s q : ℕ} [NeZero s] [Fact p.Prime]
  {a ω ε : ℝ} {m E : σ → ℕ}

def horizontal (s : ℕ) [NeZero s] (v : σ → R) : G σ s R :=
  ⟨v,0,by simpa using NeZero.pos s⟩

omit [Fintype σ] [DecidableEq σ] in
theorem shift_graph (D : MvPolynomial σ R) (v u : σ → R) :
    graph s D (v+u) = horizontal s v * graph s (translate v D) u := by
  apply G.ext
  · rfl
  · simp only [mul_poly,graph_poly,horizontal,map_zero,zero_add,translate_translate]
    rw [add_comm u v]

theorem graph_from {d m : ℕ} (h : Fit σ s d q m ν a ω) (hp : m ≤ p)
    (g : G σ s (W p s (ZMod p))) (D : MvPolynomial σ (W p s (ZMod p)))
    (i : σ) (hD : D.degreeOf i ≤ d) (v : σ → W p s (ZMod p)) :
    Move q m ν a ω (fun t => g * graph s D (v + Function.update (0 : σ → W p s (ZMod p)) i t)) := by
  simp only [shift_graph,← mul_assoc]
  exact graph_move h hp _ i _ ((deg_translate ..).trans hD) _

namespace Grid

def atNode (x : σ → R) (j : Grid m ν) : σ → R := fun i => (j i).1.val + x i

def rest (i : σ) (o : Other m ν i) (u : σ → R) : σ → R :=
  fun j => if h : j = i then u i else (o ⟨j,h⟩).1.val + u j

omit [Fintype σ] in
theorem cut_from (i : σ) (o : Other m ν i) (j : Hermite.Slot (m i) ν) (u : σ → R) :
    atNode u ((cut m ν i).symm (j,o)) =
    rest i o u + Function.update (0 : σ → R) i (j.1.val:R) := by
  ext k
  by_cases h : k = i
  · subst k
    simp [cut,Equiv.piSplitAt_symm_apply,atNode,rest,add_comm]
  · simp [cut,Equiv.piSplitAt_symm_apply,atNode,rest,h]

omit [Fintype σ] in
theorem cut_to (i : σ) (o : Other m ν i) (j : Hermite.Slot (m i) ν)
    (u : σ → R) (z : R) :
    atNode (Function.update u i (u i + z)) ((cut m ν i).symm (j,o)) =
    rest i o u + Function.update (0 : σ → R) i (z + j.1.val) := by
  ext k
  by_cases h : k = i
  · subst k
    simp [cut,Equiv.piSplitAt_symm_apply,atNode,rest]
    ring
  · simp [cut,Equiv.piSplitAt_symm_apply,atNode,rest,h]

def slide (m : σ → ℕ) (ν : ℕ) (A : σ → Axis.Op R) : Matrix (Grid m ν) (Grid m ν) R :=
  full (fun i => (A i).mat (m i) ν)

theorem slide_design [IsDomain R] [CharZero K] (f : R →+* K) (hf : Function.Injective f)
    {A : σ → Axis.Op R} {T W : σ → ℝ} (h : ∀ i, (A i).Small (m i) ν (T i) (W i)) :
    Design (slide m ν A) (∑ i, (W i + 6*m i*ν*(T i+1))) :=
  full_design (fun i => Axis.Op.design f hf (h i))

theorem slide_models {f : R →+* S} {A C : σ → Axis.Op R}
    (h : ∀ i, Models f ((A i).mat (m i) ν) ((C i).mat (m i) ν)) :
    Models f (slide m ν A) (slide m ν C) := full_models h

def packets (q : ℕ) (a : ℝ) (g : G σ s (W p s (ZMod p)))
    (D : MvPolynomial σ (W p s (ZMod p))) (x : σ → W p s (ZMod p)) (j : Grid m ν) :=
  sectionAt q a (g * graph s D (atNode x j))

def rate (σ : Type) [Fintype σ] (s : ℕ) (a ω ε : ℝ) : ℝ :=
  Fintype.card σ * (loss σ s a ω + dimCap σ s a*ε)

theorem slide_sends (f : R →+* ZMod p) (h : ∀ i, Fit σ s (E i) q (m i) ν a ω)
    (hp : ∀ i, m i ≤ p) (hq : W₀ σ s ≤ q)
    (g : G σ s (W p s (ZMod p))) (D : MvPolynomial σ (W p s (ZMod p)))
    (hD : ∀ i, D.degreeOf i ≤ E i) {x y : σ → W p s (ZMod p)} {A : σ → Axis.Op R}
    (hz : ∀ i, f (A i).num = f (A i).den * W.base (y i - x i))
    (hb : ∀ i, (A i).width ≤ ε * ν) :
    Sends f (packets q a g D x) (packets q a g D y) (slide m ν A) (rate σ s a ω ε) := by
  let t := loss σ s a ω + dimCap σ s a*ε
  have hc : rate σ s a ω ε = ∑ _ : σ, t := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,rate,t]
  rw [hc,slide]
  refine full_sends (f:=f) (A:=fun i => (A i).mat (m i) ν) (t:=fun _ => t)
    (packets q a g D) x y ?_
  intro i u hu o
  have hm := graph_from (h i) (hp i) g D i (hD i) (rest i o u)
  have hx := Axis.Op.sends (A:=A i) hm f (y i-x i) (hz i) (h i).pos hq (hb i)
  have hy : y i = u i + (y i - x i) := by rw [hu,add_sub_cancel]
  rw [hy]
  simp only [packets,cut_to]
  simp only [cut_from]
  exact hx

end Grid
end Singmaster.Transport
end

end Src156

section Src157

noncomputable section
namespace Singmaster.Transport

open Matrix
open OAI.NumberTheory.ABC.Transport

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
  {D E V B : Type} [Fintype D] [Fintype E] [Fintype V] [Fintype B] {r : ℝ}

def shuffle (R : Type) [CommRing R] [DecidableEq D] (e : Equiv.Perm D) : Matrix D D R :=
  (1 : Matrix D D R).submatrix e.symm (Equiv.refl D)

theorem shuffle_design [DecidableEq D] [IsDomain R] (e : Equiv.Perm D) :
    Design (shuffle R e) 0 :=
  Design.one.reindex (Equiv.refl _) e.symm

omit [Fintype V] in
theorem shuffle_sends [DecidableEq D] (f : R →+* K) {x y : D → Matrix V B K}
    (e : Equiv.Perm D) (P : D → Prop)
    (he : ∀ j, ¬ P j → x j = y (e j))
    (h : (Nat.card {i // P i}:ℝ) ≤ r * Fintype.card D) :
    Sends f x y (shuffle R e) r := by
  have h' := Sends.except (y:=y ∘ e) f P he h
  simpa only [Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,
    Equiv.coe_refl,shuffle] using h'.reindex (Equiv.refl _) e.symm

def firstBlock [DecidableEq E] (A : E → Matrix D D R) : Matrix (E × D) (E × D) R :=
  (blockDiagonal A).submatrix (Equiv.prodComm _ _) (Equiv.prodComm _ _)

theorem Design.first [IsDomain R] [DecidableEq E] {A : E → Matrix D D R}
    (h : ∀ i, Design (A i) r) : Design (firstBlock A) r :=
  (Design.block h).reindex (Equiv.prodComm ..) (Equiv.prodComm ..)

theorem Sends.first [DecidableEq E] {A : E → Matrix D D R} {f : R →+* K}
    {x y : E × D → Matrix V B K}
    (h : ∀ i, Sends f (fun j => x (i,j)) (fun j => y (i,j)) (A i) r) :
    Sends f x y (firstBlock A) r :=
  (Sends.block (x:=x ∘ Prod.swap) (y:=y ∘ Prod.swap) h).reindex
    (Equiv.prodComm ..) (Equiv.prodComm ..)

omit [Fintype E] [Fintype D] in
theorem Models.first_copies [DecidableEq E] {A C : Matrix D D R} {f : R →+* S}
    (h : Models f A C) :
    Models f (firstBlock (fun _ : E => A)) (firstBlock (fun _ : E => C)) :=
  (h.copies (E:=E)).reindex (Equiv.prodComm ..) (Equiv.prodComm ..)

omit [Fintype E] [Fintype D] in
theorem firstBlock_map [DecidableEq E] (A : E → Matrix D D R) (f : R →+* S) :
    (firstBlock A).map f = firstBlock (fun e => (A e).map f) := by
  ext i j
  by_cases h : i.1 = j.1 <;> simp [firstBlock,blockDiagonal_apply,h]

end Singmaster.Transport
end

end Src157

section Src158

noncomputable section
namespace Singmaster.Graph
open scoped Classical
open Finset

namespace Array
abbrev Node (m : Fin 4 → ℕ) := (x : Fin 4) → Fin (m x)
abbrev Pair (m : Fin 4 → ℕ) (i : Fin 2) := (r : Fin 2) → Fin (m (axis i r))
abbrev Index (m : Fin 4 → ℕ) := Option (Σ i : Fin 2, Pair m i)
abbrev Box (m : Fin 4 → ℕ) (M : ℕ) := Index m → Fin (M+1)

variable {m : Fin 4 → ℕ} {M : ℕ}

theorem pair_card (i : Fin 2) : Fintype.card (Pair m i) = m (axis i 0) * m (axis i 1) := by
  rw [Fintype.card_pi,Fin.prod_univ_two,Fintype.card_fin,Fintype.card_fin]

theorem box_card :
    Fintype.card (Box m M) =
      (M+1)^((∑ i : Fin 2, m (axis i 0) * m (axis i 1))+1) := by
  rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_option,Fintype.card_sigma]
  simp only [pair_card]

def part (j : Node m) (i : Fin 2) : Pair m i := fun r => j (axis i r)
def chosen (j : Node m) : Finset (Index m) :=
  insert none (univ.image fun i => some (Sigma.mk i (part j i)))

theorem card_chosen (j : Node m) : (chosen j).card ≤ 3 := by
  apply (card_insert_le _ _).trans
  exact Nat.succ_le_succ (card_image_le.trans_eq (by simp))

@[simp] theorem none_chosen (j : Node m) : none ∈ chosen j := mem_insert_self _ _

@[simp] theorem some_chosen (j : Node m) (i : Fin 2) (b : Pair m i) :
    some (Sigma.mk i b) ∈ chosen j ↔ b = part j i := by
  simp only [chosen,mem_insert,Option.some_ne_none,false_or,mem_image,mem_univ,true_and,
    Option.some.injEq]
  constructor
  · rintro ⟨k,h⟩
    obtain rfl : k = i := congrArg Sigma.fst h
    exact eq_of_heq (Sigma.mk.inj_iff.mp h).2.symm
  · rintro rfl
    exact ⟨i,rfl⟩

def zeroAt (b : Index m) (M : ℕ) : Finset (Box m M) := univ.filter fun a => a b = 0
def bad (j : Node m) (M : ℕ) : Finset (Box m M) := (chosen j).biUnion fun b => zeroAt b M
def shift (j : Node m) (M : ℕ) : Equiv.Perm (Box m M) :=
  Equiv.subRight (fun b => if b ∈ chosen j then 1 else 0)

theorem zeroAt_bound (b : Index m) (M : ℕ) :
    (zeroAt b M).card*(M+1) ≤ Fintype.card (Box m M) := by
  let f : ↥(zeroAt b M) × Fin (M+1) → Box m M :=
    fun x => Function.update x.1.val b x.2
  have hi : Function.Injective f := by
    rintro ⟨x,u⟩ ⟨y,v⟩ he
    have h (t : Index m) := congrFun he t
    simp only [f] at h
    apply Prod.ext
    · apply Subtype.ext
      funext t
      by_cases ht : t = b
      · subst t
        exact (mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm
      · simpa [Function.update_of_ne ht] using h t
    · simpa using h b
  simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective f hi

theorem bad_bound (j : Node m) (M : ℕ) :
    (bad j M).card*(M+1) ≤ 3*Fintype.card (Box m M) := by
  unfold bad
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [Finset.sum_mul]
  exact (sum_le_card_nsmul (chosen j) _ _ (fun b _ => zeroAt_bound b M)).trans
    (Nat.mul_le_mul_right _ (card_chosen j))

theorem bad_real_bound {δ : ℝ} (h : 3 ≤ δ*(M+1)) (j : Node m) :
    ((bad j M).card:ℝ) ≤ δ * Fintype.card (Box m M) := by
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < M+1 by positivity)
  have h' : ((bad j M).card:ℝ)*(M+1) ≤ 3*Fintype.card (Box m M) := by
    exact_mod_cast bad_bound j M
  exact h'.trans ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans_eq (by ring))

theorem val_shift {j : Node m} {a : Box m M} (ha : a ∉ bad j M) (b : Index m) :
    ((a b).val:ℤ) - ((shift j M a b).val:ℤ) = if b ∈ chosen j then 1 else 0 := by
  simp only [shift,Equiv.subRight_apply,Pi.sub_apply]
  split
  · rename_i hb
    have hx : a b ≠ 0 := fun e => ha <|
      mem_biUnion.mpr ⟨b,hb,mem_filter.mpr ⟨mem_univ _,e⟩⟩
    rw [Fin.val_sub_one_of_ne_zero hx]
    have h := Fin.val_ne_of_ne hx
    simp only [Fin.val_zero] at h
    omega
  · simp

end Array
end Singmaster.Graph
end

end Src158

section Src159

noncomputable section
namespace Singmaster.Graph
open scoped Classical
open MvPolynomial
namespace Array

variable {m : Fin 4 → ℕ} {M s : ℕ} {R S : Type*} [CommRing R] [CommRing S]

def node (j : Node m) : Fin 4 → R := fun x => (j x).val
def foot {i : Fin 2} (b : Pair m i) : Fin 2 → R := fun x => (b x).val

def bump (i : Fin 2) (P : MvPolynomial (Fin 2) R) (b : Pair m i) :
    MvPolynomial (Fin 4) R :=
  rename (axis i) (translate (-foot b) P)

theorem map_bump (f : R →+* S) (i : Fin 2) (P : MvPolynomial (Fin 2) R) (b : Pair m i) :
    MvPolynomial.map f (bump i P b) = bump i (MvPolynomial.map f P) b := by
  have he : f ∘ (-foot b) = -foot b := by funext r; simp [foot]
  rw [bump,map_rename,map_translate,he,bump]

def form (c d : R) (D : Fin 2 → MvPolynomial (Fin 2) R) (a : Box m M) :
    MvPolynomial (Fin 4) R :=
  C c * (C ((a none).val * d) + ∑ i, ∑ b : Pair m i,
    C ((a (some ⟨i,b⟩)).val:R) * bump i (D i) b)

theorem map_form (f : R →+* S) (c d : R) (D : Fin 2 → MvPolynomial (Fin 2) R)
    (a : Box m M) :
    MvPolynomial.map f (form c d D a) =
      form (f c) (f d) (fun i => MvPolynomial.map f (D i)) a := by
  simp only [form,map_mul,map_add,map_sum,map_C,map_natCast,map_bump]

theorem coeff_drop {a : Box m M} {j : Node m} (ha : a ∉ bad j M) (b : Index m) :
    ((a b).val:R) - ((shift j M a b).val:R) = if b ∈ chosen j then 1 else 0 := by
  simpa only [Int.cast_sub, Int.cast_natCast,apply_ite (Int.cast (R:=R)),Int.cast_one,Int.cast_zero]
    using congrArg (Int.cast (R:=R)) (val_shift ha b)

theorem form_drop (c d : R) (D : Fin 2 → MvPolynomial (Fin 2) R)
    {a : Box m M} {j : Node m} (ha : a ∉ bad j M) :
    form c d D a - form c d D (shift j M a) =
      C c * (C d + ∑ i, bump i (D i) (part j i)) := by
  unfold form
  rw [← mul_sub,add_sub_add_comm,← map_sub,←sub_mul,coeff_drop ha,ite_eq_left (none_chosen j),one_mul,
    ← Finset.sum_sub_distrib]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul, ← map_sub,coeff_drop ha,some_chosen]
  simp

theorem bump_at (i : Fin 2) (P : MvPolynomial (Fin 2) R) (j : Node m) (z : Fin 4 → R) :
    translate (node j + z) (bump i P (part j i)) =
      rename (axis i) (translate (z ∘ axis i) P) := by
  have h : (node j + z) ∘ axis i + -foot (part j i) = z ∘ axis i := by
    funext r
    simp only [Function.comp_apply,Pi.add_apply,Pi.neg_apply,node,foot,part]
    abel
  rw [bump,translate_rename,translate_translate,h]

theorem seam [NeZero s] (c d : R) (D : Fin 2 → MvPolynomial (Fin 2) R)
    (z : Fin 4 → R) (y : Fin 2 → R)
    (hy : ∀ i, trunc s (translate (z ∘ axis i) (D i)) = C (y i))
    {a : Box m M} {j : Node m} (ha : a ∉ bad j M) :
    graph s (form c d D a) (node j + z) =
      graph s (form c d D (shift j M a)) (node j + z) * tau (c * (d + ∑ i, y i)) := by
  apply G.ext
  · simp
  simp only [graph_poly,mul_poly,tau_u,translate_zero,AlgHom.id_apply,tau_poly]
  rw [←sub_eq_iff_eq_add',←trunc_sub,← map_sub,form_drop c d D ha]
  simp only [map_mul,translate_C,map_add,map_sum,trunc_C_mul,trunc_add,trunc_sum,trunc_C,bump_at,
    trunc_rename s (axis_inj _),hy,rename_C]

theorem degree_form (c d : R) {D : Fin 2 → MvPolynomial (Fin 2) R}
    {E : Fin 4 → ℕ} (h : ∀ i r, degreeOf r (D i) ≤ E (axis i r)) (a : Box m M) (x : Fin 4) :
    degreeOf x (form c d D a) ≤ E x := by
  unfold form
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C,zero_add]
  refine (degreeOf_add_le _ _ _).trans (max_le ?_ ((degreeOf_sum_le _ _ _).trans ?_))
  · rw [degreeOf_C]; exact Nat.zero_le _
  apply Finset.sup_le_iff.mpr
  intro i _
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le_iff.mpr ?_)
  intro b _
  refine (degreeOf_mul_le _ _ _).trans ?_
  rw [degreeOf_C,zero_add,bump]
  generalize he : axisInv x = p
  obtain ⟨i',r⟩ := p
  have hx : axis i' r = x := by simpa [he] using axis_axisInv x
  rw [←hx]
  by_cases hi : i' = i
  · subst i'
    rw [degreeOf_rename_of_injective (axis_inj i)]
    exact (deg_translate r _ _).trans (h i r)
  · rw [deg_axis hi]
    exact Nat.zero_le _

theorem degree_map_form (f : R →+* S) (c d : R) {D : Fin 2 → MvPolynomial (Fin 2) R}
    {E : Fin 4 → ℕ} (h : ∀ i r, degreeOf r (D i) ≤ E (axis i r)) (a : Box m M) (x : Fin 4) :
    degreeOf x (MvPolynomial.map f (form c d D a)) ≤ E x := by
  apply degreeOf_le_iff.mpr
  intro n hn
  exact degreeOf_le_iff.mp (degree_form c d h a x) n (support_map_subset f _ hn)

end Array
end Singmaster.Graph
end

end Src159
