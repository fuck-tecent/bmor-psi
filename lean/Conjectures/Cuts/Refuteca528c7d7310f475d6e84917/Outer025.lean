import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer016
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer023
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer024

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src232

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin k → ℕ} {N θ : ℕ}
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t c₀ R₀ : ℕ} {α β ε : ℝ} {D : Roots.Plan (Fin R₀) k}
variable {K : Type} [Field K] [NumberField K]

namespace Window
variable (h : Window s q t c₀ η α β ε D)
include h

theorem log_x (i : Fin 2) (u : Fin (D.U i)) :
    log (1+((D.a i:ℝ)+u.val)) ≤ (1+2*ε)*D.L / (D.l i:ℝ) := by
  have hl : 0 < (D.l i:ℝ) := by exact_mod_cast h.shape.positive i
  have hc : D.l i ≤ D.K := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · exact h.sorted.le
    · exact le_rfl
  have hm : 1 ≤ (D.K:ℝ) := by exact_mod_cast (h.shape.positive i).trans_le hc
  have hs : log 2 * (D.l i:ℝ) ≤ ε*D.L := by
    rw [mul_comm]
    apply LE.le.trans _ h.small
    exact mul_le_mul (by exact_mod_cast hc)
      (log_le_log (by norm_num) (by linarith)) (log_nonneg (by norm_num)) (by positivity)
  have hu : (u.val:ℝ) ≤ D.a i := by exact_mod_cast
    (u.isLt.le.trans ((Nat.le_add_left _ _).trans (D.ha i)))
  refine (log_le_log (by positivity) (show _ ≤ 2*(2+(D.a i:ℝ)) by linarith)).trans ?_
  rw [log_mul (by norm_num) (by positivity),le_div_iff₀ hl]
  linarith only [hs,(le_div_iff₀ hl).mp (h.rows i)]

theorem true_rates (hε : 0 ≤ ε) (hεη : ε ≤ η) (hk : 0 < k) (u : Labels D.U)
    (v : Vars k) :
    log (1+‖truePoint ℂ D.a D.l D.U D.θ D.d u v‖) ≤
      tgt D.l η k none v * ((1+((k:ℝ)+2)*ε)*D.L) := by
  have hL : 0 ≤ D.L := zero_le_one.trans h.big
  have hd : 1+2*ε ≤ 1+((k:ℝ)+2)*ε := by nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  have hrest (n : ℕ) (hn : log (2+(n:ℝ)) ≤ (1/(k:ℝ)+ε)*D.L) :
      log (1+‖(n:ℂ)‖) ≤ (k:ℝ)⁻¹ * ((1+((k:ℝ)+2)*ε)*D.L) := by
    rw [Complex.norm_natCast,← mul_assoc]
    refine (log_le_log (by positivity) (by linarith : 1+(n:ℝ) ≤ 2+n)).trans (hn.trans ?_)
    apply mul_le_mul_of_nonneg_right _ hL
    have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
    rw [inv_mul_eq_div]
    field_simp
    linarith
  rcases v with ((i|i)|(_|i))
  · change log (1+‖(D.a i:ℂ)+(u i).val‖) ≤ (D.l i:ℝ)⁻¹ * _
    rw [← Nat.cast_add,Complex.norm_natCast,Nat.cast_add,inv_mul_eq_div]
    exact (h.log_x i (u i)).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hd hL) (by positivity))
  · change log (1+‖(trueY _ _ _ (u i).val:ℂ)‖) ≤ 2*η*_
    rw [Complex.norm_natCast,← mul_assoc]
    let n := trueY (D.a i) (D.l i) (D.U i) (u i).val
    refine (log_le_log (by positivity) (by linarith : 1+(n:ℝ) ≤ 2+n)).trans
      ((h.y i _ (u i).isLt).trans (mul_le_mul_of_nonneg_right ?_ hL))
    exact (show η+ε ≤ 2*η by linarith).trans
      (le_mul_of_one_le_right (by linarith) (by linarith))
  · exact hrest _ h.theta
  · exact hrest _ (h.digit i)

theorem true_arch (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100) (u : Labels D.U)
    (z : Corner D.U D.l η k r B C₀ T) :
    AtCost (truePoint ℂ D.a D.l D.U D.θ D.d u) (corners rectPoly rectPoly rectPoly probe₁ z)
      ((((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5) * D.L) := by
  have hL := zero_le_one.trans h.big
  refine (first_stack hP h.shape.increments hr (by positivity)
    (h.true_rates hε hεη hP.hk u) z).mono ?_
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (savings hP (by positivity) hsmall) hL

theorem true_arch_place (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100) (v : InfinitePlace K) (u : Labels D.U)
    (z : Corner D.U D.l η k r B C₀ T) (m : Vars k →₀ ℕ) :
    v (↑((translate (truePoint (𝓞 K) D.a D.l D.U D.θ D.d u)
      (corners rectPoly rectPoly rectPoly probe₁ z)).coeff m) : K) ≤
      exp ((((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5) * D.L) := by
  apply AtCost.embedding
  rw [truePoint_map]
  simpa only [corners,map_mul,map_rectPoly,map_probe₁] using
    h.true_arch hP hr hε hεη hsmall u z

end Window

end Singmaster.Roots
end

end Src232

section Src233

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin k → ℕ} {N θ : ℕ}
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t c₀ R₀ : ℕ} {α β ε : ℝ} {D : Roots.Plan (Fin R₀) k}
variable {K : Type} [Field K] [NumberField K]

variable {X Y E F A I W : Type} {δ γ ξ : ℝ}
variable (f : E → X) (g : F → Y)

omit [NumberField K] in
theorem mask_bound (M : Matrix F E (𝓞 K)) (v : InfinitePlace K)
    (hM : ∀ i j, v (↑(M i j) : K) ≤ exp δ) (x : X × E × F × Y) :
    v (↑(maskCarrier f g M x) : K) ≤ exp δ := by
  unfold maskCarrier
  split
  · exact hM _ _
  · simp [le_of_lt (exp_pos δ)]

omit [NumberField K] in
theorem jet_bound (M : A → Matrix F E (𝓞 K)) (v : InfinitePlace K)
    (hM : ∀ a i j, v (↑(M a i j) : K) ≤ exp δ)
    (z : A → Vars k → 𝓞 K) (ord : I → Vars k →₀ ℕ)
    (P : W → MvPolynomial (Vars k) (𝓞 K))
    (hP : ∀ a u m, v (↑((translate (z a) (P u)).coeff m) : K) ≤ exp γ)
    (i : A × I) (x : (X × E × F × Y) × W) :
    v (castRows (maskJet z ord f g M P) i x) ≤ exp (δ+γ) := by
  change v ((algebraMap (𝓞 K) K) (maskCarrier f g (M i.1) x.1 *
    (translate (z i.1) (P x.2)).coeff (ord i.2))) ≤ _
  rw [map_mul,map_mul,exp_add]
  exact mul_le_mul (mask_bound f g (M i.1) v (hM i.1) x.1)
    (hP i.1 x.2 (ord i.2)) (by rw [←v.norm_embedding_eq]; exact norm_nonneg _) (exp_pos _).le

variable (D)

omit [NumberField K] in
theorem second_mask (hr : r ≤ sideOrder k J)
    (M : Labels D.U → Matrix F E (𝓞 K)) (i : Dir D.U k r) (x : ((X × E × F × Y) × (Corner D.U D.l η k r B C₀ T))) :
    ∃ z : 𝓞 K, castRows (maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) multi f g M
      (corners rectPoly rectPoly rectPoly (probe₂ J))) i x =
      ((D.N^(B*(T-3*J)):ℕ):K)*z := by
  obtain ⟨z,hz⟩ := jet_divisible (a:=D.a) D.hd hr f g M i x
  refine ⟨z,?_⟩
  rw [castRows,hz]
  simp

theorem second_log :
    log ((D.N^(B*(T-3*J)):ℕ):ℝ) = ((B*(T-3*J):ℕ):ℝ)*D.L := by
  rw [Nat.cast_pow,log_pow]; rfl

theorem price_budgets {ζ Ξ : ℝ} {m₀ : ℕ} (hL : 0 ≤ D.L) (hζ : 0 ≤ ζ*Ξ)
    (hs : δ + m₀*ξ + ζ*Ξ/2 ≤ T*D.L/5) (hB : B*T*D.L ≤ 10*Ξ) :
    δ + ((((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5)*D.L) + m₀*ξ ≤ 10*Ξ ∧
    δ + ((((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5)*D.L) -
      log ((D.N^(B*(T-3*J)):ℕ):ℝ) + m₀*ξ ≤ -ζ*Ξ/2 := by
  have h₁ : ((B*(T-3*J):ℕ):ℝ) ≤ (B:ℝ)*T :=
    by exact_mod_cast Nat.mul_le_mul_left B (Nat.sub_le T (3*J))
  rw [second_log]
  constructor
  · linarith only [hζ,hs,hB,mul_le_mul_of_nonneg_right h₁ hL]
  · linarith only [hs]

namespace Window
variable {D}
variable (h : Window s q t c₀ η α β ε D)
include h

theorem true_mask (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100)
    (M : Labels D.U → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp δ)
    (v : InfinitePlace K) (i : Dir D.U k r) (x : ((X × E × F × Y) × (Corner D.U D.l η k r B C₀ T))) :
    v (castRows (maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) multi f g M
      (corners rectPoly rectPoly rectPoly probe₁)) i x) ≤
      exp (δ + ((((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5)*D.L)) :=
  jet_bound f g M v (hM v) (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) multi _ (h.true_arch_place hP hr hε hεη hsmall v) i x

theorem aux_mask (hr : r ≤ T) (ht : 0 < T)
    (ord : I → Vars k →₀ ℕ) (M : D.Label K → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp γ)
    (v : InfinitePlace K) (i : D.Label K × I) (x : ((X × E × F × Y) × (Corner D.U D.l η k r B C₀ T))) :
    v (castRows (maskJet D.point ord f g M
      (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J))) i x) ≤
      exp (γ + auxFactor k B C₀*T*(auxLoss k D.r η β ε * D.L)) :=
  jet_bound f g M v (hM v) D.point ord _ (h.aux_arch_place (J:=J) hr ht v) i x

end Window

end Singmaster.Roots
end

end Src233

section Src234

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin k → ℕ} {N θ : ℕ}
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

section
variable {z : Vars k → ℂ} {L : ℝ}
variable (hL : 0 ≤ L) (hk : 0 < k) (hdk : log (k:ℝ) ≤ L)
variable (hz : ∀ v, log (1+‖z v‖) ≤ tgt l η k none v * L)

include hL hk hdk hz in
theorem true_digit_cost :
    AtCost z (digitPoly ℂ theta digit) (2*L) := by
  simp only [AtCost,digitPoly,map_sum]
  refine (norm_sum_le ..).trans ?_
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h (i : Fin k) (_ : i ∈ univ) :
      ‖translate z (X theta ^ i.val * X (digit i))‖ ≤ exp L := by
    refine (((AtCost.variable theta (hz theta)).pow i.val).mul
      (AtCost.variable (digit i) (hz (digit i)))).mono ?_
    change _ * ((k:ℝ)⁻¹*L) + (k:ℝ)⁻¹*L ≤ L
    rw [← add_one_mul,← mul_assoc,← div_eq_mul_inv]
    apply mul_le_of_le_one_left hL
    rw [div_le_iff₀ hk',one_mul]
    exact_mod_cast i.isLt
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,two_mul,exp_add]
  exact mul_le_mul_of_nonneg_right ((log_le_iff_le_exp hk').mp hdk) (exp_pos _).le

include hL hz hdk in
theorem both_cost (hP : Probes.Plan l η k B C₀ T J) (u : Probe l η k B C₀ T) :
    AtCost z (probe₁ u - probe₂ J u) ((2*B + 2*budget B C₀)*T*L) := by
  rcases u with a|a
  · rw [show probe₂ (R:=ℂ) J (.inl a : Probe l η k B C₀ T) = 0 from rfl,sub_zero]
    refine (first_cost hL hz _).mono (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) hL)
    unfold budget
    linarith [Nat.cast_nonneg (α:=ℝ) B,Nat.cast_nonneg (α:=ℝ) C₀]
  · have ha : Finsupp.weight (tgt l η k none) a.val ≤ 2*budget B C₀*T := by
      simpa [allow₂,broad,unitCost] using mem_support₂.mp a.property none
    rw [show probe₁ (R:=ℂ) (.inr a : Probe l η k B C₀ T) = 0 from rfl,zero_sub]
    refine ((((true_digit_cost hL hP.hk hdk hz).pow (B*(T-2*J))).mul
      (AtCost.monomial a.val hz)).neg).mono ?_
    have hh : ((B*(T-2*J):ℕ):ℝ) ≤ (B:ℝ)*T :=
      by exact_mod_cast Nat.mul_le_mul_left B (Nat.sub_le T (2*J))
    linarith only [mul_le_mul_of_nonneg_right hh hL,mul_le_mul_of_nonneg_right ha hL]

include hL hz hdk in
theorem both_stack (hP : Probes.Plan l η k B C₀ T J) (hU : ∀ i, (U i:ℝ) ≤ η*l i)
    (hr : r ≤ sideOrder k J) (a : Corner U l η k r B C₀ T) :
    AtCost z (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J) a)
      (3*budget B C₀*T*L) := by
  have hv := true_rect_cost hP.hl hU hP.hη₁ hr hP.hJ hL hz
  refine ((hv a.1).mul ((hv a.2.1).mul
    ((hv a.2.2.1).mul (both_cost hL hdk hz hP a.2.2.2)))).mono ?_
  have hi : 2*(J:ℝ) ≤ T := by exact_mod_cast hP.order
  have hh : 2*(B:ℝ)+3 ≤ budget B C₀ := by
    unfold budget; linarith [Nat.cast_nonneg (α:=ℝ) B,Nat.cast_nonneg (α:=ℝ) C₀]
  have hx := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) T)
  linarith only [mul_le_mul_of_nonneg_right hi hL,mul_le_mul_of_nonneg_right hx hL,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) J) hL]

end

end Singmaster.Roots
end

end Src234

section Src235

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin k → ℕ} {N θ : ℕ}
open Real NumberField
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t c₀ R₀ : ℕ} {α β ε : ℝ} {D : Roots.Plan (Fin R₀) k}
variable {K : Type} [Field K] [NumberField K]

variable {X Y E F A I W : Type} {δ γ ξ : ℝ}
variable (f : E → X) (g : F → Y)

namespace Window
variable (h : Window s q t c₀ η α β ε D)
include h

theorem true_diff_arch (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100) (hk : log (k:ℝ) ≤ D.L) (u : Labels D.U)
    (z : Corner D.U D.l η k r B C₀ T) :
    AtCost (truePoint ℂ D.a D.l D.U D.θ D.d u)
      (corners rectPoly rectPoly rectPoly (probe₁-probe₂ J) z)
      (6*budget B C₀*(T*D.L)) := by
  have hL := zero_le_one.trans h.big
  have he : 0 ≤ ((k:ℝ)+2)*ε := by positivity
  have he' : ((k:ℝ)+2)*ε ≤ 1 := by
    have hb : (1:ℝ) ≤ B := by exact_mod_cast hP.hj
    exact (le_mul_of_one_le_left he hb).trans (hsmall.trans (by norm_num))
  have h₁ : log (k:ℝ) ≤ (1+((k:ℝ)+2)*ε)*D.L :=
    hk.trans (le_mul_of_one_le_left hL (by linarith))
  refine (both_stack (by positivity) h₁ (h.true_rates hε hεη hP.hk u) hP
    h.shape.increments hr z).mono ?_
  have hb : 0 ≤ budget B C₀*T*D.L := by unfold budget; positivity
  linarith only [mul_le_mul_of_nonneg_right he' hb]

theorem true_diff_place (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100) (hk : log (k:ℝ) ≤ D.L)
    (v : InfinitePlace K) (u : Labels D.U)
    (z : Corner D.U D.l η k r B C₀ T) (m : Vars k →₀ ℕ) :
    v (↑((translate (truePoint (𝓞 K) D.a D.l D.U D.θ D.d u)
      (corners rectPoly rectPoly rectPoly (probe₁-probe₂ J) z)).coeff m) : K) ≤
      exp (6*budget B C₀*(T*D.L)) := by
  apply AtCost.embedding
  rw [truePoint_map]
  simpa only [corners,map_mul,map_rectPoly,Pi.sub_apply,map_sub,map_probe₁,map_probe₂] using
    h.true_diff_arch hP hr hε hεη hsmall hk u z

theorem true_diff_mask (hP : Probes.Plan D.l η k B C₀ T J)
    (hr : r ≤ sideOrder k J) (hε : 0 ≤ ε) (hεη : ε ≤ η)
    (hsmall : B*(((k:ℝ)+2)*ε) ≤ 1/100) (hk : log (k:ℝ) ≤ D.L)
    (M : Labels D.U → Matrix F E (𝓞 K))
    (hM : ∀ (v : InfinitePlace K) a i j, v (↑(M a i j) : K) ≤ exp δ)
    (hδ : δ ≤ T*D.L/100)
    (v : InfinitePlace K) (i : Dir D.U k r)
    (x : (X × E × F × Y) × Corner D.U D.l η k r B C₀ T) :
    v (castRows (maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) multi f g M
      (corners rectPoly rectPoly rectPoly (probe₁-probe₂ J))) i x) ≤
      exp ((6*budget B C₀+1)*(T*D.L)) := by
  refine (jet_bound f g M v (hM v) _ multi _ (h.true_diff_place hP hr hε hεη hsmall hk v)
    i x).trans (exp_le_exp.mpr ?_)
  linarith only [hδ,mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (zero_le_one.trans h.big)]

end Window

end Singmaster.Roots
end

end Src235

section Src236

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter

structure Run (s q t k c₀ W₀ n : ℕ) (η ρ γ a₀ B w Aq : ℝ)
    (D : Roots.Plan (Fin (count (volume n B))) k) : Prop where
  bulk : Bulk s q t k c₀ n η ρ γ a₀ B w
  clock : Clock s q t k W₀ n ρ γ B Aq D.L
  window : Roots.Window s q t c₀ η (low (volume n B)) (high (volume n B)) (low (volume n B)) D

def wordAlpha (X : ℝ) (T : ℕ) (H : ℝ) : ℝ := exp (-150*X)*(T*H)
def wordBeta (d T J : ℕ) (H : ℝ) : ℝ :=
  T*H/100 + ((((d*(T-3*J):ℕ):ℝ) - (T:ℝ)/5)*H)

open Probes Graph
variable {s q t k c₀ n W₀ T : ℕ} {η ρ γ a₀ B w Aq H X : ℝ}
variable {D : Roots.Plan (Fin (count (volume n B))) k}

theorem Bulk.instantiate (b : Bulk s q t k c₀ n η ρ γ a₀ B w)
    (hc : ∀ᶠ z : ℝ in atTop, Clock s q t k W₀ n ρ γ B Aq z)
    (ho : ¬ Outer) {P : ℝ → Prop} (hP : ∀ᶠ z : ℝ in atTop, P z) (l₀ : ℕ) :
    ∃ E : Roots.Plan (Fin (count (volume n B))) k,
      Run s q t k c₀ W₀ n η ρ γ a₀ B w Aq E ∧ P E.L ∧ l₀ ≤ E.l 0 := by
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 (hc.and hP)
  obtain ⟨E,hE,hl,hw⟩ := prepare b.setup (low_pos (volume n B)) ho L₀ l₀
  exact ⟨E,⟨b,(hL₀ _ hE).1,hw⟩,(hL₀ _ hE).2,hl⟩

namespace Run
variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B w Aq D)
include u

theorem plan : Probes.Plan D.l η k (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) :=
  u.window.shape.plan u.clock.probes

theorem Hpos : 0 < D.L := zero_lt_one.trans_le u.window.big
theorem Tpos : 0 < (top D.L) := by have := u.clock.probes.dim; omega
theorem Qpos : 2 ≤ (channels γ n (top D.L)) :=
  (u.bulk.fixed.cal.scale u.bulk.hn u.clock.width).1

theorem r_le : (sideOrder k (order ρ (top D.L))) ≤ (top D.L) := by
  have h := sideOrder_le k (order ρ (top D.L))
  have j : (sideOrder k (order ρ (top D.L))) ≤ (order ρ (top D.L)) := (Nat.le_mul_of_pos_left _ (by omega : 0 < k+5)).trans h
  have hj := u.plan.order
  omega

theorem precision (b : Idx k (sideOrder k (order ρ (top D.L)))) :
    bits (volume n B) (top D.L) ≤ D.r*((order ρ (top D.L))+1-(multi b).degree) := by
  rw [u.window.precision]
  exact u.clock.local_precision.trans
    (Nat.mul_le_mul_left _ (Nat.sub_le_sub_left (multi_degree_le b) _))

omit u in
theorem dim_lower : 0 < (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L))))) := by
  rw [card_dir]
  exact Nat.mul_pos (Nat.mul_pos (D.hU _) (D.hU _)) (pow_pos (by omega) _)

theorem dim :
    ((commonBox D.l k (D₀ q t) (wProbeCost s q t) (top D.L)).card:ℝ) ≤ exp n*(Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L))))) := by
  have h := scaled_card u.clock.probes u.bulk.fixed.hη u.window.lower
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right u.bulk.dim (by positivity)

theorem log_dim :
    log (commonBox D.l k (D₀ q t) (wProbeCost s q t) (top D.L)).card ≤ log (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L))))) + n := by
  by_cases h : (commonBox D.l k (D₀ q t) (wProbeCost s q t) (top D.L)).card = 0
  · rw [h,Nat.cast_zero,log_zero]
    exact add_nonneg (log_natCast_nonneg _) (by positivity)
  have hd : (0:ℝ) < (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L))))) := by exact_mod_cast (dim_lower (D:=D) (ρ:=ρ))
  refine (log_le_log (by positivity) u.dim).trans_eq ?_
  rw [log_mul (exp_pos _).ne' hd.ne',log_exp,add_comm]

theorem ord : ((((order ρ (top D.L))+1)^(k+5):ℕ):ℝ) ≤ exp n*(((sideOrder k (order ρ (top D.L)))+1)^(k+5):ℕ) := by
  refine (Nat.cast_le.mpr (order_card_le k (order ρ (top D.L)))).trans ?_
  rw [Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right u.bulk.ord (by positivity)

theorem support {R : Type} [CommRing R] (i : Corner D.U D.l η k (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L)) :
    (Price.corners rectPoly rectPoly rectPoly (probe₁ (R:=R)-probe₂ (order ρ (top D.L))) i).support ⊆
      commonBox D.l k (D₀ q t) (wProbeCost s q t) (top D.L) :=
  diff_support u.plan.hl u.window.shape.extra_le u.r_le u.Tpos i
end Run
end Singmaster.Roots.Timing
end

end Src236

section Src237

noncomputable section
namespace Singmaster.Transport
open MvPolynomial Singmaster.Graph OAI.NumberTheory.Transcendence.PolyAction
open scoped Pointwise

variable {σ : Type*} [Fintype σ] {s L M c₀ C N : ℕ} [NeZero s]

abbrev Index (σ : Type*) (s : ℕ) := Mon σ (s-1)

def evalPower (u : σ → ℤ) (m : σ →₀ ℕ) : ℤ := m.prod fun i n => u i ^ n

omit [NeZero s] in
theorem coeff_translate_sum {p : MvPolynomial σ ℤ} (hp : p.totalDegree < s) (u : σ → ℤ)
    (a : Index σ s) :
    (translate u p).coeff a.val = ∑ b : Index σ s,
      ((b.val.choose a.val : ℤ)*p.coeff b.val) * evalPower u (b.val-a.val) := by
  have he : p = ∑ b : Index σ s, monomial b.val (p.coeff b.val) := by
    simpa [fromCoeffs_apply,coeffVec_apply] using
      (fromCoeffs_coeffVec (Nat.le_sub_one_of_lt hp)).symm
  conv_lhs => rw [he, map_sum, coeff_sum_apply]
  simp only [coeff_translate_monomial,evalPower]

omit [Fintype σ] [NeZero s] in
theorem deg_decomp {a b : Index σ s} (h : a.val ≤ b.val) :
    s-a.val.degree = s-b.val.degree + (b.val-a.val).degree := by
  have hd : (b.val-a.val).degree + a.val.degree = b.val.degree := by
    rw [← map_add, tsub_add_cancel_of_le h]
  have := b.le
  omega

omit [Fintype σ] in
theorem evalPower_scale (d : ℤ) (u : σ → ℤ) (m : σ →₀ ℕ) :
    evalPower (fun i => d*u i) m = d^m.degree * evalPower u m := by
  simp only [evalPower, Finsupp.prod, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum,Finsupp.degree_apply]

def dilation (d : ℤ) (g : G σ s ℤ) : G σ s ℤ :=
  ofEntry (fun r => d^step r * entry g r)

theorem entry_dilation (d : ℤ) (g : G σ s ℤ) (r : Root σ s) :
    entry (dilation d g) r = d^step r * entry g r := by rw [dilation,entry_ofEntry]

theorem dilation_u (d : ℤ) (g : G σ s ℤ) :
    (dilation d g).u = fun i => d*g.u i := by
  funext i; simpa [step] using entry_dilation d g (.inl i)

theorem dilation_poly (d : ℤ) (g : G σ s ℤ) (a : Index σ s) :
    (dilation d g).poly.coeff a.val = d^(s-a.val.degree) * g.poly.coeff a.val :=
  entry_dilation d g (.inr a)

theorem dilation_translate (d : ℤ) (g h : G σ s ℤ) (a : Index σ s) :
    (translate (dilation d h).u (dilation d g).poly).coeff a.val =
      d^(s-a.val.degree)*(translate h.u g.poly).coeff a.val := by
  rw [coeff_translate_sum (dilation d g).degree_lt _ a,coeff_translate_sum g.degree_lt _ a,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hab : a.val ≤ b.val
  · rw [dilation_poly _ _ b, dilation_u, evalPower_scale, deg_decomp hab, pow_add]
    ring
  · simp [Finsupp.choose_eq_zero_iff.mpr hab]

theorem dilation_mul (d : ℤ) (g h : G σ s ℤ) :
    dilation d (g*h) = dilation d g * dilation d h := by
  apply entry_injective
  funext r
  cases r with
  | inl i => simp [dilation_u, mul_add]
  | inr a =>
    simp only [entry_inr, dilation_poly _ _ a, mul_poly, coeff_add_apply,
      dilation_translate _ _ _ a, mul_add]

@[simp] theorem dilation_one (d : ℤ) : dilation d (1 : G σ s ℤ) = 1 := by
  apply entry_injective; funext r; simp [entry_dilation,entry_one]

theorem dilation_comp (d e : ℤ) (g : G σ s ℤ) :
    dilation d (dilation e g) = dilation (d*e) g := by
  apply entry_injective; funext r; simp [entry_dilation,mul_pow,mul_assoc]

theorem exists_undilate {g : G σ s ℤ} (hg : reduce (L^s) g = 1) :
    ∃ x : G σ s ℤ, dilation (L:ℤ) x = g := by
  have hd (r : Root σ s) : (L:ℤ)^step r ∣ entry g r := by
    have h := (reduce_one_iff ..).mp hg r
    rw [Nat.cast_pow] at h
    exact (pow_dvd_pow _ (step_le r)).trans h
  choose a ha using hd
  refine ⟨ofEntry a,entry_injective ?_⟩
  funext r
  rw [entry_dilation,entry_ofEntry,← ha]

theorem undilate_bound {g : G σ s ℤ} (hL : 0 < L)
    (hg : Bounded M (dilation (L:ℤ) g)) : Bounded (M/L+1) g := by
  intro r
  have h := hg r
  rw [entry_dilation, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast] at h
  have hlt : M < L * (M/L+1) := by
    rw [mul_add,mul_one]
    have h₁ := Nat.div_add_mod M L
    have h₂ := Nat.mod_lt M hL
    omega
  have hh := Nat.pow_le_pow_left hlt.le (step r)
  rw [mul_pow] at hh
  exact Nat.le_of_mul_le_mul_left (h.trans hh) (pow_pos hL _)

variable [DecidableEq σ]

theorem dilation_line (d : ℤ) (i : Direction σ s) (t : ℤ) :
    dilation d (line i t) = line i (d*t) := by
  apply entry_injective
  funext r
  rw [entry_dilation]
  cases i with
  | inl i =>
    cases r with
    | inl j => by_cases he : j = i <;> simp [line,step,he]
    | inr a => simp [line]
  | inr a =>
    cases r with
    | inl j => simp [line]
    | inr b =>
      by_cases he : a.val = b.val
      · have h : s-b.val.degree = 1 := by rw [← he]; have := a.property; omega
        simp [line,step,h,he]
      · simp [line,he]

theorem dilation_word {g : G σ s ℤ} (h : g ∈ letters σ s 1 M ^ N) (d : ℤ) :
    dilation d g ∈ letters σ s 1 (d.natAbs*M) ^ N := by
  induction N generalizing g with
  | zero => simp only [pow_zero,Set.mem_one] at h ⊢; rw [h,dilation_one]
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨x,hx,y,⟨i,t,ht,rfl⟩,rfl⟩ := h
    rw [dilation_mul, dilation_line]
    refine Set.mul_mem_mul (ih hx) ⟨i,d*t,?_,by simp⟩
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ ht

theorem dilation_div_word {g : G σ s ℤ} (h : g ∈ letters σ s 1 M ^ N) (L : ℕ) :
    dilation (L:ℤ) g ∈ letters σ s L M ^ N := by
  induction N generalizing g with
  | zero => simp only [pow_zero,Set.mem_one] at h ⊢; rw [h,dilation_one]
  | succ n ih =>
    rw [pow_succ] at h ⊢
    obtain ⟨x,hx,y,⟨i,t,ht,rfl⟩,rfl⟩ := h
    rw [dilation_mul, dilation_line]
    exact Set.mul_mem_mul (ih hx) ⟨i,t,ht,by simp⟩

theorem dilation_mem {g : G σ s ℤ} (hg : g ∈ lattice σ s) (d : ℤ) :
    dilation d g ∈ lattice σ s := by
  obtain ⟨_,_,hw⟩ := hg
  exact word_mem (dilation_word hw d)

theorem UniformMonomials.undilate_mem (h : UniformMonomials σ s c₀ C N)
    {g : G σ s ℤ} (hcop : L.Coprime c₀) (hg : dilation (L:ℤ) g ∈ lattice σ s) :
    g ∈ lattice σ s := by
  obtain ⟨d,e,hde⟩ := hcop.isCoprime
  have he : d*(L:ℤ) ≡ 1 [ZMOD (c₀:ℤ)] := Int.modEq_iff_dvd.mpr
    ⟨e,by rw [mul_comm (c₀:ℤ) e]; exact sub_eq_iff_eq_add'.mpr hde.symm⟩
  apply h.mem_of_reduce (dilation_mem hg d)
  rw [dilation_comp,reduce_eq_iff]
  intro r
  rw [entry_dilation]
  exact Int.modEq_iff_dvd.mp (by simpa using (he.pow (step r)).mul_right (entry g r))

end Singmaster.Transport
end

end Src237

section Src238

noncomputable section
namespace Singmaster.Transport
open MvPolynomial Singmaster.Graph OAI.NumberTheory.Transcendence.PolyAction
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [DecidableEq σ] [Nonempty σ]
variable {s c₀ C N : ℕ} [NeZero s]

theorem finite_reps (σ : Type*) [Fintype σ] [DecidableEq σ] [Nonempty σ]
    (s : ℕ) [NeZero s] (c₀ : ℕ) (hc : 0 < c₀) :
    ∃ K : ℕ, ∀ g ∈ lattice σ s, ∃ x ∈ letters σ s 1 K ^ K,
      reduce c₀ x = reduce c₀ g ∧ ∀ r, (entry x r).natAbs ≤ K := by
  classical
  have : NeZero c₀ := ⟨hc.ne'⟩
  have : Finite (G σ s (ZMod c₀)) := Finite.of_injective _ entry_injective
  let T := {y : G σ s (ZMod c₀) // ∃ x ∈ lattice σ s, reduce c₀ x = y}
  have chooseRep (i : T) : ∃ (x : G σ s ℤ) (K : ℕ),
      x ∈ letters σ s 1 K ^ K ∧ reduce c₀ x = i.val ∧ ∀ r, (entry x r).natAbs ≤ K := by
    obtain ⟨x,⟨b,n,hx⟩,e⟩ := i.property
    let Q := Finset.univ.sup (fun r => (entry x r).natAbs)
    refine ⟨x,b+n+Q,word_mono (by omega) (by omega) hx,e,fun r => ?_⟩
    exact (Finset.le_sup (f:=fun r => (entry x r).natAbs) (Finset.mem_univ r)).trans
      (Nat.le_add_left ..)
  choose x k hk he hb using chooseRep
  obtain ⟨K,hK⟩ := (Set.finite_range k).bddAbove
  refine ⟨K,fun g hg => ?_⟩
  let i : T := ⟨reduce c₀ g,g,hg,rfl⟩
  have hi : k i ≤ K := hK (Set.mem_range_self _)
  exact ⟨x i,word_mono hi hi (hk i),he i,fun r => (hb i r).trans hi⟩

theorem pow_sum_dom (m k : ℕ) {w : ℕ} (hw : 0 < w) :
    m^w+k^w ≤ (m+k)^w := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hw.ne'
  rw [pow_succ,pow_succ,pow_succ,mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right ..) _))
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left ..) _))

theorem UniformMonomials.bounded_words (h : UniformMonomials σ s c₀ C N) :
    ∃ A n : ℕ, ∀ (M : ℕ), 0 < M → ∀ g ∈ lattice σ s, Bounded M g →
      g ∈ letters σ s 1 (A*M) ^ n := by
  obtain ⟨K,hK⟩ := finite_reps σ s c₀ h.pos
  refine ⟨(C+1)*(1+K), Fintype.card σ+K+Fintype.card (Index σ s)*N, ?_⟩
  intro M hM g hg hb
  obtain ⟨x,hx,he,hb'⟩ := hK g hg
  have hsub : (g.poly - x.poly).totalDegree < s :=
    (totalDegree_sub ..).trans_lt (max_lt g.degree_lt x.degree_lt)
  have hd (a : Index σ s) :
      (c₀:ℤ)*(1:ℤ)^(s-a.val.degree) ∣ (g.poly-x.poly).coeff a.val := by
    rw [one_pow,mul_one,coeff_sub_apply]
    exact (reduce_eq_iff ..).mp he (.inr a)
  have hp (a : Index σ s) :
      ((g.poly-x.poly).coeff a.val).natAbs ≤ (1*(M+K))^(s-a.val.degree) := by
    have hw : 0 < s-a.val.degree := step_pos (Sum.inr a : Root σ s)
    rw [coeff_sub_apply,one_mul]
    exact (Int.natAbs_sub_le ..).trans ((Nat.add_le_add (hb.poly a)
      ((hb' (.inr a)).trans (Nat.le_self_pow hw.ne' _))).trans (pow_sum_dom _ _ hw))
  obtain ⟨y,hy,hyu,hyp⟩ := h.writes 1 (M+K) one_pos (by omega) _ hsub hd hp
  have hhor : hor s (g.u-x.u) ∈ letters σ s 1 (M+K) ^ Fintype.card σ := by
    apply hor_word _ (by simp) one_pos
    intro i
    rw [Pi.sub_apply,one_mul]
    exact (Int.natAbs_sub_le ..).trans (Nat.add_le_add (hb.u i) (hb' (.inl i)))
  have hre : g = hor s (g.u-x.u) * x * y := by
    apply G.ext
    · simp [hor,hyu]
    · simp [hor,hyu,hyp]
  have hmk : M+K ≤ (1+K)*M := by
    rw [add_mul,one_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hM) _
  have hb₁ : M+K ≤ (C+1)*(1+K)*M := by
    rw [mul_assoc]; exact hmk.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hb₂ : C*(M+K) ≤ (C+1)*(1+K)*M := by
    rw [mul_assoc]; exact Nat.mul_le_mul (Nat.le_succ C) hmk
  rw [hre]
  exact mul_word (mul_word (word_mono hb₁ le_rfl hhor)
    (word_mono ((Nat.le_add_left ..).trans hb₁) le_rfl hx)) (word_mono hb₂ le_rfl hy)

omit [Fintype σ] [DecidableEq σ] [Nonempty σ] in
theorem trivial_of_big_divisor {M L : ℕ} (hML : M < L) {g : G σ s ℤ}
    (hb : Bounded M g) (hg : reduce (L^s) g = 1) : g = 1 := by
  apply entry_injective; funext r; rw [entry_one]
  by_contra hn
  have hd := Int.natAbs_dvd_natAbs.mpr ((reduce_one_iff ..).mp hg r)
  rw [Int.natAbs_natCast] at hd
  have h := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
  have hl : M^step r < L^s := (Nat.pow_lt_pow_left hML (step_pos r).ne').trans_le
    (Nat.pow_le_pow_right (by omega) (step_le r))
  exact hl.not_ge (h.trans (hb r))

theorem UniformMonomials.divisible_words (h : UniformMonomials σ s c₀ C N) :
    ∃ A n : ℕ, ∀ (L M : ℕ), 0 < L → 0 < M → L.Coprime c₀ →
      ∀ g ∈ lattice σ s, Bounded M g → reduce (L^s) g = 1 →
        g ∈ letters σ s L (A*M/L) ^ n := by
  obtain ⟨A,n,hA⟩ := h.bounded_words
  refine ⟨A*2,n,?_⟩
  intro L M hL hM hcop g hg hb hd
  by_cases hML : M < L
  · rw [trivial_of_big_divisor hML hb hd]
    exact Set.one_mem_pow one_letters
  obtain ⟨x,rfl⟩ := exists_undilate hd
  have hx := hA _ (Nat.succ_pos _) x (h.undilate_mem hcop hg) (undilate_bound hL hb)
  refine word_mono ?_ le_rfl (dilation_div_word hx L)
  rw [Nat.le_div_iff_mul_le hL, mul_assoc, Nat.succ_eq_add_one, add_mul, one_mul, mul_assoc A 2 M, two_mul]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add (Nat.div_mul_le_self _ _) (by omega))

end Singmaster.Transport
end

end Src238

section Src239

noncomputable section
namespace Singmaster.Transport
open MvPolynomial Singmaster.Graph OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {s T K : ℕ}

private def absHom : ℤ →* ℕ where
  toFun := Int.natAbs
  map_one' := rfl
  map_mul' := Int.natAbs_mul

theorem evalPower_bound {u : σ → ℤ} (hu : ∀ i, (u i).natAbs ≤ T) (m : σ →₀ ℕ) :
    (evalPower u m).natAbs ≤ T^m.degree := by
  change absHom _ ≤ _
  rw [evalPower,Finsupp.prod,map_prod,Finsupp.degree_apply,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro i _
  change (u i ^ m i).natAbs ≤ _
  rw [Int.natAbs_pow]
  exact Nat.pow_le_pow_left (hu i) _

theorem evalPower_increment {u : σ → ℤ} (hu : ∀ i, (u i).natAbs ≤ K)
    (hK : K ≤ T) (m : σ →₀ ℕ) :
    (evalPower u m - evalPower 0 m).natAbs ≤ K*T^(m.degree-1) := by
  by_cases h : m.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp h]
    simp [evalPower]
  have h₀ := evalPower_bound (u:=0) (T:=0) (σ:=σ) (by simp) m
  rw [zero_pow h] at h₀
  rw [Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero h₀),sub_zero]
  exact (evalPower_bound hu _).trans ((mul_pow_sub_one h K).symm.le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)))

def mult (σ : Type*) [Fintype σ] (s : ℕ) := Fintype.card (Index σ s) * 2^s

def PolySmall (s T K : ℕ) (p : MvPolynomial σ ℤ) : Prop :=
  ∀ a : Index σ s, (p.coeff a.val).natAbs ≤ K * T^(s-a.val.degree-1)

variable [Fintype σ] [NeZero s] {p : MvPolynomial σ ℤ}

omit [Fintype σ] [NeZero s] in
theorem choose_bound (b a : Index σ s) : b.val.choose a.val ≤ 2^s :=
  (Finsupp.choose_le_two_pow _ _).trans
    (Nat.pow_le_pow_right (by decide) (b.le.trans (Nat.sub_le ..)))

omit [NeZero s] in
theorem sum_bound {f : Index σ s → ℤ} {A : ℕ}
    (hf : ∀ b, (f b).natAbs ≤ 2^s*A) :
    (∑ b, f b).natAbs ≤ mult σ s * A := by
  apply (Int.natAbs_sum_le ..).trans
  simpa [mult,mul_assoc] using
    Finset.sum_le_sum (s:=Finset.univ) (f:=fun b => (f b).natAbs)
      (g:=fun _ => 2^s*A) (fun b _ => hf b)

theorem PolySmall.translated (h : PolySmall s T K p) (hp : p.totalDegree < s)
    {u : σ → ℤ} (hu : ∀ i, (u i).natAbs ≤ T) :
    PolySmall s T (mult σ s*K) (translate u p) := by
  intro a
  rw [coeff_translate_sum hp _ a, mul_assoc]
  apply sum_bound
  intro b
  by_cases hab : a.val ≤ b.val
  · have hw : 0 < s-b.val.degree := step_pos (Sum.inr b : Root σ s)
    have hd : s-a.val.degree-1 = (s-b.val.degree-1)+(b.val-a.val).degree := by
      rw [deg_decomp hab]; omega
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,hd,pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (choose_bound ..) (h b))
      (evalPower_bound hu _)).trans (by rw [mul_assoc, mul_assoc K])
  · simp [Finsupp.choose_eq_zero_iff.mpr hab]

omit [NeZero s] in
theorem small_variation (hp : p.totalDegree < s)
    (h : ∀ a : Index σ s, (p.coeff a.val).natAbs ≤ T^(s-a.val.degree))
    {u : σ → ℤ} (hu : ∀ i, (u i).natAbs ≤ K) (hK : K ≤ T) :
    PolySmall s T (mult σ s*K) (translate u p - p) := by
  intro a
  rw [coeff_sub_apply]
  have h₀ := coeff_translate_sum hp 0 a
  rw [translate_zero,AlgHom.id_apply] at h₀
  rw [coeff_translate_sum hp _ a]
  conv_lhs => arg 1; rhs; rw [h₀]
  rw [← Finset.sum_sub_distrib,mul_assoc]
  apply sum_bound
  intro b
  rw [← mul_sub]
  by_cases hab : a.val ≤ b.val
  · by_cases hm : (b.val-a.val).degree = 0
    · rw [(Finsupp.degree_eq_zero_iff _).mp hm]
      simp [evalPower]
    have hd : s-a.val.degree-1 = (s-b.val.degree)+((b.val-a.val).degree-1) := by
      rw [deg_decomp hab]; omega
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,hd,pow_add]
    exact (Nat.mul_le_mul (Nat.mul_le_mul (choose_bound ..) (h b))
      (evalPower_increment hu hK _)).trans (by exact le_of_eq (by ac_rfl))
  · simp [Finsupp.choose_eq_zero_iff.mpr hab]

def Near (T K : ℕ) (g h : G σ s ℤ) : Prop :=
  ∀ r, (entry g r - entry h r).natAbs ≤ K * T^(step r-1)

variable {g h x : G σ s ℤ}

omit [Fintype σ] [NeZero s] in
theorem Near.mono {T' K' : ℕ} (hn : Near T K g h) (hT : T ≤ T') (hK : K ≤ K') :
    Near T' K' g h := fun r =>
  (hn r).trans (Nat.mul_le_mul hK (Nat.pow_le_pow_left hT _))

omit [Fintype σ] [NeZero s] in
theorem Near.symm (hn : Near T K g h) : Near T K h g := by
  intro r
  rw [← neg_sub,Int.natAbs_neg]
  exact hn r

omit [Fintype σ] [NeZero s] in
theorem Near.trans {K' : ℕ} (h₁ : Near T K g h) (h₂ : Near T K' h x) :
    Near T (K+K') g x := by
  intro r
  rw [add_mul, ← sub_add_sub_cancel (entry g r) (entry h r) (entry x r)]
  exact (Int.natAbs_add_le ..).trans (Nat.add_le_add (h₁ r) (h₂ r))

omit [Fintype σ] [NeZero s] in
theorem Near.u (hn : Near T K g h) (i : σ) : (g.u i - h.u i).natAbs ≤ K := by
  simpa [step] using hn (.inl i)

omit [Fintype σ] [NeZero s] in
theorem Near.poly (hn : Near T K g h) : PolySmall s T K (g.poly - h.poly) := by
  intro a
  rw [coeff_sub_apply]
  exact hn (.inr a)

omit [Fintype σ] in
theorem Bounded.near (hb : Bounded K g) (hK : K ≤ T) : Near T K g 1 := by
  intro r
  rw [entry_one,sub_zero]
  exact (hb r).trans ((mul_pow_sub_one (step_pos r).ne' _).symm.le.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)))

omit [Fintype σ] in
theorem Near.bounded (hn : Near T K g 1) (hK : T ≤ K) : Bounded K g := by
  intro r
  have h := hn r
  rw [entry_one,sub_zero] at h
  exact h.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK _)).trans
    (mul_pow_sub_one (step_pos r).ne' _).le)

omit [Fintype σ] in
theorem Near.one_poly (hn : Near T K g 1) : PolySmall s T K g.poly := by
  simpa using hn.poly

omit [Fintype σ] in
theorem Near.one_u (hn : Near T K g 1) (i : σ) : (g.u i).natAbs ≤ K := by
  simpa using hn.u i

def gain (σ : Type*) [Fintype σ] (s : ℕ) := mult σ s + 1

omit [NeZero s] in
theorem gain_ge (σ : Type*) [Fintype σ] (s K : ℕ) : K ≤ gain σ s * K :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

theorem Near.mul_right (hn : Near T K g h) (hx : Bounded T x) :
    Near T (gain σ s*K) (g*x) (h*x) := by
  intro r
  cases r with
  | inl i =>
    simpa [step] using (hn.u i).trans (gain_ge σ s K)
  | inr a =>
    have ht := hn.poly.translated
      ((totalDegree_sub ..).trans_lt (max_lt g.degree_lt h.degree_lt)) hx.u a
    rw [map_sub,coeff_sub_apply] at ht
    simp only [entry_inr,mul_poly,coeff_add_apply,add_sub_add_right_eq_sub,step]
    exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))

theorem Near.right_change (hn : Near T K g 1) (hx : Bounded T x) (hK : K ≤ T) :
    Near T (gain σ s*K) (x*g) x := by
  intro r
  cases r with
  | inl i =>
    simpa [step] using (hn.one_u i).trans (gain_ge σ s K)
  | inr a =>
    have hv := small_variation x.degree_lt hx.poly hn.one_u hK a
    rw [coeff_sub_apply] at hv
    simp only [entry_inr,mul_poly,coeff_add_apply,step,gain,add_mul,one_mul]
    rw [add_sub_right_comm]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add hv (hn.one_poly a))

theorem Near.conjugate (hn : Near T K g 1) (hx : Bounded T x)
    (hi : Bounded T x⁻¹) (hK : K ≤ T) :
    Near T (gain σ s*(gain σ s*K)) (x*g*x⁻¹) 1 := by
  simpa using (hn.right_change hx hK).mul_right hi

theorem Bounded.mul (hg : Bounded T g) (hh : Bounded T h) :
    Bounded ((gain σ s+1)*T) (g*h) := by
  have hm := ((hg.near le_rfl).mul_right hh)
  rw [one_mul] at hm
  rw [add_mul,one_mul]
  exact (hm.trans (hh.near le_rfl)).bounded (Nat.le_add_left ..)

theorem Bounded.inv (hg : Bounded T g) : Bounded (gain σ s*T) g⁻¹ := by
  have hn : Near T (gain σ s*T) g⁻¹ 1 := by
    intro r
    rw [entry_one,sub_zero]
    cases r with
    | inl i =>
      simpa [step] using (hg.u i).trans (gain_ge σ s T)
    | inr a =>
      rw [entry_inr,inv_poly,coeff_neg_apply,Int.natAbs_neg]
      have ht := (hg.near le_rfl).one_poly.translated g.degree_lt (u := -g.u)
        (by intro i; simpa using hg.u i) a
      exact ht.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _)))
  exact hn.bounded (gain_ge ..)

end Singmaster.Transport
end

end Src239

section Src240

noncomputable section
namespace Singmaster.Transport
open MvPolynomial Singmaster.Graph
open scoped Pointwise

variable {σ : Type*} {s L M B K N c₀ C : ℕ} [NeZero s]

theorem bounded_one (M : ℕ) : Bounded M (1 : G σ s ℤ) := by
  intro r; simp [entry_one]

variable [DecidableEq σ]

theorem bounded_line (d : Direction σ s) (t : ℤ) (ht : t.natAbs ≤ M) :
    Bounded M (line d t) := by
  intro r
  cases d with
  | inl i =>
    cases r with
    | inl j => by_cases he : j = i <;> simp [line,step,he,ht]
    | inr a => simp [line]
  | inr a =>
    cases r with
    | inl j => simp [line]
    | inr b =>
      by_cases he : a.val = b.val
      · have h : s-b.val.degree = 1 := by rw [← he]; have := a.property; omega
        simp [line,step,h,he,ht]
      · simp [line,he]

variable [Fintype σ]

theorem bounded_word {g : G σ s ℤ} (h : g ∈ letters σ s L B ^ N) (hb : L*B ≤ M) :
    Bounded ((gain σ s+1)^N*M) g := by
  induction N generalizing g with
  | zero =>
    simp only [pow_zero,Set.mem_one] at h; rw [h]; exact bounded_one _
  | succ n ih =>
    rw [pow_succ] at h
    obtain ⟨x,hx,_,⟨d,t,ht,rfl⟩,rfl⟩ := h
    rw [pow_succ',mul_assoc]
    apply (ih hx).mul
    apply bounded_line
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact ((Nat.mul_le_mul_left _ ht).trans hb).trans
      (Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _))

variable [Nonempty σ]

omit [Fintype σ] in
theorem prefixes {g : G σ s ℤ} (h : g ∈ letters σ s L B ^ N) :
    ∃ F : ℕ → G σ s ℤ, F 0 = 1 ∧ F N = g ∧ (∀ k, F k ∈ letters σ s L B ^ N) ∧
     ∀ k, ∃ d : Direction σ s, ∃ t : ℤ, t.natAbs ≤ B ∧
       F (k+1) = F k * line d ((L:ℤ)*t) := by
  induction N generalizing g with
  | zero =>
    simp only [pow_zero,Set.mem_one] at h
    obtain ⟨i⟩ := ‹Nonempty σ›
    exact ⟨fun _ => 1,rfl,h.symm,fun _ => Set.one_mem_pow one_letters,
      fun _ => ⟨.inl i,0,by simp,by simp⟩⟩
  | succ n ih =>
    rw [pow_succ'] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨F,h₀,hn,hp,hs⟩ := ih hb
    let F' : ℕ → G σ s ℤ
      | 0 => 1
      | k+1 => a*F k
    refine ⟨F',rfl,congrArg (a * ·) hn,?_,?_⟩
    · rintro (_|k)
      · exact Set.one_mem_pow one_letters
      rw [pow_succ']
      exact Set.mul_mem_mul ha (hp _)
    · rintro (_|k)
      · obtain ⟨d,t,ht,he⟩ := ha
        exact ⟨d,t,ht,by simp [F',he,h₀]⟩
      obtain ⟨d,t,ht,he⟩ := hs k
      exact ⟨d,t,ht,by simp [F',he,mul_assoc]⟩

structure Path (g : G σ s ℤ) (L M N : ℕ) where
  mask : ℕ → G σ s ℤ
  dir : ℕ → Direction σ s
  t : ℕ → ℤ
  start : mask 0 = 1
  finish : mask N = g
  step_eq : ∀ k, mask (k+1) = mask k * line (dir k) (t k)
  step_dvd : ∀ k, (L:ℤ) ∣ t k
  step_bound : ∀ k, (t k).natAbs ≤ M
  integral : ∀ k, mask k ∈ lattice σ s
  prefix_bound : ∀ k, Bounded M (mask k)
  inverse_bound : ∀ k, Bounded M (mask k)⁻¹

omit [Nonempty σ] in
theorem Path.offset {g : G σ s ℤ} (P : Path g L M N) (k : ℕ)
    (d : Direction σ s) (j : ℤ) (hj : j.natAbs ≤ M) :
    Near M (gain σ s*(gain σ s*j.natAbs))
      (P.mask k*line d j*(P.mask k)⁻¹) 1 :=
  ((bounded_line _ _ le_rfl).near hj).conjugate (P.prefix_bound k) (P.inverse_bound k) hj

theorem UniformMonomials.paths (h : UniformMonomials σ s c₀ C N) :
    ∃ A n : ℕ, 0 < A ∧ ∀ (L M : ℕ), 0 < L → 0 < M → L.Coprime c₀ →
      ∀ g ∈ lattice σ s, Bounded M g → reduce (L^s) g = 1 →
        Nonempty (Path g L (A*M) n) := by
  obtain ⟨B,n,hB⟩ := h.divisible_words
  let D := (gain σ s+1)^n * B
  let A := gain σ s * D + 1
  have hD : B ≤ D := Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
  have hA : gain σ s * D ≤ A := Nat.le_succ _
  have hA' : D ≤ A := (gain_ge ..).trans hA
  refine ⟨A,n,Nat.succ_pos _,?_⟩
  intro L M hL hM hc g hg hbound hd
  obtain ⟨F,h₀,hn,hp,hs⟩ := prefixes (hB L M hL hM hc g hg hbound hd)
  choose d t ht he using hs
  have hf (k : ℕ) : Bounded (D*M) (F k) := by
    rw [show D*M = (gain σ s+1)^n * (B*M) by unfold D; rw [mul_assoc]]
    exact bounded_word (hp k) (Nat.mul_div_le ..)
  refine ⟨F,d,(fun k => (L:ℤ)*t k),h₀,hn,he,(fun k => dvd_mul_right ..),
    ?_,(fun k => word_mem (hp k)),(fun k => (hf k).mono (Nat.mul_le_mul_right _ hA')),?_⟩
  · intro k
    rw [Int.natAbs_mul,Int.natAbs_natCast]
    exact ((Nat.mul_le_mul_left _ (ht k)).trans (Nat.mul_div_le ..)).trans
      (Nat.mul_le_mul_right _ (hD.trans hA'))
  · intro k
    apply (hf k).inv.mono
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hA

theorem UniformMonomials.paths_both (h : UniformMonomials σ s c₀ C N) :
    ∃ A n : ℕ, 0 < A ∧
      (∀ M : ℕ, 0 < M → ∀ g ∈ lattice σ s, Bounded M g → Nonempty (Path g 1 (A*M) n)) ∧
      (∀ (L M : ℕ), 0 < L → 0 < M → L.Coprime c₀ →
        ∀ g ∈ lattice σ s, Bounded M g → reduce (L^s) g = 1 →
          Nonempty (Path g L (A*M) n)) := by
  obtain ⟨A,n,hA,hp⟩ := h.paths
  refine ⟨A,n,hA,?_,hp⟩
  intro M hM g hg hb
  exact hp 1 M one_pos hM (Nat.coprime_one_left _) g hg hb (by rw [reduce_one_iff]; simp)

theorem UniformMonomials.repair_paths (h : UniformMonomials σ s c₀ C N) :
    ∃ A n : ℕ, 0 < A ∧ ∀ (L M : ℕ), 0 < L → 0 < M → L.Coprime c₀ →
      ∀ (u v : G σ s ℤ), u ∈ lattice σ s → v ∈ lattice σ s → Bounded M u → Bounded M v →
        reduce (L^(2*s-1)) u = reduce (L^(2*s-1)) v →
        ∃ P : Path (u⁻¹*v) L (A*M) n, ∀ k,
          Bounded ((gain σ s+1)*(A*M)) (u*P.mask k) := by
  obtain ⟨A,n,hA,hp⟩ := h.paths
  let D := (gain σ s+1)*gain σ s
  have hg : 0 < gain σ s := Nat.succ_pos _
  have hD : 0 < D := Nat.mul_pos (Nat.succ_pos _) hg
  have hAD := Nat.mul_pos hA hD
  refine ⟨A*D,n,hAD,?_⟩
  intro L M hL hM hc u v hu hv hbu hbv he
  have hr : reduce (L^s) u = reduce (L^s) v :=
    reduce_of_dvd (pow_dvd_pow _ (by have := NeZero.pos s; omega)) he
  have hd : reduce (L^s) (u⁻¹*v) = 1 := by rw [map_mul,map_inv,hr,inv_mul_cancel]
  have hb : Bounded (D*M) (u⁻¹*v) := by
    rw [show D*M = (gain σ s+1)*(gain σ s*M) by unfold D; rw [mul_assoc]]
    exact hbu.inv.mul (hbv.mono (gain_ge ..))
  have hx := hp L (D*M) hL (Nat.mul_pos hD hM) hc _ ((lattice σ s).mul_mem
    ((lattice σ s).inv_mem hu) hv) hb hd
  rw [← mul_assoc] at hx
  obtain ⟨P⟩ := hx
  exact ⟨P, fun k => (hbu.mono (Nat.le_mul_of_pos_left _ hAD)).mul (P.prefix_bound k)⟩

end Singmaster.Transport
end

end Src240
