import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer028
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer032
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer034

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src318

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter Singmaster.Transport Singmaster.Graph Singmaster.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

namespace Gear

variable (g : Gear s a κ B)

variable {D : Plan (Fin (count (volume n B))) k}

variable (u : Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)
  (h : g.Fits k c₀ n γ μ η Aq C' D.L)

open MvPolynomial

def tariff (s : ℕ) (Y O : ℝ) := (steps s-1)*Y+O

structure Emits {ι : Type} (D : Plan ι k) (s : ℕ) (Y O : ℝ) (P : Channel) : Prop where
  xdeg : ∀ i, degreeOf 0 (P.R i) ≤ Newton.cost s * D.U i
  wdeg : ∀ i, degreeOf 1 (P.R i) ≤ Newton.cost s
  size : ∀ i, ‖P.R i‖ ≤ exp (tariff s Y O)
  constant : ‖P.d0‖ ≤ exp (tariff s Y O)

variable {P : Channel} {Y O : ℝ} {A : Probes.Vars k → ℤ}

theorem Emits.degree (f : Emits D s Y O P) (i r : Fin 2) :
    degreeOf r (P.R i) ≤ (E s D) (axis i r) := by
  rcases (show r = 0 ∨ r = 1 by omega) with rfl|rfl
  · rw [E,width,pick_first]
    exact (f.xdeg i).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · rw [E,width,pick_second,mul_one]
    exact (f.wdeg i).trans (Nat.le_add_right _ _)

theorem tariff_le (s : ℕ) (hy : 0 ≤ Y) (ho : 0 ≤ O) :
    3*Y+O ≤ tariff s Y O ∧ ((20*Newton.cost s:ℕ):ℝ)*Y ≤ tariff s Y O := by
  unfold tariff steps
  push_cast
  constructor <;> linarith only [hy,ho,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Newton.cost s)) hy]

theorem poly_bound (s : ℕ) {L : ℝ} (hl : 0 ≤ L) (hl' : L ≤ exp Y) (hy : 0 ≤ Y)
    (ho : 0 ≤ O) : L ^ (20*Newton.cost s) ≤ exp (tariff s Y O) := by
  refine (pow_le_pow_left₀ hl hl' _).trans ?_
  rw [←exp_nat_mul]
  exact exp_le_exp.mpr (tariff_le s hy ho).2

include u

theorem combined_degree (f : Emits D s Y O P) (i : Fin 2) :
    degreeOf 0 (P.R i) + degreeOf 1 (P.R i) ≤ 2*((Newton.cost s))*D.K := by
  have hK : 1 ≤ D.K := by exact_mod_cast K_one u
  have h₁ := Nat.mul_le_mul_left (Newton.cost s) (U_le_K u i)
  have h₂ := Nat.le_mul_of_pos_right (Newton.cost s) hK
  rw [mul_assoc,two_mul]
  exact Nat.add_le_add ((f.xdeg _).trans h₁) ((f.wdeg _).trans h₂)

theorem offset_exp (hA : Plan.Signs A) {θ : ℕ} {d : Fin k → ℕ}
    (hc : log (1+(k:ℝ)) ≤ low (volume n B)*D.L)
    (hy : low (volume n B)*D.L ≤ Y) (ho : 0 ≤ O)
    (ht : (θ:ℝ) ≤ exp (Y+O)) (hd : ∀ i, (d i:ℝ) ≤ exp (Y+O)) :
    ‖D.offset A θ d‖ ≤ exp (tariff s Y O) := by
  have hY := (mul_pos (low_pos (volume n B)) u.Hpos).le.trans hy
  have hL : D.commonCap 0 s ≤ exp Y :=
    (log_le_iff_le_exp (zero_lt_one.trans_le (D.commonScale 0 s).one)).mp
      ((u.window.common _).trans hy)
  have h₁ : 1+(k:ℝ) ≤ exp Y := (log_le_iff_le_exp (by positivity)).mp (hc.trans hy)
  rw [Int.norm_eq_abs]
  refine (D.offset_bound A hA ht hd).trans ?_
  refine (mul_le_mul ((D.c_cap _ _).trans hL)
    (mul_le_mul_of_nonneg_right h₁ (exp_pos (Y+O)).le) (by positivity) (exp_pos _).le).trans ?_
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith only [(tariff_le s hY ho).1]

theorem true_arg {x : ℕ} (hx : log (2+(x:ℝ)) ≤ (1/(k:ℝ)+low (volume n B))*D.L) :
    (x:ℝ) ≤ exp ((Z η D.L) + 1/(k:ℝ)*D.L) := by
  refine (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)).trans
    ((log_le_iff_le_exp (by positivity)).mp ?_)
  unfold Z
  linarith only [hx,mul_le_mul_of_nonneg_right u.bulk.eps u.Hpos.le,
    mul_nonneg u.bulk.fixed.hη.le u.Hpos.le]

include h

theorem aux_arg {j : Fin (count (volume n B))} {x : ℕ} (hx : x < D.M j) :
    (x:ℝ) ≤ exp ((Z' (volume n B) D.L) + 0) := by
  apply (Nat.cast_le.mpr hx.le).trans
  rw [←log_le_iff_le_exp (Nat.cast_pos.mpr (D.M_pos j)),Plan.M,Nat.cast_pow,log_pow,
    u.window.precision,add_zero]
  apply (mul_le_mul_of_nonneg_left (u.window.interval j).2 (by positivity)).trans
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right h.residue u.Hpos.le

theorem base_emits (hA : Plan.Signs A) :
    Emits D s (Z η D.L) (1/(k:ℝ)*D.L) (D.baseChannel A s) := by
  have hP := fun i => D.base_bounds i A hA (D.true_size i s)
  have ho := mul_nonneg (by positivity : 0 ≤ 1/(k:ℝ)) u.Hpos.le
  have hy := (aux_thin u).trans (g.aux_lt_base u h)
  have hy' := (mul_pos (low_pos (volume n B)) u.Hpos).le.trans hy
  exact ⟨fun i => (hP i).1,fun i => (hP i).2.1,
    fun i => (hP i).2.2.trans (poly_bound s (zero_le_one.trans (D.true_size i s).scale.one)
      (truth_cap u i) hy' ho),
    offset_exp u hA h.digit hy ho (true_arg u u.window.theta)
      (fun i => true_arg u (u.window.digit i))⟩

theorem aux_emits (hA : Plan.Signs A) (j : Fin (count (volume n B))) :
    Emits D s (Z' (volume n B) D.L) 0 (D.auxChannel j A s) := by
  have hP := fun i => D.aux_bounds j i A hA (D.aux_size j i s)
  have hy : 0 ≤ (Z' (volume n B) D.L) := (mul_pos (exp_pos _) u.Hpos).le
  exact ⟨fun i => (hP i).1,fun i => (hP i).2.1,
    fun i => (hP i).2.2.trans (poly_bound s (zero_le_one.trans (D.aux_size j i s).scale.one)
      (g.auxiliary_cap u h j i) hy le_rfl),
    offset_exp u hA h.digit (aux_thin u) le_rfl (g.aux_arg u h (D.radix_lt j))
      (fun i => g.aux_arg u h (D.digit_lt j i))⟩

end Gear
end Singmaster.Roots.Timing
end

end Src318

section Src319

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter Singmaster.Transport Singmaster.Graph Singmaster.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

namespace Gear

variable (g : Gear s a κ B)

variable {D : Plan (Fin (count (volume n B))) k}

variable (u : Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)
  (h : g.Fits k c₀ n γ μ η Aq C' D.L)

variable [NeZero s] {P : Channel} {Y O T : ℝ}

include u h in
theorem bounded (f : Emits D s Y O P) (hy : (Z' (volume n B) D.L) ≤ Y) (ho : 0 ≤ O)
    (hf : steps s * Y + O ≤ T) (i : Relay.Slots (g.m D) (g.ν (channels γ n (top D.L))) g.M) :
    Bounded (radius T) (Relay.masks s c₀ P i) := by
  have hY := (mul_pos (exp_pos _) u.Hpos).le.trans hy
  have hT := (add_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hY) ho).trans
    (tariff_le s hY ho).1
  intro r
  refine LE.le.trans ?_ (Nat.le_self_pow (step_pos r).ne' (radius T))
  apply Nat.cast_le (α:=ℝ) |>.mp
  refine ((g.size u).entry_exp (combined_degree u f) f.size f.constant hT i.1
    (Grid.node i.2) r).trans (le_trans (exp_le_exp.mpr ?_) (exp_le_radius _))
  unfold tariff
  linarith only [hf,(g.gap_degree u h).trans hy]

variable (Gm : Geometry (Fin 4) s)

theorem masks (h : g.Fits k Gm.c₀ n γ μ η Aq C' D.L)
    (u : Run s q t k Gm.c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)
    (A : Probes.Vars k → ℤ) (hA : Plan.Signs A) :
    Masks s D.ℓ
      (Relay.masks (m:=(g.m D)) (ν:=(g.ν (channels γ n (top D.L)))) (M:=g.M) s Gm.c₀ (D.baseChannel A s))
      (fun j => Relay.masks s Gm.c₀ (D.auxChannel j A s))
      (μ*D.L/2) (radius (exp (-380*(volume n B))*D.L)) := by
  refine ⟨fun i => Graph.Array.mask_mem Gm.basis _ i.1 (Grid.node i.2),
    fun j i => Graph.Array.mask_mem Gm.basis _ i.1 (Grid.node i.2),?_,?_,?_⟩
  · apply g.bounded u h (g.base_emits u h hA) (g.aux_lt_base u h)
      (mul_nonneg (by positivity) u.Hpos.le)
    unfold Z
    linarith only [mul_le_mul_of_nonneg_right h.thin u.Hpos.le,
      mul_le_mul_of_nonneg_right h.light u.Hpos.le]
  · intro j
    apply g.bounded u h (g.aux_emits u h hA j) le_rfl le_rfl
    unfold Z'
    linarith only [mul_le_mul_of_nonneg_right h.entry u.Hpos.le]
  · intro j i
    have hM : Transport.Window.modulus s (D.ℓ j) = D.M j := by
      rw [Transport.Window.modulus,Plan.M,u.window.precision]
    rw [hM]
    exact (Graph.Array.mask_simulate D A j i.1 (Grid.node i.2)).symm

end Gear
end Singmaster.Roots.Timing
end

end Src319

section Src320

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter Singmaster.Transport Singmaster.Graph Singmaster.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

namespace Gear

variable (g : Gear s a κ B)

variable {D : Plan (Fin (count (volume n B))) k}

variable (u : Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)
  (h : g.Fits k c₀ n γ μ η Aq C' D.L)

open Finset

include u

theorem box_extent (i : Fin 2) :
    ((g.m D) (axis i 0):ℝ)*(g.m D) (axis i 1) ≤ (g.C:ℝ)^2 * D.L := by
  simp only [m,width,pick_first,pick_second,Nat.cast_mul,Nat.cast_one]
  have hL := (Nat.cast_le.mpr (U_le_K u i)).trans (K_le_H u)
  linarith only [mul_le_mul_of_nonneg_left hL (sq_nonneg (g.C:ℝ))]

theorem log_box :
    log (Fintype.card (Graph.Array.Box (g.m D) g.M)) ≤
      (1+2*(g.C:ℝ)^2)*((g.M:ℝ)+1)*D.L := by
  rw [Graph.Array.box_card,Nat.cast_pow,log_pow,Fin.sum_univ_two]
  refine LE.le.trans (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) ?_
  push_cast
  have hbox : ((g.m D) (axis 0 0):ℝ)*(g.m D) (axis 0 1)+(g.m D) (axis 1 0)*(g.m D) (axis 1 1)+1 ≤
      (1+2*(g.C:ℝ)^2)*D.L := by
    linarith only [g.box_extent u 0,g.box_extent u 1,u.window.big]
  rw [mul_right_comm _ ((g.M:ℝ)+1) D.L]
  exact mul_le_mul_of_nonneg_right hbox (by positivity)

theorem log_axis (i : Fin 4) :
    log ((g.m D) i:ℝ) ≤ g.C*D.L := by
  refine (log_le_self (Nat.cast_nonneg _)).trans ?_
  rw [m,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left ((width_le_K u i).trans (K_le_H u)) (by positivity)

include h

theorem log_grid : log (Fintype.card (Grid (g.m D) (g.ν (channels γ n (top D.L))))) ≤ 4*((g.C:ℝ)+Aq)*D.L := by
  have hm (i : Fin 4) : (0:ℝ) < (g.m D) i := Nat.cast_pos.mpr (g.m_pos _)
  have hv : (0:ℝ)<(g.ν (channels γ n (top D.L))) := Nat.cast_pos.mpr (g.nu_pos u h)
  have hv' : log ((g.ν (channels γ n (top D.L))):ℝ) ≤ Aq*D.L :=
    (log_le_self hv.le).trans ((g.nu_le_Q _).trans u.clock.upper)
  simp only [Grid,Fintype.card_pi,OAI.NumberTheory.ABC.Transport.Hermite.Slot,
    Fintype.card_prod,Fintype.card_fin,Nat.cast_prod,Nat.cast_mul]
  rw [log_prod (by intro i _; exact (mul_pos (hm _) hv).ne')]
  refine (sum_le_card_nsmul _ _ (((g.C:ℝ)+Aq)*D.L) ?_).trans_eq ?_
  · intro i _
    rw [log_mul (hm i).ne' hv.ne',add_mul]
    exact add_le_add (g.log_axis u i) hv'
  · rw [nsmul_eq_mul,card_univ,Fintype.card_fin,Nat.cast_ofNat,mul_assoc]

theorem slots : log (Fintype.card (Relay.Slots (g.m D) (g.ν (channels γ n (top D.L))) g.M)) ≤ C'*D.L := by
  have hm (i : Fin 4) : 0 < (g.m D) i := g.m_pos _
  have hv := g.nu_pos u h
  have hbox : 0 < Fintype.card (Graph.Array.Box (g.m D) g.M) := by
    rw [Graph.Array.box_card]; exact pow_pos (Nat.succ_pos _) _
  have hgrid : 0 < Fintype.card (Grid (g.m D) (g.ν (channels γ n (top D.L)))) := by
    simp only [Grid,Fintype.card_pi,OAI.NumberTheory.ABC.Transport.Hermite.Slot,
      Fintype.card_prod,Fintype.card_fin]
    exact prod_pos fun i _ => Nat.mul_pos (hm i) hv
  change log (Fintype.card (Graph.Array.Box (g.m D) g.M × Grid (g.m D) (g.ν (channels γ n (top D.L))))) ≤ _
  rw [Fintype.card_prod,Nat.cast_mul,
    log_mul (Nat.cast_pos.mpr hbox).ne' (Nat.cast_pos.mpr hgrid).ne']
  refine (add_le_add (g.log_box u) (g.log_grid u h)).trans ?_
  rw [←add_mul]
  exact mul_le_mul_of_nonneg_right h.format u.Hpos.le

end Gear
end Singmaster.Roots.Timing
end

end Src320

section Src321

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter Singmaster.Transport Singmaster.Graph Singmaster.Journey
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s q t k c₀ n N : ℕ} {η ρ γ a κ B w Aq H X μ C' : ℝ}

namespace Gear

variable (g : Gear s a κ B)

variable {D : Plan (Fin (count (volume n B))) k}

variable (u : Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)
  (h : g.Fits k c₀ n γ μ η Aq C' D.L)

theorem ready [NeZero s] (Gm : Geometry (Fin 4) s)
    (h : g.Fits k Gm.c₀ n γ μ η Aq C' D.L)
    (u : Run s q t k Gm.c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D) :
    g.Ready Gm D γ μ η C' where
  nm := g.m_pos
  pos := g.nu_pos u h
  drive := g.drive u h
  eps := g.precision_bound u h
  limit := g.precision_le u h
  baseDegree := fun _ hA => (g.base_emits u h hA).degree
  auxDegree := fun _ hA j => (g.aux_emits u h hA j).degree
  baseCeil := g.ceil u h (g.aux_lt_base u h)
  auxCeil := g.ceil u h le_rfl
  baseCap := truth_cap u
  auxCap := g.auxiliary_cap u h
  baseCost := g.base_cost u h
  auxCost := g.aux_cost u h
  masks := g.masks Gm h u
  slots := g.slots u h

end Gear
end Singmaster.Roots.Timing
end

end Src321

section Src322

noncomputable section
namespace Singmaster.Transport
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC.Cost.StackBound OAI.NumberTheory.ABC.Transport
open OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Cuts
open Real (log exp)
open scoped Classical

variable {I E T T' α R S : Type} [Fintype I] [Fintype E] [CommRing R] [CommRing S]
variable {K : Type} [Field K] [NumberField K]
variable {n : ℕ} {r t : ℝ}

omit [Fintype I] in
theorem place_balanced [Finite I] [Fintype α] [Nonempty E] {f : E → α} (h : EvenFibers f) :
    Balanced (place (I:=I) f) := by
  obtain ⟨e,he⟩ := h.exists_prod
  let β := Fin (Fintype.card E / Fintype.card α)
  let : Nonempty β := ⟨(e (Classical.arbitrary E)).2⟩
  refine ⟨I → β,inferInstance,inferInstance,
    (Equiv.arrowCongr (Equiv.refl I) e).trans
      (Equiv.arrowProdEquivProdArrow I (fun _ => α) (fun _ => β)),?_⟩
  exact fun x => funext (fun i => he (x i))

theorem log_tuple (h : log (Fintype.card E) ≤ r) :
    log (Nat.card (Fin n → E)) ≤ (n:ℝ)*r := by
  rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,Real.log_pow]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg n)

omit [NumberField K] in
private theorem invertible [d : DecidableEq E] {M : Matrix E E K} (h : IsUnit M) :
    HasLeftInv M := by
  obtain rfl : d = fun x y => Classical.propDecidable (x = y) := Subsingleton.elim _ _
  exact h.exists_left_inv

omit [NumberField K] in
theorem bundle_inv [DecidableEq I] {W : T → I → Matrix E E (𝓞 K)} {u : T}
    (h : ∀ i, Design (W u i) r) :
    HasLeftInv ((bundle W u).map (algebraMap (𝓞 K) K)) := by
  change HasLeftInv ((piKronecker (W u)).map (algebraMap (𝓞 K) K))
  rw [← piKronecker_map]
  refine invertible (isUnit_piKronecker (A:=fun i => (W u i).map (algebraMap (𝓞 K) K)) ?_)
  intro i
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  exact isUnit_iff_ne_zero.mpr
    ((h i).map (algebraMap (𝓞 K) K) RingOfIntegers.coe_injective).det_ne

omit [NumberField K] in
theorem bundle_arch {W : T → Fin n → Matrix E E (𝓞 K)} {u : T}
    (h : ∀ i, Design (W u i) r) (ht : (n:ℝ)*r ≤ t)
    (v : InfinitePlace K) (x y : Fin n → E) :
    v (↑(bundle W u x y) : K) ≤ exp t := by
  let f := v.embedding.comp (algebraMap (𝓞 K) K)
  rw [← v.norm_embedding_eq]
  change ‖f (∏ i, W u i (x i) (y i))‖ ≤ _
  rw [map_prod,norm_prod]
  refine (le_trans (b:=∏ _i : Fin n, exp r) ?_ ?_)
  · exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ =>
      (h i).cost.entry f (x i) (y i))
  rw [Finset.prod_const, Finset.card_univ,Fintype.card_fin,← Real.exp_nat_mul]
  exact Real.exp_le_exp.mpr ht

omit [Fintype E] in
theorem bundle_model {W : T → I → Matrix E E R} {W' : T' → I → Matrix E E R}
    {u : T} {v : T'} {f : R →+* S} (h : ∀ i, Models f (W' v i) (W u i)) :
    Models f (bundle W' v) (bundle W u) := by
  choose z hz h' using h
  refine ⟨∏ i, z i, IsUnit.prod_univ_iff.mpr hz,?_⟩
  change (piKronecker (W' v)).map f = (∏ i, z i) • (piKronecker (W u)).map f
  rw [← piKronecker_map,← piKronecker_map,← piKronecker_smul]
  exact congrArg piKronecker (funext h')

omit [Fintype E] in
theorem Models.lift {J : Ideal R} {A C : Matrix E E R}
    (h : Models (Ideal.Quotient.mk J) A C) :
    ∃ μ : R, ∀ x y, C x y - A x y * μ ∈ J := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨v,hv⟩ := hu.exists_right_inv
  obtain ⟨μ,hμ⟩ := Ideal.Quotient.mk_surjective v
  refine ⟨μ,fun x y => Ideal.Quotient.eq_zero_iff_mem.mp ?_⟩
  rw [map_sub,map_mul,hμ]
  have hh := Matrix.ext_iff.mpr he x y
  rw [Matrix.map_apply,Matrix.smul_apply,Matrix.map_apply,smul_eq_mul] at hh
  rw [hh,mul_right_comm,hv,one_mul,sub_self]

theorem place_pow_zero (v : FinPlace K) {ℓ : ℕ} (hv : v.resPrime.val = ℓ) (b : ℕ) :
    (ℓ : 𝓞 K ⧸ (v.asIdeal ^ v.e)^b)^b = 0 := by
  have hm := Roots.prime_power_mem v hv b
  rw [pow_mul] at hm
  have h := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [map_natCast,Nat.cast_pow] at h
  exact h

end Singmaster.Transport
end

end Src322

section Src323

noncomputable section
namespace Singmaster.Transport
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC.Witt
open Singmaster.Cuts Singmaster.Graph Singmaster.Probes Singmaster.Roots.Timing
open Real (log exp)
open scoped Classical
open Filter

namespace Landing

variable {K : Type} [Field K] [NumberField K]
  {s c₀ k n b M ν d : ℕ} [NeZero s] {B lo hi Y hp ep e : ℝ} {h : ℝ × ℝ}
  {P : Profile (Fin 4) s} {m : Fin 4 → ℕ} {U : Type} [Fintype U] [Nonempty U]
  (D : Roots.Plan (Fin (count (volume n B))) k)
  (F : Frame (𝓞 K) P (Relay.Slots m ν M) U D.ℓ b lo hi Y d hp ep h e)
  (A : Fin n → Vars k → ℤ)

abbrev Canal (c₀ : ℕ) (i : Fin n) :=
  Encloses (𝓞 K) P F.dst D.ℓ b
    (Relay.masks (m:=m) (ν:=ν) (M:=M) s c₀ (D.baseChannel (A i) s))
    (fun j => Relay.masks s c₀ (D.auxChannel j (A i) s)) h e

variable (c : ∀ i, Canal D F A c₀ i)

def listing : Listing K s n D where
  E := U
  α := Level (Fin 4) s lo
  δ := Level (Fin 4) s hi
  f := F.source
  g := F.target
  x := Box.val
  y := Box.val
  truth u i := F.truth (c i) (Journey.base D K m ν M) u
  aux w i := F.auxiliary (c i) (fun w : D.Label K => w.1) (Journey.aux D m ν M b) w

theorem lifts {G C k₁ k₂ : ℝ}
    (hlo : log (Fintype.card (Level (Fin 4) s lo)) ≤ B)
    (hhi : log (Fintype.card (Level (Fin 4) s hi)) ≤ G/2*B)
    (hu : log (Fintype.card U) ≤ C*D.L)
    (ht : ∀ u, Design (Journey.base D K m ν M u) k₁)
    (ha : ∀ w : D.Label K, Design (Journey.aux D m ν M b w) k₂)
    (h₁ : (n:ℝ)*(hp+(h.1+k₁+h.1)) ≤ (top D.L)*D.L/100)
    (h₂ : (n:ℝ)*(hp+(h.2+k₂+h.2)) ≤ exp (-180*(volume n B))*((top D.L)*D.L))
    (hb : b = bits (volume n B) (top D.L)) (hs : D.Splits K) :
    (listing D F A c).lifts G (n*C) hs := by
  have hbase (u i) : Design ((listing D F A c).truth u i) (hp+(h.1+k₁+h.1)) :=
    F.truth_design (c i) (Journey.base D K m ν M) ht u
  have haux (w i) : Design ((listing D F A c).aux w i) (hp+(h.2+k₂+h.2)) :=
    F.auxiliary_design (c i) (fun w : D.Label K => w.1) (Journey.aux D m ν M b) ha w
  refine ⟨place_balanced (I:=Fin n) F.source_even,place_balanced (I:=Fin n) F.target_even,log_tuple (n:=n) hlo,
    (log_tuple (n:=n) hhi).trans_eq ?_,(log_tuple (n:=n) hu).trans_eq ?_,
    fun u => bundle_inv (W:=(listing D F A c).truth) (u:=u) (hbase u),fun v u => bundle_arch (W:=(listing D F A c).truth) (u:=u) (hbase u) h₁ v,
    fun v w => bundle_arch (W:=(listing D F A c).aux) (u:=w) (haux w) h₂ v,?_⟩
  · unfold volume; rw [mul_left_comm]
  · rw [mul_assoc]
  · intro j v hv u
    rw [← hb]
    let f := Ideal.Quotient.mk ((v.asIdeal^v.e)^b)
    have hker : (v.asIdeal^v.e)^b ≤ RingHom.ker f := by unfold f; rw [Ideal.mk_ker]
    refine Models.lift (J:=(v.asIdeal^v.e)^b)
      (bundle_model (W:=(listing D F A c).truth) (W':=(listing D F A c).aux)
        (u:=u) (v:=D.matchAt j hs v hv u) (f:=f) ?_)
    intro i
    exact F.comparison (c i) (fun w : D.Label K => w.1)
      (Journey.base D K m ν M) (Journey.aux D m ν M b)
      (j:=u) (j':=D.matchAt j hs v hv u) (f:=f) (place_pow_zero v hv b)
      (Journey.model D j hs v hv u f hker)

private theorem left_rate (E V : Type) [Fintype E] [Fintype V] (l : ℝ) :
    exp (-l)*(Fintype.card E:ℝ)*Fintype.card V =
      (Fintype.card (E × V):ℝ)*exp (-l) := by
  rw [Fintype.card_prod, Nat.cast_mul, mul_assoc, mul_comm]

private theorem right_rate (E V : Type) [Fintype E] [Fintype V] (r : ℝ) :
    (exp (-r)/4 + exp (-r)/2 + exp (-r)/4)*(Fintype.card E:ℝ)*Fintype.card V =
      (Fintype.card (E × V):ℝ)*exp (-r) := by
  rw [show exp (-r)/4 + exp (-r)/2 + exp (-r)/4 = exp (-r) by ring]
  exact left_rate _ _ _

omit [Nonempty U] [Fintype U] in
private theorem view_one {p : ℕ} [Fact p.Prime] (P : Profile (Fin 4) s)
    (x : U → G (Fin 4) s ℤ) :
    P.view (p:=p) 1 x = fun j => sectionAt P.q P.a (castMask p (x j)) := by
  funext j
  rw [Profile.view,one_mul]

theorem splits {l r ω ε δ : ℝ} {E : Fin 4 → ℕ}
    (hc : 0 < c₀) (hdr : Journey.Drive s P.q E m ν M P.a ω ε δ)
    (ht : ∀ i j r, ((D.baseChannel (A i) s).R j).degreeOf r ≤ E (axis j r))
    (ha : ∀ i w j r, ((D.auxChannel w (A i) s).R j).degreeOf r ≤ E (axis j r))
    (hb : (b:ℝ) ≤ ε*ν)
    (hpc : ep = exp (-l)) (hper : e = exp (-r)/4)
    (hstep : Journey.bound s P.a ω ε δ ≤ exp (-r)/2) :
    (listing D F A c).splits P.q c₀ P.a l r A := by
  subst ep e
  filter_upwards [Journey.eventually_regular D K s m hc,
    eventually_all.mpr (fun i => F.truth_splits (c i) (Journey.base D K m ν M)),
    eventually_all.mpr (fun i => F.auxiliary_splits (c i) (fun w : D.Label K => w.1)
      (Journey.aux D m ν M b))] with p hR h₁ h₂ hp' f
  have hr := hR f
  constructor
  · intro i
    let z (u : Labels D.U) := Journey.shift D c₀ (A i) f
      (truePoint (𝓞 K) D.a D.l D.U D.θ D.d u)
    have hx := h₁ i (W.base.comp f) 1 z (exp (-r)/2) (fun u g =>
      (Journey.base_sends D (c₀:=c₀) (A i) hdr hr.nodes f g u (ht i) (hr.true u)).mono hstep)
    rw [left_rate,right_rate] at hx
    simp only [view_one,one_mul] at hx
    exact hx
  · intro i
    let z (w : D.Label K) := Journey.shift D c₀ (A i) f (D.point w)
    have hx := h₂ i (W.base.comp f) 1 z (exp (-r)/2) (fun w g =>
      (Journey.aux_sends D (c₀:=c₀) (b:=b) (A i) hdr hr.nodes f g w (ha i w.1)
        (hr.aux w) hb).mono hstep)
    rw [left_rate,right_rate] at hx
    simp only [view_one,one_mul] at hx
    exact hx

end Landing
end Singmaster.Transport
end

end Src323

section Src324

noncomputable section
namespace Singmaster.Transport
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC.Witt
open Singmaster.Cuts Singmaster.Graph Singmaster.Probes Singmaster.Roots.Timing
open Real (log exp)
open scoped Classical
open Filter

private theorem shipping {n Q T : ℕ} {X γ C μ H : ℝ}
    (hγ : 0 < γ) (h : (n:ℝ)*Q ≤ (T:ℝ)/γ) (hH : 0 ≤ H) (hX₀ : 0 ≤ X)
    (hμ : C*μ ≤ γ/1000) (hX : 1000*exp (-20*X) ≤ γ) :
    (n:ℝ)*(exp (-200*X)*Q*H+(C*μ*Q*H+γ/1000*Q*H+C*μ*Q*H)) ≤ T*H/100 ∧
    (n:ℝ)*(exp (-200*X)*Q*H+(exp (-200*X)*Q*H+exp (-200*X)*Q*H+exp (-200*X)*Q*H)) ≤
       exp (-180*X)*(T*H) := by
  have h₁ : exp (-200*X) ≤ γ/1000 * exp (-180*X) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (show exp (-20*X) ≤ γ/1000 by linarith)
      (Real.exp_pos _).le)
    rw [← Real.exp_add]
    exact le_of_eq (by congr 1; ring)
  have h₂ : exp (-200*X) ≤ γ/1000 :=
    h₁.trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (by linarith)))
  have hqt := (le_div_iff₀ hγ).mp h
  have hq := mul_le_mul_of_nonneg_right hqt hH
  have loc {x y : ℝ} (hxy : x ≤ y) :
      (n:ℝ)*(x*Q*H) ≤ (n:ℝ)*(y*Q*H) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hxy (Nat.cast_nonneg Q)) hH)
      (Nat.cast_nonneg n)
  constructor
  · linarith only [loc h₂,loc hμ,hq,mul_nonneg (Nat.cast_nonneg T) hH]
  · have hq' := mul_le_mul_of_nonneg_right hq (Real.exp_pos (-180*X)).le
    have h0 : 0 ≤ exp (-180*X)*(T*H) := by positivity
    linarith only [loc h₁,hq',h0]

variable {K : Type} [Field K] [NumberField K]
  {s q t k n j : ℕ} [NeZero s]
  {η ρ γ a κ B w Aq μ C C' Cgear : ℝ}
  {D : Roots.Plan (Fin (count (volume n B))) k}
  {Gm : Geometry (Fin 4) s} {g : Gear s a κ B}

theorem supply
    (u : Run s q t k Gm.c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)
    (r : g.Ready Gm D γ μ η Cgear)
    (hav : Schedule.Available Gm a κ j B C μ (volume n B) Aq C' D.L)
    (hB : 2*(W₀ (Fin 4) s:ℝ) ≤ B)
    (hμ : C*μ ≤ γ/1000)
    (hX : 1000*exp (-20*(volume n B)) ≤ γ)
    (A : Fin n → Vars k → ℤ) (hA : ∀ i, Roots.Plan.Signs (A i))
    (hs : D.Splits K) :
    Cuts.Supply s Gm.c₀ γ a (2*Schedule.ratio s^j) ((n:ℝ)*(C'+Cgear))
      (Schedule.lambda (Fin 4) s*B) (κ*B) A hs := by
  let P : Profile (Fin 4) s := ⟨(channels γ n (top D.L)),a,u.clock.many,g.a_pos,g.a_small⟩
  let : Nonempty (Relay.Slots (g.m D) (g.ν (channels γ n (top D.L))) g.M) :=
    ⟨fun _ => 0,fun i => ⟨⟨0,r.nm i⟩,⟨0,r.pos⟩⟩⟩
  obtain ⟨U,fU,nU,hU,⟨F⟩⟩ := hav P rfl u.clock.lower u.clock.upper
    (bits (volume n B) (top D.L)) u.clock.bpos u.clock.bmax (𝓞 K) (Relay.Slots (g.m D) (g.ν (channels γ n (top D.L))) g.M) _ D.ℓ
    (fun i => (D.hp i).pos) u.window.coprime₀ (fun i => (u.window.interval i).2)
  let c (i : Fin n) : Landing.Canal D F A Gm.c₀ i :=
    Classical.choice (F.enclose (r.masks (A i) (hA i)))
  refine ⟨Landing.listing D F A c,?_,?_⟩
  · obtain ⟨hlo,hhi⟩ := Schedule.alphabet hB j
    obtain ⟨hp,hp'⟩ := shipping u.bulk.fixed.cal.gamma_pos u.clock.total u.Hpos.le
      (zero_le_one.trans u.bulk.hX) hμ hX
    refine Landing.lifts D F A c (k₁:=γ/1000*(channels γ n (top D.L))*D.L) (k₂:=exp (-200*(volume n B))*(channels γ n (top D.L))*D.L)
      hlo ?_ ?_ ?_ ?_ hp hp' rfl hs
    · rw [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
      exact hhi
    · rw [add_mul]
      exact hU.trans (add_le_add le_rfl r.slots)
    · intro u'
      exact (Journey.base_design D (s:=s) r.baseCeil u' r.baseCap).mono r.baseCost
    · intro w'
      exact (Journey.aux_design D (s:=s) r.auxCeil w' (r.auxCap w'.1)
        u.clock.bpos r.limit).mono (r.auxCost w'.1)
  · refine Landing.splits D F A c u.bulk.fixed.hc₀ r.drive
      (fun i => r.baseDegree (A i) (hA i)) (fun i => r.auxDegree (A i) (hA i))
      r.eps ?_ ?_ ?_
    · rw [neg_mul]
    · rw [neg_mul]
    · rw [← neg_mul]
      exact g.good

end Singmaster.Transport
end

end Src324

section Src325

namespace Singmaster
open Roots.Timing Probes Graph Transport Filter Real

theorem eventually_multiple {d : ℕ} (hd : 0 < d) {P : ℕ → Prop}
    (h : ∀ᶠ n in atTop, P n) : ∃ n, d ∣ n ∧ P n := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp h
  exact ⟨m*d,dvd_mul_left _ _,hm _ (Nat.le_mul_of_pos_right m hd)⟩

theorem outer : Outer := by
  by_contra ho
  obtain ⟨s,q,t,j,ρ,γ,a,κ,B,τ,C,ns,Gm,z⟩ := Roots.Timing.first
  let μ := min 1 (γ/1000/C)
  have hg := z.cal.gamma_pos
  have hC := z.hC
  have hμ : 0 < μ := by unfold μ; positivity
  have hm : C*μ ≤ γ/1000 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  obtain ⟨g⟩ := Gear.exists_gear (s:=s) κ B z.cal.aperture_pos z.cal.aperture_le
  have hkg := g.admits Gm.c₀ z.hB hg hμ
  obtain ⟨k,hk,η₀,hη₀,hηk⟩ := ((eventually_gt_atTop (0:ℕ)).and hkg).exists
  let η := min η₀ (min (1/4) (1/(16*((t:ℝ)+1))))
  have hη : 0 < η := by unfold η; positivity
  have hη' : η ≤ 1/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hηt : η*t ≤ 1/16 := by
    have h : η ≤ 1/(16*((t:ℝ)+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have h' := (le_div_iff₀ (show (0:ℝ) < 16*(t+1) by positivity)).mp h
    linarith only [h',hη]
  have fixed := z.fixed hk hη hη' hηt
  have hng := hηk η hη (min_le_left _ _)
  have hns := fixed.eventually_schedule (breadth s j τ) (W₀ (Fin 4) s)
  have hnx := (volume_atTop z.hB).eventually (z.ready μ hμ (min_le_left _ _))
  have hne : ∀ᶠ n : ℕ in atTop, 1000*exp (-20*volume n B) ≤ γ :=
    (volume_atTop z.hB).eventually (exp_shrinks (by norm_num) hg 1000)
  have hlog : ∀ᶠ n : ℕ in atTop, ((k:ℝ)+5)*log 4 ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨n,hd,hn,hX,hr,hf,bulk,Aq,hAq,hclock⟩ :=
    eventually_multiple (d:=(2^(k+5))^2) (by positivity)
      (hlog.and (hne.and (hnx.and (hng.and hns))))
  obtain ⟨Cgear,_,hfits⟩ := hf Aq hAq
  obtain ⟨C',_,hav⟩ := hr Aq hAq
  let E := 1600*(words (volume n B):ℝ)*(1+Price.fmtSlope k (D₀ q t)
    (wProbeCost s q t) (volume n B) (rangeG s j) ((n:ℝ)*(C'+Cgear)))
  have hE : ∀ᶠ H : ℝ in atTop, E ≤ top H := by
    filter_upwards [eventually_ge_atTop E] with H hH
    exact hH.trans (Nat.le_ceil _)
  obtain ⟨D,u,⟨hfit,hav',hT⟩,_⟩ := bulk.instantiate hclock ho (hfits.and (hav.and hE)) 0
  obtain ⟨K,hK,hNK,_,_,hs⟩ := D.exists_field
  have rd := g.ready Gm hfit u
  exact Cuts.exclude_supply u (z.scales n bulk.hn) (rangeG_pos s j) hn hd hT
    (z.loss n bulk.hn) hs (fun A hA => Transport.supply u rd hav' z.hW hm hX A hA hs)

theorem singmaster_of_inner (hi : InteriorInput) : Statement :=
  of_conflict_and_interior outer hi

open Topology in
theorem asymptotic_of_outer (ho : Outer) : OuterAsymptotic := by
  obtain ⟨m, hm⟩ := outer_iff_cutoff.mp ho
  intro t u v hu hv hlt h₁ h₂ h₃
  have hp : 0 < (m:ℝ)+1 := by positivity
  obtain ⟨n, hu', ht, hr⟩ := ((h₁.eventually (eventually_ge_atTop (m+2))).and
    ((h₂.eventually (eventually_gt_atTop 0)).and
      (h₃.eventually (gt_mem_nhds (one_div_pos.mpr hp))))).exists
  refine hm (t n) (u n) (v n) ⟨hu n,hv n,hu',hlt n,?_⟩
  have hv' : (1:ℝ) ≤ (v n).2 := by exact_mod_cast (hv n).1
  have ht' : 0 < (t n:ℝ) := by
    obtain ⟨hk,ha,he⟩ := hv n
    have := row_le_choose hk ha
    exact_mod_cast (by omega : 0 < t n)
  have hr' := (div_lt_div_iff₀ ht hp).mp hr
  have hnn := mul_nonneg (Nat.cast_nonneg ((v n).2)) (Real.log_nonneg hv')
  have hpow : ((v n).2:ℝ)^(m*(v n).2) ≤ (t n:ℝ) := by
    apply (Real.log_le_log_iff (pow_pos (zero_lt_one.trans_le hv') _) ht').mp
    rw [Real.log_pow,Nat.cast_mul]
    linarith only [hr',hnn]
  exact_mod_cast hpow

theorem outer_asymptotic : OuterAsymptotic := asymptotic_of_outer outer

theorem outer_uniform : ∃ m : ℕ, ∀ t : ℕ, (outside t m).ncard ≤ 1 := by
  obtain ⟨m, hm⟩ := outer_iff_cutoff.mp outer
  exact ⟨m,outside_unique hm⟩

end Singmaster

end Src325
