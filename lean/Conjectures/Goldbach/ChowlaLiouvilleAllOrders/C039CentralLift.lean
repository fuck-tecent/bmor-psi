import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C033CentralLift
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C038Lift

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.CentralLift.Gates
/-! # Simultaneous transport and regularity over all radii -/

noncomputable section

namespace Chowla.CentralLift

open Finset Chowla.Clusters Chowla.Lift
noncomputable section

variable {α ι : Type*} {F : Scheme α ι} {E G : Edges α} {σ θ ξ : ℝ} {r i : ℕ}

/-- The terminal radius bounds every constant used through a lifting round. -/
structure Sized (F : Scheme α ι) (σ θ : ℝ) : Prop where
  ready : F.Ready F.initial σ θ
  packing : (F.packConst (F.radii F.initial 11) : ℝ) ≤ F.N^((9 : ℝ)/10)
  movement : 2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) ≤ F.N^((9 : ℝ)/10)

theorem Sized.pack_error (h : Sized F σ θ) :
    (F.packConst (F.radii F.initial 11) : ℝ) * F.N^((2:ℝ)/100) ≤ F.weak * F.N := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.packing (Real.rpow_nonneg hp.le _)).trans
  unfold Scheme.weak Frame.weak
  rw [← Real.rpow_add hp, show F.pos.N ^ ((-1:ℝ)/10000) * F.N =
    F.N ^ ((-1:ℝ)/10000 + 1) by rw [Real.rpow_add hp,Real.rpow_one]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

theorem Sized.movement_error (h : Sized F σ θ) :
    2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) * F.N^((105:ℝ)/100) ≤
      F.weak * F.N^2 := by
  have hp := h.ready.pos
  apply (mul_le_mul_of_nonneg_right h.movement (Real.rpow_nonneg hp.le _)).trans
  unfold Scheme.weak Frame.weak
  rw [← Real.rpow_add hp, show F.pos.N ^ ((-1:ℝ)/10000) * F.N^2 =
    F.N ^ ((-1:ℝ)/10000 + 2) by rw [Real.rpow_add hp,Real.rpow_two]]
  exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)

variable [Fintype α] [DecidableEq α]

theorem Sized.cover (h : Sized F σ θ) (hi : i ≤ 11) :
    ∃ K bad, F.Covers (F.radii F.initial i) F.threshold K ∧ bad ⊆ F.pool ∧
      (∀ z ∉ bad, F.Regular (F.radii F.initial i) F.threshold z) ∧
      (∑ T ∈ K, T.card) ≤ 3 * Fintype.card α * F.P.card ∧
      (bad.card : ℝ) ≤ (F.packConst (F.radii F.initial 11) : ℝ) *
        Fintype.card α * F.N^((2 : ℝ)/100) := by
  have hc := h.ready.nonneg.trans (F.radii_ge h.ready.nonneg i)
  have hs := F.small_mono (F.le_grow (hc.trans (F.le_outer hc))) (h.ready.small hi)
  have hle : (F.packConst (F.radii F.initial i) : ℝ) ≤ (F.packConst (F.radii F.initial 11) : ℝ) :=
    Nat.cast_le.mpr (Nat.mul_le_mul_left _
      (width_mono (mul_le_mul_of_nonneg_left (F.outer_mono
        (F.radii_mono h.ready.nonneg hi)) (by norm_num))))
  have hk := (hle.trans h.packing).trans (Real.rpow_le_rpow_of_exponent_le h.ready.hN
    (by norm_num : (9:ℝ)/10 ≤ 98/100))
  obtain ⟨K,bad,hK,hb,hr,hsize,he⟩ := F.covering_power hc hs h.ready.hN hk h.ready.width_threshold
  exact ⟨K,bad,hK,hb,hr,hsize,he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (Nat.cast_nonneg _)) (Real.rpow_nonneg h.ready.pos.le _))⟩

theorem Sized.exceptions (h : Sized F σ θ) (hr : r ∈ F.P) (hi : i ≤ 11) :
    ((F.exceptional (F.outer (F.radii F.initial i)) r F.cutoff).card : ℝ) ≤
      2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) *
        Fintype.card α * F.N^((105 : ℝ)/100) := by
  have hc := h.ready.nonneg.trans (F.radii_ge h.ready.nonneg i)
  have hs := F.small_mono (F.le_grow (hc.trans (F.le_outer hc))) (h.ready.small hi)
  have hle := F.outer_mono (F.radii_mono h.ready.nonneg hi)
  have hm : F.moveConst (F.outer (F.radii F.initial i)) ≤
      F.moveConst (F.outer (F.radii F.initial 11)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (width_mono
      (mul_le_mul_of_nonneg_left hle (by norm_num))))
      (Nat.add_le_add (Nat.pow_le_pow_left (width_mono hle) _)
        (Nat.pow_le_pow_left (width_mono hle) _))
  apply (F.exceptional_power hr hs).trans
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg h.ready.pos.le _)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) (by norm_num)

theorem Sized.exception_sum (h : Sized F σ θ) (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∑ r ∈ F.P, ((F.exceptional (F.outer (F.radii F.initial i)) r F.cutoff).card : ℝ) ≤
      ξ * Fintype.card α * F.N^3 := by
  calc
    _ ≤ ∑ _ ∈ F.P, (ξ * F.N^2 * Fintype.card α) := by
      refine sum_le_sum fun r hr => (h.exceptions hr (show i ≤ 11 by omega)).trans ?_
      rw [mul_right_comm _ (Fintype.card α : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (h.movement_error.trans (mul_le_mul_of_nonneg_right hξ (sq_nonneg _))) (Nat.cast_nonneg _)
    _ = _ := by rw [sum_const,nsmul_eq_mul]; unfold Scheme.N Scheme.P Frame.N; ring

theorem Sized.regular_set (h : Sized F σ θ) :
    ∃ B : ℕ → Finset α,
      (∀ r, ∀ x ∉ B r, F.Regular (F.radii F.initial 11) F.threshold (x,r)) ∧
      ∑ r ∈ F.P, ((B r).card : ℝ) ≤ F.weak * Fintype.card α * F.N := by
  obtain ⟨_,bad,_,_,hr,_,hb⟩ := h.cover (i := 11) le_rfl
  let B := fun r => univ.filter fun x => (x,r) ∈ bad
  refine ⟨B,fun r x hx => hr _ (fun hz => hx (mem_filter.mpr ⟨mem_univ _,hz⟩)),?_⟩
  have hle : ∑ r ∈ F.P, (B r).card ≤ bad.card := by
    calc
      _ ≤ ∑ r ∈ F.P, (bad.filter (fun z => z.2 = r)).card := by
        refine sum_le_sum fun r _ => card_le_card_of_injOn (fun x => (x,r)) ?_ ?_
        · exact fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).2,rfl⟩
        · exact (Prod.mk_left_injective r).injOn
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter _ _ Prod.snd]
        exact card_filter_le _ _
  have hle' : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ bad.card := by exact_mod_cast hle
  apply (hle'.trans hb).trans
  rw [mul_right_comm _ (Fintype.card α : ℝ), mul_right_comm F.weak]
  exact mul_le_mul_of_nonneg_right h.pack_error (Nat.cast_nonneg _)

theorem Sized.one_gate (h : Sized F σ θ) (he : F.Respects E)
    (hi : i ≤ 10) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ E' ≤ remove E (D r), ∀ V, F.Gate E E' V r ξ (F.radii F.initial i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 4 * ξ * Fintype.card α * F.N^3 := by
  obtain ⟨K,_,hc,_,_,hk,_⟩ := h.cover (i := i) (by omega)
  let A := fun r => F.exceptional (F.outer (F.radii F.initial i)) r F.cutoff
  let B := failed E F.P K ξ
  refine ⟨fun r => A r ∪ B r,?_,?_⟩
  · intro r E' hle V
    refine ⟨K,hc,?_⟩
    intro x y p q _ _ hp
    obtain ⟨hpq,hn,_⟩ := mem_remove.mp (hle x y hp)
    exact ⟨hpq, fun h => hn (mem_union_left _ h),
      useful_of_not_failed (F.labelling he) hpq (fun h => hn (mem_union_right _ h))⟩
  calc
    _ ≤ ∑ r ∈ F.P, (((A r).card : ℝ) + (B r).card) :=
      sum_le_sum fun r _ => by exact_mod_cast card_union_le (A r) (B r)
    _ ≤ _ := by
      rw [sum_add_distrib]
      exact (add_le_add (h.exception_sum hi hξ)
        (failed_count (F.labelling he) (h.ready.weak_pos.le.trans hξ) K hk)).trans
        (le_of_eq (by unfold Scheme.N Scheme.P Frame.N; ring))

theorem Sized.all_gates (h : Sized F σ θ) (he : F.Respects E) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, ∀ i ≤ 10, ∀ E' ≤ remove E (D r), ∀ V, F.Gate E E' V r ξ (F.radii F.initial i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 44 * ξ * Fintype.card α * F.N^3 := by
  choose D hg hs using fun i : Fin 11 => h.one_gate he (i := i.val) (by omega) hξ
  let T := fun r => univ.biUnion (fun i => D i r)
  refine ⟨T,?_,?_⟩
  · intro r i hi E' he'
    let j : Fin 11 := ⟨i,by omega⟩
    apply hg j r
    rintro x y ⟨p,q⟩ hp
    obtain ⟨h1,h2,h3⟩ := mem_remove.mp (he' x y hp)
    have sub : D j r ⊆ T r := subset_biUnion_of_mem (fun k => D k r) (mem_univ j)
    exact mem_remove.mpr ⟨h1, fun h => h2 (sub h), fun h => h3 (sub h)⟩
  calc
    _ ≤ ∑ i : Fin 11, ∑ r ∈ F.P, ((D i r).card : ℝ) :=
      sum_biUnion_card F.P univ (fun r i => D i r)
    _ ≤ ∑ _ : Fin 11, 4 * ξ * Fintype.card α * F.N^3 := sum_le_sum fun i _ => hs i
    _ = _ := by simp; ring

end
end Chowla.CentralLift
end

-- Chowla.CentralLift.Forbidden
/-! # Marked labels and symmetric edge choices -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift
open scoped Classical
namespace Chowla.CentralLift

variable {α ι : Type*} {F : Scheme α ι} {E : Edges α} {σ θ ξ a Y : ℝ} {U : Finset α}

namespace Marked
variable (M : Marked F)

/-- The estimate takes account of both labels at each vertex. Reversal
then excludes both labels at each endpoint. -/
def Few : Prop := ∀ x, 2*((M.bad x).card : ℝ) ≤ F.N^((9:ℝ)/10)

variable [Fintype α] [DecidableEq α]

def forbidden (E : Edges α) : Finset (Arc α) :=
  univ.biUnion fun x => ((row E univ x).filter fun a =>
    a.2.1 ∈ M.bad x ∨ a.2.2 ∈ M.bad x).image (Prod.mk x)

@[simp] lemma mem_forbidden {x y : α} {p q : ℕ} :
    (x,y,p,q) ∈ M.forbidden E ↔ (p,q) ∈ E x y ∧ (p ∈ M.bad x ∨ q ∈ M.bad x) := by
  simp [forbidden]

lemma forbidden_count (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few) :
    ((M.forbidden E).card : ℝ) ≤ F.weak * Fintype.card α * F.N^2 := by
  have hN := h.ready.pos
  have hpow : F.N^((9:ℝ)/10) * F.N ≤ F.weak * F.N^2 := by
    unfold Scheme.weak Frame.weak
    change _ ≤ F.N^((-1:ℝ)/10000) * F.N^2
    rw [show F.N^((9:ℝ)/10) * F.N = F.N^((9:ℝ)/10 + 1) by
      rw [Real.rpow_add hN,Real.rpow_one],
      ← Real.rpow_two F.N, ← Real.rpow_add hN]
    exact Real.rpow_le_rpow_of_exponent_le h.ready.hN (by norm_num)
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : α, F.weak * F.N^2 := by
      refine sum_le_sum fun x _ => ?_
      refine (Nat.cast_le.mpr card_image_le).trans ?_
      let T := (row E univ x).filter fun a => a.2.1 ∈ M.bad x ∨ a.2.2 ∈ M.bad x
      have hle := (F.labelling he).delete_cost univ x (M.bad x) (M.bad x) false T
        (filter_subset _ _) (fun z hz => (mem_filter.mp hz).2.imp_right Or.inl)
      apply (Nat.cast_le.mpr hle).trans
      simp only [Bool.toNat_false,add_zero,Nat.cast_mul,← two_mul]
      exact (mul_le_mul_of_nonneg_right (hf x) hN.le).trans hpow
    _ = _ := by simp;ring

lemma all_gates (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few) (hξ : F.weak ≤ ξ) :
    ∃ D : ℕ → Finset (Arc α),
      (∀ r, M.forbidden E ⊆ D r) ∧
      (∀ r, ∀ i ≤ 10, ∀ V, F.Gate E (remove E (D r)) V r ξ (F.radii F.initial i)) ∧
      ∑ r ∈ F.P, ((D r).card : ℝ) ≤ 45 * ξ * Fintype.card α * F.N^3 := by
  obtain ⟨D,hg,hcount⟩ := h.all_gates he hξ
  refine ⟨fun r => D r ∪ M.forbidden E,fun _ => subset_union_right,?_,?_⟩
  · intro r i hi V
    apply hg r i hi _ _ V
    rintro x y ⟨p,q⟩ hz
    obtain ⟨h₁,h₂,h₃⟩ := mem_remove.mp hz
    exact mem_remove.mpr ⟨h₁,fun h => h₂ (mem_union_left _ h),fun h => h₃ (mem_union_left _ h)⟩
  · calc
      _ ≤ ∑ r ∈ F.P, ((D r).card + ((M.forbidden E).card : ℝ)) :=
        sum_le_sum fun _ _ => by exact_mod_cast card_union_le _ _
      _ ≤ _ := by
        rw [sum_add_distrib, sum_const,nsmul_eq_mul]
        have hf' := (M.forbidden_count h he hf).trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hξ (Nat.cast_nonneg _))
            (sq_nonneg _))
        apply (add_le_add hcount (mul_le_mul_of_nonneg_left hf' (Nat.cast_nonneg _))).trans
        exact le_of_eq (by unfold Scheme.N Scheme.P Frame.N;ring)

end Marked
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.One
/-! # A single central coefficient lift -/

noncomputable section

namespace Chowla.CentralLift.Marked

open Finset Chowla.Paths Chowla.Clusters Chowla.Lift
open scoped Classical
noncomputable section

variable {α ι : Type*} [Fintype α] [DecidableEq α]
  {F : Scheme α ι} (M : Marked F) {E : Edges α} {σ θ a Y t d β C ε : ℝ}
  {U W : Finset α} {V : ℕ → Finset α}

theorem choice (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few)
    (hY : (Fintype.card α : ℝ) ≤ 2 * Y) (ha : 0 < a)
    (hA : a*F.N ≤ (F.available U σ Y).card) :
    ∃ (r : ℕ) (Ds Dw : Finset (Arc α)) (B : Finset α),
      r ∈ F.available U σ Y ∧ M.forbidden E ⊆ Dw ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Ds) V r θ (F.radii F.initial i)) ∧
      (∀ i ≤ 10, ∀ V, F.Gate E (remove E Dw) V r F.weak (F.radii F.initial i)) ∧
      (∀ x ∉ B, F.Regular (F.radii F.initial 11) F.threshold (x,r)) ∧
      2 * (Ds.card : ℝ) ≤ (600*θ/a) * (Y*F.N^2) ∧
      2 * (Dw.card : ℝ) ≤ (600*F.weak/a) * (Y*F.N^2) ∧
      2 * (B.card : ℝ) ≤ (600*F.weak/a) * Y := by
  obtain ⟨Ds,_,hs,hs'⟩ := M.all_gates h he hf h.ready.hθ
  obtain ⟨Dw,hm,hw,hw'⟩ := M.all_gates h he hf le_rfl
  obtain ⟨B,hb,hb'⟩ := h.regular_set
  have ht := h.ready.theta_pos
  have hw0 := h.ready.weak_pos
  have hN := h.ready.pos
  have hA' : F.available U σ Y ⊆ F.P := filter_subset _ _
  have hbb : ∑ r ∈ F.P, ((B r).card : ℝ) ≤ 50 * F.weak * Fintype.card α * F.N := by
    exact hb'.trans (by
      rw [mul_assoc (50:ℝ), mul_assoc (50:ℝ)]
      exact le_mul_of_one_le_left (by positivity) (by norm_num))
  obtain ⟨r,hr,h1,h2,h3⟩ := choose_label Ds Dw B hA' ha hN ht hw0
    (by norm_num : (0:ℝ) ≤ 50) hY hA
    (hs'.trans (by gcongr; norm_num)) (hw'.trans (by gcongr; norm_num)) hbb
  norm_num only [show (12:ℝ)*50=600 by norm_num] at h1 h2 h3
  exact ⟨r,Ds r,Dw r,B r,hr,hm r,hs r,hw r,hb r,h1,h2,h3⟩

/-- Lift at one of the primes. A small exceptional set of irregular vertices
is deleted at the end of the round. Regularity is used only when choosing
the final roots, so the starting set may include irregular vertices. -/
theorem single (h : Sized F σ θ) (he : F.Respects E) (hf : M.Few) (hroom : M.Room) (hsym : Balanced E)
    (hpos : Positions E F.X F.P Y F.Q)
    (hd : Design (1/Y) (kernel Y F.P E) U W V t d σ β)
    (hmaj : Majorant (1/Y) C ε (kernel Y F.P E))
    (hσ : C*σ ≤ t/2) (hsmall : 24 * (1 + F.J₀) * σ ≤ t^3) (hlarge : 8 ≤ t^3 * F.N)
    (hs : 600*θ/(t^3/4) < β/4) (hw : ε ≤ 600*F.weak/(t^3/4)) :
    ∃ (H : Edges α), H ≤ E ∧ Balanced H ∧
      countEdges E univ univ - countEdges H univ univ ≤
        (2 + 20*(2/d)^6) * (600*F.weak/(t^3/4)) * (Y * F.N^2) ∧
      ∃ (r : ℕ), r ∈ F.P ∧ ∃ τ : α → Coeff, Lifted F H r τ := by
  have hY := hpos.ypos
  have hN := h.ready.pos
  have hP : 0 < F.P.card := Nat.cast_pos.mp hN
  have hY' : (Fintype.card α : ℝ) ≤ 2*Y := by simpa using hpos.card_bound univ
  have ht := hd.dpos.trans_le hd.small
  have hdeg (u) (hu : u ∈ U) : t*F.N^2 ≤ (row E W u).card := by
    have h' := hd.toRight u hu
    rwa [kernel_degree hY, le_div_iff₀ (by positivity)] at h'
  have hs0 := h.ready.weak_pos.le.trans h.ready.hσ
  have hav := F.many_starts he h.ready.base_le hY' hY hN hs0 ht.le ((mass_ge hY).mp hd.left)
    W hdeg hsmall hlarge
  obtain ⟨r,Ds,Dw,B,hr,hban,hgs,hgw,hreg,h1,h2,h3⟩ := M.choice h he hf hY' (by positivity) hav
  obtain ⟨hr,hseed⟩ := mem_filter.mp hr
  have hseed' : σ*Y ≤ (F.seeds U σ r).card := by
    linarith only [hseed,mul_nonneg hs0 hY.le]
  have hsub : F.seeds U σ r ⊆ U := filter_subset _ _
  have h1' := h1.trans_lt (mul_lt_mul_of_pos_right hs (show 0 < Y * F.N^2 by positivity))
  obtain ⟨H,Z,hH,hHb,hZ,hB,hz,hcost,hpath⟩ := spread_labels hpos hsym hP hd hmaj hsub hseed'
    Ds Dw B hw hσ h1' h2 h3
  refine ⟨H,hH.trans (remove_le _ _),hHb,hcost,r,hr,?_⟩
  apply M.advance h.ready he hr hroom (fun i hi => hgs i (by omega) (V 4))
    (fun i hi => hgw (4+i) (by omega) (V 4))
    (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
    (fun {x y} hp => support_link hY hP hd (remove_le _ _) x y hp)
    (fun _ hy => (mem_filter.mp hy).2) hZ (fun x hx => hreg x (hB x hx)) hpath
  · intro x y p q hp
    have hv := hz hp
    exact ⟨hv.1,hv.2,hH x y hp⟩
  · intro x y p q hp hbad
    obtain ⟨h₁,h₂,-⟩ := mem_remove.mp (hH x y hp)
    exact h₂ (hban (M.mem_forbidden.mpr ⟨h₁,Or.inr hbad⟩))

end
end Chowla.CentralLift.Marked
end

-- Chowla.CentralLift.Progress
/-! # Accumulating central corrections in the original variable -/

noncomputable section
noncomputable section
open Finset Chowla.Lift Chowla.Paths
namespace Chowla.CentralLift.Geometry

variable {α ι : Type*} {F : Geometry α ι} {E G : Edges α} {m r n : ℕ} {τ ψ : α → Coeff}
  {σ θ Y β C t d : ℝ}

abbrev start (F : Geometry α ι) : Scheme α ι := F.system 1 0

lemma sized_system (h : Sized F.start σ θ) (m : ℕ) (τ : α → Coeff) :
    Sized (F.system m τ) σ θ := by
  obtain ⟨⟨a,b,c,d,e,f,g,h⟩,i,j⟩ := h
  exact ⟨⟨a,b,c,d,e,f,g,h⟩,i,j⟩

lemma Corrects.respects (h : F.Corrects E m τ) (he : F.Respects E) :
    (F.system m τ).Respects E := by
  refine ⟨he.1,?_⟩
  intro x y p q hp
  obtain ⟨c,A,hA⟩ := he.2 hp
  obtain ⟨B,hB⟩ := (h.2 hp hA).normal
  exact ⟨c,B,A,hA,hB⟩

lemma Corrects.combine (h : F.Corrects E m τ) (hle : G ≤ E)
    (k : Lifted (F.system m τ) G r ψ) :
    F.Corrects G (m*r) (fun x => τ x + shift m (ψ x)) := by
  constructor
  · intro x i hi
    simp only [Pi.add_apply,h.1 x i hi,shift,k.1 x i hi,mul_zero,add_zero]
  intro x y p q hp c A hA
  obtain ⟨B,hB⟩ := (h.2 (hle x y hp) hA).normal
  have hl := k.2 hp (c := c) (A := B) ⟨A,hA,hB⟩
  intro i hi hd
  obtain ⟨z,hz⟩ := hl i hi hd
  refine ⟨z,?_⟩
  have hb := hB.2 i hi hd
  simp only [Pi.add_apply,Pi.sub_apply,shift,Nat.cast_mul,mul_pow] at hb hz ⊢
  linear_combination hb + (m:ℤ)^i * hz

/-- The iteration invariant. The correction is always integral in the
original variable, whereas the graph gets sparser at each step. -/
def Progress (F : Geometry α ι) (n : ℕ) (E : Edges α) : Prop :=
  ∃ (m : ℕ) (τ : α → Coeff), F.pos.Q^n ≤ m ∧ F.Corrects E m τ

theorem Progress.initial (F : Geometry α ι) (E : Edges α) : F.Progress 0 E := by
  refine ⟨1,0,by simp,fun _ _ _ => rfl,?_⟩
  intro x y p q hp c A hA i hi hd
  simp

theorem Progress.sub (h : F.Progress n E) (hle : G ≤ E) : F.Progress n G := by
  obtain ⟨m,τ,hl,hτ,h⟩ := h
  exact ⟨m,τ,hl,hτ,fun {x y _ _} hp => h (hle x y hp)⟩

theorem Respects.sub (h : F.Respects E) (hle : G ≤ E) : F.Respects G :=
  ⟨fun {x y _ _} hp => h.1 (hle x y hp),fun {x y _ _} hp => h.2 (hle x y hp)⟩

variable [Fintype α] [DecidableEq α]

theorem Progress.advance (S : Separation F) {U W : Finset α} {V : ℕ → Finset α}
    (h : F.Progress n E) (he : F.Respects E)
    (hsize : Sized F.start σ (supply t β))
    (hfew : (S.marks 1 one_pos 0).Few) (hroom : (S.marks 1 one_pos 0).Room)
    (hsym : Balanced E) (hpos : Positions E F.pos.X F.pos.P Y F.pos.Q)
    (hd : Design (1/Y) (kernel Y F.pos.P E) U W V t d σ β) (hβ : 0 < β)
    (hmaj : Majorant (1/Y) C (spectralError F.pos.N) (kernel Y F.pos.P E))
    (hσ : C*σ ≤ t/2) (hsmall : 24*(1 + F.J₀)*σ ≤ t^3) (hr : Round F.pos.N t d σ β) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧
      countEdges E univ univ - countEdges G univ univ ≤ stageLoss F.pos.N * (Y * F.pos.N^2) ∧
      F.Progress (n+1) G := by
  obtain ⟨m,τ,hQ,hτ⟩ := h
  have hposQ := F.pos.Qpos
  have hm : 0 < m := Nat.cast_pos.mp ((pow_pos hposQ n).trans_le hQ)
  unfold Round at hr
  obtain ⟨G,hG,hs,hc,r,hpr,ψ,hψ⟩ := (S.marks m hm τ).single
    (sized_system hsize m τ) (hτ.respects he) hfew hroom hsym hpos hd hmaj hσ hsmall
    hr.large (strong_gap (hd.dpos.trans_le hd.small) hβ) hr.major
  refine ⟨G,hG,hs,hc.trans (mul_le_mul_of_nonneg_right hr.loss
    (mul_nonneg hpos.ypos.le (sq_nonneg _))),m*r,_,?_,hτ.combine hG hψ⟩
  rw [pow_succ,Nat.cast_mul]
  exact mul_le_mul hQ (F.pos.band _ hpr).1 hposQ.le (Nat.cast_nonneg _)

end Chowla.CentralLift.Geometry
end
end

-- Chowla.CentralLift.Rigidity
/-! # Interpolation on physical windows and division of branch coefficients -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {A B : Coeff} {a b d : ℕ}

def plusConst (A : Coeff) (k : ℤ) : Coeff := A + (fun i => if i = 0 then k else 0)

lemma plusConst_eval (d : ℕ) (A : Coeff) (k : ℤ) (t : ℝ) :
    rightEval d (plusConst A k) t = rightEval d A t + k := by
  rw [plusConst,eval_add]
  simp [rightEval,coeffEval]

lemma compare_scaled {k l : ℤ} {C R H : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ t : ℝ, |t-C| ≤ R →
      |(rightEval d A (t/a)+k) - (rightEval d B (t/b)+l)| ≤ H)
    (hw : ((a:ℝ)*b) * max 1 (Poly.interpolation d * H) < R) :
    ∀ i : ℕ, 0 < i → i ≤ d → A i * (b:ℤ)^i = B i * (a:ℤ)^i := by
  intro i hi hd
  have hh := Poly.compare_integer (i := i) (c := C) ha hb
    (plusConst A k) (plusConst B l) d
    (by simpa only [rightEval] using
      (show ∀ t : ℝ, |t-C| ≤ R →
        |rightEval d (plusConst A k) (t/a) - rightEval d (plusConst B l) (t/b)| ≤ H by
        simpa only [plusConst_eval] using h)) hw hi hd
  simp only [plusConst,Pi.add_apply,ite_eq_right hi.ne',add_zero] at hh
  exact_mod_cast hh

lemma descend_pair (hcop : Nat.Coprime a b) (hA : Degree d A) (hB : Degree d B)
    (h : ∀ i : ℕ, 0 < i → i ≤ d → A i * (b:ℤ)^i = B i * (a:ℤ)^i) :
    ∃ D : Coeff, Degree d D ∧ A = shift a D ∧
      ∀ i : ℕ, 0 < i → i ≤ d → A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i := by
  let U (i : ℕ) := (a^i).gcdA (b^i)
  let V (i : ℕ) := (a^i).gcdB (b^i)
  let D : Coeff := fun i => if i = 0 then A i else U i * A i + V i * B i
  have hD : Degree d D := by
    intro i hi
    simp [D,hA i hi,hB i hi]
  have he (i : ℕ) (hi : 0 < i) (hd : i ≤ d) :
      A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i := by
    have hbez : (a:ℤ)^i * U i + (b:ℤ)^i * V i = 1 := by
      rw [← Int.natCast_pow, ← Int.natCast_pow, ← Nat.gcd_eq_gcd_ab,
        (hcop.pow i i).gcd_eq_one, Int.natCast_one]
    simp only [D,ite_eq_right hi.ne']
    constructor
    · linear_combination V i * h i hi hd - A i * hbez
    linear_combination -U i * h i hi hd - B i * hbez
  refine ⟨D,hD,?_,he⟩
  funext i
  by_cases hi : i = 0
  · simp [shift,D,hi]
  by_cases hd : i ≤ d
  · exact (he i (Nat.pos_of_ne_zero hi) hd).1
  rw [hA i (lt_of_not_ge hd),hD.shifted a i (lt_of_not_ge hd)]

lemma eval_unshift (ha : 0 < a) (A : Coeff) (t : ℝ) :
    rightEval d (shift a A) (t/a) = rightEval d A t := by
  rw [eval_shift,mul_div_cancel₀ _ (show (a:ℝ) ≠ 0 by positivity)]

/-- Truncation above d does not change the evaluation used on an edge. -/
def truncate (d : ℕ) (A : Coeff) : Coeff := fun i => if i ≤ d then A i else 0

lemma degree_truncate (d : ℕ) (A : Coeff) : Degree d (truncate d A) :=
  fun _ hi => ite_eq_right (not_le.mpr hi)

lemma eval_truncate (d : ℕ) (A : Coeff) (t : ℝ) :
    rightEval d (truncate d A) t = rightEval d A t := by
  unfold rightEval coeffEval
  refine sum_congr rfl fun i hi => ?_
  simp only [truncate,ite_eq_left (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma descend_pair_all (ha : 0 < a) (hcop : Nat.Coprime a b)
    (h : ∀ i : ℕ, 0 < i → i ≤ d → A i * (b:ℤ)^i = B i * (a:ℤ)^i) :
    ∃ D : Coeff, ∀ t : ℝ, rightEval d A (t/a) = rightEval d D t := by
  have he (i : ℕ) (hi : 0 < i) (hd : i ≤ d) :
      truncate d A i * (b:ℤ)^i = truncate d B i * (a:ℤ)^i := by
    simpa only [truncate,ite_eq_left hd] using h i hi hd
  obtain ⟨D,_,hD,_⟩ := descend_pair hcop (degree_truncate d A) (degree_truncate d B) he
  exact ⟨D,fun t => by rw [← eval_truncate,hD,eval_unshift ha]⟩

namespace Charts
variable {α ι : Type*} [Fintype ι] {G : Charts α ι}
variable {x y : α} {c : Hor ι} {C : ℝ}

lemma weight_small (G : Charts α ι) {q : ℕ} {t : ℝ} (hq : 0 < q)
    (h : |t - G.h * G.X x / q| ≤ G.h / q) : G.weight x (q*t) ≤ 2^G.n := by
  have hq' : 0 < (q:ℝ) := by positivity
  have hh := G.hpos
  have he : q*t/G.h - G.X x = (q/G.h) * (t - G.h*G.X x/q) := by field_simp
  unfold weight
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (q:ℝ)/G.h)]
  apply pow_le_pow_left₀ (by positivity)
  have hl := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (q:ℝ)/G.h)
  rw [show (q:ℝ)/G.h * (G.h/q) = 1 by field_simp] at hl
  linarith

lemma Compare.location (h : G.Compare C x y a b c A) (ha : a ∈ G.P) :
    |G.pos.loc (x,b) - G.pos.loc (y,a)| ≤ (2*C)*G.Q := by
  obtain ⟨k,hk⟩ := h
  have hp : 0 < (a:ℝ) := by exact_mod_cast (G.pos.prime _ ha).pos
  have hh := G.hpos
  have hw := hk (G.h*G.X x/a)
  rw [mul_div_cancel₀ _ hp.ne',G.weight_center] at hw
  have hc := zero_le_one.trans hw.base
  have hr := hw.lr
  rw [mul_one] at hr
  let z := b*(G.h*G.X x/a)/G.h - G.X y
  have hz : |z| ≤ C := by
    apply le_trans _ hr
    change _ ≤ (1+|z|)^G.n
    exact (le_add_of_nonneg_left zero_le_one).trans
      (by simpa using pow_le_pow_right₀ (show 1 ≤ 1+|z| by simp) (show 1 ≤ G.n by unfold n; omega))
  change |(b:ℝ)*G.X x - a*G.X y| ≤ _
  rw [show (b:ℝ)*G.X x - a*G.X y = z*a by unfold z; field_simp,
    abs_mul,abs_of_pos hp]
  exact (mul_le_mul hz (G.pos.band _ ha).2 hp.le hc).trans (le_of_eq (by ring))

end Charts
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Descent
/-! # Descent from two equally coloured branches -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift.Charts

variable {α ι : Type*} [Fintype ι] {G : Charts α ι}
variable {u v : Pt α} {C L : ℝ} {a b : ℕ} {c : Hor ι} {A B : Coeff}

/-- The natural local interpolation test needs h large compared with Q³. -/
def Wide (G : Charts α ι) (L : ℝ) :=
  (2*G.Q)^2 * max 1 (Poly.interpolation G.d * (2*G.radius L*(2^G.n)^2)) < G.h / (2*G.Q)

lemma Wide.for_labels (h : G.Wide L) {q : ℕ} (ha : a ∈ G.P) (hb : b ∈ G.P) (hq : q ∈ G.P) :
    ((a:ℝ)*b) * max 1 (Poly.interpolation G.d * (2*G.radius L*(2^G.n)^2)) < G.h / q := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (G.pos.prime _ hq).pos
  have hle : (a:ℝ)*b ≤ (2*G.Q)^2 := by
    rw [sq]
    exact mul_le_mul (G.pos.band _ ha).2 (G.pos.band _ hb).2
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) G.pos.Qpos.le)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle (zero_le_one.trans (le_max_left _ _)))
    (h.trans_le (div_le_div_of_nonneg_left G.hpos.le hq' (G.pos.band _ hq).2))

lemma Branch.descend (hw : G.Wide L) (hle : C ≤ L) (hne : a ≠ b)
    (h : G.Branch C u v a c A) (k : G.Branch C u v b c B) :
    ∃ D, G.Comp (G.grow C) u v c D ∧
      ∀ i : ℕ, 0 < i → i ≤ G.d → A i = (a:ℤ)^i * D i ∧ B i = (b:ℤ)^i * D i := by
  have ha := G.pos.prime _ h.2.2.1
  have hb := G.pos.prime _ k.2.2.1
  have hq := G.pos.prime _ h.2.1
  obtain ⟨i,hi⟩ := h.test
  obtain ⟨j,hj⟩ := k.test
  have he : ∀ t, |t-G.h*G.X u.1/v.2| ≤ G.h/v.2 →
      |(rightEval G.d A (t/a) + i) - (rightEval G.d B (t/b) + j)| ≤
        2*G.radius L*(2^G.n)^2 := by
    intro t ht
    have hl := G.weight_small hq.pos ht
    have hh := G.radius_mono hle
    have hn := zero_le_one.trans (G.radius_ge L)
    exact ((hi t).same (hj t)).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left hh (by norm_num))
      (pow_le_pow_left₀ (zero_le_one.trans (G.weight_ge _ _)) hl 2)
      (sq_nonneg _) (by positivity))
  have hm := compare_scaled ha.pos hb.pos he (hw.for_labels h.2.2.1 k.2.2.1 h.2.1)
  obtain ⟨D,hD,hA,heq⟩ := descend_pair ((Nat.coprime_primes ha hb).mpr hne)
    h.2.2.2.1 k.2.2.2.1 hm
  have hd : G.Compare (G.radius C) u.1 v.1 v.2 u.2 c D := by
    refine ⟨i,fun t => ?_⟩
    simpa only [hA,eval_unshift ha.pos] using hi t
  exact ⟨D,⟨hd.location h.2.1,hD,hd.mono (G.grow_ge C)⟩,heq⟩

/-- A concrete comparison geometry, with a finite palette chosen by
looking at the first endpoint of each ordered pair. -/
def geometry (G : Charts α ι) (C L : ℝ) (hC : 1/10 ≤ C) (hw : G.Wide L) :
    Geometry α ι where
  pos := G.pos
  base := C
  limit := L
  grow := G.grow
  base_ge := hC
  grows := fun {_} _ => (G.radius_large _).trans (G.grow_ge _)
  monotone := G.grow_mono
  Comp := G.Comp
  degree := fun {_ _ _ _ _} h => h.2.1
  location := fun {_ _ _ _ _} h => h.1
  extend := fun {_ _ _ _ _ _} h le => h.mono le
  reverse := fun {_ _ _ _ _} h => h.reverse
  Branch := G.Branch
  palette := fun R u v => box (G.radius R) (G.offset u v)
  J := paletteSize ι (G.radius L)
  J₀ := paletteSize ι (G.radius C)
  colors := fun {_ _ _ _ _ _} _ h => h.color
  color_cap := fun {_} h u v => (box_card _ _).le.trans (palette_mono (G.radius_mono h))
  initial_cap := fun _ _ => (box_card _ _).le
  two := fun {_ _ _ _ _ _ _ _} _ hu hv ha h k => Comp.two hu hv ha h k
  three := fun {_ _ _ _ _ _ _ _ _ _ _ _ _ _ _} _ hp hq hr hs h k l =>
    Comp.three hp hq hr hs h k l
  descend := by
    intro R u v a b c A B hr ha hb hne h k
    obtain ⟨D,hD,he⟩ := Branch.descend hw hr hne h k
    exact ⟨c,D,hD,he⟩

end Chowla.CentralLift.Charts

namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype ι]

def form (B : Bracket ι) (c : Hor ι) : Hor ι := fun i => 2 * ∑ j, B.M i j * c j

def linear (a : Hor ι) (x : ι → ℝ) := ∑ i, (a i:ℝ)*x i

lemma linear_form (B : Bracket ι) (c : Hor ι) (x : ι → ℝ) :
    linear (form B c) x = 2 * B.apply x (vec c) := by
  simp only [linear,form,Bracket.apply,vec,Int.cast_mul,Int.cast_sum,Int.cast_ofNat,
    mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

@[simp] lemma linear_zero (x : ι → ℝ) : linear 0 x = 0 := by simp [linear]

lemma form_bound {B : Bracket ι} {D R : ℝ} {c : Hor ι} (hB : B.Bounded D)
    (hc : ∀ i, |vec c i| ≤ R) : ∀ i, |(form B c i:ℝ)| ≤ 2*(Fintype.card ι:ℝ)*(D*R) := by
  intro i
  have hh : |∑ j, (B.M i j:ℝ) * (c j:ℝ)| ≤ (Fintype.card ι:ℝ)*(D*R) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have h := sum_le_sum (s := univ) fun j _ => show |(B.M i j:ℝ) * (c j:ℝ)| ≤ D*R by
      rw [abs_mul]
      exact mul_le_mul (hB i j) (hc j) (abs_nonneg _) hB.nonneg
    simpa using h
  simp only [form,Int.cast_mul,Int.cast_ofNat,Int.cast_sum,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by norm_num)

namespace Charts
variable (G : Charts α ι)

def ceiling (L : ℝ) := G.jump (G.radius L)
def height (L : ℝ) := 2*(Fintype.card ι:ℝ)*(G.D*(2*G.ceiling L*2^G.n))
def accuracy (L : ℝ) := blend G.K (G.ceiling L)*(2^G.n)^2

def test (x : α) (a : Hor ι) (t : ℝ) := linear a (vectorEval G.d (G.v x) t)

/-- The numerical requirement for pairs of products of at most two labels. -/
def Long (L : ℝ) := (2*G.Q)^4 * max 1 (Poly.interpolation G.d * (2*G.accuracy L)) < G.h

lemma acc_nonneg (L : ℝ) : 0 ≤ G.accuracy L := by
  have hc : 0 ≤ G.ceiling L := zero_le_one.trans ((le_max_left _ _).trans (G.jump_ge _))
  have hk := G.kpos
  unfold accuracy blend
  positivity

lemma long_pair {L : ℝ} (h : G.Long L) {p q : ℕ} (hp : p ∈ G.P) (hq : q ∈ G.P) :
    ((p*q:ℕ):ℝ)*(p*q:ℕ) * max 1 (Poly.interpolation G.d * G.accuracy L) < G.h := by
  have h₁ : ((p*q:ℕ):ℝ) ≤ (2*G.Q)^2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul (G.pos.band _ hp).2 (G.pos.band _ hq).2
      (Nat.cast_nonneg _) (mul_nonneg (by norm_num) G.pos.Qpos.le)
  apply lt_of_le_of_lt _ h
  rw [← sq,show (2*G.Q)^4 = ((2*G.Q)^2)^2 by ring]
  have ha := G.acc_nonneg L
  exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) h₁ 2)
    (max_le_max le_rfl (mul_le_mul_of_nonneg_left (by linarith)
      (zero_le_one.trans (Poly.interpolation_ge _))))
    (zero_le_one.trans (le_max_left _ _)) (sq_nonneg _)

end Charts
end Chowla.CentralLift
end
end

-- Chowla.CentralLift.Concrete
/-! # From a comparison on one physical window to the initial relation -/

noncomputable section
noncomputable section
open Finset Chowla.Clusters Chowla.Lift Chowla.PrimeTwist.Spectrum
namespace Chowla.CentralLift

variable {α ι : Type*} [Fintype ι]

/-- A uniform radius for the input comparisons. -/
def startCost (d : ℕ) (K : ℝ) :=
  max ((3:ℝ)^(d+1)) (windowCost d * K * (((d:ℝ)+1)*3)^d)

lemma startCost_ge (d : ℕ) (K : ℝ) : 1 ≤ startCost d K :=
  (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)).trans (le_max_left _ _)

lemma relative_location {p q X Y t Q : ℝ} (hQ : 0 < Q) (hp : Q ≤ p) (hq : q ≤ 2*Q)
    (hq' : 0 ≤ q) (h : |p*X-q*Y| ≤ Q/10) :
    1 + |q*t-X| ≤ 3 * (1+|p*t-Y|) := by
  have hp' := hQ.trans_le hp
  have hq'' : q/p ≤ 2 := (div_le_iff₀ hp').mpr (by linarith)
  have he : q*t-X = (q/p)*(p*t-Y) - (p*X-q*Y)/p := by field_simp; ring
  rw [he]
  have h₁ : |q/p * (p*t-Y)| ≤ 2 * |p*t-Y| := by
    rw [abs_mul,abs_of_nonneg (div_nonneg hq' hp'.le)]
    exact mul_le_mul_of_nonneg_right hq'' (abs_nonneg _)
  have h₂ : |(p*X-q*Y)/p| ≤ 1 := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    linarith
  linarith [abs_sub (q/p * (p*t-Y)) ((p*X-q*Y)/p),abs_nonneg (p*t-Y)]

lemma window_radius {h t x Q : ℝ} {q : ℕ} (hh : 0 < h) (hQ : 0 < Q) (hq : Q ≤ q) :
    |t - h*x/q| ≤ (1+|q*t/h-x|)*(h/Q) := by
  have hp := hQ.trans_le hq
  rw [show t-h*x/q = (q*t/h-x)*(h/q) by field_simp,abs_mul,abs_of_pos (by positivity : 0 < h/q)]
  exact mul_le_mul (le_add_of_nonneg_left zero_le_one)
    (div_le_div_of_nonneg_left hh.le hQ hq) (by positivity) (by positivity)

lemma start_bound {d : ℕ} {A K : ℝ} (_hk : 0 ≤ K) (ha : 1 ≤ A) :
    windowCost d * K * (((d:ℝ)+1)*(3*A))^d ≤ startCost d K * A^(d+1) := by
  rw [← mul_assoc ((d:ℝ)+1),mul_pow,← mul_assoc]
  exact mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ ha (Nat.le_succ _))
    (pow_nonneg (zero_le_one.trans ha) _) (zero_le_one.trans (startCost_ge d K))

omit [Fintype ι] in
lemma as_local {K T R : ℝ} {e : ι → ℝ} {g : ℝ} (hk : 0 ≤ K)
    (hr : 1 ≤ R) (hle : T ≤ R)
    (he : ∀ i, |e i| ≤ K*T) (hg : |g| ≤ K*T) : Local K R e g := by
  have hR : R ≤ R^2 := by simpa using pow_le_pow_right₀ hr (show 1 ≤ 2 by decide)
  exact ⟨fun i => (he i).trans (mul_le_mul_of_nonneg_left hle hk),
    hg.trans (mul_le_mul_of_nonneg_left (hle.trans hR) hk)⟩

namespace Charts
variable {G : Charts α ι} {x y : α} {p q : ℕ} {K : ℝ} {A : Coeff} {c : Hor ι}

abbrev Original (G : Charts α ι) (x y : α) (p q : ℕ) (K : ℝ) (c : Hor ι) (A : Coeff) :=
  PolynomialEdge G.B G.d (G.v x) (G.v y) (G.z x) (G.z y) p q c A K
    (G.h * G.X x / q) (G.h / G.Q)

def Input (G : Charts α ι) (K : ℝ) (E : Edges α) : Prop :=
  ∀ ⦃x y p q⦄, (p,q) ∈ E x y → ∃ c A, Nonempty (G.Original x y p q K c A)

lemma compare_input (hK : 0 ≤ K) (hp : p ∈ G.P) (hq : q ∈ G.P)
    (hloc : |p*G.X x - q*G.X y| ≤ G.Q/10) (h : G.Original x y p q K c A) :
    G.Comp (startCost G.d K) (x,p) (y,q) c (truncate G.d A) := by
  have h0 := G.hpos
  have hQ := G.pos.Qpos
  have hC := startCost_ge G.d K
  have hC' := zero_le_one.trans hC
  have hp' := G.pos.band _ hp
  have hq' := G.pos.band _ hq
  refine ⟨hloc.trans ?_,degree_truncate _ _,0,?_⟩
  · apply le_trans _ (le_mul_of_one_le_left hQ.le hC)
    linarith
  intro t
  let a := 1+|q*t/G.h-G.X x|
  let b := 1+|p*t/G.h-G.X y|
  have ha : 1 ≤ a := le_add_of_nonneg_right (abs_nonneg _)
  have hb : 1 ≤ b := le_add_of_nonneg_right (abs_nonneg _)
  have hab : a ≤ 3*b := by
    simpa only [a,b,mul_div_assoc] using
      relative_location (t := t/G.h) hQ hp'.1 hq'.2 (Nat.cast_nonneg _) hloc
  have hba : b ≤ 3*a := by
    simpa only [a,b,mul_div_assoc] using
      relative_location (t := t/G.h) hQ hq'.1 hp'.2 (Nat.cast_nonneg _)
        ((abs_sub_comm _ _).le.trans hloc)
  let r := min a b
  have hr : 1 ≤ r := le_min ha hb
  have har : a ≤ 3*r := by
    rcases le_total a b with hl | hl
    · rw [show r = a from min_eq_left hl]
      linarith
    rwa [show r = b from min_eq_right hl]
  have ht := (window_radius (x := G.X x) (t := t) h0 hQ hq'.1).trans
    (mul_le_mul_of_nonneg_right har (by positivity : 0 ≤ G.h/G.Q))
  obtain ⟨e,g,he,hg,hx,hy⟩ := PolynomialEdge.enlarge h hK (by positivity) ht (by linarith) (start_bound hK hr)
  rw [eval_truncate,Int.cast_zero,add_zero]
  refine ⟨hC,G.weight_ge _ _,G.weight_ge _ _,?_,?_,e,g,⟨hx,hy⟩,?_,?_⟩
  · have hi := pow_le_pow_left₀ (zero_le_one.trans hb) hba G.n
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans ha) _))
  · have hi := pow_le_pow_left₀ (zero_le_one.trans ha) hab G.n
    rw [mul_pow] at hi
    exact hi.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (pow_nonneg (zero_le_one.trans hb) _))
  · exact as_local hC' (G.weight_ge _ _) (pow_le_pow_left₀ (zero_le_one.trans hr)
      (min_le_left _ _) G.n) he hg
  exact as_local hC' (G.weight_ge _ _) (pow_le_pow_left₀ (zero_le_one.trans hr)
    (min_le_right _ _) G.n) he hg

end Charts
end Chowla.CentralLift

/-! # Marked path uniqueness from horizontal exclusion -/

namespace Chowla.CentralLift.Charts

variable {α ι : Type*} [Fintype ι] {G : Charts α ι} {C L : ℝ}
  {x y : α} {a b p q : ℕ} {c f : Hor ι} {A B : Coeff}

lemma Compare.anchor (h : G.Compare C x y a b c A) (ha : 0 < a) :
    ∃ k : ℤ, ∀ t : ℝ, Controlled G.B C (G.weight x t) (G.weight y (b*(t/a)))
      (vectorEval G.d (G.v x) t) (vectorEval G.d (G.v y) (b*(t/a)))
      (coeffEval G.d (G.z x) t) (coeffEval G.d (G.z y) (b*(t/a)))
      c (rightEval G.d A (t/a) + k) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k,fun t => ?_⟩
  simpa only [mul_div_cancel₀ _ (show (a:ℝ) ≠ 0 by positivity)] using hk (t/a)

lemma Compare.discrepancy (ha : 0 < a)
    (h : G.Compare (G.ceiling L) x y a b c A)
    (k : G.Compare (G.ceiling L) x y a b f B) :
    (∀ i, |(form G.B (c-f) i:ℝ)| ≤ G.height L) ∧
    ∃ j : ℤ, ∀ t : ℝ, |t - G.h * G.X x| ≤ G.h →
      |G.test x (form G.B (c-f)) t +
        ((rightEval G.d A (t/a) + j) - rightEval G.d B (t/a))| ≤ G.accuracy L := by
  obtain ⟨m,hm⟩ := h.anchor ha
  obtain ⟨n,hn⟩ := k.anchor ha
  constructor
  · have hw : G.weight x (G.h*G.X x) ≤ 2^G.n := by
      rw [G.weight_center]
      exact one_le_pow₀ (by norm_num)
    exact form_bound G.hB ((hm _).difference G.hB (hn _) hw).1
  refine ⟨m-n+lattice G.B c f,?_⟩
  intro t ht
  have hw : G.weight x t ≤ 2^G.n := by
    simpa using G.weight_small (x := x) (q := 1) (t := t) one_pos (by simpa)
  have hh := ((hm t).difference G.hB (hn t) hw).2
  rw [test,linear_form,Int.cast_add,Int.cast_sub,accuracy,K]
  convert hh using 2
  ring

def Clean (G : Charts α ι) (L : ℝ) (bad : α → Finset ℕ) :=
  ∀ (x : α) (u : Hor ι), u ≠ 0 → (∀ i, |(u i:ℝ)| ≤ G.height L) →
    ∀ p ∈ G.P, ∀ q ∈ G.P, p ∉ bad x → q ∉ bad x →
      ∀ D : Coeff, ¬∀ t : ℝ, |t-G.h*G.X x| ≤ G.h →
        |G.test x u t - rightEval G.d D (t/(p*q:ℕ))| ≤ G.accuracy L

lemma Clean.unique {bad : α → Finset ℕ} (hc : G.Clean L bad) (hl : G.Long L)
    (hp : p ∈ G.P) (hq : q ∈ G.P) (hxp : p ∉ bad x) (hxq : q ∉ bad x)
    (h : G.Compare (G.ceiling L) x y (p*q) b c A)
    (k : G.Compare (G.ceiling L) x y (p*q) b f B) :
    ∀ i : ℕ, 0 < i → i ≤ G.d → A i = B i := by
  have ha : 0 < p*q := Nat.mul_pos (G.pos.prime _ hp).pos (G.pos.prime _ hq).pos
  obtain ⟨hform,j,hj⟩ := Compare.discrepancy ha h k
  have hf : form G.B (c-f) = 0 := by
    by_contra hne
    apply hc x _ hne hform p hp q hq hxp hxq (plusConst (B-A) (-j))
    intro t ht
    rw [plusConst_eval,sub_eq_add_neg B A,eval_add,eval_neg,Int.cast_neg]
    convert hj t ht using 2
    ring
  intro i hi hid
  have he (t : ℝ) (ht : |t-G.h*G.X x| ≤ G.h) :
      |(rightEval G.d A (t/(p*q:ℕ))+j) - (rightEval G.d B (t/(p*q:ℕ))+(0:ℤ))| ≤
        G.accuracy L := by
    simpa only [hf,test,linear_zero,zero_add,Int.cast_zero,add_zero] using hj t ht
  have heq := compare_scaled ha ha he (G.long_pair hl hp hq) i hi hid
  exact mul_right_cancel₀ (show ((p*q:ℕ):ℤ)^i ≠ 0 by positivity) heq

def levels (G : Charts α ι) (L : ℝ) : ℕ → ℝ
  | 0 => L
  | n+1 => G.jump (levels G L n)

lemma levels_mono (G : Charts α ι) (L : ℝ) : Monotone (G.levels L) :=
  monotone_nat_of_le_succ fun _ => G.jump_large _

def Path (G : Charts α ι) (L : ℝ) (n : ℕ) (x y : α) (a b : ℕ) (A : Coeff) : Prop :=
  1 ≤ n ∧ ∃ c, G.Compare (G.levels L n) x y a b c A

def separation {bad : α → Finset ℕ} (hC : 1/10 ≤ C) (hw : G.Wide L)
    (hc : G.Clean L bad) (hl : G.Long L) :
    Separation (G.geometry C L hC hw) where
  bad := bad
  Path := G.Path L
  one := by
    intro x y p q r c A hp hq hr h
    change G.Comp L (x,p) (y,q) c A at h
    exact ⟨le_rfl,c,(h.2.2.dilate r).mono (G.jump_large L)⟩
  append := by
    rintro n x y z a b d A B hn ⟨h₁,c,hc⟩ ⟨_,f,hf⟩
    exact ⟨Nat.succ_pos _,c+f,hc.chain (hf.mono (G.levels_mono L h₁))⟩
  unique := by
    rintro n x y p q b A B hn hp hq hxp hxq ⟨_,c,hc'⟩ ⟨_,f,hf⟩
    exact hc.unique hl hp hq hxp hxq
      (hc'.mono (G.levels_mono L (by decide : 1 ≤ 3))) (hf.mono (G.levels_mono L hn))

end Chowla.CentralLift.Charts
end
end

-- Chowla.Paths.CentralStage
/-! # Parameter choices for the coloured central lifting argument

The initial cutoff depends on the number of colours at the first radius.
The later radii only affect packing, movement and the room for avoiding
the forbidden labels. Those costs are paid at separate powers of N.
-/

noncomputable section
noncomputable section
open Filter Chowla.Clusters Chowla.CentralLift
namespace Chowla.Paths

variable {N C c a d J σ θ t D α w e : ℝ}

/-- The initial two-edge paths are grouped by horizontal sum. -/
theorem central_small (hc : 1 ≤ C) (hp : 0 < c) (hc₁ : 192*c ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1) (hj : 0 ≤ J) :
    24 * (1 + J) * testCut C c d J ≤ (side C d / 2) ^ 3 := by
  have he : 24 * (1 + J) * testCut C c d J = 24 * testCut C c d 0 := by
    unfold testCut
    have h : 0 < 1 + J := by positivity
    field_simp
    ring
  rw [he]
  exact stage_small hc hp hc₁ hd hd1 le_rfl

theorem eventually_central_stage (hc : 1 ≤ C) (hp : 0 < c) (hc₁ : 192*c ≤ 1)
    (ha : a * 1557 < 1/20000) :
    ∀ᶠ N : ℝ in atTop, ∀ d J, 0 < d → d ≤ 1 → 0 ≤ J → (1+J)*d ≤ 1 → N ^ (-a) ≤ 8*d →
      let σ := testCut C c d J
      let t := side C d / 2
      let D := floorDeg C d σ / 2
      let α := t ^ 3 / 4
      let θ := α * (beta C d σ / 2) / 3000
      let w := N ^ (-(1:ℝ)/10000)
      24 * (1+J) * σ ≤ t^3 ∧ StageParams N t D σ α θ w (600*w/α) := by
  filter_upwards [eventually_stage hc hp hc₁ ha] with N h
  exact fun d J hd hd1 hj hj' hdens =>
    ⟨central_small hc hp hc₁ hd hd1 hj, h d J hd hd1 hj hj' hdens⟩

theorem colour_budget (hN : 1 ≤ N) (hbig : 2 ≤ N^((3:ℝ)/10000)) :
    2 * N^((9:ℝ)/10) * N^((4:ℝ)/100) < N^((989:ℝ)/1000) := by
  have hpos := zero_lt_one.trans_le hN
  have hgt : 1 < N := by
    by_contra! h
    rw [le_antisymm h hN, Real.one_rpow] at hbig
    norm_num at hbig
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hbig (Real.rpow_nonneg hpos.le ((9:ℝ)/10)))
      (Real.rpow_nonneg hpos.le ((4:ℝ)/100))) ?_
  rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
  exact Real.rpow_lt_rpow_of_exponent_lt hgt (by norm_num)

variable {A ι : Type*} {F : Scheme A ι}

theorem StageParams.central_sized (h : StageParams F.N t D σ α θ F.weak e)
    (hN : 1 ≤ F.N) (hbig : 2 ≤ F.N^((3:ℝ)/10000))
    (hsmall : F.Small (F.grow (F.outer (F.radii F.initial 11))))
    (hw : (Chowla.Clusters.width F.limit : ℝ) ≤ F.N^((4:ℝ)/100))
    (hj : (F.J : ℝ) ≤ F.N^((9:ℝ)/10))
    (hpack : (F.packConst (F.radii F.initial 11) : ℝ) ≤ F.N^((9 : ℝ)/10))
    (hmove : 2 * (F.moveConst (F.outer (F.radii F.initial 11)) : ℝ) ≤ F.N^((9 : ℝ)/10)) :
    Chowla.CentralLift.Sized F σ θ := by
  have hb := F.le_grow (by linarith [F.base_ge] : 0 ≤ F.base)
  refine ⟨⟨hb,hN,hbig,hsmall,?_,h.start,h.strong,h.fraction⟩,hpack,hmove⟩
  unfold Scheme.occupancy
  rw [Nat.cast_mul,← mul_assoc]
  apply lt_of_le_of_lt _ (colour_budget hN hbig)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hj (by norm_num)) hw
    (Nat.cast_nonneg _) (by positivity)

theorem central_room [Fintype A] [DecidableEq A] (M : Marked F)
    (hN : 1 ≤ F.N) (hbig : 2 ≤ F.N^((3:ℝ)/10000))
    (hw : (Chowla.Clusters.width F.limit : ℝ) ≤ F.N^((4:ℝ)/100))
    (hbad : ∀ x, ((M.bad x).card : ℝ) ≤ F.N^((9:ℝ)/10) / 2) : M.Room := by
  intro x y
  have h₁ : 1 ≤ F.N^((9:ℝ)/10) := Real.one_le_rpow hN (by norm_num)
  have h₂ : 1 + ((M.bad x).card : ℝ) + (M.bad y).card ≤ 2 * F.N^((9:ℝ)/10) := by
    linarith [hbad x, hbad y]
  exact (mul_le_mul h₂ hw (Nat.cast_nonneg _) (by linarith)).trans_lt
    ((colour_budget hN hbig).trans_le (Real.rpow_le_rpow_of_exponent_le hN (show (989:ℝ)/1000 ≤ 995/1000 by norm_num)))

end Chowla.Paths
end
end

-- Chowla.Paths.Labelled
/-! # Returning the stable-kernel iteration to the labelled graphs -/

noncomputable section
noncomputable section
open Finset
namespace Chowla.Paths

open Chowla.Lift

variable {α : Type*} [Fintype α] [DecidableEq α]
  {Y Q C ε t d b B e σ β : ℝ} {U W : Finset α} {V : ℕ → Finset α}
  {P : Finset ℕ} {X : α → ℝ} {E : Edges α}

/-- The geometric or frequency data can depend on the actual retained labels.
The hypothesis is one lift on an admissible graph with the current data.
The resulting data must persist on subgraphs. -/
theorem Stable.iterate_labelled
    (h : Stable (1/Y) C ε t d b B σ β (kernel Y P E) U W V)
    (hpos : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (F : ℕ → Edges α → Prop) (h₀ : F 0 E) (hsub : ∀ ⦃i G H⦄, F i G → H ≤ G → F i H)
    (n : ℕ) (he : 0 ≤ e) (hn : n * e ≤ B)
    (lift : ∀ j < n, ∀ G : Edges α, G ≤ E → Balanced G → F j G → ∀ R,
      Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
        (t / 2) (d / 2) σ (β / 2) →
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤ e * (Y * (P.card : ℝ)^2) ∧
        F (j+1) H) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F n G ∧ ∃ R,
      State (1/Y) d b (n * e) (kernel Y P E) (kernel Y P G) R ∧
      d * mass (1/Y) R ≤ 8 * (n * e) ∧
      Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
        (t / 2) (d / 2) σ (β / 2) := by
  let L := fun j (T : α → α → ℝ) (_ : Finset α) =>
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F j G ∧ T = kernel Y P G
  have hL : L 0 (kernel Y P E) ∅ := ⟨E,le_rfl,hsym,h₀,rfl⟩
  have hY := hpos.ypos
  suffices ∃ T R, L n T R ∧ State (1/Y) d b (n * e) (kernel Y P E) T R ∧
      d * mass (1/Y) R ≤ 8 * (n * e) ∧ Design (1/Y) T (U \ R) (W \ R)
        (fun i => V i \ R) (t / 2) (d / 2) σ (β / 2) by
    obtain ⟨T,R,⟨G,hg,hgs,hfg,rfl⟩,st,hcost,hd⟩ := this
    exact ⟨G,hg,hgs,hfg,R,st,hcost,hd⟩
  apply h.iterate L hL n he hn
  intro j hj T R hT hd
  obtain ⟨G,hg,hgs,hfg,rfl⟩ := hT
  obtain ⟨H,hh,hhs,hl,hr⟩ := lift j hj G hg hgs hfg R hd
  have hHE := hh.trans hg
  refine ⟨kernel Y P H,(hpos.sub hHE).bounds hhs hP,kernel_mono hY.le hh P, ?_, ?_⟩
  · rw [kernel_edges hY, kernel_edges hY, ← sub_div, div_le_iff₀ (by positivity)]
    exact hl
  · intro S _
    refine ⟨induced H (univ \ S),(induced_le _ _).trans hHE,hhs.induced _,
      hsub hr (induced_le _ _),?_⟩
    rw [kernel_induced]
    rfl

end Chowla.Paths
end
end

-- Chowla.Paths.PrimeSetup
/-! # The four-step graph construction for labelled dyadic-prime edges

The ambient threshold is independent of the finite vertex set, the
placement of the vertices, the prescribed edge set and the choice of σ.
-/

noncomputable section
noncomputable section
open Finset Filter
namespace Chowla.Paths

open Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum ErdosGRH
open Chowla.Lift

variable {Y Q d A a : ℝ}

theorem density_kernel {α : Type*} [Fintype α] [DecidableEq α] (hY : 0 < Y)
    {P : Finset ℕ} (hp : 0 < P.card) {E : Edges α}
    (hd : 8 * d * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ) :
    8 * d * mass (1 / Y) (univ : Finset α) ≤
      edges (1 / Y) (kernel Y P E) univ univ := by
  rw [kernel_edges hY, mass, card_univ, le_div_iff₀ (by positivity)]
  refine le_trans (le_of_eq ?_) hd
  field_simp

/-- Stable data on the induced labelled graph. -/
def Prepared {α : Type*} [Fintype α] [DecidableEq α] (Y : ℝ) (P : Finset ℕ)
    (E : Edges α) (d σ : ℝ) (U W : Finset α) (V : ℕ → Finset α) : Prop :=
  Stable (1 / Y) arithmeticConst (spectralError P.card)
    (side arithmeticConst d) (floorDeg arithmeticConst d σ)
    (width arithmeticConst d σ) (totalLoss P.card) σ (beta arithmeticConst d σ)
    (kernel Y P (induced E (V 4))) U W V

/-- Direct input from the prime expansion theorem to the uniform construction.
Here 8d is the input edge density. A common lower bound A dᵏ is
permitted for all test-set thresholds used in the applications. -/
theorem eventually_prepare_primes (hGRH : DirichletLNonvanishingRightOfHalf)
    (hA : 0 < A) (k : ℕ) (ha : a * ((48 + 16*k : ℕ) : ℝ) < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let P := dyadicPrimes Q
    0 < P.card ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss P.card ≤ totalLoss P.card ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
        {X : α → ℝ} {E : Edges α} {d σ : ℝ},
      Positions E X P Y Q → Balanced E → Range A k d σ →
      (P.card : ℝ) ^ (-a) ≤ 8*d →
      8 * d * (Fintype.card α : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
      ∃ U W V, Prepared Y P E d σ U W V := by
  filter_upwards [eventually_dyadic_budget hGRH arithmeticConst_pos hA k ha,
    eventually_majorant hGRH, Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2)]
      with Y hb hmaj hy
  intro Q hQ hQY
  let P := dyadicPrimes Q
  obtain ⟨hN,_,hsteps,hadm⟩ := hb Q hQ hQY
  have hP : 0 < P.card := Nat.cast_pos.mp hN
  refine ⟨hP,hsteps,?_⟩
  intro α inst dec ne X E d σ hpos hsym hr hdens hcount
  have hY := hpos.ypos
  have hw : 0 < 1 / Y := by positivity
  have h₁ : Real.log Y ^ 44 ≤ Q :=
    (pow_le_pow_right₀ (by linarith : 1 ≤ Real.log Y) (show 44 ≤ 1000000 by decide)).trans hQ
  have h₂ : Q ≤ Y :=
    (show Q ≤ Q ^ 3 by
      simpa only [pow_one] using pow_le_pow_right₀ hpos.hQ (show 1 ≤ 3 by decide)).trans hQY
  have hm : Majorant (1 / Y) arithmeticConst (spectralError P.card) (kernel Y P E) := by
    apply hmaj Q h₁ h₂ X E _ hpos.sep hpos.labels
    · intro x y p q h
      exact (hpos.loc h).trans (by linarith [hpos.hQ])
    · intro x
      constructor <;> linarith [(hpos.scale x).1,(hpos.scale x).2]
  have hm0 : 0 < mass (1 / Y) (univ : Finset α) := by
    rw [mass, card_univ]
    exact mul_pos hw (Nat.cast_pos.mpr Fintype.card_pos)
  obtain ⟨U,W,hs⟩ := prepare (hpos.bounds hsym hP) hw hm hm0 hpos.mass_bound
    (density_kernel hY hP hcount) (hadm d σ hr hdens)
  refine ⟨U,W,layer (1 / Y) (kernel Y P E) (floorDeg arithmeticConst d σ) (U ∪ W),?_⟩
  rw [Prepared, kernel_induced]
  exact hs

end Chowla.Paths
end
end

-- Chowla.Paths.PrimeIteration
/-! # Iterating the lifted graph at the arithmetic scales

This module joins the dyadic-prime comparison, the four-step path theorem,
the two choices of endpoint cutoff, and the labelled pruning iteration.
The single-lift hypothesis is left in a form shared by both applications.
-/

noncomputable section
noncomputable section
open Finset Filter
namespace Chowla.Paths
open Chowla.PrimeTwist Chowla.PrimeTwist.Spectrum ErdosGRH
open Chowla.Lift

variable {α : Type*} [Fintype α] [DecidableEq α]
  {P : Finset ℕ} {Y Q d σ c a : ℝ} {X : α → ℝ} {E : Edges α} {U W : Finset α}
  {V : ℕ → Finset α}

/-- The uniform interface for one geometric step and for the terminal graph. -/
structure Ready (Y : ℝ) (P : Finset ℕ) (E : Edges α) (d σ : ℝ)
    (U W : Finset α) (V : ℕ → Finset α) : Prop where
  design : Design (1/Y) (kernel Y P E) U W V (side arithmeticConst d / 2)
    (floorDeg arithmeticConst d σ / 2) σ (beta arithmeticConst d σ / 2)
  majorant : Majorant (1/Y) arithmeticConst (spectralError P.card) (kernel Y P E)

/-- The retained kernel is induced on the original labelled graph, so all
outer deletions can be specified by actual subcollections of labels. -/
theorem Prepared.iterate (h : Prepared Y P E d σ U W V)
    (hpos : Positions E X P Y Q) (hsym : Balanced E) (hP : 0 < P.card)
    (F : ℕ → Edges α → Prop) (h₀ : F 0 E) (hsub : ∀ ⦃i G H⦄, F i G → H ≤ G → F i H)
    (n : ℕ) (hn : n * stageLoss P.card ≤ totalLoss P.card)
    (lift : ∀ j < n, ∀ G : Edges α, G ≤ E → Balanced G → F j G →
      ∀ U' W' V', Ready Y P G d σ U' W' V' →
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤
          stageLoss P.card * (Y * (P.card : ℝ)^2) ∧ F (j+1) H) :
    ∃ G : Edges α, G ≤ E ∧ Balanced G ∧ F n G ∧
      ∃ U' W' V', Ready Y P G d σ U' W' V' := by
  unfold Prepared at h
  have hle := induced_le E (V 4)
  have hs : 0 ≤ stageLoss P.card := by unfold stageLoss; positivity
  have hl (j : ℕ) (hj : j < n) (G : Edges α) (hg : G ≤ induced E (V 4))
      (hgs : Balanced G) (hfg : F j G) (R : Finset α)
      (hD : Design (1/Y) (kernel Y P G) (U \ R) (W \ R) (fun i => V i \ R)
          (side arithmeticConst d / 2) (floorDeg arithmeticConst d σ / 2)
          σ (beta arithmeticConst d σ / 2)) :
      ∃ H : Edges α, H ≤ G ∧ Balanced H ∧
        countEdges G univ univ - countEdges H univ univ ≤
          stageLoss P.card * (Y * (P.card : ℝ)^2) ∧ F (j+1) H :=
    lift j hj G (hg.trans hle) hgs hfg _ _ _
      ⟨hD,h.majorant.mono (kernel_mono hpos.ypos.le hg _)⟩
  obtain ⟨G,hg,hgs,hfg,R,_,_,hD⟩ := h.iterate_labelled
    (hpos.sub hle) (hsym.induced _) hP F (hsub h₀ hle) hsub n hs hn hl
  exact ⟨G,hg.trans hle,hgs,hfg,_,_,_,hD,h.majorant.mono (kernel_mono hpos.ypos.le hg _)⟩

/-- Given an ordinary labelled graph of density at least 8d, supply all
estimates needed for the adaptive lifting iteration. J = 0 is allowed.
The displayed scale gap controls the allowed density exponent. -/
theorem eventually_ready (hGRH : DirichletLNonvanishingRightOfHalf)
    (hc : 0 < c) (ha : a * 512 < 1/40000) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q, Real.log Y ^ 1000000 ≤ Q → Q ^ 3 ≤ Y →
    let P := dyadicPrimes Q
    0 < P.card ∧ (⌈Real.log Y ^ 10⌉₊ : ℝ) * stageLoss P.card ≤ totalLoss P.card ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
        {X : ι → ℝ} {E : Edges ι} {d J : ℝ},
      Positions E X P Y Q → Balanced E → 0 < d → d ≤ 1 →
      0 ≤ J → (1 + J) * d ≤ 1 → (P.card : ℝ) ^ (-a) ≤ 8*d →
      8 * d * (Fintype.card ι : ℝ) * (P.card : ℝ) ^ 2 ≤ countEdges E univ univ →
      ∃ U W V, Prepared Y P E d (testCut arithmeticConst c d J) U W V := by
  obtain ⟨A,hA,hcut⟩ := testCut_range arithmeticConst_pos hc
  have ha' : a * ((48 + 16 * 29 : ℕ) : ℝ) < 1/40000 := by norm_num; exact ha
  filter_upwards [eventually_prepare_primes hGRH hA 29 ha'] with Y hy
  intro Q hlo hup
  obtain ⟨hp,hl,h⟩ := hy Q hlo hup
  refine ⟨hp,hl,?_⟩
  intro ι inst dec ne X E d J hpos hsym hd hd1 hj hj1
  exact h hpos hsym (hcut d J hd hd1 hj hj1)

end Chowla.Paths
end
end
