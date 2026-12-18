import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer010
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer015
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer017
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer023
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src221

noncomputable section
namespace Singmaster.Roots
open Real Filter

variable {ι : Type*} {s q t k R c₀ : ℕ} {η α β ε : ℝ}

namespace Plan

def fill (D : Plan ι k) (ℓ : Fin R → ℕ) (hp : ∀ j, (ℓ j).Prime)
    (avoid : ∀ j, ¬ ℓ j ∣ D.forbidden c₀) : Plan (Fin R) k where
  a := D.a
  l := D.l
  U := D.U
  S := D.S
  N := D.N
  r := D.r
  θ := D.θ
  d := D.d
  ℓ := ℓ
  hr := D.hr
  hU := D.hU
  hm := D.hm
  ha := D.ha
  hchoose := D.hchoose
  hd := D.hd
  hp := hp
  hN := by
    intro j hd
    apply avoid j
    unfold forbidden
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _) _) _
  hbad := by
    intro j i hd
    apply avoid j
    unfold forbidden
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd _) _
    · exact dvd_mul_of_dvd_right hd _

theorem Large.to_window {D : Plan (Fin R) k} (h : D.Large s q t η)
    (hprec : D.r = 2*s-1) (hf : ∀ i, D.U i = ⌊η*D.l i⌋₊)
    (hθ : D.θ = Expansion.radix D.N k) (hd : D.d = Expansion.digit D.N k)
    (hL : 1 ≤ D.L) (hK : (D.K:ℝ) ≤ D.L)
    (he : 20*D.friction ≤ ε*D.L) (hinj : Function.Injective D.ℓ)
    (hp : ∀ j, α*D.L ≤ log (D.ℓ j) ∧ log (D.ℓ j) ≤ β*D.L ∧
        D.L < (D.ℓ j:ℝ) ∧ ¬ D.ℓ j ∣ D.forbidden c₀) : Window s q t c₀ η α β ε D := by
  refine ⟨h.shape,hprec,hf,h.lower,hL,h.shape.strict,hinj,fun j => ⟨(hp j).1,(hp j).2.1⟩,
    fun j => by exact_mod_cast (hK.trans_lt (hp j).2.2.1),fun j => (hp j).2.2.2,
    by linarith [h.positive],?_,?_,?_,?_,?_,?_,?_⟩
  · intro i
    rw [le_div_iff₀ (by exact_mod_cast h.shape.positive i : 0 < (D.l i:ℝ))]
    linarith [h.row i,h.positive]
  · rw [hθ]
    apply (Expansion.log_radix h.shape.value_pos).trans
    rw [add_mul,one_div,inv_mul_eq_div]
    change log 4 + D.L / k ≤ _
    linarith [h.log4_le,h.positive]
  · intro b
    rw [hd]
    apply (Expansion.log_digit h.shape.value_pos _).trans
    rw [add_mul,one_div,inv_mul_eq_div]
    change log 4 + D.L / k ≤ _
    linarith [h.log4_le,h.positive]
  · intro i u hu
    linarith [h.ordinate i hu,h.positive]
  · intro i; linarith [h.common i,h.positive]
  · intro i; linarith [h.truth i,h.positive]
  · intro j i; linarith [h.auxiliary j i]

theorem select {D : Plan ι k} (h : D.Large s q t η)
    (hprec : D.r = 2*s-1) (hf : ∀ i, D.U i = ⌊η*D.l i⌋₊)
    (hθ : D.θ = Expansion.radix D.N k) (hd : D.d = Expansion.digit D.N k)
    (hc₀ : 0 < c₀) (hc : log c₀ ≤ D.L) (hL : 50 ≤ D.L) (hsmall : 32*D.friction ≤ D.L)
    (he : 20*D.friction ≤ ε*D.L)
    (hp : ∀ Z : ℕ, 0 < Z → log Z ≤ D.L^3 →
      ∃ ℓ : Fin R → ℕ, Function.Injective ℓ ∧ ∀ j, (ℓ j).Prime ∧
        α*D.L ≤ log (ℓ j) ∧ log (ℓ j) ≤ β*D.L ∧ D.L < (ℓ j:ℝ) ∧ ¬ ℓ j ∣ Z) :
    ∃ E : Plan (Fin R) k, E.a = D.a ∧ E.l = D.l ∧ E.N = D.N ∧ Window s q t c₀ η α β ε E := by
  obtain ⟨ℓ,hinj,hprim⟩ := hp (D.forbidden c₀) (h.forbidden_pos hc₀)
    (h.forbidden_bound hc₀ hc hL hsmall)
  let E := D.fill ℓ (fun j => (hprim j).1) (c₀:=c₀) (fun j => (hprim j).2.2.2.2)
  have he' : E.Large s q t η := ⟨h.shape,h.hη,h.lower,h.cut,h.digits⟩
  have hn : (D.K:ℝ) ≤ D.L := by linarith [h.K_le,h.positive]
  exact ⟨E,rfl,rfl,rfl,he'.to_window hprec hf hθ hd
    (show 1 ≤ D.L by linarith) hn he hinj (fun j => (hprim j).2)⟩

end Plan

end Singmaster.Roots
end

end Src221

section Src222

open Filter Topology

namespace Singmaster

def innerRange (t : ℕ) : Set (ℕ × ℕ) :=
  {x ∈ half t | (Real.log (x.1:ℝ)) ^ 7 ≤ (Real.log (x.2:ℝ)) ^ 10}

def PublishedInner : Prop :=
  ∃ T : ℕ, ∀ t ≥ T, (innerRange t).ncard ≤ 2

def OuterAsymptotic : Prop :=
  ∀ (t : ℕ → ℕ) (u v : ℕ → ℕ × ℕ),
  (∀ n, u n ∈ half (t n)) → (∀ n, v n ∈ half (t n)) →
  (∀ n, (u n).2 < (v n).2) →
  Tendsto (fun n => (u n).2) atTop atTop →
  Tendsto (fun n => Real.log (t n:ℝ)) atTop atTop →
  Tendsto (fun n => ((v n).2:ℝ) * Real.log ((v n).2:ℝ) / Real.log (t n:ℝ))
    atTop (𝓝 0) → False

theorem log_power_range {a k d : ℕ} (hk : 1 ≤ k) (ha : 2 * k ≤ a)
    (h : a ≤ k ^ d) (hg : (d:ℝ)^7 + 1 ≤ Real.log (k:ℝ)) :
    (Real.log (a:ℝ)) ^ 7 ≤ (Real.log (k:ℝ)) ^ 10 := by
  have hl : 1 ≤ Real.log (k:ℝ) := by
    have hd : 0 ≤ (d:ℝ)^7 := by positivity
    linarith
  have h1 : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have h2 : (a:ℝ) ≤ (k:ℝ) ^ d := by exact_mod_cast h
  have h3 := Real.log_le_log (zero_lt_one.trans_le h1) h2
  rw [Real.log_pow] at h3
  have h4 : (d:ℝ)^7 ≤ (Real.log (k:ℝ))^3 :=
    (show (d:ℝ)^7 ≤ Real.log (k:ℝ) by linarith).trans
      (le_self_pow₀ hl (by decide))
  calc
    _ ≤ ((d:ℝ) * Real.log (k:ℝ))^7 :=
      pow_le_pow_left₀ (Real.log_nonneg h1) h3 7
    _ = (d:ℝ)^7 * (Real.log (k:ℝ))^7 := mul_pow _ _ _
    _ ≤ (Real.log (k:ℝ))^3 * (Real.log (k:ℝ))^7 :=
      mul_le_mul_of_nonneg_right h4 (pow_nonneg (zero_le_one.trans hl) _)
    _ = _ := (pow_add (Real.log (k:ℝ)) 3 7).symm

theorem interior_of_published (hi : PublishedInner) : Interior := by
  obtain ⟨T,hT⟩ := hi
  intro d
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp ((d:ℝ)^7+1))
  refine ⟨max T (B^(d*B)+1), ?_⟩
  intro t ht
  have hsub : inside t d ⊆ innerRange t := by
    rintro x ⟨hx,ha⟩
    have hk := hx.1
    have hb : B < x.2 := by
      by_contra! h
      have hub : t ≤ B^(d*B) := by
        calc
          t = x.1.choose x.2 := hx.2.2.symm
          _ ≤ x.1 ^ x.2 := Nat.choose_le_pow _ _
          _ ≤ (B^d)^x.2 := Nat.pow_le_pow_left
            (ha.trans (Nat.pow_le_pow_left h _)) _
          _ ≤ (B^d)^B := Nat.pow_le_pow_right (Nat.pow_pos (by omega : 0 < B)) h
          _ = _ := (Nat.pow_mul B d B).symm
      omega
    apply And.intro hx
    apply log_power_range hk hx.2.1 ha
    have hle : Real.exp ((d:ℝ)^7+1) ≤ (x.2:ℝ) :=
      hB.le.trans (Nat.cast_le.mpr hb.le)
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hle
  have hf : (innerRange t).Finite :=
    (half_finite_bound t).1.subset (fun _ hx => hx.1)
  exact (Set.ncard_le_ncard hsub hf).trans (hT t (by omega))

theorem conflict_ratio {m t : ℕ} {u v : ℕ × ℕ} (h : Conflict m t u v)
    (hm : 0 < m) :
    0 ≤ (v.2:ℝ) * Real.log (v.2:ℝ) / Real.log (t:ℝ) ∧
    (v.2:ℝ) * Real.log (v.2:ℝ) / Real.log (t:ℝ) ≤ 1 / (m:ℝ) := by
  obtain ⟨_,⟨hk,ha,ht⟩,_,_,hp⟩ := h
  have hrow := row_le_choose hk ha
  have hv : (1:ℝ) ≤ v.2 := by exact_mod_cast hk
  have ht' : (1:ℝ) < t := by exact_mod_cast (show 1 < t by omega)
  have hp' : (v.2:ℝ)^(m*v.2) ≤ (t:ℝ) := by exact_mod_cast hp
  have hl := Real.log_le_log (pow_pos (zero_lt_one.trans_le hv) _) hp'
  rw [Real.log_pow, Nat.cast_mul] at hl
  constructor
  · exact div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hv))
      (Real.log_pos ht').le
  · rw [div_le_div_iff₀ (Real.log_pos ht') (Nat.cast_pos.mpr hm), one_mul]
    rw [mul_comm _ (m:ℝ), ←mul_assoc]
    exact hl

theorem conflict_convergence (t : ℕ → ℕ) (u v : ℕ → ℕ × ℕ)
    (h : ∀ n, Conflict n (t n) (u n) (v n)) :
    Tendsto (fun n => (u n).2) atTop atTop ∧
    Tendsto (fun n => Real.log (t n:ℝ)) atTop atTop ∧
    Tendsto (fun n => ((v n).2:ℝ) * Real.log ((v n).2:ℝ) / Real.log (t n:ℝ))
      atTop (𝓝 0) := by
  have hu : Tendsto (fun n => (u n).2) atTop atTop := by
    apply tendsto_atTop_mono _ tendsto_id
    intro n
    have := (h n).2.2.1
    change n ≤ _
    omega
  have ht : Tendsto t atTop atTop := by
    apply tendsto_atTop_mono _ hu
    intro n
    obtain ⟨⟨hk,ha,ht'⟩,_⟩ := h n
    have := row_le_choose hk ha
    omega
  refine ⟨hu,Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht),?_⟩
  apply squeeze_zero' _ _ tendsto_one_div_atTop_nhds_zero_nat
  · exact (eventually_ge_atTop 1).mono (fun n hn => (conflict_ratio (h n) hn).1)
  · exact (eventually_ge_atTop 1).mono (fun n hn => (conflict_ratio (h n) hn).2)

theorem outer_of_asymptotic (ho : OuterAsymptotic) : Outer := by
  rintro ⟨t,u,v,h⟩
  obtain ⟨h₁,h₂,h₃⟩ := conflict_convergence t u v h
  exact ho t u v (fun n => (h n).1) (fun n => (h n).2.1)
    (fun n => (h n).2.2.2.1) h₁ h₂ h₃

theorem of_paper_inputs (ho : OuterAsymptotic) (hi : PublishedInner) : Statement :=
  of_regions (outer_of_asymptotic ho) (interior_of_published hi)

end Singmaster

end Src222

section Src223

noncomputable section
namespace Singmaster.Roots
open Real Filter

variable {s q t k R c₀ : ℕ} {η α β ε : ℝ}

namespace Setup
variable (g : Setup s q t k R c₀ η α β)

def increments (η : ℝ) (l : Fin 2 → ℕ) (i : Fin 2) : ℕ := ⌊η*l i⌋₊

include g in
theorem to_shape {n N : ℕ} {x y : ℕ × ℕ}
    (hn : Probes.threshold (wElimCost s q) < n) (hh : Conflict n N x y)
    (hx : 1200 ≤ x.2) (hf : t+wElimCost s q ≤ x.2) :
    Probes.Shape s q t N ![x.1,y.1] ![x.2,y.2] (increments η ![x.2,y.2]) η := by
  refine ⟨g.scale,g.ht,g.large,g.hη.le,g.hη'.trans (by norm_num),g.hηt,hx,hf,?_,?_,n,hn,hh⟩
  · intro i
    apply Nat.floor_le
    exact mul_nonneg g.hη.le (Nat.cast_nonneg _)
  · have hxy := hh.2.2.2.1
    exact Nat.add_le_add hxy.le (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hxy.le) g.hη.le))

include g in
theorem rawPlan {N : ℕ} {a l : Fin 2 → ℕ}
    (hs : Probes.Shape s q t N a l (increments η l) η)
    (hl : 2 ≤ η*l 0) (hs₀ : s ≤ l 1) (hk₀ : k ≤ l 1) :
    ∃ D : Plan (Fin 0) k, D.a = a ∧ D.l = l ∧ D.N = N ∧
    D.Large s q t η ∧ D.r = 2*s-1 ∧ (∀ i, D.U i = ⌊η*D.l i⌋₊) ∧
    D.θ = Expansion.radix D.N k ∧ D.d = Expansion.digit D.N k := by
  let U := increments η l
  have hlo (i : Fin 2) : 2 ≤ η*l i :=
    hl.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hs.first i)) g.hη.le)
  have hu (i : Fin 2) : η*l i/2 ≤ U i := by
    have hf : η*l i < (U i:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [hlo i]
  have hp (i : Fin 2) : 0 < U i :=
    Nat.cast_pos.mp (show 0 < (U i:ℝ) by linarith [hu i,hlo i])
  have hm (i : Fin 2) : 3*U i ≤ l i+U i := by
    have h : (U i:ℝ) ≤ η*l i := hs.increments i
    have hle := mul_le_mul_of_nonneg_right g.hη' (Nat.cast_nonneg (α:=ℝ) (l i))
    exact_mod_cast (show 3*(U i:ℝ) ≤ l i+U i by linarith [Nat.cast_nonneg (α:=ℝ) (l i)])
  have ha (i : Fin 2) : l i+U i ≤ a i := by
    have h : U i ≤ l i := hs.extra_le i
    have hh := hs.big i
    omega
  let D : Plan (Fin 0) k :=
    { a := a
      l := l
      U := U
      S := fun i => makeStar (a i) (U i)
      N := N
      r := 2*s-1
      θ := Expansion.radix N k
      d := Expansion.digit N k
      ℓ := Fin.elim0
      hr := by have := g.hs;omega
      hU := hp
      hm := hm
      ha := ha
      hchoose := hs.choose
      hd := Expansion.repr hs.value_pos g.hk
      hp := fun j => Fin.elim0 j
      hN := fun j => Fin.elim0 j
      hbad := fun j => Fin.elim0 j }
  exact ⟨D,rfl,rfl,rfl,⟨hs,g.hη,hu,hs₀,hk₀⟩,rfl,fun _ => rfl,rfl,rfl⟩

end Setup

theorem friction_le {ι : Type*} {D : Plan ι k} (h : D.Large s q t η)
    (hL : 0 < D.L)
    (he : D.K * log (D.K:ℝ) / D.L ≤ min (1/64) (ε/40)) :
    32*D.friction ≤ D.L ∧ 20*D.friction ≤ ε*D.L := by
  have hk : 0 < (D.K:ℝ) := by linarith [h.Kbig]
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 2) (by linarith [h.Kbig] : 2 ≤ (D.K:ℝ))
  have hf : D.friction ≤ 2 * (D.K * log (D.K:ℝ)) := by
    rw [Plan.friction,Real.log_mul (by norm_num) hk.ne']
    linarith [mul_le_mul_of_nonneg_left ht hk.le]
  have h₁ := (div_le_iff₀ hL).mp (he.trans (min_le_left _ _))
  have h₂ := (div_le_iff₀ hL).mp (he.trans (min_le_right _ _))
  constructor <;> linarith

theorem eventually_prepare (g : Setup s q t k R c₀ η α β) (hε : 0 < ε)
    (N : ℕ → ℕ) (x y : ℕ → ℕ × ℕ) (h : ∀ n, Conflict n (N n) (x n) (y n)) :
    ∀ᶠ n in atTop, ∃ D : Plan (Fin R) k, D.a = ![(x n).1,(y n).1] ∧
      D.l = ![(x n).2,(y n).2] ∧ D.N = N n ∧ Window s q t c₀ η α β ε D := by
  obtain ⟨hx,hN,hr⟩ := conflict_convergence N x y h
  have hη' := (tendsto_natCast_atTop_atTop.comp hx).const_mul_atTop (r:=η) g.hη
  have hδ : (0:ℝ) < min (1/64) (ε/40) := by positivity
  filter_upwards [eventually_gt_atTop (Probes.threshold (wElimCost s q)),
    hx.eventually (eventually_ge_atTop 1200),hx.eventually (eventually_ge_atTop (t+wElimCost s q)),
    hx.eventually (eventually_ge_atTop s),hx.eventually (eventually_ge_atTop k),
    hη'.eventually (eventually_ge_atTop 2),hN.eventually (eventually_ge_atTop 50),
    hN.eventually (eventually_ge_atTop (log c₀)),hN.eventually (many_primes g.hα g.hβ R),
    hr.eventually (gt_mem_nhds hδ)] with n hn hlong hfar hs hk hlo hL hc₀ hp hsmall
  have hxy := (h n).2.2.2.1
  have hshape := g.to_shape hn (h n) hlong hfar
  obtain ⟨D,ha,hl,hnum,hlarge,hprec,hfloors,hθ,hd⟩ :=
    g.rawPlan hshape hlo (hs.trans hxy.le) (hk.trans hxy.le)
  have hEq : D.L = log (N n) := by rw [Plan.L,hnum]
  have hEq' : D.K = (y n).2 := by rw [Plan.K,hl];rfl
  have hr' : D.K * log (D.K:ℝ) / D.L ≤ min (1/64) (ε/40) := by
    rw [hEq,hEq']
    exact le_of_lt hsmall
  have hbig : 50 ≤ D.L := hEq.symm ▸ hL
  obtain ⟨h₁,h₂⟩ := friction_le hlarge (by linarith) hr'
  obtain ⟨E,ea,el,en,ew⟩ := Plan.select (α:=α) (β:=β) (R:=R) hlarge
    hprec hfloors hθ hd g.hc₀ (by rw [hEq]; exact hc₀) hbig h₁ h₂ (by rw [hEq]; exact hp)
  exact ⟨E,ea.trans ha,el.trans hl,en.trans hnum,ew⟩

theorem prepare (g : Setup s q t k R c₀ η α β) (hε : 0 < ε) (ho : ¬ Outer)
    (L₀ : ℝ) (l₀ : ℕ) :
    ∃ D : Plan (Fin R) k, L₀ ≤ D.L ∧ l₀ ≤ D.l 0 ∧ Window s q t c₀ η α β ε D := by
  obtain ⟨N,x,y,h⟩ := Classical.not_not.mp ho
  obtain ⟨hx,hN,_⟩ := conflict_convergence N x y h
  obtain ⟨n,⟨D,_,hl,hnum,hw⟩,hL,hl₀⟩ :=
    ((eventually_prepare g hε N x y h).and
      ((hN.eventually (eventually_ge_atTop L₀)).and (hx.eventually (eventually_ge_atTop l₀)))).exists
  exact ⟨D,by rwa [Plan.L,hnum],by rw [hl]; exact hl₀,hw⟩

end Singmaster.Roots
end

end Src223

section Src224

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}
open Price
variable {a : Fin 2 → ℕ} {d : Fin k → ℕ} {N θ : ℕ}

open OAI.NumberTheory.ABC

theorem true_digitPoly (hN : ∑ i : Fin k, θ^i.val*d i = N) (u : Labels U) :
    eval ((truePoint R a l U θ d) u) (digitPoly R theta digit) = (N:R) := by
  rw [truePoint,eval_point_digitPoly]
  simpa only [Nat.cast_sum,Nat.cast_mul,Nat.cast_pow] using
    congrArg (fun x : ℕ => (x : R)) hN

theorem probe₂_divisible (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (u : Labels U) (v : Probe l η k B C₀ T) (h : Vars k →₀ ℕ)
    (hh : h.degree ≤ J) (P : MvPolynomial (Vars k) R) :
    (N:R) ^ (B*(T-2*J)-J) ∣
      (translate ((truePoint R a l U θ d) u) (P * probe₂ J v)).coeff h := by
  rcases v with i|i
  · simp [probe₂]
  · let δ := digitPoly R (σ:=Vars k) theta digit
    let Q := monomial i.val (1:R)
    have hd := Residual.dvd_coeff_prod_pow_mul ({()} : Finset Unit)
      (fun _ => translate ((truePoint R a l U θ d) u) δ) (fun _ => B*(T-2*J)) (translate ((truePoint R a l U θ d) u) (P*Q)) h hh
    simp only [prod_singleton,constantCoeff_translate,δ,true_digitPoly hN] at hd
    change _ ∣ (translate ((truePoint R a l U θ d) u) (P * (δ^(B*(T-2*J))*Q))).coeff h
    rw [mul_left_comm, map_mul, map_pow]
    exact hd

theorem corner_divisible (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (u : Labels U) (v : Corner U l η k r B C₀ T) (h : Vars k →₀ ℕ)
    (hh : h.degree ≤ J) :
    (N:R) ^ (B*(T-3*J)) ∣
      (translate ((truePoint R a l U θ d) u) (corners rectPoly rectPoly rectPoly (probe₂ J) v)).coeff h := by
  by_cases hB : B = 0
  · simp [hB]
  have he : B*(T-3*J) ≤ B*(T-2*J)-J := by
    rw [show T-3*J = (T-2*J)-J by omega,Nat.mul_sub _ _ J]
    exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left _ (by omega : 0 < B)) _
  rw [corners,← mul_assoc,← mul_assoc]
  exact (pow_dvd_pow _ he).trans (probe₂_divisible hN u _ _ hh _)

theorem multi_degree (k J r : ℕ) (hr : r ≤ sideOrder k J) (b : Idx k r) :
    (multi b).degree ≤ J :=
  (multi_degree_le b).trans ((Nat.mul_le_mul_left _ hr).trans (sideOrder_le _ _))

theorem jet_divisible {α D E δ : Type} (hN : ∑ i : Fin k, θ^i.val*d i = N)
    (hr : r ≤ sideOrder k J) (f : D → α) (g : E → δ) (M : Labels U → Matrix E D R)
    (i : Dir U k r) (x : (α × D × E × δ) × Corner U l η k r B C₀ T) :
    ((N^(B*(T-3*J)):ℕ):R) ∣ maskJet (truePoint R a l U θ d) multi f g M
      (corners rectPoly rectPoly rectPoly (probe₂ J)) i x := by
  rw [Nat.cast_pow]
  exact dvd_mul_of_dvd_right (corner_divisible hN i.1 x.2 _ (multi_degree k J r hr i.2)) _

end Singmaster.Roots
end

end Src224

section Src225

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

section Translation

variable {σ : Type} {z : σ → ℂ} {P Q : MvPolynomial σ ℂ} {a b : ℝ}

def AtCost (z : σ → ℂ) (P : MvPolynomial σ ℂ) (a : ℝ) : Prop :=
  ‖translate z P‖ ≤ exp a

theorem AtCost.mono (hp : AtCost z P a) (hab : a ≤ b) : AtCost z P b :=
  LE.le.trans hp (exp_le_exp.mpr hab)

theorem AtCost.mul (hp : AtCost z P a) (hq : AtCost z Q b) :
    AtCost z (P*Q) (a+b) := by
  rw [AtCost,map_mul,exp_add]
  exact (norm_mul_le ..).trans (mul_le_mul hp hq (norm_nonneg _) (exp_pos _).le)

theorem AtCost.pow (hp : AtCost z P a) (n : ℕ) : AtCost z (P^n) (n*a) := by
  rw [AtCost,map_pow,exp_nat_mul]
  exact (norm_pow_le ..).trans (pow_le_pow_left₀ (norm_nonneg _) hp n)

theorem AtCost.zero : AtCost z 0 a := by
  simp only [AtCost,map_zero,norm_zero]
  exact (exp_pos a).le

theorem AtCost.neg (hp : AtCost z P a) : AtCost z (-P) a := by
  rwa [AtCost,map_neg,norm_neg]

theorem AtCost.coeff (hp : AtCost z P a) (u : σ →₀ ℕ) :
    ‖(translate z P).coeff u‖ ≤ exp a := (norm_coeff_le ..).trans hp

theorem AtCost.variable (i : σ) (hi : log (1+‖z i‖) ≤ a) : AtCost z (X i) a := by
  rw [AtCost,translate_X]
  refine (norm_add_le ..).trans ?_
  rw [norm_C,norm_X,add_comm]
  exact (log_le_iff_le_exp (by positivity)).mp hi

theorem AtCost.monomial [Fintype σ] (m : σ →₀ ℕ) {w : σ → ℝ} {L : ℝ}
    (hz : ∀ i, log (1+‖z i‖) ≤ w i*L) :
    AtCost z (MvPolynomial.monomial m 1) (Finsupp.weight w m * L) := by
  rw [AtCost,MvPolynomial.monomial_eq,Finsupp.prod_fintype _ _ (by simp),
    map_one,one_mul,map_prod,Finsupp.weight_eq_sum,sum_mul,exp_sum]
  refine (Finset.norm_prod_le ..).trans (prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_)
  intro i _
  rw [nsmul_eq_mul,mul_assoc]
  exact (AtCost.variable i (hz i)).pow (m i)

theorem AtCost.embedding {K : Type} [Field K] [NumberField K] (v : InfinitePlace K)
    {u : σ → 𝓞 K} {P : MvPolynomial σ (𝓞 K)}
    (hp : AtCost ((v.embedding.comp (algebraMap (𝓞 K) K)) ∘ u)
      (MvPolynomial.map (v.embedding.comp (algebraMap (𝓞 K) K)) P) a) (m : σ →₀ ℕ) :
    v (↑((translate u P).coeff m) : K) ≤ exp a := by
  rw [← v.norm_embedding_eq]
  change ‖(v.embedding.comp (algebraMap (𝓞 K) K)) ((translate u P).coeff m)‖ ≤ _
  rw [← coeff_map,map_translate]
  exact hp.coeff m

end Translation

def light (l : Fin 2 → ℕ) {k : ℕ} (v : Vars k) : ℝ := (stretch l v : ℝ)⁻¹

theorem light_width (hl : ∀ i, 0 < l i) {n : ℕ} {m : Vars k →₀ ℕ}
    (hm : ∀ v, m v ≤ n * stretch l v) :
    Finsupp.weight (light l) m ≤ (k+5:ℝ)*n := by
  rw [Finsupp.weight_eq_sum]
  refine (sum_le_card_nsmul univ _ (n:ℝ) ?_).trans_eq ?_
  · intro v _
    rw [nsmul_eq_mul,light,← div_eq_mul_inv,div_le_iff₀]
    · exact_mod_cast hm v
    · exact_mod_cast stretch_pos hl v
  · rw [nsmul_eq_mul,card_univ,card_vars]
    push_cast; rfl

theorem light_cost {z : Vars k → ℂ} {L : ℝ}
    (hl : ∀ i, 0 < l i) (hL : 0 ≤ L) (hz : ∀ v, log (1+‖z v‖) ≤ light l v*L)
    {n : ℕ} {m : Vars k →₀ ℕ} (hm : ∀ v, m v ≤ n * stretch l v) :
    AtCost z (monomial m 1) ((k+5:ℝ)*n*L) :=
  (AtCost.monomial m hz).mono (mul_le_mul_of_nonneg_right (light_width hl hm) hL)

theorem digit_cost {z : Vars k → ℂ} {L : ℝ} (hL : 0 ≤ L) (hk : (k:ℝ) ≤ exp L)
    (hz : ∀ v, log (1+‖z v‖) ≤ L) :
    AtCost z (digitPoly ℂ theta digit) (((k:ℝ)+1)*L) := by
  simp only [AtCost,digitPoly,map_sum]
  refine (norm_sum_le ..).trans ?_
  have h (i : Fin k) (_ : i ∈ univ) :
      ‖translate z (X theta ^ i.val * X (digit i))‖ ≤ exp (k*L) := by
    refine (((AtCost.variable theta (hz theta)).pow i.val).mul
      (AtCost.variable (digit i) (hz (digit i)))).mono ?_
    have hi : (i.val:ℝ)+1 ≤ k := by exact_mod_cast i.isLt
    linarith [mul_le_mul_of_nonneg_right hi hL]
  refine (sum_le_card_nsmul _ _ _ h).trans ?_
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul,add_mul,one_mul,exp_add,mul_comm]
  exact mul_le_mul_of_nonneg_left hk (exp_pos _).le

end Singmaster.Roots
end

end Src225

section Src226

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

def auxFactor (k B C₀ : ℕ) : ℝ :=
  4 * ((k:ℝ)+5) * boxRate k B C₀ + ((k:ℝ)+1)*B

theorem auxFactor_nonneg (k B C₀ : ℕ) : 0 ≤ auxFactor k B C₀ :=
  by unfold auxFactor; positivity

variable {z : Vars k → ℂ} {L : ℝ}
variable (hl : ∀ i, 0 < l i) (hL : 0 ≤ L) (hk : (k:ℝ) ≤ exp L)
variable (hz : ∀ v, log (1+‖z v‖) ≤ light l v*L)
include hl hL hz

theorem box_cost {n : ℕ} {m : Vars k →₀ ℕ}
    (hm : FitsRect l n (monomial m (1:ℂ))) :
    AtCost z (monomial m 1) ((k+5:ℝ)*n*L) := by
  refine light_cost hl hL hz (fun v => ?_)
  simpa only [degreeOf_monomial_eq _ _ one_ne_zero] using hm v

include hk

theorem light_digit (B J T : ℕ) :
    AtCost z ((digitPoly ℂ theta digit)^(B*(T-2*J))) (B*T*(((k:ℝ)+1)*L)) := by
  have hv (v : Vars k) : log (1+‖z v‖) ≤ L := by
    refine (hz v).trans (mul_le_of_le_one_left hL ?_)
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ stretch l v from stretch_pos hl v))
  refine ((digit_cost hL hk hv).pow (B*(T-2*J))).mono (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.mul_le_mul_left B (Nat.sub_le T (2*J))

theorem diff_cost (u : Probe l η k B C₀ T) :
    AtCost z (probe₁ u - probe₂ J u)
      (B*T*(((k:ℝ)+1)*L) + ((k:ℝ)+5)*(boxRate k B C₀*T:ℕ)*L) := by
  rcases u with a|a
  · have h : FitsRect l (boxRate k B C₀*T) (monomial a.val (1:ℂ)) :=
      fits_probe₁ (.inl a : Probe l η k B C₀ T)
    rw [show probe₂ (R:=ℂ) J (.inl a : Probe l η k B C₀ T) = 0 from rfl,sub_zero]
    exact (box_cost hl hL hz h).mono (le_add_of_nonneg_left (by positivity))
  · have ha : FitsRect l (boxRate k B C₀*T) (monomial a.val (1:ℂ)) := by
      refine (fits_monomial (l:=l) (n:=probeRadius k B C₀*T) ?_).mono
        (Nat.mul_le_mul_right _ (by unfold boxRate;omega))
      exact fun v => (supp₂_width a.property v).trans (width_le ..)
    rw [show probe₁ (R:=ℂ) (.inr a : Probe l η k B C₀ T) = 0 from rfl,zero_sub]
    exact ((light_digit hl hL hk hz B J T).mul (box_cost hl hL hz ha)).neg

theorem aux_stack (hU : ∀ i, U i ≤ l i)
    (hr : r ≤ T) (ht : 0 < T) (a : Corner U l η k r B C₀ T) :
    AtCost z (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J) a)
      (auxFactor k B C₀*T*L) := by
  have hv (x : Rect U k r) := box_cost hl hL hz (m:=x.val) (n:=boxRate k B C₀*T)
    (fits_v x hU hr ht)
  refine ((hv a.1).mul ((hv a.2.1).mul
    ((hv a.2.2.1).mul (diff_cost (J:=J) hl hL hk hz a.2.2.2)))).mono ?_
  unfold auxFactor
  push_cast
  exact le_of_eq (by ring)

end Singmaster.Roots
end

end Src226

section Src227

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

namespace Plan
variable {ι : Type*} (E : Roots.Plan ι k) (j : ι) (i : Fin 2) (s : ℕ)

theorem auxRadius_one : 1 ≤ E.auxRadius j i :=
  by linarith [E.auxRadius_le j i,E.one_le_radius j i]

theorem auxCap_k : (k:ℝ) ≤ E.auxCap j i s := by
  have h := E.hU i
  have hm : 1 ≤ E.l i+E.U i := by omega
  have h₁ : (k:ℝ) ≤ E.radius j i := by
    have h₂ := one_le_exp (E.logLoss_nonneg j i)
    have h₃ : 1 ≤ (1+3*(E.U i:ℝ))^2 := one_le_pow₀ (by simp)
    exact (le_add_of_nonneg_left zero_le_one).trans
      ((le_mul_of_one_le_left (by positivity) h₃).trans
        (le_mul_of_one_le_right (by positivity) h₂))
  have hp : (k:ℝ) ≤ E.auxRadius j i :=
    by linarith [E.auxRadius_le j i,E.one_le_radius j i]
  exact hp.trans ((le_self_pow₀ (E.auxRadius_one j i) (by omega)).trans
    (E.aux_size j i s).radius)

theorem xi_plus (w : E.Label K) (σ : 𝓞 K →+* ℂ) :
    1 + ‖σ (E.xi w i)‖ + ((E.l i + E.U i:ℕ):ℝ) ≤ E.auxRadius w.1 i := by
  have hr := E.one_le_radius w.1 i
  have hx := E.xi_bound i w σ
  have hm := Nat.cast_nonneg (α:=ℝ) (E.l i + E.U i)
  have hu := Nat.cast_nonneg (α:=ℝ) (E.U i)
  rw [auxRadius]
  linarith only [hr,hx,hm,hu,mul_le_mul_of_nonneg_left hr hm,mul_le_mul_of_nonneg_left hr hu]

theorem auxCap_x (w : E.Label K) (σ : 𝓞 K →+* ℂ) :
    (1+‖σ (E.xi w i)‖)^(E.l i) ≤ E.auxCap w.1 i s :=
  E.auxRadius_power w.1 i (E.aux_size w.1 i s) (Nat.le_add_right ..) (by positivity)
    ((le_add_of_nonneg_right (by positivity)).trans (E.xi_plus i w σ))

theorem auxCap_y (w : E.Label K) (σ : 𝓞 K →+* ℂ) :
    1 + ‖σ (E.yi w i)‖ ≤ E.auxCap w.1 i s := by
  have hY := (E.yi_bound i w σ).trans (pow_le_pow_left₀ (by positivity)
    (show ‖σ (E.xi w i)‖ + ((E.l i + E.U i:ℕ):ℝ) ≤ E.auxRadius w.1 i
      by linarith [E.xi_plus i w σ]) _)
  have hR := one_le_pow₀ (n:=E.l i + E.U i) (E.auxRadius_one w.1 i)
  rw [auxCap]
  linarith only [hY,hR,mul_le_mul_of_nonneg_right (E.commonScale i s).two
    (zero_le_one.trans hR)]

omit [NumberField K] in
theorem auxCap_digit {n : ℕ} (hn : n < E.M j) (σ : 𝓞 K →+* ℂ) :
    1 + ‖σ n‖ ≤ E.auxCap j i s := by
  rw [map_natCast,Complex.norm_natCast,add_comm]
  exact LE.le.trans (by exact_mod_cast hn : (n:ℝ)+1 ≤ E.M j)
    (E.m_bound j i (E.aux_size j i s))

end Plan

def auxLoss (k r : ℕ) (η β ε : ℝ) : ℝ :=
  ε + (4/η)*((k:ℝ)+1)*r*β

namespace Window
variable (h : Window s q t c₀ η α β ε D)
include h

theorem aux_cap (j : Fin R₀) (i : Fin 2) :
    D.auxCap j i s ≤ exp (auxLoss k D.r η β ε * D.L) := by
  have hη := h.shape.hη
  apply (log_le_iff_le_exp (zero_lt_one.trans_le (D.aux_size j i s).scale.one)).mp
  refine (h.auxiliary j i).trans ?_
  rw [auxLoss, add_mul, mul_assoc _ β]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (h.interval j).2 (by positivity)) _

theorem aux_rates (w : D.Label K) (σ : 𝓞 K →+* ℂ) (v : Vars k) :
    log (1+‖(σ ∘ D.point w) v‖) ≤ light D.l v * (auxLoss k D.r η β ε * D.L) := by
  rcases v with ((i|i)|(_|i))
  · change log (1+‖σ (D.xi w i)‖) ≤ (D.l i:ℝ)⁻¹ * _
    rw [inv_mul_eq_div,le_div_iff₀ (by exact_mod_cast h.shape.positive i : 0 < (D.l i:ℝ)),
      mul_comm,← log_pow]
    exact (log_le_iff_le_exp (by positivity)).mpr
      ((D.auxCap_x i s w σ).trans (h.aux_cap _ _))
  · simp only [light,stretch,Nat.cast_one,inv_one,one_mul]
    exact (log_le_iff_le_exp (by positivity)).mpr
      ((D.auxCap_y i s w σ).trans (h.aux_cap _ _))
  · simp only [light,stretch,Nat.cast_one,inv_one,one_mul]
    exact (log_le_iff_le_exp (by positivity)).mpr
      ((D.auxCap_digit w.1 0 s (D.radix_lt w.1) σ).trans (h.aux_cap _ _))
  · simp only [light,stretch,Nat.cast_one,inv_one,one_mul]
    exact (log_le_iff_le_exp (by positivity)).mpr
      ((D.auxCap_digit w.1 0 s (D.digit_lt w.1 i) σ).trans (h.aux_cap _ _))

theorem aux_arch (hr : r ≤ T) (ht : 0 < T) (w : D.Label K) (σ : 𝓞 K →+* ℂ)
    (z : Corner D.U D.l η k r B C₀ T) :
    AtCost (σ ∘ D.point w) (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J) z)
      (auxFactor k B C₀*T*(auxLoss k D.r η β ε * D.L)) := by
  have ha := h.aux_cap w.1 0
  have hL := one_le_exp_iff.mp ((D.aux_size w.1 0 s).scale.one.trans ha)
  exact aux_stack h.shape.positive hL ((D.auxCap_k _ _ _).trans ha)
    (h.aux_rates w σ) h.shape.extra_le hr ht z

theorem aux_arch_place (hr : r ≤ T) (ht : 0 < T) (v : InfinitePlace K) (w : D.Label K)
    (z : Corner D.U D.l η k r B C₀ T) (m : Vars k →₀ ℕ) :
    v (↑((translate (D.point w)
      (corners rectPoly rectPoly rectPoly (probe₁ - probe₂ J) z)).coeff m) : K) ≤
      exp (auxFactor k B C₀*T*(auxLoss k D.r η β ε * D.L)) := by
  apply AtCost.embedding
  simpa only [corners,map_mul,map_rectPoly,Pi.sub_apply,map_sub,map_probe₁,map_probe₂] using
    h.aux_arch (J:=J) hr ht w (v.embedding.comp (algebraMap (𝓞 K) K)) z
end Window

end Singmaster.Roots
end

end Src227

section Src228

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter

open Probes Graph
variable {s q t k c₀ n W₀ T : ℕ} {η ρ γ a₀ B w Aq H X : ℝ}

def diffFactor (s q t : ℕ) : ℝ := 6*budget (D₀ q t) (wProbeCost s q t)+1

theorem diffFactor_one (s q t : ℕ) : 1 ≤ diffFactor s q t := by
  unfold diffFactor budget
  exact le_add_of_nonneg_left (by positivity)

structure Fixed (s q t k c₀ : ℕ) (η ρ γ a₀ B : ℝ) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hk : 0 < k
  hc₀ : 0 < c₀
  hη : 0 < η
  hη' : η ≤ 1/4
  hηt : η*t ≤ 1/16
  hρ : 0 < ρ
  small : 40*ρ*budget (D₀ q t) (wProbeCost s q t) ≤ 1
  cal : Calibration (budget (D₀ q t) (wProbeCost s q t)) ρ γ a₀
  hB : 0 < B

structure Bulk (s q t k c₀ n : ℕ) (η ρ γ a₀ B w : ℝ) : Prop where
  fixed : Fixed s q t k c₀ η ρ γ a₀ B
  hn : 0 < n
  hX : 1 ≤ (volume n B)
  setup : Setup s q t k (count (volume n B)) c₀ η (low (volume n B)) (high (volume n B))
  eps : low (volume n B) ≤ η
  hsmall : (D₀ q t)*(((k:ℝ)+2)*low (volume n B)) ≤ 1/100
  dim : (dimCost k (D₀ q t) (wProbeCost s q t) η ρ:ℝ) ≤ exp n
  ord : (orderCost k:ℝ) ≤ exp n
  wide : 16 * (2*w^2+1) * (diffFactor s q t+1) < exp (290*(volume n B))
  aux : auxFactor k (D₀ q t) (wProbeCost s q t) * auxLoss k (2*s-1) η (high (volume n B)) (low (volume n B)) ≤ exp (-160*(volume n B))
  rho : exp (-10*(volume n B)) ≤ ρ/4
  buf : 2*γ*n ≤ exp (volume n B)
  words_cost : (words (volume n B):ℝ)*exp (-150*(volume n B)) ≤ 1/100

structure Clock (s q t k W₀ n : ℕ) (ρ γ B Aq H : ℝ) : Prop where
  big : 3200 ≤ H
  digit : log (k:ℝ) ≤ H
  width : 2*γ*n ≤ (top H)
  probes : Probes.Window (D₀ q t) (wProbeCost s q t) k (top H) ρ
  lower : H/Aq ≤ (channels γ n (top H))
  upper : ((channels γ n (top H)):ℝ) ≤ Aq*H
  many : W₀ ≤ (channels γ n (top H))
  total : (n:ℝ)*(channels γ n (top H)) ≤ (top H)/γ
  bpos : 0 < bits (volume n B) (top H)
  bmin : exp (-10*(volume n B))*(top H)/2 ≤ bits (volume n B) (top H)
  bmax : (bits (volume n B) (top H):ℝ) ≤ exp (-9*(volume n B))*(channels γ n (top H))
  local_precision : bits (volume n B) (top H) ≤ (2*s-1)*((order ρ (top H))+1-(k+5)*(sideOrder k (order ρ (top H))))

theorem Fixed.setup (h : Fixed s q t k c₀ η ρ γ a₀ B) (hX : 0 < X) :
    Setup s q t k (count X) c₀ η (low X) (high X) :=
  ⟨h.scale,h.ht,h.large,by have := h.scale.hs;omega,h.hk,h.hc₀,
    h.hη,h.hη',h.hηt,low_pos _,low_lt_high hX⟩

theorem volume_atTop (hB : 0 < B) : Tendsto (fun n : ℕ => volume n B) atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_mul_const hB

theorem exp_absorb {a b : ℝ} (hab : a < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C*exp (a*x) ≤ exp (b*x) := by
  filter_upwards [power_eventually (sub_pos.mpr hab) C 0] with x hx
  simp only [pow_zero,mul_one] at hx
  refine (mul_le_mul_of_nonneg_right hx (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

theorem exp_shrinks {a : ℝ} (ha : a < 0) {b : ℝ} (hb : 0 < b) (C : ℝ) :
    ∀ᶠ x : ℝ in atTop, C*exp (a*x) ≤ b := by
  filter_upwards [exp_absorb ha (C/b)] with x hx
  rw [zero_mul,exp_zero,div_mul_eq_mul_div,div_le_iff₀ hb,one_mul] at hx
  exact hx

end Singmaster.Roots.Timing

namespace Singmaster.Roots

theorem Window.coprime₀ {s q t k c₀ R : ℕ} {η α β ε : ℝ} {D : Plan (Fin R) k}
    (h : Window s q t c₀ η α β ε D) (j : Fin R) :
    (D.ℓ j).Coprime c₀ := by
  refine (D.hp j).coprime_iff_not_dvd.mpr fun h' => h.avoids j ?_
  unfold Plan.forbidden
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _) _) _

end Singmaster.Roots
end

end Src228

section Src229

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter

open Probes Graph
variable {s q t k c₀ n W₀ T : ℕ} {η ρ γ a₀ B w Aq H X : ℝ}

variable (h : Fixed s q t k c₀ η ρ γ a₀ B)
include h

omit h in
theorem aux_decay :
    ∀ᶠ y : ℝ in atTop,
      auxFactor k (D₀ q t) (wProbeCost s q t) * auxLoss k (2*s-1) η (high y) (low y) ≤ exp (-160*y) := by
  let C := (4/η)*((k:ℝ)+1)*((2*s-1:ℕ):ℝ)
  filter_upwards [exp_absorb (by norm_num : (-399:ℝ) < -160)
    (auxFactor k (D₀ q t) (wProbeCost s q t) * (1+C)), eventually_gt_atTop 0] with y hy hy'
  refine LE.le.trans ?_ hy
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (auxFactor_nonneg ..)
  change low y + C * high y ≤ (1+C)*high y
  rw [add_mul,one_mul]
  exact add_le_add_left (low_lt_high hy').le _

theorem Fixed.buffer :
    ∀ᶠ n : ℕ in atTop, 2*γ*n ≤ exp (volume n B) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (power_eventually h.hB (2*γ) 1)] with n hn
  simpa [pow_one,volume,mul_comm B] using hn

omit h in
theorem eventually_words :
    ∀ᶠ y : ℝ in atTop, (words y:ℝ)*exp (-150*y) ≤ 1/100 := by
  filter_upwards [exp_shrinks (by norm_num : (-50:ℝ)<0) (by norm_num : (0:ℝ)<1/100) 2,
    eventually_ge_atTop 0] with y hy hy'
  apply (mul_le_mul_of_nonneg_right (words_le hy') (exp_pos _).le).trans
  rw [mul_assoc,← exp_add,show 100*y + -150*y = -50*y by ring]
  exact hy

theorem Fixed.eventually_bulk (w : ℝ) :
    ∀ᶠ m : ℕ in atTop, Bulk s q t k c₀ m η ρ γ a₀ B w := by
  have hv := volume_atTop h.hB
  have hn : Tendsto (fun m : ℕ => exp (m:ℝ)) atTop atTop :=
    tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop
  have hw : Tendsto (fun m : ℕ => exp (290*volume m B)) atTop atTop :=
    tendsto_exp_atTop.comp (hv.const_mul_atTop (by norm_num))
  filter_upwards [eventually_gt_atTop (0:ℕ),hv.eventually (eventually_ge_atTop 1),
    hv.eventually (exp_shrinks (by norm_num : (-400:ℝ)<0) h.hη 1),
    hv.eventually (exp_shrinks (by norm_num : (-400:ℝ)<0) (by norm_num : (0:ℝ)<1/100)
      ((D₀ q t)*((k:ℝ)+2))),
    hn.eventually (eventually_ge_atTop (dimCost k (D₀ q t) (wProbeCost s q t) η ρ:ℝ)),
    hn.eventually (eventually_ge_atTop (orderCost k:ℝ)),
    hw.eventually (eventually_gt_atTop (16*(2*w^2+1)*(diffFactor s q t+1))),
    hv.eventually (aux_decay (s:=s) (q:=q) (k:=k) (t:=t) (η:=η)),
    hv.eventually (exp_shrinks (by norm_num : (-10:ℝ)<0)
      (div_pos h.hρ (by norm_num) : 0<ρ/4) 1),
    h.buffer,hv.eventually eventually_words] with m hm hx he hs hd ho hw' ha hr hb hword
  refine ⟨h,hm,hx,h.setup (zero_lt_one.trans_le hx),?_,?_,hd,ho,hw',ha,?_,hb,hword⟩
  · simpa only [low,one_mul] using he
  · simpa only [low,mul_assoc] using hs
  · simpa only [one_mul] using hr

end Singmaster.Roots.Timing
end

end Src229

section Src230

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter

open Probes Graph
variable {s q t k c₀ n W₀ T : ℕ} {η ρ γ a₀ B w Aq H X : ℝ}
theorem floor_half {x : ℝ} (hx : 2 ≤ x) : x/2 ≤ ⌊x⌋₊ :=
  by linarith [Nat.lt_floor_add_one x]

theorem channel_estimates (hγ : 0 < γ) (hn : 0 < n) (hT : 2*γ*n ≤ T) :
    (T:ℝ)/(2*γ*n) ≤ channels γ n T ∧
    (n:ℝ)*channels γ n T ≤ (T:ℝ)/γ := by
  have hp : 0 < γ*n := by positivity
  have hx : 2 ≤ T/(γ*n) := (le_div_iff₀ hp).mpr (by linarith)
  constructor
  · rw [show (T:ℝ)/(2*γ*n) = T/(γ*n)/2 by ring]
    exact floor_half hx
  · have hh := (le_div_iff₀ hp).mp (Nat.floor_le (by linarith : 0 ≤ T/(γ*n)))
    rw [le_div_iff₀ hγ,channels]
    linarith only [hh]

theorem bits_channel (hγ : 0 < γ) (hn : 0 < n) (hT : 2*γ*n ≤ T)
    (hb : 2*γ*n ≤ exp X) :
    (bits X T:ℝ) ≤ exp (-9*X)*channels γ n T := by
  have hh := (div_le_iff₀ (by positivity : 0 < 2*γ*n)).mp (channel_estimates hγ hn hT).1
  have h := hh.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))
  refine (Nat.floor_le (by positivity : 0 ≤ exp (-10*X)*T)).trans
    ((mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_)
  rw [mul_comm (channels γ n T:ℝ),← mul_assoc,← exp_add,show -10*X+X = -9*X by ring]

theorem bits_precision (hs : 1 ≤ s) (hρ : exp (-10*X) ≤ ρ/4)
    (hJ : ρ/2*T ≤ (order ρ T:ℝ)) :
    bits X T ≤ (2*s-1)*(order ρ T+1-(k+5)*sideOrder k (order ρ T)) := by
  have hh : 2*bits X T ≤ order ρ T := by
    have he : (bits X T:ℝ) ≤ exp (-10*X)*T := Nat.floor_le (by positivity)
    have h := he.trans (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _))
    exact_mod_cast (show 2*(bits X T:ℝ) ≤ order ρ T by linarith)
  have h₀ : 2*(k+5)*sideOrder k (order ρ T) ≤ order ρ T := Nat.mul_div_le _ _
  rw [mul_assoc] at h₀
  exact (show bits X T ≤ order ρ T+1-(k+5)*sideOrder k (order ρ T) by omega).trans
      (Nat.le_mul_of_pos_left _ (by omega))

variable (b : Bulk s q t k c₀ n η ρ γ a₀ B w)
include b in
theorem Bulk.eventually_clock (W₀ : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ H : ℝ in atTop, Clock s q t k W₀ n ρ γ B A H := by
  have hγ := b.fixed.cal.gamma_pos
  have hρ := b.fixed.hρ
  have hn := b.hn
  let A := 1+2*γ*n+2/(γ*n)
  have hpos : 0 ≤ 2*γ*n := by positivity
  have hdiv : 0 ≤ 2/(γ*n) := by positivity
  have hA : 1 ≤ A := by unfold A; linarith
  have ha := zero_lt_one.trans_le hA
  refine ⟨A,hA,?_⟩
  filter_upwards [eventually_ge_atTop 3200,eventually_ge_atTop (log (k:ℝ)),
      eventually_ge_atTop (2*γ*n),eventually_ge_atTop ((k:ℝ)+5),
      eventually_ge_atTop (2/ρ),eventually_ge_atTop (W₀*A),
      eventually_ge_atTop (2/exp (-10*(volume n B)))] with H hH hk hn' hdim hlarge hw hfloor
  have h1 : 1 ≤ H := by linarith
  have hT := le_top H
  have hwid := hn'.trans hT
  have hq := channel_estimates hγ hn hwid
  have hw₀ : H/A ≤ (channels γ n (top H)) := by
    refine LE.le.trans ?_ hq.1
    exact div_le_div₀ (by positivity) hT (by positivity) (by unfold A; linarith)
  have hu : ((channels γ n (top H)):ℝ) ≤ A*H := by
    refine (Nat.floor_le (by positivity : 0 ≤ (top H)/(γ*n))).trans ?_
    have hh : 2/(γ*n) ≤ A := by unfold A; linarith
    have hx := mul_le_mul_of_nonneg_right hh (by linarith : 0 ≤ H)
    rw [div_mul_eq_mul_div] at hx
    exact (div_le_div_of_nonneg_right (top_le h1) (by positivity)).trans hx
  have hm : W₀ ≤ (channels γ n (top H)) := by exact_mod_cast ((le_div_iff₀ ha).mpr hw).trans hw₀
  have hp : Probes.Window (D₀ q t) (wProbeCost s q t) k (top H) ρ :=
    ⟨b.fixed.hk,by exact_mod_cast (hdim.trans hT),b.fixed.small,
      by rw [mul_comm]; exact (div_le_iff₀ hρ).mp (hlarge.trans hT)⟩
  have he : 2 ≤ exp (-10*(volume n B))*(top H) := by
    rw [mul_comm]; exact (div_le_iff₀ (exp_pos _)).mp (hfloor.trans hT)
  have hf : 0 < bits (volume n B) (top H) :=
    Nat.floor_pos.mpr (by linarith)
  exact ⟨hH,hk,hwid,hp,hw₀,hu,hm,hq.2,hf,floor_half he,
    bits_channel hγ hn hwid b.buf,bits_precision b.setup.hs b.rho hp.margin⟩

theorem Fixed.eventually_schedule (h : Fixed s q t k c₀ η ρ γ a₀ B) (w : ℝ) (W₀ : ℕ) :
    ∀ᶠ m : ℕ in atTop, Bulk s q t k c₀ m η ρ γ a₀ B w ∧
      ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ H : ℝ in atTop, Clock s q t k W₀ m ρ γ B A H := by
  filter_upwards [h.eventually_bulk w] with m hm
  exact ⟨hm,hm.eventually_clock W₀⟩

end Singmaster.Roots.Timing
end

end Src230

section Src231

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

theorem rect_weight (hl : ∀ i, 0 < l i) (hU : ∀ i, (U i:ℝ) ≤ η*l i)
    (hη : η ≤ 1/2) (hr : r ≤ sideOrder k J) (hJ : 1 ≤ J) (a : Rect U k r) :
    Finsupp.weight (tgt l η k none) a.val ≤ J := by
  obtain ⟨hx,hy,hθ,hd⟩ := mem_rect.mp a.property
  have hx' (i : Fin 2) : (a.val (x i):ℝ) * (l i:ℝ)⁻¹ ≤ ((r:ℝ)+1)/2 := by
    have hm : (a.val (x i):ℝ) ≤ (U i:ℝ)*((r:ℝ)+1) := by exact_mod_cast (hx i).le
    rw [← div_eq_mul_inv,div_le_iff₀ (show (0:ℝ) < l i by exact_mod_cast hl i)]
    have h₁ := (hU i).trans (mul_le_mul_of_nonneg_right hη (Nat.cast_nonneg _))
    exact hm.trans ((mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ (r:ℝ)+1)).trans_eq (by ring))
  have hy' (i : Fin 2) : (a.val (y i):ℝ) * (2*η) ≤ r := by
    apply (mul_le_of_le_one_right (by positivity) (by linarith : 2*η ≤ 1)).trans
    exact_mod_cast hy i
  have hk : (k:ℝ)⁻¹ ≤ 1 := by
    by_cases hk : k=0
    · simp [hk]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k))
  have hrest (i : Option (Fin k)) :
      (a.val (.inr i):ℝ) * (k:ℝ)⁻¹ ≤ r := by
    refine (mul_le_of_le_one_right (by positivity) hk).trans ?_
    cases i with
    | none => exact_mod_cast hθ
    | some i => exact_mod_cast hd i
  have hb := sum_le_card_nsmul univ _ _ (fun i _ => hrest i)
  rw [card_univ,Fintype.card_option,Fintype.card_fin,nsmul_eq_mul] at hb
  have hj : 2*(k+5)*r ≤ J := (Nat.mul_le_mul_left _ hr).trans (Nat.mul_div_le _ _)
  have hj' : (k+4:ℝ)*r+1 ≤ J := by
    have hj'' : (k+4)*r+1 ≤ J := by
      by_cases hh : r = 0
      · simp [hh,hJ]
      nlinarith
    exact_mod_cast hj''
  rw [Finsupp.weight_eq_sum,Fintype.sum_sum_type,Fintype.sum_sum_type,Fin.sum_univ_two,Fin.sum_univ_two]
  simp only [tgt,rate,Sum.elim_inl,Sum.elim_inr,nsmul_eq_mul]
  unfold x at hx'; unfold y at hy'
  push_cast at hb
  linarith only [hx' 0,hx' 1,hy' 0,hy' 1,hb,hj']

theorem true_rect_cost (hl : ∀ i, 0 < l i) (hU : ∀ i, (U i:ℝ) ≤ η*l i)
    (hη : η ≤ 1/2) (hr : r ≤ sideOrder k J) (hJ : 1 ≤ J)
    {z : Vars k → ℂ} {H : ℝ} (hH : 0 ≤ H)
    (hz : ∀ v, log (1+‖z v‖) ≤ tgt l η k none v * H) (a : Rect U k r) :
    AtCost z (rectPoly a) (J*H) :=
  (AtCost.monomial a.val hz).mono
    (mul_le_mul_of_nonneg_right (rect_weight hl hU hη hr hJ a) hH)

theorem first_cost {z : Vars k → ℂ} {H : ℝ} (hH : 0 ≤ H)
    (hz : ∀ v, log (1+‖z v‖) ≤ tgt l η k none v * H) (u : Probe l η k B C₀ T) :
    AtCost z (probe₁ u) (((B:ℝ)-1/4)*T*H) := by
  rcases u with u|u
  · exact (AtCost.monomial u.val hz).mono
      (mul_le_mul_of_nonneg_right (mem_support₁.mp u.property none) hH)
  · exact AtCost.zero

theorem first_stack (hP : Probes.Plan l η k B C₀ T J) (hU : ∀ i, (U i:ℝ) ≤ η*l i)
    (hr : r ≤ sideOrder k J) {z : Vars k → ℂ} {H : ℝ} (hH : 0 ≤ H)
    (hz : ∀ v, log (1+‖z v‖) ≤ tgt l η k none v * H)
    (a : Corner U l η k r B C₀ T) :
    AtCost z (corners rectPoly rectPoly rectPoly probe₁ a)
      ((((B:ℝ)-1/4)*T+3*J)*H) := by
  have hv := true_rect_cost hP.hl hU hP.hη₁ hr hP.hJ hH hz
  exact ((hv a.1).mul ((hv a.2.1).mul
    ((hv a.2.2.1).mul (first_cost hH hz a.2.2.2)))).mono (by ring_nf;exact le_rfl)

theorem savings (hP : Probes.Plan l η k B C₀ T J) {δ : ℝ} (hδ : 0 ≤ δ)
    (hδB : B*δ ≤ 1/100) :
    (((B:ℝ)-1/4)*T+3*J)*(1+δ) ≤ ((B*(T-3*J):ℕ):ℝ) - (T:ℝ)/5 := by
  have h := hP.hT
  unfold budget at h
  have ht : (((B:ℝ)+1)*J) ≤ (T:ℝ)/400 := by
    linarith only [h,mul_nonneg (Nat.cast_nonneg (α:=ℝ) C₀) (Nat.cast_nonneg (α:=ℝ) J)]
  have hj : (J:ℝ) ≤ (T:ℝ)/400 :=
    (le_mul_of_one_le_left (by positivity) (by simp : 1 ≤ (B:ℝ)+1)).trans ht
  have hd : (((B:ℝ)-1/4)*T+3*J)*δ ≤ T/100 := by
    calc
      _ ≤ B*T*δ := mul_le_mul_of_nonneg_right (by linarith) hδ
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hδB (Nat.cast_nonneg (α:=ℝ) T)]
  have hj' : 3*J ≤ T := by
    exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) T] : 3*(J:ℝ) ≤ T)
  rw [Nat.cast_mul,Nat.cast_sub hj',Nat.cast_mul,Nat.cast_ofNat]
  linarith only [hd,ht,Nat.cast_nonneg (α:=ℝ) T]

end Singmaster.Roots
end

end Src231
