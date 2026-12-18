import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer015
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer018

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

private alias outerBase_map_sub := map_sub

section Src179

noncomputable section
namespace Singmaster.Transport.Relay

open Singmaster.Graph
open Singmaster.Roots (Channel)
open OAI.NumberTheory.ABC.Transport OAI.NumberTheory.ABC.Witt
open scoped Classical

variable {R S K : Type} [CommRing R] [CommRing S] [Field K]
  {m E : Fin 4 → ℕ} {ν M c₀ p s q : ℕ} [NeZero s] [Fact p.Prime] {a ω ε δ : ℝ}

abbrev Slots (m : Fin 4 → ℕ) (ν M : ℕ) := Array.Box m M × Grid m ν

def half (m : Fin 4 → ℕ) (ν M : ℕ) (A : Fin 4 → Axis.Op R) : Matrix (Slots m ν M) (Slots m ν M) R :=
  firstBlock (fun _ => Grid.slide m ν A)

def seam (R : Type) [CommRing R] (m : Fin 4 → ℕ) (ν M : ℕ) :
    Matrix (Slots m ν M) (Slots m ν M) R :=
  Matrix.blockDiagonal (fun j => shuffle R (Array.shift (Grid.node j) M))

def mat (m : Fin 4 → ℕ) (ν M : ℕ) (A C : Fin 4 → Axis.Op R) :
    Matrix (Slots m ν M) (Slots m ν M) R :=
  half m ν M C * (seam R m ν M * half m ν M A)

theorem design [IsDomain R] [CharZero K] (f : R →+* K) (hf : Function.Injective f)
    {A C : Fin 4 → Axis.Op R} {T W : Fin 4 → ℝ}
    (h : ∀ i, (A i).Small (m i) ν (T i) (W i))
    (h' : ∀ i, (C i).Small (m i) ν (T i) (W i)) :
    Design (mat m ν M A C) (2*∑ i, (W i + 6*m i*ν*(T i+1))) := by
  have hfwd := Design.first (fun _ : Array.Box m M => Grid.slide_design f hf h)
  have hbwd := Design.first (fun _ : Array.Box m M => Grid.slide_design f hf h')
  have hs : Design (seam R m ν M) 0 :=
    Design.block (fun j => shuffle_design _)
  simpa only [add_zero,two_mul,half,mat] using (hfwd.trans hs).trans hbwd

theorem models (f : R →+* S) {A C A' C' : Fin 4 → Axis.Op R}
    (h : ∀ i, Models f ((A i).mat (m i) ν) ((A' i).mat (m i) ν))
    (h' : ∀ i, Models f ((C i).mat (m i) ν) ((C' i).mat (m i) ν)) :
    Models f (mat m ν M A C) (mat m ν M A' C') :=
  ((Grid.slide_models h).first_copies.trans
    (Models.exact' (A:=seam R m ν M) (C:=seam R m ν M) rfl)).trans
      (Grid.slide_models h').first_copies

abbrev Wp (p s : ℕ) [Fact p.Prime] := W p s (ZMod p)
abbrev GG (p s : ℕ) [NeZero s] [Fact p.Prime] := G (Fin 4) s (Wp p s)

def packets (q c₀ : ℕ) (a : ℝ) (g : GG p s) (H : Channel)
    (z : Fin 4 → Wp p s) (j : Slots m ν M) :=
  Grid.packets q a g (MvPolynomial.map (Int.castRingHom _) (Array.poly c₀ H j.1)) z j.2

theorem half_sends (f : R →+* ZMod p) (h : ∀ i, Fit (Fin 4) s (E i) q (m i) ν a ω)
    (hp : ∀ i, m i ≤ p) (hq : W₀ (Fin 4) s ≤ q)
    (g : GG p s) (H : Channel) (hD : ∀ i r, (H.R i).degreeOf r ≤ E (axis i r))
    {x y : Fin 4 → Wp p s} {A : Fin 4 → Axis.Op R}
    (hz : ∀ i, f (A i).num = f (A i).den * W.base (y i - x i))
    (hb : ∀ i, (A i).width ≤ ε * ν) :
    Sends f (packets q c₀ a g H x) (packets q c₀ a g H y) (half m ν M A)
      (Grid.rate (Fin 4) s a ω ε) := by
  apply Sends.first
  intro t
  exact Grid.slide_sends f h hp hq g _ (Array.degree_map_form _ _ _ hD t)
    (x:=x) (y:=y) (A:=A) hz hb

theorem seam_sends (f : R →+* ZMod p) (hδ : 3 ≤ δ*(M+1))
    (g : GG p s) {H : Channel} {z : Fin 4 → Wp p s} {c : Wp p s}
    (h : Array.MappedSeam s c₀ m M H z c) :
    Sends f (packets q c₀ a g H z) (packets q c₀ a (g*tau (c₀*c)) H z)
      (seam R m ν M) δ := by
  apply Sends.block
  intro j
  apply shuffle_sends f _ (fun i => i ∈ Array.bad (Grid.node j) M)
  · intro i hi
    apply congrArg (sectionAt q a)
    change g * graph s _ (Array.node (Grid.node j) + z) =
      (g * tau (c₀*c)) * graph s _ (Array.node (Grid.node j) + z)
    rw [h i (Grid.node j) hi, mul_assoc, (tau_commute (c₀*c) _).eq]
  · simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using
      Array.bad_real_bound hδ (Grid.node j)

def masks (s c₀ : ℕ) [NeZero s] (H : Channel) (j : Slots m ν M) : G (Fin 4) s ℤ :=
  Array.mask s c₀ H j.1 (Grid.node j.2)

def atEnd (q c₀ : ℕ) (a : ℝ) (g : GG p s) (H : Channel) (j : Slots m ν M) :=
  sectionAt q a (g * Graph.map (Int.castRingHom _) (masks s c₀ H j))

theorem packets_zero (g : GG p s) (H : Channel) :
    packets (m:=m) (ν:=ν) (M:=M) q c₀ a g H 0 = atEnd q c₀ a g H := by
  funext j
  have he : Int.castRingHom (Wp p s) ∘ (Array.node (R:=ℤ) (Grid.node j.2)) =
      Grid.atNode 0 j.2 := by
    funext i
    simp [Array.node,Grid.atNode,Grid.node]
  simp only [packets,Grid.packets,atEnd,masks,Array.mask,map_graph,he]

theorem sends (f : R →+* ZMod p) (h : ∀ i, Fit (Fin 4) s (E i) q (m i) ν a ω)
    (hp : ∀ i, m i ≤ p) (hq : W₀ (Fin 4) s ≤ q) (hδ : 3 ≤ δ*(M+1))
    (g : GG p s) {H : Channel} (hD : ∀ i r, (H.R i).degreeOf r ≤ E (axis i r))
    {z : Fin 4 → Wp p s} {c : Wp p s} (hc : Array.MappedSeam s c₀ m M H z c)
    {A C : Fin 4 → Axis.Op R}
    (hz : ∀ i, f (A i).num = f (A i).den * W.base (z i))
    (hz' : ∀ i, f (C i).num = f (C i).den * W.base (-z i))
    (hb : ∀ i, (A i).width ≤ ε * ν) (hb' : ∀ i, (C i).width ≤ ε * ν) :
    Sends f (atEnd q c₀ a g H) (atEnd q c₀ a (g*tau (c₀*c)) H)
      (mat m ν M A C) (2*Grid.rate (Fin 4) s a ω ε + δ) := by
  have h₁ := half_sends (c₀:=c₀) (M:=M) f h hp hq g H hD
    (x:=0) (y:=z) (A:=A) (by simpa only [Pi.zero_apply,sub_zero] using hz) hb
  have h₂ := seam_sends (q:=q) (a:=a) (ν:=ν) f hδ g hc
  have h₃ := half_sends (c₀:=c₀) (M:=M) f h hp hq (g*tau (c₀*c)) H hD
    (x:=z) (y:=0) (A:=C) (by simpa only [Pi.zero_apply,zero_sub] using hz') hb'
  rw [packets_zero] at h₁ h₃
  rw [two_mul,add_right_comm]
  exact (h₁.trans h₂).trans h₃

end Singmaster.Transport.Relay
end

end Src179

section Src180

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open NumberField OAI.NumberTheory.Transcendence.Arith
open Probes (Labels)

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k)
variable {K : Type*} [Field K] [NumberField K]
variable {W : Type*} [CommRing W]

def branch (j : ι) (i : Fin 2) (b : ℕ) (e : ℤ) (inv : Bool) (l : ℕ) :
    ℕ → (ZMod (D.ℓ j ^ b))[X] :=
  if inv then onW (D.a i) (D.ℓ j ^ b) b e l ((D.S i).base 0).D₁
    ((D.S i).aux (D.coprime j) 0 0).D₁
  else onX (D.a i) (D.ℓ j ^ b) e l

def poly (j : ι) (i : Fin 2) (b : ℕ) (e : ℤ) (inv : Bool) (l : ℕ) : ℤ[X] :=
  if l = 0 then 1
  else correct (D.a i) (D.U i) b ((D.S i).sim (D.coprime j)) (D.branch j i b e inv l)

def weight (w : D.Label K) (i : Fin 2) (b : ℕ) (e : ℤ) (inv : Bool) (l : ℕ) : 𝓞 K :=
  ((D.poly w.1 i b e inv l).map (Int.castRingHom (𝓞 K))).eval (D.xi w i)

abbrev coeffX (w : D.Label K) (i : Fin 2) (b : ℕ) (e : ℤ) : ℕ → 𝓞 K :=
  D.weight w i b e false
abbrev coeffW (w : D.Label K) (i : Fin 2) (b : ℕ) (e : ℤ) : ℕ → 𝓞 K :=
  D.weight w i b e true

@[simp] theorem weight_zero (w : D.Label K) (i : Fin 2) (b : ℕ) (e : ℤ) (inv : Bool) :
    D.weight w i b e inv 0 = 1 := by simp [weight,poly]

variable (j : ι) (i : Fin 2) (hs : D.Splits K) (v : FinPlace K)
variable (hv : v.resPrime.val = D.ℓ j) (u : Labels D.U)
variable (b : ℕ) (f : 𝓞 K →+* W) (hf : (v.asIdeal ^ v.e)^b ≤ RingHom.ker f)
variable (e : ℤ)

include hf in
theorem units_at (x : 𝓞 K) (hx : x ∉ v.asIdeal) : IsUnit (f x) := by
  obtain ⟨y,z,hz,he⟩ := Ideal.IsMaximal.exists_inv_pow v.asIdeal hx (v.e*b)
  rw [pow_mul] at hz
  apply IsUnit.of_mul_eq_one_right (f y)
  have h := congrArg f he
  rw [map_add,map_mul,RingHom.mem_ker.mp (hf hz),add_zero,map_one] at h
  exact h

include hf hs hv in
theorem units_true :
    IsUnit (f (D.trueDen u i)) := by
  apply units_at v b f hf
  have h := D.match_unit j i hs v hv u 0 0
  apply residue_nonmem v.asIdeal _ h
  have hle : (v.asIdeal^v.e)^D.r ≤ v.asIdeal :=
    (Ideal.pow_le_self D.hr.ne').trans (Ideal.pow_le_self v.e_pos.ne')
  exact hle (D.match_D j i hs v hv u 0 0)

include hf in
theorem units_aux : IsUnit (f (D.den (D.matchAt j hs v hv u) i)) :=
  units_at v b f hf _ (D.match_unit j i hs v hv u 0 0)

include hv hf in
theorem lift_ring :
    ∃ ψ : ZMod (D.ℓ j ^ b) →+* W, ψ.comp (red (D.ℓ j ^ b)) = f.comp (Int.castRingHom (𝓞 K)) := by
  have hm := prime_power_mem v hv b
  rw [pow_mul] at hm
  have hz := RingHom.mem_ker.mp (hf hm)
  rw [map_natCast] at hz
  exact ⟨ZMod.castHom (ringChar.dvd hz) W,RingHom.ext_int _ _⟩

include hf in
theorem nil_X :
    (f (D.xi (D.matchAt j hs v hv u) i) - f (node (D.a i) (u i).val))^b = 0 := by
  rw [← outerBase_map_sub,←map_pow]
  exact RingHom.mem_ker.mp (hf (Ideal.pow_mem_pow
    (Ideal.pow_le_self D.hr.ne' (D.match_x j i hs v hv u)) b))

include hf in
theorem nil_D :
    (f (D.den (D.matchAt j hs v hv u) i) - f (D.trueDen u i))^b = 0 := by
  rw [← outerBase_map_sub,←map_pow]
  exact RingHom.mem_ker.mp (hf (Ideal.pow_mem_pow
    (Ideal.pow_le_self D.hr.ne' (D.match_D j i hs v hv u 0 0)) b))

include hf in
theorem nil_shift_X :
    ((e:W) * f (node (D.a i) (u i).val) - e * f (D.xi (D.matchAt j hs v hv u) i)) ^ b = 0 := by
  rw [←mul_sub,mul_pow,←neg_sub,neg_pow,D.nil_X j i hs v hv u b f hf,mul_zero,mul_zero]

include hf in
theorem nil_shift_W :
    ((e:W) * Ring.inverse (f (D.trueDen u i)) - e * Ring.inverse (f (D.den (D.matchAt j hs v hv u) i)))^b = 0 := by
  have hu := D.units_true j i hs v hv u b f hf
  have hv' := D.units_aux j i hs v hv u b f hf
  rw [←mul_sub,Ring.inverse_sub_inverse (iff_of_true hu hv'),mul_pow,mul_pow,mul_pow,
    D.nil_D j i hs v hv u b f hf,mul_zero,zero_mul,mul_zero]

private theorem reduce_root (w : D.Label K) :
    (((D.S i).sim (D.coprime w.1)).map (f.comp (Int.castRingHom (𝓞 K)))).eval (f (D.xi w i)) = 0 := by
  rw [← Polynomial.map_map,eval_map_apply,D.eval_zero,map_zero]

include hf in
theorem weight_X (l : ℕ) :
    f (D.coeffX (D.matchAt j hs v hv u) i b e l) =
      ((e:W) * f (node (D.a i) (u i).val) - e * f (D.xi (D.matchAt j hs v hv u) i)) ^ l := by
  by_cases hl : l = 0
  · simp only [hl,coeffX,weight_zero,map_one,pow_zero]
  obtain ⟨ψ,hψ⟩ := D.lift_ring j v hv b f hf
  let : Fact (D.ℓ j).Prime := ⟨D.hp j⟩
  have hcast (z : ℤ) : ψ (red (D.ℓ j ^ b) z) = f z := DFunLike.congr_fun hψ z
  have hroot := D.reduce_root i f (D.matchAt j hs v hv u)
  rw [← hψ] at hroot
  have hnil := D.nil_X j i hs v hv u b f hf
  rw [← hcast] at hnil
  have he := correct_X ψ ((D.S i).good_power (D.hp j) (D.hbad j i) b) (u i).isLt hroot hnil e l
  rw [hψ,←Polynomial.map_map,eval_map_apply,hcast,hcast,map_intCast f e,mul_sub] at he
  rw [coeffX,weight,poly,ite_eq_right hl,branch]
  exact he

include hf in
theorem weight_W (l : ℕ) :
    f (D.coeffW (D.matchAt j hs v hv u) i b e l) =
      ((e:W) * Ring.inverse (f (D.trueDen u i)) - e * Ring.inverse (f (D.den (D.matchAt j hs v hv u) i)))^l := by
  by_cases hl : l = 0
  · simp only [hl,coeffW,weight_zero,map_one,pow_zero]
  obtain ⟨ψ,hψ⟩ := D.lift_ring j v hv b f hf
  let : Fact (D.ℓ j).Prime := ⟨D.hp j⟩
  have hcast (z : ℤ) : ψ (red (D.ℓ j ^ b) z) = f z := DFunLike.congr_fun hψ z
  have hroot := D.reduce_root i f (D.matchAt j hs v hv u)
  rw [← hψ] at hroot
  have hnil := D.nil_X j i hs v hv u b f hf
  rw [← hcast] at hnil
  have he := (D.S i).all_matches_W (D.coprime j) D.hr (D.hbad j i) (u i).isLt
    ψ hroot hnil e l 0 0
  rw [hψ,←Polynomial.map_map,eval_map_apply,hcast,hcast,map_intCast f e,
    ←Polynomial.map_map,eval_map_apply,mul_sub] at he
  rw [coeffW,weight,poly,ite_eq_right hl,branch]
  exact he

theorem degree_poly (inv : Bool) (l : ℕ) :
    (D.poly j i b e inv l).natDegree < 3*D.U i := by
  unfold poly
  split
  · rw [natDegree_one]; exact Nat.mul_pos (by decide) (D.hU i)
  by_cases hb : b = 0
  · subst b
    have h : Subsingleton (ZMod (D.ℓ j ^ 0)) := by rw [pow_zero]; infer_instance
    have h₀ (P : (ZMod (D.ℓ j ^ 0))[X]) : P = 0 := Subsingleton.elim _ _
    rw [correct]
    apply (degree_smallLift _).trans_lt
    rw [h₀ (_ %ₘ _),natDegree_zero]
    exact Nat.mul_pos (by decide) (D.hU i)
  have h : 1 < D.ℓ j ^ b := one_lt_pow₀ (D.hp j).one_lt hb
  let : Fact (1 < D.ℓ j ^ b) := ⟨h⟩
  have hd := (D.S i).degree_sim (D.coprime j) (D.hU i)
  exact (correct_degree _ _ _ ((D.S i).monic_sim (D.coprime j) (D.hU i))
    (by rw [hd]; exact Nat.mul_pos (by decide) (D.hU i)) _).trans_eq hd

theorem ul1_poly (inv : Bool) (l : ℕ) :
    ul1 (D.poly j i b e inv l) ≤ (3:ℝ) * D.U i * (D.ℓ j:ℝ)^b := by
  rw [← Nat.cast_ofNat (R:=ℝ) (n:=3),← Nat.cast_mul]
  apply ul1_le_of_coeff (D.degree_poly j i b e inv l)
  intro q _
  unfold poly
  split
  · apply (coeff_le_ul1 _ _).trans
    rw [ul1_one]
    exact one_le_pow₀ (by exact_mod_cast (D.hp j).one_lt.le)
  let : NeZero (D.ℓ j ^ b) := ⟨pow_ne_zero _ (D.hp j).ne_zero⟩
  have h := correct_bounds (D.a i) (D.U i) b ((D.S i).sim (D.coprime j))
    (D.branch j i b e inv l) q
  rw [abs_of_nonneg (by exact_mod_cast h.1)]
  exact_mod_cast h.2.le

theorem weight_bound (w : D.Label K) (inv : Bool) (l : ℕ) (σ : 𝓞 K →+* ℂ) :
    ‖σ (D.weight w i b e inv l)‖ ≤
      3 * (D.U i:ℝ) * (D.ℓ w.1:ℝ)^b * (1 + ‖σ (D.xi w i)‖) ^ (3*D.U i) := by
  rw [weight,←eval_map_apply,Polynomial.map_map,
    RingHom.ext_int (σ.comp (Int.castRingHom (𝓞 K))) (Int.castRingHom ℂ)]
  apply (norm_eval_le _ (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left zero_le_one) (D.degree_poly _ _ _ _ _ _).le).trans
  exact mul_le_mul_of_nonneg_right (D.ul1_poly _ _ _ _ _ _) (by positivity)

end Plan

end Singmaster.Roots
end

end Src180

section Src181

noncomputable section
namespace Singmaster.Graph
open scoped Classical OAI.NumberTheory.Transcendence.MvPolynomialNorm
open MvPolynomial
namespace Array
open Singmaster.Roots (Channel)

variable {m : Fin 4 → ℕ} {M s c₀ D : ℕ} {L H : ℝ}

structure Size (m : Fin 4 → ℕ) (M c₀ : ℕ) (L : ℝ) : Prop where
  three : 3 ≤ L
  c : (c₀:ℝ) ≤ L
  box : (M:ℝ) ≤ L
  slots : ∀ r, 2*(m r:ℝ)+1 ≤ L

theorem Size.one (h : Size m M c₀ L) : 1 ≤ L := by linarith [h.three]

theorem norm_abs (z : ℤ) : (z.natAbs:ℝ) = ‖z‖ := by
  rw [Int.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

theorem total_axis (P : MvPolynomial (Fin 2) ℤ) :
    P.totalDegree ≤ degreeOf 0 P + degreeOf 1 P := by
  apply Finset.sup_le_iff.mpr
  intro n hn
  change n.degree ≤ _
  rw [Finsupp.degree_eq_sum,Fin.sum_univ_two]
  exact Nat.add_le_add (monomial_le_degreeOf _ hn) (monomial_le_degreeOf _ hn)

theorem Size.mag (h : Size m M c₀ L) (r : Fin 4) (j : Fin (m r)) : (j.val:ℝ) ≤ L := by
  have hj : (j.val:ℝ) < m r := by exact_mod_cast j.isLt
  linarith [h.slots r, Nat.cast_nonneg (α:=ℝ) (m r)]

theorem Size.bump_le (h : Size m M c₀ L) (i : Fin 2) (P : MvPolynomial (Fin 2) ℤ)
    (hd : degreeOf 0 P + degreeOf 1 P ≤ D) (hp : ‖P‖ ≤ H)
    (j : Node m) (b : Pair m i) :
    ‖translate (node j) (bump i P b)‖ ≤ H * L^D := by
  rw [bump,translate_rename,translate_translate]
  apply (norm_rename_le _ _).trans
  let v : Fin 2 → ℤ := ((node j : Fin 4 → ℤ) ∘ axis i) + (- (foot b : Fin 2 → ℤ))
  have hx (r : Fin 2) : ‖(C (v r) + X r : MvPolynomial (Fin 2) ℤ)‖ ≤ L := by
    refine (norm_add_le _ _).trans ?_
    dsimp only [v]
    rw [norm_C,norm_X,Pi.add_apply,Pi.neg_apply,Function.comp_apply]
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    rw [norm_neg,node,foot,Int.norm_natCast,Int.norm_natCast]
    have h₁ : ((j (axis i r)).val:ℝ) < m (axis i r) := by exact_mod_cast (j (axis i r)).isLt
    have h₂ : ((b r).val:ℝ) < m (axis i r) := by exact_mod_cast (b r).isLt
    linarith [h.slots (axis i r)]
  refine (norm_bind₁_le_pow (x:=fun r => C (v r) + X r) h.one hx P).trans ?_
  exact mul_le_mul hp (pow_le_pow_right₀ h.one ((total_axis _).trans hd))
    (by have := h.one; positivity) ((norm_nonneg _).trans hp)

theorem Size.terms (h : Size m M c₀ L) {P : MvPolynomial (Fin 2) ℤ}
    (hd : degreeOf 0 P + degreeOf 1 P ≤ D) (hp : ‖P‖ ≤ H)
    (a : Box m M) (j : Node m) (i : Fin 2) :
    ‖∑ b : Pair m i, C ((a (some ⟨i,b⟩)).val:ℤ) * translate (node j) (bump i P b)‖ ≤
      L^2 * (L*(H*L^D)) := by
  have := h.one
  have hH := (norm_nonneg _).trans hp
  have hc : (Fintype.card (Pair m i):ℝ) ≤ L^2 := by
    rw [pair_card,Nat.cast_mul,pow_two]
    gcongr
    · linarith [h.slots (axis i 0),Nat.cast_nonneg (α:=ℝ) (m (axis i 0))]
    · linarith [h.slots (axis i 1),Nat.cast_nonneg (α:=ℝ) (m (axis i 1))]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (L*(H*L^D)) ?_).trans ?_)
  · intro b _
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ (h.bump_le i P hd hp j b)
      (norm_nonneg _) (by positivity))
    rw [norm_C,Int.norm_natCast]
    exact le_trans (by exact_mod_cast Nat.le_of_lt_succ (a (some ⟨i,b⟩)).isLt) h.box
  · rw [nsmul_eq_mul,Finset.card_univ]
    exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem Size.translate_bound (h : Size m M c₀ L) {E : Channel}
    (hd : ∀ i, degreeOf 0 (E.R i) + degreeOf 1 (E.R i) ≤ D)
    (hp : ∀ i, ‖E.R i‖ ≤ H) (he : ‖E.d0‖ ≤ H)
    (a : Box m M) (j : Node m) :
    ‖translate (node j) (poly c₀ E a)‖ ≤ H * L^(D+5) := by
  have hL := h.one
  have hH := (norm_nonneg _).trans he
  have h₀ : ‖(C ((a none).val * E.d0) : MvPolynomial (Fin 4) ℤ)‖ ≤ L * H := by
    rw [norm_C]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ he (norm_nonneg _) (by positivity))
    rw [Int.norm_natCast]
    exact le_trans (by exact_mod_cast Nat.le_of_lt_succ (a none).isLt) h.box
  rw [map_mul] at h₀
  have h₁ : L*H ≤ L^2 * (L*(H*L^D)) := by
    calc
      _ = 1 * (L*(H*1)) := by ring
      _ ≤ _ := by gcongr <;> exact one_le_pow₀ hL
  simp only [poly,form,map_mul,map_add,map_sum,translate_C]
  refine (norm_mul_le _ _).trans ?_
  rw [norm_C,Int.norm_natCast,Fin.sum_univ_two]
  refine (mul_le_mul h.c (le_trans (norm_add_le _ _)
    (add_le_add (h₀.trans h₁) ((norm_add_le _ _).trans
      (add_le_add (h.terms (hd 0) (hp 0) a j 0) (h.terms (hd 1) (hp 1) a j 1)))))
      (norm_nonneg _) (by positivity)).trans ?_
  calc
    _ = 3 * (H * L^(D+4)) := by rw [pow_add]; ring
    _ ≤ L * (H * L^(D+4)) := mul_le_mul_of_nonneg_right h.three (by positivity)
    _ = _ := by rw [show D+5 = D+4+1 from rfl,pow_succ];ring

theorem Size.entry_bound (h : Size m M c₀ L) [NeZero s] {E : Channel}
    (hd : ∀ i, degreeOf 0 (E.R i) + degreeOf 1 (E.R i) ≤ D)
    (hp : ∀ i, ‖E.R i‖ ≤ H) (he : ‖E.d0‖ ≤ H) (hH : 1 ≤ H)
    (a : Box m M) (j : Node m) (r : Root (Fin 4) s) :
    ((entry (mask s c₀ E a j) r).natAbs:ℝ) ≤ H * L^(D+5) := by
  have := h.one
  rcases r with i|u
  · change (((((j i).val:ℤ)).natAbs):ℝ) ≤ _
    rw [Int.natAbs_natCast]
    exact (h.mag _ _).trans ((le_self_pow₀ h.one (by omega : D+5 ≠ 0)).trans
      (le_mul_of_one_le_left (by positivity) hH))
  · have hu := u.le.trans_lt (Nat.sub_one_lt (NeZero.ne s))
    change (coeff u.val (trunc s (translate (node j) (poly c₀ E a)))).natAbs.cast ≤ _
    rw [coeff_trunc,ite_eq_left hu,norm_abs]
    exact (norm_coeff_le _ _).trans (h.translate_bound hd hp he a j)

theorem Size.entry_nat (h : Size m M c₀ L) [NeZero s] {E : Channel}
    (hd : ∀ i, degreeOf 0 (E.R i) + degreeOf 1 (E.R i) ≤ D)
    (hp : ∀ i, ‖E.R i‖ ≤ H) (he : ‖E.d0‖ ≤ H) (hH : 1 ≤ H)
    {T : ℕ} (hT : H*L^(D+5) ≤ T)
    (a : Box m M) (j : Node m) (r : Root (Fin 4) s) :
    (entry (mask s c₀ E a j) r).natAbs ≤ T := by
  exact_mod_cast (h.entry_bound hd hp he hH a j r).trans hT

theorem Size.entry_exp {X Y : ℝ} (h : Size m M c₀ (Real.exp X)) [NeZero s] {E : Channel}
    (hd : ∀ i, degreeOf 0 (E.R i) + degreeOf 1 (E.R i) ≤ D)
    (hp : ∀ i, ‖E.R i‖ ≤ Real.exp Y) (he : ‖E.d0‖ ≤ Real.exp Y) (hY : 0 ≤ Y)
    (a : Box m M) (j : Node m) (r : Root (Fin 4) s) :
    ((entry (mask s c₀ E a j) r).natAbs:ℝ) ≤ Real.exp (Y + ((D:ℝ)+5)*X) := by
  refine (h.entry_bound hd hp he (Real.one_le_exp_iff.mpr hY) a j r).trans_eq ?_
  rw [← Real.exp_nat_mul,Real.exp_add]
  push_cast
  rfl

end Array
end Singmaster.Graph
end

end Src181

section Src182

noncomputable section
namespace Singmaster.Journey
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith
open Singmaster.Graph Singmaster.Transport
open Singmaster.Roots (Plan)
open Singmaster.Probes (Labels)

variable {ι K S : Type} [Field K] [NumberField K] [CommRing S] {k : ℕ}
  (D : Plan ι k) {m : Fin 4 → ℕ} {ν M b : ℕ}

def pick {α : Type} (x y : Fin 2 → α) (t : Fin 4) : α :=
  ![x (axisInv t).1, y (axisInv t).1] (axisInv t).2

@[simp] theorem pick_first {α : Type} (x y : Fin 2 → α) (i : Fin 2) :
    pick x y (axis i 0) = x i := by simp [pick]

@[simp] theorem pick_second {α : Type} (x y : Fin 2 → α) (i : Fin 2) :
    pick x y (axis i 1) = y i := by simp [pick]

theorem at_all {P : Fin 4 → Prop}
    (h₀ : ∀ i, P (axis i 0)) (h₁ : ∀ i, P (axis i 1)) : ∀ t, P t := by
  intro t
  rw [← axis_axisInv t]
  have h : (axisInv t).2 = 0 ∨ (axisInv t).2 = 1 := by omega
  rcases h with ht|ht
  · rw [ht]; exact h₀ _
  · rw [ht]; exact h₁ _

def trueX (D : Plan ι k) (u : Labels D.U) (i : Fin 2) : ℤ :=
  Roots.node (D.a i) (u i).val

def baseOp (K : Type) [Field K] (u : Labels D.U) (e : ℤ) : Fin 4 → Axis.Op (𝓞 K) :=
  pick (fun i => Axis.Op.plain ((e:𝓞 K) * trueX D u i) 1)
    (fun i => Axis.Op.plain (e:𝓞 K) (D.trueDen u i))

def auxOp (w : D.Label K) (b : ℕ) (e : ℤ) : Fin 4 → Axis.Op (𝓞 K) :=
  pick (fun i => ⟨(e:𝓞 K)*D.xi w i,1,b,D.coeffX w i b e⟩)
    (fun i => ⟨(e:𝓞 K),D.den w i,b,D.coeffW w i b e⟩)

def base (K : Type) [Field K] (m : Fin 4 → ℕ) (ν M : ℕ) (u : Labels D.U) :=
  Relay.mat m ν M (baseOp D K u 1) (baseOp D K u (-1))

def aux (m : Fin 4 → ℕ) (ν M b : ℕ) (w : D.Label K) :=
  Relay.mat m ν M (auxOp D w b 1) (auxOp D w b (-1))

variable (j : ι) (hs : D.Splits K) (v : FinPlace K) (hv : v.resPrime.val = D.ℓ j)
  (u : Labels D.U) (f : 𝓞 K →+* S) (hf : (v.asIdeal^v.e)^b ≤ RingHom.ker f)

include hf in
theorem model_axis (e : ℤ) :
    ∀ t : Fin 4, Models f ((auxOp D (D.matchAt j hs v hv u) b e t).mat (m t) ν)
      ((baseOp D K u e t).mat (m t) ν) := by
  apply at_all
  · intro i
    rw [auxOp,baseOp,pick_first,pick_first]
    apply Axis.Op.simulate f (u:=(e:S)*f (D.xi (D.matchAt j hs v hv u) i)) (v:=(e:S)*f (trueX D u i))
    · simp
    · simp
    · simp
    · simp
    · exact D.nil_shift_X j i hs v hv u b f hf e
    · exact fun l _ => D.weight_X j i hs v hv u b f hf e l
  · intro i
    have h₁ := D.units_true j i hs v hv u b f hf
    have h₂ := D.units_aux j i hs v hv u b f hf
    rw [auxOp,baseOp,pick_second,pick_second]
    apply Axis.Op.simulate f (u:=(e:S)*Ring.inverse (f (D.den (D.matchAt j hs v hv u) i)))
      (v:=(e:S)*Ring.inverse (f (D.trueDen u i)))
    · rw [map_intCast,mul_left_comm,Ring.mul_inverse_cancel _ h₂,mul_one]
    · rw [map_intCast,mul_left_comm,Ring.mul_inverse_cancel _ h₁,mul_one]
    · exact h₁
    · exact h₂
    · exact D.nil_shift_W j i hs v hv u b f hf e
    · exact fun l _ => D.weight_W j i hs v hv u b f hf e l

include hf in
theorem model : Models f (aux D m ν M b (D.matchAt j hs v hv u)) (base D K m ν M u) :=
  Relay.models f (model_axis D j hs v hv u f hf 1) (model_axis D j hs v hv u f hf (-1))

end Singmaster.Journey
end

end Src182

section Src183

noncomputable section
namespace Singmaster.Journey
open scoped Classical
open NumberField OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.ABC.Witt
open Singmaster.Graph Singmaster.Transport
open Singmaster.Roots (Plan)
open Singmaster.Probes (Labels)

variable {ι K S : Type} [Field K] [NumberField K] [CommRing S] {k : ℕ}
  (D : Plan ι k) {m : Fin 4 → ℕ} {ν M b : ℕ}

variable (f : 𝓞 K →+* S)
def atShift (p : Probes.Vars k → 𝓞 K) (d : Fin 2 → 𝓞 K) : Fin 4 → S :=
  Graph.Array.join (fun i => f (p (Probes.x i))) (fun i => Ring.inverse (f (d i)))

omit [NumberField K] in
@[simp] theorem atShift_x (p : Probes.Vars k → 𝓞 K) (d : Fin 2 → 𝓞 K) (i : Fin 2) :
    atShift f p d (axis i 0) = f (p (Probes.x i)) := by
  simp [atShift, Graph.Array.join]

omit [NumberField K] in
@[simp] theorem atShift_w (p : Probes.Vars k → 𝓞 K) (d : Fin 2 → 𝓞 K) (i : Fin 2) :
    atShift f p d (axis i 1) = Ring.inverse (f (d i)) := by
  simp [atShift, Graph.Array.join]

def baseDen (K : Type) [Field K] (u : Labels D.U) (i : Fin 2) : 𝓞 K := D.trueDen u i

def Motion (A : ℤ → Fin 4 → Axis.Op (𝓞 K)) (z : Fin 4 → S) (b : ℕ) : Prop :=
  ∀ (e : ℤ) (i : Fin 4), f (A e i).num = f (A e i).den * ((e:S)*z i) ∧ (A e i).width = b

omit [NumberField K] in
theorem base_motion (u : Labels D.U) (hd : ∀ i, IsUnit (f (baseDen D K u i))) :
    Motion f (baseOp D K u) (atShift f ((Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d) u) (baseDen D K u)) 1 := by
  intro e
  apply at_all
  · intro i
    rw [atShift_x,baseOp,pick_first]
    simp [Axis.Op.plain,Probes.truePoint,trueX,Roots.node]
  · intro i
    rw [atShift_w,baseOp,pick_second]
    constructor
    · simp only [Axis.Op.plain,map_intCast]
      have h := Ring.mul_inverse_cancel _ (hd i)
      unfold baseDen at *
      simp only [map_intCast] at h ⊢
      rw [mul_left_comm,h,mul_one]
    · rfl

theorem aux_motion (w : D.Label K) (b : ℕ) (hd : ∀ i, IsUnit (f (D.den w i))) :
    Motion f (auxOp D w b) (atShift f (D.point w) (D.den w)) b := by
  intro e
  apply at_all
  · intro i
    rw [atShift_x,auxOp,pick_first]
    simp [Plan.point]
  · intro i
    rw [atShift_w,auxOp,pick_second]
    constructor
    · simp only [map_intCast]
      rw [mul_left_comm,Ring.mul_inverse_cancel _ (hd i),mul_one]
    · rfl

variable {p s q c₀ : ℕ} [Fact p.Prime] [NeZero s] {E : Fin 4 → ℕ} {a ω ε δ : ℝ}

structure Drive (s q : ℕ) (E m : Fin 4 → ℕ) (ν M : ℕ) (a ω ε δ : ℝ) : Prop where
  fit : ∀ i, Fit (Fin 4) s (E i) q (m i) ν a ω
  many : W₀ (Fin 4) s ≤ q
  bad : 3 ≤ δ*(M+1)
  width : 1 ≤ ε*ν

def bound (s : ℕ) (a ω ε δ : ℝ) := 2*Grid.rate (Fin 4) s a ω ε + δ

omit [NumberField K] in
theorem Drive.sends (h : Drive s q E m ν M a ω ε δ) (hp : ∀ i, m i ≤ p)
    (F : 𝓞 K →+* Relay.Wp p s) (g : Relay.GG p s) {H : Roots.Channel}
    (hD : ∀ i r, (H.R i).degreeOf r ≤ E (axis i r))
    {z : Fin 4 → Relay.Wp p s} {c : Relay.Wp p s} (hc : Graph.Array.MappedSeam s c₀ m M H z c)
    {A : ℤ → Fin 4 → Axis.Op (𝓞 K)} (hz : Motion F A z b) (hb : b ≤ ε * ν) :
    Sends (W.base.comp F) (Relay.atEnd q c₀ a g H)
      (Relay.atEnd q c₀ a (g*tau (c₀*c)) H)
      (Relay.mat m ν M (A 1) (A (-1))) (bound s a ω ε δ) := by
  apply Relay.sends _ h.fit hp h.many h.bad g hD hc
  · intro i
    simpa only [RingHom.comp_apply,Int.cast_one,one_mul,map_mul] using
      congrArg W.base (hz 1 i).1
  · intro i
    simpa only [RingHom.comp_apply,Int.cast_neg,Int.cast_one,neg_one_mul,map_mul] using
      congrArg W.base (hz (-1) i).1
  · intro i
    rw [(hz 1 i).2]
    exact hb
  · intro i
    rw [(hz (-1) i).2]
    exact hb

def shift (c₀ : ℕ) (A : Probes.Vars k → ℤ) (F : 𝓞 K →+* S) (z : Probes.Vars k → 𝓞 K) :=
  (c₀:S)*((D.c:S)*∑ i, (A i:S)*F (z i))

variable (A : Probes.Vars k → ℤ) (h : Drive s q E m ν M a ω ε δ) (hp : ∀ i, m i ≤ p)
  (F : 𝓞 K →+* Relay.Wp p s) (g : Relay.GG p s)

omit [NumberField K] in
include h hp in
theorem base_sends (u : Labels D.U)
    (hD : ∀ i r, ((D.baseChannel A s).R i).degreeOf r ≤ E (axis i r))
    (hd : ∀ i, IsUnit (F (baseDen D K u i))) :
    Sends (W.base.comp F) (Relay.atEnd q c₀ a g (D.baseChannel A s))
      (Relay.atEnd q c₀ a (g*tau (shift D c₀ A F ((Probes.truePoint (𝓞 K) D.a D.l D.U D.θ D.d) u))) (D.baseChannel A s))
      (base D K m ν M u) (bound s a ω ε δ) := by
  exact h.sends hp F g hD
    (Graph.Array.base_seam D A F (fun i => Ring.inverse (F (baseDen D K u i))) u
      (fun i => Ring.mul_inverse_cancel _ (hd i))) (base_motion D F u hd)
    (by simpa using h.width)

include h hp in
theorem aux_sends (w : D.Label K)
    (hD : ∀ i r, ((D.auxChannel w.1 A s).R i).degreeOf r ≤ E (axis i r))
    (hd : ∀ i, IsUnit (F (D.den w i))) (hb : b ≤ ε * ν) :
    Sends (W.base.comp F) (Relay.atEnd q c₀ a g (D.auxChannel w.1 A s))
      (Relay.atEnd q c₀ a (g*tau (shift D c₀ A F (D.point w))) (D.auxChannel w.1 A s))
      (aux D m ν M b w) (bound s a ω ε δ) := by
  exact h.sends hp F g hD
    (Graph.Array.aux_seam D A F (fun i => Ring.inverse (F (D.den w i))) w
      (fun i => Ring.mul_inverse_cancel _ (hd i))) (aux_motion D F w b hd) hb

end Singmaster.Journey
end

end Src183

section Src184

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {B : ℝ} {n m U s : ℕ} {p q : ℤ[X]}

def UL (B : ℝ) (n : ℕ) (p : ℤ[X]) : Prop := ul1 p ≤ B^n

theorem add_bound {x y : ℝ} (hb : 2 ≤ B) (hx : x ≤ B^n) (hy : y ≤ B^n) :
    x + y ≤ B^(n+1) := by
  rw [pow_succ']
  exact (add_le_add hx hy).trans (by rw [← two_mul]; gcongr)

theorem UL.raise (hp : UL B n p) (hb : 1 ≤ B) (hn : n ≤ m) : UL B m p :=
  le_trans hp (pow_le_pow_right₀ hb hn)

theorem UL.mul (hp : UL B n p) (hq : UL B m q) : UL B (n+m) (p*q) := by
  unfold UL
  rw [pow_add]
  exact (ul1_mul_le _ _).trans (mul_le_mul hp hq (ul1_nonneg _) ((ul1_nonneg _).trans hp))

theorem UL.add (hp : UL B n p) (hq : UL B n q) (hb : 2 ≤ B) : UL B (n+1) (p+q) :=
  (ul1_add_le _ _).trans (add_bound hb hp hq)

theorem UL.sub (hp : UL B n p) (hq : UL B n q) (hb : 2 ≤ B) : UL B (n+1) (p-q) :=
  (ul1_sub_le _ _).trans (add_bound hb hp hq)

theorem UL.deriv (hp : UL B n p) (h : (p.natDegree:ℝ) + 1 ≤ B) :
    UL B (n+2) (derivative p) := by
  have hb : 0 ≤ B := (by positivity : 0 ≤ (p.natDegree:ℝ)+1).trans h
  have hd : (derivative p).natDegree < p.natDegree+1 := by
    have := natDegree_derivative_le p; omega
  have hcoeff (j : ℕ) (hj : j < p.natDegree+1) :
      |((derivative p).coeff j:ℝ)| ≤ B^n * B := by
    rw [coeff_derivative,Int.cast_mul,abs_mul,Int.cast_add,Int.cast_one,Int.cast_natCast,
      abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)+1)]
    exact mul_le_mul ((coeff_le_ul1 _ _).trans hp)
      ((by exact_mod_cast (show j+1 ≤ p.natDegree+1 by omega) : (j:ℝ)+1 ≤ p.natDegree+1).trans h)
      (by positivity) (by positivity)
  apply (ul1_le_of_coeff hd hcoeff).trans
  rw [Nat.cast_succ,pow_succ',pow_succ]
  exact mul_le_mul_of_nonneg_right h (by positivity)

theorem UL.given (hp : ul1 p ≤ B) : UL B 1 p := by rwa [UL,pow_one]

theorem UL.ofSmallLift {M : ℕ} [NeZero M] {f : (ZMod M)[X]}
    (hm : (M:ℝ) ≤ B) (hd : ((smallLift f).natDegree:ℝ)+1 ≤ B) :
    UL B 2 (smallLift f) := by
  have h (j : ℕ) (_ : j < (smallLift f).natDegree+1) :
      |((smallLift f).coeff j:ℝ)| ≤ (M:ℝ) := by
    rw [abs_of_nonneg (by exact_mod_cast (smallLift_bounds f j).1)]
    exact_mod_cast (smallLift_bounds f j).2.le
  apply (ul1_le_of_coeff (Nat.lt_succ_self _) h).trans
  rw [Nat.cast_succ,sq]
  exact mul_le_mul hd hm (by positivity) ((Nat.cast_nonneg _).trans hm)

theorem Newton.Scale.hdeg (h : Newton.Scale s U B) {d : ℕ} (hd : d ≤ 8*U) :
    (d:ℝ)+1 ≤ B := by
  apply le_trans _ h.len
  exact_mod_cast Nat.add_le_add_right hd 1

theorem Newton.Scale.pow (h : Newton.Scale s U B) (hn : 1 ≤ n) :
    Newton.Scale s U (B^n) := by
  have hh := le_self_pow₀ h.one (by omega : n ≠ 0)
  exact ⟨h.two.trans hh,h.len.trans hh,h.cut.trans hh⟩

structure Body (U : ℕ) (B : ℝ) (D : Chart) : Prop where
  df : D.F.natDegree ≤ 3*U
  dv : D.V.natDegree ≤ 2*U
  dj : D.J.natDegree ≤ 5*U
  f : UL B 7 D.F
  v : UL B 6 D.V
  j : UL B 11 D.J

namespace Body
variable {D : Chart} (h : Body U B D)
include h

theorem deg : D.A.natDegree ≤ 5*U ∧ D.Q.natDegree ≤ 8*U :=
  D.degrees h.df h.dv h.dj

theorem size_A : UL B 13 D.A := h.v.mul h.f

theorem size_Q (hb : Newton.Scale s U B) : UL B 20 D.Q :=
  h.j.mul (h.f.deriv (hb.hdeg (h.df.trans (by omega))))

theorem size_D (hb : Newton.Scale s U B) : UL B 15 D.D₁ :=
  h.size_A.deriv (hb.hdeg (h.deg.1.trans (by omega)))

theorem flat_bounds (hb : Newton.Scale s U B) :
    MvPolynomial.degreeOf 0 (D.flat s) ≤ Newton.cost s * U ∧
    MvPolynomial.degreeOf 1 (D.flat s) ≤ Newton.cost s ∧
    ‖D.flat s‖ ≤ B^(20 * Newton.cost s) := by
  rw [pow_mul]
  exact D.flat_growth (hb.pow (by decide : 1 ≤ 20)) (h.deg.1.trans (by omega)) h.deg.2
    (h.size_A.raise hb.one (by decide)) (h.size_Q hb)

theorem flat_log (hb : Newton.Scale s U B) :
    Real.log (2 + ‖D.flat s‖) ≤ (Newton.cost s + (2:ℝ))*(20 * Real.log B) := by
  have he := D.flat_log (hb.pow (by decide : 1 ≤ 20)) (h.deg.1.trans (by omega)) h.deg.2
    (h.size_A.raise hb.one (by decide)) (h.size_Q hb)
  rwa [Real.log_pow,Nat.cast_ofNat] at he

theorem den_eval (hb : Newton.Scale s U B) (x : ℂ)
    (hx : (1+‖x‖)^(3*U) ≤ B) :
    ‖(D.D₁.map (Int.castRingHom ℂ)).eval x‖ ≤ B^17 := by
  have hdeg : D.D₁.natDegree ≤ 3*U*2 := by
    have := h.deg.1
    unfold Chart.D₁
    have := natDegree_derivative_le D.A
    omega
  apply (norm_eval_le _ (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left zero_le_one) hdeg).trans
  rw [pow_mul,show (17:ℕ) = 15+2 by decide,pow_add]
  exact mul_le_mul (h.size_D hb) (pow_le_pow_left₀ (by positivity) hx _)
    (by positivity) ((ul1_nonneg _).trans (h.size_D hb))

end Body

theorem omit_bound (a U u : ℕ) :
    ul1 (omitNode a U u) ≤ (1+(a:ℝ)+U)^U := by
  unfold omitNode
  apply (ul1_prod_le _ _).trans
  have ha : ∀ j ∈ (range U).erase u, ul1 (X - C (node a j)) ≤ 1+(a:ℝ)+U := by
    intro j hj
    apply (ul1_sub_le _ _).trans
    rw [ul1_X,ul1_C,add_assoc]
    exact add_le_add_right (node_bound a (mem_range.mp (mem_erase.mp hj).2)) _
  apply (prod_le_prod₀ (fun _ _ => ul1_nonneg _) ha).trans
  rw [prod_const]
  apply pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) U])
  exact (card_le_card (erase_subset _ _)).trans_eq (card_range _)

theorem abs_ediv (a b : ℤ) : |((a / b:ℤ):ℝ)| ≤ |(a:ℝ)| := by
  rw [← Int.cast_abs,← Int.cast_abs,← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast Int.natAbs_ediv_le_natAbs a b

theorem interpolate_bound {a : ℕ} {c : ℤ} {f : ℕ → ℤ} (hb : Newton.Scale s U B)
    (hc : |(c:ℝ)| ≤ B) (hf : ∀ u < U, |(f u:ℝ)| ≤ B^2)
    (ha : (1+(a:ℝ)+U)^U ≤ B) : UL B 5 (interpolate a U c f) := by
  apply (ul1_sum_le _ _).trans
  have ht (u : ℕ) (hu : u ∈ range U) :
      ul1 (C (c / (derivative (grid a U)).eval (node a u) * f u) * omitNode a U u) ≤ B^4 := by
    apply (ul1_mul_le _ _).trans
    rw [ul1_C,Int.cast_mul,abs_mul]
    have hle : |((c / (derivative (grid a U)).eval (node a u):ℤ):ℝ)| * |(f u:ℝ)| ≤ B*B^2 :=
      mul_le_mul ((abs_ediv _ _).trans hc) (hf _ (mem_range.mp hu)) (abs_nonneg _) (by linarith [hb.one])
    exact (mul_le_mul hle ((omit_bound _ _ _).trans ha) (ul1_nonneg _)
      (mul_nonneg (by linarith [hb.one]) (sq_nonneg _))).trans_eq (by ring)
  apply (sum_le_card_nsmul (range U) _ _ ht).trans
  rw [card_range,nsmul_eq_mul,pow_succ' B 4]
  exact mul_le_mul_of_nonneg_right (by linarith [hb.len,Nat.cast_nonneg (α:=ℝ) U]) (by positivity)

theorem val_bound {a : ℕ} {e e' : ℤ} {y : ℕ → ℤ} (hb : Newton.Scale s U B)
    (he : |(e:ℝ)| ≤ 1) (he' : |(e':ℝ)| ≤ 1) (hy : ∀ u < U, |(y u:ℝ)| ≤ B)
    (hU : 0 < U) (ha : (1+(a:ℝ)+U)^U ≤ B) :
    ∀ u < U, |(val a e e' y u:ℝ)| ≤ B^2 := by
  intro u hu
  rw [val,Int.cast_add, Int.cast_mul, Int.cast_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hx : |(node a u:ℝ)| ≤ B :=
    (node_bound a hu).trans ((show (a:ℝ)+U ≤ 1+a+U by linarith).trans
      ((le_self_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) U]) hU.ne').trans ha))
  have h1 := mul_le_mul he hx (abs_nonneg _) zero_le_one
  have h2 := mul_le_mul he' (hy u hu) (abs_nonneg _) zero_le_one
  exact (add_le_add h1 h2).trans (by nlinarith [hb.two])

end Singmaster.Roots
end

end Src184

section Src185

noncomputable section
namespace Singmaster.Roots
open Polynomial Finset

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {s a U : ℕ} {B : ℝ}

def nodeSize (a U : ℕ) : ℝ := 8 + (a:ℝ) + 3*U

theorem nodeSize_big (a U : ℕ) : 3 ≤ nodeSize a U := by
  unfold nodeSize
  linarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) U]

theorem true_node_bound {u : ℕ} (hu : u < U) :
    1 + |(node a u:ℝ)| ≤ nodeSize a U := by
  unfold nodeSize
  linarith [node_bound a hu,Nat.cast_nonneg (α:=ℝ) U]

theorem true_grid_bound (ha : nodeSize a U ^ (3*U) ≤ B) :
    (1+(a:ℝ)+U)^U ≤ B := by
  have hle : 1+(a:ℝ)+U ≤ nodeSize a U := by
    unfold nodeSize
    linarith [Nat.cast_nonneg (α:=ℝ) U]
  exact ((pow_le_pow_left₀ (by positivity) hle _).trans
    (pow_le_pow_right₀ (by linarith [nodeSize_big a U]) (by omega : U ≤ 3*U))).trans ha

namespace Star
variable (S : Star a U)

theorem bound_quotient (hU : 0 < U) (hb : Newton.Scale s U B)
    (ha : nodeSize a U ^ (3*U) ≤ B) :
    UL B 5 (grid 0 (3*U) /ₘ grid a U) := by
  have hn : 0 < (grid a U).natDegree := by rwa [natDegree_grid]
  let R := nodeSize a U
  have hR : 3 ≤ R := nodeSize_big a U
  have hr : 1 + U*((a:ℝ)+U) ≤ R^2 := by
    unfold R nodeSize
    nlinarith [Nat.cast_nonneg (α:=ℝ) a,Nat.cast_nonneg (α:=ℝ) U,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) U)]
  have hrev : Rev (grid a U) (grid a U).natDegree (R^2) := by
    rw [natDegree_grid]
    exact (rev_grid _ _).mono (by positivity) hr
  have hD := division_bound (monic_grid a U) hn hrev (by nlinarith) (natDegree_grid 0 (3*U)).le
  have hg : ul1 (grid 0 (3*U)) ≤ B := by
    apply (grid_bound _ _).trans
    apply le_trans _ ha
    apply pow_le_pow_left₀ (by positivity)
    unfold nodeSize
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) a]
  have hr₂ : (R^2)^(3*U) ≤ B^2 := by
    rw [←pow_mul,Nat.mul_comm,pow_mul]
    exact pow_le_pow_left₀ (by unfold nodeSize; positivity) ha _
  have hl := hb.hdeg (by omega : 3*U ≤ 8*U)
  have ht : (3:ℝ)^(3*U) ≤ B := (pow_le_pow_left₀ (by norm_num) hR _).trans ha
  have hb' := zero_le_one.trans hb.one
  exact ((le_add_of_nonneg_right (ul1_nonneg _)).trans hD).trans
    ((show ul1 (grid 0 (3*U)) * (R^2)^(3*U) * ((↑(3*U:ℕ):ℝ)+1) * 3^(3*U) ≤
      B * B^2 * B * B by gcongr).trans_eq (by ring))

theorem bound_V (hU : 0 < U) (hb : Newton.Scale s U B)
    (ha : nodeSize a U ^ (3*U) ≤ B) : UL B 6 S.V := by
  rw [S.defn]
  apply (bound_quotient hU hb ha).add _ hb.two
  apply UL.raise (n:=1) _ hb.one (by decide)
  apply UL.given
  rw [ul1_C,Int.cast_natCast,Nat.abs_cast]
  have h := hb.hdeg (by have := S.small; omega : S.t ≤ 8*U)
  linarith

theorem bound_F (hU : 0 < U) (hb : Newton.Scale s U B)
    (ha : nodeSize a U ^ (3*U) ≤ B) : UL B 7 S.F :=
  (UL.given ((grid_bound a U).trans (true_grid_bound ha))).mul (S.bound_V hU hb ha)

theorem bound_bad (hU : 0 < U) (hb : Newton.Scale s U B)
    (ha : nodeSize a U ^ (3*U) ≤ B) : (S.bad:ℝ) ≤ B^(10*U) := by
  have h := (S.bound_F hU hb ha).deriv (hb.hdeg (by rw [S.degree_F hU];omega))
  have hd : (derivative S.F).natDegree ≤ 3*U :=
    (natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans_eq (S.degree_F hU))
  have ht (u : ℕ) (hu : u ∈ range U) :
      (((derivative S.F).eval (node a u)).natAbs:ℝ) ≤ B^10 := by
    have he := norm_eval_le (derivative S.F)
      (le_add_of_nonneg_right (norm_nonneg (node a u:ℂ)))
      (le_add_of_nonneg_left zero_le_one) hd
    rw [show (node a u:ℂ) = Int.castRingHom ℂ (node a u) from rfl,eval_map_apply] at he
    simp only [Int.coe_castRingHom,Complex.norm_intCast] at he
    have ht' := (pow_le_pow_left₀ (by positivity) (true_node_bound (a:=a) (mem_range.mp hu)) _).trans ha
    rw [show (10:ℕ) = 9+1 by decide,pow_succ,← Int.cast_natCast (R:=ℝ),
      Int.natCast_natAbs, Int.cast_abs]
    exact he.trans (mul_le_mul h ht' (by positivity) ((ul1_nonneg _).trans h))
  rw [bad,Nat.cast_prod,pow_mul]
  exact (prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ht).trans_eq (by simp)

end Star

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k) (i : Fin 2)
variable (A : Probes.Vars k → ℤ)

structure TrueSize (i : Fin 2) (s : ℕ) (B : ℝ) : Prop where
  scale : Newton.Scale s (D.U i) B
  nodes : nodeSize (D.a i) (D.U i)^(3*D.U i) ≤ B
  denom : |(D.c:ℝ)| ≤ B
  y : ∀ u < D.U i, (trueY (D.a i) (D.l i) (D.U i) u:ℝ) ≤ B

def Signs (A : Probes.Vars k → ℤ) : Prop := ∀ z, |(A z:ℝ)| ≤ 1

theorem bound_trueH (hA : Signs A) (h : D.TrueSize i s B) :
    UL B 5 (D.trueH A i) := by
  have hg := true_grid_bound h.nodes
  apply interpolate_bound h.scale h.denom _ hg
  apply val_bound h.scale (hA _) (hA _) _ (D.hU i) hg
  intro u hu
  rw [Int.cast_natCast,Nat.abs_cast]
  exact h.y u hu

theorem base_body (hA : Signs A) (h : D.TrueSize i s B) :
    Body (D.U i) B (D.baseChart A i) := by
  have hv := (D.S i).bound_V (D.hU i) h.scale h.nodes
  refine ⟨((D.S i).degree_F (D.hU i)).le, ((D.S i).degree_V (D.hU i)).le, ?_,
    (D.S i).bound_F (D.hU i) h.scale h.nodes,hv,hv.mul (D.bound_trueH i A hA h)⟩
  change ((D.S i).V * D.trueH A i).natDegree ≤ _
  apply natDegree_mul_le.trans
  rw [(D.S i).degree_V (D.hU i)]
  have hd : (D.trueH A i).natDegree ≤ D.U i-1 := degree_interpolate _ _ _ _
  omega

theorem base_bounds (hA : Signs A) (h : D.TrueSize i s B) :
    MvPolynomial.degreeOf 0 ((D.baseChannel A s).R i) ≤ Newton.cost s * D.U i ∧
    MvPolynomial.degreeOf 1 ((D.baseChannel A s).R i) ≤ Newton.cost s ∧
    ‖(D.baseChannel A s).R i‖ ≤ B^(20 * Newton.cost s) :=
  (D.base_body i A hA h).flat_bounds h.scale

theorem trueDen_bound (h : D.TrueSize i s B) (u : Probes.Labels D.U) :
    |(D.trueDen u i:ℝ)| ≤ B^17 := by
  have h0 : Signs (fun _ : Probes.Vars k => 0) := fun _ => by simp
  let x := node (D.a i) (u i).val
  have hx : (1 + ‖Int.castRingHom ℂ x‖)^(3 * D.U i) ≤ B := by
    rw [Int.coe_castRingHom, Complex.norm_intCast]
    exact (pow_le_pow_left₀ (by positivity) (true_node_bound (u i).isLt) _).trans h.nodes
  have he := (D.base_body i _ h0 h).den_eval h.scale (Int.castRingHom ℂ x) hx
  rw [eval_map_apply,Int.coe_castRingHom,Complex.norm_intCast] at he
  exact he

theorem bad_bound (h : D.TrueSize i s B) : ((D.S i).bad:ℝ) ≤ B^(10*D.U i) :=
  (D.S i).bound_bad (D.hU i) h.scale h.nodes

theorem offset_bound {R : ℝ} (hA : Signs A)
    {t : ℕ} {d : Fin k → ℕ} (ht : (t:ℝ) ≤ R) (hd : ∀ j, (d j:ℝ) ≤ R) :
    |(D.offset A t d:ℝ)| ≤ |(D.c:ℝ)| * ((1+k)*R) := by
  rw [offset, Int.cast_mul,abs_mul,Int.cast_add,Int.cast_sum]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  have help (n : ℕ) (z : Probes.Vars k) (hn : (n:ℝ) ≤ R) :
      |((A z * n:ℤ):ℝ)| ≤ R := by
    rw [Int.cast_mul,abs_mul,Int.cast_natCast,Nat.abs_cast]
    exact (mul_le_of_le_one_left (by positivity) (hA _)).trans hn
  have hs := sum_le_card_nsmul univ (fun j : Fin k => |((A (Probes.digit j) * d j:ℤ):ℝ)|) R
    (fun j _ => help _ _ (hd j))
  rw [card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  rw [add_mul,one_mul]
  exact (abs_add_le _ _).trans (add_le_add (help _ _ ht) ((abs_sum_le_sum_abs _ _).trans hs))

end Plan

end Singmaster.Roots
end

end Src185
