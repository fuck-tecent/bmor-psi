import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer024
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer028
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer031
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src294

noncomputable section
namespace Singmaster.Cuts
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC Cost StackBound Witt
open Singmaster.Probes Singmaster.Roots.Timing Singmaster.Graph Singmaster.Transport
open Real (log exp)
open Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
  {s k n c₀ : ℕ} [NeZero s] {B γ a : ℝ}
  {D : Roots.Plan (Fin (count (volume n B))) k}
variable {q t p : ℕ} {η ρ w Aq : ℝ}

open OAI.NumberTheory.ABC.Split
variable [Fact p.Prime]

variable (P₀ : Listing K s n D) (A : Fin n → Vars k → ℤ) (F : 𝓞 K →+* Relay.Wp p s)

theorem map_bundle {I T E R S : Type} [Fintype I] [CommRing R] [CommRing S] (φ' : R →+* S)
    (M : T → I → Matrix E E R) :
    (fun t => (bundle M t).map φ') = bundle (fun t i => (M t i).map φ') := by
  funext t
  ext y x
  simp only [bundle,Matrix.map_apply,Matrix.of_apply,map_prod]

set_option maxHeartbeats 800000 in
theorem make_packet (u : (Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)) {l r e : ℝ}
    (hc : Loss n ((a/cap s)) l r (volume n B) e) (hp : degreeCap s (channels γ n (top D.L)) < p) (hU : ∀ i, D.U i ≤ p)
    (h : (Robust A ((wThrough (substitute (ZMod p) p s k) ⁻¹' wCenters p s (ZMod p) sx sg sy (lengths D.l D.U))) (truePoint (Relay.Wp p s) D.a D.l D.U D.θ D.d) (@multi k (sideOrder k (order ρ (top D.L)))) (Probes.digits (ZMod p) k ^ ((D₀ q t)*((top D.L)-2*(order ρ (top D.L))))) (order ρ (top D.L)) (support₁ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) (support₂ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) (cap s*(channels γ n (top D.L))*Split.P p s) (a*(channels γ n (top D.L))*Split.P p s) ((a/cap s)))) (hu : IsUnit (((c₀:Relay.Wp p s)*(D.c:Relay.Wp p s))))
    (h₁ : ∀ i, SplitLeak (((Fintype.card (P₀.E × (BIndex (Fin 4) s p (channels γ n (top D.L)) a)):ℝ))*exp (-l)) (((Fintype.card (P₀.E × (BIndex (Fin 4) s p (channels γ n (top D.L)) a)):ℝ))*exp (-r)) (P₀.entry p (channels γ n (top D.L)) a ∘ P₀.f)
      (fun t => ((fun u i => P₀.exit (channels γ n (top D.L)) c₀ a (A i) F ((truePoint (𝓞 K) D.a D.l D.U D.θ D.d) u) ∘ P₀.g)) t i) (fun t => ((fun u i => Matrix.map (P₀.truth u i) (W.base.comp F))) t i))
    (h₂ : ∀ i, SplitLeak (((Fintype.card (P₀.E × (BIndex (Fin 4) s p (channels γ n (top D.L)) a)):ℝ))*exp (-l)) (((Fintype.card (P₀.E × (BIndex (Fin 4) s p (channels γ n (top D.L)) a)):ℝ))*exp (-r)) (P₀.entry p (channels γ n (top D.L)) a ∘ P₀.f)
      (fun t => ((fun u i => P₀.exit (channels γ n (top D.L)) c₀ a (A i) F (D.point u) ∘ P₀.g)) t i) (fun t => ((fun u i => Matrix.map (P₀.aux u i) (W.base.comp F))) t i)) :
    Nonempty (Price.Packet (s*W₀ (Fin 4) s*n) p n (volume n B) e (log (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L)))))) (log (dimCap (Fin 4) s a)) ((W.base.comp F) ∘ (Price.auxSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D (place (I:=(Fin n)) P₀.f) (place (I:=(Fin n)) P₀.g) (bundle P₀.aux))) ((W.base.comp F) ∘ (Price.trueSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D (place (I:=(Fin n)) P₀.f) (place (I:=(Fin n)) P₀.g) (bundle P₀.truth))) ((W.base.comp F) ∘ (Price.perfectSheet (sideOrder k (order ρ (top D.L))) (order ρ (top D.L)) D (place (I:=(Fin n)) P₀.f) (place (I:=(Fin n)) P₀.g) (bundle P₀.truth)))) := by
  obtain ⟨L,hL⟩ := rect_dual (ρ:=ρ) hU
  obtain ⟨G,hG,hG'⟩ := tests_of_robust P₀ A F h hu hL
  let _ : Nonempty (BIndex (Fin 4) s p (channels γ n (top D.L)) a) := Fintype.card_pos_iff.mp (card_B_pos u.bulk.fixed.cal.aperture_pos.le)
  have hπ : ∀ i x, (Graph.projection (Fin 4) s p (channels γ n (top D.L)) a) * ((fun _ : (Fin n) => P₀.entry p (channels γ n (top D.L)) a)) i x = 1 :=
    by
      intro i x
      have he := projection_section (q:=(channels γ n (top D.L))) u.bulk.fixed.cal.aperture_le (castMask p (P₀.x x))
      ext j k
      simp only [Listing.entry,he,Matrix.one_apply]
      by_cases hj : j=k
      · rw [if_pos hj,if_pos hj]
      · rw [if_neg hj,if_neg hj]
  have hv (j : Roots.Rect D.U k (sideOrder k (order ρ (top D.L)))) :=
    Roots.fits_v (R:=(ZMod p)) (B:=(D₀ q t)) (C₀:=(wProbeCost s q t)) j u.window.shape.extra_le u.r_le u.Tpos
  have hw (j : (Roots.Probe D.l η k (D₀ q t) (wProbeCost s q t) (top D.L))) := Roots.fits_probe₁ (R:=(ZMod p)) j
  have hw' (j : (Roots.Probe D.l η k (D₀ q t) (wProbeCost s q t) (top D.L))) := (hw j).sub (Roots.fits_probe₂ (J:=(order ρ (top D.L))) u.plan.hl j)
  have hc' : Loss ((Fintype.card (Fin n):ℝ)) ((a/cap s)) l r (volume n B) e := by simpa only [Fintype.card_fin] using hc
  have hV : size ((Fin n) → (VIndex (Fin 4) s p (channels γ n (top D.L)))) ≤ size ((Fin n) → (BIndex (Fin 4) s p (channels γ n (top D.L)) a))+((Fintype.card (Fin n):ℝ))*(log (dimCap (Fin 4) s a)) := by
    simpa only [Fintype.card_fin] using packet_size (p:=p) u
  rw [Price.auxSheet_map,Price.trueSheet_map,Price.perfectSheet_map,map_bundle,map_bundle]
  have he := issue (F:=((fun _ : (Fin n) => P₀.entry p (channels γ n (top D.L)) a))) (g:=P₀.g) (f:=P₀.f) (packet_bound u hp) hV hπ (lower_multi k (sideOrder k (order ρ (top D.L)))) hL hG hG' h₁ h₂
    (S:=(Roots.commonBox D.l k (D₀ q t) (wProbeCost s q t) (top D.L))) (Z:=(orders k (order ρ (top D.L))))
    (fun j k => Roots.pair_support u.plan.hl (hv j) (hv k))
    (fun j v => Roots.pair_support u.plan.hl (hv j) (hw v))
    (fun j v => Roots.pair_support u.plan.hl (hv j) (hw' v))
    (true_orders (D:=D) (ρ:=ρ)) (all_orders (D:=D) (ρ:=ρ)) hc'
    (by simpa only [Fintype.card_fin] using scaled_box u)
    (by simpa only [Fintype.card_fin] using scaled_true u)
    (by simpa only [Fintype.card_fin] using scaled_aux K u)
  rw [Fintype.card_fin] at he
  exact he

end Singmaster.Cuts
end

end Src294

section Src295

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat Probes Roots Roots.Timing Graph MvPolynomial StackBound
open scoped Classical

variable {s q t k c₀ n W₀ T r h c J R : ℕ} {η ρ γ a₀ B w Aq l G τ X : ℝ}
variable {K α δ E : Type} [Field K] [NumberField K]
  {D : Roots.Plan (Fin R) k}

lemma one_probe (hpos : 0 < h) : (0 : Vars k →₀ ℕ) ∈ support₁ D.l η k h c T := by
  rw [mem_support₁]
  intro i
  rw [map_zero,allow₁]
  split
  · have hp : (1:ℝ) ≤ h := by exact_mod_cast hpos
    exact mul_nonneg (by linarith only [hp]) (Nat.cast_nonneg _)
  · rcases i with _|((i|i)|(_|_)) <;> simp only [broad,budget,unitCost] <;> positivity

lemma one_rect (D : Roots.Plan (Fin R) k) : (0 : Vars k →₀ ℕ) ∈ Roots.rect D.U k r := by
  rw [mem_rect]
  simp [D.hU]

lemma rectAdmits_true (D : Roots.Plan (Fin R) k) (r : ℕ) :
    RectAdmits D.U k r (Roots.rect D.U k r) :=
  fun _ hx hy hθ hd => mem_rect.mpr ⟨hx,hy,hθ,hd⟩

lemma zero_multi : multi (0 : Idx k r) = 0 := by ext; simp

variable [Fintype E] [Nonempty E] (f : E → α) (g : E → δ)
  (W : Labels D.U → Matrix E E (𝓞 K))
  (hinv : ∀ a, HasLeftInv ((W a).map ((algebraMap (𝓞 K) K))))

include hinv in
omit [NumberField K] in
lemma true_ne (hpos : 0 < h) :
    maskJet (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) (@multi k r) f g W
      (corners (rectPoly (U:=D.U) (k:=k) (r:=r))
        (rectPoly (U:=D.U) (k:=k) (r:=r)) (rectPoly (U:=D.U) (k:=k) (r:=r))
        ((probe₁ : Probe D.l η k h c T → MvPolynomial (Vars k) (𝓞 K)) - probe₂ J)) ≠ 0 := by
  let a : Labels D.U := fun i => ⟨0,D.hU i⟩
  have hp : ∃ y x, W a y x ≠ 0 := by
    by_contra! hr
    obtain ⟨Q,hQ⟩ := hinv a
    have he : (W a).map ((algebraMap (𝓞 K) K)) = 0 := by ext; simp [hr]
    rw [he,mul_zero] at hQ
    exact zero_ne_one hQ
  obtain ⟨y,x,hxy⟩ := hp
  let u : Roots.Rect D.U k r := ⟨0,one_rect D⟩
  let v : Probe D.l η k h c T := .inl ⟨0,one_probe hpos⟩
  intro h0
  have eq := congrFun (congrFun h0 (a,0)) ((f x,x,y,g y),u,u,u,v)
  simp [maskJet,jet,maskCarrier,corners,v,u,rectPoly,probe₁,probe₂,zero_multi] at eq
  exact hxy eq

variable [Finite α] [Finite δ] [Nonempty α] [Nonempty δ]

include hinv in
theorem perfect_bound (P : ColdPrice K) (J : ℕ)
    (hl : 0 ≤ l) (hG : 0 < G) (ht : 0 ≤ τ)
    (hf : Balanced f) (hg : Balanced g)
    (hn : ((k:ℝ)+5)*log 4 ≤ n)
    (hx : log (Nat.card α) ≤ X) (hy : log (Nat.card δ) ≤ G/2*X) :
    ↑(refCost l G τ (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card E))
      (log (Fintype.card (Dir D.U k r))) - τ^2*X - (l+G+τ)*n) ≤
    P.val (landed l G τ _ _ _ _ _ _ _) ((algebraMap (𝓞 K) K) ∘ perfectSheet r J D f g W) := by
  rw [perfectSheet_map,landed_zero]
  refine idealZero_dir P.toPrice hl hG ht _ _ _ ?_ hf hg rfl hinv D.hU hn hx hy
  refine col_linearIndependent_of_rect _ (rectAdmits_true D r)
    (truePoint K D.a D.l D.U D.θ D.d) (fun i j => (D.a i : K) + j.val) ?_
    (fun _ _ => rfl)
  intro i x y hxy
  exact Fin.ext (Nat.cast_injective (R:=K) (add_left_cancel hxy))

end Singmaster.Price
end

end Src295

section Src296

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat Probes Roots Roots.Timing Graph MvPolynomial StackBound
open scoped Classical

variable {s q t k c₀ n W₀ : ℕ} {η ρ γ a₀ B w Aq l G τ logC e : ℝ}
variable {K α δ E : Type} [Field K] [NumberField K]
variable {D : Roots.Plan (Fin (count (volume n B))) k}

variable [Fintype E] [Nonempty E] [Finite α] [Finite δ] [Nonempty α] [Nonempty δ]
  (f : E → α) (g : E → δ) (M : D.Label K → Matrix E E (𝓞 K))
  (W : Labels D.U → Matrix E E (𝓞 K))

def Matches (hs : D.Splits K) (b : ℕ)
    (M : D.Label K → Matrix E E (𝓞 K)) (W : Labels D.U → Matrix E E (𝓞 K)) : Prop :=
  ∀ (j : Fin (count (volume n B))) (v : FinPlace K) (hv : v.resPrime.val = D.ℓ j)
    (a : Labels D.U), ∃ μ : 𝓞 K, ∀ y x, W a y x - M (D.matchAt j hs v hv a) y x * μ ∈
      (v.asIdeal ^ v.e)^b

def testPrimes (D : Roots.Plan (Fin (count (volume n B))) k) : Finset Nat.Primes :=
  Finset.univ.image fun j => (⟨D.ℓ j,D.hp j⟩ : Nat.Primes)

variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B (width (sites l G τ)) Aq D)
  (h : Scales l G τ n (volume n B) e (1+300*(width (sites l G τ)+1)/(zeta q t/2)) logC)
  (P : ColdPrice K)

include u in
omit [Finite α] [Finite δ] [Fintype E] [Nonempty E] [Nonempty α] [Nonempty δ] in
lemma prime_count : (testPrimes D).card = count (volume n B) := by
  have hi : Function.Injective (fun j => (⟨D.ℓ j,D.hp j⟩ : Nat.Primes)) :=
    fun _ _ he => u.window.injective (congrArg Subtype.val he)
  exact (Finset.card_image_of_injective Finset.univ hi).trans (by simp)

include u h in
theorem aux_bound :
    P.val (landed l G τ _ _ _ _ _ _ _) ((algebraMap (𝓞 K) K) ∘ (auxSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D) f g M) ≤
      ↑(refCost l G τ (log (Nat.card α)) (log (Nat.card δ)) (log (Nat.card E)) (log (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L)))))) +
        (l+G+τ)*n) := by
  rw [landed_eq,auxSheet]
  exact cheapU_jet P.toPrice ((algebraMap (𝓞 K) K)) h.hl h.hG h.ht (cornerL_supp _ _ _ _ _ _ _) f g _ _ _ _ _
    (fun y => corners_pure _ _ _ _ _ y _ _ _ _) _ u.support u.log_dim

include u h in
omit [Nonempty α] [Nonempty δ] in
theorem run_words {C' : ℝ} (hP : Coherent P)
    (hs : D.Splits K)
    (hinv : ∀ a, HasLeftInv ((W a).map ((algebraMap (𝓞 K) K))))
    (hM : ∀ (v : InfinitePlace K) a i j,
      v ((M a i j : 𝓞 K):K) ≤ exp (exp (-180*(volume n B))*((top D.L)*D.L)))
    (hW : ∀ (v : InfinitePlace K) a i j, v ((W a i j : 𝓞 K):K) ≤ exp ((top D.L)*D.L/100))
    (hm : Matches hs (bits (volume n B) (top D.L)) M W)
    (hfmt : log (Nat.card (Fmt η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D K α E δ)) ≤ C'*D.L)
    (hT : 1600*words (volume n B)*(1+C') ≤ (top D.L)) :
    Words P (coords l G τ .M) (landed l G τ _ _ _ _ _ _ _) (words (volume n B)) ((1+300*((width (sites l G τ))+1)/(zeta q t/2)))
      ((algebraMap (𝓞 K) K) ∘ (auxSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D) f g M) ((algebraMap (𝓞 K) K) ∘ (trueSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D) f g W) := by
  let Y := Roots.Corner D.U D.l η k (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L)
  let Z := (α × E × E × δ) × Y
  let F : Z → MvPolynomial (Vars k) (𝓞 K) :=
    fun x => corners rectPoly rectPoly rectPoly probe₁ x.2
  let F' : Z → MvPolynomial (Vars k) (𝓞 K) :=
    fun x => corners rectPoly rectPoly rectPoly (probe₂ (order ρ (top D.L))) x.2
  have hF : F-F' = fun x => corners rectPoly rectPoly rectPoly (probe₁-probe₂ (order ρ (top D.L))) x.2 := by
    funext x
    exact congrFun (corners_sub ..) x.2
  let MM : D.Label K → Z → 𝓞 K := fun a x => maskCarrier f g (M a) x.1
  let WW : Labels D.U → Z → 𝓞 K := fun a x => maskCarrier f g (W a) x.1
  have hb := u.price (width_sites_pos h.hl h.hG h.ht) hfmt hT
  have hcount := prime_count u
  conv at hb => arg 12; rw [←hcount]
  have hne : D.N ≠ 0 := by
    intro he
    have hL := u.Hpos
    rw [Roots.Plan.L,he,Nat.cast_zero,log_zero] at hL
    exact lt_irrefl _ hL
  have haux := hP.taylor_words (P:=testPrimes D) (Cuts.orders k (order ρ (top D.L)))
    (fun i hi => Cuts.mem_orders.mpr hi) (@multi k (sideOrder k (order ρ (top D.L)))) u.precision
    D.point (truePoint (𝓞 K) D.a D.l D.U D.θ D.d) MM WW F F' (fieldL_supp l G τ α E δ _ _) (mem_sites _ _ _ .M) hb
    (by rw [hF]; exact true_ne f g W hinv u.plan.hj)
    (by rw [hF]; exact u.aux_mask f g _ M hM le_rfl)
    (by rw [hF]; exact u.true_diff_mask f g W hW le_rfl)
    (u.true_mask f g W hW le_rfl)
    (pow_ne_zero _ hne) (Run.second_mask f g W)
    (by
      intro v hv
      obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hv
      have hj' : v.resPrime.val = D.ℓ j := congrArg Subtype.val hj.symm
      refine ⟨by rw [hj']; exact u.precision_cost j,?_⟩
      intro a
      obtain ⟨μ,hμ⟩ := hm j v hj' a
      refine ⟨D.matchAt j hs v hj' a,μ,?_,?_⟩
      · intro z
        rw [← neg_sub]
        exact ((v.asIdeal ^ v.e)^D.r).neg_mem (D.match_point j hs v hj' a z)
      · intro x
        unfold MM WW maskCarrier
        split
        · exact hμ _ _
        · simp)
  rw [hF] at haux
  rw [landed_eq]
  exact haux

include u h in

theorem exclude_run [NeZero s] {C' : ℝ} {N : ℕ}
    (hG : 0 < G)
    (hn : ((k:ℝ)+5)*log 4 ≤ n)
    (hx : log (Nat.card α) ≤ (volume n B)) (hy : log (Nat.card δ) ≤ G/2*(volume n B))
    (hf : Balanced f) (hg : Balanced g)
    (hs : D.Splits K)
    (hinv : ∀ a, HasLeftInv ((W a).map ((algebraMap (𝓞 K) K))))
    (hM : ∀ (v : InfinitePlace K) a i j,
      v ((M a i j : 𝓞 K):K) ≤ exp (exp (-180*(volume n B))*((top D.L)*D.L)))
    (hW : ∀ (v : InfinitePlace K) a i j, v ((W a i j : 𝓞 K):K) ≤ exp ((top D.L)*D.L/100))
    (hm : Matches hs (bits (volume n B) (top D.L)) M W)
    (hfmt : log (Nat.card (Fmt η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D K α E δ)) ≤ C'*D.L)
    (hT : 1600*words (volume n B)*(1+C') ≤ (top D.L))
    (hoff : Offers s N n (volume n B) e (log (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L)))))) logC ((auxSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D) f g M) ((trueSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D) f g W) ((perfectSheet (sideOrder k (order ρ (top D.L))) (order ρ (top D.L)) D) f g W)) :
    False := by
  obtain ⟨P₀,hP⟩ := exists_coherent K
  have hw := run_words f g M W u h P₀ hP hs hinv hM hW hm hfmt hT
  exact hP.no_offer h hw (aux_bound f g M u h P₀)
    (perfect_bound f g W hinv P₀ (order ρ (top D.L)) h.hl hG h.ht hf hg hn hx hy)
    (le_words (volume n B)) (words_le h.hX) hx hy hoff

end Singmaster.Price
end

end Src296

section Src297

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat Roots.Timing

theorem pick_scales {l G e logC : ℝ} (hl : 0 < l) (hl' : l ≤ 1/2)
    (hG : 0 < G) (he : 0 < e) (hd : 0 ≤ logC) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ Lc : ℝ, 1 ≤ Lc → ∀ᶠ B : ℝ in atTop,
      ∀ n : ℕ, 0 < n → Scales l G τ n (volume n B) e Lc logC := by
  let τ := min 1 (l*e/(25000*(1+G/2)))
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : 25000*τ*(1+G/2) ≤ l*e := by
    rw [mul_assoc,mul_left_comm]
    exact (le_div_iff₀ (by positivity : 0 < 25000*(1+G/2))).mp (min_le_right ..)
  refine ⟨τ,hτ,fun Lc hLc => ?_⟩
  let C := 3*(l+G+τ) + 3*(1+l+G)*logC + Lc + (3*width (sites l G τ)+3)*log 2
  filter_upwards [eventually_gt_atTop (C/τ^2),eventually_gt_atTop (0:ℝ)] with B hB hB₀ n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  refine ⟨hl.le,hl',hG.le,hτ.le,min_le_left ..,by exact_mod_cast hn,?_,hLc,hd,hτ',?_⟩
  · unfold volume; positivity
  · change C*n < τ^2*((n:ℝ)*B)
    rw [mul_comm (n:ℝ),←mul_assoc,mul_comm (τ^2)]
    exact mul_lt_mul_of_pos_right ((div_lt_iff₀ (by positivity)).mp hB) hn'

end Singmaster.Price
end

end Src297

section Src298

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat Probes Roots Roots.Timing Graph MvPolynomial StackBound
open scoped Classical

variable {s q t k c₀ n W₀ : ℕ} {η ρ γ a₀ B w Aq l G τ logC e : ℝ}
variable {K α δ E : Type} [Field K] [NumberField K]
variable {D : Roots.Plan (Fin (count (volume n B))) k}

private structure Fit (H : ℝ) (x : ℕ) (a : ℝ) : Prop where
  nn : 0 ≤ a
  val : (x:ℝ) ≤ exp (a*H)

namespace Fit
variable {x y : ℕ} {H a b : ℝ}

private lemma mono (h : Fit H x a) (hle : y ≤ x) : Fit H y a :=
  ⟨h.nn,(Nat.cast_le.mpr hle).trans h.val⟩

private lemma of_log (ha : 0 ≤ a) (h : log x ≤ a*H) : Fit H x a := by
  refine ⟨ha,?_⟩
  rcases Nat.eq_zero_or_pos x with rfl | hx
  · rw [Nat.cast_zero]; exact (exp_pos _).le
  exact (log_le_iff_le_exp (by positivity)).mp h

private lemma of_const_log (hH : 1 ≤ H) (h : log x ≤ a) : Fit H x a :=
  let ha := (log_natCast_nonneg x).trans h
  of_log ha (h.trans (le_mul_of_one_le_right ha hH))

private lemma const (hH : 1 ≤ H) (x : ℕ) : Fit H x x := by
  exact ⟨Nat.cast_nonneg _,(le_mul_of_one_le_right (Nat.cast_nonneg _) hH).trans
    ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))⟩

private lemma time (hH : 1 ≤ H) : Fit H (top H) 1 := by
  refine ⟨zero_le_one,?_⟩
  rw [one_mul,top]
  exact (Nat.ceil_lt_add_one (zero_le_one.trans hH)).le.trans (add_one_le_exp H)

private lemma base (_hH : 1 ≤ H) : Fit H 1 0 :=
  ⟨le_rfl,by simp⟩

private lemma mul (hx : Fit H x a) (hy : Fit H y b) : Fit H (x*y) (a+b) := by
  refine ⟨add_nonneg hx.nn hy.nn,?_⟩
  rw [Nat.cast_mul,add_mul,exp_add]
  exact mul_le_mul hx.val hy.val (Nat.cast_nonneg _) (exp_pos _).le

private lemma pow (hx : Fit H x a) (m : ℕ) : Fit H (x^m) (m*a) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hx.nn,?_⟩
  rw [Nat.cast_pow,mul_assoc,exp_nat_mul]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hx.val m

private lemma add (hx : Fit H x a) (hy : Fit H y b) (hH : 1 ≤ H) :
    Fit H (x+y) (a+b+1) := by
  have h₀ := zero_le_one.trans hH
  have ha : a*H ≤ (a+b)*H :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hy.nn) h₀
  have hb : b*H ≤ (a+b)*H :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hx.nn) h₀
  refine ⟨add_nonneg (add_nonneg hx.nn hy.nn) zero_le_one,?_⟩
  rw [Nat.cast_add,add_mul,one_mul,exp_add]
  refine (add_le_add (hx.val.trans (exp_le_exp.mpr ha))
    (hy.val.trans (exp_le_exp.mpr hb))).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp H]) (exp_pos _).le

private lemma result (hx : Fit H x a) (hH : 1 ≤ H) : log x ≤ a*H := by
  rcases Nat.eq_zero_or_pos x with rfl | hp
  · rw [Nat.cast_zero, log_zero]
    exact mul_nonneg hx.nn (zero_le_one.trans hH)
  exact (log_le_iff_le_exp (by positivity)).mpr hx.val

end Fit

private def dirSlope (k : ℕ) : ℝ :=
  (1+1) + (↑(k+5:ℕ):ℝ)*(1+0+1)

private def tagSlope (k : ℕ) (X : ℝ) : ℝ :=
  ((↑(count X) + ((↑(9:ℕ):ℝ) + (1+1))) + (↑(k+5:ℕ):ℝ)*(1+0+1) +
    dirSlope k + 1) + 0 + 1

private def probeSlope (k h c : ℕ) : ℝ :=
  let a := (↑(k+5:ℕ):ℝ) * ((↑(2*10*(h+c+1):ℕ):ℝ) + 1 + 0 + 1) + (k:ℝ) + 1 + 1
  a + a + 1

def fmtSlope (k h c : ℕ) (X G C' : ℝ) : ℝ :=
  tagSlope k X +
    ((X + (C' + (C' + G/2*X))) +
      (dirSlope k + (dirSlope k + (dirSlope k + probeSlope k h c))))

variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B w Aq D)
include u

private lemma length_fit (i : Fin 2) : Fit D.L (D.l i) 1 := by
  let j : Fin (count (volume n B)) := ⟨0,count_pos (volume n B)⟩
  have hl : ∀ i, D.l i ≤ D.K :=
    Fin.forall_fin_two.mpr ⟨u.window.sorted.le,le_rfl⟩
  refine Fit.mono (x:=D.ℓ j) (Fit.of_log zero_le_one ?_)
    ((hl i).trans (u.window.large j).le)
  refine (u.window.interval j).2.trans (mul_le_mul_of_nonneg_right ?_ u.Hpos.le)
  unfold high
  exact Real.exp_le_one_iff.mpr (by linarith only [u.bulk.hX])

private lemma extra_fit (i : Fin 2) : Fit D.L (D.U i) 1 :=
  (length_fit u i).mono (u.window.shape.extra_le i)

private lemma dir_fit : Fit D.L (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L))))) (dirSlope k) := by
  rw [card_dir]
  exact ((extra_fit u 0).mul (extra_fit u 1)).mul
    ((((Fit.time u.window.big).mono u.r_le).add (Fit.base u.window.big) u.window.big).pow _)

private lemma tag_fit :
    Fit D.L (Fintype.card (Tag (D.Label K × ↥(Cuts.orders k (order ρ (top D.L)))) (Dir D.U k (sideOrder k (order ρ (top D.L))))))
      (tagSlope k (volume n B)) := by
  have hH := u.window.big
  have hc := D.card_le K
  rw [Fintype.card_fin] at hc
  have hl := ((Fit.const hH (count (volume n B))).mul ((Fit.const hH 9).mul
    ((extra_fit u 0).mul (extra_fit u 1)))).mono hc
  have hj : (order ρ (top D.L)) ≤ (top D.L) := by have := u.plan.order; omega
  have ho := ((((Fit.time hH).mono hj).add (Fit.base hH) hH).pow (k+5)).mono (Cuts.card_orders k (order ρ (top D.L)))
  simpa only [tagSlope,Tag,Fintype.card_option,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe] using
    (((hl.mul ho).add (dir_fit u) hH).add (Fit.base hH) hH)

private lemma probe_fit :
    Fit D.L (Fintype.card (Probe D.l η k (D₀ q t) (wProbeCost s q t) (top D.L))) (probeSlope k (D₀ q t) (wProbeCost s q t)) := by
  have hH := u.window.big
  have hs : ∀ i, 0 < D.l i := fun i => (D.hU i).trans_le (u.window.shape.extra_le i)
  have hk := u.bulk.setup.hk
  have ht := ((Fit.const hH (2*10*((D₀ q t)+(wProbeCost s q t)+1))).mul (Fit.time hH)).add (Fit.base hH) hH
  have hp := ((((ht.pow (k+5)).mul (Fit.const hH k)).mul (length_fit u 0)).mul (length_fit u 1))
  simp only [Probe,Fintype.card_sum,Fintype.card_coe,Fintype.card_coe]
  exact (hp.mono (card_support₁_le hs hk)).add (hp.mono (card_support₂_le hs hk)) hH

theorem format_linear [Finite α] [Finite E] [Finite δ] {C' : ℝ}
    (hx : log (Nat.card α) ≤ (volume n B)) (hy : log (Nat.card δ) ≤ G/2*(volume n B))
    (hE : log (Nat.card E) ≤ C'*D.L) :
    log (Nat.card (Fmt η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D K α E δ)) ≤ fmtSlope k (D₀ q t) (wProbeCost s q t) (volume n B) G C'*D.L := by
  let _ := Fintype.ofFinite α
  let _ := Fintype.ofFinite δ
  let _ := Fintype.ofFinite E
  have hH := u.window.big
  have hc : 0 ≤ C' := nonneg_of_mul_nonneg_left ((log_natCast_nonneg _).trans hE) u.Hpos
  rw [Nat.card_eq_fintype_card] at hx hy hE ⊢
  have ha := Fit.of_const_log hH hx
  have hb := Fit.of_const_log hH hy
  have he := Fit.of_log hc hE
  have hd := dir_fit u
  have hp := probe_fit u
  have ht := tag_fit (K:=K) u
  apply Fit.result _ hH
  simpa only [fmtSlope,Fmt,Sheet,Fintype.card_prod,card_rect] using
    ht.mul ((ha.mul (he.mul (he.mul hb))).mul (hd.mul (hd.mul (hd.mul hp))))

end Singmaster.Price
end

end Src298

section Src299

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real Flat Probes Roots Roots.Timing Graph MvPolynomial StackBound
open scoped Classical

variable {s q t k c₀ n W₀ : ℕ} {η ρ γ a₀ B w Aq l G τ logC e : ℝ}
variable {K α δ E : Type} [Field K] [NumberField K]
variable {D : Roots.Plan (Fin (count (volume n B))) k}
variable [Fintype E] [Nonempty E] [Finite α] [Finite δ] [Nonempty α] [Nonempty δ]
  (f : E → α) (g : E → δ) (M : D.Label K → Matrix E E (𝓞 K))
  (W : Labels D.U → Matrix E E (𝓞 K))

variable (u : Run s q t k c₀ W₀ n η ρ γ a₀ B (width (sites l G τ)) Aq D)
  (h : Scales l G τ n (volume n B) e (1+300*(width (sites l G τ)+1)/(zeta q t/2)) logC)

include u h in

theorem exclude_fmt [NeZero s] {C' : ℝ} {N : ℕ}
    (hG : 0 < G)
    (hn : ((k:ℝ)+5)*log 4 ≤ n)
    (hx : log (Nat.card α) ≤ (volume n B)) (hy : log (Nat.card δ) ≤ G/2*(volume n B))
    (hf : Balanced f) (hg : Balanced g)
    (hs : D.Splits K)
    (hinv : ∀ a, HasLeftInv ((W a).map ((algebraMap (𝓞 K) K))))
    (hM : ∀ (v : InfinitePlace K) a i j,
      v ((M a i j : 𝓞 K):K) ≤ exp (exp (-180*(volume n B))*((top D.L)*D.L)))
    (hW : ∀ (v : InfinitePlace K) a i j, v ((W a i j : 𝓞 K):K) ≤ exp ((top D.L)*D.L/100))
    (hm : Matches hs (bits (volume n B) (top D.L)) M W)
    (hE : log (Nat.card E) ≤ C'*D.L)
    (hT : 1600*words (volume n B)*(1+fmtSlope k (D₀ q t) (wProbeCost s q t) (volume n B) G C') ≤ (top D.L))
    (hoff : Offers s N n (volume n B) e (log (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L)))))) logC ((auxSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D) f g M) ((trueSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D) f g W) ((perfectSheet (sideOrder k (order ρ (top D.L))) (order ρ (top D.L)) D) f g W)) :
    False := by
  exact exclude_run f g M W u h hG hn hx hy hf hg hs hinv hM hW hm
    (format_linear (K:=K) u hx hy hE) hT hoff

end Singmaster.Price
end

end Src299

section Src300

noncomputable section
namespace Singmaster.Cuts
open NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC Cost StackBound Witt
open Singmaster.Probes Singmaster.Roots.Timing Singmaster.Graph Singmaster.Transport
open Real (log exp)
open Filter
open scoped Classical

variable {K : Type} [Field K] [NumberField K]
  {s k n c₀ : ℕ} [NeZero s] {B γ a : ℝ}
  {D : Roots.Plan (Fin (count (volume n B))) k}
variable {q t p : ℕ} {η ρ w Aq : ℝ}

open OAI.NumberTheory.ABC.Split
variable (P₀ : Listing K s n D) (A : Fin n → Vars k → ℤ)

theorem offers (u : (Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B w Aq D)) {l r e : ℝ} (hc : Loss n (a/cap s) l r (volume n B) e)
    (hs : P₀.splits (channels γ n (top D.L)) c₀ a l r A)
    (hdecoder : ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime],
      Robust A (wThrough (substitute (ZMod p) p s k) ⁻¹'
        wCenters p s (ZMod p) sx sg sy (lengths D.l D.U))
        (truePoint (Relay.Wp p s) D.a D.l D.U D.θ D.d) (@multi k (sideOrder k (order ρ (top D.L))))
        (Probes.digits (ZMod p) k ^ ((D₀ q t)*((top D.L)-2*(order ρ (top D.L))))) (order ρ (top D.L)) (support₁ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L)) (support₂ D.l η k (D₀ q t) (wProbeCost s q t) (top D.L))
        (cap s*(channels γ n (top D.L))*Split.P p s) (a*(channels γ n (top D.L))*Split.P p s) (a/cap s)) :
    Price.Offers s (s*W₀ (Fin 4) s*n) n (volume n B) e (log (Fintype.card (Dir D.U k (sideOrder k (order ρ (top D.L)))))) (log (dimCap (Fin 4) s a)) (Price.auxSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D (place (I:=(Fin n)) P₀.f) (place (I:=(Fin n)) P₀.g) (bundle P₀.aux)) (Price.trueSheet η (sideOrder k (order ρ (top D.L))) (D₀ q t) (wProbeCost s q t) (top D.L) (order ρ (top D.L)) D (place (I:=(Fin n)) P₀.f) (place (I:=(Fin n)) P₀.g) (bundle P₀.truth)) (Price.perfectSheet (sideOrder k (order ρ (top D.L))) (order ρ (top D.L)) D (place (I:=(Fin n)) P₀.f) (place (I:=(Fin n)) P₀.g) (bundle P₀.truth)) := by
  filter_upwards [hs,hdecoder,eventually_gt_atTop (degreeCap s (channels γ n (top D.L))),
    eventually_all.mpr (fun i => eventually_ge_atTop (D.U i)),
    Journey.eventually_regular D K s (fun _ => 1) u.bulk.fixed.hc₀]
    with p hsplit h hp hU hreg
  intro hprime ψ F hψ
  subst ψ
  obtain ⟨h₁,h₂⟩ := hsplit F
  exact make_packet P₀ A F u hc hp hU (@h hprime) (hreg F).central h₁ h₂

open OAI.NumberTheory.Transcendence.Tensor

theorem exclude_supply {l G τ l' r e C' : ℝ}
    (u : Run s q t k c₀ (W₀ (Fin 4) s) n η ρ γ a B (Flat.width (Price.sites l G τ)) Aq D)
    (hsc : Price.Scales l G τ n (volume n B) e
      (1+300*(Flat.width (Price.sites l G τ)+1)/(zeta q t/2)) (log (dimCap (Fin 4) s a)))
    (hG : 0 < G) (hn : ((k:ℝ)+5)*log 4 ≤ n) (hd : (2^(k+5))^2 ∣ n)
    (hT : 1600*words (volume n B)*(1+Price.fmtSlope k (D₀ q t) (wProbeCost s q t) (volume n B) G C') ≤ (top D.L))
    (hc : Loss n (a/cap s) l' r (volume n B) e)
    (hs : D.Splits K)
    (hsupply : ∀ A : Fin n → Vars k → ℤ, (∀ i, Roots.Plan.Signs (A i)) →
      Supply s c₀ γ a G C' l' r A hs) : False := by
  obtain ⟨A',hA,hdec⟩ := Graph.sign_decoder u.window.shape D.hd u.clock.probes
    u.bulk.fixed.cal u.bulk.hn hd u.clock.width
  obtain ⟨P',hlifts,hsplits⟩ := hsupply A' (fun i j => by exact_mod_cast (hA i j).le)
  obtain ⟨hf,hg,hx,hy,hE,hinv,hW,hM,hm⟩ := hlifts
  have hoff := offers P' A' u hc hsplits hdec
  exact Price.exclude_fmt (place (I:=Fin n) P'.f) (place (I:=Fin n) P'.g) (bundle P'.aux)
    (bundle P'.truth) u hsc hG hn hx hy hf hg hs hinv hM hW hm hE hT hoff

end Singmaster.Cuts
end

end Src300

section Src301

namespace Singmaster

def InteriorInput : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ t₀ : ℕ, ∀ t : ℕ, t₀ ≤ t →
    {x : ℕ × ℕ | x.1.choose x.2 = t ∧
      Real.exp (Real.log (x.1:ℝ) ^ ((2:ℝ)/3+ε)) ≤ (x.2:ℝ) ∧ 2*x.2 ≤ x.1}.ncard ≤ 2

theorem threshold_iff {a k : ℕ} (hk : 1 ≤ k) (ha : 2*k ≤ a) :
    Real.exp (Real.log (a:ℝ) ^ ((2:ℝ)/3+1/30)) ≤ (k:ℝ) ↔
      Real.log (a:ℝ)^7 ≤ Real.log (k:ℝ)^10 := by
  have h₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have h₂ : (1:ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hp := Real.log_nonneg h₂
  have hq := Real.log_nonneg h₁
  rw [←Real.log_le_log_iff (Real.exp_pos _) (zero_lt_one.trans_le h₁),
    Real.log_exp, ← pow_le_pow_iff_left₀ (Real.rpow_nonneg hp _) hq (by decide : 10 ≠ (0:ℕ)),
    ←Real.rpow_mul_natCast hp,
    show ((2:ℝ)/3+1/30)*((10:ℕ):ℝ)=((7:ℕ):ℝ) by norm_num, Real.rpow_natCast]

theorem exact_inner_region (t : ℕ) :
    innerRange t =
    {x : ℕ × ℕ | x.1.choose x.2 = t ∧
      Real.exp (Real.log (x.1:ℝ) ^ ((2:ℝ)/3+1/30)) ≤ (x.2:ℝ) ∧ 2*x.2 ≤ x.1} := by
  ext x
  constructor
  · rintro ⟨⟨hk,ha,ht⟩,he⟩
    exact ⟨ht,(threshold_iff hk ha).mpr he,ha⟩
  · rintro ⟨ht,he,ha⟩
    have hk : 1 ≤ x.2 := Nat.cast_pos.mp ((Real.exp_pos _).trans_le he)
    exact ⟨⟨hk,ha,ht⟩,(threshold_iff hk ha).mp he⟩

theorem publishedInner_of_input (h : InteriorInput) : PublishedInner := by
  obtain ⟨T,hT⟩ := h (1/30) (by norm_num) (by norm_num)
  refine ⟨T,fun t ht => ?_⟩
  rw [exact_inner_region]
  exact hT t ht

theorem of_conflict_and_interior (h : Outer) (hi : InteriorInput) : Statement :=
  of_regions h (interior_of_published (publishedInner_of_input hi))

theorem of_outer_and_interior (h : OuterAsymptotic) (hi : InteriorInput) : Statement :=
  of_conflict_and_interior (outer_of_asymptotic h) hi

end Singmaster

end Src301

section Src302

noncomputable section
namespace Singmaster.Transport
open Singmaster.Graph OAI.NumberTheory.ABC.Transport Filter Real

variable {σ I D E U R : Type} [Fintype σ] [DecidableEq σ] [CommRing R] [IsDomain R]
  {s b K : ℕ} [NeZero s] {P : Profile σ s}
  [Fintype D] [Fintype E] [Fintype U] {L : I → ℕ}
  {lo hi Y hp ep e hp' ep' e' : ℝ} {h h' : ℝ × ℝ}

def Jacket.enlarge {x : D → G σ s ℤ} {y : U → G σ s ℤ}
    (c : Jacket R P y x hp ep) (hh : hp ≤ hp') (he : ep ≤ ep') :
    Jacket R P y x hp' ep' where
  run := c.run
  design hm := (c.design hm).mono (by gcongr)
  sends := by
    filter_upwards [c.sends] with p h
    intro _ f g z M t hm
    exact (h f g z M t hm).mono (by gcongr)

def Encloses.enlarge {x : D → G σ s ℤ} {y : U → G σ s ℤ} {u : I → D → G σ s ℤ}
    (c : Encloses R P y L b x u h e) (hh : h ≤ h') (he : e ≤ e') :
    Encloses R P y L b x u h' e' where
  actual := c.actual.enlarge hh.1 he
  proxy i := (c.proxy i).enlarge hh.2 he
  sim i := c.sim i

def Frame.enlarge (F : Frame R P D U L b lo hi Y K hp ep h e)
    (hhp : hp ≤ hp') (hep : ep ≤ ep') (hh : h ≤ h') (he : e ≤ e') :
    Frame R P D U L b lo hi Y K hp' ep' h' e' where
  source := F.source
  target := F.target
  source_even := F.source_even
  target_even := F.target_even
  pre := F.pre
  pre_works := F.pre_works.mono hhp hep
  enclose hx := (F.enclose hx).map fun c => c.enlarge hh he

theorem log_card_prod (D E : Type) [Fintype D] [Fintype E] [Nonempty D] [Nonempty E] :
    log (Fintype.card (D × E)) = log (Fintype.card D) + log (Fintype.card E) := by
  rw [Fintype.card_prod,Nat.cast_mul]
  exact log_mul (by positivity) (by positivity)

theorem log_prod_nat {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    log ((m*n:ℕ):ℝ) = log m + log n := by
  rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]

namespace Window
variable [CharZero R] {w : Window P} {T Z : ℝ} {d₀ d₁ d₂ : ℕ}
  {h₀ h₁ v : ℝ × ℝ} {r₀ r₁ r : ℝ}

theorem budget (D : Type) [Fintype D] [Nonempty D]
    (hr : w.Room L K) (ht : 0 ≤ T) (ht' : T ≤ w.B)
    (hs : radius T ≤ w.M) (hy : 0 ≤ Y) (hy' : Y ≤ Z)
    (a : (simple R P).Shuttle (box : Level σ s lo → Γ σ s)
      (box : Level σ s hi → Γ σ s) h₀ r₀ d₀)
    (b₀ : (simple R P).Shuttle (box : Level σ s hi → Γ σ s)
      (box : w.H → Γ σ s) h₁ r₁ d₁)
    (c : (w.route R L).Shuttle (box : Level σ s T → Γ σ s)
      (box : Level σ s Z → Γ σ s) v r d₂)
    {limit : ℝ} (hd : log d₀ + log d₁ + log d₂ + log (Fintype.card w.Pad) ≤ limit)
    (hhp : h₀.1 ≤ hp) (hep : r₀ ≤ ep) (hh : w.price h₁.1 v ≤ h) (he : w.leak r₁ T Y Z r ≤ e) :
    ∃ (U : Type) (_ : Fintype U) (_ : Nonempty U),
      log (Fintype.card U) ≤ limit + log (Fintype.card D) ∧
      Nonempty (Frame R P D U L w.b lo hi Y K hp ep h e) := by
  let E := Fin (d₀*d₁*d₂)
  have hd₁ : 0 < d₀*d₁ := Nat.mul_pos a.pos b₀.pos
  have hd₂ : 0 < d₀*d₁*d₂ := Nat.mul_pos hd₁ c.pos
  let : NeZero (d₀*d₁*d₂) := ⟨hd₂.ne'⟩
  refine ⟨Deck E D w.Pad, inferInstance, inferInstance, ?_, ?_⟩
  · unfold Deck E
    rw [log_card_prod, log_card_prod, Fintype.card_fin,log_prod_nat hd₁ c.pos,
      log_prod_nat a.pos b₀.pos]
    linarith
  · refine (make_frame D hr ht ht' hs hy hy' a b₀ c (E:=E) ?_ ?_ ?_).map
      (fun F => F.enlarge hhp hep hh he)
    · simp only [Deck,E,Fintype.card_prod,Fintype.card_fin]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_right ..) _) _) _
    · simp only [Deck,E,Fintype.card_prod,Fintype.card_fin]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _) _
    · rw [show Fintype.card E = d₀*d₁*d₂ from Fintype.card_fin _]
      exact dvd_mul_left ..

end Window
end Singmaster.Transport
end

end Src302
