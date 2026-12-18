import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer014
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer020
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer021
import Conjectures.Cuts.Refuteca528c7d7310f475d6e84917.Outer022
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Adapted from famininoo/singmaster-lean (commit d645e6b0d695ce6121d4e5594a84c00d60c6ecdd),
Apache-2.0. Also carries upstream adaptations from openai/math (d8a83e95, Apache-2.0)
and razeghi71/SingmasterBounds (6bbbb938, Copyright 2026 Mohammad Razeghi, Apache-2.0).
Changes: packed and adapted for v4.36.0 and static guard compliance.
-/

section Src210

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

variable {K X Y : Type} [Field K] [NumberField K] [Finite X] [Finite Y] {H : ColdPrice K}
open Real

omit [NumberField K] in
theorem archEu_bound (v : InfinitePlace K) {T : X → K} {b : ℝ}
    (hn : T ≠ 0) (hb : ∀ x, v (T x) ≤ exp b) :
    log (Price.archEu v T) ≤ b + log (Nat.card X) / 2 := by
  apply (log_le_iff_le_exp (Price.archEu_pos v hn)).mpr
  let := Fintype.ofFinite X
  rw [Price.archEu, finsum_eq_sum_of_fintype]
  refine sqrt_le_iff.mpr ⟨(exp_pos _).le, ?_⟩
  calc
    _ ≤ ∑ _x : X, exp b ^ 2 := Finset.sum_le_sum fun x _ =>
      pow_le_pow_left₀ (v.val.nonneg _) (hb x) _
    _ = Nat.card X * exp b ^ 2 := by simp [Nat.card_eq_fintype_card]
    _ ≤ exp (log (Nat.card X)) * exp b ^ 2 :=
      mul_le_mul_of_nonneg_right (le_exp_log _) (sq_nonneg _)
    _ = exp (b + log (Nat.card X) / 2) ^ 2 := by
      simp only [sq, ← exp_add]
      congr 1
      ring

theorem arch_bound {T : X → K} {b : ℝ} (hn : T ≠ 0)
    (hb : ∀ v : InfinitePlace K, ∀ x, v (T x) ≤ exp b) :
    Price.arch T ≤ b + log (Nat.card X) / 2 := by
  unfold Price.arch
  calc
    _ ≤ ∑ v : InfinitePlace K, (Place.inf v).weight * (b + log (Nat.card X) / 2) :=
      Finset.sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (archEu_bound v hn (hb v)) (Place.inf v).weight_pos.le
    _ = _ := by rw [← Finset.sum_mul, Place.sum_weight_inf, one_mul]

omit [Finite X] in
theorem arch_all_places {T : X → K} {b : ℝ}
    (hi : ∀ x, IsIntegral ℤ (T x))
    (hb : ∀ v : InfinitePlace K, ∀ x, v (T x) ≤ exp b) :
    ∀ v : Place K, ∀ x, v.abv (T x) ≤ exp (Gauge.arch v b) := by
  rintro (v|v) x
  · rw [Gauge.arch_eq ((Gauge.isArch_place _).mpr (Place.isInf_inf _))]
    exact hb v x
  · rw [Gauge.arch_eq_zero ((Gauge.isArch_place _).not.mpr (Place.not_isInf_fin _)), exp_zero]
    exact v.abv_le_one ⟨T x, hi x⟩

end Singmaster.Price
end

end Src210

section Src211

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real

variable {X A B K : Type} [Field K] [NumberField K] [Finite X]
  [Fintype A] [Finite B] {L : Layout Plane X} {M : Plane}
  {u : A → X → K} {c e : B → X → K} {s : Finset Plane}
  {H : ColdPrice K}

lemma word_size (X : Type) [Nonempty X] [Finite X] {m : ℕ} (hm : 0 < m) :
    log (Nat.card (Fin m × (Fin m → X))) = log m + m * log (Nat.card X) := by
  have hx : (Nat.card X : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.cast_mul, Nat.cast_pow,
    log_mul (by positivity) (pow_ne_zero _ hx), log_pow]

omit [Finite X] [Fintype A] [Finite B] in
lemma word_entries {v : Place K} {α γ : ℝ}
    (hα : 0 ≤ α) (hu : ∀ i x, v.abv (u i x) ≤ exp α)
    (hc : ∀ j x, v.abv (c j x) ≤ exp γ) (m : ℕ) :
    ∀ z, v.abv (markedTensor m (stack u (0 : B → X → K)) (stack (0 : A → X → K) c) z)
        ≤ exp (γ + m * α) :=
  markedTensor_abv m hα
    (fun _ => stack_bound hu (fun _ _ => by simpa using (exp_pos α).le))
    (fun _ => stack_bound (fun _ _ => by simpa using (exp_pos γ).le) hc)

theorem Coherent.word (hH : Coherent H) {m : ℕ} {ζ h α γ : ℝ} {g : Place K → ℝ}
    (hL : L.supp ⊆ s) (hM : M ∈ s)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hb : 16 ≤ ζ * h)
    (hn : log (Nat.card (Fin m × (Fin m → (Tag A B × X)))) ≤ ζ * h / 8)
    (hα : 0 ≤ α) (hγ : γ + m * α ≤ 10 * h)
    (hu : ∀ v : Place K, ∀ i x, v.abv (u i x) ≤ exp (Gauge.arch v α))
    (hc : ∀ v : Place K, ∀ j x, v.abv (c j x) ≤ exp (Gauge.arch v γ))
    (hg : Gauge.Light g) (havg : Gauge.mean g + m * α ≤ -ζ * h / 2)
    (hsmall : ∀ v : Place K,
       (∀ j x, v.abv (c j x) ≤ exp (g v)) ∨ (∀ j x, v.abv (e j x) ≤ exp (g v)))
    (hprice : m * (H.real (stackL L M A B) (stack u (c - e)) -
      H.real (stackL L M A B) (stack u 0)) ≤ 1) :
    H.val (wave (stackL L M A B) M m)
      (markedTensor m (stack u (0 : B → X → K)) (stack (0 : A → X → K) c)) ≤
      ↑(m * H.real (stackL L M A B) (stack u 0) + (1 + 300 * (Flat.width s + 1) / ζ)) := by
  have had := hg.add (Gauge.light_arch (P := Place K) ((m:ℝ) * α))
  have hav : Gauge.mean (fun v => g v + Gauge.arch v ((m:ℝ) * α)) ≤ -ζ * h / 2 := by
    rw [Gauge.mean_add hg (Gauge.light_arch _), Gauge.mean_arch]
    exact havg
  rw [← add_assoc, mul_comm 300]
  refine hH.menu ⟨M,hM⟩ (wave_supp _ (stackL_supp A B hL hM) hM)
    hζ hζ' hb hn had hav ?_ ?_
  · intro v z
    refine (word_entries (Gauge.arch_nonneg v hα) (hu v) (hc v) m z).trans
      (exp_le_exp.mpr ?_)
    rw [← Gauge.arch_const_mul, ← Gauge.arch_add]
    exact Gauge.arch_mono _ hγ
  intro v
  obtain ⟨r, hr, hE⟩ : ∃ r : B → X → K, (c = r ∨ c - r = c - e) ∧
      ∀ j x, v.abv (r j x) ≤ exp (g v) := by
    rcases hsmall v with h|h
    · exact ⟨c, Or.inl rfl, h⟩
    · exact ⟨e, Or.inr rfl, h⟩
  refine ⟨markedTensor m (stack u 0) (stack 0 c - stack 0 r), ?_, ?_⟩
  · exact (marked_stack_diff H m hr).trans (WithBot.coe_le_coe.mpr (by
      simpa only [mul_sub, sub_le_iff_le_add', add_comm] using hprice))
  · rw [markedTensor_sub, sub_sub_cancel, Gauge.arch_const_mul]
    exact word_entries (Gauge.arch_nonneg v hα) (hu v) hE m

omit [Finite X] [Fintype A] [Finite B] in

theorem two_probe_menu {N : ℕ} (hn : N ≠ 0) {β : ℝ}
    (hc : ∀ v : InfinitePlace K, ∀ j x, v (c j x) ≤ exp β)
    (he : ∀ j x, ∃ z : 𝓞 K, e j x = (N : K) * z) :
    ∃ g : Place K → ℝ, Gauge.Light g ∧ Gauge.mean g = β - log N ∧
      ∀ v : Place K, (∀ j x, v.abv (c j x) ≤ exp (g v)) ∨
        (∀ j x, v.abv (e j x) ≤ exp (g v)) := by
  have hlog : Gauge.Light (fun v : Place K => log (v.abv (N : K))) :=
    Place.hasFiniteSupport_log _
  refine ⟨fun v => log (v.abv (N : K)) + Gauge.arch v (β - log N),
    hlog.add (Gauge.light_arch _), ?_, ?_⟩
  · rw [Gauge.mean_add hlog (Gauge.light_arch _), Gauge.mean_arch, Gauge.mean_place,
      Place.product_formula, zero_add]
  dsimp only
  rintro (v|v)
  · left
    intro j x
    rw [Gauge.arch_eq ((Gauge.isArch_place _).mpr (Place.isInf_inf _)),
      show (Place.inf v).abv (N : K) = N from v.map_natCast _, add_sub_cancel]
    exact hc v j x
  right
  intro j x
  obtain ⟨z,hz⟩ := he j x
  have hp : 0 < (Place.fin v).abv (N : K) :=
    (Place.fin v).abv.pos (Nat.cast_ne_zero.mpr hn)
  rw [hz, map_mul, Gauge.arch_eq_zero ((Gauge.isArch_place _).not.mpr
    (Place.not_isInf_fin _)), add_zero, exp_log hp]
  exact mul_le_of_le_one_right hp.le (v.abv_le_one _)

theorem Coherent.word_of_divisible (hH : Coherent H) {m m₀ N : ℕ}
    {ζ h α β : ℝ} (hm : m ≤ m₀)
    (hL : L.supp ⊆ s) (hM : M ∈ s)
    (hζ : 0 < ζ) (hζ' : ζ ≤ 1) (hb : 16 ≤ ζ * h)
    (hn : log (Nat.card (Fin m × (Fin m → (Tag A B × X)))) ≤ ζ * h / 8)
    (hα : 0 ≤ α) (hβ : β + m₀ * α ≤ 10 * h)
    (hi : ∀ i x, IsIntegral ℤ (u i x)) (hj : ∀ j x, IsIntegral ℤ (c j x))
    (hu : ∀ v : InfinitePlace K, ∀ i x, v (u i x) ≤ exp α)
    (hc : ∀ v : InfinitePlace K, ∀ j x, v (c j x) ≤ exp β)
    (hnz : N ≠ 0) (he : ∀ j x, ∃ z : 𝓞 K, e j x = (N : K) * z)
    (havg : β - log N + m₀ * α ≤ -ζ * h / 2)
    (hprice : m₀ * (H.real (stackL L M A B) (stack u (c - e)) -
      H.real (stackL L M A B) (stack u 0)) < 1) :
    H.val (wave (stackL L M A B) M m)
      (markedTensor m (stack u (0 : B → X → K)) (stack (0 : A → X → K) c)) ≤
      ↑(m * H.real (stackL L M A B) (stack u 0) + (1 + 300 * (Flat.width s + 1) / ζ)) := by
  obtain ⟨g,hg,hmean,hsmall⟩ := two_probe_menu hnz hc he
  have hm' : (m:ℝ) ≤ m₀ := by exact_mod_cast hm
  have hcost := mul_le_mul_of_nonneg_right hm' hα
  refine hH.word hL hM hζ hζ' hb hn hα ((add_le_add le_rfl hcost).trans hβ)
    ?_ ?_ hg (by rw [hmean]; exact (add_le_add le_rfl hcost).trans havg) hsmall ?_
  · exact fun v i => arch_all_places (hi i) (fun w => hu w i) v
  · exact fun v j => arch_all_places (hj j) (fun w => hc w j) v
  · by_cases h : 0 ≤ H.real (stackL L M A B) (stack u (c - e)) -
        H.real (stackL L M A B) (stack u 0)
    · exact (mul_le_mul_of_nonneg_right hm' h).trans hprice.le
    · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (not_le.mp h).le).trans zero_le_one

end Singmaster.Price
end

end Src211

section Src212

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open MvPolynomial Real

variable {X A B σ R H₀ : Type} [CommRing R]

def jet (z : A → σ → R) (ord : H₀ → σ →₀ ℕ) (w : A → X → R)
    (F : X → MvPolynomial σ R) (i : A × H₀) (x : X) : R :=
  w i.1 x * (translate (z i.1) (F x)).coeff (ord i.2)

lemma jet_sub (z : A → σ → R) (ord : H₀ → σ →₀ ℕ) (w : A → X → R)
    (F G : X → MvPolynomial σ R) :
    jet z ord w F - jet z ord w G = jet z ord w (F - G) := by
  funext i x
  simp [jet,mul_sub]

lemma jet_map {R' : Type} [CommRing R'] (f : R →+* R')
    (z : A → σ → R) (ord : H₀ → σ →₀ ℕ) (w : A → X → R)
    (F : X → MvPolynomial σ R) (i : A × H₀) (x : X) :
    f (jet z ord w F i x) =
      jet (fun j u => f (z j u)) ord (fun j y => f (w j y))
        (fun y => MvPolynomial.map f (F y)) i x := by
  simp only [jet,map_mul,← coeff_map,map_translate]
  rfl

variable {K : Type} [Field K] [NumberField K]

def castRows (t : A → X → 𝓞 K) : A → X → K := fun i x => (t i x : K)

omit [NumberField K] in
lemma castRows_ne {t : A → X → 𝓞 K} (ht : t ≠ 0) : castRows t ≠ 0 := by
  intro h
  apply ht
  funext i x
  exact Subtype.ext (congrFun (congrFun h i) x)

omit [NumberField K] in
lemma int_stack (u : A → X → 𝓞 K) (d : B → X → 𝓞 K) :
    ∀ x, IsIntegral ℤ (stack (castRows u) (castRows d) x) := by
  rintro ⟨_|(i|j),x⟩
  · exact isIntegral_zero
  · exact (u i x).property
  · exact (d j x).property

variable [Finite X] [Fintype A] [Finite B] [Finite H₀]
  {L : Layout Plane X} {M : Plane} {H : ColdPrice K}

theorem Coherent.cheap_taylor (hH : Coherent H) {P : Finset Nat.Primes}
    {s : Finset Plane} {m a : ℝ} {J q n : ℕ}
    (S : Finset (σ →₀ ℕ)) (hS : ∀ i : σ →₀ ℕ, i.degree ≤ J → i ∈ S)
    (ord : H₀ → σ →₀ ℕ) (hn : ∀ h, n ≤ q * (J + 1 - (ord h).degree))
    (z : A → σ → 𝓞 K) (x₀ : B → σ → 𝓞 K)
    (U : A → X → 𝓞 K) (V : B → X → 𝓞 K)
    (F : X → MvPolynomial σ (𝓞 K))
    (hm : 1 ≤ m) (ha : 0 < a)
    (hL : L.supp ⊆ s) (hM : M ∈ s) (hw : 0 < Flat.width s)
    (hgap : 2 * m^2 * (2 * Flat.width s ^ 2 + 1) *
      Price.arch (stack (castRows (jet z (fun h : ↥S => h.val) U F))
        (castRows (jet x₀ ord V F))) < a * P.card)
    (hd : jet x₀ ord V F ≠ 0)
    (hplaces : ∀ v : FinPlace K, v.resPrime ∈ P →
      a ≤ n * log v.resPrime.val ∧ ∀ b : B, ∃ i : A, ∃ c : 𝓞 K,
        (∀ j, x₀ b j - z i j ∈ (v.asIdeal ^ v.e)^q) ∧
        (∀ x, V b x - U i x * c ∈ (v.asIdeal ^ v.e)^n)) :
    let W := stackL L M (A × ↥S) (B × H₀)
    let u := castRows (jet z (fun h : ↥S => h.val) U F)
    let d := castRows (jet x₀ ord V F)
    stack u (0 : (B × H₀) → X → K) ≠ 0 ∧
      m * (H.real W (stack u d) - H.real W (stack u 0)) < 1 := by
  classical
  refine hH.cheap_stack hm ha hL hM hw hgap (int_stack _ _) (castRows_ne hd) ?_
  intro v hv
  obtain ⟨hlog,h⟩ := hplaces v hv
  choose r c h₁ h₂ using h
  let g (b : B × H₀) (_ : X) := rowCoeff S z x₀ r c b.1 (ord b.2)
  refine ⟨fun b x i => (g b x i : K), fun _ _ _ _ _ => rfl, ?_⟩
  rintro ⟨b,hb⟩ x
  exact rows_error_of_mem (v := v) (n := n)
    (d := jet x₀ ord V F) (u := jet z (fun h : ↥S => h.val) U F)
    (g := g) (b,hb) x (weighted_mod (v.asIdeal ^ v.e) S hS z x₀ r c b
      (ord hb) (hn hb) (h₁ b) (fun i => U i x) (V b x) (h₂ b x) (F x)) hlog

end Singmaster.Price
end

end Src212

section Src213

noncomputable section
namespace Singmaster.Price
open NumberField OAI.NumberTheory.Transcendence Arith Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.ABC Cost
open Filter

open Real MvPolynomial
open scoped Classical

variable {K α D E δ A B X σ R I₁ I₂ I₃ I₄ H₀ : Type} [Field K] [CommRing R]

def corners (v₁ : I₁ → MvPolynomial σ R) (v₂ : I₂ → MvPolynomial σ R)
    (v₃ : I₃ → MvPolynomial σ R) (v₄ : I₄ → MvPolynomial σ R)
    (r : I₁ × I₂ × I₃ × I₄) :=
  v₁ r.1 * (v₂ r.2.1 * (v₃ r.2.2.1 * v₄ r.2.2.2))

lemma corners_pure {S : Type} (a b c d : S) (u : R →+* K) (z : σ → K)
    (v₁ : I₁ → MvPolynomial σ R) (v₂ : I₂ → MvPolynomial σ R)
    (v₃ : I₃ → MvPolynomial σ R) (v₄ : I₄ → MvPolynomial σ R) :
    (maskL a b c d I₁ I₂ I₃ I₄).Pure (fun r =>
      eval z (MvPolynomial.map u (corners v₁ v₂ v₃ v₄ r))) := by
  have pure {Y : Type} (e : S) (v : Y → MvPolynomial σ R) :
      (Layout.atom e Y).Pure (fun i => eval z (MvPolynomial.map u (v i))) :=
    Layout.At.pure (s := e) (fun i j h => congrArg (fun y => eval z (MvPolynomial.map u (v y))) (h rfl))
  exact ((pure a v₁).tmul ((pure b v₂).tmul ((pure c v₃).tmul (pure d v₄)))).congr
    (fun x => by simp only [tmul_apply,corners,map_mul])

def maskJet (z : A → σ → R) (ord : H₀ → σ →₀ ℕ)
    (f : D → α) (g : E → δ) (B : A → Matrix E D R)
    (F : X → MvPolynomial σ R) : A × H₀ → (α × D × E × δ) × X → R :=
  jet z ord (fun i x => maskCarrier f g (B i) x.1) (fun x => F x.2)

def extendZero {V : Type} [Zero V] (F : A → V) : Tag A B → V
  | some (.inl i) => F i
  | _ => 0

lemma maskL_supp {S : Type} {a b c d : S} {s : Set S}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hd : d ∈ s)
    (α D E δ : Type) : (maskL a b c d α D E δ).supp ⊆ s :=
  (Layout.supp_prod ..).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr ha))
    ((Layout.supp_prod ..).trans (Set.union_subset
      ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hb))
      ((Layout.supp_prod ..).trans (Set.union_subset
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hc))
        ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hd)))))))

abbrev cornerL (l G t : ℝ) (I₁ I₂ I₃ I₄ : Type) :=
  maskL (coords l G t .L) (coords l G t .L') (coords l G t .T') (coords l G t .T)
    I₁ I₂ I₃ I₄

lemma cornerL_supp (l G t : ℝ) (I₁ I₂ I₃ I₄ : Type) :
    (cornerL l G t I₁ I₂ I₃ I₄).supp ⊆ ↑(rect l G t) := by
  apply maskL_supp <;> simp [coords,rect]

variable [Finite α] [Finite D] [Finite E] [Finite δ] [Finite A] [Finite X]
  [Nonempty α] [Nonempty D] [Nonempty δ] [Finite H₀] [Infinite K]

theorem cheapU_jet (P : PlanePrice (trivAV K)) (u : R →+* K)
    {l G t : ℝ} (hl : 0 ≤ l) (hG : 0 ≤ G) (ht : 0 ≤ t)
    {L : Layout Plane X} (hL : L.supp ⊆ ↑(rect l G t)) (f : D → α) (g : E → δ)
    (z : A → σ → R) (ord : H₀ → σ →₀ ℕ) (B : A → Matrix E D R)
    (F : X → MvPolynomial σ R) (B' : Type) [Finite B']
    (hv : ∀ y : σ → K, L.Pure (fun r => eval y (MvPolynomial.map u (F r))))
    (S : Finset (σ →₀ ℕ)) (hS : ∀ r, (F r).support ⊆ S)
    {d n : ℝ} (hd : log S.card ≤ d + n) :
    P.val (stackL ((carry l G t α D E δ).prod L) (coords l G t .M) (A × H₀) B')
      (u ∘ stack (maskJet z ord f g B F) (0 : B' → (α × D × E × δ) × X → R)) ≤
    ↑(costAt l G t (log (Nat.card α)) (log (Nat.card D)) (log (Nat.card δ)) +
      (l + G + t) * d + (l + G + t) * n) := by
  obtain ⟨J,hJ,node,c,hcard,he⟩ := interpolation K S
  have hj : log (Fintype.card J) ≤ d + n := by
    by_cases h0 : Fintype.card J = 0
    · simpa [h0] using (log_natCast_nonneg S.card).trans hd
    exact (log_le_log (by positivity) (by exact_mod_cast hcard)).trans hd
  let V (j : J) (r : X) := eval (node j) (MvPolynomial.map u (F r))
  let w (i : A × H₀) := (B i.1).map u
  let Q (i : A × H₀) (r : X) := u ((translate (z i.1) (F r)).coeff (ord i.2))
  let C' (i : A × H₀) := c (u ∘ z i.1) (ord i.2)
  have hi (i : Tag (A × H₀) B') (r : X) : extendZero Q i r =
    ∑ j, extendZero C' i j * V j r := by
    rcases i with _| (i|k)
    · simp [extendZero]
    · simp only [extendZero,Q,←coeff_map,map_translate,C',V]
      exact he _ _ _ ((support_map_subset ..).trans (hS r))
    · simp [extendZero]
  have h := cheapU P hl hG ht hL f g (extendZero (B := B') w)
    (extendZero Q) _ V (fun j => hv (node j)) hi hj
  have hEq : (u ∘ stack (maskJet z ord f g B F) (0 : B' → (α × D × E × δ) × X → R)) =
      (fun (i,x,r) => maskCarrier f g (extendZero (B := B') w i) x * extendZero Q i r) := by
    funext ⟨i,x,r⟩
    rcases i with _| (i|k) <;> simp [extendZero,w,Q,stack,maskJet,jet]
  rw [hEq]
  exact h

end Singmaster.Price
end

end Src213

section Src214

noncomputable section
namespace Singmaster.Roots
open MvPolynomial Finset
open Probes
open scoped Classical

variable {R S : Type} [CommRing R] [CommRing S]
variable {k r J B C₀ T : ℕ} {U l : Fin 2 → ℕ} {η : ℝ}

abbrev Corner (U l : Fin 2 → ℕ) (η : ℝ) (k r B C₀ T : ℕ) :=
  Rect U k r × Rect U k r × Rect U k r × Probe l η k B C₀ T

def commonBox (l : Fin 2 → ℕ) (k B C₀ T : ℕ) :=
  rect l k (4 * (boxRate k B C₀*T))

def dimCost (k B C₀ : ℕ) (η ρ : ℝ) :=
  ⌈2/η⌉₊^2 * ((4*boxRate k B C₀+1)*⌈2/ρ⌉₊*(2*(k+5)))^(k+5)

def orderCost (k : ℕ) := (2*(k+5))^(k+5)

theorem pair_support {P Q : MvPolynomial (Vars k) R}
    (hl : ∀ i, 0 < l i) (hp : FitsRect l (boxRate k B C₀*T) P)
    (hq : FitsRect l (boxRate k B C₀*T) Q) :
    (P * Q).support ⊆ commonBox l k B C₀ T :=
  ((hp.mul hq).mono (show _ ≤ 4 * (boxRate k B C₀*T) by omega)).support hl

theorem corners_support (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i)
    (hr : r ≤ T) (ht : 0 < T)
    {P : Probe l η k B C₀ T → MvPolynomial (Vars k) R}
    (hp : ∀ u, FitsRect l (boxRate k B C₀*T) (P u)) (a : Corner U l η k r B C₀ T) :
    (Price.corners rectPoly rectPoly rectPoly P a).support ⊆ commonBox l k B C₀ T := by
  have hv := fun b : Rect U k r => fits_v (R:=R) (B:=B) (C₀:=C₀) b hU hr ht
  refine (( (hv a.1).mul ((hv a.2.1).mul ((hv a.2.2.1).mul (hp a.2.2.2))) ).mono
    (show _ ≤ 4 * (boxRate k B C₀*T) by omega)).support hl

theorem diff_support (hl : ∀ i, 0 < l i) (hU : ∀ i, U i ≤ l i)
    (hr : r ≤ T) (ht : 0 < T) (a : Corner U l η k r B C₀ T) :
    (Price.corners rectPoly rectPoly rectPoly (probe₁ (R:=R) - probe₂ J) a).support ⊆
      commonBox l k B C₀ T :=
  corners_support hl hU hr ht (fun u => (fits_probe₁ u).sub (fits_probe₂ hl u)) a

theorem card_commonBox (l : Fin 2 → ℕ) (k B C₀ T : ℕ) :
    (commonBox l k B C₀ T).card = l 0*l 1*(4*(boxRate k B C₀*T)+1)^(k+5) := by
  unfold commonBox
  rw [← Fintype.card_coe,card_rect,card_dir]

theorem support_card_le (hl : ∀ i, 0 < l i) :
    Fintype.card (Probe l η k B C₀ T) ≤ 2*(commonBox l k B C₀ T).card := by
  have sub {a : Vars k →₀ ℕ} (ha : ∀ v, a v ≤ supportWidth l k B C₀ T v) :
      a ∈ commonBox l k B C₀ T := by
    have p : FitsRect l (probeRadius k B C₀*T) (monomial a (1:ℤ)) :=
      fits_monomial fun v => (ha v).trans (width_le ..)
    have hb : probeRadius k B C₀ ≤ boxRate k B C₀ := by unfold boxRate; omega
    have hc := (p.mono ((Nat.mul_le_mul_right T hb).trans
      (Nat.le_mul_of_pos_left _ (show 0<4 by decide)))).support hl
    apply hc
    simp
  rw [Fintype.card_sum,Fintype.card_coe,Fintype.card_coe,two_mul]
  exact Nat.add_le_add
    (card_le_card fun _ ha => sub (supp₁_width ha))
    (card_le_card fun _ ha => sub (supp₂_width ha))

private theorem scale {δ : ℝ} {a b : ℕ} (hδ : 0 < δ) (ha : δ*a/2 ≤ b) :
    a ≤ ⌈2/δ⌉₊*b := by
  have h : (a:ℝ) ≤ 2/δ*b := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
    linarith
  exact_mod_cast h.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg b))

theorem order_width (k J : ℕ) :
    J+1 ≤ 2*(k+5)*(sideOrder k J+1) := by
  rw [Nat.mul_comm]
  exact (Nat.div_lt_iff_lt_mul (by omega : 0 < 2*(k+5))).mp (Nat.lt_succ_self _)

theorem order_card_le (k J : ℕ) :
    (J+1)^(k+5) ≤ orderCost k*(sideOrder k J+1)^(k+5) := by
  unfold orderCost
  rw [←mul_pow]
  exact Nat.pow_le_pow_left (order_width k J) _

theorem scaled_card {ρ : ℝ} (W : Probes.Window B C₀ k T ρ)
    (hη : 0 < η) (hU : ∀ i, η*l i/2 ≤ U i) :
    (commonBox l k B C₀ T).card ≤
      dimCost k B C₀ η ρ * Fintype.card (Dir U k (sideOrder k (order ρ T))) := by
  have hρ : 0 < ρ := pos_of_mul_pos_left (by linarith [W.large] : 0 < ρ*T) (by positivity)
  have ht := W.dim
  have hT := scale (a:=T) (b:=order ρ T) hρ (by linarith [W.margin])
  have hdim : 4*(boxRate k B C₀*T)+1 ≤
      (4*boxRate k B C₀+1)*⌈2/ρ⌉₊*(2*(k+5))*(sideOrder k (order ρ T)+1) := by
    rw [Nat.mul_assoc _ (2*(k+5)),Nat.mul_assoc (4*boxRate k B C₀+1)]
    refine (show _ ≤ (4*boxRate k B C₀+1)*T by nlinarith).trans (Nat.mul_le_mul_left _ ?_)
    exact hT.trans (Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (order_width ..)))
  rw [card_commonBox,card_dir,dimCost]
  refine (Nat.mul_le_mul (Nat.mul_le_mul (scale hη (hU 0)) (scale hη (hU 1)))
    (Nat.pow_le_pow_left hdim (k+5))).trans ?_
  rw [mul_pow]
  exact le_of_eq (by ring)

end Singmaster.Roots
end

end Src214

section Src215

noncomputable section
namespace Singmaster.Cuts
open scoped Classical Matrix Kronecker
open Matrix MvPolynomial OAI.NumberTheory.Transcendence.MatrixApprox
open Singmaster.Graph (wired)

open Probes

variable {I T D α R : Type} [Fintype I] [CommMonoid R]

def bundle (W : T → I → Matrix D D R) (t : T) : Matrix (I → D) (I → D) R :=
  .of fun y x => ∏ i, W t i (y i) (x i)

def place (f : D → α) : (I → D) → I → α := fun x => f ∘ x

def orders (k J : ℕ) : Finset (Ord (Vars k)) :=
  (Roots.box (fun _ : Vars k => J+1)).filter fun i => i.degree ≤ J

theorem mem_orders {k J : ℕ} {i : Ord (Vars k)} :
    i ∈ orders k J ↔ i.degree ≤ J := by
  rw [orders,Finset.mem_filter]
  refine and_iff_right_of_imp ?_
  intro hi
  rw [Roots.mem_box]
  intro v
  apply Nat.lt_succ_of_le
  apply le_trans _ hi
  rw [Finsupp.degree_eq_sum]
  exact Finset.single_le_sum (f:=i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)

theorem card_orders (k J : ℕ) : (orders k J).card ≤ (J+1)^(k+5) := by
  unfold orders
  apply (Finset.card_filter_le ..).trans
  rw [Roots.card_box,Finset.prod_const,Finset.card_univ,card_vars]

end Singmaster.Cuts
end

end Src215

section Src216

noncomputable section
namespace Singmaster.Roots.Timing
open Real Filter

def top (H : ℝ) : ℕ := ⌈H⌉₊
def D₀ (q t : ℕ) : ℕ := t+200*q
def CH (q t : ℕ) : ℝ := (D₀ q t:ℝ)+1
def scale (q t T : ℕ) (H : ℝ) : ℝ := CH q t*T*H
def zeta (q t : ℕ) : ℝ := 1/(100*CH q t)

def volume (n : ℕ) (B : ℝ) : ℝ := n*B
def words (X : ℝ) : ℕ := ⌈exp (100*X)⌉₊
def bits (X : ℝ) (T : ℕ) : ℕ := ⌊exp (-10*X)*T⌋₊
def count (X : ℝ) : ℕ := ⌈exp (900*X)⌉₊
def low (X : ℝ) : ℝ := exp (-400*X)
def high (X : ℝ) : ℝ := exp (-399*X)

theorem CH_pos (q t : ℕ) : 0 < CH q t := by unfold CH; positivity
theorem CH_one (q t : ℕ) : 1 ≤ CH q t := by unfold CH; simp
theorem zeta_pos (q t : ℕ) : 0 < zeta q t :=
  div_pos one_pos (mul_pos (by norm_num) (CH_pos ..))

theorem zeta_le (q t : ℕ) : zeta q t ≤ 1 := by
  rw [zeta,div_le_iff₀ (mul_pos (by norm_num) (CH_pos ..))]
  linarith [CH_one q t]

theorem zeta_scale (q t T : ℕ) (H : ℝ) :
    zeta q t * scale q t T H = T*H/100 := by
  have h := (CH_pos q t).ne'
  rw [zeta,scale]
  field_simp

theorem le_top (H : ℝ) : H ≤ (top H : ℝ) := Nat.le_ceil _

theorem top_le {H : ℝ} (h : 1 ≤ H) : (top H:ℝ) ≤ 2*H := by
  unfold top
  linarith [Nat.ceil_lt_add_one (zero_le_one.trans h)]

theorem low_pos (X : ℝ) : 0 < low X := exp_pos _
theorem high_pos (X : ℝ) : 0 < high X := exp_pos _

theorem low_lt_high {X : ℝ} (hX : 0 < X) : low X < high X :=
  exp_lt_exp.mpr (by linarith)

theorem words_pos (X : ℝ) : 0 < words X := Nat.ceil_pos.mpr (exp_pos _)
theorem count_pos (X : ℝ) : 0 < count X := Nat.ceil_pos.mpr (exp_pos _)
theorem le_words (X : ℝ) : exp (100*X) ≤ (words X:ℝ) := Nat.le_ceil _
theorem le_count (X : ℝ) : exp (900*X) ≤ (count X:ℝ) := Nat.le_ceil _

theorem words_le {X : ℝ} (hX : 0 ≤ X) : (words X:ℝ) ≤ 2*exp (100*X) :=
  top_le (one_le_exp (by positivity))

theorem count_le {X : ℝ} (hX : 0 ≤ X) : (count X:ℝ) ≤ 2*exp (900*X) :=
  top_le (one_le_exp (by positivity))
end Singmaster.Roots.Timing
end

end Src216

section Src217

noncomputable section
namespace Singmaster.Roots
open Real

structure Setup (s q t k R c₀ : ℕ) (η α β : ℝ) : Prop where
  scale : WittScale s q
  ht : 2*(200*q) ≤ t
  large : 2*cost (wElimCost s q) < t
  hs : 0 < s
  hk : 0 < k
  hc₀ : 0 < c₀
  hη : 0 < η
  hη' : η ≤ 1/4
  hηt : η*t ≤ 1/16
  hα : 0 < α
  hβ : α < β

namespace Plan
variable {ι : Type*} {k : ℕ} (D : Plan ι k)

def L := log D.N
def K : ℕ := D.l 1
def friction : ℝ := (D.K:ℝ)*log (2*D.K)
def forbidden (c₀ : ℕ) : ℕ := D.N * c₀ * D.c.natAbs * (D.S 0).bad * (D.S 1).bad

end Plan

structure Window (s q t c₀ : ℕ) (η α β ε : ℝ) {k R : ℕ} (D : Plan (Fin R) k) : Prop where
  shape : Probes.Shape s q t D.N D.a D.l D.U η
  precision : D.r = 2*s-1
  floors : ∀ i, D.U i = ⌊η*D.l i⌋₊
  lower : ∀ i, η*D.l i/2 ≤ D.U i
  big : 1 ≤ D.L
  sorted : D.l 0 < D.l 1
  injective : Function.Injective D.ℓ
  interval : ∀ j, α*D.L ≤ log (D.ℓ j) ∧ log (D.ℓ j) ≤ β*D.L
  large : ∀ j, D.K < D.ℓ j
  avoids : ∀ j, ¬ D.ℓ j ∣ D.forbidden c₀
  small : D.friction ≤ ε*D.L
  rows : ∀ i, log (2+(D.a i:ℝ)) ≤ (1+ε)*D.L / D.l i
  theta : log (2+(D.θ:ℝ)) ≤ (1/(k:ℝ)+ε)*D.L
  digit : ∀ b, log (2+(D.d b:ℝ)) ≤ (1/(k:ℝ)+ε)*D.L
  y : ∀ i u, u < D.U i →
    log (2+(trueY (D.a i) (D.l i) (D.U i) u:ℝ)) ≤ (η+ε)*D.L
  common : ∀ i, log (D.commonCap i s) ≤ ε*D.L
  truth : ∀ i, log (D.trueCap i s) ≤ (3*η+ε)*D.L
  auxiliary : ∀ j i, log (D.auxCap j i s) ≤
    ε*D.L + (4/η)*((k:ℝ)+1)*D.r*log (D.ℓ j)

end Singmaster.Roots
end

end Src217

section Src218

noncomputable section
namespace Singmaster.Roots
open Real Finset

namespace Expansion

def radix (N k : ℕ) := ⌊exp (log N / k)⌋₊ + 1
def digit (N k : ℕ) (i : Fin k) := N / radix N k ^ i.val % radix N k

theorem radix_pos (N k : ℕ) : 0 < radix N k := Nat.succ_pos _
theorem digit_lt (N k : ℕ) (i : Fin k) : digit N k i < radix N k :=
  Nat.mod_lt _ (radix_pos N k)

theorem sum_quot (N θ k : ℕ) :
    (∑ i ∈ range k, θ^i * (N / θ^i % θ)) + θ^k * (N / θ^k) = N := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,pow_succ,←Nat.div_div_eq_div_mul, add_assoc,mul_assoc (θ^k) θ,←mul_add,Nat.mod_add_div]
    exact ih

theorem radix_pow {N k : ℕ} (hN : 0 < N) (hk : 0 < k) : N < (radix N k)^k := by
  have he : exp (log N/k) < (radix N k:ℝ) := by
    rw [radix,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have h := pow_lt_pow_left₀ he (exp_pos _).le hk.ne'
  rw [←exp_nat_mul,mul_div_cancel₀ _ (by positivity),exp_log (by positivity)] at h
  exact_mod_cast h

theorem repr {N k : ℕ} (hN : 0 < N) (hk : 0 < k) :
    (∑ i : Fin k, radix N k ^ i.val * digit N k i) = N := by
  have h := sum_quot N (radix N k) k
  rw [Nat.div_eq_of_lt (radix_pow hN hk),mul_zero,add_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun i => radix N k ^ i * (N / radix N k ^ i % radix N k)) k).trans h

theorem log_radix {N k : ℕ} (hN : 0 < N) :
    log (2+(radix N k:ℝ)) ≤ log 4 + log N/k := by
  have h0 := Real.log_nonneg (by exact_mod_cast hN : 1 ≤ (N:ℝ))
  have he : 1 ≤ exp (log N/k) := Real.one_le_exp_iff.mpr (by positivity)
  have h : (radix N k:ℝ) ≤ exp (log N/k) + 1 := by
    rw [radix,Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (exp_pos _).le) _
  rw [← Real.log_exp (log N/k),←Real.log_mul (by norm_num) (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

theorem log_digit {N k : ℕ} (hN : 0 < N) (i : Fin k) :
    log (2+(digit N k i:ℝ)) ≤ log 4 + log N/k :=
  (Real.log_le_log (by positivity) (add_le_add_right
    (Nat.cast_le.mpr (digit_lt N k i).le) _)).trans (log_radix hN)

end Expansion

theorem row_power {a l N : ℕ} (ha : 2*l ≤ a) (hc : a.choose l = N) :
    (2+a)^l ≤ (2*l)^l*N := by
  have hi := Nat.pow_le_pow_left (by omega : 2+a ≤ 2*(a+1-l)) l
  rw [mul_pow] at hi
  rw [mul_pow,mul_assoc]
  apply hi.trans
  apply Nat.mul_le_mul_left
  have hh := Nat.pow_sub_le_descFactorial a l
  rw [Nat.descFactorial_eq_factorial_mul_choose,hc] at hh
  exact hh.trans (Nat.mul_le_mul_right _ (Nat.factorial_le_pow _))

theorem log_row {a l N : ℕ} (hl : 0 < l) (hN : 0 < N)
    (ha : 2*l ≤ a) (hc : a.choose l = N) :
    (l:ℝ) * log (2+a) ≤ (l:ℝ)*log (2*l)+log N := by
  have h : (2+(a:ℝ))^l ≤ (2*l)^l*(N:ℝ) := by exact_mod_cast row_power ha hc
  have hh := log_le_log (by positivity) h
  rwa [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hh

end Singmaster.Roots
end

end Src218

section Src219

noncomputable section
namespace Singmaster.Roots.Plan
open Real

variable {ι : Type*} {k s q t : ℕ} {η : ℝ} {D : Plan ι k}

structure Large (D : Plan ι k) (s q t : ℕ) (η : ℝ) : Prop where
  shape : Probes.Shape s q t D.N D.a D.l D.U η
  hη : 0 < η
  lower : ∀ i, η*D.l i/2 ≤ D.U i
  cut : s ≤ D.K
  digits : k ≤ D.K

namespace Large
variable (h : D.Large s q t η)
include h

theorem Kbig : 1200 ≤ (D.K:ℝ) :=
  by exact_mod_cast (h.shape.long.trans (h.shape.first 1) : 1200 ≤ D.l 1)

theorem realK : 4 ≤ D.K := by
  have hh : 1200 ≤ D.K := h.shape.long.trans (h.shape.first 1)
  omega

theorem Klog : 1 ≤ log (2*D.K) := by
  have h₁ : 1/2 ≤ log 2 := by
    have := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at this ⊢; exact this
  have h₂ : log 4 ≤ log (2*D.K) :=
    log_le_log (by norm_num) (by linarith [h.Kbig])
  rw [show (4:ℝ)=2^2 by norm_num,log_pow,Nat.cast_ofNat] at h₂
  linarith

theorem K_le : (D.K:ℝ) ≤ D.friction :=
  le_mul_of_one_le_right (by positivity) h.Klog

theorem log_le : log (2*D.K) ≤ D.friction :=
  le_mul_of_one_le_left (by linarith [h.Klog]) (by linarith [h.Kbig])

theorem positive : 0 < D.friction := by linarith [h.Kbig,h.K_le]

theorem col (i : Fin 2) : (D.l i:ℝ) ≤ D.K := by
  have : D.l i ≤ D.K := by
    have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl|rfl
    · exact h.shape.strict.le
    · exact le_rfl
  exact_mod_cast this

theorem inc (i : Fin 2) : (D.U i:ℝ) ≤ D.K :=
  (Nat.cast_le.mpr (h.shape.extra_le i)).trans (h.col i)

theorem len (i : Fin 2) : ((D.l i + D.U i:ℕ):ℝ) ≤ 2*D.K := by
  rw [Nat.cast_add]
  linarith [h.inc i,h.col i]

theorem log2_le : log 2 ≤ log (2*D.K) :=
  log_le_log (by norm_num) (by linarith [h.Kbig])

theorem log4_le : log 4 ≤ D.friction :=
  (log_le_log (by norm_num) (by linarith [h.Kbig] : (4:ℝ) ≤ 2*D.K)).trans h.log_le

theorem sum_bound {x y : ℝ} (hx : x ≤ D.K) (hy : y ≤ log (2*D.K)) (hx' : 0 ≤ x) :
    x * y ≤ D.friction :=
  (mul_le_mul_of_nonneg_left hy hx').trans
    (mul_le_mul_of_nonneg_right hx (by linarith [h.Klog]))

theorem row (i : Fin 2) :
    D.l i * log (2+(D.a i:ℝ)) ≤ D.L + D.friction := by
  have hh := log_row (h.shape.positive i) h.shape.value_pos (h.shape.big i) (h.shape.choose i)
  have hi : 0 < (D.l i:ℝ) := by exact_mod_cast h.shape.positive i
  have he := h.sum_bound (h.col i)
    (log_le_log (by positivity : 0 < 2*(D.l i:ℝ)) (by linarith [h.col i])) hi.le
  unfold L
  linarith

theorem power_log (i : Fin 2) :
    D.U i * log (nodeSize (D.a i) (D.U i)) ≤ η*D.L + 2*D.friction := by
  have ha : (D.l i:ℝ) ≤ D.a i := by
    exact_mod_cast (show D.l i ≤ D.a i by have := h.shape.big i;omega)
  have hum : (D.U i:ℝ) ≤ D.l i := by exact_mod_cast h.shape.extra_le i
  have hn : nodeSize (D.a i) (D.U i) ≤ 4 * (2+(D.a i:ℝ)) := by unfold nodeSize;linarith
  have ht := log_le_log (by unfold nodeSize; positivity) hn
  rw [log_mul (by norm_num) (by positivity)] at ht
  have h4 : log 4 ≤ log (2*D.K) := log_le_log (by norm_num) (by linarith [h.Kbig])
  have h8 := h.sum_bound (h.inc i) h4 (Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α:=ℝ) (D.U i))
  have h2 := mul_le_mul_of_nonneg_right (h.shape.increments i)
    (log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) (D.a i)] : 1 ≤ 2+(D.a i:ℝ)))
  have h3 := mul_le_mul_of_nonneg_left (h.row i) h.hη.le
  have h4 := mul_le_mul_of_nonneg_right (show η ≤ 1 by linarith [h.shape.hη']) h.positive.le
  linarith

theorem log_one_le {n : ℕ} (hn : (n:ℝ) ≤ D.K) :
    log (1+(n:ℝ)) ≤ log (2*D.K) :=
  log_le_log (by positivity) (by linarith [h.Kbig])

theorem clog : log D.c ≤ 2*D.friction := by
  have hb := log_le_log (zero_lt_one.trans_le D.c_one) D.c_bound
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow] at hb
  have hi (i : Fin 2) := h.sum_bound (h.inc i) (h.log_one_le (h.inc i)) (Nat.cast_nonneg _)
  linarith [hi 0,hi 1]

theorem square_log {x : ℝ} (hx : 0 < x) (hx' : x ≤ 12*D.K) :
    log x ≤ 2 * log (2*D.K) := by
  have hh := log_le_log hx (by nlinarith [h.Kbig] : x ≤ (2*(D.K:ℝ))^2)
  rwa [Real.log_pow,Nat.cast_ofNat] at hh

theorem common (i : Fin 2) :
    log (D.commonCap i s) ≤ 4*D.friction := by
  rw [D.log_commonCap]
  have hh : (s:ℝ) ≤ D.K := by exact_mod_cast h.cut
  have ht := h.square_log (by positivity : 0 < 2+8*(D.U i:ℝ)+s)
    (by linarith [h.Kbig,h.inc i])
  linarith [h.log_le,h.clog]

theorem truth (i : Fin 2) :
    log (D.trueCap i s) ≤ 3*η*D.L + 11*D.friction := by
  rw [D.log_trueCap]
  have ht := h.sum_bound (h.col i) (h.log_one_le (h.col i)) (Nat.cast_nonneg _)
  linarith [h.common i,h.power_log i]

theorem ordinate (i : Fin 2) {u : ℕ} (hu : u < D.U i) :
    log (2 + (trueY (D.a i) (D.l i) (D.U i) u:ℝ)) ≤ η*D.L + 4*D.friction := by
  let y := trueY (D.a i) (D.l i) (D.U i) u
  have hy : 1 ≤ (y:ℝ) := by exact_mod_cast (trueY_pos (u:=u) (D.ha i))
  have hn : (D.a i:ℝ)+D.U i ≤ nodeSize (D.a i) (D.U i) := by
    unfold nodeSize; linarith [Nat.cast_nonneg (α:=ℝ) (D.U i)]
  have hb : (y:ℝ) ≤ (1+(D.l i:ℝ))^D.l i * nodeSize (D.a i) (D.U i)^D.U i := by
    have hh : (y:ℝ) ≤ (D.l i:ℝ)^D.l i * ((D.a i:ℝ)+D.U i)^D.U i :=
      by exact_mod_cast trueY_le hu.le
    exact hh.trans (mul_le_mul (pow_le_pow_left₀ (by positivity) (by simp) _)
      (pow_le_pow_left₀ (by positivity) hn _) (by positivity) (by positivity))
  have hp := log_le_log (zero_lt_one.trans_le hy) hb
  rw [log_mul (by positivity) (by unfold nodeSize;positivity),log_pow,log_pow] at hp
  have hh := log_le_log (by positivity : 0 < 2+(y:ℝ)) (by linarith : 2+(y:ℝ) ≤ 4*y)
  rw [log_mul (by norm_num) (by positivity)] at hh
  have ht := h.sum_bound (h.col i) (h.log_one_le (h.col i)) (Nat.cast_nonneg _)
  change log (2+(y:ℝ)) ≤ _
  linarith [h.log4_le,h.power_log i]

theorem ratio (i : Fin 2) : ((D.l i + D.U i:ℕ):ℝ) / D.U i ≤ 4/η := by
  have hu : 0 < (D.U i:ℝ) := by exact_mod_cast D.hU i
  rw [div_le_div_iff₀ hu h.hη,Nat.cast_add]
  have h₀ := mul_le_mul_of_nonneg_right
    (show (D.U i:ℝ) ≤ D.l i by exact_mod_cast h.shape.extra_le i) h.hη.le
  linarith [h.lower i]

theorem auxiliary (j : ι) (i : Fin 2) :
    log (D.auxCap j i s) ≤ 20*D.friction + (4/η)*((k:ℝ)+1)*D.r*log (D.ℓ j) := by
  rw [D.log_auxCap]
  let m : ℝ := ((D.l i+D.U i:ℕ):ℝ)
  have hm : m ≤ 2*D.K := h.len i
  have h1 := h.square_log (by unfold m;positivity : 0 < 2+m+6*D.U i)
    (by linarith [h.Kbig,h.inc i])
  have h2 := h.square_log (by positivity : 0 < 1+3*(D.U i:ℝ))
    (by linarith [h.Kbig,h.inc i])
  have hk := h.log_one_le (by exact_mod_cast h.digits : (k:ℝ) ≤ D.K)
  have ht : log (2+m+6*D.U i) + (log 2 + (2*log (1+3*(D.U i:ℝ)) + log (1+(k:ℝ))))
      ≤ 8*log (2*D.K) := by linarith [h.log2_le]
  have hmt := mul_le_mul_of_nonneg_left ht (by unfold m;positivity : 0 ≤ m)
  have hmul : m*(8*log (2*D.K)) ≤ 16*D.friction := by
    unfold friction
    linarith [mul_le_mul_of_nonneg_right hm (zero_le_one.trans h.Klog)]
  let C := ((k:ℝ)+1)*D.r*log (D.ℓ j)
  have hC : 0 ≤ C := by
    have hj := log_nonneg (by exact_mod_cast (D.hp j).one_lt.le : 1 ≤ (D.ℓ j:ℝ))
    unfold C
    positivity
  have hlast : m * (C / D.U i) ≤ 4/η * C := by
    rw [←mul_div_assoc,mul_comm m,mul_div_assoc,mul_comm C]
    exact mul_le_mul_of_nonneg_right (h.ratio i) hC
  change log _ + m * (log (2+m+6*D.U i) + (log 2 +
    (2 * log (1 + 3*(D.U i:ℝ)) + log (1+(k:ℝ)) + C/D.U i))) ≤ _
  unfold C at *
  linarith [h.common i]

theorem bad_log (i : Fin 2) (he : 32 * D.friction ≤ D.L) :
    log (D.S i).bad ≤ 20 * D.L^2 := by
  have hN : 0 < D.L := by linarith [h.positive]
  have hp : 0 < ((D.S i).bad:ℝ) := by exact_mod_cast (D.S i).bad_pos
  have hh := log_le_log hp (D.bad_bound i (D.true_size i s))
  rw [log_pow,Nat.cast_mul,Nat.cast_ofNat] at hh
  apply hh.trans
  have ha : log (D.trueCap i s) ≤ 2 * D.L := by
    linarith [h.truth i,mul_le_mul_of_nonneg_right h.shape.hη' hN.le,h.positive]
  have hb : (D.U i:ℝ) ≤ D.L := by linarith [h.inc i,h.K_le,h.positive]
  have hx := mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 10*(D.U i:ℝ))
  linarith [mul_le_mul_of_nonneg_right hb hN.le]

theorem forbidden_pos {c₀ : ℕ} (hc₀ : 0 < c₀) : 0 < D.forbidden c₀ :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h.shape.value_pos hc₀)
    (Int.natAbs_pos.mpr D.c_pos.ne')) (D.S 0).bad_pos) (D.S 1).bad_pos

theorem forbidden_bound {c₀ : ℕ} (hc₀ : 0 < c₀) (hc : log c₀ ≤ D.L)
    (hL : 50 ≤ D.L) (he : 32 * D.friction ≤ D.L) : log (D.forbidden c₀) ≤ D.L^3 := by
  have h₀ := (D.S 0).bad_pos
  have h₁ := (D.S 1).bad_pos
  have hn := h.shape.value_pos
  have hc' : 0 < (D.c:ℝ) := zero_lt_one.trans_le D.c_one
  have hcast : (D.c.natAbs:ℝ) = D.c := by
    rw [←Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,Int.cast_abs,abs_of_pos hc']
  simp only [forbidden,Nat.cast_mul,hcast]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity)]
  have hhigh := mul_le_mul_of_nonneg_right hL (sq_nonneg D.L)
  change D.L + log c₀ + log D.c + _ + _ ≤ _
  nlinarith [h.clog,h.bad_log 0 he,h.bad_log 1 he]

end Large
end Singmaster.Roots.Plan
end

end Src219

section Src220

noncomputable section
namespace Singmaster.Roots
open Finset Filter Real

theorem prime_count_upper {Z : ℕ} (hZ : 0 < Z) :
    (Z.primeFactors.card:ℝ) * log 2 ≤ log Z := by
  have hh : 2^Z.primeFactors.card ≤ Z := by
    calc
      _ = ∏ _p ∈ Z.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ Z.primeFactors, p :=
        prod_le_prod₀ (fun p _ => Nat.zero_le _) (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
      _ ≤ Z := Nat.le_of_dvd hZ (Nat.prod_primeFactors_dvd Z)
  have h := log_le_log (by positivity : 0 < (2:ℝ)^Z.primeFactors.card)
    (by exact_mod_cast hh : (2:ℝ)^Z.primeFactors.card ≤ Z)
  rwa [Real.log_pow] at h

theorem central_bound {m : ℕ} (hm : 0 < m) :
    Nat.centralBinom m ≤ (2*m)^(Nat.centralBinom m).primeFactors.card := by
  calc
    _ = ∏ p ∈ (Nat.centralBinom m).primeFactors, p ^ (Nat.centralBinom m).factorization p :=
      Nat.prod_primeFactors_pow_factorization (Nat.centralBinom_ne_zero _)
    _ ≤ ∏ _p ∈ (Nat.centralBinom m).primeFactors, (2*m) :=
      prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun _ _ =>
        Nat.pow_factorization_choose_le (by omega : 0 < 2*m)
    _ = _ := by simp

theorem central_lower {m : ℕ} (hm : 4 ≤ m) :
    (m:ℝ)*log 4 < ((Nat.centralBinom m).primeFactors.card + (1:ℝ)) * log (2*m) := by
  have h : 4^m < (2*m)^((Nat.centralBinom m).primeFactors.card+1) := by
    rw [pow_succ']
    exact (Nat.four_pow_lt_mul_centralBinom _ hm).trans_le
      (Nat.mul_le_mul (by omega) (central_bound (by omega)))
  have hl := Real.log_lt_log (by positivity : 0 < (4:ℝ)^m)
    (by exact_mod_cast h : (4:ℝ)^m < (2*m)^((Nat.centralBinom m).primeFactors.card+1))
  rwa [Real.log_pow,Real.log_pow,Nat.cast_add,Nat.cast_one] at hl

theorem power_eventually {a : ℝ} (ha : 0 < a) (C : ℝ) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, C*L^n ≤ exp (a*L) := by
  have he := (Real.tendsto_exp_div_pow_atTop n).comp
    (tendsto_id.const_mul_atTop ha)
  filter_upwards [he.eventually (eventually_ge_atTop (C / a^n)),eventually_gt_atTop 0]
    with L h hL
  change C/a^n ≤ exp (a*L)/(a*L)^n at h
  rw [mul_pow,le_div_iff₀ (by positivity),←mul_assoc,div_mul_cancel₀ _ (by positivity)] at h
  exact h

theorem prime_interval_gap {α β : ℝ} (hα : 0 < α) (hβ : α < β) (R : ℕ) :
    ∀ᶠ L : ℝ in atTop,
      0 < L ∧ 10 ≤ exp (β*L) ∧ L < exp (α*L) ∧
      (exp (α*L)+1 + L^3/log 2 + R + 1)*(β*L) ≤ exp (β*L)/4 * log 4 := by
  have hβ' := hα.trans hβ
  have ht := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hβ')
  have hl2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hl4 : 0 < log 4 := Real.log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop (1:ℝ),ht.eventually (eventually_ge_atTop 10),
    power_eventually hα 2 1,power_eventually hα (2+(R:ℝ)+1/log 2) 3,
    power_eventually (sub_pos.mpr hβ) (8*β/log 4) 1] with L hL ht' hh h h'
  have hLp := zero_lt_one.trans_le hL
  rw [pow_one] at hh h'
  refine ⟨hLp,ht',by linarith,?_⟩
  have hA : exp (α*L)+1 + L^3/log 2 + R + 1 ≤ 2 * exp (α*L) := by
    have hx := mul_le_mul_of_nonneg_left (one_le_pow₀ (n:=3) hL) (by positivity : 0 ≤ 2 + (R:ℝ))
    rw [add_mul,div_mul_eq_mul_div,one_mul] at h
    linarith
  apply (mul_le_mul_of_nonneg_right hA (by positivity : 0 ≤ β*L)).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hl4] at h'
  have hB := mul_le_mul_of_nonneg_left h' (exp_pos (α*L)).le
  rw [←mul_assoc _ _ (log 4),←Real.exp_add,show α*L+(β-α)*L=β*L by ring] at hB
  linarith

theorem many_primes {α β : ℝ} (hα : 0 < α) (hβ : α < β) (R : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ Z : ℕ, 0 < Z → log Z ≤ L^3 →
      ∃ ℓ : Fin R → ℕ, Function.Injective ℓ ∧ ∀ j, (ℓ j).Prime ∧
        α*L ≤ log (ℓ j) ∧ log (ℓ j) ≤ β*L ∧ L < (ℓ j:ℝ) ∧ ¬ ℓ j ∣ Z := by
  classical
  filter_upwards [prime_interval_gap hα hβ R] with L h
  obtain ⟨hL,h10,hL',hgap⟩ := h
  intro Z hZ hZ'
  let m := ⌊exp (β*L) / 2⌋₊
  have hm : (m:ℝ) ≤ exp (β*L)/2 := Nat.floor_le (by positivity)
  have hm' : exp (β*L)/2 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm4 : 4 ≤ m := by exact_mod_cast (show (4:ℝ) ≤ m by linarith)
  have hu : log (2*m) ≤ β*L :=
    (Real.log_le_iff_le_exp (by have : 0 < m := (by omega); positivity)).mpr (by linarith)
  let T := (Nat.centralBinom m).primeFactors
  let P := T.filter fun p : ℕ => α*L ≤ log p ∧ ¬ p ∣ Z
  have hcard : R ≤ P.card := by
    by_contra! hshort
    have hsub : T ⊆ range (⌊exp (α*L)⌋₊+1) ∪ Z.primeFactors ∪ P := by
      intro p hp
      have hpp := (Nat.mem_primeFactors.mp hp).1
      by_cases hsmall : (p:ℝ) ≤ exp (α*L)
      · exact mem_union_left _ (mem_union_left _ (mem_range.mpr
          (Nat.lt_succ_of_le (Nat.le_floor hsmall))))
      by_cases hd : p ∣ Z
      · exact mem_union_left _ (mem_union_right _ (Nat.mem_primeFactors.mpr ⟨hpp,hd,hZ.ne'⟩))
      have hx : α*L ≤ log p := by
        have hx := Real.log_le_log (exp_pos (α*L)) (le_of_not_ge hsmall)
        rwa [Real.log_exp] at hx
      exact mem_union_right _ (mem_filter.mpr ⟨hp,hx,hd⟩)
    have hT := (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    rw [card_range] at hT
    have hT' : (T.card:ℝ) ≤ exp (α*L)+1 + L^3/log 2 + R := by
      have h₁ : (T.card:ℝ) ≤ (⌊exp (α*L)⌋₊:ℝ)+1 + (Z.primeFactors.card:ℝ) + P.card :=
        by exact_mod_cast hT
      have h₂ : (Z.primeFactors.card:ℝ) ≤ L^3/log 2 :=
        (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr ((prime_count_upper hZ).trans hZ')
      exact h₁.trans (add_le_add (add_le_add (add_le_add_left (Nat.floor_le (exp_pos _).le) _) h₂)
        (by exact_mod_cast hshort.le))
    have hlow : exp (β*L)/4 * log 4 ≤ (m:ℝ) * log 4 :=
      mul_le_mul_of_nonneg_right (by linarith) (log_nonneg (by norm_num))
    have hhigh : ((T.card:ℝ)+1)*log (2*m) ≤ (exp (α*L)+1 + L^3/log 2 + R + 1)*(β*L) := by
      have hβ' := hα.trans hβ
      exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (T.card:ℝ)+1)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    exact (not_le_of_gt (central_lower hm4)) (hhigh.trans (hgap.trans hlow))
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin R) ≤ Fintype.card ↥P by simpa using hcard)
  refine ⟨fun j => (e j).val,Subtype.val_injective.comp e.injective,?_⟩
  intro j
  obtain ⟨hp,hx,hd⟩ := mem_filter.mp (e j).property
  obtain ⟨hpp,hdiv,hnz⟩ := Nat.mem_primeFactors.mp hp
  have hlo : exp (α*L) ≤ ((e j).val:ℝ) :=
    (exp_le_exp.mpr hx).trans_eq (exp_log (by exact_mod_cast hpp.pos))
  have hie := Nat.le_two_mul_of_factorization_centralBinom_pos
    (hpp.factorization_pos_of_dvd hnz hdiv)
  exact ⟨hpp,hx,(log_le_log (by exact_mod_cast hpp.pos) (by exact_mod_cast hie)).trans hu,
    hL'.trans_le hlo,hd⟩

end Singmaster.Roots
end

end Src220
