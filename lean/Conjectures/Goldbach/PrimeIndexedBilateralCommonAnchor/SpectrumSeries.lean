import Mathlib
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumLimit
import Conjectures.Goldbach.PrimeIndexedBilateralCommonAnchor.SpectrumWindow

open Finset Filter Topology
namespace BilateralAnchor

theorem spec_cube_of_restriction {ι : Type*} {f : ι → ℂ}
    (h : Summable (fun i => ‖f i‖ ^ (5/2 : ℝ))) : Summable (fun i => ‖f i‖ ^ 3) := by
  refine h.of_norm_bounded_eventually ?_
  filter_upwards [h.tendsto_cofinite_zero.eventually (gt_mem_nhds zero_lt_one)] with i hi
  rw [Real.norm_of_nonneg (by positivity)]
  by_cases hz : ‖f i‖ = 0
  · rw [hz,zero_pow (by decide : 3 ≠ 0)]
    positivity
  have hb : ‖f i‖ ≤ 1 := by
    by_contra! hh
    exact hi.not_ge (Real.one_le_rpow hh.le (by norm_num))
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)) hb
    (by norm_num)

theorem spec_bounded_multiplicity {ι κ : Type*} (p : ι → κ) (u : κ → ℝ)
    (hu : ∀ i, 0 ≤ u i) (hs : Summable u)
    (hc : ∀ (s : Finset ι) (y : κ), (∀ x ∈ s, p x = y) → s.card ≤ 12) :
    Summable fun i => u (p i) := by
  classical
  refine summable_of_sum_le (fun _ => hu _) (c := 12 * ∑' i, u i) ?_
  intro s
  apply le_trans _ (mul_le_mul_of_nonneg_left (hs.sum_le_tsum (s.image p)
    (fun _ _ => hu _)) (by norm_num : (0:ℝ) ≤ 12))
  rw [← sum_fiberwise_of_maps_to' (g := p) (t := s.image p)
    (fun x hx => mem_image_of_mem p hx) u, mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [sum_const, nsmul_eq_mul]
  have hc' := hc (s.filter fun x => p x = y) y (fun _ h => (mem_filter.mp h).2)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc') (hu _)

theorem spec_abc {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    a*b*c ≤ a^3 + b^3 + c^3 := by
  let m := max a (max b c)
  have h₁ : a ≤ m := le_max_left _ _
  have h₂ : b ≤ m := le_trans (le_max_left _ _) (le_max_right _ _)
  have h₃ : c ≤ m := le_trans (le_max_right _ _) (le_max_right _ _)
  have hm : 0 ≤ m := ha.trans h₁
  calc
    a*b*c ≤ m*m*m := mul_le_mul (mul_le_mul h₁ h₂ hb hm) h₃ hc (by positivity)
    _ = m^3 := by ring
    _ ≤ _ := by
      have he : m = a ∨ m = b ∨ m = c := by
        rcases max_choice a (max b c) with h | h
        · exact .inl h
        · exact .inr ((max_choice b c).imp (h.trans ·) (h.trans ·))
      rcases he with h | h | h <;> rw [h] <;>
        linarith [pow_nonneg ha 3,pow_nonneg hb 3,pow_nonneg hc 3]

end BilateralAnchor

open Finset Filter

namespace BilateralAnchor

variable {d : ℕ → specFrame}

/-- The cyclic bound for 12x = θ is the fibre with second entry -x. -/
private theorem spec_cyclic_twelve {M : ℕ} [NeZero M] (θ : ZMod M) :
    ((univ : Finset (ZMod M)).filter fun x => (12 : ℕ) • x = θ).card ≤ 12 := by
  let T := (specFibre θ).filter fun x => -(x.1 + x.2) = 0
  have hc : T.card ≤ 12 := by
    have h := spec_fibre_neg_add θ (fun x => if x = 0 then 1 else 0)
      (fun _ => by split <;> norm_num)
    have ht : (T.card : ℝ) ≤ 12 := by
      simpa only [T, ← sum_filter, sum_const, nsmul_eq_mul, mul_one,
        filter_eq', mem_univ, ite_true, card_singleton, Nat.cast_one] using h
    exact_mod_cast ht
  refine le_trans (card_le_card_of_injOn (fun x => (x, -x)) ?_ ?_) hc
  · intro x hx
    have he := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
    change 6 * (x - -x) = θ
    rw [← he, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  · exact fun _ _ _ _ he => congrArg Prod.fst he

namespace specStable

/-- The bound on fibres of multiplication by twelve persists in the quotient. -/
theorem twelve_card (h : specStable d) (S : Finset (specGroup d)) (θ : specGroup d)
    (hθ : ∀ x ∈ S, (12 : ℕ) • x = θ) : S.card ≤ 12 := by
  let r := Function.surjInv (specClass_surjective d)
  have hr (x : specGroup d) : specClass d (r x) = x :=
    Function.surjInv_eq (specClass_surjective d) x
  have he : ∀ᶠ n in atTop, ∀ x ∈ S, (12 : ℕ) • (d n).eval (r x) = (d n).eval (r θ) := by
    refine (eventually_all_finset S).mpr fun x hx => ?_
    have hx' : specClass d ((12 : ℕ) • r x) = specClass d (r θ) := by
      rw [map_nsmul, hr, hr, hθ x hx]
    simpa only [map_nsmul] using (specClass_eq d _ _).mp hx'
  obtain ⟨n, hn, hi⟩ := (he.and (h.eventually_injOn r hr S)).exists
  refine le_trans (card_le_card_of_injOn (fun x => (d n).eval (r x)) ?_ hi)
    (spec_cyclic_twelve ((d n).eval (r θ)))
  exact fun x hx => mem_filter.mpr ⟨mem_univ _, hn x hx⟩

variable (h : specStable d) (S : Finset (specGroup d × specGroup d)) (θ a : specGroup d)
  (hθ : ∀ x ∈ S, (6 : ℕ) • (x.1 - x.2) = θ)

include h hθ

theorem fibre_fst (ha : ∀ x ∈ S, x.1 = a) : S.card ≤ 12 := by
  classical
  have hi : Set.InjOn Prod.snd (S : Set (specGroup d × specGroup d)) :=
    fun x hx y hy he => Prod.ext ((ha x hx).trans (ha y hy).symm) he
  rw [← card_image_of_injOn hi]
  apply h.twelve_card _ ((12 : ℕ) • a - (2 : ℕ) • θ)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  rw [← hθ x hx, ← ha x hx]
  abel

theorem fibre_snd (ha : ∀ x ∈ S, x.2 = a) : S.card ≤ 12 := by
  classical
  have hi : Set.InjOn Prod.fst (S : Set (specGroup d × specGroup d)) :=
    fun x hx y hy he => Prod.ext he ((ha x hx).trans (ha y hy).symm)
  rw [← card_image_of_injOn hi]
  apply h.twelve_card _ ((12 : ℕ) • a + (2 : ℕ) • θ)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  rw [← hθ x hx, ← ha x hx]
  abel

theorem fibre_neg_add (ha : ∀ x ∈ S, -(x.1 + x.2) = a) : S.card ≤ 12 := by
  classical
  have hi : Set.InjOn Prod.fst (S : Set (specGroup d × specGroup d)) := by
    intro x hx y hy he
    have hu := neg_injective ((ha x hx).trans (ha y hy).symm)
    rw [he] at hu
    exact Prod.ext he (add_left_cancel hu)
  rw [← card_image_of_injOn hi]
  apply h.twelve_card _ (θ - (6 : ℕ) • a)
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  rw [← hθ x hx, ← ha x hx]
  abel

end specStable
end BilateralAnchor

open Finset Filter Topology
namespace BilateralAnchor
variable {d : ℕ → specFrame}

/-- Summability of a weight obtained by fixing a node and a step frequency. -/
theorem spec_node_summable {G : Type*} [AddCommGroup G]
    (π : G × G → G)
    (hc : ∀ (s : Finset (G × G)) (θ a : G),
      (∀ x ∈ s, (6:ℕ) • (x.1-x.2) = θ) → (∀ x ∈ s, π x = a) → s.card ≤ 12)
    {f k : G → ℂ} (hf : Summable fun i => ‖f i‖ ^ 3) (hk : Summable fun i => ‖k i‖) :
    Summable fun w : G × G => ‖f (π w)‖ ^ 3 * ‖k ((6:ℕ) • (w.1-w.2))‖ := by
  have hm := hf.mul_of_nonneg hk (fun x => by dsimp; positivity) (fun x => norm_nonneg _)
  let p (w : G × G) := (π w,(6:ℕ) • (w.1-w.2))
  apply spec_bounded_multiplicity p (fun x => ‖f x.1‖ ^ 3 * ‖k x.2‖) (fun x => by positivity) hm
  intro s y hy
  exact hc s y.2 y.1 (fun w hw => congrArg Prod.snd (hy w hw))
    (fun w hw => congrArg Prod.fst (hy w hw))

noncomputable def specSeries {G : Type*} [AddCommGroup G] (f g h k : G → ℂ) : ℂ :=
  ∑' w : G × G, f w.1 * g w.2 * h (-(w.1+w.2)) * k ((6:ℕ) • (w.1-w.2))

theorem spec_summable (hs : specStable d) {f g h k : specGroup d → ℂ}
    (hf : Summable fun i => ‖f i‖ ^ 3) (hg : Summable fun i => ‖g i‖ ^ 3)
    (hh : Summable fun i => ‖h i‖ ^ 3) (hk : Summable fun i => ‖k i‖) :
    Summable fun w : specGroup d × specGroup d =>
      f w.1 * g w.2 * h (-(w.1+w.2)) * k ((6:ℕ) • (w.1-w.2)) := by
  have h₁ := spec_node_summable Prod.fst hs.fibre_fst hf hk
  have h₂ := spec_node_summable Prod.snd hs.fibre_snd hg hk
  have h₃ := spec_node_summable (fun w => -(w.1+w.2)) hs.fibre_neg_add hh hk
  refine ((h₁.add h₂).add h₃).of_norm_bounded fun w => ?_
  simp only [norm_mul, ← add_mul]
  exact mul_le_mul_of_nonneg_right
    (spec_abc (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

theorem specRepresents.abs {A : specData d} (ha : specRepresents d A)
    (hd : specSeq d) (hs : specStable d) (P : ℕ) (j : Bool) :
    Summable fun w : specGroup d × specGroup d =>
      A (.inl j) w.1 * A (.inl j) w.2 * A (.inl (!j)) (-(w.1+w.2)) *
        A (.inr P) ((6:ℕ) • (w.1-w.2)) := by
  have hc (b : Bool) := spec_cube_of_restriction
    (spec_weight_sum_limits hs b (A := A (.inl b)) (ha (.inl b))).1
  exact spec_summable hs (hc j) (hc j) (hc (!j))
    (spec_gate_sum_limits hs hd P (A := A (.inr P)) (ha (.inr P))).1

end BilateralAnchor

open Finset Filter Topology
open scoped Classical

namespace BilateralAnchor

private theorem spec_cube_exhaust :
    Tendsto (fun J : ℕ => range J ×ˢ (range J ×ˢ range J)) atTop atTop := by
  apply tendsto_atTop_finset_of_monotone
  · intro I J hIJ
    exact product_subset_product (range_mono hIJ)
      (product_subset_product (range_mono hIJ) (range_mono hIJ))
  · rintro ⟨i, k, m⟩
    refine ⟨i + k + m + 1, ?_⟩
    simp only [mem_product, mem_range]
    omega

/-- The zero-sum constraint determines the third frequency. Since the labelled
frequencies contain the support on both sides, the cubic prefixes exhaust the
full sum over the two free frequencies. -/
theorem spec_prefix_sum (d : ℕ → specFrame) (hd : specSeq d) (hs : specStable d)
    (A : specData d) (ha : specRepresents d A) (P : ℕ) (j : Bool)
    (hf : Summable (fun w : specGroup d × specGroup d =>
      A (.inl j) w.1 * A (.inl j) w.2 * A (.inl (!j)) (-(w.1 + w.2)) *
        A (.inr P) ((6 : ℕ) • (w.1 - w.2)))) :
    Tendsto (fun J => specPrefix J (specLimitTerm A P j)) atTop
      (𝓝 (∑' w : specGroup d × specGroup d,
        A (.inl j) w.1 * A (.inl j) w.2 * A (.inl (!j)) (-(w.1 + w.2)) *
          A (.inr P) ((6 : ℕ) • (w.1 - w.2)))) := by
  let f (w : specGroup d × specGroup d) :=
    A (.inl j) w.1 * A (.inl j) w.2 * A (.inl (!j)) (-(w.1 + w.2)) *
      A (.inr P) ((6 : ℕ) • (w.1 - w.2))
  let F (w : specGroup d × specGroup d × specGroup d) : ℂ :=
    if w.1 + w.2.1 + w.2.2 = 0 then
      A (.inl j) w.1 * A (.inl j) w.2.1 * A (.inl (!j)) w.2.2 *
        A (.inr P) ((6 : ℕ) • (w.1 - w.2.1))
    else 0
  let e (w : specGroup d × specGroup d) := (w.1, w.2, -(w.1 + w.2))
  have he : Function.Injective e := by
    intro x y h
    have hx := congrArg Prod.fst h
    have hy := congrArg (fun t => t.2.1) h
    exact Prod.ext hx hy
  have he₀ : ∀ w, w ∉ Set.range e → F w = 0 := by
    rintro ⟨x, y, z⟩ hw
    have hz : x + y + z ≠ 0 := by
      intro h
      have h' : z = -(x + y) := eq_neg_of_add_eq_zero_right h
      exact hw ⟨(x, y), by simp [e, h']⟩
    simp [F, hz]
  have hF : HasSum F (∑' w, f w) := by
    apply (he.hasSum_iff he₀).mp
    have hfe : F ∘ e = f := by
      funext w
      simp [F, e, f]
    rw [hfe]
    exact hf.hasSum
  let L := specClass d ∘ specLabel j
  let K := specClass d ∘ specLabel (!j)
  let l (p : ℕ × ℕ × ℕ) := (L p.1, L p.2.1, K p.2.2)
  have hl : Function.Injective l := by
    intro p q h
    exact Prod.ext (hd.label_injective j (congrArg Prod.fst h))
      (Prod.ext (hd.label_injective j (congrArg (fun t => t.2.1) h))
        (hd.label_injective (!j) (congrArg (fun t => t.2.2) h)))
  have hl₀ : ∀ w, w ∉ Set.range l → F w = 0 := by
    rintro ⟨x, y, z⟩ hw
    by_cases hx : ∃ i, x = L i
    · by_cases hy : ∃ k, y = L k
      · by_cases hz : ∃ m, z = K m
        · obtain ⟨i, rfl⟩ := hx
          obtain ⟨k, rfl⟩ := hy
          obtain ⟨m, rfl⟩ := hz
          exact False.elim (hw ⟨(i, k, m), rfl⟩)
        · simp [F, ha.outside hs (!j) z (not_exists.mp hz)]
      · simp [F, ha.outside hs j y (not_exists.mp hy)]
    · simp [F, ha.outside hs j x (not_exists.mp hx)]
  have ht := ((hl.hasSum_iff hl₀).mpr hF).comp spec_cube_exhaust
  simp only [Function.comp_def, sum_product] at ht
  exact ht

end BilateralAnchor

open Filter Topology
namespace BilateralAnchor

variable {d : ℕ → specFrame}

theorem specRepresents.limit {A : specData d} (ha : specRepresents d A)
    (hd : specSeq d) (hs : specStable d) (j : Bool) :
    Tendsto (fun P => specSeries (A (.inl j)) (A (.inl j)) (A (.inl (!j)))
      (A (.inr P))) atTop (𝓝 0) ∧
    ∀ P : ℕ, Tendsto (fun k => ((d k).count P j:ℂ)) atTop
      (𝓝 (specSeries (A (.inl j)) (A (.inl j)) (A (.inl (!j))) (A (.inr P)))) := by
  obtain ⟨z,hz,h⟩ := ha.vanish hd hs j
  have he : z = fun P => specSeries (A (.inl j)) (A (.inl j)) (A (.inl (!j)))
      (A (.inr P)) := by
    funext P
    exact tendsto_nhds_unique (h P).2 (spec_prefix_sum d hd hs A ha P j (ha.abs hd hs P j))
  rw [he] at hz h
  exact ⟨hz,fun P => (h P).1⟩

end BilateralAnchor
