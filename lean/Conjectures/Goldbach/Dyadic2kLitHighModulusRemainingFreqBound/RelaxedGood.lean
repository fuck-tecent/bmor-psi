import Conjectures.Goldbach.Dyadic2kLitHighModulusRemainingFreqBound.RelaxedAxis

section
open Finset Filter ArithmeticFunction
open scoped ComplexConjugate FourierTransform SchwartzMap
namespace Goldbach.Dyadic2k.HighModulus.RemFreq
open Goldbach.Dyadic2k.HighModulus BilateralLocal R15 R15Spec
noncomputable section

def R5BoundRel (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → (ℕ → ℝ) → (ℕ → ℕ → ℂ) → ℝ) : Prop :=
  ∀ J P a : ℕ, ∀ᶠ k : ℕ in atTop, let H : ℕ := 2 ^ k
    ∀ (M N : ℕ) (B A : ℕ → ℝ), R4Physical H P M N B A →
    ∀ Q D R : ℕ, R4ScaleRel H N Q D R →
    ∀ ell : ℕ → ℕ → ℂ, R4Lambda J D R H ell →
    f H M N Q D R A ell ≤ r4V0 H M N Q D a

theorem r5_good_cost_of_square_rel {M N Q D R F B k J P : ℕ}
    {A A₀ : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} {δ : ℝ} (j : ℕ) (Z : ℕ → ℝ)
    (hp : R4Physical (2 ^ k) P M N A₀ A)
    (hsc : R4ScaleRel (2 ^ k) N Q D R)
    (hv : R4Lambda J D R (2 ^ k) ell)
    (hf : 2 * N ≤ Q * D * r4ZeroE (2 ^ k) N * F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B) :
    let H : ℕ := 2 ^ k
    let s := r5DispShort H N
    (∀ e ∈ r4Aux H N, ∀ ξ : ℤ → ℕ × ℕ → ℂ,
        (∀ n ∈ r3SignedFrequencies B, ∀ r ∈ r5PhysP s H R e, ‖ξ n r‖ ≤ 1) →
        r5PhysSquare s H N R e F B ξ ≤ Z e) →
    r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2 * r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e) := by
  intro H s hz
  refine r5_good_cost_of_branch s k M N Q D R A ell
    (fun d e => r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e)) ?_
  intro d hd e he t ht
  have hu : 0 < r5DispU H N := by unfold r5DispU; positivity
  have hv' : 0 < r5DispV J D R := by unfold r5DispV; positivity
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  exact r5_branch_estimate (hn.trans_le hp.order) hn hsc.qpos hsc.rpos hd he
    (r5_disp_short_aux he) hf hk hb hu hv' (r5_coefA hp) (r5_coefC hv hd) (hz _ he) ht

set_option maxHeartbeats 1200000 in
theorem r5_good_geo_rel {M N Q D R F B k J P : ℕ}
    {A A₀ : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} {δ δ' : ℝ}
    (j j' : ℕ) (Y : ℕ → ℕ → ℕ → ℝ) (M' : ℕ → ℕ → ℕ) (L : ℕ → ℕ → ℝ)
    (hp : R4Physical (2 ^ k) P M N A₀ A)
    (hsc : R4ScaleRel (2 ^ k) N Q D R)
    (hv : R4Lambda J D R (2 ^ k) ell)
    (hf : 2 * N ≤ Q * D * r4ZeroE (2 ^ k) N * F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B) (hk' : 0 < δ') :
    let H : ℕ := 2 ^ k
    let s := r5DispShort H N
    let T := r5WSize (!s) R
    let X := N * r5WSize s R
    20 ≤ X →
    4 * F * B * r5WSize s R * (4 * T ^ 2) ≤ 2 ^ k →
    (∀ e ∈ r4Aux H N, ∀ C ∈ r5Centers X, 0 ≤ L e C ∧ M' e C ≤ 2 ^ k ∧
        ∀ σ ∈ Icc T (4 * T ^ 2), δ' * (((e * (σ * (2 * C)) : ℕ) : ℝ) / N) ≤ Y e C σ ∧
          ⌊Y e C σ⌋₊ ≤ M' e C) →
    (∀ e ∈ r4Aux H N, ∀ [NeZero e], ∀ C ∈ r5Centers X,
        ∀ U ⊆ r5PhysP s H R e, (∀ r ∈ U, ∀ r' ∈ U, (r.1 * r'.1).Coprime (r.2 * r'.2)) →
        ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ n ∈ r3SignedFrequencies B, ∀ r ∈ U, ‖ξ n r‖ ≤ 1) →
        ∀ t : ℤ, t = 1 ∨ t = -1 → ∀ p ∈ r3Rows (r3J B (Icc 1 F) U t),
        ∀ τ : ℤ, τ = 1 ∨ τ = -1 → ∀ u ∈ range (k + 1), ∀ v ∈ range (k + 1),
      let S := r3Bucket (Icc 1 ⌊Y e C p.2⌋₊) u
      let V := r3Bucket (r3Heights (r3J B (Icc 1 F) U t) p) v
      let b := r3DispRight (r3β B (Icc 1 F) U t ξ) p
      freqBox S (r3Width u) → freqBox V (r3Width v) →
      ‖r3GeoBox p.1 p.2 t τ H (r5CSlot C e) S V (r5GeoTest e p.2 C N τ)
        (r3DispLeft e p.2 τ) b‖ ≤ L e C * Real.sqrt (coeffSq S (r3DispLeft e p.2 τ)) *
          Real.sqrt (coeffSq V b)) →
    r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2 * r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ
          (r5SquareBound s H N R e
            (fun C => r5GeoCost s N R e F B C k (M' e C) j' δ' (L e C))) := by
  intro H s T X hx hB hY hgeo
  refine r5_good_cost_of_square_rel j (fun e => r5SquareBound s H N R e
    (fun C => r5GeoCost s N R e F B C k (M' e C) j' δ' (L e C))) hp hsc hv hf hk hb ?_
  intro e he ξ hξ
  let : NeZero e := ⟨(r4_aux_pos he).ne'⟩
  refine r5_square_bound hsc.rpos hx
    (fun C hc => r5_geoCost_nonneg _ _ _ _ _ _ _ _ _ _ hk' (hY e he C hc).1) hξ ?_
  intro C hc U hu hcross hξ'
  obtain ⟨hl, hm, hy⟩ := hY e he C hc
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  exact r5_smooth_geo hsc.rpos hn (r5_centers_range hx hc).1 hu hcross hξ' j' hk'
    (fun σ hσ => (hy σ hσ).1) (fun σ hσ => (hy σ hσ).2) hm hB hl
    (hgeo e he C hc U hu hcross ξ hξ')

set_option maxHeartbeats 1000000 in
theorem r6_good_with_ranges_rel {k M N Q D R J P : ℕ} {A₀ A : ℕ → ℝ}
    {ell : ℕ → ℕ → ℂ} {δ : ℝ} (j : ℕ) (L : ℕ → ℕ → ℝ)
    (hp : R4Physical (2 ^ k) P M N A₀ A)
    (hsc : R4ScaleRel (2 ^ k) N Q D R) (hv : R4Lambda J D R (2 ^ k) ell)
    (hδ : 0 < δ) (h : R6DispRanges (2 ^ k) M N Q D R δ)
    (hl : ∀ e C, 0 ≤ L e C)
    (hbox : R6LocalBoxes k M N Q D R δ L) :
    let H : ℕ := 2 ^ k
    let s := r5DispShort H N
    let F := r6DispF N Q D (r4ZeroE H N)
    let B := r6DispB M Q D R δ
    r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2 * r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ
          (r5SquareBound s H N R e
            (fun C => r5GeoCost s N R e F B C k (r6DispM N e C (r5WSize (!s) R) δ)
              j δ (2 * L e C))) := by
  intro H s F B
  refine r5_good_geo_rel j j (fun e C => r6DispY N e C δ)
    (fun e C => r6DispM N e C (r5WSize (!s) R) δ) (fun e C => 2 * L e C)
    hp hsc hv h.f_lower hδ h.first hδ h.nlarge h.height ?_ ?_
  · intro e he C hc
    refine ⟨mul_nonneg (by norm_num) (hl _ _), h.second _ he _ hc, ?_⟩
    intro σ hσ
    exact ⟨le_rfl, Nat.floor_mono (r6_Y_mono N e C hδ (mem_Icc.mp hσ).2)⟩
  · intro e he inst C hc U hu hx ξ hξ t ht p hp' τ hτ u hu' v hv'
    exact r6_local_apply (ξ := ξ) (C := C) (τ := τ) h he hsc.rpos hu hx hp' hu' hv' (hl _ _)
      (hbox e he C hc U hu hx ξ hξ t ht p hp' τ hτ u hu' v hv')

set_option maxHeartbeats 850000 in
theorem r6_good_remove_rel {k M N Q D R J P j : ℕ} {A₀ A : ℕ → ℝ}
    {ell : ℕ → ℕ → ℂ} {δ : ℝ} (T : ℕ) (L : ℕ → ℕ → ℝ)
    (hp : R4Physical (2 ^ k) P M N A₀ A)
    (hsc : R4ScaleRel (2 ^ k) N Q D R) (hv : R4Lambda J D R (2 ^ k) ell)
    (hδ : 0 < δ) (h : R6DispRanges (2 ^ k) M N Q D R δ)
    (hH : 64 ≤ (2 ^ k : ℕ)) (ht : R6Rapid (2 ^ k) j δ (1 / ((2 ^ k : ℕ) : ℝ) ^ T))
    (hl : ∀ e C, 0 ≤ L e C) (hbox : R6LocalBoxes k M N Q D R δ L) :
    r5GoodCost (2 ^ k) M N Q D R A ell ≤ r6DispCost (2 ^ k) M N Q D R J k T δ L := by
  let H : ℕ := 2 ^ k
  let s := r5DispShort H N
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans h.rmax
  have he' := r4_zero_e_pos (by positivity : 0 < (2 ^ k : ℕ)) N
  have hqd : Q * D ≤ H := ((Nat.le_mul_of_pos_right _ he').trans h.qde).trans hN
  have hq := (Nat.le_mul_of_pos_right _ hsc.dpos).trans hqd
  have hd := (Nat.le_mul_of_pos_left _ hsc.qpos).trans hqd
  have hE : r4ZeroE H N ≤ H :=
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hsc.qpos hsc.dpos)).trans h.qde).trans hN
  obtain ⟨hf, hb⟩ := r6_cut_pos hn hm hsc.qpos hsc.dpos hsc.rpos he' hδ
  obtain ⟨hF, hB⟩ := r6_cuts_upper hsc.rpos hf hb h.height
  have h₂ : 2 ≤ H := (by decide : 2 ≤ 64).trans hH
  have h₃ : 3 ≤ H := (by decide : 3 ≤ 64).trans hH
  refine (r6_good_with_ranges_rel j L hp hsc hv hδ h hl hbox).trans ?_
  refine sum_le_sum fun d _ => sum_le_sum fun e he => ?_
  refine mul_le_mul_of_nonneg_left (r6_phys_reduced ht hH hm hsc.rpos hq hd hR hN hF
    d e _ _ (r6_color_mono s H N R e ?_)) (by norm_num)
  intro C hc
  have hc' := (r5_centers_range h.nlarge hc).2.2
  have hC : C ≤ H ^ 3 :=
    hc'.trans ((Nat.mul_le_mul h₃ (Nat.mul_le_mul hN
      ((r6_T_size s hsc.rpos).1.trans hR))).trans_eq (by ring))
  have he'' : e ≤ H ^ 2 :=
    (r4_zero_aux_mem he).2.trans ((Nat.mul_le_mul h₂ hE).trans_eq (sq H).symm)
  exact r6_geo_reduced ht hH hsc.rpos hn hR hF hB hC he'' _ _ _

theorem r6_good_main_rel (T : ℕ) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 1000) :
    ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2 ^ k
    ∀ (J P M N Q D R : ℕ) (A₀ A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
    R4Physical H P M N A₀ A → R4ScaleRel H N Q D R → R4Lambda J D R H ell →
    ∀ L : ℕ → ℕ → ℝ, (∀ e C, 0 ≤ L e C) → R6LocalBoxes k M N Q D R ((H : ℝ) ^ η) L →
    r5GoodCost H M N Q D R A ell ≤ r6DispCost H M N Q D R J k T ((H : ℝ) ^ η) L := by
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨j, hj⟩ := r6_rapid T hη
  filter_upwards [ht.eventually r6_disp_ranges_rel, ht.eventually hj, ht.eventually_ge_atTop 64]
    with k hs htail hH
  intro H J P M N Q D R A₀ A ell hp hsc hv L hl hbox
  have h₁ : (1 : ℝ) ≤ H := by exact_mod_cast (by positivity : 0 < (2 ^ k : ℕ))
  have h₂ : 0 < (H : ℝ) ^ η := Real.rpow_pos_of_pos (zero_lt_one.trans_le h₁) _
  have h := hs P M N Q D R A₀ A hp hsc _ h₂ (Real.rpow_le_rpow_of_exponent_le h₁ hη')
  exact r6_good_remove_rel T L hp hsc hv h₂ h hH htail hl hbox

set_option maxHeartbeats 700000 in
theorem r16_box_all_rel (P : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H := (2 : ℕ) ^ k
    ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ), R4Physical H P M N A₀ A →
    R4ScaleRel H N Q D R → ∀ e ∈ r4Aux H N,
    ∀ C ∈ r5Centers (N * r5WSize (r5DispShort H N) R), ∀ ρ σ : ℕ, R ^ 2 ≤ ρ → 0 < σ →
    ∀ U V : ℝ, 0 ≤ U → 0 ≤ V → U ≤ r6DispY N e C ((H : ℝ) ^ (1 / 1000000 : ℝ)) σ →
    V ≤ ((4 * r6DispF N Q D (r4ZeroE H N) * r6DispB M Q D R ((H : ℝ) ^ (1 / 1000000 : ℝ)) *
      r5WSize (r5DispShort H N) R * σ : ℕ) : ℝ) →
    (U ≤ (H : ℝ) ^ (12 / 1000000 : ℝ) * ((ρ * σ : ℕ) : ℝ) ∧
      V ≤ (H : ℝ) ^ (12 / 1000000 : ℝ) * ((ρ * σ : ℕ) : ℝ)) ∧
    (H : ℝ) * U * V / ((σ : ℝ) ^ 2 * (C : ℝ) ^ 2 * ρ) ≤ (H : ℝ) ^ (13 / 1000000 : ℝ) ∧
    ∀ D' : ℝ, D' ≤ (H : ℝ) ^ (1 / 20000 : ℝ) →
      D' * r6SpecFactor k ((ρ * σ : ℕ) : ℝ) ρ C U V (1 / 4) ≤ r16BoxL H R C := by
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hu : Tendsto r6BoxU atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 1000000)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually r6_disp_ranges_rel, ht.eventually (r6_box_mn_large P),
    ht.eventually_gt_atTop 1, (hu.comp ht).eventually_ge_atTop 20000, r6_box_poly_large]
    with k hr hmn hH hu' hpoly H M N Q D R A₀ A hp hs e he C hc ρ σ hρ hσ U V hU₀ hV₀ hU hV
  change 1 < H at hH
  change 20000 ≤ r6BoxU H at hu'
  have hH' : 1 < (H : ℝ) := by exact_mod_cast hH
  have hH₀ := zero_lt_one.trans hH'
  have hu₁ : 1 ≤ r6BoxU H := by linarith
  have h := hr P M N Q D R A₀ A hp hs (r6BoxU H) (zero_lt_one.trans_le hu₁)
    (Real.rpow_le_rpow_of_exponent_le hH'.le (by norm_num))
  have he₀ := r4_zero_e_pos (zero_lt_one.trans hH) N
  have he₁ : 1 ≤ (r4ZeroE H N : ℝ) := by exact_mod_cast he₀
  have he₂ : (e : ℝ) ≤ 2 * r4ZeroE H N := by exact_mod_cast (r4_zero_aux_mem he).2
  have hfb := r6_box_fb_rel hH' hu₁ (hmn M N A₀ A hp) hp hs he₀ h.qde
  let K := r5WSize (r5DispShort H N) R
  have hK : 0 < K := r5_wsize_pos _ hs.rpos
  have hn : 0 < N := by have := hp.short; omega
  have hR := hs.rpos
  have hρ₀ : 0 < ρ := (pow_pos hR 2).trans_le hρ
  have hρ' : (R : ℝ) ^ 2 ≤ ρ := by exact_mod_cast hρ
  have hKR : (K : ℝ) ≤ ρ := by
    exact_mod_cast (r6_T_size (r5DispShort H N) hs.rpos).1.trans
      ((Nat.le_self_pow (by decide : 2 ≠ 0) R).trans hρ)
  obtain ⟨hc₀, hc₁, hc₂⟩ := r5_centers_range h.nlarge hc
  have hc₃ : (N : ℝ) * K ≤ 4 * C := by
    change N * K / 2 ≤ C at hc₁
    exact_mod_cast (show N * K ≤ 4 * C by omega)
  have hc₄ : (C : ℝ) ≤ 3 * ((N : ℝ) * K) := by exact_mod_cast hc₂
  simp only [r6DispY, Nat.cast_mul, Nat.cast_ofNat] at hU hV
  have hz := r6_box_zsq hH₀ (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hu' (by positivity) hV₀ hU hV he₂ hρ' hc₃ hfb
  have h₁ := r6_box_left (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) hu' (by positivity) hU he₂ (r6_box_E H N hu₁) hc₄ hKR
  have h₂ := r6_box_right hH₀ (by positivity) (by positivity) (by positivity)
    hu' he₁ (Nat.cast_nonneg _) (Nat.cast_nonneg _) hV hρ' hfb (r6_box_NK_rel hH' hp hs)
  rw [Nat.cast_mul, ← r6_box_pow12, ← r6_box_pow13, ← r6_box_pow50]
  refine ⟨⟨h₁, h₂⟩, hz, ?_⟩
  intro D' hd
  rw [r16BoxL, ← r6_box_pow100]
  exact r16_box_factor k (by unfold H; norm_cast) hH₀ (by positivity) (by positivity)
    hρ' (by positivity) hu' hpoly hU₀ hV₀ hz h₁ h₂ hd

set_option maxHeartbeats 1200000 in
theorem r16_local_from_projected_rel (P : ℕ) :
    ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2 ^ k
    ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
      R4Physical H P M N A₀ A → R4ScaleRel H N Q D R →
      R15ProjectedInput k →
      R6LocalBoxes k M N Q D R (r6BoxU H) (fun _ C => r16BoxL H R C) := by
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  filter_upwards [r16_box_all_rel P, ht.eventually r6_disp_ranges_rel, ht.eventually r6_spectral_fee,
    ht.eventually (r4_E_large.eventually_ge_atTop 2), ht.eventually_ge_atTop 3]
    with k hbox hrange hfee hE hh H M N Q D R A₀ A hp hs hi
  change 3 ≤ H at hh
  have hH : (1 : ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have hu₀ : 1 ≤ r6BoxU H := Real.one_le_rpow hH (by norm_num)
  have h := hrange P M N Q D R A₀ A hp hs (r6BoxU H) (zero_lt_one.trans_le hu₀)
    (Real.rpow_le_rpow_of_exponent_le hH (by norm_num))
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N (hn.trans_le hp.order)).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans h.rmax
  have hb := hbox M N Q D R A₀ A hp hs
  refine r6_boxes_of_spectral (E := fun _ _ _ _ _ _ => r6SpectralFee H)
    (θ := 1 / 4) hE hs.rpos hn h (by norm_num) ?_ ?_
  · intro e he C hc ρ hρ σ hσ U V hu hv _ _ hU hV
    have hσ' := (r5_wsize_pos _ hs.rpos).trans_le (mem_Icc.mp hσ).1
    exact (hb e he C hc ρ σ (mem_Icc.mp hρ).1 hσ' U V hu.le hv.le hU hV).2.2 _ hfee.2
  · intro e he ho C hc hc' ρ hρ σ hσ ho₁ ho₂ hcop hρe hσe z hz hz' hodd hcop' hlev
      t τ htt hτ U V hU hV hu hv S T hS hT
    have hu' : 0 ≤ U := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hS.1
    have hv' : 0 ≤ V := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hT.1
    obtain ⟨⟨hur, hvr⟩, hzsq, _⟩ := hb e he C hc ρ σ (mem_Icc.mp hρ).1 ho₂.pos U V hu' hv' hu hv
    have hC : C ≤ H ^ 3 :=
      (r5_centers_range h.nlarge hc).2.2.trans ((Nat.mul_le_mul hh
        (Nat.mul_le_mul hN ((r6_T_size _ hs.rpos).1.trans hR))).trans_eq (by ring))
    have he' : (e : ℝ) ≤ 4 * (r6BoxU H) ^ 4 := by
      have h₁ : (e : ℝ) ≤ 2 * r4ZeroE H N := by exact_mod_cast (r4_zero_aux_mem he).2
      linarith only [h₁, r6_box_E H N hu₀]
    exact r16_input_packet hi hfee.1 hn hN hc' hC (r6_aux_prime he) he' ho ho₁ ho₂ hcop hρe
      hσe hz hz' hodd hcop' hlev htt hτ hU hV hu hur hvr hzsq hS hT

theorem r16_good_projected_rel (P T : ℕ) :
    ∀ᶠ k : ℕ in atTop,
    let H : ℕ := 2 ^ k
    ∀ (J M N Q D R : ℕ) (A₀ A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N A₀ A → R4ScaleRel H N Q D R → R4Lambda J D R H ell →
      R15ProjectedInput k →
      r5GoodCost H M N Q D R A ell ≤
        r6DispCost H M N Q D R J k T (r6BoxU H) (fun _ C => r16BoxL H R C) := by
  filter_upwards [r16_local_from_projected_rel P,
    r6_good_main_rel T (η := 1 / 1000000) (by norm_num) (by norm_num)]
    with k hloc h H J M N Q D R A₀ A ell hp hs hv hi
  exact h J P M N Q D R A₀ A ell hp hs hv (fun _ C => r16BoxL H R C)
    (fun _ _ => r16_box_l_nonneg _ _ _) (hloc M N Q D R A₀ A hp hs hi)

section FarCosts
variable {H M N Q D R F B K T e C k J : ℕ} {s : Bool} {x : R6AxisRel} [hh : R6Large H]

set_option maxHeartbeats 900000 in
theorem r16_cost_off_rel (hx : x.cheap) (hk : H = 2 ^ k) (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R s x) (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3 * (N * r5WSize s R)) :
    R6Up H (r6OffCost F B R (r5WSize (!s) R) (r5WSize s R) e k
      (r6DispM N e C (r5WSize (!s) R) ((H : ℝ) ^ r6η)) N (1 / (H : ℝ) ^ 2) (2 * r16BoxL H R C))
      (x.z - 1598 * r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have hW := r6_from_eq h.w
  have hE := (r6_fit_rel_e h he).1
  have hX := r6_real_height_rel hf hb hR hT hW
  have hY : R6Up H (2 ^ k : ℕ) 1 := by rw [← hk]; exact ⟨by positivity, by simp⟩
  have hτ := hl.tau (2 ^ k * r3Height B F R (r5WSize (!s) R) (r5WSize s R))
    (by rw [Nat.cast_mul]; exact (hY.times hX).raise (by norm_num))
  have hc₆ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 64) le_rfl
  have h₁ := ((((hc₆.times hf).times (hb.power 2)).times (hR.power 2)).times (hT.power 2)).times
    (((((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times (hN.times hl.integral)).over hE).times hτ)
  have h₂ := h₁.raise (b := x.z - 1600 * r6ι) (by norm_num; linarith only [x.zero, r6_ιpos])
  have h₃ := r6_energy_rel hl hf hb h.r h.t hW
  have h₄ := (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times
    (r16_fit_rel_box h hc)).times (r6_fit_rel_M' h he hc).root
  have h₅ := hl.index.of_le (by positivity : (0 : ℝ) ≤ k + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h₆ := ((((hN.times (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times hR)).over hE).times
    ((((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times (h₅.power 2)).times h₄)).times
    ((((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num))).times hR).times hT)).times h₃
  have h₇ := h₆.raise (b := x.z - 1600 * r6ι) (by norm_num; unfold R6AxisRel.cheap at hx; linarith only [hx, r6_ιpos])
  have h₈ : R6Up H (1 / (H : ℝ) ^ 2) (0 - 2) :=
    (r6_unit H).over (by norm_num : (H : ℝ) ^ (2 : ℝ) ≤ (H : ℝ) ^ 2)
  have h₉ := h₈.plus h₇ (by unfold r6ι; linarith [x.z0]) le_rfl
  exact (h₂.plus h₉ (by linarith only [r6_ιpos]) le_rfl).raise (by linarith)

theorem r16_cost_geo_rel (hx : x.cheap) (hk : H = 2 ^ k) (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R s x) (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (he : e ∈ r4Aux H N) (hc : C ≤ 3 * (N * r5WSize s R)) :
    R6Up H (r6GeoCost s N R e F B C k
      (r6DispM N e C (r5WSize (!s) R) ((H : ℝ) ^ r6η)) (1 / (H : ℝ) ^ 2) (2 * r16BoxL H R C))
      (x.z - 1596 * r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hN := r6_from_eq h.n
  have hE := (r6_fit_rel_e h he).1
  have hX := (hb.times (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times hR)).times
    (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times hT)
  have hτ := hl.tau (B * (2 * R) * (2 * r5WSize (!s) R))
    (by push_cast; exact hX.raise (by unfold r6ι; linarith [x.b2, x.r2, x.wt, x.w0]))
  have h₁ := (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times
    (r6_fit_rel_C h hc)).plus (r6_unit H) le_rfl (by linarith [x.w0, x.nr.1, r6_ιpos])
  have h₃ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)
  have h₄ := ((h₃.times hN).over hE).of_le (Nat.cast_nonneg (α := ℝ) ((3 * N) / e))
    (by refine Nat.cast_div_le.trans ?_; push_cast; exact le_rfl)
  have h₅ := h₄.plus (r6_unit H) le_rfl (by linarith [x.n1, r6_ιpos])
  have h₆ := h₁.times h₅
  have h₇ : R6Up H (((2 * C + 1) * ((3 * N) / e + 1) : ℕ) : ℝ) (x.n + x.w + x.n - x.a + 5 * r6ι) := by
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
    exact h₆.raise (by linarith)
  have h₈ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 8) (by norm_num)
  have h₉ := (((((h₈.times hf).times hb).times hR).times hT).times (hτ.power 2)).times h₇
  have h₁₀ := ((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times
    (r16_cost_off_rel hx hk hl h hf hb he hc)
  exact (h₉.plus h₁₀ (by norm_num; linarith only [x.diag, r6_ιpos]) le_rfl).raise (by linarith)

theorem r16_cost_square_rel (hx : x.cheap) (hk : H = 2 ^ k) (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R s x) (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (hn : 20 ≤ N * r5WSize s R) (he : e ∈ r4Aux H N) :
    R6Up H (r5SquareBound s H N R e (fun C =>
      r6GeoCost s N R e F B C k
      (r6DispM N e C (r5WSize (!s) R) ((H : ℝ) ^ r6η)) (1 / (H : ℝ) ^ 2) (2 * r16BoxL H R C)))
      (x.z - 1591 * r6ι) := by
  unfold r5SquareBound
  rw [show x.z - 1591 * r6ι = r6ι + (4 * r6ι + (x.z - 1596 * r6ι)) by ring]
  exact r6_sum_up (r6_centers _) fun C hc => (r6_color_cost_rel hk hl h e).times
    (r16_cost_geo_rel hx hk hl h hf hb he (r5_centers_range hn hc).2.2)

theorem r16_cost_total_rel (hx : x.cheap) (hk : H = 2 ^ k) (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R (r5DispShort H N) x)
    (hg : R6DispRanges H M N Q D R (r6BoxU H)) :
    R6Up H (r6DispCost H M N Q D R J k 2 (r6BoxU H) (fun _ C => r16BoxL H R C))
      (x.v - 740 * r6ι) := by
  have hD := (r6_from_eq h.d).of_le (Nat.cast_nonneg (α := ℝ) (r4Ds H D).card)
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (r6_band_card D)))
  have hE := (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times h.e').of_le
    (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card) (by exact_mod_cast r5_bad_aux_card H N)
  have hf := r6_fit_rel_F h hg
  have hb := r6_fit_rel_B h
  unfold r6DispCost
  dsimp only
  apply R6Up.raise (a := x.d + ((r6ι + (x.a + r6ι)) + (x.v - x.d - x.a - 750 * r6ι)))
  · exact r6_sum_up hD fun d hd => r6_sum_up hE fun e he =>
      r6_cost_phys_rel hl h hf hd (r16_cost_square_rel hx hk hl h hf hb hg.nlarge he)
  · linarith only [r6_ιpos]

end FarCosts

section MiddleR17
variable {H k M N Q D R J B F C e z i b v j ℓ w : ℕ} [hh : R6Large H]
  {s : Bool} {x : R6AxisRel} {r r' : ℕ × ℕ} {γ f₁ δ u β ζ : ℝ}

theorem r16_slope_bound_rel {d : ℕ} {t : ℤ} {y : ℝ}
    (h : R6FitRel H M N Q D R s x) (hb : R6Up H B x.b) (hd : d ∈ r4Ds H D)
    (ht : t = 1 ∨ t = -1) (hr : r ∈ r5PhysP s H R e)
    (hy : y ∈ r5Window ((Q : ℝ) * r5WSize s R) ((H : ℝ) / ((M : ℝ) * N))) :
    (B : ℝ) * |r16Slope d M y t r| ≤ (H : ℝ) ^ (13 * r6η) := by
  have hD : (H : ℝ) ^ x.d ≤ d :=
    h.d.le.trans (Nat.cast_le.mpr (mem_Ico.mp (mem_filter.mp (mem_filter.mp hd).1).1).1)
  have hR : (H : ℝ) ^ (x.r + x.t) ≤ (r.1 : ℝ) * r.2 :=
    (r6_lower_mul h.r.le h.t.le).trans (by exact_mod_cast (r5_physP_bounds hr).1)
  have h₆ := h.mu.over (r6_lower_mul hD hR)
  have hH : R6Up H H 1 := ⟨by positivity, by simp⟩
  have hY := (hH.over (r6_lower_mul h.ml h.n.le)).raise (b := r6ι) (by linarith)
  have h₇ := (r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 5) (by norm_num)).plus
    ((r6_cst (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).times hY) (by linarith [r6_ιpos]) le_rfl
  have h₈ := (h₇.over (r6_lower_mul h.q.le h.w.le)).of_le (abs_nonneg y) (abs_le.mpr hy)
  have h₉ := (hb.times (h₆.times h₈)).raise (b := 13 * r6η) (by
    have hu : x.u ≤ 11 * r6η := by rcases x.cut with ⟨_, _, _, _, hu⟩ | ⟨_, _, _, _, hu⟩ <;> unfold r6η at * <;> linarith
    unfold R6AxisRel.b r6ι r6η
    unfold r6η at hu
    linarith [x.wt])
  have ht' : |(t : ℝ)| = 1 := by rcases ht with rfl | rfl <;> norm_num
  rw [r16Slope, abs_mul, abs_neg, abs_div, abs_mul, ht', one_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (d : ℝ) * r.1 * r.2), mul_assoc (d : ℝ)]
  exact h₉.le

theorem r17_size_rel (h : R6FitRel H M N Q D R s x) (hm : x.middle)
    (hf : R6Up H F x.f) (hb : R6Up H B x.b) :
    64 * (F : ℝ) * ((R : ℝ) * r5WSize (!s) R) * B ≤ H := by
  have hr := (r6_from_eq h.r).times (r6_from_eq h.t)
  have hh' := (((r6_cst (by norm_num : (0 : ℝ) ≤ 64) le_rfl).times hf).times hr).times hb
  obtain ⟨hi, _, _, hu⟩ := R6AxisRel.middle_lengths hm
  have hz : R6Up H (64 * (F : ℝ) * ((R : ℝ) * r5WSize (!s) R) * B) 1 := hh'.raise (by
    unfold R6AxisRel.wide at hu
    unfold r6ι
    linarith [x.b2, x.t0])
  simpa only [Real.rpow_one] using hz.le

theorem r17_row_sum_sharp_rel {P : Finset (ℕ × ℕ)} (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R s x) (hp : P ⊆ r5PhysP s H R e)
    (hc : ∀ a ∈ P, ∀ b ∈ P, a.1.Coprime b.2) :
    R6Up H (∑ r ∈ P, ∑ r' ∈ P, (r17RowZ r r' : ℝ) * r17RowG r r') (2 * x.wide + 5 * r6ι) := by
  have hR := r6_from_eq h.r
  have hT := r6_from_eq h.t
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)
  have ht := r5_wsize_pos (!s) hr
  have h₂ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  have h₁₆ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 16) (by norm_num)
  have h₁ := r6_log_factor (X := 2 * R) hl (by positivity)
    (by push_cast; exact (h₂.times hR).raise (by unfold r6ι; linarith [x.r2]))
  have h₃ := r6_log_factor (X := 2 * r5WSize (!s) R) hl (by positivity)
    (by push_cast; exact (h₂.times hT).raise (by unfold r6ι; linarith [x.r2, x.w0, x.wt]))
  push_cast at h₁ h₃
  have hs := ((((h₁₆.times (hR.power 2)).times (hT.power 2)).times h₁).times h₃)
  exact (hs.of_le (by positivity) (r17_row_sum hr hp hc)).raise
    (by unfold R6AxisRel.wide; push_cast; linarith)

theorem r17_row_log_rel {P : Finset (ℕ × ℕ)} (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R s x) (hp : P ⊆ r5PhysP s H R e)
    (hc : ∀ a ∈ P, ∀ b ∈ P, a.1.Coprime b.2)
    {W : (ℕ × ℕ) → (ℕ × ℕ) → ℝ} {b₀ : ℝ}
    (hW : ∀ r ∈ P, ∀ r' ∈ P, R6Up H (W r r')
      (b₀ + r6Log H (r17RowG r r') + r6Log H (r17RowZ r r'))) :
    R6Up H (∑ r ∈ P, ∑ r' ∈ P, W r r') (b₀ + 2 * x.wide + 5 * r6ι) := by
  have hr : 0 < R := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)
  have hc' := (r6_exact H b₀).times (r17_row_sum_sharp_rel hl h hp hc)
  rw [add_assoc]
  refine hc'.of_le (sum_nonneg fun a ha => sum_nonneg fun a' ha' => (hW a ha a' ha').nn) ?_
  rw [mul_sum]
  refine sum_le_sum fun a ha => ?_
  rw [mul_sum]
  refine sum_le_sum fun a' ha' => ?_
  have h₁ := r17_row_coord hr (hp ha)
  have hg : 0 < r17RowG a a' := Nat.gcd_pos_of_pos_left _ (mem_Icc.mp h₁.2).1
  have hz : 0 < r17RowZ a a' := by
    rw [r17_row_z hr hp hc ha ha']
    exact Nat.gcd_pos_of_pos_left _ (mem_Icc.mp h₁.1).1
  exact (hW a ha a' ha').le.trans_eq (by
    rw [Real.rpow_add r6_pos, Real.rpow_add r6_pos, r6_log_eq hg, r6_log_eq hz]; ring)

structure R17ShiftRel (H k j ℓ w : ℕ) (x : R6AxisRel) (β f₁ γ δ : ℝ) : Prop where
  sum : k = j + ℓ + w + 2
  l : (2 : ℝ) ^ ℓ ≤ (H : ℝ) ^ (2 * x.wide - γ)
  j₀ : (2 : ℝ) ^ j ≤ (H : ℝ) ^ (x.amplify β f₁ δ)
  l' : (H : ℝ) ^ (2 * x.wide - γ) ≤ 2 * (2 : ℝ) ^ ℓ
  j' : (H : ℝ) ^ (x.amplify β f₁ δ) ≤ 2 * (2 : ℝ) ^ j

theorem r17_shift_exists_rel (hk : H = 2 ^ k) (hm : x.middle) (hβ : β ≤ x.b + 10 * r6ι)
    (hf : 0 ≤ f₁) (hf' : f₁ ≤ x.f) (hδ : δ ≤ β) (hg : 0 ≤ γ) (hγ : γ ≤ 2 * x.wide)
    (hv : 0 ≤ f₁ + x.wide - γ + δ) : ∃ j ℓ w, R17ShiftRel H k j ℓ w x β f₁ γ δ := by
  obtain ⟨hj, hs, _, _⟩ := R6AxisRel.available hm hβ hf hf' hδ hg hv
  have h₁ : 1 ≤ (H : ℝ) ^ (x.amplify β f₁ δ) := Real.one_le_rpow hh.large.le (by linarith)
  have h₂ : 1 ≤ (H : ℝ) ^ (2 * x.wide - γ) := Real.one_le_rpow hh.large.le (by linarith)
  obtain ⟨j, hj₀, hj₁⟩ := exists_nat_pow_near h₁ (by norm_num : (1 : ℝ) < 2)
  obtain ⟨ℓ, hl₀, hl₁⟩ := exists_nat_pow_near h₂ (by norm_num : (1 : ℝ) < 2)
  rw [pow_succ'] at hj₁ hl₁
  have hsum : (2 : ℝ) ^ (j + ℓ + 2) ≤ 2 ^ k := calc
    _ = (2 : ℝ) ^ j * 2 ^ ℓ * 4 := by rw [pow_add, pow_add]; norm_num
    _ ≤ (H : ℝ) ^ (x.amplify β f₁ δ) * (H : ℝ) ^ (2 * x.wide - γ) * (H : ℝ) ^ r6ι :=
      mul_le_mul (mul_le_mul hj₀ hl₀ (by positivity) (by positivity))
        ((by norm_num : (4 : ℝ) ≤ 64).trans hh.small) (by positivity) (by positivity)
    _ ≤ (H : ℝ) ^ (1 : ℝ) := by
      rw [← Real.rpow_add r6_pos, ← Real.rpow_add r6_pos]
      exact r6_mono (by unfold r6ι; linarith only [hs])
    _ = _ := by rw [Real.rpow_one, hk]; push_cast; rfl
  have h₃ := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hsum
  exact ⟨j, ℓ, k - (j + ℓ + 2), by omega, hl₀, hj₀, hl₁.le, hj₁.le⟩

omit hh in
theorem R17ShiftRel.upper (h : R17ShiftRel H k j ℓ w x β f₁ γ δ) (hk : H = 2 ^ k) :
    (2 : ℝ) ^ (j + 1) ≤ H ∧ (2 : ℝ) ^ ℓ ≤ H := by
  have h₁ := h.sum
  rw [hk]; push_cast
  constructor <;> apply pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) <;> omega

theorem R17ShiftRel.overlap (h : R17ShiftRel H k j ℓ w x β f₁ γ δ)
    (hm : x.middle) (hβ : β ≤ x.b + 10 * r6ι)
    (hf : 0 ≤ f₁) (hf' : f₁ ≤ x.f) (hδ : δ ≤ β) (hg : 0 ≤ γ)
    (hv : 0 ≤ f₁ + x.wide - γ + δ)
    {P V D : ℝ} (hP : (H : ℝ) ^ (2 * x.wide - γ) ≤ P)
    (hV : (H : ℝ) ^ (f₁ + x.wide - γ + δ) = V) (hD : (H : ℝ) ^ δ = D) :
    (2 : ℝ) ^ (j + 1) * V / P ≤ 64 * max 1 D := by
  have hx := (R6AxisRel.available hm hβ hf hf' hδ hg hv).2.2.2
  have ha := ((r6_from_eq hV).times (r6_exact H (x.amplify β f₁ δ))).over hP
  have hj := h.j₀
  have hp := (Real.rpow_pos_of_pos r6_pos _).trans_le hP
  have hv' := (Real.rpow_pos_of_pos r6_pos _).trans_eq hV
  calc
    _ = 2 * (V * 2 ^ j / P) := by rw [pow_succ']; ring
    _ ≤ 64 * (V * (H : ℝ) ^ (x.amplify β f₁ δ) / P) := by gcongr; norm_num
    _ ≤ 64 * ((H : ℝ) ^ max 0 δ) :=
      mul_le_mul_of_nonneg_left (ha.raise (by linarith only [hx])).le (by norm_num)
    _ = _ := by rw [r17_pow_max, hD]

theorem R17ShiftRel.long (h : R17ShiftRel H k j ℓ w x β f₁ γ δ)
    (hm : x.middle) (hβ : β ≤ x.b + 10 * r6ι)
    (hf : 0 ≤ f₁) (hf' : f₁ ≤ x.f) (hδ : δ ≤ β) (hg : 0 ≤ γ)
    (hv : 0 ≤ f₁ + x.wide - γ + δ)
    {P G F B D : ℝ} (hP : (H : ℝ) ^ (2 * x.wide - γ) ≤ P) (hG : (H : ℝ) ^ γ ≤ G)
    (hF : (H : ℝ) ^ f₁ = F) (hB : R6Up H (64 * B) β) (hD : (H : ℝ) ^ δ = D) (hd : 1 ≤ D) :
    (rightC (j + 1) F + D) ^ 2 * F * (64 * B) ≤ 64 * P * D * G := by
  have hd' : 0 ≤ δ := r6_exp_le (H := H) (by rw [Real.rpow_zero, hD]; exact hd)
  let E := (H : ℝ) ^ (x.amplify β f₁ δ + f₁)
  have he : 0 < E := Real.rpow_pos_of_pos r6_pos _
  have ha := (R6AxisRel.available hm hβ hf hf' hδ hg hv).2.2.1
  have hde : D ≤ E := hD.symm.le.trans (r6_mono ha)
  have hp := (Real.rpow_pos_of_pos r6_pos _).trans_le hP
  have hg' := (Real.rpow_pos_of_pos r6_pos _).trans_le hG
  have hf'' := (Real.rpow_pos_of_pos r6_pos _).trans_eq hF
  have hc : rightC (j + 1) F ≤ 4 * E := calc
    _ = 4 * ((2 : ℝ) ^ j * F) := by unfold rightC; rw [pow_succ]; ring
    _ ≤ 4 * ((H : ℝ) ^ (x.amplify β f₁ δ) * F) := by gcongr; exact h.j₀
    _ = _ := by unfold E; rw [Real.rpow_add r6_pos, hF]
  have hc' : 0 ≤ rightC (j + 1) F := by unfold rightC; positivity
  have ht : E ^ 2 * F * (64 * B) ≤ P * D * G := by
    have hx := (((r6_exact H (x.amplify β f₁ δ + f₁)).power 2).times (r6_from_eq hF)).times hB
    exact hx.le.trans ((r6_mono (by
      unfold R6AxisRel.amplify
      rw [ite_eq_left hd']; push_cast; linarith)).trans (r6_lower_mul (r6_lower_mul hP hD.le) hG))
  have h₁ := hB.nn
  have h₂ := zero_lt_one.trans_le hd
  calc
    _ ≤ (5 * E) ^ 2 * F * (64 * B) := by gcongr; linarith
    _ = 25 * (E ^ 2 * F * (64 * B)) := by ring
    _ ≤ 64 * (P * D * G) := by gcongr; norm_num
    _ = _ := by ring

theorem r17_row_rpos_rel (h : R6FitRel H M N Q D R s x) : 0 < R :=
  Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.r)

theorem r17_row_wide_rel (h : R6FitRel H M N Q D R s x) :
    (H : ℝ) ^ x.wide = (R : ℝ) * r5WSize (!s) R := by
  rw [R6AxisRel.wide, Real.rpow_add r6_pos, h.r, h.t]

theorem r17_row_X_rel (hg : 0 < r17RowG r r') (x : R6AxisRel) :
    (H : ℝ) ^ (x.wide - r6Log H (r17RowG r r')) = (H : ℝ) ^ x.wide / r17RowG r r' := by
  rw [Real.rpow_sub r6_pos, r6_log_eq hg]

theorem r17_row_z_eq_rel (h : R6FitRel H M N Q D R s x)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e) :
    (H : ℝ) ^ (r6Log H (r17RowZ r r')) = ((r17RowL r r').gcd (r17RowR r r') : ℝ) := by
  have hR := r17_row_rpos_rel h
  have hg := r17_row_g_pos hR hr r'
  have hl := (r17_row_widths hR hr hr').1.1
  have ht := r5_wsize_pos (!s) hR
  have hL := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hl)
  exact r6_log_eq (Nat.gcd_pos_of_pos_left _ hL)

theorem r17_row_aux_up_rel (h : R6FitRel H M N Q D R s x)
    (he : e ∈ r4Aux H N) (hz : z = 1 ∨ z = e) : R6Up H z (x.a + 2 * r6ι) := by
  have hz' : z ≤ e := by rcases hz with rfl | rfl; exact r4_aux_pos he; exact le_rfl
  have hu := hz'.trans (r4_zero_aux_mem he).2
  exact (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).times h.e').of_le
    (Nat.cast_nonneg z) (by exact_mod_cast hu)).raise (by linarith)

theorem r17_row_g_up_rel (h : R6FitRel H M N Q D R s x)
    (hr : r ∈ r5PhysP s H R e) (r' : ℕ × ℕ) (he : e ∈ r4Aux H N) (hz : z = 1 ∨ z = e) :
    R6Up H (z * r17RowG r r' : ℕ) (r6Log H (r17RowG r r') + x.a + 2 * r6ι) := by
  have hg := r17_row_g_pos (r17_row_rpos_rel h) hr r'
  rw [Nat.cast_mul]
  exact ((r17_row_aux_up_rel h he hz).times (r6_from_eq (r6_log_eq hg))).raise (by linarith)

theorem r17_row_p_bounds_rel (h : R6FitRel H M N Q D R s x)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (he : e ∈ r4Aux H N) (hz : z = 1 ∨ z = e) :
    let γ := r6Log H (r17RowG r r')
    let P := (r.1 * r'.1) * (z * r.2.lcm r'.2)
    (H : ℝ) ^ (2 * x.wide - γ) ≤ P ∧ R6Up H P (2 * x.wide - γ + x.a + 4 * r6ι) := by
  intro γ P
  have hR := r17_row_rpos_rel h
  have hg := r17_row_g_pos hR hr r'
  have hx := r17_row_X_rel (H := H) hg x
  have hz' : 0 < z := by rcases hz with rfl | rfl; exact one_pos; exact r4_aux_pos he
  have h₁ : (H : ℝ) ^ γ ≤ (↑(z * r17RowG r r' : ℕ) : ℝ) := by
    rw [show (H : ℝ) ^ γ = r17RowG r r' from r6_log_eq hg]
    exact_mod_cast Nat.le_mul_of_pos_left _ hz'
  obtain ⟨hl, hr', _⟩ := r17_row_widths hR hr hr'
  rw [r17_row_wide_rel h] at hx
  have hlow := r6_lower_mul (r6_lower_mul h₁ (hx.le.trans hl.1)) (hx.le.trans hr'.1)
  have hX := (r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)).times (r6_from_eq hx)
  have hhigh := ((r17_row_g_up_rel h hr r' he hz).times
    (hX.of_le (Nat.cast_nonneg _) hl.2)).times (hX.of_le (Nat.cast_nonneg _) hr'.2)
  unfold P
  rw [r17_row_level hg z, Nat.cast_mul, Nat.cast_mul (z * r17RowG r r')]
  constructor
  · exact (r6_mono (by unfold γ; linarith)).trans hlow
  exact hhigh.raise (by unfold γ; linarith)

theorem r17_left_up_k_rel {P τ : ℕ} {U : ℝ} (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R s x) (he : e ∈ r4Aux H N)
    (hU : (H : ℝ) ^ u = U) (hu : u ≤ x.y - γ + 10 * r6ι)
    (hℓ : (2 : ℝ) ^ ℓ ≤ (H : ℝ) ^ (2 * x.wide - γ)) (hP : (H : ℝ) ^ (2 * x.wide - γ) ≤ P)
    (hτ : R6Up H τ r6ι) :
    R6Up H (U * (1 + leftLoss P e ℓ k τ U)) (u + 3 * x.a + 1 / 1000) := by
  have h₂ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  have hk : R6Up H ((2 : ℝ) ^ ℓ) (2 * x.wide - γ) := ⟨by positivity, hℓ⟩
  have hE := (r6_fit_rel_e h he).2
  have hv := (h₂.times hk).times (hE.power 2)
  have h₁ : u ≤ 2 * x.wide - γ + 2 * x.a + 5 * r6η := by
    unfold R6AxisRel.y at hu; unfold R6AxisRel.wide; unfold r6ι r6η at *
    linarith [x.r0, x.t0, x.a0]
  have h₂' : r6ι + (2 * x.wide - γ) + (x.a + 2 * r6ι) * ((2 : ℕ) : ℝ) ≤
      2 * x.wide - γ + 2 * x.a + 5 * r6η := by unfold r6ι r6η; norm_num; linarith
  have hs := (((r6_from_eq hU).plus hv h₁ h₂').over hP).raise (b := 2 * x.a + 1 / 100000)
    (by unfold r6ι r6η; linarith)
  have hg := hE.of_le (Nat.cast_nonneg (e.gcd P)) (Nat.cast_le.mpr (Nat.gcd_le_left _ (r4_aux_pos he)))
  have hlk : R6Up H ((k : ℝ) + 1) r6ι := hl.index.of_le (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hm := (((hlk.power 2).times (hτ.power 2)).times hg).times hs
  have hn := (r6_unit H).plus hm (c := 3 * x.a + 1 / 10000) (by linarith [x.a0])
    (by unfold r6ι; norm_num; linarith)
  unfold leftLoss
  exact ((r6_from_eq hU).times hn).raise (by unfold r6ι; linarith)

def r17GapRel (x : R6AxisRel) (f₁ δ γ u : ℝ) := (x.y - γ - u) + (x.f - f₁) + (x.b - δ)

set_option maxHeartbeats 600000 in
theorem r17_shape_up_rel {ρ σ : ℕ} {U V : ℝ} (hk : H = 2 ^ k) (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R s x)
    (hcn : 20 ≤ N * r5WSize s R) (hc : C ∈ r5Centers (N * r5WSize s R))
    (hρ : R ^ 2 ≤ ρ) (hρ' : ρ ≤ 4 * R ^ 2)
    (hσ : (H : ℝ) ^ (2 * x.t - γ) ≤ σ) (hσ' : (σ : ℝ) ≤ 4 * (H : ℝ) ^ (2 * x.t - γ))
    (hU : (H : ℝ) ^ u = U) (hV : (H : ℝ) ^ (f₁ + x.wide - γ + δ) = V)
    (hu₀ : 0 ≤ u) (hv₀ : 1 ≤ V) (hg : 0 ≤ γ) (hu : u ≤ x.y - γ + 10 * r6ι)
    (hf : f₁ ≤ x.f) (hd : δ ≤ x.b + 10 * r6ι) :
    R6Up H (shape 8 (xScale ρ σ k C U V)) (((x.y - γ - u) + (x.f - f₁) + (x.b - δ)) / 4 + 1 / 1000) := by
  have hR := r17_row_rpos_rel h
  have hp := (pow_pos hR 2).trans_le hρ
  have hs := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_le hσ)
  have hC := r5_centers_range hcn hc
  have hU' := (Real.rpow_pos_of_pos r6_pos _).trans_eq hU
  have hV' := zero_lt_one.trans_le hv₀
  have hv : 0 ≤ f₁ + x.wide - γ + δ := r6_exp_le (H := H) (by rw [Real.rpow_zero, hV]; exact hv₀)
  have hX := xScale_pos hp hs k (Nat.cast_pos.mpr hC.1) hU' hV'
  have ha : R6Up H ((4 * Real.pi / xScale ρ σ k C U V) ^ 2) (r17GapRel x f₁ δ γ u) := by
    rw [r17_inverse_scale k ρ σ C hU' hV' hp hs hC.1, ← hk]
    have h₄ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)
    have hσ₁ := (h₄.times (r6_exact H (2 * x.t - γ))).of_le (Nat.cast_nonneg _) hσ'
    have hρ₁ := (h₄.times ((r6_from_eq h.r).power 2)).of_le (Nat.cast_nonneg ρ) (by exact_mod_cast hρ')
    have h₁ := ((hσ₁.power 2).times ((r6_fit_rel_C h hC.2.2).power 2)).times hρ₁
    have h₂ : (H : ℝ) ^ ((1 : ℝ) + u + (f₁ + x.wide - γ + δ)) ≤ (H : ℝ) * U * V := by
      rw [Real.rpow_add r6_pos, Real.rpow_add r6_pos, Real.rpow_one, hU, hV]
    refine (h₁.over h₂).raise ?_
    unfold r17GapRel R6AxisRel.f R6AxisRel.b R6AxisRel.y R6AxisRel.wide
    push_cast; unfold r6η r6ι; linarith [x.wt, x.u0]
  have hglow : -20 * r6ι ≤ r17GapRel x f₁ δ γ u := by unfold r17GapRel; linarith
  have hghigh : r17GapRel x f₁ δ γ u ≤ 8 := by
    unfold R6AxisRel.wide at hv; unfold r17GapRel R6AxisRel.y
    have ht : x.t ≤ x.r := by linarith [x.w0, x.wt]
    have ha₁ := x.a1; unfold r6ι r6η at *; linarith [x.f2, x.b2, x.r2]
  refine r17_shape hl hX ?_ ha hglow hghigh
  have hClow : (H : ℝ) ^ (x.n + x.w - r6ι) ≤ C := by
    have hx' : N * r5WSize s R ≤ 3 * C := by have := hC.2.1; omega
    rw [Real.rpow_sub r6_pos, Real.rpow_add r6_pos, h.n, h.w]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)).mpr
    calc
      _ ≤ 3 * (C : ℝ) := by exact_mod_cast hx'
      _ ≤ _ := by rw [mul_comm (C : ℝ)]; gcongr; exact (by norm_num : (3 : ℝ) ≤ 64).trans hh.small
  have hdirect : R6Up H ((H : ℝ) * U * V / ((σ : ℝ) ^ 2 * C ^ 2 * ρ)) (14 / 1000000) := by
    have hσ₁ : (H : ℝ) ^ (2 * x.t - γ + (2 * x.t - γ)) ≤ (σ : ℝ) ^ 2 := by rw [sq]; exact r6_lower_mul hσ hσ
    have hC₁ : (H : ℝ) ^ (x.n + x.w - r6ι + (x.n + x.w - r6ι)) ≤ (C : ℝ) ^ 2 := by rw [sq]; exact r6_lower_mul hClow hClow
    have hρ₁ : (H : ℝ) ^ (x.r + x.r) ≤ ρ := by rw [Real.rpow_add r6_pos, h.r, ← sq]; exact_mod_cast hρ
    have h₁ := r6_lower_mul (r6_lower_mul hσ₁ hC₁) hρ₁
    have hH : R6Up H H 1 := ⟨by positivity, by rw [Real.rpow_one]⟩
    refine (((hH.times (r6_from_eq hU)).times (r6_from_eq hV)).over h₁).raise ?_
    have h₂ : x.u ≤ 11 * r6η := by rcases x.cut with hc' | hc'; exact hc'.2.2.2.2.le; rw [hc'.2.2.2.2]; unfold r6η; norm_num
    unfold R6AxisRel.y at hu; unfold R6AxisRel.f at hf; unfold R6AxisRel.b at hd
    unfold R6AxisRel.wide; unfold r6η r6ι at *; linarith [x.wt]
  have h₁ := r6_cst (H := H) (by positivity : 0 ≤ 4 * Real.pi) (by linarith [Real.pi_lt_four])
  have h₃ : R6Up H ((xScale ρ σ k C U V) ^ 2) (1 / 50000) := by
    rw [r6_box_x_sq k ρ σ C hU' hV', ← hk]
    exact ((h₁.power 2).times hdirect).raise (by unfold r6ι; norm_num)
  have h₄ := h₃.root
  rw [Real.sqrt_sq hX.le] at h₄
  exact h₄.raise (by norm_num)

theorem r17_row_sigma_rel (h : R6FitRel H M N Q D R s x)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e) :
    let γ := r6Log H (r17RowG r r')
    (H : ℝ) ^ (2 * x.t - γ) ≤ r.2.lcm r'.2 ∧ (r.2.lcm r'.2 : ℝ) ≤ 4 * (H : ℝ) ^ (2 * x.t - γ) := by
  intro γ
  have hR := r17_row_rpos_rel h
  have hg := r17_row_g_pos hR hr r'
  rw [Real.rpow_sub r6_pos, mul_comm (2 : ℝ) x.t,
    show (H : ℝ) ^ (x.t * 2) = ((H : ℝ) ^ x.t) ^ 2 by
      simpa only [Nat.cast_ofNat] using Real.rpow_mul_natCast (Nat.cast_nonneg (α := ℝ) H) x.t 2,
    h.t, show (H : ℝ) ^ γ = r17RowG r r' from r6_log_eq hg]
  exact (r17_row_widths hR hr hr').2.2

theorem r17_g_limit_rel (h : R6FitRel H M N Q D R s x) (hm : x.middle)
    (hr : r ∈ r5PhysP s H R e) (r' : ℕ × ℕ) :
    x.a + 3 * r6ι ≤ 2 * x.wide - r6Log H (r17RowG r r') := by
  have hg := r17_row_g_pos (r17_row_rpos_rel h) hr r'
  have hz : r17RowG r r' ≤ 2 * r5WSize (!s) R :=
    (Nat.gcd_le_left _ (r6_P_arith hr).2.1.pos).trans (r5_physP_bounds hr).2.2.1
  have hu : r6Log H (r17RowG r r') ≤ r6ι + x.t := by
    apply r6_exp_le (H := H)
    rw [r6_log_eq hg]
    exact le_trans (by exact_mod_cast hz : (r17RowG r r' : ℝ) ≤ 2 * r5WSize (!s) R)
      (((r6_cst (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).times (r6_from_eq h.t)).le)
  have hq := x.q1; have hd := x.d1; have hs := x.high; have ht := hm.1; have h₀ := x.a1; have hw := x.t0
  unfold R6AxisRel.wide
  rcases ht with ht | ht <;> unfold r6ι r6η at * <;> linarith

theorem r17_e_lt_rel (h : R6FitRel H M N Q D R s x) (hm : x.middle)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e) (he : e ∈ r4Aux H N)
    (hz : z = 1 ∨ z = e) : e < (r.1 * r'.1) * (z * r.2.lcm r'.2) := by
  have h₀ := r17_g_limit_rel h hm hr r'
  have h₁ := (r6_fit_rel_e h he).2.le
  have h₂ := (r17_row_p_bounds_rel h hr hr' he hz).1
  exact Nat.cast_lt (α := ℝ) |>.mp
    (h₁.trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hh.large
      (by linarith only [h₀, r6_ιpos])).trans_le h₂))

theorem r17_u_rel (h : R6FitRel H M N Q D R s x) (he : e ∈ r4Aux H N)
    (hcn : 20 ≤ N * r5WSize s R) (hc : C ∈ r5Centers (N * r5WSize s R))
    {σ : ℕ} (hσ : (σ : ℝ) ≤ 4 * (H : ℝ) ^ (2 * x.t - γ))
    (hi : i ∈ r16Steps (r6DispY N e C (r6BoxU H) σ)) :
    r17Exp H i ≤ x.y - γ + 10 * r6ι := by
  have h₂ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)
  have h₄ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)
  have h₁ := (h₄.times (r6_exact H (2 * x.t - γ))).of_le (Nat.cast_nonneg _) hσ
  have hC := r6_fit_rel_C h (r5_centers_range hcn hc).2.2
  have h₃ := (r6_fit_rel_e h he).2.times (h₁.times (h₂.times hC))
  have h₅ := h₂.times ((r6_exact H r6η).times (h₃.over h.n.le))
  apply r6_exp_le (H := H)
  rw [r17_exp]
  refine (r16_step_le hi).trans ?_
  unfold r6DispY; push_cast
  exact (h₅.raise (by unfold R6AxisRel.y; linarith only [x.wt, r6_ιpos])).le

def r17DeltaRel (H b v : ℕ) (x : R6AxisRel) (γ : ℝ) :=
  r17Exp H v - (r17Exp H b + x.wide - γ)

theorem r17_delta_rel (H b v : ℕ) [R6Large H] (x : R6AxisRel) (γ : ℝ) :
    (H : ℝ) ^ (r17Exp H b + x.wide - γ + r17DeltaRel H b v x γ) = (2 : ℝ) ^ v ∧
      (2 : ℝ) ^ b * ((H : ℝ) ^ (x.wide - γ) * (H : ℝ) ^ (r17DeltaRel H b v x γ)) = 2 ^ v := by
  have hu : r17Exp H b + x.wide - γ + r17DeltaRel H b v x γ = r17Exp H v := by unfold r17DeltaRel; ring
  refine ⟨by rw [hu, r17_exp], ?_⟩
  rw [← r17_exp (H := H) b, ← Real.rpow_add r6_pos, ← Real.rpow_add r6_pos, ← r17_exp (H := H) v]
  exact congrArg (fun a : ℝ => (H : ℝ) ^ a) (by linarith only [hu])

theorem r17_delta_le_rel (h : R6FitRel H M N Q D R s x)
    (hr : r ∈ r5PhysP s H R e)
    (hv : v ∈ r17Cells k (r17Span b B (r17X s R r r'))) :
    let γ := r6Log H (r17RowG r r')
    (H : ℝ) ^ (r17DeltaRel H b v x γ) ≤ 64 * B := by
  intro γ
  have hg := r17_row_g_pos (r17_row_rpos_rel h) hr r'
  have he : r17X s R r r' = (H : ℝ) ^ (x.wide - γ) := by
    rw [r17X, r17_row_X_rel hg x, r17_row_wide_rel h]
  have h₁ := (mem_filter.mp hv).2
  rw [r17Span, he, ← (r17_delta_rel H b v x γ).2] at h₁
  have hh₀ : (0 : ℝ) < H := r6_pos
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < (2 : ℝ) ^ b * (H : ℝ) ^ (x.wide - γ))
  exact le_trans (by rw [mul_assoc]) (h₁.trans_eq (by ring))

theorem r17_choose_rel (hk : H = 2 ^ k) (h : R6FitRel H M N Q D R s x)
    (hm : x.middle) (hr : r ∈ r5PhysP s H R e)
    (hF : R6Up H F x.f) (hB : R6Up H B x.b) (hb : b ∈ r17Slices k F)
    (hv : v ∈ r17Cells k (r17Span b B (r17X s R r r'))) :
    let γ := r6Log H (r17RowG r r')
    let δ := r17DeltaRel H b v x γ
    r17Exp H b ≤ x.f ∧ δ ≤ x.b + 10 * r6ι ∧ 0 ≤ r17Exp H b + x.wide - γ + δ ∧
      ∃ j ℓ w, R17ShiftRel H k j ℓ w x (x.b + 10 * r6ι) (r17Exp H b) γ δ := by
  intro γ δ
  have hh₁ : (2 : ℝ) ^ b ≤ F := by exact_mod_cast (mem_filter.mp hb).2
  have hf : r17Exp H b ≤ x.f := r6_exp_le (H := H) (by rw [r17_exp]; exact hh₁.trans hF.le)
  have hD := r17_delta_le_rel h hr hv
  have h₁ := (r6_cst (by norm_num : (0 : ℝ) ≤ 64) le_rfl).times hB
  have hd : δ ≤ x.b + 10 * r6ι := r6_exp_le (H := H) (hD.trans
    (h₁.raise (by linarith only [r6_ιpos])).le)
  have h₀ : 0 ≤ r17Exp H b + x.wide - γ + δ := by
    unfold δ r17DeltaRel; linarith only [r17_exp_nn (H := H) v]
  have hg : 0 ≤ γ := r6_log_nn (r17_row_g_pos (r17_row_rpos_rel h) hr r')
  exact ⟨hf, hd, h₀, r17_shift_exists_rel hk hm le_rfl (r17_exp_nn b) hf hd hg
    (by unfold γ; linarith only [r17_g_limit_rel h hm hr r', x.a0, r6_ιpos]) h₀⟩

theorem r17_i_le_rel (hk : H = 2 ^ k) (hg : 0 ≤ γ) (hu : r17Exp H i ≤ x.y - γ + 10 * r6ι) :
    i ≤ k := by
  have hy : x.y - γ + 10 * r6ι ≤ 1 := by
    have h₁ := x.a1; unfold R6AxisRel.y r6ι r6η; unfold r6η at h₁
    linarith only [h₁, x.wt, x.r2, x.w0, hg]
  have h₀ := r6_mono (H := H) (hu.trans hy)
  rw [r17_exp, Real.rpow_one, hk] at h₀
  push_cast at h₀
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp h₀

theorem r17_left_tau_rel (hk : H = 2 ^ k) (h : R6FitRel H M N Q D R s x)
    (he : e ∈ r4Aux H N) (hc : leftDivConst ≤ H)
    (hshift : R17ShiftRel H k j ℓ w x β f₁ γ δ) :
    LeftTau H e ℓ k (r3Tau (H ^ 128)) := by
  have h₂ : e ≤ H ^ 2 := by
    have hu := (r6_fit_rel_e h he).2.raise (b := 2) (by
      have hx := x.a1; unfold r6η at hx; unfold r6ι; linarith)
    exact_mod_cast (by simpa only [Real.rpow_two] using hu.le : (e : ℝ) ≤ (H : ℝ) ^ 2)
  exact r17_left_tau hk hc h₂ (by have := hshift.sum; omega)

theorem r17_spec_up_rel {G L R₀ τ : ℕ} {F₀ B₀ D₀ W c Q A E : ℝ}
    (hH : H = 2 ^ k) (hl : R6Slow H k J)
    (hk : k = j + ℓ + w + 2) (hℓ : (H : ℝ) ^ (2 * x.wide - γ) ≤ 2 * 2 ^ ℓ)
    (hj : (H : ℝ) ^ (x.amplify β f₁ δ) ≤ 2 * 2 ^ j)
    (hQ : R6Up H Q r6ι) (hF : R6Up H F₀ f₁) (hB : R6Up H B₀ β)
    (hD : R6Up H D₀ δ) (hG : R6Up H G (γ + x.a + 2 * r6ι)) (hz : R6Up H (L.gcd R₀) ζ)
    (hτ : R6Up H ((τ : ℝ) ^ 4) r6ι) (hW : R6Up H W (14 * r6η)) (hc : R6Up H c r6ι)
    (ha : R6Up H A (((x.y - γ - u) + (x.f - f₁) + (β - δ)) / 4 + 1 / 1000))
    (he : R6Up H E (u + 3 * x.a + 1 / 1000)) :
    R6Up H (Q * A * shiftCost ℓ w *
      (Real.sqrt E * Real.sqrt (c * rowSize k τ G L R₀ F₀ B₀ D₀ W)))
      (x.price16 β f₁ δ γ u ζ - (x.n + x.r - x.a + 2 * x.wide) + 3 / 1000) := by
  have hs := r17_shift_up hH hl hk hℓ hj
  have hr : R6Up H (c * rowSize k τ G L R₀ F₀ B₀ D₀ W) (f₁ + β + max 0 δ + γ + ζ + 1 / 10000) := by
    have hd : R6Up H (max 1 D₀) (max 0 δ) :=
      ⟨le_trans zero_le_one (le_max_left _ _), max_le
        ((r6_unit H).raise (le_max_left _ _)).le (hD.raise (le_max_right _ _)).le⟩
    have hi := hl.index.of_le (by positivity : 0 ≤ (k : ℝ) + 1) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hw := ((r6_unit H).plus hW (by linarith [r6_ηpos]) le_rfl).power 6
    have hp := ((((hF.times hB).times hd).times hG).times hz).times hτ
    refine (hc.times ((hp.times (hi.power 4)).times hw)).raise ?_
    have ha' := x.a1; unfold r6η at ha'; unfold r6ι r6η; push_cast; linarith
  refine (((hQ.times ha).times hs).times (he.root.times hr.root)).raise ?_
  unfold R6AxisRel.price16 r6ι; linarith

set_option maxHeartbeats 750000 in
theorem r17_box_up_rel {ρ σ G L R₀ : ℕ} [NeZero e] {F₀ X D₀ V θ φ : ℝ}
    {t s₀ α : ℤ} {S : Finset ℕ}
    (p : R17SpecReady H) (ready : R17RowReady H)
    (hH : H = 2 ^ k) (hl : R6Slow H k J)
    (sh : R17ShiftRel H k j ℓ w x (x.b + 10 * r6ι) f₁ γ δ)
    (hρ : Odd ρ) (hs : Odd (z * σ)) (hc : ρ.Coprime (z * σ)) (ht : |t * s₀| = 1)
    (ha : |α| = 1) (hC : 0 < C) (hN : 0 < N)
    (he : e < ρ * (z * σ)) (hL : LeftTau H e ℓ k (r3Tau (H ^ 128)))
    (hr : RightRange (ρ * (z * σ)) G L R₀ j k (r3Tau (H ^ 128)) H F₀ X D₀ B 64 S)
    (hθ : (64 * B : ℝ) * |θ| ≤ (H : ℝ) ^ (14 * r6η)) (hφ : (64 * B : ℝ) * |φ| ≤ (H : ℝ) ^ (14 * r6η))
    (hv : F₀ * (X * D₀) = V) (hU : (H : ℝ) ^ u = (2 : ℝ) ^ i)
    (hF : (H : ℝ) ^ f₁ = F₀) (hB : R6Up H B x.b) (hD : (H : ℝ) ^ δ = D₀)
    (hG : R6Up H G (γ + x.a + 2 * r6ι)) (hz : (H : ℝ) ^ ζ = (L.gcd R₀ : ℝ))
    (hf : 0 ≤ f₁) (hfx : f₁ ≤ x.f) (hd : δ ≤ x.b + 10 * r6ι) (hg : 0 ≤ γ)
    (hu : u ≤ x.y - γ + 10 * r6ι)
    (hshape : R6Up H (shape 8 (xScale ρ σ k C (2 ^ i) V))
      (((x.y - γ - u) + (x.f - f₁) + (x.b - δ)) / 4 + 1 / 1000))
    (hleft : R6Up H (2 ^ i * (1 + leftLoss (ρ * (z * σ)) e ℓ k (r3Tau (H ^ 128)) (2 ^ i)))
      (u + 3 * x.a + 1 / 1000)) :
    R6Up H ‖r16Box H ρ σ e N C z s₀ t i (leftBand V) (r17Vector B S α L R₀ θ φ V)‖
      (x.z - (x.n + x.r - x.a + 2 * x.wide) + γ + ζ - 4 / 1000) := by
  have h₀ : 1 ≤ (H : ℝ) := R6Large.large.le
  have hp : 1 ≤ ((ρ * (z * σ) : ℕ) : ℝ) := by exact_mod_cast (hρ.mul hs).pos
  have hx : u ≤ 1 := by
    have ha' := x.a1; unfold R6AxisRel.y at hu; unfold r6η r6ι at *
    linarith only [hu, hg, x.r2, x.w0, x.wt, ha']
  have hI : (2 : ℝ) ^ i ≤ H := hU.symm.le.trans ((r6_mono hx).trans_eq (Real.rpow_one _))
  have hi : (2 : ℝ) ^ i / e ≤ 2 ^ k := by
    refine (div_le_self (by positivity) (show 1 ≤ (e : ℝ) by exact_mod_cast NeZero.pos e)).trans ?_
    simpa only [hH, Nat.cast_pow, Nat.cast_ofNat] using hI
  have hK : (2 : ℝ) ^ ℓ * 2 ^ i / ((ρ * (z * σ) : ℕ) : ℝ) ≤ (H : ℝ) ^ 16 := by
    refine (div_le_self (by positivity) hp).trans ?_
    exact (mul_le_mul (sh.upper hH).2 hI (by positivity) (by positivity)).trans
      ((sq (H : ℝ)).symm.le.trans (pow_le_pow_right₀ h₀ (by decide)))
  have hβ : 0 ≤ x.b := r6_exp_le (H := H) (by rw [Real.rpow_zero]; exact hr.b.trans hB.le)
  have hl' : 0 < L := Nat.cast_pos.mp (hr.size.trans_le hr.left)
  have hz' : 0 ≤ ζ := r6_exp_le (H := H) (by rw [Real.rpow_zero, hz]; exact_mod_cast Nat.gcd_pos_of_pos_left R₀ hl')
  obtain ⟨Q₀, _, hq, hb⟩ := p
  have hspec := hb hρ hs hc ht ha hC hN sh.sum he hi hL hK hr hθ hφ
  rw [hv, ← hH] at hspec
  have hup := (r17_spec_up_rel hH hl sh.sum sh.l' sh.j' hq (r6_from_eq hF)
    (hB.raise (by linarith only [r6_ιpos])) (r6_from_eq hD) hG (r6_from_eq hz)
    ready.tau (r6_exact _ _) (r6_cst (by norm_num) le_rfl)
    (hshape.raise (by linarith only [r6_ιpos])) hleft).of_le (norm_nonneg _) hspec
  exact hup.raise (by linarith only [x.paid (by linarith only [hβ, r6_ιpos]) le_rfl hf hfx hd hg hz' hu, r6_ιpos])

def r17PriceRel (H : ℕ) (x : R6AxisRel) (r r' : ℕ × ℕ) :=
  x.z - (x.n + x.r - x.a + 2 * x.wide) + r6Log H (r17RowG r r') + r6Log H (r17RowZ r r') - 4 / 1000

def R17SingleRel (H k N R C e F B : ℕ) [NeZero e] (s : Bool) (x : R6AxisRel)
    (r r' : ℕ × ℕ) (α : ℤ) (θ φ : ℝ) : Prop :=
  ∀ b ∈ r17Slices k F, ∀ v ∈ r17Cells k (r17Span b B (r17X s R r r')),
    ∀ i ∈ r17Steps H N e C r r', ∀ t : ℤ, t = 1 ∨ t = -1 → ∀ z : ℕ, z = 1 ∨ z = e →
    R6Up H ‖r16Box H (r.1 * r'.1) (r.2.lcm r'.2) e N C z α t i
      (leftBand (2 ^ v)) (r17Vec F B b v α r r' θ φ)‖ (r17PriceRel H x r r')

set_option maxHeartbeats 1200000 in
theorem r17_cell_right_rel {S : Finset ℕ} {F₀ B₀ D₀ : ℝ}
    (h₀ : R17RowReady H) (hH : H = 2 ^ k)
    (h : R6FitRel H M N Q D R s x) (hm : x.middle)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (he : e ∈ r4Aux H N) (hz : z = 1 ∨ z = e)
    (hF : R6Up H F₀ x.f) (hB : R6Up H B₀ x.b) (hb : 1 ≤ B₀)
    (hS : ∀ f ∈ S, F₀ ≤ (f : ℝ) ∧ (f : ℝ) ≤ 2 * F₀)
    (hγ : γ = r6Log H (r17RowG r r'))
    (hshift : R17ShiftRel H k j ℓ w x (x.b + 10 * r6ι) f₁ γ δ)
    (hFe : (H : ℝ) ^ f₁ = F₀) (hD : (H : ℝ) ^ δ = D₀)
    (hf : 0 ≤ f₁) (hv : 0 ≤ f₁ + x.wide - γ + δ) (hd' : D₀ ≤ 64 * B₀) :
    let X := (H : ℝ) ^ x.wide / r17RowG r r'
    let P := (r.1 * r'.1) * (z * r.2.lcm r'.2)
    let G := z * r17RowG r r'
    RightRange P G (r17RowL r r') (r17RowR r r') j k (r3Tau (H ^ 128))
      H F₀ X D₀ B₀ 64 S := by
  intro X P G
  have hR := r17_row_rpos_rel h
  have hg₀ := r17_row_g_pos hR hr r'
  have hg : 0 ≤ γ := hγ.symm ▸ (r6_log_nn (H := H) hg₀)
  have hp : (H : ℝ) ^ (2 * x.wide - γ) ≤ P := by rw [hγ]; exact (r17_row_p_bounds_rel h hr hr' he hz).1
  have hz' : 0 < z := by rcases hz with rfl | rfl; exact one_pos; exact r4_aux_pos he
  have hGpos : 0 < G := Nat.mul_pos hz' hg₀
  have hG : (H : ℝ) ^ γ ≤ G := by rw [hγ, r6_log_eq hg₀]; unfold G; exact_mod_cast Nat.le_mul_of_pos_left (r17RowG r r') hz'
  have hV : (H : ℝ) ^ (f₁ + x.wide - γ + δ) = F₀ * (X * D₀) := by
    rw [show f₁ + x.wide - γ + δ = f₁ + (x.wide - γ + δ) by ring,
      Real.rpow_add r6_pos, Real.rpow_add r6_pos, hFe, hD, hγ, r17_row_X_rel hg₀]
  have hf' : f₁ ≤ x.f := r6_exp_le (H := H) (hFe.le.trans hF.le)
  have hb' : R6Up H (64 * B₀) (x.b + 10 * r6ι) :=
    ((r6_cst (by norm_num : (0 : ℝ) ≤ 64) le_rfl).times hB).raise (by linarith only [r6_ιpos])
  have hd : δ ≤ x.b + 10 * r6ι := r6_exp_le (H := H) (hD.le.trans (hd'.trans hb'.le))
  have hFpos : 0 < F₀ := (Real.rpow_pos_of_pos r6_pos _).trans_eq hFe
  have hDpos : 0 < D₀ := (Real.rpow_pos_of_pos r6_pos _).trans_eq hD
  have hXpos : 0 < X := div_pos (Real.rpow_pos_of_pos r6_pos _) (by exact_mod_cast hg₀)
  have heX : (H : ℝ) ^ (x.wide - r6Log H (r17RowG r r')) = X := r17_row_X_rel hg₀ x
  have hX₀ : R6Up H X 1 := (r6_from_eq heX).raise (by unfold R6AxisRel.wide; linarith [x.r2, x.w0, x.wt])
  have hF₀ := hF.raise x.f2
  have hD₀ : R6Up H D₀ 1 :=
    (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 64) le_rfl).times hB).of_le hDpos.le hd').raise
      (by unfold r6ι; linarith [x.b2, x.r2, x.w0, x.wt])
  have hD₂ : D₀ ≤ (2 : ℝ) ^ k := by
    have ht : D₀ ≤ (H : ℝ) := by simpa only [Real.rpow_one] using hD₀.le
    rw [hH, Nat.cast_pow, Nat.cast_ofNat] at ht; exact ht
  have hwidth := r17_row_widths hR hr hr'
  dsimp only at hwidth
  rw [← r17_row_wide_rel h] at hwidth
  have hBX : B₀ ≤ (G : ℝ) * X := by
    have hb₁ := (hB.raise (show x.b ≤ x.wide from x.b2)).le
    have hex : (G : ℝ) * X = z * (H : ℝ) ^ x.wide := by unfold X G; rw [Nat.cast_mul]; field_simp
    rw [hex]; exact hb₁.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hz'))
  obtain ⟨ho₁, ho₂⟩ := r17_row_odd h₀ hr hr' he hz
  have hPo : Odd P := ho₁.mul ho₂
  have hPu : R6Up H P 128 := (r17_row_p_bounds_rel h hr hr' he hz).2.raise (by
    have ha := x.a1; unfold r6η at ha; unfold r6ι R6AxisRel.wide; linarith [x.r2, x.w0, x.wt])
  have h₁ (f : ℕ) (hfS : f ∈ S) : f < R * r5WSize (!s) R := by
    have hfl : f < R := by
      have h₂ := ((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).times hF).le
      have h₃ : r6ι + x.f < x.r := by unfold r6ι; linarith [(R6AxisRel.middle_lengths hm).1]
      exact Nat.cast_lt.mp (((hS _ hfS).2.trans h₂).trans_lt ((Real.rpow_lt_rpow_of_exponent_lt hh.large h₃).trans_eq h.r))
    exact hfl.trans_le (Nat.le_mul_of_pos_right _ (r5_wsize_pos _ hR))
  have hi := (hshift.upper hH).1
  refine ⟨hGpos, hFpos, hXpos, hwidth.1.1, hDpos, hb, hBX, by norm_num,
    hshift.overlap hm le_rfl hf hf' hd hg hv hp hV hD, ?_, ?_⟩
  · intro _
    refine ⟨hS, ?_⟩
    intro n hn hₙ
    exact r17_row_divisors hn (hₙ.trans (((r17_row_cutoff hF₀ hX₀ hD₀ hi).2).raise (by norm_num : (4 : ℝ) ≤ 128)).le)
  intro hgt
  refine ⟨?_, hd', r17_row_overlap hF₀ hX₀ hD₀ hi hPo.pos, r17_row_divisors hPo.pos hPu.le,
    hshift.long hm le_rfl hf hf' hd hg hv hp hG hFe hb' hD hgt.le⟩
  refine ⟨r17_row_level hg₀ z, hPo, hFpos, hXpos, hgt.le, hD₂, hS, hwidth.1, hwidth.2.1, ?_, ?_, ?_⟩
  · intro f hfs; unfold G; rw [mul_assoc, r17_row_L_exact]
    exact (h₁ _ hfs).trans_le ((r5_physP_bounds hr').1.trans (Nat.le_mul_of_pos_left _ hz'))
  · intro f hfs; unfold G; rw [mul_assoc, r17_row_R_exact]
    exact (h₁ _ hfs).trans_le ((r5_physP_bounds hr).1.trans (Nat.le_mul_of_pos_left _ hz'))
  intro n hn hₙ
  exact r17_row_divisors hn (hₙ.trans (r17_row_range h₀ hH hFpos hXpos hgt.le hF₀ hX₀ hD₀ hi).le)

set_option maxHeartbeats 1700000 in
set_option maxRecDepth 5500 in
theorem r17_single_rel [NeZero e] {α : ℤ} {θ φ : ℝ}
    (p : R17SpecReady H) (q : R17RowReady H) (h₀ : leftDivConst ≤ H)
    (hk : H = 2 ^ k) (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R s x) (hm : x.middle)
    (he : e ∈ r4Aux H N) (hcn : 20 ≤ N * r5WSize s R) (hc : C ∈ r5Centers (N * r5WSize s R))
    (hF : R6Up H F x.f) (hB : R6Up H B x.b) (hB' : 0 < B)
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (hcop : r.1.Coprime r'.2) (hcop' : r'.1.Coprime r.2)
    (ha : α = 1 ∨ α = -1)
    (hθ : (64 * B : ℝ) * |θ| ≤ (H : ℝ) ^ (14 * r6η))
    (hφ : (64 * B : ℝ) * |φ| ≤ (H : ℝ) ^ (14 * r6η)) :
    R17SingleRel H k N R C e F B s x r r' α θ φ := by
  intro b hb v hv i hi t ht z hz
  let γ := r6Log H (r17RowG r r')
  let ζ := r6Log H (r17RowZ r r')
  let δ := r17DeltaRel H b v x γ
  let X := (H : ℝ) ^ x.wide / r17RowG r r'
  have hR := r17_row_rpos_rel h
  have hg' := r17_row_g_pos hR hr r'
  have hg : 0 ≤ γ := r6_log_nn hg'
  obtain ⟨hf, hd, hhv, j, ℓ, w, hshift⟩ := r17_choose_rel hk h hm hr hF hB hb hv
  have hρ := r17_row_rho hr hr'
  have hσ := r17_row_sigma_rel h hr hr'
  have hch := r17_row_cop hr hr' hcop hcop' hz
  have ho := r17_row_odd q hr hr' he hz
  have hP := (r17_row_p_bounds_rel h hr hr' he hz).1
  have hN := Nat.cast_pos.mp ((Real.rpow_pos_of_pos r6_pos _).trans_eq h.n)
  have hC := (r5_centers_range hcn hc).1
  have hps := r17_e_lt_rel h hm hr hr' he hz
  have hu := r17_u_rel h he hcn hc hσ.2 hi
  have htau := r17_left_tau_rel hk h he h₀ hshift
  have ha' : |α| = 1 := by rcases ha with rfl | rfl <;> norm_num
  have ht' : |t * α| = 1 := by rcases ht with rfl | rfl <;> simp [ha']
  have hU := r17_exp (H := H) i
  have hFe := r17_exp (H := H) b
  have hfi := r17_exp_nn (H := H) b
  have hbi : (1 : ℝ) ≤ B := by exact_mod_cast hB'
  have hf₁ := (r6_from_eq hFe).raise hf
  have hD' := r17_delta_le_rel h hr hv
  have hS : ∀ f ∈ r17Slice F b, (2 : ℝ) ^ b ≤ f ∧ (f : ℝ) ≤ 2 * (2 : ℝ) ^ b :=
    fun _ hf => (r17_slice_range hf).2
  have hr₀ := r17_cell_right_rel q hk h hm hr hr' he hz hf₁ hB hbi hS
    (show γ = r6Log H (r17RowG r r') from rfl) hshift hFe (rfl : (H : ℝ) ^ δ = (H : ℝ) ^ δ)
      hfi hhv hD'
  have ht₀ := r17_delta_rel H b v x γ
  have hV : (2 : ℝ) ^ b * (X * (H : ℝ) ^ δ) = 2 ^ v := by
    rw [show X = (H : ℝ) ^ (x.wide - γ) from (r17_row_X_rel hg' x).symm]
    exact ht₀.2
  have hh₁ := r17_shape_up_rel hk hl h hcn hc hρ.1 hρ.2 hσ.1 hσ.2 hU ht₀.1
    (r17_exp_nn i) (one_le_pow₀ (by norm_num)) hg hu hf hd
  have hh₂ := r17_left_up_k_rel hl h he hU hu hshift.l hP (r17_tau_small q)
  exact r17_box_up_rel p q hk hl hshift ho.1 ho.2 hch ht' ha' hC hN hps htau hr₀
    hθ hφ hV hU hFe hB rfl (r17_row_g_up_rel h hr r' he hz) (r17_row_z_eq_rel h hr hr')
    hfi hf hd hg hu hh₁ hh₂

theorem r17_sum_row_rel [NeZero e] {α : ℤ} {θ φ : ℝ}
    (hk : H = 2 ^ k) (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R s x) (he : e ∈ r4Aux H N)
    (hcn : 20 ≤ N * r5WSize s R) (hc : C ∈ r5Centers (N * r5WSize s R))
    (hr : r ∈ r5PhysP s H R e) (hr' : r' ∈ r5PhysP s H R e)
    (hp : R17SingleRel H k N R C e F B s x r r' α θ φ) :
    R6Up H ‖r17Value k F B R s α r r' θ φ (r17Mode H N e C α)‖
      (x.z - 2 * x.wide - 3 / 1000 + r6Log H (r17RowG r r') + r6Log H (r17RowZ r r')) := by
  have hnorm : R6Up H ((N : ℝ) * Real.sqrt (r.1 * r'.1 : ℕ) / e) (x.n + x.r - x.a + r6ι) := by
    have h₂ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)
    have hρ := (h₂.times ((r6_from_eq h.r).power 2)).of_le (Nat.cast_nonneg (α := ℝ) (r.1 * r'.1))
      (by exact_mod_cast (r17_row_rho hr hr').2)
    exact (((r6_from_eq h.n).times hρ.root).over (r6_fit_rel_e h he).1).raise (by norm_num; linarith only [r6_ιpos])
  have hsteps : R6Up H (r17Steps H N e C r r').card r6ι :=
    r17_count hl fun _ hi => r17_i_le_rel hk (r6_log_nn (r17_row_g_pos (r17_row_rpos_rel h) hr r'))
      (r17_u_rel h he hcn hc (r17_row_sigma_rel h hr hr').2 hi)
  have hf : R6Up H (r17Slices k F).card r6ι :=
    r17_count hl fun _ hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  have hg (b : ℕ) : R6Up H (r17Cells k (r17Span b B (r17X s R r r'))).card r6ι :=
    r17_count hl fun _ hi => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hi).1)
  have hleft (b : ℕ) (hb : b ∈ r17Slices k F) (v : ℕ) (hv : v ∈ r17Cells k (r17Span b B (r17X s R r r'))) :
      R6Up H ‖∑ n ∈ leftBand (2 ^ v), star (r17Vec F B b v α r r' θ φ n) *
        r17Mode H N e C α (n, r.1 * r'.1, r.2.lcm r'.2)‖
        (x.n + x.r - x.a + r17PriceRel H x r r' + 3 * r6ι) := by
    have h₃ := r6_sum_up hsteps (fun _ _ => r6_exact H (r17PriceRel H x r r'))
    have h₄ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 4) (by norm_num)
    have hρ := (pow_pos (r17_row_rpos_rel h) 2).trans_le (r17_row_rho hr hr').1
    have hσ := Nat.lcm_pos (r6_P_arith hr).2.1.pos (r6_P_arith hr').2.1.pos
    have hC := (r5_centers_range hcn hc).1
    refine ((hnorm.times (h₄.times h₃)).of_le (norm_nonneg _) ?_).raise (by linarith)
    exact r16_row_bound he hC hρ hσ α (leftBand (2 ^ v)) (r17Vec F B b v α r r' θ φ)
      (r6DispY N e C (r6BoxU H) (r.2.lcm r'.2)) (fun _ => (H : ℝ) ^ (r17PriceRel H x r r'))
      (fun _ hi _ ht _ hz => (hp b hb v hv _ hi _ ht _ hz).le)
  have hx := r6_sum_up hf fun b hb => r6_sum_up (hg b) fun v hv => hleft b hb v hv
  unfold r17Value
  exact (hx.of_le (norm_nonneg _) ((norm_sum_le _ _).trans
    (sum_le_sum fun _ _ => norm_sum_le _ _))).raise (by unfold r17PriceRel r6ι; linarith)

theorem r17_cost_square_rel (hk : H = 2 ^ k) (hl : R6Slow H k J)
    (h : R6FitRel H M N Q D R s x) (hf : R6Up H F x.f) (hb : R6Up H B x.b)
    (hn : 20 ≤ N * r5WSize s R) (he : e ∈ r4Aux H N) :
    R6Up H (r5SquareBound s H N R e (fun C =>
      r6GeoCost s N R e F B C k 0 (1 / (H : ℝ) ^ 2 + (H : ℝ) ^ (x.z - 1 / 1000)) 0))
      (x.z - 1591 * r6ι) := by
  have hoff : R6Up H (r6OffCost F B R (r5WSize (!s) R) (r5WSize s R) e k
      0 N (1 / (H : ℝ) ^ 2 + (H : ℝ) ^ (x.z - 1 / 1000)) 0) (x.z - 1598 * r6ι) := by
    have hR := r6_from_eq h.r; have hT := r6_from_eq h.t; have hN := r6_from_eq h.n; have hW := r6_from_eq h.w
    have hE := (r6_fit_rel_e h he).1
    have hX := r6_real_height_rel hf hb hR hT hW
    have hY : R6Up H (2 ^ k : ℕ) 1 := by rw [← hk]; exact ⟨by positivity, by simp⟩
    have hτ := hl.tau (2 ^ k * r3Height B F R (r5WSize (!s) R) (r5WSize s R))
      (by rw [Nat.cast_mul]; exact (hY.times hX).raise (by norm_num))
    have hc₆ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 64) le_rfl
    have h₁ := ((((hc₆.times hf).times (hb.power 2)).times (hR.power 2)).times (hT.power 2)).times
      (((((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times (hN.times hl.integral)).over hE).times hτ)
    have h₂ := h₁.raise (b := x.z - 1600 * r6ι) (by norm_num; linarith only [x.zero, r6_ιpos])
    have h₇ := (r6_exact H (x.z - 1 / 1000)).raise (b := x.z - 1600 * r6ι) (by unfold r6ι; linarith)
    have h₈ : R6Up H (1 / (H : ℝ) ^ 2) (0 - 2) := (r6_unit H).over (by norm_num : (H : ℝ) ^ (2 : ℝ) ≤ (H : ℝ) ^ 2)
    have h₉ := h₈.plus h₇ (by unfold r6ι; linarith [x.z0]) le_rfl
    have h₁₀ := (h₂.plus h₉ (by linarith only [r6_ιpos]) le_rfl).raise (b := x.z - 1598 * r6ι) (by linarith)
    simpa only [r6OffCost, zero_mul, mul_zero, add_zero] using h₁₀
  have hgeo (C : ℕ) (hc : C ≤ 3 * (N * r5WSize s R)) :
      R6Up H (r6GeoCost s N R e F B C k 0 (1 / (H : ℝ) ^ 2 + (H : ℝ) ^ (x.z - 1 / 1000)) 0)
        (x.z - 1596 * r6ι) := by
    have hR := r6_from_eq h.r; have hT := r6_from_eq h.t; have hN := r6_from_eq h.n
    have hE := (r6_fit_rel_e h he).1
    have hX := (hb.times (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times hR)).times
      (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times hT)
    have hτ := hl.tau (B * (2 * R) * (2 * r5WSize (!s) R))
      (by push_cast; exact hX.raise (by unfold r6ι; linarith [x.b2, x.r2, x.wt, x.w0]))
    have h₁ := (((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times
      (r6_fit_rel_C h hc)).plus (r6_unit H) le_rfl (by linarith [x.w0, x.nr.1, r6_ιpos])
    have h₃ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)
    have h₄ := ((h₃.times hN).over hE).of_le (Nat.cast_nonneg (α := ℝ) ((3 * N) / e))
      (by refine Nat.cast_div_le.trans ?_; push_cast; exact le_rfl)
    have h₅ := h₄.plus (r6_unit H) le_rfl (by linarith [x.n1, r6_ιpos])
    have h₇ : R6Up H (((2 * C + 1) * ((3 * N) / e + 1) : ℕ) : ℝ) (x.n + x.w + x.n - x.a + 5 * r6ι) := by
      simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      exact (h₁.times h₅).raise (by linarith)
    have h₈ := r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 8) (by norm_num)
    have h₉ := (((((h₈.times hf).times hb).times hR).times hT).times (hτ.power 2)).times h₇
    have h₁₀ := ((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num))).times hoff
    exact (h₉.plus h₁₀ (by norm_num; linarith only [x.diag, r6_ιpos]) le_rfl).raise (by linarith)
  unfold r5SquareBound
  rw [show x.z - 1591 * r6ι = r6ι + (4 * r6ι + (x.z - 1596 * r6ι)) by ring]
  exact r6_sum_up (r6_centers _) fun C hc => (r6_color_cost_rel hk hl h e).times
    (hgeo C (r5_centers_range hn hc).2.2)

end MiddleR17

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem r17_nonzero_rel (J P : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2 ^ k
    ∀ [R6Large H], R6Slow H k J → ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
      R4Physical H P M N A₀ A → R4ScaleRel H N Q D R →
      R6DispRanges H M N Q D R (r6BoxU H) →
      ∀ x : R6AxisRel, R6FitRel H M N Q D R (r5DispShort H N) x → x.middle →
      ∀ e ∈ r4Aux H N, ∀ [NeZero e],
        let s := r5DispShort H N
        let F := r6DispF N Q D (r4ZeroE H N)
        let B := r6DispB M Q D R (r6BoxU H)
        ∀ d ∈ r4Ds H D, ∀ t : ℤ, (t = 1 ∨ t = -1) → ∀ c : ℕ × ℕ → ℂ,
        (∀ r ∈ r5PhysP s H R e, ‖c r‖ ≤ 1) →
        ∀ y ∈ r5Window ((Q : ℝ) * r5WSize s R) ((H : ℝ) / ((M : ℝ) * N)),
        ∀ C ∈ r5Centers (N * r5WSize s R), ∀ P' ⊆ r5PhysP s H R e,
        (∀ p ∈ P', ∀ q ∈ P', p.1.Coprime q.2) → ∀ α : ℤ, (α = 1 ∨ α = -1) →
        R6Up H ‖r16Truncated e H α (r5CSlot C e) (fun c => r5CW ((c : ℝ) / C))
          r5DispersionSchwartzTest N (2 * B) (Icc 1 F) P'
          (fun j r => r16Xi d M ((R : ℝ) * r5WSize (!s) R) c y B (t * j) r)
          (r6DispY N e C (r6BoxU H))‖ (x.z - 1 / 1000) := by
  have ht : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r17_row_ready, ht.eventually r17_spec_ready,
    hu.eventually_ge_atTop leftDivConst] with k hq hp h₀
  intro H hh hl M N Q D R A₀ A hphys hsc hrg x h hm e he he' s F B d hd t ht c hc y hy C hC P' hP hcop α ha
  have hR := hsc.rpos
  have hN : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hphys.short
  have hbox : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  obtain ⟨hF', hB'⟩ := r6_cut_pos hN (hN.trans_le hphys.order) hsc.qpos hsc.dpos hR
    (r4_zero_e_pos (H := H) (by positivity) N) hbox
  have hFk := (r6_cuts_upper hR hF' hB' hrg.height).1
  have hF := r6_fit_rel_F h hrg
  have hB := r6_fit_rel_B h
  have hmax : 64 * (F : ℝ) * ((R : ℝ) * r5WSize (!s) R) * B ≤ (2 : ℝ) ^ k :=
    (r17_size_rel h hm hF hB).trans_eq (by unfold H; push_cast; rfl)
  let R₀ := (R : ℝ) * r5WSize (!s) R
  let θ := r16Slope d M y t
  let a := r16Row R₀ c
  let u := fun r r' => r17Value k F B R s α r r' (θ r) (-(θ r')) (r17Mode H N e C α)
  let w := fun r r' => (a r * conj (a r')) * u r r'
  have hξ : ∀ r ∈ P', ‖a r‖ ≤ 1 := fun r hr =>
    r17_factor (by unfold R₀; positivity) (hc _ (hP hr)) (by unfold R₀; exact_mod_cast (r5_physP_bounds (hP hr)).1)
  have hθ : ∀ r ∈ P', (64 * B : ℝ) * |θ r| ≤ (H : ℝ) ^ (14 * r6η) :=
    fun r hr => r17_scale_phase (r16_slope_bound_rel h hB hd ht (hP hr) hy)
  have hw : ∀ r ∈ P', ∀ r' ∈ P', R6Up H ‖w r r'‖
      (x.z - 2 * x.wide - 3 / 1000 + r6Log H (r17RowG r r') + r6Log H (r17RowZ r r')) := by
    intro r hr r' hr'
    have hφ : (64 * B : ℝ) * |-(θ r')| ≤ (H : ℝ) ^ (14 * r6η) := by rw [abs_neg]; exact hθ _ hr'
    have hcell := r17_single_rel hp hq h₀ rfl hl h hm he hrg.nlarge hC hF hB hB' (hP hr) (hP hr')
      (hcop r hr r' hr') (hcop r' hr' r hr) ha (hθ r hr) hφ
    have hval := r17_sum_row_rel rfl hl h he hrg.nlarge hC (hP hr) (hP hr') hcell
    refine hval.of_le (norm_nonneg _) ?_
    unfold w
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_of_le_one_left (norm_nonneg _) ((mul_le_of_le_one_right (norm_nonneg _)
      (hξ r' hr')).trans (hξ r hr))
  have htotal := r17_row_log_rel hl h hP hcop (W := fun r r' => ‖w r r'‖)
    (b₀ := x.z - 2 * x.wide - 3 / 1000) hw
  refine (htotal.of_le (norm_nonneg _) ?_).raise (by unfold r6ι; linarith)
  have hsum := r17_expand hR hP hB' hFk hmax ha ht d M R₀ y c (r17Mode H N e C α)
  exact (congrArg norm hsum).le.trans ((norm_sum_le P' (fun r => ∑ r' ∈ P', w r r')).trans
    (sum_le_sum fun r _ => norm_sum_le P' (w r)))

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 4000 in
theorem r17_square_rel (J P : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2 ^ k
    ∀ [R6Large H], R6Slow H k J → ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ),
      R4Physical H P M N A₀ A → R4ScaleRel H N Q D R →
      R6DispRanges H M N Q D R (r6BoxU H) →
      ∀ x : R6AxisRel, R6FitRel H M N Q D R (r5DispShort H N) x → x.middle →
      ∀ e ∈ r4Aux H N, r16Input (r5DispShort H N) H M N Q D R e
        (r6DispF N Q D (r4ZeroE H N)) (r6DispB M Q D R (r6BoxU H)) ((H : ℝ) ^ (x.z - 1591 * r6ι)) := by
  have hu : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨j, hj⟩ := r6_rapid 2 (show 0 < r6η by unfold r6η; norm_num)
  filter_upwards [r17_nonzero_rel J P, hu.eventually hj, hu.eventually_ge_atTop 64] with k hz ht hH
  intro H hh hl M N Q D R A₀ A hp hsc hg x hx hm' e he
  let : NeZero e := ⟨(r4_aux_pos he).ne'⟩
  let s := r5DispShort H N
  let F := r6DispF N Q D (r4ZeroE H N)
  let B := r6DispB M Q D R (r6BoxU H)
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N (hn.trans_le hp.order)).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans hg.rmax
  have hE : r4ZeroE H N ≤ H :=
    ((Nat.le_mul_of_pos_left _ (Nat.mul_pos hsc.qpos hsc.dpos)).trans hg.qde).trans hN
  have h₂ : 2 ≤ H := (by decide : 2 ≤ 64).trans hH
  have h₃ : 3 ≤ H := (by decide : 3 ≤ 64).trans hH
  have he' : e ≤ H ^ 2 :=
    (r4_zero_aux_mem he).2.trans ((Nat.mul_le_mul h₂ hE).trans_eq (sq H).symm)
  have hf : R6Up H F x.f := r6_fit_rel_F hx hg
  have hb : R6Up H ((2 * B : ℕ) : ℝ) x.b := r17_fit_rel_double hx
  have hF : F ≤ H := by
    obtain ⟨hf', hb'⟩ := r6_cut_pos hn (hn.trans_le hp.order) hsc.qpos hsc.dpos hsc.rpos
      (r4_zero_e_pos (by positivity : 0 < (2 ^ k : ℕ)) N) hδ
    exact (r6_cuts_upper hsc.rpos hf' hb' hg.height).1
  have hB := r17_second_unit_rel hx hb
  have hmain := r17_cost_square_rel (show H = 2 ^ k by rfl) hl hx hf hb hg.nlarge he
  have hgeo := hz hl M N Q D R A₀ A hp hsc hg x hx hm' e he
  intro d hd t ht' c hc y hy
  refine le_trans ?_ hmain.le
  refine r5_square_bound hsc.rpos hg.nlarge ?_
    (fun j _ r hr' => r17_xi_bound hc hsc.rpos d M B y t j hr') ?_
  · intro C _; simp only [r6GeoCost, r6OffCost, zero_mul, mul_zero, add_zero]; positivity
  intro C hC P' hP' hcross hξ
  have hcop : ∀ p ∈ P', ∀ q ∈ P', p.1.Coprime q.2 := fun p hp q hq =>
    (hcross p hp q hq).of_dvd (dvd_mul_right _ _) (dvd_mul_left _ _)
  obtain ⟨hc₀, _, hc'⟩ := r5_centers_range hg.nlarge hC
  have hC' : C ≤ H ^ 3 :=
    hc'.trans ((Nat.mul_le_mul h₃ (Nat.mul_le_mul hN
      ((r6_T_size s hsc.rpos).1.trans hR))).trans_eq (by ring))
  refine r17_smooth_geo (show H = 2 ^ k by rfl) hsc.rpos hn hc₀ hP' hcross hξ ?_
  intro α hα
  exact r17_smooth_raw ht hH hsc.rpos hn hR hF hB hC' he' hc₀ hP' hcross hξ hδ hα
    (hgeo d hd t ht' c hc y hy C hC P' hP' hcop α hα).le

set_option maxHeartbeats 900000 in
theorem r16_middle_rel (J P : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2 ^ k
    ∀ [R6Large H], R6Slow H k J → ∀ (M N Q D R : ℕ) (A₀ A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ),
      R4Physical H P M N A₀ A → R4ScaleRel H N Q D R → R4Lambda J D R H ell →
      R6DispRanges H M N Q D R (r6BoxU H) →
      ∀ x : R6AxisRel, R6FitRel H M N Q D R (r5DispShort H N) x → x.middle →
        r5GoodCost H M N Q D R A ell ≤ (H : ℝ) ^ (x.v - 740 * r6ι) := by
  have hu : Tendsto (fun k : ℕ => (2 : ℕ) ^ k) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by decide)
  obtain ⟨j, hj⟩ := r6_rapid 2 (show 0 < r6η by unfold r6η; norm_num)
  filter_upwards [r17_square_rel J P, hu.eventually hj, hu.eventually_ge_atTop 64] with k hs' ht hH
  intro H hh hl M N Q D R A₀ A ell hp hsc hv h x hx hm'
  let s := r5DispShort H N
  let Z := (H : ℝ) ^ (x.z - 1591 * r6ι)
  have hδ : 0 < r6BoxU H := Real.rpow_pos_of_pos r6_pos _
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  have hm := hn.trans_le hp.order
  have hN : N ≤ H := (Nat.le_mul_of_pos_left N hm).trans hp.upper
  have hR : R ≤ H := (Nat.le_mul_of_pos_left R (by decide : 0 < 2)).trans h.rmax
  have he' := r4_zero_e_pos (by positivity : 0 < (2 ^ k : ℕ)) N
  have hqd : Q * D ≤ H := ((Nat.le_mul_of_pos_right _ he').trans h.qde).trans hN
  have hq := (Nat.le_mul_of_pos_right _ hsc.dpos).trans hqd
  have hd := (Nat.le_mul_of_pos_left _ hsc.qpos).trans hqd
  obtain ⟨hf, hb⟩ := r6_cut_pos hn hm hsc.qpos hsc.dpos hsc.rpos he' hδ
  obtain ⟨hF, _⟩ := r6_cuts_upper hsc.rpos hf hb h.height
  have hZ : R6Up H Z (x.z - 1591 * r6ι) := r6_exact H _
  have h₀ := hs' hl M N Q D R A₀ A hp hsc h x hx hm'
  have h₁ : r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2 * r5PhysCost s H M N Q D R d e (r6DispF N Q D (r4ZeroE H N)) j (r5DispU H N)
          (r5DispV J D R) (r6BoxU H) Z := by
    refine r5_good_cost_of_branch s k M N Q D R A ell
      (fun d e => r5PhysCost s H M N Q D R d e (r6DispF N Q D (r4ZeroE H N)) j
        (r5DispU H N) (r5DispV J D R) (r6BoxU H) Z) ?_
    intro d hd' e he'' t ht'
    exact r16_branch_estimate hm hn hsc.qpos hsc.rpos hd' he''
      (r5_disp_short_aux he'') (r6_f_lower hsc.qpos hsc.dpos he' N) hδ (Nat.le_ceil _)
      (by unfold r5DispU; positivity) (by unfold r5DispV; positivity)
      (r5_coefA hp) (r5_coefC hv hd') (h₀ e he'' d hd' t ht') ht'
  refine h₁.trans ?_
  have hD' := (r6_from_eq hx.d).of_le (Nat.cast_nonneg (α := ℝ) (r4Ds H D).card)
    (Nat.cast_le.mpr ((card_filter_le _ _).trans (r6_band_card D)))
  have hE' := ((r6_cst (H := H) (by norm_num : (0 : ℝ) ≤ 2) (by norm_num)).times hx.e').of_le
    (Nat.cast_nonneg (α := ℝ) (r4Aux H N).card) (by exact_mod_cast r5_bad_aux_card H N)
  have hz := r6_fit_rel_F hx h
  apply le_trans (b := ∑ d ∈ r4Ds H D, ∑ _e ∈ r4Aux H N,
    2 * r6PhysCost s H M N Q R d (r6DispF N Q D (r4ZeroE H N)) (r5DispU H N) (r5DispV J D R)
      (1 / (H : ℝ) ^ 2) Z)
  · exact sum_le_sum fun d _ => sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (r6_phys_reduced ht hH hm hsc.rpos hq hd hR hN hF d e _ _ le_rfl) (by norm_num)
  exact ((r6_sum_up hD' fun d hd' => r6_sum_up hE' fun _ _ =>
    r6_cost_phys_rel hl hx hz hd' hZ).raise (b := x.v - 740 * r6ι) (by linarith only [r6_ιpos])).le

theorem r5_good_bound_rel : R5BoundRel r5GoodCost := by
  intro J P a
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large, ht.eventually r6_disp_ranges_rel, r6_slow J,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos),
    hu.eventually (abl_eventually_logPower_mul_le_rpow a (C := 1) one_pos r6_ιpos),
    r16_middle_rel J P, r16_good_projected_rel P 2, r15_projected]
    with k hh' hr hl hP ha hm hi hq H M N A₀ A hp Q D R hs ell hv
  have : R6Large H := hh'
  obtain ⟨x, hx⟩ := r6_fit_rel hp hs hP
  have hg := hr P M N Q D R A₀ A hp hs (r6BoxU H)
    (Real.rpow_pos_of_pos r6_pos _) (r6_mono (by norm_num : (1 / 1000000 : ℝ) ≤ 1 / 1000))
  apply le_trans _ (r6_cost_pay_rel hx (by simpa only [Function.comp_apply, one_mul] using ha))
  by_cases hc : x.cheap
  · exact (hi J M N Q D R A₀ A ell hp hs hv hq).trans (r16_cost_total_rel hc rfl hl hx hg).le
  exact hm hl M N Q D R A₀ A ell hp hs hv hg x hx (x.middle_of_not_cheap hc)

end
end Goldbach.Dyadic2k.HighModulus.RemFreq
end
