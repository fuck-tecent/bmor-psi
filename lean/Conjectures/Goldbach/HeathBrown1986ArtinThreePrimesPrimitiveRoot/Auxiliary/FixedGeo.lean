import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part055
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedBranch

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedGeo.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Geometric sums with a fixed residue

A smooth partition on the left frequency is combined with dyadic ranges
on the right. The auxiliary prime is chosen at the original ambient scale.
Adapted from logtrusoul’s Dyadic2kLitHighModulusGhClosure, Parts 014–015
and 054–055 (Apache-2.0).
-/

noncomputable section
namespace HBFixedSieve
open Goldbach.Dyadic2k.HighModulus Finset
open scoped FourierTransform SchwartzMap

open BilateralLocal R15

theorem fixed_unmask {H N e : ℕ} [NeZero e] (he : e ∈ r4Aux H N) (C : ℕ) (s t : ℤ)
    (p : ℕ × ℕ) (T : Finset ℕ) (b : ℕ → ℂ) (j : ℕ) :
    r16GeoRow e 1 s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C)) r5DispersionSchwartzTest N p T b j t =
      r16Difference 1 p.1 p.2 e N C s t j T b := by
  unfold r16Difference r16Box r16GeoRow
  rw [r6_complete_one]
  rcases r6_aux_prime he with rfl|hp
  · have hu : r5CSlot C 1 = Icc C (2*C) := by simp [r5CSlot]
    rw [hu,ite_eq_left rfl,sub_zero]
    rfl
  · rw [ite_eq_right hp.ne_one,r5CSlot,r3_box_prime_physical hp]
    rfl

variable {H N e C ρ σ Q : ℕ} [NeZero e]

theorem fixed_row_unmasked (he : e ∈ r4Aux H N) (hC : 0<C) (hρ : 0<ρ) (hσ : 0<σ)
    (s : ℤ) (T : Finset ℕ) (b : ℕ → ℂ) (Y : ℝ) :
    (∑ n∈T, star (b n) * r3Mode e 1 s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
      r5DispersionSchwartzTest N (n,ρ,σ) (r16Smooth Y)) =
    r3Norm e ρ N * ∑ j∈r16Steps Y,
      (r16Difference 1 ρ σ e N C s 1 j T b + r16Difference 1 ρ σ e N C s (-1) j T b) := by
  have hu : ∀ c ∈ r5CSlot C e,0<c := fun _ hc => hC.trans_le (mem_Icc.mp (mem_filter.mp hc).1).1
  rw [← Nat.cast_one (R := ℤ), r16_smooth_geo hρ hσ s 1 _ T hu]
  simp_rw [fixed_unmask he, Nat.cast_one]

theorem fixed_steps_card {k M : ℕ} {Y : ℝ} (hy : ⌊Y⌋₊ ≤ M) (hm : M ≤ 2^k) :
    (r16Steps Y).card ≤ k+1 := by
  unfold r16Steps
  split
  · rw [card_range]
    exact Nat.succ_le_succ (Nat.clog_le_of_le_pow (hy.trans hm))
  · simp

theorem fixed_row_dyads {H N e C ρ σ R k M : ℕ} [NeZero e]
    (he : e ∈ r4Aux H N) (hC : 0 < C) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hρ' : ρ ≤ 4*R^2) (s : ℤ) (T : Finset ℕ) (b : ℕ → ℂ)
    (hT : ∀ n ∈ T, 0 < n ∧ n ≤ 2^k)
    {Y L : ℝ} (hy : ⌊Y⌋₊ ≤ M) (hm : M ≤ 2^k) (hl : 0 ≤ L)
    (hgeo : ∀ t : ℤ, t = 1 ∨ t = -1 → ∀ u ∈ r16Steps Y, ∀ v ∈ range (k+1),
      freqBox (r3Bucket T v) (r3Width v) → ∀ z : ℕ, z = 1 ∨ z = e →
      ‖r16Box 1 ρ σ e N C z s t u (r3Bucket T v) b‖ ≤
        L / 2 * Real.sqrt M * Real.sqrt (coeffSq (r3Bucket T v) b)) :
    ‖∑ n ∈ T, star (b n) * r3Mode e 1 s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C))
      r5DispersionSchwartzTest N (n,ρ,σ) (r16Smooth Y)‖ ≤
      ((N:ℝ)*(2*R)/e) * (2*((k:ℝ)+1)^2*(L*Real.sqrt M)) *
        Real.sqrt (coeffSq T b) := by
  let W := L / 2 * Real.sqrt M * Real.sqrt (coeffSq T b)
  have hW : 0 ≤ W := by unfold W; positivity
  have hstep : ((r16Steps Y).card:ℝ) ≤ (k:ℝ)+1 := by exact_mod_cast fixed_steps_card hy hm
  rw [r3_bucket_sum (k := k) (fun n h => (hT n h).2)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v ∈ range (k+1), ((N:ℝ)*(2*R)/e)*(((k:ℝ)+1)*(4*W)) := by
      refine sum_le_sum fun v hv => ?_
      have hsub : coeffSq (r3Bucket T v) b ≤ coeffSq T b :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
      have hbox (u : ℕ) (hu : u ∈ r16Steps Y) (t : ℤ) (ht : t = 1 ∨ t = -1) :
          ‖r16Difference 1 ρ σ e N C s t u (r3Bucket T v) b‖ ≤ 2 * W := by
        refine r16_unmask_norm s t _ _ (fun z hz => ?_)
        refine (hgeo t ht u hu v hv (r3_bucket_box (fun n h => (hT n h).1) v) z hz).trans ?_
        unfold W
        gcongr
      rw [fixed_row_unmasked he hC hρ hσ, norm_mul]
      refine mul_le_mul (r3_norm_le (Nat.cast_nonneg N) hρ' e) ?_ (norm_nonneg _) (by positivity)
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _u ∈ r16Steps Y, 4*W := by
          refine sum_le_sum fun u hu => ?_
          exact (norm_add_le _ _).trans ((add_le_add (hbox u hu 1 (Or.inl rfl))
            (hbox u hu (-1) (Or.inr rfl))).trans_eq (by ring))
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
      unfold W
      ring

theorem fixed_truncated_le {H N C F R D K e k M : ℕ} [NeZero e] (hR : 0 < R) (hD : 0 < D)
    (hK : R ≤ K * D) {s : ℤ} (hs : s ≠ 0)
    (he : e ∈ r4Aux H N) (hC : 0 < C)
    (B : ℕ) (A : Finset ℕ) (P : Finset (ℕ × ℕ))
    (hF : A ⊆ Icc 1 F) (hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D))
    (hX : ∀ r ∈ P, ∀ r' ∈ P, (r.1 * r'.1).Coprime (r.2 * r'.2))
    (ξ : ℤ → ℕ × ℕ → ℂ) (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (Y : ℕ → ℝ) (hy : ∀ σ ∈ Icc D (4*D^2), ⌊Y σ⌋₊ ≤ M)
    (hm : M ≤ 2^k) (hn : 4*F*B*K*(4*D^2) ≤ 2^k)
    {L : ℝ} (hl : 0 ≤ L)
    (hgeo : ∀ p ∈ r3Rows (r3J B A P s), ∀ t : ℤ, t = 1 ∨ t = -1 →
        ∀ u ∈ r16Steps (Y p.2), ∀ v ∈ range (k+1),
      let T := r3Bucket (r3Heights (r3J B A P s) p) v
      let b := r3DispRight (r3β B A P s ξ) p
      freqBox T (r3Width v) → ∀ z : ℕ, z = 1 ∨ z = e →
      ‖r16Box 1 p.1 p.2 e N C z s t u T b‖ ≤
        L / 2 * Real.sqrt M * Real.sqrt (coeffSq T b)) :
    ‖r16Truncated e 1 s (r5CSlot C e) (fun c => r5CW ((c:ℝ)/C)) r5DispersionSchwartzTest
      N B A P ξ Y‖ ≤
      ((N:ℝ)*(2*R)/e) * (2*((k:ℝ)+1)^2*(L*Real.sqrt M)) * (4*R*D) *
        Real.sqrt (r3Energy B F R D K) := by
  let J := r3J B A P s
  let β := r3β B A P s ξ
  have hsup := r3_support hR hD hK B A P s hF hP hX
  have hmod (p : ℕ × ℕ) (hp : p ∈ r3Rows J) :
      p.1 ∈ Icc 1 (4*R^2) ∧ p.2 ∈ Icc D (4*D^2) := by
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hp
    obtain ⟨_, _, hρ, hσ, _⟩ := hsup j hj
    exact ⟨mem_Icc.mpr ⟨(pow_pos hR 2).trans_le (mem_Icc.mp hρ).1, (mem_Icc.mp hρ).2⟩, hσ⟩
  have hc : (r3Rows J).card ≤ (4*R*D)^2 := by
    apply r3_card_rows
    intro p hp
    obtain ⟨hρ,hσ⟩ := hmod p hp
    exact ⟨hρ, mem_Icc.mpr ⟨hD.trans_le (mem_Icc.mp hσ).1, (mem_Icc.mp hσ).2⟩⟩
  have hcs := r3_row_CS J β hc (r3_energy hR hD hK B A P hs hF hP hX ξ hξ)
  let Z := ((N:ℝ)*(2*R)/e) * (2*((k:ℝ)+1)^2*(L*Real.sqrt M))
  rw [r16Truncated, r3_row_sum]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ r3Rows J, Z * Real.sqrt (coeffSq (r3Heights J p) (r3DispRight β p)) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hρ,hσ⟩ := hmod p hp
      let T := r3Heights J p
      have hT (n : ℕ) (h : n ∈ T) : 0 < n ∧ n ≤ 2^k := by
        obtain ⟨j, hj, rfl⟩ := mem_image.mp h
        obtain ⟨h₀, h₁, _, hb, _⟩ := hsup j (mem_filter.mp hj).1
        exact ⟨h₀, h₁.trans ((Nat.mul_le_mul_left _ (mem_Icc.mp hb).2).trans hn)⟩
      have hρ₀ := (mem_Icc.mp hρ).1
      have hσ₀ := hD.trans_le (mem_Icc.mp hσ).1
      have hd := fixed_row_dyads he hC hρ₀ hσ₀ (mem_Icc.mp hρ).2 s T (r3DispRight β p)
        hT (hy _ hσ) hm hl (hgeo _ hp)
      simpa only [r3DispRight,star_star] using hd
    _ ≤ _ := by
      rw [← mul_sum, mul_assoc _ (4*R*D:ℝ)]
      push_cast at hcs
      exact mul_le_mul_of_nonneg_left hcs (by unfold Z; positivity)

theorem fixed_tau_mono {a b : ℕ} (hab : a ≤ b) : r3Tau a ≤ r3Tau b := by
  refine Finset.sup_le fun n hn => ?_
  exact r3Tau_bound (mem_Icc.mp hn).1 ((mem_Icc.mp hn).2.trans hab)

variable {s : Bool} {N C R e F B k M : ℕ} {P : Finset (ℕ × ℕ)}
  {ξ : ℤ → ℕ × ℕ → ℂ} {δ L : ℝ} {Y : ℕ → ℝ}

theorem fixed_smooth_geo (hr : 0 < R) (hn : 0 < N) [NeZero e] (hc : 0 < C)
    (he : e ∈ r4Aux (2^k) N) (hp : P ⊆ r5PhysP s (2^k) R e)
    (hx : ∀ p ∈ P, ∀ q ∈ P, (p.1*q.1).Coprime (p.2*q.2))
    (hξ : ∀ h ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ h r‖ ≤ 1)
    (j : ℕ) (hδ : 0 < δ)
    (hY : ∀ σ ∈ Icc (r5WSize (!s) R) (4*(r5WSize (!s) R)^2),
      δ * (((e * (σ*(2*C)) : ℕ) : ℝ) / N) ≤ Y σ)
    (hy : ∀ σ ∈ Icc (r5WSize (!s) R) (4*(r5WSize (!s) R)^2), ⌊Y σ⌋₊ ≤ M)
    (hm : M ≤ 2^k) (hb : 4*F*B*r5WSize s R*(4*(r5WSize (!s) R)^2) ≤ 2^k)
    (hl : 0 ≤ L)
    (hgeo : ∀ t : ℤ, t = 1 ∨ t = -1 → ∀ p ∈ r3Rows (r3J B (Icc 1 F) P t),
        ∀ τ : ℤ, τ = 1 ∨ τ = -1 → ∀ u ∈ r16Steps (Y p.2), ∀ v ∈ range (k+1),
      let T := r3Bucket (r3Heights (r3J B (Icc 1 F) P t) p) v
      let b := r3DispRight (r3β B (Icc 1 F) P t ξ) p
      freqBox T (r3Width v) → ∀ z : ℕ, z = 1 ∨ z = e →
      ‖r16Box 1 p.1 p.2 e N C z t τ u T b‖ ≤
        L / 2 * Real.sqrt M * Real.sqrt (coeffSq T b)) :
    r5SmoothSquare 1 N e F B C P ξ ≤ r5GeoCost s N R e F B C k M j δ L := by
  have ha (c : ℕ) (_ : c ∈ r5CSlot C e) : |r5CW ((c:ℝ)/C)| ≤ 1 :=
    (abs_of_nonneg (r5_CW_unit _).1).le.trans (r5_CW_unit _).2
  have hw (b : ℕ) (_ : b ∈ r5MS N) : |r5Weight N b| ≤ 1 :=
    (abs_of_nonneg (r5_weight_nonneg _ _)).le.trans (r5DispersionTest_mem_unit _).2
  have hK : R ≤ r5WSize s R * r5WSize (!s) R := (r5_wsize_mul _ _).ge
  let D := r5WSize (!s) R
  let K := r5WSize s R
  let Q := 4*D^2*(2*C)
  let G := r5DispersionSchwartzTest
  let I := r5CSlot C e
  let a (c : ℕ) := r5CW ((c:ℝ)/C)
  let E := 64*(F:ℝ)*B^2*R^2*D^2 *
      (I.card * (1 * r3TailCost G j Q (((e*Q:ℕ):ℝ)/N) δ)) +
    ((N:ℝ)*(2*R)/e) * (2*((k:ℝ)+1)^2*(L*Real.sqrt M)) * (4*R*D) *
      Real.sqrt (r3Energy B F R D K)
  have hN : 0 < (N:ℝ) := by exact_mod_cast hn
  have hP : ∀ r ∈ P, r.1 ∈ Icc R (2 * R) ∧ r.2 ∈ Icc D (2 * D) :=
    fun _ h => r5_physP_slots (hp h)
  have hoff (t : ℤ) (ht : t = 1 ∨ t = -1) :
      ‖r3Combined e ((2^0:ℕ):ℤ) t I a G N B (Icc 1 F) P ξ r3Nonzero‖ ≤ E := by
    have ht' : t ≠ 0 := by rcases ht with rfl|rfl <;> decide
    have h₀ := r16_total_tail hr (r5_wsize_pos (!s) hr) hK hc 1 ht I (filter_subset _ _)
      a zero_le_one ha G hN B (Icc 1 F) P (Subset.refl _) hP hx ξ hξ j hδ Y hY
    have h₁ := fixed_truncated_le hr (r5_wsize_pos (!s) hr) hK ht' he hc B (Icc 1 F) P
      (Subset.refl _) hP hx ξ hξ Y hy hm hb hl (hgeo t ht)
    rw [pow_zero,Nat.cast_one]
    exact (norm_le_norm_sub_add _ _).trans (add_le_add h₀ h₁)
  have hsq := r17_full_square_le hr (r5_wsize_pos (!s) hr) hK hc I (r5MS N)
    (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_Ioc.mp h).2) a (r5Weight N) zero_le_one zero_le_one ha hw G hN
    (r5_sample_support hn) (fun _ _ => rfl) B (Icc 1 F) P (Subset.refl _)
    hP hx (fun _ h => (r5_physP_bounds (hp h)).2.2.2.2) ξ hξ hoff
  rw [pow_zero] at hsq
  refine (le_abs_self _).trans (hsq.trans ?_)
  unfold r5GeoCost r3OffCost
  dsimp only
  have htau := fixed_tau_mono (Nat.mul_le_mul_right (r3Height B F R D K)
    (show 1 ≤ (2:ℕ)^k from one_le_pow₀ (by decide)))
  gcongr

theorem r5_good_geo {M N Q D R F B k J P : ℕ}
    {A A₀ : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} {δ δ' : ℝ}
    (j j' : ℕ) (Y : ℕ → ℕ → ℕ → ℝ) (M' : ℕ → ℕ → ℕ) (L : ℕ → ℕ → ℝ)
    (hp : R4Physical (2^k) P M N A₀ A)
    (hsc : R4Scale (2^k) (r4X (2^k) N) Q D R)
    (hv : R4Lambda J D R (2^k) ell)
    (hf : 2*N ≤ Q*D*r4ZeroE (2^k) N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B) (hk' : 0 < δ') :
    let H : ℕ := 2^k
    let s := r5DispShort H N
    let T := r5WSize (!s) R
    let X := N*r5WSize s R
    20 ≤ X →
    4*F*B*r5WSize s R*(4*T^2) ≤ 2^k →
    (∀ e ∈ r4Aux H N, ∀ C ∈ r5Centers X, 0 ≤ L e C ∧ M' e C ≤ 2^k ∧
        ∀ σ ∈ Icc T (4*T^2), δ' * (((e * (σ*(2*C)) : ℕ) : ℝ) / N) ≤ Y e C σ ∧
          ⌊Y e C σ⌋₊ ≤ M' e C) →
    (∀ e ∈ r4Aux H N, ∀ [NeZero e], ∀ C ∈ r5Centers X,
        ∀ U ⊆ r5PhysP s H R e, (∀ r ∈ U, ∀ r' ∈ U, (r.1*r'.1).Coprime (r.2*r'.2)) →
        ∀ ξ : ℤ → ℕ × ℕ → ℂ, (∀ n ∈ r3SignedFrequencies B, ∀ r ∈ U, ‖ξ n r‖ ≤ 1) →
        ∀ t : ℤ, t = 1 ∨ t = -1 → ∀ p ∈ r3Rows (r3J B (Icc 1 F) U t),
        ∀ τ : ℤ, τ = 1 ∨ τ = -1 → ∀ u ∈ r16Steps (Y e C p.2), ∀ v ∈ range (k+1),
      let V := r3Bucket (r3Heights (r3J B (Icc 1 F) U t) p) v
      let b := r3DispRight (r3β B (Icc 1 F) U t ξ) p
      freqBox V (r3Width v) →
      ∀ z : ℕ, z = 1 ∨ z = e →
      ‖r16Box 1 p.1 p.2 e N C z t τ u V b‖ ≤
        L e C / 2 * Real.sqrt (M' e C) * Real.sqrt (coeffSq V b)) →
    HBFixedSieve.r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2*r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ
          (r5SquareBound s H N R e
            (fun C => r5GeoCost s N R e F B C k (M' e C) j' δ' (L e C))) := by
  intro H s T X hx hB hY hgeo
  refine fixed_cost_of_square j (fun e => r5SquareBound s H N R e
    (fun C => r5GeoCost s N R e F B C k (M' e C) j' δ' (L e C))) hp hsc hv hf hk hb ?_
  intro e he ξ hξ
  let : NeZero e := ⟨(r4_aux_pos he).ne'⟩
  refine fixed_square_bound hsc.rpos hx
    (fun C hc => r5_geoCost_nonneg _ _ _ _ _ _ _ _ _ _ hk' (hY e he C hc).1) hξ ?_
  intro C hc U hu hcross hξ'
  obtain ⟨hl,hm,hy⟩ := hY e he C hc
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  exact fixed_smooth_geo hsc.rpos hn (r5_centers_range hx hc).1 he hu hcross hξ' j' hk'
    (fun σ hσ => (hy σ hσ).1) (fun σ hσ => (hy σ hσ).2) hm hB hl
    (hgeo e he C hc U hu hcross ξ hξ')

end HBFixedSieve
