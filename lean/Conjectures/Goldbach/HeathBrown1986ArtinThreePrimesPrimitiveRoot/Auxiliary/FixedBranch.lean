import Conjectures.Goldbach.Dyadic2kLitHighModulusGhClosure.Part015
import Conjectures.Goldbach.HeathBrown1986ArtinThreePrimesPrimitiveRoot.Auxiliary.FixedCosts

/-!
Adapted from gfhdhytghd, HeathBrownArtinFixedBaseLimsup/FixedBranch.lean,
https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/cafcb575bf3b60dc26f013841b6a3de2c7675ec9
SPDX-License-Identifier: Apache-2.0
Modified by Tazocin for this proof. Module paths and local namespaces
are separated so this supporting sieve can be checked from source.
-/

/-!
# Pairing with the residue one

The ambient scale controls the support and the number of terms.
The additive displacement in the exponential phase stays equal to one.
Adapted from logtrusoul’s Dyadic2kLitHighModulusGhClosure, Parts 014–015
(Apache-2.0).
-/

noncomputable section
namespace HBFixedSieve
open Goldbach.Dyadic2k.HighModulus Finset
open scoped FourierTransform SchwartzMap

theorem fixed_pairs_JJ (H M N R d e : ℕ) (J : Finset ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ J, r5Pairs H N R q d e A ell (r5GoodJJ 1 M (q*d))) =
      ∑ z ∈ r5JPoints H N R d e J, r5JTerm 1 M d A ell z := by
  simp only [r5JPoints, sum_filter, sum_product]
  refine sum_congr rfl fun q _ => ?_
  rw [r5Pairs]
  have h (F : ℕ × ℕ → ℂ) : (∑ x ∈ r4ZeroCoords H N R q d e, F x) =
      ∑ x ∈ Ioc N (2*N) ×ˢ r4Rs H R, if x ∈ r4ZeroCoords H N R q d e then F x else 0 := by
    rw [← sum_filter]
    congr 1
    ext x
    simp [r4ZeroCoords]
  simp_rw [h]
  simp only [sum_product, r5GoodJJ, r5JTerm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun r _ => ?_
  split
  · rename_i hx
    refine sum_congr rfl fun b _ => sum_congr rfl fun w _ => ?_
    split_ifs <;> first | rfl | tauto | simp only [mul_zero]
  · rename_i hx
    simp [hx]

variable {H M N R d e : ℕ} {s : Bool} {J : Finset ℕ}
theorem fixed_jterm (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (he : 0 < e) {u : R5Pair}
    (hu : u ∈ r5PhysS s H N R d e J) {r : ℕ × ℕ} (hr : r ∈ r5PhysP s H R e) :
    r5JTerm 1 M d A ell (r5Forget (u,r)) =
      r5PhysA s d A ell u * r5PhysC s d ell r *
        (r5Sharp 1 d e he (r5MS M) r5DispersionSchwartzTest M (u.outer d e) r -
        if u.n ≡ u.b [MOD u.q*d] then r5Zero d r5DispersionSchwartzTest M (u.outer d e) r else 0)
    := by
  have hw := ((r5_physS_iff _).mp hu).1.2.2.2
  obtain ⟨hr₁,hr₂⟩ := mem_product.mp (mem_filter.mp hr).1
  have h₁ := (mem_filter.mp (mem_filter.mp hr₁).1).2.1.pos
  have h₂ := Nat.mul_pos (r5_w_odd hw).pos (r5_w_odd hr₂).pos
  have h1 : (r.1:ℂ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h2 : ((u.w*r.2:ℕ):ℂ) ≠ 0 := by exact_mod_cast h₂.ne'
  have hv : (if s then star (ell d u.w) else 1) * (if s then 1 else star (ell d r.2)) =
      star (ell d (u.w*r.2)) := by
    cases s
    · simp [r5W] at hw
      simp [hw]
    · simp [r5W] at hr₂
      simp [hr₂]
  simp only [r5JTerm,r5Forget,r4ZeroTerm, r5_JJ_unfold he _ _ h₁ h₂, star_div₀, star_mul,
    star_natCast, r5PhysA, r5PhysC]
  rw [← hv]
  field_simp

def fixedResidual (s : Bool) (H M N R d e : ℕ) (he : 0 < e)
    (J : Finset ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (t : ℤ) :=
  r5JResidual 1 M d e he (r5Branch d e (r5PhysS s H N R d e J) t)
    (r5PhysP s H R e) (r5PhysA s d A ell) (r5PhysC s d ell)

theorem fixed_good_signed (s : Bool) (H M N R d : ℕ) (he : 0 < e) (J : Finset ℕ)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ J, r5Pairs H N R q d e A ell (r5GoodJJ 1 M (q*d))) =
      fixedResidual s H M N R d e he J A ell 1 +
        fixedResidual s H M N R d e he J A ell (-1) := by
  rw [fixed_pairs_JJ,r5_phys_reindex s,fixedResidual,fixedResidual,← r5_residual_split,
    r5Good,sum_filter]
  refine sum_congr rfl fun u hu => ?_
  by_cases hm : u.n ≡ u.b [MOD u.q*d]
  · rw [ite_eq_left hm,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [fixed_jterm A ell he hu (mem_filter.mp hr).1,ite_eq_left hm,mul_assoc]
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun r hr => ?_
    have hr' := (mem_filter.mp hr).1
    have hz : r5Sharp 1 d e he (r5MS M) r5DispersionSchwartzTest M (u.outer d e) r = 0 := by
      by_contra h
      exact hm (r5_sharp_guard he _ _ _ u r (Nat.coprime_one_left _) (Nat.coprime_one_left _) (Nat.coprime_one_left _) h).1
    rw [fixed_jterm A ell he hu hr',ite_eq_right hm,hz,sub_zero,mul_zero]

theorem fixed_branch_subset {Q : ℕ} (hJ : J ⊆ r4Band Q) (t : ℤ) :
    r5Branch d e (r5PhysS s H N R d e J) t ⊆ r5PhysBranch s H N Q R d e t := by
  apply image_mono
  apply filter_subset_filter
  apply filter_subset_filter
  intro u hu
  rw [r5_physS_iff] at hu ⊢
  exact ⟨⟨hJ hu.1.1,hu.1.2⟩,hu.2⟩

def fixedSquare (s : Bool) (H N R e F B : ℕ) (ξ : ℤ → ℕ × ℕ → ℂ) :=
  r3SecondExponentialSquare B 1 (((1:ℕ):ℤ)*e) (Icc 1 F)
    (r3Congruent e (r5PhysU s N R e) (r5MS N)) (r5PhysP s H R e) ξ
    (fun v => r5Weight N v.2)

variable {Q D F B k : ℕ} {t : ℤ}
  {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} {U V δ Z : ℝ}

theorem fixed_branch_estimate (hH : 0 < H) (hJ : J ⊆ r4Band Q) (hm : 0 < M) (hn : 0 < N) (hq : 0 < Q) (hr : 0 < R)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N) (hs : s = true → e = 1)
    (hf : 2*N ≤ Q*D*r4ZeroE H N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B)
    (hu : 0 < U) (hv : 0 < V)
    (ha : ∀ n ∈ Ioc N (2*N), |A n| ≤ U) (hc : ∀ r ∈ r4Rs H R, ‖ell d r‖ ≤ V)
    (hz : ∀ ξ : ℤ → ℕ × ℕ → ℂ,
        (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ r5PhysP s H R e, ‖ξ j r‖ ≤ 1) →
        fixedSquare s H N R e F B ξ ≤ Z)
    (ht : t = 1 ∨ t = -1) :
    ‖fixedResidual s H M N R d e (r4_aux_pos he) J A ell t‖ ≤
    r5PhysCost s H M N Q D R d e F k U V δ Z := by
  let S := r5Branch d e (r5PhysS s H N R d e J) t
  have hsub : S ⊆ r5PhysBranch s H N Q R d e t := fixed_branch_subset hJ t
  have h₀' := r5_phys_admissible (s := s) (R := R) hn hd he hf t
  have h (p : R3Outer) (hp : p ∈ S) := h₀' p (hsub hp)
  have hQ : 0 < (Q:ℝ)*r5WSize s R := by exact_mod_cast Nat.mul_pos hq (r5_wsize_pos s hr)
  have hR : 0 < (R:ℝ)*r5WSize (!s) R := by exact_mod_cast Nat.mul_pos hr (r5_wsize_pos (!s) hr)
  have hp (p : R3Outer) (h₁ : p ∈ S) : (Q:ℝ)*r5WSize s R / 2 ≤ (p.q:ℝ)*p.w :=
    (half_le_self hQ.le).trans (by exact_mod_cast (r5_phys_bounds (hsub h₁)).2.2.1)
  have hp' (r : ℕ × ℕ) (h₁ : r ∈ r5PhysP s H R e) : (R:ℝ)*r5WSize (!s) R ≤ (r.1:ℝ)*r.2 :=
    by exact_mod_cast (r5_physP_bounds h₁).1
  have hslot (p : R3Outer) (h₁ : p ∈ S) : e = 1 ∨ p.w = 1 := by
    by_cases hx : s = true
    · exact Or.inl (hs hx)
    · have hw := (h _ h₁).hw
      exact Or.inr (by simpa [r5W,hx] using hw)
  have hvt (p : R3Outer) (h₁ : p ∈ S) : p.n*p.w ∈ r5PhysU s N R e ∧ p.b ∈ r5MS N := by
    obtain ⟨hv',hb',_⟩ := r5_phys_bounds (hsub h₁)
    obtain ⟨h₁,h₂⟩ := mem_Ioc.mp hb'
    exact ⟨hv',mem_Ioc.mpr ⟨by omega,by omega⟩⟩
  have hx (p : R3Outer) (h₁ : p ∈ S) : p.n*p.w ≤ 4*N*r5WSize s R :=
    (mem_Icc.mp (mem_filter.mp (r5_phys_bounds (hsub h₁)).1).1).2
  have hα : 0 < U^2 * (if s then V else 1) := by split <;> positivity
  have hβ : 0 < V * (if s then 1 else V) := by split <;> positivity
  have h₀ : 0 ≤ r5LengthCap M Q D R := by unfold r5LengthCap; positivity
  refine (r5_paired_CS (Y := (H:ℝ)/((M:ℝ)*N)) (a := r5PhysA s d A ell) (c := r5PhysC s d ell)
    (mem_filter.mp (mem_filter.mp hd).1).2.1.pos (r4_aux_pos he) ht h 1 B
    r5_test_closed r5_test_norm (by exact_mod_cast hm) hR hQ (by positivity) hp
    (fun p h₁ => by
      have hl := (r5_phys_bounds (hsub h₁)).2.2.2.2.2
      have hh : (1:ℝ) ≤ H := by exact_mod_cast hH
      rw [abs_of_nonneg (by positivity), Nat.cast_one]
      gcongr) hp' (fun _ h₁ => (r5_physP_bounds h₁).2.2.2.1)
    hα hβ (fun _ h₁ => r5_physA_bound hu ha hc (hsub h₁)) (fun _ h₁ => r5_physC_bound hv hc h₁)
    hslot _ _ hvt hx (fun v => r5Weight N v.2) (fun _ _ => r5_weight_nonneg _ _)
    (fun _ h₁ => r5_weight_one_Ioc hn (r5_phys_bounds (hsub h₁)).2.1) hz
    (r5MS M) (r5_sample_support hm) k hk h₀ hb (fun _ h₁ _ h₂ => r5_length_cap hd (hsub h₁) h₂)).trans_eq ?_
  unfold r5PhysCost
  congr 1
  split <;> ring

theorem fixed_cost_of_branch (s : Bool) (k M N Q D R : ℕ)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (E : ℕ → ℕ → ℝ) :
    let H : ℕ := 2^k
    (∀ d ∈ r4Ds H D, ∀ e, ∀ (he : e ∈ r4Aux H N), ∀ t : ℤ, t = 1 ∨ t = -1 →
      ‖fixedResidual s H M N R d e (r4_aux_pos he) (artinBand Q) A ell t‖ ≤ E d e) →
    HBFixedSieve.r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N, 2 * E d e := by
  intro H h
  let f (q d e : ℕ) := r5Pairs H N R q d e A ell (r5GoodJJ 1 M (q*d))
  have heq (q d : ℕ) : (∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), (f q d e).re) =
      ∑ e ∈ r4Aux H N, (f q d e).re := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hm : (q*d).Coprime e
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      unfold f
      rw [r5_pairs_aux_zero hm,Complex.zero_re]
  change (∑ q ∈ artinBand Q, ∑ d ∈ artinDs H D, ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
    (f q d e).re) ≤ _
  simp_rw [heq]
  rw [sum_comm]
  refine le_trans (b := ∑ d ∈ artinDs H D, ∑ e ∈ r4Aux H N, 2 * E d e) ?_ ?_
  · refine sum_le_sum fun d hd => ?_
    have hd' : d ∈ r4Ds H D := (mem_filter.mp hd).1
    rw [sum_comm]
    refine sum_le_sum fun e he => ?_
    rw [← Complex.re_sum]
    unfold f
    rw [fixed_good_signed s H M N R d (r4_aux_pos he) (artinBand Q) A ell,
      Complex.add_re,two_mul]
    exact add_le_add ((Complex.re_le_norm _).trans (h _ hd' _ he 1 (Or.inl rfl)))
      ((Complex.re_le_norm _).trans (h _ hd' _ he (-1) (Or.inr rfl)))
  · refine sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun d hd _ =>
      sum_nonneg fun e he => ?_
    exact mul_nonneg (by norm_num) ((norm_nonneg _).trans (h d hd e he 1 (Or.inl rfl)))

theorem fixed_cost_of_square {k M N Q D R F B J P : ℕ} {δ : ℝ}
    {A A₀ : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} (j : ℕ) (Z : ℕ → ℝ)
    (hp : R4Physical (2^k) P M N A₀ A)
    (hsc : R4Scale (2^k) (r4X (2^k) N) Q D R)
    (hv : R4Lambda J D R (2^k) ell)
    (hf : 2*N ≤ Q*D*r4ZeroE (2^k) N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B) :
    let H : ℕ := 2^k
    let s := r5DispShort H N
    (∀ e ∈ r4Aux H N, ∀ ξ : ℤ → ℕ × ℕ → ℂ,
        (∀ n ∈ r3SignedFrequencies B, ∀ r ∈ r5PhysP s H R e, ‖ξ n r‖ ≤ 1) →
        fixedSquare s H N R e F B ξ ≤ Z e) →
    HBFixedSieve.r5GoodCost H M N Q D R A ell ≤
      ∑ d ∈ r4Ds H D, ∑ e ∈ r4Aux H N,
        2*r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e) := by
  intro H s hz
  refine fixed_cost_of_branch s k M N Q D R A ell
    (fun d e => r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e)) ?_
  intro d hd e he t ht
  have hu : 0 < r5DispU H N := by unfold r5DispU; positivity
  have hv' : 0 < r5DispV J D R := by unfold r5DispV; positivity
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  exact fixed_branch_estimate (H := H) (by positivity) (filter_subset _ _) (hn.trans_le hp.order) hn hsc.qpos hsc.rpos hd he
    (r5_disp_short_aux he) hf hk hb hu hv' (r5_coefA hp) (r5_coefC hv hd) (hz _ he) ht

variable {s : Bool} {H N R e F B : ℕ}

theorem fixed_smooth_majorant (hX : 20 ≤ N*r5WSize s R) (F B : ℕ)
    (ξ : ℤ → ℕ × ℕ → ℂ) :
    fixedSquare s H N R e F B ξ ≤
      ∑ C ∈ r5Centers (N*r5WSize s R), r5SmoothSquare 1 N e F B C (r5PhysP s H R e) ξ := by
  unfold fixedSquare r5SmoothSquare
  simp_rw [← r3_inner_square]
  apply r5_sum_cover
  · exact fun C x => mul_nonneg (mul_nonneg (r5_CW_unit _).1 (r5_weight_nonneg _ _)) (sq_nonneg _)
  intro x hx
  obtain ⟨hf,hp⟩ := mem_product.mp hx
  obtain ⟨hv,hcop⟩ := mem_filter.mp hp
  obtain ⟨hv,hmode⟩ := mem_filter.mp hv
  obtain ⟨hc,hb⟩ := mem_product.mp hv
  obtain ⟨hr,he⟩ := mem_filter.mp hc
  rw [mul_assoc 4] at hr
  obtain ⟨C,hC,h₁,h₂⟩ := r5_centers_cover hX hr
  refine ⟨C,hC,mem_product.mpr ⟨hf,mem_filter.mpr ⟨mem_filter.mpr
    ⟨mem_product.mpr ⟨mem_filter.mpr ⟨h₁,he⟩,hb⟩,hmode⟩,hcop⟩⟩,?_⟩
  rw [h₂,one_mul]

variable {s : Bool} {H N R e F B C : ℕ} {ξ : ℤ → ℕ × ℕ → ℂ}

theorem fixed_smooth_color (hr : 0 < R) {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ P ⊆ r5PhysP s H R e,
      (∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2)) →
      r5SmoothSquare 1 N e F B C P ξ ≤ L) :
    r5SmoothSquare 1 N e F B C (r5PhysP s H R e) ξ ≤ r5ColorCost s H R e * L := by
  have hp (p : ℕ × ℕ) (hp : p ∈ r5PhysP s H R e) :
      0 < p.1*p.2 ∧ p.1*p.2 ≤ 4*R*r5WSize (!s) R ∧ p.1.Coprime p.2 := by
    obtain ⟨hv,h₁,h₂,hc,_⟩ := r5_physP_bounds hp
    exact ⟨(Nat.mul_pos hr (r5_wsize_pos (!s) hr)).trans_le hv,
      (Nat.mul_le_mul h₁ h₂).trans_eq (by ring),hc⟩
  let W (v : ℕ × ℕ) := r5CW ((v.1:ℝ)/C)*r5Weight N v.2
  obtain ⟨J,hJ,T,hT,_,hx,hs⟩ := r3_square_partition hp B 1 (((1:ℕ):ℤ)*e) (Icc 1 F)
    (r3Congruent e (r5CSlot C e) (r5MS N)) ξ W
    (fun _ _ => mul_nonneg (r5_CW_unit _).1 (r5_weight_nonneg _ _))
  have ht (i : Fin J) : T i ⊆ r5PhysP s H R e := by
    intro x hp
    rw [← hT]
    exact mem_biUnion.mpr ⟨i,mem_univ i,hp⟩
  refine hs.trans ((mul_le_mul_of_nonneg_left
    (sum_le_sum (s := univ) fun i _ => h _ (ht i) (hx i)) (Nat.cast_nonneg J)).trans ?_)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hJ) 2) hl

theorem fixed_square_bound (hr : 0 < R) (hX : 20 ≤ N*r5WSize s R) {L : ℕ → ℝ}
    (hl : ∀ C ∈ r5Centers (N*r5WSize s R), 0 ≤ L C)
    (hξ : ∀ j ∈ r3SignedFrequencies B, ∀ r ∈ r5PhysP s H R e, ‖ξ j r‖ ≤ 1)
    (h : ∀ C ∈ r5Centers (N*r5WSize s R), ∀ P ⊆ r5PhysP s H R e,
      (∀ r ∈ P, ∀ r' ∈ P, (r.1*r'.1).Coprime (r.2*r'.2)) →
      (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ P, ‖ξ j r‖ ≤ 1) →
      r5SmoothSquare 1 N e F B C P ξ ≤ L C) :
    fixedSquare s H N R e F B ξ ≤ r5SquareBound s H N R e L := by
  refine (fixed_smooth_majorant hX F B ξ).trans (sum_le_sum fun C hc => ?_)
  exact fixed_smooth_color hr (hl _ hc) (fun P hp hx =>
    h _ hc _ hp hx (fun j hj r hr' => hξ j hj r (hp hr')))

end HBFixedSieve
