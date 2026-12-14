import Conjectures.Goldbach.OaildGoldRough.FI.MomentPayDefs
import Conjectures.Goldbach.OaildGoldRough.FI.MoveCosts

/- Adapted from Goldbach-Proofs FouvryIwaniec1983GoldbachUpperBound34over9/MoveBranch.lean, Apache-2.0. -/

/-!
# Reduction to the square over the reduced moduli

The Mellin and Poisson estimates are taken from logtrusoul's
Dyadic2kLitHighModulusGhClosure, Parts 014-015 (Apache-2.0).
We restrict the paired sum to the support of the two right factors
before Cauchy-Schwarz. Both factors are then coprime to L.
-/

noncomputable section
namespace FIGold
open Goldbach.Dyadic2k.HighModulus Finset
open scoped FourierTransform SchwartzMap

theorem move_pairs_JJ (H L M N R d e : ℕ) (J : Finset ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) :
    (∑ q ∈ J, r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))) =
      ∑ z ∈ r5JPoints H N R d e J, r5JTerm L M d A ell z := by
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

variable {H L M N R d e : ℕ} {s : Bool} {J : Finset ℕ}
theorem move_jterm (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (he : 0 < e) {u : R5Pair}
    (hu : u ∈ r5PhysS s H N R d e J) {r : ℕ × ℕ} (hr : r ∈ r5PhysP s H R e) :
    r5JTerm L M d A ell (r5Forget (u,r)) =
      r5PhysA s d A ell u * r5PhysC s d ell r *
        (r5Sharp L d e he (r5MS M) r5DispersionSchwartzTest M (u.outer d e) r -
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

def moveResidual (s : Bool) (H L M N R d e : ℕ) (he : 0 < e)
    (J : Finset ℕ) (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (t : ℤ) :=
  r5JResidual L M d e he (r5Branch d e (r5PhysS s H N R d e J) t)
    (momentP s H L R e) (r5PhysA s d A ell) (r5PhysC s d ell)

private theorem reduce_pairs {u : R5Pair} (hu : u ∈ r5PhysS s H N R d e J)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (hv : RightUnits L ell) (he : 0 < e) :
    (∑ r ∈ r5Mask (u.outer d e) (r5PhysP s H R e), r5JTerm L M d A ell (r5Forget (u,r))) =
      ∑ r ∈ r5Mask (u.outer d e) (momentP s H L R e), r5JTerm L M d A ell (r5Forget (u,r)) := by
  symm
  refine sum_subset (filter_subset_filter _ (filter_subset _ _)) fun r hr hbad => ?_
  have h := (mem_filter.mp hr).1
  rw [move_jterm A ell he hu h]
  have hzero : r5PhysC s d ell r = 0 := by
    by_contra hne
    apply hbad
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨h,hv d r.1 (left_ne_zero_of_mul hne),?_⟩,(mem_filter.mp hr).2⟩
    by_cases hs : s = true
    · have hw := (mem_product.mp (mem_filter.mp h).1).2
      simp [r5W,hs] at hw
      rw [hw]
      exact Nat.coprime_one_right _
    · apply hv d _
      intro hz
      simp [r5PhysC,hs,hz] at hne
  rw [hzero,mul_zero,zero_mul]

theorem move_good_signed (s : Bool) (H L M N R d : ℕ) (he : 0 < e) (J : Finset ℕ)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ)
    (hv : RightUnits L ell) (hc : ∀ q ∈ J, Nat.Coprime L (q*d)) :
    (∑ q ∈ J, r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))) =
      moveResidual s H L M N R d e he J A ell 1 +
        moveResidual s H L M N R d e he J A ell (-1) := by
  rw [move_pairs_JJ,r5_phys_reindex s,moveResidual,moveResidual,← r5_residual_split,
    r5Good,sum_filter]
  refine sum_congr rfl fun u hu => ?_
  rw [reduce_pairs hu A ell hv he]
  by_cases hm : u.n ≡ u.b [MOD u.q*d]
  · rw [ite_eq_left hm,mul_sum]
    refine sum_congr rfl fun r hr => ?_
    rw [move_jterm A ell he hu (mem_filter.mp (mem_filter.mp hr).1).1,ite_eq_left hm,mul_assoc]
  · rw [ite_eq_right hm]
    refine sum_eq_zero fun r hr => ?_
    have hr' := (mem_filter.mp hr).1
    have hz : r5Sharp L d e he (r5MS M) r5DispersionSchwartzTest M (u.outer d e) r = 0 := by
      by_contra h
      exact hm (r5_sharp_guard he _ _ _ u r (hc _ ((r5_physS_iff _).mp hu).1.1)
        (mem_filter.mp hr').2.1 (mem_filter.mp hr').2.2 h).1
    rw [move_jterm A ell he hu (mem_filter.mp hr').1,ite_eq_right hm,hz,sub_zero,mul_zero]

theorem move_branch_subset {Q : ℕ} (hJ : J ⊆ r4Band Q) (t : ℤ) :
    r5Branch d e (r5PhysS s H N R d e J) t ⊆ r5PhysBranch s H N Q R d e t := by
  apply image_mono
  apply filter_subset_filter
  apply filter_subset_filter
  intro u hu
  rw [r5_physS_iff] at hu ⊢
  exact ⟨⟨hJ hu.1.1,hu.1.2⟩,hu.2⟩

variable {Q D F B k : ℕ} {t : ℤ}
  {A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ} {U V δ Z : ℝ}

theorem move_branch_estimate (hL : L ≤ H) (hJ : J ⊆ r4Band Q) (hm : 0 < M) (hn : 0 < N) (hq : 0 < Q) (hr : 0 < R)
    (hd : d ∈ r4Ds H D) (he : e ∈ r4Aux H N) (hs : s = true → e = 1)
    (hf : 2*N ≤ Q*D*r4ZeroE H N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B)
    (hu : 0 < U) (hv : 0 < V)
    (ha : ∀ n ∈ Ioc N (2*N), |A n| ≤ U) (hc : ∀ r ∈ r4Rs H R, ‖ell d r‖ ≤ V)
    (hz : ∀ ξ : ℤ → ℕ × ℕ → ℂ,
        (∀ j ∈ r3SignedFrequencies B, ∀ r ∈ momentP s H L R e, ‖ξ j r‖ ≤ 1) →
        momentSquare s H L N R e F B ξ ≤ Z)
    (ht : t = 1 ∨ t = -1) :
    ‖moveResidual s H L M N R d e (r4_aux_pos he) J A ell t‖ ≤
    r5PhysCost s H M N Q D R d e F k U V δ Z := by
  let S := r5Branch d e (r5PhysS s H N R d e J) t
  have hsub : S ⊆ r5PhysBranch s H N Q R d e t := move_branch_subset hJ t
  have h₀' := r5_phys_admissible (s := s) (R := R) hn hd he hf t
  have h (p : R3Outer) (hp : p ∈ S) := h₀' p (hsub hp)
  have hQ : 0 < (Q:ℝ)*r5WSize s R := by exact_mod_cast Nat.mul_pos hq (r5_wsize_pos s hr)
  have hR : 0 < (R:ℝ)*r5WSize (!s) R := by exact_mod_cast Nat.mul_pos hr (r5_wsize_pos (!s) hr)
  have hp (p : R3Outer) (h₁ : p ∈ S) : (Q:ℝ)*r5WSize s R / 2 ≤ (p.q:ℝ)*p.w :=
    (half_le_self hQ.le).trans (by exact_mod_cast (r5_phys_bounds (hsub h₁)).2.2.1)
  have hp' (r : ℕ × ℕ) (h₁ : r ∈ momentP s H L R e) : (R:ℝ)*r5WSize (!s) R ≤ (r.1:ℝ)*r.2 :=
    by exact_mod_cast (r5_physP_bounds (mem_filter.mp h₁).1).1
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
    (mem_filter.mp (mem_filter.mp hd).1).2.1.pos (r4_aux_pos he) ht h L B
    r5_test_closed r5_test_norm (by exact_mod_cast hm) hR hQ (by positivity) hp
    (fun p h₁ => by
      have hl := (r5_phys_bounds (hsub h₁)).2.2.2.2.2
      have hh : (L:ℝ) ≤ H := Nat.cast_le.mpr hL
      rw [abs_of_nonneg (by positivity)]
      gcongr) hp' (fun _ h₁ => (r5_physP_bounds (mem_filter.mp h₁).1).2.2.2.1)
    hα hβ (fun _ h₁ => r5_physA_bound hu ha hc (hsub h₁)) (fun _ h₁ => r5_physC_bound hv hc (mem_filter.mp h₁).1)
    hslot _ _ hvt hx (fun v => r5Weight N v.2) (fun _ _ => r5_weight_nonneg _ _)
    (fun _ h₁ => r5_weight_one_Ioc hn (r5_phys_bounds (hsub h₁)).2.1) hz
    (r5MS M) (r5_sample_support hm) k hk h₀ hb (fun _ h₁ _ h₂ => r5_length_cap hd (hsub h₁) (mem_filter.mp h₂).1)).trans ?_
  unfold r5PhysCost
  rw [show U^2 * (if s then V else 1) * (V * (if s then 1 else V)) = U^2 * V^2 by
      split <;> ring]
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by positivity)
  have hcard : (momentP s H L R e).card ≤ (r5PhysP s H R e).card :=
    card_le_card (filter_subset _ _)
  have ht' : 0 ≤ r3TailCost r5DispersionSchwartzTest k 1 (r5LengthCap M Q D R) δ := by
    unfold r3TailCost
    refine mul_nonneg ?_ (tsum_nonneg fun _ => by positivity)
    have := apply_nonneg (SchwartzMap.seminorm ℝ (k+2) 0) (𝓕 r5DispersionSchwartzTest)
    positivity
  unfold r5TruncCost
  gcongr

theorem move_cost_of_branch (s : Bool) (k L M N Q D R : ℕ)
    (A : ℕ → ℝ) (ell : ℕ → ℕ → ℂ) (E : ℕ → ℕ → ℝ) (hv : RightUnits L ell) :
    let H : ℕ := 2^k
    (∀ d ∈ dBand H L D, ∀ e, ∀ (he : e ∈ r4Aux H N), ∀ t : ℤ, t = 1 ∨ t = -1 →
      ‖moveResidual s H L M N R d e (r4_aux_pos he) (qBand L Q) A ell t‖ ≤ E d e) →
    goodCost H L M N Q D R A ell ≤
      ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N, 2 * E d e := by
  intro H h
  let f (q d e : ℕ) := r5Pairs H N R q d e A ell (r5GoodJJ L M (q*d))
  have heq (q d : ℕ) : (∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e), (f q d e).re) =
      ∑ e ∈ r4Aux H N, (f q d e).re := by
    rw [sum_filter]
    refine sum_congr rfl fun e _ => ?_
    by_cases hm : (q*d).Coprime e
    · rw [ite_eq_left hm]
    · rw [ite_eq_right hm]
      unfold f
      rw [r5_pairs_aux_zero hm,Complex.zero_re]
  change (∑ q ∈ qBand L Q, ∑ d ∈ dBand H L D, ∑ e ∈ (r4Aux H N).filter (fun e => (q*d).Coprime e),
    (f q d e).re) ≤ _
  simp_rw [heq]
  rw [sum_comm]
  refine sum_le_sum fun d hd => ?_
  rw [sum_comm]
  refine sum_le_sum fun e he => ?_
  rw [← Complex.re_sum]
  unfold f
  have hcop : ∀ q ∈ qBand L Q, Nat.Coprime L (q*d) := fun q hq =>
    Nat.coprime_mul_iff_right.mpr ⟨(mem_filter.mp hq).2,(mem_filter.mp hd).2⟩
  rw [move_good_signed s H L M N R d (r4_aux_pos he) (qBand L Q) A ell hv hcop,
    Complex.add_re,two_mul]
  exact add_le_add ((Complex.re_le_norm _).trans (h _ hd _ he 1 (Or.inl rfl)))
    ((Complex.re_le_norm _).trans (h _ hd _ he (-1) (Or.inr rfl)))

theorem good_cost_of_square {k L J P M N Q D R F B : ℕ} {A₀ A : ℕ → ℝ} {ell : ℕ → ℕ → ℂ}
    {δ : ℝ} (j : ℕ) (Z : ℕ → ℝ)
    (hp : R4Physical (2^k) P M N A₀ A)
    (hsc : R4Scale (2^k) (r4X (2^k) N) Q D R)
    (hv : R4Lambda J D R (2^k) ell)
    (hc : RightUnits L ell)
    (hl : L ≤ 2^k)
    (hf : 2*N ≤ Q*D*r4ZeroE (2^k) N*F)
    (hk : 0 < δ) (hb : δ * r5LengthCap M Q D R ≤ B) :
    let H : ℕ := 2^k
    let s := r5DispShort H N
    (∀ e ∈ r4Aux H N, ∀ ξ : ℤ → ℕ × ℕ → ℂ,
        (∀ n ∈ r3SignedFrequencies B, ∀ r ∈ momentP s H L R e, ‖ξ n r‖ ≤ 1) →
        momentSquare s H L N R e F B ξ ≤ Z e) →
    goodCost H L M N Q D R A ell ≤
      ∑ d ∈ dBand H L D, ∑ e ∈ r4Aux H N,
        2*r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e) := by
  intro H s hz
  refine move_cost_of_branch s k L M N Q D R A ell
    (fun d e => r5PhysCost s H M N Q D R d e F j (r5DispU H N) (r5DispV J D R) δ (Z e)) hc ?_
  intro d hd e he t ht
  have hd' := (mem_filter.mp hd).1
  have hu : 0 < r5DispU H N := by unfold r5DispU; positivity
  have hv' : 0 < r5DispV J D R := by unfold r5DispV; positivity
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 4) hp.short
  exact move_branch_estimate (H := H) hl (filter_subset _ _) (hn.trans_le hp.order) hn hsc.qpos hsc.rpos hd' he
    (r5_disp_short_aux he) hf hk hb hu hv' (r5_coefA hp) (r5_coefC hv hd') (hz _ he) ht

end FIGold
