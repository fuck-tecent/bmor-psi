import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCoverCount
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenCoverLoss
import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPoolDouble
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/-!
# Ordered switched triples via transposed prime boxes

SPDX-License-Identifier: Apache-2.0
The normalization H is from Goldbach-Proofs,
PortWangSieveS1BaseCountLowerPremise/Prefixes.lean (Apache-2.0).
Interchanging the last two prime intervals gives a second bound for the
same number of hits. Only boxes with both orientations exceptional pay the
larger rate. The lower bound for the first prime then forces both other
primes to lie in the lower, narrower strip.
-/
noncomputable section
namespace ChenMass.Bins
open Finset Filter
open scoped Classical

variable {k N : ℕ}

private def flip (v : Triple) : Triple := (v.1,v.2.2,v.2.1)

private def transpose (B : ChenBox.Box k N) : ChenBox.Box k N where
  D₁ := B.D₁
  X₁ := B.X₁
  D₂ := B.D₃
  X₂ := B.X₃
  D₃ := B.D₂
  X₃ := B.X₂
  even := B.even
  lower := B.lower
  upper := B.upper
  lo₁ := B.lo₁
  lo₂ := B.lo₃
  lo₃ := B.lo₂
  ord₁ := B.ord₁
  ord₂ := B.ord₃
  ord₃ := B.ord₂
  hi₁ := B.hi₁
  hi₂ := B.hi₃
  hi₃ := B.hi₂
  span₁ := B.span₁
  span₂ := B.span₃
  span₃ := B.span₂
  size₁ := B.size₁
  size₂ := B.size₃
  size₃ := B.size₂
  inside := by rw [mul_right_comm]; exact B.inside
  gap := by rw [mul_right_comm]; exact B.gap
  thick := by rw [mul_right_comm (4*(B.D₁:ℝ))]; exact B.thick

private theorem flip_mem (B : ChenBox.Box k N) (v : Triple) :
    flip v ∈ (transpose B).pool ↔ v ∈ B.pool := by
  simp only [ChenBox.Box.pool,mem_product]
  exact and_congr_right fun _ => and_comm

private theorem flip_hit (B : ChenBox.Box k N) (v : Triple) :
    flip v ∈ (transpose B).hits ↔ v ∈ B.hits := by
  rw [ChenBox.Box.hits,ChenBox.Box.hits,mem_filter,mem_filter,flip_mem]
  exact and_congr_right fun _ => by
    change Nat.Prime (N - v.1*v.2.2*v.2.1) ↔ Nat.Prime (N - v.1*v.2.1*v.2.2)
    rw [mul_right_comm]

private theorem transpose_hits (B : ChenBox.Box k N) :
    (transpose B).hits.card = B.hits.card := by
  symm
  refine card_bij (fun v _ => flip v) (fun v hv => (flip_hit B v).mpr hv) ?_ ?_
  · exact fun _ _ _ _ he => congrArg flip he
  · exact fun v hv => ⟨flip v,(flip_hit B (flip v)).mp hv,rfl⟩

private theorem transpose_pool (B : ChenBox.Box k N) :
    (transpose B).pool.card = B.pool.card := by
  simp only [ChenBox.Box.pool,card_product]
  exact congrArg (B.Q₁.card * ·) (Nat.mul_comm B.Q₃.card B.Q₂.card)

private def both (B : ChenBox.Box k N) := B.belt ∧ (transpose B).belt

private theorem narrow_only (h : Good k N) {v : Triple} (hp : v ∈ pool N)
    (hx : transition N v.2.2) (hy : transition N v.2.1) : v ∈ doubleBelt N := by
  obtain ⟨_,_,_,hl,_,_,_,hvN⟩ := (mem_filter.mp hp).2
  have hu : (v.1:ℝ)*v.2.1*v.2.2 < N := by unfold value at hvN; exact_mod_cast hvN
  have impossible {x y : ℕ} (h1 : (N:ℝ)^(551/1000:ℝ) ≤ x)
      (h2 : (N:ℝ)^(434/1000:ℝ) ≤ y) (h3 : (v.1:ℝ)*x*y < N) : False := by
    have hj := Real.rpow_le_rpow_of_exponent_le h.none.le
      (by norm_num : (1:ℝ) ≤ 1/10+551/1000+434/1000)
    rw [Real.rpow_one,Real.rpow_add h.npos,Real.rpow_add h.npos] at hj
    exact h3.not_ge (hj.trans (mul_le_mul (mul_le_mul hl h1 (by positivity) (by positivity))
      h2 (by positivity) (by positivity)))
  refine mem_filter.mpr ⟨hp,?_⟩
  rcases hy with hy | hy
  · rcases hx with hx | hx
    · exact ⟨hy.1,hy.2,hx⟩
    · exact (impossible hx.1 hy.1 (by rwa [mul_right_comm])).elim
  · have hlow : (N:ℝ)^(434/1000:ℝ) ≤ v.2.2 := by
      rcases hx with hx | hx
      · exact hx.1
      · exact (Real.rpow_le_rpow_of_exponent_le h.none.le (by norm_num :
          (434:ℝ)/1000 ≤ 551/1000)).trans hx.1
    exact (impossible hy.1 hlow hu).elim

private theorem both_narrow (h : Good k N) (B : ChenBox.Box k N) (hb : both B)
    {v : Triple} (hv : v ∈ B.pool) (hp : v ∈ pool N) : v ∈ doubleBelt N :=
  narrow_only h hp (box_transition h B hb.1 hv)
    (box_transition h (transpose B) hb.2 (v := flip v) ((flip_mem B v).mpr hv))

private theorem dual_bound (hu : ∀ B : ChenBox.Box k N,
    (B.hits.card:ℝ) ≤ B.rate * WangSieve.sing N * (B.pool.card:ℝ) / Real.log N +
      height k / (R k)^20) (B : ChenBox.Box k N) :
    (B.hits.card:ℝ) ≤ (709/100*(B.pool.card:ℝ) +
      if both B then 4/10*(B.pool.card:ℝ) else 0) * (WangSieve.sing N / Real.log N) +
      height k/(R k)^20 := by
  by_cases hb : B.belt
  · have ht := hu (transpose B)
    rw [transpose_hits,transpose_pool] at ht
    refine ht.trans_eq ?_
    simp only [ChenBox.Box.rate,both,hb,true_and]
    split <;> ring
  · refine (hu B).trans_eq ?_
    simp only [ChenBox.Box.rate,both,hb,false_and,ite_false]
    ring

private theorem dual_sum (h : Good k N) (he : Even N) (hu : ∀ B : ChenBox.Box k N,
    (B.hits.card:ℝ) ≤ B.rate * WangSieve.sing N * (B.pool.card:ℝ) / Real.log N +
      height k / (R k)^20) :
    ∑ i : Cell k N, ((box h he i).hits.card:ℝ) ≤
      (709/100*((pool N).card:ℝ) + 4/10*((doubleBelt N).card:ℝ)) *
        (WangSieve.sing N / Real.log N) +
      (Fintype.card (Cell k N):ℝ) * (height k / (R k)^20) := by
  let S := (univ : Finset (Cell k N)).filter fun i => both (box h he i)
  have hp := sum_pool_le h he (S := univ) (T := pool N) (fun i _ => box_subset h he i)
  have hb := sum_pool_le h he (S := S) (T := doubleBelt N) (by
    intro i hi v hv
    exact both_narrow h (box h he i) (mem_filter.mp hi).2 hv (box_subset h he i hv))
  have hs : 0 ≤ WangSieve.sing N := (by norm_num : (0:ℝ) ≤ 1/2).trans (WangSieve.sing_half N)
  have hm := add_le_add (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 709/100))
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 4/10))
  have hm' := mul_le_mul_of_nonneg_right hm (div_nonneg hs h.logpos.le)
  refine le_trans ?_ (add_le_add hm' le_rfl)
  have hl : (Fintype.card (Cell k N):ℝ) * (height k / (R k)^20) =
      ∑ _i : Cell k N, height k / (R k)^20 := by rw [sum_const,card_univ,nsmul_eq_mul]
  unfold S
  rw [hl,mul_sum,mul_sum,sum_filter,← sum_add_distrib,sum_mul,← sum_add_distrib]
  exact sum_le_sum fun i _ => dual_bound hu (box h he i)

private theorem dual_at (h : Good k N) (he : Even N) (hu : ∀ B : ChenBox.Box k N,
    (B.hits.card:ℝ) ≤ B.rate * WangSieve.sing N * (B.pool.card:ℝ) / Real.log N +
      height k / (R k)^20)
    (hp : ((pool N).card:ℝ) ≤ (0.983 + 1/50000)*(N:ℝ)/Real.log N)
    (hb : ((doubleBelt N).card:ℝ) ≤ (12/1000)*(N:ℝ)/Real.log N) :
    ((switched N).card:ℝ) ≤ (6975/1000)*WangSieve.H N := by
  have hs : 0 ≤ WangSieve.sing N := (by norm_num : (0:ℝ) ≤ 1/2).trans (WangSieve.sing_half N)
  have ha : 709/100*((pool N).card:ℝ) + 4/10*((doubleBelt N).card:ℝ) ≤
      (697492/100000) * (N:ℝ) / Real.log N := by
    apply (le_div_iff₀ h.logpos).mpr
    linarith only [(le_div_iff₀ h.logpos).mp hp,(le_div_iff₀ h.logpos).mp hb,h.npos]
  have hm := mul_le_mul_of_nonneg_right ha (div_nonneg hs h.logpos.le)
  have hr := (switched_count h he).trans
    (add_le_add ((dual_sum h he hu).trans (add_le_add hm (box_loss h (cell_card k N))))
      (edge_loss h))
  have hhalf := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (WangSieve.sing_half N) h.npos.le)
    (sq_nonneg (Real.log (N:ℝ)))
  refine hr.trans ?_
  unfold WangSieve.H
  rw [sq] at hhalf ⊢
  simp only [div_eq_mul_inv,mul_inv_rev] at hhalf ⊢
  linarith only [hhalf]

end ChenMass.Bins

namespace ChenMass
open Filter

theorem switched_bound_symm_of_upper
    (hupper : ChenBox.Upper WangSieve.sing)
    (hpool : ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      ((pool N).card:ℝ) ≤ (0.983+ε)*(N:ℝ)/Real.log N) :
    ∀ᶠ N : ℕ in atTop, Even N → ((switched N).card:ℝ) ≤
      (6975/1000:ℝ) * WangSieve.H N := by
  filter_upwards [Bins.good_eventually,Bins.level_tendsto.eventually hupper,
    hpool (1/50000) (by norm_num),doubleBelt_bound] with N h hu hp hb he
  exact Bins.dual_at h he (hu N) hp hb

end ChenMass
end
