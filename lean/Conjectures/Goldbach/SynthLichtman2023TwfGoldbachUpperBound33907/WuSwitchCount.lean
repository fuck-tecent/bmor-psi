import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSigned
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchClose
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuSwitchTransport
import Conjectures.Goldbach.PortWangSieveS1BaseCountLowerPremise.Density

/-!
SPDX-License-Identifier: Apache-2.0

Modified by Tazocin from Goldbach-Proofs,
RefinedChenCount17693/DuetCoverCount.lean, DuetCover.lean and
WeakChenUnrestrictedComplementMass/ChenCoverLoss.lean.
The new terms are a four-to-six-coordinate partition, the charge
for the more expensive window only in the four-prime family, and
the repeated-prime and endpoint losses for the ordered tuples.
The normalizations are those of PortWangSieveS1BaseCountLowerPremise.
-/
noncomputable section
namespace WuChen.Cells
open Finset Filter
open ChenMass.Bins (height R denom level good_eventually level_tendsto)
open scoped Classical
variable {j k N : ℕ}

private theorem sum_cube_le {S : Finset (Cell j k N)} {T : Finset (Family j)}
    (hT : ∀ i ∈ S, cube i ⊆ T) :
    (∑ i ∈ S, ((cube i).card:ℝ)) ≤ (T.card:ℝ) := by
  have hd : (S : Set (Cell j k N)).PairwiseDisjoint cube :=
    fun _ _ _ _ hne => disjoint hne
  have hsub : S.biUnion cube ⊆ T := by
    intro v hv
    obtain ⟨i,hi,hv⟩ := mem_biUnion.mp hv
    exact hT i hi hv
  have hc := card_le_card hsub
  rw [card_biUnion hd] at hc
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr hc

variable (h : ChenMass.Bins.Good k N) (he : Even N) (hj : 1 ≤ j) (hj' : j ≤ 3)

private theorem extra {d : ℝ} (hd : 0 ≤ d) (hb : j = 1 → ((narrow N).card:ℝ) ≤ d) :
    (∑ i : Cell j k N with (box h he hj hj' i).belt, ((cube i).card:ℝ)) ≤ d := by
  by_cases h1 : j = 1
  · subst j
    refine le_trans (sum_cube_le (T := narrow N) ?_) (hb rfl)
    intro i hi v hv
    exact mem_filter.mpr ⟨cube_subset h hj' i hv,
      (box_belt h he hj hj' i (mem_filter.mp hi).2 hv).2⟩
  · have hz : (univ : Finset (Cell j k N)).filter (fun i => (box h he hj hj' i).belt) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      obtain ⟨v,_,_,hv⟩ := witness i
      exact h1 (box_belt h he hj hj' i (mem_filter.mp hi).2 hv).1
    rw [hz,sum_empty]
    exact hd

private theorem weighted {d : ℝ} (hd : 0 ≤ d) (hb : j = 1 → ((narrow N).card:ℝ) ≤ d) :
    (∑ i : Cell j k N, (box h he hj hj' i).rate * ((box h he hj hj' i).pool.card:ℝ)) ≤
      709/100 * ((pool j N).card:ℝ) + 4/10 * d := by
  have h₁ := sum_cube_le (k := k) (S := univ) (T := pool j N) (fun i _ => cube_subset h hj' i)
  have h₂ := extra h he hj hj' hd hb
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left h₁
    (by norm_num : (0:ℝ) ≤ 709/100)) (mul_le_mul_of_nonneg_left h₂
    (by norm_num : (0:ℝ) ≤ 4/10)))
  rw [mul_sum,mul_sum,sum_filter,← sum_add_distrib]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  rw [card_pool]
  unfold Switch.Box.rate
  split <;> ring

private theorem count :
    ((switched j N).card:ℝ) ≤
      (∑ i : Cell j k N, ((box h he hj hj' i).hits.card:ℝ)) +
      (((pool j N).filter fun v => ¬ (Middle N (denom k) v ∧ Far k v)).card:ℝ) := by
  let S := fun i : Cell j k N => (cube i).filter fun v => (N - prod v).Prime
  let P := fun v : Family j => Middle N (denom k) v ∧ Far k v
  have hsub : (switched j N).filter P ⊆ univ.biUnion S := by
    intro v hv
    obtain ⟨ha,hm,hf⟩ := mem_filter.mp hv
    obtain ⟨hv,hp⟩ := mem_filter.mp ha
    obtain ⟨i,hi⟩ := covered h hv hm hf
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hi,hp⟩⟩
  have hc := (card_le_card hsub).trans card_biUnion_le
  have hr : (switched j N).filter (fun v => ¬P v) ⊆ (pool j N).filter (fun v => ¬P v) := by
    intro v hv
    exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hv).1).1,(mem_filter.mp hv).2⟩
  have ha := Nat.add_le_add hc (card_le_card hr)
  rw [card_filter_add_card_filter_not] at ha
  simp_rw [card_hits]
  rw [← Nat.cast_sum,← Nat.cast_add]
  exact Nat.cast_le.mpr ha

private theorem sum_hits (hu : ∀ B : Switch.Box k N,
    (B.hits.card:ℝ) ≤ B.rate * WangSieve.sing N * (B.pool.card:ℝ) / Real.log N +
      height k / (R k)^40) :
    ∑ i : Cell j k N, ((box h he hj hj' i).hits.card:ℝ) ≤
      (∑ i : Cell j k N, (box h he hj hj' i).rate * ((box h he hj hj' i).pool.card:ℝ)) *
        (WangSieve.sing N / Real.log N) +
      (Fintype.card (Cell j k N):ℝ) * (height k / (R k)^40) := by
  have hl : (Fintype.card (Cell j k N):ℝ) * (height k / (R k)^40) =
      ∑ _i : Cell j k N, height k / (R k)^40 := by rw [sum_const,card_univ,nsmul_eq_mul]
  rw [hl,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => (hu (box h he hj hj' i)).trans_eq ?_
  ring

include h hj' in
private theorem box_loss :
    (Fintype.card (Cell j k N):ℝ) * (height k/(R k)^40) ≤
      (1/100000000)*(N:ℝ)/(Real.log N)^2 := by
  have hr := h.rpos
  have hl := h.logpos
  have hc : (Fintype.card (Cell j k N):ℝ) ≤ 16^6*((k:ℝ)+1)^30 := by
    exact_mod_cast cell_card j k N hj'
  have hb : (16:ℝ)^6*4^30*2 ≤ (1/100000000)*(R k)^8 := by
    linarith only [pow_le_pow_left₀ (by norm_num) h.rbig 8]
  calc
    _ ≤ (16^6*(4*R k)^30)*(2*(N:ℝ)/(R k)^40) := by
      exact mul_le_mul (hc.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) h.k_le _) (by norm_num)))
        (div_le_div_of_nonneg_right h.height_le (by positivity))
        (by unfold height; positivity) (by positivity)
    _ = ((16:ℝ)^6*4^30*2)*(N:ℝ)/(R k)^10 := by field_simp
    _ ≤ ((1/100000000)*(R k)^8)*(N:ℝ)/(R k)^10 := by gcongr
    _ = (1/100000000)*(N:ℝ)/(R k)^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hl.le h.log_le _)

private theorem edge_loss (j : ℕ) :
    ∀ᶠ N : ℕ in atTop, (((pool j N).filter fun v =>
      ¬ (Middle N (denom (level N)) v ∧ Far (level N) v)).card:ℝ) ≤
      (1/100000000)*(N:ℝ)/(Real.log N)^2 := by
  obtain ⟨C,hC,hclose⟩ := close_bound j
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [good_eventually,level_tendsto.eventually hclose,hl.eventually_ge_atTop
    (2*C*100000000)] with N h hs hb
  let k := level N
  have hr := h.rpos
  have hn := h.logpos
  have hc : 2*C ≤ (1/100000000)*R k := by
    have hh : 2*C*100000000 ≤ R k := hb.trans h.log_le
    linarith
  calc
    _ ≤ C * height k / ((k:ℝ)+1)^3 := hs N h.low h.high.le
    _ ≤ C * (2*(N:ℝ)) / (R k)^3 := by
      exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h.height_le hC.le)
        (by positivity)).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_left₀ hr.le (ChenMass.Bins.Good.r_le k) _))
    _ = 2*C*N / (R k)^3 := by ring
    _ ≤ ((1/100000000)*R k)*N / (R k)^3 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)
    _ = (1/100000000)*(N:ℝ)/(R k)^2 := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hn.le h.log_le _)

theorem family_upper (hupper : Switch.Upper WangSieve.sing) (j : ℕ) (hj : 1 ≤ j) (hj' : j ≤ 3)
    {p d : ℝ} (hd : 0 ≤ d)
    (hp : ∀ᶠ N : ℕ in atTop, ((pool j N).card:ℝ) ≤ p * ((N:ℝ) / Real.log N))
    (hb : ∀ᶠ N : ℕ in atTop, j = 1 → ((narrow N).card:ℝ) ≤ d * ((N:ℝ) / Real.log N)) :
    ∀ᶠ N : ℕ in atTop, Even N → ((switched j N).card:ℝ) ≤
      (709/100*p + 4/10*d + 4/100000000) * WangSieve.H N := by
  filter_upwards [good_eventually,level_tendsto.eventually hupper,hp,hb,edge_loss j]
    with N h hu hp' hb' hedge he
  have hs : 0 ≤ WangSieve.sing N := (by norm_num : (0:ℝ) ≤ 1/2).trans (WangSieve.sing_half N)
  have hlog := h.logpos
  have hm := mul_le_mul_of_nonneg_right
    ((weighted h he hj hj' (mul_nonneg hd (by positivity)) hb').trans
      (add_le_add (mul_le_mul_of_nonneg_left hp' (by norm_num)) le_rfl))
    (div_nonneg hs hlog.le)
  have hr := (count h he hj hj').trans
    (add_le_add ((sum_hits h he hj hj' (hu N)).trans
      (add_le_add hm (box_loss h hj'))) hedge)
  have hhalf := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (WangSieve.sing_half N) h.npos.le)
    (sq_nonneg (Real.log (N:ℝ)))
  refine hr.trans ?_
  unfold WangSieve.H
  rw [sq] at hhalf ⊢
  simp only [div_eq_mul_inv,mul_inv_rev] at hhalf ⊢
  linarith only [hhalf]

end WuChen.Cells

namespace WuChen
open Filter

theorem switched_H_nonneg (N : ℕ) : 0 ≤ WangSieve.H N :=
  div_nonneg (mul_nonneg ((by norm_num : (0:ℝ) ≤ 1/2).trans (WangSieve.sing_half N))
    (Nat.cast_nonneg _)) (sq_nonneg _)

theorem switched_of_pool (hupper : Switch.Upper WangSieve.sing)
    (h₁ : ∀ᶠ N : ℕ in atTop, ((pool 1 N).card:ℝ) ≤ 43839/1000000 * ((N:ℝ)/Real.log N))
    (h₂ : ∀ᶠ N : ℕ in atTop, ((pool 2 N).card:ℝ) ≤ 2*(9477/1000000) * ((N:ℝ)/Real.log N))
    (h₃ : ∀ᶠ N : ℕ in atTop, ((pool 3 N).card:ℝ) ≤ 6*(13/1000000) * ((N:ℝ)/Real.log N))
    (hb : ∀ᶠ N : ℕ in atTop, ((narrow N).card:ℝ) ≤ 71/100000 * ((N:ℝ)/Real.log N)) :
    ∀ᶠ N : ℕ in atTop, Even N → switchedCost N ≤ (189194/1000000)*WangSieve.H N := by
  have hp := Cells.family_upper hupper 1 (by decide) (by decide)
    (by norm_num : (0:ℝ) ≤ 71/100000) h₁ (hb.mono fun _ h _ => h)
  have hq := Cells.family_upper hupper 2 (by decide) (by decide)
    (le_refl (0:ℝ)) h₂ (Eventually.of_forall fun _ he => by contradiction)
  have hr := Cells.family_upper hupper 3 (by decide) (by decide)
    (le_refl (0:ℝ)) h₃ (Eventually.of_forall fun _ he => by contradiction)
  filter_upwards [hp,hq,hr] with N h₁ h₂ h₃ he
  unfold switchedCost
  linarith only [h₁ he,h₂ he,h₃ he,switched_H_nonneg N]

end WuChen
end
