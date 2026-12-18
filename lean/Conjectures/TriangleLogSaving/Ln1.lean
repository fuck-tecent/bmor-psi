import Mathlib
import Conjectures.TriangleLogSaving.Ln2

/- For the upper bound, lift a finite competitor periodically and adjoin
the primes. For the lower bound, give each prime the value at a common
translated neighbor; the one-step energy shows one choice of neighbor
has small error. Its changed sites have vanishing density. The one-step
test evaluates the prime contribution uniformly for bounded boundaries. -/

section
noncomputable section
namespace LN2
open Finset Filter Topology
open scoped Classical

theorem count_limit (growth : Growth) (smooth : Smooth) :
    Tendsto (fun H : ℕ => Real.log (4*H:ℝ) * (P H).card / H) atTop (𝓝 2) := by
  refine Metric.tendsto_nhds.2 fun ε he => ?_
  have hd : 0 < ε/4 := by positivity
  obtain ⟨K,_,h⟩ := close_K growth smooth (ε/4) hd
  filter_upwards [h, growth.1.eventually (eventually_gt_atTop 0), eventually_gt_atTop 0]
    with H h hl hH
  have h' := h (range H) (Subset.refl _)
  rw [avg_univ H (ell H) K hH hl, card_range] at h'
  rw [Real.dist_eq, div_sub' (by positivity : (H:ℝ) ≠ 0),abs_div, abs_of_pos (by positivity : 0 < (H:ℝ)),
    div_lt_iff₀ (by positivity), mul_comm (H:ℝ) 2]
  linarith only [h',mul_pos he (by positivity : 0 < (H:ℝ))]

theorem density (growth : Growth) (smooth : Smooth) :
    Tendsto (fun M : ℕ => ((P (2^M)).card:ℝ)*M/(2:ℝ)^M) atTop (𝓝 (2/Real.log 2)) := by
  have hg : Tendsto (fun M : ℕ => (2:ℕ)^M) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hc := (count_limit growth smooth).comp hg
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hm : Tendsto (fun M : ℕ => Real.log (4*((2^M:ℕ):ℝ))/M) atTop (𝓝 (Real.log 2)) := by
    have h4 := tendsto_const_nhds (x := Real.log (4:ℝ)) (f := (atTop : Filter ℕ))
    have h := h4.div_atTop tendsto_natCast_atTop_atTop
    have hx := h.add (tendsto_const_nhds (x := Real.log 2))
    rw [zero_add] at hx
    refine hx.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    field_simp
  apply (hc.div hm h2.ne').congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M _
  have hp : 0 < Real.log (4*((2^M:ℕ):ℝ)) := by
    apply Real.log_pos
    have h' : (1:ℝ) ≤ ((2^M:ℕ):ℝ) := by exact_mod_cast (show (1:ℕ) ≤ 2^M from Nat.succ_le_of_lt (by positivity))
    linarith only [h']
  simp only [Pi.div_apply, Function.comp_apply]
  push_cast at hp ⊢
  field_simp

end LN2
end
end

section
noncomputable section
namespace LN2.Repl
open Finset
open scoped Classical

def F (H i x : ℕ) := (x+2^i) % H
def R (H i x : ℕ) := (x+(H-2^i % H)) % H

variable {H M : ℕ}

lemma Fmem (hH : 0<H) (i x : ℕ) : F H i x ∈ range H :=
  mem_range.mpr (Nat.mod_lt _ hH)
lemma Rmem (hH : 0<H) (i x : ℕ) : R H i x ∈ range H :=
  mem_range.mpr (Nat.mod_lt _ hH)

lemma FR (H i j x : ℕ) : F H i (R H j x) = R H j (F H i x) := by
  unfold F R
  rw [Nat.mod_add_mod,Nat.mod_add_mod,add_right_comm]

lemma FF (H i j x : ℕ) : F H i (F H j x) = F H j (F H i x) := by
  unfold F
  rw [Nat.mod_add_mod,Nat.mod_add_mod,add_right_comm]

lemma RF_id (i : ℕ) {x : ℕ} (hx : x ∈ range H) : R H i (F H i x) = x := by
  have h := mem_range.mp hx
  have hh := Nat.mod_lt (2^i) (show 0<H by omega)
  unfold R F
  rw [← Nat.add_mod_mod x (2^i) H,Nat.mod_add_mod,add_assoc,Nat.add_sub_of_le hh.le,
    Nat.add_mod_right,Nat.mod_eq_of_lt h]

lemma FR_id (i : ℕ) {x : ℕ} (hx : x ∈ range H) : F H i (R H i x) = x := by
  rw [FR,RF_id i hx]

lemma shift (hH : 0<H) (i : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range H, f (F H i x)) = ∑ x ∈ range H, f x := by
  apply sum_bij' (fun x _ => F H i x) (fun x _ => R H i x)
  · exact fun _ _ => Fmem hH _ _
  · exact fun _ _ => Rmem hH _ _
  · exact fun _ hx => RF_id i hx
  · exact fun _ hx => FR_id i hx
  · intro _ _; rfl

lemma sumP (H : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range H, v (P H) x * f x) = ∑ x ∈ P H, f x := by
  have hp : (range H).filter (fun x => x ∈ P H) = P H := by
    ext x; simp [P]
  simp only [v, ite_mul, one_mul, zero_mul, ← sum_filter, hp]

def rev (H M x : ℕ) : ℝ := ∑ i ∈ range M, v (P H) (F H i x)

lemma revPush (hH : 0<H) (M : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range H, rev H M x * f x) =
      ∑ i ∈ range M, ∑ x ∈ P H, f (R H i x) := by
  simp only [rev, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← sumP, ← shift hH i (fun x => v (P H) x * f (R H i x))]
  refine sum_congr rfl (fun x hx => ?_)
  rw [RF_id i hx]

lemma fwdPush (hH : 0<H) (M : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range H, E H M x * f x) =
      ∑ i ∈ range M, ∑ x ∈ P H, f (F H i x) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ x ∈ P H, f (F H i x))]
  simp only [E, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp only [ite_mul, one_mul, zero_mul, F]
  exact sum_ite_eq_of_mem _ _ f (Fmem hH i.val x)

lemma fwdEq (M y : ℕ) (hy : y ∈ range H) :
    E H M y = ∑ i ∈ range M, v (P H) (R H i y) := by
  rw [← Fin.sum_univ_eq_sum_range (fun i => v (P H) (R H i y))]
  refine sum_congr rfl fun i _ => ?_
  have e (x : ℕ) (hx : x ∈ P H) : (x+2^i.val) % H = y ↔ R H i.val y = x := by
    constructor
    · intro h; rw [← h]; exact RF_id _ (mem_filter.mp hx).1
    · rintro rfl; exact FR_id i.val hy
  calc
    _ = ∑ x ∈ P H, if R H i.val y=x then (1:ℝ) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      simp only [e x hx]
    _ = _ := by simp [v]

theorem rev_en (hH : 0 < H) (M : ℕ) :
    (∑ x ∈ range H, rev H M x ^ 2) = ∑ x ∈ range H, E H M x ^ 2 := by
  simp only [sq]
  rw [revPush hH, fwdPush hH]
  simp only [rev]
  simp_rw [fun (i x : ℕ) => fwdEq M (F H i x) (Fmem hH i x)]
  rw [show (∑ i ∈ range M, ∑ x ∈ P H, ∑ j ∈ range M, v (P H) (F H j (R H i x))) =
    ∑ x ∈ P H, ∑ i ∈ range M, ∑ j ∈ range M, v (P H) (F H j (R H i x)) from sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp_rw [FR]

def diff (V : Finset ℕ) (x y : ℕ) := |v V x - v V y|

lemma diff_symm (V : Finset ℕ) (x y : ℕ) : diff V x y = diff V y x :=
  abs_sub_comm _ _

lemma diff_tri (V : Finset ℕ) (x z y : ℕ) :
    diff V x y ≤ diff V x z + diff V z y :=
  abs_sub_le _ _ _

lemma diff_sq (V : Finset ℕ) (x y : ℕ) : (diff V x y)^2 = diff V x y := by
  unfold diff v; split_ifs <;> norm_num

lemma variation (hH : 0<H) (M : ℕ) (V : Finset ℕ) :
    (∑ i ∈ range M, ∑ x ∈ range H, diff V x (F H i x)) = b H M V * H := by
  unfold b
  rw [div_mul_cancel₀ _ (by positivity : (H:ℝ)≠0)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  unfold diff v F
  by_cases hx : x ∈ V <;> by_cases hy : (x+2^i) % H ∈ V <;> norm_num [hx,hy]

lemma negvar (hH : 0<H) (M : ℕ) (V : Finset ℕ) :
    (∑ i ∈ range M, ∑ x ∈ range H, diff V x (R H i x)) = b H M V * H := by
  rw [← variation hH]
  refine sum_congr rfl fun i _ => ?_
  rw [← shift hH i (fun x => diff V x (R H i x))]
  refine sum_congr rfl fun x hx => ?_
  rw [RF_id _ hx,diff_symm]

lemma cost (H M : ℕ) (hM : 0<M) (C : ℝ) (hC : 0<C) (V : Finset ℕ)
    (w : ℕ → ℝ) (hw : (∑ x ∈ range H, w x ^ 2) ≤ C*H)
    (g : ℕ → ℕ → ℕ) (hg : (∑ i ∈ range M, ∑ x ∈ range H, diff V x (g i x)) = b H M V*H) :
    (∑ i ∈ range M, ∑ x ∈ range H, w x * diff V x (g i x)) ≤
      M * H * Real.sqrt (C * b H M V / M) := by
  have hb : 0 ≤ b H M V := by unfold b; positivity
  have h := sum_mul_sq_le_sq_mul_sq ((range M) ×ˢ (range H))
    (fun p => w p.2) (fun p => diff V p.2 (g p.1 p.2))
  simp only [sum_product, diff_sq, hg, sum_const, card_range, nsmul_eq_mul] at h
  apply le_of_sq_le_sq _ (by positivity)
  apply h.trans
  calc
    _ ≤ ((M:ℝ) * (C*H)) * (b H M V * H) := by gcongr
    _ = _ := by
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      field_simp

end LN2.Repl
end
end

section
noncomputable section
namespace LN2.Repl
open Finset
open scoped Classical

def osc (H M : ℕ) (V : Finset ℕ) (g : ℕ → ℕ → ℕ) (j : ℕ) :=
  ∑ i ∈ range M, ∑ p ∈ P H, diff V (F H j p) (g i p)

lemma osc_sum (H M : ℕ) (hH : 0<H) (hM : 0<M)
    (C : ℝ) (hC : 0<C) (hE : (∑ y ∈ range H, (E H M y)^2) ≤ C*H)
    (V : Finset ℕ) (g : ℕ → ℕ → ℕ) (w : ℕ → ℝ)
    (hw : (∑ y ∈ range H, (w y)^2) ≤ C*H)
    (hp : ∀ f : ℕ → ℝ, (∑ y ∈ range H, w y * f y) =
      ∑ i ∈ range M, ∑ x ∈ P H, f (g i x))
    (hv : (∑ i ∈ range M, ∑ x ∈ range H, diff V x (g i x)) = b H M V*H)
    (hc : ∀ i j x, F H i (g j x) = g j (F H i x)) :
    (∑ j ∈ range M, osc H M V g j) ≤ 2 * (M * H * Real.sqrt (C * b H M V / M)) := by
  let T := (M:ℝ) * H * Real.sqrt (C * b H M V / M)
  have h₁ : (∑ j ∈ range M, ∑ i ∈ range M, ∑ x ∈ P H,
      diff V (F H j x) (g i (F H j x))) ≤ T := by
    rw [sum_comm]
    have h := cost H M hM C hC V (E H M) hE g hv
    simp_rw [fun (i : ℕ) => fwdPush hH M (fun x => diff V x (g i x))] at h
    exact h
  have h₂ : (∑ j ∈ range M, ∑ i ∈ range M, ∑ x ∈ P H,
      diff V (g i x) (F H j (g i x))) ≤ T := by
    have h := cost H M hM C hC V w hw (F H) (variation hH M V)
    simp_rw [fun (j : ℕ) => hp (fun x => diff V x (F H j x))] at h
    exact h
  rw [two_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [hc, diff_symm V (g i x)]
  exact diff_tri _ _ _ _

lemma pick (H M : ℕ) (hH : 0<H) (hM : 0<M)
    (C : ℝ) (hC : 0<C) (hE : (∑ y ∈ range H, (E H M y)^2) ≤ C*H)
    (V : Finset ℕ) :
    ∃ j ∈ range M, osc H M V (F H) j + osc H M V (R H) j ≤
      4 * Real.sqrt (C * b H M V / M) * H := by
  have f := osc_sum H M hH hM C hC hE V (F H) (E H M) hE
    (fwdPush hH M) (variation hH M V) (FF H)
  have r := osc_sum H M hH hM C hC hE V (R H) (rev H M)
    ((rev_en hH M).le.trans hE) (revPush hH M) (negvar hH M V) (FR H)
  apply exists_le_of_sum_le (g := fun _ => 4 * Real.sqrt (C * b H M V / M) * H)
    (nonempty_range_iff.mpr hM.ne')
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [f,r]

def loss (H M : ℕ) (V : Finset ℕ) (g : ℕ → ℕ → ℕ) :=
  ∑ i ∈ range M, ∑ x ∈ P H, (1 - v V (g i x))

lemma diff_loss (H M : ℕ) (V : Finset ℕ) (j : ℕ) :
    |loss H M V (F H) - loss H M V (R H)| ≤
      osc H M V (F H) j + osc H M V (R H) j := by
  unfold loss osc
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun i _ => ?_
  rw [← sum_sub_distrib, ← sum_add_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum fun x _ => ?_
  rw [sub_sub_sub_cancel_left]
  change diff V (R H i x) (F H i x) ≤ _
  rw [diff_symm V (R H i x),diff_symm V (F H j x) (F H i x)]
  exact diff_tri _ _ _ _

lemma loss_avg (H M : ℕ) (hM : 0<M) (V : Finset ℕ) :
    2*loss H M V (F H) = 2*(M:ℝ)*((P H).card - avg H M 1 V) := by
  rw [avg_one]
  unfold loss row F
  simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_one]
  field_simp

def both (H M : ℕ) (g : ℕ → ℕ → ℝ) :=
  (∑ i ∈ range M, ∑ x ∈ P H, g x (F H i x)) +
  (∑ i ∈ range M, ∑ x ∈ P H, g x (R H i x))

lemma both_eq (H M : ℕ) (hH : 0<H) (g : ℕ → ℕ → ℝ) :
    both H M g = ∑ i ∈ range M, ∑ x ∈ range H,
      (v (P H) x * g x (F H i x) + v (P H) (F H i x) * g (F H i x) x) := by
  rw [both, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_add_distrib,sumP]
  congr 1
  rw [← sumP, ← shift hH i (fun x => v (P H) x * g x (R H i x))]
  refine sum_congr rfl fun x hx => ?_
  rw [RF_id _ hx]

lemma compare (H M : ℕ) (hH : 0<H) (V W : Finset ℕ) (g k : ℕ → ℕ → ℝ)
    (he : ∀ x y, diff W x y + (v (P H) x * g x y + v (P H) y * g y x) ≤
      diff V x y + (v (P H) x * k x y + v (P H) y * k y x)) :
    b H M W * H + both H M g ≤ b H M V * H + both H M k := by
  rw [← variation hH, ← variation hH, both_eq _ _ hH, both_eq _ _ hH,
    ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  exact sum_le_sum fun x _ => he x (F H i x)

lemma union_cost (H M : ℕ) (hH : 0<H) (V : Finset ℕ) :
    b H M (V ∪ P H) * H ≤ b H M V * H + (loss H M V (F H) + loss H M V (R H)) := by
  have h := compare H M hH V (V ∪ P H) (fun _ _ => 0) (fun _ y => 1 - v V y) (by
    intro x y
    unfold diff v
    by_cases hx : x ∈ P H <;> by_cases hy : y ∈ P H <;>
      by_cases ax : x ∈ V <;> by_cases ay : y ∈ V <;> norm_num [hx,hy,ax,ay])
  simpa only [both, sum_const_zero, add_zero,loss] using h

def trim (H : ℕ) (V : Finset ℕ) (j : ℕ) :=
  V.filter fun x => x ∈ P H → F H j x ∈ V

lemma trim_cost (H M : ℕ) (hH : 0<H) (V : Finset ℕ) (hPV : P H ⊆ V) (j : ℕ) :
    b H M (trim H V j) * H + (loss H M V (F H) + loss H M V (R H)) ≤
      b H M V * H + (osc H M V (F H) j + osc H M V (R H) j) := by
  refine compare H M hH V (trim H V j) (fun _ y => 1-v V y)
    (fun x y => diff V (F H j x) y) ?_
  intro x y
  by_cases hx : x ∈ P H
  · have ha := hPV hx
    by_cases hy : y ∈ P H
    · have hb := hPV hy
      have h := diff_tri V (F H j x) y (F H j y)
      rw [diff_symm V y] at h
      simpa [diff, v, trim, hx, hy, ha, hb] using h
    · by_cases hb : y ∈ V <;> simp [diff, v, trim, hx, hy, ha, hb]
      linarith
  · by_cases hy : y ∈ P H
    · have hb := hPV hy
      by_cases ha : x ∈ V <;> simp [diff, v, trim, hx, hy, ha, hb, abs_sub_comm]
      linarith
    · simp [diff, v, trim, hx, hy]

end LN2.Repl

namespace LN2
open Finset Repl

theorem replacement (H M : ℕ) (hH : 0<H) (hM : 0<M) (C : ℝ) (hC : 0<C)
    (hE : (∑ y ∈ range H, (E H M y)^2) ≤ C*H)
    (V : Finset ℕ) (hPV : P H ⊆ V) (_hV : V ⊆ range H) :
    ∃ W : Finset ℕ, W ⊆ V ∧ V \ P H ⊆ W ∧
      b H M W + 2*(M:ℝ)*((P H).card - avg H M 1 V)/H ≤
        b H M V + 8 * Real.sqrt (C * b H M V / M) := by
  obtain ⟨j, _, hj⟩ := pick H M hH hM C hC hE V
  refine ⟨trim H V j,filter_subset _ _,?_,?_⟩
  · intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨a,fun hp => (b hp).elim⟩
  have ha := (abs_le.mp (diff_loss H M V j)).2
  have ht := trim_cost H M hH V hPV j
  have hp : 0 < (H:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,div_mul_cancel₀ _ hp.ne',← loss_avg H M hM V,add_mul]
  linarith only [ha,hj,ht]

theorem upper_union (H M : ℕ) (hH : 0<H) (hM : 0<M) (C : ℝ) (hC : 0<C)
    (hE : (∑ y ∈ range H, (E H M y)^2) ≤ C*H)
    (V : Finset ℕ) (_hV : V ⊆ range H) :
    b H M (V ∪ P H) ≤ b H M V + 2*(M:ℝ)*((P H).card - avg H M 1 V)/H +
      4 * Real.sqrt (C * b H M V / M) := by
  obtain ⟨j, _, hj⟩ := pick H M hH hM C hC hE V
  have ha := (abs_le.mp (diff_loss H M V j)).1
  have ht := union_cost H M hH V
  have hp : 0 < (H:ℝ) := by positivity
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,add_mul,div_mul_cancel₀ _ hp.ne',← loss_avg H M hM V]
  linarith only [ha,hj,ht]

end LN2
end
end

section
noncomputable section
namespace LN2
open Finset Repl

lemma Repl.period_sum (H k : ℕ) (f : ℕ → ℝ) :
    (∑ x ∈ range (k*H), f (x % H)) = k * ∑ x ∈ range H, f x := by
  have hh : (∑ x ∈ range H, f (x % H)) = ∑ x ∈ range H, f x :=
    sum_congr rfl fun x hx => congrArg f (Nat.mod_eq_of_lt (mem_range.mp hx))
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul,sum_range_add,ih]
    have hmod (x : ℕ) : (k*H+x) % H = x % H := by
      rw [← Nat.mod_add_mod, Nat.mod_eq_zero_of_dvd (dvd_mul_left H k),zero_add]
    simp only [hmod, hh, Nat.cast_succ, add_mul, one_mul]

theorem periodic (m M : ℕ) (_hm : 1 ≤ m) (hM : m ≤ M) (U : Finset ℕ)
    (hU : U ⊆ range (2^m)) :
    ∃ V : Finset ℕ, V ⊆ range (2^M) ∧
      (V.card:ℝ)/(2:ℝ)^M = (U.card:ℝ)/(2:ℝ)^m ∧ b (2^M) M V = b (2^m) m U := by
  let H := (2:ℕ)^m
  let k := (2:ℕ)^(M-m)
  have hH : 0 < H := by positivity
  have hk : 0 < k := by positivity
  have h : (2:ℕ)^M = k*H := by
    unfold k H
    rw [← pow_add,Nat.sub_add_cancel hM]
  let V := (range (k*H)).filter fun x => x % H ∈ U
  have hv (x : ℕ) (hx : x ∈ range (k*H)) : v V x = v U (x % H) := by
    simp [v,V,hx]
  rw [h]
  refine ⟨V,filter_subset _ _,?_,?_⟩
  · have hu : (range H).filter (fun x => x ∈ U) = U := by
      ext x; exact mem_filter.trans (and_iff_right_of_imp (fun hx => hU hx))
    have hc : (V.card:ℝ) = k * (U.card:ℝ) := by
      have hsum := period_sum H k (v U)
      simpa only [v, sum_boole, hu,V] using hsum
    have h' : (2:ℝ)^M = k * (H:ℝ) := by exact_mod_cast h
    have h'' : (2:ℝ)^m = (H:ℝ) := by simp [H]
    rw [hc,h',h'']
    field_simp
  · have hkH : 0 < k*H := by positivity
    have hrow (i : ℕ) :
        (∑ x ∈ range (k*H), diff V x (F (k*H) i x)) =
          k * ∑ x ∈ range H, diff U x (F H i x) := by
      rw [← period_sum H k (fun x => diff U x (F H i x))]
      refine sum_congr rfl fun x hx => ?_
      rw [diff, diff, hv x hx, hv _ (Fmem hkH i x)]
      unfold F
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_left H k), Nat.mod_add_mod]
    have htail : (∑ i ∈ range m, ∑ x ∈ range H, diff U x (F H i x)) =
        ∑ i ∈ range M, ∑ x ∈ range H, diff U x (F H i x) := by
      refine sum_subset (range_mono hM) ?_
      intro i _ hi
      have hd : H ∣ 2^i := pow_dvd_pow 2 (not_lt.mp (mt mem_range.mpr hi))
      refine sum_eq_zero fun x hx => ?_
      have he : F H i x = x := by
        unfold F
        rw [← Nat.add_mod_mod x (2^i) H, Nat.mod_eq_zero_of_dvd hd,add_zero,
          Nat.mod_eq_of_lt (mem_range.mp hx)]
      simp [diff, he]
    apply mul_right_cancel₀ (show ((k*H:ℕ):ℝ)≠0 by positivity)
    rw [← variation hkH]
    simp_rw [hrow]
    rw [← mul_sum, ← htail, variation hH,Nat.cast_mul]
    change (k:ℝ) * (b H m U * H) = b H m U * (k * (H:ℝ))
    ring

end LN2
end
end

section
noncomputable section
namespace LN1
open Finset Filter Topology LN2
open scoped Classical

def c : ℝ := 4 / Real.log 2

def frac (M : ℕ) (V : Finset ℕ) : ℝ := V.card/(2:ℝ)^M

def obj (M : ℕ) (V : Finset ℕ) : ℝ := b (2^M) M V + c*(1 - frac M V)

def levels : Set ℝ := {z | ∃ m : ℕ, 1 ≤ m ∧ ∃ V : Finset ℕ, V ⊆ range (2^m) ∧
  3*V.card ≤ 2^m ∧ z = obj m V}

def ok (M : ℕ) (V : Finset ℕ) : Prop :=
  P (2^M) ⊆ V ∧ V ⊆ range (2^M) ∧ 3*V.card ≤ 2^M

def pen (M : ℕ) (V : Finset ℕ) : ℝ :=
  2*(M:ℝ)*((P (2^M)).card - avg (2^M) M 1 V)/(2:ℝ)^M

theorem cp : 0 < c := div_pos (by norm_num) (Real.log_pos (by norm_num))

theorem frac_ge (M : ℕ) (V : Finset ℕ) : 0 ≤ frac M V := by unfold frac; positivity

theorem frac_le (M : ℕ) (V : Finset ℕ) (hv : V ⊆ range (2^M)) : frac M V ≤ 1 := by
  rw [frac, div_le_iff₀ (by positivity),one_mul]
  exact_mod_cast (card_le_card hv).trans (card_range _).le

theorem b_ge (M : ℕ) (V : Finset ℕ) : 0 ≤ b (2^M) M V := by
  unfold b
  positivity

theorem levels_nn : BddBelow levels := by
  refine ⟨0,?_⟩
  rintro _ ⟨m,_,V,hv,_,rfl⟩
  exact add_nonneg (b_ge _ _) (mul_nonneg cp.le (sub_nonneg.mpr (frac_le _ _ hv)))

theorem sparse (growth : Growth) (smooth : Smooth) :
    Tendsto (fun M => frac M (P (2^M))) atTop (𝓝 0) := by
  refine ((density growth smooth).div_atTop tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with M hM
  unfold frac
  field_simp

theorem avg_ratio (ht : Test) (R ε : ℝ) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, 0 < (P (2^M)).card ∧
      ∀ V : Finset ℕ, V ⊆ range (2^M) → b (2^M) M V ≤ R →
        |avg (2^M) M 1 V / (P (2^M)).card - frac M V| < ε := by
  obtain ⟨η,hη,h⟩ := ht ε he
  filter_upwards [h, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (R / η))] with M hm hM
  refine ⟨hm.1,fun V hv hb => ?_⟩
  have hr : R ≤ η*M := by rw [mul_comm]; exact (div_le_iff₀ hη).mp hM
  have hh := hm.2 V hv (hb.trans hr)
  rw [avg_hit, div_div, mul_comm (M:ℝ), frac]
  push_cast at hh
  exact hh

private theorem fee_ineq (t a f ε : ℝ) (hf : 0 ≤ f) (hf' : f ≤ 1)
    (ht : |t-c| < min 1 (ε/2)) (ha : |a - f| < ε/(2*(c+1))) (ht' : 0 ≤ t) :
    |t*(1-a)-c*(1-f)| < ε := by
  have h₁ := lt_of_lt_of_le ht (min_le_left _ _)
  have h₂ := lt_of_lt_of_le ht (min_le_right _ _)
  have h₃ : t ≤ c+1 := by linarith only [(abs_lt.mp h₁).2]
  have h₄ := (lt_div_iff₀ (by linarith only [cp] : 0 < 2*(c+1))).mp ha
  rw [show t*(1-a)-c*(1-f) = (t-c)*(1-f)-t*(a-f) by ring]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul,abs_mul,abs_of_nonneg ht',abs_of_nonneg (sub_nonneg.mpr hf')]
  nlinarith only [h₂,h₄,mul_nonneg (abs_nonneg (t-c)) hf,
    mul_le_mul_of_nonneg_right h₃ (abs_nonneg (a-f))]

theorem penalty (growth : Growth) (smooth : Smooth) (R ε : ℝ) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ V : Finset ℕ, V ⊆ range (2^M) → b (2^M) M V ≤ R →
      |pen M V - c*(1-frac M V)| < ε := by
  have ht : Tendsto (fun M : ℕ => 2 * (((P (2^M)).card:ℝ)*M/(2:ℝ)^M)) atTop (𝓝 c) := by
    rw [show c = 2 * (2/Real.log 2) by unfold c; ring]
    exact (density growth smooth).const_mul (2:ℝ)
  have hp := cp
  filter_upwards [avg_ratio (test growth smooth) R (ε/(2*(c+1))) (by positivity),
    (Metric.tendsto_nhds.mp ht) (min 1 (ε/2)) (by positivity)] with M ha hm V hv hb
  rw [Real.dist_eq] at hm
  have hP := ha.1
  have h := fee_ineq _ _ _ ε (frac_ge _ _) (frac_le _ _ hv) hm (ha.2 V hv hb)
    (by positivity)
  rw [show pen M V = 2 * (((P (2^M)).card:ℝ)*M/(2:ℝ)^M) *
      (1 - avg (2^M) M 1 V / (P (2^M)).card) by unfold pen; field_simp]
  exact h

theorem sqrt_small (C R ε : ℝ) (hC : 0 < C) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ V : Finset ℕ, b (2^M) M V ≤ R →
      8 * Real.sqrt (C * b (2^M) M V / M) < ε := by
  have h := ((tendsto_const_nhds (x := C*R)).div_atTop
    (tendsto_natCast_atTop_atTop (R := ℝ))).sqrt.const_mul (8:ℝ)
  rw [Real.sqrt_zero,mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds he)] with M hM V hV
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hV hC.le) (Nat.cast_nonneg _)))
    (by norm_num)) hM

end LN1
end
end

section
noncomputable section
namespace LN1
open Finset Filter Topology LN2
open scoped Classical

private theorem frac_union (M : ℕ) (U V : Finset ℕ) :
    frac M (U ∪ V) ≤ frac M U + frac M V := by
  unfold frac
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_union_le U V) (by positivity)

private theorem frac_strict (M : ℕ) (V : Finset ℕ) (hv : 3*V.card ≤ 2^M) :
    frac M V < 1/3 := by
  have h : 3*V.card < 2^M := by
    apply lt_of_le_of_ne hv
    intro h
    have h3 : 3 ∣ 2^M := ⟨V.card,h.symm⟩
    have := Nat.prime_three.dvd_of_dvd_pow h3
    norm_num at this
  rw [frac,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm]
  exact_mod_cast h

private theorem cap (M : ℕ) (V : Finset ℕ) (hv : frac M V < 1/3) :
    3*V.card ≤ 2^M := by
  rw [frac,div_lt_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm] at hv
  exact_mod_cast hv.le

private theorem frac_trim (M : ℕ) (V W : Finset ℕ) (hs : V \ P (2^M) ⊆ W) :
    frac M V ≤ frac M W + frac M (P (2^M)) := by
  have hin : V ⊆ W ∪ P (2^M) := by
    intro x hx
    by_cases h : x ∈ P (2^M)
    · exact mem_union_right _ h
    · exact mem_union_left _ (hs (mem_sdiff.mpr ⟨hx,h⟩))
  apply le_trans _ (frac_union M _ _)
  exact div_le_div_of_nonneg_right (by exact_mod_cast card_le_card hin) (by positivity)

private theorem energy :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ M : ℕ in atTop,
      (∑ y ∈ range (2^M), (E (2^M) M y)^2) ≤ C*((2^M:ℕ):ℝ) := by
  obtain ⟨C,hC,h⟩ := one_energy
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with M hm
  push_cast
  exact hm M le_rfl

private theorem upper (growth : Growth) (smooth : Smooth) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∃ V, ok M V ∧ b (2^M) M V < sInf levels + ε := by
  have hn : levels.Nonempty := ⟨obj 1 ∅,1,le_rfl,∅,empty_subset _,by simp,rfl⟩
  obtain ⟨z,⟨m,hm,U,hu,hu',rfl⟩,hz⟩ := exists_lt_of_csInf_lt hn
    (show sInf levels < sInf levels + ε/3 by linarith only [he])
  have hspace := sub_pos.mpr (frac_strict m U hu')
  obtain ⟨C,hC,hE⟩ := energy
  let R := b (2^m) m U
  have hδ : 0 < ε/3 := by positivity
  filter_upwards [eventually_ge_atTop m,hE,(sparse growth smooth).eventually (gt_mem_nhds hspace),
    penalty growth smooth R (ε/3) hδ, sqrt_small C R (ε/3) hC hδ]
    with M hM hE' hp ht hs
  obtain ⟨V,hv,hf,hb⟩ := periodic m M hm hM U hu
  change frac M V = frac m U at hf
  have hM' : 0 < M := hm.trans hM
  have hb' : b (2^M) M V ≤ R := hb.le
  refine ⟨V ∪ P (2^M),⟨subset_union_right,union_subset hv (filter_subset _ _),
    cap _ _ ((frac_union _ _ _).trans_lt ?_)⟩,?_⟩
  · change frac M (P (2^M)) < 1/3 - frac m U at hp
    linarith only [hf,hp]
  have h₁ := upper_union (2^M) M (by positivity) hM' C hC hE' V hv
  push_cast at h₁
  change b (2^M) M (V ∪ P (2^M)) ≤ b (2^M) M V + pen M V +
    4 * Real.sqrt (C * b (2^M) M V / M) at h₁
  have h₂ := (abs_lt.mp (ht V hv hb')).2
  rw [hf] at h₂
  unfold obj at hz
  linarith only [hz,h₁,h₂,hs V hb',hb,he]

private theorem lower (growth : Growth) (smooth : Smooth) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop, ∀ V, ok M V → sInf levels - ε < b (2^M) M V := by
  obtain ⟨C,hC,hE⟩ := energy
  let R := sInf levels
  have hδ : 0 < ε/3 := by positivity
  have hsparse := (sparse growth smooth).const_mul c
  rw [mul_zero] at hsparse
  filter_upwards [eventually_gt_atTop 0,hE,hsparse.eventually (gt_mem_nhds hδ),
    penalty growth smooth R (ε/3) hδ, sqrt_small C R (ε/3) hC hδ]
    with M hM hE' hp ht hs V hv
  by_cases hb : b (2^M) M V ≤ R
  · obtain ⟨W,hW,hW',hw⟩ := replacement (2^M) M (by positivity) hM C hC hE' V hv.1 hv.2.1
    push_cast at hw
    change b (2^M) M W + pen M V ≤ b (2^M) M V + 8 * Real.sqrt (C * b (2^M) M V / M) at hw
    have hA : sInf levels ≤ obj M W := by
      apply csInf_le levels_nn
      exact ⟨M,hM,W,hW.trans hv.2.1,(Nat.mul_le_mul_left 3 (card_le_card hW)).trans hv.2.2,rfl⟩
    have h₁ := (abs_lt.mp (ht V hv.2.1 hb)).1
    have h₂ := mul_le_mul_of_nonneg_left (frac_trim M V W hW') cp.le
    unfold obj at hA
    linarith only [h₁,h₂,hA,hw,hs V hb,hp]
  · exact (sub_lt_self _ he).trans (not_le.mp hb)

theorem variational (growth : Growth) (smooth : Smooth) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ M : ℕ in atTop,
      (∃ V, ok M V ∧ b (2^M) M V < sInf levels + ε) ∧
        ∀ V, ok M V → sInf levels - ε < b (2^M) M V :=
  (upper growth smooth ε he).and (lower growth smooth ε he)

end LN1
end
end

theorem Conjectures.TriangleLogSaving.Ln1 : (
open scoped Classical in
let b := fun (m : ℕ) (V : Finset ℕ) =>
 let h : ℕ := 2^m
 (∑ i ∈ Finset.range m, (((Finset.range h).filter fun x =>
   decide (x ∈ V) != decide ((x+2^i) % h ∈ V)).card:ℝ))/h
let A := sInf {z : ℝ | ∃ m : ℕ, 1 ≤ m ∧ ∃ V : Finset ℕ, V ⊆ Finset.range (2^m) ∧
 3*V.card ≤ 2^m ∧ z = b m V + 4/Real.log 2*(1-(V.card:ℝ)/2^m)}
∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let N := 4*H
let G := Finset.range H
let n := fun x : ℕ => N/2+2*x+1
let P := G.filter fun x => (n x).Prime
let ok := fun V : Finset ℕ => P ⊆ V ∧ V ⊆ G ∧ 3*V.card ≤ H
(∃ V, ok V ∧ b M V < A+ε) ∧ ∀ V, ok V → A-ε < b M V
) := by
  intro b A ε he
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (LN1.variational LN2.growth_input LN2.smooth_input ε he)
  refine ⟨max 1 N,le_max_left _ _,?_⟩
  intro M hM
  dsimp only
  have hq : 4 * (2:ℕ)^M / 2 = 2 * 2^M := by omega
  rw [hq]
  exact hN M ((le_max_right _ _).trans hM)
