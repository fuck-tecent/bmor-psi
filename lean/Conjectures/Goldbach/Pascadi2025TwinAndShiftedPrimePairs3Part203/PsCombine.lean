import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsToll
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsStartTotal
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsDistAux
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLeaf
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsPosition
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsPeel
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCert
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsClose
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsChoices
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsSwMod
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount

section PsRateScope

/-! A uniform bound for one recursive step, with separate errors for the
ideal grid, the table cost and the child estimates. -/
noncomputable section
namespace PS.DP
open Finset Filter WangSieve WuChen.Mesh

variable {t : Table} {ε : ℝ}

def cf (t : Table) (o : Bool) (R s ε : ℝ) (n i : ℕ) :=
  ideal (!o) (R-top (ix n) i) (bot (ix n) i) +
    4/(R-top (ix n) i)*(expense t o (s/R) (R/top (ix n) i)/100000000) + ε

private theorem cf_entry {R : ℝ} (hr : 0 < R) (v w x E e : ℝ) :
    (1:ℝ) * w * (v + 4/(R-x)*(E/100000000) + e) =
      w*v + 4/R*((w*(R/(R-x))*E)/100000000) + w*e := by
  calc
    _ = w*v + (4/R*R)*(w/(R-x)*(E/100000000)) + w*e := by
      rw [div_mul_cancel₀ _ hr.ne']
      ring
    _ = _ := by ring

private theorem cf_sum (t : Table) (o : Bool) {R : ℝ} (hr : 0 < R)
    (s e : ℝ) (n : ℕ) (S : Finset ℕ) :
    (∑ i ∈ S, (1:ℝ) * wt (ix n) i * cf t o R s e n i) =
      (∑ i ∈ S, wt (ix n) i * ideal (!o) (R-top (ix n) i) (bot (ix n) i)) +
      4/R*((∑ i ∈ S, toll n t o R (s/R) i)/100000000) +
      (∑ i ∈ S, wt (ix n) i)*e := by
  rw [sum_div,mul_sum,sum_mul,← sum_add_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  exact cf_entry hr _ _ _ _ _

private theorem scaled_toll {R X Y : ℝ} (hr : h ≤ R) (he : 0 < ε)
    (ht : X ≤ Y + ε*h/100) :
    4/R*(X/100000000) ≤ 4/R*(Y/100000000) + ε/3 := by
  have hh : 0 < h := by norm_num [h]
  have hR := hh.trans_le hr
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht
    (by norm_num : (0:ℝ) ≤ 100000000)) (by positivity : 0 ≤ 4/R)).trans ?_
  rw [add_div,mul_add]
  refine add_le_add le_rfl ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ hR]
  linarith only [mul_le_mul_of_nonneg_left hr he.le,mul_pos he hh]

theorem rate (ht : Checked t) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {xs : List ℕ} {o : Bool} {R s z : ℝ},
      Node n xs o R s z → (o = true → 3*h ≤ R) →
      ideal o R h + (∑ i ∈ cells (ix n) h (cap o R z),
        (1:ℝ) * wt (ix n) i * cf t o R s (ε/100000) n i) ≤ value t o R s z + ε := by
  have hh : 0 < h := by norm_num [h]
  have hthird : 0 < ε/3 := by positivity
  filter_upwards [PS.plus_step_grid hthird, PS.minus_step_grid hthird,
    toll_sum ht (by positivity : 0 < ε*h/100)] with n hp hm htoll xs o R s z p h3
  have hz := p.toPath.low
  have hz₁ := p.toPath.high.trans (by norm_num [b] : b ≤ 1)
  have hR : R ≤ 1 := by
    have hu := p.size
    split at hu <;> linarith only [hu,hz,hh,show D ≤ 1 by norm_num [D]]
  have h2 : o = false → 2*z ≤ R := fun ho => (p.valid ho).1
  have hgrid :
      ideal o R h + (∑ i ∈ cells (ix n) h (cap o R z),
        wt (ix n) i * ideal (!o) (R-top (ix n) i) (bot (ix n) i)) - ideal o R z ≤ ε/3 := by
    cases o
    · exact (abs_le.mp (hm R z (h2 rfl) hR hz hz₁)).2
    · exact (abs_le.mp (hp R z (h3 rfl) hR hz hz₁)).2
  have hcap : h ≤ cap o R z ∧ cap o R z ≤ 1 := by
    unfold cap
    split
    · rename_i ho
      exact ⟨le_min hz (by linarith only [h3 ho]),(min_le_left _ _).trans hz₁⟩
    · exact ⟨hz,hz₁⟩
  have hmass := PS.grid_weight_cap (PS.edge_h n) le_rfl hcap.1 hcap.2
  have hcost := scaled_toll p.room he (htoll o R s z p.room hR hz h3 h2)
  have herr := mul_le_mul_of_nonneg_right hmass (by positivity : 0 ≤ ε/100000)
  rw [show 1/h = (20000:ℝ) by norm_num [h]] at herr
  rw [cf_sum t o (hh.trans_le p.room),value]
  linarith only [hgrid,hcost,herr,he]

end PS.DP
end

end PsRateScope

section PsEndScope

namespace PS.DP
open Finset Filter WangSieve WuChen.Mesh

variable {k n : ℕ} {xs : List ℕ} {R s z u d : ℝ}

theorem end_pay (hsh : PS.ShiftDistribution) (hk : 1 ≤ k)
    (p : Path n xs z) (o : Bool) (hu : 1/100000 ≤ u) (hu' : u ≤ 9/100)
    (huz : u ≤ z) (hd : 2*u ≤ d) (hm : (xs.map (top (ix n))).sum + d ≤ D)
    (ha : ∀ t : Bool, Allows (ix n) xs d u t) :
    Pay k n xs (val k n xs o u) (ideal o d u) 0 := by
  have hx : ∀ i ∈ xs, u ≤ bot (ix n) i := fun i hi => huz.trans (p.order i hi)
  have ht : ∀ i ∈ xs, top (ix n) i ≤ 1 :=
    fun i hi => (p.bound i hi).trans (by norm_num [a])
  have hn : 0 ≤ (xs.map (top (ix n))).sum := by
    refine List.sum_nonneg fun x hmem => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hmem
    exact top_nonneg _ _
  have hd' : d ≤ 625/1000 :=
    (le_add_of_nonneg_left hn).trans (hm.trans (by norm_num [D]))
  have hu₀ : 0 < u := lt_of_lt_of_le (by norm_num) hu
  have hu₁ : u ≤ 152/1000 := hu'.trans (by norm_num)
  obtain ⟨hupper,hlower⟩ :=
    dist_of_distribution hsh k hk hu₀ hu' hd p.nodup hx hm ha
  intro δ hδ
  cases o
  · simpa only [val, ideal, wtList, Bool.false_eq_true, ite_false, zero_mul, add_zero] using
      weighted_lower k hk hu hu₁ hd hd' p.nodup hx ht hlower δ hδ
  · simpa only [val, ideal, wtList, ite_true, zero_mul, add_zero] using
      weighted_upper k hk hu hu₁ hd hd' p.nodup hx ht hupper δ hδ

theorem base_pay (hsh : PS.ShiftDistribution) (hk : 1 ≤ k)
    (p : Path n xs z) (hp : Position (ix n) xs R s) (o : Bool) (hd : 2*h ≤ R) :
    Pay k n xs (val k n xs o h) (ideal o R h) 0 :=
  end_pay hsh hk p o (by norm_num [h]) (by norm_num [h]) p.low hd
    hp.total.le (hp.ordinary le_rfl)

theorem short_pay (hsh : PS.ShiftDistribution) (hk : 1 ≤ k)
    (p : Node n xs true R s z) (hd : R ≤ 3*h) :
    Pay k n xs (val k n xs true z) (ideal true R z) 0 := by
  have hu : R/3 ≤ h := (div_le_iff₀ (by norm_num : (0:ℝ) < 3)).mpr (by linarith only [hd])
  have huz := hu.trans p.low
  have hl : 1/100000 ≤ R/3 := by
    have hR := p.room
    unfold h at hR
    linarith only [hR]
  have he := end_pay hsh hk p.toPath true hl (hu.trans (by norm_num [h])) huz
    (by linarith only [hl] : 2*(R/3) ≤ R) p.pos.total.le (p.pos.ordinary hu)
  have hi : ideal true R z = ideal true R (R/3) := by
    simp only [ideal, ite_true]
    rw [WuChen.Ideal.plus_small (by linarith only [huz] : R ≤ 3*z), WuChen.Ideal.plus_third]
  rw [hi]
  intro δ hδ
  filter_upwards [he δ hδ, eventually_ge_atTop (1 : ℕ)] with N heN hN hsp
  exact (val_anti k n xs hN huz).trans (heN hsp)

end PS.DP

end PsEndScope

section PsInitialScope

noncomputable section
namespace PS.DP
open Finset Filter WangSieve WuChen.Mesh

variable {t : Table} {k n i : ℕ} {C ε : ℝ}

def inter (t : Table) (ε : ℝ) (n i : ℕ) :=
  ideal false (D-top (ix n) i) h +
    ∑ j ∈ cells (ix n) h (nextZ n i), wt (ix n) j *
      (ideal true (D-top (ix n) i-top (ix n) j) (bot (ix n) j) +
        price t (top (ix n) i) (top (ix n) j) + ε)

def initial (t : Table) (ε : ℝ) (n : ℕ) :=
  ideal true D h + ∑ i ∈ cells (ix n) h a,
    rho (top (ix n) i) * wt (ix n) i * inter t ε n i

private theorem inter_pay (ht : Checked t) (hsh : PS.ShiftDistribution) (hk : 1 ≤ k)
    (hc : 0 ≤ C) (hr : Rec t k n D ε C) (hi : i ∈ cells (ix n) h a) :
    Pay k n [i] (val k n [i] false (nextZ n i)) (inter t ε n i) (1+20000*C) := by
  have p := path_one hi
  have hd : 2*h ≤ D-top (ix n) i := by
    linarith only [(mem_cells.mp hi).2.2.2, show 2*h+a ≤ D by norm_num [h,a,D]]
  have hg := base_pay hsh hk p (one_pos hi) false hd
  let J := fun j => val k n [i,j] true (bot (ix n) j)
  let g := fun j => ideal true (D-top (ix n) i-top (ix n) j) (bot (ix n) j) +
    price t (top (ix n) i) (top (ix n) j) + ε
  have hj : ∀ j ∈ cells (ix n) h (nextZ n i), Pay k n ([i] ++ [j]) (J j) (g j) C := by
    intro j hj
    obtain ⟨s,hn,hv⟩ := two_node ht hi hj
    have hD : D-top (ix n) i-top (ix n) j ≤ D :=
      (sub_le_self _ (top_nonneg _ _)).trans (sub_le_self _ (top_nonneg _ _))
    exact (hr _ _ _ _ _ hn hD).mono hn.toPath.wt_nn (add_le_add hv le_rfl) le_rfl
  have peel (N : ℕ) (hN : 1 ≤ N) :
      val k n [i] false (nextZ n i) N ≤ val k n [i] false h N +
        (∑ j ∈ cells (ix n) h (nextZ n i), (1:ℝ) * J j N) + charge k n [i] N := by
    simpa only [one_mul, J, Bool.not_false, List.singleton_append] using val_peel k p false le_rfl (fun _ => rfl) hN
  simpa only [inter, one_mul, g] using
    Pay.branch (f := fun _ => 1) hk (p.high.trans (by norm_num [b,a])) hc peel
      (fun _ _ => ⟨zero_le_one, le_rfl⟩) hg hj

theorem initial_pay (ht : Checked t) (hsh : PS.ShiftDistribution) (hk : 1 ≤ k)
    (hc : 0 ≤ C) (hr : Rec t k n D ε C) :
    Pay k n [] (signed k) (initial t ε n) (1+20000*(1+20000*C)) := by
  refine Pay.branch (F := signed k) (G := val k n [] true h)
    (J := fun i => val k n [i] false (nextZ n i)) (f := fun i => rho (top (ix n) i))
    (g := inter t ε n) (v := ideal true D h) (u := a)
    hk le_rfl (by positivity) (fun _ hN => initial_peel k n hN) ?_ ?_ ?_
  · intro i _
    unfold rho
    split <;> norm_num
  · exact base_pay hsh hk (path_zero n) (Position.empty (ix n)) true (by norm_num [h,D])
  · exact fun _ hi => inter_pay ht hsh hk hc hr hi

end PS.DP
end

end PsInitialScope

section PsLockedScope

/- The locked branch keeps s/2 in reserve. Its new budget d permits the
terminal sieve at d/3, below the lower endpoint of the chosen cell. -/

namespace PS.DP
open Finset Filter WangSieve WuChen.Mesh

variable {k n i : ℕ} {xs : List ℕ} {R s z : ℝ}

private theorem lock_price {x y d E : ℝ} (hr : 0 < R) (hx : 0 < x)
    (hd : d = R-x-s/2) (hd₀ : 0 < d) (hs : 0 ≤ s) (hy : R-x ≤ 3*y)
    (hE : 100000000 * ((s/R)*(R/x) / ((2-s/R)*(R/x)-2)) ≤ E) :
    ideal true d (d/3) ≤ ideal true (R-x) y + 4/(R-x)*(E/100000000) := by
  have hcost : s/(2*d) ≤ E/100000000 := by
    have eq₁ : (s/R)*(R/x) = s/x := by field_simp
    have eq₂ : (2-s/R)*(R/x)-2 = 2*d/x := by rw [hd]; field_simp; ring
    rw [eq₁, eq₂, div_div_div_cancel_right₀ hx.ne', mul_comm] at hE
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 100000000)).mpr hE
  have hrx : 0 < R-x := by linarith
  change WuChen.Ideal.plus d (d/3) ≤ WuChen.Ideal.plus (R-x) y + _
  rw [WuChen.Ideal.plus_small (by linarith : d ≤ 3*(d/3)), WuChen.Ideal.plus_small hy]
  calc
    4/d = 4/(R-x) + 4/(R-x)*(s/(2*d)) := by
      field_simp
      rw [hd]
      ring
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcost (by positivity))

theorem lock_pay (hsh : PS.ShiftDistribution) (hk : 1 ≤ k)
    (p : Node n xs false R s z) (hi : i ∈ cells (ix n) h z)
    (hstep : step (ix n) ≤ h/3)
    (hv : R/top (ix n) i < 3) (hw : 4 ≤ (2-s/R)*(R/top (ix n) i))
    {E : ℝ} (hE : 100000000 * ((s/R)*(R/top (ix n) i) /
      ((2-s/R)*(R/top (ix n) i)-2)) ≤ E) :
    Pay k n (xs ++ [i]) (val k n (xs ++ [i]) true (bot (ix n) i))
      (ideal true (R-top (ix n) i) (bot (ix n) i) + 4/(R-top (ix n) i)*(E/100000000)) 0 := by
  let x := top (ix n) i
  let y := bot (ix n) i
  let d := R-x-s/2
  have child := p.toPath.snoc hi
  have h₀ : 0 < h := by norm_num [h]
  have hr := h₀.trans_le p.room
  have hlow : h ≤ x := child.low.trans (bot_lt _ _).le
  have hx : 0 < x := h₀.trans_le hlow
  have hxz : x ≤ z := (mem_cells.mp hi).2.2.2
  have hsize : R+3*z ≤ D := p.size
  have hw' : 4*x ≤ 2*R-s := by
    have e : (2-s/R)*(R/x) = (2*R-s)/x := by field_simp
    exact (le_div_iff₀ hx).mp (hw.trans_eq e)
  have hfit : x ≤ d := by unfold d; linarith only [hw']
  have hd₀ : 0 < d := hx.trans_le hfit
  have hv' : R < 3*x := (div_lt_iff₀ hx).mp hv
  have hy : R-x ≤ 3*y := by
    change R-x ≤ 3*(x-step (ix n))
    linarith only [hv', hstep, hlow]
  have hu : 1/100000 ≤ d/3 := by
    linarith only [hfit, hlow, show 3/100000 ≤ h by norm_num [h]]
  have hu' : d/3 ≤ 9/100 := by
    unfold d
    linarith only [hv', hsize, hxz, p.pos.sp, show D ≤ 27/40 by norm_num [D]]
  have huy : d/3 ≤ y := by unfold d; linarith only [hy, p.pos.sp]
  have hm : ((xs ++ [i]).map (top (ix n))).sum + d ≤ D := by
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    change (xs.map (top (ix n))).sum + x + d ≤ D
    unfold d
    linarith only [p.pos.total, p.pos.sp]
  have ht := end_pay hsh hk child true hu hu' huy (by linarith only [hd₀] : 2*(d/3) ≤ d)
    hm (fun t => p.pos.lock rfl hfit t)
  have hc : Pay k n (xs ++ [i]) (val k n (xs ++ [i]) true y) (ideal true d (d/3)) 0 := by
    intro δ hδ
    filter_upwards [ht δ hδ, eventually_ge_atTop 1] with N hN hN₁ hS
    exact (val_anti k n (xs ++ [i]) hN₁ huy).trans (hN hS)
  exact Pay.mono hc child.wt_nn (lock_price hr hx rfl hd₀ p.pos.sp hy hE) le_rfl

end PS.DP

end PsLockedScope

section PsPayMainScope

/- Pass to a fixed fine mesh first. After the mesh is fixed, the finitely
   many distribution errors tend to zero as the size of the interval grows.
   The same close-pair bound controls all branches of the recursion. -/
namespace PS.DP
open Filter WangSieve

theorem signed_bound (hsh : ShiftDistribution)
    (it : ∀ {t : Table} {k : ℕ} {ε : ℝ}, Checked t → ShiftDistribution →
      1 ≤ k → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Rec t k n D ε C)
    (ini : ∀ {t : Table}, Checked t → ∀ᶠ n : ℕ in atTop, initial t (1/10^13) n ≤ 6.2935)
    (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, Special k N → signed k N ≤ 6.294 * base N := by
  obtain ⟨t, ht⟩ := has_table
  obtain ⟨C,hC,hiter⟩ := it ht hsh hk (by norm_num : (0:ℝ) < 1/10^13)
  let K := 1 + 20000*(1+20000*C)
  have hK : 0 < K := by unfold K; positivity
  have hclose := close_small k hk (show (0:ℝ) < 0.0002/K by positivity)
  obtain ⟨n,hn,hr,hp⟩ := (hiter.and ((ini ht).and hclose)).exists
  have hcost := initial_pay ht hsh hk hC hn (0.0002:ℝ) (by norm_num)
  filter_upwards [hcost, hp, eventually_gt_atTop (1:ℕ)] with N hc hp' hN hsp
  have hb := (base_pos universal_half hN).le
  have hi := hc hsp
  rw [charge_nil, show wtList n [] = 1 by simp [wtList], mul_one] at hi
  refine hi.trans ((add_le_add (mul_le_mul_of_nonneg_right
    (add_le_add hr le_rfl) hb) (mul_le_mul_of_nonneg_left (hp' hsp) hK.le)).trans ?_)
  rw [← mul_assoc K, mul_div_cancel₀ _ hK.ne']
  linarith only [hb]

end PS.DP

end PsPayMainScope

section PsStartRateScope

/- SPDX-License-Identifier: Apache-2.0
   Collect the two initial split costs and the mesh error. -/
noncomputable section
namespace PS.DP
open Finset Filter WuChen.Mesh
variable {t : Table}

private theorem first_error (n : ℕ) :
    (∑ i ∈ cells (ix n) h a, ∑ j ∈ cells (ix n) h (nextZ n i),
      rho (top (ix n) i) * (wt (ix n) i * wt (ix n) j) * (1/10^13:ℝ)) ≤
      (1/h)*(1/h)*(1/10^13:ℝ) := by
  have hh : 0 < h := by norm_num [h]
  have hm := grid_weight_cap (PS.edge_h n) le_rfl
    (by norm_num [h,a] : h ≤ a) (by norm_num [a])
  calc
    _ ≤ ∑ i ∈ cells (ix n) h a, wt (ix n) i * (1/h) * (1/10^13:ℝ) := by
      refine sum_le_sum fun i hi => ?_
      have hz : h ≤ nextZ n i := le_min (by norm_num [h,b]) (bot_ge (PS.edge_h n) hi)
      have hu : nextZ n i ≤ 1 := (min_le_left _ _).trans (by norm_num [b] : b ≤ 1)
      have hg := grid_weight_cap (PS.edge_h n) le_rfl hz hu
      have hw := (wt_pos hh (PS.edge_h n) hi).le
      have hr : 0 ≤ rho (top (ix n) i) ∧ rho (top (ix n) i) ≤ 1 := by
        unfold rho
        split <;> norm_num
      rw [← sum_mul, ← mul_sum, ← mul_sum, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hg (mul_nonneg hr.1 hw)).trans
          (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left hw hr.2) (by positivity)))
        (by norm_num)
    _ ≤ _ := by
      rw [← sum_mul, ← sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (by positivity))
        (by norm_num)

theorem start_rate (ht : Checked t) :
    ∀ᶠ n : ℕ in atTop, initial t (1/10^13) n ≤ 6.2935 := by
  filter_upwards [first_grid (ε := 0.0001) (by norm_num), start_total ht] with n h₁ h₂
  refine le_trans (le_of_eq ?_) ((add_le_add (add_le_add h₁ h₂) (first_error n)).trans
    (by norm_num [ξ,h]))
  simp only [initial, inter, startCost, mul_add, sum_add_distrib, mul_sum, mul_assoc, add_assoc]

end PS.DP
end

end PsStartRateScope

section PsActScope

namespace PS.DP
open Finset Filter WangSieve WuChen.Mesh
open scoped Topology

variable {t : Table} {k : ℕ} {ε : ℝ}

theorem act (ht : Checked t) (hsh : PS.ShiftDistribution) (hk : 1 ≤ k) (he : 0 < ε) :
  ∀ᶠ n : ℕ in atTop, ∀ {xs : List ℕ} {o : Bool} {R s z C : ℝ} {i : ℕ},
    Node n xs o R s z → 0 ≤ C → Rec t k n (R-h) ε C →
    i ∈ cells (ix n) h (cap o R z) →
    ∀ E : ℝ, OptionCost t o (s/R) (R/top (ix n) i) E →
    Pay k n (xs ++ [i]) (val k n (xs ++ [i]) (!o) (bot (ix n) i))
      (ideal (!o) (R-top (ix n) i) (bot (ix n) i) +
        4/(R-top (ix n) i)*(E/100000000) + ε) C := by
  have hh : 0 < h := by norm_num [h]
  have hst : Tendsto (fun n => step (ix n)) atTop (𝓝 0) := step_zero.comp ix_tendsto
  filter_upwards [drop_estimate he, hst.eventually (gt_mem_nhds
    (by positivity : 0 < h/3))] with n hd hs
  intro xs o R s z C i p hC hr hi E hc
  have hx := (mem_cells.mp hi).2.2.1
  have ht₀ := (mem_cells.mp hi).2.2.2
  have hy := bot_ge (PS.edge_h n) hi
  rcases hc with ⟨u,hu,hE⟩ | ⟨rfl,hv,hE⟩ | ⟨rfl,hv,hw,hE⟩
  · obtain ⟨s',p',h'⟩ := p.next hi hu
    have hR := hh.trans_le p'.room
    have hpot : pot t (!o) (s' / (R-top (ix n) i))
        ((R-top (ix n) i) / bot (ix n) i) ≤ E := by
      rw [h']
      refine (pot_anti ht (!o) u ?_).trans hE
      rw [div_sub_one (hh.trans hx).ne']
      exact div_le_div_of_nonneg_left hR.le (hh.trans_le hy) (bot_lt _ _).le
    refine (hr _ _ _ _ _ p' (sub_le_sub_left hx.le _)).mono p'.wt_nn ?_ le_rfl
    unfold value
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hpot (by norm_num)) (by positivity))) le_rfl
  · have h3 : 3 * top (ix n) i ≤ R := by
      change top (ix n) i ≤ min z (R/3) at ht₀
      linarith only [(le_min_iff.mp ht₀).2]
    have hq := hd R i E hy h3 hv hE
    have hp := p.toPath.snoc (i := i) (mem_cells.mpr
      ⟨(mem_cells.mp hi).1, (mem_cells.mp hi).2.1, hx, ht₀.trans (min_le_left _ _)⟩)
    intro δ hδ
    filter_upwards [eventually_gt_atTop 1] with N hN _
    exact (val_zero k n (xs ++ [i]) _ N).trans
      (add_nonneg (mul_nonneg (add_nonneg (mul_nonneg hq hp.wt_nn) hδ.le)
        (base_pos universal_half hN).le) (mul_nonneg hC (charge_nn _ _ _ _)))
  · exact (lock_pay hsh hk p hi hs.le hv hw hE).mono (p.toPath.snoc hi).wt_nn
      (le_add_of_nonneg_right he.le) hC

end PS.DP

end PsActScope

section PsIterScope

/- The budget drops by at least h on every recursive branch. The
   mesh threshold and the charge are uniform over all nodes of that budget. -/

namespace PS.DP
open Finset Filter WangSieve WuChen.Mesh

variable {t : Table} {k : ℕ} {ε : ℝ}

private theorem levels (ht : Checked t) (hsh : PS.ShiftDistribution) (hk : 1 ≤ k)
    (j : ℕ) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Rec t k n ((j:ℝ)*h) ε C := by
  have hh : 0 < h := by norm_num [h]
  induction j generalizing ε with
  | zero =>
    refine ⟨0, le_rfl, Eventually.of_forall ?_⟩
    intro n xs o R s z p hr
    rw [Nat.cast_zero, zero_mul] at hr
    exact ((hh.trans_le p.room).not_ge hr).elim
  | succ j ih =>
    have he' : 0 < ε/100000 := by positivity
    obtain ⟨C,hC,hw⟩ := ih he'
    have hC' : 0 ≤ 1+20000*C := by positivity
    refine ⟨1+20000*C,hC',?_⟩
    filter_upwards [hw, act ht hsh hk he', rate ht he] with n hn ha hr xs o R s z p hR
    by_cases hlong : o = true → 3*h ≤ R
    · have hchild : Rec t k n (R-h) (ε/100000) C := by
        intro ys o' T s' z' q hT
        apply hn ys o' T s' z' q
        rw [Nat.cast_succ, add_mul, one_mul] at hR
        linarith only [hR, hT]
      have hd : 2*h ≤ R := by
        cases o with
        | true => linarith only [hlong rfl, hh]
        | false => linarith only [p.low, (p.valid rfl).1]
      have hu : cap o R z ≤ z := by cases o <;> simp [cap]
      have hu' : cap o R z ≤ a := hu.trans (p.high.trans (by norm_num [b,a]))
      have branch := Pay.branch (F := val k n xs o z)
        (J := fun i => val k n (xs ++ [i]) (!o) (bot (ix n) i))
        (f := fun _ => 1) (g := cf t o R s (ε/100000) n) hk hu' hC
        (fun _ hN => by simpa only [one_mul] using
          (val_peel k p.toPath o hu (by rintro rfl; rfl) hN))
        (fun _ _ => ⟨zero_le_one, le_rfl⟩) (base_pay hsh hk p.toPath p.pos o hd)
        (fun _ hi => ha p hC hchild hi _ (expense_choice ht p hi).2)
      exact branch.mono p.toPath.wt_nn (hr p hlong) le_rfl
    · obtain ⟨ho, hd⟩ := not_imp.mp hlong
      subst o
      refine (short_pay hsh hk p (le_of_not_ge hd)).mono p.toPath.wt_nn ?_ hC'
      unfold value
      exact (le_add_of_nonneg_right (mul_nonneg
        (div_nonneg (by norm_num) (hh.le.trans p.room))
        (div_nonneg (pot_nonneg ..) (by norm_num)))).trans (le_add_of_nonneg_right he.le)

theorem iteration (ht : Checked t) (hsh : PS.ShiftDistribution) (hk : 1 ≤ k) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Rec t k n D ε C := by
  obtain ⟨C,hC,hw⟩ := levels ht hsh hk 12500 he
  have hd : D ≤ ((12500:ℕ):ℝ)*h := by norm_num [D,h]
  refine ⟨C,hC,?_⟩
  filter_upwards [hw] with n hn xs o R s z p hr
  exact hn xs o R s z p (hr.trans hd)

end PS.DP

end PsIterScope

section PsCombineScope

/- Combine the signed main estimate with the contribution of four- and
   five-prime products, and remove the auxiliary large prime. -/
namespace PS
open Filter WangSieve

theorem all_pairs (hsh : ShiftDistribution) (k : ℕ) (hk : 1 ≤ k) :
    ∀ᶠ N : ℕ in atTop, Special k N →
      ((pairs k (N-2*k)).card:ℝ) ≤ 6.4059 * H N := by
  refine count_bound k hk (penalty k) ?_ ?_
  · exact DP.signed_bound hsh DP.iteration DP.start_rate k hk
  · exact SW.correction_bound SW.sides SW.tail SW.mod_bound SW.upper SW.box k hk

end PS

end PsCombineScope
