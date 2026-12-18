import Conjectures.Cuts.Refute20a9f61063251284452456cd.MassDefs

noncomputable section
namespace Shift20.Dir
open MeasureTheory Finset

variable {m K X R P H j : ℕ} {u C s α : ℝ}

theorem Budget.debit (h : Budget m K X R P H u C) (hj : j < m)
    (_hα : 0 < α) (hgap : gapCost X R ≤ 2*α*Real.log K) (hsq : squareCost P K ≤ α * Real.log K)
    (h₁ : 1 ≤ α*Real.log K) (hres : reserve C P / u ≤ α) :
    (∫ t in box K, cost m K X R P H u j t) ≤ 3600 * α * K * Real.log K := by
  let a := low m P u j
  let b := high m P u j
  let d := approx m H R a b
  let e := rest R (a∪b)
  let l := piece m H a
  have hk : 0 ≤ Real.log K := zero_le_one.trans h.base
  have hu : 0 < u := zero_lt_one.trans_le h.hu
  have hm := h.hm
  have hdec : Decode m K X H R a b := h.decode hj
  have hmain : diagonal K (ones X - d) ≤ 16 * α * Real.log K := by
    refine le_trans (approx_cost m H R K X P (by omega) (parts_disjoint m P j u)
      (h.range hj) h.size.hx hdec.size) ?_
    linarith only [hgap, hsq,h₁,h.size.hextra]
  have hR : diagonal K (d*e) / u^(5*m) ≤ α * Real.log K := calc
    _ ≤ reserve C P * Real.log K / u := h.cost_r hj
    _ = (reserve C P / u)*Real.log K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hres hk
  have hL : diagonal K (d*l) / u^(2*(j+1)) ≤ α * Real.log K := calc
    _ ≤ reserve C P * Real.log K / u := h.cost_l hj
    _ = (reserve C P / u)*Real.log K := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hres hk
  have hx : cost m K X R P H u j = fun t =>
      ‖eval K (ones X-d) t‖^2 + ‖eval K (d*e) t‖^2 / u^(5*m) +
        ‖eval K (d*l) t‖^2 / u^(2*(j+1)) := by
    funext t
    have hr : other m K R P u = eval K e := by
      dsimp only [e,a,b,other]
      rw [parts_union h.hu hj]
    rw [show eval K (ones X-d) t = _ from hdec.gap t,show eval K (d*e) t = _ from hdec.res t,
      show eval K (d*l) t = _ from hdec.aux t,hdec.value]
    unfold cost Energy.debit
    rw [hr]
    rfl
  have hi (f : ArithmeticFunction ℂ) : IntegrableOn (fun t => ‖eval K f t‖^2) (box K) :=
    ((eval_cont K f).norm.pow 2).integrableOn_Icc
  simp only [hx]
  have hcomb : Integrable (fun t => ‖eval K (ones X - d) t‖^2 + ‖eval K (d*e) t‖^2 / u^(5*m))
      (volume.restrict (box K)) :=
    (hi (ones X - d)).integrable.add ((hi (d*e)).integrable.div_const _)
  rw [integral_add hcomb
        ((hi (d*l)).integrable.div_const _), integral_add (hi _).integrable ((hi _).integrable.div_const _),
      integral_div, integral_div]
  have hd (g : ArithmeticFunction ℂ) (z : ℝ) (hz : 0 < z)
      (hg : diagonal K g / z ≤ α * Real.log K) :
      (∫ t in box K, ‖eval K g t‖^2) / z ≤ 200 * K * (α * Real.log K) := by
    refine (div_le_div_of_nonneg_right (mean_bound h.hk g) hz.le).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have hE := (mean_bound h.hk _).trans (mul_le_mul_of_nonneg_left hmain (by positivity))
  linarith only [hE,hd _ _ (by positivity) hR,hd _ _ (by positivity) hL]

def total (m K X R P H : ℕ) (u : ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ range m, cost m K X R P H u j t

theorem total_cont (m K X R P H : ℕ) (u : ℝ) : Continuous (total m K X R P H u) :=
  continuous_finsetSum _ fun j _ => cost_cont _ _ _ _ _ _ _ j

theorem Budget.total_bound (h : Budget m K X R P H u C)
    (hα : 0 < α) (hgap : gapCost X R ≤ 2*α*Real.log K) (hsq : squareCost P K ≤ α * Real.log K)
    (h₁ : 1 ≤ α*Real.log K) (hres : reserve C P / u ≤ α) :
    (∫ t in box K, total m K X R P H u t) ≤ m * (3600 * α * K * Real.log K) := by
  unfold total
  have hcost (j : ℕ) : IntegrableOn (cost m K X R P H u j) (box K) :=
    (cost_cont m K X R P H u j).integrableOn_Icc
  rw [integral_finsetSum (Finset.range m) (fun j _ => hcost j)]
  refine (sum_le_sum (fun j hj => h.debit (mem_range.mp hj) hα hgap hsq h₁ hres)).trans ?_
  simp

theorem total_pos (hu : 1 ≤ u) (m K X R P H : ℕ) (t : ℝ) :
    0 ≤ total m K X R P H u t :=
  sum_nonneg fun _ _ => Energy.debit_nonneg _ _ (zero_le_one.trans hu) _ _ _ _

theorem saved_energy (m K X R P H : ℕ) (u t : ℝ) :
    ‖Shift18.F X t‖^2 ≤
      2 * saved m K X R P H u t + 2 * total m K X R P H u t :=
  Energy.retain_energy _ _ _ _ _ _

end Shift20.Dir
