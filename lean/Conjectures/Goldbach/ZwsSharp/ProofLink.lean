import Conjectures.Goldbach.ZwsSharp.Asymptotic
import Conjectures.Goldbach.ZwsSharp.Budget
import Conjectures.Goldbach.ZwsSharp.Energy
import Conjectures.Goldbach.ZwsSharp.Regularity
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.List.Dedup
import Mathlib.Data.Nat.PrimeFin
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/- Adapted from Zhe Wei (nabla), Higgsinos/goldbach 8e970333, Apache-2.0.
   SpectralChen sources: Exhaustion, Arithmetic, SingularSeries, CompactTransfer, DivisorExpansion, Concrete, ProofLink. Grouped and scoped for this proof. -/
/- Exhaustion.lean -/
section
noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

theorem exhaust_tendsto {f X T : ℕ → ℝ} {g Y : ℕ → ℕ → ℝ}
    {b x : ℕ → ℝ} {B z t : ℝ}
    (hX : Tendsto X evenInfinity (𝓝 z)) (hT : Tendsto T evenInfinity (𝓝 t))
    (hY : ∀ j, Tendsto (Y j) evenInfinity (𝓝 (x j)))
    (htight : Tendsto x atTop (𝓝 z))
    (hg : ∀ j, Tendsto (g j) evenInfinity (𝓝 (b j)))
    (hb : Tendsto b atTop (𝓝 B))
    (htail : ∀ τ : ℝ, 0 < τ → ∃ C : ℝ, ∀ j, ∀ᶠ N in evenInfinity,
       2*τ*|f N - g j N| ≤ C*(X N-Y j N) + τ^2 * T N) :
    Tendsto f evenInfinity (𝓝 B) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let τ := ε / (|t|+1)
  have hp : 0 < τ := by unfold τ; positivity
  have he : τ * (|t|+1) = ε := div_mul_cancel₀ _ (by positivity)
  have hlt : τ^2*t < 2*τ*ε := by
    have hu : τ * t < ε := by nlinarith [mul_le_mul_of_nonneg_left (le_abs_self t) hp.le]
    nlinarith [mul_lt_mul_of_pos_left hu hp, mul_pos hp hε]
  obtain ⟨C,hC⟩ := htail τ hp
  have hl : Tendsto (fun j => C*(z - x j) + τ^2*t + 2*τ*|b j-B|) atTop (𝓝 (τ^2*t)) := by
    have h := ((((tendsto_const_nhds (x := z)).sub htight).const_mul C).add_const (τ^2*t)).add
      ((hb.sub_const B).abs.const_mul (2*τ))
    simpa using h
  obtain ⟨j,hj⟩ := (hl.eventually (gt_mem_nhds hlt)).exists
  have hlim : Tendsto (fun N => C*(X N-Y j N) + τ^2 * T N + 2*τ*|g j N-B|) evenInfinity
      (𝓝 (C*(z - x j) + τ^2*t + 2*τ*|b j-B|)) :=
    (((hX.sub (hY j)).const_mul C).add (hT.const_mul (τ^2))).add
       (((hg j).sub_const B).abs.const_mul (2*τ))
  filter_upwards [hC j, hlim.eventually (gt_mem_nhds hj)] with N hN hN'
  rw [Real.dist_eq]
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*τ by positivity)
  calc
    2*τ*|f N-B| ≤ 2*τ*(|f N-g j N|+|g j N-B|) :=
      mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (by positivity)
    _ ≤ _ := by rw [mul_add]; exact add_le_add_left hN _
    _ < 2*τ*ε := hN'

theorem exhaust_nonneg {f X : ℕ → ℝ} {g Y : ℕ → ℕ → ℝ}
    {b x : ℕ → ℝ} {B z : ℝ}
    (hX : Tendsto X evenInfinity (𝓝 z))
    (hY : ∀ j, Tendsto (Y j) evenInfinity (𝓝 (x j)))
    (htight : Tendsto x atTop (𝓝 z))
    (hg : ∀ j, Tendsto (g j) evenInfinity (𝓝 (b j)))
    (hb : Tendsto b atTop (𝓝 B))
    (htail : ∀ j, ∀ᶠ N in evenInfinity, |f N - g j N| ≤ X N-Y j N) :
    Tendsto f evenInfinity (𝓝 B) := by
  apply exhaust_tendsto hX (tendsto_const_nhds (x := (0:ℝ))) hY htight hg hb
  intro τ hτ
  refine ⟨2*τ, fun j => ?_⟩
  filter_upwards [htail j] with N hN
  simp only [mul_zero,add_zero]
  exact mul_le_mul_of_nonneg_left hN (by positivity)

end SpectralChen
end
end


/- Arithmetic.lean -/
section
noncomputable section
namespace SpectralChen
namespace Wave

def len (N p : ℕ) : ℝ := Real.log p / Real.log N

def lengths (N m : ℕ) : List ℝ := m.primeFactorsList.dedup.map (len N)

lemma len_nonneg (N p : ℕ) : 0 ≤ len N p :=
  div_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)

lemma lengths_nonneg {N m : ℕ} : ∀ x ∈ lengths N m, 0 ≤ x := by
  intro x hx
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
  exact len_nonneg N p

lemma lengths_prime {N m : ℕ} (hp : m.Prime) : lengths N m = [len N m] := by
  simp [lengths, Nat.primeFactorsList_prime hp]

lemma lengths_size (N m : ℕ) :
    (lengths N m).length ≤ m.primeFactorsList.length := by
  rw [lengths, List.length_map]
  exact (List.dedup_sublist _).length_le

lemma lengths_ne_nil {N m : ℕ} (hm : 1 < m) : lengths N m ≠ [] := by
  simpa [lengths, List.dedup_eq_nil] using (Nat.primeFactorsList_ne_nil m).mpr hm

theorem center_log {N m : ℕ} (hN : 1024 ≤ N) (hm : m ∈ center N) : 4/5 ≤ len N m := by
  have hx : (4:ℝ)^5 ≤ (N:ℝ) := by norm_num; exact_mod_cast hN
  have hp : 1 < (N:ℝ) := by linarith
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by
      have := center_gt_one (by omega) hm
      omega)
  have hs : (N:ℝ) ≤ 4 * (m:ℝ) := by exact_mod_cast (mem_center.mp hm).2.1
  have h₁ := Real.log_le_log (by norm_num : (0:ℝ) < 4^5) hx
  rw [Real.log_pow] at h₁
  norm_num at h₁
  have h₂ := Real.log_le_log (by linarith : 0 < (N:ℝ)) hs
  rw [Real.log_mul (by norm_num) hm'.ne'] at h₂
  exact (le_div_iff₀ (Real.log_pos hp)).mpr (by linarith)

theorem sum_len_prod (N : ℕ) (l : List ℕ) (h : ∀ u ∈ l, 0 < u) :
    (l.map (len N)).sum = len N l.prod := by
  induction l with
  | nil => simp [len]
  | cons x l ih =>
    have hx : 0 < x := h x List.mem_cons_self
    have hl : ∀ u ∈ l, 0 < u := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have hp : 0 < l.prod := List.prod_pos hl
    simp only [List.map_cons, List.sum_cons, List.prod_cons, ih hl, len, Nat.cast_mul,
       Real.log_mul (by exact_mod_cast hx.ne' : (x:ℝ) ≠ 0)
         (by exact_mod_cast hp.ne' : (l.prod:ℝ) ≠ 0), add_div]

lemma length_full {N m : ℕ} (hm : 1 < m)
    (h : m.primeFactorsList.length ≤ (lengths N m).length) :
    (lengths N m).sum = len N m := by
  unfold lengths at h ⊢
  rw [List.length_map] at h
  have hn := List.nodup_iff_le_length_dedup.mpr h
  rw [List.dedup_eq_self.mpr hn, sum_len_prod N m.primeFactorsList
    (fun _ hu => Nat.pos_of_mem_primeFactorsList hu),
    Nat.prod_primeFactorsList (Nat.ne_of_gt (by omega))]

lemma legal_values {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u)
    (hn : l ≠ []) (h : l.length ≤ 2) : 0 ≤ A l * B l ∧ A l * B l ≤ b := by
  match l with
  | [] => contradiction
  | [x] => exact legal_one (hl x (by simp))
  | [x,y] => exact legal_two (hl x (by simp)) (hl y (by simp))
  | _::_::_::_ => simp at h

lemma low_values {l : List ℝ} (hl : ∀ u ∈ l, 0 ≤ u)
    (hn : l ≠ []) (h : l.length ≤ 3) (hs : l.length = 3 → 4/5 ≤ l.sum) :
    Low l c e := by
  match l with
  | [] => contradiction
  | [x] => exact low_one (hl x (by simp)) c_pos.le c_le_e
  | [x,y] => exact low_two (hl x (by simp)) (hl y (by simp)) c_pos.le c_le_e
  | [x,y,z] =>
    have hl' := hs rfl
    simp only [List.sum_cons, List.sum_nil, add_zero] at hl'
    apply low_three (hl x (by simp)) (hl y (by simp)) (hl z (by simp)) c_pos.le c_le_e
    linarith [show 2*e ≤ 4/5 by norm_num [e,gap]]
  | _::_::_::_::_ => simp only [List.length_cons] at h; omega

theorem low_actual {N m : ℕ} (hN : 1024 ≤ N) (hm : m ∈ center N)
    (hk : m.primeFactorsList.length ≤ 3) : 0 ≤ U (lengths N m) * V (lengths N m) := by
  have hm' := center_gt_one (by omega) hm
  apply low_nonneg
  apply low_values lengths_nonneg (lengths_ne_nil hm') ((lengths_size N m).trans hk)
  intro h
  rw [length_full hm' (by omega)]
  exact center_log hN hm

end Wave

def reflectedWaves (N : ℕ) : WaveData where
  b := Wave.b
  s := Wave.ratio
  A m := Wave.A (Wave.lengths N m)
  B m := Wave.B (Wave.lengths N m)
  U m := Wave.U (Wave.lengths N m)
  V m := Wave.V (Wave.lengths N m)

open Wave in
theorem reflected_bounds {N : ℕ} (hN : 1024 ≤ N) : LocalBounds N (reflectedWaves N) := by
  refine ⟨b_pos,b_le,ratio_ge,?_,?_,?_,?_⟩
  · intro m hm hp
    have hm' := center_gt_one (by omega) hm
    exact (legal_values lengths_nonneg (lengths_ne_nil hm')
       ((lengths_size N m).trans ((partner_iff_length hm').mp hp))).2
  · intro y hy hp
    change U (lengths N y) ^ 2 = c
    rw [lengths_prime hp]
    exact (prime_values (center_log hN hy)).1
  · intro y hy hp
    change U (lengths N y) * V (lengths N y) = c * ratio
    rw [lengths_prime hp]
    exact (prime_values (center_log hN hy)).2.1
  · intro y hy hk
    exact low_actual hN hy hk

end SpectralChen
end
end


/- SingularSeries.lean -/
section
noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

def baseFactor (i : ℕ) : ℝ :=
  if (i+3).Prime then 1 - 1 / ((i:ℝ)+2)^2 else 1

def initialProduct (n : ℕ) : ℝ := ∏ i ∈ Finset.range n, baseFactor i

lemma baseFactor_bounds (i : ℕ) :
    1 - 1 / ((i:ℝ)+2)^2 ≤ baseFactor i ∧ baseFactor i ≤ 1 := by
  have h : 0 ≤ 1 / ((i:ℝ)+2)^2 := by positivity
  unfold baseFactor
  split <;> constructor <;> linarith

lemma initialProduct_step (n : ℕ) :
    initialProduct (n+1) = initialProduct n * baseFactor n := by
  simp only [initialProduct, Finset.prod_range_succ]

theorem initialProduct_lower (n : ℕ) :
    ((n:ℝ)+2)/(2*((n:ℝ)+1)) ≤ initialProduct n := by
  induction n with
  | zero => norm_num [initialProduct]
  | succ n ih =>
    have hn : (0:ℝ) ≤ n := by positivity
    have h₁ : (0:ℝ) < (n:ℝ)+1 := by positivity
    have h₂ : (0:ℝ) < (n:ℝ)+2 := by positivity
    have h₃ : 0 ≤ 1 - 1 / ((n:ℝ)+2)^2 := by
      apply sub_nonneg.mpr
      rw [div_le_iff₀ (by positivity : 0 < ((n:ℝ)+2)^2)]
      nlinarith
    rw [initialProduct_step, Nat.cast_succ]
    calc
      _ = ((n:ℝ)+2)/(2*((n:ℝ)+1)) * (1 - 1 / ((n:ℝ)+2)^2) := by
        rw [show (n:ℝ) + 1 + 1 = (n:ℝ) + 2 by ring]
        field_simp
        ring
      _ ≤ _ := mul_le_mul ih (baseFactor_bounds n).1 h₃
        (le_trans (by positivity) ih)

theorem initialProduct_half (n : ℕ) : 1/2 ≤ initialProduct n := by
  refine le_trans ?_ (initialProduct_lower n)
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

theorem initialProduct_antitone : Antitone initialProduct := by
  apply antitone_nat_of_succ_le
  intro n
  rw [initialProduct_step]
  exact mul_le_of_le_one_right (le_trans (by norm_num) (initialProduct_half n))
    (baseFactor_bounds n).2

def primeProduct : ℝ := ⨅ n : ℕ, initialProduct n

theorem primeProduct_limit : Tendsto initialProduct atTop (𝓝 primeProduct) := by
  exact tendsto_atTop_ciInf initialProduct_antitone
    ⟨1/2, by rintro _ ⟨n, rfl⟩; exact initialProduct_half n⟩

theorem primeProduct_lower : 1/2 ≤ primeProduct :=
  le_ciInf initialProduct_half

def localCorrection (N : ℕ) : ℝ :=
  ∏ p ∈ N.primeFactors.filter (fun p => 2 < p), ((p:ℝ)-1)/((p:ℝ)-2)

theorem localCorrection_lower (N : ℕ) : 1 ≤ localCorrection N := by
  apply Finset.one_le_prod₀
  intro p hp
  have hl : (2:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2
  exact (le_div_iff₀ (by linarith)).mpr (by linarith)

def singularSeries (N : ℕ) : ℝ := 2 * primeProduct * localCorrection N

theorem singularSeries_lower (N : ℕ) : 1 ≤ singularSeries N := by
  exact one_le_mul_of_one_le_of_one_le (by linarith [primeProduct_lower])
    (localCorrection_lower N)

theorem singularSeries_pos (N : ℕ) : 0 < singularSeries N :=
  lt_of_lt_of_le zero_lt_one (singularSeries_lower N)

end SpectralChen
end
end


/- CompactTransfer.lean -/
section
noncomputable section
namespace SpectralChen
open scoped Classical

def compactRow (j N m : ℕ) : Prop :=
  m.primeFactorsList.Nodup ∧ m.primeFactorsList.length ≤ j+1 ∧
  ∀ p ∈ m.primeFactorsList, 1/((j:ℝ)+2) ≤ Wave.len N p

theorem compactRow_mono {i j N m : ℕ} (h : i ≤ j) (hi : compactRow i N m) :
    compactRow j N m := by
  obtain ⟨hd,hl,hmin⟩ := hi
  refine ⟨hd, by omega, fun p hp => le_trans ?_ (hmin p hp)⟩
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

def onRows (j N : ℕ) (f : ℕ → ℕ → ℝ) (m y : ℕ) :=
  if compactRow j N m then f m y else 0

def onCols (j N : ℕ) (f : ℕ → ℕ → ℝ) (m y : ℕ) :=
  if compactRow j N y then f m y else 0

theorem mean_abs_le {N : ℕ} {H : ℝ} (hH : 0 < H)
    {f g : ℕ → ℕ → ℝ} (h : ∀ m y, |f m y| ≤ g m y) :
    |pairMean N H f| ≤ pairMean N H g := by
  unfold pairMean
  rw [abs_div, abs_of_pos hH]
  apply div_le_div_of_nonneg_right _ hH.le
  exact le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun m _ => h m _)

theorem mean_sub (N : ℕ) (H : ℝ) (f g : ℕ → ℕ → ℝ) :
    pairMean N H (fun m y => f m y - g m y) = pairMean N H f - pairMean N H g := by
  simp only [pairMean,Finset.sum_sub_distrib,sub_div]

theorem mean_add (N : ℕ) (H : ℝ) (f g : ℕ → ℕ → ℝ) :
    pairMean N H (fun m y => f m y + g m y) = pairMean N H f + pairMean N H g := by
  simp only [pairMean,Finset.sum_add_distrib,add_div]

theorem mean_mul (N : ℕ) (H c : ℝ) (f : ℕ → ℕ → ℝ) :
    pairMean N H (fun m y => c * f m y) = c * pairMean N H f := by
  simp only [pairMean,← Finset.mul_sum,mul_div_assoc]

namespace WaveData

variable (w : WaveData)
def BU (m y : ℕ) := w.B m ^ 2 * w.U y ^ 2
def AU (m y : ℕ) := w.A m ^ 2 * w.U y ^ 2
def AV (m y : ℕ) := w.A m ^ 2 * w.V y ^ 2
def paid (m y : ℕ) := (w.G m + w.G₂ m) * w.U y ^ 2

def controlled (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ m y, |f m y| ≤ |w.B m * w.U y| * (|w.A m| * (|w.U y| + |w.V y|))

theorem paid_controlled (hs : 1 ≤ w.s) : w.controlled w.paid := by
  intro m y
  rw [paid,abs_mul,abs_of_nonneg (add_nonneg (w.G_nonneg m hs) (w.G₂_nonneg m)),
    abs_of_nonneg (sq_nonneg _)]
  calc
    _ ≤ |w.F m| * w.U y ^ 2 :=
      mul_le_mul_of_nonneg_right (w.cost_le m hs) (sq_nonneg _)
    _ = |w.B m * w.U y| * (|w.A m| * |w.U y|) := by
      rw [F,abs_mul,abs_mul,← sq_abs (w.U y)]
      ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (abs_nonneg _)

theorem defect_controlled (hs : 1 ≤ w.s) : w.controlled w.defect := by
  intro m y
  rw [defect, abs_mul, abs_of_nonneg (w.G_nonneg m hs),abs_mul]
  have hG := (le_add_of_nonneg_right (w.G₂_nonneg m)).trans (w.cost_le m hs)
  have hD : |w.V y - w.U y| ≤ |w.U y| + |w.V y| := by
    rw [add_comm]
    exact abs_sub _ _
  calc
    _ ≤ |w.F m| * (|w.U y| * (|w.U y| + |w.V y|)) := by gcongr
    _ = _ := by rw [F,abs_mul,abs_mul]; ring

theorem young {f : ℕ → ℕ → ℝ} (hf : w.controlled f) {τ : ℝ} (hτ : 0 < τ) (m y : ℕ) :
    2*τ*|f m y| ≤ w.BU m y + τ^2 * (2*(w.AU m y+w.AV m y)) := by
  let p := |w.B m * w.U y|
  let q := |w.A m| * (|w.U y| + |w.V y|)
  have hp : p^2 = w.BU m y := by dsimp [p,BU]; rw [sq_abs,mul_pow]
  have hq : q^2 ≤ 2*(w.AU m y+w.AV m y) := by
    dsimp [q,AU,AV]
    rw [mul_pow,sq_abs]
    have ht := sq_nonneg (|w.U y| - |w.V y|)
    rw [sub_sq,sq_abs,sq_abs] at ht
    rw [add_sq,sq_abs,sq_abs]
    linarith only [mul_nonneg (sq_nonneg (w.A m)) ht]
  calc
    _ ≤ 2*τ*(p*q) := mul_le_mul_of_nonneg_left (hf m y) (by positivity)
    _ ≤ p^2 + τ^2*q^2 := by linarith only [sq_nonneg (p-τ*q)]
    _ ≤ _ := by rw [hp]; gcongr

theorem row_tail {f : ℕ → ℕ → ℝ} (hf : w.controlled f)
    {τ H : ℝ} (hτ : 0 < τ) (hH : 0 < H) (j N : ℕ) :
    2*τ*|pairMean N H f - pairMean N H (onRows j N f)| ≤
      (pairMean N H w.BU - pairMean N H (onRows j N w.BU)) +
        τ^2 * (2*(pairMean N H w.AU + pairMean N H w.AV)) := by
  rw [← mean_sub, ← abs_of_pos (show 0 < 2*τ by positivity), ← abs_mul,
    ← mean_mul,← mean_sub,← mean_add,← mean_mul,← mean_mul,← mean_add]
  apply mean_abs_le hH
  intro m y
  rw [abs_mul,abs_of_pos (show 0 < 2*τ by positivity)]
  by_cases h : compactRow j N m
  · simp only [onRows,ite_eq_left h,sub_self,abs_zero,mul_zero,zero_add]
    unfold AU AV
    positivity
  · simp only [onRows,ite_eq_right h,sub_zero]
    exact w.young hf hτ m y

theorem col_tail {H : ℝ} (hH : 0 < H) (j N : ℕ) :
    |w.longMoment N H - pairMean N H (onCols j N w.highCost)| ≤
      pairMean N H w.AV - pairMean N H (onCols j N w.AV) := by
  rw [longMoment,← mean_sub,← mean_sub]
  apply mean_abs_le hH
  intro m y
  unfold onCols
  by_cases h : compactRow j N y
  · simp [h]
  · simp only [ite_eq_right h,sub_zero,highCost,AV]
    split
    · exact (abs_of_nonneg (by positivity)).le
    · rw [abs_zero]; positivity

end WaveData
end SpectralChen
end
end


/- DivisorExpansion.lean -/
section
noncomputable section
namespace SpectralChen.Wave

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

lemma len_mul (N : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    len N (a*b) = len N a + len N b := by
  simp only [len, Nat.cast_mul, Real.log_mul (by exact_mod_cast ha : (a:ℝ) ≠ 0)
    (by exact_mod_cast hb : (b:ℝ) ≠ 0), add_div]

theorem diff_powerset (φ : ℝ → ℝ) (N : ℕ) (l : List ℕ) (hl : l.Nodup)
    (hp : ∀ x ∈ l, 0 < x) (u : ℝ) :
    diff φ (l.map (len N)) u =
      ∑ s ∈ l.toFinset.powerset, (-1:ℝ)^s.card * φ (u - len N (∏ p ∈ s, p)) := by
  induction l generalizing u with
  | nil => simp [diff, len]
  | cons x l ih =>
    obtain ⟨hx,hn⟩ := List.nodup_cons.mp hl
    have ht : ∀ p ∈ l, 0 < p := fun p h => hp p (List.mem_cons_of_mem _ h)
    have hx' : x ∉ l.toFinset := fun h => hx (List.mem_toFinset.mp h)
    rw [List.map_cons, diff, ih hn ht u, ih hn ht (u-len N x), List.toFinset_cons,
        Finset.sum_powerset_insert hx', sub_eq_add_neg, ← Finset.sum_neg_distrib]
    apply congrArg (_ + ·)
    refine Finset.sum_congr rfl ?_
    intro s hs
    have hsub := Finset.mem_powerset.mp hs
    have hx'' : x ∉ s := fun h => hx' (hsub h)
    have hsp : (∏ p ∈ s, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p h =>
      (ht p (List.mem_toFinset.mp (hsub h))).ne'
    rw [Finset.card_insert_of_notMem hx'', Finset.prod_insert hx'',
        len_mul N (hp x List.mem_cons_self).ne' hsp, pow_succ, sub_add_eq_sub_sub]
    ring

lemma squarefree_subproduct {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  have h := Nat.squarefree_prod_primeFactors (∏ p ∈ s, p)
  rwa [Nat.primeFactors_prod hs] at h

theorem diff_moebius (φ : ℝ → ℝ) (N : ℕ) {m : ℕ} (hm : m ≠ 0) (u : ℝ) :
    diff φ (lengths N m) u = ∑ d ∈ m.divisors, (μ d : ℝ) * φ (u - len N d) := by
  classical
  rw [lengths, diff_powerset φ N _ (List.nodup_dedup _) (fun _ h =>
      Nat.pos_of_mem_primeFactorsList (List.mem_dedup.mp h)),
    List.toFinset_dedup, Nat.toFinset_factors]
  have hpr : ∀ s ∈ m.primeFactors.powerset, ∀ p ∈ s, Nat.Prime p :=
    fun _ hs _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_powerset.mp hs hp)
  let ds := m.divisors.filter (fun d => Squarefree d)
  trans ∑ d ∈ ds, (μ d : ℝ) * φ (u - len N d)
  · refine Finset.sum_bij' (fun s _ => ∏ p ∈ s, p) (fun d _ => d.primeFactors)
      ?_ ?_ ?_ ?_ ?_
    · intro s hs
      have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p)
        (Finset.mem_powerset.mp hs)
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨hdiv.trans m.prod_primeFactors_dvd, hm⟩, squarefree_subproduct (hpr _ hs)⟩
    · intro d hd
      exact Finset.mem_powerset.mpr (Nat.primeFactors_mono
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1) hm)
    · exact fun s hs => Nat.primeFactors_prod (hpr s hs)
    · exact fun d hd => Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2
    · intro s hs
      have hsq := squarefree_subproduct (hpr s hs)
      rw [moebius_apply_of_squarefree hsq,
        ← (cardDistinctFactors_eq_cardFactors_iff_squarefree hsq.ne_zero).mpr hsq,
        cardDistinctFactors_eq_card_primeFactors, Nat.primeFactors_prod (hpr s hs)]
      push_cast
      rfl
  · apply Finset.sum_subset (Finset.filter_subset _ _)
    intro d hd hnot
    have hns : ¬Squarefree d := fun h => hnot (Finset.mem_filter.mpr ⟨hd,h⟩)
    simp [moebius_eq_zero_of_not_squarefree hns]

theorem X_divisors (N : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    X (lengths N m) t = ∑ d ∈ m.divisors, (μ d : ℝ) * max (t - len N d) 0 :=
  diff_moebius ramp N hm t

theorem Y_divisors (N : ℕ) {m : ℕ} (hm : m ≠ 0) (t : ℝ) :
    Y (lengths N m) t = ∑ d ∈ m.divisors, (μ d : ℝ) * max (t - len N d) 0 ^ 2 :=
  diff_moebius (fun t => ramp t ^ 2) N hm t

end SpectralChen.Wave
end
end


/- Concrete.lean -/
section
noncomputable section
namespace SpectralChen
open Filter
open scoped Topology

def H (N : ℕ) := scale singularSeries N

theorem H_pos {N : ℕ} (hn : 1 < N) : 0 < H N :=
  scale_pos hn (singularSeries_pos N)

theorem waves_eventually : ∀ᶠ N in evenInfinity, LocalBounds N (reflectedWaves N) :=
  (eventually_even_ge 1024).mono fun _ hn => reflected_bounds hn

abbrev Observable := WaveData → ℕ → ℕ → ℝ

def total (f : Observable) (N : ℕ) := pairMean N (H N) (f (reflectedWaves N))
def rowMean (f : Observable) (j N : ℕ) :=
  pairMean N (H N) (onRows j N (f (reflectedWaves N)))
def colMean (f : Observable) (j N : ℕ) :=
  pairMean N (H N) (onCols j N (f (reflectedWaves N)))

structure Sections where
  bSq : ℕ → ℝ
  vSq : ℕ → ℝ
  paid : ℕ → ℝ
  high : ℕ → ℝ

structure ShapeLimits (s : Sections) (K B M : ℝ) : Prop where
  bSq : Tendsto s.bSq atTop (𝓝 (Wave.b / Wave.a))
  vSq : Tendsto s.vSq atTop (𝓝 K)
  paid : Tendsto s.paid atTop (𝓝 B)
  high : Tendsto s.high atTop (𝓝 M)

structure CompactMoments (s : Sections) (K : ℝ) : Prop where
  prime : Tendsto (fun N => (reflectedWaves N).crossPrime N (H N)) evenInfinity (𝓝 1)
  totalBU : Tendsto (total WaveData.BU) evenInfinity (𝓝 (Wave.b / Wave.a))
  totalAU : Tendsto (total WaveData.AU) evenInfinity (𝓝 1)
  totalAV : Tendsto (total WaveData.AV) evenInfinity (𝓝 K)
  rowBU : ∀ j, Tendsto (rowMean WaveData.BU j) evenInfinity (𝓝 (s.bSq j))
  colAV : ∀ j, Tendsto (colMean WaveData.AV j) evenInfinity (𝓝 (s.vSq j))
  rowPaid : ∀ j, Tendsto (rowMean WaveData.paid j) evenInfinity (𝓝 (s.paid j))
  rowDefect : ∀ j, Tendsto (rowMean WaveData.defect j) evenInfinity (𝓝 0)
  colHigh : ∀ j, Tendsto (colMean WaveData.highCost j) evenInfinity (𝓝 (s.high j))

namespace CompactMoments
variable {s : Sections} {K B M : ℝ}

theorem row_limit (h : CompactMoments s K) (hc : ShapeLimits s K B M)
    {f : Observable} (hf : ∀ w : WaveData, 1 ≤ w.s → w.controlled (f w))
    {b : ℕ → ℝ} {z : ℝ} (hg : ∀ j, Tendsto (rowMean f j) evenInfinity (𝓝 (b j)))
    (hb : Tendsto b atTop (𝓝 z)) :
    Tendsto (total f) evenInfinity (𝓝 z) := by
  apply exhaust_tendsto h.totalBU ((h.totalAU.add h.totalAV).const_mul 2)
    h.rowBU hc.bSq hg hb
  intro τ hτ
  refine ⟨1, fun j => ?_⟩
  filter_upwards [eventually_even_ge 1024] with N hN
  rw [one_mul]
  exact (reflectedWaves N).row_tail (hf _ (reflected_bounds hN).s_ge) hτ
    (H_pos (by omega)) j N

theorem col_limit (h : CompactMoments s K) (hc : ShapeLimits s K B M) :
    Tendsto (total WaveData.highCost) evenInfinity (𝓝 M) := by
  apply exhaust_nonneg h.totalAV h.colAV hc.vSq h.colHigh hc.high
  intro j
  filter_upwards [eventually_even_ge 2] with N hN
  exact (reflectedWaves N).col_tail (H_pos hN) j N

theorem four (h : CompactMoments s K) (hc : ShapeLimits s K B M) :
    FourLimits singularSeries reflectedWaves B M := by
  refine ⟨h.prime, ?_, ?_, h.col_limit hc⟩
  · exact h.row_limit hc WaveData.paid_controlled h.rowPaid hc.paid
  · exact h.row_limit hc WaveData.defect_controlled (b := fun _ => 0)
      h.rowDefect tendsto_const_nhds

theorem quantitative (h : CompactMoments s K) (hc : ShapeLimits s K B M)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
      (ROut N : ℝ) + singularSeries N * N / (90 * Real.log N ^ 2) <
        (R₁ N : ℝ) + R₂ N :=
  eventually_even_iff.mp (quantitative_of_moments (Eventually.of_forall singularSeries_pos)
    waves_eventually (h.four hc) hB hM)

theorem ordinary (h : CompactMoments s K) (hc : ShapeLimits s K B M)
    (hB : B ≤ 0.12762) (hM : M ≤ 0.06926) : EventuallyChen :=
  eventuallyChen_of_moments (Eventually.of_forall singularSeries_pos)
    waves_eventually (h.four hc) hB hM

end CompactMoments
end SpectralChen
end
end


/- ProofLink.lean -/
section
noncomputable section
namespace SpectralChen
open MeasureTheory
open Shape

def shapeSections : Sections where
  bSq j := sectionMean j (fun w => wave Wave.B w ^ 2)
  vSq j := sectionMean j (fun w => wave Wave.V w ^ 2)
  paid j := sectionMean j rowCost
  high j := sectionMean j longCost

def rowIntegral : ℝ := shapeIntegral 1 rowShape
def columnIntegral : ℝ := shapeIntegral 1 longShape

theorem shape_limits : ShapeLimits shapeSections Shape.K rowIntegral columnIntegral := by
  have hb := section_square mem_B
  rw [norm_B] at hb
  have hv := section_square mem_V
  rw [norm_V] at hv
  unfold rowIntegral columnIntegral
  rw [row_shape_integral,long_shape_integral]
  exact ⟨hb,hv,rowCost_tendsto,longCost_tendsto⟩

theorem transfer (h : CompactMoments shapeSections Shape.K) :
    FourLimits singularSeries reflectedWaves rowIntegral columnIntegral :=
  h.four shape_limits

theorem quantitative_of_compact (h : CompactMoments shapeSections Shape.K)
    (hB : rowIntegral ≤ 0.12762) (hM : columnIntegral ≤ 0.06926) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
    (ROut N : ℝ) + singularSeries N * N / (90 * Real.log N ^ 2) <
      (R₁ N : ℝ) + R₂ N :=
  h.quantitative shape_limits hB hM

theorem ordinary_of_compact (h : CompactMoments shapeSections Shape.K)
    (hB : rowIntegral ≤ 0.12762) (hM : columnIntegral ≤ 0.06926) :
    EventuallyChen :=
  h.ordinary shape_limits hB hM

end SpectralChen
end
end
