import Mathlib
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C044Gram
import Conjectures.Goldbach.ChowlaLiouvilleAllOrders.C045Ascent

/- Ordinary Chowla correlations of all orders, by Vlado Vojdanovski and Codex.
Adapted from https://github.com/Vlado-V/ordinary-chowla at
eb022d3b81880c295389e55757edebb56e03eb8d under Apache-2.0, see LICENSE.
This 4.36 port regroups the files, revises names, instances and proofs, and
uses the half-plane theorem from the pinned Dirichlet GRH development. -/

-- Chowla.Abelian.Parts
/-! # A initial segment form of discrete summation by parts

A smooth multiplier of bounded variation can be removed on one initial segment.
We use the same estimate both for the recursive inverse Weyl bound and
to remove the smooth remainder from a synchronized logarithmic phase.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Abelian

theorem prefix_of_variation (a v : ℕ → ℂ) (N : ℕ) {V : ℝ}
    (hv : ∀ n, ‖v n‖ ≤ 1)
    (hV : ∑ i ∈ range N, ‖v (i+1) - v i‖ ≤ V) :
    ∃ m ≤ N, ‖∑ i ∈ range N, v i * a i‖ ≤
      (1+V) * ‖∑ i ∈ range m, a i‖ := by
  let A (m : ℕ) := ∑ i ∈ range m, a i
  obtain ⟨m,hm,hmax⟩ := exists_max_image (range (N+1)) (fun m => ‖A m‖)
    (nonempty_range_iff.mpr (by omega))
  have hbound (j : ℕ) (hj : j ≤ N) : ‖A j‖ ≤ ‖A m‖ :=
    hmax j (mem_range.mpr (by omega))
  refine ⟨m,Nat.le_of_lt_succ (mem_range.mp hm),?_⟩
  have hparts := sum_range_by_parts v a N
  simp only [smul_eq_mul] at hparts
  rw [hparts, add_mul, one_mul]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hv _)).trans (hbound N le_rfl)
  calc
    _ ≤ ∑ i ∈ range (N-1), ‖(v (i+1)-v i) * A (i+1)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ range (N-1), ‖v (i+1)-v i‖ * ‖A m‖ := by
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hbound _ (by have := mem_range.mp hi; omega))
        (norm_nonneg _)
    _ ≤ V * ‖A m‖ := by
      rw [← sum_mul]
      refine mul_le_mul_of_nonneg_right (le_trans ?_ hV) (norm_nonneg _)
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => norm_nonneg _

theorem prefix_interval (a v : ℕ → ℂ) {l r : ℕ} {V : ℝ} (hl : l ≤ r)
    (hv : ∀ n, ‖v n‖ ≤ 1)
    (hV : ∑ i ∈ range (r-l), ‖v (l+(i+1)) - v (l+i)‖ ≤ V) :
    ∃ t, l ≤ t ∧ t ≤ r ∧ ‖∑ i ∈ Ico l r, v i * a i‖ ≤
      (1+V) * ‖∑ i ∈ Ico l t, a i‖ := by
  obtain ⟨m,hm,he⟩ := prefix_of_variation (fun i => a (l+i)) (fun i => v (l+i))
    (r-l) (fun i => hv _) hV
  refine ⟨l+m,by omega,by omega,?_⟩
  rw [sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
  exact he

end Chowla.Abelian
end
end

-- Chowla.Abelian.Residues
/-! # Choosing a large residue sum

Reducing a weighted sum to one progression costs at most its period.
Keeping the initial point of the progression explicit lets the inverse
Weyl estimate control the leading coefficient without interpolation.
-/

noncomputable section
noncomputable section
open Finset

namespace Chowla.Abelian

def runs (N d a : ℕ) := if a < N then (N-1-a)/d + 1 else 0

variable {N d a j : ℕ} {B : ℝ} {ψ f : ℕ → ℂ}

lemma mem_runs (hd : 0 < d) :
    j < runs N d a ↔ a + d*j < N := by
  rw [runs]
  split
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd,Nat.mul_comm j]
    omega
  · omega

lemma runs_le (hd : 0 < d) : runs N d a ≤ N := by
  by_contra! h
  have hm := (mem_runs hd).mp h
  have ht := Nat.le_mul_of_pos_left N hd
  omega

lemma class_eq (hd : 0 < d) (ha : a < d) (hp : Function.Periodic ψ d) (f : ℕ → ℂ) :
    (∑ n ∈ range N with n % d = a, ψ n * f n) =
      ψ a * ∑ j ∈ range (runs N d a), f (a+d*j) := by
  rw [mul_sum]
  symm
  refine sum_bij (fun j _ => a+d*j) ?_ ?_ ?_ ?_
  · intro j hj
    exact mem_filter.mpr ⟨mem_range.mpr ((mem_runs hd).mp (mem_range.mp hj)),
      by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha]⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
  · intro n hn
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hn
    have he : a + d*(n/d) = n := by rw [← h₂,Nat.mod_add_div]
    exact ⟨n/d,mem_range.mpr ((mem_runs hd).mpr (by rw [he];exact mem_range.mp h₁)),he⟩
  · intro j _
    have hp' : ψ (a+d*j) = ψ a := by
      simpa only [nsmul_eq_mul,Nat.cast_id,Nat.mul_comm j] using hp.nsmul j a
    rw [hp']

theorem norm_unit_sum (hf : ∀ i, ‖f i‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ N := by
  calc
    _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum fun n _ => hf n
    _ = _ := by simp

theorem large_class (hd : 0 < d) (hdB : (d:ℝ) ≤ B)
    (hp : Function.Periodic ψ d) (hu : ∀ n, ‖ψ n‖ ≤ 1) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hs : (N:ℝ) ≤ B * ‖∑ n ∈ range N, ψ n * f n‖) :
    ∃ a < d, ∃ L ≤ N, (N:ℝ) ≤ B^2 * L ∧
      (L:ℝ) ≤ B^2 * ‖∑ j ∈ range L, f (a+d*j)‖ := by
  have hb := (Nat.cast_nonneg d : (0:ℝ) ≤ d).trans hdB
  let G (a : ℕ) := ‖∑ j ∈ range (runs N d a), f (a+d*j)‖
  obtain ⟨a,ha,hmax⟩ := exists_max_image (range d) G (nonempty_range_iff.mpr hd.ne')
  have hs' : (N:ℝ) ≤ B^2 * G a := by
    have he := sum_fiberwise_of_maps_to (s := range N) (t := range d)
      (g := fun n => n % d) (fun n _ => mem_range.mpr (Nat.mod_lt n hd))
      (fun n => ψ n * f n)
    refine hs.trans ?_
    rw [← he,sq,mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hb
    calc
      _ ≤ ∑ t ∈ range d, ‖∑ n ∈ range N with n % d = t, ψ n * f n‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _t ∈ range d, G a := by
        refine sum_le_sum fun t ht => ?_
        rw [class_eq hd (mem_range.mp ht) hp,norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hu t)).trans (hmax t ht)
      _ = (d:ℝ) * G a := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hdB (norm_nonneg _)
  exact ⟨a,mem_range.mp ha,_,runs_le hd,hs'.trans (mul_le_mul_of_nonneg_left
    (norm_unit_sum (fun n => hf (a+d*n)) _) (sq_nonneg B)),(Nat.cast_le.mpr
      (runs_le hd)).trans hs'⟩

end Chowla.Abelian
end
end

-- Chowla.Abelian.Rates
/-! # Rate bookkeeping for the scalar terminal estimate

The inverse bias T absorbs both period bounds. The polynomial graph
comparison is used at inverse density R = T^K, with losses A R^L.
One more rate exponent dominates all these fixed powers.
-/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Abelian
open Terminal MarkedGraph

variable {a b B C A T t : ℝ} {j r k K L : ℕ}

def price (A R : ℝ) (L : ℕ) := A/(1/R)^L

lemma price_eq (A R : ℝ) (L : ℕ) : price A R L = A * R^L := by
  rw [price,one_div,inv_pow,div_inv_eq_mul]

lemma price_large {R : ℝ} (ha : 1 ≤ A) (hr : 1 ≤ R) :
    1 ≤ price A R L := by
  rw [price_eq]
  exact one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hr)

lemma price_bound (hT : 900 < T) (ha : 1 ≤ A) (ha' : A ≤ T) (K L : ℕ) :
    let M := price A (T^K) L
    100*T*M*(1+8*(M*T^K)) < T^(2+2*(1+K*L)+K) := by
  let M := price A (T^K) L
  have ht : 1 ≤ T := by linarith
  have hm : 1 ≤ M := price_large ha (one_le_pow₀ ht)
  have h₁ : M ≤ T^(1+K*L) := by
    rw [show M = _ from price_eq A (T^K) L,← pow_mul,pow_add,pow_one]
    exact mul_le_mul_of_nonneg_right ha' (by positivity)
  have h₂ := one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ ht (n := K))
  calc
    _ ≤ 100*T*M*(9*(M*T^K)) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 900*T*M^2*T^K := by ring
    _ < T*T*M^2*T^K := by gcongr
    _ ≤ T*T*(T^(1+K*L))^2*T^K := by gcongr
    _ = _ := by
      conv_rhs => rw [pow_add,pow_add,mul_comm 2 (1+K*L),pow_mul]
      rw [sq T]

/-- All scalar hypotheses used after extracting the graph. -/
structure Room (D : Scene) (k s : ℕ) (T R M t : ℝ) : Prop where
  two : 2 ≤ T
  one : 1 ≤ R
  loss : 1 ≤ M
  card : 0 < D.U.card
  density : (D.U.card:ℝ)^(-t) ≤ 1/R
  scale : Scale D.X D.h D.Q
  enough : R ≤ width D.h D.Q
  long : (D.Q:ℝ)^5 * R ≤ 100 * D.h
  freq : 8*(M*R*D.Y^(k+1)) ≤ (D.X:ℝ)^s
  saving : 100*T*M*(1+8*(M*R)) < rate D.x s

theorem room_eventually (hb : 0 < b) (ht : 0 < t) (ha : 1 ≤ A)
    (hr : 0 < r) (k K L : ℕ) :
    ∀ᶠ D in scenes a b B C j,
      Room D k (max (r+1) (k+2)) (rate D.x r) ((rate D.x r)^K)
        (price A ((rate D.x r)^K) L) t := by
  let J := 2+2*(1+K*L)+K
  filter_upwards [scene_scale,(rate_tendsto hr).eventually_gt_atTop 900,
    (rate_tendsto hr).eventually_ge_atTop A,
    log_rad_tendsto.eventually_ge_atTop (J:ℝ),log_rad_tendsto.eventually_ge_atTop (K:ℝ),
    log_rad_tendsto.eventually_ge_atTop 1,rate_lt_Q hb (r+1),
    rate_card hb (r+1) ht,Q_five_rate hb (r+1)] with D hs hT₁ hT₂ hl hk hlog hq hc hlong
  let T := rate D.x r
  let R := T^K
  let M := price A R L
  have hT : 2 ≤ T := by change 900 < T at hT₁;linarith
  have hp : 1 ≤ T := by linarith
  have hR : 1 ≤ R := one_le_pow₀ hp
  have hM : 1 ≤ M := price_large ha hR
  have hR' : R ≤ rate D.x (r+1) := rate_nat_pow hk (zero_le_one.trans hlog) r
  have hu : 0 < D.U.card := by
    by_contra! hu'
    have hzero : D.U.card = 0 := Nat.eq_zero_of_le_zero hu'
    rw [hzero,Nat.cast_zero,Real.zero_rpow ht.ne'] at hc
    exact (rate_pos ..).not_ge hc
  have he : (D.U.card:ℝ)^(-t) ≤ 1/R := by
    rw [Real.rpow_neg (by positivity),one_div]
    exact inv_anti₀ (zero_lt_one.trans_le hR) (hR'.trans hc)
  have hh : (D.Q:ℝ)^5 * R ≤ D.h :=
    (mul_le_mul_of_nonneg_left hR' (by positivity)).trans hlong
  have hw : R ≤ width D.h D.Q := by
    rw [width,le_div_iff₀ hs.qpos,mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_self_pow₀ hs.one (by decide : 5 ≠ 0))
      (zero_le_one.trans hR)).trans hh
  have hsmall : 100*T*M*(1+8*(M*R)) < rate D.x (r+1) :=
    (price_bound hT₁ ha hT₂ K L).trans_le (rate_nat_pow hl (zero_le_one.trans hlog) r)
  refine ⟨hT,hR,hM,hu,he,hs,hw,hh.trans ?_,?_,hsmall.trans_le
    (rate_mono hlog (le_max_left _ _))⟩
  · linarith [Nat.cast_nonneg (α := ℝ) D.h]
  · have hm : 8*(M*R) ≤ (D.X:ℝ) := by
      have hm₁ : 1 ≤ 100*T*M := one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) hp) hM
      have hm₂ : 8*(M*R) ≤ 100*T*M*(1+8*(M*R)) := by
        exact (le_add_of_nonneg_left zero_le_one).trans
          (le_mul_of_one_le_left (by positivity) hm₁)
      exact hm₂.trans ((hsmall.trans hq).le.trans hs.qx)
    have hx : 1 ≤ (D.X:ℝ) := by exact_mod_cast hs.xpos
    have hy : D.Y ≤ (D.X:ℝ) :=
      div_le_self (Nat.cast_nonneg _) (one_le_mul_of_one_le_of_one_le (by norm_num)
        (by exact_mod_cast hs.pos : (1:ℝ) ≤ D.h))
    have hy' : 0 < D.Y := hs.ypos
    rw [← mul_assoc]
    refine (mul_le_mul hm (pow_le_pow_left₀ hy'.le hy (k+1)) (by positivity)
      (Nat.cast_nonneg _)).trans ?_
    rw [← pow_succ']
    exact pow_le_pow_right₀ hx (le_max_right _ _)

end Chowla.Abelian
end
end

-- Chowla.Horizontal.Variation
/-! # Freezing scalar polynomials on short integer intervals

The interpolation uses only integer sample values. Thus a horizontal
approximation on a block suffices, even without an ambient real window.
-/

noncomputable section

open Finset Polynomial
namespace Chowla.Horizontal
open PrimeTwist.Spectrum

variable {A h u : ℕ} {V Z : ℝ}

def slope (A : ℕ) (Z : ℝ) : ℝ :=
  ∑ i ∈ range (A+1), rowWeight A i * i * Z^(i-1)

theorem slope_nonneg (A : ℕ) (hZ : 0 ≤ Z) : 0 ≤ slope A Z :=
  sum_nonneg fun i _ => mul_nonneg (mul_nonneg (rowWeight_nonneg A i)
    (Nat.cast_nonneg _)) (pow_nonneg hZ _)

theorem eval_diff {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ i ∈ range (A+1), |P.eval (i:ℝ)| ≤ V)
    {x y : ℝ} (hx : |x| ≤ Z) (hy : |y| ≤ Z) :
    |P.eval x - P.eval y| ≤ slope A Z * V * |x-y| := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hP),eval_eq_sum_range' (Nat.lt_succ_of_le hP),
    ← sum_sub_distrib,slope,sum_mul,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => ?_)
  rw [← mul_sub,abs_mul]
  calc
    _ ≤ rowWeight A i * V * (|x-y| * i * Z^(i-1)) := by
      apply mul_le_mul (interpolate_coeff hP hv i) _ (abs_nonneg _)
        (mul_nonneg (rowWeight_nonneg _ _) hV)
      exact (abs_pow_sub_pow_le x y i).trans
        (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (le_max_of_le_left (abs_nonneg _)) (max_le hx hy) _) (by positivity))
    _ = _ := by ring

def freezeCost (A : ℕ) : ℝ :=
  (1 + slope A (2 * (A+1))) * (2 * (A+1))

theorem freezeCost_ge (A : ℕ) : 2 * ((A:ℝ)+1) ≤ freezeCost A := by
  apply le_mul_of_one_le_left (by positivity : 0 ≤ 2 * ((A:ℝ)+1))
  exact le_add_of_nonneg_right (slope_nonneg _ (by positivity))

theorem freezeCost_pos (A : ℕ) : 0 < freezeCost A :=
  (by positivity : 0 < 2 * ((A:ℝ)+1)).trans_le (freezeCost_ge _)

theorem osc_long {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hh : A+1 ≤ h) (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V)
    {n m : ℕ} (hn : n ∈ Ico u (u+h)) (hm : m ∈ Ico u (u+h)) :
    |P.eval (n:ℝ) - P.eval (m:ℝ)| * h ≤ freezeCost A * V * |(n:ℝ) - m| := by
  let a := h/(A+1)
  have ha : 0 < a := Nat.div_pos hh (Nat.succ_pos _)
  have ha' : 0 < (a:ℝ) := by exact_mod_cast ha
  have ha1 : a*(A+1) ≤ h := Nat.div_mul_le_self _ _
  have ha2 : h ≤ a*(2*(A+1)) := calc
    _ ≤ (a+1)*(A+1) :=
      (Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mp (Nat.lt_succ_self a) |>.le
    _ ≤ _ := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  let Q := P.comp (C (u:ℝ) + C (a:ℝ) * X)
  have hQ : Q.natDegree ≤ A := by
    have hd : (C (u:ℝ) + C (a:ℝ)*X).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
    exact natDegree_comp_le.trans ((Nat.mul_le_mul hP hd).trans (by simp))
  have hq : ∀ i ∈ range (A+1), |Q.eval (i:ℝ)| ≤ V := by
    intro i hi
    have hin : u+a*i ∈ Ico u (u+h) :=
      mem_Ico.mpr ⟨Nat.le_add_right _ _,Nat.add_lt_add_left
        ((Nat.mul_lt_mul_of_pos_left (mem_range.mp hi) ha).trans_le ha1) u⟩
    simpa [Q,eval_comp] using hv _ hin
  let Z : ℝ := 2*((A:ℝ)+1)
  have hZ : (h:ℝ) ≤ a*Z := by unfold Z; exact_mod_cast ha2
  let v := fun n : ℕ => ((n:ℝ)-u)/a
  have vb (n : ℕ) (hn : n ∈ Ico u (u+h)) : |v n| ≤ Z := by
    obtain ⟨hl,hr⟩ := mem_Ico.mp hn
    have h₁ : (u:ℝ) ≤ n := by exact_mod_cast hl
    have h₂ : (n:ℝ) < (u:ℝ)+h := by exact_mod_cast hr
    rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr h₁) ha'.le),div_le_iff₀ ha']
    linarith
  have ve (n : ℕ) : Q.eval (v n) = P.eval (n:ℝ) := by
    simp only [Q,v,eval_comp,eval_add,eval_mul,eval_C,eval_X]
    congr 1
    field_simp
    ring
  have e := eval_diff hQ hV hq (vb _ hn) (vb _ hm)
  have eq : |v n - v m| = |(n:ℝ) - m|/a := by
    rw [show v n - v m = ((n:ℝ) - m)/a by unfold v; ring,abs_div,abs_of_pos ha']
  rw [ve,ve,eq] at e
  have hs := slope_nonneg A (by unfold Z; positivity : 0 ≤ Z)
  calc
    _ ≤ (slope A Z * V * (|(n:ℝ) - m|/a)) * (a*Z) :=
      mul_le_mul e hZ (by positivity) (by positivity)
    _ = slope A Z * Z * V * |(n:ℝ) - m| := by field_simp
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      apply mul_le_mul_of_nonneg_right _ hV
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (by unfold Z; positivity : 0 ≤ Z)

theorem oscillation {P : ℝ[X]} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V)
    {n m : ℕ} (hn : n ∈ Ico u (u+h)) (hm : m ∈ Ico u (u+h)) :
    |P.eval (n:ℝ) - P.eval (m:ℝ)| * h ≤ freezeCost A * V * |(n:ℝ) - m| := by
  by_cases hh : A+1 ≤ h
  · exact osc_long hP hh hV hv hn hm
  by_cases he : n = m
  · simp [he]
  have h1 : 1 ≤ |(n:ℝ) - m| := by
    rcases lt_or_gt_of_ne he with hl | hl
    · have hi : (n:ℝ)+1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hl
      rw [abs_of_nonpos (by linarith)]
      linarith
    · have hi : (m:ℝ)+1 ≤ n := by exact_mod_cast Nat.succ_le_of_lt hl
      rw [abs_of_nonneg (by linarith)]
      linarith
  have hh' : (h:ℝ) ≤ (A:ℝ)+1 := by exact_mod_cast (lt_of_not_ge hh).le
  calc
    _ ≤ (V+V) * h :=
      mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add (hv _ hn) (hv _ hm)))
        (Nat.cast_nonneg _)
    _ = (2*(h:ℝ))*V := by ring
    _ ≤ freezeCost A * V := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 2)).trans (freezeCost_ge A)) hV
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (freezeCost_pos _).le hV) h1

end Chowla.Horizontal
end

-- Chowla.Horizontal.Bucket
/-! # Cutting a block into uniform time cells -/

noncomputable section

open Finset Polynomial
namespace Chowla.Horizontal

variable {J u h l r i : ℕ}

def bucket (u h J n : ℕ) : ℕ := ((n-u)*J)/h

theorem bucket_mono (u h J : ℕ) : Monotone (bucket u h J) :=
  fun _ _ he => Nat.div_le_div_right (Nat.mul_le_mul_right J (Nat.sub_le_sub_right he u))

theorem bucket_lt {n : ℕ} (hJ : 0 < J) (hn : n ∈ Ico u (u+h)) :
    bucket u h J n < J := by
  obtain ⟨ha,hb⟩ := mem_Ico.mp hn
  rw [bucket,Nat.div_lt_iff_lt_mul (by omega : 0 < h),mul_comm J]
  exact Nat.mul_lt_mul_of_pos_right (by omega) hJ

theorem bucket_width {n m : ℕ} (hn : n ∈ Ico u (u+h)) (hm : m ∈ Ico u (u+h))
    (he : bucket u h J n = bucket u h J m) :
    |(n:ℝ)-m| * J ≤ h := by
  obtain ⟨hna,hnb⟩ := mem_Ico.mp hn
  obtain ⟨hma,hmb⟩ := mem_Ico.mp hm
  have hh : 0 < h := by omega
  let i := bucket u h J n
  have aux (a : ℕ) (ha : u ≤ a) (hb : bucket u h J a = i) :
      (i:ℝ)*h ≤ ((a:ℝ)-u)*J ∧ ((a:ℝ)-u)*J < ((i:ℝ)+1)*h := by
    rw [← Nat.cast_sub ha]
    constructor
    · exact_mod_cast (Nat.le_div_iff_mul_le hh).mp hb.ge
    · exact_mod_cast (Nat.div_lt_iff_lt_mul hh).mp (hb.trans_lt (Nat.lt_succ_self _))
  have h₁ := aux n hna rfl
  have h₂ := aux m hma he.symm
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) J),← abs_mul,abs_le]
  constructor <;> linarith

theorem bucket_interval (hL : u ≤ l) (_hR : l ≤ r) (hT : r ≤ u+h) (J i : ℕ) :
    ∃ l' r' : ℕ, u ≤ l' ∧ l' ≤ r' ∧ r' ≤ u+h ∧
      ∀ n, n ∈ Ico l' r' ↔ n ∈ Ico l r ∧ bucket u h J n = i := by
  let I := (Ico l r).filter (fun n => bucket u h J n = i)
  by_cases hi : I.Nonempty
  · let a := I.min' hi
    let b := I.max' hi
    obtain ⟨ha,ha'⟩ := mem_filter.mp (show a ∈ I from min'_mem I hi)
    obtain ⟨hb,hb'⟩ := mem_filter.mp (show b ∈ I from max'_mem I hi)
    have hab : a ≤ b := min'_le I _ (max'_mem I hi)
    rw [mem_Ico] at ha hb
    refine ⟨a,b+1,by omega,by omega,by omega,fun n => ?_⟩
    constructor
    · intro hn
      obtain ⟨h₁,h₂⟩ := mem_Ico.mp hn
      refine ⟨mem_Ico.mpr ⟨by omega,by omega⟩,le_antisymm ?_ ?_⟩
      · exact (bucket_mono u h J (Nat.le_of_lt_succ h₂)).trans_eq hb'
      · exact ha'.symm.trans_le (bucket_mono u h J h₁)
    · intro hn
      have hn' : n ∈ I := mem_filter.mpr hn
      exact mem_Ico.mpr ⟨min'_le I n hn',Nat.lt_succ_of_le (le_max' I n hn')⟩
  · refine ⟨u,u,le_rfl,le_rfl,Nat.le_add_right _ _,fun n => ?_⟩
    exact iff_of_false (by simp) (fun hn => hi ⟨n,mem_filter.mpr hn⟩)

theorem freeze {P : ℝ[X]} {A : ℕ} {V δ : ℝ} (hP : P.natDegree ≤ A)
    (hV : 0 ≤ V) (hv : ∀ n ∈ Ico u (u+h), |P.eval (n:ℝ)| ≤ V)
    (hδ : 0 < δ) (hcost : freezeCost A * V ≤ δ * J)
    (i : ℕ) :
    ∃ c : ℝ, |c| ≤ V ∧ ∀ n ∈ Ico u (u+h), bucket u h J n = i →
      |P.eval (n:ℝ) - c| ≤ δ := by
  by_cases hi : ∃ m ∈ Ico u (u+h), bucket u h J m = i
  · obtain ⟨m,hm,he⟩ := hi
    refine ⟨_,hv m hm,fun n hn hn' => ?_⟩
    have hw := bucket_width hn hm (hn'.trans he.symm)
    have hh : (0:ℝ) < h := by
      rw [mem_Ico] at hm
      exact_mod_cast (by omega : 0 < h)
    apply le_of_mul_le_mul_right _ hh
    calc
      _ ≤ freezeCost A * V * |(n:ℝ) - m| := oscillation hP hV hv hn hm
      _ ≤ δ * J * |(n:ℝ) - m| :=
        mul_le_mul_of_nonneg_right hcost (abs_nonneg _)
      _ = δ * (|(n:ℝ)-m| * J) := by ring
      _ ≤ δ * h := mul_le_mul_of_nonneg_left hw hδ.le
  · exact ⟨0,by simpa using hV,fun n hn he => False.elim (hi ⟨n,hn,he⟩)⟩

end Chowla.Horizontal
end

-- Chowla.Entropy.BandMean
/-! # Weighted mixtures of top prime bands -/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Entropy.Haar

variable {ι : Type*} [Fintype ι]

/-- The atom of a prime in the mixture of uniform prime bands. -/
def atom (w : ι → ℝ) (P : ι → ℕ) (p : ℕ) : ℝ :=
  ∑ i, w i * (𝔼 q ∈ primes (P i), if q = p then (1 : ℝ) else 0)

theorem atom_nonneg {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (P : ι → ℕ) (p : ℕ) :
    0 ≤ atom w P p :=
  sum_nonneg fun i _ => mul_nonneg (hw i)
    (expect_nonneg fun q _ => by split <;> norm_num)

theorem atom_sum {T : Finset ℕ} (w : ι → ℝ) {P : ι → ℕ}
    (hT : ∀ i, primes (P i) ⊆ T) (f : ℕ → ℝ) :
    (∑ p : T, atom w P p.val * f p.val) = ∑ i, w i * (𝔼 q ∈ primes (P i), f q) := by
  rw [sum_coe_sort T (fun p => atom w P p * f p)]
  simp only [atom, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← mul_sum]
  congr 1
  simp only [expect_mul, ite_mul, one_mul, zero_mul]
  rw [← expect_sum_comm]
  refine expect_congr rfl fun q hq => ?_
  simp [hT i hq]

/-- Erasure of the top mark follows from a bound on mixture atoms. -/
theorem variance_bands {M : ℕ} [NeZero M] {P : ι → ℕ}
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hne : ∀ i, (primes (P i)).Nonempty)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    {δ : ℝ} (hδ : ∀ p, atom w P p * p ≤ δ) :
    mean M (fun z => ((∑ i, w i * markMean (P i) 0 z) - 1)^2) ≤ δ := by
  let T := univ.biUnion (fun i => primes (P i))
  have hT (i : ι) : primes (P i) ⊆ T := fun _ hp => mem_biUnion.mpr ⟨i, mem_univ _, hp⟩
  have hsum : ∑ p : T, atom w P p.val = 1 := by
    simpa only [mul_one, expect_const (hne _), hn] using atom_sum w hT (fun _ => 1)
  have hp (p : ℕ) (h : p ∈ T) : Nat.Prime p := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact (mem_primes.mp hi).2
  have hdiv (p : ℕ) (h : p ∈ T) : p ∣ M := by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp h
    exact hd i p hi
  have he (z : ℕ) : ∑ i, w i * markMean (P i) 0 z =
      ∑ p : T, atom w P p.val * Erase.mark p.val z :=
    (atom_sum w hT (fun p => Erase.mark p z)).symm
  simp only [he]
  exact variance_primes M hp hdiv (fun p => atom_nonneg hw P p.val) hsum
    (fun p => hδ p.val)

/-- Earlier bins may affect the scale in an arbitrary way within the
stated factor-two window. -/
theorem variance_last {M : ℕ} [NeZero M] (s : Slot) (P : ι × s.Label → ℕ)
    (X : ι → ℝ) (hX : ∀ j, 1 ≤ X j)
    (hx : ∀ j i, (200 : ℝ)^4 * 2 ≤ (s.bin i).x ∧ X j ≤ (s.bin i).x)
    (hP : ∀ j i, (P (j,i) : ℝ) ≤ X j * (s.bin i).x ∧
      X j * (s.bin i).x < 2 * (P (j,i) : ℝ))
    (hd : ∀ i, ∀ p ∈ primes (P i), p ∣ M)
    (hne : ∀ i, (primes (P i)).Nonempty)
    {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1) :
    mean M (fun z => ((∑ i, (w i.1 * s.prior i.2) * markMean (P i) 0 z) - 1)^2)
      ≤ 512 / s.V := by
  refine variance_bands hd hne (fun i => mul_nonneg (hw i.1) (s.prior_nonneg i.2)) ?_ ?_
  · simp only [Fintype.sum_prod_type, ← mul_sum, s.prior_sum, mul_one, hn]
  intro p
  simp only [atom, Fintype.sum_prod_type, mul_assoc, ← mul_sum]
  rw [sum_mul]
  apply le_trans _ (show (∑ j, w j * (512 / s.V)) ≤ 512 / s.V by rw [← sum_mul, hn, one_mul])
  refine sum_le_sum fun j _ => ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (Bins.top_prime_atom s (fun i => P (j,i)) (hX j) (hx j) (hP j) p) (hw j)

end Chowla.Entropy.Haar
end
end

-- Chowla.Sample.LastVariance
/-! # Removing the last slot from the actual prior -/

noncomputable section
open Filter Real Finset
noncomputable section
namespace Chowla.Sample.Schedule
open Chowla.Entropy Chowla.Law
open Chowla.Entropy.StageBins (Label chosen)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → Slot) (i : ι)

/-- Keep all earlier bins as the first component and expose one final bin. -/
def lastSplit : Label s ≃ Label (fun j : {j // j ≠ i} => s j) × (s i).Label :=
  (Equiv.piSplitAt i (fun j => (s j).Label)).trans (Equiv.prodComm ..)

private theorem extract (f : ι → ℝ) :
    (∏ x, f x) = (∏ x : {j // j ≠ i}, f x) * f i := by
  rw [← Finset.prod_subtype (p := fun j => j ≠ i) (univ.erase i) (by simp)]
  exact (prod_erase_mul _ _ (mem_univ i)).symm

theorem lastSplit_prior (x : Label s) : StageBins.prior s x =
    StageBins.prior (fun j : {j // j ≠ i} => s j) (lastSplit s i x).1 *
      (s i).prior (lastSplit s i x).2 :=
  extract i fun j => (s j).prior (x j)

theorem lastSplit_X (x : Label s) : Fixed.X (chosen s x) =
    Fixed.X (chosen (fun j : {j // j ≠ i} => s j) (lastSplit s i x).1) *
    ((s i).bin (lastSplit s i x).2).x :=
  extract i fun j => ((s j).bin (x j)).x

theorem lastSplit_variance {M : ℕ} [NeZero M] (P : Label s → ℕ)
    (hx : ∀ (b : Label (fun j : {j // j ≠ i} => s j)) (c : (s i).Label),
      (200 : ℝ)^4 * 2 ≤ ((s i).bin c).x ∧
      Fixed.X (chosen (fun j : {j // j ≠ i} => s j) b) ≤ ((s i).bin c).x)
    (hP : ∀ b, (P b:ℝ) ≤ Fixed.X (chosen s b) ∧ Fixed.X (chosen s b) < 2 * (P b:ℝ))
    (hd : ∀ b, ∀ p ∈ primes (P b), p ∣ M)
    (hne : ∀ b, (primes (P b)).Nonempty) :
    Haar.mean M (fun z => ((∑ b, StageBins.prior s b * markMean (P b) 0 z) - 1)^2) ≤
      512 / (s i).V := by
  let r := fun j : {j // j ≠ i} => s j
  let e := lastSplit s i
  let f := fun b : Label r => Fixed.X (chosen r b)
  have hf (b : Label r) : 1 ≤ f b := one_le_prod₀ fun j _ => (chosen r b j).hx
  have ht (b : Label r) (c : (s i).Label) :
      (P (e.symm (b,c)):ℝ) ≤ f b * ((s i).bin c).x ∧
      f b * ((s i).bin c).x < 2 * (P (e.symm (b,c)):ℝ) := by
    have h := hP (e.symm (b,c))
    rw [lastSplit_X s i] at h
    simp only [e,Equiv.apply_symm_apply] at h
    exact h
  have hw (z : ℕ) : (∑ b, StageBins.prior s b * markMean (P b) 0 z) =
      ∑ b : Label r × (s i).Label, (StageBins.prior r b.1 * (s i).prior b.2) *
        markMean (P (e.symm b)) 0 z := by
    refine Fintype.sum_equiv e _ _ fun b => ?_
    rw [Equiv.symm_apply_apply,lastSplit_prior s i]
  simp only [hw]
  exact Haar.variance_last (s i) (fun x => P (e.symm x)) f hf hx ht
    (fun x => hd _) (fun x => hne _) (StageBins.prior_nonneg r) (StageBins.prior_sum r)

namespace Large
variable {Q : ℕ} (a : Large Q)
include a

theorem suffix_variance (g : Bins.Supply Q) {M : ℕ} [NeZero M]
    (hd : ∀ b, ∀ p ∈ primes (g.factor (h Q) (m Q-h Q) b), p ∣ M)
    (hne : ∀ b, (primes (g.factor (h Q) (m Q-h Q) b)).Nonempty) :
    Haar.mean M (fun z => ((∑ b, StageBins.prior (g.segment (h Q) (m Q-h Q)) b *
      markMean (g.factor (h Q) (m Q-h Q) b) 0 z) - 1)^2) ≤ 1 / u Q := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image univ (offset Q)
    (show (univ : Finset (Tail Q)).Nonempty from Finset.card_pos.mp
      (by rw [card_univ]; exact lt_of_lt_of_le (by decide) a.card_tail))
  let t := fun j : {j // j ≠ i} => offset Q j
  have ht : Function.Injective t := (offset_injective Q).comp Subtype.val_injective
  have hlt (j : {j // j ≠ i}) : t j < offset Q i :=
    lt_of_le_of_ne (hi j (mem_univ _)) ((offset_injective Q).ne j.property)
  apply le_trans (lastSplit_variance (g.segment (h Q) (m Q-h Q)) i _
    (g.last_dominates t ht hlt) (fun b => ⟨(a.suffix_band g b).lo,(a.suffix_band g b).hi⟩)
    hd hne)
  have hu := a.uq
  have hn := a.nq
  have h₁ : 512 * u Q ≤ (n Q:ℝ)^6 := by
    have h₂ : 512 ≤ u Q ^ 5 := by linarith only [pow_le_pow_left₀ (by norm_num) a.hu 5]
    apply le_trans _ (pow_le_pow_left₀ hu.le a.nlo 6)
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_right h₂ hu.le
  rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) (suffix_volume g i)) hu,one_mul]
  exact h₁.trans (suffix_volume g i)

end Large
end Chowla.Sample.Schedule
end
end

-- Chowla.Prefix.Pooling
/-! # Pooling on one period for every suffix

The period below is used for integration only. In particular, no residue
from the other suffixes occurs in the stored word at a selected suffix.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

open Chowla.Entropy Chowla.Sample.Schedule Filter Real
open Chowla.Entropy.StageBins (Label chosen prior)
namespace Scheduled

variable {Q N : ℕ} {δ ξ ε : ℝ} {cut : Cut}
    {s : Bins.Supply Q} (a : Ready N Q ε) (x : Ascent.Books s cut δ)

theorem suffix_coprime (hQ : Large Q) (s : Bins.Supply Q) :
    (3 * cutoff Q).factorial.Coprime (StageBins.q (later s)) := by
  refine Nat.Coprime.prod_right fun i _ => Nat.Coprime.prod_right fun l _ =>
    Nat.Coprime.prod_right fun p hp => ?_
  obtain ⟨j⟩ := (inferInstance : Nonempty (Ascent.Post s))
  let j' : Ascent.Post s := Function.update j i l
  have hmem : p ∈ (chosen (later s) j' i).S := by
    have he : j' i = l := Function.update_self _ _ _
    rw [chosen, he]
    exact hp
  have hn := suffix_large hQ s j' p (mem_biUnion.mpr ⟨i,mem_univ i,hmem⟩)
  exact ((((later s i).bin l).hp p hp).coprime_factorial_of_lt hn).symm

/-- There is a common multiple of the old modulus, all suffix moduli and
all the prime bands. Sharing this multiple does not require the bands
for different suffixes to be disjoint. -/
theorem common_period (s : Bins.Supply Q) :
    ∃ M : ℕ, 0 < M ∧ (3*cutoff Q).factorial ∣ M ∧ StageBins.q (later s) ∣ M ∧
    ∀ j, ∀ p ∈ primes (Ascent.P s j), p ∣ M := by
  let D := (3*cutoff Q).factorial * StageBins.q (later s)
  let F := fun j => (2 * Ascent.P s j).factorial
  have hd : 0 < D := Nat.mul_pos (Nat.factorial_pos _) (StageBins.q_pos _)
  refine ⟨D * ∏ j, F j, Nat.mul_pos hd (prod_pos (fun j _ => Nat.factorial_pos _)),
    (dvd_mul_right _ _).trans (dvd_mul_right D _),
    (dvd_mul_left _ _).trans (dvd_mul_right D _), ?_⟩
  intro j p hp
  have hf : p ∣ F j :=
    Nat.dvd_factorial (mem_primes.mp hp).2.pos (mem_primes.mp hp).1.2.le
  exact (hf.trans (dvd_prod_of_mem F (mem_univ _))).trans (dvd_mul_left _ D)

include a x in
theorem Ready.band_ne (j : Ascent.Post s) : (primes (Ascent.P s j)).Nonempty := by
  have hc := a.comparison _ _ x.seed.capLo x.seed.capHi (cutoff_band a.large s j)
    (a.large.suffix_max s j)
  have hk : 0 < cutoff Q := (show 0 < 200 by decide).trans_le hc.length
  exact card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (lt_of_lt_of_le (by positivity) hc.band_card))

include a in
theorem Ready.pool_prefix (hξ : 0 < ξ) (hu : 1 / u Q ≤ ξ^2)
    {Y : Obs} (hy : UnitBound Y) (b : Ascent.Pre s) :
    (∑ j, prior (later s) j * Ascent.err cut (128*Ascent.T s b) Y
      (Rows.lowerW (chosen (later s) j) (Ascent.old s x.A x.U x.V b) (Ascent.P s j))
      (x.lower b)) ≤
    4 * Ascent.err cut (128*Ascent.T s b) Y (Ascent.old s x.A x.U x.V b) (x.lower b) +
      12 * ξ := by
  obtain ⟨M,hM,hm,hq,hd⟩ := common_period s
  have : NeZero M := ⟨hM.ne'⟩
  have hc (j) (p) (hp : p ∈ primes (Ascent.P s j)) : (3*cutoff Q).factorial.Coprime p :=
    ((mem_primes.mp hp).2.coprime_factorial_of_lt
      ((top a.large.ranges (cutoff_band a.large s j)).trans_le (mem_primes.mp hp).1.1)).symm
  have htop := a.large.suffix_variance s hd (a.band_ne x)
  obtain ⟨j⟩ := (inferInstance : Nonempty (Ascent.Post s))
  let G := scale a.large s (cutoff_band a.large s j)
  have ht : 0 < 128 * Ascent.T s b := Nat.mul_pos (by decide) (G.time_pos b)
  have hh : 0 < Ascent.H s b := (G.time_pos b).trans_le (G.time_le b)
  have h := Rows.pooled_lower cut (Ascent.P s) (a.large.suffix_separate s) hm hq
    (suffix_coprime a.large s) (G.W_period (ofWeights x.seed) b)
    ((G.family (ofWeights x.seed)).W_nonneg b) (G.W_mean_le (ofWeights x.seed) hm b)
    hd hc (a.large.suffix_error s) htop hy ht hh (x.lower b)
  exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    ((Real.sqrt_le_iff).mpr ⟨hξ.le,hu⟩) (by norm_num)))

include a x in
theorem Ready.books_candidate {τ : ℝ} (hε : 0 < ε) (hδ : δ ≤ ε)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1) (hK : 1 / (cutoff Q:ℝ) ≤ ξ)
    (hu : 1 / u Q ≤ ξ^2) (hs : 480 * rho Q (h Q) * radius Q ≤ ξ^3) (hτ : 0 < τ)
    (he : 250000 * (128 * (4 * ((e Q δ (h Q))^2 + τ) + 12*ξ) +
      128 * ((e Q δ (m Q))^2 + τ) + ξ) ≤ ε^2 / 8192) :
    Combine.Candidate cut ε N (ε^2/8192) := by
  apply a.select_books x hε hδ hξ hξ' hK hs
  filter_upwards [Ascent.eventually_unit cut, x.lower_err τ hτ, x.upper_err τ hτ]
    with Y hy hl hr
  exact (Rows.pooled_prices x Y ξ (a.pool_prefix x hξ hu hy) hl hr).trans he

end Scheduled

end Chowla.Prefix
end
end

-- Chowla.Prefix.Ordinary
/-! # Recovery on ordinary cutoffs

At each target accuracy choose the initial scale, then the two simultaneous
dictionaries, then a single prime band. The resulting ordinary prediction
has an unweighted sliding dictionary of the required size.
-/

noncomputable section
noncomputable section
open Finset Chowla.Law
open scoped BigOperators
namespace Chowla.Prefix

theorem common_band (cut : Cut) : Combine.Supply cut := by
  intro ε hε N
  obtain ⟨Q, ξ, δ, τ, a, hξ, hξ', hK, hu, hs, _, hδ, hseed, hτ, he⟩ :=
    Sample.Schedule.select cut N hε
  obtain ⟨s⟩ := Bins.Supply.exists_supply a.large.ranges
  obtain ⟨x⟩ := Ascent.books s cut a.large hseed
  exact a.books_candidate x hε hδ hξ hξ' hK hu hs hτ he

theorem ordinary_recovery (u : Cut) : Law.Recovery u :=
  Combine.recovery (common_band u)

end Chowla.Prefix
end
end

-- Chowla.Pair.Slice
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open scoped BigOperators

/-- A nonempty residue class in an interval, indexed from its first point. -/
theorem slice {S : Finset ℕ} {m r : ℕ} (hm : 0 < m)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    (hs : (S.filter fun t => t % m = r).Nonempty) :
    ∃ B n : ℕ, B ∈ S ∧ 0 < n ∧ B + m*(n-1) ∈ S ∧
      S.filter (fun t => t % m = r) = (range n).image (fun i => B+m*i) := by
  let T := S.filter fun t => t % m = r
  let B := T.min' hs
  let C := T.max' hs
  have hb : B ∈ T := T.min'_mem hs
  have hc : C ∈ T := T.max'_mem hs
  have hB := mem_filter.mp hb
  have hC := mem_filter.mp hc
  have hbc : B ≤ C := T.min'_le _ hc
  have hmem (i : ℕ) (hi : i ≤ (C-B)/m) : B+m*i ∈ T := by
    have hu := (Nat.le_div_iff_mul_le hm).mp hi
    rw [mul_comm] at hu
    refine mem_filter.mpr ⟨hS B hB.1 C hC.1 _ (by omega) (by omega),?_⟩
    simpa [Nat.add_mul_mod_self_left] using hB.2
  refine ⟨B,(C-B)/m + 1,hB.1,Nat.succ_pos _,?_,?_⟩
  · simpa only [Nat.add_sub_cancel] using (mem_filter.mp (hmem ((C-B)/m) le_rfl)).1
  ext t
  constructor
  · intro ht
    have hl : B ≤ t := T.min'_le _ ht
    have hu : t ≤ C := T.le_max' _ ht
    have hd : m ∣ t-B := (Nat.modEq_iff_dvd' hl).mp
      (hB.2.trans (mem_filter.mp ht).2.symm)
    refine mem_image.mpr ⟨(t-B)/m,mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (Nat.sub_le_sub_right hu _))),?_⟩
    rw [Nat.mul_div_cancel' hd]
    omega
  · intro ht
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ht
    exact hmem i (Nat.le_of_lt_succ (mem_range.mp hi))

/-- Removing a bounded periodic factor costs only the period; no interval
endpoints are rounded, and the center is in the original interval. -/
theorem strip {S : Finset ℕ} {m : ℕ} (hm : 0 < m)
    (hS : ∀ a ∈ S, ∀ b ∈ S, ∀ c, a ≤ c → c ≤ b → c ∈ S)
    {ψ F : ℕ → ℂ} (hψ : Function.Periodic ψ m) (hψ' : ∀ i, ‖ψ i‖ ≤ 1)
    {v : ℝ} (hv : 0 < v) (hh : v ≤ ‖∑ i ∈ S, ψ i * F i‖) :
    ∃ B n : ℕ, B ∈ S ∧ 0 < n ∧ B + m*(n-1) ∈ S ∧
      v ≤ m * ‖∑ i ∈ range n, F (B+m*i)‖ := by
  let t (r : ℕ) := ∑ i ∈ S with i % m = r, ψ i * F i
  have eq : ∑ r ∈ range m, t r = ∑ i ∈ S, ψ i * F i :=
    sum_fiberwise_of_maps_to (fun i _ => mem_range.mpr (Nat.mod_lt i hm)) _
  obtain ⟨r,_,hr⟩ := exists_max_image (range m) (fun j => ‖t j‖)
    ⟨0,mem_range.mpr hm⟩
  have hvt : v ≤ m * ‖t r‖ := calc
    _ ≤ ‖∑ r ∈ range m, t r‖ := eq.symm ▸ hh
    _ ≤ ∑ j ∈ range m, ‖t j‖ := norm_sum_le _ _
    _ ≤ ∑ _ ∈ range m, ‖t r‖ := sum_le_sum hr
    _ = _ := by simp
  have hs : (S.filter fun i => i % m = r).Nonempty := by
    by_contra! h
    simp [t,h] at hvt
    exact hv.not_ge hvt
  obtain ⟨B,n,hB,hn,hC,hT⟩ := slice hm hS hs
  refine ⟨B,n,hB,hn,hC,hvt.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))⟩
  have h₁ : t r = ψ B * ∑ i ∈ range n, F (B+m*i) := by
    unfold t
    rw [hT,sum_image, mul_sum]
    · apply sum_congr rfl
      intro i _
      have h := hψ.nat_mul i B
      rw [Nat.cast_id,mul_comm i m] at h
      rw [h]
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel he)
  rw [h₁,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hψ' B)

end Chowla.Pair
end
end

-- Chowla.Pair.Cofactor
noncomputable section
noncomputable section
open Finset
namespace Chowla.Pair

open scoped ComplexConjugate BigOperators
open MarkedGraph Real

/-- A cutoff test with one periodic multiplier.  This part of the
comparison does not need information about nilmanifolds. -/
def Cutoff (h : ℕ) (r : ℝ) (u : ℕ) (f A : ℕ → ℂ) : Prop :=
  ∃ l t m : ℕ, u ≤ l ∧ l ≤ t ∧ t ≤ u+h ∧ 0 < m ∧ (m:ℝ) ≤ exp r ∧
    ∃ ψ : ℕ → ℂ, Function.Periodic ψ m ∧ (∀ n, ‖ψ n‖ ≤ 1) ∧
      ∀ n, f n = if n ∈ Ico l t then ψ n * A n else 0

/-- Dilate the two endpoints, pass to their intersection, and strip
the two multipliers at once. Both physical origins stay in their blocks. -/
theorem cofactor {h u v p q N : ℕ} {Q r w : ℝ}
    {f g A D : ℕ → ℂ} (hf : Cutoff h r u f A) (hg : Cutoff h r v g D)
    (hQ : 0 < Q) (hq : Q ≤ q) (hH : 1 ≤ width h Q)
    (hw : 0 < w) (he : w ≤ ‖overlap N f g p q‖) :
    ∃ b m n : ℕ, u ≤ q*b ∧ q*b < u+h ∧ v ≤ p*b ∧ p*b < v+h ∧
      0 < m ∧ (m:ℝ) ≤ exp (2*r) ∧ 0 < n ∧ (n:ℝ) ≤ 2 * width h Q ∧
      w ≤ m * ‖∑ i ∈ range n, pair A D p q (b+m*i)‖ := by
  obtain ⟨l,t,k,hl,_,ht,hk,hk',ψ,hψ,hψ',hψf⟩ := hf
  obtain ⟨l',t',k',hl',_,ht',hK,hK',φ,hφ,hφ',hφg⟩ := hg
  let keep := fun a : ℕ => q*a ∈ Ico l t ∧ p*a ∈ Ico l' t'
  let S := (range N).filter keep
  let m := k*k'
  let χ := fun a : ℕ => ψ (q*a) * conj (φ (p*a))
  have hχ : Function.Periodic χ m := by
    intro a
    have h₁ := hψ.nat_mul (q*k') (q*a)
    have h₂ := hφ.nat_mul (p*k) (p*a)
    rw [Nat.cast_id, show q*k'*k = q*m by unfold m; ring] at h₁
    rw [Nat.cast_id, show p*k*k' = p*m by unfold m; ring] at h₂
    unfold χ
    rw [Nat.mul_add,Nat.mul_add,h₁,h₂]
  have hχ' (a : ℕ) : ‖χ a‖ ≤ 1 := by
    unfold χ
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hψ' _)).trans (hφ' _)
  have hS (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) (c : ℕ)
      (hac : a ≤ c) (hcb : c ≤ b) : c ∈ S := by
    obtain ⟨_,ha₁,ha₂⟩ := mem_filter.mp ha
    obtain ⟨hb,hb₁,hb₂⟩ := mem_filter.mp hb
    exact mem_filter.mpr ⟨mem_range.mpr (hcb.trans_lt (mem_range.mp hb)),
      mem_Ico.mpr ⟨(mem_Ico.mp ha₁).1.trans (Nat.mul_le_mul_left _ hac),
        (Nat.mul_le_mul_left _ hcb).trans_lt (mem_Ico.mp hb₁).2⟩,
      mem_Ico.mpr ⟨(mem_Ico.mp ha₂).1.trans (Nat.mul_le_mul_left _ hac),
        (Nat.mul_le_mul_left _ hcb).trans_lt (mem_Ico.mp hb₂).2⟩⟩
  have hsum : overlap N f g p q = ∑ i ∈ S, χ i * pair A D p q i := by
    unfold S overlap
    rw [sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases h₁ : q*a ∈ Ico l t <;> by_cases h₂ : p*a ∈ Ico l' t' <;>
      simp [pair,hψf,hφg,h₁,h₂,χ]
    ring
  rw [hsum] at he
  have hm : 0 < m := Nat.mul_pos hk hK
  obtain ⟨b,n,hb,hn,hc,hs⟩ := strip hm hS hχ hχ' hw he
  have hbq := mem_Ico.mp (mem_filter.mp hb).2.1
  have hbp := mem_Ico.mp (mem_filter.mp hb).2.2
  refine ⟨b,m,n,hl.trans hbq.1,hbq.2.trans_le ht,hl'.trans hbp.1,hbp.2.trans_le ht',
    hm,?_,hn,?_,hs⟩
  · rw [show m = k*k' from rfl,Nat.cast_mul,two_mul,exp_add]
    exact mul_le_mul hk' hK' (Nat.cast_nonneg _) (exp_pos _).le
  · have hcq := (mem_Ico.mp (mem_filter.mp hc).2.1).2.trans_le ht
    have hi : q * (n-1) ≤ h := by
      have h₁ := hl.trans hbq.1
      have h₂ := Nat.mul_le_mul_left q (Nat.le_mul_of_pos_left (n-1) hm)
      rw [Nat.mul_add] at hcq
      omega
    have hz : ((n-1:ℕ):ℝ) ≤ width h Q := by
      apply (le_div_iff₀ hQ).mpr
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hq (Nat.cast_nonneg _)).trans (by exact_mod_cast hi)
    rw [Nat.cast_sub (by omega),Nat.cast_one] at hz
    linarith

/-- Conversion from raw edge weight to a bias on a sufficiently long
progression. The logarithmic losses include both periods. -/
theorem density {n m : ℕ} {r R H δ : ℝ} (hr : 1 ≤ r) (hR : 4*r ≤ R)
    (hδ : exp (-r) ≤ δ) (hH : 0 < H) (hm : (m:ℝ) ≤ exp (2*r))
    (hn : 0 < n) (hu : (n:ℝ) ≤ 2*H) {F : ℕ → ℂ} (hF : ∀ i, ‖F i‖ ≤ 1)
    (hh : δ * H ≤ m * ‖∑ i ∈ range n, F i‖) :
    (m:ℝ) ≤ exp R ∧ exp (-R)*H ≤ n ∧ (n:ℝ) ≤ exp R*H ∧
    exp (-R) ≤ ‖𝔼 i ∈ range n, F i‖ := by
  have h₂ : 2 ≤ exp r := by linarith [add_one_le_exp r]
  have h₃ : exp (-3*r)*H ≤ ‖∑ i ∈ range n, F i‖ := by
    apply le_of_mul_le_mul_left _ (exp_pos (2*r))
    rw [← mul_assoc,← exp_add,show 2*r + -3*r = -r by ring]
    exact (mul_le_mul_of_nonneg_right hδ hH.le).trans
      (hh.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _)))
  refine ⟨hm.trans (exp_le_exp.mpr (by linarith)), ?_,
    hu.trans (mul_le_mul_of_nonneg_right (h₂.trans (exp_le_exp.mpr (by linarith))) hH.le),?_⟩
  · calc
      _ ≤ exp (-3*r)*H := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hH.le
      _ ≤ ‖∑ i ∈ range n, F i‖ := h₃
      _ ≤ ∑ i ∈ range n, ‖F i‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ range n, (1:ℝ) := sum_le_sum (fun i _ => hF i)
      _ = _ := by simp
  · rw [expect_eq_sum_div_card,norm_div,card_range,Complex.norm_natCast]
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ exp (-R)*(exp r*H) := mul_le_mul_of_nonneg_left
        (hu.trans (mul_le_mul_of_nonneg_right h₂ hH.le)) (exp_pos _).le
      _ = exp (-R+r)*H := by rw [← mul_assoc,← exp_add]
      _ ≤ _ := (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith)) hH.le).trans h₃

end Chowla.Pair
end
end

-- Chowla.Ladder.Envelope
/-! # A common envelope from the dyadic bounds -/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The majorant at a start can be chosen simultaneously for all
dyadic intervals of starts that contain it. -/
theorem onDyadic_estimate {W : Waves} {f : Word} {Y ε : ℝ} {h : ℕ} (hy : 0 < Y)
    (he : ∀ x : ℝ, Y/16 ≤ x → x ≤ 4*Y →
      OnDyadic W f x h ∧ 1/R x ≤ ε) :
    Sliding.Estimate W f Y h ε := by
  let bounds (u : ℕ) := {v : ℝ | 0 ≤ v ∧ Sliding.Envelope W f u h v}
  let m (u : ℕ) := max 0 (sInf (bounds u))
  refine ⟨m,fun _ => le_max_left _ _,?_,?_⟩
  · intro u hu
    obtain ⟨hl,hu⟩ := mem_points.mp hu
    let x := min (u:ℝ) (4*Y)
    have hx : Y/16 ≤ x := le_min hl (by linarith)
    have hx' : u ∈ points x (2*x) := by
      refine mem_points.mpr ⟨min_le_left _ _,?_⟩
      unfold x
      rcases le_total (u:ℝ) (4*Y) with h|h
      · rw [min_eq_left h]
        linarith
      · rw [min_eq_right h]
        linarith
    obtain ⟨M,hn,hb,_⟩ := (he x hx (min_le_right _ _)).1
    have hn' : (bounds u).Nonempty := ⟨M u,hn u hx',hb u hx'⟩
    intro a ha l r hl hr
    exact (le_csInf hn' (fun v hv => hv.2 a ha l r hl hr)).trans (le_max_right _ _)
  · intro x hx hx'
    obtain ⟨⟨M,hn,hb,hs⟩,hh⟩ := he x hx hx'
    have hm : ∑ u ∈ points x (2*x), m u ≤ ∑ u ∈ points x (2*x), M u := by
      refine Finset.sum_le_sum fun u hu => max_le (hn u hu) ?_
      exact csInf_le (show BddBelow (bounds u) from ⟨0,fun _ hv => hv.1⟩)
        ⟨hn u hu,hb u hu⟩
    have hx'' : 0 < x := lt_of_lt_of_le (by positivity) hx
    exact hm.trans (hs.trans (mul_le_mul_of_nonneg_left hh (by positivity)))

end Chowla.Ladder
end
end

-- Chowla.Ladder.TerminalRanges
/-! # Terminal positions, powers and masses for every pair of bands -/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {X x Z b a A B ξ : ℝ} {J H i k : ℕ}

theorem strip_full (q : ℕ) : strip q 1 = Law.primes q := by
  ext p
  rw [Law.mem_primes]
  constructor
  · intro hp
    exact ⟨strip_dyadic _ _ _ hp,strip_prime _ _ _ hp⟩
  · rintro ⟨⟨hl,hu⟩,hp⟩
    refine (mem_strip le_rfl).mpr ⟨hp,by exact_mod_cast hl,?_⟩
    rw [Real.rpow_one,mul_comm]
    exact_mod_cast hu

theorem row_full_eq (k : ℕ) : row 1 k = Law.primes (2^k) := strip_full _

namespace FixedBands
variable (d : FixedBands X b a A B ξ)
include d

theorem qbounds (hk : k ∈ lateBins A B (R X)) :
    A * R X ≤ Real.log ((2^k:ℕ):ℝ) ∧ Real.log ((2^k:ℕ):ℝ) ≤ B * R X := by
  have hl : 2^k < (2:ℕ)^(k+1) :=
    pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  refine ⟨(d.in_second hk ⟨le_rfl,hl⟩).1,?_⟩
  push_cast
  rw [Real.log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg k)
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])).trans
    (d.late_bounds hk).2

theorem qmass (h : Nearby X x) (hd : 32*(128*B) ≤ R X) (hk : k ∈ lateBins A B (R X)) :
    1/(R x)^5 ≤ mass (Law.primes (2^k)) := by
  have hb := d.B_pos
  have hr : 1 ≤ R X := by linarith [d.positive]
  have hk' : 0 < k := lt_of_lt_of_le (by decide) (d.second.large k hk)
  rw [← row_full_eq]
  refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) (d.second.broad_mass hk)
  have hu := (d.late_bounds hk).2.trans
    (mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 2 ≠ 0)) hb.le)
  exact le_trans (by linarith) (mass_budget h hr hd)

theorem window (e : Space X J) (h : Nearby X x)
    (hd : 32*4096 ≤ R X) (hd' : 32*(128*B) ≤ R X)
    (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hh : 0 < H) (hh' : H ≤ height X)
    (hi : i ∈ (make a A B (R X) ξ).s) (hk : k ∈ lateBins A B (R X)) :
    TerminalWindow x i (2^k) (3*(H*i^(J-1))) (narrow ξ i)
      (a/2) (A/2) (2*B) (2*((J:ℝ)+4)) := by
  obtain ⟨hl,hu⟩ := d.edge_bounds hi
  obtain ⟨h₁,h₂⟩ := d.qbounds hk
  have hi' := (d.edge_even hi).2
  have hp : 0 < i := by omega
  have hk' := d.second.large k hk
  have hq : 2 ≤ (2:ℕ)^k :=
    (Nat.pow_one 2).symm.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hx := h.lo
  have ha := d.exponents.pos
  have hr := d.pos
  refine ⟨h.gt,by linarith [e.large],by omega,hq,?_,by linarith,?_,?_,
    long_enough hh hp (by positivity) hr.le hl h₂ hj,?_,?_,?_,d.qmass h hd' hk⟩
  · linarith [mul_le_mul_of_nonneg_left h.hi ha.le]
  · linarith [mul_le_mul_of_nonneg_left h.hi d.A_pos.le]
  · linarith [mul_le_mul_of_nonneg_left h.lo d.B_pos.le]
  · linarith [e.log_length hp hu hh hh',mul_le_mul_of_nonneg_left h.lo
      (by positivity : 0 ≤ (J:ℝ)+4)]
  · intro p hp
    exact Law.mem_primes.mpr ⟨strip_dyadic _ _ _ hp,strip_prime _ _ _ hp⟩
  · exact le_trans (one_div_le_one_div_of_le (by positivity)
      (mass_budget h (by linarith [e.large]) hd)) (d.edge_mass hi)

end FixedBands
end Chowla.Ladder
end
end

-- Chowla.Ladder.Apply
/-! # From the dyadic estimate to the final sliding estimate -/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

/-- The analytic input needed for a specific pair of powers and depth. -/
def AtDepth (W : Waves) (a A B : ℝ) (J : ℕ) (x : ℝ) : Prop :=
  ∀ (P Q h : ℕ) (S : Finset ℕ),
    TerminalWindow x P Q h S (a/2) (A/2) (2*B) (2*((J:ℝ)+4)) →
    OnDyadic W (fun n => (F S (mark (Law.primes Q)) J n : ℂ)) x h

variable {W : Waves} {X Z b a A B ξ : ℝ} {J H i k : ℕ}

theorem Marked.choose (hm : Marked W) (b : ℝ) :
    ∃ a A B : ℝ, ∃ J : ℕ, Powers b a A B ∧ 2 ≤ J ∧ 20*B ≤ ((J-1:ℕ):ℝ)*a ∧
      ∀ᶠ x : ℝ in atTop, AtDepth W a A B J x := by
  obtain ⟨B₀,hB₀,h⟩ := hm
  obtain ⟨a,B,hp⟩ := choose_powers b (show 1 ≤ 2*B₀ by linarith)
  have ha := hp.pos
  have h₁ := h (a/2) (2*B) (by positivity) (by linarith [hp.wide])
  obtain ⟨J,⟨hJ,hJ'⟩,h₂⟩ := ((levels_eventually ha B).and h₁).exists
  refine ⟨a,2*B₀,B,J,hp,hJ,hJ',?_⟩
  unfold AtDepth
  rw [show 2*B₀ / 2 = B₀ by ring]
  exact h₂ _ (by positivity)

theorem FixedBands.sliding (d : FixedBands X b a A B ξ)
    (e : Space X J)
    (hd : 32*4096 ≤ R X) (hd' : 32*(128*B) ≤ R X)
    (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hh : 0 < H) (hh' : H ≤ height X)
    (hz : 2*X ≤ Z) (hz' : Z ≤ 2*X*height X)
    (hr : ∀ x : ℝ, X/8 ≤ x → AtDepth W a A B J x)
    (hi : i ∈ (make a A B (R X) ξ).s) (hk : k ∈ lateBins A B (R X)) :
    Sliding.Estimate W (fun n => (F (narrow ξ i) (mark (row 1 k)) J n : ℂ))
      (Z*(i:ℝ)^(J-1)) (3*(H*i^(J-1))) (1*(Real.log i)^(-(1:ℝ))) := by
  have hx := e.gt
  have hZ : 0 < Z := by linarith
  have hp : 0 < i := lt_of_lt_of_le (by decide) (d.edge_even hi).2
  obtain ⟨hl,hu⟩ := d.edge_bounds hi
  rw [row_full_eq]
  apply onDyadic_estimate (by positivity)
  intro x hx hx'
  have h := e.nearby hp hu hz hz' hx hx'
  refine ⟨hr x h.far _ _ _ _ (d.window e h hd hd' hj hh hh' hi hk),?_⟩
  rw [one_mul,Real.rpow_neg_one,← one_div]
  exact one_div_le_one_div_of_le ((mul_pos d.exponents.pos d.pos).trans_le hl)
    (by linarith [h.lo,d.positive])

end Chowla.Ladder
end
end

-- Chowla.Ladder.Terminal
/-! # Supplying the ladder from approximation and the marked theorem

The fixed terminal depth is selected after the correlation threshold and
before the original length or ambient center. All remaining analytic
bounds are uniform in those last two variables.
-/

noncomputable section
noncomputable section
open Filter

namespace Chowla.Ladder
open Levels Levels.Harmonic Levels.Band

variable {W : Waves} {c b a A B : ℝ} {J : ℕ}

theorem early (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) : ∃ M, Early W c M :=
  early_supply hθ hn.nets hc hc' (hn.earlyRaising ha hθ hc hc')

theorem late (hθ : Theta) (hn : Raise.WaveNets W) (ha : Raise.LargeApprox W c)
    (hc : 0 < c) (hc' : c < 1) (hb : 0 < b)
    (hp : Powers b a A B) (hj : 20*B ≤ ((J-1:ℕ):ℝ)*a)
    (hm : ∀ᶠ x : ℝ in atTop, AtDepth W a A B J x) :
    ∀ᶠ X : ℝ in atTop, Late W X a b c 1 1 J := by
  obtain ⟨x₀,h₀⟩ := eventually_atTop.mp hm
  obtain ⟨M,_,ht⟩ := tail_exists (C := 1) hc hc' hb J 1
  have hraise := hn.lateRaising (b := b) (A := A) (D := B) ha hc hc' hp.pos J
  filter_upwards [fixed_eventually hθ hp,space_eventually J,
    R_tendsto.eventually_ge_atTop (32*4096),R_tendsto.eventually_ge_atTop (32*(128*B)),
    height_tendsto.eventually_ge_atTop (2*M),eventually_ge_atTop (8*x₀),hraise]
    with X h₁ e h₂ h₃ h₄ h₅ hr
  intro H hh hh' Z hz hz'
  have hl : M ≤ H := by omega
  have hH := (ht.usable H hl).pos
  obtain ⟨ht₁,ht₂,ht₃⟩ := ht.logs H hl
  have h₆ := (ht.usable H hl).ready.small
  have d := h₁ _ (base_shrink hc'.le e.toBase hh ht₁ ht₂ ht₃ hH)
    (pow_le_one₀ h₆.pos.le (by linarith [h₆.upper]))
  refine ⟨_,d.sound e.gt.le hb rfl,?_,?_⟩
  · intro i hi j hj
    exact hr H hh hh' Z hz d i hi j hj
  · intro i hi k hk
    exact d.sliding e h₂ h₃ hj hH hh hz hz' (fun x hx => h₀ x (by linarith)) hi hk

theorem terminal_supply (hθ : Theta) (hn : Raise.WaveNets W)
    (ha : Raise.LargeApprox W c) (hm : Marked W)
    (hc : 0 < c) (hc' : c < 1) : TerminalSupply W c := by
  intro b hb
  obtain ⟨a,A,B,J,hp,hJ,hj,h⟩ := hm.choose b
  refine ⟨a,1,1,J,hp.pos,by norm_num,by norm_num,hJ,?_⟩
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (late hθ hn ha hc hc' hb hp hj h)

end Chowla.Ladder
end
end
