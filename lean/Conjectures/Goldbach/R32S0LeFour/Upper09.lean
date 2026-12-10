import Conjectures.Goldbach.R32S0LeFour.Batch15
import Conjectures.Goldbach.R32S0LeFour.Index03
import Mathlib
import Conjectures.Goldbach.R32S0LeFour.Upper01
import Conjectures.Goldbach.R32S0LeFour.Upper04
import Conjectures.Goldbach.R32S0LeFour.Upper05
import Conjectures.Goldbach.R32S0LeFour.Upper06
import Conjectures.Goldbach.R32S0LeFour.Upper07
import Conjectures.Goldbach.R32S0LeFour.Upper08

/- Adapted for version 4.36 and regrouped from elliotglazer/ternary-goldbach
   commit 3ca2fcf7e3dd1897ff242d8e482aa7f82abe263b, Apache License 2.0.
   Elliot Glazer and contributors, building on Charlie Reams,
   Copyright 2026 Charlie Reams, and the proof by Harald Helfgott. -/

-- CentralZeros
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

def centerCount (q : ℕ) (h : ℝ) :=
  Real.log (BP q 0/0.355) / Real.log (10/Real.sqrt (9/4+h^2))

theorem weighted_center_of_count {q : ℕ} [NeZero q] {Z : Finset ℂ} {ord : ℂ → ℕ}
    (cnt : JensenCount q Z ord) (S : Finset ℂ) (hS : S ⊆ Z)
    (hline : ∀ s ∈ S, s.re=1/2) (weight : ℂ → ℝ) (bands : Finset ℕ)
    (radius increment : ℕ → ℝ) (hr : ∀ i ∈ bands, 0 ≤ radius i ∧ radius i ≤ 9)
    (hi : ∀ i ∈ bands, 0 ≤ increment i)
    (hcover : ∀ s ∈ S, weight s ≤ ∑ i ∈ bands, if |s.im| ≤ radius i then increment i else 0) :
    ∑ s ∈ S, (ord s : ℝ)*weight s ≤
      ∑ i ∈ bands, increment i * centerCount q (radius i) := by
  classical
  have hcount (i : ℕ) (him : i ∈ bands) :
      ∑ s ∈ S.filter (fun s => |s.im| ≤ radius i), (ord s : ℝ) ≤ centerCount q (radius i) := by
    obtain ⟨hr0,hr9⟩ := hr i him
    apply cnt _ ((filter_subset _ S).trans hS) 0 (by positivity)
    · apply (Real.sqrt_lt' (by norm_num)).mpr
      nlinarith [mul_self_le_mul_self hr0 hr9]
    · intro s hs
      obtain ⟨hs,ht⟩ := mem_filter.mp hs
      apply Real.le_sqrt_of_sq_le
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [hline s hs, pow_two]
      nlinarith [(sq_le_sq₀ (abs_nonneg s.im) hr0).2 ht, sq_abs s.im]
  calc _ ≤ ∑ s ∈ S, (ord s : ℝ) *
           ∑ i ∈ bands, if |s.im| ≤ radius i then increment i else 0 :=
            sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hcover s hs) (by positivity)
       _ = ∑ i ∈ bands, increment i * ∑ s ∈ S.filter (fun s => |s.im| ≤ radius i), (ord s:ℝ) := by
           simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro i _
           rw [sum_filter]; apply sum_congr rfl; intro s _; split_ifs <;> ring
       _ ≤ _ := sum_le_sum fun i him => mul_le_mul_of_nonneg_left (hcount i him) (hi i him)

theorem weighted_center {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {T : ℝ} (S : Finset ℂ) (hS : S ⊆ zerosRect χ T)
    (hline : ∀ s ∈ S, s.re=1/2) (weight : ℂ → ℝ) (bands : Finset ℕ)
    (radius increment : ℕ → ℝ) (hr : ∀ i ∈ bands, 0 ≤ radius i ∧ radius i ≤ 9)
    (hi : ∀ i ∈ bands, 0 ≤ increment i)
    (hcover : ∀ s ∈ S, weight s ≤ ∑ i ∈ bands, if |s.im| ≤ radius i then increment i else 0) :
    ∑ s ∈ S, (multRect χ T s : ℝ)*weight s ≤
      ∑ i ∈ bands, increment i * centerCount q (radius i) :=
  weighted_center_of_count (character_count hp hχ T) S hS hline weight bands radius increment hr hi hcover

theorem all_critical_zeros_of_count {q : ℕ} [NeZero q] {Z : Finset ℂ} {ord : ℂ → ℕ}
    (cnt : JensenCount q Z ord) (S : Finset ℂ) (hS : S ⊆ Z)
    (hline : ∀ s ∈ S, s.re=1/2) {z : ℂ} (hz : z ≠ 0) (ha : |z.arg| < π/2)
    {A Wp Wm Yp Ym : ℝ} (hA : 0 ≤ A)
    (hpw : 0<Wp ∧ Wp≤18 ∧ A+Wp/2≤Yp) (hmw : 0<Wm ∧ Wm≤18 ∧ A+Wm/2≤Ym)
    (I₀ : Finset ℕ) (r b : ℕ → ℝ) (hr : ∀ i ∈ I₀, 0≤r i ∧ r i≤9) (hb : ∀ i ∈ I₀, 0≤b i)
    (hcenter : ∀ s ∈ S, |s.im| ≤ A → ‖Complex.Gamma s*z^(-s)‖ ≤
      ∑ i ∈ I₀, if |s.im| ≤ r i then b i else 0) :
    ∑ s ∈ S, (ord s:ℝ)*‖Complex.Gamma s*z^(-s)‖ ≤
      (∑ i ∈ I₀, b i*centerCount q (r i)) + rayBound q z 1 A Wp Yp + rayBound q z (-1) A Wm Ym := by
  classical
  let mid := S.filter fun s => |s.im| ≤ A
  let tail := S.filter fun s => ¬ |s.im| ≤ A
  have hmid := weighted_center_of_count cnt mid ((filter_subset _ S).trans hS)
    (fun s hs => hline s (mem_filter.mp hs).1) _ I₀ r b hr hb
    (fun s hs => hcenter s (mem_filter.mp hs).1 (mem_filter.mp hs).2)
  have htail : tail ⊆ Z := (filter_subset _ S).trans hS
  have get {s : ℂ} (hs : s ∈ tail) := mem_filter.mp hs
  have hpos := critical_ray_of_count cnt (tail.filter (fun s => 0 ≤ s.im))
    ((filter_subset _ tail).trans htail) hz ha (Or.inl rfl) hA hpw.1 hpw.2.1 hpw.2.2
    (fun s hs => by
      obtain ⟨ht,hn⟩ := mem_filter.mp hs
      obtain ⟨hm,hout⟩ := get ht
      rw [abs_of_nonneg hn] at hout; exact ⟨hline s hm,by simpa using (lt_of_not_ge hout).le⟩)
  have hneg := critical_ray_of_count cnt (tail.filter (fun s => ¬ 0 ≤ s.im))
    ((filter_subset _ tail).trans htail) hz ha (Or.inr rfl) hA hmw.1 hmw.2.1 hmw.2.2
    (fun s hs => by
      obtain ⟨ht,hn⟩ := mem_filter.mp hs
      obtain ⟨hm,hout⟩ := get ht
      rw [abs_of_neg (lt_of_not_ge hn)] at hout; exact ⟨hline s hm,by simpa using (lt_of_not_ge hout).le⟩)
  let F := fun s : ℂ => (ord s:ℝ)*‖Complex.Gamma s*z^(-s)‖
  change ∑ s ∈ S, F s ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun s => |s.im|≤A)]
  change (∑ s ∈ mid, F s)+(∑ s ∈ tail, F s) ≤ _
  rw [← sum_filter_add_sum_filter_not tail (fun s => 0 ≤ s.im),← add_assoc]
  exact add_le_add (add_le_add hmid hpos) hneg

theorem all_critical_zeros {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {T : ℝ} (S : Finset ℂ) (hS : S ⊆ zerosRect χ T)
    (hline : ∀ s ∈ S, s.re=1/2) {z : ℂ} (hz : z ≠ 0) (ha : |z.arg| < π/2)
    {A Wp Wm Yp Ym : ℝ} (hA : 0 ≤ A)
    (hpw : 0<Wp ∧ Wp≤18 ∧ A+Wp/2≤Yp) (hmw : 0<Wm ∧ Wm≤18 ∧ A+Wm/2≤Ym)
    (I₀ : Finset ℕ) (r b : ℕ → ℝ) (hr : ∀ i ∈ I₀, 0≤r i ∧ r i≤9) (hb : ∀ i ∈ I₀, 0≤b i)
    (hcenter : ∀ s ∈ S, |s.im| ≤ A → ‖Complex.Gamma s*z^(-s)‖ ≤
      ∑ i ∈ I₀, if |s.im| ≤ r i then b i else 0) :
    ∑ s ∈ S, (multRect χ T s:ℝ)*‖Complex.Gamma s*z^(-s)‖ ≤
      (∑ i ∈ I₀, b i*centerCount q (r i)) + rayBound q z 1 A Wp Yp + rayBound q z (-1) A Wm Ym :=
  all_critical_zeros_of_count (character_count hp hχ T) S hS hline hz ha hA hpw hmw I₀ r b hr hb hcenter

end GoldbachEnergy
end

-- ZeroGrid
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

def cellWeight (z : ℂ) (lo hi : ℝ) : ℝ :=
  min (Real.sqrt (2*π)/Real.sqrt ‖z‖*Real.exp (-((π/2-|z.arg|)*lo)))
    (Real.sqrt (π/Real.cosh (π*lo))/Real.sqrt ‖z‖ * Real.exp (|z.arg| * hi))

theorem gamma_on_cell {z : ℂ} (hz : z ≠ 0) (ha : |z.arg|<π/2)
    {lo hi t : ℝ} (hl : 0≤lo) (hlt : lo≤|t|) (htu : |t| ≤ hi) :
    ‖Complex.Gamma (critical t)*z^(-critical t)‖ ≤ cellWeight z lo hi := by
  apply le_min
  · apply (critical_gamma_rate t hz).trans
    apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by positivity)
    exact neg_le_neg (mul_le_mul_of_nonneg_left hlt (sub_nonneg.mpr ha.le))
  · have hnorm : ‖Complex.Gamma (critical t)‖ ≤ Real.sqrt (π/Real.cosh (π*lo)) := by
      apply Real.le_sqrt_of_sq_le
      rw [critical_gamma_sq]
      apply div_le_div_of_nonneg_left Real.pi_pos.le (Real.cosh_pos _) _
      rw [← Real.cosh_abs (π*t),abs_mul,abs_of_pos Real.pi_pos]
      apply Real.cosh_le_cosh.mpr
      rw [abs_of_nonneg (mul_nonneg Real.pi_pos.le hl),abs_of_nonneg (mul_nonneg Real.pi_pos.le (abs_nonneg _))]
      exact mul_le_mul_of_nonneg_left hlt Real.pi_pos.le
    rw [norm_mul,Complex.norm_cpow_of_ne_zero hz]
    have hre : (-critical t).re = -(1/2:ℝ) := by simp [critical]
    have him : (-critical t).im = -t := by simp [critical]
    rw [hre,him,Real.rpow_neg (norm_nonneg _),← Real.sqrt_eq_rpow,mul_neg,Real.exp_neg,div_inv_eq_mul]
    have he : z.arg*t ≤ |z.arg| * hi := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left htu (abs_nonneg _))
    calc _ ≤ Real.sqrt (π/Real.cosh (π*lo))*((Real.sqrt ‖z‖)⁻¹*Real.exp (|z.arg| * hi)) :=
            mul_le_mul hnorm (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)) (by positivity) (by positivity)
         _ = _ := by ring

theorem step_cover (m j : ℕ) (hj : j < m) (w : ℕ → ℝ) (hw : w m=0)
    (x h : ℝ) (hh : 0≤h) (hx : x ≤ (j+1:ℕ)*h) :
    w j ≤ ∑ i ∈ range m, if x ≤ (i+1:ℕ)*h then max (w i - w (i+1)) 0 else 0 := by
  have hsum : (∑ i ∈ Ico j m, (w i-w (i+1)))=w j := by
    rw [sum_Ico_eq_sub _ hj.le,sum_range_sub',sum_range_sub',hw]; ring
  rw [← hsum]
  apply le_trans (b := ∑ i ∈ Ico j m, if x ≤ (i+1:ℕ)*h then max (w i-w (i+1)) 0 else 0)
  · apply sum_le_sum; intro i hi
    have hji := (mem_Ico.mp hi).1
    rw [if_pos (hx.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hji) hh))]
    exact le_max_left _ _
  · apply sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (mem_Ico.mp hk).2)
    intro k _ _; split <;> simp

def clippedWeight (m : ℕ) (z : ℂ) (h : ℝ) (i : ℕ) : ℝ :=
  if i < m then cellWeight z (i*h) ((i+1:ℕ)*h) else 0

def gridIncrement (m : ℕ) (z : ℂ) (h : ℝ) (i : ℕ) :=
  max (clippedWeight m z h i-clippedWeight m z h (i+1)) 0

theorem grid_covers (m : ℕ) (hm : 0 < m) {z : ℂ} (hz : z ≠ 0) (ha : |z.arg| < π/2)
    {h t : ℝ} (hh : 0<h) (ht : |t| ≤ m*h) :
    ‖Complex.Gamma (critical t)*z^(-critical t)‖ ≤
      ∑ i ∈ range m, if |t| ≤ (i+1:ℕ)*h then gridIncrement m z h i else 0 := by
  let k := ⌊|t|/h⌋₊
  let j := min k (m-1)
  have hj : j < m := lt_of_le_of_lt (min_le_right _ _) (by omega)
  have hl : (j:ℝ)*h ≤ |t| := (le_div_iff₀ hh).mp ((show (j:ℝ) ≤ k by exact_mod_cast min_le_left k (m-1)).trans
    (Nat.floor_le (div_nonneg (abs_nonneg _) hh.le)))
  have hu : |t| ≤ (j+1:ℕ)*h := by
    by_cases hk : k ≤ m-1
    · dsimp only [j]; rw [min_eq_left hk,Nat.cast_add,Nat.cast_one]
      exact ((div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)).le
    · dsimp only [j]; rw [min_eq_right (le_of_not_ge hk),Nat.sub_add_cancel (show 1 ≤ m by omega)]
      exact ht
  have hg := gamma_on_cell hz ha (show 0≤(j:ℝ)*h by positivity) hl hu
  have hc := step_cover m j hj (clippedWeight m z h) (by simp [clippedWeight]) |t| h hh.le hu
  rw [show clippedWeight m z h j=cellWeight z (j*h) ((j+1:ℕ)*h) by simp [clippedWeight,hj]] at hc
  exact hg.trans hc

end GoldbachEnergy
end

-- GammaBudget
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

structure ZeroTiling where
  cells : ℕ
  step : ℝ
  wp : ℝ
  wm : ℝ
  yp : ℝ
  ym : ℝ
  cells_pos : 0 < cells
  step_pos : 0 < step
  radius_le : cells * step ≤ 9
  pos_tail : 0 < wp ∧ wp ≤ 18 ∧ cells * step + wp/2 ≤ yp
  neg_tail : 0 < wm ∧ wm ≤ 18 ∧ cells * step + wm/2 ≤ ym

def gammaBudget (q : ℕ) (z : ℂ) (g : ZeroTiling) : ℝ :=
  (∑ i ∈ range g.cells, gridIncrement g.cells z g.step i * centerCount q ((i+1:ℕ)*g.step)) +
    rayBound q z 1 (g.cells*g.step) g.wp g.yp +
    rayBound q z (-1) (g.cells*g.step) g.wm g.ym

theorem critical_sum_le_budget_of_count {q : ℕ} [NeZero q] {Z : Finset ℂ} {ord : ℂ → ℕ}
    (cnt : JensenCount q Z ord) (S : Finset ℂ) (hS : S ⊆ Z)
    (hline : ∀ s ∈ S, s.re=1/2) {z : ℂ} (hz : z ≠ 0) (ha : |z.arg| < π/2) (g : ZeroTiling) :
    ∑ s ∈ S, (ord s:ℝ)*‖Complex.Gamma s*z^(-s)‖ ≤ gammaBudget q z g := by
  have hh := g.step_pos
  apply all_critical_zeros_of_count cnt S hS hline hz ha (mul_nonneg (Nat.cast_nonneg _) hh.le)
    g.pos_tail g.neg_tail (range g.cells) (fun i => (i+1:ℕ)*g.step) (gridIncrement g.cells z g.step)
  · intro i hi
    exact ⟨by positivity, (mul_le_mul_of_nonneg_right (show ((i+1:ℕ):ℝ) ≤ g.cells by exact_mod_cast mem_range.mp hi) hh.le).trans g.radius_le⟩
  · exact fun i _ => le_max_right _ _
  · intro s hs ht
    have he : critical s.im = s := by
      apply Complex.ext <;> simp [critical, hline s hs]
    simpa only [he] using grid_covers g.cells g.cells_pos hz ha hh ht

theorem critical_sum_le_budget {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1) {T : ℝ} (S : Finset ℂ) (hS : S ⊆ zerosRect χ T)
    (hline : ∀ s ∈ S, s.re=1/2) {z : ℂ} (hz : z ≠ 0) (ha : |z.arg| < π/2) (g : ZeroTiling) :
    ∑ s ∈ S, (multRect χ T s:ℝ)*‖Complex.Gamma s*z^(-s)‖ ≤ gammaBudget q z g :=
  critical_sum_le_budget_of_count (character_count hp hχ T) S hS hline hz ha g

end GoldbachEnergy
end

-- ResidueBudget
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

theorem critical_residue {N : ℝ} (hn : 1 ≤ N) (δ : ℝ) {s : ℂ} (hs : s.re=1/2) :
    ‖mellin (cancelledWeight N δ) s*(N:ℂ)^s‖ ≤
      Real.sqrt N*‖Complex.Gamma s*twistRate δ^(-s)‖+‖Complex.Gamma s‖ := by
  have hn0 : 0<N := by linarith
  have hnz : (N:ℂ)≠0 := by exact_mod_cast hn0.ne'
  have hpow : (N:ℂ)^s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnz)
  rw [cancelled_mellin_right hn δ (by rw [hs]; norm_num),Complex.cpow_neg (N:ℂ) s]
  have hid : (twistRate δ^(-s)-((N:ℂ)^s)⁻¹)*Complex.Gamma s*(N:ℂ)^s =
      Complex.Gamma s*twistRate δ^(-s)*(N:ℂ)^s-Complex.Gamma s  := by field_simp [hpow] <;> ring
  rw [hid]
  apply (norm_sub_le _ _).trans_eq
  rw [norm_mul (Complex.Gamma s*_), norm_cpow_x hn0, hs, ← Real.sqrt_eq_rpow, mul_comm]

def residueBudget (q : ℕ) (N δ : ℝ) (g u : ZeroTiling) : ℝ :=
  (Real.log (BP q 0/0.355)/Real.log (10/2))*‖Complex.log (N:ℂ)-Complex.log (twistRate δ)‖ +
  (Real.sqrt N*gammaBudget q (twistRate δ) g+gammaBudget q 1 u)

theorem rectangle_residues_of_count {q : ℕ} [NeZero q] {Z : Finset ℂ} {ord : ℂ → ℕ}
    (cnt : JensenCount q Z ord) (cls : ∀ s ∈ Z, s=0 ∨ s.re=1/2)
    {N : ℝ} (hn : 1 ≤ N) (δ : ℝ) (g u : ZeroTiling) :
    ‖∑ s ∈ Z, (ord s:ℂ)*(mellin (cancelledWeight N δ) s*(N:ℂ)^s)‖ ≤
      residueBudget q N δ g u := by
  classical
  let S := Z.filter (fun s => s ≠ 0)
  let O := Z.filter (fun s => s = 0)
  let F := fun s : ℂ => (ord s:ℝ)*‖mellin (cancelledWeight N δ) s*(N:ℂ)^s‖
  have hS : S ⊆ Z := filter_subset _ _
  have hline (s : ℂ) (hs : s ∈ S) : s.re = 1/2 :=
    (cls s (hS hs)).resolve_left (mem_filter.mp hs).2
  have hz : 0<(twistRate δ).re := by simp [twistRate]
  have hzne : twistRate δ ≠ 0 := by intro hh; rw [hh] at hz; simp at hz
  have htw := critical_sum_le_budget_of_count cnt S hS hline hzne (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)) g
  have hone := critical_sum_le_budget_of_count cnt S hS hline (z := 1) one_ne_zero (by simp [Real.pi_pos]) u
  simp only [Complex.one_cpow,mul_one] at hone
  have hc : ∑ s ∈ S, F s ≤ Real.sqrt N*gammaBudget q (twistRate δ) g+gammaBudget q 1 u := by
    calc _ ≤ ∑ s ∈ S, (ord s:ℝ)*(Real.sqrt N*‖Complex.Gamma s*twistRate δ^(-s)‖+‖Complex.Gamma s‖) :=
          sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (critical_residue hn δ (hline s hs)) (by positivity)
         _ = Real.sqrt N*(∑ s ∈ S, (ord s:ℝ)*‖Complex.Gamma s*twistRate δ^(-s)‖)+
               ∑ s ∈ S, (ord s:ℝ)*‖Complex.Gamma s‖ := by
           simp_rw [mul_add, mul_left_comm (ord _:ℝ) (Real.sqrt N)]
           rw [sum_add_distrib,← mul_sum]
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left htw (Real.sqrt_nonneg _)) hone
  have hcount := cnt O (filter_subset _ _) 0 (r:=2) (by norm_num) (by norm_num)
    (fun s hs => by rw [(mem_filter.mp hs).2]; norm_num)
  have hO : ∑ s ∈ O, F s ≤ (Real.log (BP q 0/0.355)/Real.log (10/2))*‖Complex.log (N:ℂ)-Complex.log (twistRate δ)‖ := calc
    _ = ∑ s ∈ O, (ord s:ℝ)*‖Complex.log (N:ℂ)-Complex.log (twistRate δ)‖ := by
      apply sum_congr rfl; intro s hs; rw [(mem_filter.mp hs).2]
      simp [F,cancelled_mellin_zero hn]
    _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hcount (norm_nonneg _)
  apply (norm_sum_le _ _).trans
  change ∑ s ∈ Z, _ ≤ _
  simp only [norm_mul (ord _:ℂ),Complex.norm_natCast]
  change ∑ s ∈ Z, F s ≤ _
  rw [← sum_filter_add_sum_filter_not Z (fun s => s=0)]
  exact add_le_add hO hc

theorem rectangle_residues {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    (grh : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {N : ℝ} (hn : 1 ≤ N) (δ T : ℝ) (g u : ZeroTiling) :
    ‖∑ s ∈ zerosRect χ T, (multRect χ T s:ℂ)*(mellin (cancelledWeight N δ) s*(N:ℂ)^s)‖ ≤
      residueBudget q N δ g u :=
  rectangle_residues_of_count (character_count hp hχ T) (fun _ hs => critical_or_zero hp hχ grh hs) hn δ g u

end GoldbachEnergy
end

-- TernaryGoldbach.MinorArcs.Bombieri
noncomputable section
open Finset
open scoped ArithmeticFunction.Moebius

namespace TernaryGoldbach

theorem dirichlet_inv_apply_unit {q : ℕ} (ψ : DirichletCharacter ℂ q) {b : ZMod q} (hb : IsUnit b) :
    ψ⁻¹ b = ψ b⁻¹ := by
  obtain ⟨u, rfl⟩ := hb
  rw [MulChar.inv_apply, Ring.inverse_unit, ZMod.inv_coe_unit]

theorem parseval_chars {q : ℕ} [NeZero q] (F : ZMod q → ℂ) :
    ∑ ψ : DirichletCharacter ℂ q, ‖∑ b, ψ b * F b‖ ^ 2 =
      q.totient * ∑ b ∈ univ.filter IsUnit, ‖F b‖ ^ 2 := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have hs : ∀ (ψ : DirichletCharacter ℂ q) (b : ZMod q), (starRingEnd ℂ) (ψ b) = ψ⁻¹ b :=
    fun ψ b => MulChar.star_apply' ψ b
  simp_rw [← Complex.mul_conj', map_sum, map_mul, hs, sum_mul, mul_sum]

  rw [sum_comm]
  have hinner : ∀ b : ZMod q, ∑ ψ : DirichletCharacter ℂ q, ∑ b' : ZMod q,
      ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
      if IsUnit b then (q.totient : ℂ) * (F b * (starRingEnd ℂ) (F b)) else 0 := by
    intro b
    rw [sum_comm]
    have h1 : ∀ b' : ZMod q, ∑ ψ : DirichletCharacter ℂ q,
        ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
        if IsUnit b' ∧ b' = b then (q.totient : ℂ) * (F b * (starRingEnd ℂ) (F b')) else 0 := by
      intro b'
      by_cases hb' : IsUnit b'
      · have h2 := DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb' b
        have h3 : ∑ ψ : DirichletCharacter ℂ q, ψ b * F b * (ψ⁻¹ b' * (starRingEnd ℂ) (F b')) =
            (∑ ψ : DirichletCharacter ℂ q, ψ b'⁻¹ * ψ b) * (F b * (starRingEnd ℂ) (F b')) := by
          rw [sum_mul]
          refine sum_congr rfl fun ψ _ => ?_
          rw [dirichlet_inv_apply_unit ψ hb']; ring
        rw [h3, h2]
        by_cases hbb : b' = b
        · rw [ite_eq_left hbb, ite_eq_left ⟨hb', hbb⟩]
        · rw [ite_eq_right hbb, ite_eq_right (fun h => hbb h.2), zero_mul]
      · rw [ite_eq_right (fun h => hb' h.1)]
        refine sum_eq_zero fun ψ _ => ?_
        rw [MulChar.map_nonunit _ hb']; ring
    rw [sum_congr rfl fun b' _ => h1 b']
    by_cases hb : IsUnit b
    · rw [ite_eq_left hb, Finset.sum_eq_single b]
      · rw [ite_eq_left ⟨hb, rfl⟩]
      · intro b' _ hne; rw [ite_eq_right (fun h => hne h.2)]
      · intro h; exact absurd (mem_univ b) h
    · rw [ite_eq_right hb]
      refine sum_eq_zero fun b' _ => ?_
      rw [ite_eq_right]; rintro ⟨hu, rfl⟩; exact hb hu
  rw [sum_congr rfl fun b _ => hinner b, ← sum_filter, ← mul_sum]

noncomputable def Schar {q : ℕ} (ψ : DirichletCharacter ℂ q) (a : ℕ → ℂ) (β : ℝ) : ℂ :=
  ∑' n : ℕ, a n * ψ (n : ZMod q) * e (n * β)

theorem sum_char_mul_S {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    ∑ b : ZMod q, ψ b * expTsum a (b.val / q + β) =
      gaussSum ψ ZMod.stdAddChar * Schar ψ⁻¹ a β := by
  have hsum : ∀ b : ZMod q, Summable fun n : ℕ => ψ b * (a n * e (n * (b.val / q + β))) := by
    intro b
    have h1 : Summable fun n : ℕ => ‖a n * e (n * (b.val / q + β))‖ := by
      refine ha.congr fun n => ?_
      rw [norm_mul_e]
    exact (Summable.of_norm h1).mul_left (ψ b)
  have e1 : ∀ b : ZMod q, ψ b * expTsum a (b.val / q + β) =
      ∑' n : ℕ, ψ b * (a n * e (n * (b.val / q + β))) := fun b => by
    rw [expTsum, tsum_mul_left]
  rw [Finset.sum_congr rfl fun b _ => e1 b, ← Summable.tsum_finsetSum fun b _ => hsum b, Schar,
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  by_cases han : a n = 0
  · simp [han]
  have hu : IsUnit (n : ZMod q) := (ZMod.unitOfCoprime n (hcop n han)).isUnit
  have hterm : ∀ b : ZMod q, ψ b * (a n * e (n * (b.val / q + β))) =
      a n * e (n * β) * (ψ b * ZMod.stdAddChar ((n : ZMod q) * b)) := by
    intro b
    have h2 : ((n : ZMod q) * b) = ((n * b.val : ℕ) : ZMod q) := by
      push_cast; rw [ZMod.natCast_zmod_val]
    rw [h2, stdAddChar_natCast_eq_e, mul_add, e_add]
    push_cast
    ring_nf
  rw [Finset.sum_congr rfl fun b _ => hterm b, ← Finset.mul_sum]
  have hg : ∑ b : ZMod q, ψ b * ZMod.stdAddChar ((n : ZMod q) * b) =
      gaussSum ψ (ZMod.stdAddChar.mulShift (hu.unit : ZMod q)) := by
    rw [gaussSum, IsUnit.unit_spec]
    rfl
  rw [hg, gaussSum_mulShift_eq ψ ZMod.stdAddChar hu.unit, IsUnit.unit_spec]
  ring

theorem totient_mul_sum_units {q : ℕ} [NeZero q] {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ) :
    q.totient * ∑ b ∈ (univ : Finset (ZMod q)).filter IsUnit, ‖expTsum a ((b.val : ℝ) / q + β)‖ ^ 2 =
      ∑ ψ : DirichletCharacter ℂ q, ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 * ‖Schar ψ⁻¹ a β‖ ^ 2 := by
  rw [← parseval_chars]
  refine sum_congr rfl fun ψ _ => ?_
  rw [sum_char_mul_S ψ ha hcop, norm_mul, mul_pow]

theorem changeLevel_apply_natCast {d q : ℕ} [NeZero q] (h : d ∣ q) (χ : DirichletCharacter ℂ d)
    (b : ℕ) :
    DirichletCharacter.changeLevel h χ (b : ZMod q) = if Nat.Coprime b q then χ (b : ZMod d) else 0 := by
  split_ifs with hb
  · have := DirichletCharacter.changeLevel_eq_cast_of_dvd χ h (ZMod.unitOfCoprime b hb)
    rw [ZMod.coe_unitOfCoprime, ZMod.cast_natCast h] at this
    exact this
  · apply MulChar.map_nonunit
    rwa [ZMod.isUnit_iff_coprime]

theorem norm_sq_gaussSum {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ‖gaussSum ψ ZMod.stdAddChar‖ ^ 2 =
      if Squarefree (q / ψ.conductor) ∧ Nat.Coprime (q / ψ.conductor) ψ.conductor
      then (ψ.conductor : ℝ) else 0 := by
  set c := ψ.conductor with hc
  have hc0 : c ≠ 0 := DirichletCharacter.conductor_ne_zero ψ
  have : NeZero c := ⟨hc0⟩
  have hcq : c ∣ q := DirichletCharacter.conductor_dvd_level ψ
  set χ := ψ.primitiveCharacter
  have hψ : DirichletCharacter.changeLevel hcq χ = ψ := DirichletCharacter.changeLevel_primitiveCharacter ψ
  set r := q / c with hr
  have hqr : q = c * r := (Nat.mul_div_cancel' hcq).symm
  have hr1 : 1 ≤ r := Nat.pos_of_ne_zero (by
    intro h0; rw [h0, mul_zero] at hqr; exact NeZero.ne q hqr)
  set f : ℕ → ℂ := fun b => χ (b : ZMod c)
  have hτ : gaussSum ψ ZMod.stdAddChar = (μ r : ℂ) * f r * gaussSum χ ZMod.stdAddChar := by
    rw [gaussSum_eq_sum_range, gaussSum_eq_sum_range]
    have h1 : ∑ b ∈ range q, ψ (b : ZMod q) * e (b / q) =
        ∑ b ∈ (range (c * r)).filter (fun b => Nat.Coprime b (c * r)), f b * e (b / (c * r)) := by
      have hqR : (c : ℝ) * r = q := by rw [hqr]; push_cast; ring
      rw [sum_filter, ← hqr, hqR]
      refine sum_congr rfl fun b _ => ?_
      rw [← hψ, changeLevel_apply_natCast]
      split_ifs <;> simp [f]
    rw [h1, gauss_induced (Nat.pos_of_ne_zero hc0) hr1 f]
    · intro b; simp [f]
    · intro a b; simp [f, map_mul]
    · intro b hb; simp only [f]
      apply MulChar.map_nonunit; rwa [ZMod.isUnit_iff_coprime]
  rw [hτ, norm_mul, norm_mul, mul_pow, mul_pow,
    norm_sq_gaussSum_of_isPrimitive (DirichletCharacter.primitiveCharacter_isPrimitive ψ)]
  have hμ : ‖(μ r : ℂ)‖ ^ 2 = if Squarefree r then 1 else 0 := by
    split_ifs with hs
    · have := ArithmeticFunction.abs_moebius_eq_one_of_squarefree hs
      rw [Complex.norm_intCast, ← Int.cast_abs, this]; norm_num
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]; simp
  have hχ : ‖f r‖ ^ 2 = if Nat.Coprime r c then 1 else 0 := by
    split_ifs with hcop
    · have := DirichletCharacter.unit_norm_eq_one χ (ZMod.unitOfCoprime r hcop)
      rw [ZMod.coe_unitOfCoprime] at this
      simp only [f, this, one_pow]
    · simp only [f]
      rw [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime])]; simp
  rw [hμ, hχ]
  split_ifs <;> simp_all

noncomputable def wq (q c : ℕ) : ℝ :=
  if Squarefree (q / c) ∧ Nat.Coprime (q / c) c then (c : ℝ) else 0

theorem totient_mul_sum_units_lift {q L : ℕ} [NeZero q] [NeZero L] (hqL : q ∣ L) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n L) (β : ℝ) :
    q.totient * ∑ b ∈ (univ : Finset (ZMod q)).filter IsUnit, ‖expTsum a ((b.val : ℝ) / q + β)‖ ^ 2 =
      ∑ Ψ : DirichletCharacter ℂ L,
        (if Ψ.conductor ∣ q then wq q Ψ.conductor else 0) * ‖Schar Ψ⁻¹ a β‖ ^ 2 := by
  classical
  have hcopq : ∀ n, a n ≠ 0 → Nat.Coprime n q := fun n hn => (hcop n hn).coprime_dvd_right hqL
  rw [totient_mul_sum_units ha hcopq]

  have himg : (univ : Finset (DirichletCharacter ℂ q)).image (DirichletCharacter.changeLevel hqL) =
      univ.filter (fun Ψ : DirichletCharacter ℂ L => Ψ.conductor ∣ q) := by
    ext Ψ
    simp only [mem_image, mem_univ, true_and, mem_filter]
    constructor
    · rintro ⟨ψ, rfl⟩
      rw [DirichletCharacter.conductor_changeLevel]
      exact DirichletCharacter.conductor_dvd_level ψ
    · intro h
      have hm := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd Ψ hqL).2 h
      rw [DirichletCharacter.mem_conductorSet_iff] at hm
      obtain ⟨_, ψ, hψ⟩ := hm
      exact ⟨ψ, hψ.symm⟩
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter, ← himg, sum_image fun ψ₁ _ ψ₂ _ h => DirichletCharacter.changeLevel_injective hqL h]
  refine sum_congr rfl fun ψ _ => ?_
  have hS : Schar (DirichletCharacter.changeLevel hqL ψ)⁻¹ a β = Schar ψ⁻¹ a β := by
    unfold Schar
    refine tsum_congr fun n => ?_
    by_cases han : a n = 0
    · simp [han]
    rw [← map_inv, changeLevel_apply_natCast, if_pos (hcop n han)]
  rw [DirichletCharacter.conductor_changeLevel, norm_sq_gaussSum, hS, wq]

end TernaryGoldbach
end

-- CharacterComparison
noncomputable section
open Finset Real TernaryGoldbach ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace GoldbachEnergy

theorem gaussSum_one_eq {q : ℕ} [NeZero q] :
    gaussSum (1 : DirichletCharacter ℂ q) ZMod.stdAddChar = (μ q : ℂ) := by
  have hq1 : 1 ≤ q := Nat.pos_of_ne_zero (NeZero.ne q)
  rw [← TernaryGoldbach.ramanujan_coprime q 1 hq1 (Nat.coprime_one_left q), gaussSum,
    TernaryGoldbach.sum_zmod_eq_sum_range, sum_filter]
  refine sum_congr rfl fun c hc => ?_
  have hcq := mem_range.1 hc
  by_cases h : q.Coprime c
  · have hu : IsUnit (c : ZMod q) := (ZMod.isUnit_iff_coprime c q).2 (Nat.Coprime.symm h)
    rw [if_pos h, MulChar.one_apply hu, one_mul, TernaryGoldbach.stdAddChar_natCast_eq_e]
    congr 1; push_cast; ring
  · have hu : ¬IsUnit (c : ZMod q) := fun hu =>
      h (Nat.Coprime.symm ((ZMod.isUnit_iff_coprime c q).1 hu))
    rw [if_neg h, MulChar.map_nonunit _ hu, zero_mul]

theorem character_inversion {q : ℕ} [NeZero q] {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q) (β : ℝ)
    {b : ZMod q} (hb : IsUnit b) : ∑ ψ : DirichletCharacter ℂ q, ψ b⁻¹ * (gaussSum ψ ZMod.stdAddChar * Schar ψ⁻¹ a β) =
      (q.totient : ℂ) * expTsum a ((b.val : ℝ) / q + β) := by
    simp_rw [← sum_char_mul_S _ ha hcop β, mul_sum]
    rw [sum_comm]
    have : ∀ c : ZMod q, ∑ ψ : DirichletCharacter ℂ q, ψ b⁻¹ * (ψ c * expTsum a (c.val / q + β)) =
        if b = c then (q.totient : ℂ) * expTsum a (c.val / q + β) else 0 := by
      intro c
      simp_rw [← mul_assoc, ← sum_mul, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hb c]
      split_ifs <;> simp
    rw [sum_congr rfl fun c _ => this c, sum_ite_eq]
    simp

theorem norm_Schar_le {d : ℕ} (χ : DirichletCharacter ℂ d) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (β : ℝ) : ‖Schar χ a β‖ ≤ ∑' n, ‖a n‖ := by
  have hle : ∀ n : ℕ, ‖a n * χ (n : ZMod d) * e (n * β)‖ ≤ ‖a n‖ := fun n => by
    rw [norm_mul, norm_mul, norm_e, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)
  have hs : Summable fun n : ℕ => ‖a n * χ (n : ZMod d) * e (n * β)‖ :=
    ha.of_nonneg_of_le (fun n => norm_nonneg _) hle
  exact (norm_tsum_le_tsum_norm hs).trans (Summable.tsum_le_tsum hle hs ha)

theorem summable_Schar {d : ℕ} (χ : DirichletCharacter ℂ d) {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (β : ℝ) :
    Summable fun n : ℕ => a n * χ (n : ZMod d) * e (n * β) := by
  refine Summable.of_norm (ha.of_nonneg_of_le (fun n => norm_nonneg _) fun n => ?_)
  rw [norm_mul, norm_mul, norm_e, mul_one]
  exact mul_le_of_le_one_right (norm_nonneg _) (DirichletCharacter.norm_le_one χ _)

theorem Schar_sub {d : ℕ} (χ : DirichletCharacter ℂ d) {a b : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hb : Summable fun n => ‖b n‖) (β : ℝ) :
    Schar χ (a - b) β = Schar χ a β - Schar χ b β := by
  unfold Schar
  rw [← (summable_Schar χ ha β).tsum_sub (summable_Schar χ hb β)]
  congr 1; ext n; simp only [Pi.sub_apply]; ring

noncomputable def coprimePart (q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ℂ := if Nat.Coprime n q then c n else 0

theorem norm_coprimePart_le (q : ℕ) (c : ℕ → ℂ) (n : ℕ) : ‖coprimePart q c n‖ ≤ ‖c n‖ := by
  unfold coprimePart; split_ifs <;> simp

theorem Schar_primitive {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) (c : ℕ → ℂ) (β : ℝ) :
    Schar ψ (coprimePart q c) β = Schar ψ.primitiveCharacter (coprimePart q c) β := by
  unfold Schar
  congr 1; ext n
  have h := changeLevel_apply_natCast (DirichletCharacter.conductor_dvd_level ψ)
    ψ.primitiveCharacter n
  rw [DirichletCharacter.changeLevel_primitiveCharacter] at h
  rw [h]
  unfold coprimePart
  split_ifs <;> simp

private theorem gauss_norm_le {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q) :
    ‖gaussSum ψ ZMod.stdAddChar‖ ≤ √q := by
  rw [← Real.sqrt_sq (norm_nonneg (gaussSum ψ ZMod.stdAddChar)), norm_sq_gaussSum ψ]
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) (DirichletCharacter.conductor_dvd_level ψ)
  split_ifs
  · exact Real.sqrt_le_sqrt (by exact_mod_cast hle)
  · exact Real.sqrt_le_sqrt (by positivity)

theorem coprime_character_error {q : ℕ} [NeZero q] {a : ℕ → ℂ}
    (ha : Summable fun n => ‖a n‖) (hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q)
    (β : ℝ) {b : ZMod q} (hb : IsUnit b) (M : ℂ) {E : ℝ}
    (hχ : ∀ ψ : DirichletCharacter ℂ q, ‖Schar ψ⁻¹ a β - (if ψ=1 then M else 0)‖ ≤ E) :
    ‖expTsum a (b.val/q+β) - ((μ q:ℂ)/q.totient)*M‖ ≤ √q*E := by
  classical
  let C := fun ψ : DirichletCharacter ℂ q => ψ b⁻¹ * gaussSum ψ ZMod.stdAddChar
  have hid := character_inversion ha hcop β hb
  have hu : IsUnit b⁻¹ := by
    rw [← hb.unit_spec, ZMod.inv_coe_unit]; exact Units.isUnit _
  have hmain : ∑ ψ : DirichletCharacter ℂ q, C ψ*(if ψ=1 then M else 0) = (μ q:ℂ)*M := by
    simp [C, mul_ite, MulChar.one_apply hu,gaussSum_one_eq]
  have hφ : (0:ℝ)<q.totient := by exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))
  have hφ' : (q.totient:ℂ) ≠ 0 := by exact_mod_cast hφ.ne'
  have herr : (q.totient:ℂ)*(expTsum a (b.val/q+β)-((μ q:ℂ)/q.totient)*M) =
      ∑ ψ : DirichletCharacter ℂ q, C ψ*(Schar ψ⁻¹ a β-(if ψ=1 then M else 0)) := by
    simp_rw [mul_sub]; rw [sum_sub_distrib,hmain]
    simp only [C,mul_assoc]; rw [hid]; field_simp
  have hC (ψ : DirichletCharacter ℂ q) : ‖C ψ‖ ≤ √q := by
    dsimp [C]; rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (DirichletCharacter.norm_le_one _ _)).trans (gauss_norm_le ψ)
  have he : 0 ≤ E := (norm_nonneg _).trans (hχ 1)
  have hc : Fintype.card (DirichletCharacter ℂ q)=q.totient := by
    rw [← Nat.card_eq_fintype_card,DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
  have hn := congrArg norm herr
  rw [norm_mul,Complex.norm_natCast] at hn
  apply (mul_le_mul_iff_right₀ hφ).mp
  rw [hn]
  apply (norm_sum_le ..).trans
  calc _ ≤ ∑ _ : DirichletCharacter ℂ q, √q*E := Finset.sum_le_sum fun ψ _ => by
         rw [norm_mul]; exact mul_le_mul (hC ψ) (hχ ψ) (norm_nonneg _) (Real.sqrt_nonneg _)
       _ = _ := by simp [hc,nsmul_eq_mul]

end GoldbachEnergy
end

-- TwistedWeights
noncomputable section
open ArithmeticFunction Real TernaryGoldbach TernaryGoldbach.Explicit
open scoped ArithmeticFunction

namespace GoldbachEnergy

theorem norm_amp_sum {N : ℝ} (h : 0<N) : Summable fun n => ‖(amp N n:ℂ)‖ := by
  have hp (n : ℕ) : 0 ≤ amp N n := mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
  simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _)] using amp_summable N h

theorem unit_character_bound {q : ℕ} (χ : DirichletCharacter ℂ q) :
    ‖Schar χ (fun n => (amp 1 n:ℂ)) 0‖ ≤ 6 := by
  have h := norm_Schar_le χ (norm_amp_sum zero_lt_one) 0
  have hnn (n : ℕ) : 0 ≤ amp 1 n := mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
  have h6 := norm_wave_one 0
  simp only [wave,mul_zero,e_zero,mul_one,← Complex.ofReal_tsum,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg hnn)] at h6
  apply h.trans; simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hnn _)] using h6

set_option maxHeartbeats 12000000 in
theorem Schar_sub_unit {q : ℕ} (χ : DirichletCharacter ℂ q) {N : ℝ} (hn : 0<N) (β : ℝ) :
    SsumG χ (cancelledWeight N (N*β)) N =
      Schar χ (fun n => (amp N n:ℂ)) β - Schar χ (fun n => (amp 1 n:ℂ)) 0 := by
  have h1 := summable_Schar χ (norm_amp_sum hn) β
  have h2 := summable_Schar χ (norm_amp_sum zero_lt_one) 0
  unfold Schar SsumG
  rw [← h1.tsum_sub h2]
  apply tsum_congr
  intro n
  have hz : (N:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht : (Λ n:ℂ)*cancelledWeight N (N*β) (n/N) =
      (amp N n:ℂ)*e (n*β)-(amp 1 n:ℂ) := by
    unfold cancelledWeight amp e; push_cast; rw [mul_sub]
    simp only [mul_assoc,div_one,← Complex.exp_add]
    apply congrArg₂ (fun z w : ℂ => z-w)
    · apply congrArg (fun z : ℂ => (Λ n:ℂ)*Complex.exp z)
      field_simp [hz]
    · apply congrArg (fun z : ℂ => (Λ n:ℂ)*Complex.exp z)
      field_simp [hz]
  simp only [mul_zero,e_zero,mul_one]
  linear_combination (norm := ring) χ (n : ZMod q) * ht

end GoldbachEnergy
end

-- PrincipalFormula
noncomputable section
open Complex Real MeasureTheory Filter Set TernaryGoldbach.Explicit
open scoped Topology

namespace GoldbachEnergy

theorem cancelled_pole {N : ℝ} (hN : 1 ≤ N) (β : ℝ) :
    mellin (cancelledWeight N (N*β)) 1*(N:ℂ) = principalWave N 1 β-1 := by
  have hN0 : (N:ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by linarith)
  rw [cancelled_mellin_right hN _ (by norm_num),Complex.Gamma_one,mul_one,
    Complex.cpow_neg_one,Complex.cpow_neg_one,sub_mul,inv_mul_cancel₀ hN0]
  congr 1
  unfold principalWave
  simp only [ArithmeticFunction.moebius_apply_one,Nat.totient_one,Nat.cast_one,Int.cast_one,div_one,Complex.ofReal_one]
  let z := twistRate (N*β)
  have h : ((1/N:ℝ):ℂ) - ((2*π*β:ℝ):ℂ)*I = z/(N:ℂ) := by
    dsimp [z,twistRate]; push_cast; field_simp <;> ring
  rw [h,one_div,inv_div]
  change z⁻¹ * (N:ℂ) = (N:ℂ)/z
  ring

theorem cancelled_zeta_formula {N : ℝ} (hN : 1 ≤ N) (β : ℝ) :
    ∃ T : ℕ → ℝ, (∀ k : ℕ, T k ∈ Icc ((k:ℝ)+1) ((k:ℝ)+2)) ∧
      Tendsto (fun k => ∑ s ∈ zerosRectD zetaF (T k), (multRectD zetaF (T k) s : ℂ)*
        (mellin (cancelledWeight N (N*β)) s*(N:ℂ)^s)) atTop
        (𝓝 (principalWave N 1 β - 1 - SsumG (1 : DirichletCharacter ℂ 1) (cancelledWeight N (N*β)) N -
          (1/(2*π):ℂ)*∫ y : ℝ, hZeta (cancelledWeight N (N*β)) N (((-1/2:ℝ):ℂ)+y*I))) := by
  obtain ⟨K,c,h⟩ := good_cancelled_weight hN (N*β)
  simpa only [cancelled_pole hN β] using explicit_formula_zeta h (show 0<N by linarith)

end GoldbachEnergy
end

-- ZetaCount
noncomputable section
open Real Complex Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

theorem zeta_growth_le_conductor_one (t : ℝ) : BPz2 t ≤ BP 1 t := by
  let a := |t|+22
  let b := 1.25*(|t|+11)
  have hab : a ≤ 2*b := by dsimp [a,b]; linarith [abs_nonneg t]
  have ha : 0≤a := by dsimp [a]; positivity
  have hb : 10≤b := by dsimp [b]; linarith [abs_nonneg t]
  have hb1 : 1≤b := by linarith
  have hsq := pow_le_pow_left₀ ha hab 2
  have h49 : b^4 ≤ b^9 := pow_le_pow_right₀ hb1 (by decide)
  have hcoeff : 9280 ≤ 2800*b := by linarith
  unfold BPz2 BP
  simp only [Nat.cast_one, one_pow, mul_one, Real.rpow_ofNat]
  change 9200*a*b^9+20*a^3*b^2 ≤ 1400*(1+1)*a*b^10
  calc _ ≤ 9200*a*b^9+20*a*(2*b)^2*b^2 := by
           rw [show 20*a^3=20*a*a^2 by ring]; gcongr
       _ = 9200*a*b^9 + 80*a*b^4 := by ring
       _ ≤ 9200*a*b^9 + 80*a*b^9 := by gcongr
       _ = 9280*(a*b^9) := by ring
       _ ≤ (2800*b)*(a*b^9) := mul_le_mul_of_nonneg_right hcoeff (by positivity)
       _ = _ := by ring

theorem zeta_count (T : ℝ) : JensenCount 1 (zerosRectD zetaF T) (multRectD zetaF T) := by
  intro S hS c r hr hr10 hball
  refine (sum_multRectD_le polyDatum_zeta2 S hS c hr hr10 hball).trans ?_
  apply div_le_div_of_nonneg_right _ (log_ratio_pos hr hr10).le
  apply Real.log_le_log (by unfold BPz2; positivity)
  exact div_le_div_of_nonneg_right (zeta_growth_le_conductor_one c) (by norm_num)

theorem zeta_critical_or_zero (rh : RiemannHypothesis) {T : ℝ} {s : ℂ}
    (hs : s ∈ zerosRectD zetaF T) : s=0 ∨ s.re=1/2 := by
  obtain ⟨hz,h0|⟨ha,hb⟩⟩ := zerosRectD_zetaF_cases hs
  · exact Or.inl h0
  · have hn : s ≠ 1 := by intro h; subst s; norm_num at hb
    rw [zetaF_of_ne hn] at hz
    apply Or.inr (rh s ((mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hn)) _ hn)
    rintro ⟨k,h⟩
    rw [h] at ha; push_cast at ha; norm_num [Complex.mul_re] at ha
    linarith [Nat.cast_nonneg (α := ℝ) k]

end GoldbachEnergy
end

-- CharacterError
noncomputable section
open Real Complex MeasureTheory Filter TernaryGoldbach TernaryGoldbach.Explicit
open scoped Topology

namespace GoldbachEnergy

def contourBudget (D N δ : ℝ) : ℝ :=
  leftCoeff D*Real.sqrt (2*π)*(Real.sqrt ‖twistRate δ‖+Real.sqrt N)*N^(-(1/2):ℝ)*
    (2/gapAngle (twistRate δ))

def charBudget (q : ℕ) (D N δ : ℝ) (g u : ZeroTiling) : ℝ :=
  residueBudget q N δ g u + contourBudget D N δ/(2*π) + 7

private theorem close_contour {X I₀ : ℂ} {V R : ℝ}
    (h : ‖-X-(1/(2*π):ℂ)*I₀‖ ≤ R) (hi : ‖I₀‖ ≤ V) : ‖X‖ ≤ R+V/(2*π) := by
  let A := (1/(2*π):ℂ)*I₀
  have ha : ‖A‖ ≤ V/(2*π) := by
    dsimp only [A]; rw [norm_mul,norm_div,norm_one,norm_mul,Complex.norm_ofNat,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos Real.pi_pos,div_mul_eq_mul_div,one_mul]
    exact div_le_div_of_nonneg_right hi (by positivity)
  change ‖-X-A‖ ≤ R at h
  calc ‖X‖ = ‖-X-A+A‖ := by rw [sub_add_cancel,norm_neg]
       _ ≤ _ := (norm_add_le _ _).trans (add_le_add h ha)

theorem nonprincipal_wave_error {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hχ : χ ≠ 1)
    (grh : ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {N : ℝ} (hn : 1 ≤ N) (β : ℝ) (g u : ZeroTiling) :
    ‖Schar χ (fun n => (amp N n:ℂ)) β‖ ≤ charBudget q (DN q) N (N*β) g u := by
  let δ := N*β
  obtain ⟨T,_,hl⟩ := cancelled_character_formula hp hχ hn δ
  have hb := le_of_tendsto' ((continuous_norm.tendsto _).comp hl)
    (fun k => rectangle_residues hp hχ grh hn δ (T k) g u)
  have h := close_contour hb (cancelled_left_integral hp hχ hn δ)
  rw [Schar_sub_unit χ (by linarith : 0<N) β] at h
  let X := Schar χ (fun n => (amp N n:ℂ)) β
  let U := Schar χ (fun n => (amp 1 n:ℂ)) 0
  change ‖X-U‖ ≤ _ at h
  have hu := unit_character_bound χ
  change ‖U‖ ≤ 6 at hu
  have ht := norm_add_le (X-U) U
  rw [sub_add_cancel] at ht
  change ‖X‖ ≤ _
  unfold charBudget contourBudget
  linarith only [ht,h,hu]

theorem principal_wave_error (rh : RiemannHypothesis) {N : ℝ} (hn : 1≤N) (β : ℝ)
    (g u : ZeroTiling) :
    ‖Schar (1 : DirichletCharacter ℂ 1) (fun n => (amp N n:ℂ)) β-principalWave N 1 β‖ ≤
      charBudget 1 3 N (N*β) g u := by
  let δ := N*β
  obtain ⟨T,_,hl⟩ := cancelled_zeta_formula hn β
  have hb := le_of_tendsto' ((continuous_norm.tendsto _).comp hl)
    (fun k => rectangle_residues_of_count (zeta_count (T k))
      (fun _ hs => zeta_critical_or_zero rh hs) hn δ g u)
  let X := Schar (1 : DirichletCharacter ℂ 1) (fun n => (amp N n:ℂ)) β
  let U := Schar (1 : DirichletCharacter ℂ 1) (fun n => (amp 1 n:ℂ)) 0
  let P := principalWave N 1 β
  rw [Schar_sub_unit _ (by linarith : 0<N) β] at hb
  change ‖P-1-(X-U)-_‖ ≤ _ at hb
  rw [show P-1-(X-U) = -((X-P)-(U-1)) by ring] at hb
  have h := close_contour hb (cancelled_zeta_left_integral hn δ)
  have hu := unit_character_bound (1 : DirichletCharacter ℂ 1)
  change ‖U‖ ≤ 6 at hu
  have hU : ‖U-1‖ ≤ 7 := by have h' := norm_sub_le U 1; rw [norm_one] at h'; linarith
  have ht := norm_add_le ((X-P)-(U-1)) (U-1)
  rw [sub_add_cancel] at ht
  change ‖X-P‖ ≤ _
  unfold charBudget contourBudget
  linarith only [ht,h,hU]

end GoldbachEnergy
end

-- BadPrimes
noncomputable section
open Real Finset ArithmeticFunction
open scoped ArithmeticFunction

namespace GoldbachEnergy

def badLambda (q n : ℕ) : ℝ := if n.Coprime q then 0 else Λ n

private theorem badLambda_nonneg (q n : ℕ) : 0 ≤ badLambda q n := by
  unfold badLambda; split <;> simp

theorem bad_pre (q k : ℕ) (hq : 0<q) :
    pre (badLambda q) k ≤ (Nat.log 2 k:ℝ)*Real.log q := by
  let j := Nat.log 2 k
  let D := (q^j).divisors
  have hle (n : ℕ) (hn : n ≤ k) :
      badLambda q n ≤ if n ∈ D then Λ n else 0 := by
    by_cases hc : n.Coprime q
    · rw [badLambda,if_pos hc]; split
      · exact vonMangoldt_nonneg
      · exact le_rfl
    by_cases hm : Λ n = 0
    · simp [badLambda,hm]
    obtain ⟨e,he,_,p,_,rfl,hp⟩ := (isPrimePow_nat_iff_bounded_log _).mp (vonMangoldt_ne_zero_iff.mp hm)
    have hpq : p ∣ q := by
      by_contra h; exact hc ((hp.coprime_iff_not_dvd.mpr h).pow_left _)
    have hej : e ≤ j := he.trans (Nat.log_monotone hn)
    have hd : p^e ∈ D := Nat.mem_divisors.mpr
      ⟨(pow_dvd_pow p hej).trans (pow_dvd_pow_of_dvd hpq j),pow_ne_zero _ hq.ne'⟩
    simp [badLambda,hc,hd]
  have hz : badLambda q 0 = 0 := by simp [badLambda]
  have heq : pre (badLambda q) k = ∑ n ∈ range (k+1), badLambda q n := by
    simp [pre,sum_range_succ',hz]
  rw [heq]
  calc _ ≤ ∑ n ∈ range (k+1), if n ∈ D then Λ n else 0 :=
            sum_le_sum fun n hn => hle n (by have := mem_range.mp hn; omega)
       _ = ∑ n ∈ (range (k+1)).filter (· ∈ D), Λ n := (sum_filter ..).symm
       _ ≤ ∑ n ∈ D, Λ n := sum_le_sum_of_subset_of_nonneg
            (fun n hn => (mem_filter.mp hn).2) (fun _ _ _ => vonMangoldt_nonneg)
       _ = _ := by rw [show D=(q^j).divisors from rfl,vonMangoldt_sum,Nat.cast_pow,Real.log_pow]

theorem bad_mass (q : ℕ) (hq : 0<q) {N : ℝ} (hN : 1 ≤ N) :
    ∑' n : ℕ, badLambda q n*Real.exp (-(n:ℝ)/N) ≤
      (Real.log q/Real.log 2)*(1+Real.log N) := by
  let C := Real.log q/Real.log 2
  have hN0 : 0<N := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hq0 : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast hq)
  have hC : 0 ≤ C := div_nonneg hq0 hl2.le
  have hpre (k : ℕ) : pre (badLambda q) k ≤ C/N*k + C*Real.log N := by
    rcases k.eq_zero_or_pos with rfl|hk
    · simp [pre]; exact mul_nonneg hC (Real.log_nonneg hN)
    have hk' : (0:ℝ)<k := by exact_mod_cast hk
    have hl := Real.log_le_log (by positivity : 0<(2:ℝ)^(Nat.log 2 k))
      (show (2:ℝ)^(Nat.log 2 k) ≤ k by exact_mod_cast Nat.pow_log_le_self 2 hk.ne')
    rw [Real.log_pow] at hl
    have ht := Real.log_le_sub_one_of_pos (div_pos hk' hN0)
    rw [Real.log_div hk'.ne' hN0.ne'] at ht
    have hh := mul_le_mul_of_nonneg_left (show Real.log k ≤ k/N+Real.log N by linarith) hC
    have hbase : (Nat.log 2 k:ℝ)*Real.log q ≤ C*Real.log k := by
      dsimp [C]; rw [div_mul_eq_mul_div,le_div_iff₀ hl2]
      nlinarith only [mul_le_mul_of_nonneg_right hl hq0]
    apply (bad_pre q k hq).trans (hbase.trans (hh.trans_eq _))
    ring
  apply Real.tsum_le_of_sum_range_le (fun n => mul_nonneg (badLambda_nonneg q n) (Real.exp_pos _).le)
  intro k; cases k with
  | zero => simpa using mul_nonneg hC (show 0≤1+Real.log N by linarith [Real.log_nonneg hN])
  | succ k =>
    have h := weighted_exp (t := 1/N) (one_div_pos.mpr hN0) (div_nonneg hC hN0.le) hpre k
    have hz : badLambda q 0=0 := by simp [badLambda]
    rw [sum_range_succ']; simp only [hz,zero_mul,add_zero]
    unfold weighted at h
    calc _ = ∑ i ∈ range k, badLambda q (i+1)*Real.exp (-(1/N))^(i+1) := by
           apply sum_congr rfl; intro i _; rw [← Real.exp_nat_mul]; congr 2; push_cast; ring
         _ ≤ _ := h
         _ = _ := by change C/N/(1/N)+C*Real.log N = C*(1+Real.log N); field_simp

end GoldbachEnergy
end

-- FullWaveComparison
noncomputable section
open Real TernaryGoldbach ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.Moebius

namespace GoldbachEnergy

theorem primitive_character_error {q : ℕ} [NeZero q] {c : ℕ → ℂ}
    (hc : Summable fun n => ‖c n‖) (β : ℝ) {b : ZMod q} (hb : IsUnit b) {M : ℂ} {E D : ℝ}
    (hD : ∑' n, ‖c n - coprimePart q c n‖ ≤ D)
    (hchar : ∀ ψ : DirichletCharacter ℂ q,
      ‖Schar ψ⁻¹.primitiveCharacter c β - (if ψ = 1 then M else 0)‖ ≤ E) :
    ‖expTsum c (b.val/q+β)-((μ q:ℂ)/q.totient)*M‖ ≤ D+√q*(E+D) := by
  classical
  set a := coprimePart q c with ha_def
  have ha : Summable fun n => ‖a n‖ :=
    hc.of_nonneg_of_le (fun n => norm_nonneg _) (norm_coprimePart_le q c)
  have hca : Summable fun n => ‖c n - a n‖ := (hc.add ha).of_nonneg_of_le (fun n => norm_nonneg _)
    fun n => norm_sub_le _ _
  have hcop : ∀ n, a n ≠ 0 → Nat.Coprime n q := fun n hn => by
    by_contra h; exact hn (by simp [ha_def, coprimePart, h])
  have hD0 : 0 ≤ D := (tsum_nonneg fun n => norm_nonneg _).trans hD
  have hE0 : 0 ≤ E := (norm_nonneg _).trans (hchar 1)
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))

  have hsplit : expTsum c ((b.val : ℝ) / q + β) =
      expTsum a ((b.val : ℝ) / q + β) + expTsum (c - a) ((b.val : ℝ) / q + β) := by
    unfold expTsum
    have s1 : Summable fun n : ℕ => a n * e (n * ((b.val : ℝ) / q + β)) :=
      Summable.of_norm (ha.congr fun n => by rw [norm_mul_e])
    have s2 : Summable fun n : ℕ => (c - a) n * e (n * ((b.val : ℝ) / q + β)) :=
      Summable.of_norm (hca.congr fun n => by rw [norm_mul_e]; rfl)
    rw [← s1.tsum_add s2]
    congr 1; ext n; simp only [Pi.sub_apply]; ring
  have hrest : ‖expTsum (c - a) ((b.val : ℝ) / q + β)‖ ≤ D := by
    refine (norm_tsum_le_tsum_norm ?_).trans ?_
    · exact hca.congr fun n => by rw [norm_mul_e]; rfl
    · refine le_trans (le_of_eq ?_) hD
      congr 1; ext n; rw [norm_mul_e]; rfl
  have hψ (ψ : DirichletCharacter ℂ q) : ‖Schar ψ⁻¹ a β-(if ψ=1 then M else 0)‖ ≤ E+D := by
    rw [ha_def,Schar_primitive,← ha_def]
    let ξ := ψ⁻¹.primitiveCharacter
    have hs := Schar_sub ξ hc ha β
    have hh : Schar ξ a β - (if ψ=1 then M else 0) =
        (Schar ξ c β-(if ψ=1 then M else 0))-Schar ξ (c-a) β := by rw [hs]; ring
    change ‖Schar ξ a β-(if ψ=1 then M else 0)‖ ≤ _
    rw [hh]
    exact (norm_sub_le _ _).trans (add_le_add (hchar ψ) ((norm_Schar_le ξ hca β).trans hD))
  have hcop' := coprime_character_error ha hcop β hb M hψ
  rw [hsplit,add_sub_right_comm]
  exact (norm_add_le _ _).trans ((add_le_add hcop' hrest).trans_eq (add_comm _ _))

theorem wave_from_primitive_characters {N : ℝ} (hn : 1≤N) {q : ℕ} [NeZero q]
    (β : ℝ) {b : ZMod q} (hb : IsUnit b) {E : ℝ}
    (hchar : ∀ ψ : DirichletCharacter ℂ q,
      ‖Schar ψ⁻¹.primitiveCharacter (fun n => (amp N n:ℂ)) β -
        (if ψ=1 then principalWave N 1 β else 0)‖ ≤ E) :
    let D := (Real.log q/Real.log 2)*(1+Real.log N)
    ‖wave N (b.val/q+β)-principalWave N q β‖ ≤ D+√q*(E+D) := by
  let c := fun n => (amp N n:ℂ)
  have hnn (n : ℕ) : 0 ≤ amp N n := mul_nonneg vonMangoldt_nonneg (Real.exp_pos _).le
  have hc : Summable fun n => ‖c n‖ := by
    simpa [c,Real.norm_eq_abs,abs_of_nonneg (hnn _)] using amp_summable N (by linarith)
  have hd (n : ℕ) : ‖c n-coprimePart q c n‖ = badLambda q n*Real.exp (-(n:ℝ)/N) := by
    by_cases h : n.Coprime q
    · rw [coprimePart,badLambda,if_pos h,if_pos h,sub_self,norm_zero,zero_mul]
    · rw [coprimePart,badLambda,if_neg h,if_neg h,sub_zero]
      exact (Complex.norm_real _).trans ((Real.norm_eq_abs _).trans (abs_of_nonneg (hnn n)))
  have hD := bad_mass q (Nat.pos_of_ne_zero (NeZero.ne q)) hn
  simp_rw [← hd] at hD
  have h := primitive_character_error (c := c) hc β hb hD hchar
  have hm : ((μ q:ℂ)/q.totient)*principalWave N 1 β=principalWave N q β := by
    unfold principalWave; push_cast; simp [ArithmeticFunction.moebius_apply_one]; ring
  rwa [hm] at h

end GoldbachEnergy
end

-- RationalError
noncomputable section
open Real Finset TernaryGoldbach TernaryGoldbach.Explicit

namespace GoldbachEnergy

def conductorBudget (q : ℕ) (N δ : ℝ) (g u : ZeroTiling) : ℝ :=
  max (charBudget 1 3 N δ g u)
    ((insert 1 q.divisors).sup' (insert_nonempty _ _) fun d => charBudget d (DN d) N δ g u)

private theorem level_one_eq {d : ℕ} (hd : d=1) (χ : DirichletCharacter ℂ d) (a : ℕ → ℂ) (β : ℝ) :
    Schar χ a β = Schar (1 : DirichletCharacter ℂ 1) a β := by
  subst d
  unfold Schar
  congr 1; ext n
  rw [Subsingleton.elim (n : ZMod 1) 1,map_one,map_one]

theorem rational_wave_error (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {N : ℝ} (hn : 1 ≤ N) {q : ℕ} [NeZero q] (β : ℝ) {b : ZMod q} (hb : IsUnit b)
    (g u : ZeroTiling) :
    let D := (Real.log q/Real.log 2)*(1+Real.log N)
    ‖wave N (b.val/q+β)-principalWave N q β‖ ≤ D+Real.sqrt q*(conductorBudget q N (N*β) g u+D) := by
  apply wave_from_primitive_characters hn β hb
  intro ψ
  classical
  by_cases h : ψ=1
  · subst ψ; rw [if_pos rfl,inv_one,level_one_eq DirichletCharacter.conductor_one]
    exact (principal_wave_error rh hn β g u).trans (le_max_left _ _)
  · rw [if_neg h,sub_zero]
    let ξ := ψ⁻¹
    letI : NeZero ξ.conductor := ⟨ξ.conductor_ne_zero⟩
    have hp := ξ.primitiveCharacter_isPrimitive
    have hξ : ξ.primitiveCharacter ≠ 1 := by
      intro e
      have hd : ξ.conductor = 1 := (DirichletCharacter.isPrimitive_def _).mp hp ▸
        (DirichletCharacter.eq_one_iff_conductor_eq_one.mp e)
      have h' := DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hd
      exact h (by simpa [ξ] using h')
    have hc := nonprincipal_wave_error hp hξ (grh _ _ hp) hn β g u
    apply hc.trans (le_trans _ (le_max_right _ _))
    exact le_sup' (fun d => charBudget d (DN d) N (N*β) g u)
      (mem_insert_of_mem (Nat.mem_divisors.mpr ⟨ξ.conductor_dvd_level,NeZero.ne _⟩))

end GoldbachEnergy
end

-- RationalCoordinates
noncomputable section
open Real TernaryGoldbach TernaryGoldbach.Explicit

namespace GoldbachEnergy

def twistedBudget (N : ℝ) (q : ℕ) (δ : ℝ) (g u : ZeroTiling) : ℝ :=
  let D := (Real.log q/Real.log 2)*(1+Real.log N)
  D+Real.sqrt q*(conductorBudget q N δ g u+D)

theorem wave_add_int (N x : ℝ) (k : ℤ) : wave N (x+k) = wave N x := by
  unfold wave
  apply tsum_congr; intro n
  have he (m : ℤ) : e (m:ℝ) = 1 := by
    rw [e, show 2*(π:ℂ)*Complex.I*((m:ℝ):ℂ) = m*(2*π*Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [mul_add,e_add,show (n:ℝ)*(k:ℝ) = ((n*k:ℤ):ℝ) by push_cast; rfl,he,mul_one]

theorem error_at_rational (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {N : ℝ} (hn : 1≤N) (r : ℚ) (β : ℝ) (g u : ZeroTiling) :
    ‖wave N (r+β)-principalWave N r.den β‖ ≤ twistedBudget N r.den (N*β) g u := by
  letI : NeZero r.den := ⟨r.pos.ne'⟩
  let b : ZMod r.den := r.num
  have hb : IsUnit b := by
    apply (ZMod.coe_int_isUnit_iff_isCoprime _ _).mpr
    rw [isCoprime_comm,Int.isCoprime_iff_gcd_eq_one]
    exact r.reduced
  have hmod : (b.val:ℤ) = r.num % r.den := ZMod.val_intCast r.num
  have hsplit := Int.emod_add_mul_ediv r.num (r.den:ℤ)
  rw [← hmod] at hsplit
  have hR : (b.val:ℝ)+(r.den:ℝ)*((r.num/r.den:ℤ):ℝ)=(r.num:ℝ) := by exact_mod_cast hsplit
  have decomp : (r:ℝ)+β = ((b.val:ℝ)/r.den+β)+((r.num/r.den:ℤ):ℝ) := by
    rw [Rat.cast_def]
    field_simp [show (r.den:ℝ)≠0 by exact_mod_cast r.pos.ne']; linarith only [hR]
  rw [decomp,wave_add_int]
  exact rational_wave_error rh grh hn β hb g u

end GoldbachEnergy
end

-- MajorNumerics
noncomputable section
open Real MeasureTheory Finset TernaryGoldbach

namespace GoldbachEnergy

def MajorBudgetAt (N : ℝ) : Prop :=
  ∀ q : ℕ, 0<q → (q:ℝ) ≤ modulusCutoff N → ∀ δ : ℝ, |δ| ≤ 2*Real.log N/q.totient →
    ∃ g u : ZeroTiling, twistedBudget N q δ g u ≤ 0.001*N/Real.log N

theorem major_of_numeric (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {N : ℕ} (hn : 2*10^19 ≤ N) (hnum : MajorBudgetAt N) :
    (restrictedModel N).re - 0.0032*(N:ℝ)^2 ≤
      (∫ x in Set.Ioc (0:ℝ) 1 \ minorArcs N, integrand N x).re := by
  have hn' : (2:ℝ)*10^19 ≤ N := by exact_mod_cast hn
  have h1 : (1:ℝ)≤N := le_trans (by norm_num) hn'
  have hpos : (0:ℝ)<N := lt_of_lt_of_le zero_lt_one h1
  apply major_of_local_errors hn
  intro q hq b hb x hx
  have hq0 : 0<q := (Finset.mem_Icc.mp hq).1
  have hlim : (q:ℝ)≤ modulusCutoff N := (Nat.le_floor_iff (by unfold modulusCutoff; positivity)).mp (Finset.mem_Icc.mp hq).2
  have hl (r : ℚ) (hr : r.den=q) (hw : |x-(r:ℝ)| ≤ radius N q) :
      ‖wave N x-principalWave N q (x-r)‖ ≤ 0.001*N/Real.log N := by
    let β := x-(r:ℝ)
    have hφ : (q.totient:ℝ)≠0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
    have hs : |(N:ℝ)*β| ≤ 2*Real.log N/q.totient := by
      rw [abs_mul,abs_of_pos hpos]
      apply (mul_le_mul_of_nonneg_left hw hpos.le).trans_eq
      unfold radius; field_simp [hpos.ne',hφ]
    obtain ⟨g,u,hu⟩ := hnum q hq0 hlim _ hs
    have hh := error_at_rational rh grh h1 r β g u
    rw [hr,show (r:ℝ)+β=x by dsimp [β]; ring] at hh
    exact hh.trans hu
  have ha := hx.2
  by_cases h : q=1
  · subst q
    have hb0 : b < 1 := mem_range.mp (mem_filter.mp hb).1
    have : b=0 := by omega
    subst b; rw [arcAtom,if_pos rfl] at ha
    rcases ha with ha|ha
    · have hh := hl 0 rfl (by simpa [abs_of_nonneg ha.1] using ha.2)
      simpa [localModel,not_lt.mpr ha.2] using hh
    · have hs := radius_one_small hn'
      have he : radius N 1 < x := by linarith [ha.1]
      have hh := hl 1 rfl (by rw [Rat.cast_one,abs_of_nonpos (by linarith [ha.2])]; linarith [ha.1])
      simpa [localModel,he] using hh
  · let r := reducedCentre q b hq0 (mem_filter.mp hb).2
    have hr : (r:ℝ)=(b:ℝ)/q := by rw [Rat.cast_def]; simp [r,reducedCentre]
    rw [arcAtom,if_neg h] at ha
    have hh := hl r rfl (by rw [hr,abs_le]; constructor <;> linarith [ha.1,ha.2])
    simpa only [localModel,h,false_and,if_false,hr] using hh

end GoldbachEnergy
end

-- LowerRatio
noncomputable section
open Real
namespace GoldbachEnergy

theorem lower_principal_ratio {N : ℝ} (hn : 2*10^19 ≤ N) (q : ℕ)
    (hq : 1.1*(Real.log N)^2 < q) : Real.log N/(q.totient:ℝ) < 0.096 := by
  have hn0 : 0 < N := lt_of_lt_of_le (by norm_num) hn
  have hL : 44 ≤ Real.log N := by
    apply (Real.le_log_iff_exp_le hn0).mpr
    calc Real.exp 44 = Real.exp 1^44 := by rw [← Real.exp_nat_mul]; norm_num
         _ ≤ (2.7182818286:ℝ)^44 := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le _
         _ ≤ 2*10^19 := by norm_num
         _ ≤ _ := hn
  have hqi : 2100 ≤ q := by
    by_contra! hc
    have h' : (q:ℝ) ≤ 2099 := by exact_mod_cast (show q ≤ 2099 by omega)
    nlinarith [sq_nonneg (Real.log N-44)]
  have hφ : (99:ℝ)*q < (q.totient:ℝ)^2 := by exact_mod_cast LowerDenominators.lower_phi_ratio q hqi
  have hf : (0:ℝ)<q.totient := by exact_mod_cast (Nat.totient_pos.mpr (show 0<q by omega))
  rw [div_lt_iff₀ hf]
  by_contra! hu
  have hs := sq_le_sq' (show -(Real.log N) ≤ 0.096*(q.totient:ℝ) by linarith) hu
  nlinarith

end GoldbachEnergy
end

-- MinorNumerics
noncomputable section
open Real TernaryGoldbach

namespace GoldbachEnergy

def minorOrder (N : ℝ) := (if N < 10^20 then 900 else 4900)*(Real.log N)^4
def minorConstant (N : ℝ) := if N < 10^20 then (0.096:ℝ) else 0.088

theorem lower_principal_on_minor {N α : ℝ} (hn : 2*10^19 ≤ N)
    (hα : α ∈ minorArcs N) (r : ℚ) :
    ‖principalWave N r.den (α-r)‖ ≤ minorConstant N*N/Real.log N := by
  unfold minorConstant; split
  · have hn1 : 1<N := lt_of_lt_of_le (by norm_num) hn
    have hn0 : 0<N := lt_trans zero_lt_one hn1
    have hl := Real.log_pos hn1
    by_cases hq : (r.den:ℝ) ≤ modulusCutoff N
    · exact (principal_small_q hn1 hα.2 hq).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hn0.le) hl.le)
    · have hratio := lower_principal_ratio hn r.den (lt_of_not_ge hq)
      have hφ : (0:ℝ)<r.den.totient := by exact_mod_cast Nat.totient_pos.mpr r.pos
      rw [div_lt_iff₀ hφ] at hratio
      apply (norm_principal N _ _ hn0 r.pos).trans
      rw [le_div_iff₀ hl,div_mul_eq_mul_div,div_le_iff₀ hφ]
      nlinarith only [mul_le_mul_of_nonneg_left hratio.le hn0.le]
  · exact principal_on_minor (by linarith) hα r

theorem norm_principal_twist {N : ℝ} (hn : 0<N) {q : ℕ} (hq : 0<q) (β : ℝ) :
    ‖principalWave N q β‖ ≤ (N/q.totient)/‖twistRate (N*β)‖ := by
  have hpos : 0 < ‖twistRate (N*β)‖ := by
    apply norm_pos_iff.mpr; intro h; have hr := congrArg Complex.re h; simp [twistRate] at hr
  apply norm_principal_of_den hq hn hpos
  have hv : twistRate (N*β) = (((1/N:ℝ):ℂ)-((2*π*β:ℝ):ℂ)*Complex.I)*(N:ℂ) := by
    unfold twistRate; push_cast; field_simp [show (N:ℂ) ≠ 0 by exact_mod_cast hn.ne']
  rw [hv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn,mul_div_cancel_right₀ _ hn.ne']

def minorPrincipalBudget (N : ℝ) (q : ℕ) (δ : ℝ) :=
  min (minorConstant N*N/Real.log N) ((N/q.totient)/‖twistRate δ‖)

def MinorBudgetAt (N : ℝ) : Prop :=
  ∀ q : ℕ, 0<q → (q:ℝ) ≤ minorOrder N → ∀ δ : ℝ, |δ| ≤ N/(minorOrder N*q) →
    ∃ g u : ZeroTiling, twistedBudget N q δ g u + minorPrincipalBudget N q δ ≤ 0.315*N/Real.log N

theorem minor_of_numeric (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {N : ℝ} (hn : 2*10^19 ≤ N) (hnum : MinorBudgetAt N) :
    ∀ α ∈ minorArcs N, ‖wave N α‖ ≤ 0.315*N/Real.log N := by
  have hn0 : 0<N := lt_of_lt_of_le (by norm_num) hn
  have hL := log_two_e19 hn
  have h4 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤44) hL 4
  have ht : 1 ≤ minorOrder N := by unfold minorOrder; split <;> linarith
  intro α hα
  obtain ⟨r,hq,hβ⟩ := rational_cover (x := α) ht
  let β := α-(r:ℝ)
  have hd : |N*β| ≤ N/(minorOrder N*r.den) := by
    rw [abs_mul,abs_of_pos hn0]
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hβ hn0.le
  obtain ⟨g,u,hu⟩ := hnum r.den r.pos hq _ hd
  have h := error_at_rational rh grh (le_trans (by norm_num) hn : 1≤N) r β g u
  rw [show (r:ℝ)+β=α by dsimp [β]; ring] at h
  have hp : ‖principalWave N r.den β‖ ≤ minorPrincipalBudget N r.den (N*β) :=
    le_min (lower_principal_on_minor hn hα r) (norm_principal_twist hn0 r.pos β)
  have htri := norm_add_le (wave N α-principalWave N r.den β) (principalWave N r.den β)
  rw [sub_add_cancel] at htri
  exact htri.trans ((add_le_add h hp).trans hu)

end GoldbachEnergy
end

-- NumericAssembly
noncomputable section
open Real MeasureTheory TernaryGoldbach GoldbachEnergy GoldbachRoute
namespace GoldbachFinite

theorem large_from_numeric (rh : RiemannHypothesis)
    (grh : ∀ (d : ℕ) [NeZero d] (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
      ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s=0 → s.re=1/2)
    {N : ℕ} (ho : Odd N) (hn : 2*10^19≤N)
    (hmin : MinorBudgetAt N) (hmaj : MajorBudgetAt N) : IsSumOfThreePrimes N := by
  have hnr : (2:ℝ)*10^19≤N := by exact_mod_cast hn
  apply primes_from_two_e19_comparison ho hn (minor_of_numeric rh grh hnr hmin)
  have hh := major_of_numeric rh grh hn hmaj
  linarith only [hh,sq_nonneg (N:ℝ)]

end GoldbachFinite
end

-- LongRay
noncomputable section
open Real Complex TernaryGoldbach.Explicit

namespace GoldbachEnergy

theorem inverse_norm_le_gap (δ : ℝ) : 1/‖twistRate δ‖ ≤ gapAngle (twistRate δ) := by
  have hre : 0 < (twistRate δ).re := by simp [twistRate]
  have hz : twistRate δ ≠ 0 := by intro h; rw [h] at hre; simp at hre
  have hd : 0 ≤ gapAngle (twistRate δ) := (sub_pos.mpr (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre))).le
  have hh := Real.sin_le hd
  unfold gapAngle at hh; rw [Real.sin_pi_div_two_sub,Real.cos_abs,Complex.cos_arg hz] at hh
  simpa only [gapAngle,twistRate,Complex.sub_re,Complex.one_re,Complex.mul_re,Complex.I_re,Complex.ofReal_im,
    mul_zero,zero_mul,sub_zero] using hh

theorem geometric_ratio_le {x : ℝ} (hx : 0 < x) : Real.exp (-x)/(1-Real.exp (-x)) ≤ 1/x := by
  have h : 0 < 1-Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  rw [div_le_div_iff₀ h hx]
  have h₁ := Real.add_one_le_exp x
  have h₂ := mul_le_mul_of_nonneg_right h₁ (Real.exp_pos (-x)).le
  rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h₂
  linarith

theorem ray_simple {q : ℕ} [NeZero q] (z : ℂ) (dir A W Y : ℝ)
    (hd : 0 < π/2-dir*z.arg) (hW : 0<W) (hW' : W≤18) (hA : 0≤A)
    (hY : 1 ≤ Y*(π/2-dir*z.arg)) :
    rayBound q z dir A W Y ≤
      (Real.sqrt (2*π)/Real.sqrt ‖z‖/Real.log (10/Real.sqrt (9/4+(W/2)^2)))*
      (Real.log (BP q Y/0.355)+11)*(1+1/((π/2-dir*z.arg)*W)) := by
  let d := π/2-dir*z.arg
  let x := d*W
  let r := Real.exp (-x)
  let K := Real.sqrt (2*π)/Real.sqrt ‖z‖ / Real.log (10/Real.sqrt (9/4+(W/2)^2))
  have hx : 0<x := mul_pos hd hW
  have hden : 0 < 1-r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  have hY0 : 0<Y := by by_contra! hn; linarith [mul_nonpos_of_nonpos_of_nonneg hn hd.le]
  have hL : 0 < Real.log (10/Real.sqrt (9/4+(W/2)^2)) := by
    apply log_ratio_pos (by positivity)
    apply (Real.sqrt_lt' (by norm_num)).mpr
    nlinarith [mul_self_le_mul_self hW.le hW']
  have hK : 0≤K := by unfold K; positivity
  have hratio : r/(1-r) ≤ 1/x := geometric_ratio_le hx
  have hsum : 1/(1-r) ≤ 1+1/x := by
    have he : 1/(1-r)=1+r/(1-r) := by field_simp; ring
    rw [he]; linarith
  have hslope : (11*W/Y)*(r/(1-r)) ≤ 11 := by
    apply (mul_le_mul_of_nonneg_left hratio (by positivity : 0≤11*W/Y)).trans
    rw [mul_one_div,div_le_iff₀ hx,div_le_iff₀ hY0]
    dsimp [x,d]; nlinarith only [mul_le_mul_of_nonneg_right hY hW.le]
  have hlog := (log_BP_pos q Y).le
  have he := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hd.le hA))
  change Real.exp (-(d*A)) ≤ 1 at he
  have hp := mul_le_mul_of_nonneg_left he hK
  rw [mul_one] at hp
  unfold rayBound
  change _ ≤ K*(Real.log (BP q Y/0.355)+11)*(1+1/x)
  calc _ = (K*Real.exp (-(d*A))) * (Real.log (BP q Y/0.355)+(11*W/Y)*(r/(1-r))) * (1/(1-r)) := by
           dsimp only [K,d,r,x]; simp only [div_eq_mul_inv,← inv_pow]; ring
       _ ≤ _ := mul_le_mul (mul_le_mul hp (add_le_add (le_refl _) hslope) (by positivity) hK)
           hsum (by exact one_div_nonneg.mpr hden.le) (mul_nonneg hK (by linarith))

end GoldbachEnergy
end

-- TailHeight
noncomputable section
open Real TernaryGoldbach.Explicit

namespace GoldbachEnergy

private theorem constant_log_bounds :
    Real.log 4900 ≤ 9 ∧ Real.log 100 ≤ 4.7 ∧ Real.log 125 ≤ 5 := by
  constructor
  · have h := upper_log_certificate 9 0 4900 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
    simpa using h
  constructor
  · have h := upper_log_certificate 4 (7/10) 100 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
    norm_num at h ⊢; linarith
  · have h := upper_log_certificate 5 0 125 (by norm_num) (by norm_num) (by norm_num) (by norm_num [expPoly])
    simpa using h

theorem tail_log_level {L : ℝ} (hL : 100≤L) (q : ℕ) (hq : 0<q) (hl : (q:ℝ)≤4900*L^4) :
    Real.log q ≤ 0.28*L := by
  have hL0 : 0<L := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0<L/100 by positivity)
  rw [Real.log_div hL0.ne' (by norm_num)] at h
  have hi := Real.log_le_log (by exact_mod_cast hq : 0<(q:ℝ)) hl
  rw [Real.log_mul (by norm_num) (pow_pos hL0 4).ne',Real.log_pow] at hi
  norm_num only [Nat.cast_ofNat] at hi
  have e₁ := constant_log_bounds.1
  have e₂ := constant_log_bounds.2.1
  linarith

theorem tail_log_BP {N Y : ℝ} (hn : 1≤N) (hL : 100≤Real.log N) (q : ℕ) [NeZero q]
    (hl : (q:ℝ) ≤ 4900*(Real.log N)^4) (hY : |Y| ≤ 40*N) :
    Real.log (BP q Y/0.355) ≤ 15*Real.log N := by
  have hp : 0<N := lt_of_lt_of_le zero_lt_one hn
  have hq0 := Nat.pos_of_ne_zero (NeZero.ne q)
  have hq : (1:ℝ)≤q := by exact_mod_cast hq0
  have hq' : (0:ℝ)<q := lt_of_lt_of_le zero_lt_one hq
  have hplus := Real.log_le_log (show (0:ℝ)<(q:ℝ)+1 by positivity) (show (q:ℝ)+1≤2*q by linarith)
  rw [Real.log_mul (by norm_num) hq'.ne'] at hplus
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hc : Real.log 1400 - Real.log 0.355 ≤ 9 := by
    rw [← Real.log_div (by norm_num) (by norm_num)]
    exact (Real.log_le_log (by norm_num) (by norm_num : (1400:ℝ)/0.355 ≤ 4900)).trans constant_log_bounds.1
  have ha := Real.log_le_log (show 0 < |Y|+22 by positivity) (show |Y|+22≤125*N by linarith)
  have hb := Real.log_le_log (show 0<1.25*(|Y|+11) by positivity) (show 1.25*(|Y|+11)≤125*N by linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at ha hb
  rw [log_BP_eq]
  linarith only [tail_log_level hL q hq0 hl,hplus,h2,hc,ha,hb,constant_log_bounds.2.2,hL]

end GoldbachEnergy
end

-- TailGamma
noncomputable section
open Real Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

def tailTiling (z : ℂ) : ZeroTiling :=
  ⟨1,2,7,7,8+‖z‖,8+‖z‖,by decide,by norm_num,by norm_num,
    by refine ⟨by norm_num,by norm_num,?_⟩; linarith [norm_nonneg z],
    by refine ⟨by norm_num,by norm_num,?_⟩; linarith [norm_nonneg z]⟩

theorem gamma_of_log_bounds {q : ℕ} [NeZero q] {L : ℝ} (hL : 0 < L) (z : ℂ)
    (hz : 1 ≤ ‖z‖) (ha : 1/‖z‖ ≤ π/2-|z.arg|)
    (hBP : Real.log (BP q (8+‖z‖)/0.355) ≤ 11*L)
    (hshift : Real.log (BP q (8+‖z‖)/0.355)+11 ≤ 11.2*L) :
    gammaBudget q z (tailTiling z) ≤ 98*L+4.3*L*Real.sqrt ‖z‖ := by
  let s := Real.sqrt ‖z‖
  have hs : 1 ≤ s := by dsimp [s]; simpa using Real.sqrt_le_sqrt hz
  have hs0 : 0<s := by linarith
  have hz0 : 0<‖z‖ := by linarith
  have hL0 : 0<L := by linarith
  have hpi : Real.sqrt (2*π) ≤ 2.51 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_d6])
  have hj := jensen_denominator (W:=7) (by constructor <;> norm_num)
  let J := Real.log (10/Real.sqrt (9/4+((7:ℝ)/2)^2))
  have hJ : 0.96 ≤ J := hj
  have hJ0 : 0<J := by linarith
  have hK : (Real.sqrt (2*π)/s/J)*(Real.log (BP q (8+‖z‖)/0.355)+11) ≤ 30*L/s := by
    have hx : Real.sqrt (2*π)/J ≤ 2.62 := by rw [div_le_iff₀ hJ0]; linarith
    have hh := mul_le_mul hx (show Real.log (BP q (8+‖z‖)/0.355)+11 ≤ 11.2*L by linarith)
      (show 0 ≤ Real.log (BP q (8+‖z‖)/0.355)+11 by linarith [log_BP_pos q (8+‖z‖)]) (by norm_num)
    rw [show (Real.sqrt (2*π)/s/J)*(Real.log (BP q (8+‖z‖)/0.355)+11) =
      ((Real.sqrt (2*π)/J)*(Real.log (BP q (8+‖z‖)/0.355)+11))/s by ring]
    apply div_le_div_of_nonneg_right _ hs0.le; linarith
  have ray (dir v : ℝ) (hd : 1/‖z‖ ≤ π/2-dir*z.arg) (hv : 1/(π/2-dir*z.arg) ≤ v) :
      rayBound q z dir 2 7 (8+‖z‖) ≤ (30*L/s)*(1+v/7) := by
    let d := π/2-dir*z.arg
    have hd0 : 0<d := (one_div_pos.mpr hz0).trans_le hd
    have hyd : 1 ≤ (8+‖z‖)*d := by
      have hh := (div_le_iff₀ hz0).mp hd
      change 1 ≤ (8+‖z‖)*d; change 1 ≤ d*‖z‖ at hh; nlinarith only [hh,hd0]
    have hraw := ray_simple (q:=q) z dir 2 7 (8+‖z‖) hd0 (by norm_num) (by norm_num) (by norm_num) hyd
    apply hraw.trans
    apply mul_le_mul hK _ (by change 0 ≤ 1+1/(d*7); positivity) (by positivity)
    change 1+1/(d*7) ≤ 1+v/7
    rw [← div_div]; gcongr
  have hbase : 30*L/s ≤ 30*L := by rw [div_le_iff₀ hs0]; nlinarith only [mul_le_mul_of_nonneg_left hs hL0.le]
  have hsquare : s^2=‖z‖ := Real.sq_sqrt (norm_nonneg _)
  have fast (dir : ℝ) (hf : 1 ≤ π/2-dir*z.arg) :
      rayBound q z dir 2 7 (8+‖z‖) ≤ 35*L := by
    have hd := (one_div_le_one_div_of_le zero_lt_one hz)
    have r := ray dir 1 ((by simpa using hd : 1/‖z‖ ≤ 1).trans hf) ((one_div_le_one_div_of_le zero_lt_one hf).trans_eq (by norm_num))
    linarith only [r,hbase,hL]
  have slow (dir : ℝ) (hd : 1/‖z‖ ≤ π/2-dir*z.arg) :
      rayBound q z dir 2 7 (8+‖z‖) ≤ 30*L+4.3*L*s := by
    have hh := one_div_le_one_div_of_le (one_div_pos.mpr hz0) hd
    rw [one_div_one_div] at hh
    have r := ray dir ‖z‖ hd hh
    have hmul : (30*L/s)*(1+‖z‖/7) = 30*L/s+(30/7)*L*s := by
      rw [← hsquare]; field_simp
    rw [hmul] at r
    linarith only [r,hbase,mul_nonneg hL0.le hs0.le]
  have htwo : rayBound q z 1 2 7 (8+‖z‖)+rayBound q z (-1) 2 7 (8+‖z‖) ≤ 65*L+4.3*L*s := by
    rcases le_or_gt 0 z.arg with h|h
    · rw [abs_of_nonneg h] at ha
      linarith only [slow 1 (by simpa using ha),fast (-1) (by linarith [Real.pi_gt_three])]
    · rw [abs_of_neg h] at ha
      linarith only [fast 1 (by linarith [Real.pi_gt_three]),slow (-1) (by simpa using ha)]
  have hc : centerCount q 2 ≤ 11*L := by
    have hzero := (log_BP_mono q (c:=0) (c':=8+‖z‖) (by simp)).trans hBP
    unfold centerCount
    rw [show Real.sqrt (9/4+(2:ℝ)^2) = 5/2 from (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by norm_num)).mpr (by norm_num),
      show (10:ℝ)/(5/2)=4 by norm_num]
    have hl : 1 ≤ Real.log 4 := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
    rw [div_le_iff₀ (by linarith)]; nlinarith only [hzero,mul_le_mul_of_nonneg_left hl hL0.le]
  have hw : cellWeight z 0 2 ≤ 3 := by
    unfold cellWeight; apply (min_le_left _ _).trans
    simp only [mul_zero,neg_zero,Real.exp_zero,mul_one]
    change Real.sqrt (2*π)/s ≤ 3; rw [div_le_iff₀ hs0]; linarith
  have hc0 : 0 ≤ centerCount q 2 := by
    unfold centerCount; apply div_nonneg (log_BP_pos q 0).le
    apply Real.log_nonneg; rw [one_le_div (by positivity)]
    apply (Real.sqrt_le_left (by norm_num)).mpr; norm_num
  have hcent := mul_le_mul (max_le hw (by norm_num : (0:ℝ) ≤ 3)) hc hc0 (by norm_num)
  simpa [gammaBudget,tailTiling,gridIncrement,clippedWeight,s] using
    (show max (cellWeight z 0 2) 0*centerCount q 2+rayBound q z 1 2 7 (8+‖z‖)+rayBound q z (-1) 2 7 (8+‖z‖) ≤ 98*L+4.3*L*s by
      linarith only [hcent,htwo])

theorem tail_gamma {q : ℕ} [NeZero q] {L : ℝ} (hL : 56 ≤ L) (z : ℂ)
    (hz : 1 ≤ ‖z‖) (ha : 1/‖z‖ ≤ π/2-|z.arg|)
    (hBP : Real.log (BP q (8+‖z‖)/0.355) ≤ 11*L) :
    gammaBudget q z (tailTiling z) ≤ 98*L+4.3*L*Real.sqrt ‖z‖ :=
  gamma_of_log_bounds (by linarith) z hz ha hBP (by linarith)

end GoldbachEnergy
end

-- TailProduct
noncomputable section
open Real TernaryGoldbach.Explicit

namespace GoldbachEnergy

theorem conductor_height_product {q d : ℕ} [NeZero d] (hd : d≤q) {Y : ℝ} :
    BP d Y/0.355 ≤ (4*(q:ℝ)*(|Y|+22))^11 := by
  have h1 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hq : (d:ℝ)≤q := by exact_mod_cast hd
  have hd1 : (1:ℝ)≤d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hq1 := hd1.trans hq
  have ha := abs_nonneg Y
  unfold BP
  rw [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast,div_le_iff₀ (by norm_num)]
  calc 1400*(d:ℝ)^9*(d+1)*(|Y|+22)*(1.25*(|Y|+11))^10
      ≤ 1400*(q:ℝ)^9*(2*q)*(|Y|+22)*(1.25*(|Y|+22))^10 := by gcongr <;> linarith
    _ = (1400*2*(1.25:ℝ)^10)*(q:ℝ)^10*(|Y|+22)^11 := by ring
    _ ≤ ((4:ℝ)^11*0.355)*(q:ℝ)^11*(|Y|+22)^11 := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul (by norm_num) (pow_le_pow_right₀ hq1 (by decide : 10 ≤ 11)) (by positivity) (by norm_num)
    _ = _ := by ring

theorem product_log_BP {q d : ℕ} [NeZero d] (hd : d≤q) {N Y : ℝ}
    (hn : 0<N) (hw : 4*(q:ℝ)*(|Y|+22)≤N) :
    Real.log (BP d Y/0.355) ≤ 11*Real.log N := by
  have hd0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have h := (conductor_height_product (Y:=Y) hd).trans
    (pow_le_pow_left₀ (by positivity) hw 11)
  simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by unfold BP; positivity) h

theorem minor_product_bound {N τ δ : ℝ} {q : ℕ} (hq0 : 0<q) (hn : 0<N)
    (hq : 248*(q:ℝ)≤N) (ht : 64≤τ) (hd : |δ| ≤ N/(τ*q)) :
    4*(q:ℝ)*(|8+‖twistRate δ‖|+22) ≤ N := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq0
  have hτ : 0<τ := by linarith
  have hδ := (le_div_iff₀ (mul_pos hτ hq')).mp hd
  have ha : ‖twistRate δ‖ ≤ 1+8*|δ| := by
    unfold twistRate
    calc _ ≤ ‖(1:ℂ)‖+‖((2*π*δ:ℝ):ℂ)*Complex.I‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
          abs_of_pos (show 0<2*π by positivity)]
        linarith only [mul_le_mul_of_nonneg_right (show 2*π ≤ 8 by linarith [Real.pi_lt_four]) (abs_nonneg δ)]
  rw [abs_of_nonneg (by positivity)]
  have hh := mul_le_mul_of_nonneg_left ha hq'.le
  have hlow := mul_le_mul_of_nonneg_right ht (mul_nonneg (abs_nonneg δ) hq'.le)
  nlinarith only [hδ,hh,hlow,hq]

theorem all_levels_small {N : ℝ} (hn : 1≤N) (hl : 44≤Real.log N) :
    248*(4900*(Real.log N)^4) ≤ N := by
  have hL0 : 0<Real.log N := by linarith
  have h := Real.pow_div_factorial_le_exp (Real.log N) hL0.le 16
  rw [Real.exp_log (lt_of_lt_of_le zero_lt_one hn)] at h
  have hf : ((16:ℕ).factorial:ℝ) = 20922789888000 := by norm_num [Nat.factorial]
  rw [hf] at h
  have h12 := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤44) hl 12
  have h' := mul_le_mul_of_nonneg_right h12 (pow_nonneg hL0.le 4)
  nlinarith only [h,h',pow_nonneg hL0.le 4]

end GoldbachEnergy
end

-- TailScale
noncomputable section
open Real

namespace GoldbachEnergy

theorem tail_scale {N : ℝ} (hn : 0<N) (hL : 56 ≤ Real.log N) :
    (Real.log N)^4 ≤ 0.00000681*Real.sqrt N := by
  let L := Real.log N
  have hl : 56≤L := hL
  have hp : 0<L := by linarith
  have hx := Real.log_le_sub_one_of_pos (show 0<L/56 by positivity)
  have hlog : Real.log ((L/56)^4) ≤ (L-56)/2 := by rw [Real.log_pow]; norm_num; linarith
  have hpow := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (pow_pos (by positivity) 4)] at hpow
  have hs : Real.sqrt N = Real.exp (L/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hn]; congr 1; unfold L; ring
  have he : (27182818283/10000000000:ℝ)^28 ≤ Real.exp 28 := by
    rw [show (28:ℝ)=(28:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul]
    apply pow_le_pow_left₀ (by norm_num)
    linarith only [Real.exp_one_gt_d9]
  have hnum : (56:ℝ)^4 ≤ 0.00000681*Real.exp 28 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by norm_num)); norm_num
  have h1 := mul_le_mul hpow hnum (by norm_num : (0:ℝ)≤56^4) (Real.exp_pos _).le
  rw [show Real.exp ((L-56)/2)*(0.00000681*Real.exp 28) = 0.00000681*Real.exp (L/2) by
        rw [mul_left_comm,← Real.exp_add]; congr 2; ring] at h1
  rw [hs]; change L^4 ≤ _
  calc L^4 = (L/56)^4*(56:ℝ)^4 := by ring
       _ ≤ _ := h1

theorem twist_norm_bounds (δ : ℝ) :
    1 ≤ ‖twistRate δ‖ ∧ ‖twistRate δ‖ ≤ 1+6.29*|δ| := by
  constructor
  · simpa [twistRate] using Complex.abs_re_le_norm (twistRate δ)
  · unfold twistRate
    calc _ ≤ ‖(1:ℂ)‖+‖((2*π*δ:ℝ):ℂ)*Complex.I‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_one,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
          abs_of_pos (show 0<2*π by positivity)]
        linarith only [mul_le_mul_of_nonneg_right (show 2*π ≤ 6.29 by linarith [Real.pi_lt_d6]) (abs_nonneg δ)]

theorem sqrt_twist_bound (δ : ℝ) : Real.sqrt ‖twistRate δ‖ ≤ 1+2.51*Real.sqrt |δ| := by
  apply (Real.sqrt_le_left (by positivity)).mpr
  have h := twist_norm_bounds δ
  nlinarith only [h.2,Real.sq_sqrt (abs_nonneg δ),Real.sqrt_nonneg |δ|,abs_nonneg δ]

end GoldbachEnergy
end

-- TailCharacter
noncomputable section
open Real Finset TernaryGoldbach.Explicit

namespace GoldbachEnergy

private theorem half_log_two : 1/2 ≤ Real.log 2 := by
  have h := lower_log_certificate 0 (1/2) 2 (by norm_num) (by norm_num) (by norm_num [expPoly])
  simpa using h

private theorem dn_le_bp0 (d : ℕ) [NeZero d] : DN d ≤ Real.log (BP d 0/0.355) := by
  have h0 : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  unfold DN
  apply Real.log_le_log (by positivity)
  unfold BP; rw [show (10:ℝ)=(10:ℕ) by norm_num,Real.rpow_natCast]
  norm_num only [abs_zero,zero_add]
  have hh : (512:ℝ) ≤ 1400*22*(1.25*11)^10 := by norm_num
  have hv := mul_le_mul_of_nonneg_right hh (show (0:ℝ) ≤ (d:ℝ)^9*(d+1) by positivity)
  apply div_le_div_of_nonneg_right _ (by norm_num); linarith only [hv]

def tailCharCeiling (N δ : ℝ) :=
  let L := Real.log N
  let z := twistRate δ
  Real.sqrt N*(98*L+4.3*L*Real.sqrt ‖z‖)+33*L^2+103*L+500*L*‖z‖+7

theorem character_envelope {d : ℕ} [NeZero d] {D N δ : ℝ}
    (hn : 1≤N) (hL : 44≤Real.log N) (hD : D≤11*Real.log N)
    (hzN : ‖twistRate δ‖≤N) (hbp0 : Real.log (BP d 0/0.355) ≤ 11*Real.log N)
    (g u : ZeroTiling) (G U : ℝ) (hg : gammaBudget d (twistRate δ) g ≤ G) (hu : gammaBudget d 1 u ≤ U) :
    charBudget d D N δ g u ≤ Real.sqrt N*G+33*(Real.log N)^2+U+500*Real.log N*‖twistRate δ‖+7 := by
  let L := Real.log N
  let z := twistRate δ
  have hl : 44≤L := hL
  have hl0 : 0<L := by linarith
  have hN : 0<N := lt_of_lt_of_le zero_lt_one hn
  have hz0 : 1≤‖z‖ := (twist_norm_bounds δ).1
  have hzp : 0<‖z‖ := by linarith
  change ‖z‖≤N at hzN
  change Real.log (BP d 0/0.355) ≤ 11*L at hbp0
  have hgap := inverse_norm_le_gap δ
  have hgap0 : 0<gapAngle z := (one_div_pos.mpr hzp).trans_le hgap
  have hgap' : 2/gapAngle z ≤ 2*‖z‖ := by
    have h := one_div_le_one_div_of_le (one_div_pos.mpr hzp) hgap
    rw [one_div_one_div] at h
    change 1/gapAngle z ≤ ‖z‖ at h
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)
  have hleft : leftCoeff D ≤ 210*L := by
    have h2 : 2/Real.log 2 ≤ 4 := by rw [div_le_iff₀ (by linarith [half_log_two])]; linarith [half_log_two]
    have hpos : 0 ≤ 2/Real.log 2+4.8 := by positivity
    unfold leftCoeff
    have hh := mul_le_mul_of_nonneg_left (show 2*(D+37)+2.6≤22*L+76.6 by dsimp [L]; linarith) hpos
    have hh' := mul_le_mul_of_nonneg_right (show 2/Real.log 2+4.8≤8.8 by linarith) (show 0≤22*L+76.6 by linarith)
    linarith
  have hpi : Real.sqrt (2*π) ≤ 3 := (Real.sqrt_le_left (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hfac : (Real.sqrt ‖z‖+Real.sqrt N)*N^(-(1/2):ℝ) ≤ 2 := by
    rw [Real.rpow_neg hN.le,← Real.sqrt_eq_rpow,← div_eq_mul_inv,div_le_iff₀ (Real.sqrt_pos.mpr hN)]
    linarith only [Real.sqrt_le_sqrt hzN]
  have hcont : contourBudget D N δ/(2*π) ≤ 500*L*‖z‖ := by
    unfold contourBudget
    rw [div_le_iff₀ (by positivity)]
    have hh := mul_le_mul (mul_le_mul hleft hpi (Real.sqrt_nonneg _) (by positivity)) hfac
      (show 0≤(Real.sqrt ‖z‖+Real.sqrt N)*N^(-(1/2):ℝ) by positivity) (by positivity)
    have hv := mul_le_mul hh hgap' (by positivity : 0≤2/gapAngle z) (by positivity)
    change leftCoeff D*Real.sqrt (2*π)*(Real.sqrt ‖z‖+Real.sqrt N)*N^(-(1/2):ℝ)*(2/gapAngle z) ≤ _
    nlinarith only [hv,mul_le_mul_of_nonneg_right Real.pi_gt_three.le (mul_nonneg hl0.le hzp.le),mul_nonneg hl0.le hzp.le]
  have harg : |z.arg| < π/2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl (by simp [z,twistRate]))
  have hlogz : ‖Complex.log z‖ ≤ L+2 := by
    have h := Complex.norm_le_abs_re_add_abs_im (Complex.log z)
    rw [Complex.log_re,Complex.log_im,abs_of_nonneg (Real.log_nonneg hz0)] at h
    have hh : Real.log ‖z‖≤L := Real.log_le_log hzp hzN
    linarith only [h,hh,harg,Real.pi_lt_four]
  have hlogN : ‖Complex.log (N:ℂ)‖ = L := by
    rw [← Complex.ofReal_log hN.le,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hn)]
  have hhlog : ‖Complex.log (N:ℂ)-Complex.log z‖ ≤ 3*L := by
    have h := norm_sub_le (Complex.log (N:ℂ)) (Complex.log z); rw [hlogN] at h; linarith
  have hden : 1≤Real.log (10/2) := (Real.le_log_iff_exp_le (by norm_num)).mpr (by linarith [Real.exp_one_lt_three])
  have hzero : Real.log (BP d 0/0.355)/Real.log (10/2) ≤ 11*L := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith only [hbp0,mul_le_mul_of_nonneg_left hden hl0.le]
  have hres := mul_le_mul hzero hhlog (norm_nonneg _) (by positivity)
  have hmain := mul_le_mul_of_nonneg_left hg (Real.sqrt_nonneg N)
  change Real.sqrt N*gammaBudget d z g ≤ Real.sqrt N*G at hmain
  unfold charBudget residueBudget
  change _ + (Real.sqrt N*gammaBudget d z g + gammaBudget d 1 u) + _ + 7 ≤ Real.sqrt N*G+33*L^2+U+500*L*‖z‖+7
  linarith only [hres,hmain,hu,hcont]

theorem tail_character {q d : ℕ} [NeZero d] (hd : d≤q) {D N δ : ℝ}
    (hn : 1≤N) (hL : 56≤Real.log N) (hD : D≤11*Real.log N)
    (hprod : 4*(q:ℝ)*(|8+‖twistRate δ‖|+22) ≤ N) :
    charBudget d D N δ (tailTiling (twistRate δ)) (tailTiling 1) ≤ tailCharCeiling N δ := by
  let L := Real.log N
  let z := twistRate δ
  have hl : 56≤L := hL
  have hl0 : 0<L := by linarith
  have hN : 0<N := lt_of_lt_of_le zero_lt_one hn
  have hz0 : 1≤‖z‖ := (twist_norm_bounds δ).1
  have hq0 : 0<q := lt_of_lt_of_le (Nat.pos_of_ne_zero (NeZero.ne d)) hd
  have hq : (1:ℝ)≤q := by exact_mod_cast hq0
  have hprod' : 4*(q:ℝ)*(8+‖z‖+22)≤N := by simpa [z,abs_of_nonneg (by positivity : 0≤8+‖twistRate δ‖)] using hprod
  have hzp : 0<‖z‖ := by linarith
  have hzN : ‖z‖≤N := by nlinarith only [hprod',mul_le_mul_of_nonneg_right hq hzp.le,hq,hzp]
  have hbp := product_log_BP hd hN hprod
  have hbp0 : Real.log (BP d 0/0.355) ≤ 11*L := (log_BP_mono d (c:=0) (c':=8+‖z‖) (by simp)).trans hbp
  have hbp1 : Real.log (BP d (8+‖(1:ℂ)‖)/0.355) ≤ 11*L := by
    apply (log_BP_mono d (c':=8+‖z‖) _).trans hbp
    rw [norm_one,abs_of_nonneg (by norm_num),abs_of_nonneg (by positivity)]; linarith
  apply character_envelope hn (by linarith) hD hzN hbp0
  · exact tail_gamma hL z hz0 (inverse_norm_le_gap δ) hbp
  · have hh := tail_gamma hL (1:ℂ) (by simp) (by simp; linarith [Real.pi_gt_three]) hbp1
    simp only [norm_one,Real.sqrt_one,mul_one] at hh
    linarith only [hh,hL]

theorem tail_conductor {N δ : ℝ} (hn : 1≤N) (hL : 56≤Real.log N) (q : ℕ) (hq : 0<q)
    (hp : 4*(q:ℝ)*(|8+‖twistRate δ‖|+22) ≤ N) :
    conductorBudget q N δ (tailTiling (twistRate δ)) (tailTiling 1) ≤ tailCharCeiling N δ := by
  unfold conductorBudget; apply max_le
  · exact tail_character (d:=1) hq hn hL (by linarith) hp
  · apply sup'_le; intro d hd
    have hpos : 0<d := by rcases mem_insert.mp hd with h|h; omega; exact Nat.pos_of_mem_divisors h
    have he : d≤q := by rcases mem_insert.mp hd with h|h; omega; exact Nat.le_of_dvd hq (Nat.mem_divisors.mp h).1
    letI : NeZero d := ⟨hpos.ne'⟩
    apply tail_character he hn hL _ hp
    apply (dn_le_bp0 d).trans
    exact (log_BP_mono d (c:=0) (c':=8+‖twistRate δ‖) (by simp)).trans (product_log_BP he (by linarith) hp)

end GoldbachEnergy
end

-- TailBudget
noncomputable section
open Real Finset

namespace GoldbachEnergy

def tailCeiling (N : ℝ) (q : ℕ) (δ : ℝ) :=
  let L := Real.log N
  Real.sqrt q*(Real.sqrt N*(103*L+10.8*L*Real.sqrt |δ|)+51*L^2+3150*L*|δ|)

theorem twist_in_tail {N δ : ℝ} (hn : 1≤N) (hl : 56≤Real.log N) (q : ℕ) (hq : 0<q)
    (hp : 4*(q:ℝ)*(|8+‖twistRate δ‖|+22) ≤ N) :
    twistedBudget N q δ (tailTiling (twistRate δ)) (tailTiling 1) ≤ tailCeiling N q δ := by
  let L := Real.log N
  have hL : 56≤L := hl
  have h0 : 0<L := by linarith
  have hq1 : (1:ℝ)≤q := by exact_mod_cast hq
  have hq' : (0:ℝ)<q := by linarith
  have hqN : (q:ℝ)≤N := by nlinarith only [hp,mul_nonneg hq'.le (abs_nonneg (8+‖twistRate δ‖)),hq1]
  have hs : 1 ≤ Real.sqrt q := by simpa using Real.sqrt_le_sqrt hq1
  have hh2 : 1/2≤Real.log 2 := by
    have h := lower_log_certificate 0 (1/2) 2 (by norm_num) (by norm_num) (by norm_num [expPoly]); simpa using h
  let D := Real.log q/Real.log 2*(1+L)
  have hD : D ≤ 3*L^2 := by
    have hh : Real.log q/Real.log 2 ≤ 2*L := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith only [show Real.log q≤L from Real.log_le_log hq' hqN,mul_le_mul_of_nonneg_left hh2 h0.le]
    have hv := mul_le_mul_of_nonneg_right hh (by linarith : 0≤1+L)
    dsimp [D]; nlinarith only [hv,mul_le_mul_of_nonneg_right hL h0.le]
  have h1 := tail_conductor hn hl q hq hp
  have hgamma : 98*L+4.3*L*Real.sqrt ‖twistRate δ‖ ≤ 103*L+10.8*L*Real.sqrt |δ| := by
    nlinarith only [mul_le_mul_of_nonneg_left (sqrt_twist_bound δ) h0.le,h0,
      mul_nonneg h0.le (Real.sqrt_nonneg |δ|)]
  have hz := mul_le_mul_of_nonneg_left (twist_norm_bounds δ).2 h0.le
  let Y := Real.sqrt N*(103*L+10.8*L*Real.sqrt |δ|)+51*L^2+3150*L*|δ|
  have hc : tailCharCeiling N δ+2*(3*L^2) ≤ Y := by
    change Real.sqrt N*(98*L+4.3*L*Real.sqrt ‖twistRate δ‖)+33*L^2+103*L+500*L*‖twistRate δ‖+7+2*(3*L^2) ≤ _
    dsimp only [Y]
    nlinarith only [mul_le_mul_of_nonneg_left hgamma (Real.sqrt_nonneg N),hz,mul_le_mul_of_nonneg_right hL h0.le,hL,abs_nonneg δ,mul_nonneg h0.le (abs_nonneg δ)]
  have hsD := mul_le_mul_of_nonneg_right hs (show 0≤3*L^2 by positivity)
  have hsum := mul_le_mul_of_nonneg_left (add_le_add h1 hD) (Real.sqrt_nonneg q)
  have hh := mul_le_mul_of_nonneg_left hc (Real.sqrt_nonneg q)
  change D+Real.sqrt q*(conductorBudget q N δ (tailTiling (twistRate δ)) (tailTiling 1)+D) ≤ Real.sqrt q*Y
  linarith only [hD,hsD,hsum,hh]

theorem order_in_tail {N : ℝ} (hn : 0<N) (hl : 56≤Real.log N) :
    minorOrder N = 4900*(Real.log N)^4 := by
  have he := Real.exp_le_exp.mpr hl
  rw [Real.exp_log hn, show (56:ℝ)=(56:ℕ)*(1:ℝ) by norm_num,Real.exp_nat_mul] at he
  have hbase : (2.7:ℝ) ≤ Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hx : (10:ℝ)^20 ≤ N := (le_trans (by norm_num : (10:ℝ)^20 ≤ 2.7^56)
    (pow_le_pow_left₀ (by norm_num) hbase 56)).trans he
  simp [minorOrder,not_lt.mpr hx]

end GoldbachEnergy
end

-- TailMajor
noncomputable section
open Real

namespace GoldbachEnergy

theorem major_budget_tail {N : ℝ} (hn : 1 ≤ N) (hL : 56 ≤ Real.log N) : MajorBudgetAt N := by
  let L := Real.log N
  let R := Real.sqrt N
  have hl : 56 ≤ L := hL
  have hp0 : 0<L := by linarith
  have hN : 0<N := lt_of_lt_of_le zero_lt_one hn
  have hR : 0<R := Real.sqrt_pos.mpr hN
  have hsq : R^2=N := Real.sq_sqrt hN.le
  have hsc : L^4 ≤ 0.00000681*R := tail_scale hN hL
  have hL4 : (56:ℝ)^4 ≤ L^4 := pow_le_pow_left₀ (by norm_num) hl 4
  have hbigR : 12702 ≤ R := by linarith only [hsc,hL4]
  have harr : 248*(4900*L^4) ≤ N := all_levels_small hn (by linarith)
  intro q hq hlim δ hd
  have hqmax : (q:ℝ) ≤ 1.1*L^2 := hlim
  have hφ : (1:ℝ) ≤ q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have hδ : |δ| ≤ 2*L := by
    apply hd.trans; rw [div_le_iff₀ (by linarith)]
    nlinarith only [mul_le_mul_of_nonneg_left hφ hp0.le]
  have hz : ‖twistRate δ‖ ≤ 1+12.58*L := by linarith only [(twist_norm_bounds δ).2,hδ]
  have hprod : 4*(q:ℝ)*(|8+‖twistRate δ‖|+22) ≤ N := by
    rw [abs_of_nonneg (by positivity)]
    have hh := mul_le_mul hqmax (show 8+‖twistRate δ‖+22 ≤ 14*L by linarith)
      (by positivity) (by positivity)
    have h34 := mul_le_mul_of_nonneg_right hl (pow_nonneg hp0.le 3)
    nlinarith only [hh,h34,harr,pow_nonneg hp0.le 3]
  refine ⟨tailTiling (twistRate δ),tailTiling 1,(twist_in_tail hn hL q hq hprod).trans ?_⟩
  have ht : Real.sqrt q ≤ 2*L := by
    apply (Real.sqrt_le_left (by positivity)).mpr; nlinarith only [hqmax,sq_nonneg L]
  have hs : Real.sqrt |δ| ≤ L := (Real.sqrt_le_left hp0.le).mpr (by nlinarith only [hδ,mul_le_mul_of_nonneg_right hl hp0.le,hp0])
  have hx : 103*L+10.8*L*Real.sqrt |δ| ≤ 12.8*L^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hs hp0.le,mul_le_mul_of_nonneg_right hl hp0.le,hp0]
  have hc : 51*L^2+3150*L*|δ| ≤ 6351*L^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hδ hp0.le]
  have hb := add_le_add (mul_le_mul_of_nonneg_left hx hR.le) hc
  have hu := mul_le_mul ht hb (by positivity) (by positivity)
  have hv := mul_le_mul_of_nonneg_right hu hp0.le
  have hsmall := mul_le_mul_of_nonneg_left hsc hR.le
  have hrem := mul_le_mul_of_nonneg_right hbigR (pow_nonneg hp0.le 4)
  rw [le_div_iff₀ hp0]
  unfold tailCeiling
  change Real.sqrt q*(R*(103*L+10.8*L*Real.sqrt |δ|)+51*L^2+3150*L*|δ|)*L ≤ 0.001*N
  nlinarith only [hv,hsmall,hrem,hsq,hN]

end GoldbachEnergy
end

namespace FourPrime.Raw
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch15x13 : RangeOK 323867377670 324907565062 :=
  checked dataBatch15x13 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch15x14 : RangeOK 324907565062 325947752454 :=
  checked dataBatch15x14 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch15x15 : RangeOK 325947752454 326987939846 :=
  checked dataBatch15x15 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch15x16 : RangeOK 326987939846 328028127238 :=
  checked dataBatch15x16 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch15x17 : RangeOK 328028127238 329068314630 :=
  checked dataBatch15x17 (by decide +kernel) (by decide) (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 48000000 in
theorem ckBatch15x18 : RangeOK 329068314630 330010984454 :=
  checked dataBatch15x18 (by decide +kernel) (by decide) (by decide +kernel)
end FourPrime.Raw
