import Conjectures.LogRank.SzProduct.PostKL
import Conjectures.LogRank.SzProduct.TraceBasic
import Conjectures.LogRank.SzProduct.TraceLeast
import Conjectures.LogRank.SzProduct.TreeOrder
import Mathlib

/- A multiscale version of the entropy step in Song and Zhang, Lemma 3.6.
The reference measure mixes all projection diagonals and the uniform baseline.
The cost of the first useful projection is at most the number of failed tests. -/
namespace SZC.Post
open Finset
noncomputable section

lemma atom_layer {r : ℕ} {B μ ν π q : ℝ} {d : ℕ → ℝ} (hb : 4 ≤ B)
    (hπ' : π ≤ ν) (hp : 0 ≤ π) (hπ : π ≤ μ) (hq : 1 ≤ q * B ^ r)
    (hd : ∀ n < r, d n ≤ q * B ^ (n+1)) :
    π * Real.log (π / ν / μ) ≤
      π * (3 * Real.log B + (q / (ν * B) - 1)) +
      (∑ n ∈ range r, if 4 * μ * d n < π then π else 0) * Real.log B := by
  have b : 1 ≤ B := by linarith only [hb]
  have bp : 0 < B := by linarith only [hb]
  have qp : 0 < q := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one hq) (by positivity)
  let F := (range r).filter fun n => 4 * μ * d n < π
  have psum : (∑ n ∈ range r, if 4 * μ * d n < π then π else 0) = (F.card:ℝ) * π := by
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [psum]
  rcases hp.eq_or_lt with hz | hpos
  · rw [← hz]
    simp
  have hm := hpos.trans_le hπ
  have hn := hpos.trans_le hπ'
  have major : π ≤ μ * q * B ^ (F.card + 2) := by
    by_cases ht : r ≤ F.card
    · calc
        _ ≤ μ := hπ
        _ ≤ μ * (q * B ^ r) := le_mul_of_one_le_right hm.le hq
        _ ≤ _ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (by omega)) (by positivity)
    have exists_small : ∃ n ≤ F.card, π ≤ 4 * μ * d n := by
      by_contra! h
      have hs : range (F.card+1) ⊆ F := by
        intro n hi
        have hn' := mem_range.mp hi
        exact mem_filter.mpr ⟨mem_range.mpr (by omega),h n (by omega)⟩
      have hh := card_le_card hs
      rw [card_range] at hh
      omega
    obtain ⟨n,hn',he⟩ := exists_small
    calc
      _ ≤ 4 * μ * d n := he
      _ ≤ 4 * μ * (q * B ^ (n+1)) :=
        mul_le_mul_of_nonneg_left (hd n (by omega)) (by positivity)
      _ ≤ B * μ * (q * B ^ (F.card+1)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hb hm.le)
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ b (by omega)) qp.le)
          (by positivity) (by positivity)
      _ = _ := by rw [pow_succ B (F.card+1)]; ring
  have H := Real.log_le_log hpos major
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hm.ne' qp.ne',
    Real.log_pow, Nat.cast_add, Nat.cast_ofNat] at H
  have H' := Real.log_le_sub_one_of_pos (show 0 < q / (ν * B) by positivity)
  rw [Real.log_div qp.ne' (by positivity), Real.log_mul hn.ne' bp.ne'] at H'
  rw [Real.log_div (by positivity) hm.ne', Real.log_div hpos.ne' hn.ne']
  have H'' := mul_le_mul_of_nonneg_left (add_le_add H H') hp
  linarith only [H'']

variable {Y : Type} [Fintype Y]

def posterior (μ : Y → ℝ) (R : Matrix Y Y ℝ) (y x : Y) :=
  if μ y = 0 then μ x else R x y ^ 2 / μ y

lemma posterior_mass (μ : Y → ℝ) (R : Matrix Y Y ℝ)
    (hy : ∀ y, ∑ x, R x y ^ 2 = μ y) (x y : Y) :
    μ y * posterior μ R y x = R x y ^ 2 := by
  by_cases h : μ y = 0
  · have hπ := (single_le_sum (f := fun z => R z y ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ x)).trans_eq ((hy y).trans h)
    rw [h,zero_mul]
    exact (sq_nonneg _).antisymm hπ
  simp only [posterior,ite_eq_right h,mul_div_cancel₀ _ h]

lemma layer_info (r : ℕ) (hr : 2 ≤ r) (hc : Fintype.card Y ≤ 2 ^ r)
    (μ : Y → ℝ) (hm : Law μ) (R : Matrix Y Y ℝ)
    (hx : ∀ x, ∑ y, R x y ^ 2 = μ x) (hy : ∀ y, ∑ x, R x y ^ 2 = μ y)
    (v : ℕ → Y → ℝ) (hv : ∀ n y, 0 ≤ v n y)
    (hb : ∀ n, ∑ y, v n y ≤ ((r:ℝ)+2)^(n+1))
    (W : ℝ) (ht : (∑ n ∈ range r, ∑ x, ∑ y,
      if 4 * μ x * v n y < R x y ^ 2 then R x y ^ 2 else 0) ≤ W) :
    (∑ z, μ z * KL (posterior μ R z) μ) ≤ (4 + W) * Real.log ((r:ℝ)+2) := by
  let B := (r:ℝ) + 2
  have hB : 4 ≤ B := by dsimp [B]; exact_mod_cast (show 4 ≤ r+2 by omega)
  have hbp : 0 < B := by linarith only [hB]
  let q := fun y => 1 / B^r + ∑ n ∈ range r, v n y / B^(n+1)
  have hf (y : Y) (n : ℕ) : 0 ≤ v n y / B^(n+1) := div_nonneg (hv n y) (by positivity)
  have hbase (y : Y) : 1 ≤ q y * B^r := by
    rw [← div_le_iff₀ (by positivity)]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => hf y i)
  have hproj (y : Y) (n : ℕ) (hn : n < r) : v n y ≤ q y * B^(n+1) := by
    rw [← div_le_iff₀ (by positivity)]
    exact le_add_of_nonneg_of_le (by positivity)
      (single_le_sum (f := fun i => v i y / B^(i+1)) (fun i _ => hf y i) (mem_range.mpr hn))
  have hq : ∑ y, q y ≤ B := by
    dsimp only [q]
    rw [sum_add_distrib, sum_comm (s := univ) (t := range r)]
    have h0 : ∑ _y : Y, 1 / B^r ≤ 1 := by
      rw [sum_const, nsmul_eq_mul, mul_one_div, div_le_iff₀ (by positivity), one_mul]
      have hc' : (Fintype.card Y : ℝ) ≤ 2^r := by exact_mod_cast hc
      exact hc'.trans (pow_le_pow_left₀ (by norm_num) (by linarith only [hB]) _)
    have h1 : (∑ n ∈ range r, ∑ y, v n y / B^(n+1)) ≤ ∑ _ ∈ range r, (1:ℝ) := by
      refine sum_le_sum fun i _ => ?_
      rw [← sum_div, div_le_iff₀ (by positivity), one_mul]
      exact hb i
    rw [sum_const, card_range, nsmul_eq_mul] at h1
    linarith only [h0,h1,show B = (r:ℝ)+2 from rfl]
  let J := fun y => 3 * Real.log B + (q y / (μ y * B) - 1)
  have hJ : (∑ y, μ y * J y) ≤ 3 * Real.log B := by
    have e (y : Y) : μ y * J y ≤ μ y * (3 * Real.log B) + (q y / B - μ y) := by
      rcases (hm.1 y).eq_or_lt with hz|hy'
      · have qp := pos_of_mul_pos_left (lt_of_lt_of_le zero_lt_one (hbase y)) (by positivity)
        simp only [← hz,zero_mul,zero_add,sub_zero]
        positivity
      apply le_of_eq
      dsimp only [J]
      field_simp
    refine (sum_le_sum (fun y _ => e y)).trans ?_
    rw [sum_add_distrib, ← sum_mul, sum_sub_distrib, ← sum_div, hm.2, one_mul]
    exact add_le_of_nonpos_right (sub_nonpos.mpr ((div_le_iff₀ hbp).mpr (by simpa using hq)))
  have blog : 0 ≤ Real.log B := Real.log_nonneg (by linarith only [hB])
  calc
    _ ≤ ∑ y, ∑ x, (R x y ^ 2 * J y + (∑ n ∈ range r,
        if 4 * μ x * v n y < R x y ^ 2 then R x y ^ 2 else 0) * Real.log B) := by
      refine sum_le_sum fun y _ => ?_
      rw [KL, mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [← mul_assoc, posterior_mass μ R hy]
      by_cases hn : μ y = 0
      · have h0 := posterior_mass μ R hy x y
        rw [hn, zero_mul] at h0
        simp [← h0, show ∀ n, ¬4*μ x*v n y < 0 from fun n => not_lt.mpr
          (mul_nonneg (mul_nonneg (by norm_num) (hm.1 x)) (hv n y))]
      rw [posterior, ite_eq_right hn]
      have hyp : R x y ^ 2 ≤ μ x := (single_le_sum (f := fun z => R x z ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ y)).trans_eq (hx x)
      have hyq : R x y ^ 2 ≤ μ y := (single_le_sum (f := fun z => R z y ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ x)).trans_eq (hy y)
      exact atom_layer hB hyq (sq_nonneg _) hyp (hbase y) (hproj y)
    _ ≤ 3 * Real.log B + W * Real.log B := by
      simp_rw [sum_add_distrib, ← sum_mul, hy]
      refine add_le_add hJ (mul_le_mul_of_nonneg_right ?_ blog)
      rw [sum_comm]
      simp_rw [sum_comm (s := univ) (t := range r)]
      exact ht
    _ ≤ _ := by change _ ≤ (4+W)*Real.log B; linarith only [blog]

end
end SZC.Post

/- Projection estimates underlying Song and Zhang, Lemma 3.6.
The projection comes from finite least squares, also for singular kernels. -/
namespace SZC.Post
open Finset Matrix
noncomputable section

variable {Y : Type} [Fintype Y]

lemma projection (A : Matrix Y Y ℝ) :
    ∃ P : Matrix Y Y ℝ, Pᵀ = P ∧ P * P = P ∧ A * P = A ∧
      P.trace ≤ (A.rank : ℝ) := by
  classical
  obtain ⟨C,h⟩ := Trace.solve_normal Aᵀ (1 : Matrix Y Y ℝ)
  let P := Aᵀ * C
  rw [transpose_transpose, Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
  have he : A * P = A := h.symm
  have hf : Pᵀ * P = Pᵀ := by
    rw [show Pᵀ = Cᵀ * A by simp [P], Matrix.mul_assoc, he]
  have hg := congrArg Matrix.transpose hf
  rw [transpose_mul, transpose_transpose] at hg
  have ht := hf.symm.trans hg
  rw [ht] at hg
  have hlin : IsIdempotentElem P.mulVecLin := by
    change P.mulVecLin.comp P.mulVecLin = _
    rw [← Matrix.mulVecLin_mul, hg]
  have htr : P.trace = (P.rank : ℝ) := by
    rw [← Matrix.trace_toLin'_eq]
    exact ((LinearMap.isProj_range_iff_isIdempotentElem P.mulVecLin).mpr hlin).trace
  refine ⟨P,ht,hg,he,?_⟩
  rw [htr]
  exact Nat.cast_le.mpr ((rank_mul_le_left Aᵀ C).trans_eq (rank_transpose A))

lemma row_mass {R : Matrix Y Y ℝ} (ht : Rᵀ = R) (x : Y) :
    ∑ z, R x z ^ 2 = (R * R) x x := by
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun z _ => by rw [sq, show R z x = R x z from congrArg (· x z) ht]

lemma col_mass {R : Matrix Y Y ℝ} (ht : Rᵀ = R) (x : Y) :
    ∑ z, R z x ^ 2 = (R * R) x x := by
  rw [Matrix.mul_apply]
  exact sum_congr rfl fun z _ => by rw [sq, show R z x = R x z from congrArg (· x z) ht]

lemma proj_error {K R A P : Matrix Y Y ℝ} (hR : Rᵀ = R) (hK : R * R = K)
    (hP : Pᵀ = P) (h2 : P * P = P) (ha : A * P = A) (ht : (K-A).PosSemidef) :
    Trace.hs (R - R * P) ≤ trace (K-A) := by
  have hkp : trace (P * K * P) = trace (P * K) := by rw [trace_mul_cycle, h2]
  have hpos := Trace.quad_nonneg ht P
  rw [Trace.quad, hP, Matrix.mul_assoc, Matrix.sub_mul, ha, Matrix.mul_sub,
    ← Matrix.mul_assoc, trace_sub, hkp, trace_mul_comm P A, ha] at hpos
  rw [Trace.hs, transpose_sub, transpose_mul, hR, hP, sub_mul, mul_sub,
    mul_sub, ← Matrix.mul_assoc R, ← Matrix.mul_assoc (P*R), Matrix.mul_assoc P R R, hK,
    trace_sub, trace_sub, trace_sub, hkp, trace_mul_comm K P, trace_sub]
  linarith only [hpos]

lemma proj_budget {K R A : Matrix Y Y ℝ} {μ : Y → ℝ}
    (hR : Rᵀ = R) (hK : R * R = K) (hm : ∀ x, K x x = μ x)
    (ht : (K-A).PosSemidef) :
    ∃ v : Y → ℝ, (∀ y, 0 ≤ v y) ∧ (∑ y, v y) ≤ (A.rank : ℝ) ∧
      (∑ x, ∑ y, if 4 * μ x * v y < R x y ^ 2 then R x y ^ 2 else 0)
        ≤ 4 * trace (K-A) := by
  obtain ⟨P,hP,h2,ha,htr⟩ := projection A
  refine ⟨fun y => P y y,fun y => ?_,htr,?_⟩
  · change 0 ≤ P y y
    rw [← h2, ← col_mass hP]
    exact sum_nonneg fun _ _ => sq_nonneg _
  have he := proj_error hR hK hP h2 ha ht
  rw [Trace.hs_sum] at he
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h : (R*P) x y ^ 2 ≤ μ x * P y y := by
    have hh := sum_mul_sq_le_sq_mul_sq univ (fun z => R x z) (fun z => P z y)
    rw [row_mass hR, col_mass hP, hK, hm, h2] at hh
    exact hh
  rw [Matrix.sub_apply]
  split_ifs with hh
  · nlinarith only [hh,h,sq_nonneg (R x y - 2*(R*P) x y)]
  · positivity

end
end SZC.Post

/- Finite-rank cutoffs of the Gaussian kernel for Song and Zhang, Lemma 3.6.
Summing all cutoff errors will use only a first moment of the Poisson law. -/
namespace SZC.Post
open Matrix Finset Filter
open scoped MatrixOrder Topology

noncomputable section
variable {Y D : Type} [Fintype Y] [Fintype D]

omit [Fintype Y] in
def cutoff (T : Matrix Y Y ℝ) (n : ℕ) :=
  ∑ j ∈ range n, (1/(j.factorial : ℝ)) • Tree.epow T j

omit [Fintype Y] in
lemma cutoff_le {T : Matrix Y Y ℝ} (hT : 0 ≤ T) (n : ℕ) :
    cutoff T n ≤ Tree.expent T := by
  have ht : Tendsto (cutoff T) atTop (𝓝 (Tree.expent T)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => ?_
    simp only [cutoff, Matrix.sum_apply, Tree.epow, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      one_div, inv_mul_eq_div, Tree.expent, Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (T i j)).tendsto_sum_nat
  refine ge_of_tendsto ht ?_
  filter_upwards [eventually_ge_atTop n] with m hm
  exact sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (fun i _ _ => ((Tree.epow_nonneg hT i).posSemidef.smul
      (show 0 ≤ 1 / (i.factorial : ℝ) by positivity)).nonneg)

lemma rank_plus (A B : Matrix Y Y ℝ) :
    (A+B).rank ≤ A.rank + B.rank := by
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin))
  apply Submodule.finrank_mono
  rintro v ⟨u,rfl⟩
  change (A+B) *ᵥ u ∈ _
  rw [Matrix.add_mulVec]
  exact Submodule.mem_sup.mpr ⟨_,⟨u,rfl⟩,_,⟨u,rfl⟩,rfl⟩

def innerGram (w : Y → D → ℝ) (L : ℝ) : Matrix Y Y ℝ :=
  Matrix.of fun x y => (w x ⬝ᵥ w y) / L

omit [Fintype Y] in
lemma innerGram_nonneg (w : Y → D → ℝ) {L : ℝ} (hL : 0 < L) :
    0 ≤ innerGram w L := by
  let M : Matrix Y D ℝ := Matrix.of w
  have h : innerGram w L = L⁻¹ • (M * Mᵀ) := by
    ext i j
    simp [M, innerGram, Matrix.mul_apply, dotProduct, inv_mul_eq_div]
  rw [h]
  have hp : (M * Mᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_self_mul_conjTranspose M
  exact (hp.smul (inv_nonneg.mpr hL.le)).nonneg

lemma power_rank (w : Y → D → ℝ) (L : ℝ) (j : ℕ) (c : ℝ) :
    (c • Tree.epow (innerGram w L) j).rank ≤ (Fintype.card D)^j := by
  let A : Matrix Y (Fin j → D) ℝ := Matrix.of fun y f => ∏ i, w y (f i)
  have h : c • Tree.epow (innerGram w L) j = A * ((c / L^j) • Aᵀ) := by
    rw [Matrix.mul_smul]
    ext x y
    have H := Fintype.prod_sum (κ := fun _ : Fin j => D)
      (fun _ : Fin j => fun i => w x i * w y i)
    simp only [prod_const,card_univ,Fintype.card_fin,prod_mul_distrib] at H
    simp only [A, Tree.epow, innerGram, Matrix.of_apply, dotProduct, Matrix.smul_apply,
      Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, div_pow, H]
    ring
  rw [h]
  exact (rank_mul_le_left _ _).trans (A.rank_le_card_width.trans_eq (by simp))

lemma cutoff_rank (w : Y → D → ℝ) (L : ℝ) (n r : ℕ) (hd : Fintype.card D ≤ r+1) :
    (cutoff (innerGram w L) n).rank ≤ (r+2)^n := by
  induction n with
  | zero => simp [cutoff]
  | succ n ih =>
    rw [cutoff, sum_range_succ]
    refine (rank_plus _ _).trans ((Nat.add_le_add ih (power_rank w L n _)).trans ?_)
    have hh : (Fintype.card D)^n ≤ (r+2)^n := Nat.pow_le_pow_left (by omega) _
    rw [pow_succ]
    nlinarith only [hh,Nat.zero_le (r*(r+2)^n)]

end
end SZC.Post

namespace SZC.Post
open Finset Filter
open scoped Topology
noncomputable section

lemma poisson_tails (r : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    (∑ n ∈ range r, (Real.exp t - ∑ j ∈ range (n+1), t^j / (j.factorial:ℝ)))
      ≤ t * Real.exp t := by
  let a (j : ℕ) := t^j / (j.factorial:ℝ)
  have ha (j : ℕ) : 0 ≤ a j := by dsimp [a]; positivity
  have hs : HasSum a (Real.exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  have hd (k : ℕ) :
      ∑ j ∈ range (k+1), (j:ℝ)*a j = t * ∑ j ∈ range k, a j := by
    rw [sum_range_succ', Nat.cast_zero,zero_mul,add_zero,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [a]
    rw [Nat.factorial_succ,pow_succ,Nat.cast_mul]
    field_simp
  have hlim : Tendsto (fun k => ∑ n ∈ range r,
      ((∑ j ∈ range (k+1), a j) - ∑ j ∈ range (n+1), a j))
      atTop (𝓝 (∑ n ∈ range r, (Real.exp t - ∑ j ∈ range (n+1), a j))) :=
    tendsto_finsetSum _ fun _ _ =>
      ((hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).sub tendsto_const_nhds)
  apply le_of_tendsto_of_tendsto hlim (tendsto_const_nhds.mul hs.tendsto_sum_nat)
  filter_upwards [eventually_ge_atTop r] with k hk
  rw [← hd]
  have he (n : ℕ) (hn : n ∈ range r) :
      (∑ j ∈ range (k+1), a j) - (∑ j ∈ range (n+1), a j) =
      ∑ j ∈ range (k+1), if n < j then a j else 0 := by
    rw [sub_eq_iff_eq_add, ← sum_filter]
    have sub : (range (k+1)).filter (fun j => ¬n < j) = range (n+1) := by
      ext j
      simp only [mem_filter, mem_range]
      have := mem_range.mp hn
      omega
    rw [← sub, sum_filter_add_sum_filter_not]
  rw [sum_congr rfl he,sum_comm]
  refine sum_le_sum fun j _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (ha j)
  exact (card_le_card (show (range r).filter (fun n => n < j) ⊆ range j from
    fun _ hn => mem_range.mpr (mem_filter.mp hn).2)).trans_eq (card_range j)

end
end SZC.Post

/- Diagonal conjugation of the exponential series and cumulative loss. -/
namespace SZC.Post
open Matrix Finset
open scoped MatrixOrder

noncomputable section
variable {Y D : Type} [Fintype D]

def gram (μ : Y → ℝ) (w : Y → D → ℝ) (L : ℝ) : Matrix Y Y ℝ :=
  Matrix.of fun x y => Real.sqrt (μ x) * Real.sqrt (μ y) *
    Real.exp (-((w x-w y) ⬝ᵥ (w x-w y)) / (2*L))

def coeff (μ : Y → ℝ) (w : Y → D → ℝ) (L : ℝ) (x : Y) :=
  Real.sqrt (μ x) * Real.exp (-(w x ⬝ᵥ w x)/(2*L))

lemma gram_diag {μ : Y → ℝ} (hμ : ∀ x, 0 ≤ μ x) (w : Y → D → ℝ) (L : ℝ) (x : Y) :
    gram μ w L x x = μ x := by
  simp [gram, Real.mul_self_sqrt (hμ x)]

variable [Fintype Y]

lemma gram_center [DecidableEq Y] (μ : Y → ℝ) (w : Y → D → ℝ) (L : ℝ) (u : D → ℝ) :
    let w' := fun x => w x - u
    let A := diagonal (coeff μ w' L)
    gram μ w L = A * Tree.expent (innerGram w' L) * A := by
  dsimp only
  ext i j
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [gram, Matrix.of_apply, Tree.expent, coeff, innerGram]
  have he :
      -((w i - w j) ⬝ᵥ (w i - w j)) / (2*L) =
      -((w i-u) ⬝ᵥ (w i-u)) / (2*L) +
        (w i-u) ⬝ᵥ (w j-u) / L + -((w j-u) ⬝ᵥ (w j-u)) / (2*L) := by
    simp only [dotProduct_sub, sub_dotProduct, dotProduct_comm (w j) (w i),
      dotProduct_comm u (w i), dotProduct_comm u (w j)]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he,Real.exp_add,Real.exp_add]
  ring

lemma gram_formula [DecidableEq Y] (μ : Y → ℝ) (w : Y → D → ℝ) (L : ℝ) :
    let A := diagonal (coeff μ w L)
    gram μ w L = A * Tree.expent (innerGram w L) * A := by
  simpa only [sub_zero] using gram_center μ w L 0

lemma gram_pos (μ : Y → ℝ) (w : Y → D → ℝ) {L : ℝ} (hL : 0 < L) :
    (gram μ w L).PosSemidef := by
  classical
  rw [gram_formula]
  have h := cutoff_le (innerGram_nonneg w hL) 0
  simp only [cutoff, range_zero, sum_empty] at h
  simpa only [conjTranspose_eq_transpose_of_trivial, diagonal_transpose] using
    h.posSemidef.conjTranspose_mul_mul_same (diagonal (coeff μ w L))

def truncGram [DecidableEq Y] (μ : Y → ℝ) (w : Y → D → ℝ) (L : ℝ) (n : ℕ) :=
  let A := diagonal (coeff μ w L)
  A * cutoff (innerGram w L) (n+1) * A

lemma truncGram_le [DecidableEq Y] (μ : Y → ℝ) (w : Y → D → ℝ) {L : ℝ} (hL : 0 < L)
    (n : ℕ) : (gram μ w L - truncGram μ w L n).PosSemidef := by
  rw [gram_formula]
  have h := Matrix.le_iff.mp (cutoff_le (innerGram_nonneg w hL) (n+1))
  simpa only [truncGram, conjTranspose_eq_transpose_of_trivial, diagonal_transpose,
    Matrix.mul_sub, Matrix.sub_mul] using
    h.conjTranspose_mul_mul_same (diagonal (coeff μ w L))

lemma truncGram_rank [DecidableEq Y] (μ : Y → ℝ) (w : Y → D → ℝ) (L : ℝ) (n r : ℕ)
    (hd : Fintype.card D ≤ r+1) : (truncGram μ w L n).rank ≤ (r+2)^(n+1) :=
  (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans (cutoff_rank w L _ _ hd))

lemma truncGram_sum [DecidableEq Y] (μ : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (w : Y → D → ℝ) {L : ℝ} (hL : 0 < L) (r : ℕ) :
    ∑ n ∈ range r, trace (gram μ w L - truncGram μ w L n)
      ≤ (∑ x, μ x * (w x ⬝ᵥ w x)) / L := by
  rw [gram_formula]
  simp only [trace, diag_apply, Matrix.sub_apply, truncGram, Matrix.mul_diagonal,
    Matrix.diagonal_mul, cutoff, Matrix.sum_apply, Matrix.smul_apply, Tree.expent,
    Tree.epow, innerGram, Matrix.of_apply, smul_eq_mul, one_div, inv_mul_eq_div]
  rw [sum_comm, sum_div]
  refine sum_le_sum fun x _ => ?_
  let t := (w x ⬝ᵥ w x) / L
  have ht : 0 ≤ t := div_nonneg (sum_nonneg fun _ _ => mul_self_nonneg _) hL.le
  have hc : coeff μ w L x ^ 2 * Real.exp t = μ x := by
    rw [coeff, mul_pow, Real.sq_sqrt (hμ x), sq, mul_assoc,
      ← Real.exp_add, ← Real.exp_add, show
        -(w x ⬝ᵥ w x)/(2*L) + -(w x ⬝ᵥ w x)/(2*L) + t = 0 by
          dsimp only [t]; field_simp; ring, Real.exp_zero, mul_one]
  calc
    _ = coeff μ w L x ^ 2 * ∑ n ∈ range r,
        (Real.exp t - ∑ j ∈ range (n+1), t^j / (j.factorial:ℝ)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro n _
      dsimp only [t]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (poisson_tails r t ht) (sq_nonneg _)).trans_eq
      (by rw [mul_left_comm, hc]; dsimp only [t]; ring)

end
end SZC.Post

/- Song and Zhang, Lemma 3.6(a), with a single channel for all input energies
and an information bound using the first moment of the Poisson law. -/
namespace SZC.Post
open Finset Matrix
open scoped MatrixOrder
noncomputable section

variable {Y D : Type} [Fintype Y] [Fintype D]

theorem gaussian_channel (r : ℕ) (hr : 2 ≤ r) (hm : Fintype.card Y ≤ 2^r)
    (hd : Fintype.card D ≤ r+1) (μ : Y → ℝ) (hμ : Law μ) (w : Y → D → ℝ)
    (L : ℝ) (hl : 0 < L) :
    ∃ R : Matrix Y Y ℝ, R.PosSemidef ∧ R * R = gram μ w L ∧
      (∀ z, Law (posterior μ R z)) ∧ (∀ x, ∑ z, μ z * posterior μ R z x = μ x) ∧
      (∑ z, μ z * KL (posterior μ R z) μ) ≤
        (4 + 4 * (∑ x, μ x * (w x ⬝ᵥ w x)) / L) * Real.log ((r:ℝ)+2) := by
  classical
  let K := gram μ w L
  let R := CFC.sqrt K
  have hR : R.PosSemidef := (CFC.sqrt_nonneg _).posSemidef
  have ht : Rᵀ = R := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hR.isHermitian.eq
  have he : R * R = K := by
    rw [← sq]
    exact CFC.sq_sqrt K (gram_pos μ w hl).nonneg
  have hg (x : Y) : K x x = μ x := gram_diag hμ.1 w L x
  have hx (x : Y) : ∑ z, R x z ^ 2 = μ x := by rw [row_mass ht, he, hg]
  have hy (y : Y) : ∑ z, R z y ^ 2 = μ y := by rw [col_mass ht, he, hg]
  refine ⟨R,hR,he,?_,?_,?_⟩
  · intro z
    by_cases hz : μ z = 0
    · simpa only [posterior, hz, ite_true, Law] using hμ
    refine ⟨fun i => ?_,?_⟩
    · rw [posterior, ite_eq_right hz]
      exact div_nonneg (sq_nonneg _) (hμ.1 z)
    · simp only [posterior, ite_eq_right hz, ← sum_div, hy, div_self hz]
  · intro x
    simp_rw [posterior_mass μ R hy]
    exact hx x
  choose v hv hdv hcost using fun n => proj_budget ht he hg (truncGram_le μ w hl n)
  have hvb (n : ℕ) : (∑ y, v n y) ≤ ((r:ℝ)+2)^(n+1) :=
    (hdv n).trans (by exact_mod_cast truncGram_rank μ w L n r hd)
  apply layer_info r hr hm μ hμ R hx hy v hv hvb
  refine (sum_le_sum fun n _ => hcost n).trans ?_
  rw [← mul_sum, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (truncGram_sum μ hμ.1 w hl r) (by norm_num)

end
end SZC.Post
