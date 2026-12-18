import Conjectures.LogRank.SzQuarter.Part25

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentArity.Prior
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks Matrix Finset Real
open scoped Classical Matrix

def tailPrimitive (L x : ℝ) := min 1 (exp (x/L))

lemma primitive_nn (L x : ℝ) : 0 ≤ tailPrimitive L x :=
  le_min zero_le_one (exp_pos _).le

lemma primitive_le (L x : ℝ) : tailPrimitive L x ≤ 1 := min_le_left _ _

lemma tailPrimitive_mono {L x y : ℝ} (hL : 0 < L) (h : x ≤ y) :
    tailPrimitive L x ≤ tailPrimitive L y :=
  min_le_min_left 1 (exp_le_exp.mpr (div_le_div_of_nonneg_right h hL.le))

lemma primitive_step {L x : ℝ} (hL : 0 < L) (hx : x ≤ 0) :
    exp (x/L) ≤ (L+1) * (tailPrimitive L x - tailPrimitive L (x-1)) := by
  have h₁ := exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hx hL.le)
  have h₂ := exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith : x-1 ≤ 0) hL.le)
  rw [tailPrimitive,tailPrimitive,min_eq_right h₁,min_eq_right h₂]
  have h₃ : L+1 ≤ L*exp (1/L) := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1/L)) hL.le
    rw [mul_add,mul_one_div,mul_one,div_self hL.ne'] at h
    linarith only [h]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (exp_pos ((x-1)/L)).le
  rw [mul_assoc L,← exp_add,show 1/L+(x-1)/L=x/L by ring] at h₄
  linarith only [h₄]

def envelope (L x : ℝ) (n : ℕ) : ℝ :=
  (L+1) * (tailPrimitive L (x-n) - tailPrimitive L ((n:ℝ)-1-x))

lemma prior_step {L : ℝ} (hL : 0 < L) (x : ℝ) (n : ℕ) :
    exp (-|(n:ℝ)-x|/L) ≤ envelope L x n - envelope L x (n+1) := by
  unfold envelope
  rw [Nat.cast_succ, add_sub_cancel_right, ← sub_sub]
  rcases le_total (n:ℝ) x with h|h
  · rw [abs_of_nonpos (by linarith : (n:ℝ)-x ≤ 0),neg_neg]
    have h₁ := tailPrimitive_mono hL (by linarith : x-n-1 ≤ x-n)
    have h₂ := primitive_step hL (by linarith : (n:ℝ)-x ≤ 0)
    rw [show (n:ℝ) - 1 - x = (n:ℝ)-x-1 by ring]
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ L+1)]
  · rw [abs_of_nonneg (by linarith : 0 ≤ (n:ℝ)-x),neg_sub]
    have h₁ := tailPrimitive_mono hL (by linarith : (n:ℝ)-1-x ≤ n-x)
    have h₂ := primitive_step hL (by linarith : x-n ≤ 0)
    linarith only [h₂,mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ L+1)]

lemma prior_sum {L : ℝ} (hL : 0 < L) (x : ℝ) (n : ℕ) :
    (∑ j : Fin n, exp (-|(j.val:ℝ)-x|/L)) ≤ 2*(L+1) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => exp (-|(j:ℝ)-x|/L))]
  refine (sum_le_sum fun i _ => prior_step hL x i).trans ?_
  rw [sum_range_sub']
  unfold envelope
  have h₁ : tailPrimitive L (x-↑(0:ℕ)) - tailPrimitive L (↑(0:ℕ)-1-x) ≤ 1 :=
    (sub_le_self _ (primitive_nn _ _)).trans (primitive_le _ _)
  have h₂ : -1 ≤ tailPrimitive L (x-↑n) - tailPrimitive L (↑n-1-x) := by
    linarith only [primitive_nn L (x-↑n),primitive_le L (↑n-1-x)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ L+1),
    mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ L+1)]

end LogRank.TangentArity
end

-- LogRank.TangentArity.Overlap
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks Matrix Finset Real
open PowersBlocks.Compression
open scoped Classical Matrix

variable {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq ι]
  (ρ : State ι) (Q : Measurement α ι)

def joint : Law (α × ι) where
  mass p := ∑ k, wt ρ Q (p.1,k) p.2
  nn _ := sum_nonneg fun _ _ => sq_nonneg _
  total := by
    rw [Fintype.sum_prod_type,sum_comm]
    rw [← ρ.eigen_sum]
    refine sum_congr rfl fun i _ => ?_
    simpa only [Fintype.sum_prod_type] using column ρ Q i

lemma joint_eq (j : α) (i : ι) :
    joint ρ Q (j,i) = ρ.eigen i * quad (Q.F j) (ρ.U.col i) := by
  have he : joint ρ Q (j,i) = ((root ρ)ᵀ * Q.F j * root ρ) i i := by
    rw [← Compression.inner,Matrix.mul_apply]
    exact sum_congr rfl fun _ _ => by rw [transpose_apply]; exact sq _
  rw [he,root,transpose_mul,diagonal_transpose,← Matrix.mul_assoc,
    Matrix.mul_diagonal,Matrix.mul_assoc (diagonal _),Matrix.mul_assoc (diagonal _),
    Matrix.diagonal_mul,← quad_col]
  linarith only [congrArg (fun x : ℝ => x * quad (Q.F j) (ρ.U.col i))
    (sq_sqrt (ρ.eigen_nonneg i))]

lemma joint_column (i : ι) : ∑ j, joint ρ Q (j,i) = ρ.eigen i := by
  change ∑ j, ∑ k, wt ρ Q (j,k) i = ρ.eigen i
  simpa only [Fintype.sum_prod_type] using column ρ Q i

lemma joint_row (j : α) : ∑ i, joint ρ Q (j,i) = Q.mass ρ j := by
  change (∑ i, ∑ k, wt ρ Q (j,k) i) = _
  rw [sum_comm]
  simp only [Compression.row,law_apply,mass]

lemma joint_fst (f : α → ℝ) :
    (joint ρ Q).E (fun p => f p.1) = (law ρ Q).E (fun z => f z.1) := by
  simp only [Law.E,Fintype.sum_prod_type,← sum_mul,joint_row,law_apply,mass]

lemma joint_snd (f : ι → ℝ) :
    (joint ρ Q).E (fun p => f p.2) = ρ.spectrum.E f := by
  rw [Law.E,Fintype.sum_prod_type,sum_comm]
  simp only [← sum_mul,joint_column]
  rfl

lemma joint_div (j : α) (i : ι) :
    ∑ k, wt ρ Q (j,k) i / law ρ Q (j,k) ≤ 1 := bessel (outer ρ Q j) i

lemma joint_loss_aux (j : α) (i : ι) (c : ℝ) :
    joint ρ Q (j,i) * (log (ρ.eigen i) - c) ≤
      (∑ k, wt ρ Q (j,k) i * log (law ρ Q (j,k))) +
      ρ.eigen i * exp (-c) - joint ρ Q (j,i) := by
  have h₁ (k : ι) := log_column_bound (x := ρ.eigen i) (y := law ρ Q (j,k))
    (show 0 ≤ wt ρ Q (j,k) i from sq_nonneg _)
    ((single_le_sum (fun z _ => (show 0 ≤ wt ρ Q z i from sq_nonneg _))
      (mem_univ (j,k))).trans_eq (column ρ Q i))
    ((single_le_sum (fun i' _ => (show 0 ≤ wt ρ Q (j,k) i' from sq_nonneg _))
      (mem_univ i)).trans_eq (row ρ Q (j,k))) (exp_pos c)
  have hs := sum_le_sum (s := univ) fun k _ => h₁ k
  simp only [log_exp,mul_sub _ (log (ρ.eigen i) - c),sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum] at hs
  have h₂ := mul_le_mul_of_nonneg_left (joint_div ρ Q j i)
    (div_nonneg (ρ.eigen_nonneg i) (exp_pos c).le)
  rw [exp_neg,← div_eq_mul_inv]
  change (∑ k, wt ρ Q (j,k) i) * _ ≤ _ - ∑ k, wt ρ Q (j,k) i
  linarith only [hs,h₂]

theorem joint_loss (c : α → ι → ℝ) (hc : ∀ i, ∑ j, exp (-c j i) ≤ 1) :
    (law ρ Q).H ≤ ρ.H + (joint ρ Q).E (fun p => c p.1 p.2) := by
  have h₁ : (∑ i, ∑ j, joint ρ Q (j,i) * (log (ρ.eigen i) - c j i)) ≤
      ∑ i, ∑ j, ∑ k, wt ρ Q (j,k) i * log (law ρ Q (j,k)) := by
    refine sum_le_sum fun i _ => ?_
    refine (sum_le_sum fun j _ => joint_loss_aux ρ Q j i (c j i)).trans ?_
    rw [sum_sub_distrib,sum_add_distrib,joint_column,← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left (hc i) (ρ.eigen_nonneg i)]
  have h₂ : (joint ρ Q).E (fun p => log (ρ.eigen p.2) - c p.1 p.2) ≤
      (law ρ Q).E (fun z => log (law ρ Q z)) := by
    rw [Law.E,Fintype.sum_prod_type,sum_comm]
    refine h₁.trans_eq ?_
    rw [sum_comm,Law.E,Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => by
      rw [sum_comm]
      simp only [← sum_mul,Compression.row]
  rw [Law.E_sub,joint_snd ρ Q (fun i => log (ρ.eigen i))] at h₂
  rw [State.H_spectrum]
  unfold Law.H
  linarith! only [h₂]

theorem joint_geometric {n : ℕ} (Q : Measurement (Fin n) ι) (x : ι → ℝ)
    {L : ℝ} (hL : 0 < L) :
    (law ρ Q).H ≤ ρ.H + log (2*(L+1)) +
      (1/L)*(joint ρ Q).E (fun p => |(p.1.val:ℝ)-x p.2|) := by
  let c (j : Fin n) (i : ι) := log (2*(L+1)) + (1/L)*|(j.val:ℝ)-x i|
  have he (j : Fin n) (i : ι) :
      exp (-c j i) = (2*(L+1))⁻¹ * exp (-|(j.val:ℝ)-x i|/L) := by
    unfold c
    rw [neg_add,exp_add,exp_neg,exp_log (by positivity)]
    congr 2
    ring
  have hc (i : ι) : ∑ j, exp (-c j i) ≤ 1 := by
    simp_rw [he]
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (prior_sum hL (x i) n)
      (by positivity : 0 ≤ (2*(L+1))⁻¹)).trans_eq (inv_mul_cancel₀ (by positivity))
  have hh := joint_loss ρ Q c hc
  unfold c at hh
  rw [Law.E_add,Law.E_const,Law.E_mul_left,← add_assoc] at hh
  exact hh

end LogRank.TangentArity
end

-- LogRank.PowersBlocks.Marginal
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

lemma Spectrum.q_lower (s : Spectrum κ) (k : κ) (x : κ → ℝ) :
    s.v k * (s.U.col k ⬝ᵥ x)^2 ≤ quad s.mat x := by
  rw [Spectrum.mat,s.qrot]
  exact single_le_sum (fun j _ => mul_nonneg (s.nn j) (sq_nonneg ((s.Uᵀ *ᵥ x) j))) (mem_univ k)

omit [DecidableEq κ] in
lemma dot_embed (x : ι × κ → ℝ) (i : ι) (y : κ → ℝ) :
    x ⬝ᵥ embedVec i y = (fun k => x (i,k)) ⬝ᵥ y := by
  simp [dotProduct,embedVec,Fintype.sum_prod_type,mul_ite]

lemma Spectrum.v_le (s : Spectrum (ι × κ)) {u : ℝ} (hu : 0 ≤ u)
    (h : ∀ y : κ → ℝ, quad (ptr s.mat) y ≤ u * (y ⬝ᵥ y)) (k : ι × κ) :
    s.v k ≤ Fintype.card ι * u := by
  let x := s.U.col k
  let z (i : ι) (j : κ) := x (i,j)
  have hnorm : ∑ i, z i ⬝ᵥ z i = 1 := by
    have hh := s.unit k
    rw [dotProduct,Fintype.sum_prod_type] at hh
    exact hh
  have hr (i) : s.v k * (z i ⬝ᵥ z i) ≤ u := by
    have hv := h (z i)
    rw [quad_ptr] at hv
    have he : s.v k * (z i ⬝ᵥ z i)^2 ≤ u * (z i ⬝ᵥ z i) := by
      have ha := s.q_lower k (embedVec i (z i))
      rw [dot_embed] at ha
      have hp (v) : 0 ≤ quad s.mat v :=
        (mul_nonneg (s.nn k) (sq_nonneg _)).trans (s.q_lower k v)
      exact ha.trans ((single_le_sum (fun j _ => hp (embedVec j (z i))) (mem_univ i)).trans hv)
    by_cases hz : z i ⬝ᵥ z i = 0
    · rwa [hz,mul_zero]
    have hpos : 0 < z i ⬝ᵥ z i :=
      lt_of_le_of_ne (sum_nonneg fun _ _ => mul_self_nonneg _) (Ne.symm hz)
    rw [sq,← mul_assoc] at he
    exact le_of_mul_le_mul_right he hpos
  have hb := sum_le_sum (s := univ) fun i _ => hr i
  rwa [← Finset.mul_sum,hnorm,mul_one,sum_const,card_univ,nsmul_eq_mul] at hb

end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Parameters
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

structure Scale (m : ℕ) (U d : ℝ) : Prop where
  large : 1000 ≤ U
  ratio : 1 ≤ d
  degree : 1 ≤ m
  upper : log (m:ℝ) ≤ U/128

namespace Scale

variable (h : Scale m U d)
include h

lemma pos : 0 < U := by linarith only [h.large]
lemma dpos : 0 < d := by linarith only [h.ratio]
lemma mone : 1 ≤ (m:ℝ) := Nat.one_le_cast.mpr h.degree
lemma mpos : 0 < (m:ℝ) := zero_lt_one.trans_le h.mone
lemma mlog : 0 ≤ log (m:ℝ) := log_nonneg h.mone

lemma shrink {k : ℕ} (hk : 1 ≤ k) (hu : k ≤ m) : Scale k U d :=
  ⟨h.large,h.ratio,hk,(log_le_log (Nat.cast_pos.mpr hk) (Nat.cast_le.mpr hu)).trans h.upper⟩

lemma noise :
    exp (U/2) ≤ ((10:ℝ)^8)⁻¹ * exp U * (exp (-U/8)/m)^2 := by
  have hp := h.mpos
  rw [← le_log_iff_exp_le (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_inv,log_pow,log_pow,
    log_div (exp_pos _).ne' hp.ne',log_exp,log_exp]
  push_cast
  linarith only [h.large,h.upper,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<10)]

lemma noise_budget {j : ℕ} (hj : 0 < j) (hj' : log (j:ℝ) ≤ U/8)
    (hn : (N:ℝ) ≤ exp (U/4)) :
    (j:ℝ) * m * 100 * exp (-((10:ℝ)^8)⁻¹ * exp U * (exp (-U/8)/m)^2) ≤
      exp (-U/8)^N := by
  have hm := h.mpos
  have hj₀ : 0 < (j:ℝ) := by positivity
  have hh : (j:ℝ) * m * 100 ≤ exp (U/4) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_mul hj₀.ne' hm.ne']
    linarith only [hj',h.upper,h.large,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<100)]
  refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have hu := h.pos
  have hq := mul_le_mul_of_nonneg_left hn (show 0 ≤ U/8 by positivity)
  have hb := mul_le_mul_of_nonneg_right (add_one_le_exp (U/4)) (exp_pos (U/4)).le
  rw [← exp_add,show U/4+U/4 = U/2 by ring] at hb
  have hc : 2 ≤ exp (U/4) := by linarith only [h.large,add_one_le_exp (U/4)]
  linarith only [h.noise,hq,hb,hc,mul_le_mul_of_nonneg_left hc hu.le]

lemma split_budget {j : ℕ} (hj : 0 < j) (hj' : log (j:ℝ) ≤ U/8)
    (hn : (N:ℝ) ≤ exp (U/4)) :
    (j:ℝ) * 100 * exp (-((10:ℝ)^8)⁻¹ * exp U * exp (-U/8)^2) ≤ exp (-U/8)^N := by
  simpa only [Nat.cast_one,mul_one,div_one] using (h.shrink le_rfl h.degree).noise_budget hj hj' hn

end Scale
end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Bucket
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law

abbrev Bucket (b : ℕ) := Fin (⌈log (b:ℝ)⌉₊+1)

def index (b : ℕ) (x : ℝ) : Bucket b :=
  ⟨min ⌈log (b*x)⌉₊ ⌈log (b:ℝ)⌉₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

def height {b : ℕ} (i : Bucket b) := exp (i.val:ℝ) / b

variable {b : ℕ} {x : ℝ}

lemma height_pos (hb : 0 < b) (i : Bucket b) : 0 < height i :=
  div_pos (exp_pos _) (Nat.cast_pos.mpr hb)

lemma log_height (hb : 0 < b) (i : Bucket b) :
    log (height i) = (i.val:ℝ) - log b := by
  rw [height,log_div (exp_pos _).ne' (by positivity),log_exp]

lemma le_height (hb : 0 < b) (hx : 0 ≤ x) (h : x ≤ 1) : x ≤ height (index b x) := by
  rcases hx.eq_or_lt with rfl|hx
  · exact (height_pos hb _).le
  have hp : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hl := log_le_log (mul_pos hp hx) (mul_le_of_le_one_right hp.le h)
  rw [height,le_div_iff₀ hp,mul_comm,← log_le_iff_le_exp (mul_pos hp hx)]
  simp only [index,min_eq_left (Nat.ceil_mono hl),Nat.le_ceil]

lemma entropy_cost (hb : 0 < b) (hx : 0 ≤ x) :
    x * (log (height (index b x)) - log x) ≤ x + 1/b := by
  by_cases hl : log (b*x) ≤ 0
  · have he : height (index b x) = 1 / b := by
      simp [height,index,Nat.ceil_eq_zero.mpr hl]
    rw [he]
    refine (log_ratio x _ hx (by positivity) (by intros; positivity)).trans ?_
    linarith only [hx]
  have hp : 0 < x := hx.lt_of_ne fun he => hl (by rw [← he,mul_zero,log_zero])
  have hv : ((index b x).val:ℝ) ≤ log (b*x) + 1 :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.ceil_lt_add_one (le_of_not_ge hl)).le
  rw [log_mul (by positivity) hp.ne'] at hv
  rw [log_height hb]
  exact le_trans (mul_le_of_le_one_right hx (by linarith only [hv]))
    (le_add_of_nonneg_right (by positivity))

omit [DecidableEq ι] in
lemma entropy_buckets (p : Law ι) :
    p.H ≤ -p.E (fun i => log (height (index (Fintype.card ι) (p i)))) + 2 := by
  obtain ⟨i,_⟩ := p.exists_pos
  have hb : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i⟩
  have he := sum_le_sum (s := univ) fun j _ => entropy_cost hb (p.nn j)
  simp only [mul_sub,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,p.total,
    mul_one_div,div_self (by positivity : (Fintype.card ι:ℝ) ≠ 0)] at he
  unfold Law.H Law.E
  linarith only [he]

end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Lift
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law
namespace Second

def lift (Q : Measurement α κ) (ι : Type) [Fintype ι] [DecidableEq ι] :
    Measurement α (ι × κ) where
  F j := embedMat (Q.F j)
  symm j := by rw [← embed_transpose,Q.symm]
  idem j := by rw [← embed_mul,Q.idem]
  orth j k hj := by
    rw [← embed_mul,Q.orth _ _ hj]
    ext u v
    simp [embedMat]
  total := by
    ext ⟨i,a⟩ ⟨j,b⟩
    rw [Matrix.sum_apply]
    by_cases he : i = j
    · subst j
      simp only [embedMat,of_apply,ite_true,← Matrix.sum_apply,Q.total]
      simp [Matrix.one_apply]
    simp [embedMat,he]

variable (ρ : State (ι × κ)) (Q : Measurement α κ)
lemma mass (j : α) : (lift Q ι).mass ρ j = Q.mass ρ.marginal j := trace_embed _ _

lemma push : (Compression.law ρ (lift Q ι)).push Prod.fst = Q.law ρ.marginal := by
  apply Law.ext
  intro j
  rw [Law.push_apply,Law.E,Fintype.sum_prod_type]
  rw [sum_eq_single j]
  · simp only [ite_true,mul_one,Compression.law_apply]
    exact (Compression.mass ρ (lift Q ι) j).trans (mass ρ Q j)
  · intro k _ hk
    simp [hk]
  simp

omit [DecidableEq κ] in
lemma embed_apply (Y : Mat κ) (i : ι) (x : κ → ℝ) :
    embedMat Y *ᵥ embedVec i x = embedVec i (Y *ᵥ x) := by
  funext u
  obtain ⟨k,j⟩ := u
  by_cases hi : i = k
  · subst k
    simp [mulVec,dotProduct,Fintype.sum_prod_type,embedMat,embedVec,ite_mul,mul_ite]
  simp [mulVec,dotProduct,Fintype.sum_prod_type,embedMat,embedVec,ite_mul,mul_ite,hi,Ne.symm hi]

lemma ptr_quad (j : α) (x : κ → ℝ) :
    quad (ptr (Compression.block ρ (lift Q ι) j)) x =
      quad ρ.marginal.A (Q.F j *ᵥ x) := by
  change _ = quad (ptr ρ.A) _
  rw [quad_ptr,quad_ptr]
  refine sum_congr rfl fun i _ => ?_
  rw [Compression.block_quad]
  exact congrArg (quad ρ.A) (embed_apply (Q.F j) i x)

end Second
end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Slices
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law
namespace Second

abbrev Bin (κ : Type) [Fintype κ] := Bucket (Fintype.card κ)

variable (ξ : State κ)

include ξ in
lemma dimension : 0 < Fintype.card κ :=
  ξ.rank_pos.trans_le (rank_le_card_height _)

def code (i : κ) := index (Fintype.card κ) (ξ.eigen i)

def slices : Measurement (Bin κ) κ := (Spectrum.ofState ξ).measure (code ξ)

lemma masses : (slices ξ).law ξ = ξ.spectrum.push (code ξ) := by
  apply Law.ext
  intro j
  change ((Spectrum.ofState ξ).band (code ξ) j * ξ.A).trace = _
  rw [← Spectrum.ofState_mat ξ,Spectrum.trace_band,push_apply,Law.E]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : code ξ i = j <;> simp [hi,Spectrum.ofState,State.spectrum]

lemma slices_bound (j : Bin κ) (v : κ → ℝ) :
    quad ξ.A ((slices ξ).F j *ᵥ v) ≤ height j * quad ((slices ξ).F j) v := by
  rw [← Spectrum.ofState_mat ξ]
  refine (Spectrum.ofState ξ).band_sandwich (code ξ) j v fun i hi => ?_
  rw [← hi]
  exact le_height (dimension ξ) (ξ.eigen_nonneg _) (ξ.spectrum.le_one _)

variable (ρ : State (ι × κ))

def test := lift (slices ρ.marginal) ι

def p := Compression.law ρ (test ρ)

lemma first_law : (p ρ).push Prod.fst = ρ.marginal.spectrum.push (code ρ.marginal) :=
  (push ρ (slices ρ.marginal)).trans (masses _)

lemma trace_le (j : Bin κ) (v : κ → ℝ) :
    quad (ptr (Compression.block ρ (test ρ) j)) v ≤
      height j * quad ((slices ρ.marginal).F j) v := by
  rw [test,ptr_quad]
  exact slices_bound _ _ _

lemma p_le (z : Bin κ × (ι × κ)) : p ρ z ≤ Fintype.card ι * height z.1 := by
  have hh := height_pos (dimension ρ.marginal) z.1
  refine (Compression.spec ρ (test ρ) z.1).v_le hh.le (fun x => ?_) z.2
  rw [Compression.spec_mat]
  exact (trace_le ρ z.1 x).trans
    (mul_le_mul_of_nonneg_left (((slices ρ.marginal).contractive _).le x) hh.le)

lemma entropy_le :
    ρ.marginal.H ≤ -(p ρ).E (fun z => log (height z.1)) + 2 := by
  have h := congrArg (fun q : Law (Bin κ) => q.E fun j => log (height j)) (first_law ρ)
  rw [E_push,E_push] at h
  rw [h]
  exact entropy_buckets ρ.marginal.spectrum

end Second
end LogRank.PowersBlocks
end

-- LogRank.TangentArity.Bucket
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks Matrix Finset Real
open PowersBlocks.Compression PowersBlocks.Second
open scoped Classical Matrix

lemma height_bound {b : ℕ} (hb : 0 < b) {x : ℝ} (hx : 0 ≤ x) :
    height (index b x) ≤ exp 1 * x + 1/b := by
  by_cases hl : log (b*x) ≤ 0
  · have he : height (index b x) = 1 / b := by simp [height,index,Nat.ceil_eq_zero.mpr hl]
    rw [he]
    exact le_add_of_nonneg_left (by positivity)
  have hp := Nat.cast_pos (α := ℝ) |>.mpr hb
  have h : 0 < x := hx.lt_of_ne fun h => hl (by rw [← h,mul_zero,log_zero])
  have hv : ((index b x).val:ℝ) ≤ log (b*x)+1 :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.ceil_lt_add_one (le_of_not_ge hl)).le
  apply le_trans _ (le_add_of_nonneg_right (by positivity : 0 ≤ (1:ℝ)/b))
  unfold height
  rw [div_le_iff₀ hp]
  apply (exp_le_exp.mpr hv).trans_eq
  rw [exp_add,exp_log (by positivity)]
  ring

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

lemma height_weight (ξ : State κ) :
    ∑ j, height j * ((slices ξ).F j).trace ≤ 5 := by
  have he (j : Bin κ) : ((slices ξ).F j).trace =
      ∑ i : κ, if code ξ i = j then (1:ℝ) else 0 :=
    (Spectrum.ofState ξ).rot_trace _
  simp only [he,Finset.mul_sum]
  rw [sum_comm]
  simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
  have hb := dimension ξ
  have h := sum_le_sum (s := univ) fun i _ => height_bound hb (ξ.eigen_nonneg i)
  rw [sum_add_distrib,← mul_sum,ξ.eigen_sum,sum_const,card_univ,nsmul_eq_mul,
    mul_one_div,div_self (by positivity),mul_one] at h
  refine h.trans ?_
  have h₀ := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [log_inv] at h₀
  have h₁ : exp 1 ≤ 4 := by
    rw [show (4:ℝ) = 2*2 by norm_num, ← le_log_iff_exp_le (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    linarith only [h₀]
  linarith only [h₁]

omit [DecidableEq κ] in
lemma trace_embed_one (Y : Mat κ) :
    (embedMat (ι := ι) Y).trace = Fintype.card ι * Y.trace := by
  simp [trace,Fintype.sum_prod_type,embedMat]

lemma dimension_first (ρ : State (ι × κ)) : 0 < Fintype.card ι := by
  have h := dimension ρ
  rw [Fintype.card_prod] at h
  exact Nat.pos_of_mul_pos_right h

lemma height_total (ρ : State (ι × κ)) :
    ∑ j, height j / Fintype.card ι * ((test ρ).F j).trace ≤ 5 := by
  refine le_trans (le_of_eq ?_) (height_weight ρ.marginal)
  refine sum_congr rfl fun j _ => ?_
  change _ * (embedMat (ι := ι) ((slices ρ.marginal).F j)).trace = _
  have hi : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (dimension_first ρ)
  rw [trace_embed_one,← mul_assoc,div_mul_cancel₀ _ hi.ne']

lemma joint_trace (ρ : State ι) {α : Type} [Fintype α] (Q : Measurement α ι)
    (j : α) : ∑ i, quad (Q.F j) (ρ.U.col i) = (Q.F j).trace := by
  simp_rw [quad_col]
  change (ρ.Uᵀ * Q.F j * ρ.U).trace = _
  rw [trace_mul_cycle,ρ.U_right,one_mul]

end LogRank.TangentArity
end

-- LogRank.TangentArity.Pressure
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks Matrix Finset Real
open PowersBlocks.Second
open scoped Classical Matrix

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (ρ : State (ι × κ))

def slack := log (Fintype.card ι : ℝ) + ρ.marginal.H - ρ.H

def discrepancy (p : Bin κ × (ι × κ)) : ℝ :=
  log (ρ.eigen p.2) + log (Fintype.card ι : ℝ) - log (height p.1)

def bonus (z : Bin κ × (ι × κ)) : ℝ :=
  log (p ρ z) + log (Fintype.card ι : ℝ) - log (height z.1)

lemma log_height_le :
    (p ρ).E (fun z => -log (height z.1)) ≤ ρ.marginal.H := by
  have h := congrArg (fun q : Law (Bin κ) => q.E fun j => -log (height j)) (first_law ρ)
  rw [Law.E_push,Law.E_push] at h
  rw [h, State.H_spectrum,Law.H,← Law.E_neg]
  refine Law.E_mono _ fun i hi => neg_le_neg (log_le_log hi ?_)
  exact le_height (dimension ρ.marginal) (ρ.marginal.eigen_nonneg _) (ρ.marginal.spectrum.le_one _)

lemma discrepancy_mean :
    (joint ρ (test ρ)).E (discrepancy ρ) ≤ slack ρ := by
  have h := log_height_le ρ
  rw [Law.E_neg] at h
  unfold discrepancy slack
  rw [Law.E_sub,Law.E_add,Law.E_const,joint_snd ρ (test ρ) (fun i => log (ρ.eigen i)),
    joint_fst ρ (test ρ) (fun j => log (height j))]
  change ρ.spectrum.E (fun i => log (ρ.spectrum i)) + _ -
    (p ρ).E (fun j => log (height j.1)) ≤ _
  rw [← neg_neg (ρ.spectrum.E _),← Law.H,← State.H_spectrum]
  linarith only [h]

lemma discrepancy_reverse :
    (joint ρ (test ρ)).E (fun x => exp (-discrepancy ρ x)) ≤ 5 := by
  unfold Law.E
  rw [Fintype.sum_prod_type]
  refine le_trans ?_ (height_total ρ)
  refine sum_le_sum fun j _ => ?_
  rw [← joint_trace ρ (test ρ),mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hw := height_pos (dimension ρ.marginal) j
  have hi := Nat.cast_pos (α := ℝ) |>.mpr (dimension_first ρ)
  have hq := quad_nonneg (((test ρ).contractive j).1) (ρ.U.col i)
  rw [joint_eq]
  rcases (ρ.eigen_nonneg i).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
    exact mul_nonneg (by positivity) hq
  unfold discrepancy
  dsimp only
  rw [neg_sub,exp_sub,exp_add,exp_log h,exp_log hi,exp_log hw]
  exact le_of_eq (by field_simp)

lemma discrepancy_abs :
    (joint ρ (test ρ)).E (fun x => |discrepancy ρ x|) ≤ slack ρ + 10 := by
  have h : (joint ρ (test ρ)).E (fun x => |discrepancy ρ x|) ≤
      (joint ρ (test ρ)).E (fun x => discrepancy ρ x + 2*exp (-discrepancy ρ x)) :=
    Law.E_mono _ fun x _ => abs_le.mpr (by
      constructor <;> linarith only [add_one_le_exp (-discrepancy ρ x),exp_pos (-discrepancy ρ x)])
  rw [Law.E_add,Law.E_mul_left] at h
  linarith only [h,discrepancy_mean ρ,discrepancy_reverse ρ]

lemma entropy_cost {L : ℝ} (hL : 0 < L) (hs : slack ρ + 10 ≤ L) :
    (p ρ).H ≤ ρ.H + log (2*(L+1)) + 1 := by
  let x (i : ι × κ) := log (ρ.eigen i) + log (Fintype.card ι:ℝ) + log (Fintype.card κ:ℝ)
  have he : (fun z : Bin κ × (ι × κ) => |(z.1.val:ℝ)-x z.2|) =
      fun z => |discrepancy ρ z| := by
    funext z
    unfold discrepancy x
    rw [log_height (dimension ρ.marginal),abs_sub_comm]
    congr 1
    ring
  have h := joint_geometric ρ (test ρ) x hL
  rw [he] at h
  refine h.trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left ((discrepancy_abs ρ).trans hs)
    (by positivity : 0 ≤ 1/L)).trans_eq (div_mul_cancel₀ _ hL.ne')

theorem pricing {L : ℝ} (hL : 0 < L) (hs : slack ρ + 10 ≤ L) :
    slack ρ ≤ (p ρ).E (bonus ρ) + log (2*(L+1)) + 3 := by
  have h := entropy_cost ρ hL hs
  rw [Law.H] at h
  unfold bonus slack
  rw [Law.E_sub,Law.E_add,Law.E_const]
  linarith only [h,Second.entropy_le ρ]

end LogRank.TangentArity
end

-- LogRank.TangentArity.Likelihood
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open TangentStates
open scoped Classical Matrix ComplexOrder Kronecker

lemma likelihood_log {x y d M : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hd : 1 ≤ d) (hm : 1 ≤ M) :
    log x - log y ≤ 2*log M + (if M^2*y < x then log d else 0) +
      2/√d * √(x/y) := by
  have hd' : 0 < d := zero_lt_one.trans_le hd
  have hm' : 0 < M := zero_lt_one.trans_le hm
  rw [← log_div hx.ne' hy.ne']
  split
  · have h := log_le_sub_one_of_pos (show 0 < √(x/y)/√d by positivity)
    rw [log_div (by positivity) (by positivity),log_sqrt (by positivity),log_sqrt hd'.le] at h
    rw [div_mul_eq_mul_div,mul_div_assoc]
    linarith only [log_nonneg hm,h]
  · next h =>
    have ht := log_le_log (show 0 < x/y by positivity)
      ((div_le_iff₀ hy).mpr (le_of_not_gt h))
    rw [log_pow, Nat.cast_ofNat] at ht
    rw [add_zero]
    exact ht.trans (le_add_of_nonneg_right (by positivity))

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι}

lemma weight_eq (i j : ι) : DPI.weight R Z i j = R.eigen i * (overlap R Z i j)^2 := by
  rw [DPI.weight, DPI.overlap, overlap, ← transpose_apply (Z.Uᵀ * R.U) i j,
    transpose_mul,transpose_transpose]

lemma likelihood_rel (hac : R.AC Z) {d M : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ M) :
    R.rel Z ≤ 2*log M + log d * tail R Z (M^2) + 2/√d * halfMoment R Z := by
  rw [State.rel_eq, ← DPI.weighted_log_left R Z, ← DPI.weighted_log_right R Z]
  conv_rhs => lhs; lhs; rw [← mul_one (2*log M),← DPI.weight_sum R Z]
  simp only [tail,halfMoment,mul_sum,← sum_sub_distrib,← sum_add_distrib,← weight_eq]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_sub]
  by_cases hw : DPI.weight R Z i j = 0
  · simp [hw]
  obtain ⟨hx,hy⟩ := DPI.weight_pos hac hw
  have h := mul_le_mul_of_nonneg_left (likelihood_log hx hy hd hm) (DPI.weight_nn R Z i j)
  split <;> rename_i ht <;> simp [ht] at h <;>
    linarith only [h]

variable {X κ : Type} [Fintype X] [Fintype κ] [DecidableEq κ] {μ : Law X}

lemma II_bound (a : Signal μ ι) (b : Signal μ κ) {M α : ℝ}
    (h : Rare (a.prod b).ensemble.state (a.independent b).ensemble.state M α)
    (hm : 1 ≤ M) :
    a.II b ≤ 2*log M + log (Fintype.card ι : ℝ)*(2*M^(-α)+2/M) + 2 := by
  have hd : (1:ℝ) ≤ Fintype.card ι := by
    exact_mod_cast a.ensemble.state.rank_pos.trans_le (rank_le_card_width _)
  have hd' : 0 < (Fintype.card ι:ℝ) := zero_lt_one.trans_le hd
  rw [← a.rel_eq]
  refine (likelihood_rel (a.ac b) hd hm).trans (add_le_add
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.tail hm) (log_nonneg hd))) ?_)
  exact (mul_le_mul_of_nonneg_left (halfMoment_le a b) (by positivity :
    0 ≤ 2/√(Fintype.card ι : ℝ))).trans_eq (div_mul_cancel₀ _ (by positivity))

end LogRank.TangentArity
end

-- LogRank.TangentArity.Scope
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open TangentStates
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] {μ : Law X}
  {a : Signal μ ι} {D k S : ℝ} {m : ℕ}

def bulk (D S : ℝ) := S ^ (2 * exponent D)

structure Scope (a : Signal μ ι) (D k S : ℝ) : Prop where
  dimension : 1 ≤ D
  large : 2 ≤ k
  scale : 2 ≤ S
  logdim : log (Fintype.card ι : ℝ) ≤ S
  bound : (Fintype.card ι : ℝ) ≤ k^D
  control : 2 * exponent D * log S ≤ log k
  conc : a.ensemble.Cap 2 1 k

lemma exponent_ge (h : 1 ≤ D) : 1 ≤ exponent D :=
  le_trans (by nlinarith only [h,sq_nonneg D]) (exponent_large h)

lemma log_scale (hs : 2 ≤ S) : 1/2 ≤ log S :=
  two_log.1.trans (log_le_log (by norm_num) hs)

lemma bulk_le (hs : 2 ≤ S) (hd : 1 ≤ D) : S ≤ bulk D S := by
  unfold bulk
  exact Real.self_le_rpow_of_one_le (by linarith) (by linarith [exponent_ge hd])

lemma bulk_cut (hs : 2 ≤ S) (hd : 1 ≤ D) : bulk D S ^ (-rate D) ≤ 1/S := by
  have hs' : 0 < S := by linarith
  have he := exponent_ge hd
  unfold bulk rate
  rw [← Real.rpow_mul hs'.le,show 2 * exponent D * -(100 / exponent D) = -200 by
      have hh : 0 < exponent D := by linarith
      field_simp
      ring,one_div,← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)

namespace Scope

lemma rarity (h : Scope a D k S) (hm : (m:ℝ)+1 ≤ S) :
    Rare (a.prod (a.copies m)).ensemble.state (a.independent (a.copies m)).ensemble.state
      (bulk D S) (rate D) := by
  have hs := h.scale
  have hd := h.dimension
  have he := exponent_ge hd
  have hs' : 0 < S := by linarith
  have hk := h.large
  have hk' : 0 < k := by linarith
  refine comparison a _ (m := m+1) hd hk (by omega) ?_ h.bound ?_ h.conc ?_ ?_
  · exact le_trans (by nlinarith only [log_scale hs,he]) h.control
  · rw [Fintype.card_fun, Fintype.card_fin,Nat.cast_pow]
    refine (pow_le_pow_left₀ (by positivity) h.bound m).trans ?_
    rw [← Real.rpow_mul_natCast hk'.le]
    exact rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; nlinarith)
  · have hh : 2*((m+1:ℕ):ℝ) ≤ S^2 := by push_cast; nlinarith
    unfold bulk
    rw [show 2 * exponent D = (↑(2:ℕ):ℝ) * exponent D by norm_num,
      Real.rpow_natCast_mul hs'.le]
    exact Real.rpow_le_rpow (by positivity) hh (by linarith)
  · apply (log_le_log_iff (by unfold bulk; positivity) (by positivity)).mp
    rw [bulk,log_rpow hs',log_rpow hk']
    exact h.control.trans (le_mul_of_one_le_left (log_nonneg (by linarith))
      (by linarith))

lemma information (h : Scope a D k S) (hm : (m:ℝ)+1 ≤ S) :
    a.II (a.copies m) ≤ 20*exponent D*log S := by
  have hs := h.scale
  have hd := h.dimension
  have he := exponent_ge hd
  have hs' : 0 < S := by linarith
  have hb := bulk_le hs hd
  have hb' := bulk_cut hs hd
  have hx : 0 < bulk D S := hs'.trans_le hb
  have h₀ : 2*bulk D S^(-rate D)+2/bulk D S ≤ 4/S := by
    have h' := one_div_le_one_div_of_le hs' hb
    linarith only [hb',h',show 2/bulk D S = 2*(1/bulk D S) by ring,
      show 4/S = 4*(1/S) by ring]
  have h₁ := mul_le_mul h.logdim h₀ (by positivity) hs'.le
  rw [mul_div_cancel₀ _ hs'.ne'] at h₁
  refine (II_bound a _ (h.rarity hm) (by linarith)).trans ?_
  have hx : log (bulk D S) = 2 * exponent D * log S := log_rpow hs' _
  rw [hx]
  nlinarith only [h₁,he,log_scale hs]

end Scope
end LogRank.TangentArity
end

-- LogRank.PowersBlocks.Clip
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

abbrev Outcome (U : ℝ) := Fin (⌊U/8⌋₊+1)

def clip (U x : ℝ) : Outcome U :=
  ⟨min ⌊x⌋₊ ⌊U/8⌋₊,Nat.lt_succ_of_le (min_le_right _ _)⟩

def score {U : ℝ} (l : Outcome U) := (l.val:ℝ)

def reference {U : ℝ} (l : Outcome U) := 4*exp (-score l)

variable {x : ℝ}

lemma score_bound (hU : 0 ≤ U) (l : Outcome U) : score l ≤ U/8 :=
  (Nat.cast_le.mpr (Nat.le_of_lt_succ l.isLt)).trans (Nat.floor_le (by positivity))

lemma clip_pos (hl : clip U x ≠ 0) : 0 < x ∧ score (clip U x) ≤ x := by
  have hp : 0 < x := by
    by_contra! hh
    apply hl
    apply Fin.ext
    simp [clip,Nat.floor_eq_zero.mpr (show x < 1 by linarith only [hh])]
  exact ⟨hp,(Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hp.le)⟩

lemma clip_upper (hU : 1000 ≤ U) (hd : 1 ≤ d) (hx : x ≤ 2*d*U) :
    x ≤ 32*d*score (clip U x) + 1 := by
  unfold score clip
  dsimp only
  rcases le_total ⌊x⌋₊ ⌊U/8⌋₊ with hh|hh
  · rw [min_eq_left hh]
    have h : 1 ≤ 32*d := by linarith only [hd]
    exact (Nat.lt_floor_add_one x).le.trans
      (add_le_add (le_mul_of_one_le_left (Nat.cast_nonneg _) h) le_rfl)
  rw [min_eq_right hh]
  have h : U ≤ 16*(⌊U/8⌋₊:ℝ) := by linarith only [Nat.lt_floor_add_one (U/8),hU]
  linarith only [hx,mul_le_mul_of_nonneg_left h (by linarith only [hd] : 0 ≤ d)]

lemma outcome_size (hU : 1000 ≤ U) :
    0 < Fintype.card (Outcome U) ∧ log (Fintype.card (Outcome U):ℝ) ≤ U/8 := by
  rw [Fintype.card_fin]
  have h : 0 ≤ U/8 := by linarith only [hU]
  exact ⟨Nat.succ_pos _,by
    rw [Nat.cast_succ]
    linarith only [Nat.floor_le h,
      log_le_sub_one_of_pos (by positivity : (0:ℝ)< ⌊U/8⌋₊ + 1)]⟩

lemma clip_lower {r v u : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (hu : 0 < u)
    {l : Outcome U} (hl : l ≠ 0) (he : clip U (log (r*v/u)) = l) :
    1 ≤ r * exp (-score l) / u * v := by
  have hb := clip_pos (show clip U (log (r*v/u)) ≠ 0 by rwa [he])
  rw [he] at hb
  have h : 0 < v := hv.lt_of_ne fun hh => by
    have hp := hb.1
    rw [← hh,mul_zero,zero_div,log_zero] at hp
    exact lt_irrefl _ hp
  have hc := (le_log_iff_exp_le (by positivity : 0 < r*v/u)).mp hb.2
  rw [exp_neg,show r * (exp (score l))⁻¹ / u * v = (r*v/u) / exp (score l) by ring]
  exact (one_le_div (exp_pos _)).mpr hc

end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Geometric
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law

lemma geometric (n : ℕ) : (∑ i : Fin n, exp (-(i.val:ℝ)/2)) ≤ 3 := by
  let t := exp (-(1/2:ℝ))
  have he (i : Fin n) : exp (-(i.val:ℝ)/2) = t^i.val := by
    unfold t
    rw [← exp_nat_mul]
    congr 1
    ring
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => t^i)]
  have ht : t ≤ 2/3 := by
    unfold t
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    linarith only [add_one_le_exp (1/2)]
  have ht' : 0 ≤ t := (exp_pos _).le
  have hs : 0 ≤ ∑ i ∈ range n, t^i := sum_nonneg fun _ _ => by positivity
  linarith only [geom_sum_mul t n,mul_le_mul_of_nonneg_left ht hs,pow_nonneg ht' n]

lemma upper_log (hU : 0 ≤ U) (l : Outcome U) :
    log (reference l + exp (-U/8)) ≤ 4 - score l := by
  have h : exp (-U/8) ≤ exp (-score l) :=
    exp_le_exp.mpr (by linarith only [score_bound hU l])
  unfold reference
  refine (log_le_log (by positivity) (show 4 * exp (-score l) + exp (-U/8) ≤
    5 * exp (-score l) by linarith only [h])).trans ?_
  rw [log_mul (by norm_num) (exp_pos _).ne',log_exp]
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5)]

theorem recover_score (p : Law (Outcome U)) (hU : 0 ≤ U) :
    p.E score ≤ 2 * testKL p reference (exp (-U/8)) + 12 := by
  let b (l : Outcome U) := exp (-score l/2)
  have hb : (∑ l, b l) ≤ 3 := geometric _
  have hg := p.gibbs b (fun _ => (exp_pos _).le) (fun _ _ => exp_pos _)
  let f (l : Outcome U) := log (p l / (reference l + exp (-U/8)))
  have hw : p.E score ≤ p.E (fun l => 2 * f l + 2 * (log (b l) - log (p l)) + 8) := by
    refine p.E_mono fun l hl => ?_
    have hp : 0 < reference l + exp (-U/8) := by unfold reference; positivity
    unfold f b
    rw [log_div hl.ne' hp.ne',log_exp]
    linarith only [upper_log hU l]
  rw [E_add,E_add,E_mul_left,E_mul_left,E_const] at hw
  have he : p.E f = testKL p reference (exp (-U/8)) := rfl
  linarith only [hw,hg,hb,he]

end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Likelihood
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

open Entropy.Law
namespace Second

def label (U : ℝ) (r : ℕ) {b : ℕ} (j : Bucket b) (x : ℝ) :=
  clip U (log (r*x/height j))

variable (ρ : State (ι × κ))

def meter (U : ℝ) := Compression.test ρ (test ρ) (label U (Fintype.card ι))

def ratio (z : Bin κ × (ι × κ)) := Fintype.card ι * p ρ z / height z.1

lemma cost (hr : 0 < Fintype.card ι) (hb : log (Fintype.card ι:ℝ) ≤ d*U)
    (z : Bin κ × (ι × κ)) (hz : 0 < p ρ z) :
    log (ratio ρ z) ≤ 2*d*U := by
  have hu := height_pos (dimension ρ.marginal) z.1
  have he : ratio ρ z ≤ (Fintype.card ι:ℝ)^2 := by
    rw [ratio,div_le_iff₀ hu,sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (p_le ρ z) (Nat.cast_nonneg _)
  refine (log_le_log (by unfold ratio; positivity) he).trans ?_
  rw [log_pow,Nat.cast_ofNat]
  linarith only [hb]

lemma mean_ratio (hr : 0 < Fintype.card ι) :
    (p ρ).E (fun z => log (ratio ρ z)) =
      log (Fintype.card ι:ℝ) - (p ρ).H - (p ρ).E (fun z => log (height z.1)) := by
  have h : (p ρ).E (fun z => log (ratio ρ z)) =
      (p ρ).E (fun z => log (Fintype.card ι:ℝ) + log (p ρ z) - log (height z.1)) := by
    refine E_congr _ fun z hz => ?_
    rw [ratio,log_div (by positivity) (height_pos (dimension ρ.marginal) z.1).ne',
      log_mul (by positivity) hz.ne']
  rw [h,E_sub,E_add,E_const,E_log]
  simp only [sub_eq_add_neg]

lemma mean_score (hU : 1000 ≤ U) (hd : 1 ≤ d) (hr : 0 < Fintype.card ι)
    (hb : log (Fintype.card ι:ℝ) ≤ d*U) :
    (p ρ).E (fun z => log (ratio ρ z)) ≤
      32*d*((meter ρ U).law ρ).E score + 1 := by
  rw [meter,Compression.test_law,E_push]
  have hh := (p ρ).E_mono (f := fun z => log (ratio ρ z))
    (g := fun z => 32*d*score (clip U (log (ratio ρ z)))+1)
    (fun z hz => clip_upper hU hd (cost ρ hr hb z hz))
  rw [E_add,E_mul_left,E_const] at hh
  exact hh

theorem increment (hU : 1000 ≤ U) (hd : 1 ≤ d) (hr : 0 < Fintype.card ι)
    (hb : log (Fintype.card ι:ℝ) ≤ d*U) :
    log (Fintype.card ι:ℝ) + ρ.marginal.H - ρ.H ≤
      3 + log (Fintype.card (Bin κ):ℝ) + 32*d*((meter ρ U).law ρ).E score := by
  have hin : (p ρ).H ≤ ρ.H + log (Fintype.card (Bin κ):ℝ) :=
    Compression.entropy ρ (test ρ)
  have hh := mean_score ρ hU hd hr hb
  rw [mean_ratio ρ hr] at hh
  linarith only [hin,hh,entropy_le ρ]

end Second
end LogRank.PowersBlocks
end

-- LogRank.PowersBlocks.Trace
noncomputable section
namespace LogRank.PowersBlocks
open PowersEntropy Entropy Matrix Finset Real
open scoped Classical Matrix

variable {X ι κ α β : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
  [DecidableEq ι] [DecidableEq κ] {R m n N : ℕ} {K U d : ℝ}

namespace Second
variable (ρ : State (ι × κ))

lemma discard_le (S : Measurement α (ι × κ)) (j : α) (x : κ → ℝ) (hx : x ⬝ᵥ x = 1) :
    quad (ptr (S.F j)) x ≤ Fintype.card ι := by
  rw [quad_ptr]
  have h (i : ι) : quad (S.F j) (embedVec i x) ≤ 1 := by
    refine ((S.contractive j).le _).trans_eq ?_
    rw [dot_embed]
    simpa only [embedVec,ite_true] using hx
  exact (sum_le_sum fun i _ => h i).trans_eq (by simp)

lemma trace_budget (hr : 0 < Fintype.card ι) (l : Outcome U) (x : κ → ℝ) (hx : x ⬝ᵥ x = 1) :
    quad (ptr ((meter ρ U).F l)) x ≤ Fintype.card ι * exp (-score l) := by
  by_cases hl : l = 0
  · subst l
    simpa [score] using discard_le (meter ρ U) 0 x hx
  let T := Fintype.card ι * exp (-score l)
  let c (j : Bin κ) := T / height j
  have ht (j : Bin κ) : 0 < height j := height_pos (dimension ρ.marginal) _
  have hc (j) : 0 ≤ c j := div_nonneg (by unfold T; positivity) (ht _).le
  have h (i : ι) := Compression.test_quad ρ (test ρ) (label U (Fintype.card ι))
    l (embedVec i x) c hc (fun j t h₁ h₂ =>
      clip_lower (Nat.cast_pos.mpr hr) h₁ (ht j) hl h₂)
  rw [quad_ptr]
  refine (sum_le_sum (s := univ) fun i _ => h i).trans ?_
  rw [sum_comm]
  have hq (j : Bin κ) :
      c j * quad (ptr (Compression.block ρ (test ρ) j)) x ≤
        T * quad ((slices ρ.marginal).F j) x := by
    refine (mul_le_mul_of_nonneg_left (trace_le ρ j x) (hc _)).trans_eq ?_
    rw [← mul_assoc,show c j = T / height j from rfl,div_mul_cancel₀ _ (ht _).ne']
  simp_rw [← Finset.mul_sum,← quad_ptr]
  refine (sum_le_sum fun j _ => hq j).trans_eq ?_
  rw [← Finset.mul_sum,← quad_sum,Measurement.total,quad_one,hx,mul_one]

end Second
end LogRank.PowersBlocks
end

-- LogRank.TangentArity.Clipping
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks Matrix Finset Real CubePower
open PowersBlocks.Second
open scoped Classical Matrix

def upper (U : ℝ) : Outcome U := Fin.last _

lemma upper_score {U : ℝ} : U/8 ≤ score (upper U) + 1 :=
  (Nat.lt_floor_add_one _).le

lemma clip_strict {U x c : ℝ} (h : x ≤ c) :
    x ≤ score (clip U x) + 1 + c*(if clip U x = upper U then 1 else 0) := by
  split
  · have h₀ : 0 ≤ score (clip U x) := Nat.cast_nonneg _
    linarith
  · next h' =>
    have hl : ⌊x⌋₊ ≤ ⌊U/8⌋₊ := by
      by_contra! ha
      exact h' (Fin.ext (min_eq_right ha.le))
    simp only [score,clip,min_eq_left hl,mul_zero,add_zero]
    exact (Nat.lt_floor_add_one x).le

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  (ρ : State (ι × κ))

lemma clipped_slack {U L S : ℝ} (hL : 0 < L) (hs : slack ρ + 10 ≤ L) (hS : 0 < S)
    (hd : log (Fintype.card ι:ℝ) ≤ S) (hc : (meter ρ U).mass ρ (upper U) ≤ 1/S) :
    slack ρ ≤ ((meter ρ U).law ρ).E score + log (2*(L+1)) + 6 := by
  have h₁ : (p ρ).E (bonus ρ) = (p ρ).E (fun z => log (ratio ρ z)) := by
    rw [mean_ratio ρ (dimension_first ρ)]
    unfold bonus
    rw [Law.E_sub,Law.E_add,Law.E_const,Law.E_log]
    ring
  have h₂ := pricing ρ hL hs
  rw [h₁] at h₂
  let q := (meter ρ U).law ρ
  have h₃ : (p ρ).E (fun z => log (ratio ρ z)) ≤
      q.E (fun l => score l + 1 + 2*S*(if l = upper U then 1 else 0)) := by
    unfold q meter
    rw [Compression.test_law,Law.E_push]
    refine Law.E_mono (p ρ) fun z hz => clip_strict (U := U) (c := 2*S) (x := log (ratio ρ z)) ?_
    simpa using cost ρ (d := 1) (U := S) (dimension_first ρ) (by simpa using hd) z hz
  have he : q.E (fun l => if l = upper U then 1 else 0) ≤ 1/S := by
    simp only [Law.E,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
    exact hc
  rw [Law.E_add,Law.E_add,Law.E_const,Law.E_mul_left] at h₃
  have h₄ := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 2*S)
  rw [mul_one_div,mul_div_cancel_right₀ _ hS.ne'] at h₄
  change slack ρ ≤ q.E score + _ + _
  linarith only [h₂,h₃,h₄]

variable {X : Type} [Fintype X] {μ : Law X}

lemma top_reference (a : Signal μ ι) (b : Signal μ κ) {U M : ℝ}
    (hi : a.ensemble.Isotropic 2) (hm : 0 < M) (hu : log (2*M)+1 ≤ U/8) :
    ((meter (a.prod b).ensemble.state U).F (upper U) *
      (a.independent b).ensemble.state.A).trace ≤ 1/M := by
  let R := (a.prod b).ensemble.state
  let J := (meter R U).F (upper U)
  rw [← TangentStates.independent]
  refine μ.E_le_of_forall_le fun z hz => ?_
  have hc : Contractive J := (meter R U).contractive _
  rw [← a.ensemble.mean_test]
  refine (hi _ (hc.fixRight (b.unit z hz)).1).trans ?_
  rw [fixRight_trace]
  have hd := dimension_first R
  have hdx : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr hd
  have h₀ : exp (-score (upper U)) ≤ 1/(2*M) := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      ((exp_log (by positivity : 0 < 2*M)).symm.le.trans
        (exp_le_exp.mpr (by linarith only [hu,upper_score (U := U)])))
  have h₁ := (trace_budget R hd (upper U) (b.v z) (b.unit z hz)).trans
    (mul_le_mul_of_nonneg_left h₀ hdx.le)
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by norm_num : (0:ℝ) ≤ 2))
    hdx.le).trans_eq ?_
  field_simp

end LogRank.TangentArity
end

-- LogRank.TangentArity.Price
noncomputable section
namespace LogRank.TangentArity
open Entropy PowersEntropy PowersBlocks SongZhang SongZhang.Gram Matrix Finset Real CubePower
open PowersBlocks.Second
open scoped Classical Matrix

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
  (a : Signal μ ι) (b : Signal μ κ)

omit [DecidableEq ι] [DecidableEq κ] in
theorem second_marginal : (a.prod b).ensemble.state.marginal = b.ensemble.state := by
  apply State.ext
  ext i j
  change (∑ k, (a.prod b).ensemble.state.A (k,i) (k,j)) = _
  simp only [TangentStates.signal_entry,← Law.E_sum]
  refine μ.E_congr fun x hx => ?_
  change ∑ k, a.v x k*b.v x i * (a.v x k*b.v x j) = b.v x i*b.v x j
  calc
    _ = (a.v x ⬝ᵥ a.v x) * (b.v x i*b.v x j) := by
      rw [dotProduct,Finset.sum_mul]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [a.unit x hx,one_mul]

lemma slack_eq : slack (a.prod b).ensemble.state =
    log (Fintype.card ι : ℝ) - a.H + a.II b := by
  rw [slack,second_marginal,Signal.II]
  unfold Signal.H
  ring

lemma iso_entropy (hi : a.ensemble.Isotropic 2) :
    log (Fintype.card ι : ℝ) - a.H ≤ 1 := by
  let R := a.ensemble.state
  have hd : 0 < (Fintype.card ι:ℝ) := Nat.cast_pos.mpr (dimension R)
  have h₀ (i : ι) : R.eigen i ≤ 2/Fintype.card ι := by
    have h := a.ensemble.iso_quad hi (R.U.col i)
    have hu : R.U.col i ⬝ᵥ R.U.col i = 1 := by
      rw [← gram_dot,R.U_left,Matrix.one_apply_eq]
    rw [R.quad_eigen,hu,mul_one] at h
    exact h
  have he : R.spectrum.E (fun i => log (R.spectrum i)) ≤ log 2 - log (Fintype.card ι:ℝ) := by
    rw [← log_div (by norm_num) hd.ne']
    exact R.spectrum.E_le_of_forall_le fun i h => log_le_log h (h₀ i)
  change log (Fintype.card ι:ℝ) - R.H ≤ 1
  rw [State.H_spectrum,Law.H]
  linarith only [he,TangentStates.two_log.2]

def bandWidth (D S : ℝ) := 8*(2 + 2* TangentStates.exponent D * log S)
def meanLimit (D S : ℝ) := 11 + 20*TangentStates.exponent D * log S

variable {a} {D S k : ℝ} {m : ℕ}

theorem Scope.price (h : Scope a D k S) (hm : (m:ℝ)+1 ≤ S) (hi : a.ensemble.Isotropic 2) :
    let R := (a.prod (a.copies m)).ensemble.state
    a.II (a.copies m) ≤ ((meter R (bandWidth D S)).law R).E score +
        log (2*(meanLimit D S+1)) + 6 := by
  intro R
  have hs := h.scale
  have he := exponent_ge h.dimension
  have hs' : 0 < S := by linarith
  have hl : 0 < meanLimit D S := by
    unfold meanLimit
    have hv := log_scale hs
    positivity
  have ha : slack R + 10 ≤ meanLimit D S := by
    unfold R meanLimit
    rw [slack_eq]
    linarith only [iso_entropy a hi,h.information hm]
  have hh : a.II (a.copies m) ≤ slack R := by
    unfold R
    rw [slack_eq]
    linarith only [a.H_le]
  refine hh.trans (clipped_slack R hl ha hs' h.logdim ?_)
  refine le_trans (h.rarity hm _ ((meter R (bandWidth D S)).contractive (upper _))
    (top_reference a _ hi (by unfold bulk; positivity) ?_)) (bulk_cut hs h.dimension)
  rw [log_mul (by norm_num) (by unfold bulk; positivity),bulk,log_rpow hs',bandWidth]
  linarith only [TangentStates.two_log.2]

end LogRank.TangentArity
end

-- LogRank.TangentCoarse.Entropy
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize TangentArity
variable {t : Tools} {p : Plan t} {m n Q : ℕ} {a K σ : ℝ}
  {X U V P : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype P]
  {μ ν : Law X} {v : Signal μ V}

lemma stable_dilute (q : Slack K σ) (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hv : v.ensemble.Isotropic 2) (hc : Scalar μ K (a-8*σ) v.v)
    (hν : Shift μ ν (K^(a-9*σ))) : Dilute ν v.v (K^(-(σ/10^5))) := by
  rw [show a-9*σ = a-8*σ-σ by ring] at hν
  have hn := q.stable (by linarith only [ha,q.le]) (by linarith only [ha',q.pos])
    (signal_bdd v) hc hν
  have hB := (second_psd ν v.v).isHermitian.sub (second_psd μ v.v).isHermitian
  have ht (T : Mat V) (hT : Small T) :
      (Tᵀ*T*(second ν v.v - second μ v.v)).trace ≤ tiny K σ ^ 50 := by
    have hl := Op.of_small hT
    have h := (dual _ (hl.transpose.on_right hl).small).trans hn
    rw [ip_flip,transpose_mul,transpose_transpose,trace_mul_comm] at h
    exact (le_abs_self _).trans h
  obtain ⟨Δ,hΔ,hd,hh⟩ := positive_part hB ht
  refine ⟨Δ,hΔ,?_,?_⟩
  · rw [← neg_div]
    exact hd.trans (pow_le_of_le_one q.lpos.le q.lone (by decide))
  intro x
  have h := hh x
  rw [quad_sub] at h
  rw [quad_plus,quad_smul,quad_one,div_mul_eq_mul_div]
  have hi : quad (second μ v.v) x ≤ 2 * (x ⬝ᵥ x) / Fintype.card V :=
    v.ensemble.iso_quad hv x
  linarith only [hi,h]

lemma stable_entropy (q : Slack K σ) (ha : 0.09 ≤ a) (ha' : a ≤ 0.20)
    (hc : Scalar μ K (a-8*σ) (v.copies n).v)
    (hν : Shift μ ν (K^(a-9*σ))) :
    (v.copies n).H - ((restrictSignal v hν.change.ac).copies n).H ≤
      1 + tiny K σ * ((n:ℝ)*log (Fintype.card V:ℝ)) := by
  have hν' : Shift μ ν (K^(a-8*σ-σ)) := by
    rwa [show a-8*σ-σ = a-9*σ by ring]
  have hn := q.stable (by linarith only [ha,q.le]) (by linarith only [ha',q.pos])
    (signal_bdd (v.copies n)) hc hν'
  rw [ScaleNuclear.sub_comm] at hn
  have he : nuclear ((v.copies n).ensemble.state.A -
      ((restrictSignal v hν.change.ac).copies n).ensemble.state.A) ≤ tiny K σ :=
    hn.trans (pow_le_of_le_one q.lpos.le q.lone (by decide))
  have hh := TangentShift.entropy_abs he
  rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow] at hh
  exact (le_abs_self _).trans hh

lemma copies_ge (hm : 1 ≤ m) : 1 ≤ copiesAt m := by
  have h : (1:ℝ) ≤ copiesAt m :=
    (one_le_rpow (by exact_mod_cast hm : 1 ≤ (m:ℝ)) (by norm_num)).trans (Nat.le_ceil _)
  exact_mod_cast h

lemma copies_log (hm : 1 ≤ m) :
    log (copiesAt m:ℝ) ≤ 1 + 1.02*log (m:ℝ) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ := zero_lt_one.trans_le hm'
  have hn₀ := zero_lt_one.trans_le (one_le_rpow hm' (by norm_num : (0:ℝ) ≤ 1.02))
  have hn : (copiesAt m:ℝ) ≤ 2*(m:ℝ)^(1.02:ℝ) := by
    unfold copiesAt
    linarith only [Nat.ceil_lt_add_one hn₀.le,one_le_rpow hm' (by norm_num : (0:ℝ) ≤ 1.02)]
  have hh := log_le_log (by exact_mod_cast copies_ge hm : 0 < (copiesAt m:ℝ)) hn
  rw [log_mul (by norm_num) hn₀.ne',log_rpow hm₀] at hh
  linarith only [hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma Plan.copies_le {m : ℕ} (p : Plan t) (hm : 1 ≤ m) : copiesAt m ≤ p.Q m := by
  have hn : (1:ℝ) ≤ copiesAt m := by exact_mod_cast copies_ge hm
  have hh := (rpow_le_rpow_of_exponent_le hn (one_le_pow₀ p.ratio_one (n := t.B))).trans (Nat.le_ceil _)
  rw [rpow_one] at hh
  unfold Q
  have hl := Nat.cast_le.mp hh
  omega

namespace Plan

structure TerminalChecks (p : Plan t) : Prop where
  slack : Slack p.K p.σ
  log_lower : 1000 ≤ log (p.m₀:ℝ)
  mark_loss : tiny p.K p.σ * (p.D*log p.K) ≤ 1
  width_loss : 10*p.D*log p.K ≤ (p.m₀:ℝ)^(0.02:ℝ)

lemma TerminalChecks.extra (q : p.TerminalChecks) (hm : p.m₀ ≤ m)
    (hd : (Fintype.card P:ℝ) ≤ p.K^(5*p.D)) (hp : 0 < Fintype.card P) :
    2*m*log (Fintype.card P:ℝ)/(copiesAt m:ℝ) ≤ 1 := by
  have hm₁ := p.hm.trans hm
  have hn : 0 < (copiesAt m:ℝ) := by exact_mod_cast (copies_ge hm₁)
  have hm₀ : 0 < (m:ℝ) := by exact_mod_cast hm₁
  have hl := log_le_log (Nat.cast_pos.mpr hp) hd
  rw [log_rpow p.k0] at hl
  have hw := q.width_loss.trans
    (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hm) (by norm_num))
  rw [div_le_one hn]
  calc
    _ ≤ (m:ℝ)*(m:ℝ)^(0.02:ℝ) :=
      by linarith only [mul_le_mul_of_nonneg_left hl hm₀.le,mul_le_mul_of_nonneg_left hw hm₀.le]
    _ = (m:ℝ)^(1.02:ℝ) := by
      rw [show (1.02:ℝ) = 1+0.02 by norm_num,rpow_add hm₀,rpow_one]
    _ ≤ _ := Nat.le_ceil _

set_option maxHeartbeats 500000 in
lemma TerminalChecks.entropy (q : p.TerminalChecks) (hm : p.m₀ ≤ m)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hv : Ready v p.K p.D p.σ a (p.Q m))
    (hg : LowGap v m) (hν : Shift μ ν (p.K^(a-9*p.σ)))
    (hd : (Fintype.card P:ℝ) ≤ p.K^(5*p.D)) (hp : 0 < Fintype.card P) :
    log (Fintype.card V:ℝ) - ((restrictSignal v hν.change.ac).copies (copiesAt m)).H/copiesAt m +
      2*m*log (Fintype.card P:ℝ)/copiesAt m ≤ 1.34*log (m:ℝ) := by
  have hm₁ := p.hm.trans hm
  have hn := copies_ge hm₁
  have hn₁ : (1:ℝ) ≤ copiesAt m := by exact_mod_cast hn
  have he := stable_entropy q.slack ha ha'
    (v := v) (hv.powers _ hn (p.copies_le hm₁)) hν
  have hV := (rpow_pos_of_pos p.k0 _).trans_le hv.lower
  have hl := log_le_log hV hv.dim
  rw [log_rpow p.k0] at hl
  have hle := (mul_le_mul_of_nonneg_left hl q.slack.lpos.le).trans q.mark_loss
  have hr :
      (v.copies (copiesAt m)).H/copiesAt m -
        ((restrictSignal v hν.change.ac).copies (copiesAt m)).H/copiesAt m ≤ 2 := by
    rw [← sub_div,div_le_iff₀ (zero_lt_one.trans_le hn₁)]
    linarith only [he,hn₁,mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (copiesAt m))]
  have hm' := q.log_lower.trans
    (log_le_log (zero_lt_one.trans_le p.m1) (Nat.cast_le.mpr hm))
  unfold LowGap at hg
  linarith only [TangentArity.iso_entropy v hv.iso,hg,copies_log hm₁,hm',hr,q.extra hm hd hp]

end Plan
end LogRank.TangentCoarse
end

-- LogRank.TangentQuantum.Three
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {K e : ℝ}

def dev (μ : Law X) (f : X → ℝ) (x : X) : ℝ := |f x - μ.E f|

lemma dev_small (hk : 2 ≤ K) (he : 0 < e) (hs : 25000/e ≤ log K)
    {f : X → ℝ} (ht : Tails μ K e f) (hb : ∀ x, 0 < μ x → |f x| ≤ 4) :
    μ.E (dev μ f) ≤ 2 / K^(e/4) := by
  have ht' := ht.stable_abs hb hk he le_rfl
    ((div_le_div_of_nonneg_right (by norm_num : (192:ℝ) ≤ 25000) he.le).trans hs)
    (shift_zero μ (by rw [sub_self, Real.rpow_zero]; norm_num))
  refine ht'.trans ?_
  rw [div_eq_mul_inv 2, ← Real.rpow_neg (by linarith : 0 ≤ K)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)) (by norm_num)

lemma three_tails (hk : 2 ≤ K) (he : 0 < e) (hs : 25000/e ≤ log K)
    {f g a b : X → ℝ} {c : ℝ}
    (hg : Tails μ K e g) (ha : Tails μ K e a) (hb : Tails μ K e b)
    (hg' : ∀ x, 0 < μ x → |g x| ≤ 4)
    (ha' : ∀ x, 0 < μ x → |a x| ≤ 4)
    (hb' : ∀ x, 0 < μ x → |b x| ≤ 4)
    (hc : ∀ x, 0 < μ x → |f x - c| ≤ 4*(dev μ g x + dev μ a x + dev μ b x)) :
    Tails μ K (e/4) f := by
  let k := K^(e/4)
  have hk0 : 0 < K := by linarith
  have hk1 : 5000 ≤ k := by
    unfold k
    rw [Real.rpow_def_of_pos hk0]
    exact le_trans (by linarith [(div_le_iff₀ he).mp hs]) (Real.add_one_le_exp _)
  have hk2 : 0 < k := by linarith
  have hk4 : K^e = k^4 := by
    unfold k
    rw [← Real.rpow_mul_natCast hk0.le]
    congr 1
    push_cast
    ring
  have hm : |μ.E f - c| ≤ 24 / k := by
    rw [← μ.E_const c, ← Law.E_sub]
    refine ((μ.abs_E_le _).trans (μ.E_mono hc)).trans ?_
    rw [Law.E_mul_left, Law.E_add, Law.E_add]
    have h₁ := dev_small hk he hs hg hg'
    have h₂ := dev_small hk he hs ha ha'
    have h₃ := dev_small hk he hs hb hb'
    unfold k
    rw [div_eq_mul_inv 2] at h₁ h₂ h₃
    rw [div_eq_mul_inv 24]
    linarith only [h₁,h₂,h₃]
  intro t ht
  change _ ≤ 2 * exp (-k*t^2)
  rcases le_total (k * t^2) (1/2) with hsmall | hbig
  · refine (μ.prob_le_one _).trans ?_
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, one_le_div (exp_pos _),
      ← le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    refine hsmall.trans ?_
    convert one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2) using 1
    norm_num
  have hh : |μ.E f - c| ≤ t/2 := by
    refine hm.trans ((div_le_iff₀ hk2).mpr ?_)
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_left hbig hk2.le, hk1]
  let A := fun (u : X → ℝ) (x : X) => t/24 < dev μ u x
  have hu : μ.prob (fun x => t < |f x - μ.E f|) ≤
      μ.prob (fun x => A g x ∨ A a x ∨ A b x) := by
    apply prob_mono_on
    intro x hx hx'
    by_contra! h
    unfold A at h
    push Not at h
    have h' := abs_sub_le (f x) c (μ.E f)
    rw [abs_sub_comm c] at h'
    linarith only [h.1,h.2.1,h.2.2,hx',hh,h',hc x hx]
  refine hu.trans ((prob_union _ _ _).trans
    ((add_le_add (hg _ (by positivity : 0 < t/24)) ((prob_union _ _ _).trans
      (add_le_add (ha _ (by positivity : 0 < t/24)) (hb _ (by positivity : 0 < t/24))))).trans ?_))
  rw [hk4]
  have heq : 3 * exp (-(k^4) * (t/24)^2) ≤ exp (-k*t^2) := by
    refine le_trans (mul_le_mul_of_nonneg_right
      (show (3:ℝ) ≤ exp 2 from by linarith only [Real.add_one_le_exp 2])
      (exp_pos _).le) ?_
    rw [← exp_add, Real.exp_le_exp]
    have hh' : 3000 * k ≤ k^4 := by
      rw [show 4 = 3 + 1 from rfl, pow_succ]
      exact mul_le_mul_of_nonneg_right
        (by nlinarith only [hk1, pow_le_pow_left₀ (by norm_num) hk1 3]) hk2.le
    nlinarith only [mul_le_mul_of_nonneg_right hh' (sq_nonneg t), hbig]
  linarith only [heq]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Filler
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def First (μ : Law X) (K e : ℝ) (f : X → Y → ℝ) : Prop :=
  ∀ y, vnorm y ≤ 1 → Tails μ K e (fun x => f x ⬝ᵥ y)

def firstUnit (Y : Type) : Option Y → ℝ
  | none => 1
  | some _ => 0

def radius (n : ℝ) : ℝ := √(1 - n/4)

def filled (y : Y → ℝ) : Option Y → ℝ :=
  (1/2:ℝ) • (push some *ᵥ y) + radius (y ⬝ᵥ y) • firstUnit Y

lemma firstUnit_norm (Y : Type) [Fintype Y] : vnorm (firstUnit Y) = 1 := by
  simp [firstUnit, vnorm, dotProduct, Fintype.sum_option]

lemma radius_sq {n : ℝ} (hn : n ≤ 1) : radius n ^ 2 = 1 - n/4 :=
  Real.sq_sqrt (by linarith)

lemma radius_lower {n : ℝ} (hn : n ≤ 1) : 1/2 ≤ radius n :=
  (Real.le_sqrt (by norm_num) (by linarith)).mpr (by nlinarith)

lemma radius_upper {n : ℝ} (hn : 0 ≤ n) : radius n ≤ 1 :=
  Real.sqrt_le_iff.mpr ⟨zero_le_one, by nlinarith⟩

lemma radius_close {n m : ℝ} (hn : n ≤ 1) (hm : m ≤ 1) :
    |radius n - radius m| ≤ |n-m| := by
  have ht : 1 ≤ radius n + radius m := by linarith [radius_lower hn,radius_lower hm]
  have h := le_mul_of_one_le_right (abs_nonneg (radius n - radius m)) ht
  rw [← abs_of_nonneg (by linarith : 0 ≤ radius n + radius m), ← abs_mul] at h
  rw [show (radius n - radius m) * (radius n + radius m) =
    radius n ^ 2 - radius m ^ 2 by ring, radius_sq hn, radius_sq hm,
    show 1 - n / 4 - (1 - m / 4) = -(n-m)/4 by ring,
    abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<4)] at h
  linarith [abs_nonneg (n-m)]

lemma filled_some (y : Y → ℝ) (i : Y) : filled y (some i) = y i / 2 := by
  simp [filled,firstUnit,push,mulVec,dotProduct]
  ring

lemma filled_none (y : Y → ℝ) : filled y none = radius (y ⬝ᵥ y) := by
  simp [filled,firstUnit,push,mulVec,dotProduct]

lemma filled_dot {y : Y → ℝ} (hy : vnorm y ≤ 1) : filled y ⬝ᵥ filled y = 1 := by
  have hh := (vnorm_iff zero_le_one).mp hy
  rw [one_pow] at hh
  rw [dot_sq, Fintype.sum_option, filled_none, radius_sq hh]
  simp only [filled_some, div_pow, ← Finset.sum_div, ← dot_sq]
  ring

def complete {f : X → Y → ℝ} (h : Bdd μ f 1) : Signal μ (Option Y) :=
  ⟨fun x => filled (f x), fun _ hx => filled_dot (h _ hx)⟩

lemma complete_decode {f : X → Y → ℝ} (h : Bdd μ f 1) (x : X) :
    (push some)ᵀ *ᵥ (complete h).v x = (1/2 : ℝ) • f x := by
  ext y
  simp only [push_tr_apply, complete, filled_some, Pi.smul_apply, smul_eq_mul]
  ring

lemma filled_quad {F : Mat (Option Y)} (hf : Fᵀ = F) (y : Y → ℝ) :
    PowersEntropy.quad F (filled y) =
      PowersEntropy.quad ((push some)ᵀ * F * push some) y / 4 +
        radius (y ⬝ᵥ y) * (y ⬝ᵥ ((push some)ᵀ *ᵥ (F *ᵥ firstUnit Y))) +
        radius (y ⬝ᵥ y)^2 * PowersEntropy.quad F (firstUnit Y) := by
  let p := push some *ᵥ y
  let q := firstUnit Y
  have he : q ⬝ᵥ F *ᵥ p = p ⬝ᵥ F *ᵥ q := by
    rw [mv_dot F p q,hf,dotProduct_comm]
  rw [quad_compress, filled]
  simp only [PowersEntropy.quad, mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [he, mv_dot (push some)ᵀ y (F *ᵥ q), transpose_transpose]
  ring

lemma filled_estimate {q p a b n m c : ℝ} (hn : n ≤ 1) (hm : m ≤ 1) (hm' : 0 ≤ m)
    (ha : |a| ≤ 1) (hc : |c| ≤ 1) :
    |q/4 + radius n * a + radius n^2 * c -
      (p/4 + radius m * b + radius m^2 * c)| ≤
      4 * (|q-p| + |a-b| + |n-m|) := by
  rw [radius_sq hn, radius_sq hm]
  have h₁ : |(radius n-radius m) * a| ≤ |n-m| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ha).trans (radius_close hn hm)
  have h₂ : |radius m * (a-b)| ≤ |a-b| := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ radius m from Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (abs_nonneg _) (radius_upper hm')
  have h₃ : |(n-m) * c| ≤ |n-m| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hc
  rw [abs_le] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁,h₂,h₃, le_abs_self (q-p), neg_le_abs (q-p),
    abs_nonneg (q-p), abs_nonneg (a-b), abs_nonneg (n-m)]

lemma complete_scalar [DecidableEq Y] {f : X → Y → ℝ} {K e : ℝ}
    (hk : 2 ≤ K) (he : 0 < e) (hs : 25000/e ≤ log K) (h : Bdd μ f 1)
    (h₁ : Scalar μ K e f) (h₂ : First μ K e f)
    {F : Mat (Option Y)} (hf : Contractive F) :
    Tails μ K (e/4) (fun x => PowersEntropy.quad F ((complete h).v x)) := by
  let B := push (some : Y → Option Y)
  let y := Bᵀ *ᵥ (F *ᵥ firstUnit Y)
  let q := fun x => PowersEntropy.quad (Bᵀ * F * B) (f x)
  let a := fun x => f x ⬝ᵥ y
  let n := fun x => f x ⬝ᵥ f x
  let c := PowersEntropy.quad F (firstUnit Y)
  have hB : Op B 1 := Op.push (Option.some_injective Y)
  have hF := Op.of_small (effect_norm hf)
  have hc : |c| ≤ 1 := by
    simpa only [c, ← vnorm_sq, firstUnit_norm, one_pow] using contract_quad hF.small (firstUnit Y)
  have hy : vnorm y ≤ 1 := by
    simpa only [firstUnit_norm,mul_one,y,mulVec_mulVec] using
      (hB.transpose.on_left hF).apply (firstUnit Y)
  have hQ := (hB.transpose.on_left hF).on_right hB
  have hn : ∀ x, 0 < μ x → n x ≤ 1 :=
    fun x hx => (vnorm_iff zero_le_one).mp (h x hx) |>.trans_eq (one_pow _)
  have hm : μ.E n ≤ 1 := μ.E_le_of_forall_le hn
  have ha : ∀ x, 0 < μ x → |a x| ≤ 1 :=
    fun x hx => (dot_bound _ _).trans ((mul_le_of_le_one_right (vnorm_nn _) hy).trans (h _ hx))
  have ht : Tails μ K e n := by
    simpa only [quad_one,n] using h₁ _ (Op.one Y).small
  let c' := μ.E q/4 + radius (μ.E n) * μ.E a + radius (μ.E n)^2 * c
  refine three_tails hk he hs (c := c') (h₁ _ hQ.small) (h₂ _ hy) ht ?_ ?_ ?_ ?_
  · exact fun x hx => (contract_quad hQ.small _).trans ((hn x hx).trans (by norm_num))
  · exact fun x hx => (ha x hx).trans (by norm_num)
  · intro x hx
    rw [abs_of_nonneg (dot_nn _)]
    exact (hn x hx).trans (by norm_num)
  · intro x hx
    change |PowersEntropy.quad F (filled (f x)) - _| ≤ _
    rw [filled_quad (symm_of_psd hf.1)]
    exact filled_estimate (hn x hx) hm (μ.E_nonneg fun _ => dot_nn _) (ha x hx) hc

lemma complete_cap [DecidableEq Y] {f : X → Y → ℝ} {K e : ℝ}
    (hk : 2 ≤ K) (he : 0 < e) (hs : 25000/e ≤ log K) (h : Bdd μ f 1)
    (h₁ : Scalar μ K e f) (h₂ : First μ K e f) :
    (complete h).ensemble.Cap 2 1 (K^(e/4)) := by
  intro F hf t ht
  have hh := complete_scalar hk he hs h h₁ h₂ hf t ht
  rw [neg_one_mul]
  refine le_trans (prob_mono_on ?_) hh
  intro x _ hx
  exact (lt_sub_iff_add_lt'.mpr hx).trans_le (le_abs_self _)

end LogRank.TangentQuantum
end

-- LogRank.TangentStates.Effect
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {t : ℝ}

def coord (R Z : State ι) (A : Mat ι) := R.Uᵀ * A * Z.U

lemma trace_mix (R Z : State ι) (A B : Mat ι) :
    (A * Bᵀ * R.A).trace = ∑ i, ∑ j, R.eigen i * coord R Z A i j * coord R Z B i j := by
  let e := frame R.psd.isHermitian
  have h : e.op R.eigen = R.A := R.spectral
  rw [← h,e.trace_op]
  apply sum_congr rfl
  intro i _
  change R.eigen i * quad (A * Bᵀ) (R.U.col i) = _
  have hm : R.Uᵀ * (A*Bᵀ) * R.U = coord R Z A * (coord R Z B)ᵀ := by
    unfold coord
    rw [transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc (R.Uᵀ*A),
      ← Matrix.mul_assoc Z.U,Z.U_right,one_mul]
    simp only [Matrix.mul_assoc]
  rw [← gram_entry,hm,Matrix.mul_apply,mul_sum]
  exact sum_congr rfl fun j _ => by rw [transpose_apply,mul_assoc]

lemma mixed_linear (R Z : State ι) (J : Mat ι) :
    (J * R.A).trace = ∑ i, ∑ j, R.eigen i * coord R Z J i j * overlap R Z i j := by
  simpa only [transpose_one,coord,Matrix.mul_one,overlap] using trace_mix R Z J 1

lemma mixed_square (R Z : State ι) (J : Mat ι) :
    (J * Jᵀ * R.A).trace = ∑ i, ∑ j, R.eigen i * (coord R Z J i j)^2 := by
  rw [trace_mix R Z J J]
  simp only [sq,mul_assoc]

lemma mixed_flip (R Z : State ι) (J : Mat ι) :
    (Jᵀ * J * Z.A).trace = ∑ i, ∑ j, Z.eigen j * (coord R Z J i j)^2 := by
  have he : coord Z R Jᵀ = (coord R Z J)ᵀ := by
    rw [coord,coord,transpose_mul,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  have h := mixed_square Z R Jᵀ
  rw [transpose_transpose,he,sum_comm] at h
  exact h

lemma mix_term {u v L ε : ℝ} (x y : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hl : 0 ≤ L) (he : 0 < ε) :
    2 * (u*x*y) ≤ u*x^2 + (if L*v < u then u*y^2 else 0) +
      ε*(u*y^2) + L/ε*(v*x^2) := by
  split
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    nlinarith only [mul_nonneg hu (sq_nonneg (x-y))]
  · next h =>
    apply le_of_mul_le_mul_left _ he
    rw [mul_add,← mul_assoc ε (L/ε),mul_div_cancel₀ _ he.ne']
    nlinarith only [mul_nonneg hu (sq_nonneg (x-ε*y)),
      mul_le_mul_of_nonneg_right (not_lt.mp h) (sq_nonneg x),
      mul_nonneg he.le (mul_nonneg hu (sq_nonneg x))]

theorem effect_tail (R Z : State ι) {J : Mat ι} (h : Contractive J)
    {L ε : ℝ} (hl : 0 ≤ L) (he : 0 < ε) :
    (J * R.A).trace ≤ tail R Z L + ε + L/ε * (J * Z.A).trace := by
  have hh : 2 * (J * R.A).trace ≤ (J * Jᵀ * R.A).trace + tail R Z L +
      ε * (spectralLaw R Z).E (fun _ => 1) + L/ε * (Jᵀ * J * Z.A).trace := by
    rw [mixed_linear R Z,mixed_square R Z,mixed_flip R Z,tail,Law.E,Fintype.sum_prod_type]
    simp only [mul_one,spectral_mass,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mix_term _ _ (R.eigen_nonneg i) (Z.eigen_nonneg j) hl he
  rw [Law.E_const,mul_one,symm_of_psd h.1] at hh
  have hr := (effect_sq h).pair R.psd
  have hz := (effect_sq h).pair Z.psd
  rw [symm_of_psd h.1] at hr hz
  linarith only [hh,hr,mul_le_mul_of_nonneg_left hz (div_nonneg hl he.le)]

end LogRank.TangentStates
end

-- LogRank.TangentStates.Log
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {t : ℝ}

lemma score_entry (R Z : State ι) (i j : ι) :
    (Z.Uᵀ * ((R.logM-Z.logM) * root R.psd) * R.U) j i =
    DPI.overlap R Z j i * score R Z (i,j) * √(R.eigen i) := by
  have ha : R.logM * R.U = R.U * diagonal (fun k => log (R.eigen k)) :=
    (frame R.psd.isHermitian).op_act _
  have hb : Z.Uᵀ * Z.logM = diagonal (fun k => log (Z.eigen k)) * Z.Uᵀ :=
    (frame Z.psd.isHermitian).act_op _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,root_act,← Matrix.mul_assoc _ R.U,Matrix.sub_mul,
    ha,← Matrix.mul_assoc Z.Uᵀ _ (diagonal _),Matrix.mul_sub,
    ← Matrix.mul_assoc Z.Uᵀ R.U,← Matrix.mul_assoc Z.Uᵀ Z.logM,hb,Matrix.mul_assoc (diagonal _) Z.Uᵀ,
    Matrix.mul_diagonal,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [DPI.overlap,score]
  ring

theorem score_square (R Z : State ι) :
    (spectralLaw R Z).E (fun p => score R Z p ^ 2) =
      hs2 ((R.logM-Z.logM) * root R.psd) := by
  let B := (R.logM-Z.logM) * root R.psd
  have he : hs2 (Z.Uᵀ * B * R.U) = hs2 B := by
    rw [hs2_right R.U_right,hs2_left (by rw [transpose_transpose,Z.U_right])]
  rw [← he,Law.E,Fintype.sum_prod_type,hs2,sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [show (Z.Uᵀ * B * R.U) j i = _ from score_entry R Z i j,
    mul_pow,mul_pow,sq_sqrt (R.eigen_nonneg i)]
  simp only [spectralLaw,DPI.weight]
  ring

lemma rel_le (R Z : State ι) : R.rel Z ≤ √(hs2 ((R.logM-Z.logM) * root R.psd)) := by
  rw [← score_square,← score_mean]
  exact le_sqrt_of_sq_le (Law.sq_E_le _ _)

end LogRank.TangentStates
end

-- LogRank.TangentStates.Second
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

lemma square_exp {u : ℝ} (hu : 0 ≤ u) : u^2 ≤ 4 * exp u := by
  have hh := Real.add_one_le_exp (u/2)
  have he : exp u = (exp (u/2))^2 := by rw [sq,← exp_add]; congr 1; ring
  rw [he]
  nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ u/2) (by linarith : u/2 ≤ exp (u/2)) 2]

lemma square_point {A b : ℝ} (ha : 1 ≤ A) (hb : 1 ≤ b) (y : ℝ) :
    (y/A)^2 ≤ 8*(log b)^2 + 8/b^2 * exp (y/A) + 4*exp (-y) := by
  have ha' : 0 < A := by linarith
  have hb' : 0 < b := by linarith
  rcases le_total y 0 with hn|hn
  · have hh : -(y/A) ≤ -y := by rw [← neg_div]; exact div_le_self (by linarith) ha
    have ht := pow_le_pow_left₀ (neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg hn ha'.le)) hh 2
    rw [neg_sq] at ht
    exact (ht.trans (square_exp (neg_nonneg.mpr hn))).trans (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
  rcases le_total (y/A) (2*log b) with hx|hx
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    nlinarith only [pow_le_pow_left₀ (by positivity) hx 2,sq_nonneg (log b)]
  have hh := square_exp (sub_nonneg.mpr hx)
  rw [exp_sub,two_mul,exp_add,exp_log hb',← sq] at hh
  rw [div_mul_eq_mul_div,mul_div_assoc]
  nlinarith only [hh,sq_nonneg (y/A - 4 * log b)]

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ} {D k : ℝ} {m : ℕ}

theorem Input.second (h : Input a b D k m) :
    (spectralLaw (a.prod b).ensemble.state (a.independent b).ensemble.state).E
      (fun p => score (a.prod b).ensemble.state (a.independent b).ensemble.state p ^ 2) ≤
      (10 * exponent D * log (2*(m:ℝ)))^2 := by
  let Y := score (a.prod b).ensemble.state (a.independent b).ensemble.state
  let P := (spectralLaw (a.prod b).ensemble.state (a.independent b).ensemble.state)
  let B := 2*(m:ℝ)
  have hb : 1 ≤ B := by unfold B; linarith [show (1:ℝ) ≤ m from Nat.one_le_cast.mpr h.copies]
  have hb' := zero_lt_one.trans_le hb
  have ha : 1 ≤ exponent D := by linarith [exponent_big h.dim]
  have hh := P.E_mono (f := fun p => (Y p/exponent D)^2)
    (fun p _ => square_point ha hb (Y p))
  simp only [div_pow,div_eq_inv_mul _ (exponent D ^ 2),Law.E_add,Law.E_const,Law.E_mul_left] at hh
  have h₁ : 8 / B^2 * P.E (fun p => exp (Y p / exponent D)) ≤ 16 := by
    apply (mul_le_mul_of_nonneg_left h.fractional (by positivity : 0 ≤ 8/B^2)).trans
    change 8/B^2 * (2*B^2) ≤ 16
    field_simp
    norm_num
  have h₂ : P.E (fun p => exp (-Y p)) ≤ 1 := score_reverse (a.ac b)
  have h₃ : 1/2 ≤ log B := deg_log h.copies
  have ht : (exponent D ^ 2)⁻¹ * P.E (fun p => Y p ^ 2) ≤ 100*(log B)^2 := by
    nlinarith only [hh,h₁,h₂,h₃]
  rw [inv_mul_eq_div,div_le_iff₀ (by have := zero_lt_one.trans_le ha; positivity)] at ht
  exact ht.trans_eq (by unfold B; ring)

theorem Input.logarithmic (h : Input a b D k m) :
    let R := (a.prod b).ensemble.state
    let Z := (a.independent b).ensemble.state
    0 ≤ R.rel Z ∧ R.rel Z ≤ √(hs2 ((R.logM-Z.logM) * root R.psd)) ∧
      √(hs2 ((R.logM-Z.logM) * root R.psd)) ≤ 10 * exponent D * log (2*(m:ℝ)) := by
  intro R Z
  refine ⟨R.rel_nonneg Z (a.ac b),rel_le _ _,sqrt_le_iff.mpr ⟨?_,?_⟩⟩
  · exact mul_nonneg (mul_nonneg (by norm_num) (by linarith [exponent_big h.dim]))
      (by linarith [deg_log h.copies])
  · rw [← score_square]
    exact h.second

end LogRank.TangentStates
end

-- LogRank.TangentStates.Fractional
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι : Type} [Fintype ι] [DecidableEq ι] {R Z : State ι} {t : ℝ}

def spectralPow (R : State ι) (s : ℝ) : Mat ι :=
  (frame R.psd.isHermitian).op (fun i => R.eigen i ^ s)

lemma spectral_quad (R Z : State ι) (s : ℝ) (i : ι) :
    quad (spectralPow Z s) (R.U.col i) =
      ∑ j, (overlap R Z i j)^2 * Z.eigen j ^ s := by
  have hp : Z.Uᵀ * R.U = (R.Uᵀ * Z.U)ᵀ := by rw [transpose_mul,transpose_transpose]
  change quad (Z.U * diagonal (fun j => Z.eigen j ^ s) * Z.Uᵀ) (R.U.col i) = _
  rw [← gram_entry,Matrix.mul_assoc R.Uᵀ,Matrix.mul_assoc _ Z.Uᵀ,hp,
    ← Matrix.mul_assoc R.Uᵀ,← Matrix.mul_assoc R.Uᵀ,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply,overlap]
  ring

theorem fractional_trace (h : R.AC Z) {s : ℝ} (hs : 0 ≤ s) :
    (spectralPow R (1+s) * spectralPow Z (-s)).trace =
      (spectralLaw R Z).E (fun p => exp (score R Z p * s)) := by
  unfold spectralPow
  rw [trace_mul_comm,(frame R.psd.isHermitian).trace_op,Law.E,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  change _ * quad (spectralPow Z (-s)) (R.U.col i) = _
  rw [spectral_quad,mul_sum,rpow_add_of_nonneg (R.eigen_nonneg _) zero_le_one hs,rpow_one]
  refine sum_congr rfl fun j _ => ?_
  rw [show R.eigen i * R.eigen i ^ s * ((overlap R Z i j)^2 * Z.eigen j ^ (-s)) =
      spectralLaw R Z (i,j) * (R.eigen i ^ s * Z.eigen j ^ (-s)) by rw [spectral_mass]; ring]
  by_cases hp : spectralLaw R Z (i,j) = 0
  · simp [hp]
  obtain ⟨hx,hy⟩ := DPI.weight_pos h hp
  rw [rpow_def_of_pos hx,rpow_def_of_pos hy,← exp_add,score]
  congr 2
  ring

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ} {D k : ℝ} {m : ℕ}

theorem Input.trace_bound (h : Input a b D k m) :
    let s := (exponent D)⁻¹
    (spectralPow (a.prod b).ensemble.state (1+s) *
      spectralPow (a.independent b).ensemble.state (-s)).trace ≤ 2*(2*(m:ℝ))^2 := by
  intro s
  have hs : 0 ≤ s := inv_nonneg.mpr (by linarith [exponent_big h.dim])
  rw [fractional_trace (a.ac b) hs]
  simpa only [div_eq_mul_inv] using h.fractional

end LogRank.TangentStates
end

-- LogRank.TangentStates.Uniform
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

lemma scale_cost {u L : ℝ} (hu : 2 ≤ u) (hl : u^3 ≤ L) :
    L/(1/u) * (1/L^2) ≤ (1/2)/u := by
  have hp : 0 < u := by linarith
  have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
  rw [show L/(1/u) * (1/L^2) = u/L by field_simp]
  rw [div_le_div_iff₀ hl' hp]
  nlinarith only [hl,mul_le_mul_of_nonneg_right hu (sq_nonneg u)]

lemma scale_tail {u : ℝ} (hu : 2 ≤ u) :
    4 * exp (-100 * log u) ≤ (1/2) / u := by
  have hp : 0 < u := by linarith
  have he : exp (-100 * log u) ≤ 1/u^4 := by
    rw [one_div,← exp_log (by positivity : 0 < u^4),← exp_neg,exp_le_exp,log_pow]
    norm_num
    linarith [log_nonneg (by linarith : 1 ≤ u)]
  refine (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)).trans ?_
  have ht : (8:ℝ) ≤ u^3 :=
    (by norm_num : (8:ℝ) ≤ 2^3).trans (pow_le_pow_left₀ (by norm_num) hu _)
  field_simp
  linarith

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ} {D k : ℝ} {m : ℕ}

theorem Input.uniform (h : Input a b D k m) {u : ℝ} (hu : 2*(m:ℝ) ≤ u)
    {J : Mat (ι × κ)} (hj : Contractive J)
    (ht : (J * (a.independent b).ensemble.state.A).trace ≤ 1 / u^(4*exponent D)) :
    (J * (a.prod b).ensemble.state.A).trace ≤ 2 / u := by
  let R := (a.prod b).ensemble.state
  let Z := (a.independent b).ensemble.state
  let L := u^(2*exponent D)
  have hu' : 2 ≤ u := by linarith [show (1:ℝ) ≤ m from Nat.one_le_cast.mpr h.copies]
  have hp : 0 < u := by linarith
  have ha := exponent_big h.dim
  have hl : u^3 ≤ L := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hl' : 0 < L := lt_of_lt_of_le (by positivity) hl
  have hh : tail R Z L ≤ (1/2)/u := by
    have hm := h.copies
    have ht' : 2 * exponent D * log (2*(m:ℝ)) ≤ 2 * exponent D * log u :=
      mul_le_mul_of_nonneg_left (log_le_log (by positivity) hu) (by linarith)
    have hh := h.positive_tail ht'
    rw [score_tail (a.ac b),show -50 * (2 * exponent D * log u / exponent D) =
      -100 * log u by have hh : 0 < exponent D := by linarith
                      field_simp
                      ring] at hh
    rw [show L = exp (2 * exponent D * log u) by unfold L; rw [rpow_def_of_pos hp,mul_comm]]
    exact hh.trans (scale_tail hu')
  have hc : (J * Z.A).trace ≤ 1/L^2 := by
    unfold L
    rw [← Real.rpow_mul_natCast hp.le,Nat.cast_ofNat,show 2*exponent D*2=4*exponent D by ring]
    exact ht
  refine (effect_tail R Z hj hl'.le (by positivity : 0 < 1/u)).trans ?_
  have hg := (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ L/(1/u))).trans
    (scale_cost hu' hl)
  calc
    _ ≤ (1/2)/u + 1/u + (1/2)/u := add_le_add (add_le_add hh le_rfl) hg
    _ = _ := by ring

end LogRank.TangentStates
end

-- LogRank.TangentStates.Scalar
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}
 {a : Signal μ ι} {b : Signal μ κ} {D k : ℝ} {m : ℕ}

theorem Input.rare (h : Input a b D k m) {δ : ℝ} (hp : 0 < δ) (hd : δ ≤ 1)
    {J : Mat (ι × κ)} (hj : Contractive J)
    (ht : (J * (a.independent b).ensemble.state.A).trace ≤
      1 / (2*(m:ℝ)/δ)^(4*exponent D)) :
    (J * (a.prod b).ensemble.state.A).trace ≤ δ := by
  have hm : (1:ℝ) ≤ m := Nat.one_le_cast.mpr h.copies
  refine (h.uniform (le_div_self (by positivity) hp hd) hj ht).trans ?_
  rw [div_le_iff₀ (by positivity),mul_div_cancel₀ _ hp.ne']
  linarith

variable {K D₀ e : ℝ}

omit [DecidableEq κ] in
theorem Input.of_scalar (a : Signal μ ι) (b : Signal μ κ) (hk : 2 ≤ K)
    (hd : 1 ≤ D₀) (he : 0 < e) (he' : e ≤ 1) (hm : 1 ≤ m)
    (hl : exponent (D₀/e) ≤ e*log K)
    (hι : (Fintype.card ι : ℝ) ≤ K^D₀) (hκ : (Fintype.card κ : ℝ) ≤ K^(D₀*m))
    (hc : ScaleTransfer.Scalar μ K e a.v) :
    Input a b (D₀/e) (K^e) m := by
  have hp : 0 < K := by linarith
  have hd' : 1 ≤ D₀/e := (le_div_iff₀ he).mpr (by linarith)
  have h₁ : exponent (D₀/e) ≤ log (K^e) := by rw [log_rpow hp]; exact hl
  refine ⟨hd',?_,hm,h₁,?_,?_,?_⟩
  · exact (log_le_log_iff (by norm_num) (by positivity)).mp
      (two_log.2.trans ((by linarith [exponent_big hd'] : 1 ≤ exponent (D₀/e)).trans h₁))
  · rwa [← rpow_mul hp.le,mul_div_cancel₀ _ he.ne']
  · rwa [← rpow_mul hp.le,← mul_assoc,mul_div_cancel₀ _ he.ne']
  · intro F hf t ht
    have hh := hc F (effect_norm hf) t ht
    rw [neg_one_mul]
    refine le_trans ?_ hh
    exact μ.prob_mono fun x hx => lt_of_lt_of_le (by
      change μ.E (fun x => quad F (a.v x)) + t < quad F (a.v x) at hx
      exact lt_sub_iff_add_lt'.mpr hx) (le_abs_self _)

end LogRank.TangentStates
end

-- LogRank.TangentQuantum.Rare
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

omit [Fintype Z] in
lemma second_map (μ : Law X) (f : X → Y → ℝ) (A : Matrix Z Y ℝ) :
    second μ (fun x => A *ᵥ f x) = A * second μ f * Aᵀ := by
  simp only [second, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,
    projector, mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

omit [Fintype Y] in
lemma second_scale (μ : Law X) (f : X → Y → ℝ) (c : ℝ) :
    second μ (fun x => c • f x) = c^2 • second μ f := by
  ext i j
  simp only [second, projector, vecMulVec_apply, Pi.smul_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact sum_congr rfl fun x _ => by ring

lemma signal_second (s : Signal μ Y) : s.ensemble.state.A = second μ s.v := by rfl

def price (m : ℕ) (D δ : ℝ) := (2*(m:ℝ)/δ)^(4*TangentStates.exponent D)

lemma trace_compress (T : Matrix Y E ℝ) (A : Mat Y) (B : Mat E) :
    ((Tᵀ * A * T) * B).trace = (A * (T * B * Tᵀ)).trace := by
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm Tᵀ]
  simp only [Matrix.mul_assoc]

lemma decode_second [DecidableEq S] (s : Signal μ S) {f : X → Y → ℝ} (h : Bdd μ f 1) :
    let T := (push (some : Y → Option Y))ᵀ ⊗ₖ (1 : Mat S)
    T * ((complete h).independent s).ensemble.state.A * Tᵀ =
      (1/2 : ℝ)^2 • (second μ f ⊗ₖ second μ s.v) := by
  intro T
  unfold T
  rw [TangentStates.reference_eq, signal_second, signal_second, kron_trans, transpose_one,
    ← mul_kronecker_mul, ← mul_kronecker_mul, one_mul, mul_one, ← second_map]
  simp only [complete_decode, second_scale, smul_kronecker]

lemma nonunit_rare [DecidableEq Y] [DecidableEq S] (s : Signal μ S)
    {f : X → Y → ℝ} (h : Bdd μ f 1) {D k δ : ℝ} {m : ℕ}
    (hin : TangentStates.Input (complete h) s D k m) (hd : 0 < δ) (hdl : δ ≤ 1)
    {J : Mat (Y × S)} (hj : Contractive J)
    (ht : (J * (second μ f ⊗ₖ second μ s.v)).trace ≤ 1 / price m D δ) :
    μ.E (fun x => PowersEntropy.quad J (prodVec (f x) (s.v x))) ≤ 4 * δ := by
  let T := (push (some : Y → Option Y))ᵀ ⊗ₖ (1 : Mat S)
  have hT : Op T 1 := by
    simpa only [one_mul, T] using (Op.push (Option.some_injective Y)).transpose.kron (Op.one S)
  have htest := compress_effect hj hT.small
  have h0 := hin.rare hd hdl htest
  have hdd : T * ((complete h).independent s).ensemble.state.A * Tᵀ =
      (1/2 : ℝ)^2 • (second μ f ⊗ₖ second μ s.v) := decode_second s h
  rw [trace_compress, hdd, Matrix.mul_smul, trace_smul, smul_eq_mul] at h0
  have hp : 0 ≤ price m D δ := by unfold price; positivity
  have hh := h0 (show (1/2:ℝ)^2 * (J * (second μ f ⊗ₖ second μ s.v)).trace ≤
    1 / price m D δ by linarith only [ht,show 0 ≤ 1 / price m D δ by positivity])
  rw [← Ensemble.mean_test] at hh
  have he (x : X) :
      ((complete h).prod s).ensemble.test (Tᵀ * J * T) x =
      (1/2:ℝ)^2 * PowersEntropy.quad J (prodVec (f x) (s.v x)) := by
    change PowersEntropy.quad _ (prodVec ((complete h).v x) (s.v x)) = _
    unfold T
    rw [quad_compress, kron_prodVec, one_mulVec, complete_decode]
    rw [show prodVec ((1/2 : ℝ) • f x) (s.v x) =
        (1/2 : ℝ) • prodVec (f x) (s.v x) from by ext; simp [prodVec,mul_assoc]]
    exact quad_scale _ _ _
  change μ.E (fun x => ((complete h).prod s).ensemble.test (Tᵀ * J * T) x) ≤ _ at hh
  simp only [he, Law.E_mul_left] at hh
  linarith

end LogRank.TangentQuantum
end
