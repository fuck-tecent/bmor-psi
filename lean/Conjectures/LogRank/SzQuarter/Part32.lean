import Conjectures.LogRank.SzQuarter.Part31

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleProduct.Growth
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

def rate : ℝ := base / 16
def slack : ℝ := base / 32
def tick (K : ℝ) := K^(-slack/3)
def error (K : ℝ) := 4 * K^(-(base/192))

lemma rate_pos : 0 < rate := by norm_num [rate,base]
lemma slack_pos : 0 < slack := by norm_num [slack,base]
lemma slack_le : slack ≤ rate := by norm_num [rate,slack,base]
lemma rate_sub : rate - slack = base/32 := by unfold rate slack; ring

variable {D K q : ℝ} {L : ℕ}

def Room (K q : ℝ) : Prop := 100000000 * (q + 1) ≤ log K

lemma room_of_growth (hD : 1 ≤ D) (hq : 0 ≤ q)
    (h : (2 + D + q)^(40*(L+1)) ≤ log K) :
    Room K q ∧ (2 + log (2 + (q+1)*2) + log (2*D) + 1/(base/8-rate))^L ≤ log K := by
  let x := 2 + D + q
  have hx : 2 ≤ x := by unfold x; linarith
  have hb : 100000000 * x ≤ x^40 := by
    rw [show (40:ℕ) = 39 + 1 by rfl,pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((by norm_num : (100000000:ℝ) ≤ 2^39).trans (pow_le_pow_left₀ (by norm_num) hx _))
      (by linarith)
  have hu : 2 + log (2 + (q+1)*2) + log (2*D) + 1/(base/8-rate) ≤ 100000000 * x := by
    have h1 := log_le_self (by linarith : 0 ≤ 2+(q+1)*2)
    have h2 := log_le_self (by linarith : 0 ≤ 2*D)
    unfold x rate base
    linarith
  have hl : 0 ≤ 2 + log (2 + (q+1)*2) + log (2*D) + 1/(base/8-rate) := by
    have h1 := log_nonneg (by linarith : 1 ≤ 2+(q+1)*2)
    have h2 := log_nonneg (by linarith : 1 ≤ 2*D)
    unfold rate base
    linarith
  have hn : 1 ≤ x := by linarith
  constructor
  · have ht : x^40 ≤ x^(40*(L+1)) := pow_le_pow_right₀ hn (by omega)
    exact (show 100000000*(q+1) ≤ 100000000*x by unfold x; linarith).trans
      (hb.trans (ht.trans h))
  apply (pow_le_pow_left₀ hl (hu.trans hb) L).trans
  rw [← pow_mul]
  exact (pow_le_pow_right₀ hn (by omega : 40*L ≤ 40*(L+1))).trans h

lemma Room.slack (hr : Room K q) (hq : 0 ≤ q) : 192 / slack ≤ log K := by
  unfold Room at hr
  unfold ScaleProduct.slack base
  linarith

lemma Room.absorb (hr : Room K q) (hk : 2 ≤ K) (hq : 0 ≤ q)
    {x : ℝ} (hx : base/384 ≤ x) :
    4 * (q+1) ≤ K^x := by
  have hp : 0 < K := by linarith
  rw [rpow_def_of_pos hp]
  apply le_trans _ (add_one_le_exp _)
  have he := mul_le_mul_of_nonneg_left hx (log_nonneg (by linarith : 1 ≤ K))
  unfold Room at hr
  unfold base at he
  linarith

lemma Room.stability (hr : Room K q) (hk : 2 ≤ K) (hq : 0 ≤ q) :
    4 * tick K ≤ K^(-(base/128)) := by
  have hp : 0 < K := by linarith
  rw [tick,← le_div_iff₀ (rpow_pos_of_pos hp _),← rpow_sub hp]
  exact (show (4:ℝ) ≤ 4 * (q+1) by linarith).trans
    (hr.absorb hk hq (by unfold ScaleProduct.slack base; norm_num))

lemma Room.total (hr : Room K q) (hk : 2 ≤ K) (hq : 0 ≤ q) :
    (q+1) * error K ≤ K^(-(base/1024)) := by
  have hp : 0 < K := by linarith
  rw [error,← mul_assoc,mul_comm (q+1),← le_div_iff₀ (rpow_pos_of_pos hp _),← rpow_sub hp]
  apply hr.absorb hk hq
  norm_num [base]

lemma error_pos (hk : 2 ≤ K) : 0 < error K := by
  have : 0 < K := by linarith
  unfold error
  positivity

lemma error_sq (hk : 2 ≤ K) : 8 * tick K ≤ error K ^ 2 := by
  have hp : 0 < K := by linarith
  rw [error,mul_pow,← rpow_mul_natCast hp.le,tick,
    show -(base/192) * ((2:ℕ):ℝ) = -slack/3 by unfold slack; push_cast; ring]
  exact mul_le_mul_of_nonneg_right (by norm_num) (rpow_pos_of_pos hp _).le

end LogRank.ScaleProduct
end

-- LogRank.ScaleProduct.Linear
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X U : Type} [Fintype X] [Fintype U] {μ ν : Law X} {K q : ℝ}

def reVec (u : U → ℂ) (i : U) := (u i).re
def imVec (u : U → ℂ) (i : U) := (u i).im

lemma part_bound (u : U → ℂ) :
    vnorm (reVec u) ≤ cnorm u ∧ vnorm (imVec u) ≤ cnorm u := by
  constructor
  · apply le_of_sq_le_sq _ (cnorm_nn _)
    rw [cnorm_parts]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply le_of_sq_le_sq _ (cnorm_nn _)
    rw [cnorm_parts]
    exact le_add_of_nonneg_left (sq_nonneg _)

lemma re_dot (u : U → ℂ) (z : U → ℝ) : (u ⬝ᵥ lift z).re = reVec u ⬝ᵥ z := by
  simp only [dotProduct,lift,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,reVec]

lemma im_dot (u : U → ℂ) (z : U → ℝ) : (u ⬝ᵥ lift z).im = imVec u ⬝ᵥ z := by
  simp only [dotProduct,lift,Complex.im_sum,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,zero_add,imVec]

omit [Fintype U] in
lemma cmean_sum (μ : Law X) (f : X → U → ℂ) :
    cmean μ f = ∑ x, (μ x : ℂ) • f x := by
  funext i
  simp only [cmean,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma cmean_bound {f : X → U → ℂ} (h : ∀ x, 0 < μ x → cnorm (f x) ≤ 1) :
    cnorm (cmean μ f) ≤ 1 := by
  rw [cmean_sum]
  apply (cnorm_sum _ _).trans
  simp only [cnorm_real_smul,abs_of_nonneg (μ.nn _)]
  exact μ.E_le_of_forall_le h

lemma cmean_re (μ : Law X) (f : X → U → ℂ) (z : U → ℝ) :
    reVec (cmean μ f) ⬝ᵥ z = μ.E (fun x => reVec (f x) ⬝ᵥ z) := by
  simp only [← re_dot,cmean_sum,sum_dotProduct,smul_dotProduct,smul_eq_mul,
    Complex.re_sum,Complex.re_ofReal_mul,Law.E]

lemma cmean_im (μ : Law X) (f : X → U → ℂ) (z : U → ℝ) :
    imVec (cmean μ f) ⬝ᵥ z = μ.E (fun x => imVec (f x) ⬝ᵥ z) := by
  simp only [← im_dot,cmean_sum,sum_dotProduct,smul_dotProduct,smul_eq_mul,
    Complex.im_sum,Complex.im_ofReal_mul,Law.E]

omit [Fintype U] in
lemma re_sub (u v : U → ℂ) : reVec (u - v) = reVec u - reVec v := rfl
omit [Fintype U] in
lemma im_sub (u v : U → ℂ) : imVec (u - v) = imVec u - imVec v := rfl

def LinearTests (μ : Law X) (K : ℝ) (f : X → U → ℝ) :=
  Mixed μ K rate f (fun _ (_ : Unit) => 1)

lemma LinearTests.tails {f : X → U → ℝ} (h : LinearTests μ K f)
    {z : U → ℝ} (hz : vnorm z ≤ 1) : Tails μ K rate (fun x => f x ⬝ᵥ z) := by
  let B : Matrix U Unit ℝ := Matrix.of fun i _ => z i
  have he (v : Unit → ℝ) : B *ᵥ v = v () • z := by
    ext i
    simp [B,mulVec,dotProduct,mul_comm]
  have hb : Small B := by
    intro v
    rw [he,dot_scale]
    have hh : z ⬝ᵥ z ≤ 1 := by simpa only [one_pow] using (vnorm_iff (by norm_num)).mp hz
    exact (mul_le_of_le_one_right (sq_nonneg _) hh).trans_eq (by simp [dotProduct,sq])
  have ht := h B hb
  simpa only [he,one_smul] using ht

lemma LinearTests.abs {f : X → U → ℝ} (h : LinearTests μ K f)
    (hf : ∀ x, 0 < μ x → vnorm (f x) ≤ 1)
    (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q) (hc : Change μ ν (K^(base/32)))
    {z : U → ℝ} (hz : vnorm z ≤ 1) :
    ν.E (fun x => |f x ⬝ᵥ z - μ.E (fun y => f y ⬝ᵥ z)|) ≤ 2 * tick K := by
  have hb (x) (hx : 0 < μ x) : |f x ⬝ᵥ z| ≤ 4 :=
    (dot_bound _ _).trans (((mul_le_of_le_one_right (vnorm_nn _) hz).trans (hf x hx)).trans
      (by norm_num))
  exact (h.tails hz).stable_abs hb hk slack_pos slack_le (hr.slack hq)
    (by rw [rate_sub]; exact hc)

lemma vnorm_dual {u : U → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ z, vnorm z ≤ 1 → |u ⬝ᵥ z| ≤ r) : vnorm u ≤ r := by
  rcases (vnorm_nn u).eq_or_lt with hu|hu
  · rwa [← hu]
  have ht := h ((vnorm u)⁻¹ • u) (by
    rw [vnorm_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hu.ne'])
  rwa [dotProduct_smul,smul_eq_mul,← vnorm_sq,sq,inv_mul_cancel_left₀ hu.ne',
    abs_of_pos hu] at ht

end LogRank.ScaleProduct
end

-- LogRank.ScaleAssemble.Complex
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ} {G : J → Gauge U}

variable {f : X → ∀ j, W j → ℂ} {g : X → H → ℂ}
  {y : U → ℝ}

def value (A : Matrix ((∀ j, W j) × H) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (f : ∀ j, W j → ℂ) (g : H → ℂ) :=
  evalPair A x y (product f) g

def avg (ν : Law X) (f : X → ∀ j, W j → ℂ) (j : J) := cmean ν (fun x => f x j)

def adjusted (A : Matrix ((∀ j, W j) × H) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (f m : ∀ j, W j → ℂ) (g t : H → ℂ) :=
  (productPair (product f) g - ∑ j, productPair (mixedWord j f m) t) ⬝ᵥ
    lift (A *ᵥ prodVec x y)

lemma cunit [DecidableEq J] {z : ∀ j, W j → ℂ} (h : ∀ j, cnorm (z j) ≤ 1) :
    cnorm (product z) ≤ 1 := by
  rw [cproduct_norm]
  simpa only [prod_const_one] using Finset.prod_le_prod₀ (s := univ) (g := fun _ => (1:ℝ))
    (fun i _ => cnorm_nn (z i)) (fun i _ => h i)

lemma comp_unit (j : J) (hf : ∀ x, 0 < ν x → ∀ j, cnorm (f x j) ≤ 1)
    (hg : ∀ x, 0 < ν x → cnorm (g x) ≤ 1) :
    cnorm (complement j (avg ν f) (cmean ν g)) ≤ 1 := by
  change cnorm (pair (product fun i : {i : J // i ≠ j} => avg ν f i.val) (cmean ν g)) ≤ 1
  rw [cnorm_pair]
  have h₁ (j : J) : cnorm (avg ν f j) ≤ 1 :=
    cmean_bound (f := fun x => f x j) (μ := ν) (fun x hx => hf x hx j)
  have h₂ := cunit (J := {i : J // i ≠ j}) (W := fun i => W i.val)
    (z := fun i => avg ν f i.val) (fun i => h₁ i.val)
  exact (mul_le_of_le_one_right (cnorm_nn _) (cmean_bound hg)).trans h₂

lemma value_at (j : J) (A : Matrix ((∀ j, W j) × H) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (f : ∀ j, W j → ℂ) (g : H → ℂ) :
    value A x y f g = evalPair (slot j A) x y (f j) (complement j f g) := by
  have he := regroup_complex j A f f g x y
  rw [self_word] at he
  exact he

lemma adjusted_eq (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (f m : ∀ j, W j → ℂ) (g t : H → ℂ) :
    adjusted A x y f m g t - value (subtractor A F) x y f g =
      ∑ j, (evalPair (slot j (F j)) x y (f j) (complement j f g) -
        evalPair (slot j A) x y (f j) (complement j m t)) := by
  simp only [adjusted,sub_dotProduct,sum_dotProduct,regroup_complex,Finset.sum_sub_distrib,
    ← value_at]
  rw [value,subtractor,eval_sub,eval_sum]
  change value A x y f g - _ - (value A x y f g - ∑ j, value (F j) x y f g) = _
  rw [sub_sub_sub_cancel_left]

end LogRank.ScaleAssemble
end

-- LogRank.ScaleAssemble.Recovery
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ} {G : J → Gauge U}

variable {f : X → ∀ j, W j → ℂ} {g : X → H → ℂ}
  {y : U → ℝ}

lemma Family.loss (h : Family μ v u w s K a b P Q κ A F G)
    (hν : Change μ ν (K^(b/2))) (hy : ∀ j, (G j).adm y)
    (hf : ∀ x, 0 < ν x → ∀ j, cnorm (f x j) ≤ 1)
    (hg : ∀ x, 0 < ν x → cnorm (g x) ≤ 1)
    (hr : ∀ j, Replaces ν (fun x => complement j (f x) (g x))
      (complement j (avg ν f) (cmean ν g)) (K^(-(b/1024)))) :
    ν.E (fun x => ‖adjusted A (v x) y (f x) (avg ν f) (g x) (cmean ν g) -
      value (subtractor A F) (v x) y (f x) (g x)‖) ≤ Fintype.card J * (19*κ) := by
  simp only [adjusted_eq]
  apply (ν.E_mono fun x _ => norm_sum_le _ _).trans
  rw [Law.E_sum_finset]
  have hj (j : J) := (h j).replace ν hν y (hy j) (fun x => f x j)
    (fun x => complement j (f x) (g x)) (complement j (avg ν f) (cmean ν g))
    (fun x hx => hf x hx j) (comp_unit j hf hg) (hr j)
  apply (sum_le_sum fun j _ => hj j).trans
  rw [sum_const,card_univ,nsmul_eq_mul]

def project (q z : ℂ) : ℝ := (q*z).re

lemma project_le {q : ℂ} (hq : ‖q‖ = 1) (z : ℂ) : project q z ≤ ‖z‖ := by
  apply (Complex.re_le_norm _).trans
  rw [norm_mul,hq,one_mul]

lemma project_sum (ν : Law X) (q : ℂ) (f : X → ℂ) :
    project q (∑ x, (ν x:ℂ)*f x) = ν.E (fun x => project q (f x)) := by
  simp only [project,Law.E,Finset.mul_sum,Complex.re_sum]
  exact sum_congr rfl fun x _ => by
    rw [mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma avg_large {q : ℂ} (hq : ‖q‖ = 1) {r t : X → ℂ} {d : ℝ} (hd : 0 < d)
    (hr : ∀ x, 0 < ν x → 3*d ≤ project q (r x))
    (hg : ν.E (fun x => ‖t x - r x‖) ≤ d) :
    d < ‖∑ x, (ν x:ℂ)*t x‖ := by
  have hh : 3*d ≤ ν.E (fun x => project q (t x) + ‖t x - r x‖) := by
    conv_lhs => rw [← ν.E_const (3*d)]
    refine ν.E_mono fun x hx => (hr _ hx).trans ?_
    have he := project_le hq (r x - t x)
    rw [project,mul_sub,Complex.sub_re,norm_sub_rev] at he
    unfold project
    linarith only [he]
  rw [Law.E_add] at hh
  apply lt_of_lt_of_le _ (project_le hq _)
  rw [project_sum]
  linarith only [hh,hg,hd]

theorem Family.recover (h : Family μ v u w s K a b P Q κ A F G)
    (hν : Change μ ν (K^(b/2))) (hy : ∀ j, (G j).adm y)
    (hf : ∀ x, 0 < ν x → ∀ j, cnorm (f x j) ≤ 1)
    (hg : ∀ x, 0 < ν x → cnorm (g x) ≤ 1)
    (hr : ∀ j, Replaces ν (fun x => complement j (f x) (g x))
      (complement j (avg ν f) (cmean ν g)) (K^(-(b/1024))))
    {q : ℂ} (hq : ‖q‖ = 1) {d : ℝ} (hd : 0 < d) (hk : Fintype.card J * (19*κ) ≤ d)
    (hv : ∀ x, 0 < ν x → 3*d ≤ project q (value (subtractor A F) (v x) y (f x) (g x))) :
    d < ‖∑ x, (ν x:ℂ) * adjusted A (v x) y (f x) (avg ν f) (g x) (cmean ν g)‖ :=
  avg_large hq hd hv ((h.loss hν hy hf hg hr).trans hk)

end LogRank.ScaleAssemble
end

-- LogRank.ScaleAssemble.Phase
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {Y : Type} {d r : ℝ}

def phases : Finset ℂ := {1,-1,Complex.I,-Complex.I}

lemma phases_size : (phases.card : ℝ) ≤ 4 := by
  unfold phases
  have h : (#{(1:ℂ),-1,Complex.I,-Complex.I} : ℕ) ≤ 4 := by
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    apply Nat.succ_le_succ
    apply (card_insert_le _ _).trans
    simp
  exact_mod_cast h

lemma phases_norm {q : ℂ} (hq : q ∈ phases) : ‖q‖ = 1 := by
  simp only [phases,mem_insert,mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl <;> simp

lemma phases_cover {z : ℂ} (hz : 6*d < ‖z‖) :
    ∃ q ∈ phases, 3*d ≤ project q z := by
  by_contra! hn
  have h₁ := hn 1 (by simp [phases])
  have h₂ := hn (-1) (by simp [phases])
  have h₃ := hn Complex.I (by simp [phases])
  have h₄ := hn (-Complex.I) (by simp [phases])
  simp only [project,neg_mul,one_mul,Complex.neg_re,Complex.I_mul_re,neg_neg] at h₁ h₂ h₃ h₄
  have ha : |z.re| < 3*d := abs_lt.mpr ⟨by linarith only [h₂],h₁⟩
  have hb : |z.im| < 3*d := abs_lt.mpr ⟨by linarith only [h₃],h₄⟩
  linarith only [hz,ha,hb,Complex.norm_le_abs_re_add_abs_im z]

lemma condition_on {P : X → Prop} (hp : exp (-r) ≤ μ.prob P) :
    ∃ ν : Law X, Change μ ν r ∧ ∀ x, 0 < ν x → P x := by
  have h₀ := (exp_pos _).trans_le hp
  have h₁ : -log (μ.prob P) ≤ r := neg_le.mp ((le_log_iff_exp_le h₀).mpr hp)
  refine ⟨μ.condition P,(change_condition P h₀).mono h₁,fun x hx => ?_⟩
  by_contra hh
  rw [Law.condition_apply _ _ h₀,ite_eq_right hh,zero_div] at hx
  exact lt_irrefl _ hx

lemma choose_on [Nonempty Y] {P : X → Y → Prop}
    (h : ∀ x, 0 < μ x → ∃ y, P x y) :
    ∃ f : X → Y, ∀ x, 0 < μ x → P x (f x) := by
  have hh (x : X) : ∃ y : Y, 0 < μ x → P x y := by
    by_cases hx : 0 < μ x
    · obtain ⟨y,hy⟩ := h x hx
      exact ⟨y,fun _ => hy⟩
    exact ⟨Classical.arbitrary _,fun hp => (hx hp).elim⟩
  choose f hf using hh
  exact ⟨f,hf⟩

theorem select_phase [Nonempty Y] (P : X → Y → Prop) (z : X → Y → ℂ)
    (h : exp (-r) < μ.prob (fun x => ∃ y, P x y ∧ 6*d < ‖z x y‖)) :
    ∃ (ν : Law X) (q : ℂ) (f : X → Y), Change μ ν (r+4) ∧ ‖q‖ = 1 ∧
      ∀ x, 0 < ν x → P x (f x) ∧ 3*d ≤ project q (z x (f x)) := by
  let E (q : ℂ) (x : X) := ∃ y, P x y ∧ 3*d ≤ project q (z x y)
  have hh : ∃ q ∈ phases, exp (-(r+4)) ≤ μ.prob (E q) := by
    by_contra! hn
    have hc := ScaleBalance.union_bound μ phases E (fun q hq => (hn q hq).le)
    have hm : exp (-r) < (phases.card:ℝ) * exp (-(r+4)) := by
      refine h.trans_le (le_trans (μ.prob_mono ?_) hc)
      intro x hx
      obtain ⟨y,hy,ht⟩ := hx
      obtain ⟨q,hq,he⟩ := phases_cover ht
      exact ⟨q,hq,y,hy,he⟩
    have hd : (phases.card:ℝ) ≤ exp 4 := by linarith only [phases_size,add_one_le_exp 4]
    have hb := hm.trans_le (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
    rw [← exp_add,show 4 + -(r+4) = -r by ring] at hb
    exact lt_irrefl _ hb
  obtain ⟨q,hq,hp⟩ := hh
  obtain ⟨ν,hν,hs⟩ := condition_on hp
  obtain ⟨f,hf⟩ := choose_on (P := fun x y => P x y ∧ 3*d ≤ project q (z x y)) hs
  exact ⟨ν,q,f,hν,phases_norm hq,hf⟩

end LogRank.ScaleAssemble
end

-- LogRank.ScaleProduct.Control
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X U : Type} [Fintype X] [Fintype U] {μ ν : Law X} {K q : ℝ}
  {f : X → U → ℂ}

structure Controlled (μ : Law X) (K : ℝ) (f : X → U → ℂ) : Prop where
  bound : ∀ x, 0 < μ x → cnorm (f x) ≤ 1
  re : LinearTests μ K (fun x => reVec (f x))
  im : LinearTests μ K (fun x => imVec (f x))

lemma Controlled.mean (h : Controlled μ K f) : cnorm (cmean μ f) ≤ 1 :=
  cmean_bound h.bound

lemma tick_pos (hk : 2 ≤ K) : 0 < tick K := rpow_pos_of_pos (by linarith) _

lemma Controlled.real_abs (h : Controlled μ K f) (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    (hc : Change μ ν (K^(base/32))) {z : U → ℝ} (hz : vnorm z ≤ 1) :
    ν.E (fun x => |reVec (f x) ⬝ᵥ z - μ.E (fun y => reVec (f y) ⬝ᵥ z)|) ≤ 2 * tick K :=
  h.re.abs (fun x hx => (part_bound _).1.trans (h.bound x hx)) hk hr hq hc hz

lemma Controlled.imag_abs (h : Controlled μ K f) (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    (hc : Change μ ν (K^(base/32))) {z : U → ℝ} (hz : vnorm z ≤ 1) :
    ν.E (fun x => |imVec (f x) ⬝ᵥ z - μ.E (fun y => imVec (f y) ⬝ᵥ z)|) ≤ 2 * tick K :=
  h.im.abs (fun x hx => (part_bound _).2.trans (h.bound x hx)) hk hr hq hc hz

theorem Controlled.stable (h : Controlled μ K f) (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q) :
    Stable μ K f := by
  intro ν hc
  have ht := tick_pos hk
  have hr' : vnorm (reVec (cmean μ f - cmean ν f)) ≤ 2 * tick K := by
    apply vnorm_dual (by positivity)
    intro z hz
    have hs := (ν.abs_E_le _).trans (h.real_abs hk hr hq hc hz)
    rw [Law.E_sub,Law.E_const] at hs
    rw [re_sub,sub_dotProduct,cmean_re,cmean_re,abs_sub_comm]
    exact hs
  have hi : vnorm (imVec (cmean μ f - cmean ν f)) ≤ 2 * tick K := by
    apply vnorm_dual (by positivity)
    intro z hz
    have hs := (ν.abs_E_le _).trans (h.imag_abs hk hr hq hc hz)
    rw [Law.E_sub,Law.E_const] at hs
    rw [im_sub,sub_dotProduct,cmean_im,cmean_im,abs_sub_comm]
    exact hs
  refine le_trans ?_ (hr.stability hk hq)
  apply le_of_sq_le_sq _ (by positivity)
  rw [cnorm_parts]
  exact (add_le_add (pow_le_pow_left₀ (vnorm_nn _) hr' 2)
    (pow_le_pow_left₀ (vnorm_nn _) hi 2)).trans (by nlinarith [sq_nonneg (tick K)])

lemma Controlled.abs (h : Controlled μ K f) (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    {z : U → ℝ} (hz : vnorm z ≤ 1) :
    μ.E (fun x => ‖(f x - cmean μ f) ⬝ᵥ lift z‖) ≤ 4 * tick K := by
  have hc : Change μ μ (K^(base/32)) := fun x =>
    le_mul_of_one_le_left (μ.nn x) (one_le_exp_iff.mpr (rpow_pos_of_pos (by linarith) _).le)
  calc
    _ ≤ μ.E (fun x => |reVec (f x) ⬝ᵥ z - μ.E (fun y => reVec (f y) ⬝ᵥ z)| +
        |imVec (f x) ⬝ᵥ z - μ.E (fun y => imVec (f y) ⬝ᵥ z)|) := by
      refine μ.E_mono fun x _ => ?_
      apply (Complex.norm_le_abs_re_add_abs_im _).trans
      rw [re_dot,im_dot,re_sub,im_sub,sub_dotProduct,sub_dotProduct,cmean_re,cmean_im]
    _ ≤ _ := by
      rw [Law.E_add]
      linarith only [h.real_abs hk hr hq hc hz,h.imag_abs hk hr hq hc hz]

lemma Controlled.variance_unit (h : Controlled μ K f) (hk : 2 ≤ K)
    (hr : Room K q) (hq : 0 ≤ q) {z : U → ℝ} (hz : vnorm z ≤ 1) :
    μ.E (fun x => ‖(f x - cmean μ f) ⬝ᵥ lift z‖^2) ≤ error K ^ 2 := by
  refine le_trans ?_ (error_sq hk)
  calc
    _ ≤ μ.E (fun x => 2 * ‖(f x - cmean μ f) ⬝ᵥ lift z‖) := by
      refine μ.E_mono fun x hx => ?_
      rw [sq]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (cs _ _).trans
      rw [cnorm_lift]
      refine (mul_le_of_le_one_right (cnorm_nn _) hz).trans ?_
      exact (cnorm_sub _ _).trans ((add_le_add (h.bound x hx) h.mean).trans_eq (by norm_num))
    _ ≤ _ := by
      rw [Law.E_mul_left]
      linarith only [h.abs hk hr hq hz]

lemma unit_direction (z : U → ℝ) :
    ∃ u : U → ℝ, vnorm u ≤ 1 ∧ z = vnorm z • u := by
  rcases (vnorm_nn z).eq_or_lt with hz|hz
  · have he := dot_eq_zero.mp (show z ⬝ᵥ z = 0 by rw [← vnorm_sq,← hz]; norm_num)
    exact ⟨z,by linarith,by rw [← hz,zero_smul,he]⟩
  refine ⟨(vnorm z)⁻¹ • z,?_,?_⟩
  · rw [vnorm_scale,abs_of_pos (by positivity),inv_mul_cancel₀ hz.ne']
  rw [smul_smul,mul_inv_cancel₀ hz.ne',one_smul]

theorem Controlled.variance (h : Controlled μ K f) (hk : 2 ≤ K)
    (hr : Room K q) (hq : 0 ≤ q) (z : U → ℝ) :
    μ.E (fun x => ‖(f x - cmean μ f) ⬝ᵥ lift z‖^2) ≤ error K ^ 2 * vnorm z ^ 2 := by
  obtain ⟨u,hu,he⟩ := unit_direction z
  have hz : lift z = (vnorm z : ℂ) • lift u := by
    conv_lhs => rw [he]
    funext i
    simp [lift]
  simp only [hz,dotProduct_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (vnorm_nn _),mul_pow,Law.E_mul_left]
  rw [mul_comm (error K ^ 2)]
  exact mul_le_mul_of_nonneg_left (h.variance_unit hk hr hq hu) (sq_nonneg _)

end LogRank.ScaleProduct
end

-- LogRank.ScaleProduct.Pair
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X U V Z : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  {μ : Law X} {K q : ℝ} {f : X → U → ℂ}

def response (t : U × V → ℝ) (u : U → ℂ) : V → ℂ :=
  fun j => u ⬝ᵥ lift (fun i => t (i,j))

lemma test_pair (t : U × V → ℝ) (u : U → ℂ) (v : V → ℂ) :
    productPair u v ⬝ᵥ lift t = response t u ⬝ᵥ v := by
  simp only [response,productPair,dotProduct,lift,Fintype.sum_prod_type,Finset.sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma test_sq (t : U × V → ℝ) :
    ∑ j, vnorm (fun i => t (i,j))^2 = vnorm t ^ 2 := by
  simp only [vnorm_sq,dotProduct,Fintype.sum_prod_type]
  rw [sum_comm]

lemma norm_reindex (e : U ≃ V) (t : V → ℝ) : vnorm (t ∘ e) = vnorm t := by
  unfold vnorm dotProduct
  exact congrArg Real.sqrt (e.sum_comp fun i => t i * t i)

lemma test_reindex (e : U ≃ V) (t : V → ℝ) (u : V → ℂ) :
    u ⬝ᵥ lift t = (u ∘ e) ⬝ᵥ lift (t ∘ e) :=
  (e.sum_comp fun i => u i * (t i : ℂ)).symm

lemma e_square (μ : Law X) (f : X → ℝ) : (μ.E f)^2 ≤ μ.E (fun x => (f x)^2) := by
  have h := μ.E_nonneg fun x => sq_nonneg (μ.E f - f x)
  simp only [sub_sq,Law.E_add,Law.E_sub,Law.E_mul_left,Law.E_const] at h
  linarith only [h]

lemma Controlled.response_sq (hf : Controlled μ K f) (hk : 2 ≤ K)
    (hr : Room K q) (hq : 0 ≤ q) (t : U × V → ℝ) :
    μ.E (fun x => cnorm (response t (f x - cmean μ f))^2) ≤ error K ^ 2 * vnorm t ^ 2 := by
  simp only [cnorm_sq,response]
  rw [Law.E_sum,← test_sq,Finset.mul_sum]
  exact sum_le_sum fun _ _ => hf.variance hk hr hq _

theorem Controlled.pair (hf : Controlled μ K f) (hk : 2 ≤ K)
    (hr : Room K q) (hq : 0 ≤ q) {g : X → V → ℂ} (hg : ∀ x, 0 < μ x → cnorm (g x) ≤ 1)
    {t : U × V → ℝ} (ht : vnorm t ≤ 1) :
    μ.E (fun x => ‖productPair (f x - cmean μ f) (g x) ⬝ᵥ lift t‖) ≤ error K := by
  calc
    _ ≤ μ.E (fun x => cnorm (response t (f x - cmean μ f))) := by
      refine μ.E_mono fun x hx => ?_
      rw [test_pair]
      exact (cs _ _).trans (mul_le_of_le_one_right (cnorm_nn _) (hg x hx))
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (error_pos hk).le
      refine (e_square _ _).trans ((hf.response_sq hk hr hq t).trans ?_)
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (vnorm_nn _) ht)

theorem Controlled.replace (hf : Controlled μ K f) (hk : 2 ≤ K)
    (hr : Room K q) (hq : 0 ≤ q) {g : X → V → ℂ} (hg : ∀ x, 0 < μ x → cnorm (g x) ≤ 1)
    (e : U × V ≃ Z) {u v : X → Z → ℂ}
    (he : ∀ x, (u x - v x) ∘ e = productPair (f x - cmean μ f) (g x))
    {t : Z → ℝ} (ht : vnorm t ≤ 1) :
    μ.E (fun x => ‖(u x - v x) ⬝ᵥ lift t‖) ≤ error K := by
  have hh := hf.pair hk hr hq hg (t := t ∘ e) (by rw [norm_reindex]; exact ht)
  exact (μ.E_congr (fun x _ => by rw [test_reindex e t,he])).trans_le hh

end LogRank.ScaleProduct
end

-- LogRank.ScaleProduct.Tensor
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X J H : Type} [Fintype X] [Fintype J] [Fintype H]
  {W : J → Type} [∀ j, Fintype (W j)]
  {μ : Law X} {K q : ℝ} {w : X → ∀ j, W j → ℂ} {s : X → H → ℂ}

lemma product_sq [DecidableEq J] (u : ∀ j, W j → ℂ) : cnorm (product u)^2 = ∏ j, cnorm (u j)^2 := by
  simp only [cnorm_sq,product,norm_prod,← Finset.prod_pow]
  exact (Fintype.prod_sum (fun j x => ‖u j x‖^2)).symm

lemma product_bound [DecidableEq J] {u : ∀ j, W j → ℂ} (hu : ∀ j, cnorm (u j) ≤ 1) :
    cnorm (product u) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [product_sq,one_pow]
  exact (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => sq_nonneg _)
    (fun j _ => pow_le_one₀ (cnorm_nn _) (hu j))).trans_eq prod_const_one

lemma pair_bound {U : Type} [Fintype U] {u : U → ℂ} {v : H → ℂ}
    (hu : cnorm u ≤ 1) (hv : cnorm v ≤ 1) : cnorm (productPair u v) ≤ 1 :=
  (cnorm_pair u v).trans_le ((mul_le_of_le_one_right (cnorm_nn _) hv).trans hu)

variable [DecidableEq J]

def remainder (j : J) (u : ∀ j, W j → ℂ) (v : H → ℂ) : Rest W j × H → ℂ :=
  productPair (product (fun i : {i : J // i ≠ j} => u i.val)) v

lemma remainder_bound (j : J) {u : ∀ j, W j → ℂ} {v : H → ℂ}
    (hu : ∀ j, cnorm (u j) ≤ 1) (hv : cnorm v ≤ 1) : cnorm (remainder j u v) ≤ 1 :=
  pair_bound (U := Rest W j) (u := product (fun i : {i : J // i ≠ j} => u i.val))
    (product_bound (J := {i : J // i ≠ j}) (W := fun i => W i.val)
      (u := fun i => u i.val) (fun i => hu i.val)) hv

omit [∀ j, Fintype (W j)] [Fintype H] in
lemma isolate (j : J) (u : ∀ j, W j → ℂ) (v : H → ℂ) (z : ∀ j, W j) (h : H) :
    productPair (product u) v (z,h) =
      u j (z j) * remainder j u v ((fun i => z i.val),h) := by
  simp only [productPair,remainder,product]
  rw [Fintype.prod_eq_mul_prod_compl j,Finset.prod_subtype _ (p := fun i => i ≠ j)
    (by intro i; simp),mul_assoc]

def firstSlot (W : J → Type) (H : Type) (j : J) :
    ((∀ i, W i) × H) ≃ W j × (Rest W j × H) :=
  ((Equiv.piSplitAt j W).prodCongr (Equiv.refl H)).trans (Equiv.prodAssoc _ _ _)

def frozen (μ : Law X) (w : X → ∀ j, W j → ℂ) (P : Finset J) (x : X) (j : J) : W j → ℂ :=
  if j ∈ P then cmean μ (fun y => w y j) else w x j

def word (μ : Law X) (w : X → ∀ j, W j → ℂ) (s : X → H → ℂ) (P : Finset J) (x : X) :=
  productPair (product (frozen μ w P x)) (s x)

omit [∀ j, Fintype (W j)] [Fintype H] in
lemma word_difference (μ : Law X) (w : X → ∀ j, W j → ℂ) (s : X → H → ℂ)
    {P : Finset J} {j : J} (hj : j ∉ P) (x : X) :
    (word μ w s P x - word μ w s (insert j P) x) ∘ (firstSlot W H j).symm =
      productPair (w x j - cmean μ (fun y => w y j))
        (remainder j (frozen μ w P x) (s x)) := by
  funext u
  obtain ⟨⟨z,h⟩,rfl⟩ := (firstSlot W H j).surjective u
  have he : remainder j (frozen μ w (insert j P) x) (s x) =
      remainder j (frozen μ w P x) (s x) := by
    have hh : (fun i : {i : J // i ≠ j} => frozen μ w (insert j P) x i.val) =
        (fun i : {i : J // i ≠ j} => frozen μ w P x i.val) := by
      funext i
      simp only [frozen,mem_insert,i.property,false_or]
    rw [remainder,remainder,hh]
  rw [Function.comp_apply,Equiv.symm_apply_apply,Pi.sub_apply,word,word,
    isolate j,isolate j,he]
  change _ = (w x j (z j) - cmean μ (fun y => w y j) (z j)) *
    remainder j (frozen μ w P x) (s x) ((fun i => z i.val),h)
  rw [← sub_mul]
  simp only [frozen,hj,ite_false,mem_insert_self,ite_true]

omit [Fintype J] in
lemma frozen_bound (hw : ∀ j, Controlled μ K (fun x => w x j)) (P : Finset J)
    (x : X) (hx : 0 < μ x) (j : J) : cnorm (frozen μ w P x j) ≤ 1 := by
  unfold frozen
  split
  · exact (hw j).mean
  exact (hw j).bound x hx

theorem word_step (hw : ∀ j, Controlled μ K (fun x => w x j)) (hs : Controlled μ K s)
    (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    {P : Finset J} {j : J} (hj : j ∉ P) {t : (∀ i, W i) × H → ℝ} (ht : vnorm t ≤ 1) :
    μ.E (fun x => ‖(word μ w s P x - word μ w s (insert j P) x) ⬝ᵥ lift t‖) ≤ error K :=
  (hw j).replace (V := Rest W j × H) (Z := (∀ i, W i) × H) hk hr hq
    (fun x hx => remainder_bound j (frozen_bound hw P x hx) (hs.bound x hx))
    (firstSlot W H j).symm (word_difference μ w s hj) ht

end LogRank.ScaleProduct
end

-- LogRank.ScaleProduct.Replace
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X J H U : Type} [Fintype X] [Fintype J] [Fintype H] [Fintype U]
  {W : J → Type} [∀ j, Fintype (W j)]
  {μ : Law X} {K q : ℝ} {w : X → ∀ j, W j → ℂ} {s : X → H → ℂ}

lemma telescope (μ : Law X) (f g h : X → U → ℂ) (t : U → ℝ) :
    μ.E (fun x => ‖(f x - h x) ⬝ᵥ lift t‖) ≤
      μ.E (fun x => ‖(f x - g x) ⬝ᵥ lift t‖) + μ.E (fun x => ‖(g x - h x) ⬝ᵥ lift t‖) := by
  rw [← Law.E_add]
  refine μ.E_mono fun x _ => ?_
  rw [← sub_add_sub_cancel (f x) (g x) (h x),add_dotProduct]
  exact norm_add_le _ _

section
variable [DecidableEq J]

lemma word_cost (hw : ∀ j, Controlled μ K (fun x => w x j)) (hs : Controlled μ K s)
    (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    {t : (∀ i, W i) × H → ℝ} (ht : vnorm t ≤ 1) (P : Finset J) :
    μ.E (fun x => ‖(word μ w s ∅ x - word μ w s P x) ⬝ᵥ lift t‖) ≤
      P.card * error K := by
  induction P using Finset.induction_on with
  | empty => simp [Law.E_const]
  | @insert j P hj ih =>
    refine (telescope μ _ (word μ w s P) _ t).trans ?_
    refine (add_le_add ih (word_step hw hs hk hr hq hj ht)).trans_eq ?_
    rw [card_insert_of_notMem hj,Nat.cast_add,Nat.cast_one,add_mul,one_mul]

lemma product_cost (hw : ∀ j, Controlled μ K (fun x => w x j)) (hs : Controlled μ K s)
    (hk : 2 ≤ K) (hr : Room K q) (hq : 0 ≤ q)
    {t : (∀ i, W i) × H → ℝ} (ht : vnorm t ≤ 1) :
    μ.E (fun x => ‖(productPair (product (w x)) (s x) -
      productPair (product (fun i => cmean μ (fun y => w y i))) (cmean μ s)) ⬝ᵥ
        lift t‖) ≤ ((Fintype.card J:ℝ)+1) * error K := by
  let m := product (fun i => cmean μ (fun y => w y i))
  have hm : cnorm m ≤ 1 := product_bound fun j => (hw j).mean
  have hh := word_cost hw hs hk hr hq ht univ
  have h0 (x : X) : frozen μ w ∅ x = w x := by funext j; simp [frozen]
  have h1 (x : X) : frozen μ w univ x = fun i => cmean μ (fun y => w y i) := by
    funext j
    simp [frozen]
  simp only [word,h0,h1,card_univ] at hh
  have hu : μ.E (fun x => ‖(productPair m (s x) - productPair m (cmean μ s)) ⬝ᵥ
      lift t‖) ≤ error K := by
    apply hs.replace hk hr hq (g := fun _ => m) (fun _ _ => hm)
      (Equiv.prodComm _ _) _ ht
    intro x
    funext z
    simp only [Function.comp_apply,Pi.sub_apply,productPair,Equiv.prodComm_apply,Prod.fst_swap,Prod.snd_swap]
    ring
  rw [add_mul,one_mul]
  exact (telescope μ _ (fun x => productPair m (s x)) _ t).trans (add_le_add hh hu)

end

theorem complement_cost (hw : ∀ j, Controlled μ K (fun x => w x j)) (hs : Controlled μ K s)
    (hk : 2 ≤ K) (hr : Room K (Fintype.card J)) (j : J)
    {t : Rest W j × H → ℝ} (ht : vnorm t ≤ 1) :
    μ.E (fun x => ‖(complement j (w x) (s x) -
      complement j (fun i => cmean μ (fun y => w y i)) (cmean μ s)) ⬝ᵥ
        (fun l => (t l : ℂ))‖) ≤ K^(-(base/1024)) := by
  have hq : 0 ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
  have h := product_cost (J := {i : J // i ≠ j}) (W := fun i => W i.val)
    (w := fun x i => w x i.val) (fun i => hw i.val) hs hk hr hq ht
  refine h.trans (le_trans ?_ (hr.total hk hq))
  exact mul_le_mul_of_nonneg_right (add_le_add_left
    (Nat.cast_le.mpr (Fintype.card_subtype_le _)) _) (error_pos hk).le

end LogRank.ScaleProduct
end

-- LogRank.ScaleProduct.Regularize
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {X I J H : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype H]
  {U : I → Type} [∀ i, Fintype (U i)] {W : J → Type} [∀ j, Fintype (W j)]
  {μ : Law X} {K D : ℝ} {L : ℕ}

lemma regularize_complex (reg : Regularization L) (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hlog : (2 + log (2 + (Fintype.card I : ℝ)*2) + log (2*D) + 1/(base/8-rate))^L ≤ log K)
    (hd : ∀ i, (Fintype.card (U i):ℝ) ≤ K^D) (μ : Law X) (f : ∀ i, X → U i → ℂ)
    (hf : ∀ i x, 0 < μ x → cnorm (f i x) ≤ 1) :
    ∃ ν : Law X, Change μ ν (K^(base/8)) ∧ ∀ i, Controlled ν K (f i) := by
  let v (p : I × Bool) (x : X) : U p.1 → ℝ :=
    if p.2 then reVec (f p.1 x) else imVec (f p.1 x)
  have hv (p : I × Bool) (x : X) (hx : 0 < μ x) : vnorm (v p x) ≤ 2 := by
    have hh := (hf p.1 x hx).trans (by norm_num : (1:ℝ) ≤ 2)
    unfold v
    split
    · exact (part_bound _).1.trans hh
    exact (part_bound _).2.trans hh
  obtain ⟨ν,hν,_,_,h⟩ := reg (I := I × Bool) (V := fun p => U p.1) (a := rate) (b := base/8)
    hK hD rate_pos (by norm_num [rate,base]) (by norm_num [base])
    (by simpa only [Fintype.card_prod,Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat] using hlog)
    (fun p => hd p.1) μ v hv
  refine ⟨ν,hν,fun i => ⟨fun x hx => hf i x (hν.ac x hx),?_,?_⟩⟩
  · exact h (i,true)
  exact h (i,false)

def augmented (W : J → Type) (H : Type) : Option J → Type
  | none => H
  | some j => W j

def augField (w : X → ∀ j, W j → ℂ) (s : X → H → ℂ) :
    (i : Option J) → X → augmented W H i → ℂ
  | none => s
  | some j => fun x => w x j

abbrev augFinite (W : J → Type) [∀ j, Fintype (W j)] (H : Type) [Fintype H] :
    (i : Option J) → Fintype (augmented W H i)
  | none => inferInstanceAs (Fintype H)
  | some j => inferInstanceAs (Fintype (W j))

local instance {J : Type} (W : J → Type) [∀ j, Fintype (W j)] (H : Type) [Fintype H] (i : Option J) : Fintype (augmented W H i) := augFinite W H i

omit [Fintype J] [Fintype H] [∀ j, Fintype (W j)] in
lemma augInject (p : (∀ j, W j) × H) (i : Option J) :
    ∃ f : augmented W H i → (∀ j, W j) × H, Function.Injective f := by
  cases i with
  | none => exact ⟨fun x => (p.1,x),fun _ _ h => congrArg Prod.snd h⟩
  | some j =>
    change ∃ f : W j → (∀ j, W j) × H, Function.Injective f
    refine ⟨fun x => (Function.update p.1 j x,p.2),?_⟩
    intro x y h
    have hh : Function.update p.1 j (x : W j) j = Function.update p.1 j (y : W j) j :=
      congrArg (fun z : (∀ j, W j) × H => z.1 j) h
    rwa [Function.update_self,Function.update_self] at hh

lemma regularize_fields (reg : Regularization L) (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hlog : (2 + log (2 + ((Fintype.card J : ℝ)+1)*2) + log (2*D) + 1/(base/8-rate))^L ≤ log K)
    (hne : Nonempty ((∀ j, W j) × H)) (hd : (Fintype.card ((∀ j, W j) × H):ℝ) ≤ K^D)
    (μ : Law X) (w : X → ∀ j, W j → ℂ) (s : X → H → ℂ)
    (hf : ∀ x, 0 < μ x → (∀ j, cnorm (w x j) ≤ 1) ∧ cnorm (s x) ≤ 1) :
    ∃ ν : Law X, Change μ ν (K^(base/8)) ∧
      (∀ j, Controlled ν K (fun x => w x j)) ∧ Controlled ν K s := by
  have hu (i : Option J) : (Fintype.card (augmented W H i):ℝ) ≤ K^D := by
    obtain ⟨p⟩ := hne
    obtain ⟨f,hf⟩ := augInject p i
    exact (Nat.cast_le.mpr (Fintype.card_le_of_injective _ hf)).trans hd
  have hv (i : Option J) (x : X) (hx : 0 < μ x) : cnorm (augField w s i x) ≤ 1 := by
    cases i with
    | none => exact (hf x hx).2
    | some j => exact (hf x hx).1 j
  obtain ⟨ν,hν,h⟩ := regularize_complex reg hK hD
    (by rw [Fintype.card_option,Nat.cast_add,Nat.cast_one]; exact hlog) hu μ (augField w s) hv
  exact ⟨ν,hν,fun j => h (some j),h none⟩

end LogRank.ScaleProduct
end

-- LogRank.ScaleProduct.Main
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy Real
open scoped Classical

theorem regular_products : ∃ L : ℕ, RegularProducts L := by
  obtain ⟨L,hL⟩ := regularization
  refine ⟨40*(L+1),?_⟩
  intro X J _ _ W _ H _ K D hk hd hs hne hdim μ w s hw
  have hq : 0 ≤ (Fintype.card J : ℝ) := Nat.cast_nonneg _
  obtain ⟨hr,hg⟩ := room_of_growth hd hq hs
  obtain ⟨ν,hν,hw',hs'⟩ := regularize_fields hL hk hd hg hne hdim μ w s hw
  exact ⟨ν,hν,fun j => (hw' j).stable hk hr hq,hs'.stable hk hr hq,
    fun j _ ht => complement_cost hw' hs' hk hr j ht⟩

end LogRank.ScaleProduct
end

-- LogRank.ScaleAssemble.Finish
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {M : Gauge (∀ i, S i)} {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
  {F : J → Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ} {G : J → Gauge U}
  {t : X → ∀ i, S i → ℝ} {y : U → ℝ} {d : ℝ}

def Valid (M : Gauge (∀ i, S i)) (f : ∀ j, W j → ℂ) (g : ∀ i, S i → ℂ) : Prop :=
  (∀ j, cnorm (f j) ≤ 1) ∧ (∀ i, cnorm (g i) ≤ 1) ∧ M.admC (product g)

def Goal (μ : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (N : Gauge U) (M : Gauge (∀ i, S i)) (v : X → V → ℝ) (K d : ℝ) : Prop :=
  ∃ (ν : Law X) (u' : U → ℝ) (w' : X → ∀ j, W j → ℂ) (t' : X → ∀ i, S i → ℂ),
    Change μ ν (K^(base/2)) ∧ N.adm u' ∧
    (∀ x, 0 < ν x → Valid M (w' x) (t' x)) ∧
    (∀ j, Stable ν K (fun x => w' x j)) ∧ Stable ν K (fun x => product (t' x)) ∧
    d < ‖ScaleCuts.witness ν A v u' w' t'‖

def Detected (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (M : Gauge (∀ i, S i)) (x : V → ℝ) (y : U → ℝ) (d : ℝ) : Prop :=
  ∃ (f : ∀ j, W j → ℂ) (g : ∀ i, S i → ℂ),
    Valid M f g ∧ 6*d < ‖value A x y f (product g)‖

lemma get_direction
    (h : exp (-(K^(base/3))) < μ.prob (fun x => Detected A M (v x) y d)) :
    ∃ (ν : Law X) (q : ℂ) (f : X → ∀ j, W j → ℂ) (g : X → ∀ i, S i → ℂ),
      Change μ ν (K^(base/3)+4) ∧ ‖q‖ = 1 ∧
      ∀ x, 0 < ν x → Valid M (f x) (g x) ∧
        3*d ≤ project q (value A (v x) y (f x) (product (g x))) := by
  let Y := (∀ j, W j → ℂ) × (∀ i, S i → ℂ)
  let P (_ : X) (p : Y) := Valid M p.1 p.2
  let z (x : X) (p : Y) := value A (v x) y p.1 (product p.2)
  have hh : exp (-(K^(base/3))) < μ.prob (fun x => ∃ p, P x p ∧ 6*d < ‖z x p‖) := by
    refine h.trans_le (μ.prob_mono fun x hx => ?_)
    obtain ⟨f,g,hfg,hh⟩ := hx
    exact ⟨(f,g),hfg,hh⟩
  obtain ⟨ν,q,p,hν,hq,hp⟩ := select_phase P z hh
  exact ⟨ν,q,fun x => (p x).1,fun x => (p x).2,hν,hq,hp⟩

theorem Family.finish (h : Family μ v u w (low t) K a base P Q κ A F G)
    (hp : RegularProducts L) (hk : 2 ≤ K) (hD : 1 ≤ D)
    (hl : (2 + D + Fintype.card J)^L ≤ log K)
    (hn : Nonempty ((∀ j, W j) × (∀ i, S i)))
    (hi : (Fintype.card ((∀ j, W j) × (∀ i, S i)):ℝ) ≤ K^D)
    (hc : K^(base/3) + (K^(base/3)+4) + K^(base/8) ≤ K^(base/2))
    (hd : 0 < d) (he : Fintype.card J * (19*κ) ≤ d)
    (hν : Change μ ν (K^(base/3))) (hy : N.adm y) (hg : ∀ j, (G j).adm y)
    (hs : exp (-(K^(base/3))) < ν.prob (fun x => Detected (subtractor A F) M (v x) y d)) :
    Goal μ A N M v K d := by
  obtain ⟨ρ,q,f,r,hρ,hq,hr⟩ := get_direction hs
  let g := fun x => product (r x)
  have hb : ∀ x, 0 < ρ x → (∀ j, cnorm (f x j) ≤ 1) ∧ cnorm (g x) ≤ 1 := by
    intro x hx
    exact ⟨(hr x hx).1.1,(hr x hx).1.2.2.1⟩
  obtain ⟨η,hη,hf,ht,hm⟩ := hp hk hD hl hn hi ρ f g hb
  have hη' := ((hν.trans hρ).trans hη).mono hc
  refine ⟨η,y,f,r,hη',hy,fun x hx => (hr x (hη.ac x hx)).1,hf,ht,?_⟩
  exact h.recover (f := f) (g := g) hη' hg
    (fun x hx => (hb x (hη.ac x hx)).1) (fun x hx => (hb x (hη.ac x hx)).2)
    hm hq hd he (fun x hx => (hr x (hη.ac x hx)).2)

end LogRank.ScaleAssemble
end

-- LogRank.ScaleAssemble.Gauge
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ} {G : J → Gauge U}

def bundle (N : Gauge U) (G : J → Gauge U) : Gauge U where
  J := N.J ⊕ (Σ j, (G j).J)
  E := Sum.elim N.E (fun p => (G p.1).E p.2)
  ran := by
    rintro (i|⟨j,i⟩)
    · exact N.ran i
    · exact (G j).ran i
  B := by
    rintro (i|⟨j,i⟩)
    · exact N.B i
    · exact (G j).B i

lemma bundle_iff (N : Gauge U) (G : J → Gauge U) (y : U → ℝ) :
    (bundle N G).adm y ↔ N.adm y ∧ ∀ j, (G j).adm y := by
  constructor
  · intro h
    exact ⟨⟨h.1,fun i => h.2 (.inl i)⟩,fun j => ⟨h.1,fun i => h.2 (.inr ⟨j,i⟩)⟩⟩
  · rintro ⟨hn,hg⟩
    refine ⟨hn.1,?_⟩
    rintro (i|⟨j,i⟩)
    · exact hn.2 i
    · exact (hg j).2 i

lemma raise_cost (h : N.cost R a) (hr : R ≤ Q) (ha : a ≤ b) :
    N.cost Q b :=
  ⟨h.1.trans ha,fun i x => (h.2 i x).trans (mul_le_mul_of_nonneg_right hr (vnorm_nn _))⟩

lemma bundle_cost {r : ℝ} (hk : 2 ≤ K) (ha : 0 < a) (hr : R ≤ Q)
    (hN : N.cost R (K^(10*a))) (hG : ∀ j, Cheap μ u K a b Q (G j))
    (he : log (Fintype.card J + 1:ℝ) + K^(10*a) ≤ r) :
    (bundle N G).cost Q r := by
  constructor
  · have hn := (Real.log_le_iff_le_exp (by positivity)).mp hN.1
    have hg (j : J) : (Fintype.card (G j).J : ℝ) ≤ exp (K^(10*a)) :=
      (hG j).1.trans (exp_le_exp.mpr
        (rpow_le_rpow_of_exponent_le (by linarith) (by linarith)))
    apply le_trans _ he
    rw [Real.log_le_iff_le_exp (by positivity),exp_add,exp_log (by positivity)]
    change 2+(Fintype.card (N.J ⊕ (Σ j, (G j).J)):ℝ) ≤ _
    rw [Fintype.card_sum,Fintype.card_sigma,Nat.cast_add,Nat.cast_sum]
    have hh := sum_le_sum (s := univ) fun j _ => hg j
    rw [sum_const,card_univ,nsmul_eq_mul] at hh
    linarith only [hn,hh]
  · rintro (i|⟨j,i⟩)
    · exact (raise_cost hN hr le_rfl).2 i
    · exact (hG j).2.1 i

lemma Family.cost (h : Family μ v u w s K a b P Q κ A F G)
    {r : ℝ} (hk : 2 ≤ K) (ha : 0 < a) (hr : R ≤ Q) (hN : N.cost R (K^(10*a)))
    (he : log (Fintype.card J + 1:ℝ) + K^(10*a) ≤ r) :
    (bundle N G).cost Q r :=
  bundle_cost hk ha hr hN (fun j => (h j).cheap) he

lemma Family.failure (h : Family μ v u w s K a b P Q κ A F G)
    (hN : ∀ x, 0 < μ x → N.adm (u x)) :
    μ.prob (fun x => ¬ (bundle N G).adm (u x)) ≤ Fintype.card J * exp (-(K^(b/2))) := by
  have hh := ScaleBalance.union_bound μ univ (fun j x => ¬ (G j).adm (u x))
    (fun j _ => (h j).cheap.2.2)
  rw [card_univ] at hh
  refine le_trans (prob_mono_on fun x hx hn => ?_) hh
  rw [bundle_iff,not_and] at hn
  obtain ⟨j,hj⟩ := not_forall.mp (hn (hN x hx))
  exact ⟨j,mem_univ _,hj⟩

end LogRank.ScaleAssemble
end

-- LogRank.ScaleAssemble.Condition
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ} {G : J → Gauge U}

lemma condition_large {r t : ℝ} {f : X → ℝ} {E : X → Prop}
    (ht : 0 < τ) (hq : 0 < Q) (hb : Q * (exp (-r) + t) ≤ τ/4)
    (h : 3*τ/4 ≤ |μ.E f|) (hf : ∀ x, 0 < μ x → |f x| ≤ Q)
    (he : μ.prob (fun x => ¬ E x) ≤ t) :
    ∃ ν : Law X, Change μ ν r ∧ ∀ x, 0 < ν x → E x ∧ τ/2 ≤ |f x| := by
  let P x := E x ∧ τ/2 ≤ |f x|
  apply condition_on (P := P)
  by_contra! hn
  have hg : μ.prob (fun x => τ/2 < |f x|) < exp (-r) + t := by
    apply lt_of_le_of_lt _ ((prob_union μ P (fun x => ¬ E x)).trans_lt (add_lt_add_of_lt_of_le hn he))
    exact μ.prob_mono fun x hx => or_iff_not_imp_right.mpr fun hg => ⟨not_not.mp hg,hx.le⟩
  have hu := (h.trans ((μ.abs_E_le f).trans (tail_bound (by linarith : 0 ≤ τ/2) hf)))
  linarith only [hu,hb,mul_lt_mul_of_pos_left hg hq]

lemma product_bdd {r : X → V → ℝ} {s : X → U → ℝ} (hr : Bdd μ r 1) (hs : Bdd μ s 1) :
    Bdd μ (fun x => prodVec (r x) (s x)) 1 := by
  intro x hx
  rw [vnorm_prod]
  exact (mul_le_of_le_one_right (vnorm_nn _) (hs x hx)).trans (hr x hx)

def rawPair (A : Matrix ((∀ j, W j) × H) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → ∀ j, W j → ℝ) (s : X → H → ℝ) (x : X) :=
  prodVec (product (w x)) (s x) ⬝ᵥ (A *ᵥ prodVec (v x) (u x))

lemma Family.condition (h : Family μ v u w s K a b P Q κ A F G)
    (ht : 0 < τ) (hq : 0 < Q)
    (hb : Q * (exp (-(K^(b/3))) + Fintype.card J * exp (-(K^(b/2)))) ≤ τ/4)
    (he : 3*τ/4 ≤ |common μ (subtractor A F) v u (fun x => product (w x)) s|)
    (hv : Bdd μ v 1) (hu : ∀ x, 0 < μ x → N.adm (u x))
    (hw : ∀ x, 0 < μ x → ∀ j, vnorm (w x j) ≤ 1) (hs : Bdd μ s 1)
    (hA : Op (subtractor A F) Q) :
    ∃ ν : Law X, Change μ ν (K^(b/3)) ∧ ∀ x, 0 < ν x →
      (bundle N G).adm (u x) ∧ τ/2 ≤ |rawPair (subtractor A F) v u w s x| := by
  have hw' : Bdd μ (fun x => product (w x)) 1 := fun x hx => product_unit (hw x hx)
  have hu' : Bdd μ u 1 := fun x hx => (hu x hx).1
  exact condition_large (f := rawPair (subtractor A F) v u w s) ht hq hb he
    (ScaleSigns.test_bound hA (product_bdd hw' hs) (product_bdd hv hu')) (h.failure hu)

end LogRank.ScaleAssemble
end

-- LogRank.ScaleJoin.Spec
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

def Joined (c C : ℝ) (L : ℕ) : Prop :=
  ∀ {X V U I J : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
    {W : J → Type} {S : I → Type} [∀ j, Fintype (W j)] [∀ i, Fintype (S i)]
    {K D R e ξ τ : ℝ}, 2 ≤ K → 1 ≤ D → 4 ≤ R →
    0 < e → e ≤ 1 → 0 < ξ → ξ ≤ 1 → 0 < τ → τ ≤ 1 →
    (2 + D + Fintype.card I + Fintype.card J + 1/e + 1/ξ + log (2*R/τ))^L ≤ log K →
    (Fintype.card V : ℝ) ≤ K^D → (Fintype.card U : ℝ) ≤ K^D →
    (Fintype.card ((∀ j, W j) × (∀ i, S i)) : ℝ) ≤ K^D →
    ∀ (μ : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
      (N : Gauge U) (M : Gauge (∀ i, S i)) (v : X → V → ℝ)
      (u : X → U → ℝ) (w : X → ∀ j, W j → ℝ) (t : X → ∀ i, S i → ℝ),
    Bound A R → N.cost R (K^(c*e)) → M.cost R (K^(c*e)) →
    (∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (∀ j, vnorm (w x j) ≤ 1) ∧ (∀ i, vnorm (t x i) ≤ 1) ∧ M.adm (product (t x)) ∧
        τ ≤ |prodVec (product (w x)) (product (t x)) ⬝ᵥ (A *ᵥ prodVec (v x) (u x))|) →
    ∃ u' : U → ℝ, N.adm u' ∧
      exp (-(K^(e/3))) < μ.prob (fun x => ∃ (w' : ∀ j, W j → ℂ) (t' : ∀ i, S i → ℂ),
        (∀ j, cnorm (w' j) ≤ 1) ∧ (∀ i, cnorm (t' i) ≤ 1) ∧ M.admC (product t') ∧
          τ * (τ/R)^ξ * exp (-C*(D+1)*(1+1/ξ)/e) <
            overlap (productPair (product w') (product t')) (A *ᵥ prodVec (v x) u'))

end LogRank.ScaleJoin
end

-- LogRank.ScaleJoin.Pull
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {P Q V : Type} [Fintype P] [Fintype Q] [Fintype V] {R b : ℝ}
  {M : Gauge Q}

def pull (e : P ≃ Q) (M : Gauge Q) : Gauge P where
  J := M.J
  E := M.E
  B j := (M.B j).submatrix id e

lemma vnorm_comp (e : P ≃ Q) (v : Q → ℝ) : vnorm (v ∘ e) = vnorm v := by
  rw [← cnorm_lift,← cnorm_lift v]
  exact cnorm_comp (lift v) e

lemma cost_pull (e : P ≃ Q) (h : M.cost R b) : (pull e M).cost R b := by
  refine ⟨h.1,?_⟩
  intro (j : M.J) v
  change vnorm ((M.B j).submatrix id e *ᵥ v) ≤ R * vnorm v
  rw [submatrix_mulVec_equiv,Function.comp_id]
  exact (h.2 j _).trans_eq (by rw [vnorm_comp])

lemma adm_pull (e : P ≃ Q) {w : Q → ℝ} (h : M.adm w) : (pull e M).adm (w ∘ e) := by
  refine ⟨(vnorm_comp e w).trans_le h.1,?_⟩
  intro (j : M.J)
  change vnorm ((M.B j).submatrix id e *ᵥ (w ∘ e)) ≤ 1
  rw [submatrix_mulVec_equiv]
  simpa [Function.comp_def] using h.2 j

lemma admC_unpull (e : P ≃ Q) {w : Q → ℂ} (h : (pull e M).admC (w ∘ e)) : M.admC w := by
  refine ⟨(cnorm_comp w e).symm.trans_le h.1,?_⟩
  intro j
  have hj : cnorm (((M.B j).map Complex.ofReal).submatrix id e *ᵥ (w ∘ e)) ≤ 1 := h.2 j
  rw [submatrix_mulVec_equiv] at hj
  simpa [Function.comp_def] using hj

omit [Fintype P] [Fintype Q] in
lemma rows (e : P ≃ Q) (A : Matrix Q V ℝ) (z : V → ℝ) :
    A.submatrix e id *ᵥ z = (A *ᵥ z) ∘ e := rfl

lemma bound_rows (e : P ≃ Q) {A : Matrix Q V ℝ} (h : Bound A R) :
    Bound (A.submatrix e id) R := by
  intro z
  rw [rows,vnorm_comp]
  exact h z

lemma pair_rows (e : P ≃ Q) (A : Matrix Q V ℝ) (z : V → ℝ) (w : Q → ℝ) :
    (w ∘ e) ⬝ᵥ (A.submatrix e id *ᵥ z) = w ⬝ᵥ (A *ᵥ z) :=
  e.sum_comp (fun q => w q * (A *ᵥ z) q)

lemma overlap_rows (e : P ≃ Q) (A : Matrix Q V ℝ) (z : V → ℝ) (w : Q → ℂ) :
    overlap (w ∘ e) (A.submatrix e id *ᵥ z) = overlap w (A *ᵥ z) :=
  congrArg (fun x : ℂ => ‖x‖) (e.sum_comp (fun q => w q * ((A *ᵥ z) q : ℂ)))

end LogRank.ScaleJoin
end

-- LogRank.ScaleJoin.Identity
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {V U H : Type} [Fintype V] [Fintype H] [Fintype U]
  {M : Gauge U} {R b : ℝ}

def highId (H : Type) [Fintype H] (M : Gauge U) : Gauge (H × U) where
  J := M.J
  E j := H × M.E j
  B j := (1 : Mat H) ⊗ₖ M.B j

lemma row_sq (x : H × U → ℝ) :
    vnorm x ^ 2 = ∑ i, vnorm (fun j => x (i,j)) ^ 2 := by
  simp only [vnorm_sq,dotProduct,Fintype.sum_prod_type]

omit [Fintype V] in
lemma row_identity (B : Matrix V U ℝ) (x : H × U → ℝ) (i : H) :
    (fun j => ((1 : Mat H) ⊗ₖ B *ᵥ x) (i,j)) = B *ᵥ fun j => x (i,j) := by
  funext j
  simp [mulVec,dotProduct,Fintype.sum_prod_type,Matrix.one_apply,ite_mul]

lemma bound_id (H : Type) [Fintype H] {B : Matrix V U ℝ} (hr : 0 ≤ R)
    (h : Bound B R) : Bound ((1 : Mat H) ⊗ₖ B) R := by
  intro x
  apply le_of_sq_le_sq _ (mul_nonneg hr (vnorm_nn _))
  rw [row_sq,mul_pow,row_sq x,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [row_identity,← mul_pow]
  exact pow_le_pow_left₀ (vnorm_nn _) (h _) _

lemma cost_id (H : Type) [Fintype H] (hr : 0 ≤ R)
    (h : M.cost R b) : (highId H M).cost R b :=
  ⟨h.1,fun (j : M.J) => bound_id H hr (h.2 j)⟩

lemma adm_id {w : H → ℝ} {t : U → ℝ}
    (hw : vnorm w ≤ 1) (ht : M.adm t) : (highId H M).adm (prodVec w t) := by
  refine ⟨by rw [vnorm_prod]; exact (mul_le_of_le_one_right (vnorm_nn _) ht.1).trans hw,?_⟩
  intro (j : M.J)
  change vnorm (((1 : Mat H) ⊗ₖ M.B j) *ᵥ prodVec w t) ≤ 1
  rw [← cnorm_lift,← opC_lift,lift_pair,opC_kron,opC_one,opC_lift,cnorm_pair,
    cnorm_lift,cnorm_lift]
  exact (mul_le_of_le_one_right (vnorm_nn _) (ht.2 j)).trans hw

lemma admC_id {w : H → ℂ} {t : U → ℂ}
    (h : (highId H M).admC (productPair w t)) : M.admC ((cnorm w : ℂ) • t) := by
  refine ⟨?_,?_⟩
  · rw [cnorm_real_smul,abs_of_nonneg (cnorm_nn _),← cnorm_pair]
    exact h.1
  intro j
  have hj : cnorm (opC ((1 : Mat H) ⊗ₖ M.B j) (pair w t)) ≤ 1 := h.2 j
  rw [opC_kron,opC_one,cnorm_pair] at hj
  rw [mulVec_smul,cnorm_real_smul,abs_of_nonneg (cnorm_nn _)]
  exact hj

end LogRank.ScaleJoin
end

-- LogRank.ScaleJoin.Normalize
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {J : Type} [Fintype J] [DecidableEq J] {W : J → Type} [∀ j, Fintype (W j)]

lemma product_cnorm (w : ∀ j, W j → ℂ) : cnorm (product w) = ∏ j, cnorm (w j) := by
  apply (sq_eq_sq₀ (cnorm_nn _) (prod_nonneg fun _ _ => cnorm_nn _)).mp
  simp only [cnorm_sq,product,norm_prod,← Finset.prod_pow]
  exact (Fintype.prod_sum (fun j a => ‖w j a‖^2)).symm

lemma product_vnorm {w : ∀ j, W j → ℝ} (h : ∀ j, vnorm (w j) ≤ 1) :
    vnorm (product w) ≤ 1 := by
  rw [← cnorm_lift,lift_product,product_cnorm]
  simp only [cnorm_lift]
  exact (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => vnorm_nn _)
    (fun j _ => h j)).trans_eq prod_const_one

lemma extract_scale (w : ∀ j, W j → ℂ) :
    ∃ u : ∀ j, W j → ℂ, (∀ j, cnorm (u j) ≤ 1) ∧
      (cnorm (product w) : ℂ) • product u = product w := by
  let u := fun j => (cnorm (w j) : ℂ)⁻¹ • w j
  refine ⟨u,fun j => ?_,?_⟩
  · simpa [unitDual,cnorm_star,u] using dual_le (star (w j))
  have h (j : J) : (cnorm (w j) : ℂ) • u j = w j := by
    by_cases h0 : cnorm (w j) = 0
    · rw [h0,Complex.ofReal_zero,zero_smul,cnorm_eq_zero.mp h0]
    dsimp only [u]
    rw [smul_smul,mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0),one_smul]
  rw [product_cnorm,Complex.ofReal_prod]
  funext a
  simp only [Pi.smul_apply,smul_eq_mul,product,← prod_mul_distrib]
  exact prod_congr rfl fun j _ => congrFun (h j) (a j)

lemma bounded_factors {w : ∀ j, W j → ℂ} (hw : cnorm (product w) ≤ 1) :
    ∃ u : ∀ j, W j → ℂ, (∀ j, cnorm (u j) ≤ 1) ∧ product u = product w := by
  cases isEmpty_or_nonempty J with
  | inl h => exact ⟨w,fun j => isEmptyElim j,rfl⟩
  | inr h =>
    obtain ⟨i⟩ := h
    obtain ⟨u,hu,he⟩ := extract_scale w
    let c (j : J) : ℝ := if i = j then cnorm (product w) else 1
    refine ⟨fun j => (c j : ℂ) • u j,?_,?_⟩
    · intro j
      have hc : |c j| ≤ 1 := by
        dsimp [c]
        split
        · rwa [abs_of_nonneg (cnorm_nn _)]
        simp
      rw [cnorm_real_smul]
      exact (mul_le_of_le_one_left (cnorm_nn _) hc).trans (hu j)
    have hsum : ∏ j, (c j : ℂ) = (cnorm (product w) : ℂ) := by
      rw [← Complex.ofReal_prod,Fintype.prod_ite_eq i (fun _ => cnorm (product w))]
    refine Eq.trans ?_ he
    funext a
    simp only [product,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,hsum]

end LogRank.ScaleJoin
end

-- LogRank.ScaleJoin.Separate
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {J I : Type} [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]
  {W : J → Type} {S : I → Type} [∀ j, Fintype (W j)] [∀ i, Fintype (S i)]
  {M : Gauge (∀ i, S i)}

lemma separate {w : ∀ j, W j → ℂ} {t : ∀ i, S i → ℂ} {t₀ : ∀ i, S i → ℝ}
    (h₀ : M.adm (product t₀))
    (h : (highId (∀ j, W j) M).admC (productPair (product w) (product t))) :
    ∃ (w' : ∀ j, W j → ℂ) (t' : ∀ i, S i → ℂ),
      (∀ j, cnorm (w' j) ≤ 1) ∧ (∀ i, cnorm (t' i) ≤ 1) ∧ M.admC (product t') ∧
      productPair (product w') (product t') = productPair (product w) (product t) := by
  cases isEmpty_or_nonempty I with
  | inl hI =>
    have hlow : product t = lift (product t₀) := by
      funext a
      simp [product,lift]
    have hw : cnorm (product w) ≤ 1 := by
      have hw' : cnorm (pair (product w) (product t)) ≤ 1 := h.1
      rwa [cnorm_pair,show cnorm (product t) = 1 by simp [product,cnorm],mul_one] at hw'
    obtain ⟨w',hw',he⟩ := bounded_factors hw
    refine ⟨w',t,hw',fun i => isEmptyElim i,hlow.symm ▸ admC_lift h₀,?_⟩
    rw [he]
  | inr hI =>
    obtain ⟨w',hw',he⟩ := extract_scale w
    have hl := admC_id h
    obtain ⟨u,hu⟩ := product_smul (cnorm (product w) : ℂ) t
    rw [← hu] at hl
    obtain ⟨t',ht',ht⟩ := bounded_factors hl.1
    refine ⟨w',t',hw',ht',ht.symm ▸ hl,?_⟩
    rw [ht,hu]
    funext z
    have hm := congrFun he z.1
    simp only [productPair,Pi.smul_apply,smul_eq_mul] at hm ⊢
    rw [← mul_assoc,mul_comm _ (cnorm (product w) : ℂ),hm]

end LogRank.ScaleJoin
end

-- LogRank.ScaleJoin.Sum
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord

variable {I J : Type} {W : J → Type} {S : I → Type}

def slots (W : J → Type) (S : I → Type) : J ⊕ I → Type := Sum.elim W S

abbrev slotsFinite (W : J → Type) [∀ j, Fintype (W j)]
    (S : I → Type) [∀ i, Fintype (S i)] : (k : J ⊕ I) → Fintype (slots W S k)
  | .inl j => inferInstanceAs (Fintype (W j))
  | .inr i => inferInstanceAs (Fintype (S i))

def split (W : J → Type) (S : I → Type) :
    (∀ k, slots W S k) ≃ ((∀ j, W j) × (∀ i, S i)) := Equiv.sumPiEquivProdPi (slots W S)

def join (w : ∀ j, W j → ℝ) (t : ∀ i, S i → ℝ) : (k : J ⊕ I) → slots W S k → ℝ
  | .inl j => w j
  | .inr i => t i

def high (f : ∀ k, slots W S k → ℂ) (j : J) : W j → ℂ := f (.inl j)

def low (f : ∀ k, slots W S k → ℂ) (i : I) : S i → ℂ := f (.inr i)

variable [Fintype I] [Fintype J]

lemma product_join (w : ∀ j, W j → ℝ) (t : ∀ i, S i → ℝ) :
    product (join w t) = prodVec (product w) (product t) ∘ split W S := by
  funext a
  exact Fintype.prod_sum_type (fun k => join w t k (a k))

lemma product_split (f : ∀ k, slots W S k → ℂ) :
    product f = productPair (product (high f)) (product (low f)) ∘ split W S := by
  funext a
  exact Fintype.prod_sum_type (fun k => f k (a k))

local instance {J I : Type} (W : J → Type) [∀ j, Fintype (W j)] (S : I → Type) [∀ i, Fintype (S i)] (k : J ⊕ I) : Fintype (slots W S k) := slotsFinite W S k

abbrev classicalSum (J I : Type) : DecidableEq (J ⊕ I) := Classical.typeDecidableEq _

local instance (J I : Type) : DecidableEq (J ⊕ I) := classicalSum J I

variable [∀ j, Fintype (W j)] [∀ i, Fintype (S i)]
  {M : Gauge (∀ i, S i)}

def observe (W : J → Type) [∀ j, Fintype (W j)] (M : Gauge (∀ i, S i)) :=
  pull (split W S) (highId (∀ j, W j) M)

lemma admit_join {w : ∀ j, W j → ℝ} {t : ∀ i, S i → ℝ}
    (hw : ∀ j, vnorm (w j) ≤ 1) (ht : M.adm (product t)) :
    (observe W M).adm (product (join w t)) := by
  rw [product_join]
  exact adm_pull _ (adm_id (product_vnorm hw) ht)

variable {U : Type} [Fintype U] {r : ℝ}

lemma transfer_split {f : ∀ k, slots W S k → ℂ} {t₀ : ∀ i, S i → ℝ}
    (A : Matrix ((∀ j, W j) × (∀ i, S i)) U ℝ) (z : U → ℝ)
    (h₀ : M.adm (product t₀)) (hf : (observe W M).admC (product f))
    (hr : r < overlap (product f) (A.submatrix (split W S) id *ᵥ z)) :
    ∃ (w' : ∀ j, W j → ℂ) (t' : ∀ i, S i → ℂ),
      (∀ j, cnorm (w' j) ≤ 1) ∧ (∀ i, cnorm (t' i) ≤ 1) ∧ M.admC (product t') ∧
      r < overlap (productPair (product w') (product t')) (A *ᵥ z) := by
  rw [product_split] at hf hr
  rw [overlap_rows] at hr
  obtain ⟨w',t',hw',ht',hm',he⟩ := separate h₀ (admC_unpull _ hf)
  exact ⟨w',t',hw',ht',hm',he.symm ▸ hr⟩

end LogRank.ScaleJoin
end

-- LogRank.ScaleJoin.Main
noncomputable section
namespace LogRank.ScaleJoin
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

local instance {J I : Type} (W : J → Type) [∀ j, Fintype (W j)] (S : I → Type) [∀ i, Fintype (S i)] (k : J ⊕ I) : Fintype (slots W S k) := slotsFinite W S k
local instance (J I : Type) : DecidableEq (J ⊕ I) := classicalSum J I

theorem joined {c C : ℝ} {L : ℕ} (h : Transfer c C L) : Joined c C L := by
  intro X V U I J _ _ _ _ _ W S _ _ K D R e ξ τ
    hk hd hr he he' hξ hξ' hτ hτ' hlog hv hu hdim μ A N M v u w t ha hn hm htest
  have hr₀ : 0 ≤ R := le_trans (by norm_num) hr
  have hs : (2 + D + Fintype.card (J ⊕ I) + 1/e + 1/ξ + log (2*R/τ))^L ≤ log K := by
    rw [Fintype.card_sum,Nat.cast_add,add_comm (Fintype.card J : ℝ),← add_assoc]
    exact hlog
  have hf : (Fintype.card (∀ k, slots W S k) : ℝ) ≤ K^D := by
    rw [Fintype.card_congr (split W S)]
    exact hdim
  have hreal (x) (hx : 0 < μ x) :
      vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (observe W M).adm (product (join (w x) (t x))) ∧
        τ ≤ |product (join (w x) (t x)) ⬝ᵥ
          (A.submatrix (split W S) id *ᵥ prodVec (v x) (u x))| := by
    obtain ⟨h₁,h₂,h₃,_,h₄,h₅⟩ := htest x hx
    refine ⟨h₁,h₂,admit_join h₃ h₄,?_⟩
    rwa [product_join,pair_rows]
  obtain ⟨u',hu',hμ⟩ := h (I := J ⊕ I) (W := slots W S) hk hd hr he he' hξ hξ' hτ hτ'
    hs hv hu hf μ (A.submatrix (split W S) id) N (observe W M) v u
    (fun x => join (w x) (t x)) (bound_rows _ ha) hn (cost_pull _ (cost_id _ hr₀ hm)) hreal
  obtain ⟨x₀,hx₀⟩ := μ.exists_pos
  have h₀ := (htest x₀ hx₀).2.2.2.2.1
  refine ⟨u',hu',hμ.trans_le (μ.prob_mono ?_)⟩
  rintro x ⟨f,hf',ht⟩
  exact transfer_split A (prodVec (v x) u') h₀ hf' ht

end LogRank.ScaleJoin
end

-- LogRank.ScaleAssemble.Margins
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {p q C α : ℝ} {Lr Lp Lt : ℕ}

variable {M : Gauge (∀ i, S i)} {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
  {F : J → Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ} {G : J → Gauge U}
  {t : X → ∀ i, S i → ℝ} {y : U → ℝ} {d : ℝ}

structure Margins (K D R p q ξ τ α c C B d κ Q : ℝ) (Lr Lp Lt : ℕ) : Prop where
  budget : ScaleWeight.Budget K (gaugeRate α) base B D Q (K^α) Lr
  op : R ≤ Q
  tau : 0 < τ
  tau_le : τ ≤ 1
  xi : 0 < ξ
  xi_le : ξ ≤ 1
  prec : 0 < d
  small : 0 < κ
  small_le : κ ≤ 1
  one_cut : R + (R/κ)^4 ≤ κ*Q
  all_cuts : R + q*(R/κ)^4 ≤ Q
  begin_error : q*(2*κ) ≤ τ/4
  end_error : q*(19*κ) ≤ d
  product_size : (2+D+q)^Lp ≤ log K
  transfer_size : (2+D+p+q+1/base+1/(ξ/1000)+log (2*Q/(τ/2)))^Lt ≤ log K
  gauge : log (q+1) + K^(10*gaugeRate α) ≤ K^(c*base)
  condition : Q * (exp (-(K^(base/3))) + q * exp (-(K^(base/2)))) ≤ τ/4
  compose : K^(base/3) + (K^(base/3)+4) + K^(base/8) ≤ K^(base/2)
  accuracy : 6*d ≤ τ/2 * ((τ/2)/Q)^(ξ/1000) *
    exp (-C*(D+1)*(1+1/(ξ/1000))/base)

lemma Margins.transfer_step
    (h : Margins K D R (Fintype.card I) (Fintype.card J) ξ τ α c C B d κ Q Lr Lp Lt)
    (g : ScaleJoin.Joined c C Lt) (hv : (Fintype.card V:ℝ) ≤ K^D)
    (hu : (Fintype.card U:ℝ) ≤ K^D)
    (hi : (Fintype.card ((∀ j, W j) × (∀ i, S i)):ℝ) ≤ K^D)
    (hA : Op A Q) (hN : N.cost Q (K^(c*base))) (hM : M.cost R (K^(10*gaugeRate α)))
    (hs : ∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (∀ j, vnorm (w x j) ≤ 1) ∧ (∀ i, vnorm (t x i) ≤ 1) ∧ M.adm (product (t x)) ∧
      τ/2 ≤ |rawPair A v u w (low t) x|) :
    ∃ y, N.adm y ∧ exp (-(K^(base/3))) < μ.prob (fun x => Detected A M (v x) y d) := by
  have hg : K^(10*gaugeRate α) ≤ K^(c*base) := le_trans
    (le_add_of_nonneg_left (log_nonneg (by simp : (1:ℝ) ≤ Fintype.card J+1))) h.gauge
  obtain ⟨y,hy,he⟩ := g (e := base) (τ := τ/2) (ξ := ξ/1000)
    h.budget.room.two h.budget.one h.budget.size
    (by norm_num [base]) (by norm_num [base])
    (by linarith [h.xi]) (by linarith [h.xi_le]) (by linarith [h.tau])
    (by linarith [h.tau_le]) h.transfer_size hv hu hi μ A N M v u w t hA.bound hN
    (raise_cost hM h.op hg) hs
  refine ⟨y,hy,he.trans_le (μ.prob_mono fun x hx => ?_)⟩
  obtain ⟨f,r,hf,hr,hm,ht⟩ := hx
  exact ⟨f,r,⟨hf,hr,hm⟩,h.accuracy.trans_lt ht⟩

end LogRank.ScaleAssemble
end

-- LogRank.ScaleAssemble.Point
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {p q C α : ℝ} {Lr Lp Lt : ℕ}

variable {M : Gauge (∀ i, S i)} {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
  {F : J → Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ} {G : J → Gauge U}
  {t : X → ∀ i, S i → ℝ} {y : U → ℝ} {d : ℝ}

theorem extract_point
    (h : Margins K D R (Fintype.card I) (Fintype.card J) ξ τ α c C B d κ Q Lr Lp Lt)
    (hreg : Regularization Lr) (hprod : RegularProducts Lp) (htrans : ScaleJoin.Joined c C Lt)
    (hv : (Fintype.card V:ℝ) ≤ K^D) (hu : (Fintype.card U:ℝ) ≤ K^D)
    (hi : (Fintype.card ((∀ j, W j) × (∀ i, S i)):ℝ) ≤ K^D)
    (hA : Op A R) (hN : N.cost R (K^(10*gaugeRate α))) (hM : M.cost R (K^(10*gaugeRate α)))
    (hs : ∀ x, 0 < μ x → vnorm (v x) ≤ 1 ∧ N.adm (u x) ∧
      (∀ j, vnorm (w x j) ≤ 1) ∧ (∀ i, vnorm (t x i) ≤ 1) ∧ M.adm (product (t x)))
    (hr : Regular μ K α v u w t) (hd : τ ≤ |ScaleCuts.discrepancy μ A v u w t|) :
    Goal μ A N M v K d := by
  have hn := output_nonempty h.tau hd
  have hv' : Bdd μ v 1 := fun x hx => (hs x hx).1
  have hu' : ∀ x, 0 < μ x → N.adm (u x) := fun x hx => (hs x hx).2.1
  have hw' : ∀ x, 0 < μ x → ∀ j, vnorm (w x j) ≤ 1 := fun x hx => (hs x hx).2.2.1
  have hs' : Bdd μ (low t) 1 := fun x hx => (hs x hx).2.2.2.2.1
  obtain ⟨F,G,hF⟩ := family h.budget hreg hv' (fun x hx => (hu' x hx).1)
    hw' hs' hr hn hi hu h.small h.small_le hA h.one_cut
  have ha := (hF.op hA).mono h.all_cuts
  have he := hF.signal hd h.begin_error
  obtain ⟨ν,hν,hgood⟩ := hF.condition h.tau (by linarith [h.budget.size]) h.condition
    he hv' hu' hw' hs' ha
  have hg := hF.cost h.budget.room.two h.budget.room.pos h.op hN h.gauge
  have htest (x) (hx : 0 < ν x) := hs x (hν.ac x hx)
  obtain ⟨y,hy,hdet⟩ := h.transfer_step htrans hv hu hi ha hg hM (μ := ν)
    (v := v) (u := u) (w := w) (t := t) (fun x hx =>
      ⟨(htest x hx).1,(hgood x hx).1,(htest x hx).2.2.1,
        (htest x hx).2.2.2.1,(htest x hx).2.2.2.2,(hgood x hx).2⟩)
  obtain ⟨hy',hyG⟩ := (bundle_iff _ _ _).mp hy
  exact hF.finish hprod h.budget.room.two h.budget.one h.product_size hn hi
    h.compose h.prec h.end_error hν hy' hyG hdet

end LogRank.ScaleAssemble
end

-- LogRank.ScalePrice.Data
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

structure Data (D R p q ξ τ : ℝ) : Prop where
  dim : 1 ≤ D
  op : 4 ≤ R
  pnn : 0 ≤ p
  qnn : 0 ≤ q
  xpos : 0 < ξ
  xle : ξ ≤ 1
  tpos : 0 < τ
  tle : τ ≤ 1

def size (D R p q ξ τ : ℝ) := 2+D+p+q+1/ξ+log (2*R/τ)
def penalty (D p q ξ : ℝ) := (D+p+q+1)/ξ
def target (D R p q ξ τ C : ℝ) :=
  τ*(τ/R)^ξ * exp (-C*(D+p+q+1)/ξ)
def tolerance (D R p q ξ τ C : ℝ) :=
  target D R p q ξ τ C / (100*(q+1))
def enlarged (R κ q : ℝ) := 2*(q+1)*(R/κ)^5

namespace Data
variable (h : Data D R p q ξ τ)
include h

lemma rpos : 0 < R := by linarith [h.op]
lemma qpos : 0 < q+1 := by linarith [h.qnn]
lemma inv : 1 ≤ 1/ξ := (one_le_div h.xpos).mpr h.xle
lemma log_nn : 0 ≤ log (R/τ) := log_nonneg ((one_le_div h.tpos).mpr (by linarith [h.op,h.tle]))

lemma neg_log : -log τ ≤ log (R/τ) := by
  rw [log_div h.rpos.ne' h.tpos.ne']
  linarith only [log_nonneg (show 1 ≤ R by linarith [h.op])]

lemma log_mono : log (R/τ) ≤ log (2*R/τ) :=
  log_le_log (div_pos h.rpos h.tpos) (div_le_div_of_nonneg_right
    (by linarith [h.rpos]) h.tpos.le)

lemma weight : D+p+q+1 ≤ penalty D p q ξ := by
  rw [penalty,le_div_iff₀ h.xpos]
  exact mul_le_of_le_one_right (by linarith [h.dim,h.pnn,h.qnn]) h.xle

lemma weight_pos : 0 < penalty D p q ξ := by linarith [h.weight,h.dim,h.pnn,h.qnn]
lemma weight_ge : q+1 ≤ penalty D p q ξ := by linarith [h.weight,h.dim,h.pnn]

lemma size_low : 4 ≤ size D R p q ξ τ := by
  unfold size
  linarith only [h.dim,h.pnn,h.qnn,h.inv,h.log_nn,h.log_mono]

lemma weight_size : penalty D p q ξ ≤ size D R p q ξ τ ^ 2 := by
  rw [penalty,← mul_one_div,sq]
  apply mul_le_mul
  · unfold size
    linarith only [h.inv,h.log_nn,h.log_mono]
  · unfold size
    linarith only [h.dim,h.qnn,h.pnn,h.log_nn,h.log_mono]
  · linarith [h.inv]
  · linarith [h.size_low]

lemma positive (C : ℝ) : 0 < target D R p q ξ τ C := by
  have := h.rpos
  have := h.tpos
  unfold target
  positivity

lemma upper (hc : 0 ≤ C) : target D R p q ξ τ C ≤ τ := by
  have hr : τ/R ≤ 1 := (div_le_one h.rpos).mpr (by linarith [h.op,h.tle])
  have ht := rpow_le_one (div_nonneg h.tpos.le h.rpos.le) hr h.xpos.le
  have hn : -C*(D+p+q+1)/ξ ≤ 0 := by
    rw [neg_mul,neg_div,mul_div_assoc]
    exact neg_nonpos.mpr (mul_nonneg hc h.weight_pos.le)
  have := h.tpos
  have := h.rpos
  exact (mul_le_of_le_one_right (by positivity : 0 ≤ τ*(τ/R)^ξ)
    (exp_le_one_iff.mpr hn)).trans (mul_le_of_le_one_right h.tpos.le ht)

lemma small_pos (C : ℝ) : 0 < tolerance D R p q ξ τ C :=
  div_pos (h.positive _) (mul_pos (by norm_num) h.qpos)

lemma small_le (hc : 0 ≤ C) : tolerance D R p q ξ τ C ≤ 1 :=
  (div_le_one (mul_pos (by norm_num) h.qpos)).mpr
    (by linarith only [h.upper hc,h.tle,h.qnn])

lemma small_loss (C : ℝ) :
    q * (19 * tolerance D R p q ξ τ C) ≤ target D R p q ξ τ C := by
  have he := div_mul_cancel₀ (target D R p q ξ τ C)
    (mul_pos (by norm_num : (0:ℝ) < 100) h.qpos).ne'
  change tolerance D R p q ξ τ C * (100*(q+1)) = _ at he
  nlinarith only [he,h.small_pos C,mul_nonneg h.qnn (h.small_pos C).le]

lemma small_first (hc : 0 ≤ C) :
    q * (2 * tolerance D R p q ξ τ C) ≤ τ/4 := by
  linarith only [h.small_loss C,h.upper hc,h.tpos]

end Data

end LogRank.ScalePrice
end

-- LogRank.ScalePrice.Enlarge
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

lemma all_costs (hR : 4 ≤ R) (hq : 0 ≤ q) (hk : 0 < κ) (hk' : κ ≤ 1) :
    R + (R/κ)^4 ≤ κ * enlarged R κ q ∧
    R + q*(R/κ)^4 ≤ enlarged R κ q ∧ R ≤ enlarged R κ q := by
  have hr : 0 < R := by linarith
  have hx : R ≤ R/κ := (le_div_iff₀ hk).mpr (mul_le_of_le_one_right hr.le hk')
  have hp : R ≤ (R/κ)^4 :=
    hx.trans (le_self_pow₀ (by linarith) (by decide : (4:ℕ) ≠ 0))
  have hb : q+2 ≤ 2*(q+1)*R := by nlinarith only [hR,hq]
  have he : κ * enlarged R κ q = 2*(q+1)*R * (R/κ)^4 := by
    unfold enlarged
    field_simp
  have hl := mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ (R/κ)^4)
  rw [← he] at hl
  have hq' := mul_nonneg hq (show 0 ≤ (R/κ)^4 by positivity)
  have hpos : 0 ≤ enlarged R κ q := by unfold enlarged; positivity
  have hle := mul_le_of_le_one_left hpos hk'
  exact ⟨by linarith only [hl,hp,hq'],by linarith only [hl,hp,hr,hle],
    by linarith only [hl,hp,hr,hle,hq']⟩

namespace Data
variable (h : Data D R p q ξ τ)
include h

lemma log_target (C : ℝ) :
    log (target D R p q ξ τ C) = log τ - ξ * log (R/τ) - C * penalty D p q ξ := by
  have hr := h.rpos
  have ht := h.tpos
  rw [target,log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_rpow (by positivity),
    log_div ht.ne' hr.ne',log_div hr.ne' ht.ne',penalty]
  ring

lemma log_ratio (C : ℝ) :
    log (R / tolerance D R p q ξ τ C) =
      log (R/τ) + ξ * log (R/τ) + C * penalty D p q ξ + log 100 + log (q+1) := by
  have hq := h.qpos
  rw [log_div h.rpos.ne' (h.small_pos C).ne',tolerance,log_div (h.positive C).ne'
    (by positivity),h.log_target,log_mul (by norm_num) hq.ne',
    log_div h.rpos.ne' h.tpos.ne']
  ring

lemma enlarged_pos (C : ℝ) : 0 < enlarged R (tolerance D R p q ξ τ C) q := by
  have hr := h.rpos
  have ht := h.small_pos C
  have hq := h.qpos
  unfold enlarged
  positivity

lemma log_enlarged (hc : 10000 ≤ C) :
    log (2 * enlarged R (tolerance D R p q ξ τ C) q / (τ/2)) ≤
      12 * log (R/τ) + 6*C*penalty D p q ξ := by
  have hr := h.rpos
  have ht := h.tpos
  have hq := h.qpos
  have hx := h.small_pos C
  unfold enlarged
  rw [log_div (by positivity) (by positivity),log_div ht.ne' (by norm_num),
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) hq.ne',log_pow,h.log_ratio]
  push_cast
  linarith only [h.neg_log,h.log_nn,
    mul_le_of_le_one_left h.log_nn h.xle,log_le_sub_one_of_pos hq,
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100),
    mul_le_mul_of_nonneg_right hc h.weight_pos.le,h.weight_ge,h.qnn]

end Data

end LogRank.ScalePrice
end

-- LogRank.ScalePrice.Accuracy
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

def sufficient (A : ℝ) := 10000*(1+A/base)

lemma sufficient_nonneg (ha : 0 ≤ A) (hc : sufficient A ≤ C) : 10000 ≤ C := by
  unfold sufficient at hc
  linarith only [hc,div_nonneg ha (show 0 ≤ base by norm_num [base])]

lemma log_transfer (ht : 0 < τ) (hq : 0 < Q) (A D ξ : ℝ) :
    log (τ/2 * ((τ/2)/Q)^(ξ/1000) * exp (-A*(D+1)*(1+1/(ξ/1000))/base)) =
    log τ - log 2 - (ξ/1000)*log (2*Q/τ) - A/base*((D+1)*(1+1/(ξ/1000))) := by
  rw [log_mul (by positivity) (by positivity),log_exp,
    log_mul (by positivity) (by positivity),log_rpow (by positivity),
    log_div (by positivity) ht.ne',log_mul (by norm_num) hq.ne',
    log_div (by positivity) hq.ne',log_div ht.ne' (by norm_num)]
  ring

namespace Data
variable (h : Data D R p q ξ τ)
include h

lemma entropy_loss :
    (D+1)*(1+1/(ξ/1000)) ≤ 1001 * penalty D p q ξ := by
  have hi : 1/(ξ/1000) = 1000/ξ := by ring
  rw [hi]
  have hg : (D+1)*(1000/ξ) ≤ 1000 * penalty D p q ξ := by
    unfold penalty
    rw [← mul_div_assoc,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h.xpos.le
    linarith only [h.pnn,h.qnn]
  linarith only [hg,h.weight,h.pnn,h.qnn]

lemma accuracy_loss (ha : 0 ≤ A) (hc : sufficient A ≤ C) (hq : 0 < Q)
    (hl : log (2*Q/(τ/2)) ≤ 12*log (R/τ) + 6*C*penalty D p q ξ) :
    6*target D R p q ξ τ C ≤
      τ/2*((τ/2)/Q)^(ξ/1000) * exp (-A*(D+1)*(1+1/(ξ/1000))/base) := by
  have ht := h.tpos
  have hx := h.xpos
  have hp := h.weight_pos
  have hz := h.positive C
  have h₀ := sufficient_nonneg ha hc
  have hb : 0 < base := by norm_num [base]
  have hq' : log (2*Q/τ) ≤ log (2*Q/(τ/2)) :=
    log_le_log (by positivity) (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by linarith only [ht]))
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) hz.ne',h.log_target,log_transfer ht hq]
  have h₁ := mul_le_mul_of_nonneg_left (hq'.trans hl) hx.le
  have h₂ := mul_le_mul_of_nonneg_left h.entropy_loss (div_nonneg ha hb.le)
  have h₃ := mul_le_mul_of_nonneg_right hc hp.le
  have h₄ := mul_le_of_le_one_left (mul_nonneg (show 0 ≤ C by linarith only [h₀]) hp.le) h.xle
  unfold sufficient at h₃
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6),
    log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),h₁,h₂,h₃,h₄,
    mul_nonneg hx.le h.log_nn,h.weight_ge,h.qnn,mul_le_mul_of_nonneg_right h₀ hp.le]

lemma accuracy (ha : 0 ≤ A) (hc : sufficient A ≤ C) :
    let Q := enlarged R (tolerance D R p q ξ τ C) q
    6*target D R p q ξ τ C ≤
      τ/2*((τ/2)/Q)^(ξ/1000) * exp (-A*(D+1)*(1+1/(ξ/1000))/base) :=
  h.accuracy_loss ha hc (h.enlarged_pos C) (h.log_enlarged (sufficient_nonneg ha hc))

end Data

end LogRank.ScalePrice
end

-- LogRank.ScalePrice.Growth
noncomputable section
namespace LogRank.ScalePrice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer ScaleCuts ScaleAssemble

variable {K D R p q ξ τ c A C α B a d κ Q : ℝ} {L Lp Lr Lt : ℕ}

def factor (a C : ℝ) := 40000 + 1/a + 10*C

structure Space (D p q ξ τ a Q B : ℝ) : Prop where
  four : 4 ≤ B
  inv : 1/a ≤ B
  dim : D ≤ B
  count : q ≤ B
  op : log Q ≤ B
  cond : log (2*Q/(τ/2)) ≤ B
  reg : 2+log (2+2)+log (2*D)+1/a ≤ B
  prod : 2+D+q ≤ B
  trans : 2+D+p+q+1/base+1/(ξ/1000)+log (2*Q/(τ/2)) ≤ B

namespace Data
variable (h : Data D R p q ξ τ)
include h

lemma size_bounds :
    2+D+p+q+1/ξ ≤ size D R p q ξ τ ∧ log (R/τ) ≤ size D R p q ξ τ := by
  unfold size
  constructor <;> linarith only [h.log_mono,h.log_nn,h.inv,h.dim,h.qnn,h.pnn]

lemma space (ha : 0 < a) (hc : 10000 ≤ C)
    (hb : factor a C * size D R p q ξ τ ^ 2 ≤ B) :
    Space D p q ξ τ a (enlarged R (tolerance D R p q ξ τ C) q) B := by
  let Q := enlarged R (tolerance D R p q ξ τ C) q
  let u := size D R p q ξ τ
  have hq : 0 < Q := h.enlarged_pos C
  have hu : 4 ≤ u := h.size_low
  have hu' : u ≤ u^2 := le_self_pow₀ (by linarith) (by decide : (2:ℕ) ≠ 0)
  have hinv : 0 < 1/a := by positivity
  have h₁ : 40000*u + 1/a + 10*C*penalty D p q ξ ≤ B := by
    have hn := mul_le_mul_of_nonneg_left h.weight_size (show 0 ≤ 10*C by linarith)
    have hg := le_mul_of_one_le_right hinv.le (show 1 ≤ u^2 by linarith)
    change factor a C * u^2 ≤ B at hb
    unfold factor at hb
    change 10*C*penalty D p q ξ ≤ 10*C*u^2 at hn
    linarith only [hb,hn,hg,hu']
  have h₂ := mul_nonneg (show 0 ≤ C by linarith) h.weight_pos.le
  have h₃ : 2+D+p+q+1/ξ ≤ u := h.size_bounds.1
  have h₄ : log (2*Q/(τ/2)) ≤ 12*u + 6*C*penalty D p q ξ :=
    (h.log_enlarged hc).trans (by unfold u; linarith only [h.size_bounds.2])
  have h₅ : log Q ≤ log (2*Q/(τ/2)) := by
    apply log_le_log hq
    rw [le_div_iff₀ (by linarith [h.tpos] : 0 < τ/2)]
    nlinarith only [hq,h.tle]
  have h₆ : 0 < 2*D := by linarith [h.dim]
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · linarith only [h₁,h₂,hu,hinv]
  · linarith only [h₁,h₂,hu]
  · linarith only [h₁,h₂,h₃,h.inv,h.pnn,h.qnn,hu,hinv]
  · linarith only [h₁,h₂,h₃,h.inv,h.pnn,h.dim,hu,hinv]
  · exact h₅.trans (by linarith only [h₁,h₂,h₄,hu,hinv])
  · change log (2*Q/(τ/2)) ≤ _
    linarith only [h₁,h₂,h₄,hu,hinv]
  · have hx : log (2+2) ≤ 2+2-1 := log_le_sub_one_of_pos (by norm_num)
    have hy : log (2*D) ≤ 2*D-1 := log_le_sub_one_of_pos h₆
    apply le_trans (b := 2 + (2+2-1) + (2*D-1) + 1/a)
    · exact add_le_add (add_le_add (add_le_add le_rfl hx) hy) le_rfl
    have hd : D ≤ u := by linarith only [h₃,h.inv,h.pnn,h.qnn]
    linarith only [h₁,h₂,hd,hu]
  · linarith only [h₁,h₂,h₃,h.inv,h.pnn,hu,hinv]
  · rw [show 1/base = 10000 by norm_num [base],show 1/(ξ/1000) = 1000*(1/ξ) by ring]
    change 2+D+p+q+10000+1000*(1/ξ)+log (2*Q/(τ/2)) ≤ B
    linarith only [h₁,h₂,h₃,h₄,h.pnn,h.qnn,h.dim,hu,hinv]

end Data

theorem exponent (ha : 0 < a) (hc : 10000 ≤ C) (Lr Lp Lt : ℕ) :
    ∃ L₀, ∀ L : ℕ, L₀ ≤ L → ∀ {u K : ℝ}, 4 ≤ u → u^L ≤ log K →
      ∃ B : ℝ, factor a C * u^2 ≤ B ∧ B^16 ≤ log K ∧ B^Lr ≤ log K ∧
        B^Lp ≤ log K ∧ B^Lt ≤ log K := by
  have hf : 1 ≤ factor a C := by unfold factor; linarith [one_div_pos.mpr ha]
  obtain ⟨m,_,hm⟩ := exists_nat_pow_near hf (by norm_num : (1:ℝ) < 2)
  let n := m+1+2
  refine ⟨n*(16+Lr+Lp+Lt),fun L hl u K hu hk => ⟨u^n,?_,?_,?_,?_,?_⟩⟩
  · unfold n
    rw [pow_add]
    exact mul_le_mul_of_nonneg_right (hm.le.trans (pow_le_pow_left₀ (by norm_num)
      (by linarith) _)) (sq_nonneg _)
  all_goals
    rw [← pow_mul]
    apply le_trans _ hk
    exact pow_le_pow_right₀ (by linarith) ((Nat.mul_le_mul_left n (by omega)).trans hl)

end LogRank.ScalePrice
end
