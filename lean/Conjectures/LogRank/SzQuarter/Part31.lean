import Conjectures.LogRank.SzQuarter.Part30

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.ScaleSigns.Bound
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

variable [DecidableEq I] {F : S → Mat I}

lemma power_test {x Q y : ℝ} (hp : 1 ≤ p) (hq : 0 < Q) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x^p ≤ y) : x ≤ Q + y / Q^(p-1) := by
  rcases le_total x Q with h'|h'
  · exact h'.trans (le_add_of_nonneg_right (by positivity))
  have h1 : x * Q^(p-1) ≤ y := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq.le h' (p-1)) hx) ?_
    rwa [← pow_succ',Nat.sub_add_cancel hp]
  exact ((le_div_iff₀ (by positivity)).mpr h1).trans (le_add_of_nonneg_left hq.le)

lemma gram_top (ha : Aᵀ = A) {Q : ℝ} (hp : 1 ≤ p) (hq : 0 < Q) :
    Dom (Aᵀ*A) ((Q + (A^(2*p)).trace / Q^(p-1)) • (1 : Mat I)) := by
  rw [ha]
  obtain ⟨e,x,rfl⟩ := diag ha
  rw [op_pow,e.op_mul,e.op_trace,← e.op_one,e.op_scale]
  apply e.op_dom
  intro i
  simp only [mul_one,← sq]
  apply power_test hp hq (sq_nonneg _)
  · exact sum_nonneg fun j _ => (even_two_mul p).pow_nonneg _
  rw [← pow_mul]
  exact single_le_sum (fun j _ => (even_two_mul p).pow_nonneg (x j)) (mem_univ i)

theorem symmetric_bound (hf : ∀ s, (F s)ᵀ = F s) (hc : 0 < c)
    (hd : Dom (∑ s, (F s)^2) (c • (1 : Mat I))) (hp : 1 ≤ p)
    (hi : (Fintype.card I : ℝ) ≤ 4^p) :
    ∃ B : (S → Bool) → ℝ, (∀ b, 0 ≤ B b ∧ Dom ((series F b)ᵀ * series F b) (B b • (1 : Mat I))) ∧
      (signs S).E B ≤ 32*p*c := by
  let Q := (16:ℝ)*p*c
  have hq : 0 < Q := by unfold Q; positivity
  refine ⟨fun b => Q + ((series F b)^(2*p)).trace / Q^(p-1),fun b =>
    ⟨add_nonneg hq.le (div_nonneg
      (even_psd (series_symm hf b) (even_two_mul p)).trace_nonneg (by positivity)),
      gram_top (series_symm hf b) hp hq⟩,?_⟩
  have hm : moment F p ≤ Q^p := by
    refine (moment_bound hf hc.le hd p).trans ((mul_le_mul_of_nonneg_right hi
      (by positivity)).trans ?_)
    rw [← mul_pow]
    exact le_of_eq (congrArg (·^p) (by unfold Q; ring))
  have hu : moment F p / Q^(p-1) ≤ Q := by
    rw [div_le_iff₀ (by positivity),← pow_succ',Nat.sub_add_cancel hp]
    exact hm
  simp only [div_eq_mul_inv,Law.E_add,Law.E_const,Law.E_mul_right]
  rw [← div_eq_mul_inv]
  exact (add_le_add le_rfl hu).trans (le_of_eq (by unfold Q; ring))

end LogRank.ScaleSigns
end

-- LogRank.ScaleSigns.Rectangular
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

open ScaleModel
variable {F : S → Matrix I J ℝ}

def dilate (A : Matrix I J ℝ) := fromBlocks 0 A Aᵀ 0

omit [Fintype I] [Fintype J] in
lemma dilate_symm (A : Matrix I J ℝ) : (dilate A)ᵀ = dilate A := by
  simp [dilate,fromBlocks_transpose]

lemma energy (A : Matrix I J ℝ) (x : I ⊕ J → ℝ) :
    quad (dilate A ^ 2) x =
      (A *ᵥ (x ∘ Sum.inr)) ⬝ᵥ (A *ᵥ (x ∘ Sum.inr)) +
      (Aᵀ *ᵥ (x ∘ Sum.inl)) ⬝ᵥ (Aᵀ *ᵥ (x ∘ Sum.inl)) := by
  rw [show dilate A ^ 2 = (dilate A)ᵀ * dilate A by rw [dilate_symm,sq],quad_gram]
  simp [dilate,fromBlocks_mulVec,sumElim_dotProduct_sumElim]

def SquareSum (F : S → Matrix I J ℝ) (c : ℝ) :=
  ∀ v, ∑ s, vnorm (F s *ᵥ v)^2 ≤ c * vnorm v^2

lemma dilated_dom (hf : SquareSum F c) (ht : SquareSum (fun s => (F s)ᵀ) c) :
    Dom (∑ s, (dilate (F s))^2) (c • (1 : Mat (I ⊕ J))) := by
  intro x
  have h := add_le_add (hf (x ∘ Sum.inr)) (ht (x ∘ Sum.inl))
  have he : x ⬝ᵥ x = (x ∘ Sum.inr) ⬝ᵥ (x ∘ Sum.inr) + (x ∘ Sum.inl) ⬝ᵥ (x ∘ Sum.inl) := by
    rw [add_comm]
    simp [dotProduct,Fintype.sum_sum_type]
  simp only [quad_sum,quad_smul,quad_one,energy,Finset.sum_add_distrib,he,mul_add]
  simpa only [vnorm_sq] using h

omit [Fintype I] [Fintype J] in
lemma series_dilate (b : S → Bool) :
    series (fun s => dilate (F s)) b = dilate (series F b) := by
  ext (i|i) (j|j) <;> simp [series,dilate,Matrix.sum_apply]

lemma restrict_dilation {B : Matrix I J ℝ} (hc : 0 ≤ c)
    (hd : Dom ((dilate B)ᵀ * dilate B) (c • (1 : Mat (I ⊕ J)))) :
    Op B (√c) := by
  refine ⟨sqrt_nonneg _,fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg (sqrt_nonneg _) (vnorm_nn _)),mul_pow,sq_sqrt hc,vnorm_sq]
  have h := hd (Sum.elim 0 v)
  rw [quad_gram,quad_smul,quad_one] at h
  simpa [dilate,fromBlocks_mulVec,sumElim_dotProduct_sumElim] using h

theorem khintchine (hc : 0 < c) (hf : SquareSum F c)
    (ht : SquareSum (fun s => (F s)ᵀ) c)
    (hp : 1 ≤ p) (hi : (Fintype.card I : ℝ) + Fintype.card J ≤ 4^p) :
    ∃ B : (S → Bool) → ℝ, (∀ b, 0 ≤ B b ∧ Op (series F b) (√(B b))) ∧
      (signs S).E B ≤ 32*p*c := by
  obtain ⟨B,h,hb⟩ := symmetric_bound (F := fun s => dilate (F s))
    (fun _ => dilate_symm _) hc (dilated_dom hf ht) hp
    (by simpa only [Fintype.card_sum,Nat.cast_add] using hi)
  refine ⟨B,fun b => ⟨(h b).1,restrict_dilation (h b).1 ?_⟩,hb⟩
  simpa only [series_dilate] using (h b).2

end LogRank.ScaleSigns
end

-- LogRank.ScaleSigns.Mixed
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

open ScaleModel ScaleTransfer
variable {X : Type} [Fintype X] {μ ν : Law X}
  {u : X → J → ℝ} {v : X → I → ℝ} {M : Matrix I J ℝ} {a K δ : ℝ}

lemma op_unit (h : Op M r) : ∃ A, Op A 1 ∧ M = r • A := by
  rcases h.nn.eq_or_lt with he|he
  · subst r
    refine ⟨0,(Op.zero _ _).mono zero_le_one,?_⟩
    rw [zero_smul]
    apply Matrix.mulVec_injective
    funext z
    rw [zero_mulVec]
    exact vnorm_eq_zero.mp (le_antisymm (by simpa using h.apply z) (vnorm_nn _))
  · refine ⟨r⁻¹ • M,?_,by rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]⟩
    simpa only [inv_mul_cancel₀ he.ne'] using h.scale (inv_pos.mpr he).le

def test (M : Matrix I J ℝ) (v : X → I → ℝ) (u : X → J → ℝ) (x : X) :=
  v x ⬝ᵥ (M *ᵥ u x)

lemma test_bound (h : Op M r) (hv : Bdd μ v 1) (hu : Bdd μ u 1) (x) (hx : 0 < μ x) :
    |test M v u x| ≤ r := by
  have hh : Bdd μ (fun y => M *ᵥ u y) r := fun y hy => by simpa using h.eval (hu y hy)
  simpa only [test,one_mul] using hv.dot hh x hx

lemma mixed_abs (hk : 2 ≤ K) (hd : 0 < δ) (ha : δ ≤ a) (hs : 192/δ ≤ log K)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hm : Mixed μ K a v u)
    (hg : Change μ ν (K^(a-δ))) (h : Op M r) :
    ν.E (fun x => |test M v u x - μ.E (test M v u)|) ≤ r * (2*K^(-δ/3)) := by
  obtain ⟨A,hA,rfl⟩ := op_unit h
  have ht : Tails μ K a (test A v u) := hm A hA.small
  have hb := ht.stable_abs (fun x hx => (test_bound hA hv hu x hx).trans (by norm_num))
    hk hd ha hs hg
  have he : test (r • A) v u = fun x => r * test A v u x := by
    funext x
    rw [test,smul_mulVec,dotProduct_smul,smul_eq_mul]
    rfl
  simp only [he,Law.E_mul_left,← mul_sub,abs_mul,abs_of_nonneg h.nn]
  exact mul_le_mul_of_nonneg_left hb h.nn

lemma mixed_square (hk : 2 ≤ K) (ha : 0 < a) (hs : 192/a ≤ log K)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hm : Mixed μ K a v u) (h : Op M r) :
    μ.E (fun x => (test M v u x - μ.E (test M v u))^2) ≤ 4*K^(-a/3) * r^2 := by
  have ht := mixed_abs hk ha le_rfl hs hv hu hm
    (shift_zero μ (by rw [sub_self,rpow_zero]; norm_num)) h
  have hh := (μ.abs_E_le _).trans (μ.E_le_of_forall_le (test_bound h hv hu))
  have hr := h.nn
  calc
    _ ≤ μ.E (fun x => 2*r*|test M v u x - μ.E (test M v u)|) := by
      refine μ.E_mono fun x hx => ?_
      rw [← sq_abs,sq]
      exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans
        (by linarith only [hh,test_bound h hv hu x hx])) (abs_nonneg _)
    _ ≤ _ := by
      rw [Law.E_mul_left]
      exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2*r)).trans_eq (by ring)

end LogRank.ScaleSigns
end

-- LogRank.ScaleSigns.Variance
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

open ScaleModel ScaleTransfer
variable {X : Type} [Fintype X] {μ : Law X} {F : S → Matrix I J ℝ}
  {u : X → J → ℝ} {v : X → I → ℝ} {a K : ℝ}

def block (F : S → Matrix I J ℝ) (u : J → ℝ) (v : I → ℝ) (s : S) :=
  v ⬝ᵥ (F s *ᵥ u)

def combine (F : S → Matrix I J ℝ) (z : S → ℝ) : Matrix I J ℝ :=
  ∑ s, z s • F s

lemma block_dot (F : S → Matrix I J ℝ) (u : J → ℝ) (v : I → ℝ) (z : S → ℝ) :
    block F u v ⬝ᵥ z = v ⬝ᵥ (combine F z *ᵥ u) := by
  rw [dotProduct_comm,combine,sum_mulVec,dotProduct_sum]
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul]
  rfl

lemma sign_energy (f : S → ℝ) :
    vnorm f ^ 2 = (signs S).E (fun b => (f ⬝ᵥ (fun s => coin s b))^2) := by
  rw [vnorm_sq]
  simp_rw [dotProduct_comm f (fun s => coin s _),dotProduct]
  rw [E_square]
  simp only [sq]

lemma block_energy (μ : Law X) (F : S → Matrix I J ℝ) (u : X → J → ℝ) (v : X → I → ℝ) :
    let f := fun x => block F (u x) (v x)
    μ.E (fun x => vnorm (f x - mean μ f)^2) =
      (signs S).E (fun b =>
        μ.E (fun x => (test (series F b) v u x - μ.E (test (series F b) v u))^2)) := by
  dsimp only
  simp only [sign_energy,sub_dotProduct,mean_dot,block_dot]
  rw [Law.E_comm]
  rfl

theorem block_variance (hk : 2 ≤ K) (ha : 0 < a) (hs : 192/a ≤ log K)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hm : Mixed μ K a v u)
    (hc : 0 < c) (hf : SquareSum F c) (ht : SquareSum (fun s => (F s)ᵀ) c)
    (hp : 1 ≤ p) (hi : (Fintype.card I : ℝ) + Fintype.card J ≤ 4^p) :
    let f := fun x => block F (u x) (v x)
    μ.E (fun x => vnorm (f x - mean μ f)^2) ≤ 128*p*c*K^(-a/3) := by
  obtain ⟨B,hb,he⟩ := khintchine hc hf ht hp hi
  dsimp only
  rw [block_energy μ F u v]
  calc
    _ ≤ (signs S).E (fun b => 4*K^(-a/3) * B b) := by
      refine Law.E_mono _ fun b _ => ?_
      simpa only [Real.sq_sqrt (hb b).1] using mixed_square hk ha hs hv hu hm (hb b).2
    _ ≤ _ := by
      have : 0 < K := by linarith
      rw [Law.E_mul_left]
      exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*K^(-a/3))).trans_eq (by ring)

end LogRank.ScaleSigns
end

-- LogRank.ScaleSlice.Direction
noncomputable section
namespace LogRank.ScaleSlice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleCuts ScaleSigns

variable {X I J S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype S]
  {μ ν : Law X} {u : X → J → ℝ} {v : X → I → ℝ} {F : S → Matrix I J ℝ}
  {a K D B R c b p T : ℝ} {n L : ℕ}

def Bounded (F : S → Matrix I J ℝ) (R : ℝ) :=
  ∀ z : S → ℝ, vnorm z ≤ 1 → Op (combine F z) R

lemma direction (f : S → ℝ) : ∃ z, vnorm z ≤ 1 ∧ f ⬝ᵥ z = vnorm f := by
  obtain ⟨z,hz,he⟩ := unit_direction f
  refine ⟨z,hz,?_⟩
  rcases (vnorm_nn f).eq_or_lt with hf|hf
  · rw [vnorm_eq_zero.mp hf.symm,zero_dotProduct,vnorm_zero]
  apply mul_left_cancel₀ hf.ne'
  rw [← smul_eq_mul,← dotProduct_smul,← he,← sq,vnorm_sq]

lemma mean_large {f : X → S → ℝ}
    (h : ∀ x, 0 < μ x → 8 ≤ vnorm (f x))
    (hv : μ.E (fun x => vnorm (f x - mean μ f)^2) ≤ 1) :
    7 ≤ vnorm (mean μ f) := by
  have hm : 8 ≤ μ.E (fun x => vnorm (f x - mean μ f) + vnorm (mean μ f)) := by
    conv_lhs => rw [← μ.E_const 8]
    refine μ.E_mono fun x hx => (h x hx).trans ?_
    simpa only [sub_add_cancel] using vnorm_add (f x - mean μ f) (mean μ f)
  have hs : μ.E (fun x => vnorm (f x - mean μ f)) ≤ 1 :=
    le_of_sq_le_sq (by rw [one_pow]; exact (E_square μ _).trans hv) zero_le_one
  rw [Law.E_add,Law.E_const] at hm
  linarith only [hm,hs]

lemma tail_bound {f : X → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ x, 0 < μ x → f x ≤ R) :
    μ.E f ≤ M + R * μ.prob (fun x => M < f x) := by
  rw [Law.prob_E,← Law.E_mul_left,← μ.E_const M,← Law.E_add]
  simp only [Law.E_const]
  apply μ.E_mono
  intro x hx
  split
  · rw [mul_one]
    exact (hf x hx).trans (le_add_of_nonneg_left hM)
  next hn => rw [mul_zero,add_zero]; exact le_of_not_gt hn

lemma direction_hit (h : Change μ ν b) (hr : 0 < R) (hf : Bounded F R)
    (hc : R * (exp b * p) ≤ 1)
    (hu : Bdd ν u 1) (hv : Bdd ν v 1)
    (hg : ∀ x, 0 < ν x → 8 ≤ vnorm (block F (u x) (v x)))
    (he : let f := fun x => block F (u x) (v x)
          ν.E (fun x => vnorm (f x - mean ν f)^2) ≤ 1) :
    ∃ z, vnorm z ≤ 1 ∧ p < μ.prob (fun x => 5 < vnorm (combine F z *ᵥ u x)) := by
  let f := fun x => block F (u x) (v x)
  obtain ⟨z,hz,hd⟩ := direction (mean ν f)
  let g := fun x => vnorm (combine F z *ᵥ u x)
  have hb : ∀ x, 0 < ν x → g x ≤ R := fun x hx => by
    simpa only [mul_one] using (hf z hz).eval (hu x hx)
  have hl : 7 ≤ ν.E g := by
    refine (mean_large hg he).trans ?_
    rw [← hd,mean_dot]
    refine ν.E_mono fun x hx => ?_
    rw [show f x = _ from rfl,block_dot]
    exact (le_abs_self _).trans ((dot_bound _ _).trans
      (mul_le_of_le_one_left (vnorm_nn _) (hv x hx)))
  refine ⟨z,hz,?_⟩
  by_contra! hn
  have hh := mul_le_mul_of_nonneg_left ((h.prob (fun x => 5 < g x)).trans
    (mul_le_mul_of_nonneg_left hn (exp_pos _).le)) hr.le
  have ht := tail_bound (by norm_num : (0:ℝ) ≤ 5) hb
  linarith only [ht,hl,hh.trans hc]

end LogRank.ScaleSlice
end

-- LogRank.ScaleSlice.Size
noncomputable section
namespace LogRank.ScaleSlice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleCuts ScaleSigns

variable {X I J S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype S]
  {μ ν : Law X} {u : X → J → ℝ} {v : X → I → ℝ} {F : S → Matrix I J ℝ}
  {a K D B R c b p T : ℝ} {n L : ℕ}

lemma order_choice (h : Room K a B) (hD : 1 ≤ D) (hd : D ≤ B) :
    ∃ n : ℕ, 1 ≤ n ∧ 2*K^D ≤ 4^n ∧ 128*(n:ℝ) ≤ (K^(a/64))^2 := by
  have hk : 0 < K := by linarith [h.two]
  have hl : 1 ≤ log K := by linarith [h.four,h.log_ge]
  have hb : 1 ≤ B * log K := one_le_mul_of_one_le_of_one_le (by linarith [h.four]) hl
  have hf : 1 ≤ log 4 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at hh
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num at *
    linarith
  let n := ⌈2*B*log K⌉₊
  have hn : 2*B*log K ≤ n := Nat.le_ceil _
  refine ⟨n,by exact_mod_cast (by linarith : (1:ℝ) ≤ n),?_,?_⟩
  · rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_rpow hk,log_pow]
    linarith only [hb,hn,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
      mul_le_mul_of_nonneg_right hd (by linarith : 0 ≤ log K),
      le_mul_of_one_le_right (Nat.cast_nonneg n) hf]
  · have hg := h.growth
    have ht : 4 ≤ K^(a/64) := by linarith
    have hn' : (n:ℝ) < 2*B*log K+1 := Nat.ceil_lt_add_one (by linarith)
    nlinarith only [hg,hb,hn',ht]

lemma small_ratio (h : Room K a B) (hR : 0 < R) (hr : log R ≤ B) :
    R ≤ K^(a/64) := by
  have hk : 0 < K := by linarith [h.two]
  rw [← log_le_log_iff hR (by positivity),log_rpow hk]
  linarith only [h.four,h.exponent,hr]

lemma variance_small (h : Room K a B) (hr : 0 < R) (hr' : log R ≤ B)
    (ht : 1 ≤ T) (ht' : T ≤ K^(a/64)) (hn : 128*(n:ℝ) ≤ (K^(a/64))^2) :
    128*(n:ℝ)*(R*T)^2*K^(-a/3) ≤ 1 := by
  have hk : 0 < K := by linarith [h.two]
  have hh := small_ratio h hr hr'
  have ht₀ : 0 < T := by linarith
  rw [show -a/3 = -(a/3) by ring,rpow_neg hk.le,← div_eq_mul_inv,
    div_le_one (by positivity)]
  calc
    _ ≤ (K^(a/64))^2 * (K^(a/64)*K^(a/64))^2 := by gcongr
    _ = (K^(a/64))^6 := by ring
    _ ≤ _ := by
      rw [← rpow_mul_natCast hk.le]
      exact rpow_le_rpow_of_exponent_le (by linarith [h.two])
        (by push_cast; linarith [h.pos])

lemma cost_small (h : Room K a B) (hr : 0 < R) (hr' : log R ≤ B) :
    R * (exp (K^(2*a)) * exp (-(K^(3*a)))) ≤ 1 := by
  have hk : 0 < K := by linarith [h.two]
  have h₁ := h.ge (show a/64 ≤ a by linarith [h.pos])
  have h₂ := h.ge (show a/64 ≤ 2*a by linarith [h.pos])
  have h₃ : K^(3*a) = K^(2*a) * K^a := by
    rw [← rpow_add hk,show 2*a+a = 3*a by ring]
  rw [← log_le_log_iff (by positivity) zero_lt_one,log_one,
    log_mul hr.ne' (by positivity),← exp_add,log_exp,h₃]
  nlinarith only [h.four,hr',h₂,mul_le_mul_of_nonneg_left
    (show 2 ≤ K^a by linarith only [h₁,h.four]) (by positivity : 0 ≤ K^(2*a))]

lemma log_margin (h : Room K a B) : 192/a ≤ log K := by
  rw [div_le_iff₀ h.pos]
  linarith only [h.four,h.exponent]

end LogRank.ScaleSlice
end

-- LogRank.ScaleSlice.Response
noncomputable section
namespace LogRank.ScaleSlice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleCuts ScaleSigns

variable {X I J S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype S]
  {μ ν : Law X} {u : X → J → ℝ} {v : X → I → ℝ} {F : S → Matrix I J ℝ}
  {a K D B R c b p T : ℝ} {n L : ℕ}

structure Setting (F : S → Matrix I J ℝ) (K a B D R T : ℝ) (L : ℕ) : Prop where
  room : Room K a B
  a_small : 2*a ≤ 1
  one : 1 ≤ D
  dim : D ≤ B
  size : 4 ≤ R
  log_le : log R ≤ B
  lower : 1 ≤ T
  upper : T ≤ K^(a/64)
  ran : (Fintype.card I : ℝ) ≤ K^D
  dom : (Fintype.card J : ℝ) ≤ K^D
  margin : (2 + log (2+2) + log (2*D) + 1/a)^L ≤ log K
  bounded : Bounded F R
  left : SquareSum F ((R*T)^2)
  right : SquareSum (fun s => (F s)ᵀ) ((R*T)^2)

namespace Setting
variable (h : Setting F K a B D R T L)

include h in
lemma pair (g : Regularization L) (hu : Bdd μ u 1) (hv : Bdd μ v 1) :
    ∃ ν : Law X, Change μ ν (K^(2*a)) ∧ Mixed ν K a v u := by
  let U : Bool → Type := Bool.rec (motive := fun _ => Type) I J
  let finU : ∀ i : Bool, Fintype (U i) := Bool.rec (motive := fun i => Fintype (U i))
    (inferInstanceAs (Fintype I)) (inferInstanceAs (Fintype J))
  let w : ∀ i, X → U i → ℝ := Bool.rec (motive := fun i => X → U i → ℝ) v u
  have hc : ∀ i : Bool, (Fintype.card (U i) : ℝ) ≤ K^D := by
    intro i
    cases i
    · exact h.ran
    · exact h.dom
  have hw : ∀ (i : Bool) x, 0 < μ x → vnorm (w i x) ≤ 2 := by
    intro i x hx
    cases i
    · exact (hv x hx).trans (by norm_num)
    · exact (hu x hx).trans (by norm_num)
  have hs : (2+log (2+(Fintype.card Bool:ℝ)) + log (2*D) + 1/(2*a-a))^L ≤ log K := by
    rw [Fintype.card_bool,Nat.cast_ofNat,show 2*a-a = a by ring]
    exact h.margin
  obtain ⟨ν,hν,_,hm,_⟩ := g (V := U) h.room.two h.one h.room.pos (by linarith [h.room.pos])
    h.a_small hs hc μ w hw
  exact ⟨ν,hν,hm false true⟩

include h in
lemma response (g : Regularization L) (hu : Bdd μ u 1) (hv : Bdd μ v 1)
    (hg : ∀ x, 0 < μ x → 8 ≤ vnorm (block F (u x) (v x))) :
    ∃ z, vnorm z ≤ 1 ∧ exp (-(K^(3*a))) <
      μ.prob (fun x => 5 < vnorm (combine F z *ᵥ u x)) := by
  obtain ⟨ν,hν,hm⟩ := h.pair g hu hv
  obtain ⟨n,hn,hc,hn'⟩ := order_choice h.room h.one h.dim
  have hi : (Fintype.card I : ℝ) + Fintype.card J ≤ 4^n :=
    (add_le_add h.ran h.dom).trans (by rwa [← two_mul])
  have hr : 0 < R := by linarith [h.size]
  have ht : 0 < T := by linarith [h.lower]
  have hu' : Bdd ν u 1 := fun x hx => hu x (hν.ac x hx)
  have hv' : Bdd ν v 1 := fun x hx => hv x (hν.ac x hx)
  refine direction_hit hν hr h.bounded (cost_small h.room hr h.log_le) hu' hv'
    (fun x hx => hg x (hν.ac x hx)) ?_
  exact (block_variance h.room.two h.room.pos (log_margin h.room) hv' hu' hm (by positivity)
    h.left h.right hn hi).trans (variance_small h.room hr h.log_le h.lower h.upper hn')

end Setting

end LogRank.ScaleSlice
end

-- LogRank.ScaleSlice.Cover
noncomputable section
namespace LogRank.ScaleSlice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleCuts ScaleSigns

variable {X I J S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype S]
  {μ ν : Law X} {u : X → J → ℝ} {v : X → I → ℝ} {F : S → Matrix I J ℝ}
  {a K D B R c b p T : ℝ} {n L : ℕ}

def Violates (F : S → Matrix I J ℝ) (u : J → ℝ) :=
  vnorm u ≤ 1 ∧ ∃ v, vnorm v ≤ 1 ∧ 8 < vnorm (block F u v)

lemma nearby {M : Matrix I J ℝ} {x y : J → ℝ}
    (h : Op M R) (hy : R * vnorm (y-x) ≤ 1) :
    vnorm (M *ᵥ y) ≤ vnorm (M *ᵥ x) + 1 := by
  have ht := add_le_add le_rfl ((h.apply _).trans hy) (a := vnorm (M *ᵥ x))
  simpa only [Matrix.mulVec_sub,add_sub_cancel] using
    (vnorm_add _ _).trans ht

theorem Setting.cover (h : Setting F K a B D R T L) (g : Regularization L) :
    ∃ P : Finset (S → ℝ), (P.card:ℝ) ≤ exp (K^(9*a)) ∧ (∀ z ∈ P, vnorm z ≤ 1) ∧
      ∀ y, vnorm y ≤ 1 → (∀ z ∈ P, vnorm (combine F z *ᵥ y) ≤ 4) →
        ∀ t, vnorm t ≤ 1 → vnorm (block F y t) ≤ 8 := by
  have hr : 0 < R := by linarith [h.size]
  have ha := h.room.pos
  have he : Room K (9*a) B :=
    ⟨h.room.two,by positivity,h.room.four,
      (one_div_le_one_div_of_le ha (by linarith)).trans h.room.inv,h.room.ample⟩
  obtain ⟨Z,_,w,hcard,hw,hn⟩ := net hr (Violates F) (fun _ hh => hh.1)
  choose t ht hlarge using fun i => (hw i).2
  let p := exp (-(K^(3*a)))
  have hd : Responds (fun z => vnorm z ≤ 1)
      (fun i z => 5 < vnorm (combine F z *ᵥ w i)) p := by
    intro A hA
    exact h.response (μ := Law.uniform A) (u := fun i => w i.val) (v := fun i => t i.val)
      g (fun i _ => (hw _).1) (fun i _ => ht _) (fun i _ => (hlarge _).le)
  have hs : ((univ : Finset Z).card:ℝ) < exp ((⌊exp (K^(9*a))⌋₊:ℝ) * p) := by
    rw [card_univ]
    apply lt_of_le_of_lt (Nat.cast_le.mpr hcard)
    rw [Nat.cast_pow]
    simpa only [show 9*a/3 = 3*a by ring] using he.grid h.one h.dim h.size h.log_le h.dom
  obtain ⟨P,hP,hz,hit⟩ := hitting hd _ _ hs
  refine ⟨P,(Nat.cast_le.mpr hP).trans (Nat.floor_le (exp_pos _).le),hz,?_⟩
  intro y hy hp v hv
  by_contra! hh
  obtain ⟨i,hi⟩ := hn y ⟨hy,v,hv,hh⟩
  obtain ⟨z,hm,hl⟩ := hit i (mem_univ _)
  linarith only [hl,nearby (h.bounded z (hz z hm)) hi,hp z hm]

end LogRank.ScaleSlice
end

-- LogRank.ScaleSlice.Gauge
noncomputable section
namespace LogRank.ScaleSlice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleTransfer ScaleCuts ScaleSigns

variable {X I J S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype S]
  {μ ν : Law X} {u : X → J → ℝ} {v : X → I → ℝ} {F : S → Matrix I J ℝ}
  {a K D B R c b p T : ℝ} {n L : ℕ}

def Cheap (μ : Law X) (u : X → J → ℝ) (K a b R : ℝ) (N : Gauge J) : Prop :=
  (Fintype.card N.J : ℝ) ≤ exp (K^(9*a)) ∧ (∀ i, Bound (N.B i) R) ∧
    μ.prob (fun x => ¬ N.adm (u x)) ≤ exp (-(K^(b/2)))

def tests (F : S → Matrix I J ℝ) (P : Finset (S → ℝ)) : Gauge J where
  J := P
  E := fun _ => I
  B := fun z => (1/4:ℝ) • combine F z.val

lemma tests_iff (P : Finset (S → ℝ)) (y : J → ℝ) :
    (tests F P).adm y ↔ vnorm y ≤ 1 ∧ ∀ z ∈ P, vnorm (combine F z *ᵥ y) ≤ 4 := by
  rw [Gauge.adm]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro hh z hz
    have h := hh ⟨z,hz⟩
    change vnorm (((1/4:ℝ) • combine F z) *ᵥ y) ≤ 1 at h
    rw [smul_mulVec,vnorm_scale,abs_of_pos (by norm_num : (0:ℝ) < 1/4)] at h
    linarith only [h]
  · intro hh z
    change vnorm (((1/4:ℝ) • combine F z.val) *ᵥ y) ≤ 1
    rw [smul_mulVec,vnorm_scale,abs_of_pos (by norm_num : (0:ℝ) < 1/4)]
    linarith only [hh z.val z.property]

lemma single_test {A : Matrix I J ℝ} (ha : Op A R) (hr : 0 < R)
    (hu : Scalar μ K b u) (he : μ.E (fun x => vnorm (A *ᵥ u x)^2) ≤ 1) :
    μ.prob (fun x => 4 < vnorm (A *ᵥ u x)) ≤ 2 * exp (-(K^b) * (1/R^2)^2) := by
  let P := (1/R^2) • (Aᵀ*A)
  have hp : Small P := by
    have h := (ha.transpose.comp ha).scale (by positivity : 0 ≤ 1/R^2)
    rw [← sq,one_div,inv_mul_cancel₀ (by positivity)] at h
    simpa only [P,one_div] using h.small
  have heq (x) : quad P (u x) = 1/R^2 * vnorm (A *ᵥ u x)^2 := by
    rw [show P = _ from rfl,quad_smul,quad_gram,vnorm_sq]
  have hh := hu P hp (1/R^2) (by positivity)
  simp only [heq,Law.E_mul_left] at hh
  refine le_trans (μ.prob_mono fun x hx => ?_) hh
  apply lt_of_lt_of_le _ (le_abs_self _)
  rw [← mul_sub]
  exact lt_mul_of_one_lt_right (by positivity) (by nlinarith)

theorem Setting.gauge (h : Setting F K a B D R T L) (g : Regularization L)
    (hb : 36*a ≤ b) (hu : Bdd μ u 1) (hs : Scalar μ K b u)
    (he : ∀ z, vnorm z ≤ 1 → μ.E (fun x => vnorm (combine F z *ᵥ u x)^2) ≤ 1) :
    ∃ N : Gauge J, Cheap μ u K a b R N ∧
      ∀ y, N.adm y → ∀ t, vnorm t ≤ 1 → vnorm (block F y t) ≤ 8 := by
  obtain ⟨P,hc,hz,hh⟩ := h.cover g
  have hr : 0 < R := by linarith [h.size]
  have ha := h.room.pos
  have hm : Room K b B := ⟨h.room.two,by linarith,h.room.four,
    (one_div_le_one_div_of_le ha (by linarith)).trans h.room.inv,h.room.ample⟩
  refine ⟨tests F P,⟨?_,?_,?_⟩,?_⟩
  · change (Fintype.card ↥P : ℝ) ≤ _
    rwa [Fintype.card_coe]
  · intro i
    have hi := (h.bounded i.val (hz _ i.property)).scale (by norm_num : (0:ℝ) ≤ 1/4)
    exact (hi.mono (by linarith : (1/4:ℝ)*R ≤ R)).bound
  · have ht := ScaleBalance.union_bound μ P
      (fun z x => 4 < vnorm (combine F z *ᵥ u x))
      (fun z hm => single_test (h.bounded z (hz z hm)) hr hs (he _ (hz z hm)))
    have hp : (P.card:ℝ) ≤ exp (K^(b/4)) := hc.trans (exp_le_exp.mpr
      (rpow_le_rpow_of_exponent_le (by linarith [h.room.two]) (by linarith)))
    apply le_trans _ (hm.pencil_union hr h.log_le)
    apply le_trans _ (mul_le_mul_of_nonneg_right hp (by positivity))
    refine le_trans (prob_mono_on fun x hx hy => ?_) ht
    rw [tests_iff,not_and] at hy
    have hn := hy (hu x hx)
    push Not at hn
    exact hn
  · intro y hy
    exact hh y ((tests_iff _ _).mp hy).1 ((tests_iff _ _).mp hy).2

end LogRank.ScaleSlice
end

-- LogRank.ScaleWeight.Truncation
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

lemma isometry [DecidableEq J] (h : Mᵀ * M = 1) : Op M 1 := by
  refine Op.of_small fun v => ?_
  rw [← quad_gram,h,quad_one]

omit [Fintype J] in
lemma unit_col [DecidableEq J] (h : Mᵀ * M = 1) (j : J) : vnorm (M.col j) = 1 := by
  rw [vnorm,← gram_dot,h,Matrix.one_apply_eq,sqrt_one]

lemma diag_op [DecidableEq I] {f : I → ℝ} (hr : 0 ≤ R) (hf : ∀ i, |f i| ≤ R) :
    Op (diagonal f) R := by
  refine ⟨hr,fun v => ?_⟩
  rw [vnorm_iff (mul_nonneg hr (vnorm_nn _)),mul_pow,vnorm_sq,dot_sq,dot_sq,Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [Matrix.mulVec_diagonal,mul_pow,← sq_abs (f i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hf i) _) (sq_nonneg _)

namespace Mode
variable {ι : Type} [Fintype ι] [DecidableEq ι] (e : SVD M ι)

def high (κ : ℝ) := univ.filter fun i => κ < e.σ i

lemma high_count (hk : 0 < κ) (hm : hs2 M ≤ R^2) :
    ((high e κ).card : ℝ) ≤ (R/κ)^2 := by
  rw [div_pow,le_div_iff₀ (by positivity)]
  calc
    _ = ∑ _ ∈ high e κ, κ^2 := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ i ∈ high e κ, e.σ i ^ 2 := sum_le_sum fun i hi =>
      pow_le_pow_left₀ hk.le (mem_filter.mp hi).2.le _
    _ ≤ ∑ i, e.σ i ^ 2 := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := e.mass.trans_le hm

def direction (i : ι) := (e.σ i)⁻¹ • e.V.col i

lemma dir_norm (hk : 0 < κ) (i : high e κ) :
    vnorm (direction e i.val) ≤ 1/κ := by
  rw [direction,vnorm_scale,unit_col e.right,mul_one,abs_of_pos (inv_pos.mpr (e.pos _)),one_div]
  simpa only [one_div] using one_div_le_one_div_of_le hk (mem_filter.mp i.property).2.le

lemma left_col (i : ι) : M *ᵥ direction e i = e.U.col i := by
  funext x
  have he := congrArg (fun A => A x i) e.first
  dsimp only [diagInv] at he
  rw [Matrix.mul_diagonal,mul_comm] at he
  rw [direction,Matrix.mulVec_smul,Pi.smul_apply,smul_eq_mul]
  exact he

lemma right_col (i : ι) : Mᵀ *ᵥ e.U.col i = e.σ i • e.V.col i := by
  have hn : Mᵀ * e.U = e.V * diagonal e.σ := by
    conv_rhs => lhs; rw [← e.second]
    rw [Matrix.mul_assoc,SongZhang.Bridge.cancel_diag e.pos,Matrix.mul_one]
  funext y
  have he := congrArg (fun A => A y i) hn
  rw [Matrix.mul_diagonal,mul_comm] at he
  exact he

lemma retained (κ : ℝ) :
    (∑ i : high e κ, vecMulVec (M *ᵥ direction e i.val) (Mᵀ *ᵥ e.U.col i.val)) =
      e.U * diagonal (fun i => if κ < e.σ i then e.σ i else 0) * e.Vᵀ := by
  simp only [left_col,right_col]
  ext x y
  simp only [Matrix.sum_apply,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,col_apply]
  rw [sum_coe_sort (high e κ) (fun i => e.U x i * (e.σ i * e.V y i)),
    high,sum_filter,Matrix.mul_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_diagonal,transpose_apply]
  split <;> simp [mul_assoc]

lemma tail (hk : 0 < κ) :
    Op (M - ∑ i : high e κ, vecMulVec (M *ᵥ direction e i.val) (Mᵀ *ᵥ e.U.col i.val)) κ := by
  rw [retained]
  conv => arg 1; lhs; rw [e.split]
  rw [← Matrix.sub_mul,← Matrix.mul_sub,diagonal_sub]
  refine ((isometry e.left).on_left ?_).on_right (isometry e.right).transpose
  apply diag_op hk.le
  intro i
  split
  · simpa using hk.le
  next hh => rw [sub_zero,abs_of_pos (e.pos _)]; exact le_of_not_gt hh

end Mode

theorem truncate (hk : 0 < κ) (hm : hs2 M ≤ R^2) :
    ∃ (ι : Type) (_ : Fintype ι) (y : ι → J → ℝ) (x : ι → I → ℝ),
      (Fintype.card ι : ℝ) ≤ (R/κ)^2 ∧
      (∀ i, vnorm (y i) ≤ 1/κ) ∧ (∀ i, vnorm (x i) ≤ 1) ∧
      Op (M - ∑ i, vecMulVec (M *ᵥ y i) (Mᵀ *ᵥ x i)) κ := by
  obtain ⟨ι,_,_,⟨e⟩⟩ := svd M
  refine ⟨Mode.high e κ,inferInstance,fun i => Mode.direction e i.val,
    fun i => e.U.col i.val,?_,Mode.dir_norm e hk,fun i => (unit_col e.left _).le,Mode.tail e hk⟩
  rw [Fintype.card_coe]
  exact Mode.high_count e hk hm

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Basic
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

def pack (μ : Law X) (v : X → V → ℝ) (i : X × V) := √(μ i.1) * v i.1 i.2

lemma norm_pack (μ : Law X) (v : X → V → ℝ) :
    vnorm (pack μ v)^2 = μ.E (fun x => vnorm (v x)^2) := by
  rw [vnorm_sq,← asMat_cost]
  exact ScaleBalance.sample_sq μ v

lemma pack_bdd (hv : Bdd μ v 1) : vnorm (pack μ v) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [norm_pack]
  exact μ.E_le_of_forall_le fun x hx => pow_le_pow_left₀ (vnorm_nn _) (hv x hx) _

def axes (C : Matrix (W × Z) (V × U) ℝ) : Matrix (Z × W) (U × V) ℝ :=
  push (Equiv.prodComm W Z) * C * push (Equiv.prodComm U V)

lemma axes_op (h : Op C R) : Op (axes C) R :=
  ((Op.push (Equiv.prodComm W Z).injective).on_left h).on_right
    (Op.push (Equiv.prodComm U V).injective)

lemma axes_eval (C : Matrix (W × Z) (V × U) ℝ) (y : U → ℝ) (x : V → ℝ) (j : Z) (i : W) :
    (axes C *ᵥ prodVec y x) (j,i) = (C *ᵥ prodVec x y) (i,j) := by
  have he : push (Equiv.prodComm U V) *ᵥ prodVec y x = prodVec x y := by
    funext z
    rw [push_apply,prodVec,prodVec,mul_comm]
    rfl
  rw [axes,← mulVec_mulVec,he,← mulVec_mulVec,push_apply]
  rfl

def flatten (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) : Matrix (X × W) (X × Z) ℝ :=
  Matrix.of fun i j => √(μ i.1) * √(μ j.1) *
    (C *ᵥ prodVec (v i.1) (u j.1)) (i.2,j.2)

lemma axes_flatten (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) : flatten μ (axes C) u v = (flatten μ C v u)ᵀ := by
  ext i j
  simp only [flatten,of_apply,transpose_apply,axes_eval,mul_comm (√(μ i.1))]

omit [Fintype W] [Fintype Z] in
lemma flatten_sub (μ : Law X) (C D : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) : flatten μ (C-D) v u = flatten μ C v u - flatten μ D v u := by
  ext i j
  simp only [flatten,of_apply,Matrix.sub_apply,sub_mulVec,Pi.sub_apply,mul_sub]

omit [Fintype W] [Fintype Z] in
lemma flatten_sum (μ : Law X) (C : I → Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) : flatten μ (∑ i, C i) v u = ∑ i, flatten μ (C i) v u := by
  ext i j
  simp only [flatten,of_apply,Matrix.sum_apply,sum_mulVec,Finset.sum_apply,Finset.mul_sum]

omit [Fintype W] [Fintype Z] in
lemma flatten_prod (μ : Law X) (A : Matrix W V ℝ) (H : Matrix Z U ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) :
    flatten μ (A ⊗ₖ H) v u =
      vecMulVec (pack μ fun x => A *ᵥ v x) (pack μ fun x => H *ᵥ u x) := by
  ext i j
  simp only [flatten,pack,of_apply,vecMulVec_apply,kron_prodVec,prodVec]
  ring

lemma flatten_energy (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) :
    hs2 (flatten μ C v u) = μ.E fun x => μ.E fun y => vnorm (C *ᵥ prodVec (v x) (u y))^2 := by
  simp only [hs2,flatten,of_apply,vnorm_sq,dot_sq,Fintype.sum_prod_type,
    mul_pow,sq_sqrt (μ.nn _),Law.E,Finset.mul_sum,mul_assoc]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Blocks
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

def blocks (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (i : X × W) : Matrix Z U ℝ :=
  Matrix.of fun j k => √(μ i.1) * slice C (v i.1) (i.2,j) k

omit [Fintype W] [Fintype Z] in
lemma blocks_eval (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (y : U → ℝ) (i : X × W) (j : Z) :
    (blocks μ C v i *ᵥ y) j = √(μ i.1) * (C *ᵥ prodVec (v i.1) y) (i.2,j) := by
  rw [← slice_apply]
  simp only [blocks,mulVec_apply,dotProduct,Matrix.row_apply,of_apply,Finset.mul_sum,mul_assoc]

lemma blocks_energy (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (y : U → ℝ) :
    ∑ i, vnorm (blocks μ C v i *ᵥ y)^2 =
      μ.E (fun x => vnorm (C *ᵥ prodVec (v x) y)^2) := by
  simp only [vnorm_sq,dot_sq,Fintype.sum_prod_type,blocks_eval,mul_pow,
    sq_sqrt (μ.nn _),Law.E,Finset.mul_sum]

lemma blocks_square (h : Op C R) (hv : Bdd μ v 1) :
    SquareSum (blocks μ C v) (R^2) := by
  intro y
  rw [blocks_energy,← mul_pow]
  apply μ.E_le_of_forall_le
  intro x hx
  apply pow_le_pow_left₀ (vnorm_nn _)
  exact h.eval (by rw [vnorm_prod]; exact mul_le_of_le_one_left (vnorm_nn _) (hv x hx))

lemma combine_op {F : I → Matrix Z U ℝ} (hr : 0 ≤ R) (hf : SquareSum F (R^2))
    (t : I → ℝ) : Op (combine F t) (R * vnorm t) := by
  refine ⟨mul_nonneg hr (vnorm_nn _),fun y => ?_⟩
  rw [ScaleSigns.combine,sum_mulVec]
  apply (vnorm_sum _ _).trans
  simp only [smul_mulVec,vnorm_scale]
  let q := fun i => vnorm (F i *ᵥ y)
  have hn : vnorm q ≤ R * vnorm y := by
    rw [vnorm_iff (mul_nonneg hr (vnorm_nn _)),dot_sq,mul_pow]
    exact hf y
  have he : vnorm (fun i => |t i|) = vnorm t := by simp [vnorm,dot_sq]
  change (fun i => |t i|) ⬝ᵥ q ≤ _
  rw [mul_right_comm,mul_comm]
  apply (le_abs_self _).trans
  apply (dot_bound _ _).trans
  rw [he]
  exact mul_le_mul_of_nonneg_left hn (vnorm_nn t)

omit [Fintype Z] in
lemma combo (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (s : X × W → ℝ) :
    pack μ (fun y => combine (blocks μ C v) s *ᵥ u y) = (flatten μ C v u)ᵀ *ᵥ s := by
  funext j
  simp only [pack,ScaleSigns.combine,sum_mulVec,Finset.sum_apply,smul_mulVec,Pi.smul_apply,
    smul_eq_mul,blocks_eval,Finset.mul_sum]
  rw [mulVec_apply,dotProduct]
  refine sum_congr rfl fun i _ => ?_
  simp only [Matrix.row_apply,transpose_apply,flatten,of_apply]
  ring

lemma combo_rev (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (s : X × Z → ℝ) :
    pack μ (fun x => combine (blocks μ (axes C) u) s *ᵥ v x) = flatten μ C v u *ᵥ s := by
  rw [combo,axes_flatten,transpose_transpose]

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Factors
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

structure Factors (W Z V U : Type) where
  Y : Type
  [fin : Fintype Y]
  A : Y → Matrix W V ℝ
  H : Y → Matrix Z U ℝ

instance {W Z V U : Type} (obj : Factors W Z V U) : Fintype obj.Y := obj.fin

namespace Factors
variable (d : Factors W Z V U)

def matrix := ∑ i, d.A i ⊗ₖ d.H i

def Cost (R : ℝ) : Prop :=
  (Fintype.card d.Y : ℝ) ≤ R^2 ∧ (∀ i, Op (d.A i) R) ∧ (∀ i, Op (d.H i) R)

lemma op (h : d.Cost R) : Op d.matrix (R^4) := by
  have hh := Op.sum_bound (s := univ) (A := fun i => d.A i ⊗ₖ d.H i)
    (fun i _ => (h.2.1 i).kron (h.2.2 i))
  rw [card_univ,← sq] at hh
  exact hh.mono ((mul_le_mul_of_nonneg_right h.1 (sq_nonneg R)).trans_eq (by ring))

end Factors

lemma flatten_le (h : Op C R) (hv : Bdd μ v 1) (hu : Bdd μ u 1) :
    hs2 (flatten μ C v u) ≤ R^2 := by
  rw [flatten_energy]
  refine μ.E_le_of_forall_le fun x hx => μ.E_le_of_forall_le fun y hy =>
    pow_le_pow_left₀ (vnorm_nn _) ?_ _
  apply (h.apply _).trans
  rw [vnorm_prod]
  exact mul_le_of_le_one_right h.nn ((mul_le_of_le_one_right (vnorm_nn _) (hu y hy)).trans
    (hv x hx))

theorem approximate (hk : 0 < κ) (hk' : κ ≤ 1)
    (h : Op C R) (hv : Bdd μ v 1) (hu : Bdd μ u 1) :
    ∃ d : Factors W Z V U, d.Cost (R/κ) ∧ Op (flatten μ (C-d.matrix) v u) κ := by
  obtain ⟨Y,_,t,s,hc,ht,hs,he⟩ := truncate hk (flatten_le h hv hu)
  let d : Factors W Z V U := ⟨Y,fun i => combine (blocks μ (axes C) u) (t i),
    fun i => combine (blocks μ C v) (s i)⟩
  refine ⟨d,⟨hc,fun i => ?_,fun i => ?_⟩,?_⟩
  · refine (combine_op h.nn (blocks_square (axes_op h) hu) (t i)).mono ?_
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_left (ht i) h.nn
  · refine (combine_op h.nn (blocks_square h hv) (s i)).mono ?_
    exact (mul_le_of_le_one_right h.nn (hs i)).trans (le_div_iff₀ hk |>.mpr
      (mul_le_of_le_one_right h.nn hk'))
  · rw [flatten_sub,Factors.matrix,flatten_sum]
    change Op (flatten μ C v u - ∑ i : Y, flatten μ
      (combine (blocks μ (axes C) u) (t i) ⊗ₖ combine (blocks μ C v) (s i)) v u) κ
    simp only [flatten_prod,combo_rev,combo]
    exact he

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Slice
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

def plug (W : Type) (t : Z → ℝ) : Matrix (W × Z) W ℝ :=
  Matrix.of fun z i => if z.1 = i then t z.2 else 0

omit [Fintype Z] in
lemma plug_act (t : Z → ℝ) (x : W → ℝ) : plug W t *ᵥ x = prodVec x t := by
  ext i
  simp [mulVec_apply,dotProduct,plug,prodVec,mul_comm]

lemma plug_op (W : Type) [Fintype W] (t : Z → ℝ) : Op (plug W t) (vnorm t) :=
  ⟨vnorm_nn _,fun x => by rw [plug_act,vnorm_prod,mul_comm]⟩

lemma plug_tr (t : Z → ℝ) (f : W × Z → ℝ) (i : W) :
    ((plug W t)ᵀ *ᵥ f) i = t ⬝ᵥ (fun j => f (i,j)) := by
  simp [mulVec_apply,dotProduct,plug,Fintype.sum_prod_type]

def contract (C : Matrix (W × Z) (V × U) ℝ) (t : Z → ℝ) :=
  (plug W t)ᵀ * C

def restrict (C : Matrix (W × Z) (V × U) ℝ) (y : U → ℝ) (t : Z → ℝ) :=
  contract C t * plug V y

lemma restrict_op (h : Op C R) {y : U → ℝ} {t : Z → ℝ}
    (hy : vnorm y ≤ 1) (ht : vnorm t ≤ 1) : Op (restrict C y t) R :=
  (((plug_op W t).transpose.mono ht).on_left h).on_right ((plug_op V y).mono hy)

lemma contract_act (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (t : Z → ℝ) (i : W) :
    (restrict C y t *ᵥ x) i = t ⬝ᵥ (fun j => (C *ᵥ prodVec x y) (i,j)) := by
  rw [restrict,contract,← mulVec_mulVec,plug_act,← mulVec_mulVec,plug_tr]

lemma restrict_dot (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (w : W → ℝ) (t : Z → ℝ) :
    prodVec w t ⬝ᵥ (C *ᵥ prodVec x y) = w ⬝ᵥ (restrict C y t *ᵥ x) := by
  rw [restrict,contract,← mulVec_mulVec,plug_act,← mulVec_mulVec,mv_dot (plug W t)ᵀ,transpose_transpose,
    plug_act]

lemma pack_restrict (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (y : U → ℝ) (t : Z → ℝ) :
    block (blocks μ C v) y t = pack μ (fun x => restrict C y t *ᵥ v x) := by
  funext i
  simp only [ScaleSigns.block,pack,contract_act,dotProduct,blocks_eval,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma transposed_entry (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (t : Z → ℝ) (i : X × W) (k : U) :
    ((blocks μ C v i)ᵀ *ᵥ t) k = √(μ i.1) * slice (contract C t) (v i.1) i.2 k := by
  have hg : slice (contract C t) (v i.1) = (plug W t)ᵀ * slice C (v i.1) := by
    rw [contract,slice,slice,Matrix.mul_assoc]
  rw [hg]
  have hh := plug_tr t ((slice C (v i.1)).col k) i.2
  change _ = √(μ i.1) * ((plug W t)ᵀ *ᵥ (slice C (v i.1)).col k) i.2
  rw [hh]
  simp only [blocks,mulVec_apply,dotProduct,Matrix.row_apply,Matrix.col_apply,transpose_apply,
    of_apply,Finset.mul_sum]
  exact sum_congr rfl fun j _ => by ring

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Energy
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

lemma transposed_energy (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (t : Z → ℝ) :
    ∑ i, vnorm ((blocks μ C v i)ᵀ *ᵥ t)^2 =
      μ.E (fun x => hs2 (slice (contract C t) (v x))) := by
  simp only [vnorm_sq,dot_sq,Fintype.sum_prod_type,transposed_entry,mul_pow,
    sq_sqrt (μ.nn _),Law.E,hs2,Finset.mul_sum]

lemma transposed_square (h : Op C R) (hσ : 0 ≤ σ) (hv : Spread μ v σ)
    (hw : (Fintype.card W:ℝ)*σ ≤ T^2) :
    SquareSum (fun i => (blocks μ C v i)ᵀ) ((R*T)^2) := by
  intro t
  rw [transposed_energy]
  have hg : Op (contract C t) (vnorm t * R) := (plug_op W t).transpose.comp h
  calc
    _ ≤ σ * ((Fintype.card W:ℝ) * (vnorm t * R)^2) :=
      (hv.slice _).trans (mul_le_mul_of_nonneg_left hg.hs_bound hσ)
    _ = (Fintype.card W:ℝ) * σ * (vnorm t * R)^2 := by ring
    _ ≤ T^2 * (vnorm t * R)^2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
    _ = _ := by ring

lemma mean_square (he : Op (flatten μ C v u) 1) (s : X × W → ℝ) (hs : vnorm s ≤ 1) :
    μ.E (fun x => vnorm (combine (blocks μ C v) s *ᵥ u x)^2) ≤ 1 := by
  rw [← norm_pack,combo]
  have hv := he.transpose.eval hs
  simpa only [mul_one,one_pow] using pow_le_pow_left₀ (vnorm_nn _) hv 2

lemma bounded (h : Op C R) (hv : Bdd μ v 1) :
    Bounded (blocks μ C v) R :=
  fun s hs => (combine_op h.nn (blocks_square h hv) s).mono (mul_le_of_le_one_right h.nn hs)

lemma basic_square (h : Op C R) (hv : Bdd μ v 1) (ht : 1 ≤ T) :
    SquareSum (blocks μ C v) ((R*T)^2) :=
  fun y => (blocks_square h hv y).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h.nn (le_mul_of_one_le_right h.nn ht) _) (sq_nonneg _))

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Stability
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

structure Budget (K a b B D R T : ℝ) (L : ℕ) : Prop where
  room : ScaleCuts.Room K a B
  a_small : 2*a ≤ 1
  rate : 36*a ≤ b
  one : 1 ≤ D
  dim : D ≤ B
  size : 4 ≤ R
  log_le : log R ≤ B
  lower : 1 ≤ T
  upper : T ≤ K^(a/64)
  margin : (2 + log (2+2) + log (2*D) + 1/a)^L ≤ log K

namespace Budget
variable (h : Budget K a b B D R T L)

include h in
lemma mean_error : 2 * K^(-(b/2)/3) * R^2 ≤ 1 := by
  have hk : 0 < K := by linarith [h.room.two]
  have ha := h.room.pos
  have hr : 0 < R := by linarith [h.size]
  have hx := small_ratio h.room hr h.log_le
  have h₂ : 2 ≤ K^(a/64) := by
    linarith only [h.room.four,h.room.ge (le_refl _)]
  rw [show -(b/2)/3 = -(b/6) by ring,rpow_neg hk.le,mul_right_comm,← div_eq_mul_inv,
    div_le_one (by positivity)]
  calc
    _ ≤ K^(a/64) * (K^(a/64))^2 := by gcongr
    _ = (K^(a/64))^3 := by ring
    _ ≤ _ := by
      rw [← rpow_mul_natCast hk.le]
      exact rpow_le_rpow_of_exponent_le (by linarith [h.room.two])
        (by push_cast; linarith [h.rate])

include h in
lemma stable_square {A : Matrix W V ℝ} (hv : Bdd μ v 1)
    (hs : Scalar μ K b v) (hg : Change μ ν (K^(b/2))) (ha : Op A R) :
    ν.E (fun x => vnorm (A *ᵥ v x)^2) ≤ μ.E (fun x => vnorm (A *ᵥ v x)^2) + 1 := by
  have hb := h.rate
  have hp := h.room.pos
  have hd : 0 < b/2 := by linarith
  have hl : 192/(b/2) ≤ log K :=
    (div_le_div_of_nonneg_left (by norm_num) hp (show a ≤ b/2 by linarith)).trans
      (log_margin h.room)
  obtain ⟨P,hP,rfl⟩ := op_unit ha
  let f := fun x => vnorm (P *ᵥ v x)^2
  have ht : Tails μ K b f := by
    have hh := hs (Pᵀ*P) ((hP.transpose.on_left hP).small)
    simpa only [f,vnorm_sq,quad_gram] using hh
  have hf (x) (hx : 0 < μ x) : |f x| ≤ 4 := by
    rw [show f x = _ from rfl,abs_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (vnorm_nn _) (hP.eval (hv x hx)) 2).trans (by norm_num)
  have hh := ht.stable hf h.room.two hd (by linarith) hl
    (show Change μ ν (K^(b-b/2)) by rwa [show b-b/2 = b/2 by ring])
  have hr := mul_le_mul_of_nonneg_right (abs_le.mp hh).2 (sq_nonneg R)
  simp only [smul_mulVec,vnorm_scale,mul_pow,sq_abs,Law.E_mul_left]
  change R^2 * ν.E f ≤ R^2 * μ.E f + 1
  linarith only [h.mean_error,hr]

end Budget

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Gauge
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

def Controls (μ : Law X) (v : X → V → ℝ) (K b κ : ℝ) (N : Gauge U)
    (C : Matrix (W × Z) (V × U) ℝ) : Prop :=
  ∀ (ν : Law X), Change μ ν (K^(b/2)) → ∀ y, N.adm y → ∀ t, vnorm t ≤ 1 →
    ν.E (fun x => vnorm (restrict C y t *ᵥ v x)) ≤ 9*κ

lemma controls_unit (h : Budget K a b B D R T L) (g : Regularization L)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1)
    (hsv : Scalar μ K b v) (hsu : Scalar μ K b u)
    (hσ : 0 ≤ σ) (hsp : Spread μ v σ) (hw : (Fintype.card W:ℝ)*σ ≤ T^2)
    (hz : (Fintype.card Z:ℝ) ≤ K^D) (hd : (Fintype.card U:ℝ) ≤ K^D)
    (hC : Op C R) (he : Op (flatten μ C v u) 1) :
    ∃ N : Gauge U, Cheap μ u K a b R N ∧ Controls μ v K b 1 N C := by
  have ht : Setting (blocks μ C v) K a B D R T L :=
    ⟨h.room,h.a_small,h.one,h.dim,h.size,h.log_le,h.lower,h.upper,hz,hd,h.margin,
      bounded hC hv,basic_square hC hv h.lower,transposed_square hC hσ hsp hw⟩
  obtain ⟨N,hN,hy⟩ := ht.gauge g h.rate hu hsu (mean_square he)
  refine ⟨N,hN,?_⟩
  intro ν hν y ha t ht
  have hh := pow_le_pow_left₀ (vnorm_nn _) (hy y ha t ht) 2
  rw [pack_restrict,norm_pack] at hh
  have hh' := h.stable_square hv hsv hν (restrict_op hC ha.1 ht)
  apply le_of_sq_le_sq _ (by norm_num)
  refine (ScaleModel.E_square ν _).trans ?_
  linarith only [hh,hh']

omit [Fintype W] [Fintype Z] in
lemma flatten_scale (r : ℝ) (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) :
    flatten μ (r • C) v u = r • flatten μ C v u := by
  ext i j
  simp only [flatten,Matrix.smul_apply,of_apply,smul_mulVec,Pi.smul_apply,smul_eq_mul]
  ring

lemma restrict_scale (r : ℝ) (C : Matrix (W × Z) (V × U) ℝ) (y : U → ℝ) (t : Z → ℝ) :
    restrict (r • C) y t = r • restrict C y t := by
  rw [restrict,contract,Matrix.mul_smul,Matrix.smul_mul]
  rfl

lemma Controls.scale {N : Gauge U} (hk : 0 < κ)
    (h : Controls μ v K b 1 N (κ⁻¹ • C)) : Controls μ v K b κ N C := by
  intro ν hν y hy t ht
  have hh := h ν hν y hy t ht
  simp only [restrict_scale,smul_mulVec,vnorm_scale,abs_of_pos (inv_pos.mpr hk),
    Law.E_mul_left,mul_one] at hh
  rwa [inv_mul_eq_div,div_le_iff₀ hk] at hh

theorem controls (h : Budget K a b B D R T L) (g : Regularization L)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1)
    (hsv : Scalar μ K b v) (hsu : Scalar μ K b u)
    (hσ : 0 ≤ σ) (hsp : Spread μ v σ) (hw : (Fintype.card W:ℝ)*σ ≤ T^2)
    (hz : (Fintype.card Z:ℝ) ≤ K^D) (hd : (Fintype.card U:ℝ) ≤ K^D)
    (hk : 0 < κ) (hC : Op C (κ*R)) (he : Op (flatten μ C v u) κ) :
    ∃ N : Gauge U, Cheap μ u K a b R N ∧ Controls μ v K b κ N C := by
  have hC' : Op (κ⁻¹ • C) R := by
    simpa only [← mul_assoc,inv_mul_cancel₀ hk.ne',one_mul] using hC.scale (inv_pos.mpr hk).le
  have he' : Op (flatten μ (κ⁻¹ • C) v u) 1 := by
    rw [flatten_scale]
    simpa only [inv_mul_cancel₀ hk.ne'] using he.scale (inv_pos.mpr hk).le
  obtain ⟨N,hN,hc⟩ := controls_unit h g hv hu hsv hsu hσ hsp hw hz hd hC' he'
  exact ⟨N,hN,hc.scale hk⟩

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Pairing
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

def common (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → W → ℝ) (z : X → Z → ℝ) :=
  μ.E fun x => prodVec (w x) (z x) ⬝ᵥ (C *ᵥ prodVec (v x) (u x))

def apart (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → W → ℝ) (z : X → Z → ℝ) :=
  μ.E fun x => μ.E fun y => prodVec (w x) (z y) ⬝ᵥ (C *ᵥ prodVec (v x) (u y))

lemma apart_eval (μ : Law X) (C : Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → W → ℝ) (z : X → Z → ℝ) :
    apart μ C v u w z = pack μ w ⬝ᵥ (flatten μ C v u *ᵥ pack μ z) := by
  simp only [apart,Law.E,dotProduct,Fintype.sum_prod_type,prodVec,pack,mulVec_apply,
    Matrix.row_apply,flatten,of_apply,Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  calc
    _ = (√(μ x))^2 * ((√(μ y))^2 * (w x i * z y j *
        ∑ k, ∑ l, C (i,j) (k,l) * (v x k * u y l))) := by
      rw [sq_sqrt (μ.nn x),sq_sqrt (μ.nn y)]
      simp only [Finset.mul_sum]
    _ = _ := by
      simp only [Finset.mul_sum,Finset.sum_mul]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

lemma apart_residual {D : Matrix (W × Z) (V × U) ℝ}
    (h : Op (flatten μ (C-D) v u) κ) (hw : Bdd μ w 1) (hz : Bdd μ z 1) :
    |apart μ C v u w z - apart μ D v u w z| ≤ κ := by
  rw [apart_eval,apart_eval,← dotProduct_sub,← sub_mulVec,← flatten_sub]
  refine (dot_bound _ _).trans ((mul_le_of_le_one_left (vnorm_nn _) (pack_bdd hw)).trans ?_)
  simpa using h.eval (pack_bdd hz)

lemma common_sum (μ : Law X) (C : I → Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → W → ℝ) (z : X → Z → ℝ) :
    common μ (∑ i, C i) v u w z = ∑ i, common μ (C i) v u w z := by
  simp only [common,sum_mulVec,dotProduct_sum,Law.E_sum_finset]

lemma apart_sum (μ : Law X) (C : I → Matrix (W × Z) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → W → ℝ) (z : X → Z → ℝ) :
    apart μ (∑ i, C i) v u w z = ∑ i, apart μ (C i) v u w z := by
  simp only [apart,sum_mulVec,dotProduct_sum,Law.E_sum_finset]

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Comparison
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

lemma decorrelate (μ : Law X) (f g : X → ℝ) (ht : μ.E (fun x => |f x - μ.E f|) ≤ c)
    (hr : 0 ≤ R) (hg : ∀ x, 0 < μ x → |g x| ≤ R) :
    |μ.E (fun x => f x * g x) - μ.E (fun x => μ.E fun y => f x * g y)| ≤ c * R := by
  have he : μ.E (fun x => (f x - μ.E f) * g x) =
      μ.E (fun x => f x * g x) - μ.E (fun x => μ.E fun y => f x * g y) := by
    simp only [sub_mul,Law.E_sub,Law.E_mul_left,Law.E_mul_right]
  rw [← he]
  apply (μ.abs_E_le _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right ht hr)
  rw [← Law.E_mul_right]
  refine μ.E_mono fun x hx => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hg x hx) (abs_nonneg _)

lemma compare_one (hk : 2 ≤ K) (hb : 0 < b) (hl : 192/b ≤ log K)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hw : Bdd μ w 1) (hz : Bdd μ z 1)
    (hm : ScaleTransfer.Mixed μ K b v w)
    {A : Matrix W V ℝ} {H : Matrix Z U ℝ} (hA : Op A R) (hH : Op H R) :
    |common μ (A ⊗ₖ H) v u w z - apart μ (A ⊗ₖ H) v u w z| ≤ R * (2*K^(-b/3)) * R := by
  have ht := mixed_abs hk hb le_rfl hl hv hw hm
    (shift_zero μ (by rw [sub_self,rpow_zero]; norm_num)) hA.transpose
  have he : test Aᵀ v w = fun x => w x ⬝ᵥ (A *ᵥ v x) := by
    funext x
    rw [test,mv_dot,transpose_transpose,dotProduct_comm]
  rw [he] at ht
  simp only [common,apart,kron_prodVec,prod_dot]
  exact decorrelate μ _ _ ht hH.nn (test_bound hH hz hu)

lemma compare_factors (hk : 2 ≤ K) (hb : 0 < b) (hl : 192/b ≤ log K)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hw : Bdd μ w 1) (hz : Bdd μ z 1)
    (hm : ScaleTransfer.Mixed μ K b v w)
    {d : Factors W Z V U} (hd : d.Cost R) :
    |common μ d.matrix v u w z - apart μ d.matrix v u w z| ≤ R^4 * (2*K^(-b/3)) := by
  have hr := show 0 < K by linarith
  rw [Factors.matrix,common_sum,apart_sum,← sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun i _ => compare_one hk hb hl hv hu hw hz hm (hd.2.1 i) (hd.2.2 i)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hd.1 ?_).trans_eq (by ring)
  rw [mul_right_comm,← sq]
  positivity

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Subtraction
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

variable {Q P : ℝ}

lemma Budget.rate_le (h : Budget K a b B D Q T L) : Q * K^(-(b/1024)) ≤ 1 := by
  have hk : 0 < K := by linarith [h.room.two]
  have hq : 0 < Q := by linarith [h.size]
  rw [rpow_neg hk.le,← div_eq_mul_inv,div_le_one (by positivity)]
  exact (small_ratio h.room hq h.log_le).trans
    (rpow_le_rpow_of_exponent_le (by linarith [h.room.two])
      (by linarith [h.rate,h.room.pos]))

lemma Budget.decay (h : Budget K a b B D Q T L) :
    Q * (2*K^(-b/3)) ≤ 1 := by
  have hk := h.room.two
  have hb : 0 < b := by linarith [h.rate,h.room.pos]
  have he := rpow_le_rpow_of_exponent_le (show 1 ≤ K by linarith)
    (show -b/3 ≤ -(b/2)/3 by linarith)
  rw [mul_comm Q]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left he (by norm_num))
    (le_self_pow₀ (by linarith [h.size]) (by decide : (2:ℕ) ≠ 0))
    (by linarith [h.size]) (by positivity)).trans h.mean_error

lemma Budget.loss (h : Budget K a b B D Q T L)
    (hk : 0 < κ) (hp : P^4 ≤ κ*Q) :
    P^4 * (2*K^(-b/3)) ≤ κ ∧ P^4 * K^(-(b/1024)) ≤ κ := by
  have : 0 < K := by linarith [h.room.two]
  constructor
  · refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2*K^(-b/3))).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right hk.le h.decay
  · refine (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ K^(-(b/1024)))).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_right hk.le h.rate_le

theorem subtract (h : Budget K a b B D Q T L) (g : Regularization L)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hw : Bdd μ w 1) (hz : Bdd μ z 1)
    (hsv : Scalar μ K b v) (hsu : Scalar μ K b u)
    (hm : ScaleTransfer.Mixed μ K b v w)
    (hσ : 0 ≤ σ) (hsp : Spread μ v σ) (hs : (Fintype.card W:ℝ)*σ ≤ T^2)
    (hi : (Fintype.card Z:ℝ) ≤ K^D) (hd : (Fintype.card U:ℝ) ≤ K^D)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hC : Op C R) (hp : R + (R/κ)^4 ≤ κ*Q) :
    ∃ (d : Factors W Z V U) (N : Gauge U), d.Cost (R/κ) ∧ Cheap μ u K a b Q N ∧
      |common μ d.matrix v u w z - apart μ C v u w z| ≤ 2*κ ∧
      Controls μ v K b κ N (C-d.matrix) := by
  obtain ⟨d,hcost,he⟩ := approximate hk hk' hC hv hu
  have hs' := (hC.sub (d.op hcost)).mono hp
  obtain ⟨N,hN,hctrl⟩ := controls h g hv hu hsv hsu hσ hsp hs hi hd hk hs' he
  refine ⟨d,N,hcost,hN,?_,hctrl⟩
  have hba : a ≤ b := by linarith [h.rate,h.room.pos]
  have hl := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 192)
    h.room.pos hba).trans (log_margin h.room)
  have h₁ := (compare_factors h.room.two (h.room.pos.trans_le hba) hl hv hu hw hz hm hcost).trans
    (h.loss (P := R/κ) hk (by linarith only [hp,hC.nn])).1
  have h₂ := apart_residual he hw hz
  rw [abs_sub_comm] at h₂
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Complex
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

open ScaleTransfer.Coord
variable {y : U → ℝ} {f : X → W → ℂ} {g : X → Z → ℂ} {t : Z → ℂ}
  {N : Gauge U} {Q P ε : ℝ}

def evalPair (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ) (y : U → ℝ)
    (w : W → ℂ) (t : Z → ℂ) := pair w t ⬝ᵥ lift (C *ᵥ prodVec x y)

lemma eval_sub (C D : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ) (y : U → ℝ)
    (w : W → ℂ) (t : Z → ℂ) :
    evalPair (C-D) x y w t = evalPair C x y w t - evalPair D x y w t := by
  have hl (z z' : W × Z → ℝ) : lift (z-z') = lift z - lift z' := by
    funext i
    simp [lift]
  rw [evalPair,sub_mulVec,hl,dotProduct_sub]
  rfl

lemma eval_restrict (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (w : W → ℂ) (t : Z → ℝ) :
    evalPair C x y w (lift t) = w ⬝ᵥ lift (restrict C y t *ᵥ x) := by
  simp only [evalPair,dotProduct,pair,lift,Fintype.sum_prod_type,contract_act,Complex.ofReal_sum,
    Complex.ofReal_mul,Finset.mul_sum,mul_assoc]

lemma eval_bound (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) {w : W → ℂ} (hw : cnorm w ≤ 1) (t : Z → ℝ) :
    ‖evalPair C x y w (lift t)‖ ≤ vnorm (restrict C y t *ᵥ x) := by
  rw [eval_restrict]
  refine (cs _ _).trans ?_
  rw [cnorm_lift]
  exact mul_le_of_le_one_left (vnorm_nn _) hw

lemma eval_parts (C : Matrix (W × Z) (V × U) ℝ) (x : V → ℝ)
    (y : U → ℝ) (w : W → ℂ) (t : Z → ℂ) :
    evalPair C x y w t = evalPair C x y w (lift fun i => (t i).re) +
      Complex.I * evalPair C x y w (lift fun i => (t i).im) := by
  simp only [evalPair,dotProduct,pair,lift,Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  conv_lhs => rw [← Complex.re_add_im (t i.2)]
  ring

theorem Controls.complex (h : Controls μ v K b κ N C)
    (hν : Change μ ν (K^(b/2))) (hy : N.adm y)
    (hf : ∀ x, 0 < ν x → cnorm (f x) ≤ 1) (ht : cnorm t ≤ 1) :
    ν.E (fun x => ‖evalPair C (v x) y (f x) t‖) ≤ 18*κ := by
  have hr := h ν hν y hy _ ((ScaleCuts.part_bounds t).1.trans ht)
  have hi := h ν hν y hy _ ((ScaleCuts.part_bounds t).2.trans ht)
  rw [show 18*κ = 9*κ + 9*κ by ring]
  apply le_trans _ (add_le_add hr hi)
  rw [← Law.E_add]
  refine ν.E_mono fun x hx => ?_
  rw [eval_parts]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact add_le_add (eval_bound _ _ _ (hf x hx) _) (eval_bound _ _ _ (hf x hx) _)

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Freeze
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

open ScaleTransfer.Coord
variable {y : U → ℝ} {f : X → W → ℂ} {g : X → Z → ℂ} {t : Z → ℂ}
  {N : Gauge U} {Q P ε : ℝ}

def Replaces (ν : Law X) (g : X → Z → ℂ) (t : Z → ℂ) (ε : ℝ) : Prop :=
  ∀ r : Z → ℝ, vnorm r ≤ 1 → ν.E (fun x => ‖(g x - t) ⬝ᵥ lift r‖) ≤ ε

lemma Replaces.cost (h : Replaces ν g t ε) (r : Z → ℝ) :
    ν.E (fun x => ‖(g x - t) ⬝ᵥ lift r‖) ≤ vnorm r * ε := by
  obtain ⟨s,hs,hr⟩ := unit_direction r
  have he : lift r = (vnorm r : ℂ) • lift s := by
    conv_lhs => rw [hr]
    funext i
    simp [lift]
  simp only [he,dotProduct_smul,smul_eq_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (vnorm_nn _),Law.E_mul_left]
  exact mul_le_mul_of_nonneg_left (h _ hs) (vnorm_nn _)

lemma eval_product (A : Matrix W V ℝ) (H : Matrix Z U ℝ) (x : V → ℝ) (y : U → ℝ)
    (f : W → ℂ) (g : Z → ℂ) :
    evalPair (A ⊗ₖ H) x y f g = (f ⬝ᵥ lift (A *ᵥ x)) * (g ⬝ᵥ lift (H *ᵥ y)) := by
  rw [evalPair,kron_prodVec,← dot_pair]
  congr 1
  funext i
  simp [lift,prodVec,pair]

lemma replace_one {A : Matrix W V ℝ} {H : Matrix Z U ℝ} (ha : Op A R) (hh : Op H R)
    (hv : Bdd ν v 1) (hy : vnorm y ≤ 1) (hf : ∀ x, 0 < ν x → cnorm (f x) ≤ 1)
    (h : Replaces ν g t ε) (he : 0 ≤ ε) :
    ν.E (fun x => ‖evalPair (A ⊗ₖ H) (v x) y (f x) (g x) -
      evalPair (A ⊗ₖ H) (v x) y (f x) t‖) ≤ R^2 * ε := by
  have ht : vnorm (H *ᵥ y) ≤ R := by simpa using hh.eval hy
  rw [sq,mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((h.cost _).trans (mul_le_mul_of_nonneg_right ht he)) ha.nn)
  rw [← Law.E_mul_left]
  refine ν.E_mono fun x hx => ?_
  rw [eval_product,eval_product,← mul_sub,← sub_dotProduct,norm_mul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  apply (cs _ _).trans
  rw [cnorm_lift]
  apply (mul_le_of_le_one_left (vnorm_nn _) (hf x hx)).trans
  simpa using ha.eval (hv x hx)

lemma eval_sum (C : I → Matrix (W × Z) (V × U) ℝ) (x : V → ℝ) (y : U → ℝ)
    (f : W → ℂ) (g : Z → ℂ) :
    evalPair (∑ i, C i) x y f g = ∑ i, evalPair (C i) x y f g := by
  have he (z : I → W × Z → ℝ) : lift (∑ i, z i) = ∑ i, lift (z i) := by
    funext i
    simp [lift]
  rw [evalPair,sum_mulVec,he,dotProduct_sum]
  rfl

lemma replace_sum {d : Factors W Z V U} (hd : d.Cost R)
    (hv : Bdd ν v 1) (hy : vnorm y ≤ 1) (hf : ∀ x, 0 < ν x → cnorm (f x) ≤ 1)
    (h : Replaces ν g t ε) (he : 0 ≤ ε) :
    ν.E (fun x => ‖evalPair d.matrix (v x) y (f x) (g x) -
      evalPair d.matrix (v x) y (f x) t‖) ≤ R^4 * ε := by
  simp only [Factors.matrix,eval_sum,← sum_sub_distrib]
  apply (ν.E_mono fun x _ => norm_sum_le _ _).trans
  rw [Law.E_sum_finset]
  apply (sum_le_sum fun i _ => replace_one (hd.2.1 i) (hd.2.2 i) hv hy hf h he).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hd.1 (by positivity : 0 ≤ R^2*ε)).trans_eq (by ring)

end LogRank.ScaleWeight
end

-- LogRank.ScaleWeight.Main
noncomputable section
namespace LogRank.ScaleWeight
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleModel ScaleAlgebra ScaleTransfer ScaleSigns ScaleSlice
open SongZhang.Bridge

variable {X I J V U W Z : Type} [Fintype X] [Fintype I] [Fintype J]
  [Fintype V] [Fintype U] [Fintype W] [Fintype Z]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → W → ℝ} {z : X → Z → ℝ}
  {C : Matrix (W × Z) (V × U) ℝ} {M : Matrix I J ℝ}
  {a K D B R c b p T κ σ : ℝ} {n L : ℕ}

open ScaleTransfer.Coord
variable {y : U → ℝ} {f : X → W → ℂ} {g : X → Z → ℂ} {t : Z → ℂ}
  {N : Gauge U} {Q P ε : ℝ}

structure Correction (μ : Law X) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → W → ℝ) (z : X → Z → ℝ) (K a b P Q κ : ℝ)
    (C D : Matrix (W × Z) (V × U) ℝ) (N : Gauge U) : Prop where
  cheap : Cheap μ u K a b Q N
  op : Op D (P^4)
  approx : |common μ D v u w z - apart μ C v u w z| ≤ 2*κ
  replace : ∀ (ν : Law X), Change μ ν (K^(b/2)) → ∀ y, N.adm y →
    ∀ (f : X → W → ℂ) (g : X → Z → ℂ) (t : Z → ℂ),
      (∀ x, 0 < ν x → cnorm (f x) ≤ 1) → cnorm t ≤ 1 →
      Replaces ν g t (K^(-(b/1024))) →
      ν.E (fun x => ‖evalPair D (v x) y (f x) (g x) -
        evalPair C (v x) y (f x) t‖) ≤ 19*κ

theorem one_cut (h : Budget K a b B D Q T L) (g : Regularization L)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hw : Bdd μ w 1) (hz : Bdd μ z 1)
    (hsv : Scalar μ K b v) (hsu : Scalar μ K b u)
    (hm : ScaleTransfer.Mixed μ K b v w)
    (hσ : 0 ≤ σ) (hsp : Spread μ v σ) (hs : (Fintype.card W:ℝ)*σ ≤ T^2)
    (hi : (Fintype.card Z:ℝ) ≤ K^D) (hd : (Fintype.card U:ℝ) ≤ K^D)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hC : Op C R) (hp : R + (R/κ)^4 ≤ κ*Q) :
    ∃ (A : Matrix (W × Z) (V × U) ℝ) (N : Gauge U),
      Correction μ v u w z K a b (R/κ) Q κ C A N := by
  obtain ⟨d,N,hd,hN,he,hs⟩ := subtract h g hv hu hw hz hsv hsu hm hσ hsp hs hi hd hk hk' hC hp
  refine ⟨d.matrix,N,hN,d.op hd,he,?_⟩
  intro ν hν y hy f r t hf ht hr
  have hk₀ : 0 < K := by linarith [h.room.two]
  have hh := replace_sum hd (fun x hx => hv x (hν.ac x hx)) hy.1 hf hr (by positivity)
  have h₁ := hh.trans (h.loss (P := R/κ) hk (by linarith only [hC.nn,hp])).2
  have h₂ := hs.complex hν hy hf ht
  rw [show 19*κ = κ+18*κ by ring]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Law.E_add]
  refine ν.E_mono fun x _ => ?_
  rw [eval_sub,norm_sub_rev (evalPair C _ _ _ _)]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end LogRank.ScaleWeight
end

-- LogRank.ScaleProduct.Spec
noncomputable section
namespace LogRank.ScaleProduct
open ScaleTransfer ScaleCuts Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {J H : Type} [Fintype J] {W : J → Type}

abbrev Rest (W : J → Type) (j : J) := (i : {i : J // i ≠ j}) → W i.val

def complement (j : J) (w : ∀ j, W j → ℂ) (s : H → ℂ) : Rest W j × H → ℂ :=
  productPair (product (fun i : {i : J // i ≠ j} => w i.val)) s

def RegularProducts (L : ℕ) : Prop :=
  ∀ {X J : Type} [Fintype X] [Fintype J] {W : J → Type} [∀ j, Fintype (W j)]
    {H : Type} [Fintype H] {K D : ℝ}, 2 ≤ K → 1 ≤ D →
    (2 + D + Fintype.card J)^L ≤ log K →
    Nonempty ((∀ j, W j) × H) →
    (Fintype.card ((∀ j, W j) × H) : ℝ) ≤ K^D →
    ∀ (μ : Law X) (w : X → ∀ j, W j → ℂ) (s : X → H → ℂ),
    (∀ x, 0 < μ x → (∀ j, cnorm (w x j) ≤ 1) ∧ cnorm (s x) ≤ 1) →
    ∃ ν : Law X, Change μ ν (K^(base/8)) ∧ (∀ j, Stable ν K (fun x => w x j)) ∧
      Stable ν K s ∧
      ∀ (j : J) (t : Rest W j × H → ℝ), vnorm t ≤ 1 →
        ν.E (fun x => ‖(complement j (w x) (s x) -
          complement j (fun i => cmean ν (fun y => w y i)) (cmean ν s)) ⬝ᵥ
          (fun l => (t l : ℂ))‖) ≤ K^(-(base/1024))

end LogRank.ScaleProduct
end

-- LogRank.ScaleAssemble.Slots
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

def split (W : J → Type) (H : Type) (j : J) :
    ((∀ j, W j) × H) ≃ W j × (Rest W j × H) :=
  ((Equiv.piSplitAt j W).prodCongr (Equiv.refl H)).trans (Equiv.prodAssoc _ _ _)

def slot (j : J) (A : Matrix ((∀ j, W j) × H) (V × U) ℝ) := push (split W H j) * A

lemma slot_op (j : J) (h : Op A R) : Op (slot j A) R :=
  (Op.push (split W H j).injective).on_left h

lemma lift_slot (j : J) (C : Matrix (W j × (Rest W j × H)) (V × U) ℝ) (h : Op C R) :
    ∃ A : Matrix ((∀ j, W j) × H) (V × U) ℝ, Op A R ∧ slot j A = C := by
  let e := split W H j
  refine ⟨(push e)ᵀ * C,(Op.push e.injective).transpose.on_left h,?_⟩
  have hh : push e * (push e)ᵀ = 1 := by
    rw [ScaleAlgebra.push_perm]
    simpa only [ScaleAlgebra.push_perm,Equiv.symm_symm] using push_gram e.symm.injective
  rw [slot,← Matrix.mul_assoc,hh,Matrix.one_mul]

omit [∀ j, Fintype (W j)] in
lemma split_word {𝕜 : Type} [CommMonoid 𝕜] (j : J) (f g : ∀ j, W j → 𝕜) (x : ∀ j, W j) :
    mixedWord j f g x =
      f j (x j) * product (fun i : {i : J // i ≠ j} => g i.val) (fun i => x i.val) := by
  unfold mixedWord product
  rw [← mul_prod_erase _ _ (mem_univ j)]
  simp only [↓reduceIte]
  congr 1
  rw [← prod_subtype (univ.erase j) (p := fun i => i ≠ j)
    (fun i => by simp) (fun i => g i (x i))]
  exact prod_congr rfl fun i hi => by simp [(mem_erase.mp hi).1]

omit [∀ j, Fintype (W j)] in
lemma self_word {𝕜 : Type} [CommMonoid 𝕜] (j : J) (f : ∀ j, W j → 𝕜) :
    mixedWord j f f = product f := by simp [mixedWord]

omit [∀ j, Fintype (W j)] [Fintype H] in
lemma split_apply {𝕜 : Type} [CommMonoid 𝕜] (j : J) (f g : ∀ j, W j → 𝕜)
    (t : H → 𝕜) (x : (∀ j, W j) × H) :
    productPair (mixedWord j f g) t x =
      productPair (f j) (productPair (product (fun i : {i : J // i ≠ j} => g i.val)) t)
        (split W H j x) := by
  rw [productPair,split_word,mul_assoc]
  rfl

lemma regroup {𝕜 : Type} [CommSemiring 𝕜] (cast : ℝ → 𝕜) (j : J)
    (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (f g : ∀ j, W j → 𝕜) (t : H → 𝕜) (x : V × U → ℝ) :
    productPair (mixedWord j f g) t ⬝ᵥ (fun i => cast ((A *ᵥ x) i)) =
      productPair (f j) (productPair (product (fun i : {i : J // i ≠ j} => g i.val)) t) ⬝ᵥ
        (fun i => cast ((slot j A *ᵥ x) i)) := by
  rw [dotProduct,dotProduct,← Equiv.sum_comp (split W H j)]
  refine sum_congr rfl fun i _ => ?_
  rw [split_apply,slot,← mulVec_mulVec,push_apply,Equiv.symm_apply_apply]

lemma regroup_real (j : J) (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (f g : ∀ j, W j → ℝ) (t : H → ℝ) (x : V × U → ℝ) :
    prodVec (mixedWord j f g) t ⬝ᵥ (A *ᵥ x) =
      prodVec (f j) (prodVec (except j g) t) ⬝ᵥ (slot j A *ᵥ x) :=
  regroup id j A f g t x

lemma regroup_complex (j : J) (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (f g : ∀ j, W j → ℂ) (t : H → ℂ) (x : V → ℝ) (y : U → ℝ) :
    productPair (mixedWord j f g) t ⬝ᵥ lift (A *ᵥ prodVec x y) =
      evalPair (slot j A) x y (f j) (complement j g t) :=
  regroup Complex.ofReal j A f g t _

end LogRank.ScaleAssemble
end

-- LogRank.ScaleAssemble.Family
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

def low (t : X → ∀ i, S i → ℝ) (x : X) := product (t x)

def other (j : J) (w : ∀ j, W j → ℝ) (s : H → ℝ) := prodVec (except j w) s

def subtractor (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ) := A - ∑ j, F j

def Family (μ : Law X) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → ∀ j, W j → ℝ) (s : X → H → ℝ) (K a b P Q κ : ℝ)
    (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ) (G : J → Gauge U) : Prop :=
  ∀ j, Correction μ v u (fun x => w x j) (fun x => other j (w x) (s x)) K a b P Q κ
    (slot j A) (slot j (F j)) (G j)

lemma unslot_op {j : J} (h : Op (slot j A) R) : Op A R := by
  have he := (Op.push (split W H j).injective).transpose.on_left h
  rwa [slot,← Matrix.mul_assoc,push_gram (split W H j).injective,Matrix.one_mul] at he

lemma output_nonempty
    {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ} {t : X → ∀ i, S i → ℝ}
    (ht : 0 < τ) (h : τ ≤ |discrepancy μ A v u w t|) :
    Nonempty ((∀ j, W j) × (∀ i, S i)) := by
  by_contra hn
  have hz : A = 0 := by
    ext i j
    exact (hn ⟨i⟩).elim
  simp [ScaleCuts.discrepancy,hz] at h
  exact not_lt_of_ge h ht

lemma dim_rest (j : J) (hn : Nonempty ((∀ j, W j) × H))
    (hd : (Fintype.card ((∀ j, W j) × H) : ℝ) ≤ K^D) :
    (Fintype.card (Rest W j × H) : ℝ) ≤ K^D := by
  obtain ⟨⟨x,y⟩⟩ := hn
  apply le_trans _ hd
  conv_rhs => rw [Fintype.card_congr (split W H j),Fintype.card_prod,Nat.cast_mul]
  apply le_mul_of_one_le_left (by positivity)
  have hx : 1 ≤ Fintype.card (W j) := Fintype.card_pos_iff.mpr ⟨x j⟩
  exact_mod_cast hx

lemma other_unit {s : H → ℝ} {w : ∀ j, W j → ℝ} (j : J) (hw : ∀ j, vnorm (w j) ≤ 1)
    (hs : vnorm s ≤ 1) : vnorm (other j w s) ≤ 1 := by
  rw [other,vnorm_prod]
  exact (mul_le_of_le_one_right (vnorm_nn _) hs).trans (product_unit fun i => hw i.val)

theorem family {α : ℝ} {t : X → ∀ i, S i → ℝ}
    {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
    (h : Budget K a base B D Q (K^α) L) (g : Regularization L)
    (hv : Bdd μ v 1) (hu : Bdd μ u 1) (hw : ∀ x, 0 < μ x → ∀ j, vnorm (w x j) ≤ 1)
    (hs : Bdd μ (low t) 1) (hr : Regular μ K α v u w t)
    (hn : Nonempty ((∀ j, W j) × (∀ i, S i)))
    (hi : (Fintype.card ((∀ j, W j) × (∀ i, S i)):ℝ) ≤ K^D)
    (hd : (Fintype.card U:ℝ) ≤ K^D)
    (hk : 0 < κ) (hk' : κ ≤ 1) (hA : Op A R) (hp : R + (R/κ)^4 ≤ κ*Q) :
    ∃ F G, Family μ v u w (low t) K a base (R/κ) Q κ A F G := by
  have hh (j : J) : ∃ (C : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ) (N : Gauge U),
      Correction μ v u (fun x => w x j) (fun x => other j (w x) (low t x)) K a base (R/κ) Q κ
        (slot j A) (slot j C) N := by
    obtain ⟨hsv,hsu,hm,_,σ,hσ,_,hσw,hsp⟩ := hr ⟨j⟩
    obtain ⟨C,N,hc⟩ := one_cut h g hv hu (w := fun x => w x j)
      (z := fun x => other j (w x) (low t x)) (fun x hx => hw x hx j)
      (fun x hx => other_unit j (hw x hx) (hs x hx)) hsv hsu (hm j) hσ hsp (hσw j)
      (dim_rest j hn hi) hd hk hk' (slot_op j hA) hp
    obtain ⟨C',_,he⟩ := lift_slot j C hc.op
    exact ⟨C',N,he.symm ▸ hc⟩
  choose F G hfg using hh
  exact ⟨F,G,hfg⟩

end LogRank.ScaleAssemble
end

-- LogRank.ScaleAssemble.Signal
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

lemma Family.op (h : Family μ v u w s K a b P Q κ A F G) (hA : Op A R) :
    Op (subtractor A F) (R + Fintype.card J * P^4) := by
  have hh := Op.sum_bound (s := univ) (fun j _ => unslot_op (h j).op)
  rw [card_univ] at hh
  exact hA.sub hh

lemma common_at (j : J) (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (μ : Law X) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → ∀ j, W j → ℝ) (s : X → H → ℝ) :
    common μ A v u (fun x => product (w x)) s =
    common μ (slot j A) v u (fun x => w x j) (fun x => other j (w x) (s x)) := by
  apply μ.E_congr
  intro x _
  simpa only [self_word,other] using
    regroup_real j A (w x) (w x) (s x) (prodVec (v x) (u x))

lemma common_residual (A : Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ)
    (μ : Law X) (v : X → V → ℝ) (u : X → U → ℝ) (w : X → ∀ j, W j → ℝ) (s : X → H → ℝ) :
    common μ (subtractor A F) v u (fun x => product (w x)) s =
      common μ A v u (fun x => product (w x)) s -
      ∑ j, common μ (slot j (F j)) v u (fun x => w x j) (fun x => other j (w x) (s x)) := by
  have he := common_sum μ F v u (fun x => product (w x)) s
  simp_rw [← common_at]
  rw [← he]
  simp only [subtractor,common,sub_mulVec,dotProduct_sub,Law.E_sub]

lemma discrepancy_eq (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (μ : Law X) (v : X → V → ℝ) (u : X → U → ℝ)
    (w : X → ∀ j, W j → ℝ) (t : X → ∀ i, S i → ℝ) :
    ScaleCuts.discrepancy μ A v u w t =
      common μ A v u (fun x => product (w x)) (low t) -
      ∑ j, apart μ (slot j A) v u (fun x => w x j) (fun x => other j (w x) (low t x)) := by
  simp only [ScaleCuts.discrepancy,common,apart,other,low,regroup_real]

theorem Family.signal
    {t : X → ∀ i, S i → ℝ} {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
    {F : J → Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
    (h : Family μ v u w (low t) K a b P Q κ A F G)
    (hd : τ ≤ |ScaleCuts.discrepancy μ A v u w t|) (hk : Fintype.card J * (2*κ) ≤ τ/4) :
    3*τ/4 ≤ |common μ (subtractor A F) v u (fun x => product (w x)) (low t)| := by
  have hh : |ScaleCuts.discrepancy μ A v u w t -
      common μ (subtractor A F) v u (fun x => product (w x)) (low t)| ≤ τ/4 := by
    rw [discrepancy_eq,common_residual,sub_sub_sub_cancel_left,← Finset.sum_sub_distrib]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    apply (sum_le_sum fun j _ => (h j).approx).trans
    rwa [sum_const,card_univ,nsmul_eq_mul]
  have ht := (le_abs_self _).trans ((abs_abs_sub_abs_le_abs_sub _ _).trans hh)
  linarith only [hd,ht]

end LogRank.ScaleAssemble
end
