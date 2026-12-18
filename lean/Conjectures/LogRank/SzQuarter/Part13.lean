import Conjectures.LogRank.SzQuarter.Part12

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentSpan.Storage
noncomputable section
namespace LogRank.TangentSpan
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}

structure Storage (μ : Law X) (f : X → V → ℝ) (r : ℝ) where
  space : Type
  [finite : Fintype space]
  A : Matrix V space ℝ
  size : (Fintype.card space:ℝ) ≤ r
  iso : ∀ v, Aᵀ *ᵥ (A *ᵥ v) = v
  recovers : ∀ x, 0 < μ x → A *ᵥ (Aᵀ *ᵥ f x) = f x

instance {μ : Law X} {f : X → V → ℝ} {r : ℝ} (obj : Storage μ f r) : Fintype obj.space := obj.finite

theorem Width.store (h : Width μ f r) : Nonempty (Storage μ f r) := by
  obtain ⟨I,_,A,v,ha,hf⟩ := h
  obtain ⟨J,_,_,⟨e⟩⟩ := Bridge.svd A
  refine ⟨⟨J,e.U,?_,fun y => ?_,fun x hx => ?_⟩⟩
  · exact (Nat.cast_le.mpr (e.size.trans A.rank_le_card_width)).trans ha
  · rw [mulVec_mulVec,e.left,one_mulVec]
  have he := (hf x hx).trans (congrArg (fun B : Matrix V I ℝ => B *ᵥ v x) e.split)
  simp only [← mulVec_mulVec] at he
  rw [he,mulVec_mulVec _ e.Uᵀ e.U,e.left,one_mulVec]

def Width.storage (h : Width μ f r) : Storage μ f r := Classical.choice h.store

namespace Storage
variable (t : Storage μ f r)

lemma small : Small t.A := by
  intro v
  rw [mv_dot,t.iso]

lemma norm (v : t.space → ℝ) : vnorm (t.A *ᵥ v) = vnorm v := by
  rw [vnorm,mv_dot,t.iso,vnorm]

def read (x : X) : t.space → ℝ := t.Aᵀ *ᵥ f x

lemma read_norm (x : X) (hx : 0 < μ x) : vnorm (t.read x) = vnorm (f x) := by
  rw [← t.norm,read,t.recovers x hx]

def unitField (a : ℝ) (x : X) : t.space → ℝ := a⁻¹ • t.read x

lemma unit_bound {a : ℝ} (ha : 0 ≤ a) (hf : Bdd μ f a) : Bdd μ (t.unitField a) 1 := by
  intro x hx
  rw [unitField,vnorm_scale,t.read_norm x hx,abs_of_nonneg (inv_nonneg.mpr ha)]
  rcases ha.eq_or_lt with h|h
  · simp [← h]
  exact (mul_le_mul_of_nonneg_left (hf x hx) (inv_nonneg.mpr ha)).trans_eq (inv_mul_cancel₀ h.ne')

lemma decode {a : ℝ} (ha : 0 ≤ a) (hf : Bdd μ f a) (x : X) (hx : 0 < μ x) :
    a • (t.A *ᵥ t.unitField a x) = f x := by
  rcases ha.eq_or_lt with h|h
  · have hz := ScaleModel.vnorm_eq_zero.mp (le_antisymm ((hf x hx).trans h.ge) (vnorm_nn _))
    rw [← h,zero_smul,hz]
  rw [unitField,read,mulVec_smul,t.recovers x hx,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

lemma observe {a : ℝ} (ha : 0 ≤ a) (hf : Bdd μ f a) :
    Observable μ (t.unitField a) a f := by
  refine ⟨a • t.A,?_,fun x hx => ?_⟩
  · simpa only [mul_one] using (Op.of_small t.small).scale ha
  rw [smul_mulVec,t.decode ha hf x hx]

end Storage

end LogRank.TangentSpan
end

-- LogRank.TangentAlgebra.Cost
noncomputable section
namespace LogRank.TangentAlgebra
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {n : ℕ} {M : ℝ}

def base (n : ℕ) (M : ℝ) : ℝ := 2 ^ scale n M

lemma scale_lower (n : ℕ) (M : ℝ) : (n+1)^2 ≤ scale n M :=
  Nat.le_add_right _ _

lemma scale_degree (n : ℕ) (M : ℝ) : n+1 ≤ scale n M := by
  exact (show n+1 ≤ (n+1)^2 by nlinarith).trans (scale_lower n M)

lemma base_pow (n : ℕ) (M : ℝ) : (2:ℝ)^(n+1) ≤ base n M :=
  pow_le_pow_right₀ (by norm_num) (scale_degree _ _)

lemma base_two (n : ℕ) (M : ℝ) : 2 ≤ base n M := by
  exact (show (2:ℝ) ≤ 2^(n+1) by
    simpa using (pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (Nat.succ_pos n))).trans
      (base_pow n M)

lemma base_one (n : ℕ) (M : ℝ) : 1 ≤ base n M :=
  one_le_pow₀ (by norm_num)

lemma base_factor (n : ℕ) (hM : 1 ≤ M) : M ≤ base n M := by
  have hp : 0 < M := zero_lt_one.trans_le hM
  apply (log_le_log_iff hp (zero_lt_one.trans_le (base_one n M))).mp
  rw [base,log_pow,← div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_add_left _ _))

lemma base_degree (n : ℕ) (M : ℝ) : (n:ℝ) + 1 ≤ base n M := by
  apply le_trans _ (base_pow n M)
  exact_mod_cast (Nat.lt_two_pow_self (n := n+1)).le

lemma base_product (n : ℕ) (M : ℝ) : productBound n ≤ base n M ^ 2 := by
  rw [productBound,sq]
  exact mul_le_mul (base_degree _ _) ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.le_succ n)).trans (base_pow _ _)) (by positivity) (by unfold base; positivity)

lemma productBound_one (n : ℕ) : 1 ≤ productBound n :=
  one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by norm_num))

lemma polynomialGain_eq (n : ℕ) (M : ℝ) :
    polynomialGain n M = (base n M ^ (1000*(n+1)))⁻¹ := by
  rw [polynomialGain,base,← pow_mul,mul_comm]

lemma polynomialGain_pos (n : ℕ) (M : ℝ) : 0 < polynomialGain n M := by
  unfold polynomialGain
  positivity

lemma polynomialGain_le (n : ℕ) (M : ℝ) :
    polynomialGain n M ≤ (base n M ^ 10)⁻¹ := by
  rw [polynomialGain_eq]
  rw [← one_div,← one_div]
  exact one_div_le_one_div_of_le (by unfold base; positivity)
    (pow_le_pow_right₀ (base_one _ _) (by omega))

lemma polynomialGain_half (n : ℕ) (M : ℝ) : polynomialGain n M ≤ 1/2 := by
  refine (polynomialGain_le _ _).trans ?_
  rw [← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  exact (base_two _ _).trans (le_self_pow₀ (base_one _ _) (by decide))

lemma residualGain_pos (n : ℕ) (M : ℝ) : 0 < residualGain n M :=
  pow_pos (polynomialGain_pos _ _) _

lemma residualGain_half (n : ℕ) (M : ℝ) : residualGain n M ≤ 1/2 := by
  have hp := polynomialGain_half n M
  exact (pow_le_of_le_one (polynomialGain_pos _ _).le (by linarith : polynomialGain n M ≤ 1)
    (by decide : 10 ≠ 0)).trans hp

lemma residualGain_le_one (n : ℕ) (M : ℝ) : residualGain n M ≤ 1 :=
  (residualGain_half _ _).trans (by norm_num)

lemma residualGain_budget (n : ℕ) (hM : 1 ≤ M) :
    16 * productBound n * √M * residualGain n M ≤ polynomialGain n M := by
  have hb := base_one n M
  have hp := polynomialGain_half n M
  have hq := polynomialGain_pos n M
  have hs : √M ≤ base n M := (sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩ : √M ≤ M).trans
    (base_factor n hM)
  have h4 : 16 ≤ base n M ^ 4 := by
    rw [show (16:ℝ) = 2^4 by norm_num]
    exact pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (base_two n M) 4
  have hh : 16 * productBound n * √M ≤ base n M ^ 10 := by
    calc
      _ ≤ base n M ^ 4 * base n M ^ 2 * base n M :=
        mul_le_mul (mul_le_mul h4 (base_product _ _) (zero_le_one.trans (productBound_one _))
          (by positivity)) hs (sqrt_nonneg _) (by positivity)
      _ = base n M ^ 7 := by ring
      _ ≤ _ := pow_le_pow_right₀ hb (by norm_num)
  have he : base n M ^ 10 * polynomialGain n M ≤ 1 :=
    (mul_le_mul_of_nonneg_left (polynomialGain_le _ _) (by positivity)).trans_eq
      (mul_inv_cancel₀ (by positivity))
  rw [residualGain,pow_succ,← mul_assoc]
  refine mul_le_of_le_one_left hq.le ?_
  exact (mul_le_mul hh (pow_le_of_le_one hq.le (by linarith) (by decide : 9 ≠ 0))
    (by positivity) (by positivity)).trans he

lemma scale_log (n : ℕ) (hM : 1 ≤ M) :
    (scale n M : ℝ) * log 2 ≤ 3*((n:ℝ)+1)^2*log (2*M*((n:ℝ)+1)) := by
  have hm := zero_lt_one.trans_le hM
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have hl := log_nonneg hM
  have hc := (Nat.ceil_lt_add_one (div_nonneg hl h₂.le)).le
  have ht := mul_le_mul_of_nonneg_right hc h₂.le
  rw [add_mul,div_mul_cancel₀ _ h₂.ne',one_mul] at ht
  have h₁ : 1 ≤ ((n:ℝ)+1)^2 := one_le_pow₀ (by simp)
  have h₀ : 0 ≤ log ((n:ℝ)+1) := log_nonneg (by simp)
  rw [TangentAlgebra.scale]
  push_cast
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) hm.ne']
  nlinarith only [ht,h₂,hl,mul_le_mul_of_nonneg_right h₁ h₂.le,
    mul_le_mul_of_nonneg_right h₁ hl,mul_nonneg (sq_nonneg ((n:ℝ)+1)) h₀]

theorem residualGain_cost (n : ℕ) (hM : 1 ≤ M) :
    log (2/residualGain n M) ≤ 50000*((n:ℝ)+1)^3*log (2*M*((n:ℝ)+1)) := by
  have hm := zero_lt_one.trans_le hM
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ : 1 ≤ ((n:ℝ)+1)^3 := one_le_pow₀ (by simp)
  have ht : log 2 ≤ log (2*M*((n:ℝ)+1)) :=
    log_le_log (by norm_num) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
  have ht' := h₂.le.trans ht
  have hu : log 2 ≤ ((n:ℝ)+1)^3 * log (2*M*((n:ℝ)+1)) :=
    ht.trans (le_mul_of_one_le_left ht' h₁)
  have hh := mul_le_mul_of_nonneg_left (scale_log n hM) (by positivity : 0 ≤ (n:ℝ)+1)
  rw [residualGain,polynomialGain,log_div (by norm_num) (by positivity),
    log_pow,log_inv,log_pow]
  push_cast
  linarith only [hu,hh,h₂]

end LogRank.TangentAlgebra
end

-- LogRank.TangentBudget.Curve
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

def curve (d : ℝ) (l j : ℕ) : ℝ := (1+(l:ℝ)*d)^j

def forced (d e : ℝ) (l j : ℕ) : ℝ := l*e*curve d l j

variable {d e : ℝ} {l j N n : ℕ}

lemma curve_one (hd : 0 ≤ d) (l j : ℕ) : 1 ≤ curve d l j :=
  one_le_pow₀ (le_add_of_nonneg_right (by positivity))

lemma curve_mono (hd : 0 ≤ d) (hl : l ≤ N) (hj : j ≤ n) : curve d l j ≤ curve d N n := by
  have hn : 1 ≤ 1+(N:ℝ)*d := le_add_of_nonneg_right (by positivity)
  have h : 1+(l:ℝ)*d ≤ 1+(N:ℝ)*d := by gcongr
  exact (pow_le_pow_left₀ (by positivity) h j).trans (pow_le_pow_right₀ hn hj)

lemma curve_step (hd : 0 ≤ d) (l j : ℕ) :
    curve d l (j+1) + d*curve d l j ≤ curve d (l+1) (j+1) := by
  have hu := curve_mono hd (Nat.le_succ l) (le_refl j)
  calc
    _ = curve d l j * (1+((l+1:ℕ):ℝ)*d) := by unfold curve; push_cast; ring
    _ ≤ curve d (l+1) j * (1+((l+1:ℕ):ℝ)*d) :=
      mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := (pow_succ _ _).symm

lemma forced_nonneg (hd : 0 ≤ d) (he : 0 ≤ e) (l j : ℕ) : 0 ≤ forced d e l j :=
  mul_nonneg (by positivity) (zero_le_one.trans (curve_one hd _ _))

lemma forced_mono (hd : 0 ≤ d) (he : 0 ≤ e) (hl : l ≤ N) (hj : j ≤ n) :
    forced d e l j ≤ forced d e N n :=
  mul_le_mul (by gcongr) (curve_mono hd hl hj) (zero_le_one.trans (curve_one hd _ _))
    (by positivity)

lemma forced_zero (d e : ℝ) (j : ℕ) : forced d e 0 j = 0 := by simp [forced]

lemma forced_bottom (d e : ℝ) (l : ℕ) :
    forced d e l 0 + e = forced d e (l+1) 0 := by
  simp only [forced,curve,pow_zero,Nat.cast_add,Nat.cast_one]
  ring

lemma forced_step (hd : 0 ≤ d) (he : 0 ≤ e) (l j : ℕ) :
    forced d e l (j+1) + d*forced d e l j + e ≤ forced d e (l+1) (j+1) := by
  have ht := mul_le_mul_of_nonneg_left (curve_step hd l j) (by positivity : 0 ≤ l*e)
  have he' := le_mul_of_one_le_right he (curve_one hd (l+1) (j+1))
  unfold forced
  rw [Nat.cast_add,Nat.cast_one]
  linarith only [ht,he']

end LogRank.TangentBudget
end

-- LogRank.TangentStates.Plan
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

structure Plan (k R M α : ℝ) (m : ℕ) where
  K : ℝ
  Γ : ℝ
  τ : ℝ
  ε : ℝ
  δ : ℝ
  r : ℝ
  n : ℕ
  J : ℕ
  hp : 0 < K
  hg : 0 < Γ
  ht : 0 < τ
  he : 0 < ε
  he' : ε ≤ 1
  hd : 0 < δ
  hr : 0 < r
  hn : 0 < n
  hn' : 64 ≤ (n:ℝ)*τ^2
  signal : 3*τ ≤ M^(-α)
  cost : 1/M ≤ τ*r
  shift : 2/Γ + δ + δ ≤ τ^2/8
  error : 2 * exp (-1*k*δ^2) ≤ δ * (τ * exp (-(K*R)))
  reference : 2 * (Γ * (n * r)) + 2 * ((1 + log 2 - ((2*(m*n))^J:ℕ) * log ε)/K) <
    ε * (τ^2/4)
  excess : 5 * R < (J:ℝ) * ((3/4)*(-log ε) - 2 * log 2)

end LogRank.TangentStates
end

-- LogRank.TangentStates.Parameters
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {D L s t E : ℝ} {m : ℕ}

def copies (s : ℝ) := ⌈exp (500*s)⌉₊
def scales (L s : ℝ) := ⌈L / (10^5*s)⌉₊

structure Bounds (D L s t E : ℝ) (m : ℕ) : Prop where
  dimension : 1 ≤ D
  large : 10^6 ≤ L
  scale : 1/2 ≤ s
  aux : 1 ≤ m
  degree : log (2*(m:ℝ)) ≤ s
  price : 10^7 * D * s = E
  ambient : 10^4 * E ≤ L
  threshold : 10^4 * E ≤ t

lemma two_log : 1/2 ≤ log 2 ∧ log 2 ≤ 1 := by
  constructor
  · have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
    rw [log_inv] at hh
    linarith
  · linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma exponent_large (h : 1 ≤ D) : 10^13 * (D+1)^2 ≤ exponent D := by
  unfold exponent
  rw [mul_pow]
  have hu := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ D+1) (by decide : 2 ≤ 6)
  exact mul_le_mul (by norm_num) hu (sq_nonneg _) (by positivity)

lemma bounds {k M : ℝ} (hd : 1 ≤ D) (hk : 2 ≤ k) (hm : 1 ≤ m)
    (hl : exponent D ≤ log k) (h₁ : (2*(m:ℝ))^(exponent D) ≤ M)
    (h₂ : M ≤ k^(4*(D+1))) :
    let s := log M / exponent D
    Bounds D (log k) s (log M) (10^7 * D * s) m := by
  intro s
  have ha := exponent_large hd
  have hd' : 0 < D := by linarith
  have hA : 0 < exponent D := by unfold exponent; positivity
  have hM : 0 < M := lt_of_lt_of_le (by positivity) h₁
  have ht : log M = exponent D * s := (mul_div_cancel₀ _ hA.ne').symm
  have h₃ : log (2*(m:ℝ)) ≤ s := by
    have h := log_le_log (by positivity) h₁
    rw [log_rpow (by positivity),ht] at h
    exact le_of_mul_le_mul_left h hA
  have hs : 1/2 ≤ s :=
    two_log.1.trans ((log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ 2*m by linarith [show (1:ℝ) ≤ m from Nat.one_le_cast.mpr hm])).trans h₃)
  have h₄ : 4*(D+1) * (10^4*(10^7*D*s)) ≤ log M := by
    have hv : 4*(D+1)*(10^4*(10^7*D)) ≤ exponent D := by nlinarith [sq_nonneg D]
    rw [ht]
    linarith only [mul_le_mul_of_nonneg_right hv (by linarith : 0 ≤ s)]
  have hu := log_le_log hM h₂
  rw [log_rpow (by linarith)] at hu
  refine ⟨hd,?_,hs,hm,h₃,rfl,le_of_mul_le_mul_left (h₄.trans hu) (by positivity),?_⟩
  · nlinarith only [hl,ha,hd,sq_nonneg D]
  · have hs' : 0 < s := by linarith
    exact (le_mul_of_one_le_left (by positivity)
      (show 1 ≤ 4*(D+1) by linarith)).trans h₄

namespace Bounds

variable (h : Bounds D L s t E m)
include h

lemma pos : 0 < s := by linarith [h.scale]

lemma lower : 10^7*s ≤ E := by
  rw [← h.price]
  nlinarith only [mul_le_mul_of_nonneg_right h.dimension h.pos.le]

lemma lpos : 0 < L := by linarith [h.large]

lemma epos : 0 < E := by linarith [h.lower,h.pos]

lemma dim_le : D ≤ L := by
  nlinarith only [h.price, h.ambient,mul_le_mul_of_nonneg_left h.scale
    (show 0 ≤ D by linarith [h.dimension]),h.dimension]

end Bounds
end LogRank.TangentStates
end

-- LogRank.TangentStates.Grid
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {D L s t E : ℝ} {m : ℕ}

namespace Bounds

variable (h : Bounds D L s t E m)
include h

omit h in
lemma npos : 0 < copies s := Nat.ceil_pos.mpr (exp_pos _)

lemma copies_le : (copies s:ℝ) ≤ exp (502*s) := by
  have h₁ : 1 ≤ exp (500*s) := one_le_exp_iff.mpr (by linarith [h.pos])
  refine (Nat.ceil_lt_add_one (exp_pos (500*s)).le).le.trans ?_
  rw [show 502*s = 500*s + 2*s by ring,exp_add]
  have h₂ : 2 ≤ exp (2*s) := by linarith [h.scale,add_one_le_exp (2*s)]
  linarith [mul_le_mul_of_nonneg_left h₂ (exp_pos (500*s)).le]

lemma copies_big : 64 ≤ (copies s:ℝ) * exp (-200*s)^2 := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.le_ceil (exp (500*s))) (sq_nonneg _))
  rw [sq,← exp_add,← exp_add,show 500*s + (-200*s + -200*s) = 50*s+50*s by ring,exp_add]
  have hg : 8 ≤ exp (50*s) := by linarith [add_one_le_exp (50*s), h.scale]
  nlinarith only [hg]

lemma grid_le : ((scales L s : ℕ) : ℝ) * (503*s) ≤ L/64 := by
  have := h.pos
  have hL := h.lpos
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / (10^5*s))
  have ht := mul_le_mul_of_nonneg_right hc.le (by positivity : 0 ≤ 10^5*s)
  rw [add_mul,div_mul_cancel₀ _ (by positivity)] at ht
  unfold scales
  linarith only [ht,h.lower,h.ambient,h.pos]

lemma grid : (((2*(m*copies s))^(scales L s) : ℕ) : ℝ) ≤ exp (L/64) := by
  have hm := h.aux
  have hn := npos (s := s)
  rw [← log_le_iff_le_exp (by positivity),Nat.cast_pow,log_pow,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_ofNat,← mul_assoc,log_mul (by positivity) (by positivity)]
  have ht := log_le_log (by positivity) h.copies_le
  rw [log_exp] at ht
  exact (mul_le_mul_of_nonneg_left (by linarith [h.degree] :
    log (2*(m:ℝ)) + log (copies s:ℝ) ≤ 503*s) (Nat.cast_nonneg _)).trans h.grid_le

lemma excess : 5 * (D * L) <
    (scales L s:ℝ) * ((3/4)*(-log (exp (-E))) - 2 * log 2) := by
  have hs := h.pos
  have hL := h.lpos
  have hD : 0 < D := by linarith [h.dimension]
  have hx := (div_le_iff₀ (by positivity : 0 < 10^5*s)).mp (Nat.le_ceil (L/(10^5*s)))
  unfold scales
  rw [log_exp]
  have ht : 10 * D * (10^5*s) ≤ (3/4)* - -E - 2 * log 2 := by
    nlinarith only [h.price,h.lower,h.scale,two_log.2]
  linarith only [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) ⌈L/(10^5*s)⌉₊),
    mul_le_mul_of_nonneg_left hx hD.le,mul_pos hD hL]

end Bounds
end LogRank.TangentStates
end

-- LogRank.TangentStates.Concentration
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {D L s t E : ℝ} {m : ℕ}

namespace Bounds

variable (h : Bounds D L s t E m)
include h

lemma absorb : L ≤ exp (L/64) := by
  rw [show L/64 = L/128 + L/128 by ring,exp_add]
  have h₁ : 0 ≤ L/128 + 1 := by linarith [h.large]
  have h₂ := mul_self_le_mul_self h₁ (add_one_le_exp (L/128))
  nlinarith only [h₂,mul_nonneg (show 0 ≤ L by linarith [h.large])
    (show 0 ≤ L-10^6 by linarith [h.large]),h.large]

lemma signal : 3 * exp (-200*s) ≤ exp (-100*s) := by
  rw [show -100*s = 100*s + -200*s by ring, exp_add]
  exact mul_le_mul_of_nonneg_right (by linarith [add_one_le_exp (100*s),h.scale]) (exp_pos _).le

lemma cost : 1 / exp t ≤ exp (-200*s) * exp (-t/2) := by
  rw [one_div,← exp_neg,← exp_add,exp_le_exp]
  linarith only [h.lower,h.threshold,h.pos]

lemma shift : 2 / exp (500*s) + exp (-500*s) + exp (-500*s) ≤ exp (-200*s)^2/8 := by
  have ht : 32 ≤ exp (100*s) := by linarith [h.scale,add_one_le_exp (100*s)]
  rw [div_eq_mul_inv,← exp_neg,← neg_mul,sq,← exp_add,
    show -200*s + -200*s = 100*s + -500*s by ring, exp_add]
  linarith only [mul_le_mul_of_nonneg_right ht (exp_pos (-500*s)).le]

lemma error : 2 * exp (-1 * exp L * exp (-500*s)^2) ≤
    exp (-500*s) * (exp (-200*s) * exp (-(exp (L/4) * (D*L)))) := by
  have hl := h.lpos
  have hd : 0 ≤ D := by linarith [h.dimension]
  have hp : exp (L/4) * (D*L) ≤ exp (L/2) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (h.dim_le.trans h.absorb) h.absorb hl.le
      (exp_pos _).le) (exp_pos (L/4)).le).trans ?_
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith
  have hn : log 2 + 700*s ≤ exp (L/2) := by
    linarith only [two_log.2,h.scale,h.lower,h.ambient,add_one_le_exp (L/2)]
  have he : 2 * exp (L/2) ≤ exp (L+(-500*s + -500*s)) := by
    rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (exp_pos _).ne',
      log_exp,log_exp]
    linarith only [two_log.2,h.scale,h.lower,h.ambient]
  rw [neg_one_mul,neg_mul,sq,← exp_add,← exp_add,← log_le_log_iff (by positivity)
    (by positivity),log_mul (by norm_num) (exp_pos _).ne',log_exp,
    ← exp_add,← exp_add,log_exp]
  linarith only [he,hp,hn]

end Bounds
end LogRank.TangentStates
end

-- LogRank.TangentStates.Price
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {D L s t E : ℝ} {m : ℕ}

namespace Bounds

variable (h : Bounds D L s t E m)
include h

lemma first_price : exp (500*s) * ((copies s:ℝ) * exp (-t/2)) ≤ exp (-2*E) := by
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h.copies_le
    (exp_pos (-t/2)).le) (exp_pos _).le).trans ?_
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [h.lower,h.threshold,h.pos]

lemma entropy_price : (1 + log 2 -
    (((2*(m*copies s))^(scales L s) : ℕ):ℝ) * log (exp (-E))) / exp (L/4) ≤ exp (-2*E) := by
  have h₁ : 1 + log 2 ≤ exp (L/32) := by
    linarith only [h.large,two_log.2,add_one_le_exp (L/32)]
  have h₂ : (((2*(m*copies s))^(scales L s) : ℕ):ℝ) * E ≤ exp (L/32) := by
    refine (mul_le_mul h.grid ((show E ≤ L by linarith [h.epos,h.ambient]).trans h.absorb)
      h.epos.le (exp_pos _).le).trans_eq ?_
    rw [← exp_add]
    congr 1
    ring
  rw [log_exp,div_le_iff₀ (exp_pos _)]
  refine le_trans (b := 2*exp (L/32)) (by linarith only [h₁,h₂]) ?_
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by norm_num) (exp_pos _).ne',
    log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp,log_exp]
  linarith only [h.large,h.ambient,two_log.2]

lemma reference : 2 * (exp (500*s) * ((copies s:ℝ) * exp (-t/2))) + 2 *
    ((1 + log 2 - (((2*(m*copies s))^(scales L s) : ℕ):ℝ) * log (exp (-E))) /
      exp (L/4)) < exp (-E) * (exp (-200*s)^2/4) := by
  have h₀ : 16 < exp (E - 400*s) := by
    linarith only [h.scale,h.lower,add_one_le_exp (E-400*s)]
  have hu := mul_lt_mul_of_pos_right h₀ (exp_pos (-2*E))
  rw [← exp_add,show E-400*s + -2*E = -E + (-200*s + -200*s) by ring,
    exp_add,exp_add] at hu
  linarith only [h.first_price,h.entropy_price,hu]

end Bounds
end LogRank.TangentStates
end

-- LogRank.TangentStates.Response
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  {n : ℕ} {Q : Mat (ι × κ)} {L : Mat ι} {G : Mat (ι × (Fin n → κ))}
  {v : κ → ℝ} {f : ι → ℝ}

lemma response_loss (hn : 0 < n) (hq : Contractive Q)
    (hl : Lᵀ = L) (hi : Contractive L)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G)
    (hv : v ⬝ᵥ v = 1) (hf : f ⬝ᵥ f ≤ 1) :
    quad (1-G) (pairVec (L *ᵥ (fixRight Q v *ᵥ f)) (copiesVec (Fin n) v)) ≤ 4/n := by
  let c := copiesVec (Fin n) v
  let u := pairVec f c
  let B := amplify n Q
  let P := L ⊗ₖ (1 : Mat (Fin n → κ))
  let R := 1-G
  let y := pairVec (L *ᵥ (fixRight Q v *ᵥ f)) c
  have ht : u ⬝ᵥ u ≤ 1 := by
    rw [show u = pairVec f c from rfl,pair_dot,show c ⬝ᵥ c = 1 from copies_unit v hv,mul_one]
    exact hf
  have h₁ : (R *ᵥ (P *ᵥ (B *ᵥ u))) ⬝ᵥ (R *ᵥ (P *ᵥ (B *ᵥ u))) ≤ (n:ℝ)⁻¹ :=
    (projected_image (amplify_effect hn hq) (kron_symm hl) (by positivity) hg u).trans
      (mul_le_of_le_one_right (by positivity) ht)
  have hr : Small R := effect_norm hg.effect_low
  have hp : Small P := CubeJets.small_kron (effect_norm hi) (by intro v; rw [one_mulVec])
  have h₂ : (R *ᵥ (P *ᵥ noise n Q f v)) ⬝ᵥ (R *ᵥ (P *ᵥ noise n Q f v)) ≤ 1/n :=
    (hr _).trans ((hp _).trans ((noise_bound hn hq hv f).trans
      (div_le_div_of_nonneg_right hf (Nat.cast_nonneg _))))
  have he : y = (P *ᵥ (B *ᵥ u)) - (P *ᵥ noise n Q f v) := by
    unfold noise
    rw [mulVec_sub]
    change y = (P *ᵥ (B *ᵥ u)) - (P *ᵥ (B *ᵥ u) - P *ᵥ pairVec (fixRight Q v *ᵥ f) c)
    rw [sub_sub_cancel]
    unfold P y
    rw [kron_pair,one_mulVec]
  change quad R y ≤ _
  rw [← project_norm hg.symm_low hg.idem_low,he,mulVec_sub]
  refine (dot_sub_bound _ _).trans ?_
  rw [div_eq_mul_inv] at h₂ ⊢
  unfold R at h₁ h₂
  linarith only [h₁,h₂]

lemma response_success {τ : ℝ} (ht : 0 < τ) (hn : 0 < n) (hn' : 64 ≤ (n:ℝ)*τ^2)
    (hq : Contractive Q) (hl : Lᵀ = L) (hi : Contractive L)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G)
    (hv : v ⬝ᵥ v = 1) (hf : f ⬝ᵥ f ≤ 1)
    (hy : τ^2/4 ≤ (L *ᵥ (fixRight Q v *ᵥ f)) ⬝ᵥ (L *ᵥ (fixRight Q v *ᵥ f))) :
    3/4 ≤ quad G (pairVec (direction (L *ᵥ (fixRight Q v *ᵥ f))) (copiesVec (Fin n) v)) := by
  let y := L *ᵥ (fixRight Q v *ᵥ f)
  have hp : 0 < y ⬝ᵥ y := lt_of_lt_of_le (by positivity) hy
  have hh := response_loss hn hq hl hi hg hv hf
  rw [quad_sub,quad_one,pair_dot,copies_unit v hv,mul_one,← fixRight_quad] at hh
  rw [← fixRight_quad]
  apply le_of_mul_le_mul_left _ hp
  rw [direction_quad hp]
  have hu : 4/(n:ℝ) ≤ τ^2/16 := by
    rw [div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith
  unfold y
  linarith

lemma retain {τ : ℝ} {f g : ι → ℝ} {W : Mat ι}
    (ht : 0 < τ) (hf : f ⬝ᵥ f ≤ 1) (hg : g ⬝ᵥ g ≤ 1) (h : τ ≤ f ⬝ᵥ g)
    (hs : Wᵀ = W) (hi : Contractive W) (hw : quad W f ≤ τ^2/4) :
    τ^2/4 ≤ ((1-W) *ᵥ g) ⬝ᵥ ((1-W) *ᵥ g) := by
  have hb := (dot_cs (W *ᵥ f) g).trans (mul_le_of_le_one_right (dot_nn _) hg)
  rw [← quad_gram] at hb
  have hb := hb.trans (effect_sq hi f)
  have ha : τ/2 ≤ f ⬝ᵥ ((1-W) *ᵥ g) := by
    rw [sub_mulVec,one_mulVec,dotProduct_sub,mv_dot W,hs]
    nlinarith
  simpa only [div_pow,show (2:ℝ)^2 = 4 from by norm_num] using
    response_lower (half_pos ht).le hf ha

lemma reference_cost (hn : 0 < n) (hq : Contractive Q)
    {A : Mat ι} (ha : A.PosSemidef) (hs : Lᵀ = L) (hl : Dom (L * A * L) A)
    (hg : Cut (lifted L n Q) (n:ℝ)⁻¹ G) (hv : v ⬝ᵥ v = 1) :
    (fixRight G (copiesVec (Fin n) v) * A).trace ≤ n * (fixRight Q v * A).trace := by
  have ht := (hg.high.compress (appendVec (ι := ι) (copiesVec (Fin n) v))).pair ha
  rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,trace_smul,smul_eq_mul,← fixRight,
    ← fixRight,lifted,fixRight_kron,amplify_eq hn hv,hs] at ht
  apply (inv_mul_le_iff₀ (by positivity : (0:ℝ) < n)).mp
  refine ht.trans ?_
  have hu := hl.pair (hq.fixRight hv).1
  rw [trace_mul_comm A] at hu
  convert hu using 1
  rw [Matrix.mul_assoc _ L A,trace_mul_comm (L * fixRight Q v),← Matrix.mul_assoc]

end LogRank.TangentStates
end

-- LogRank.TangentStates.Independent
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

theorem reference_tail (a : Signal μ ι) {K D τ ε : ℝ} {N : ℕ} {W F Ω : Mat ι}
    (hk : 0 < K) (ht : 0 < τ) (he : 0 < ε)
    (hb : a.Balanced K) (hw : Clip Ω a.ensemble.state.A D W)
    (hf : Contractive F) (g : X → ι → ℝ)
    (ha : ∀ x, a.v x = direction (g x))
    (hu : ∀ x, 0 < μ x → 0 < g x ⬝ᵥ g x ∧ g x ⬝ᵥ g x ≤ 1)
    (A : X → Prop) (hs : 1/2 ≤ μ.prob A)
    (hy : ∀ x, 0 < μ x → A x → τ^2/4 ≤ (W *ᵥ g x) ⬝ᵥ (W *ᵥ g x))
    (hc : 2 * (D * (F * Ω).trace) + 2 * ((1 + log 2 - N * log ε)/K) < ε * (τ^2/4)) :
    (μ.condition A).prob (fun x => ε < quad F (direction (W *ᵥ g x))) ≤ ε^N := by
  by_contra! h
  let B := fun x => A x ∧ ε < quad F (direction (W *ᵥ g x))
  have hz : ε^N / 2 ≤ μ.prob B := tail_event he hs h
  have hp : 0 < μ.prob B := lt_of_lt_of_le (by positivity) hz
  let T := Wᵀ * F * W
  have hT : Contractive T := compress_effect hf (effect_norm hw.effect)
  have h₁ : ε * (τ^2/4) ≤ (μ.condition B).E (fun x => quad T (a.v x)) := by
    rw [← (μ.condition B).E_const (ε * (τ^2/4))]
    refine Law.E_mono _ ?_
    intro x hx
    obtain ⟨hx,hA,hB⟩ := (μ.condition_pos_iff _ hp _).mp hx
    obtain ⟨hg,hg'⟩ := hu x hx
    have h' := hy x hx hA
    rw [ha]
    exact direction_rare hg hg' hf.1 he h' (lt_of_lt_of_le (by positivity) h') hB
  have hW : (T * a.ensemble.state.A).trace ≤ D * (F * Ω).trace := by
    have hr := hw.other.pair hf.1
    rw [Matrix.smul_mul,trace_smul,smul_eq_mul,trace_mul_comm Ω] at hr
    change (Wᵀ * F * W * a.ensemble.state.A).trace ≤ _
    rw [symm_of_psd hw.effect.1,Matrix.mul_assoc _ W a.ensemble.state.A,
      trace_mul_comm (W * F),← Matrix.mul_assoc]
    exact hr
  refine hc.not_ge ((h₁.trans (a.onEvent_test hk hb hp hT)).trans ?_)
  exact add_le_add (mul_le_mul_of_nonneg_left hW (by norm_num))
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (tail_log he hz) hk.le)
      (by norm_num))

end LogRank.TangentStates
end

-- LogRank.TangentStates.Groups
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

variable (a : Signal μ ι) (b : Signal μ κ) {L : ℝ}

lemma potential_first {d : ℕ} (hι : log (Fintype.card ι:ℝ) ≤ L)
    (hcard : log (Fintype.card κ:ℝ) ≤ d*L) :
    a.potential b d 1 ≤ 5 * d * L := by
  have hb := b.H_le.trans hcard
  have hs := a.S_mono b d 0 0 1
  have hm := a.S_mult b 1 0 d
  simp only [zero_add,add_zero,mul_zero,mul_one] at hs hm
  have h₁ : a.S b 1 0 = a.H := by rw [Signal.S_left]; exact a.ensemble.H_one
  have h₂ : a.S b 0 1 = b.H := by rw [Signal.S_right]; exact b.ensemble.H_one
  rw [Signal.potential,mul_one]
  rw [h₂] at hs
  have ht := mul_le_mul_of_nonneg_left (h₁.le.trans (a.H_le.trans hι)) (Nat.cast_nonneg (α := ℝ) d)
  linarith

theorem telescope {d J : ℕ} {c : ℝ} (hd : 0 < d)
    (hι : log (Fintype.card ι:ℝ) ≤ L)
    (hcard : log (Fintype.card κ:ℝ) ≤ d*L)
    (hg : ∀ j < J, ((2*d:ℕ)^j:ℝ) * c ≤ a.gain b ((2*d)^j)) :
    (J:ℝ) * c ≤ 5 * L := by
  have h (j : ℕ) (hj : j ≤ J) : a.potential b d ((2*d)^j) ≤
      ((2*d:ℕ)^j:ℝ) * (a.potential b d 1 - j*d*c) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',Nat.cast_succ]
      refine (a.potential_step b d _).trans ?_
      have h₁ := ih (Nat.le_of_succ_le hj)
      have h₂ := mul_le_mul_of_nonneg_left (hg j hj) (Nat.cast_nonneg (α := ℝ) d)
      push_cast
      push_cast at h₁ h₂
      have h₃ := mul_le_mul_of_nonneg_left (sub_le_sub h₁ h₂)
        (show (0:ℝ) ≤ 2*d by positivity)
      linarith
  have h₀ := le_trans (a.potential_nonneg b _ _) (h J le_rfl)
  have h' : 0 ≤ a.potential b d 1 - J*d*c :=
    nonneg_of_mul_nonneg_right h₀ (by positivity)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < d by positivity)
  linarith [potential_first a b hι hcard]

theorem grouped {G : Mat (ι × κ)} {ε : ℝ} {d J : ℕ}
    (hs : Gᵀ = G) (hi : G * G = G)
    (hd : 0 < d) (hι : log (Fintype.card ι:ℝ) ≤ L)
    (hcard : log (Fintype.card κ:ℝ) ≤ d*L)
    (he : 0 < ε) (he' : ε ≤ 1)
    (hc : 3/4 ≤ μ.E (fun x => quad G (pairVec (a.v x) (b.v x))))
    (h : ∀ z, 0 < μ z →
      μ.prob (fun x => ε < quad G (pairVec (a.v x) (b.v z))) ≤ ε^((2*d)^J)) :
    (J:ℝ) * ((3/4)*(-log ε) - 2 * log 2) ≤ 5 * L := by
  apply telescope a b hd hι hcard
  intro j hj
  rw [← Nat.cast_pow]
  refine a.measure b (n := (2*d)^j) (yesNo G hs hi) he he' (by positivity) hc ?_
  intro z hz
  exact (h z hz).trans (pow_le_pow_of_le_one he.le he'
    (Nat.pow_le_pow_right (by positivity) hj.le))

end LogRank.TangentStates
end

-- LogRank.TangentStates.Obstruction
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

theorem obstruction {Q : Mat (ι × κ)} (hq : Contractive Q)
    (f : X → ι → ℝ) (v : X → κ → ℝ)
    {K D τ ε α R : ℝ} {Ω : Mat ι} (hΩ : Ω.PosSemidef) {n J b : ℕ}
    (hk : 0 < K) (hd : 0 < D) (ht : 0 < τ) (he : 0 < ε) (he' : ε ≤ 1)
    (hn : 0 < n) (hn' : 64 ≤ (n:ℝ)*τ^2)
    (hb : 0 < b) (hι : log (Fintype.card ι:ℝ) ≤ R)
    (hcard : log (Fintype.card κ:ℝ) ≤ b*R)
    (hf : ∀ x, 0 < μ x → f x ⬝ᵥ f x ≤ 1)
    (hv : ∀ x, 0 < μ x → v x ⬝ᵥ v x = 1)
    (hs : ∀ x, 0 < μ x → τ ≤ quad Q (pairVec (f x) (v x)))
    (htr : ∀ x, 0 < μ x → (fixRight Q (v x) * Ω).trace ≤ α)
    (a : Signal μ ι) (ha : ∀ x, a.v x = direction (response Q f v x))
    (ha' : a.Balanced K)
    (hcap : ∀ W : Mat ι, Contractive W → (W * Ω).trace ≤ 2/D →
      μ.E (fun x => quad W (f x)) ≤ τ^2/8)
    (hc : 2 * (D * (n * α)) + 2 * ((1 + log 2 - ((2*(b*n))^J:ℕ) * log ε)/K) <
      ε * (τ^2/4)) :
    (J:ℝ) * ((3/4)*(-log ε) - 2 * log 2) ≤ 5 * R := by
  obtain ⟨L,hw⟩ := clip hΩ a.ensemble.state.psd a.ensemble.state.tr.le hd
  let W := 1-L
  have hw' : Contractive W := complement hw.effect
  have hl := symm_of_psd hw.effect.1
  let g := response Q f v
  let A := fun x => quad W (f x) ≤ τ^2/4
  have ht' : 0 < τ^2/4 := by positivity
  have hA : 1/2 ≤ μ.prob A := by
    apply half_mass ht' (fun x => quad_nonneg hw'.1 (f x))
    linarith only [hcap W hw' hw.loss]
  have hA' : 0 < μ.prob A := lt_of_lt_of_le (by norm_num) hA
  have hu (x) (hx : 0 < μ x) : 0 < g x ⬝ᵥ g x ∧ g x ⬝ᵥ g x ≤ 1 :=
    response_bounds hq ht (hf x hx) (hv x hx) (hs x hx)
  have hy (x) (hx : 0 < μ x) (hax : A x) : τ^2/4 ≤ (L *ᵥ g x) ⬝ᵥ (L *ᵥ g x) := by
    have h := hs x hx
    rw [← fixRight_quad] at h
    simpa only [W,sub_sub_cancel] using
      retain ht (hf x hx) (hu x hx).2 h (symm_of_psd hw'.1) hw' hax
  obtain ⟨G,hg⟩ := cut_exists (lifted_pos (L := L) hn hq)
    (show 0 ≤ (n:ℝ)⁻¹ by positivity)
  let u : Signal (μ.condition A) ι := ⟨fun x => direction (L *ᵥ g x),fun x hx => by
    obtain ⟨hx,hax⟩ := (μ.condition_pos_iff _ hA' _).mp hx
    exact direction_unit (ht'.trans_le (hy x hx hax))⟩
  let w : Signal (μ.condition A) (Fin n → κ) := ⟨fun x => copiesVec (Fin n) (v x),
    fun x hx => copies_unit _ (hv x (event_ac μ A x hx))⟩
  have hdim : log (Fintype.card (Fin n → κ):ℝ) ≤ ((b*n:ℕ):ℝ)*R := by
    rw [Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,log_pow,Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left hcard (Nat.cast_nonneg (α := ℝ) n)).trans_eq (by ring)
  refine grouped u w hg.symm hg.idem (Nat.mul_pos hb hn) hι hdim he he' ?_ ?_
  · rw [← (μ.condition A).E_const (3/4)]
    refine Law.E_mono _ ?_
    intro x hx
    obtain ⟨hx,hax⟩ := (μ.condition_pos_iff _ hA' _).mp hx
    exact response_success ht hn hn' hq hl hw.effect hg
      (hv x hx) (hf x hx) (hy x hx hax)
  intro z hz
  have hz' := event_ac μ A z hz
  let F := fixRight G (w.v z)
  have hF : Contractive F := hg.effect.fixRight (w.unit z hz)
  have htrace : (F * Ω).trace ≤ n*α :=
    (reference_cost hn hq hΩ hl hw.same hg (hv z hz')).trans
      (mul_le_mul_of_nonneg_left (htr z hz') (Nat.cast_nonneg _))
  have htail := reference_tail (N := (2*(b*n))^J) a hk ht he ha' hw hF g ha hu A hA hy
    (lt_of_le_of_lt (add_le_add (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left htrace hd.le) (by norm_num)) le_rfl) hc)
  simp only [F,fixRight_quad] at htail
  exact htail

end LogRank.TangentStates
end

-- LogRank.CubePower.Events
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  [DecidableEq ι] [DecidableEq κ] [DecidableEq τ] [DecidableEq σ] {μ : Law X}

lemma event_large {u t : X → ℝ} {τ r : ℝ} (ht : 0 ≤ τ) (hr : 0 < r)
    (hu : ∀ x, 0 < μ x → u x ≤ 1)
    (hv : ∀ x, 0 < μ x → 0 ≤ t x)
    (he : 3 * τ ≤ μ.E u) (ha : μ.E t ≤ τ * r) :
    τ ≤ μ.prob (fun x => τ ≤ u x ∧ t x ≤ r) := by
  let A := fun x => τ ≤ u x ∧ t x ≤ r
  have hh : (μ.E u) * r ≤ τ*r + μ.prob A * r + μ.E t := by
    rw [Law.prob_E,← μ.E_const (τ*r),← Law.E_mul_right,← Law.E_mul_right,
      ← Law.E_add,← Law.E_add]
    refine μ.E_mono ?_
    intro x hx
    split
    next =>
      rw [one_mul]
      linarith [mul_nonneg ht hr.le,mul_le_of_le_one_left hr.le (hu x hx),hv x hx]
    next h =>
      rw [zero_mul,add_zero]
      by_cases hτ : τ ≤ u x
      · have h' : r < t x := lt_of_not_ge fun h' => h ⟨hτ,h'⟩
        linarith [mul_nonneg ht hr.le,mul_le_of_le_one_left hr.le (hu x hx)]
      linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hτ) hr.le,hv x hx]
  change τ ≤ μ.prob A
  apply le_of_mul_le_mul_right _ hr
  linarith [mul_le_mul_of_nonneg_right he hr.le]

lemma success_event {Q : Mat (ι × κ)} (hq : Contractive Q)
    (f : X → ι → ℝ) (v : X → κ → ℝ) {τ r : ℝ}
    (ht : 0 < τ) (hr : 0 < r)
    (hf : ∀ x, 0 < μ x → f x ⬝ᵥ f x ≤ 1)
    (hv : ∀ x, 0 < μ x → v x ⬝ᵥ v x ≤ 1)
    (he : 3 * τ ≤ μ.E (fun x => quad Q (pairVec (f x) (v x))))
    (ha : μ.E (fun x => (fixRight Q (v x)).trace) ≤ τ*r) :
    ∃ S : X → Prop, τ ≤ μ.prob S ∧ ∀ x, 0 < μ x → S x →
      direction (v x) ⬝ᵥ direction (v x) = 1 ∧
      τ ≤ quad Q (pairVec (f x) (direction (v x))) ∧
      (fixRight Q (direction (v x))).trace ≤ r/τ := by
  have hu (x) (hx : 0 < μ x) : quad Q (pairVec (f x) (v x)) ≤ v x ⬝ᵥ v x := by
    refine (hq.le _).trans ?_
    rw [pair_dot]
    exact mul_le_of_le_one_left (dot_nn _) (hf x hx)
  refine ⟨_,event_large ht.le hr (fun x hx => (hu x hx).trans (hv x hx))
    (fun x hx => (fixRight_effect hq (hv x hx)).1.trace_nonneg) he ha,?_⟩
  rintro x hx ⟨h₁,h₂⟩
  have hvo := h₁.trans (hu x hx)
  have hp := ht.trans_le hvo
  refine ⟨direction_unit hp,h₁.trans (direction_raises hq hp (hv x hx)),?_⟩
  rw [le_div_iff₀ ht,mul_comm]
  exact (mul_le_mul_of_nonneg_right hvo (hq.fixRight (direction_unit hp)).1.trace_nonneg).trans
    ((direction_trace hp Q).le.trans h₂)

def Posterior (μ : Law X) (f : X → ι → ℝ) (p C η : ℝ) : Prop :=
  ∀ ρ : Law X, ρ.AC μ → ∀ H : Mat ι, Contractive H →
    ρ.E (fun x => quad H (f x)) ≤ C * H.trace / p + η * (1 + ρ.KL μ)

lemma posterior_selected {p C η D K τ : ℝ} {f : X → ι → ℝ}
    (h : Posterior μ f p C η) (hc : 0 ≤ C) (he : 0 ≤ η)
    (hd : 0 < D) (ht : 0 < τ) {S B : X → Prop} (hs : τ ≤ μ.prob S)
    (hb : 0 < (μ.condition S).prob B) (hk : -log ((μ.condition S).prob B) ≤
      K * log (Fintype.card ι:ℝ))
    (hr : C / D + η * (1 + (-log τ + K * log (Fintype.card ι:ℝ))) ≤ τ^2/8)
    (W : Mat ι) (hw : Contractive W) (hm : D/p * W.trace ≤ 1) :
    ((μ.condition S).condition B).E (fun x => quad W (f x)) ≤ τ^2/8 := by
  have hs' := ht.trans_le hs
  rw [event_condition μ S B hs' hb]
  have ha := mul_pos hs' hb
  rw [event_prob] at ha
  refine (h _ (event_ac _ _) W hw).trans (le_trans ?_ hr)
  apply add_le_add
  · have h' : W.trace / p ≤ 1/D := by
      rw [le_div_iff₀ hd]
      convert hm using 1
      ring
    simpa only [← mul_div_assoc,mul_one] using mul_le_mul_of_nonneg_left h' hc
  rw [event_kl μ _ ha,← event_prob,log_mul hs'.ne' hb.ne']
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) he
  linarith [log_le_log ht hs]

end LogRank.CubePower
end

-- LogRank.TangentStates.Posterior
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

omit [DecidableEq ι] [DecidableEq κ] in
lemma change_average {A : X → Prop} {g : X → ℝ} {t u : ℝ} (hp : 0 < μ.prob A)
    (ht : 0 ≤ t) (hg : ∀ x, 0 < μ x → g x ≤ 1)
    (hu : μ.prob (fun x => t < g x) ≤ u * μ.prob A) :
    (μ.condition A).E g ≤ t + u := by
  apply le_of_mul_le_mul_left _ hp
  rw [event_expect,mul_add,mul_comm _ u]
  refine le_trans ?_ (add_le_add le_rfl hu)
  rw [Law.prob_E,Law.prob_E,← Law.E_mul_right,← Law.E_add]
  refine μ.E_mono fun x hx => ?_
  split <;> split <;> simp only [zero_mul,one_mul] <;> linarith [hg x hx]

lemma cap_selected (a : Signal μ ι) {k D τ δ K R : ℝ} {S B : X → Prop}
    (hc : a.ensemble.Cap 2 1 k)
    (hτ : 0 < τ) (hδ : 0 < δ)
    (hs : τ ≤ μ.prob S) (hb : 0 < (μ.condition S).prob B)
    (hk : -log ((μ.condition S).prob B) ≤ K*R)
    (ht : 2/D + δ + δ ≤ τ^2/8)
    (hu : 2 * exp (-1*k*δ^2) ≤ δ * (τ * exp (-(K*R))))
    (W : Mat ι) (hw : Contractive W) (hm : (W * a.ensemble.state.A).trace ≤ 2/D) :
    ((μ.condition S).condition B).E (fun x => quad W (a.v x)) ≤ τ^2/8 := by
  have hs' := hτ.trans_le hs
  rw [event_condition μ S B hs' hb]
  have hp := mul_pos hs' hb
  rw [event_prob] at hp
  have he : a.ensemble.μ.E (a.ensemble.test W) ≤ 2/D := (a.ensemble.mean_test W).le.trans hm
  have hn : 0 ≤ a.ensemble.μ.E (a.ensemble.test W) :=
    (a.ensemble.mean_test W).symm ▸ psd_pair hw.1 a.ensemble.state.psd
  refine le_trans (change_average (g := a.ensemble.test W) hp (add_nonneg hn hδ.le)
    (fun x hx => (hw.le _).trans_eq (a.unit x hx)) ?_) ((add_le_add
      (add_le_add he le_rfl) le_rfl).trans ht)
  refine (hc W hw δ hδ).trans (hu.trans ?_)
  rw [← event_prob]
  have h₁ : exp (-(K*R)) ≤ (μ.condition S).prob B := by
    exact (exp_le_exp.mpr (neg_le.mp hk)).trans_eq (exp_log hb)
  exact mul_le_mul_of_nonneg_left (mul_le_mul hs h₁ (exp_pos _).le hs'.le) hδ.le

omit [DecidableEq κ] in
lemma independent (a : Signal μ ι) (b : Signal μ κ) (F : Mat (ι × κ)) :
    μ.E (fun z => (fixRight F (b.v z) * a.ensemble.state.A).trace) =
      (F * (a.independent b).ensemble.state.A).trace := by
  rw [← (a.independent b).ensemble.mean_test]
  change _ = (μ.samples Bool).E fun w => quad F (pairVec (a.v (w true)) (b.v (w false)))
  rw [samples_bool μ (fun x z => quad F (pairVec (a.v x) (b.v z)))]
  refine μ.E_congr fun z _ => ?_
  rw [← a.ensemble.mean_test]
  exact μ.E_congr fun x _ => fixRight_quad _ _ _

end LogRank.TangentStates
end

-- LogRank.TangentStates.Run
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

theorem Plan.run {k R M α : ℝ} {m : ℕ} (h : Plan k R M α m)
    (a : Signal μ ι) (b : Signal μ κ) (hm : 0 < m)
    (hu : log (Fintype.card ι:ℝ) ≤ R) (hv : log (Fintype.card κ:ℝ) ≤ m*R)
    (hc : a.ensemble.Cap 2 1 k) :
    Rare (a.prod b).ensemble.state (a.independent b).ensemble.state M α := by
  intro Q hq he
  by_contra! hh
  let f := a.v
  let v := b.v
  let Ω := a.ensemble.state.A
  let u := fun x => quad Q (pairVec (f x) (v x))
  let t := fun z => (fixRight Q (v z) * Ω).trace
  let S := fun x => h.τ ≤ u x ∧ t x ≤ h.r
  have hs : h.τ ≤ μ.prob S := by
    refine event_large h.ht.le h.hr ?_ ?_ ?_ ?_
    · intro x hx
      exact (hq.le _).trans_eq ((a.prod b).unit x hx)
    · intro x hx
      exact psd_pair (hq.fixRight (b.unit x hx)).1 a.ensemble.state.psd
    · exact (h.signal.trans hh.le).trans_eq ((a.prod b).ensemble.mean_test Q).symm
    · exact (independent a b Q).le.trans (he.trans h.cost)
  have hs' := h.ht.trans_le hs
  have hS (x) (hx : 0 < μ.condition S x) := ((μ.condition_pos_iff _ hs' _).mp hx).2
  have hf (x) (hx : 0 < μ.condition S x) : f x ⬝ᵥ f x ≤ 1 :=
    (a.unit x (event_ac μ S x hx)).le
  have hw (x) (hx : 0 < μ.condition S x) : v x ⬝ᵥ v x = 1 :=
    b.unit x (event_ac μ S x hx)
  let c : Signal (μ.condition S) ι :=
    ⟨fun x => direction (response Q f v x),fun x hx => direction_unit
      (response_bounds hq h.ht (hf x hx) (hw x hx) (hS x hx).1).1⟩
  obtain ⟨B,hB,hprice,hbal⟩ := c.select h.hp.le
  have hb := hprice.trans (mul_le_mul_of_nonneg_left hu h.hp.le)
  exact h.excess.not_ge (obstruction hq f v a.ensemble.state.psd h.hp h.hg h.ht
    h.he h.he' h.hn h.hn' hm hu hv
    (fun x hx => hf x (event_ac _ B _ hx)) (fun x hx => hw x (event_ac _ B _ hx))
    (fun x hx => (hS x (event_ac _ B _ hx)).1) (fun x hx => (hS x (event_ac _ B _ hx)).2)
    (c.onEvent B) (fun _ => rfl) hbal
    (cap_selected a hc h.ht h.hd hs hB hb h.shift h.error) h.reference)

end LogRank.TangentStates
end

-- LogRank.TangentStates.Comparison
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

def Bounds.plan {D L s t E α : ℝ} {m : ℕ} (h : Bounds D L s t E m) (ht : t*α = 100*s) :
    Plan (exp L) (D*L) (exp t) α m where
  K := exp (L/4)
  Γ := exp (500*s)
  τ := exp (-200*s)
  ε := exp (-E)
  δ := exp (-500*s)
  r := exp (-t/2)
  n := copies s
  J := scales L s
  hp := exp_pos _
  hg := exp_pos _
  ht := exp_pos _
  he := exp_pos _
  he' := exp_le_one_iff.mpr (neg_nonpos.mpr h.epos.le)
  hd := exp_pos _
  hr := exp_pos _
  hn := npos
  hn' := h.copies_big
  signal := by
    rw [rpow_def_of_pos (exp_pos _),log_exp,mul_neg,ht,← neg_mul]
    exact h.signal
  cost := h.cost
  shift := h.shift
  error := h.error
  reference := h.reference
  excess := h.excess

theorem comparison : Comparison := by
  intro X ι κ _ _ _ _ _ μ a b D k M m hd hk hm hl hι hκ hc h₁ h₂
  have hk' : 0 < k := by linarith
  have hM : 0 < M := lt_of_lt_of_le (by positivity) h₁
  have p := (bounds hd hk hm hl h₁ h₂).plan (α := rate D) (by unfold rate; ring)
  rw [exp_log hk',exp_log hM] at p
  refine p.run a b hm ?_ ?_ hc
  · have hx := log_le_log (Nat.cast_pos.mpr
      (a.ensemble.state.rank_pos.trans_le (rank_le_card_width _))) hι
    rwa [log_rpow hk'] at hx
  · have hx := log_le_log (Nat.cast_pos.mpr
      (b.ensemble.state.rank_pos.trans_le (rank_le_card_width _))) hκ
    rw [log_rpow hk',mul_comm D (m:ℝ),mul_assoc] at hx
    exact hx

end LogRank.TangentStates
end

-- LogRank.TangentQuantum.Spec
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower
variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S]

def Named (μ : Law X) (p : X → P → ℝ) (h : X → Y → ℝ) (b : ℝ) : Prop :=
  ∃ A : Matrix Y P ℝ, Op A b ∧ ∀ x, 0 < μ x → h x = A *ᵥ p x

def action (W : Matrix (X × U) X ℝ) (h : X → Y → ℝ) (x : X) (ij : U × Y) : ℝ :=
  ∑ y, W (x,ij.1) y * h y ij.2

def rms (μ : Law X) (h : X → Y → ℝ) : ℝ := √(μ.E fun x => vnorm (h x)^2)

def tilt (A : Matrix (U × Y) E ℝ) : Matrix Y (U × E) ℝ :=
  Matrix.of fun y i => A (i.1,y) i.2

def Admissible (A : Matrix (U × Y) E ℝ) (T : ℝ) : Prop :=
  Op A 1 ∧ Op (√(Fintype.card U : ℝ) • tilt A) T

def liftField (A : Matrix Y V ℝ) (h : X → U × V → ℝ) (x : X) (i : U × Y) : ℝ :=
  ∑ v, A i.2 v * h x (i.1,v)

def leibniz (W : Matrix (X × U) X ℝ) (y : X → Y → ℝ) (z : X → Z → ℝ)
    (x : X) (i : U × Y × Z) : ℝ :=
  action W (fun t => prodVec (y t) (z t)) x i -
    action W y x (i.1,i.2.1) * z x i.2.2 - y x i.2.1 * action W z x (i.1,i.2.2)

def adjointField (B : Matrix Y (V × Z) ℝ) (a : X → V → ℝ) (h : X → Y → ℝ)
    (x : X) (z : Z) : ℝ :=
  ∑ i, ∑ y, B y (i,z) * a x i * h x y

def dualGap (μ : Law X) (W : Matrix (X × U) X ℝ) (B : Matrix Y (V × Z) ℝ)
    (a : X → V → ℝ) (h : X → Y → ℝ) (z : X → U × Z → ℝ) : ℝ :=
  μ.E (fun x => z x ⬝ᵥ action W (adjointField B a h) x) -
    μ.E (fun x => (liftField B (fun t i => a t i.2.1 * z t (i.1,i.2.2)) x) ⬝ᵥ action W h x)

def rotation (A : Matrix (Y × S) (V × S) ℝ) (s : X → S → ℝ)
    (w : X → U × V → ℝ) (x : X) (i : U × Y) : ℝ :=
  ∑ j, s x j * ∑ v, ∑ k, A (i.2,j) (v,k) * w x (i.1,v) * s x k

def size (K D e m T δ : ℝ) : ℝ :=
  2+D+1/e+log (2*m*T/δ)+log (2+log K)

def growth (C D e : ℝ) : ℝ := 10000 * exp (C*(D+1)/e)
def raw (b m : ℝ) : ℝ := 1000 * b^2 * m^(0.775 : ℝ)
def error (C D e b m δ : ℝ) : ℝ := growth C D e * b^2 * m^(-0.225 : ℝ) + δ
def rankCost (K D e m δ : ℝ) (L : ℕ) : ℝ := exp (size K D e m 1 δ ^ L)

def Dilute (μ : Law X) (u : X → U → ℝ) (ε : ℝ) : Prop :=
  ∃ Δ : Mat U, Δ.PosSemidef ∧ Δ.trace ≤ ε ∧
    Dom (second μ u) ((2 / (Fintype.card U : ℝ)) • (1 : Mat U) + Δ)

def Data {μ : Law X} (u : Signal μ U) (p : Signal μ P) (K D e σ b : ℝ) (m : ℕ) : Prop :=
  K^e ≤ (Fintype.card U : ℝ) ∧ (Fintype.card U : ℝ) ≤ K^D ∧
  (Fintype.card P : ℝ) ≤ K^D ∧ Dilute μ u.v (K^(-σ)) ∧
  Named μ p.v u.v b ∧ Named μ p.v (fun _ (_ : Unit) => 1) b ∧
  Scalar μ K e u.v ∧ Scalar μ K e (p.copies m).v ∧
  Scalar μ K e ((p.copies m).prod (p.copies m)).v ∧
  ∃ q : ℕ, 1 ≤ q ∧ log (Fintype.card U : ℝ) - (u.copies q).H/q +
    2*m*log (Fintype.card P : ℝ)/q ≤ 1.34 * log m

def Compressed (μ : Law X) (f : X → Y → ℝ) (r δ : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (A : Matrix Y I ℝ),
    (Fintype.card I : ℝ) ≤ r ∧ Aᵀ * A = 1 ∧
      rms μ (fun x => f x - A *ᵥ (Aᵀ *ᵥ f x)) ≤ δ

structure Estimates {μ : Law X} (u : Signal μ U) (p : Signal μ P)
    (W : Matrix (X × U) X ℝ) (K D e b m T δ C : ℝ) (L : ℕ) : Prop where
  support : ∀ x i y, μ y = 0 → W (x,i) y = 0
  self : 0.06 ≤ (μ.E fun x => ∑ i, action W u.v x (i,i)) / √(Fintype.card U : ℝ)
  bound : ∀ {Y : Type} [Fintype Y] (h : X → Y → ℝ),
    rms μ (action W h) ≤ raw b m * rms μ h
  constant : rms μ (action W (fun _ (_ : Unit) => 1)) ≤ δ
  relative : ∀ {Y : Type} [Fintype Y] (h : X → Y → ℝ),
    (Fintype.card Y : ℝ) ≤ K^D → Bdd μ h 1 → Named μ p.v h b →
    rms μ (action W h) ≤ growth C D e * rms μ h + δ
  compress : ∀ {Y : Type} [Fintype Y] (h : X → Y → ℝ),
    (Fintype.card Y : ℝ) ≤ K^D → Bdd μ h 1 → Named μ p.v h b →
    Compressed μ (action W h) (rankCost K D e m δ L * Fintype.card Y / Fintype.card U) δ
  product : ∀ {Y Z : Type} [Fintype Y] [Fintype Z] (y : X → Y → ℝ) (z : X → Z → ℝ),
    Bdd μ y 1 → Named μ p.v y b → Bdd μ z 1 → Named μ p.v z b →
    rms μ (leibniz W y z) ≤ error C D e b m δ
  commute : ∀ {V Y Z E : Type} [Fintype V] [Fintype Y] [Fintype Z] [Fintype E]
    (a : X → V → ℝ) (h : X → Y → ℝ) (A : Matrix (U × Z) E ℝ)
    (w : X → E → ℝ) (B : Matrix Y (V × Z) ℝ) (l : ℝ),
    (Fintype.card V : ℝ) ≤ K^D → (Fintype.card Y : ℝ) ≤ K^D →
    (Fintype.card Z : ℝ) ≤ K^D → (Fintype.card E : ℝ) ≤ K^(2*D) →
    Bdd μ a 1 → Named μ p.v a b → Bdd μ h 1 → Named μ p.v h b →
    Admissible A T → Op B l →
    |dualGap μ W B a h (fun x => A *ᵥ w x)| ≤
      error C D e b m δ * l * rms μ w

def Tangent (C : ℝ) (L : ℕ) : Prop :=
  ∀ {X U P : Type} [Fintype X] [Fintype U] [Fintype P] {μ : Law X}
    (u : Signal μ U) (p : Signal μ P) {K D e σ b T δ : ℝ} {m : ℕ},
    2 ≤ K → 1 ≤ D → 0 < e → e ≤ 1 → 0 < σ → σ ≤ 1 → 1 ≤ b → 1 ≤ T →
    0 < δ → δ ≤ 1 → 1000 ≤ log m → b^1000 ≤ (m : ℝ) →
    (size K D e m T δ + 1/σ)^L ≤ log K →
    Data u p K D e σ b m →
    ∃ W : Matrix (X × U) X ℝ, Estimates u p W K D e b m T δ C L

def Rotations (L : ℕ) : Prop :=
  ∀ {X U V Y E S : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Y]
    [Fintype E] [Fintype S] {μ : Law X} (s : Signal μ S)
    (v : X → E → ℝ) (B : Matrix (U × V) E ℝ) (A : Matrix (Y × S) (V × S) ℝ)
    {K D e T δ : ℝ} {m : ℕ}, 2 ≤ K → 1 ≤ D → 0 < e → e ≤ 1 → 1 ≤ T →
    0 < δ → δ ≤ 1 → 1 ≤ m → size K D e m T δ ^ L ≤ log K →
    0 < Fintype.card U → (Fintype.card U : ℝ) ≤ K^D →
    (Fintype.card Y : ℝ) ≤ K^D → (Fintype.card S : ℝ) ≤ K^(D*m) →
    Admissible B T → Op A T → Bdd μ v 1 →
    Scalar μ K e (fun x => prodVec (prodVec (v x) (s.v x)) (s.v x)) →
    Mixed μ K e (fun x => prodVec (v x) (s.v x)) s.v →
    let r := rotation A s.v (fun x => B *ᵥ v x)
    ∃ V' : Mat (U × Y), Admissible V' (exp (size K D e m T δ ^ L)) ∧
      Bdd μ r T ∧ rms μ (fun x => r x - V' *ᵥ r x) ≤ δ

end LogRank.TangentQuantum
end

-- LogRank.TangentCoarse.Spec
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {X Y U : Type} [Fintype X] [Fintype Y] [Fintype U]

def rate : ℝ := 1/500
def ratio (D : ℝ) : ℝ := 2+D/rate
def levels (D : ℝ) : ℕ := 10 + ⌈log (100*ratio D) / log 2⌉₊
def size (K D δ : ℝ) : ℝ := D + log (2+log K) + log (2/δ)
def work (K D δ σ m ε : ℝ) : ℝ := size K D δ + log m + 1/σ + log (2/ε)
def gain (K D δ : ℝ) (B : ℕ) : ℝ := exp (-(size K D δ ^ B))

def Trial (ν : Law X) (y : X → Y → ℝ) (Z : X → U × Y → ℝ)
    (K D δ σ a C : ℝ) (m L B H : ℕ) : Prop :=
  ∀ (ρ : Law X), Change ν ρ (K^(a-17*σ)) →
    ∀ {I : Type} [Fintype I] {V : I → Type} [∀ i, Fintype (V i)]
      (f : ∀ i, X → V i → ℝ) (ε : ℝ),
    (Fintype.card I : ℝ) ≤ 10^8*(D+1)^2 →
    (∀ i, (Fintype.card (V i) : ℝ) ≤ K^D) → (∀ i, Bdd ρ (f i) 1) →
    0 < ε → ε ≤ 1 → work K D δ σ m ε ^ H ≤ log K →
    ∃ (η : Law X) (P : Type) (_ : Fintype P) (v : Signal η U) (p : Signal η P)
      (W : Matrix (X × U) X ℝ) (b T ε' : ℝ),
      Change ρ η (K^(2*rate)) ∧
      1 ≤ b ∧ b ≤ (2+D)^B ∧ b^1000 ≤ (m:ℝ) ∧ 1 ≤ T ∧
      exp (-(work K D δ σ m ε ^ H)) ≤ ε' ∧ ε' ≤ ε ∧
      Estimates v p W K (5*D) rate b m T ε' C L ∧
      Named η p.v y b ∧ (∀ i, Named η p.v (f i) b) ∧
      gain K D δ B ≤ η.E (fun x => Z x ⬝ᵥ action W y x)

def Test (ν : Law X) (y : X → Y → ℝ) (Z : X → U × Y → ℝ)
    (K D α δ σ a C : ℝ) (m₀ m L B H : ℕ) : Prop :=
  α-12*(levels D:ℝ)*σ ≤ a ∧ a ≤ α ∧
  K^rate ≤ (Fintype.card U:ℝ) ∧ (Fintype.card U:ℝ) ≤ K^D ∧
  m₀ ≤ m ∧ (m:ℝ) ≤ (m₀:ℝ)^(ratio D ^ B) ∧
  Bdd ν Z 1 ∧ Scalar ν K (a-14*σ) Z ∧
  Trial ν y Z K D δ σ a C m L B H

def Search (C : ℝ) (L B H : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {μ : Law X} (y : X → Y → ℝ)
      {K D α δ σ : ℝ} {m₀ : ℕ},
    2 ≤ K → 2 ≤ D → 0.11 ≤ α → α ≤ 0.20 →
    0 < δ → δ ≤ 1/4 → 0 < σ → σ ≤ 1/(10^4*((levels D:ℝ)+1)) →
    1 ≤ m₀ → size K D δ ^ H ≤ log m₀ →
    (size K D δ + log m₀ + 1/σ)^H ≤ log K →
    (Fintype.card Y:ℝ) ≤ K^D → Bdd μ y 1 → Scalar μ K α y →
    Mixed μ K α y (fun _ (_ : Unit) => 1) →
    δ^2 ≤ μ.E (fun x => vnorm (y x - mean μ y)^2) →
    ∃ (ν : Law X) (a : ℝ) (U : Type) (_ : Fintype U) (m : ℕ) (Z : X → U × Y → ℝ),
      Change μ ν (K^(α-σ)) ∧ Test ν y Z K D α δ σ a C m₀ m L B H

end LogRank.TangentCoarse
end

-- LogRank.TangentBudget.Spec
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open TangentCoarse (rate levels)

structure Plan where
  n : ℕ
  N : ℕ
  T : ℕ
  m₀ : ℕ
  D₀ : ℝ
  G : ℝ
  G₀ : ℝ
  H : ℝ
  R : ℝ
  w : ℝ
  h : ℝ
  σ : ℝ
  δ : ℝ
  η : ℝ
  ζ : ℝ
  ε₁ : ℝ
  εcov : ℝ
  ε : ℝ

namespace Plan
variable (p : Plan)

def s : ℝ := p.h/p.T
def C₃ : ℝ := (100*((p.n:ℝ)+1)*2^p.n*p.G)^20
def err : ℝ := (p.m₀:ℝ)^(-0.4:ℝ) + p.ε₁^2 + p.s

def a (l j : ℕ) : ℝ := 4*curve (p.s*p.G^2) l j

def b (l k : ℕ) : ℝ :=
  forced (p.s*p.C₃) (p.s*p.C₃*p.H^4*p.err) l k

def possible (B : ℕ) (m : ℕ) : Prop :=
  p.m₀ ≤ m ∧ (m:ℝ) ≤ (p.m₀:ℝ)^(TangentCoarse.ratio p.D₀ ^ B)

end Plan

structure Checks (p : Plan) (K C₀ C : ℝ) (D L₀ L B U J : ℕ) : Prop where
  n_eq : p.n = 2000*(D+1)
  D₀_eq : p.D₀ = 20*((D:ℝ)+1)
  N_pos : 1 ≤ p.N
  T_pos : 1 ≤ p.T
  m₀_pos : 1 ≤ p.m₀
  H_ge : 2 ≤ p.H
  G_ge : 1 ≤ p.G
  G₀_ge : 1 ≤ p.G₀
  h_ge : 1 ≤ p.h
  h_le : p.h ≤ p.T
  R_ge : 1 ≤ p.R
  w_pos : 0 < p.w
  w_le : p.w ≤ 1
  δ_pos : 0 < p.δ
  δ_le : p.δ ≤ 1/4
  σ_pos : 0 < p.σ
  η_pos : 0 < p.η
  η_le : p.η ≤ 1
  ζ_pos : 0 < p.ζ
  ε₁_pos : 0 < p.ε₁
  εcov_pos : 0 < p.εcov
  ε_pos : 0 < p.ε
  ε_le : p.ε ≤ p.w/8
  terminal : K^((D:ℝ)+1-(p.n:ℝ)*rate/2) < 1
  dimension : (2*(p.n:ℝ)+2)^2 * (K^(D+1))^2 ≤ K^p.D₀
  relative : (2+(D:ℝ)+log (2/p.η))^L₀ ≤ log K
  signal : p.δ ≤ residualGain p.n (exp (C₀*((D:ℝ)+1))) / 8
  accuracy : p.H^2 * p.η ≤ residualGain p.n (exp (C₀*((D:ℝ)+1))) * (1/2)^2
  projection : 9*p.ζ + productBound p.n * p.H^2 * K^(-(1/16:ℝ)) ≤
    residualGain p.n (exp (C₀*((D:ℝ)+1))) * (1/2)^2
  growth : p.G₀ = TangentQuantum.growth C (5*p.D₀) rate
  gain : 8*p.w ≤ TangentCoarse.gain K p.D₀ p.δ B
  markov : (10^6*((p.n:ℝ)+1)*(2+p.D₀)^B*p.G₀/p.w)^8 ≤ p.G
  sigma : p.σ ≤ 1/(10^4*((levels p.D₀:ℝ)+1))
  gap : 100*((levels p.D₀:ℝ)+2)*((p.N:ℝ)+1)*p.σ ≤ 1/100
  log_gap : 10^7/p.σ ≤ log K
  regularize : (2 + log (2+1) + log (2*p.D₀) + 1/p.σ)^J ≤ log K
  rescale : ∀ r : ℝ, (8*p.H)^4 * K^(r-p.σ/2) ≤ K^r
  stable : 10^4*(8*p.H)^2*K^(-p.σ/3) ≤ min (p.δ^2) (p.εcov^2)
  degree : TangentCoarse.size K p.D₀ p.δ ^ U ≤ log p.m₀
  search : (TangentCoarse.size K p.D₀ p.δ + log p.m₀ + 1/p.σ)^U ≤ log K
  trial : ∀ m, p.possible B m → TangentCoarse.work K p.D₀ p.δ p.σ m p.ε ^ U ≤ log K
  rank : ∀ m, p.possible B m → ∀ ε' : ℝ,
    exp (-(TangentCoarse.work K p.D₀ p.δ p.σ m p.ε ^ U)) ≤ ε' → ε' ≤ p.ε →
    (p.N:ℝ)*p.T*TangentQuantum.rankCost K (5*p.D₀) rate m ε' L ≤ K^(rate/2)
  precision : ∀ m, p.possible B m → p.ε ≤ (m:ℝ)^(-0.225:ℝ) ∧ (m:ℝ)^(-0.225:ℝ) ≤ 1
  compress : p.G*p.H*p.ε ≤ p.ε₁
  covariance : p.εcov*p.G ≤ p.w/2
  clip : 2/p.R^2+p.εcov^2 ≤ (p.w/(4*p.G₀))^2
  perturb : 16*p.R*((p.n:ℝ)+1)*p.ε₁ ≤ p.w
  double : 8*p.R ≤ p.w*√p.h
  cost : (p.T:ℝ)*(K^(2*rate) + 2*log (10^4*p.G/p.w)) ≤ K^(0.05:ℝ)
  coefficient : ((p.n:ℝ)+1)^2 * p.a (p.N*p.T) p.n ≤ p.H^2
  product : (2*(p.n:ℝ)+1)^2 * p.b (p.N*p.T) (2*p.n) ≤ p.ζ^2
  stop : 2*p.H < (2:ℝ)^p.N * (1/2)

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Bounds
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B U J : ℕ}

lemma sum_envelope {n : ℕ} {f : ℕ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hf : ∀ j, 0 ≤ f j) (hm : ∀ j ≤ n, f j ≤ f n)
    (he : ((n:ℝ)+1)^2 * f n ≤ H^2) :
    (∑ i : Fin (n+1), f i) ≤ H^2 ∧ (∑ i : Fin (n+1), √(f i)) ≤ H := by
  have hc : ((n:ℝ)+1)*√(f n) ≤ H := by
    apply le_of_sq_le_sq _ hH
    rwa [mul_pow,sq_sqrt (hf _)]
  constructor
  · calc
      _ ≤ ∑ _ : Fin (n+1), f n := sum_le_sum fun i _ => hm i (by omega)
      _ = ((n:ℝ)+1)*f n := by simp
      _ ≤ ((n:ℝ)+1)^2 * f n :=
        mul_le_mul_of_nonneg_right (le_self_pow₀ (by simp) (by decide)) (hf _)
      _ ≤ _ := he
  calc
    _ ≤ ∑ _ : Fin (n+1), √(f n) :=
      sum_le_sum fun i _ => sqrt_le_sqrt (hm i (by omega))
    _ = ((n:ℝ)+1)*√(f n) := by simp
    _ ≤ _ := hc

namespace Checks

variable (q : Checks p K C₀ C D L₀ L B U J)
include q

lemma s_pos : 0 < p.s := by
  have hh := q.h_ge
  have ht := q.T_pos
  exact div_pos (by linarith) (by positivity)

lemma s_le : p.s ≤ 1 :=
  (div_le_one (Nat.cast_pos.mpr q.T_pos)).mpr q.h_le

lemma C₃_ge : 1 ≤ p.C₃ := by
  have h := q.G_ge
  apply one_le_pow₀
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (by simp)) (one_le_pow₀ (by norm_num))) h

lemma err_pos : 0 < p.err := by
  have h := q.s_pos
  unfold Plan.err
  positivity

lemma a_ge (l j : ℕ) : 4 ≤ p.a l j :=
  le_mul_of_one_le_right (by norm_num)
    (curve_one (mul_nonneg q.s_pos.le (sq_nonneg _)) _ _)

lemma a_nonneg (l j : ℕ) : 0 ≤ p.a l j := (show (0:ℝ) ≤ 4 by norm_num).trans (q.a_ge _ _)

omit q in
lemma a_initial (p : Plan) (j : ℕ) : p.a 0 j = 4 := by simp [Plan.a,curve]

omit q in
lemma a_bottom (p : Plan) (l : ℕ) : p.a l 0 = 4 := by simp [Plan.a,curve]

lemma a_step (l j : ℕ) :
    p.a l (j+1) + p.s*p.G^2*p.a l j ≤ p.a (l+1) (j+1) := by
  have h := curve_step (mul_nonneg q.s_pos.le (sq_nonneg p.G)) l j
  unfold Plan.a
  linarith only [h]

lemma force_nonneg : 0 ≤ p.s*p.C₃*p.H^4*p.err := by
  have h := q.s_pos
  have h' := q.err_pos
  have h₃ := zero_lt_one.trans_le q.C₃_ge
  positivity

lemma b_nonneg (l k : ℕ) : 0 ≤ p.b l k :=
  forced_nonneg (mul_nonneg q.s_pos.le (zero_le_one.trans q.C₃_ge)) q.force_nonneg _ _

omit q in
lemma b_initial (p : Plan) (k : ℕ) : p.b 0 k = 0 := forced_zero _ _ _

omit q in
lemma b_bottom (p : Plan) (l : ℕ) : p.b l 0 + p.s*p.C₃*p.H^4*p.err = p.b (l+1) 0 :=
  forced_bottom _ _ _

lemma b_step (l k : ℕ) :
    p.b l (k+1) + p.s*p.C₃*p.b l k + p.s*p.C₃*p.H^4*p.err ≤ p.b (l+1) (k+1) :=
  forced_step (mul_nonneg q.s_pos.le (zero_le_one.trans q.C₃_ge)) q.force_nonneg _ _

lemma a_mono {l u j i : ℕ} (hl : l ≤ u) (hj : j ≤ i) : p.a l j ≤ p.a u i :=
  mul_le_mul_of_nonneg_left (curve_mono (mul_nonneg q.s_pos.le (sq_nonneg _)) hl hj)
    (by norm_num)

lemma b_mono {l u j i : ℕ} (hl : l ≤ u) (hj : j ≤ i) : p.b l j ≤ p.b u i :=
  forced_mono (mul_nonneg q.s_pos.le (zero_le_one.trans q.C₃_ge)) q.force_nonneg hl hj

lemma a_le {l j : ℕ} (hl : l ≤ p.N*p.T) (hj : j ≤ p.n) : p.a l j ≤ p.H^2 :=
  (q.a_mono hl hj).trans ((le_mul_of_one_le_left (q.a_nonneg _ _)
    (one_le_pow₀ (by simp))).trans q.coefficient)

lemma b_le {l k : ℕ} (hl : l ≤ p.N*p.T) (hk : k ≤ 2*p.n) : p.b l k ≤ p.ζ^2 :=
  (q.b_mono hl hk).trans ((le_mul_of_one_le_left (q.b_nonneg _ _)
    (one_le_pow₀ (by simp))).trans q.product)

lemma a_bounds {l : ℕ} (hl : l ≤ p.N*p.T) :
    (∑ i : Fin (p.n+1), p.a l i) ≤ p.H^2 ∧ (∑ i : Fin (p.n+1), √(p.a l i)) ≤ p.H :=
  sum_envelope ((by norm_num : (0:ℝ) ≤ 2).trans q.H_ge) (q.a_nonneg l)
    (fun _ hj => q.a_mono le_rfl hj)
    ((mul_le_mul_of_nonneg_left (q.a_mono hl le_rfl) (sq_nonneg _)).trans q.coefficient)

lemma b_bounds {l : ℕ} (hl : l ≤ p.N*p.T) :
    (∑ i : Fin (2*p.n+1), p.b l i) ≤ p.ζ^2 ∧
      (∑ i : Fin (2*p.n+1), √(p.b l i)) ≤ p.ζ := by
  refine sum_envelope q.ζ_pos.le (q.b_nonneg l) (fun _ hj => q.b_mono le_rfl hj) ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left (q.b_mono hl le_rfl) (sq_nonneg _)).trans q.product

lemma a_total {l : ℕ} (hl : l ≤ p.N*p.T) : (∑ i : Fin (p.n+1), p.a l i) ≤ p.H^2 :=
  (q.a_bounds hl).1

lemma b_total {l : ℕ} (hl : l ≤ p.N*p.T) : (∑ i : Fin (2*p.n+1), p.b l i) ≤ p.ζ^2 :=
  (q.b_bounds hl).1

lemma a_sum {l : ℕ} (hl : l ≤ p.N*p.T) : (∑ i : Fin (p.n+1), √(p.a l i)) ≤ p.H :=
  (q.a_bounds hl).2

lemma b_sum {l : ℕ} (hl : l ≤ p.N*p.T) : (∑ i : Fin (2*p.n+1), √(p.b l i)) ≤ p.ζ :=
  (q.b_bounds hl).2

end Checks

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Margins
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Plan

def Window (p : Plan) (j : ℕ) (r : ℝ) : Prop :=
  0.19 - (j:ℝ)*(20+12*(levels p.D₀:ℝ))*p.σ ≤ r ∧ r ≤ 0.20

def toll (p : Plan) (K : ℝ) : ℝ := K^(2*rate) + 2*log (10^4*p.G/p.w)

lemma window_zero (p : Plan) : p.Window 0 0.19 := by norm_num [Window]

end Plan

namespace Checks
variable {p : Plan} {K C₀ C r a : ℝ} {D L₀ L B U J j : ℕ}
  (q : Checks p K C₀ C D L₀ L B U J)
include q

lemma n_ge : 1 ≤ p.n := by rw [q.n_eq]; omega
lemma D₀_ge : 2 ≤ p.D₀ := by rw [q.D₀_eq]; linarith [Nat.cast_nonneg (α := ℝ) D]
lemma G_pos : 0 < p.G := zero_lt_one.trans_le q.G_ge
lemma H_pos : 0 < p.H := by linarith [q.H_ge]
lemma G₀_pos : 0 < p.G₀ := zero_lt_one.trans_le q.G₀_ge
lemma R_pos : 0 < p.R := zero_lt_one.trans_le q.R_ge
lemma ε_one : p.ε ≤ 1 := q.ε_le.trans (by linarith [q.w_le])

lemma sigma_small : p.σ ≤ 1/10^4 :=
  q.sigma.trans (one_div_le_one_div_of_le (by norm_num)
    (le_mul_of_one_le_right (by norm_num) (by simp)))

lemma sigma_levels : 12*(levels p.D₀:ℝ)*p.σ ≤ 0.01 := by
  have h := (le_div_iff₀ (by positivity)).mp q.sigma
  nlinarith only [h,q.σ_pos]

lemma sigma_margin (hk : 2 ≤ K) : 10^6 ≤ K^p.σ := by
  have h := (div_le_iff₀ q.σ_pos).mp q.log_gap
  rw [rpow_def_of_pos (by linarith : 0 < K)]
  exact le_trans (by linarith) (add_one_le_exp _)

lemma log_margin : 10^6/p.σ ≤ log K :=
  (div_le_div_of_nonneg_right (by norm_num) q.σ_pos.le).trans q.log_gap

lemma window_lower (hj : j ≤ p.N) (hr : p.Window j r) : 0.12 ≤ r := by
  have h : (j:ℝ) * (20 + 12*(levels p.D₀:ℝ)) ≤
      100*((levels p.D₀:ℝ)+2)*((p.N:ℝ)+1) := by
    rw [mul_comm (j:ℝ)]
    refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
    · linarith [Nat.cast_nonneg (α := ℝ) (levels p.D₀)]
    exact (Nat.cast_le.mpr hj).trans (le_add_of_nonneg_right zero_le_one)
  linarith only [hr.1,(mul_le_mul_of_nonneg_right h q.σ_pos.le).trans q.gap]

lemma search_lower (hr : 0.12 ≤ r) : 0.11 ≤ r-p.σ := by
  linarith only [q.sigma_small,hr]

lemma test_lower (hr : 0.12 ≤ r)
    (ha : r-p.σ-12*(levels p.D₀:ℝ)*p.σ ≤ a) : 0.10 ≤ a := by
  linarith only [q.sigma_small,q.sigma_levels,hr,ha]

lemma window_next (hr : p.Window j r)
    (ha : r-p.σ-12*(levels p.D₀:ℝ)*p.σ ≤ a) (ha' : a ≤ r-p.σ) :
    p.Window (j+1) (a-18*p.σ) := by
  rw [Plan.Window,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith only [q.σ_pos,hr.1,hr.2,ha,ha']

lemma first_cost (hk : 2 ≤ K) :
    K^(0.19+p.σ) ≤ K^(1/4:ℝ) :=
  rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [q.sigma_small])

lemma restriction_nonneg : 0 ≤ 2*log (10^4*p.G/p.w) := by
  have h : 1 ≤ 10^4*p.G/p.w := (le_div_iff₀ q.w_pos).mpr (by linarith [q.G_ge,q.w_le])
  exact mul_nonneg (by norm_num) (log_nonneg h)

lemma toll_nonneg (hk : 2 ≤ K) : 0 ≤ p.toll K :=
  (add_nonneg (rpow_pos_of_pos (by linarith : 0 < K) _).le q.restriction_nonneg)

lemma trial_cost (hk : 2 ≤ K) (ha : 0.10 ≤ a) {t : ℕ} (ht : t ≤ p.T) :
    (t:ℝ)*p.toll K ≤ K^(a-17*p.σ) :=
  ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) (q.toll_nonneg hk)).trans q.cost).trans
    (rpow_le_rpow_of_exponent_le (by linarith) (by linarith only [q.sigma_small,ha]))

lemma absorb (hk : 2 ≤ K) (x : ℝ) :
    3*K^x ≤ K^(x+p.σ) := by
  rw [rpow_add (by linarith : 0 < K),mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [q.sigma_margin hk]) (by positivity)

lemma test_cost (hk : 2 ≤ K) (ha : 0.10 ≤ a) :
    (p.T:ℝ)*p.toll K + K^(a-17*p.σ) ≤ K^(a-16*p.σ) := by
  have h := q.absorb hk (a-17*p.σ)
  rw [show a-17*p.σ+p.σ = a-16*p.σ by ring] at h
  linarith only [h,q.trial_cost hk ha (le_refl p.T),
    rpow_pos_of_pos (by linarith : 0 < K) (a-17*p.σ)]

lemma block_cost (hk : 2 ≤ K) (hr : 0.12 ≤ r) (ha : a ≤ r-p.σ) :
    1+K^(r-p.σ-p.σ)+K^(a-16*p.σ) ≤ K^(r-p.σ) := by
  have h := q.absorb hk (r-p.σ-p.σ)
  rw [sub_add_cancel] at h
  have h₁ := one_le_rpow (by linarith : 1 ≤ K)
    (by linarith only [q.sigma_small,hr] : 0 ≤ r-p.σ-p.σ)
  have h₂ := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ K)
    (by linarith only [ha,q.σ_pos] : a-16*p.σ ≤ r-p.σ-p.σ)
  linarith only [h,h₁,h₂]

end Checks

end LogRank.TangentBudget
end

-- LogRank.TangentSpan.Capacity
noncomputable section
namespace LogRank.TangentSpan
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

def limit (K : ℝ) (D j : ℕ) : ℝ := K^((D:ℝ)+1-(j:ℝ)*rate/2)

def quota (p : Plan) (K : ℝ) (D j : ℕ) : ℝ := limit K D j / ((p.N:ℝ)*p.T)

def cap (p : Plan) (K : ℝ) (D l j : ℕ) : ℝ :=
  if j = 0 then limit K D j else (l:ℝ)*quota p K D j

def total (p : Plan) (K : ℝ) (D : ℕ) : ℝ := ((p.n:ℝ)+1) * K^(D+1)

lemma limit_zero (K : ℝ) (D : ℕ) : limit K D 0 = K^(D+1) := by
  simp only [limit,Nat.cast_zero,zero_mul,zero_div,sub_zero]
  exact_mod_cast (Real.rpow_natCast K (D+1))

lemma limit_le (hk : 2 ≤ K) (D j : ℕ) : limit K D j ≤ K^(D+1) := by
  rw [← limit_zero]
  apply Real.rpow_le_rpow_of_exponent_le (by linarith only [hk])
  simp [rate]
  positivity

lemma limit_succ (hk : 2 ≤ K) (D j : ℕ) :
    K^(-rate)*(K^(rate/2)*limit K D j) = limit K D (j+1) := by
  have hp : 0 < K := by linarith
  unfold limit
  rw [← Real.rpow_add hp,← Real.rpow_add hp]
  congr 1
  push_cast
  ring

lemma cap_nonneg (p : Plan) (hk : 2 ≤ K) (D l j : ℕ) : 0 ≤ cap p K D l j := by
  have hp : 0 < K := by linarith
  unfold cap quota limit
  split <;> positivity

lemma cap_add (p : Plan) (K : ℝ) (D l j : ℕ) :
    cap p K D l (j+1) + quota p K D (j+1) = cap p K D (l+1) (j+1) := by
  simp [cap,add_mul]

variable (q : Checks p K C₀ C D L₀ L B H J')
include q

lemma trials_pos : 0 < (p.N:ℝ)*p.T :=
  mul_pos (Nat.cast_pos.mpr q.N_pos) (Nat.cast_pos.mpr q.T_pos)

lemma cap_le (hk : 2 ≤ K) (hl : l ≤ p.N*p.T) (j : ℕ) : cap p K D l j ≤ limit K D j := by
  unfold cap
  split
  · exact le_rfl
  unfold quota
  rw [← mul_div_assoc,div_le_iff₀ (trials_pos q),mul_comm]
  have hp : 0 < K := by linarith
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by unfold limit; positivity)

lemma quota_le {E A : Type} [Fintype E] [Fintype A] (hk : 2 ≤ K)
    (he : (Fintype.card E:ℝ) ≤ limit K D j)
    (ha : (p.N:ℝ)*p.T*Fintype.card A ≤ K^(-rate)*(K^(rate/2) * Fintype.card E)) :
    (Fintype.card A:ℝ) ≤ quota p K D (j+1) := by
  have hp : 0 < K := by linarith
  rw [quota,le_div_iff₀ (trials_pos q),mul_comm]
  exact ha.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (Real.rpow_pos_of_pos hp _).le) (Real.rpow_pos_of_pos hp _).le).trans_eq (limit_succ hk D j))

lemma total_sq (hk : 2 ≤ K) : total p K D ^ 2 ≤ K^p.D₀ := by
  have hp : 0 < K := by linarith
  rw [total,mul_pow]
  refine le_trans ?_ q.dimension
  gcongr <;> linarith [Nat.cast_nonneg (α := ℝ) p.n]

lemma total_le (hk : 2 ≤ K) : total p K D ≤ K^p.D₀ := by
  have hu : 1 ≤ total p K D :=
    one_le_mul_of_one_le_of_one_le (by simp) (one_le_pow₀ (by linarith only [hk]))
  exact (le_self_pow₀ hu (by decide : 2 ≠ 0)).trans (total_sq q hk)

lemma grade_le (hk : 2 ≤ K) (hl : l ≤ p.N*p.T) (j : ℕ) : cap p K D l j ≤ K^p.D₀ := by
  have hp : 0 < K := by linarith
  exact (cap_le q hk hl j).trans ((limit_le hk D j).trans
    ((le_mul_of_one_le_left (by positivity : 0 ≤ K^(D+1))
      (by simp : 1 ≤ (p.n:ℝ)+1)).trans (total_le q hk)))

end LogRank.TangentSpan
end

-- LogRank.TangentSpan.Control
noncomputable section
namespace LogRank.TangentSpan
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

variable {F : X → Matrix (Mono W p.n) V ℝ} {P : Mat (V × V)}

structure Control (p : Plan) (K : ℝ) (D l : ℕ) (P : Mat (V × V)) (μ : Law X)
    (F : X → Matrix (Mono W p.n) V ℝ) : Prop where
  span : ∀ j, j ≤ p.n → Width μ (fun x => coords (grade j (F x))) (cap p K D l j)
  coeff : ∀ j, j ≤ p.n → ∀ x, 0 < μ x → fnorm (grade j (F x))^2 ≤ p.a l j
  square : ∀ k, k ≤ 2*p.n → ∀ x, 0 < μ x → fnorm (grade k (bad P (F x)))^2 ≤ p.b l k

namespace Control
variable (h : Control p K D l P μ F)
include h

lemma shift (hs : Shift μ ν c) : Control p K D l P ν F :=
  ⟨fun j hj => (h.span j hj).shift hs,fun j hj x hx => h.coeff j hj x (hs.support hx),
    fun k hk x hx => h.square k hk x (hs.support hx)⟩

lemma bound_a (hj : j ≤ p.n) :
    Bdd μ (fun x => coords (grade j (F x))) (√(p.a l j)) := by
  intro x hx
  rw [coords_norm]
  exact le_sqrt_of_sq_le (h.coeff j hj x hx)

lemma bound_b (hk : k ≤ 2*p.n) :
    Bdd μ (fun x => coords (grade k (bad P (F x)))) (√(p.b l k)) := by
  intro x hx
  rw [coords_norm]
  exact le_sqrt_of_sq_le (h.square k hk x hx)

variable (q : Checks p K C₀ C D L₀ L B H J')
include q

lemma norm (hl : l ≤ p.N*p.T) (x : X) (hx : 0 < μ x) : fnorm (F x) ≤ p.H := by
  refine (grade_total _).trans ((sum_le_sum ?_).trans (q.a_sum hl))
  exact fun i _ => le_sqrt_of_sq_le (h.coeff i.val (by omega) x hx)

lemma norm_bad (hl : l ≤ p.N*p.T) (x : X) (hx : 0 < μ x) :
    fnorm (bad P (F x)) ≤ p.ζ := by
  have he := q.b_sum hl
  rw [two_mul] at he
  refine (grade_total _).trans ((sum_le_sum ?_).trans he)
  exact fun i _ => le_sqrt_of_sq_le (h.square i.val (by omega) x hx)

lemma bounded (hl : l ≤ p.N*p.T) : Bdd μ (fun x => coords (F x)) p.H := by
  intro x hx
  rw [coords_norm]
  exact h.norm q hl x hx

lemma top (hk : 2 ≤ K) (hl : l ≤ p.N*p.T) (x : X) (hx : 0 < μ x) :
    grade p.n (F x) = 0 := by
  have ht := (h.span p.n le_rfl).vanish ((cap_le q hk hl _).trans_lt q.terminal) x hx
  exact congrArg asMat ht

lemma width (hk : 2 ≤ K) (hl : l ≤ p.N*p.T) :
    Width μ (fun x => coords (F x)) (total p K D) := by
  have hw (i : Fin (p.n+1)) : Width μ (fun x => coords (grade i.val (F x))) (K^(D+1)) :=
    (h.span i.val (by omega)).mono ((cap_le q hk hl i.val).trans (limit_le hk D i.val))
  have ht := Width.sum (fun i : Fin (p.n+1) => fun x => coords (grade i.val (F x)))
    (fun _ => K^(D+1)) hw
  have he : (∑ _i : Fin (p.n+1), K^(D+1)) = total p K D := by simp [total]
  rw [he] at ht
  apply ht.congr
  intro x _
  funext i
  simpa only [coords,Finset.sum_apply,Matrix.sum_apply] using
    congrArg (fun M => M i.1 i.2) (grade_all (F x)).symm

lemma width_bad (hk : 2 ≤ K) (hl : l ≤ p.N*p.T) (k : ℕ) :
    Width μ (fun x => coords (grade k (bad P (F x)))) (K^p.D₀) := by
  have hw := h.width q hk hl
  have ht := (hw.tensor hw).map (mix W p.n P)
  have hj := ht.map (cut Mono.deg k ⊗ₖ (1 : Mat (V × V)))
  apply (hj.mono ((sq _).symm.le.trans (total_sq q hk))).congr
  intro x _
  simp only [mix_apply,coords_mul,transpose_one,Matrix.mul_one,TangentFock.grade,TangentFock.slice,bad,sqCoeffs]

end Control

end LogRank.TangentSpan
end

-- LogRank.TangentBudget.Step
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

private lemma three_sq (x y z : ℝ) :
    2*(x+y+z)^2 ≤ 6*(x^2+y^2+z^2) := by
  linarith only [sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]

private lemma combine {s H d G N b r e y z : ℝ}
    (hs : 0 ≤ s) (hH : 1 ≤ H) (hN : 1 ≤ N) (hd : N ≤ d) (hG : 1 ≤ G)
    (hb : 0 ≤ b) (hr : 0 ≤ r) (he : 0 ≤ e) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hy' : y ≤ G*√b + d * (G*r*H^2 + 2*H*(N*e))) (hz' : z ≤ G*H) :
    2*s*y^2 + 2*s^2*(d*z^2)^2 ≤
      s*(100*d*G)^20*b + s*(100*d*G)^20*H^4*(r^2+e^2+s) := by
  let t := 100*d*G
  have h1 := hN.trans hd
  have ht : 6 ≤ t := by
    exact (show (6:ℝ) ≤ 100*d by linarith only [h1]).trans
      (le_mul_of_one_le_right (by positivity) hG)
  have ht' : 1 ≤ t := by linarith
  have hG' : G ≤ t := le_mul_of_one_le_left (by positivity) (by linarith only [h1])
  have hD : d*G ≤ t := mul_le_mul_of_nonneg_right (by linarith only [h1]) (by positivity)
  have hN' : N ≤ t := hd.trans ((le_mul_of_one_le_right (by positivity) hG).trans hD)
  have h2 : 2*d ≤ t := (show 2*d ≤ 100*d by linarith only [h1]).trans
    (le_mul_of_one_le_right (by positivity) hG)
  have ht2 : t ≤ t^2 := le_self_pow₀ ht' (by decide)
  have hnd : 2*d*N ≤ t^2 := by rw [sq]; gcongr
  have hgd : d*G^2 ≤ t^2 := by rw [sq,← mul_assoc,sq]; gcongr
  have h6 : 6*t^4 ≤ t^20 := by
    calc
      _ ≤ t*t^4 := by gcongr
      _ = t^5 := by ring
      _ ≤ _ := pow_le_pow_right₀ ht' (by decide)
  have hy1 : y ≤ t^2*(√b + H^2*r + H^2*e) := by
    calc
      _ ≤ G*√b + d*G*(H^2*r) + 2*d*N*(H*e) := hy'.trans_eq (by ring)
      _ ≤ t^2*√b + t^2*(H^2*r) + t^2*(H^2*e) := by
        have := hG'.trans ht2
        have := hD.trans ht2
        have := le_self_pow₀ hH (by decide : 2 ≠ 0)
        gcongr
      _ = _ := by ring
  have hy2 : 2*y^2 ≤ t^20*(b+H^4*r^2+H^4*e^2) := by
    calc
      _ ≤ 2*(t^2*(√b + H^2*r + H^2*e))^2 := by gcongr
      _ = t^4 * (2*(√b + H^2*r + H^2*e)^2) := by ring
      _ ≤ t^4 * (6*((√b)^2+(H^2*r)^2+(H^2*e)^2)) :=
        mul_le_mul_of_nonneg_left (three_sq _ _ _) (by positivity)
      _ = 6*t^4*(b+H^4*r^2+H^4*e^2) := by rw [sq_sqrt hb]; ring
      _ ≤ _ := by gcongr
  have hz1 : d*z^2 ≤ t^2*H^2 := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' 2) (by positivity)) ?_
    rw [mul_pow,← mul_assoc]
    gcongr
  have hz2 : 2*(d*z^2)^2 ≤ t^20*H^4 := by
    calc
      _ ≤ 2*(t^2*H^2)^2 := by gcongr
      _ = 2*t^4*H^4 := by ring
      _ ≤ 6*t^4*H^4 := by gcongr; norm_num
      _ ≤ _ := by gcongr
  change _ ≤ s*t^20*b + s*t^20*H^4*(r^2+e^2+s)
  linarith only [mul_le_mul_of_nonneg_left hy2 hs,mul_le_mul_of_nonneg_left hz2 (sq_nonneg s)]

namespace Checks

variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J m : ℕ}
  (q : Checks p K C₀ C D L₀ L B H J)
include q

lemma degree_error (hm : p.possible B m) :
    ((m:ℝ)^(-0.225:ℝ))^2 ≤ (p.m₀:ℝ)^(-0.4:ℝ) := by
  have h1 : 1 ≤ (p.m₀:ℝ) := by exact_mod_cast q.m₀_pos
  have h2 : (p.m₀:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hm.1
  rw [← rpow_mul_natCast (by positivity : 0 ≤ (m:ℝ))]
  exact (rpow_le_rpow_of_exponent_le (h1.trans h2) (by norm_num : (-0.225:ℝ) * ↑(2:ℕ) ≤ -0.4)).trans
    (rpow_le_rpow_of_nonpos (by linarith) h2 (by norm_num))

lemma remainder (hm : p.possible B m) {b y z : ℝ}
    (hb : 0 ≤ b) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hy' : y ≤ p.G*√b + productBound p.n *
      (p.G * (m:ℝ)^(-0.225:ℝ) * p.H^2 + 2*p.H*(((p.n:ℝ)+1)*p.ε₁)))
    (hz' : z ≤ p.G * p.H) :
    2*p.s*y^2+2*p.s^2*(productBound p.n * z^2)^2 ≤
      p.s*p.C₃*b+p.s*p.C₃*p.H^4*p.err := by
  have hd : (p.n:ℝ)+1 ≤ productBound p.n :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  have hc : (100*productBound p.n*p.G)^20 = p.C₃ := by
    rw [Plan.C₃,productBound,← mul_assoc]
  have h := combine q.s_pos.le (by linarith only [q.H_ge] : 1 ≤ p.H) (by simp)
    hd q.G_ge hb (by positivity) q.ε₁_pos.le hy hz hy' hz'
  rw [hc] at h
  have hC := q.C₃_ge
  have hs := q.s_pos
  exact h.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add_left
      (add_le_add_left (q.degree_error hm) _) _) (by positivity)) _)

end Checks
end LogRank.TangentBudget
end

-- LogRank.TangentSpan.Advance
noncomputable section
namespace LogRank.TangentSpan
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open TangentSeed TangentFock ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W] [Fintype I]
    [Fintype J] {μ ν : Law X} {f : X → V → ℝ} {g : X → W → ℝ} {r s c : ℝ}

open TangentBudget
open TangentCoarse (rate)
variable {p : Plan} {K C₀ C : ℝ} {D L₀ L B H J' l j k : ℕ}

variable {F : X → Matrix (Mono W p.n) V ℝ} {P : Mat (V × V)}

variable {R : X → Matrix (U × Mono W p.n) V ℝ} {m : ℕ}

open TangentAlgebra

def fee (p : Plan) (m : ℕ) : ℝ :=
  productBound p.n * (p.G * (m:ℝ)^(-0.225:ℝ) * p.H^2 + 2*p.H*(((p.n:ℝ)+1)*p.ε₁))

structure Update (p : Plan) (K : ℝ) (D l m : ℕ) (P : Mat (V × V)) (μ : Law X)
    (F : X → Matrix (Mono W p.n) V ℝ) (R : X → Matrix (U × Mono W p.n) V ℝ) : Prop where
  space : ∀ j, j < p.n → Width μ (fun x => coords (part j (R x))) (quota p K D (j+1))
  short : ∀ x, 0 < μ x → Short (R x)
  size : ∀ j, j ≤ p.n → ∀ x, 0 < μ x → fnorm (part j (R x)) ≤ p.G * √(p.a l j)
  linear : ∀ k, k ≤ 2*p.n → ∀ x, 0 < μ x →
    fnorm (part k (firstOrder P (F x) (R x))) ≤ p.G * √(p.b l k) + fee p m

omit [Fintype I] in
lemma Width.rows (A : Matrix I J ℝ) {Z : X → Matrix J V ℝ}
    (h : Width μ (fun x => coords (Z x)) r) : Width μ (fun x => coords (A * Z x)) r := by
  apply (h.map (A ⊗ₖ (1 : Mat V))).congr
  intro x _
  simp only [coords_mul,transpose_one,Matrix.mul_one]

namespace Update
variable (u : Update p K D l m P μ F R) (h : Control p K D l P μ F)
include u

lemma total_norm (q : Checks p K C₀ C D L₀ L B H J') (hl : l ≤ p.N*p.T)
    (x : X) (hx : 0 < μ x) : fnorm (R x) ≤ p.G*p.H := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (q.a_sum hl) q.G_pos.le)
  rw [Finset.mul_sum]
  have he := fnorm_total (fun j : Fin (p.n+1) => part j.val (R x))
  rw [part_all] at he
  exact he.trans (sum_le_sum fun j _ => u.size j.val (by omega) x hx)

include h

lemma dim (hj : j ≤ p.n) :
    Width μ (fun x => coords (grade j (step p.s (F x) (R x)))) (cap p K D (l+1) j) := by
  cases j with
  | zero =>
    simp only [step_bottom,cap,ite_true]
    apply Width.rows
    simpa only [cap,ite_true] using h.span 0 hj
  | succ j =>
    simp only [step_succ]
    unfold step
    rw [← cap_add]
    have ho := Width.rows (old W U p.n) (h.span (j+1) hj)
    have hn := Width.rows (put W U p.n) (u.space j hj)
    exact ho.add (hn.scale (√p.s))

variable (q : Checks p K C₀ C D L₀ L B H J')
include q

lemma coefficient (hj : j ≤ p.n) (x : X) (hx : 0 < μ x) :
    fnorm (grade j (step p.s (F x) (R x))) ^ 2 ≤ p.a (l+1) j := by
  refine (grade_energy q.s_pos.le _ _ _).trans ?_
  have hc := h.coeff j hj x hx
  cases j with
  | zero => simpa only [incoming_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,
      Checks.a_bottom] using hc
  | succ j =>
    rw [incoming_succ]
    have ht := pow_le_pow_left₀ (fnorm_nn _) (u.size j (by omega) x hx) 2
    rw [mul_pow,sq_sqrt (q.a_nonneg _ _)] at ht
    exact (add_le_add hc (mul_le_mul_of_nonneg_left ht q.s_pos.le)).trans
      (by rw [← mul_assoc]; exact q.a_step _ _)

lemma square (hl : l ≤ p.N*p.T) (hm : p.possible B m) (hp : Small P)
    (hk : k ≤ 2*p.n) (x : X) (hx : 0 < μ x) :
    fnorm (grade k (bad P (step p.s (F x) (R x)))) ^ 2 ≤ p.b (l+1) k := by
  refine (projected_energy hp q.s_pos.le _ (u.short x hx) k).trans ?_
  rw [add_assoc]
  have hc := h.square k hk x hx
  have ht := u.total_norm q hl x hx
  cases k with
  | zero =>
    have h₀ : 0 ≤ fee p m := by
      unfold fee productBound
      have := q.ε₁_pos
      have := q.G_pos
      have := q.H_pos
      have := q.m₀_pos.trans hm.1
      positivity
    have he := q.remainder hm (le_refl (0:ℝ))
      (fnorm_nn (incoming 0 (firstOrder P (F x) (R x)))) (fnorm_nn _) (by
        rw [incoming_zero,sqrt_zero,mul_zero,zero_add]
        exact h₀) ht
    rw [mul_zero,zero_add] at he
    exact (add_le_add hc he).trans_eq (Checks.b_bottom _ _)
  | succ k =>
    rw [incoming_succ]
    have he := q.remainder hm (q.b_nonneg l k) (fnorm_nn _) (fnorm_nn _)
      (u.linear k (by omega) x hx) ht
    exact (add_le_add hc he).trans (by rw [← add_assoc]; exact q.b_step _ _)

theorem advance (hl : l ≤ p.N*p.T) (hm : p.possible B m) (hp : Small P) :
    Control p K D (l+1) P μ (fun x => step p.s (F x) (R x)) :=
  ⟨fun _ => u.dim h,fun _ => u.coefficient h q,fun _ => u.square h q hl hm hp⟩

end Update

end LogRank.TangentSpan
end
