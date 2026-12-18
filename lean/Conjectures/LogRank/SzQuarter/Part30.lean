import Conjectures.LogRank.SzQuarter.Part29

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentQuantum.Threshold
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Budget
variable {K D e σ b T δ C : ℝ} {m n : ℕ} (p : Budget K D e σ b T δ m n)
include p

lemma b_le : b ≤ m := (le_self_pow₀ p.oneB (by decide : (1000:ℕ) ≠ 0)).trans p.nameSize

lemma enlarged : (size K D e m T δ) ≤ (((size K D e m T δ) + 1/σ)) := le_add_of_nonneg_right (div_nonneg zero_le_one p.sig.le)

lemma low : (size K D e m T δ) ^ level n ≤ log K :=
  (pow_le_pow_left₀ (zero_le_one.trans p.one) p.enlarged _).trans p.threshold

lemma internal_threshold : size K D e m 1 δ ^ 256 ≤ log K :=
  ((pow_le_pow_left₀ (zero_le_one.trans p.internal.one) p.internal_le _).trans
    (pow_le_pow_right₀ p.one (level_large n))).trans p.low

lemma sigBound : PowerLimit (((size K D e m T δ) + 1/σ)) 1 (1/σ) :=
  PowerLimit.basic (p.two.trans p.enlarged) (div_nonneg zero_le_one p.sig.le)
    (le_add_of_nonneg_left (zero_le_one.trans p.one))

lemma sig_log : 2 * log (testSize K D e m T δ) ≤ σ * log K := by
  have h := ((p.num (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul p.rad_bound).of_base p.enlarged
  have hl := (h.mul p.sigBound).end_le (le_trans (by decide) (level_large n)) p.threshold
  rw [← mul_div_assoc,mul_one,div_le_iff₀ p.sig,mul_comm (log K)] at hl
  exact hl

lemma trace_budget : (testSize K D e m T δ)^2 * K^(-σ) ≤ 1 := by
  have hp : 0 < (testSize K D e m T δ) := by linarith only [p.rad_four]
  have hk := p.kp
  apply (Real.log_le_log_iff (by positivity) zero_lt_one).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow hk,
    Real.log_one]
  push_cast
  linarith only [p.sig_log]

lemma rate_log : 2 * log (testSize K D e m T δ) ≤ e * log K := by
  have h := ((p.num (by norm_num : (0:ℝ) ≤ 2) (by norm_num)).mul p.rad_bound).mul p.eBound
  have hl := h.end_le (le_trans (by decide) (level_large n)) p.low
  rw [← mul_div_assoc,mul_one,div_le_iff₀ p.rate,mul_comm (log K)] at hl
  exact hl

lemma rank_lt : (testSize K D e m T δ) < K^e := by
  have hp : 1 < (testSize K D e m T δ) := by linarith only [p.rad_four]
  have hk := p.kp
  rw [← Real.log_lt_log_iff (zero_lt_one.trans hp) (by positivity),Real.log_rpow hk]
  linarith only [p.rate_log,Real.log_pos hp]

lemma pencil_size : (2 + 2*D + 1/e + log (2*(testSize K D e m T δ)))^n ≤ log K := by
  have hp : 0 < (testSize K D e m T δ) := by linarith only [p.rad_four]
  rw [Real.log_mul (by norm_num) hp.ne']
  have h₂ := p.num (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h := (((h₂.add (h₂.mul p.Dbound)).add p.eBound).add
    (p.log2Bound.add p.rad_bound)).pow n
  exact h.end_le (by unfold level; simp; omega) p.low

lemma log_bound : (size K D e m T δ)^225 ≤ log K :=
  (pow_le_pow_right₀ p.one (le_trans (by decide) (level_large n))).trans p.low

end Budget

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.TailBudget
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Budget
variable {K D e σ b T δ C : ℝ} {m n : ℕ} (p : Budget K D e σ b T δ m n)
include p

lemma rare_rate : 2*(1+D)*(2+log K) ≤ K^(e/2) := by
  have hd := p.dp
  have hk := p.kp
  have hl := p.lK
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_rpow hk]
  have h₂ := p.num (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hc := (h₂.mul ((p.log2Bound.add p.Dbound).add p.llBound)).mul p.eBound
  have ht := hc.end_le (le_trans (by decide) (level_large n)) p.low
  rw [← mul_div_assoc,mul_one,div_le_iff₀ p.rate] at ht
  linarith only [ht, Real.log_le_sub_one_of_pos (by positivity : 0 < 1+D)]

lemma rare_card {c : ℝ} (hc : c ≤ K^D) :
    log (1+√c) ≤ log 2 + D*log K := by
  have hk := p.kp
  have h1 := Real.one_le_rpow (by linarith only [p.base] : 1 ≤ K) p.dp.le
  have h₂ : √c ≤ K^D :=
    Real.sqrt_le_iff.mpr ⟨by positivity,hc.trans (le_self_pow₀ h1 (by decide))⟩
  rw [← Real.log_rpow hk, ← Real.log_mul (by positivity) (by positivity)]
  exact Real.log_le_log (by positivity) (by linarith)

lemma rare_price :
    log 1000 + log (testSize K D e m T δ) + 2*log b + log 2 + (-log δ) + log 2 ≤ log K := by
  have h₁ := p.logNum (by norm_num : (1:ℝ) ≤ 1000) (by norm_num)
  have h₂ := p.num (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have h₃ := p.logbBound p.oneB p.b_le
  have h := (((((h₁.add p.rad_bound).add (h₂.mul h₃)).add p.log2Bound).add
    p.δBound).add p.log2Bound)
  exact h.end_le (le_trans (by decide) (level_large n)) p.low

lemma rare_loss {c : ℝ} (hc : c ≤ K^D) :
    1000*(testSize K D e m T δ)*b^2*(1+√c)*√(exceptional K e) ≤ δ/2 := by
  have hp : 0 < (testSize K D e m T δ) := by linarith only [p.rad_four]
  have hb : 0 < b := zero_lt_one.trans_le p.oneB
  have hd := p.pos
  rw [exceptional, ← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_sqrt (by positivity),Real.log_exp,Real.log_div hd.ne' (by positivity)]
  push_cast
  linarith only [p.rare_card hc,p.rare_price,p.rare_rate,p.dim]

lemma rare_small : 1000*(testSize K D e m T δ)*b^2*√(exceptional K e) ≤ δ/2 := by
  have hk := p.kp
  simpa only [Real.sqrt_zero,add_zero,mul_one] using
    p.rare_loss (show (0:ℝ) ≤ K^D from by positivity)

end Budget

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Gains
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Budget
variable {K D e σ b T δ C : ℝ} {m n : ℕ} (p : Budget K D e σ b T δ m n)
include p

lemma Mpos : 0 < (m:ℝ)^(1.55:ℝ) := Real.rpow_pos_of_pos p.mp _

lemma Msqrt : √((m:ℝ)^(1.55:ℝ)) = (m:ℝ)^(0.775:ℝ) := by
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul p.mp.le]
  norm_num

lemma Mdiv : √((m:ℝ)^(1.55:ℝ))/m = (m:ℝ)^(-0.225:ℝ) := by
  rw [p.Msqrt,← Real.rpow_sub_one p.mp.ne']
  norm_num

omit p in
lemma gain_pos : 0 < gain C D e := by
  unfold gain multiplier
  positivity

lemma growth_low (hc : 1 ≤ C) : 8000 ≤ growth (2*C) D e := by
  have hd := p.dp
  have he := p.rate
  unfold growth
  have hh : 1 ≤ exp ((2*C)*(D+1)/e) := Real.one_le_exp_iff.mpr (by positivity)
  linarith

lemma gain_le (hc : 1 ≤ C) : 2000*gain C D e ≤ growth (2*C) D e := by
  unfold growth gain multiplier
  rw [← mul_assoc]
  exact mul_le_mul (by norm_num) (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (by linarith) p.rate.le)) (Real.exp_pos _).le (by norm_num)

lemma dual_price (hc : 1 ≤ C) {c : ℝ} (hc' : c ≤ K^D) :
    2000*gain C D e*b/√(m:ℝ) + 1000*(testSize K D e m T δ)*b^2*(1+√c)*√(exceptional K e) ≤
      error (2*C) D e b m δ := by
  apply add_le_add _ ((p.rare_loss hc').trans (half_le_self p.pos.le))
  rw [div_eq_mul_inv,Real.sqrt_eq_rpow,← Real.rpow_neg p.mp.le]
  have hb := p.oneB
  refine mul_le_mul ?_ (Real.rpow_le_rpow_of_exponent_le p.m1 (by norm_num))
    (Real.rpow_nonneg p.mp.le _) ?_
  · exact mul_le_mul (p.gain_le hc) (le_self_pow₀ hb (by decide))
      (zero_le_one.trans hb) (le_trans (by norm_num) (p.growth_low hc))
  · exact mul_nonneg (le_trans (by norm_num) (p.growth_low hc)) (sq_nonneg b)

lemma product_price (hc : 1 ≤ C) :
    8000*b^2*(√((m:ℝ)^(1.55:ℝ))/m) + δ ≤ error (2*C) D e b m δ := by
  rw [p.Mdiv]
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (p.growth_low hc) (sq_nonneg b)) (Real.rpow_nonneg p.mp.le _))
    le_rfl

lemma relative_price (hc : 1 ≤ C) {x : ℝ} (hx : 0 ≤ x) :
    1000*gain C D e*x + 1000*(testSize K D e m T δ)*b^2*√(exceptional K e) + δ/2 ≤ growth (2*C) D e*x + δ := by
  have hp := gain_pos (C := C) (D := D) (e := e)
  have hg : 1000*gain C D e ≤ growth (2*C) D e := by linarith only [p.gain_le hc,hp]
  linarith only [mul_le_mul_of_nonneg_right hg hx,p.rare_small]

end Budget

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Projection
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq S] (s : Signal μ S) (Q : Finset S)

def region (f : X → Y → ℝ) (z : X) (i : Y) := part s Q (fun x => f x i) z

lemma region_bessel {I : Type} [Fintype I] (R : I → Finset S)
    (hR : Pairwise fun i j => Disjoint (R i) (R j)) (f : X → Y → ℝ) :
    ∑ i, μ.E (fun z => vnorm (region s (R i) f z)^2) ≤ rms μ f ^ 2 := by
  rw [rms_sq]
  simp only [vnorm_sq,dotProduct, ← sq,E_finset,region,part_energy]
  rw [sum_comm]
  exact sum_le_sum fun j _ =>
    le_trans (bands_sum R hR fun _ => sq_nonneg _) (bessel s (fun x => f x j))

def axisPart (z : X) : S → ℝ := ∑ i ∈ Q, coord s i z • axis s i

lemma axisPart_sq (z : X) :
    vnorm (axisPart s Q z)^2 = ∑ i ∈ Q, coord s i z ^ 2 := by
  simp only [vnorm_sq,axisPart,sum_dotProduct,dotProduct_sum,smul_dotProduct,
    dotProduct_smul,smul_eq_mul,axis_orth]
  exact sum_congr rfl fun i hi => by simp [hi,sq]

lemma part_linear (hQ : ∀ i ∈ Q, 0 < mass s i) (w : S → ℝ) (z : X) :
    part s Q (fun x => s.v x ⬝ᵥ w) z = axisPart s Q z ⬝ᵥ w := by
  simp only [part,coef_dot,wave,axisPart,sum_dotProduct,smul_dotProduct,smul_eq_mul]
  exact sum_congr rfl fun i hi => by
    have hp := hQ i hi
    field_simp

omit [Fintype Y] in
lemma region_linear (hQ : ∀ i ∈ Q, 0 < mass s i) {f : X → Y → ℝ} {A : Matrix Y S ℝ}
    (hf : ∀ x, 0 < μ x → f x = A *ᵥ s.v x) (z : X) :
    region s Q f z = A *ᵥ axisPart s Q z := by
  ext i
  have he := coef_congr s (f := fun x => f x i) (g := fun x => s.v x ⬝ᵥ A i)
    (fun x hx => by rw [hf x hx, dotProduct_comm]; rfl)
  unfold region
  conv_lhs =>
    unfold part
    rw [he]
  exact (part_linear s Q hQ (A i) z).trans (dotProduct_comm _ _)

lemma region_point {I : Type} [Fintype I] (R : I → Finset S)
    (hR : Pairwise fun i j => Disjoint (R i) (R j))
    (hp : ∀ i, ∀ j ∈ R i, 0 < mass s j) {f : X → Y → ℝ} {c : ℝ}
    (hf : Named μ s.v f c) {z : X} (hz : 0 < μ z) :
    ∑ i, vnorm (region s (R i) f z)^2 ≤ c^2 := by
  obtain ⟨A,hA,he⟩ := hf
  calc
    _ ≤ ∑ i, c^2 * (∑ j ∈ R i, coord s j z ^ 2) := by
      apply sum_le_sum
      intro i _
      rw [region_linear s (R i) (hp i) he, ← axisPart_sq, ← mul_pow]
      exact pow_le_pow_left₀ (vnorm_nn _) (hA.apply _) _
    _ ≤ c^2 * ∑ j, coord s j z ^ 2 := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (bands_sum R hR fun _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by simp only [coord,axis_parseval,s.unit z hz,mul_one]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Form
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

def Bands.form (A : X → Matrix Y E ℝ) (f : X → E → ℝ) (g : X → Y → ℝ) : ℝ :=
  ∑ r, μ.E fun z =>
    (A z *ᵥ region s (B.right r) f z) ⬝ᵥ region t (B.left r) g z

lemma Bands.form_cs {A : X → Matrix Y E ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hA : ∀ z, 0 < μ z → Op (A z) G)
    (f : X → E → ℝ) (g : X → Y → ℝ)
    (H : B.I → X → Y → ℝ)
    (hH : ∀ r z, 0 < μ z →
      (A z *ᵥ region s (B.right r) f z) ⬝ᵥ region t (B.left r) g z =
      (A z *ᵥ region s (B.right r) f z) ⬝ᵥ H r z) :
    |B.form A f g| ≤ G * rms μ f * √(∑ r, μ.E fun z => vnorm (H r z)^2) := by
  let F (r : B.I) := region s (B.right r) f
  calc
    _ ≤ ∑ r, G * (rms μ (F r) * rms μ (H r)) := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ => ?_)
      rw [μ.E_congr (hH r), ← mul_assoc]
      exact (rms_cs μ _ _).trans (mul_le_mul_of_nonneg_right
        (rms_comp hG fun z hz => (hA z hz).apply _) (rms_nn _ _))
    _ ≤ G * (√(∑ r, rms μ (F r)^2) * √(∑ r, rms μ (H r)^2)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt _ _ _) hG
    _ ≤ _ := by
      rw [← mul_assoc]
      simp only [rms_sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_iff.mpr ⟨rms_nn _ _,region_bessel s B.right B.apartR f⟩) hG)
        (Real.sqrt_nonneg _)

lemma Bands.form_bound {A : X → Matrix Y E ℝ} {G : ℝ}
    (hG : 0 ≤ G) (hA : ∀ z, 0 < μ z → Op (A z) G)
    (f : X → E → ℝ) (g : X → Y → ℝ) :
    |B.form A f g| ≤ G * rms μ f * rms μ g :=
  (B.form_cs hG hA f g (fun r => region t (B.left r) g) (fun _ _ _ => rfl)).trans
    (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_iff.mpr ⟨rms_nn _ _,region_bessel t B.left B.apartL g⟩)
      (mul_nonneg hG (rms_nn _ _)))

lemma Bands.form_rare {A : X → Matrix Y E ℝ} {G c : ℝ} {N : X → Prop}
    (hG : 0 ≤ G) (hA : ∀ z, 0 < μ z → Op (A z) G)
    (hN : ∀ z, 0 < μ z → ¬ N z → A z = 0)
    (f : X → E → ℝ) {g : X → Y → ℝ} (hg : Named μ t.v g c) :
    |B.form A f g| ≤ G * rms μ f * (c * √(μ.prob N)) := by
  let H (r : B.I) (z : X) := if N z then region t (B.left r) g z else 0
  have hc : 0 ≤ c := by obtain ⟨_,ha,_⟩ := hg; exact ha.nn
  refine (B.form_cs hG hA f g H ?_).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩) (mul_nonneg hG (rms_nn _ _)))
  · intro r z hz
    by_cases hn : N z
    · simp [H,hn]
    · simp [hN z hz hn]
  rw [mul_pow,Real.sq_sqrt (μ.prob_nn N),← E_finset]
  have he : μ.prob N = μ.E fun z => if N z then 1 else 0 := by
    simp [Law.prob,Law.E]
  rw [he, ← Law.E_mul_left]
  apply μ.E_mono
  intro z hz
  by_cases hn : N z
  · simpa only [H,hn,ite_true,mul_one] using region_point t B.left B.apartL B.active hg hz
  · simp [H,hn,vnorm]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Expansion
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

def overlap (s : Signal μ S) (Q : Finset S) (z x : X) : ℝ :=
  ∑ j ∈ Q, wave s j z * wave s j x

omit [Fintype E] in
lemma region_overlap (s : Signal μ S) (Q : Finset S) (f : X → E → ℝ) (z : X) (i : E) :
    region s Q f z i = μ.E (fun x => overlap s Q z x * f x i) := by
  simp only [region,part,coef,overlap,Finset.sum_mul,E_finset,mul_assoc,Law.E_mul_left]

def Bands.weight (r : B.I) (z x y : X) : ℝ :=
  overlap s (B.right r) z x * overlap t (B.left r) z y

def Bands.integral (f : X → X → X → ℝ) : ℝ :=
  ∑ r, μ.E fun z => μ.E fun x => μ.E fun y => B.weight r z x y * f z x y

lemma Bands.integral_congr {f g : X → X → X → ℝ}
    (h : ∀ z x y, 0 < μ z → 0 < μ x → 0 < μ y → f z x y = g z x y) :
    B.integral f = B.integral g :=
  sum_congr rfl fun _ _ => μ.E_congr fun z hz => μ.E_congr fun x hx =>
    μ.E_congr fun y hy => by rw [h z x y hz hx hy]

lemma Bands.integral_add (f g : X → X → X → ℝ) :
    B.integral (fun z x y => f z x y + g z x y) = B.integral f + B.integral g := by
  simp only [integral,mul_add,Law.E_add,Finset.sum_add_distrib]

lemma Bands.integral_sub (f g : X → X → X → ℝ) :
    B.integral (fun z x y => f z x y - g z x y) = B.integral f - B.integral g := by
  simp only [integral,mul_sub,Law.E_sub,Finset.sum_sub_distrib]

lemma Bands.form_integral (A : X → Matrix Y E ℝ) (f : X → E → ℝ) (g : X → Y → ℝ) :
    B.form A f g = B.integral (fun z x y => (A z *ᵥ f x) ⬝ᵥ g y) := by
  unfold form integral
  refine sum_congr rfl fun r _ => μ.E_congr fun z _ => ?_
  simp only [weight,mulVec,dotProduct,region_overlap,Finset.sum_mul,Finset.mul_sum,E_finset]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Law.E_mul_left μ (A z i j),← Law.E_mul_right]
  exact μ.E_congr fun _ _ => by
    rw [← Law.E_mul_left]
    exact μ.E_congr fun _ _ => by ring

lemma Bands.kernel_expansion (u : Signal μ U) (a : U) (x y : X) :
    B.kernel u a x y = ∑ r, μ.E (fun z => B.weight r z x y * u.v z a) := by
  simp only [kernel,transition,ite_mul,zero_mul]
  rw [B.sum_keep]
  refine sum_congr rfl fun r _ => ?_
  simp only [weight,overlap,Finset.mul_sum,Finset.sum_mul,E_finset]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
    rw [← Law.E_mul_right,← Law.E_mul_right]
    exact μ.E_congr fun _ _ => by ring

lemma Bands.integral_rev (f : X → X → X → ℝ) :
    B.integral f = μ.E (fun x => μ.E (fun y =>
      ∑ r, μ.E fun z => B.weight r z x y * f z x y)) := by
  simp only [integral,E_finset]
  refine sum_congr rfl fun r _ => ?_
  rw [Law.E_comm]
  exact μ.E_congr fun _ _ => Law.E_comm _ _ _

def incoming (u : Signal μ U) (d : ℝ) (Z : X → U × Y → ℝ) (g : X → Y → ℝ)
    (z x y : X) : ℝ :=
  ∑ a, ∑ i, √d * u.v z a * Z x (a,i) * g y i

lemma Bands.action_integral (u : Signal μ U) (Z : X → U × Y → ℝ) (g : X → Y → ℝ) :
    μ.E (fun x => Z x ⬝ᵥ TangentQuantum.action (B.operator u) g x) =
      1000 * B.integral (fun z x y => (s.v x ⬝ᵥ s.v y) * incoming u d Z g z x y) := by
  rw [integral_rev,← Law.E_mul_left]
  refine μ.E_congr fun x _ => ?_
  conv_lhs =>
    unfold dotProduct
    rw [Fintype.sum_prod_type]
  simp only [B.action, ← Law.E_mul_left,← E_finset]
  refine μ.E_congr fun y _ => ?_
  simp only [kernel_expansion,← E_finset,← Law.E_mul_left,← Law.E_mul_right]
  refine μ.E_congr fun z _ => ?_
  simp only [incoming,Finset.sum_mul,Finset.mul_sum]
  conv_rhs =>
    rw [sum_comm]
    arg 2
    ext
    rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Naming
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {s : Signal μ S} {p : Signal μ P} {b L : ℝ}

def extra (p : Signal μ P) (s : Signal μ S) : Signal μ ((P × P) × S) :=
  (p.prod p).prod s

lemma Tracks.post {t : Signal μ V} {f : X → Y → ℝ} (hf : Tracks t s f b)
    {A : Matrix Z Y ℝ} (ha : Op A L) :
    Tracks t s (fun x => A *ᵥ f x) (L*b) := by
  obtain ⟨J,hj,he⟩ := hf
  have ht : Op (A ⊗ₖ (1 : Mat S)) L := by simpa only [mul_one] using ha.kron (Op.one S)
  refine ⟨_,ht.comp hj,fun x hx => ?_⟩
  rw [← mulVec_mulVec,← he x hx,kron_prodVec,one_mulVec]

lemma named_pair {f : X → Y → ℝ} {g : X → Z → ℝ}
    (hf : Named μ p.v f b) (hg : Named μ p.v g b) (s : Signal μ S) :
    Tracks (extra p s) s (fun x => prodVec (f x) (g x)) (b^2) := by
  obtain ⟨A,ha,he⟩ := hf
  obtain ⟨B,hb,hf⟩ := hg
  have hh := (ha.kron hb).kron (Op.one S)
  rw [mul_one, ← sq] at hh
  refine ⟨_,hh,fun x hx => ?_⟩
  change _ = _ *ᵥ prodVec (prodVec (p.v x) (p.v x)) (s.v x)
  rw [kron_prodVec,kron_prodVec,one_mulVec,← he x hx,← hf x hx]

lemma named_track {f : X → Y → ℝ} (hf : Named μ p.v f b)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b) (s : Signal μ S) :
    Tracks (extra p s) s f (b^2) := by
  have hh := (named_pair hf h0 s).post (Op.push (Equiv.prodUnique Y Unit).injective)
  rw [one_mul] at hh
  have he (x : X) :
      push (Equiv.prodUnique Y Unit) *ᵥ prodVec (f x) (fun _ => 1) = f x := by
    ext i
    rw [push_apply]
    exact mul_one _
  simp only [he] at hh
  exact hh

lemma norm_by_trace {A : Matrix Y V ℝ} (h : 0 ≤ L) (ha : hs2 A ≤ L^2) : Op A L := by
  refine ⟨h,fun v => (vnorm_iff (mul_nonneg h (vnorm_nn v))).mpr ?_⟩
  rw [mul_pow,vnorm_sq,dot_sq]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (dot_nn _))
  unfold hs2
  rw [Finset.sum_mul]
  refine sum_le_sum fun i _ => ?_
  rw [mulVec_apply]
  exact (dot_cs _ _).trans_eq (by rw [dot_sq]; rfl)

lemma adjoint_op {B : Matrix Y (V × Z) ℝ} (hB : Op B L) :
    Op (tilt Bᵀ) (√(Fintype.card Y : ℝ)*L) := by
  refine norm_by_trace (mul_nonneg (Real.sqrt_nonneg _) hB.nn) ?_
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),hs2_trace,← marg_tilt,marg_trace,transpose_transpose,← hs2_tr]
  exact hB.hs_bound

omit [Fintype X] [Fintype Z] in
lemma adjoint_apply (B : Matrix Y (V × Z) ℝ) (a : X → V → ℝ) (h : X → Y → ℝ) (x : X) :
    tilt Bᵀ *ᵥ prodVec (a x) (h x) = adjointField B a h x := by
  ext z
  simp [mulVec,dotProduct,tilt,prodVec,adjointField,Fintype.sum_prod_type,mul_assoc]

lemma adjoint_track {a : X → V → ℝ} {h : X → Y → ℝ}
    (ha : Named μ p.v a b) (hh : Named μ p.v h b) (s : Signal μ S)
    {B : Matrix Y (V × Z) ℝ} (hb : Op B L) :
    Tracks (extra p s) s (adjointField B a h) (√(Fintype.card Y : ℝ)*L*b^2) := by
  have h := (named_pair ha hh s).post (adjoint_op hb)
  simp only [adjoint_apply] at h
  exact h

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Pencil
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {u : Signal μ U} {A : Matrix (U × Z) E ℝ} {d R ε : ℝ}

def pencil (u : Signal μ U) (A : Matrix (U × Z) E ℝ) (d : ℝ) (z : X) : Matrix Z E ℝ :=
  ScaleModel.slice (√d • tilt A) (u.v z)

omit [Fintype Z] in
lemma pencil_apply (u : Signal μ U) (A : Matrix (U × Z) E ℝ) (d : ℝ) (z : X) (w : E → ℝ) :
    pencil u A d z *ᵥ w = (√d • tilt A) *ᵥ prodVec (u.v z) w := slice_apply _ _ _

lemma pencil_op (hA : Admissible A R) {z : X} (hz : 0 < μ z) :
    Op (pencil u A (Fintype.card U) z) R := by
  simpa only [signal_norm u hz,mul_one,pencil] using hA.2.slice (u.v z)

def columnTest (A : Matrix (U × Z) E ℝ) (d : ℝ) (w : E → ℝ) : Matrix Z U ℝ :=
  Matrix.of fun i j => √d * (A *ᵥ w) (j,i)

omit [Fintype Z] in
lemma column_apply (A : Matrix (U × Z) E ℝ) (d : ℝ) (w : E → ℝ) (v : U → ℝ) :
    columnTest A d w *ᵥ v = (√d • tilt A) *ᵥ prodVec v w := by
  ext i
  simp only [columnTest,Matrix.of_apply,mulVec,dotProduct,Matrix.smul_apply,smul_eq_mul,tilt,prodVec,
    Fintype.sum_prod_type, Finset.mul_sum,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma column_op (hA : Admissible A R) (w : E → ℝ) :
    Op (columnTest A (Fintype.card U) w) (R * vnorm w) := by
  refine ⟨mul_nonneg hA.2.nn (vnorm_nn _),fun v => ?_⟩
  rw [column_apply]
  exact (hA.2.apply _).trans_eq (by rw [vnorm_prod]; ring)

lemma column_hs (hd : 0 ≤ d) (A : Matrix (U × Z) E ℝ) (w : E → ℝ) :
    hs2 (columnTest A d w) = d * ((A *ᵥ w) ⬝ᵥ (A *ᵥ w)) := by
  simp only [hs2_cols,col,transpose_apply,columnTest,of_apply,dotProduct,Fintype.sum_prod_type,
    Finset.mul_sum,← sq,mul_pow,Real.sq_sqrt hd]

lemma Dilute.image {f : X → U → ℝ} (hf : Dilute μ f ε) {C : Matrix Z U ℝ} (hC : Op C R) :
    μ.E (fun z => vnorm (C *ᵥ f z)^2) ≤ (2 / (Fintype.card U : ℝ)) * hs2 C + R^2 * ε := by
  obtain ⟨Δ,hΔ,ht,h⟩ := hf
  simp only [vnorm_sq,← quad_gram,trace_second]
  rw [trace_mul_comm]
  have hg : Dom (Cᵀ * C) (R^2 • (1 : Mat U)) := by
    intro v
    rw [quad_gram,quad_smul,quad_one]
    exact hC.quad _
  refine (h.pair (gram_psd _)).trans ?_
  rw [Matrix.add_mul,trace_add,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul,← hs2_tr]
  exact add_le_add le_rfl ((trace_mul_comm Δ _).le.trans ((hg.pair hΔ).trans (by
    rw [Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left ht (sq_nonneg _))))

lemma pencil_mean (hA : Admissible A R) (hu : Dilute μ u.v ε) (he : R^2 * ε ≤ 1)
    (hd : 0 < Fintype.card U) (w : E → ℝ) :
    μ.E (fun z => vnorm ((√(Fintype.card U : ℝ) • tilt A) *ᵥ prodVec (u.v z) w)^2) ≤
      3 * (w ⬝ᵥ w) := by
  simp only [← column_apply]
  have hp : 0 < (Fintype.card U : ℝ) := by exact_mod_cast hd
  refine (hu.image (column_op hA w)).trans ?_
  rw [column_hs hp.le,← mul_assoc,div_mul_cancel₀ _ hp.ne',mul_pow,vnorm_sq]
  have hc := hA.1.small w
  linarith only [hc, mul_le_mul_of_nonneg_right he (dot_nn w)]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.PencilTail
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {u : Signal μ U} {A : Matrix (U × Z) E ℝ} {K D e C R G q ε : ℝ} {L : ℕ}

def cut (G : ℝ) (F : X → Matrix Z E ℝ) (z : X) : Matrix Z E ℝ :=
  if Op (F z) G then F z else 0

structure Controlled (μ : Law X) (F : X → Matrix Z E ℝ) (R G q : ℝ) : Prop where
  nonneg : 0 ≤ R
  gain : 0 ≤ G
  large : ∀ z, 0 < μ z → Op (F z) R
  tail : μ.prob (fun z => ¬Op (F z) G) ≤ q

variable {F : X → Matrix Z E ℝ}

omit [Fintype X] in
lemma cut_op (hG : 0 ≤ G) (F : X → Matrix Z E ℝ) (z : X) :
    Op (cut G F z) G := by
  unfold cut
  split
  · assumption
  · exact (Op.zero _ _).mono hG

lemma Controlled.rest (h : Controlled μ F R G q) {z : X} (hz : 0 < μ z) :
    Op (F z - cut G F z) R := by
  unfold cut
  split
  · rw [sub_self]
    exact (Op.zero _ _).mono h.nonneg
  · rw [sub_zero]
    exact h.large _ hz

omit [Fintype X] in
lemma cut_eq {z : X} (h : Op (F z) G) : F z - cut G F z = 0 := by simp [cut,h]

lemma pencil_tail (hop : Operator C L) (hK : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R)
    (he : 0 < e) (he' : e ≤ 1) (hsize : (2+D+1/e+log (2*R))^L ≤ log K)
    (hd : 0 < Fintype.card U)
    (hU : (Fintype.card U : ℝ) ≤ K^D) (hE : (Fintype.card E : ℝ) ≤ K^D)
    (hZ : (Fintype.card Z : ℝ) ≤ K^D)
    (hu : Dilute μ u.v ε) (hs : Scalar μ K e u.v) (hε : R^2 * ε ≤ 1)
    (hA : Admissible A R) :
    Controlled μ (pencil u A (Fintype.card U)) R (2 * multiplier C D e)
      (exp (-(K^(e/2)))) := by
  have hg : 0 ≤ 2 * multiplier C D e := by unfold multiplier; positivity
  refine ⟨hA.2.nn,hg,fun _ hz => pencil_op hA hz,?_⟩
  refine le_trans ?_ (hop hK hD hR he he' zero_lt_one le_rfl (by rwa [div_one])
    hU hE hZ μ u.v _ hA.2.bound (signal_bdd u) hs)
  apply μ.prob_mono
  intro z h
  by_contra! ht
  apply h
  refine ⟨hg,fun w => ?_⟩
  rw [pencil_apply]
  have hw := pencil_mean hA hu hε hd w
  have hc := ht w
  apply le_of_sq_le_sq _ (mul_nonneg hg (vnorm_nn _))
  rw [mul_pow,mul_pow,vnorm_sq w]
  refine hc.trans ?_
  rw [mul_assoc]
  calc
    _ ≤ multiplier C D e ^ 2 * (3*(w ⬝ᵥ w) + 1^2 * (w ⬝ᵥ w)) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hw _) (sq_nonneg _)
    _ = _ := by ring

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Weighted
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

variable {R G q c : ℝ}

def Bands.weighted (A : X → Matrix Y E ℝ) (f : X → E → ℝ) (g : X → Y → ℝ) : ℝ :=
  B.integral (fun z x y => (s.v x ⬝ᵥ s.v y) * ((A z *ᵥ f x) ⬝ᵥ g y))

lemma Bands.weighted_eq (A : X → Matrix Y E ℝ) (f : X → E → ℝ) (g : X → Y → ℝ) :
    B.weighted A f g = B.form (fun z => A z ⊗ₖ (1 : Mat S))
      (fun x => prodVec (f x) (s.v x)) (fun y => prodVec (g y) (s.v y)) := by
  rw [B.form_integral,weighted]
  apply B.integral_congr
  intro z x y _ _ _
  rw [kron_prodVec,one_mulVec,prod_dot,mul_comm]

lemma Bands.weighted_diff (A D : X → Matrix Y E ℝ) (f : X → E → ℝ) (g : X → Y → ℝ) :
    B.weighted A f g - B.weighted D f g = B.weighted (fun z => A z - D z) f g := by
  simp only [weighted,sub_mulVec,sub_dotProduct,mul_sub,B.integral_sub]

omit [DecidableEq S] in
lemma joint_rms (s : Signal μ S) (f : X → E → ℝ) :
    rms μ (fun x => prodVec (f x) (s.v x)) = rms μ f := by
  unfold rms
  exact congrArg Real.sqrt (μ.E_congr fun x hx => by rw [vnorm_prod,signal_norm s hx,mul_one])

lemma Bands.weighted_bound {A : X → Matrix Y E ℝ} (hG : 0 ≤ G)
    (hA : ∀ z, 0 < μ z → Op (A z) G) (f : X → E → ℝ) (g : X → Y → ℝ) :
    |B.weighted A f g| ≤ G * rms μ f * rms μ g := by
  rw [B.weighted_eq, ← joint_rms s f, ← joint_rms s g]
  apply B.form_bound hG
  exact fun z hz => by simpa only [mul_one] using (hA z hz).kron (Op.one S)

omit [DecidableEq S] [DecidableEq V] in
lemma Tracks.nn {g : X → Y → ℝ} (hg : Tracks t s g c) : 0 ≤ c := by
  obtain ⟨_,ha,_⟩ := hg
  exact ha.nn

lemma Bands.weighted_rare {A : X → Matrix Y E ℝ} {N : X → Prop} (hR : 0 ≤ R)
    (hA : ∀ z, 0 < μ z → Op (A z) R)
    (hN : ∀ z, 0 < μ z → ¬ N z → A z = 0) (hp : μ.prob N ≤ q)
    (f : X → E → ℝ) {g : X → Y → ℝ} (hg : Tracks t s g c) :
    |B.weighted A f g| ≤ R * rms μ f * (c * √q) := by
  rw [B.weighted_eq, ← joint_rms s f]
  refine (B.form_rare (N := N) hR ?_ ?_ _ hg).trans ?_
  · exact fun z hz => by simpa only [mul_one] using (hA z hz).kron (Op.one S)
  · exact fun z hz hn => by rw [hN z hz hn]; simp
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hp) hg.nn)
    (mul_nonneg hR (rms_nn _ _))

lemma Bands.weighted_cut {A : X → Matrix Y E ℝ} (ha : Controlled μ A R G q)
    (f : X → E → ℝ) {g : X → Y → ℝ} (hg : Tracks t s g c) :
    |B.weighted A f g - B.weighted (cut G A) f g| ≤ R * rms μ f * (c * √q) := by
  rw [B.weighted_diff]
  exact B.weighted_rare ha.nonneg (fun _ hz => ha.rest hz)
    (fun _ _ hn => cut_eq (not_not.mp hn)) ha.tail f hg

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Pairing
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def readout (v : U → ℝ) (d : ℝ) (w : U × Z → ℝ) (i : Z) :=
  ∑ j, √d * v j * w (j,i)

lemma incoming_eq (u : Signal μ U) (d : ℝ) (w : X → U × Z → ℝ) (g : X → Z → ℝ)
    (z x y : X) :
    incoming u d w g z x y = readout (u.v z) d (w x) ⬝ᵥ g y := by
  simp only [incoming,readout,dotProduct,Finset.sum_mul]
  exact sum_comm

omit [Fintype Z] in
lemma readout_eq (u : Signal μ U) (A : Matrix (U × Z) E ℝ) (d : ℝ) (z : X) (w : E → ℝ) :
    readout (u.v z) d (A *ᵥ w) = pencil u A d z *ᵥ w := by
  rw [pencil_apply,← column_apply]
  ext i
  simp only [readout,mulVec,columnTest,of_apply,dotProduct]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype Y] in
lemma readout_lift (u : Signal μ U) (D : Matrix Y (P × Z) ℝ) (d : ℝ)
    (z x : X) (a : X → P → ℝ) (w : X → U × Z → ℝ) :
    readout (u.v z) d (liftField D (fun t i => a t i.2.1 * w t (i.1,i.2.2)) x) =
      D *ᵥ prodVec (a x) (readout (u.v z) d (w x)) := by
  ext i
  simp only [readout,liftField,mulVec,dotProduct,prodVec,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def timesTest (D : Matrix Y (P × Z) ℝ) (F : X → Matrix Z E ℝ) (z : X) : Matrix Y (P × E) ℝ :=
  D * ((1 : Mat P) ⊗ₖ F z)

omit [Fintype X] [Fintype Y] in
lemma timesTest_apply (D : Matrix Y (P × Z) ℝ) (F : X → Matrix Z E ℝ) (z : X)
    (a : P → ℝ) (w : E → ℝ) :
    timesTest D F z *ᵥ prodVec a w = D *ᵥ prodVec a (F z *ᵥ w) := by
  rw [timesTest,← mulVec_mulVec,kron_prodVec,one_mulVec]

omit [Fintype X] in
lemma timesTest_op {D : Matrix Y (P × Z) ℝ} {F : X → Matrix Z E ℝ} {z : X} {L R : ℝ}
    (hD : Op D L) (hf : Op (F z) R) : Op (timesTest D F z) (L*R) := by
  simpa only [timesTest,one_mul] using hD.comp ((Op.one P).kron hf)

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

lemma Bands.compressed_pairing (u : Signal μ U) (A : Matrix (U × Z) E ℝ)
    (w : X → E → ℝ) (g : X → Z → ℝ) :
    μ.E (fun x => (A *ᵥ w x) ⬝ᵥ TangentQuantum.action (B.operator u) g x) =
      1000 * B.weighted (pencil u A d) w g := by
  rw [B.action_integral]
  simp only [incoming_eq,readout_eq,weighted]

lemma Bands.product_pairing (u : Signal μ U) (A : Matrix (U × Z) E ℝ)
    (w : X → E → ℝ) (D : Matrix Y (P × Z) ℝ) (a : X → P → ℝ) (g : X → Y → ℝ) :
    μ.E (fun x => liftField D (fun t i => a t i.2.1 * (A *ᵥ w t) (i.1,i.2.2)) x ⬝ᵥ
      TangentQuantum.action (B.operator u) g x) =
      1000 * B.weighted (timesTest D (pencil u A d)) (fun x => prodVec (a x) (w x)) g := by
  rw [B.action_integral]
  simp only [incoming_eq,readout_lift,readout_eq,weighted,timesTest_apply]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Relative
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

lemma rms_reconstruct (C : Mat Y) (f : X → Y → ℝ) {D ε : ℝ} (hD : 0 ≤ D) (he : 0 ≤ ε)
    (hap : rms μ (fun x => f x - C *ᵥ f x) ≤ ε)
    (hpair : |μ.E (fun x => (C *ᵥ f x) ⬝ᵥ f x)| ≤ D * rms μ f) :
    rms μ f ≤ D + ε := by
  rcases (rms_nn μ f).eq_or_lt with hz | hp
  · exact hz.symm.le.trans (add_nonneg hD he)
  apply le_of_mul_le_mul_right _ hp
  have hh := (rms_cs μ (fun x => f x - C *ᵥ f x) f).trans
    (mul_le_mul_of_nonneg_right hap hp.le)
  simp only [sub_dotProduct,Law.E_sub,← rms_dot] at hh
  linarith only [(le_abs_self _).trans hh,(le_abs_self _).trans hpair]

variable {R G q c ε : ℝ} {A : Matrix (U × Y) E ℝ}

lemma Bands.pair_bound (hA : Controlled μ (pencil u A d) R G q)
    (w : X → E → ℝ) {g : X → Y → ℝ} (hg : Tracks t s g c) :
    |μ.E (fun x => (A *ᵥ w x) ⬝ᵥ TangentQuantum.action (B.operator u) g x)| ≤
      (1000*G*rms μ g + 1000*R*c*√q) * rms μ w := by
  rw [B.compressed_pairing, abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1000)]
  let F := pencil u A d
  have hh := B.weighted_bound hA.gain (fun z _ => cut_op hA.gain F z) w g
  have hr := B.weighted_cut hA w hg
  calc
    _ ≤ 1000 * (|B.weighted F w g - B.weighted (cut G F) w g| +
        |B.weighted (cut G F) w g|) := by
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      convert abs_add_le (B.weighted F w g - B.weighted (cut G F) w g)
        (B.weighted (cut G F) w g) using 2
      rw [sub_add_cancel]
    _ ≤ 1000 * (R * rms μ w * (c * √q) + G * rms μ w * rms μ g) :=
      mul_le_mul_of_nonneg_left (add_le_add hr hh) (by norm_num)
    _ = _ := by ring

lemma Bands.relative_growth {C : Mat (U × Y)} (hC : Controlled μ (pencil u C d) R G q)
    {g : X → Y → ℝ} (hg : Tracks t s g c)
    (he : 0 ≤ ε)
    (hap : rms μ (fun x => TangentQuantum.action (B.operator u) g x -
        C *ᵥ TangentQuantum.action (B.operator u) g x) ≤ ε) :
    rms μ (TangentQuantum.action (B.operator u) g) ≤ 1000*G*rms μ g + 1000*R*c*√q + ε :=
  rms_reconstruct C _ (add_nonneg
      (mul_nonneg (mul_nonneg (by norm_num) hC.gain) (rms_nn _ _))
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC.nonneg) hg.nn) (Real.sqrt_nonneg _)))
    he hap (B.pair_bound hC _ hg)

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.TwoSlots
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

lemma schur_two {A B : Mat X} (ha : A.PosSemidef) (hb : B.PosSemidef) (m : ℕ) :
    Dom (((m+2).choose 2 : ℝ) • (pwr B 2 ⊙ pwr A m)) (pwr (B+A) (m+2)) := by
  let T := fun j : ℕ => ((m+2).choose j : ℝ) • (pwr B j ⊙ pwr A (m+2-j))
  have he : pwr (B+A) (m+2) = ∑ j ∈ range (m+2+1), T j := by
    ext i k
    simp only [pwr_apply,Matrix.add_apply,add_pow,T, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul,hadamard_apply]
    exact sum_congr rfl fun _ _ => by ring
  intro v
  rw [he,quad_sum]
  exact single_le_sum (f := fun j => PowersEntropy.quad (T j) v) (fun j _ =>
    quad_nonneg ((pair_psd (pwr_psd hb j) (pwr_psd ha _)).smul (Nat.cast_nonneg _)) _)
    (show 2 ∈ range (m+2+1) by simp)

lemma copies_dot (p : Signal μ P) (m : ℕ) (x y : X) :
    (p.copies m).v x ⬝ᵥ (p.copies m).v y = (p.v x ⬝ᵥ p.v y)^m := by
  change (tensorVec fun _ : Fin m => p.v x) ⬝ᵥ (tensorVec fun _ : Fin m => p.v y) = _
  simp only [tensorVec_dot,prod_const,card_univ,Fintype.card_fin]

def perp (p : Signal μ P) (x y : X) : P → ℝ :=
  p.v y - (p.v x ⬝ᵥ p.v y) • p.v x

lemma split_gram (p : Signal μ P) {x : X} (hx : 0 < μ x) :
    gram (perp p x) + projector (fun y => p.v x ⬝ᵥ p.v y) = gram p.v := by
  ext i j
  simp only [Matrix.add_apply,gram_apply,projector,vecMulVec_apply,perp,sub_dotProduct,
    dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,p.unit x hx]
  rw [dotProduct_comm (p.v i) (p.v x)]
  ring

def secondSlot (p : Signal μ P) (m : ℕ) (x y : X) : P × P → ℝ :=
  ((p.copies m).v x ⬝ᵥ (p.copies m).v y) • prodVec (perp p x y) (perp p x y)

lemma two_slots (p : Signal μ P) (m : ℕ) {x : X} (hx : 0 < μ x) :
    Dom (((m+2).choose 2 : ℝ) • gram (secondSlot p m x))
      (gram (extra p (p.copies m)).v) := by
  let a := fun y => p.v x ⬝ᵥ p.v y
  have h := schur_two (posSemidef_projector a) (psd_gram (perp p x)) m
  have h₁ : gram (secondSlot p m x) = pwr (gram (perp p x)) 2 ⊙ pwr (projector a) m := by
    ext i j
    simp only [gram_apply,secondSlot,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      prod_dot,copies_dot,hadamard_apply,pwr_apply,projector,vecMulVec_apply,a,mul_pow]
    ring
  have h₂ : gram (extra p (p.copies m)).v = pwr (gram p.v) (m+2) := by
    ext i j
    change prodVec (prodVec (p.v i) (p.v i)) ((p.copies m).v i) ⬝ᵥ
      prodVec (prodVec (p.v j) (p.v j)) ((p.copies m).v j) = _
    rw [prod_dot,prod_dot,copies_dot,pwr_apply,gram_apply,pow_add]
    ring
  rw [h₁,h₂,← split_gram p hx]
  exact h

lemma choose_bound (m : ℕ) : (m:ℝ)^2 ≤ 2*((m+2).choose 2 : ℝ) := by
  have h : m^2 ≤ 2*((m+2).choose 2) := by
    rw [Nat.choose_two_right]
    have he : (m+2) * (m+2-1) = m^2 + 3*m + 2 := by rw [show m+2-1 = m+1 by omega]; ring
    rw [he]
    omega
  exact_mod_cast h

lemma slot_bound (p : Signal μ P) {m : ℕ} (hm : 1 ≤ m) {x : X} (hx : 0 < μ x)
    (v : X → ℝ) : vnorm (∑ y, v y • secondSlot p m x y) ≤
      2/(m : ℝ) * vnorm (∑ y, v y • (extra p (p.copies m)).v y) := by
  let a := ∑ y, v y • secondSlot p m x y
  let b := ∑ y, v y • (extra p (p.copies m)).v y
  have hh := two_slots p m hx v
  rw [quad_smul,quad_gram_vec,quad_gram_vec,← vnorm_sq,← vnorm_sq] at hh
  have hp : 0 < (m : ℝ) := by exact_mod_cast hm
  change vnorm a ≤ 2 / (m:ℝ) * vnorm b
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  apply le_of_sq_le_sq _ (mul_nonneg (by norm_num) (vnorm_nn _))
  rw [mul_pow,mul_pow]
  change ((m+2).choose 2 : ℝ) * vnorm a ^ 2 ≤ vnorm b ^ 2 at hh
  nlinarith only [mul_le_mul_of_nonneg_right (choose_bound m) (sq_nonneg (vnorm a)),hh,
    sq_nonneg (vnorm b)]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Remainder
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {p : Signal μ P} {b : ℝ} {f : X → Y → ℝ} {g : X → Z → ℝ}

lemma center_name (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (hf : Named μ p.v f b) {x : X} (hx : 0 < μ x) (hfx : vnorm (f x) ≤ 1) :
    ∃ A : Matrix Y P ℝ, Op A (2*b) ∧ ∀ y, 0 < μ y → A *ᵥ perp p x y = f y - f x := by
  obtain ⟨A0,ha,h₀⟩ := h0
  obtain ⟨F,hf,hF⟩ := hf
  let c : Unit → ℝ := fun _ => 1
  let C := vecMulVec (f x) c
  have hc : Op C 1 := by
    have hu : vnorm c ≤ 1 := by simp [c,vnorm,dotProduct]
    simpa only [mul_one] using Op.outer hfx hu
  let A := F - C*A0
  have ht (y : X) (hy : 0 < μ y) : A *ᵥ p.v y = f y - f x := by
    rw [show A = F - C*A0 from rfl,sub_mulVec, ← mulVec_mulVec,← h₀ _ hy,← hF _ hy]
    simp [C,c,outer_apply,dotProduct]
  refine ⟨A,?_,fun y hy => ?_⟩
  · rw [two_mul]
    exact hf.sub (hc.on_left ha)
  · rw [perp,mulVec_sub,Matrix.mulVec_smul,ht _ hy,ht _ hx,sub_self,smul_zero,sub_zero]

def centered (W : Matrix (X × U) X ℝ) (f : X → Y → ℝ) (g : X → Z → ℝ)
    (x : X) (a : U) : Y × Z → ℝ :=
  ∑ y, W (x,a) y • prodVec (f y - f x) (g y - g x)

def constantTerm (W : Matrix (X × U) X ℝ) (f : X → Y → ℝ) (g : X → Z → ℝ)
    (x : X) (i : U × Y × Z) : ℝ :=
  action W (fun _ (_ : Unit) => 1) x (i.1,()) * (f x i.2.1 * g x i.2.2)

omit [Fintype U] [Fintype Y] [Fintype Z] in
lemma leibniz_formula (W : Matrix (X × U) X ℝ) (f : X → Y → ℝ) (g : X → Z → ℝ) :
    leibniz W f g =
      fun x => (fun i => centered W f g x i.1 i.2) - constantTerm W f g x := by
  ext x i
  simp only [leibniz,constantTerm,centered,action,Pi.sub_apply,Finset.sum_apply,Pi.smul_apply,
    smul_eq_mul,prodVec,Finset.sum_mul,Finset.mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma constantTerm_bound (W : Matrix (X × U) X ℝ) (hf : Bdd μ f 1) (hg : Bdd μ g 1) :
    rms μ (constantTerm W f g) ≤ rms μ (action W (fun _ (_ : Unit) => 1)) := by
  apply Real.sqrt_le_sqrt
  refine μ.E_mono fun x hx => ?_
  let c := action W (fun _ (_ : Unit) => 1) x
  have h : vnorm (fun i => c (i,())) ^2 = vnorm c ^2 := by
    simp [vnorm_sq,dotProduct,Fintype.sum_prod_type]
  rw [← h]
  change vnorm (prodVec (fun i => c (i,())) (prodVec (f x) (g x))) ^2 ≤ _
  rw [vnorm_prod]
  refine pow_le_pow_left₀ (mul_nonneg (vnorm_nn _) (vnorm_nn _)) (mul_le_of_le_one_right (vnorm_nn _) ?_) _
  simpa only [one_mul] using pair_bdd hf hg x hx

abbrev modelData (p : Signal μ P) (m : ℕ) (d M : ℝ) :=
  Bands (extra p (p.copies m)) (p.copies m) d M

variable {m : ℕ} {d M : ℝ} (B : modelData p m d M)

lemma centered_bound (u : Signal μ U) (hm : 1 ≤ m) (hd : 0 < d)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (hf : Named μ p.v f b) (hg : Named μ p.v g b) {x : X} (hx : 0 < μ x)
    (hfx : vnorm (f x) ≤ 1) (hgx : vnorm (g x) ≤ 1) (a : U) :
    vnorm (centered (B.operator u) f g x a) ≤
    1000 * √d * ((2*b)*(2*b)) * (2/m) * vnorm (B.emit u x a) := by
  let v y := μ y * B.kernel u a x y
  obtain ⟨F,hF,eF⟩ := center_name h0 hf hx hfx
  obtain ⟨G,hG,eG⟩ := center_name h0 hg hx hgx
  have h₁ : centered (B.operator u) f g x a =
      (1000 * √d) • ((F ⊗ₖ G) *ᵥ ∑ y, v y • secondSlot p m x y) := by
    rw [centered, Matrix.mulVec_sum, Finset.smul_sum]
    refine sum_congr rfl fun y _ => ?_
    rcases (μ.nn y).eq_or_lt with hy|hy
    · simp [v,← hy,B.support u x a y hy.symm]
    · rw [Matrix.mulVec_smul,secondSlot, Matrix.mulVec_smul,kron_prodVec,eF _ hy,eG _ hy,
        smul_smul,smul_smul]
      simp only [Bands.operator,v,Matrix.of_apply,mul_assoc]
  have h₂ : ∑ y, v y • (extra p (p.copies m)).v y = B.emit u x a := by
    ext i
    simp only [v,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Bands.emit,Law.E,mul_assoc]
  rw [h₁,vnorm_scale,abs_of_nonneg (by positivity)]
  have he := slot_bound p hm hx v
  rw [h₂] at he
  refine (mul_le_mul_of_nonneg_left ((hF.kron hG).eval he) (by positivity : 0 ≤ 1000 * √d)).trans_eq ?_
  ring

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Prepare
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Budget
variable {K D e σ b T δ C : ℝ} {m n : ℕ} (p : Budget K D e σ b T δ m n)
include p

lemma card_word {P : Type} [Fintype P] (hp : (Fintype.card P : ℝ) ≤ K^D) :
    (Fintype.card (Fin m → P) : ℝ) ≤ K^(D*m) := by
  rw [Fintype.card_fun,Fintype.card_fin, Nat.cast_pow,Real.rpow_mul_natCast p.kp.le]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) hp _

lemma program_copies (a : Signal μ P) (hu : 0 < Fintype.card U)
    (hU : (Fintype.card U : ℝ) ≤ K^D) (hY : (Fintype.card Y : ℝ) ≤ K^D)
    (hP : (Fintype.card P : ℝ) ≤ K^D) (hS : Scalar μ K e (a.copies m).v)
    (hSS : Scalar μ K e ((a.copies m).prod (a.copies m)).v) :
    Program U Y (a.copies m) (a.copies m).v K e (width D e) m :=
  p.internal.program p.internal_threshold hu hU hY (p.card_word hP) _ _ (signal_bdd _)
    hSS (fun B hb => hS B hb)

lemma physical : K^D ≤ K^(2*D) :=
  Real.rpow_le_rpow_of_exponent_le (by linarith only [p.base]) (by linarith only [p.dim])

lemma product_card (hU : (Fintype.card U : ℝ) ≤ K^D) (hY : (Fintype.card Y : ℝ) ≤ K^D) :
    (Fintype.card (U × Y) : ℝ) ≤ K^(2*D) := by
  rw [Fintype.card_prod,Nat.cast_mul,two_mul,Real.rpow_add p.kp]
  exact mul_le_mul hU hY (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hU)

lemma control (hop : Operator C n) {u : Signal μ U}
    (hu : 0 < Fintype.card U) (hU : (Fintype.card U : ℝ) ≤ K^D)
    (hd : Dilute μ u.v (K^(-σ))) (hs : Scalar μ K e u.v)
    (hY : (Fintype.card Y : ℝ) ≤ K^D) (hE : (Fintype.card E : ℝ) ≤ K^(2*D))
    {A : Matrix (U × Y) E ℝ} (hA : Admissible A (testSize K D e m T δ)) :
    Controlled μ (pencil u A (Fintype.card U)) (testSize K D e m T δ) (gain C D e) (exceptional K e) :=
  pencil_tail hop p.base (by linarith only [p.dim]) p.rad_four p.rate p.rate1 p.pencil_size hu
    (hU.trans p.physical) hE (hY.trans p.physical) hd hs p.trace_budget hA

lemma prepare {a : Signal μ P} {u : Signal μ U} {g : X → Y → ℝ}
    (B : modelData a m (Fintype.card U) ((m:ℝ)^(1.55:ℝ)))
    (hp : Program U Y (a.copies m) (a.copies m).v K e (width D e) m)
    (hu : 0 < Fintype.card U)
    {J} (hl : Lift (extra a (a.copies m)) (a.copies m) u J) (hj : Op J (b^2))
    (hg : Tracks (extra a (a.copies m)) (a.copies m) g (b^2)) :
    let f := action (B.operator u) g
    Compressed μ f (testSize K D e m 1 δ * Fintype.card Y / Fintype.card U) (δ/2) ∧
      ∃ C : Mat (U × Y), Admissible C (testSize K D e m T δ) ∧ rms μ (fun x => f x - C *ᵥ f x) ≤ δ/2 := by
  obtain ⟨A,hf,ha,ht⟩ := B.realized hl rfl (Nat.cast_pos.mpr hu) p.Mpos hj hg
  have hc := zero_lt_one.trans_le (p.c₁ p.oneB)
  have hp' := p.tol_pos p.oneB
  have hl' := p.tol_le p.oneB
  have ht' := p.internal.tol_bound p.oneB p.b_le
  have h₁ := p.internal.cost_le hp' hl' ht' (le_refl 220)
  have h₂ := p.internal.sqrt_cost_le hp' hl' ht' (le_refl 220)
  have hcomp := hp.compress hc ha ht hp' hl'
  obtain ⟨A',hA',hb⟩ := hp.approx hc ha ht hp' hl'
  rw [p.tol_eq p.oneB] at hcomp hb
  dsimp only
  rw [hf]
  refine ⟨hcomp.mono ?_ le_rfl,A',hA'.mono (h₂.trans p.rad_internal),hb⟩
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Budget

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Leibniz
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {p : Signal μ P} {u : Signal μ U} {d M b : ℝ} {m : ℕ}
  {f : X → Y → ℝ} {g : X → Z → ℝ}
  (B : modelData p m d M)

lemma section_norm (v : U × Y → ℝ) :
    vnorm v ^2 = ∑ a, vnorm (fun j => v (a,j)) ^2 := by
  simp only [vnorm_sq,dot_sq,Fintype.sum_prod_type]

lemma centered_rms (hm : 1 ≤ m) (hd : 0 < d) (hM : 0 < M)
    {J} (hl : Lift (extra p (p.copies m)) (p.copies m) u J)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (hf : Named μ p.v f b) (hg : Named μ p.v g b)
    (hfx : Bdd μ f 1) (hgx : Bdd μ g 1) :
    rms μ (fun x (i : U × Y × Z) => centered (B.operator u) f g x i.1 i.2) ≤
      8000 * b^2 * (√M / m) := by
  let C := 1000 * √d * ((2*b)*(2*b)) * (2/m)
  let A x : U × Y × Z → ℝ := fun i => centered (B.operator u) f g x i.1 i.2
  have h₁ (x : X) (hx : 0 < μ x) :
      vnorm (A x)^2 ≤ C^2 * ∑ a, vnorm (B.emit u x a)^2 := by
    rw [section_norm,Finset.mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (vnorm_nn _) (centered_bound B u hm hd h0 hf hg hx
      (hfx x hx) (hgx x hx) a) _
  apply le_of_sq_le_sq _ (by positivity)
  rw [rms_sq]
  refine (μ.E_mono h₁).trans ?_
  rw [Law.E_mul_left]
  refine (mul_le_mul_of_nonneg_left (B.emit_energy hd hM hl) (sq_nonneg C)).trans_eq ?_
  unfold C
  simp only [mul_pow,Real.sq_sqrt hd.le,Real.sq_sqrt hM.le,div_pow]
  field_simp
  ring

lemma leibniz_rms (hm : 1 ≤ m) (hd : 0 < d) (hM : 0 < M)
    {J} (hl : Lift (extra p (p.copies m)) (p.copies m) u J)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (hf : Named μ p.v f b) (hg : Named μ p.v g b)
    (hfx : Bdd μ f 1) (hgx : Bdd μ g 1) :
    rms μ (leibniz (B.operator u) f g) ≤ 8000*b^2*(√M/m) +
      rms μ (action (B.operator u) (fun _ (_ : Unit) => 1)) := by
  rw [leibniz_formula]
  exact (rms_sub μ _ _).trans (add_le_add (centered_rms B hm hd hM hl h0 hf hg hfx hgx)
    (constantTerm_bound _ hfx hgx))

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Difference
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {p : Signal μ P} {a : X → V → ℝ} {b L : ℝ}

lemma difference_name (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (ha : Named μ p.v a b) (hu : Bdd μ a 1) :
    ∃ A : X → Matrix V P ℝ, (∀ y, 0 < μ y → Op (A y) (2*b)) ∧
      ∀ y x, 0 < μ x → A y *ᵥ p.v x = a y - a x := by
  obtain ⟨J,hJ,eJ⟩ := h0
  obtain ⟨F,hF,eF⟩ := ha
  let c : Unit → ℝ := fun _ => 1
  have hc : vnorm c ≤ 1 := by simp [vnorm,dotProduct,c]
  refine ⟨fun y => (vecMulVec (a y) c)*J-F,?_,?_⟩
  · intro y hy
    rw [two_mul]
    exact ((show Op _ 1 from by simpa only [one_mul] using Op.outer (hu y hy) hc).on_left hJ).sub hF
  · intro y x hx
    rw [sub_mulVec,← mulVec_mulVec,← eJ x hx,← eF x hx,outer_apply]
    simp [c,dotProduct]

def differenceTest (D : Matrix Y (V × Z) ℝ) (A : Matrix V P ℝ) : Matrix Y (Z × P) ℝ :=
  D * ((A ⊗ₖ (1 : Mat Z)) * push (Equiv.prodComm Z P))

lemma differenceTest_op {D : Matrix Y (V × Z) ℝ} {A : Matrix V P ℝ}
    (hd : Op D L) (ha : Op A b) : Op (differenceTest D A) (L*b) := by
  have hh := ha.kron (Op.one Z)
  rw [mul_one] at hh
  exact hd.comp (hh.on_right (Op.push (Equiv.prodComm Z P).injective))

omit [Fintype Y] in
lemma differenceTest_apply (D : Matrix Y (V × Z) ℝ) (A : Matrix V P ℝ)
    (c : Z → ℝ) (w : P → ℝ) :
    differenceTest D A *ᵥ prodVec c w = D *ᵥ prodVec (A *ᵥ w) c := by
  have he : push (Equiv.prodComm Z P) *ᵥ prodVec c w = prodVec w c := by
    ext i
    rw [push_apply]
    exact mul_comm _ _
  rw [differenceTest,← mulVec_mulVec,← mulVec_mulVec,he,kron_prodVec,one_mulVec]

lemma differenceTest_pair (D : Matrix Y (V × Z) ℝ) (A : Matrix V P ℝ)
    (c : Z → ℝ) (w : P → ℝ) (h : Y → ℝ) :
    prodVec c w ⬝ᵥ ((differenceTest D A)ᵀ *ᵥ h) = (D *ᵥ prodVec (A *ᵥ w) c) ⬝ᵥ h := by
  rw [mv_dot,transpose_transpose,differenceTest_apply]

lemma differenceTest_perp (D : Matrix Y (V × Z) ℝ) {A : Matrix V P ℝ}
    {w : P → ℝ} (hw : A *ᵥ w = 0) (h : Y → ℝ) (z : Z) :
    (fun i => ((differenceTest D A)ᵀ *ᵥ h) (z,i)) ⬝ᵥ w = 0 := by
  have he := differenceTest_pair D A (Pi.single z 1) w h
  rw [hw, show prodVec (0 : V → ℝ) (Pi.single z 1) = 0 by ext; simp [prodVec],
    mulVec_zero,zero_dotProduct] at he
  symm
  rw [← he,dotProduct_comm (fun i => ((differenceTest D A)ᵀ *ᵥ h) (z,i))]
  simp [dotProduct,prodVec,Fintype.sum_prod_type,Pi.single_apply]

omit [Fintype X] in
lemma adjoint_eq (D : Matrix Y (V × Z) ℝ) (a : X → V → ℝ) (h : X → Y → ℝ)
    (y : X) (c : Z → ℝ) :
    c ⬝ᵥ adjointField D a h y = (D *ᵥ prodVec (a y) c) ⬝ᵥ h y := by
  simp only [adjointField,dotProduct,mulVec,prodVec,Fintype.sum_prod_type,
    Finset.sum_mul,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [sum_comm]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Fintype X] in
lemma differencePair (D : Matrix Y (V × Z) ℝ) (a : X → V → ℝ) (h : X → Y → ℝ)
    (x y : X) (c : Z → ℝ) {A : Matrix V P ℝ} {w : P → ℝ} (ha : A *ᵥ w = a y - a x) :
    prodVec c w ⬝ᵥ ((differenceTest D A)ᵀ *ᵥ h y) =
      c ⬝ᵥ adjointField D a h y - (D *ᵥ prodVec (a x) c) ⬝ᵥ h y := by
  rw [differenceTest_pair,ha,adjoint_eq]
  have he : prodVec (a y - a x) c = prodVec (a y) c - prodVec (a x) c := by
    ext i
    simp only [prodVec,Pi.sub_apply,sub_mul]
  rw [he,mulVec_sub,sub_dotProduct]

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Insertion
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {m : ℕ}

def insertMean (m : ℕ) (v : P → ℝ) (a : Z × P → ℝ) : Z × (Fin m → P) → ℝ :=
  (m : ℝ)⁻¹ • ∑ i : Fin m, insertAt i v a

lemma insert_with_extra (i : Fin m) (v w : P → ℝ) (f : Z → ℝ) (a : Z × P → ℝ) :
    (prodVec f (copiesVec (Fin m) v) ⬝ᵥ insertAt i w a) * (v ⬝ᵥ w) =
      (copiesVec (Fin m) v ⬝ᵥ copiesVec (Fin m) w) * (prodVec f v ⬝ᵥ a) := by
  change (pairVec f (copiesVec (Fin m) v) ⬝ᵥ insertAt i w a) * _ = _
  rw [← insertAt_simple i v f,insertAt,insertAt]
  have he (R T : ({j : Fin m // j ≠ i} → P) × (Z × P) → ℝ) :
      (R ∘ separate i) ⬝ᵥ (T ∘ separate i) = R ⬝ᵥ T :=
    (separate i).sum_comp (fun z => R z * T z)
  rw [he,pair_dot_full,copiesVec,copiesVec,copiesVec,copiesVec,productVec_dot,productVec_dot]
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun _ : Fin m => v ⬝ᵥ w) i]
  change _ * (prodVec f v ⬝ᵥ a) * _ = _
  ring

lemma insertMean_dot (hm : 1 ≤ m) (v w : P → ℝ) (f : Z → ℝ) (a : Z × P → ℝ) :
    prodVec (prodVec f (copiesVec (Fin m) v)) v ⬝ᵥ prodVec (insertMean m w a) w =
      (copiesVec (Fin m) v ⬝ᵥ copiesVec (Fin m) w) * (prodVec f v ⬝ᵥ a) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  rw [prod_dot,insertMean,dotProduct_smul,smul_eq_mul,dotProduct_sum,mul_assoc,Finset.sum_mul]
  simp only [insert_with_extra,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    inv_mul_cancel_left₀ hm'.ne']

lemma insertMean_norm (hm : 1 ≤ m) {v : P → ℝ} (hv : v ⬝ᵥ v = 1) {a : Z × P → ℝ}
    (ha : ∀ z, (fun i => a (z,i)) ⬝ᵥ v = 0) :
    vnorm (insertMean m v a) = vnorm a / √(m:ℝ) := by
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hs (i : Fin m) : (∑ j : Fin m, insertAt i v a ⬝ᵥ insertAt j v a) = a ⬝ᵥ a := by
    rw [sum_eq_single i (fun j _ hj => insertAt_orth _ _ hj.symm _ _ _ ha)
      (by simp),insertAt_dot i hv]
  apply (sq_eq_sq₀ (vnorm_nn _) (div_nonneg (vnorm_nn _) (Real.sqrt_nonneg _))).mp
  rw [vnorm_sq,insertMean,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    sum_dotProduct,div_pow,vnorm_sq,Real.sq_sqrt hm'.le]
  simp only [dotProduct_sum,hs,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.DualSlot
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {p : Signal μ P} {m : ℕ} {a : X → V → ℝ} {h : X → Y → ℝ} {b L : ℝ}
  {D : Matrix Y (V × Z) ℝ}

def leftSlots (p : Signal μ P) (m : ℕ) (w : X → E → ℝ) (x : X) :=
  prodVec (prodVec (w x) ((p.copies m).v x)) (p.v x)

def rightSlots (p : Signal μ P) (m : ℕ) (D : Matrix Y (V × Z) ℝ)
    (A : X → Matrix V P ℝ) (h : X → Y → ℝ) (y : X) :=
  prodVec (insertMean m (p.v y) ((differenceTest D (A y))ᵀ *ᵥ h y)) (p.v y)

lemma leftSlots_rms (p : Signal μ P) (m : ℕ) (w : X → E → ℝ) :
    rms μ (leftSlots p m w) = rms μ w := by
  unfold leftSlots
  rw [joint_rms,joint_rms]

lemma rightSlots_rms (hm : 1 ≤ m) (hb : 1 ≤ b)
    (hd : Op D L) (hh : Bdd μ h 1) {A : X → Matrix V P ℝ}
    (hA : ∀ y, 0 < μ y → Op (A y) (2*b))
    (hperp : ∀ y, 0 < μ y → A y *ᵥ p.v y = 0) :
    rms μ (rightSlots p m D A h) ≤ L * (2*b) / √(m : ℝ) := by
  have hl := hd.nn
  unfold rightSlots
  rw [joint_rms]
  refine rms_le (by positivity) ?_
  intro y hy
  rw [insertMean_norm hm (p.unit y hy) (differenceTest_perp D (hperp _ hy) _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  simpa only [mul_one] using (differenceTest_op hd (hA _ hy)).transpose.eval (hh _ hy)

def extendTest (P : Type) [Fintype P] (m : ℕ) (F : X → Matrix Z E ℝ) (z : X) :=
  (F z ⊗ₖ (1 : Mat (Fin m → P))) ⊗ₖ (1 : Mat P)

omit [Fintype X] in
lemma extendTest_op (P : Type) [Fintype P] (m : ℕ) {F : X → Matrix Z E ℝ} {z : X}
    {G : ℝ} (hf : Op (F z) G) : Op (extendTest P m F z) G := by
  simpa only [extendTest,mul_one] using (hf.kron (Op.one (Fin m → P))).kron (Op.one P)

omit [Fintype Z] in
lemma extendTest_apply (p : Signal μ P) (m : ℕ) (F : X → Matrix Z E ℝ)
    (w : X → E → ℝ) (z x : X) :
    extendTest P m F z *ᵥ leftSlots p m w x =
      prodVec (prodVec (F z *ᵥ w x) ((p.copies m).v x)) (p.v x) := by
  rw [extendTest,leftSlots,kron_prodVec,kron_prodVec,one_mulVec,one_mulVec]

lemma slot_pair (hm : 1 ≤ m) (D : Matrix Y (V × Z) ℝ)
    (F : X → Matrix Z E ℝ) (w : X → E → ℝ)
    (h : X → Y → ℝ) {A : X → Matrix V P ℝ}
    {x y : X} (ha : A y *ᵥ p.v x = a y - a x) (z : X) :
    (extendTest P m F z *ᵥ leftSlots p m w x) ⬝ᵥ rightSlots p m D A h y =
      ((p.copies m).v x ⬝ᵥ (p.copies m).v y) *
        ((F z *ᵥ w x) ⬝ᵥ adjointField D a h y -
          (timesTest D F z *ᵥ prodVec (a x) (w x)) ⬝ᵥ h y) := by
  rw [extendTest_apply,rightSlots,timesTest_apply,← differencePair D a h x y _ ha]
  exact insertMean_dot hm _ _ _ _

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Good
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {p : Signal μ P} {m : ℕ} {a : X → V → ℝ} {h : X → Y → ℝ}
  {d M b G L : ℝ} {D : Matrix Y (V × Z) ℝ} (B : modelData p m d M)

def discrepancy (F : X → Matrix Z E ℝ) (w : X → E → ℝ)
    (D : Matrix Y (V × Z) ℝ) (a : X → V → ℝ) (h : X → Y → ℝ) :=
  B.weighted F w (adjointField D a h) -
    B.weighted (timesTest D F) (fun x => prodVec (a x) (w x)) h

lemma discrepancy_eq (hm : 1 ≤ m) (F : X → Matrix Z E ℝ) (w : X → E → ℝ)
    (D : Matrix Y (V × Z) ℝ) (h : X → Y → ℝ) {A : X → Matrix V P ℝ}
    (ha : ∀ y x, 0 < μ x → A y *ᵥ p.v x = a y - a x) :
    discrepancy B F w D a h =
      B.form (extendTest P m F) (leftSlots p m w) (rightSlots p m D A h) := by
  rw [discrepancy,Bands.weighted,Bands.weighted,← B.integral_sub,B.form_integral]
  apply B.integral_congr
  intro z x y _ hx _
  rw [slot_pair hm D F w h (ha _ _ hx) z,mul_sub]

lemma good_discrepancy (hm : 1 ≤ m) (hb : 1 ≤ b) (hG : 0 ≤ G)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (ha : Named μ p.v a b) (hu : Bdd μ a 1) (hh : Bdd μ h 1)
    (hd : Op D L) {F : X → Matrix Z E ℝ} (hf : ∀ z, Op (F z) G) (w : X → E → ℝ) :
    |discrepancy B F w D a h| ≤ G * rms μ w * (L * (2*b) / √(m:ℝ)) := by
  obtain ⟨A,hA,he⟩ := difference_name h0 ha hu
  rw [discrepancy_eq B hm F w D h he]
  refine (B.form_bound hG (fun z _ => extendTest_op P m (hf z)) _ _).trans ?_
  rw [leftSlots_rms]
  exact mul_le_mul_of_nonneg_left (rightSlots_rms hm hb hd hh hA
    fun y hy => (he y y hy).trans (sub_self _)) (mul_nonneg hG (rms_nn _ _))

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Dual
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {p : Signal μ P} {m : ℕ} {a : X → V → ℝ} {h : X → Y → ℝ}
  {d M b G L R q : ℝ} {D : Matrix Y (V × Z) ℝ} {F : X → Matrix Z E ℝ}
  (B : modelData p m d M)

lemma rms_prefix (hu : Bdd μ a 1) (w : X → E → ℝ) :
    rms μ (fun x => prodVec (a x) (w x)) ≤ rms μ w := by
  apply Real.sqrt_le_sqrt
  apply μ.E_mono
  intro x hx
  refine pow_le_pow_left₀ (vnorm_nn _) ?_ _
  rw [vnorm_prod]
  exact mul_le_of_le_one_left (vnorm_nn _) (hu _ hx)

lemma rare_second (hu : Bdd μ a 1) (hh : Tracks (extra p (p.copies m)) (p.copies m) h (b^2))
    (hd : Op D L) (hf : Controlled μ F R G q) (w : X → E → ℝ) :
    |B.weighted (timesTest D F) (fun x => prodVec (a x) (w x)) h -
      B.weighted (timesTest D (cut G F)) (fun x => prodVec (a x) (w x)) h| ≤
      L*R*rms μ w*(b^2*√q) := by
  rw [B.weighted_diff]
  have hr := mul_nonneg hd.nn hf.nonneg
  refine (B.weighted_rare hr ?_ ?_ hf.tail _ hh).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (rms_prefix hu w) hr) (by positivity))
  · intro z hz
    by_cases hz' : Op (F z) G
    · simp only [timesTest,cut,hz',ite_true,sub_self]
      exact (Op.zero _ _).mono hr
    · simpa only [timesTest,cut,hz',ite_false,Matrix.kronecker_zero,Matrix.mul_zero,sub_zero]
        using timesTest_op hd (hf.large z hz)
  · intro z _ hz
    simp only [timesTest,cut,not_not.mp hz,ite_true,sub_self]

lemma discrepancy_bound (hm : 1 ≤ m) (hb : 1 ≤ b)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (ha : Named μ p.v a b) (hu : Bdd μ a 1)
    (hh : Named μ p.v h b) (hv : Bdd μ h 1)
    (hd : Op D L) (hf : Controlled μ F R G q) (w : X → E → ℝ) :
    |discrepancy B F w D a h| ≤
      (2*G*b/√(m:ℝ) + R*b^2*(1+√(Fintype.card Y : ℝ))*√q)*L*rms μ w := by
  have h₁ := B.weighted_cut hf w (adjoint_track ha hh (p.copies m) hd)
  have h₂ := rare_second B hu (named_track hh h0 (p.copies m)) hd hf w
  have h₃ := good_discrepancy B hm hb hf.gain h0 ha hu hv hd (cut_op hf.gain F) w
  rw [discrepancy] at h₃ ⊢
  rw [abs_sub_comm] at h₂
  refine le_trans (abs_sub_le _ (B.weighted (cut G F) w (adjointField D a h)) _)
    (le_trans (add_le_add h₁ ((abs_sub_le _ _ _).trans (add_le_add h₃ h₂))) ?_)
  exact le_of_eq (by ring)

lemma dual_estimate (hm : 1 ≤ m) (hb : 1 ≤ b)
    (h0 : Named μ p.v (fun _ (_ : Unit) => 1) b)
    (ha : Named μ p.v a b) (hu : Bdd μ a 1)
    (hh : Named μ p.v h b) (hv : Bdd μ h 1)
    (hd : Op D L) {u : Signal μ U} {A : Matrix (U × Z) E ℝ}
    (hf : Controlled μ (pencil u A d) R G q) (w : X → E → ℝ) :
    |dualGap μ (B.operator u) D a h (fun x => A *ᵥ w x)| ≤
      (2000*G*b/√(m:ℝ) + 1000*R*b^2*(1+√(Fintype.card Y : ℝ))*√q)*L*rms μ w := by
  rw [dualGap,B.compressed_pairing,B.product_pairing,← mul_sub,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ) < 1000)]
  refine (mul_le_mul_of_nonneg_left (discrepancy_bound B hm hb h0 ha hu hh hv hd hf w)
    (by norm_num : (0:ℝ) ≤ 1000)).trans_eq ?_
  ring

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Self
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable [DecidableEq V] [DecidableEq S] {t : Signal μ V} {s : Signal μ S}
  {u : Signal μ U} {J : Matrix (U × S) V ℝ} {d M b : ℝ} (B : Bands t s d M)

lemma Bands.pair_one (u : Signal μ U) (a : U) (i : V) (j : S) :
    μ.E (fun x => μ.E fun y => B.bridge u i (a,j) * wave t i y * wave s j x *
      ((s.v x ⬝ᵥ s.v y) * u.v y a)) =
      if B.keep i j then edge t s u i j a ^ 2 else 0 := by
  rw [Law.E_comm]
  have hx (y : X) : μ.E (fun x => B.bridge u i (a,j) * wave t i y * wave s j x *
      ((s.v x ⬝ᵥ s.v y) * u.v y a)) =
      (B.bridge u i (a,j) * √(mass s j)) * (wave t i y * (u.v y a * coord s j y)) := by
    calc
      _ = (B.bridge u i (a,j) * wave t i y * u.v y a) *
          coef s (fun x => s.v x ⬝ᵥ s.v y) j := by
        rw [coef,← Law.E_mul_left]
        exact μ.E_congr fun _ _ => by ring
      _ = _ := by rw [coef_dot,coord,dotProduct_comm (axis s j)]; ring
  simp only [hx,Law.E_mul_left]
  change B.bridge u i (a,j) * √(mass s j) * edge t s u i j a = _
  rw [B.bridge_entry]
  split
  next h =>
    obtain ⟨r,_,hr⟩ := h
    have hp : 0 < √(mass s j) := Real.sqrt_pos.mpr (B.rpos hr)
    field_simp
  · ring

lemma Bands.pair_total (u : Signal μ U) :
    μ.E (fun x => ∑ a, μ.E fun y => B.kernel u a x y * ((s.v x ⬝ᵥ s.v y) * u.v y a)) =
    B.test u := by
  simp only [Bands.kernel, Finset.sum_mul, E_finset]
  rw [Bands.test,← B.sum_keep (coupling t s u),sum_comm]
  exact sum_congr rfl fun i _ => by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [B.pair_one, coupling]
    by_cases hf : B.keep i j <;> simp [hf]

lemma Bands.self_test (u : Signal μ U) (hd : d = Fintype.card U) (hu : 0 < d)
    (hh : 0.0001 ≤ B.test u) :
    0.06 ≤ (μ.E fun x => ∑ i, TangentQuantum.action (B.operator u) u.v x (i,i)) /
      √(Fintype.card U : ℝ) := by
  simp only [Bands.action,← Finset.mul_sum, Law.E_mul_left, B.pair_total,← hd]
  rw [mul_comm 1000, mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  linarith

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Assemble
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

lemma Compressed.zero {r δ : ℝ} {f : X → Y → ℝ} (h : Compressed μ f r δ)
    (hr : r < 1) : rms μ f ≤ δ := by
  obtain ⟨I,i,A,hc,_,ht⟩ := h
  have hcard : Fintype.card I = 0 := by
    have hh := hc.trans_lt hr
    exact Nat.lt_one_iff.mp (by exact_mod_cast hh)
  let : IsEmpty I := Fintype.card_eq_zero_iff.mp hcard
  have hz (v : I → ℝ) : A *ᵥ v = 0 := by ext; simp [mulVec,dotProduct]
  simpa only [hz,sub_zero] using ht

namespace Budget
variable {K D e σ b T δ C : ℝ} {m n : ℕ} (p : Budget K D e σ b T δ m n)
include p

lemma produce (hC : 1 ≤ C) (hop : Operator C n) (u : Signal μ U) (a : Signal μ P)
    (h : Data u a K D e σ b m) :
    ∃ W : Matrix (X × U) X ℝ, Estimates u a W K D e b m T δ (2*C) (level n) := by
  obtain ⟨h₀,hU,hP,hDil,hname,hconst,hs,hs₁,hs₂,q,hq,hscore⟩ := h
  have hd : (0:ℝ) < Fintype.card U := (Real.rpow_pos_of_pos p.kp e).trans_le h₀
  have hu := Nat.cast_pos.mp hd
  obtain ⟨J,hj,he⟩ := named_track hname hconst (a.copies m)
  have hl : Lift (extra a (a.copies m)) (a.copies m) u J := fun x hx => (he x hx).symm
  obtain ⟨B,hB⟩ := hl.select hu p.oneB hj p.copiesLarge p.nameSize
    (by linarith only [hscore,hl.large,conditional u a m q hq])
  have prep {Y : Type} [Fintype Y] {g : X → Y → ℝ}
      (hy : (Fintype.card Y : ℝ) ≤ K^D) (hg : Named μ a.v g b) :=
    p.prepare B (p.program_copies a hu hU hy hP hs₁ hs₂) hu hl hj
      (named_track hg hconst (a.copies m))
  have hzero : rms μ (action (B.operator u) (fun _ (_ : Unit) => 1)) ≤ δ := by
    have hUnit : (Fintype.card Unit : ℝ) ≤ K^D := by
      rw [Fintype.card_unit,Nat.cast_one]
      exact Real.one_le_rpow (by linarith only [p.base]) p.dp.le
    apply le_trans _ (half_le_self p.pos.le)
    refine (prep hUnit hconst).1.zero ?_
    rw [Fintype.card_unit,Nat.cast_one,mul_one,div_lt_one hd]
    exact p.rad_internal.trans_lt (p.rank_lt.trans_le h₀)
  refine ⟨B.operator u, B.support u, B.self_test u rfl hd hB,?_,hzero,?_,?_,?_,?_⟩
  · intro Y _ g
    rw [raw,← p.Msqrt]
    exact B.raw_bound hd p.Mpos hl hj g
  · intro Y _ g hy _ hg
    obtain ⟨A,hA,hap⟩ := (prep hy hg).2
    have hf := p.control hop hu hU hDil hs hy (p.product_card hU hy) hA
    exact (B.relative_growth hf (named_track hg hconst (a.copies m))
      (half_pos p.pos).le hap).trans (p.relative_price hC (rms_nn _ _))
  · intro Y _ g hy _ hg
    exact (prep hy hg).1.mono (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (p.rad_rank (le_trans (by decide) (level_large n)))
        (Nat.cast_nonneg _)) hd.le) (half_le_self p.pos.le)
  · intro Y Z _ _ y z hfy hy hfz hz
    exact (leibniz_rms B p.copies hd p.Mpos hl hconst hy hz hfy hfz).trans
      ((add_le_add le_rfl hzero).trans (p.product_price hC))
  · intro V Y Z E _ _ _ _ f g A w H l _ hY hZ hE hfu hf hgu hg hA hH
    have hc := p.control hop hu hU hDil hs hZ hE (hA.mono p.rad_norm)
    exact (dual_estimate B p.copies p.oneB hconst hf hfu hg hgu hH hc w).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (p.dual_price hC hY)
        hH.nn) (rms_nn _ _))

end Budget

end LogRank.TangentQuantum
end

-- LogRank.TangentQuantum.Rotations
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

theorem rotations {L : ℕ} (hl : 256 ≤ L) : Rotations L := by
  intro X U V Y E S _ _ _ _ _ _ μ s v B A K D e T δ m hk hd he he' ht hδ hδ' hm hs
    hu hU hY hS hb ha hv h₁ h₂ r
  let p : Setting K D e m T δ := ⟨hk,hd,he,he',hm,ht,hδ,hδ'⟩
  let f x := prodVec (v x) (s.v x)
  let M := after A (attach B S)
  have hf : Bdd μ f 1 := by
    simpa only [one_mul,f] using pair_bdd hv (signal_bdd s)
  have hp := p.program ((pow_le_pow_right₀ p.one hl).trans hs) hu hU hY hS s f hf h₁ h₂
  have hh : Op M T := by
    simpa only [M,mul_one] using after_op ha (attach_op S hb.1)
  have hh' : Op M (T*T) := hh.mono (le_mul_of_one_le_right p.tp.le ht)
  have hh'' := after_bound ha (attach_bound S hb.2)
  let τ := δ / (T*T)
  have ht' := p.tp
  have htau : 0 < τ := by unfold τ; positivity
  have htau' : τ ≤ 1 := div_le_one_of_le₀
    (hδ'.trans (one_le_mul_of_one_le_of_one_le ht ht)) (by positivity)
  have hτ : -log τ ≤ size K D e m T δ ^ 40 := by
    unfold τ
    rw [Real.log_div hδ.ne' (by positivity),Real.log_mul ht'.ne' ht'.ne',
      neg_sub,sub_eq_add_neg,add_comm]
    exact ((p.δBound.add (p.TBound.add p.TBound)).inc (by decide : 3 ≤ 40)).le
  have hcost := p.sqrt_cost_le htau htau' hτ (show 220 ≤ L by omega)
  obtain ⟨C,hc,hb'⟩ := hp.approx (mul_pos ht' ht') hh' hh'' htau htau'
  have hr : r = observe M s f := rotation_observe s v B A
  refine ⟨C,hc.mono hcost,?_,?_⟩
  · rw [hr]
    exact hp.bdd hh
  · rw [hr]
    unfold τ at hb'
    rwa [mul_div_cancel₀ _ (by positivity : T*T ≠ 0)] at hb'

end LogRank.TangentQuantum
end

-- LogRank.ScaleSigns.Scalar
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

lemma mixed_pow (x y : ℝ) {i n : ℕ} (hi : i ≤ n) (hn : Even n) :
    x^i * y^(n-i) ≤ x^n + y^n := by
  apply (le_abs_self _).trans
  rw [abs_mul,abs_pow,abs_pow]
  rcases le_total |x| |y| with h|h
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h i)
      (pow_nonneg (abs_nonneg _) _)).trans
    rw [← pow_add,Nat.add_sub_of_le hi,hn.pow_abs]
    exact le_add_of_nonneg_left (hn.pow_nonneg x)
  · apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) h (n-i))
      (pow_nonneg (abs_nonneg _) _)).trans
    rw [← pow_add,Nat.add_sub_of_le hi,hn.pow_abs]
    exact le_add_of_nonneg_right (hn.pow_nonneg y)

lemma geometric_bound (x y : ℝ) (hn : Even n) :
    ∑ i ∈ range (n+1), x^i * y^((n+1)-1-i) ≤ (n+1:ℝ) * (x^n + y^n) := by
  have h := sum_le_sum (s := range (n+1)) fun i hi =>
    mixed_pow x y (Nat.le_of_lt_succ (mem_range.mp hi)) hn
  simpa only [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ,Nat.add_sub_cancel] using h

theorem odd_test {x y u w : ℝ} (hn : Even n) (hr : r^2 = 1)
    (h : (x-y)*u = 2*r*w) :
    r * (w * ((x^(n+1)-y^(n+1))*u)) ≤
      2*(n+1:ℝ) * (w*(x^n*w) + w*(w*y^n)) := by
  rw [← geom_sum₂_mul, mul_assoc _ (x-y),h]
  have hh := mul_le_mul_of_nonneg_left (geometric_bound x y hn) (sq_nonneg w)
  have he : ∀ s : ℝ, r*(w*(s*(2*r*w))) = 2*(w^2*s) := by
    intro s
    calc
      _ = r^2 * (2*(w^2*s)) := by ring
      _ = _ := by rw [hr,one_mul]
  rw [he]
  linarith only [hh]

end LogRank.ScaleSigns
end

-- LogRank.ScaleSigns.Spectral
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

variable [DecidableEq I] (e f : Frame I) (x y : I → ℝ)

def rot (A : Mat I) := e.Uᵀ * A * f.U

lemma rot_ip (A B : Mat I) : ip (rot e f A) (rot e f B) = ip A B := by
  rw [rot,rot,ScaleNuclear.right_adjoint,Matrix.mul_assoc _ f.U,f.right,Matrix.mul_one,
    ip_adjoint,transpose_transpose,← Matrix.mul_assoc,e.right,Matrix.one_mul]

lemma op_pow (m : ℕ) : (e.op x)^m = e.op fun i => (x i)^m := by
  induction m with
  | zero => simp only [pow_zero,e.op_one]
  | succ m ih => simp only [pow_succ,ih,e.op_mul]

lemma rot_left (A : Mat I) (i j : I) :
    rot e f (e.op x * A) i j = x i * rot e f A i j := by
  rw [rot,← Matrix.mul_assoc,e.act_op,Matrix.mul_assoc (diagonal x),
    Matrix.mul_assoc (diagonal x),diagonal_mul]
  rfl

lemma rot_right (A : Mat I) (i j : I) :
    rot e f (A * f.op y) i j = rot e f A i j * y j := by
  rw [rot,← Matrix.mul_assoc,Matrix.mul_assoc _ (f.op y),f.op_act,
    ← Matrix.mul_assoc,mul_diagonal]
  rfl

lemma rot_diff (i j : I) :
    rot e f (e.op x - f.op y) i j = (x i - y j) * rot e f 1 i j := by
  have hl := rot_left e f x 1 i j
  have hr := rot_right e f y 1 i j
  rw [Matrix.mul_one] at hl
  rw [Matrix.one_mul] at hr
  have h : rot e f (e.op x - f.op y) = rot e f (e.op x) - rot e f (f.op y) := by
    rw [rot,Matrix.mul_sub,Matrix.sub_mul]
    rfl
  rw [h,Matrix.sub_apply,hl,hr,sub_mul,mul_comm (y j)]

lemma frame_test (hn : Even n) (hr : r^2 = 1)
    (h : e.op x - f.op y = (2*r) • H) :
    r * ip H ((e.op x)^(n+1) - (f.op y)^(n+1)) ≤
      2*(n+1:ℝ) * (ip H ((e.op x)^n * H) + ip H (H * (f.op y)^n)) := by
  simp only [op_pow,← rot_ip e f H,ip_sum,rot_diff,rot_left,rot_right,
    ← Finset.sum_add_distrib,Finset.mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => odd_test hn hr ?_
  rw [← rot_diff,h,rot,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul]
  rfl

lemma diag (h : Aᵀ = A) : ∃ (g : Frame I) (z : I → ℝ), g.op z = A := by
  have ha : A.IsHermitian := by
    rw [IsHermitian,conjTranspose_eq_transpose_of_trivial,h]
  exact ⟨_,_,spectral ha⟩

theorem exchange (hn : Even n) (hr : r^2 = 1)
    (ha : Aᵀ = A) (hb : Bᵀ = B) (hh : Hᵀ = H) (h : A - B = (2*r) • H) :
    r * ((H * A^(n+1)).trace - (H * B^(n+1)).trace) ≤
      2*(n+1:ℝ) * ((H^2 * A^n).trace + (H^2 * B^n).trace) := by
  obtain ⟨g,z,rfl⟩ := diag ha
  obtain ⟨k,t,rfl⟩ := diag hb
  have hh' := frame_test g k z t hn hr h
  rw [ip,ip,ip,hh,Matrix.mul_sub,trace_sub,← Matrix.mul_assoc,
    trace_mul_cycle,← Matrix.mul_assoc H H] at hh'
  rwa [sq]

end LogRank.ScaleSigns
end

-- LogRank.ScaleSigns.Flip
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

abbrev signs (S : Type) [Fintype S] := Law.uniform (S → Bool)

def turn (s : S) (b : S → Bool) : S → Bool :=
  fun t => if t = s then !(b t) else b t

omit [Fintype S] in
lemma turn_invol (s : S) : Function.Involutive (turn s) := by
  intro b
  funext t
  by_cases h : t = s <;> simp [turn,h]

lemma E_turn (s : S) (g : (S → Bool) → ℝ) :
    (signs S).E (fun b => g (turn s b)) = (signs S).E g := by
  simp only [signs,Law.uniform_E]
  exact congrArg (· / (Fintype.card (S → Bool) : ℝ)) (Equiv.sum_comp (turn_invol s).toPerm g)

def coin (s : S) (b : S → Bool) : ℝ := if b s then 1 else -1

omit [Fintype S] in
lemma coin_sq (s : S) (b : S → Bool) : coin s b ^ 2 = 1 := by
  cases h : b s <;> simp [coin,h]

omit [Fintype S] in
lemma coin_turn (s : S) (b : S → Bool) : coin s (turn s b) = -coin s b := by
  cases h : b s <;> simp [turn,coin,h]

lemma E_diff (s : S) (g : (S → Bool) → ℝ) :
    (signs S).E (fun b => coin s b * (g b - g (turn s b))) =
      2 * (signs S).E (fun b => coin s b * g b) := by
  have h := E_turn s (fun b => coin s b * g b)
  simp only [coin_turn,neg_mul] at h
  simp only [mul_sub,Law.E_sub]
  have he : (signs S).E (fun b => coin s b * g (turn s b)) =
      - (signs S).E (fun b => coin s b * g b) := by
    conv_rhs => rw [← h]
    simp [Law.E]
  rw [he]
  ring

def series {V : Type} [AddCommGroup V] [Module ℝ V] (F : S → V) (b : S → Bool) :=
  ∑ s, coin s b • F s

lemma series_diff {V : Type} [AddCommGroup V] [Module ℝ V] (F : S → V) (b : S → Bool) (s : S) :
    series F b - series F (turn s b) = (2*coin s b) • F s := by
  rw [series,series,← sum_sub_distrib,sum_eq_single s]
  · rw [coin_turn,← sub_smul,sub_neg_eq_add,two_mul]
  · intro t _ ht
    simp [coin,turn,ht]
  · simp

lemma E_coord (a : S → ℝ) (s : S) :
    (signs S).E (fun b => coin s b * series a b) = a s := by
  have h := E_diff s (series a)
  have hf : ∀ b, coin s b * (series a b - series a (turn s b)) = 2 * a s := by
    intro b
    rw [series_diff,smul_eq_mul]
    calc
      _ = 2 * coin s b ^ 2 * a s := by ring
      _ = _ := by rw [coin_sq,mul_one]
  simp only [hf,Law.E_const] at h
  linarith

theorem E_square (a : S → ℝ) :
    (signs S).E (fun b => (∑ s, coin s b * a s) ^ 2) = ∑ s, a s ^ 2 := by
  have h : ∀ b, (∑ s, coin s b * a s)^2 = ∑ s, coin s b * series a b * a s := by
    intro b
    rw [sq,Finset.sum_mul]
    exact sum_congr rfl fun s _ => by simp only [series,smul_eq_mul]; ring
  simp only [h]
  rw [Law.E_sum _ (fun s b => coin s b * series a b * a s)]
  simp only [Law.E_mul_right,E_coord,sq]

end LogRank.ScaleSigns
end

-- LogRank.ScaleSigns.Moment
noncomputable section
namespace LogRank.ScaleSigns
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {S I J : Type} [Fintype S] [Fintype I] [Fintype J]
  {A B H : Mat I} {r c D : ℝ} {n p : ℕ}

variable [DecidableEq I] {F : S → Mat I}

omit [DecidableEq I] [Fintype I] in
lemma series_symm (hf : ∀ s, (F s)ᵀ = F s) (b : S → Bool) : (series F b)ᵀ = series F b := by
  simp only [series,Matrix.transpose_sum,transpose_smul,hf]

lemma even_psd (ha : Aᵀ = A) (hn : Even n) : (A^n).PosSemidef := by
  obtain ⟨e,x,rfl⟩ := diag ha
  rw [op_pow]
  exact e.op_psd fun i => hn.pow_nonneg _

lemma expect_exchange (hf : ∀ s, (F s)ᵀ = F s) (hn : Even n) (s : S) :
    (signs S).E (fun b => coin s b * (F s * (series F b)^(n+1)).trace) ≤
      2*(n+1:ℝ) * (signs S).E (fun b => ((F s)^2 * (series F b)^n).trace) := by
  let g b := (F s * (series F b)^(n+1)).trace
  let t b := ((F s)^2 * (series F b)^n).trace
  have hh : (signs S).E (fun b => coin s b * (g b - g (turn s b))) ≤
      (signs S).E (fun b => 2*(n+1:ℝ)*(t b + t (turn s b))) :=
    (signs S).E_mono fun b _ => exchange hn (coin_sq s b) (series_symm hf _)
      (series_symm hf _) (hf s) (series_diff F b s)
  rw [E_diff,Law.E_mul_left,Law.E_add,E_turn s t] at hh
  change (signs S).E (fun b => coin s b * g b) ≤ 2*(n+1:ℝ) * (signs S).E t
  linarith only [hh]

def moment (F : S → Mat I) (m : ℕ) := (signs S).E fun b => ((series F b)^(2*m)).trace

lemma moment_nonneg (hf : ∀ s, (F s)ᵀ = F s) (m : ℕ) : 0 ≤ moment F m :=
  (signs S).E_nonneg fun b => (even_psd (series_symm hf b) (even_two_mul _)).trace_nonneg

lemma trace_step (F : S → Mat I) (m : ℕ) (b : S → Bool) :
    ((series F b)^(2*(m+1))).trace =
      ∑ s, coin s b * (F s * (series F b)^(2*m+1)).trace := by
  rw [show 2*(m+1) = 2*m+1+1 by omega,pow_succ']
  conv_lhs => arg 1; lhs; rw [series]
  simp only [Finset.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul]

theorem moment_step (hf : ∀ s, (F s)ᵀ = F s)
    (hd : Dom (∑ s, (F s)^2) (c • (1 : Mat I))) (m : ℕ) :
    moment F (m+1) ≤ 2 * (2*m+1:ℝ) * (c * moment F m) := by
  let t (s : S) (b : S → Bool) := ((F s)^2 * (series F b)^(2*m)).trace
  have ht : (signs S).E (fun b => ∑ s, t s b) ≤ c * moment F m := by
    unfold moment
    rw [← Law.E_mul_left]
    apply Law.E_mono
    intro b _
    simpa only [t,Finset.sum_mul,trace_sum,Matrix.smul_mul,Matrix.one_mul,trace_smul,smul_eq_mul]
      using hd.pair (even_psd (series_symm hf b) (even_two_mul m))
  rw [Law.E_sum _ t] at ht
  unfold moment at *
  simp only [trace_step]
  rw [Law.E_sum _ (fun s b => coin s b * (F s * (series F b)^(2*m+1)).trace)]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (by positivity))
  rw [Finset.mul_sum]
  exact sum_le_sum fun s _ => by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using expect_exchange hf (even_two_mul m) s

theorem moment_bound (hf : ∀ s, (F s)ᵀ = F s) (hc : 0 ≤ c)
    (hd : Dom (∑ s, (F s)^2) (c • (1 : Mat I))) (m : ℕ) :
    moment F m ≤ (Fintype.card I : ℝ) * (4*m*c)^m := by
  induction m with
  | zero => simp [moment]
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ]
    refine (moment_step hf hd m).trans ?_
    have ht : (2 * (2*m+1:ℝ)) * c ≤ 4*(m+1:ℝ)*c :=
      mul_le_mul_of_nonneg_right (by linarith) hc
    rw [← mul_assoc,mul_comm _ (moment F m)]
    conv_rhs => rw [← mul_assoc]
    exact mul_le_mul (ih.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) hc) m)
      (by positivity))) ht (by positivity) (by positivity)

end LogRank.ScaleSigns
end
