import Conjectures.LogRank.SzQuarter.Part39

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentOptimize.Identity
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Point
variable (g : Point X Y Z V) (H : ℝ) (μ : Law X)

def aux (x : X) := solve H g.T (g.J x)

def old (x : X) := g.J x * g.aux H x

omit [Fintype X] [Fintype U] in
lemma old_eq (z : X → U × Z → ℝ) :
    move (g.old H) z = move g.J (move (g.aux H) z) := by
  exact move_comp _ _ _

lemma pair_normal (z : X → U × Z → ℝ) (w : X → U × V → ℝ) :
    pair μ (move (g.aux H) z) (move (fun _ => penaltyMap g.T) w) +
      H^2 * pair μ (move (g.old H) z) (move g.J w) =
        H^2 * pair μ z (move (fun _ => g.T) w) := by
  let N x := normal H g.T (g.J x)
  have hh : move N w = move (fun _ => penaltyMap g.T) w +
      H^2 • move (fun x => (g.J x)ᵀ) (move g.J w) := by
    rw [← move_comp, ← move_smul, ← move_plus]
    rfl
  have he : move (fun x => (N x)ᵀ) (move (g.aux H) z) =
      H^2 • move (fun _ => g.Tᵀ) z := by
    rw [← move_comp, ← move_smul]
    refine congrArg (fun A => move A z) ?_
    funext x
    change (normal H g.T (g.J x))ᵀ * solve H g.T (g.J x) = _
    rw [pd_symm (normal_pd _ _ _),normal_solve]
    rfl
  rw [g.old_eq,← pair_adjoint _ _ _ g.J,← pair_smul,← pair_add,← hh,pair_move,he]
  have hz (f g : X → U × V → ℝ) : pair μ (H^2 • f) g = H^2 * pair μ f g := by
    simp only [pair,Pi.smul_apply,smul_dotProduct,smul_eq_mul,Law.E_mul_left]
  rw [hz,pair_move μ z]

end Point

namespace Point
variable (g : Point X Y Z V) (H : ℝ) (μ : Law X) (W : Matrix (X × U) X ℝ)

lemma pair_remainder (z : X → U × V → ℝ) :
    pair μ z (action W (g.remainder H)) =
      H^2 * pair μ z (action W (fun x => (g.J x)ᵀ *ᵥ g.h x)) -
        pair μ z (move (fun _ => penaltyMap g.T) (action W g.x)) -
        pair μ z (action W (fun _ => g.c)) := by
  have he : g.remainder H =
      H^2 • (fun x => (g.J x)ᵀ *ᵥ g.h x) -
      ((fun x => penaltyMap g.T *ᵥ g.x x) + (fun _ => g.c)) := rfl
  rw [he,action_sub,action_smul,action_add,action_linear W (penaltyMap g.T),
    pair_sub,pair_smul,pair_add,sub_add_eq_sub_sub]

end Point

namespace Point.Good
variable {K D H R A β : ℝ} {g : Point X Y Z V}
  {u : X → Y → ℝ} {y : X → Z → ℝ} (p : g.Good μ u y K D H R A β)
include p

lemma identity {ν : Law X} (hν : ν.AC μ)
    (W : Matrix (X × U) X ℝ) (hw : ∀ x i y, ν y = 0 → W (x,i) y = 0)
    (z : X → U × Z → ℝ) :
    H^2 * (pair ν z (action W y) - pair ν (move (g.old H) z) (action W u)) =
      H^2 * (pair ν (move (g.aux H) z) (defect W g.J g.h) -
        pair ν (move (g.old H) z) (productGap W g.Q g.F g.x)) -
      pair ν (move (g.aux H) z) (action W (g.remainder H)) -
      pair ν (move (g.aux H) z) (action W (fun _ => g.c)) -
      H^2 * pair ν z (action W (fun _ => g.d)) := by
  have hh : action W g.h =
      action W u - action W (fun x => polynomial g.Q g.F (g.x x)) := by
    rw [← action_sub]
    exact action_congr _ hw fun x hx => p.residual _ (hν _ hx)
  have hy : action W y =
      move (fun _ => g.T) (action W g.x) - action W (fun _ => g.d) := by
    rw [← action_linear,← action_sub]
    exact action_congr _ hw fun x hx => p.next _ (hν _ hx)
  have hn := g.pair_normal H ν z (action W g.x)
  rw [g.pair_remainder,hy,pair_sub,defect,pair_sub,pair_adjoint,← g.old_eq,
    hh,pair_sub ν (move (g.old H) z),productGap,pair_sub]
  change _ = H^2 * ((_ - _) - (_ - pair ν (move (g.old H) z)
    (move g.J (action W g.x)))) - _ - _ - _
  linarith only [hn]

end Point.Good

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Certified
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

lemma twice_lower {D R : ℝ} (hr : 100 ≤ R) (hd : 1 ≤ D) : 2 ≤ mapCost D R :=
  le_trans (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ (by linarith))) (twice_cube hr hd)

lemma program_size {K D v : ℝ} (hk : 2 ≤ K) (hd : 1 ≤ D) (hv : v ≤ K^(4*D)) :
    v+2 ≤ K^(5*D) := by
  have hp : 0 < K := by linarith
  have h (x : ℝ) (hx : 1 ≤ x) : 2 ≤ K^x := by
    simpa only [Real.rpow_one] using
      le_trans (show 2 ≤ K^(1:ℝ) by rwa [Real.rpow_one])
        (Real.rpow_le_rpow_of_exponent_le (by linarith) hx)
  rw [show 5*D = 4*D + D by ring,Real.rpow_add hp]
  nlinarith only [hv,h D hd,h (4*D) (by linarith)]

namespace Point.Good
variable {K D H R A β : ℝ} {g : Point X Y Z V}
  {u : X → Y → ℝ} {y : X → Z → ℝ} (p : g.Good μ u y K D H R A β)
include p

lemma models :
    Models μ g.J K (mapCost D R) ∧
      Models μ (fun z => solve H g.T (g.J z)) K (mapCost D R) := by
  obtain ⟨s,W,c,hw,hc,hx,he⟩ := unit_program (zero_lt_one.trans_le p.oneH) p.normX
  have hs : (Fintype.card (Option (Option V)) : ℝ) ≤ K^(5*D) := by
    rw [Fintype.card_option,Fintype.card_option,Nat.cast_add,Nat.cast_add,Nat.cast_one, add_assoc,one_add_one_eq_two]
    exact program_size p.base p.dim p.dimV
  let B := jacProgram g.Q g.F W c
  have hb : Op B (R^3) :=
    jacProgram_op (p.normQ.mono p.hA) p.normF hw hc p.low p.hH
  have hh (z : X) (_ : 0 < μ z) (v : V → ℝ) :
      B *ᵥ prodVec v (s.v z) = g.J z *ᵥ v := by
    rw [show B = jacProgram g.Q g.F W c from rfl,jacProgram_apply _ _ _ (he z),hx]
    rfl
  refine ⟨?_,model_solve p.base p.dim p.low p.oneH p.hH p.normT hs hb hh⟩
  have h₁ : 1 ≤ K := by linarith only [p.base]
  have h₂ : 2 ≤ mapCost D R := twice_lower p.low p.dim
  have h : Realizes μ g.J K (4*R^3) (5*D) := by
    refine ⟨_,_,s,appendVec c * B,hs,((append_op Y c).mono hc).comp hb,fun z hz => ?_⟩
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [evaluate_apply,← mulVec_mulVec,hh z hz,appendVec_mul,contract_append]
    exact ((append_dual (V := Y) (s.v z) c _).trans (by
      rw [dotProduct_comm,he z,one_smul])).symm
  apply Realizes.models _ h₁ h₂
  have hr := p.low
  have hd := p.dim
  have hn : 2 ≤ 2+D+R := by linarith
  have h4 := PowerLimit.basic hn (by norm_num : (0:ℝ) ≤ 4) (by linarith)
  have h5 := PowerLimit.basic hn (by norm_num : (0:ℝ) ≤ 5) (by linarith)
  have hR := PowerLimit.basic hn (by linarith : 0 ≤ R) (by linarith)
  have hD := PowerLimit.basic hn (by linarith : 0 ≤ D) (by linarith)
  exact h.mono h₁ (((h4.mul (hR.pow 3)).inc (by decide : 1+1*3 ≤ 32)).le)
    (((h5.mul hD).inc (by decide : 1+1 ≤ 32)).le)

end Point.Good

namespace Point.Good
variable {K D H R A β : ℝ} {g : Point X Y Z V}
  {u : X → Y → ℝ} {y : X → Z → ℝ} (p : g.Good μ u y K D H R A β)
include p

lemma cert_aux {ν : Law X} {z : X → U × Z → ℝ} {M : ℝ} (hν : ν.AC μ)
    (hz : Certificate ν z K M) :
    Certificate ν (move (g.output H).aux z) K (stepCost D R * M) := by
  have hh := (p.models.2.restrict hν).transport hz
  have hl := twice_lower p.low p.dim
  have h : 4*mapCost D R ≤ stepCost D R :=
    (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ 4*mapCost D R)).trans
      (stepCost_bound p.low p.dim)
  exact hh.mono (mul_le_mul_of_nonneg_right h (by linarith only [hz.2.1]))

lemma cert_old {ν : Law X} {z : X → U × Z → ℝ} {M : ℝ} (hν : ν.AC μ)
    (hz : Certificate ν z K M) :
    Certificate ν (move (g.output H).old z) K (stepCost D R * M) := by
  have hh := (p.models.1.restrict hν).transport ((p.models.2.restrict hν).transport hz)
  have he : move (g.output H).old z =
      move g.J (move (fun i => solve H g.T (g.J i)) z) := by
    ext x i
    exact congrFun (congrFun
      (lift_move (g.J x) (fun v => solve H g.T (g.J v)) z).symm x) i
  rw [he]
  refine hh.mono ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (stepCost_bound p.low p.dim) (by linarith only [hz.2.1])

end Point.Good

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Loss
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def mainLoss (H A B t : ℝ) := (2*H^3+H^4)*B*A*t

def noiseLoss (H R A B r β ε ζ : ℝ) :=
  B * ((2*H^3+H^4)*A + H^2*R^3 + R^3) * ε +
    B * (2*H^2*R^3) * r * β + 4*H*A*r*ζ

def sumErrors (H R A B r β t ε ζ : ℝ) :=
  2*H*(t*A*(H^2*B) + ζ*(2*r*A)) + H^2*B*(A*(H^2*t)) +
  H^2*B*(r*(2*R^3*β)) + H^2*B*(R^3*ε) + B*(R^3*ε)

lemma sumErrors_eq (H R A B r β t ε ζ : ℝ) :
    sumErrors H R A B r β (t+ε) ε ζ = mainLoss H A B t + noiseLoss H R A B r β ε ζ := by
  unfold sumErrors mainLoss noiseLoss
  ring

variable {H R A B r β t ε ζ : ℝ}

lemma main_le (hh : 1 ≤ H) (ha : 1 ≤ A) (hb : 1 ≤ B) (ht : 0 ≤ t) :
    mainLoss H A B t ≤ 1000*(H+1)^6*(B+1)^2*A*t := by
  have h1 : H^3 ≤ (H+1)^6 := (pow_le_pow_left₀ (by linarith)
    (by linarith : H ≤ H+1) _).trans (pow_le_pow_right₀ (by linarith) (by decide))
  have h2 : H^4 ≤ (H+1)^6 := (pow_le_pow_left₀ (by linarith)
    (by linarith : H ≤ H+1) _).trans (pow_le_pow_right₀ (by linarith) (by decide))
  unfold mainLoss
  gcongr
  · linarith only [h1,h2,show 0 ≤ (H+1)^6 by positivity]
  · nlinarith

lemma noise_le (hh : 1 ≤ H) (hr : 100 ≤ R) (hh' : H ≤ R) (ha : 1 ≤ A) (ha' : A ≤ R)
    (hb : 1 ≤ B) (hr' : 0 ≤ r) (hβ : 0 ≤ β) (he : 0 ≤ ε) (hz : 0 ≤ ζ) :
    noiseLoss H R A B r β ε ζ ≤ R^10*(B+1)^2*(1+r)*(β+ε+ζ) := by
  have hR : 1 ≤ R := by linarith
  have h1 : (2*H^3+H^4)*A + H^2*R^3 + R^3 ≤ R^10 := by
    calc
      _ ≤ (2*R^3+R^4)*R + R^2*R^3+R^3 := by gcongr
      _ ≤ 5*R^5 := by linarith only [pow_le_pow_right₀ hR (by decide : 4 ≤ 5),
        pow_le_pow_right₀ hR (by decide : 3 ≤ 5)]
      _ ≤ R^10 := by
        rw [show R^10 = R^5*R^5 by ring]
        exact mul_le_mul_of_nonneg_right
          (le_trans (by linarith) (le_self_pow₀ hR (by decide))) (by positivity)
  have h2 : 2*H^2*R^3 ≤ R^10 := by
    calc
      _ ≤ R*R^2*R^3 := by gcongr; linarith
      _ = R^6 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR (by decide)
  have h3 : 4*H*A ≤ R^10 := by
    calc
      _ ≤ R*R*R := by gcongr; linarith
      _ = R^3 := by ring
      _ ≤ _ := pow_le_pow_right₀ hR (by decide)
  have h4 : B ≤ (B+1)^2 := by nlinarith
  have h5 : 1 ≤ (B+1)^2 := by linarith
  calc
    _ ≤ (B+1)^2 * R^10 * ε + (B+1)^2 * R^10 * r * β + R^10*r*ζ := by
      unfold noiseLoss
      gcongr
    _ ≤ (B+1)^2 * R^10 * (1+r) * ε + (B+1)^2 * R^10 * (1+r) * β +
        (B+1)^2 * R^10 * (1+r) * ζ := by
      have e₁ : (B+1)^2*R^10 ≤ (B+1)^2*R^10*(1+r) :=
        le_mul_of_one_le_right (by positivity) (by linarith)
      have e₂ : R^10 ≤ (B+1)^2*R^10 := le_mul_of_one_le_left (by positivity) h5
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right e₁ he)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hβ))
        (mul_le_mul_of_nonneg_right (mul_le_mul e₂ (by linarith) hr' (by positivity)) hz)
    _ = _ := by ring

lemma loss_bound {b m e D C : ℝ} (hh : 1 ≤ H) (hr : 100 ≤ R) (hh' : H ≤ R)
    (ha : 1 ≤ A) (ha' : A ≤ R) (hb : 1 ≤ B) (hm : 0 ≤ m)
    (hβ : 0 ≤ β) (he : 0 ≤ ε) (hz : 0 ≤ ζ) :
    sumErrors H R A B (raw b m) β (error C D e b m ε) ε ζ ≤
      loss H R A B β b m (growth C D e) ε ζ := by
  rw [error,sumErrors_eq]
  have h1 := main_le hh ha hb
    (by unfold growth; positivity : 0 ≤ growth C D e*b^2*m^(-0.225:ℝ))
  have h2 := noise_le hh hr hh' ha ha' hb (by unfold raw; positivity : 0 ≤ raw b m) hβ he hz
  refine (add_le_add h1 h2).trans_eq ?_
  unfold loss
  ring

lemma loss_identity {g j p x c d : ℝ}
    (hh : 1 ≤ H)
    (h : H^2*g = H^2*(j-p)-x-c-H^2*d)
    (hj : |j| ≤ 2*H*(t*A*(H^2*B)+ζ*(2*r*A)))
    (hp : |p| ≤ H^2*B*(A*(H^2*t)))
    (hx : |x| ≤ H^2*B*(r*(2*R^3*β)))
    (hc : |c| ≤ H^2*B*(R^3*ε))
    (hd : |d| ≤ B*(R^3*ε)) :
    |g| ≤ sumErrors H R A B r β t ε ζ := by
  have ha : |g| ≤ |j| + |p| + |x| + |c| + |d| := by
    have hz : 0 < H^2 := by positivity
    apply le_of_mul_le_mul_left _ hz
    rw [← abs_of_nonneg hz.le, ← abs_mul,h,abs_of_nonneg hz.le]
    refine (abs_sub _ _).trans ?_
    refine le_trans (add_le_add (abs_sub _ _) le_rfl) ?_
    refine le_trans (add_le_add (add_le_add (abs_sub _ _) le_rfl) le_rfl) ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hz.le]
    have h₁ := mul_le_mul_of_nonneg_left (abs_sub j p) hz.le
    have h₂ := le_mul_of_one_le_left (abs_nonneg x) (one_le_pow₀ hh (n := 2))
    have h₃ := le_mul_of_one_le_left (abs_nonneg c) (one_le_pow₀ hh (n := 2))
    linarith only [h₁,h₂,h₃]
  exact ha.trans (add_le_add (add_le_add (add_le_add (add_le_add hj hp) hx) hc) hd)

lemma copies_nonneg {b m : ℝ} (hb : 1 ≤ b) (hr : 0 ≤ raw b m) : 0 ≤ m := by
  by_contra! hm
  have hh : 0 < Real.cos ((-0.225:ℝ)*π) :=
    Real.cos_pos_of_mem_Ioo (by constructor <;> linarith [Real.pi_pos])
  rw [raw,Real.rpow_def_of_neg hm,
    show (0.775:ℝ)*π = (-0.225:ℝ)*π+π by ring,Real.cos_add_pi] at hr
  exact (not_lt.mpr hr) (mul_neg_of_pos_of_neg (by positivity)
    (mul_neg_of_pos_of_neg (Real.exp_pos _) (neg_neg_of_pos hh)))

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.JacBound
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {W : Matrix (X × U) X ℝ} {p : Signal μ S} {v : Signal μ U}
  {K D e b m T ε C : ℝ} {L : ℕ}
  (t : Estimates v p W K D e b m T ε C L)
include t

lemma weak_jac {Q : Matrix Y (V × V) ℝ} {A : ℝ} (F : Matrix Y V ℝ)
    (hV : (Fintype.card V : ℝ) ≤ K^D) (hY : (Fintype.card Y : ℝ) ≤ K^D)
    (hUV : (Fintype.card (U × V) : ℝ) ≤ K^(2*D))
    (hQ : Op Q A) {f : X → V → ℝ} {H : ℝ} (hH : 0 < H)
    (hf : Bdd μ f H) (hnf : Named μ p.v (normalized H f) b)
    {h : X → Y → ℝ} (hh : Bdd μ h 1) (hnh : Named μ p.v h b)
    {z : X → U × V → ℝ} {ζ B : ℝ} (hζ : 0 ≤ ζ) (hz : Almost μ z T ζ)
    (hB : rms μ z ≤ B) (he : 0 ≤ error C D e b m ε) :
    |pair μ z (defect W (fun x => jac Q F (f x)) h)| ≤
      2*H*(error C D e b m ε * A * B + ζ * (2*raw b m*A)) := by
  have h₁ := weak_frozen t hV hY hV hUV hQ (normalize_bdd hH hf) hnf hh hnh hζ hz
  have h₂ := weak_frozen t hV hY hV hUV (reverse_op hQ) (normalize_bdd hH hf) hnf hh hnh hζ hz
  rw [defect_jac W F Q f hH,pair_add,pair_smul,pair_smul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hH,two_mul,add_mul]
  have hw := mul_le_mul_of_nonneg_left hB (mul_nonneg he hQ.nn)
  exact add_le_add
    (mul_le_mul_of_nonneg_left (h₁.trans (add_le_add hw le_rfl)) hH.le)
    (mul_le_mul_of_nonneg_left (h₂.trans (add_le_add hw le_rfl)) hH.le)

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Valid
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Point.Good
variable {K D H R A β : ℝ} {g : Point X Y Z V}
  {u : X → Y → ℝ} {y : X → Z → ℝ} (p : g.Good μ u y K D H R A β)
include p

lemma dim5 {c : ℝ} (hc : c ≤ K^(4*D)) : c ≤ K^(5*D) :=
  hc.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [p.base])
    (by linarith only [p.dim]))

lemma transfer {ν : Law X} {v : Signal ν U} {s : Signal ν S}
    {W : Matrix (X × U) X ℝ} {e b m T ε C H' ζ : ℝ} {L : ℕ} {z : X → U × Z → ℝ}
    (hν : ν.AC μ) (hU : (Fintype.card U : ℝ) ≤ K^(5*D))
    (hb : 1 ≤ b) (hε : 0 ≤ ε) (hζ : 0 ≤ ζ) (hB : 1 ≤ H')
    (t : Estimates v s W K (5*D) e b m T ε C L)
    (hnf : Named ν s.v (normalized H g.x) b) (hnh : Named ν s.v g.h b)
    (hz : Bdd ν z H') (hr : Almost ν (move (g.aux H) z) T ζ) :
    |pair ν z (action W y) - pair ν (move (g.old H) z) (action W u)| ≤
      loss H R A H' β b m (growth C (5*D) e) ε ζ := by
  have hH := zero_lt_one.trans_le p.oneH
  have hR := p.low
  have hV := p.dim5 p.dimV
  have hY : (Fintype.card Y : ℝ) ≤ K^(5*D) :=
    p.dimY.trans (Real.rpow_le_rpow_of_exponent_le (by linarith only [p.base])
      (by linarith only [p.dim]))
  have hUV : (Fintype.card (U × V) : ℝ) ≤ K^(2*(5*D)) := by
    rw [Fintype.card_prod,Nat.cast_mul,two_mul,Real.rpow_add (by linarith only [p.base] : 0 < K)]
    exact mul_le_mul hU hV (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hU)
  have hf : Bdd ν g.x H := fun x hx => p.normX _ (hν _ hx)
  have hh : Bdd ν g.h 1 := fun x hx => p.normH _ (hν _ hx)
  have haux : rms ν (move (g.aux H) z) ≤ H^2*H' :=
    rms_le (by positivity) (move_bdd (fun x _ => solve_op g.T (g.J x) p.oneH) hz)
  have hold : rms ν (move (g.old H) z) ≤ H^2*H' :=
    rms_le (by positivity) (move_bdd (fun x _ => old_op g.T (g.J x) p.oneH) hz)
  have hm := copies_nonneg hb (raw_nn t)
  have he : 0 ≤ TangentQuantum.error C (5*D) e b m ε := by unfold TangentQuantum.error growth; positivity
  have hj := weak_jac t g.F hV hY hUV p.normQ hH hf hnf hh hnh hζ hr haux he
  have hp := pair_bound hold (product_bound t p.normQ g.F hH hf hnf)
  have hβ := p.precision
  have hrem : rms ν (g.remainder H) ≤ 2*R^3*β :=
    rms_le (by positivity) (fun x hx => p.error _ (hν _ hx))
  have hx := pair_bound haux ((t.bound _).trans (mul_le_mul_of_nonneg_left hrem (raw_nn t)))
  have hc := pair_bound haux (action_constant W t.constant p.normC)
  have hd := pair_bound (rms_le (by positivity) hz) (action_constant W t.constant p.normD)
  exact (loss_identity p.oneH (p.identity hν W t.support z) hj hp hx hc hd).trans
    (loss_bound p.oneH p.low p.hH p.oneA p.hA hB hm hβ.le hε hζ)

lemma valid : (g.output H).Valid μ u y K D H R A β := by
  refine ⟨p.dimV,normalize_bdd (zero_lt_one.trans_le p.oneH) p.normX,p.normH,
    fun x _ => solve_op g.T (g.J x) p.oneH,fun x _ => old_op g.T (g.J x) p.oneH,?_,?_,?_⟩
  · intro U _ ν z M
    exact p.cert_aux
  · intro U _ ν z M
    exact p.cert_old
  · intro U P _ _ ν v w W e b m T ε C H' ζ L z
    exact p.transfer

end Point.Good

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Selected
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def selected (u : X → Y → ℝ) (Q : Matrix Y (V × V) ℝ) (F : Matrix Y V ℝ)
    (P : Matrix Z V ℝ) (c : Z → ℝ) (w : ℝ) (f : X → V → ℝ) : Point X Y Z V :=
  ⟨Q,F,scaledMap P w,f,fun x => u x-polynomial Q F (f x),shift P c w, offset c w⟩

variable {H ρ w R β K D A : ℝ} {u : X → Y → ℝ} {f : X → V → ℝ}
    {Q : Matrix Y (V × V) ℝ} {F : Matrix Y V ℝ} {P : Matrix Z V ℝ} {c : Z → ℝ}

lemma op_one {v : V → ℝ} (hp : Op P 1) (hv : vnorm v ≤ H) : vnorm (P *ᵥ v) ≤ H :=
  (hp.apply _).trans (by simpa using hv)

lemma departure {v : V → ℝ} (hp : Op P 1) (hv : vnorm v ≤ H) (hc : vnorm c ≤ H) :
    vnorm (P *ᵥ v - c) ≤ 2*H :=
  (vnorm_sub _ _).trans (by linarith only [op_one hp hv,hc])

lemma selected_good (hK : 2 ≤ K) (hD : 1 ≤ D)
    (hV : (Fintype.card V : ℝ) ≤ K^(4*D)) (hY : (Fintype.card Y : ℝ) ≤ K^(3*D))
    (hR : 100 ≤ R) (hH : 1 ≤ H) (hHR : H ≤ R) (hA : 1 ≤ A) (hAR : A ≤ R)
    (hQ : Op Q A) (hF : Op F R) (hP : Op P 1) (hc : vnorm c ≤ H)
    (hρ : 0 < ρ) (hw : ρ ≤ w) (hwR : ρ⁻¹ ≤ R) (hb : 0 < β) (hu : Bdd μ u 1)
    (hf : ∀ x, 0 < μ x → 0 ≤ objective (u x) Q F P c H ρ (f x))
    (hm : ∀ x, 0 < μ x → ∀ y,
      objective (u x) Q F P c H ρ y ≤ objective (u x) Q F P c H ρ (f x))
    (hbin : ∀ x, 0 < μ x → bin ρ β w (P *ᵥ f x-c)) :
    (selected u Q F P c w f).Good μ u (nextField P c w f) K D H R A β := by
  have hr : 0 < R := by linarith only [hR]
  have hh := zero_lt_one.trans_le hH
  have hw' := hρ.trans_le hw
  have hi : (2*w)⁻¹ ≤ R := (inv_anti₀ hρ (by linarith only [hw,hρ])).trans hwR
  have hi' : (w^2)⁻¹ ≤ R^2 := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) ((inv_anti₀ hρ hw).trans hwR) _
  have hx (x : X) (h : 0 < μ x) := objective_bounds hh hρ (hu x h) (hf x h)
  refine ⟨hK,hD,hV,hY,hR,hH,hHR,hA,hAR,hQ,hF,?_,fun x h => (hx x h).1,
    fun x h => (hx x h).2,?_,?_,fun x _ => rfl,fun x _ => next_eq _ _ _ _ _,?_,hb⟩
  · exact (hP.scale (by positivity : 0 ≤ (2*w)⁻¹)).mono (by simpa using hi)
  · change vnorm (shift P c w) ≤ _
    rw [shift,vnorm_neg,vnorm_scale,abs_of_pos (by positivity),pow_succ R 2]
    exact mul_le_mul hi' (op_one hP.transpose (hc.trans hHR)) (vnorm_nn _) (sq_nonneg _)
  · change vnorm (offset c w) ≤ _
    rw [offset,vnorm_scale,abs_of_pos (by positivity)]
    exact (mul_le_mul hi (hc.trans hHR) (vnorm_nn _) hr.le).trans
      (by rw [← sq]; exact pow_le_pow_right₀ (by linarith only [hR]) (by decide : 2 ≤ 3))
  · intro x h
    simp only [Point.remainder,Point.J,selected,stationary hh hρ (hm x h),penalty_eq P c hw', add_sub_add_left_eq_sub,← sub_smul,vnorm_scale]
    have hv := op_one hP.transpose (departure hP ((hx x h).1.trans hHR) (hc.trans hHR))
    have ht := (hbin x h).reciprocal hw'
    exact (mul_le_mul (ht.trans (mul_le_mul_of_nonneg_left hi' hb.le)) hv
      (vnorm_nn _) (by positivity)).trans (by apply le_of_eq; ring)

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Slots
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

abbrev pos (j : Index J) : ℕ := j.val.val

lemma pos_le (j : Index J) : pos j ≤ J := Nat.le_of_lt_succ j.val.isLt

lemma le_pos (j : Index J) : 2 ≤ pos j := j.property

lemma pos_inj {i j : Index J} (h : pos i = pos j) : i = j :=
  Subtype.ext (Fin.ext h)

lemma index_card (J : ℕ) : (Fintype.card (Index J) : ℝ) ≤ J := by
  let f (i : Index J) : Fin J := ⟨pos i-1,by have := pos_le i; have := le_pos i; omega⟩
  have hi : Function.Injective f := by
    intro i j hij
    have hh : pos i-1 = pos j-1 := congrArg Fin.val hij
    exact pos_inj (by have := le_pos i; have := le_pos j; omega)
  exact_mod_cast (Fintype.card_le_of_injective _ hi).trans_eq (Fintype.card_fin J)

lemma sum_index {a : Index J → ℝ} {b : ℝ} (hb : 0 ≤ b) (ha : ∀ j, a j ≤ b) :
    ∑ j, a j ≤ (J:ℝ)*b := by
  refine (sum_le_sum fun j (_ : j ∈ (univ : Finset (Index J))) => ha j).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (index_card _) hb

abbrev Slots (A B : Index J → Type) := Σ j, A j ⊕ B j

lemma slot_card {N : ℝ} (hN : 0 ≤ N)
    (ha : ∀ j, (Fintype.card (A j) : ℝ) ≤ N)
    (hb : ∀ j, (Fintype.card (B j) : ℝ) ≤ N) :
    (Fintype.card (Slots A B) : ℝ) ≤ J*(2*N) := by
  rw [Fintype.card_sigma,Nat.cast_sum]
  refine sum_index (by positivity) fun j => ?_
  rw [Fintype.card_sum,Nat.cast_add,two_mul]
  exact add_le_add (ha j) (hb j)

def fstMap (A B : Index J → Type) (j : Index J) : Matrix (A j) (Slots A B) ℝ :=
  (push fun x => Sigma.mk j (Sum.inl x))ᵀ

def sndMap (A B : Index J → Type) (j : Index J) : Matrix (B j) (Slots A B) ℝ :=
  (push fun x => Sigma.mk j (Sum.inr x))ᵀ

lemma fst_op (A B : Index J → Type) [∀ j, Fintype (A j)] [∀ j, Fintype (B j)] (j : Index J) :
    Op (fstMap A B j) 1 :=
  by
    unfold fstMap
    apply Op.transpose
    apply Op.push
    exact fun _ _ e => Sum.inl.inj (eq_of_heq (Sigma.mk.inj_iff.mp e).2)

lemma snd_op (A B : Index J → Type) [∀ j, Fintype (A j)] [∀ j, Fintype (B j)] (j : Index J) :
    Op (sndMap A B j) 1 :=
  by
    unfold sndMap
    apply Op.transpose
    apply Op.push
    exact fun _ _ e => Sum.inr.inj (eq_of_heq (Sigma.mk.inj_iff.mp e).2)

def stack (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ) (x : X) (i : Slots A B) :=
  Sum.elim (a i.1 x) (c i.1 x) i.2

omit [Fintype X] in
lemma fst_stack (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ) (x : X) (j : Index J) :
    fstMap A B j *ᵥ stack a c x = a j x := by
  ext i
  rw [fstMap,push_tr_apply]
  rfl

omit [Fintype X] in
lemma snd_stack (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ) (x : X) (j : Index J) :
    sndMap A B j *ᵥ stack a c x = c j x := by
  ext i
  rw [sndMap,push_tr_apply]
  rfl

lemma stack_bound {a : ∀ j, X → A j → ℝ} {c : ∀ j, X → B j → ℝ}
    (ha : ∀ j, Bdd μ (a j) 1) (hc : ∀ j, Bdd μ (c j) 1) (x : X) (hx : 0 < μ x) :
    stack a c x ⬝ᵥ stack a c x ≤ 2*J := by
  rw [dotProduct,Fintype.sum_sigma,mul_comm]
  refine sum_index (by norm_num) fun j => ?_
  rw [Fintype.sum_sum_type]
  change a j x ⬝ᵥ a j x + c j x ⬝ᵥ c j x ≤ 2
  rw [← vnorm_sq,← vnorm_sq]
  nlinarith only [pow_le_pow_left₀ (vnorm_nn _) (ha j x hx) 2,
    pow_le_pow_left₀ (vnorm_nn _) (hc j x hx) 2]

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Blocks
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

variable {F : ∀ j, Matrix Y (A j × B j) ℝ} {b : ∀ j, A j → ℝ}
  {L : Index J → ℝ} {H Lstar : ℝ}

def nonlinear (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : ℕ) :
    Matrix Y (Slots A B × Slots A B) ℝ :=
  ∑ j, if pos j ≤ q then F j * (fstMap A B j ⊗ₖ sndMap A B j) else 0

def linear (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : ℕ) (b : ∀ j, A j → ℝ) :
    Matrix Y (Slots A B) ℝ :=
  ∑ j, if pos j ≤ q then 0 else ScaleModel.slice (F j) (b j) * sndMap A B j

def total (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : ℕ) (b : ∀ j, A j → ℝ) :=
  polynomial (nonlinear F q) (linear F q b)

def term (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : ℕ) (b : ∀ j, A j → ℝ)
    (x : Slots A B → ℝ) (j : Index J) : Y → ℝ :=
  F j *ᵥ prodVec (if pos j ≤ q then fstMap A B j *ᵥ x else b j) (sndMap A B j *ᵥ x)

lemma nonlinear_op (h : ∀ j, Op (F j) (L j)) (hl : Monotone L) (q : Index J) :
    Op (nonlinear F (pos q)) (J*L q) := by
  unfold nonlinear
  refine (Op.sum_bound (a := L q) ?_).mono ?_
  · intro j _
    split_ifs with hj
    · exact ((h j).mono (hl (show j ≤ q from hj))).on_right
        (by simpa using (fst_op A B j).kron (snd_op A B j))
    · exact (Op.zero _ _).mono (h q).nn
  · rw [card_univ]
    exact mul_le_mul_of_nonneg_right (index_card _) (h q).nn

lemma linear_op (h : ∀ j, Op (F j) (L j)) (hl : ∀ j, L j ≤ Lstar) (q : ℕ)
    (hs : 0 ≤ Lstar) (hh : 0 ≤ H) (hb : ∀ j, vnorm (b j) ≤ H) :
    Op (linear F q b) (J*(Lstar*H)) := by
  unfold linear
  refine (Op.sum_bound (a := Lstar*H) ?_).mono ?_
  · intro j _
    split_ifs
    · exact (Op.zero _ _).mono (by positivity)
    · exact ((h j).slice (b j)).on_right (snd_op A B j) |>.mono
        (mul_le_mul (hl j) (hb j) (vnorm_nn _) hs)
  · rw [card_univ]
    exact mul_le_mul_of_nonneg_right (index_card _) (by positivity)

omit [Fintype Y] in
lemma total_eq (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : ℕ) (b : ∀ j, A j → ℝ)
    (x : Slots A B → ℝ) : total F q b x = ∑ j, term F q b x j := by
  rw [total,polynomial,nonlinear,linear,sum_mulVec,sum_mulVec,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold term
  split_ifs
  · rw [zero_mulVec,add_zero,← mulVec_mulVec,kron_prodVec]
  · rw [zero_mulVec,zero_add,← mulVec_mulVec,slice_apply]

omit [Fintype Y] [Fintype X] in
lemma initial_total (F : ∀ j, Matrix Y (A j × B j) ℝ) (b : ∀ j, A j → ℝ)
    (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ) (x : X) :
    total F J b (stack a c x) = fit F a c x := by
  rw [total_eq,fit]
  refine sum_congr rfl fun j _ => ?_
  rw [term,ite_eq_left (pos_le j),fst_stack,snd_stack]

omit [Fintype Y] in
lemma final_total (F : ∀ j, Matrix Y (A j × B j) ℝ) (b : ∀ j, A j → ℝ)
    (x : Slots A B → ℝ) :
    total F 1 b x = ∑ j, ScaleModel.slice (F j) (b j) *ᵥ (sndMap A B j *ᵥ x) := by
  rw [total_eq]
  refine sum_congr rfl fun j _ => ?_
  rw [term,ite_eq_right (show ¬ pos j ≤ 1 by have := le_pos j; omega),slice_apply]

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Freeze
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

variable {F : ∀ j, Matrix Y (A j × B j) ℝ} {b : ∀ j, A j → ℝ}
  {L : Index J → ℝ} {H Lstar : ℝ}

omit [Fintype Y] in
lemma recenter_total (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : Index J)
    (b : ∀ j, A j → ℝ) (c : A q → ℝ) (x : Slots A B → ℝ) :
    total F (pos q) (Function.update b q c) x = total F (pos q) b x := by
  rw [total_eq,total_eq]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : j = q
  · subst j
    simp [term]
  · simp [term,Function.update_of_ne hj]

omit [Fintype Y] in
lemma freeze_total (F : ∀ j, Matrix Y (A j × B j) ℝ) (q : Index J)
    (b : ∀ j, A j → ℝ) (x : Slots A B → ℝ) :
    total F (pos q) b x - total F (pos q - 1) b x =
      F q *ᵥ prodVec (fstMap A B q *ᵥ x - b q) (sndMap A B q *ᵥ x) := by
  rw [total_eq,total_eq,← sum_sub_distrib,sum_eq_single q]
  · rw [term,term,ite_eq_left (le_refl _),ite_eq_right
        (show ¬ pos q ≤ pos q - 1 by have := le_pos q; omega),← mulVec_sub]
    congr 1
    ext i
    simp [prodVec,sub_mul]
  · intro j _ hj
    have hne : pos j ≠ pos q := fun he => hj (pos_inj he)
    have he : pos j ≤ pos q - 1 ↔ pos j ≤ pos q := by omega
    simp only [term,he,sub_self]
  · exact fun h => False.elim (h (mem_univ q))

lemma freeze_bound {q : Index J} (hF : Op (F q) (L q)) {x : Slots A B → ℝ}
    (hx : vnorm x ≤ H) {ρ : ℝ} (hρ : 0 < ρ) (hb : vnorm (fstMap A B q *ᵥ x - b q) ≤ 3*ρ) :
    vnorm (total F (pos q) b x - total F (pos q - 1) b x) ≤ 3*L q*H*ρ := by
  rw [freeze_total]
  refine (hF.apply _).trans ?_
  rw [vnorm_prod,show 3*L q*H*ρ = L q*(3*ρ*H) by ring]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul hb (op_one (snd_op A B q) hx) (vnorm_nn _) (by positivity)) hF.nn

lemma bin.small {ρ β w : ℝ} {v : Z → ℝ} (hbin : bin ρ β w v)
    (hw : ρ ≤ w) (hρ : 0 < ρ) (hs : w ≤ 2*ρ) (hb : β ≤ 1/100) :
    vnorm v ≤ 3*ρ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [vnorm_sq]
  have h := hbin.2
  unfold radial at h
  nlinarith only [h,sq_nonneg ρ,mul_le_mul_of_nonneg_right hb (sq_nonneg w),
    pow_le_pow_left₀ (hρ.le.trans hw) hs 2]

lemma score_drop {u t t' : Y → ℝ} {δ : ℝ} (hh : vnorm (u-t) ≤ 1)
    (hδ : δ ≤ 1) (hd : vnorm (t-t') ≤ δ) :
    score u t - 2*δ ≤ score u t' := by
  rw [score_eq,score_eq,show u-t' = u-t + (t-t') by abel]
  have hδ' := (vnorm_nn _).trans hd
  have he := pow_le_pow_left₀ (vnorm_nn _)
    ((vnorm_add (u-t) (t-t')).trans (add_le_add le_rfl hd)) 2
  nlinarith only [he,hδ',mul_le_mul_of_nonneg_right hh hδ',mul_le_mul_of_nonneg_right hδ hδ']

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Charges
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Tariff
variable {J : ℕ} {L s H R : ℝ} (p : Tariff J L s H R)
include p

lemma log_radial {ρ : ℝ} {v : Z → ℝ} (hρ : 0 < ρ) (hr : ρ⁻¹ ≤ R) (hv : vnorm v ≤ 2*H) :
    log (radial ρ v) - log (ρ^2) ≤ 13*H := by
  have htwo : PowerLimit (magnitude J L s) 1 2 :=
    PowerLimit.basic p.hlim.base (by norm_num) p.hlim.base
  have hh := ((htwo.mul p.hlim).mono (vnorm_nn _) hv).mul
    (p.rlim.mono (by positivity) hr)
  have he : radial ρ v / ρ^2 = 1+(vnorm v*ρ⁻¹)^2 := by
    rw [radial,mul_pow,vnorm_sq]
    field_simp
  rw [← log_div (radial_pos hρ v).ne' (by positivity)]
  have hc : radial ρ v / ρ^2 ≤ (magnitude J L s)^13 := by
    rw [he]
    exact ((PowerLimit.one htwo.base).add (hh.pow 2)).le
  refine (log_le_log (div_pos (radial_pos hρ v) (by positivity)) hc).trans ?_
  rw [log_pow]
  push_cast
  linarith only [p.logh,p.hp]

lemma raw_charge {ρ : ℝ} {v : Z → ℝ} (hρ : 0 < ρ) (hr : ρ⁻¹ ≤ R) (hv : vnorm v ≤ 2*H) :
    2*J/(2*H^2) + charge H ρ v ≤ debit J s := by
  have hh := p.hp
  have htop : 2*J + (log (radial ρ v)-log (ρ^2)) ≤ 14*H := by
    linarith only [p.hj,p.log_radial hρ hr hv]
  rw [charge,← add_div]
  refine (div_le_div_of_nonneg_right htop (by positivity : 0 ≤ 2*H^2)).trans ?_
  rw [debit]
  field_simp
  linarith only [p.weight_low,p.jp]

lemma charge_bound {ρ : ℝ} {v : Z → ℝ} (hρ : 0 < ρ) (hr : ρ⁻¹ ≤ R)
    (hv : vnorm v ≤ 2*H) : charge H ρ v ≤ debit J s :=
  (le_add_of_nonneg_left (by positivity)).trans (p.raw_charge hρ hr hv)

lemma candidate (u t : Y → ℝ) {x : V → ℝ} {ρ : ℝ} {v : Z → ℝ}
    (hρ : 0 < ρ) (hr : ρ⁻¹ ≤ R) (hv : vnorm v ≤ 2*H) (hx : x ⬝ᵥ x ≤ 2*J)
    (hs : s ≤ TangentOptimize.score u t) :
    s-debit J s ≤ baseline u t x H - charge H ρ v := by
  have he := div_le_div_of_nonneg_right hx (by positivity : 0 ≤ 2*H^2)
  unfold baseline
  linarith only [hs,he,p.raw_charge hρ hr hv]

lemma removal_cost {l : ℝ} (hl : 1 ≤ l) :
    2*(3*l*H*radius J l H s) ≤ debit J s := by
  have hh := p.hp
  have hs := p.pos
  unfold radius debit
  field_simp
  norm_num

lemma drop {u t t' : Y → ℝ} {x : V → ℝ} {l : ℝ} (hl : 1 ≤ l)
    (hh : vnorm (u-t) ≤ 1) (hd : vnorm (t-t') ≤ 3*l*H*radius J l H s) :
    baseline u t x H - debit J s ≤ baseline u t' x H := by
  have hc := p.removal_cost hl
  have hh' : 3*l*H*radius J l H s ≤ 1 := by linarith only [hc,p.debit_small,p.score]
  unfold baseline
  linarith only [score_drop hh hh' hd,hc]

end Tariff

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Final
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

variable {F : ∀ j, Matrix Y (A j × B j) ℝ} {b : ∀ j, A j → ℝ}
  {L : Index J → ℝ} {H Lstar : ℝ}

lemma External.pairing {F : Matrix Y (P × Z) ℝ} {u : X → Y → ℝ}
    {c : P → ℝ} {v : X → Z → ℝ} {s J H : ℝ}
    (he : External μ u F (s^2/(100*J^2*H^4)))
    (hJ : 0 < J) (hH : 0 < H) (hs : 0 < s)
    (hc : vnorm c ≤ H) (hv : Bdd μ v H) :
    μ.E (fun x => u x ⬝ᵥ (ScaleModel.slice F c *ᵥ v x)) ≤ s/(10*J) := by
  let g (x : X) := (ScaleModel.slice F c)ᵀ *ᵥ u x
  have hr : rms μ g ≤ s/(10*J*H) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [rms_sq]
    refine (he c).trans ?_
    have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (vnorm_nn _) hc 2)
      (by positivity : 0 ≤ s^2/(100*J^2*H^4))
    exact hh.trans (by apply le_of_eq; field_simp; ring)
  simp only [mv_dot]
  exact (le_abs_self _).trans ((pair_bound hr (rms_le hH.le hv)).trans
    (by apply le_of_eq; field_simp))

lemma final_impossible {u : X → Y → ℝ} {f : X → Slots A B → ℝ} {s : ℝ}
    (hJ : 2 ≤ J) (hH : 0 < H) (hs : 0 < s)
    (hb : ∀ j, vnorm (b j) ≤ H) (hf : Bdd μ f H)
    (he : ∀ j, External μ u (F j) (s^2/(100*(J:ℝ)^2*H^4)))
    (hlo : ∀ x, 0 < μ x → s/2 ≤ score (u x) (total F 1 b (f x))) :
    False := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast (show 0 < J by omega)
  have h₁ : s/2 ≤ μ.E (fun x => u x ⬝ᵥ total F 1 b (f x)) :=
    μ.le_E_of_forall_le fun x hx =>
      (hlo _ hx).trans (sub_le_self _ (div_nonneg (dot_nn _) (by norm_num)))
  simp only [final_total,dotProduct_sum,Law.E_sum] at h₁
  have h₂ := h₁.trans (sum_index (by positivity : 0 ≤ s/(10*J)) fun j =>
    (he j).pairing hj hH hs (hb j) fun x hx => op_one (snd_op A B j) (hf _ hx))
  field_simp at h₂
  linarith

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Gain
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def credit (H : ℝ) := 1/(4*H^2)

variable {ρ w H β : ℝ} {v z : Z → ℝ}
  {P : Matrix Z V ℝ} {f : X → V → ℝ} {c : Z → ℝ}

lemma charge_gain (hρ : 0 < ρ) (hw : 2*ρ < w) (hbin : bin ρ β w v)
    (hz : vnorm z ≤ w/4) :
    charge H ρ z + credit H ≤ charge H ρ v := by
  have h : radial ρ z ≤ radial ρ v / 2 := by
    rw [radial,← vnorm_sq]
    nlinarith only [pow_le_pow_left₀ (by positivity) hw.le 2,
      pow_le_pow_left₀ (vnorm_nn _) hz 2,hbin.1,sq_nonneg w]
  have hp := radial_pos hρ v
  have hp' := radial_pos hρ z
  have hh := log_le_sub_one_of_pos (div_pos hp' hp)
  rw [log_div hp'.ne' hp.ne'] at hh
  have hc : radial ρ z / radial ρ v ≤ 1/2 := by rw [div_le_iff₀ hp]; linarith
  have he : credit H = (1/2)/(2*H^2) := by rw [credit,div_div]; ring
  rw [he,charge,charge,← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

omit [Fintype Z] in
lemma next_centered (μ : Law X) (P : Matrix Z V ℝ) (f : X → V → ℝ) (c : Z → ℝ)
    (hw : 0 < w) (x : X) :
    P *ᵥ f x - mean μ (fun z => P *ᵥ f z) =
    (2*w) • (nextField P c w f x - mean μ (nextField P c w f)) := by
  have he (x : X) : (2*w) • nextField P c w f x = P *ᵥ f x - c := by
    rw [nextField,smul_smul,mul_inv_cancel₀ (by positivity),one_smul]
  rw [smul_sub,he,mean,mean,Finset.smul_sum]
  simp only [smul_comm (2*w),he,smul_sub,sum_sub_distrib,← sum_smul,μ.total,one_smul]
  abel

lemma gain (hρ : 0 < ρ) (hw : 2*ρ < w) (hP : Op P 1) (hf : Bdd μ f H)
    (hbin : ∀ x, 0 < μ x → bin ρ β w (P *ᵥ f x-c))
    (hl : μ.E (fun x => vnorm (nextField P c w f x - mean μ (nextField P c w f))^2) < 1/400) :
    ∃ (ν : Law X) (c' : Z → ℝ), Change μ ν (log 2) ∧ vnorm c' ≤ H ∧
      ∀ x, 0 < ν x → charge H ρ (P *ᵥ f x-c') + credit H ≤ charge H ρ (P *ᵥ f x-c) := by
  have hw' : 0 < w := by linarith
  obtain ⟨ν,hν,h⟩ := markov (by norm_num : (0:ℝ) < (1/8)^2)
    (fun x => sq_nonneg _) (hl.le.trans (by norm_num))
  refine ⟨ν,mean μ (fun z => P *ᵥ f z),hν,
    (vnorm_mean _ _).trans (μ.E_le_of_forall_le fun x hx => op_one hP (hf _ hx)),
    fun x hx => charge_gain hρ hw (hbin x (hν.ac x hx)) ?_⟩
  rw [next_centered μ P f c hw',vnorm_scale,abs_of_pos (by positivity)]
  exact (mul_le_mul_of_nonneg_left (le_of_sq_le_sq (h x hx) (by norm_num))
    (by positivity : 0 ≤ 2*w)).trans_eq (by ring)

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Trial
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def attempts (J : ℕ) (H : ℝ) := ⌈4*H^2⌉₊ + J

def budget (K α σ : ℝ) (n : ℕ) := (n:ℝ)*(3*K^(α+σ))

structure Control (J : ℕ) (L s H R K D β α σ : ℝ) : Prop extends Tariff J L s H R where
  base : 2 ≤ K
  dim : 1 ≤ D
  precision : 0 < β
  precision' : β ≤ 1/100
  dimension : (J:ℝ)*(2*K^(3*D)) ≤ K^(4*D)
  bin_price : log (binCost H R β) ≤ K^(α+σ)
  unit_price : 1 ≤ K^(α+σ)
  full_price : budget K α σ (attempts J H) ≤ K^(α+2*σ)
  regular : ∀ {X Z : Type} [Fintype X] [Fintype Z] {μ : Law X} (f : X → Z → ℝ),
    (Fintype.card Z : ℝ) ≤ K^(3*D) → Bdd μ f 1 →
    ∃ ν : Law X, Change μ ν (K^(α+σ)) ∧ Scalar ν K α f ∧ Mixed ν K α f (fun _ (_ : Unit) => 1)

structure Trial (X Y : Type) [Fintype X] [Fintype Y] {J : ℕ}
    (A B : Index J → Type) [∀ j, Fintype (A j)] [∀ j, Fintype (B j)] where
  μ : Law X
  u : X → Y → ℝ
  F : ∀ j, Matrix Y (A j × B j) ℝ
  L : Index J → ℝ
  Lstar : ℝ
  s : ℝ
  H : ℝ
  R : ℝ
  K : ℝ
  D : ℝ
  β : ℝ
  α : ℝ
  σ : ℝ
  costs : Control J Lstar s H R K D β α σ
  dimY : (Fintype.card Y : ℝ) ≤ K^(3*D)
  dimA : ∀ j, (Fintype.card (A j) : ℝ) ≤ K^(3*D)
  dimB : ∀ j, (Fintype.card (B j) : ℝ) ≤ K^(3*D)
  bdd : Bdd μ u 1
  mono : Monotone L
  one : ∀ j, 1 ≤ L j
  cap : ∀ j, L j ≤ Lstar
  op : ∀ j, Op (F j) (L j)
  ext : ∀ ν : Law X, Change μ ν (K^(α+2*σ)) → ∀ j,
    External ν u (F j) (s^2/(100*(J:ℝ)^2*H^4))

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B)

def rad (q : Index J) := radius J (t.L q) t.H t.s

def level (n k : ℕ) :=
  t.s - debit J t.s - ((J:ℝ)-k)*(2*debit J t.s) + ((n:ℝ)+k-J)*credit t.H

def value (q : Index J) (b : ∀ j, A j → ℝ) (x : X) :=
  objective (t.u x) (nonlinear t.F (pos q)) (linear t.F (pos q) b)
    (fstMap A B q) (b q) t.H (t.rad q)

def wins : Prop :=
  ∃ (ν : Law X) (q : Index J) (y : X → A q → ℝ) (r : Route X Y (A q)),
    Change t.μ ν (t.K^(t.α+2*t.σ)) ∧ Bdd ν y 1 ∧ Scalar ν t.K t.α y ∧
    Mixed ν t.K t.α y (fun _ (_ : Unit) => 1) ∧
    1/400 ≤ ν.E (fun x => vnorm (y x - mean ν y)^2) ∧
    r.Valid ν t.u y t.K t.D t.H t.R ((J:ℝ)*t.L q) t.β

def actual (n : ℕ) := budget t.K t.α t.σ n

structure Active (n : ℕ) (ν : Law X) (q : Index J)
    (b : ∀ j, A j → ℝ) (f : X → Slots A B → ℝ) : Prop where
  length : J ≤ n + pos q
  spent : Change t.μ ν (t.actual n)
  centers : ∀ j, vnorm (b j) ≤ t.H
  lower : ∀ x, 0 < ν x → t.level n (pos q) ≤ t.value q b x (f x)

def ready (n : ℕ) : Prop :=
  ∃ ν q b f, t.Active n ν q b f

end Trial

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Margin
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def threshold (n : ℕ) := 10000*(n+1)

structure Margin (N K α σ : ℝ) (n : ℕ) : Prop where
  base : 2 ≤ K
  large : 2 ≤ N
  rate : 0.05 ≤ α
  rate' : α ≤ 0.2
  slack : 0 < σ
  slack' : σ ≤ 1/100
  inv : 1/σ ≤ N
  room : N^threshold n ≤ log K

namespace Margin
variable {N K α σ : ℝ} {n : ℕ} (p : Margin N K α σ n)
include p

lemma kp : 0 < K := by linarith only [p.base]
lemma k1 : 1 ≤ K := by linarith only [p.base]
lemma ap : 0 < α := by linarith only [p.rate]
lemma unit : 1 ≤ K^(α+σ) :=
  one_le_rpow p.k1 (add_pos p.ap p.slack).le

lemma slack_cost : 2 ≤ K^(σ/2) := by
  have hh := ((PowerLimit.self p.large).mul (PowerLimit.self p.large)).end_le
    (by unfold threshold; omega) p.room
  have he : 2/σ ≤ log K := by
    rw [div_eq_mul_one_div]
    exact (mul_le_mul p.large p.inv (by have := p.slack; positivity)
      (by linarith only [p.large])).trans hh
  rw [Real.rpow_def_of_pos p.kp]
  refine le_trans ?_ (Real.add_one_le_exp _)
  linarith only [(div_le_iff₀ p.slack).mp he]

lemma half_cost : K^(α+σ/2) + log 2 ≤ K^(α+σ) := by
  have hh : 1 ≤ K^(α+σ/2) :=
    Real.one_le_rpow p.k1 (by linarith only [p.ap,p.slack])
  rw [show α+σ=α+σ/2+σ/2 by ring,Real.rpow_add p.kp (α+σ/2) (σ/2)]
  linarith only [mul_le_mul_of_nonneg_left p.slack_cost (zero_le_one.trans hh),
    hh,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

lemma cost {x : ℝ} (hx : 0 < x) (hl : log x ≤ N^50) : x ≤ K^σ := by
  rw [← log_le_log_iff hx (Real.rpow_pos_of_pos p.kp _),Real.log_rpow p.kp,mul_comm]
  apply (div_le_iff₀ p.slack).mp
  rw [div_eq_mul_one_div]
  have h := (PowerLimit.self p.large).mono (by have := p.slack; positivity) p.inv
  exact (mul_le_mul_of_nonneg_right hl h.nn).trans
    (((PowerLimit.self p.large).pow 50).mul h |>.end_le (by unfold threshold; omega) p.room)

lemma reg_cost {d count : ℝ}
    (hI : PowerLimit N 30 (log (2+count))) (hd : PowerLimit N 30 (log (2*d))) :
    (2 + log (2+count) + log (2*d) + 1/(α+σ/2-α))^n ≤ log K := by
  have hs := p.slack
  have hi : PowerLimit N 1 (1/σ) := PowerLimit.basic p.large (by positivity) p.inv
  have h₂ := PowerLimit.basic p.large (by norm_num : (0:ℝ) ≤ 2) p.large
  rw [show 1/(α+σ/2-α) = 2*(1/σ) by rw [show α+σ/2-α=σ/2 by ring]; field_simp]
  exact (((h₂.add hI).add hd).add (h₂.mul hi) |>.pow n).end_le
    (by change 33*n ≤ 10000*(n+1); omega) p.room

lemma regular (hr : Regularization n) {I : Type} [Fintype I] {W : I → Type}
    [∀ i, Fintype (W i)] {d : ℝ} (hd : 1 ≤ d)
    (hI : PowerLimit N 30 (log (2+(Fintype.card I : ℝ))))
    (hd' : PowerLimit N 30 (log (2*d)))
    (hw : ∀ i, (Fintype.card (W i) : ℝ) ≤ K^d)
    (f : ∀ i, X → W i → ℝ) (hf : ∀ i, Bdd μ (f i) 1) :
    ∃ ν : Law X, Change μ ν (K^(α+σ/2)) ∧ (∀ i, Scalar ν K α (f i)) ∧
      (∀ i j, Mixed ν K α (f i) (f j)) ∧
      ∀ i, Mixed ν K α (f i) (fun _ (_ : Unit) => 1) :=
  hr p.base hd p.ap (by linarith only [p.slack]) (by linarith only [p.rate',p.slack'])
    (p.reg_cost hI hd') hw μ f (fun i x hx => (hf i x hx).trans (by norm_num))

end Margin

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Resources
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

structure Resources (J : ℕ) (L s H R K D β α σ : ℝ) (n : ℕ) : Prop where
  tariff : Tariff J L s H R
  dim : 1 ≤ D
  precision : 0 < β
  precision' : β ≤ 1/100
  base : 2 ≤ K
  rate : 0.05 ≤ α
  rate' : α ≤ 0.2
  slack : 0 < σ
  slack' : σ ≤ 1/100
  room : optSize K D J L s β σ ^ threshold n ≤ log K

lemma number {N x : ℝ} (hn : 2 ≤ N) (ha : 0 ≤ x) (hb : x ≤ 10^6) :
    PowerLimit N 20 x :=
  ⟨hn,ha,hb.trans ((by norm_num : (10:ℝ)^6 ≤ 2^20).trans
    (pow_le_pow_left₀ (by norm_num) hn 20))⟩

lemma log_bound {N x : ℝ} {i : ℕ} (h : PowerLimit N i x) (hx : 1 ≤ x) :
    PowerLimit N i (log x) :=
  h.mono (log_nonneg hx) ((log_le_sub_one_of_pos (zero_lt_one.trans_le hx)).trans
    (sub_le_self _ zero_le_one))

namespace Resources
variable {J n : ℕ} {L s H R K D β α σ : ℝ}
  (p : Resources J L s H R K D β α σ n)
include p

lemma llK : 0 ≤ log (2+log K) :=
  log_nonneg (by linarith only [log_nonneg (by linarith only [p.base] : 1 ≤ K)])
lemma lL : 0 ≤ log L := log_nonneg p.tariff.norm
lemma ls : 0 ≤ log (1/s) :=
  log_nonneg ((one_le_div p.tariff.pos).mpr (by linarith only [p.tariff.score]))
lemma lb : 0 ≤ log (1/β) :=
  log_nonneg ((one_le_div p.precision).mpr (by linarith only [p.precision']))
lemma inv : 1 ≤ 1/σ := (one_le_div p.slack).mpr (by linarith only [p.slack'])

lemma pieces : 2 ≤ (optSize K D J L s β σ) ∧ D ≤ (optSize K D J L s β σ) ∧ J+1 ≤ (optSize K D J L s β σ) ∧ log L ≤ (optSize K D J L s β σ) ∧ log (1/s) ≤ (optSize K D J L s β σ) ∧
    log (1/β) ≤ (optSize K D J L s β σ) ∧ 1/σ ≤ (optSize K D J L s β σ) := by
  unfold optSize
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;>
    linarith only [p.llK,p.lL,p.ls,p.lb,p.inv,p.tariff.jp,p.dim]

lemma large : 2 ≤ (optSize K D J L s β σ) := p.pieces.1
lemma margin : Margin (optSize K D J L s β σ) K α σ n :=
  ⟨p.base,p.large,p.rate,p.rate',p.slack,p.slack',p.pieces.2.2.2.2.2.2,p.room⟩
lemma dlim : PowerLimit (optSize K D J L s β σ) 1 D := PowerLimit.basic p.large
  (zero_le_one.trans p.dim) p.pieces.2.1
lemma jlim : PowerLimit (optSize K D J L s β σ) 1 (J+1:ℝ) := PowerLimit.basic p.large
  (by positivity) p.pieces.2.2.1
lemma llim : PowerLimit (optSize K D J L s β σ) 1 (log L) := PowerLimit.basic p.large p.lL p.pieces.2.2.2.1
lemma slim : PowerLimit (optSize K D J L s β σ) 1 (log (1/s)) := PowerLimit.basic p.large p.ls p.pieces.2.2.2.2.1
lemma blim : PowerLimit (optSize K D J L s β σ) 1 (log (1/β)) := PowerLimit.basic p.large p.lb p.pieces.2.2.2.2.2.1
lemma two : PowerLimit (optSize K D J L s β σ) 1 2 := PowerLimit.basic p.large (by norm_num) p.large

lemma logmag : PowerLimit (optSize K D J L s β σ) 23 (log (magnitude J L s)) := by
  have hs := p.tariff.pos
  have hl := p.tariff.lp
  have h₀ := number p.large (by norm_num : (0:ℝ) ≤ 10^6) (by norm_num)
  rw [magnitude,div_eq_mul_one_div,log_mul (by positivity) (by positivity),
      log_mul (by positivity) hl.ne',log_mul (by norm_num) (by positivity)]
  exact (((log_bound h₀ (by norm_num)).add (log_bound p.jlim (by simp))).add p.llim).add p.slim

lemma logh : PowerLimit (optSize K D J L s β σ) 24 (log H) := by
  have he := log_le_log p.tariff.hp p.tariff.hlim.le
  rw [log_pow] at he
  push_cast at he
  exact (p.two.mul p.logmag).mono (log_nonneg p.tariff.h_one) he

lemma logr : PowerLimit (optSize K D J L s β σ) 25 (log R) := by
  rw [p.tariff.scope,log_mul p.tariff.magp.ne' p.tariff.hp.ne']
  exact p.logmag.add p.logh

end Resources

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Prices
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Resources
variable {J n : ℕ} {L s H R K D β α σ : ℝ}
  (p : Resources J L s H R K D β α σ n)
include p

lemma logbin : log (binCost H R β) ≤ (optSize K D J L s β σ)^50 := by
  have hh := p.tariff.hp
  have hr := p.tariff.rp
  have hb := p.precision
  have hr' : 1 ≤ R := p.tariff.h_one.trans p.tariff.hr
  have hv : 1 ≤ (2*H*R)^2/β :=
    (one_le_div hb).mpr ((by linarith only [p.precision'] : β ≤ 1).trans
      (one_le_pow₀ (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) p.tariff.h_one) hr')))
  rw [binCost]
  refine (log_le_log (by positivity) (show (2*H*R)^2/β+1 ≤ 2*((2*H*R)^2/β) by linarith)).trans ?_
  rw [log_mul (by norm_num) (by positivity),div_eq_mul_one_div,
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity) hr.ne',
    log_mul (by norm_num) hh.ne']
  push_cast
  have h₂ := log_bound p.two (by norm_num)
  exact ((h₂.add ((p.two.mul ((h₂.add p.logh).add p.logr)).add p.blim)).inc (by decide)).le

lemma bin_price : log (binCost H R β) ≤ K^(α+σ) := by
  have hh := p.tariff.hp
  have hr := p.tariff.rp
  have hb := p.precision
  exact ((log_le_sub_one_of_pos (by unfold binCost; positivity : 0 < binCost H R β)).trans
    (sub_le_self _ zero_le_one)).trans
    ((p.margin.cost (by unfold binCost; positivity) p.logbin).trans
      (Real.rpow_le_rpow_of_exponent_le p.margin.k1 (by linarith only [p.rate])))

lemma ceil_price : 3*(attempts J H : ℝ) ≤ 24*H^2 := by
  unfold attempts
  push_cast
  linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ 4*H^2),p.tariff.hj,
    p.tariff.h_one,le_self_pow₀ p.tariff.h_one (by decide : 2 ≠ 0)]

lemma logattempts : log (3*(attempts J H : ℝ)) ≤ (optSize K D J L s β σ)^50 := by
  have h : (0:ℝ) < attempts J H := by
    unfold attempts
    push_cast
    linarith only [p.tariff.jp,Nat.cast_nonneg (α := ℝ) ⌈4*H^2⌉₊]
  refine (log_le_log (by positivity) p.ceil_price).trans ?_
  rw [log_mul (by norm_num) (pow_ne_zero 2 p.tariff.hp.ne'),log_pow]
  push_cast
  have h₀ := number p.large (by norm_num : (0:ℝ) ≤ 24) (by norm_num)
  exact (((log_bound h₀ (by norm_num)).add (p.two.mul p.logh)).inc (by decide)).le

lemma full_price : budget K α σ (attempts J H) ≤ K^(α+2*σ) := by
  have h : (0:ℝ) < attempts J H := by
    unfold attempts
    push_cast
    linarith only [p.tariff.jp,Nat.cast_nonneg (α := ℝ) ⌈4*H^2⌉₊]
  have hh := p.margin.cost (by positivity) p.logattempts
  rw [budget,show α+2*σ=σ+(α+σ) by ring, Real.rpow_add p.margin.kp σ (α+σ),
    ← mul_assoc,mul_comm (attempts J H : ℝ)]
  exact mul_le_mul_of_nonneg_right hh (Real.rpow_pos_of_pos p.margin.kp _).le

lemma dimension : (J:ℝ)*(2*K^(3*D)) ≤ K^(4*D) := by
  have hj : 2*(J:ℝ) ≤ K := by
    have he := (p.two.mul p.jlim).end_le (by unfold threshold; omega) p.room
    linarith only [he,log_le_sub_one_of_pos p.margin.kp]
  rw [show 4*D=D+3*D by ring,Real.rpow_add p.margin.kp D (3*D),← mul_assoc,mul_comm (J:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos p.margin.kp _).le
  exact hj.trans (Real.self_le_rpow_of_one_le p.margin.k1 p.dim)

end Resources

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Progress
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

lemma cost : Tariff J t.Lstar t.s t.H t.R := t.costs.toTariff

lemma rad_pos (q : Index J) : 0 < t.rad q := t.cost.rad_pos (t.one q)

lemma rad_low (q : Index J) : (t.rad q)⁻¹ ≤ t.R :=
  t.cost.rad_low (t.one q) (t.cap q)

lemma kp : 0 < t.K := by linarith only [t.costs.base]

lemma dimV : (Fintype.card (Slots A B) : ℝ) ≤ t.K^(4*t.D) :=
  (slot_card (Real.rpow_pos_of_pos t.kp _).le t.dimA t.dimB).trans t.costs.dimension

lemma level_zero : t.level 0 J = t.s - debit J t.s := by simp [level]

lemma level_up (n k : ℕ) : t.level (n+1) k = t.level n k + credit t.H := by
  unfold level
  push_cast
  ring

lemma level_down (n : ℕ) (hk : 1 ≤ k) :
    t.level (n+1) (k-1) = t.level n k - 2*debit J t.s := by
  unfold level
  rw [Nat.cast_sub hk]
  push_cast
  ring

lemma lower_frame :
    t.s/2 ≤ t.s - debit J t.s - ((J:ℝ)-k)*(2*debit J t.s) := by
  have hd : 20*((J:ℝ)+1)*debit J t.s = t.s := by
    rw [debit,mul_div_cancel₀ _ (by positivity)]
  nlinarith only [hd,t.cost.pos,t.cost.debit_pos,
    mul_nonneg (Nat.cast_nonneg k) t.cost.debit_pos.le,
    mul_nonneg (Nat.cast_nonneg J) t.cost.debit_pos.le]

lemma level_low (h : J ≤ n+k) : t.s/2 ≤ t.level n k := by
  have h' : (J:ℝ) ≤ n+k := by exact_mod_cast h
  exact (t.lower_frame (k := k)).trans (le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr h') (by unfold credit; positivity)))

lemma level_pos (h : J ≤ n+k) : 0 < t.level n k :=
  (half_pos t.cost.pos).trans_le (t.level_low h)

lemma level_high (k : ℕ) : 1/2 < t.level (attempts J t.H) k := by
  have hh := t.cost.hp
  have hc : 1 ≤ ((attempts J t.H : ℝ)+k-J)*credit t.H := by
    rw [credit,← mul_div_assoc,mul_one,one_le_div (by positivity)]
    unfold attempts
    push_cast
    linarith only [Nat.le_ceil (4*t.H^2),Nat.cast_nonneg (α := ℝ) k]
  unfold level
  linarith only [hc,t.lower_frame (k := k),t.cost.pos]

lemma stop : ¬ t.ready (attempts J t.H) := by
  rintro ⟨ν,q,b,f,h⟩
  obtain ⟨x,hx⟩ := ν.exists_pos
  have hu := t.bdd x (h.spent.ac _ hx)
  have hl := h.lower x hx
  exact (t.level_high (pos q)).not_ge (hl.trans ((objective_le (t.rad_pos q)).trans
    (baseline_le.trans (score_max hu _))))

end Trial

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Spent
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

lemma none_spent : Change t.μ t.μ (t.actual 0) := by
  intro x
  simp [actual,budget]

lemma spend {C : ℝ} (h : Change t.μ ν (t.actual n)) (hν : Change ν η C) (hc : C ≤ 3*(t.K^(t.α+t.σ))) :
    Change t.μ η (t.actual (n+1)) := by
  refine (h.trans hν).mono ?_
  unfold actual budget
  push_cast
  linarith only [hc]

lemma afford (h : Change t.μ ν (t.actual n)) (hn : n ≤ attempts J t.H) :
    Change t.μ ν (t.K^(t.α+2*t.σ)) :=
  h.mono ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (by linarith only [t.costs.unit_price])).trans t.costs.full_price)

lemma spent_bin (h : Change t.μ ν (t.actual n))
    (hν : Change ν η (log (binCost t.H t.R t.β))) :
    Change t.μ η (t.actual (n+1)) :=
  t.spend h hν (by linarith only [t.costs.unit_price,t.costs.bin_price])

lemma spent_regular (h : Change t.μ ν (t.actual n))
    (hν : Change ν η (log (binCost t.H t.R t.β))) {τ : Law X} (hτ : Change η τ (t.K^(t.α+t.σ))) :
    Change t.μ τ (t.actual (n+1)) :=
  t.spend h (hν.trans hτ) (by linarith only [t.costs.unit_price,t.costs.bin_price])

lemma spent_gain (h : Change t.μ ν (t.actual n))
    (hν : Change ν η (log (binCost t.H t.R t.β))) {τ ζ : Law X} (hτ : Change η τ (t.K^(t.α+t.σ)))
    (hζ : Change τ ζ (log 2)) :
    Change t.μ ζ (t.actual (n+1)) :=
  t.spend h ((hν.trans hτ).trans hζ) (by linarith only [t.costs.unit_price,
    t.costs.bin_price,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])

end Trial

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Choose
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

structure Chosen (n : ℕ) (ν η : Law X) (q : Index J)
    (b : ∀ j, A j → ℝ) (f : X → Slots A B → ℝ) (w : ℝ) : Prop where
  active : t.Active n ν q b f
  move : Change ν η (log (binCost t.H t.R t.β))
  scale : t.rad q ≤ w
  best : ∀ x, 0 < ν x → ∀ z, t.value q b x z ≤ t.value q b x (f x)
  common : ∀ x, 0 < η x → bin (t.rad q) t.β w (fstMap A B q *ᵥ f x - b q)

variable {t}

lemma Active.nonneg (h : t.Active n ν q b f) {x : X} (hx : 0 < ν x) :
    0 ≤ t.value q b x (f x) :=
  (t.level_pos h.length).le.trans (h.lower x hx)

lemma Active.bounds (h : t.Active n ν q b f) {x : X} (hx : 0 < ν x) :
    vnorm (f x) ≤ t.H ∧ vnorm (t.u x - total t.F (pos q) b (f x)) ≤ 1 :=
  objective_bounds t.cost.hp (t.rad_pos q) (t.bdd _ (h.spent.ac _ hx)) (h.nonneg hx)

lemma Active.max (h : t.Active n ν q b f) :
    ∃ g, t.Active n ν q b g ∧ ∀ x, 0 < ν x → ∀ z, t.value q b x z ≤ t.value q b x (g x) := by
  have hm (x : X) : ∃ y, 0 < ν x → ∀ z, t.value q b x z ≤ t.value q b x y := by
    by_cases hx : 0 < ν x
    · obtain ⟨y,hy⟩ := max_exists t.cost.hp (t.rad_pos q)
        (t.bdd x (h.spent.ac _ hx)) (h.nonneg hx)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun hh => False.elim (hx hh)⟩
  choose g hg using hm
  exact ⟨g,⟨h.length,h.spent,h.centers,fun x hx => (h.lower _ hx).trans (hg x hx _)⟩,hg⟩

lemma Active.choose (h : t.Active n ν q b f) :
    ∃ g η w, t.Chosen n ν η q b g w := by
  obtain ⟨g,hg,hm⟩ := h.max
  have hh : Bdd ν (fun x => fstMap A B q *ᵥ g x - b q) (2*t.H) :=
    fun x hx => departure (fst_op A B q) (hg.bounds hx).1 (h.centers q)
  obtain ⟨η,w,hη,hw,hbin⟩ := choose_bin (t.rad_pos q) (t.rad_low q) t.costs.precision hh
  exact ⟨g,η,w,hg,hη,hw,hm,hbin⟩

end Trial

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Recenter
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

namespace Chosen
variable {t} {w : ℝ} (p : t.Chosen n ν η q b f w)
include p

lemma next_norm : Bdd η (nextField (fstMap A B q) (b q) w f) 1 :=
  fun x hx => (p.common x hx).norm ((t.rad_pos q).trans_le p.scale) t.costs.precision'

lemma recentered {τ : Law X} (hτ : Change η τ (t.K^(t.α+t.σ))) (hs : 2*t.rad q < w)
    (hl : τ.E (fun x => vnorm (nextField (fstMap A B q) (b q) w f x -
      mean τ (nextField (fstMap A B q) (b q) w f))^2) < 1/400) : t.ready (n+1) := by
  have hτ' : τ.AC ν := (p.move.trans hτ).ac
  have hf : Bdd τ f t.H := fun x hx => (p.active.bounds (hτ' x hx)).1
  obtain ⟨ζ,c,hζ,hc,hg⟩ := gain (t.rad_pos q) hs (fst_op A B q) hf
    (fun x hx => p.common x (hτ.ac x hx)) hl
  have hn : J ≤ n+1+pos q := by have := p.active.length; omega
  refine ⟨ζ,q,Function.update b q c,f,hn,t.spent_gain p.active.spent p.move hτ hζ,?_,?_⟩
  · intro j
    by_cases he : j = q
    · subst j
      simpa only [Function.update_self] using hc
    · rw [Function.update_of_ne he]
      exact p.active.centers j
  · intro x hx
    have h := p.active.lower x (hτ' x (hζ.ac x hx))
    change t.level n (pos q) ≤ baseline _ (total t.F (pos q) b (f x)) _ _ - _ at h
    change t.level (n+1) (pos q) ≤
      baseline _ (total t.F (pos q) (Function.update b q c) (f x)) _ _ -
      charge _ _ (_ - Function.update b q c q)
    rw [t.level_up,recenter_total,Function.update_self]
    linarith only [h,hg x hx]

end Chosen

end Trial

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Victory
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

namespace Chosen
variable {t} {w : ℝ} (p : t.Chosen n ν η q b f w)
include p

lemma victory (hn : n < attempts J t.H) {τ : Law X}
    (hτ : Change η τ (t.K^(t.α+t.σ))) (hs : Scalar τ t.K t.α (nextField (fstMap A B q) (b q) w f))
    (hm : Mixed τ t.K t.α (nextField (fstMap A B q) (b q) w f) (fun _ (_ : Unit) => 1))
    (hl : 1/400 ≤ τ.E (fun x => vnorm ((nextField (fstMap A B q) (b q) w f) x - mean τ (nextField (fstMap A B q) (b q) w f))^2)) : t.wins := by
  have hf := (p.move.trans hτ).ac
  have hu : Bdd τ t.u 1 := fun x hx => t.bdd x (p.active.spent.ac x (hf x hx))
  have ha := one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ J by linarith only [t.cost.jp]) (t.one q)
  have hF := (linear_op t.op t.cap (pos q) t.cost.lp.le t.cost.hp.le p.active.centers).mono
    t.cost.jr
  have hg := selected_good t.costs.base t.costs.dim t.dimV t.dimY t.cost.r_large
    t.cost.h_one t.cost.hr ha (t.cost.ar (t.cap q)) (nonlinear_op t.op t.mono q) hF
    (fst_op A B q) (p.active.centers q) (t.rad_pos q) p.scale (t.rad_low q) t.costs.precision hu
    (f := f) (fun x hx => p.active.nonneg (hf x hx)) (fun x hx => p.best x (hf x hx))
    (fun x hx => p.common x (hτ.ac x hx))
  exact ⟨τ,q,(nextField (fstMap A B q) (b q) w f),_,t.afford (t.spent_regular p.active.spent p.move hτ) hn,
    fun x hx => p.next_norm x (hτ.ac _ hx),hs,hm,hl,hg.valid⟩

lemma large (hn : n < attempts J t.H) (hw : 2*t.rad q < w) : t.wins ∨ t.ready (n+1) := by
  obtain ⟨τ,hτ,hs,hm⟩ := t.costs.regular (nextField (fstMap A B q) (b q) w f) (t.dimA q) p.next_norm
  rcases le_or_gt (1/400) (τ.E (fun x => vnorm ((nextField (fstMap A B q) (b q) w f) x - mean τ (nextField (fstMap A B q) (b q) w f))^2)) with hv | hv
  · exact Or.inl (p.victory hn hτ hs hm hv)
  · exact Or.inr (p.recentered hτ hw hv)

end Chosen

end Trial

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Remove
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

namespace Chosen
variable {t} {w : ℝ} (p : t.Chosen n ν η q b f w)
include p

lemma next_length : J ≤ n+1+(pos q-1) := by
  have := p.active.length
  have := le_pos q
  omega

lemma freeze (hs : w ≤ 2*t.rad q) (x : X) (hx : 0 < η x) :
    t.level (n+1) (pos q-1) + debit J t.s ≤
      baseline (t.u x) (total t.F (pos q - 1) b (f x)) (f x) t.H := by
  have hx' := p.move.ac x hx
  obtain ⟨hf,hh⟩ := p.active.bounds hx'
  have hd := (p.common x hx).small p.scale (t.rad_pos q) hs t.costs.precision'
  have hz := freeze_bound (t.op q) hf (t.rad_pos q) hd
  have h := t.cost.drop (x := f x) (t.one q) hh hz
  have h' : t.level n (pos q) ≤ baseline (t.u x) (total t.F (pos q) b (f x)) (f x) t.H :=
    (p.active.lower _ hx').trans (objective_le (t.rad_pos q))
  rw [t.level_down n (by have := le_pos q; omega)]
  linarith only [h,h']

lemma smaller (hs : w ≤ 2*t.rad q) (hn : n < attempts J t.H) :
    2 ≤ pos q-1 := by
  by_contra hc
  have hq : pos q-1 = 1 := by have := le_pos q; omega
  have he := t.ext η (t.afford (t.spent_bin p.active.spent p.move) hn)
  have hf : Bdd η f t.H := fun x hx => (p.active.bounds (p.move.ac x hx)).1
  apply final_impossible t.cost.count t.cost.hp t.cost.pos p.active.centers hf he
  intro x hx
  have hh := (t.level_low p.next_length).trans
    ((le_add_of_nonneg_right t.cost.debit_pos.le).trans ((p.freeze hs x hx).trans baseline_le))
  rw [hq] at hh
  exact hh

lemma remove (hs : w ≤ 2*t.rad q) (hn : n < attempts J t.H) :
    t.ready (n+1) := by
  let r : Index J := ⟨⟨pos q-1,by have := pos_le q; omega⟩,p.smaller hs hn⟩
  refine ⟨η,r,b,f,p.next_length,t.spent_bin p.active.spent p.move,p.active.centers,?_⟩
  intro x hx
  have hf := (p.active.bounds (p.move.ac x hx)).1
  have hv := departure (fst_op A B r) hf (p.active.centers r)
  have hc := t.cost.charge_bound (t.rad_pos r) (t.rad_low r) hv
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hc).trans (p.freeze hs x hx))

end Chosen

end Trial

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Initial
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

lemma initial (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ)
    (ha : ∀ j, Bdd t.μ (a j) 1) (hc : ∀ j, Bdd t.μ (c j) 1)
    (hs : ∀ x, 0 < t.μ x → t.s ≤ score (t.u x) (fit t.F a c x)) :
    t.ready 0 := by
  let q : Index J := ⟨⟨J,Nat.lt_succ_self _⟩,t.cost.count⟩
  have he : pos q = J := rfl
  have hb (j : Index J) : vnorm (0 : A j → ℝ) ≤ t.H := vnorm_zero.le.trans t.cost.hp.le
  refine ⟨t.μ,q,fun _ => 0,stack a c,by rw [zero_add,he],t.none_spent,hb,?_⟩
  intro x hx
  have hh := stack_bound ha hc x hx
  have hf : vnorm (stack a c x) ≤ t.H := by
    refine le_of_sq_le_sq ?_ t.cost.hp.le
    rw [vnorm_sq]
    exact hh.trans (t.cost.hj.trans (le_self_pow₀ t.cost.h_one (by decide)))
  have hu := hs x hx
  rw [← initial_total t.F (fun _ => 0)] at hu
  rw [he,t.level_zero]
  exact t.cost.candidate _ _ (t.rad_pos q) (t.rad_low q)
    (departure (fst_op A B q) hf (hb q)) hh hu

end Trial

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Iterate
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

lemma step (hn : n < attempts J t.H) (h : t.ready n) : t.wins ∨ t.ready (n+1) := by
  obtain ⟨ν,q,b,f,h⟩ := h
  obtain ⟨g,η,w,p⟩ := h.choose
  rcases le_or_gt w (2*t.rad q) with hw|hw
  · exact Or.inr (p.remove hw hn)
  · exact p.large hn hw

lemma iterate (h : t.ready 0) : t.wins := by
  by_contra hn
  have hh (i : ℕ) (hi : i ≤ attempts J t.H) : t.ready i := by
    induction i with
    | zero => exact h
    | succ i ih => exact (t.step hi (ih (by omega))).resolve_left hn
  exact t.stop (hh _ le_rfl)

lemma solve (a : ∀ j, X → A j → ℝ) (c : ∀ j, X → B j → ℝ)
    (ha : ∀ j, Bdd t.μ (a j) 1) (hc : ∀ j, Bdd t.μ (c j) 1)
    (hs : ∀ x, 0 < t.μ x → t.s ≤ score (t.u x) (fit t.F a c x)) :
    t.wins := t.iterate (t.initial a c ha hc hs)

end Trial

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Optimize
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Resources
variable {J n : ℕ} {L s H R K D β α σ : ℝ}
  (p : Resources J L s H R K D β α σ n)
include p

lemma control (hr : Regularization n) : Control J L s H R K D β α σ := by
  refine ⟨p.tariff,p.base,p.dim,p.precision,p.precision',p.dimension,p.bin_price,p.margin.unit,
    p.full_price,?_⟩
  intro X Z _ _ μ f hz hf
  have hd : 1 ≤ 3*D := by linarith only [p.dim]
  have hI : PowerLimit (optSize K D J L s β σ) 30 (log (2+(Fintype.card Unit : ℝ))) := by
    rw [Fintype.card_unit,Nat.cast_one]
    exact (log_bound (number p.large (by norm_num) (by norm_num)) (by norm_num)).inc (by decide)
  have hd' : PowerLimit (optSize K D J L s β σ) 30 (log (2*(3*D))) := by
    have h₃ := number p.large (by norm_num : (0:ℝ)≤3) (by norm_num)
    exact (log_bound (p.two.mul (h₃.mul p.dlim)) (by linarith only [hd])).inc (by decide)
  obtain ⟨ν,hν,hs,_,hm⟩ := p.margin.regular (W := fun _ : Unit => Z) hr hd hI hd'
    (fun _ => hz) (fun _ => f) (fun _ => hf)
  exact ⟨ν,hν.mono (Real.rpow_le_rpow_of_exponent_le p.margin.k1
      (by linarith only [p.slack])),hs (),hm ()⟩

end Resources

theorem optimize_of_regular {n : ℕ} (hr : Regularization n) : Optimize (threshold n) := by
  intro X Y _ _ μ J A B _ _ u F a c L K D Lstar s β α σ hK hD hJ hL hs hs' hβ hβ' hα hα' hσ
    hσ' hlarge hY hu hA hB hl hlo hhi hop ha hc hfit he
  have p : Resources J Lstar s (penalty J Lstar s) (rangeCost J Lstar s) K D β α σ n :=
    ⟨tariff hJ hL hs hs',hD,hβ,hβ',hK,hα,hα',hσ,hσ',hlarge⟩
  let t : Trial X Y A B :=
    ⟨μ,u,F,L,Lstar,s,_,_,K,D,β,α,σ,p.control hr,hY,hA,hB,hu,hl,hlo,hhi,hop,he⟩
  exact t.solve a c ha hc hfit

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Column
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def column (U : Type) [Fintype U] : Matrix (U × U) Unit ℝ :=
  Matrix.of fun i _ => seed Unit U () i

omit [Fintype X] in
lemma column_apply (X U : Type) [Fintype U] :
    (fun _ : X => column U *ᵥ (fun _ => 1)) = seed X U := by
  ext x i
  simp [column,mulVec_apply,dotProduct,seed]

lemma column_op (hu : 0 < Fintype.card U) : Op (column U) 1 := by
  refine ⟨zero_le_one,fun v => ?_⟩
  have h : column U *ᵥ v = v () • seed Unit U () := by
    ext i
    simp [column,mulVec_apply,dotProduct,mul_comm]
  rw [h,vnorm_scale,seed_norm _ _ hu,mul_one,one_mul]
  simp [vnorm,dotProduct,← sq,Real.sqrt_sq_eq_abs]

lemma column_adm (hu : 0 < Fintype.card U) : Admissible (column U) 1 := by
  have hp : 0 < (Fintype.card U : ℝ) := Nat.cast_pos.mpr hu
  have he : √(Fintype.card U : ℝ) • tilt (column U) =
      (push fun i : U => (i,()))ᵀ := by
    ext i ⟨j,u⟩
    simp [column,seed,tilt,push,eq_comm,mul_ite,mul_inv_cancel₀ (sqrt_pos.mpr hp).ne']
  refine ⟨column_op hu,?_⟩
  rw [he]
  exact (Op.push (fun _ _ h => congrArg Prod.fst h)).transpose

lemma unit_bdd (μ : Law X) : Bdd μ (fun _ (_ : Unit) => 1) 1 :=
  signal_bdd (unitSignal μ)

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Batch
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

def programCost (M δ : ℝ) := 4*M/δ

structure Batch (K D M δ α σ : ℝ) (n : ℕ) : Prop where
  base : 2 ≤ K
  dim : 1 ≤ D
  bound : 2 ≤ M
  positive : 0 < δ
  accuracy : δ ≤ 1
  rate : 0.05 ≤ α
  rate' : α ≤ 0.2
  slack : 0 < σ
  slack' : σ ≤ 1/100
  room : (prepSize K D M δ + 1/σ)^threshold n ≤ log K

namespace Batch
variable {n : ℕ} {K D M δ α σ : ℝ} (p : Batch K D M δ α σ n)
include p

lemma kp : 0 < K := by linarith only [p.base]
lemma k1 : 1 ≤ K := by linarith only [p.base]
lemma ap : 0 < α := by linarith only [p.rate]
lemma mp : 0 < M := by linarith only [p.bound]
lemma m1 : 1 ≤ M := by linarith only [p.bound]
lemma dim5 : 1 ≤ 5*D := by linarith only [p.dim]

lemma llK : 0 ≤ log (2+log K) :=
  log_nonneg (by linarith only [log_nonneg p.k1])

lemma twoM : 2*M ≤ 2*M/δ :=
  le_div_self (by have := p.mp; positivity) p.positive p.accuracy

lemma ratio : 1 ≤ 2*M/δ := by linarith only [p.bound,p.twoM]
lemma lM : 0 ≤ log (2*M/δ) := log_nonneg p.ratio

lemma pieces : 2 ≤ (prepSize K D M δ) ∧ D ≤ (prepSize K D M δ) ∧ log (2+log K) ≤ (prepSize K D M δ) ∧ log (2*M/δ) ≤ (prepSize K D M δ) := by
  unfold prepSize
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [p.dim,p.llK,p.lM]

lemma large : 2 ≤ (prepSize K D M δ) := p.pieces.1

lemma extra : (prepSize K D M δ) ≤ (prepSize K D M δ)+1/σ := le_add_of_nonneg_right (by have := p.slack; positivity)

lemma margin : Margin ((prepSize K D M δ)+1/σ) K α σ n :=
  ⟨p.base,p.large.trans p.extra,p.rate,p.rate',p.slack,p.slack',
   le_add_of_nonneg_left (by linarith only [p.large]),p.room⟩

lemma largeP : 4*M ≤ (programCost M δ) :=
  le_div_self (by have := p.mp; positivity) p.positive p.accuracy

lemma p1 : 1 ≤ (programCost M δ) := by linarith only [p.bound,p.largeP]
lemma pp : 0 < (programCost M δ) := zero_lt_one.trans_le p.p1

lemma copies : 1 ≤ ⌈(programCost M δ)⌉₊ := Nat.one_le_cast.mp (p.p1.trans (Nat.le_ceil _))

lemma upper : (⌈(programCost M δ)⌉₊:ℝ) ≤ 2*(programCost M δ) :=
  (Nat.ceil_lt_add_one p.pp.le).le.trans (by linarith only [p.p1])

lemma dlim : PowerLimit (prepSize K D M δ) 1 D := PowerLimit.basic p.large
  (zero_le_one.trans p.dim) p.pieces.2.1
lemma llim : PowerLimit (prepSize K D M δ) 1 (log (2+log K)) := PowerLimit.basic p.large p.llK p.pieces.2.2.1
lemma ratioLimit : PowerLimit (prepSize K D M δ) 1 (log (2*M/δ)) :=
  PowerLimit.basic p.large p.lM p.pieces.2.2.2
lemma two : PowerLimit (prepSize K D M δ) 1 2 := PowerLimit.basic p.large (by norm_num) p.large
lemma log2 : PowerLimit (prepSize K D M δ) 1 (log 2) := log_bound p.two (by norm_num)
lemma logM : PowerLimit (prepSize K D M δ) 1 (log M) := p.ratioLimit.mono (log_nonneg p.m1)
  (log_le_log p.mp (by linarith only [p.twoM,p.mp]))
lemma logP : PowerLimit (prepSize K D M δ) 2 (log (programCost M δ)) := by
  rw [show (programCost M δ) = 2*(2*M/δ) by unfold programCost; ring,log_mul (by norm_num)
    (zero_lt_one.trans_le p.ratio).ne']
  exact p.log2.add p.ratioLimit

lemma logCopies : PowerLimit (prepSize K D M δ) 3 (log ⌈(programCost M δ)⌉₊) := by
  have h : (1:ℝ) ≤ ⌈(programCost M δ)⌉₊ := Nat.one_le_cast.mpr p.copies
  have he := log_le_log (zero_lt_one.trans_le h) p.upper
  rw [log_mul (by norm_num) p.pp.ne'] at he
  exact (p.log2.add p.logP).mono (log_nonneg h) he

lemma mass (hI : (Fintype.card X : ℝ) ≤ M) :
    (Fintype.card X : ℝ)*((programCost M δ)⁻¹)^2 ≤ (δ/2)^2/2 := by
  refine (mul_le_mul_of_nonneg_right hI (sq_nonneg _)).trans ?_
  have hδ := p.positive
  have hm := p.mp
  unfold programCost
  field_simp
  linarith only [p.bound]

end Batch

end LogRank.TangentOptimize
end

-- LogRank.TangentOptimize.Threshold
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}

namespace Batch
variable {n : ℕ} {K D M δ α σ : ℝ} (p : Batch K D M δ α σ n)
include p

lemma logCount {c : ℝ} (hc : 0 ≤ c) (hu : c ≤ 3*M) :
    PowerLimit ((prepSize K D M δ)+1/σ) 30 (log (2+c)) := by
  have he := log_le_log (by positivity : 0 < 2+c)
    (show 2+c ≤ (programCost M δ) by linarith only [hu,p.bound,p.largeP])
  exact ((p.logP.mono (log_nonneg (by linarith only [hc])) he).inc (by decide)).of_base p.extra

lemma logDim : PowerLimit ((prepSize K D M δ)+1/σ) 30 (log (2*(2*(programCost M δ)))) := by
  have hp := p.pp
  rw [log_mul (by norm_num) (by positivity),log_mul (by norm_num) hp.ne']
  exact ((p.log2.add (p.log2.add p.logP)).inc (by decide)).of_base p.extra

lemma logCombined :
    PowerLimit (prepSize K D M δ) 6 (log (2*(⌈(programCost M δ)⌉₊:ℝ)*M/(programCost M δ)⁻¹)) := by
  have hp := p.pp
  have hm := p.mp
  have hc : 0 < (⌈(programCost M δ)⌉₊:ℝ) := Nat.cast_pos.mpr p.copies
  rw [div_inv_eq_mul,log_mul (by positivity) hp.ne',log_mul (by positivity) hm.ne',
    log_mul (by norm_num) hc.ne']
  exact ((p.log2.add p.logCopies).add p.logM).add p.logP

lemma size_limit : PowerLimit (prepSize K D M δ) 25 (size K (5*D) α ⌈(programCost M δ)⌉₊ M (programCost M δ)⁻¹) := by
  have h₅ := number p.large (by norm_num : (0:ℝ)≤5) (by norm_num)
  have ha : PowerLimit (prepSize K D M δ) 20 (1/α) := number p.large (by have := p.ap; positivity)
    ((div_le_iff₀ p.ap).mpr (by linarith only [p.rate]))
  exact (((p.two.add (h₅.mul p.dlim)).add ha).add p.logCombined).add p.llim

lemma thresh : size K (5*D) α ⌈(programCost M δ)⌉₊ M (programCost M δ)⁻¹ ^ 256 ≤ (prepSize K D M δ)^threshold n :=
  ((p.size_limit.pow 256).inc (by change 6400 ≤ 10000*(n+1); omega)).le

lemma allowed : size K (5*D) α ⌈(programCost M δ)⌉₊ M (programCost M δ)⁻¹ ^ 256 ≤ log K :=
  p.thresh.trans ((pow_le_pow_left₀ (by linarith only [p.large]) p.extra _).trans p.room)

lemma price : exp (size K (5*D) α ⌈(programCost M δ)⌉₊ M (programCost M δ)⁻¹ ^ 256) ≤ testBound K D M δ (threshold n) :=
  Real.exp_le_exp.mpr p.thresh

lemma program_dim : K^(programCost M δ) ≤ K^(5*D*(⌈(programCost M δ)⌉₊:ℝ)) :=
  Real.rpow_le_rpow_of_exponent_le p.k1 ((Nat.le_ceil _).trans
    (le_mul_of_one_le_left (Nat.cast_nonneg _) p.dim5))

end Batch

end LogRank.TangentOptimize
end
