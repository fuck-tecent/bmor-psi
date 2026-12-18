import Conjectures.LogRank.SzQuarter.Part18

lemma szRealInv (a b : ℝ) : (a*b)⁻¹ = b⁻¹*a⁻¹ := mul_inv_rev a b

-- Adapted from Sarim Sarfraz et al., log-rank, b237825, Apache-2.0. Combined and modified.

-- LogRank.TangentBudget.Bridge
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open ScaleTransfer ScaleModel
variable {X V U : Type} [Fintype X] [Fintype V] [Fintype U]
  {μ ν : Law X} {f : X → V → ℝ} {y : X → U → ℝ}
  {p : Plan} {K C₀ C r : ℝ} {D L₀ L B U' J : ℕ}

lemma centered_formula (μ : Law X) (y : X → U → ℝ) (z : U → ℝ) :
    (μ.E fun x => vnorm (y x - z)^2) =
      (μ.E fun x => y x ⬝ᵥ y x) + z ⬝ᵥ z - 2*(μ.E fun x => y x ⬝ᵥ z) := by
  simp only [vnorm_sq,dot_sub_sq,Law.E_sub,Law.E_add,Law.E_mul_left,Law.E_const]

lemma centered_min (μ : Law X) (y : X → U → ℝ) (z : U → ℝ) :
    (μ.E fun x => vnorm (y x - mean μ y)^2) ≤ (μ.E fun x => vnorm (y x - z)^2) := by
  have h := dot_nn (mean μ y-z)
  rw [dot_sub_sq] at h
  rw [centered_formula,centered_formula,← mean_dot,← mean_dot]
  linarith only [h]

namespace Checks
variable (q : Checks p K C₀ C D L₀ L B U' J)
include q

theorem regular (hk : 2 ≤ K) (hreg : Regularization J) (hr : 0 < r)
    (hr' : r+p.σ ≤ 1) (hd : (Fintype.card V:ℝ) ≤ K^p.D₀) (hb : Bdd μ f 1) :
    ∃ ν, Change μ ν (K^(r+p.σ)) ∧ Scalar ν K r f ∧
      Mixed ν K r f (fun _ (_ : Unit) => 1) := by
  have hJ : (2 + log (2 + (Fintype.card Unit : ℝ)) + log (2*p.D₀) + 1/(r+p.σ-r))^J ≤
      log K := by
    simpa only [Fintype.card_unit,Nat.cast_one,add_sub_cancel_left] using q.regularize
  obtain ⟨ν,hν,hs,_,hl⟩ := hreg (V := fun _ : Unit => V) hk
    (by linarith [q.D₀_ge] : 1 ≤ p.D₀) hr (by linarith [q.σ_pos] : r < r+p.σ) hr' hJ
    (fun _ => hd) μ (fun _ => f) (fun _ => hb.mono (by norm_num))
  exact ⟨ν,hν,hs (),hl ()⟩

lemma variance (hk : 2 ≤ K) (hr : 0.12 ≤ r) (hn : Change μ ν 1) (hb : Bdd ν y 1)
    (hs : Scalar μ K (r-p.σ/2) y)
    (hm : Mixed μ K (r-p.σ/2) y (fun _ (_ : Unit) => 1))
    (hv : 4*p.δ^2 ≤ μ.E (fun x => vnorm (y x - mean μ y)^2)) :
    p.δ^2 ≤ ν.E (fun x => vnorm (y x - mean ν y)^2) := by
  have hz : vnorm (mean ν y) ≤ 1 := (vnorm_mean ν y).trans (ν.E_le_of_forall_le hb)
  have h₁ := q.mean_shift hk hr hn (hs _ (Op.one U).small)
  simp only [quad_one] at h₁
  have h₂ := q.mean_shift hk hr hn (tails_linear hm hz)
  have h₃ : K^(-p.σ/3) ≤ p.δ^2 := by
    have hh : 1 ≤ 10^4*(8*p.H)^2 :=
      one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by linarith [q.H_ge]))
    exact (le_mul_of_one_le_left (by positivity) hh).trans (le_min_iff.mp q.stable).1
  have he := hv.trans (centered_min μ y (mean ν y))
  rw [centered_formula] at he ⊢
  linarith only [he,h₃,(abs_le.mp h₁).1,(abs_le.mp h₂).2]

theorem restrict_image (hk : 2 ≤ K) (hr : 0.12 ≤ r) (hs : Scalar μ K r f)
    (hm : Mixed μ K r f (fun _ (_ : Unit) => 1)) (ho : Observable μ f (4*p.H) y)
    (he : μ.E (fun x => vnorm (y x)^2) ≤ 1/4)
    (hv : 4*p.δ^2 ≤ μ.E (fun x => vnorm (y x - mean μ y)^2)) :
    ∃ ν, Change μ ν 1 ∧ Bdd ν y 1 ∧ Scalar ν K (r-p.σ) y ∧
      Mixed ν K (r-p.σ) y (fun _ (_ : Unit) => 1) ∧
      p.δ^2 ≤ ν.E (fun x => vnorm (y x - mean ν y)^2) := by
  obtain ⟨ν,hn,hb⟩ := restrict_unit he
  obtain ⟨hs',hm'⟩ := q.image_bounds hk hs hm ho
  exact ⟨ν,hn,hb,fun A hA => q.recenter hk hn (hs' A hA),
    fun A hA => q.recenter hk hn (hm' A hA),q.variance hk hr hn hb hs' hm' hv⟩

theorem restrict (hk : 2 ≤ K) (hr : 0.12 ≤ r) (_hr' : r ≤ 0.20) (_hb : Bdd μ f 1)
    (hs : Scalar μ K r f) (hm : Mixed μ K r f (fun _ (_ : Unit) => 1))
    (ho : Observable μ f (4*p.H) y) (he : μ.E (fun x => vnorm (y x)^2) ≤ 1/4)
    (hv : 4*p.δ^2 ≤ μ.E (fun x => vnorm (y x - mean μ y)^2)) :
    ∃ ν, Change μ ν 1 ∧ Bdd ν y 1 ∧ Scalar ν K (r-p.σ) y ∧
      Mixed ν K (r-p.σ) y (fun _ (_ : Unit) => 1) ∧
      p.δ^2 ≤ ν.E (fun x => vnorm (y x - mean ν y)^2) :=
  q.restrict_image hk hr hs hm ho he hv

end Checks

end LogRank.TangentBudget
end

-- LogRank.TangentRun.Half
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} (t : Storage μ (fun x => coords (F x)) d)

lemma decode_half (x : X) (hx : 0 < μ x) :
    coords (F x) = (2:ℝ) • (t.A *ᵥ t.unitField 2 x) := by
  rw [Storage.unitField,Storage.read,mulVec_smul,t.recovers x hx,smul_smul,
    mul_inv_cancel₀ (by norm_num : (2:ℝ) ≠ 0),one_smul]

lemma norm_half (x : X) (hx : 0 < μ x) :
    fnorm (F x)^2 = 4 * vnorm (t.unitField 2 x)^2 := by
  rw [← coords_norm,decode_half t x hx,vnorm_scale,t.norm,abs_of_pos (by norm_num : (0:ℝ) < 2),
    mul_pow]
  norm_num

lemma mean_half :
    mean μ (fun x => coords (F x)) = (2:ℝ) • (t.A *ᵥ mean μ (t.unitField 2)) := by
  rw [mean,mean,mulVec_sum,smul_sum]
  apply sum_congr rfl
  intro x _
  rcases (μ.nn x).eq_or_lt with h|h
  · rw [← h,zero_smul,zero_smul,mulVec_zero,smul_zero]
  rw [decode_half t x h,mulVec_smul,smul_comm]

lemma centered_half (x : X) (hx : 0 < μ x) :
    fnorm (center μ F x)^2 =
      4 * vnorm (t.unitField 2 x - mean μ (t.unitField 2))^2 := by
  rw [← coords_norm,coords_center,mean_half t,decode_half t x hx,← smul_sub,← mulVec_sub,
    vnorm_scale,t.norm,abs_of_pos (by norm_num : (0:ℝ) < 2),mul_pow]
  norm_num

lemma average_half (he : μ.E (fun x => fnorm (F x)^2) ≤ 1) :
    μ.E (fun x => vnorm (t.unitField 2 x)^2) ≤ 1/4 := by
  rw [μ.E_congr (norm_half t),Law.E_mul_left] at he
  linarith only [he]

lemma variance_half {δ : ℝ} (hd : 0 ≤ δ) (ha : 8*δ ≤ a)
    (he : a^2/4 < μ.E (fun x => fnorm (center μ F x)^2)) :
    4*δ^2 ≤ μ.E (fun x => vnorm (t.unitField 2 x - mean μ (t.unitField 2))^2) := by
  rw [μ.E_congr (centered_half t),Law.E_mul_left] at he
  linarith only [he,pow_le_pow_left₀ (by positivity : 0 ≤ 8*δ) ha 2]

lemma observe_half {f : X → J → ℝ} (ho : Observable μ f (8*p.H) (fun x => coords (F x))) :
    Observable μ f (4*p.H) (t.unitField 2) := by
  obtain ⟨M,hm,he⟩ := ho
  have hg := ((Op.of_small t.small.transpose).on_left hm).scale (by norm_num : (0:ℝ) ≤ 2⁻¹)
  rw [show (2:ℝ)⁻¹ * (8*p.H) = 4*p.H by ring] at hg
  refine ⟨_,hg,fun x hx => ?_⟩
  rw [smul_mulVec,← mulVec_mulVec,he x hx]
  rfl

end LogRank.TangentRun
end

-- LogRank.TangentRun.Regular
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

def Regular (p : Plan) (K r : ℝ) (μ : Law X) (F : X → Matrix I V ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : X → J → ℝ), Bdd μ f 1 ∧ Scalar μ K r f ∧
    Mixed μ K r f (fun _ (_ : Unit) => 1) ∧ Observable μ f p.H (fun x => coords (F x))

variable (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)
include q hk

lemma regularize (hreg : Regularization J') (hr : 0 < r) (hr' : r+p.σ ≤ 1)
    {T : X → Matrix (Mono W p.n) V ℝ} (hl : l ≤ p.N*p.T)
    (h : Control p K D l P μ T) :
    ∃ ν, Shift μ ν (K^(r+p.σ)) ∧ Regular p K r ν T := by
  let t := (h.width q hk hl).storage
  have hb := t.unit_bound q.H_pos.le (h.bounded q hl)
  obtain ⟨ν,hn,hs,hm⟩ := q.regular hk hreg hr hr' (t.size.trans (total_le q hk)) hb
  have hh : Shift μ ν (K^(r+p.σ)) := hn
  refine ⟨ν,hh,t.space,t.finite,t.unitField p.H,hb.shift hh,hs,hm,?_⟩
  obtain ⟨M,hM,he⟩ := t.observe q.H_pos.le (h.bounded q hl)
  exact ⟨M,hM,fun x hx => he x (hh.support hx)⟩

lemma stability {f : X → J → ℝ} (hb : Bdd μ f 1) (hs : Scalar μ K r f) (hr : p.σ ≤ r)
    (hc : Shift μ ν (K^(r-p.σ))) (ha : 0 < a) (ha' : a ≤ 8*p.H)
    (ho : Observable μ f a (fun x => coords (F x))) :
    Stable μ ν F p.εcov := by
  have hm : 192/p.σ ≤ log K :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) q.σ_pos.le) q.log_margin
  apply stable_of_scalar ho ha hs hb hk q.σ_pos hr hm hc
  apply le_trans _ (le_trans q.stable (min_le_right _ _))
  have hp : 0 < K := by linarith
  rw [← sq,show ∀ x y : ℝ, x * (2*y) = 2*x*y from fun _ _ => by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) (pow_le_pow_left₀ ha.le ha' 2)
    (by positivity) (by norm_num)) (by positivity)

lemma Regular.stable (h : Regular p K r μ F) (hr : 0.12 ≤ r) {M : Mat V} (hm : Op M 8)
    (hn : Shift μ ν (K^(r-p.σ))) : Stable μ ν (fun x => F x * M) p.εcov := by
  obtain ⟨_,_,f,hb,hs,_,ho⟩ := h
  exact stability q hk hb hs (by linarith [q.sigma_small]) hn
    (mul_pos (by norm_num) q.H_pos) le_rfl (observe_right ho hm)

lemma Regular.unit (h : Regular p K r μ F) (hr : 0.12 ≤ r) {M : Mat V} (hm : Op M 8)
    (t : Storage μ (fun x => coords (F x * M)) d)
    (he : μ.E (fun x => fnorm (F x * M)^2) ≤ 1)
    (ha : 8*p.δ ≤ a) (hv : a^2/4 < μ.E (fun x => fnorm (center μ (fun i => F i * M) x)^2)) :
    ∃ ν, Shift μ ν 1 ∧ Bdd ν (t.unitField 2) 1 ∧ Scalar ν K (r-p.σ) (t.unitField 2) ∧
      Mixed ν K (r-p.σ) (t.unitField 2) (fun _ (_ : Unit) => 1) ∧
      p.δ^2 ≤ ν.E (fun x => vnorm (t.unitField 2 x - mean ν (t.unitField 2))^2) := by
  obtain ⟨_,_,f,_,hs,hm',ho⟩ := h
  exact q.restrict_image hk hr hs hm' (observe_half t (observe_right ho hm)) (average_half t he)
    (variance_half t q.δ_pos.le ha hv)

end LogRank.TangentRun
end

-- LogRank.TangentRun.Block
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

open TangentCoarse (rate Test levels Search)
open TangentClip
variable [DecidableEq V] {Θ : Mat V} {ht : Θ.PosSemidef}

structure Block (p : Plan) (K C : ℝ) (L B H : ℕ) {Θ : Mat V} (ht : Θ.PosSemidef)
    (μ : Law X) (F : X → Matrix I V ℝ) where
  ν : Law X
  a : ℝ
  lower : 0.10 ≤ a
  U : Type
  [marks : Fintype U]
  Y : Type
  [space : Fintype Y]
  M : Matrix (I × V) Y ℝ
  iso : ∀ v, Mᵀ *ᵥ (M *ᵥ v) = v
  small : Small M
  size : (Fintype.card Y:ℝ) ≤ K^p.D₀
  t : ℝ
  R : Mat V
  Ω : State V
  metric : Metric (weightedStack μ F) ht t R Ω
  y : X → Y → ℝ
  bounded : Bdd ν y 1
  decode : ∀ x, 0 < ν x → coords (F x * R) = (2:ℝ) • (M *ᵥ y x)
  Z : X → U × Y → ℝ
  m : ℕ
  α : ℝ
  search : Test ν y Z K p.D₀ α p.δ p.σ a C p.m₀ m L B H
  N : Mat V
  clip : Certificate ν (test M Z) Ω p.R N
  source : ∀ η, Shift ν η (K^(a-16*p.σ)) →
    Stable μ η (fun x => F x * R) p.εcov

instance {p : Plan} {K C : ℝ} {L B H : ℕ} {Θ : Mat V} {ht : Θ.PosSemidef} {μ : Law X} {F : X → Matrix I V ℝ} (obj : Block p K C L B H ht μ F) : Fintype obj.U := obj.marks
instance {p : Plan} {K C : ℝ} {L B H : ℕ} {Θ : Mat V} {ht : Θ.PosSemidef} {μ : Law X} {F : X → Matrix I V ℝ} (obj : Block p K C L B H ht μ F) : Fintype obj.Y := obj.space

namespace Block
variable (b : Block p K C L B H ht μ F)

lemma possible : p.possible B b.m := ⟨b.search.2.2.2.2.1,b.search.2.2.2.2.2.1⟩

lemma enough : K^rate ≤ (Fintype.card b.U:ℝ) := b.search.2.2.1

lemma allowed : TangentCoarse.Trial b.ν b.y b.Z K p.D₀ p.δ p.σ b.a C b.m L B H :=
  b.search.2.2.2.2.2.2.2.2

lemma test_bdd : Bdd b.ν b.Z 1 := b.search.2.2.2.2.2.2.1

lemma scalar : Scalar b.ν K (b.a-14*p.σ) b.Z := b.search.2.2.2.2.2.2.2.1

variable (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)
include q hk

lemma test_stable (hn : Shift b.ν η (K^(b.a-16*p.σ))) :
    Stable b.ν η (test b.M b.Z) p.εcov := by
  have hr : p.σ ≤ b.a-14*p.σ := by linarith [b.lower,q.sigma_small]
  have hh := hn.mono (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ K)
    (by linarith [q.σ_pos] : b.a-16*p.σ ≤ b.a-14*p.σ-p.σ))
  exact stability q hk b.test_bdd b.scalar hr hh zero_lt_one (by linarith [q.H_ge])
    (test_observable b.small _ _)

lemma trial_pairing (hr : Shift b.ν ρ (K^(b.a-17*p.σ))) :
    Pairing p K B ρ b.y b.Z (payoff b.M b.Z (fun x => F x * b.R) b.N) := by
  apply pairing q b.iso b.small (fun x hx => b.decode x (hr.support hx)) (b.test_bdd.shift hr)
    b.clip b.metric.physical
  intro η he
  apply b.source
  refine hr.step he ?_
  have h₁ := q.absorb hk (b.a-17*p.σ)
  rw [show b.a-17*p.σ+p.σ = b.a-16*p.σ by ring] at h₁
  have h₂ := rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ K)
    (by unfold rate; linarith [q.sigma_small,b.lower] : 2*rate ≤ b.a-17*p.σ)
  linarith only [h₁,h₂,rpow_pos_of_pos (by linarith : 0 < K) (b.a-17*p.σ)]

end Block

end LogRank.TangentRun
end

-- LogRank.SongBridge.Scale
noncomputable section
namespace LogRank.SongZhang.Bridge
open Finset Matrix Real
open scoped Classical Matrix

def cube (n : ℕ) : ℝ := (n:ℝ)^(1/3:ℝ)
def ell (n : ℕ) : ℝ := log (2*(n:ℝ))
def scale (n : ℕ) : ℝ := cube n * (ell n)^7
def temp (n : ℕ) : ℝ := (n:ℝ)/(1000*cube n)
def charge (C : ℝ) (n : ℕ) := C * (n:ℝ) / temp n * ell n

variable {n m : ℕ} {C : ℝ}

lemma cube_pow (n : ℕ) : (cube n)^3 = n := by
  simpa only [cube,one_div,Nat.cast_ofNat] using Real.rpow_inv_natCast_pow
    (Nat.cast_nonneg (α := ℝ) n) (by decide : (3:ℕ) ≠ 0)

lemma cube_ge (hn : 1 ≤ n) : 1 ≤ cube n :=
  Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)

lemma ell_ge (hn : 1 ≤ n) : (1:ℝ)/2 ≤ ell n := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
  norm_num at h
  exact h.trans (log_le_log (by norm_num) (by linarith))

lemma scale_pos (hn : 1 ≤ n) : 0 < scale n := by
  have hc := cube_ge hn
  have hl := ell_ge hn
  unfold scale
  exact mul_pos (by linarith) (pow_pos (by linarith) _)

lemma scale_ge (hn : 1 ≤ n) : 1 ≤ 128 * scale n := by
  have hl := ell_ge hn
  have h := pow_le_pow_left₀ (by norm_num) hl 7
  have hm := mul_le_mul (cube_ge hn) h (by norm_num) (by linarith [cube_ge hn])
  unfold scale
  linarith

lemma ell_bound (hn : 1 ≤ n) : ell n ≤ 64 * (ell n)^7 := by
  have hl := ell_ge hn
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl 6)
    (by linarith : 0 ≤ ell n)
  linarith

lemma scale_log (hn : 1 ≤ n) : ell n ≤ 64 * scale n := by
  have hl := ell_ge hn
  have h := mul_le_mul_of_nonneg_right (cube_ge hn) (by positivity : 0 ≤ (ell n)^7)
  unfold scale
  linarith only [h,ell_bound hn]

lemma scale_twice (hn : 1 ≤ n) : scale (2*n) ≤ 256 * scale n := by
  have hc := cube_ge hn
  have hl := ell_ge hn
  have he : ell (2*n) ≤ 2*ell n := by
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    have h₁ : log 2 ≤ ell n := log_le_log (by norm_num) (by linarith)
    rw [ell,Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (by positivity)]
    unfold ell at *
    linarith
  have hx : cube (2*n) ≤ 2 * cube n := by
    apply (pow_le_pow_iff_left₀ (by linarith [cube_ge (show 1 ≤ 2*n by omega)])
      (by linarith) (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow,cube_pow,cube_pow,Nat.cast_mul,Nat.cast_ofNat]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := mul_le_mul hx (pow_le_pow_left₀ (by linarith [ell_ge (show 1 ≤ 2*n by omega)]) he 7)
    (by have := ell_ge (show 1 ≤ 2*n by omega); positivity) (by linarith)
  unfold scale
  linarith only [h]

lemma scale_step (hn : 3 ≤ n) (hm : 1 ≤ m) (h : 2*m ≤ n+1) :
    scale m ≤ 9/10 * scale n := by
  have he : ell m ≤ ell n := by
    unfold ell
    exact log_le_log (by positivity) (by gcongr; omega)
  have hh : 2*(m:ℝ) ≤ n+1 := by exact_mod_cast h
  have ht : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hx : cube m ≤ 9/10 * cube n := by
    have hc := cube_ge (show 1 ≤ n by omega)
    apply (pow_le_pow_iff_left₀ (by linarith [cube_ge hm]) (by linarith)
      (by decide : (3:ℕ) ≠ 0)).mp
    rw [mul_pow,cube_pow,cube_pow]
    linarith
  rw [scale,scale,← mul_assoc]
  have hl : 0 ≤ ell m := by linarith [ell_ge hm]
  exact mul_le_mul hx (pow_le_pow_left₀ hl he _) (by positivity)
    ((show 0 ≤ cube m by linarith [cube_ge hm]).trans hx)

lemma temp_bound (hn : 10^6 ≤ n) : 1 ≤ temp n ∧ temp n ≤ n := by
  have hn' : (10:ℝ)^6 ≤ n := by exact_mod_cast hn
  have hc := cube_ge (show 1 ≤ n by omega)
  have ht : 0 < 1000 * cube n := by linarith
  unfold temp
  refine ⟨(le_div_iff₀ ht).mpr ?_,(div_le_iff₀ ht).mpr ?_⟩
  · apply (pow_le_pow_iff_left₀ (by linarith) (by positivity) (by decide : (3:ℕ) ≠ 0)).mp
    rw [one_mul,mul_pow,cube_pow]
    have h₂ := pow_le_pow_left₀ (by norm_num) hn' 2
    nlinarith [mul_le_mul_of_nonneg_left h₂ (by positivity : (0:ℝ) ≤ n)]
  · exact le_mul_of_one_le_right (by positivity) (by linarith)

lemma charge_bound (hn : 1 ≤ n) (hC : 0 ≤ C) :
    charge C n ≤ (64000*C)*scale n := by
  have h := cube_ge hn
  have hp : (0:ℝ) < n := by positivity
  have he : C * (n:ℝ) / temp n = 1000*C*cube n := by
    unfold temp
    rw [div_div_eq_mul_div]
    field_simp
  rw [charge,he,scale]
  have hc : 0 ≤ C * cube n := mul_nonneg hC (by linarith)
  linarith only [mul_le_mul_of_nonneg_left (ell_bound hn) hc]

end LogRank.SongZhang.Bridge
end

-- LogRank.SongBridge.Boxes
noncomputable section
namespace LogRank.SongZhang.Bridge
open Entropy PowersEntropy Fractional Finset Matrix Real
open scoped Classical Matrix

variable {X Y : Type} [Fintype X] [Fintype Y]

def Large (M : Matrix X Y ℝ) (p : Law X) (q : Law Y) (A : ℝ) : Prop :=
  ∃ (P : X → Prop) (Q : Y → Prop) (s : ℝ),
    (∀ x y, P x → Q y → M x y = s) ∧ exp (-A) ≤ p.prob P ∧ exp (-A) ≤ q.prob Q

def Boxes (C : ℝ) (N : ℕ) : Prop :=
  ∀ R : ℕ, N ≤ R → ∀ {X Y : Type} [Fintype X] [Fintype Y]
    (M : Matrix X Y ℝ) (p : Law X) (q : Law Y),
    M.rank ≤ 2*R → (∀ x y, M x y = -1 ∨ M x y = 1) → Large M p q (C * scale R)

private lemma sign_pos (p : Law X) (q : Law Y) (M : Matrix X Y ℝ)
    (h : ∀ x y, M x y = -1 ∨ M x y = 1) : 0 < M.rank := by
  obtain ⟨x,_⟩ := p.exists_pos
  obtain ⟨y,_⟩ := q.exists_pos
  obtain ⟨S,_,hc,hs⟩ := basis_exists M univ univ
  rw [rankOn_univ] at hc
  by_contra! he
  have hS : S = ∅ := card_eq_zero.mp (by omega)
  obtain ⟨c,ht⟩ := hs x (mem_univ _)
  have hx := ht y (mem_univ _)
  rw [hS,sum_empty] at hx
  rcases h x y with ht|ht <;> linarith

private lemma trim {μ p : Law X} {B A c : ℝ} {P : X → Prop}
    (h : exp (-B) ≤ μ.prob P) (hp : ∀ x, μ x ≤ exp c * p x) (ha : B + c ≤ A) :
    exp (-A) ≤ p.prob (fun x => P x ∧ 0 < μ x) := by
  have h₁ : μ.prob P ≤ exp c * p.prob (fun x => P x ∧ 0 < μ x) := by
    rw [Law.prob,Law.prob,mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hP : P x
    · rcases (μ.nn x).eq_or_lt with hz|hx
      · rw [ite_eq_left hP,← hz]
        simp
      rw [ite_eq_left hP,ite_eq_left ⟨hP,hx⟩]
      exact hp x
    simp [hP]
  calc
    _ ≤ exp (-B - c) := exp_le_exp.mpr (by linarith)
    _ ≤ _ := by
      rw [exp_sub,div_le_iff₀ (exp_pos _),mul_comm]
      exact h.trans h₁

theorem boxes (hr : Regularization) (hc : Gram.Rectangles) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ 3 ≤ N ∧ Boxes C N := by
  obtain ⟨c,hc₀,m₀,hreg⟩ := hr
  obtain ⟨b,hb₀,n₀,hrect⟩ := hc
  refine ⟨256*(b+64000*c),m₀+n₀+10^6,by linarith,by omega,?_⟩
  intro R hR X Y _ _ M p q hrk hm
  let n := 2*R
  have hn : 10^6 ≤ n := by unfold n; omega
  have hn' : 1 ≤ n := by omega
  obtain ⟨hV,hV'⟩ := temp_bound hn
  have prep {I J : Type} [Fintype I] [Fintype J] (T : Matrix I J ℝ) (p : Law I) (q : Law J)
      (hT : T.rank ≤ n) (ha : ∀ i j, T i j = -1 ∨ T i j = 1) :
      ∃ μ : Law I, (∀ x, μ x ≤ exp (charge c n) * p x) ∧ regular T μ (4 * temp n) := by
    obtain ⟨α,hα,a,hcard,he,hw⟩ := chart T
    have hpos : 0 < Fintype.card α := hcard.symm ▸ sign_pos p q T ha
    have hs (x : I) (i : α) : a x i = -1 ∨ a x i = 1 := by
      obtain ⟨j,hj⟩ := he x i
      rw [hj]
      exact ha x j
    obtain ⟨μ,hb,hq⟩ := hreg p a (n := n) (by unfold n; omega) (by omega)
      hpos hs hV hV'
    refine ⟨μ,hb,?_⟩
    intro ι _ _ u K hu hu'
    refine hq u ?_ hu'
    intro i
    obtain ⟨w,h⟩ := hw ι K i
    exact ⟨w,fun x hx => (hu x hx i).trans (h x)⟩
  obtain ⟨μ,hμ,hμ'⟩ := prep M p q hrk hm
  obtain ⟨ν,hν,hν'⟩ := prep Mᵀ q p (by rw [rank_transpose]; exact hrk) (fun i j => hm j i)
  have hs (x y) : (M x y)^2 = 1 := by rcases hm x y with h|h <;> rw [h] <;> norm_num
  obtain ⟨ι,hι,hd,u,v,σ,hd₀,hd₁,hσ,hσ',hu,hv,hu',hv',he⟩ := coordinates hs hμ' hν'
  obtain ⟨P,Q,s,hmono,hl⟩ := hrect n (by unfold n; omega) μ ν u v σ hd₀ (hd₁.trans hrk)
    hσ hσ' hu hv hu' hv' (fun x y => by rw [he]; exact hs _ _)
  change exp (-(b * cube n * (ell n)^7)) ≤ _ at hl
  rw [mul_assoc] at hl
  have hcost : b * scale n + charge c n ≤ 256 * (b+64000*c) * scale R := by
    have hnR : 1 ≤ R := by omega
    have he : scale n ≤ 256 * scale R := scale_twice hnR
    linarith only [charge_bound hn' (by linarith : 0 ≤ c),
      mul_le_mul_of_nonneg_left he (by linarith : 0 ≤ b+64000*c)]
  refine ⟨fun x => P x ∧ 0 < μ x,fun y => Q y ∧ 0 < ν y,s,?_,?_,?_⟩
  · intro x y hx hy
    have hh := hmono x y hx.1 hy.1
    rwa [he,anchor_eq μ x hx.2,anchor_eq ν y hy.2] at hh
  · exact trim (hl.trans (mul_le_of_le_one_right (μ.prob_nn _) (ν.prob_le_one _))) hμ hcost
  · exact trim (hl.trans (mul_le_of_le_one_left (ν.prob_nn _) (μ.prob_le_one _))) hν hcost

end LogRank.SongZhang.Bridge
end

-- LogRank.ScaleBalance.Rectangle
noncomputable section
namespace LogRank.ScaleBalance
open ScaleNuclear Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer Entropy.Law Fractional SongZhang.Bridge
variable {X Y V W : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype W]
  {p p₀ ρ : Law X} {q q₀ : Law Y} {M : Matrix X Y ℝ}
  {K L R b : ℝ} {s : X → V → ℝ} {t : Y → V → ℝ}

variable {Θ : Mat V} {c : ℝ}

theorem small_rectangle (hm : ∀ x y, (M x y)^2 = 1)
    (hs : Matched p s Θ b) (ht : Matched q t Θ b)
    (hr : Represents M p q L s t) (hl : 64 * L^2 ≤ b) (hb : 0 < b)
    (he : M.rank * exp (-b) ≤ 1/2)
    (hp : Change p₀ p c) (hq : Change q₀ q c) : Large M p₀ q₀ (c+4) := by
  obtain ⟨z,hz⟩ := q.exists_pos
  let B := univ.filter fun y => 0 < q y
  obtain ⟨S,hS,hd,hspan⟩ := basis_exists Mᵀ B univ
  have hs' (y) (hy : y ∈ S) := (mem_filter.mp (hS hy)).2
  have hc (y : Y) : ∃ d : ℝ, y ∈ S →
      p.prob (fun x => M x z * M x y ≠ d) ≤ exp (-b) := by
    by_cases hy : y ∈ S
    · obtain ⟨d,e⟩ := predict hs hb hl hm hr ht.bound z y hz (hs' y hy)
      exact ⟨d,fun _ => e⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose d hd' using hc
  have hcard : S.card ≤ M.rank := by
    rw [hd,rankOn]
    exact (rank_submatrix_le _ _ _).trans_eq (rank_transpose M)
  let A := fun x => ∀ y ∈ S, M x z * M x y = d y
  have ha : 1/2 ≤ p.prob A := simultaneous p S
    (fun y x => M x z * M x y = d y) hd'
    ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (exp_pos _).le).trans he)
  obtain ⟨a,ha'⟩ := majority p A (fun x => M x z) (fun x => hm x z)
  let P := fun x => A x ∧ 0 < p x ∧ M x z = a
  have hP : 1/4 ≤ p.prob P := by dsimp only [P]; linarith
  obtain ⟨w,hw⟩ := witness p P (by linarith)
  have hw' : M w z ≠ 0 := fun h => by simpa [h] using hm w z
  have hrow (x y) (hx : P x) (hy : 0 < q y) : M x y = M w y := by
    obtain ⟨f,hf⟩ := hspan y (mem_filter.mpr ⟨mem_univ _,hy⟩)
    change Mᵀ y x = Mᵀ y w
    rw [hf x (mem_univ _),hf w (mem_univ _)]
    refine sum_congr rfl fun i hi => congrArg (f i * ·) ?_
    rw [transpose_apply,transpose_apply]
    apply mul_left_cancel₀ hw'
    rw [hw.1 i hi,hw.2.2,← hx.2.2,hx.1 i hi]
  obtain ⟨u,hu⟩ := majority q (fun _ => True) (fun y => M w y) (hm w)
  rw [prob_true] at hu
  exact ⟨P,fun y => True ∧ 0 < q y ∧ M w y = u,u,
    fun x y hx hy => (hrow x y hx hy.2.1).trans hy.2.2,
    lift_mass hp hP,lift_mass hq (le_trans (by norm_num) hu)⟩

theorem dichotomy (hm : ∀ x y, (M x y)^2 = 1)
    (hr : (M.rank : ℝ) ≤ R) (p₀ : Law X) (q₀ : Law Y) (hb : 1 ≤ b) (hk : b^4 ≤ K)
    (he : R * exp (-b) ≤ 1/2) :
    Large M p₀ q₀ (charge K R + 4) ∨
      ∃ (p : Law X) (q : Law Y) (V : Type) (_ : Fintype V)
          (s : X → V → ℝ) (t : Y → V → ℝ) (Θ : Mat V) (L : ℝ),
        Fintype.card V ≤ M.rank ∧ 1 ≤ L ∧ b < 64 * L^2 ∧ Θ.PosSemidef ∧ Θ.trace = 1 ∧
        Represents M p q L s t ∧ Matched p s Θ b ∧ Matched q t Θ b := by
  obtain ⟨p,q,V,_,s,t,Θ,L,hd,hL,_,hΘ,hT,hr',hp,hq,hs,ht⟩ :=
    stable_factorization hm hr p₀ q₀ hb hk
  rcases le_or_gt (64 * L^2) b with hl|hl
  · exact Or.inl (small_rectangle hm hs ht hr' hl (by linarith)
      ((mul_le_mul_of_nonneg_right hr (exp_pos _).le).trans he) hp hq)
  exact Or.inr ⟨p,q,V,inferInstance,s,t,Θ,L,hd,hL,hl,hΘ,hT,hr',hs,ht⟩

end LogRank.ScaleBalance
end

-- LogRank.TangentBalance.Spec
noncomputable section
namespace LogRank.TangentBalance
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra ScaleTransfer TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

variable {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] [DecidableEq V]

structure Initial (μ : Law Y) (s : Y → V → ℝ) (ν : Law X) (t : X → V → ℝ)
    (P : Mat (V × V)) (K C : ℝ) (D L : ℕ) : Prop where
  dim : (Fintype.card V : ℝ) ≤ K^D
  s_bound : ∀ y, vnorm (s y) ≤ 2
  t_bound : ∀ x, vnorm (t x) ≤ 2
  trace : (second μ s).trace ≤ 4
  relative : ∀ η : ℝ, 0 < η → η ≤ 1 → (2+(D:ℝ)+log (2/η))^L ≤ log K →
    Relative μ s (exp (C*((D:ℝ)+1))) η
  symm : Pᵀ = P
  idem : P * P = P
  small : Small P
  vanish : ∀ x, P *ᵥ prodVec (t x) (t x) = 0
  mass : fnorm (doubleSample μ s) ≤ 9
  residual : fnorm (doubleSample μ s - doubleSample μ s * P) ≤ K^(-(1/16:ℝ))
  lower : ∀ ρ, Change ν ρ (K^(1/4:ℝ)) → 1/2 ≤ nuclear (sample ρ t * thetaRoot μ s)

def Exclude (C : ℝ) (L N : ℕ) : Prop :=
  ∀ {X Y V : Type} [Fintype X] [Fintype Y] [Fintype V] [DecidableEq V]
      {μ : Law Y} {s : Y → V → ℝ} {ν : Law X} {t : X → V → ℝ}
      {P : Mat (V × V)} {K : ℝ} {D : ℕ},
    2 ≤ K → 2 ≤ D → (2+(D:ℝ))^N ≤ log K → Initial μ s ν t P K C D L → False

def Rectangles (N : ℕ) : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {M : Matrix X Y ℝ} {K R : ℝ} {D : ℕ},
    2 ≤ K → 2 ≤ D → (2+(D:ℝ))^N ≤ log K → R ≤ K^D →
    (∀ x y, (M x y)^2 = 1) → (M.rank : ℝ) ≤ R → ∀ (p₀ : Law X) (q₀ : Law Y),
    SongZhang.Bridge.Large M p₀ q₀ (ScaleBalance.charge K R + 4)

def initialRow (W : Type) (n : ℕ) (v : V → ℝ) : Matrix (Graded W n) V ℝ :=
  Matrix.of fun i j => if i.1 = 0 then v j else 0

end LogRank.TangentBalance
end

-- LogRank.TangentRun.Prepare
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

open TangentCoarse (rate Test levels Search)
open TangentClip
variable [DecidableEq V] {Θ : Mat V} {ht : Θ.PosSemidef}

variable (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hsearch : Search C L B H)
include q hk hsearch

theorem start_test (hj : j ≤ p.N) (hw : p.Window j r)
    (h : Regular p K r μ F) {R : Mat V} {Ω : State V}
    (hm : Metric (weightedStack μ F) ht s R Ω)
    (hW : Width μ (fun x => coords (F x)) (K^p.D₀))
    (ha : 8*p.δ ≤ a) (hv : a^2/4 < μ.E (fun x => fnorm (center μ (fun i => F i * R) x)^2)) :
    ∃ b : Block p K C L B H ht μ F,
      Shift μ b.ν (1+K^(r-p.σ-p.σ)) ∧ p.Window (j+1) (b.a-18*p.σ) := by
  have hd : Width μ (fun x => coords (F x * R)) (K^p.D₀) := by
    apply (hW.map ((1 : Mat I) ⊗ₖ Rᵀ)).congr
    exact fun x _ => (coords_right _ _).symm
  let t := hd.storage
  have hr := q.window_lower hj hw
  obtain ⟨ρ,hρ,hy,hs,hl,he⟩ := h.unit q hk hr hm.bounded t hm.average ha hv
  obtain ⟨ν,u,U,hu,m,Z,hn,hT⟩ := hsearch (t.unitField 2) hk q.D₀_ge (q.search_lower hr)
    (by linarith [hw.2,q.σ_pos]) q.δ_pos q.δ_le q.σ_pos q.sigma q.m₀_pos q.degree q.search
    t.size hy hs hl he
  have hν : Shift ρ ν (K^(r-p.σ-p.σ)) := hn
  have hx := hρ.trans hν
  have hz : Bdd ν Z 1 := hT.2.2.2.2.2.2.1
  have hh (x : X) (hx : 0 < ν x) : fnorm (TangentClip.test t.A Z x) ≤ 1 := by
    rw [TangentClip.test_norm t.iso]
    exact hz x hx
  obtain ⟨N,hN⟩ := certificate hh Ω q.R_pos
  have hst (η : Law X) (hη : Shift ν η (K^(u-16*p.σ))) :
      Stable μ η (fun x => F x * R) p.εcov :=
    h.stable q hk hr hm.bounded (hx.step hη (q.block_cost hk hr hT.2.1))
  exact ⟨⟨ν,u,q.test_lower hr hT.1,U,t.space,t.A,t.iso,t.small,t.size,s,R,Ω,hm,
    t.unitField 2,hy.shift hν,fun x hx' => decode_half t x (hx.support hx'),
    Z,m,r-p.σ,hT,N,hN,hst⟩,hx,q.window_next hw hT.1 hT.2.1⟩

variable {μ₀ : Law Y} {v : Y → V → ℝ} {ν₀ : Law X} {t : X → V → ℝ}

theorem prepare (hi : TangentBalance.Initial μ₀ v ν₀ t P K C₀ D L₀)
    (hj : j ≤ p.N) (hw : p.Window j r) (hl : l ≤ p.N*p.T)
    {T : X → Matrix (Mono W p.n) V ℝ} (hc : Control p K D l P μ T)
    (h : Regular p K r μ T)
    (hn : 1/2 ≤ nuclear (weightedStack μ T * root (second_psd μ₀ v))) :
    ∃ b : Block p K C L B H (second_psd μ₀ v) μ T,
      Shift μ b.ν (1+K^(r-p.σ-p.σ)) ∧ p.Window (j+1) (b.a-18*p.σ) := by
  obtain ⟨s,A,Ω,hm,hv⟩ := TangentFront.prepare q.n_ge
    (hi.relative p.η q.η_pos q.η_le q.relative) hi.trace
    (by linarith [q.H_ge] : 1 ≤ p.H) (hc.norm q hl) hn q.accuracy hi.symm hi.mass hi.residual
    (hc.norm_bad q hl) q.projection
  exact start_test q hk hsearch hj hw h hm ((hc.width q hk hl).mono (total_le q hk))
    (by linarith only [q.signal]) hv

end LogRank.TangentRun
end

-- LogRank.TangentRun.Projection
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

variable {n : ℕ} {T : X → Matrix (Mono W n) V ℝ} {Q : Matrix I (Mono W n) ℝ}
    {A : Matrix (X × U) X ℝ} {R : Matrix (U × Mono W n) V ℝ}

lemma projection_small (U : Type) [Fintype U] (hQ : Small Q) :
    Small (Q * (old W U n)ᵀ) :=
  hQ.comp (push_small (Mono.keep_inj U)).transpose

omit [Fintype I] [Fintype V] in
lemma projection_step (s : ℝ) (Q : Matrix I (Mono W n) ℝ) (T : Matrix (Mono W n) V ℝ)
    (R : Matrix (U × Mono W n) V ℝ) :
    Q * (old W U n)ᵀ * TangentFock.step s T R = Q * T := by
  rw [Matrix.mul_assoc,step_pull]

lemma project_gram (hQ : Small Q) (R : Matrix (U × Mono W n) V ℝ) :
    Dom ((onMark U Q * R)ᵀ * (onMark U Q * R)) (Rᵀ * R) := by
  intro v
  rw [quad_gram,quad_gram,← mulVec_mulVec]
  exact mark_small U hQ _

lemma gram_lower (hQ : Small Q) (hs : 0 ≤ s) (T : Matrix (Mono W n) V ℝ) (hr : Short R) :
    Dom (Tᵀ*T + s • ((onMark U Q * R)ᵀ * (onMark U Q * R)))
      ((TangentFock.step s T R)ᵀ * TangentFock.step s T R) := by
  rw [step_gram hs T hr]
  exact (Dom.refl _).plus ((project_gram hQ R).scale hs)

lemma projection_error (hQ : Small Q) (hs : Supported ρ A)
    (he : ∀ t, 0 < ρ t → Q * T t = F t) (x : X) (R : Matrix (U × Mono W n) V ℝ) :
    fnorm (onMark U Q * R - forward A F x) ≤ fnorm (forward A T x - R) := by
  have ht : onMark U Q * forward A T x = forward A F x := by
    rw [← forward_left]
    exact hs.forward_eq he x
  rw [← ht,← Matrix.mul_sub,← fnorm_neg,← Matrix.mul_neg,neg_sub]
  exact fnorm_small_left (mark_small U hQ) _

end LogRank.TangentRun
end

-- LogRank.TangentRun.Prefix
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

open TangentCoarse (rate Test levels Search)
open TangentClip
variable [DecidableEq V] {Θ : Mat V} {ht : Θ.PosSemidef}

variable {b : Block p K C L B H ht μ F} {i : ℕ}
    {T : X → Matrix (Mono W p.n) V ℝ} {Q : Matrix I (Mono W p.n) ℝ}

structure Prefix (b : Block p K C L B H ht μ F) (P : Mat (V × V)) (l i : ℕ) (ρ : Law X)
    (T : X → Matrix (Mono W p.n) V ℝ) (Q : Matrix I (Mono W p.n) ℝ) : Prop where
  change : Shift b.ν ρ ((i:ℝ)*p.toll K)
  control : Control p K D (l+i) P ρ T
  small : Small Q
  recover : ∀ x, 0 < ρ x → Q * T x = F x
  gains : ∀ η, Shift b.ν η (K^(b.a-16*p.σ)) → (∀ x, 0 < η x → 0 < ρ x) →
    earned i p.s (nuclear (weightedStack μ F * root ht)) p.w p.R ≤
      nuclear (weightedStack η T * root ht)^2

namespace Prefix
variable (u : Prefix (D := D) b P l i ρ T Q)
    (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)

include u q hk

lemma affordable (hi : i ≤ p.T) : Shift b.ν ρ (K^(b.a-17*p.σ)) :=
  u.change.mono (q.trial_cost hk b.lower hi)

lemma gain (hi : i ≤ p.T) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (weightedStack μ F * root ht))
    {A : Matrix (X × b.U) X ℝ} (hs : Supported ρ A)
    {R : X → Matrix (b.U × Mono W p.n) V ℝ}
    (he : ∀ x, 0 < η x → p.w ≤ payoff b.M b.Z (fun t => F t * b.R) b.N A x ∧
      vnorm (action A b.y x) ≤ p.G/2 ∧ Short (R x) ∧
      fnorm (forward A T x - R x) ≤ ((p.n:ℝ)+1)*p.ε₁)
    (hη : Shift b.ν η (K^(b.a-16*p.σ))) (hρ : ∀ x, 0 < η x → 0 < ρ x) :
    earned (i+1) p.s (nuclear (weightedStack μ F * root ht)) p.w p.R ≤
      nuclear (weightedStack η (fun x => TangentFock.step p.s (T x) (R x)) * root ht)^2 := by
  have hcost := u.affordable q hk hi
  refine b.metric.increment htr hl b.clip (b.test_stable q hk hη) q.R_pos q.εcov_pos.le
    q.w_pos.le q.G_pos.le q.covariance (e := ((p.n:ℝ)+1)*p.ε₁)
    (by have := q.ε₁_pos; positivity) (by rw [← mul_assoc]; exact q.perturb)
    (D := forward A F) (B := fun x => onMark b.U Q * R x)
    ?_ ?_ ?_ q.s_pos.le ?_ (u.gains η hη hρ)
  · intro x hx
    rw [← forward_right]
    exact physical_bound b.iso (fun y hy => b.decode y (hcost.support hy)) hs (he x hx).2.1
  · intro x hx
    rw [← forward_right]
    exact (he x hx).1
  · exact fun x hx => (projection_error u.small hs u.recover x (R x)).trans (he x hx).2.2.2
  exact fun x hx => gram_lower u.small q.s_pos.le (T x) (he x hx).2.2.1

end Prefix

end LogRank.TangentRun
end

-- LogRank.TangentRun.Play
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

open TangentCoarse (rate Test levels Search)
open TangentClip
variable [DecidableEq V] {Θ : Mat V} {ht : Θ.PosSemidef}

variable {b : Block p K C L B H ht μ F} {i : ℕ}
    {T : X → Matrix (Mono W p.n) V ℝ} {Q : Matrix I (Mono W p.n) ℝ}

variable (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)
include q hk

lemma Prefix.next (u : Prefix (D := D) b P l i ρ T Q)
    (hi : i < p.T) (hslot : l + p.T ≤ p.N*p.T) (hp : Small P) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (weightedStack μ F * root ht)) :
    ∃ (τ : Law X) (T' : X → Matrix (Mono (W ⊕ b.U) p.n) V ℝ)
      (Q' : Matrix I (Mono (W ⊕ b.U) p.n) ℝ), Prefix (D := D) b P l (i+1) τ T' Q' := by
  have hr := u.affordable q hk hi.le
  obtain ⟨τ,A,R,hτ,hs,hc,he⟩ := TangentArray.trial q hk (by omega : l+i ≤ p.N*p.T)
    hp u.control b.possible b.enough b.allowed hr b.size (b.bounded.shift hr)
    (b.trial_pairing q hk hr)
  have hτρ : Shift ρ τ (p.toll K) := hτ
  refine ⟨τ,fun x => TangentFock.step p.s (T x) (R x),Q * (old W b.U p.n)ᵀ,
    u.change.step hτρ ?_,?_,projection_small b.U u.small,?_,?_⟩
  · push_cast
    exact le_of_eq (by ring)
  · rw [← Nat.add_assoc]
    exact hc
  · intro x hx
    exact (projection_step _ _ _ _).trans (u.recover x (hτρ.support hx))
  intro η hη hητ
  exact u.gain q hk hi.le htr hl hs (R := R) (fun x hx => he x (hητ x hx))
    hη (fun x hx => hτρ.support (hητ x hx))

variable {F₀ : X → Matrix (Mono W p.n) V ℝ} {g : Block p K C L B H ht μ F₀}

theorem play (hslot : l + p.T ≤ p.N*p.T)
    (hp : Small P) (htr : Θ.trace ≤ 4) (hl : 1/2 ≤ nuclear (weightedStack μ F₀ * root ht))
    (hc : Control p K D l P g.ν F₀) (hi : i ≤ p.T) :
    ∃ (W' : Type) (_ : Fintype W') (ρ : Law X) (T : X → Matrix (Mono W' p.n) V ℝ)
      (Q : Matrix (Mono W p.n) (Mono W' p.n) ℝ), Prefix (D := D) g P l i ρ T Q := by
  induction i with
  | zero =>
    refine ⟨W,inferInstance,g.ν,F₀,1,?_,hc,(Op.one _).small,?_,?_⟩
    · simpa only [Nat.cast_zero,zero_mul] using Shift.refl g.ν
    · intro x _
      exact Matrix.one_mul _
    intro η _ _
    simp only [earned,Nat.cast_zero,zero_mul]
    exact sq_nonneg _
  | succ i ih =>
    obtain ⟨W',_,ρ,T,Q,u⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨τ,T',Q',h⟩ := Prefix.next q hk u hi hslot hp htr hl
    exact ⟨W' ⊕ g.U,inferInstance,τ,T',Q',h⟩

end LogRank.TangentRun
end

-- LogRank.TangentRun.Finish
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

open TangentCoarse (rate Test levels Search)
open TangentClip
variable [DecidableEq V] {Θ : Mat V} {ht : Θ.PosSemidef}

variable (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hreg : Regularization J')
include q hk hreg

variable {F₀ : X → Matrix (Mono W p.n) V ℝ} (g : Block p K C L B H ht μ F₀)

theorem finish (hslot : l + p.T ≤ p.N*p.T) (hp : Small P) (htr : Θ.trace ≤ 4)
    (hl : 1/2 ≤ nuclear (weightedStack μ F₀ * root ht))
    (hc : Control p K D l P g.ν F₀) (hw : p.Window (j+1) (g.a-18*p.σ)) (hj : j+1 ≤ p.N) :
    ∃ (W' : Type) (_ : Fintype W') (η : Law X) (T : X → Matrix (Mono W' p.n) V ℝ),
      Control p K D (l+p.T) P η T ∧ Regular p K (g.a-18*p.σ) η T ∧
      2 * nuclear (weightedStack μ F₀ * root ht) ≤ nuclear (weightedStack η T * root ht) := by
  obtain ⟨W',_,ρ,T,Q,u⟩ := play q hk (g := g) hslot hp htr hl hc (le_refl p.T)
  obtain ⟨η,hη,hR⟩ := regularize q hk hreg
    (by linarith only [q.window_lower hj hw] : 0 < g.a-18*p.σ)
    (by linarith only [hw.2,q.sigma_small]) hslot u.control
  rw [show g.a-18*p.σ+p.σ = g.a-17*p.σ by ring] at hη
  have ht' := u.change.step hη (q.test_cost hk g.lower)
  have he := u.gains η ht' (fun _ => hη.support)
  refine ⟨W',inferInstance,η,T,u.control.shift hη,hR,?_⟩
  exact doubling q.T_pos (zero_le_one.trans q.h_ge) q.R_pos
    (ScaleNuclear.nonneg _) (ScaleNuclear.nonneg _) q.double he

end LogRank.TangentRun
end

-- LogRank.TangentFront.Start
noncomputable section
namespace LogRank.TangentFront
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower ScaleNuclear CubeJets TangentAlgebra
open TangentSeed TangentFock ScaleBalance
open Matrix Finset Real
open scoped Classical Matrix Kronecker ComplexOrder

open TangentSpan
variable {X V : Type} [Fintype X] [Fintype V] {n j : ℕ} {P : Mat (V × V)}

def start (n : ℕ) (t : X → V → ℝ) (x : X) : Matrix (Mono Empty n) V ℝ :=
  Matrix.of fun _ v => t x v

private lemma sum_empty_mono (f : Mono Empty n → ℝ) :
    ∑ i, f i = f (Mono.unit Empty n) := by
  refine sum_eq_single_of_mem _ (mem_univ _) ?_
  exact fun i _ h => (h (Mono.ext (funext fun w => w.elim))).elim

omit [Fintype X] in
lemma start_norm (n : ℕ) (t : X → V → ℝ) (x : X) :
    fnorm (start n t x) = vnorm (t x) := by
  rw [fnorm,hs2,sum_empty_mono,vnorm,dot_sq]
  rfl

lemma start_nuclear (n : ℕ) (μ : Law X) (t : X → V → ℝ) (A : Mat V) :
    nuclear (weightedStack μ (start n t) * A) = nuclear (sample μ t * A) := by
  have he : (weightedStack μ (start n t))ᵀ * weightedStack μ (start n t) =
      (sample μ t)ᵀ * sample μ t := by
    ext i j
    simp only [Matrix.mul_apply,transpose_apply,Fintype.sum_prod_type,sum_empty_mono]
    rfl
  simpa only [transpose_transpose] using product_eq he Aᵀ

omit [Fintype X] in
lemma start_bad (n : ℕ) (t : X → V → ℝ) (x : X)
    (hp : Pᵀ = P) (hv : P *ᵥ prodVec (t x) (t x) = 0) :
    bad P (start n t x) = 0 := by
  have he : (start n t x ⊗ₖ start n t x) * P = 0 := by
    ext i j
    rw [Matrix.mul_apply,Matrix.zero_apply]
    change ∑ k, prodVec (t x) (t x) k * P k j = 0
    rw [← hp] at hv
    simp_rw [mul_comm (prodVec (t x) (t x) _)]
    exact congrFun hv j
  rw [bad,sqCoeffs,Matrix.mul_assoc,he,Matrix.mul_zero]

omit [Fintype X] [Fintype V] in
lemma start_grades (n : ℕ) (t : X → V → ℝ) (x : X) (hj : 0 < j) :
    grade j (start n t x) = 0 := by
  ext i v
  simp [grade,slice_entry,Mono.deg,hj.ne]

omit [Fintype X] [Fintype V] in
lemma start_bottom (n : ℕ) (t : X → V → ℝ) (x : X) :
    grade 0 (start n t x) = start n t x := by
  ext i v
  simp [grade,slice_entry,Mono.deg]

lemma start_width (n : ℕ) (μ : Law X) (t : X → V → ℝ) :
    Width μ (fun x => coords (start n t x)) (Fintype.card V:ℝ) := by
  let A : Matrix (Mono Empty n × V) V ℝ := Matrix.of fun i v => if i.2 = v then 1 else 0
  refine ⟨V,inferInstance,A,t,le_rfl,fun x _ => ?_⟩
  funext i
  simp [mulVec_apply,dotProduct,A,coords,start]

lemma start_grade_width (n : ℕ) (μ : Law X) (t : X → V → ℝ) (j : ℕ) :
    Width μ (fun x => coords (grade j (start n t x)))
      (if j = 0 then (Fintype.card V:ℝ) else 0) := by
  cases j with
  | zero => simpa only [start_bottom,ite_true] using start_width n μ t
  | succ j =>
    refine Width.trivial _ (by simp) ?_
    exact fun x _ => by rw [start_grades _ _ _ (by omega)]; rfl

end LogRank.TangentFront
end

-- LogRank.TangentRun.Initial
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

open TangentCoarse (rate Test levels Search)
open TangentClip
variable [DecidableEq V] {Θ : Mat V} {ht : Θ.PosSemidef}

variable {μ₀ : Law Y} {v : Y → V → ℝ} {ν₀ : Law X} {t : X → V → ℝ}
    (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hreg : Regularization J')
    (hi : TangentBalance.Initial μ₀ v ν₀ t P K C₀ D L₀)

open TangentFront

def Reached (X : Type) [Fintype X] (p : Plan) (K : ℝ) (D : ℕ) (P : Mat (V × V))
    {Θ : Mat V} (ht : Θ.PosSemidef) (j : ℕ) : Prop :=
  ∃ (W : Type) (_ : Fintype W) (μ : Law X) (r : ℝ) (F : X → Matrix (Mono W p.n) V ℝ),
    p.Window j r ∧ Control p K D (j*p.T) P μ F ∧ Regular p K r μ F ∧
      (2:ℝ)^j * (1/2) ≤ nuclear (weightedStack μ F * root ht)

include q hk hi

omit q in
lemma initial_control : Control p K D 0 P ν₀ (start p.n t) := by
  refine ⟨fun j _ => ?_,fun j _ x _ => ?_,fun k _ x _ => ?_⟩
  · apply (start_grade_width p.n ν₀ t j).mono
    by_cases h : j = 0
    · subst j
      rw [cap,ite_eq_left rfl,ite_eq_left rfl,limit_zero]
      exact hi.dim.trans (pow_le_pow_right₀ (by linarith only [hk]) (Nat.le_succ _))
    rw [ite_eq_right h]
    exact cap_nonneg _ hk _ _ _
  · rw [Checks.a_initial]
    cases j with
    | zero =>
      rw [start_bottom,start_norm]
      exact (pow_le_pow_left₀ (vnorm_nn _) (hi.t_bound x) 2).trans_eq (by norm_num)
    | succ j => rw [start_grades _ _ _ (by omega),fnorm_zero.mpr rfl]; norm_num
  · rw [start_bad _ _ _ hi.symm (hi.vanish x),Checks.b_initial]
    simp [TangentFock.grade,TangentFock.slice,fnorm,hs2]

include hreg

lemma initial : Reached X p K D P (second_psd μ₀ v) 0 := by
  have hc := initial_control (p := p) hk hi
  obtain ⟨ν,hν,hr⟩ := regularize q hk hreg (by norm_num : (0:ℝ) < 0.19)
    (by linarith only [q.sigma_small]) (Nat.zero_le _) hc
  refine ⟨Empty,inferInstance,ν,0.19,start p.n t,p.window_zero,?_,hr,?_⟩
  · simpa only [zero_mul] using hc.shift hν
  rw [pow_zero,one_mul,start_nuclear]
  exact hi.lower ν (hν.mono (q.first_cost hk))

end LogRank.TangentRun
end

-- LogRank.TangentRun.Iterate
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

open TangentCoarse (rate Test levels Search)
open TangentClip
variable [DecidableEq V] {Θ : Mat V} {ht : Θ.PosSemidef}

variable {μ₀ : Law Y} {v : Y → V → ℝ} {ν₀ : Law X} {t : X → V → ℝ}
    (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K) (hreg : Regularization J')
    (hi : TangentBalance.Initial μ₀ v ν₀ t P K C₀ D L₀)

variable (hsearch : Search C L B H)
include q hk hreg hi hsearch

theorem run_blocks (hj : j ≤ p.N) : Reached X p K D P (second_psd μ₀ v) j := by
  induction j with
  | zero => exact initial q hk hreg hi
  | succ j ih =>
    have hj' : j ≤ p.N := by omega
    obtain ⟨W,_,μ,r,F,hw,hc,hr,hn⟩ := ih hj'
    have hl : 1/2 ≤ nuclear (weightedStack μ F * root (second_psd μ₀ v)) :=
      (le_mul_of_one_le_left (by norm_num : (0:ℝ) ≤ 1/2) (one_le_pow₀
        (by norm_num : (1:ℝ) ≤ 2))).trans hn
    obtain ⟨g,hν,hg⟩ := TangentRun.prepare q hk hsearch hi hj' hw
      (Nat.mul_le_mul_right _ hj') hc hr hl
    have hslot : j*p.T+p.T ≤ p.N*p.T := by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ hj
    obtain ⟨W',_,η,T,ht,hR,hg'⟩ := finish q hk hreg g hslot hi.small hi.trace hl
      (hc.shift hν) hg hj
    refine ⟨W',inferInstance,η,g.a-18*p.σ,T,hg,?_,hR,?_⟩
    · rw [Nat.succ_mul]
      exact ht
    rw [pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left hn (by norm_num)).trans hg'

theorem impossible : False := by
  obtain ⟨W,_,μ,r,F,_,hc,_,hn⟩ := run_blocks q hk hreg hi hsearch (le_refl p.N)
  have hw := stack_le q.H_pos.le (hc.norm q le_rfl)
  have hm := root_bound (second_psd μ₀ v) hi.trace
  apply (not_le.mpr q.stop)
  exact hn.trans ((schatten' _ _).trans ((mul_le_mul hw hm (fnorm_nn _) q.H_pos.le).trans_eq
    (mul_comm _ _)))

end LogRank.TangentRun
end

-- LogRank.TangentBudget.Threshold
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter

structure Regime where
  K : ℝ
  D : ℕ
  two : 2 ≤ K
  dim : 2 ≤ D

namespace Regime
variable (q : Regime)

lemma one : 1 ≤ q.K := by linarith [q.two]
lemma pos : 0 < q.K := zero_lt_one.trans_le q.one
lemma cast : (2:ℝ) ≤ q.D := by exact_mod_cast q.dim
lemma log_nn : 0 ≤ log q.K := log_nonneg q.one
lemma loglog_nn : 0 ≤ log (2+log q.K) := log_nonneg (by linarith [q.log_nn])

def size : ℝ := (2+(q.D:ℝ)) + log (2+log q.K)

lemma size_ge : 4 ≤ q.size := by unfold size; linarith [q.loglog_nn,q.cast]
lemma size_one : 1 ≤ q.size := by linarith [q.size_ge]

lemma reach {i j : ℕ} (h : i ≤ j) (hb : (2+(q.D:ℝ))^j ≤ log q.K) :
    (2+(q.D:ℝ))^i ≤ log q.K :=
  (pow_le_pow_right₀ (by linarith [q.cast]) h).trans hb

end Regime

def large : Filter Regime where
  sets := {S | ∃ n : ℕ, ∀ q : Regime, (2+(q.D:ℝ))^n ≤ log q.K → q ∈ S}
  univ_sets := ⟨0,fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨n,h⟩ hs
    exact ⟨n,fun q hq => hs (h q hq)⟩
  inter_sets := by
    rintro _ _ ⟨n,h⟩ ⟨m,g⟩
    exact ⟨n+m,fun q hq =>
      ⟨h q (q.reach (Nat.le_add_right _ _) hq),g q (q.reach (Nat.le_add_left _ _) hq)⟩⟩

lemma large_iff {P : Regime → Prop} :
    (∀ᶠ q in large, P q) ↔ ∃ n : ℕ, ∀ q : Regime, (2+(q.D:ℝ))^n ≤ log q.K → P q := Iff.rfl

lemma large_dim (n : ℕ) : ∀ᶠ q in large, (2+(q.D:ℝ))^n ≤ log q.K :=
  large_iff.mpr ⟨n,fun _ h => h⟩

lemma large_const (c : ℝ) : ∀ᶠ q in large, c ≤ log q.K := by
  refine (large_dim ⌈c⌉₊).mono fun q hq => (Nat.le_ceil c).trans ?_
  have ht : (⌈c⌉₊:ℝ) ≤ (2:ℝ)^⌈c⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  exact ht.trans ((pow_le_pow_left₀ (by norm_num) (by simp) _).trans hq)

lemma large_loglog (n : ℕ) : ∀ᶠ q in large, (2*log (2+log q.K))^n ≤ log q.K := by
  let f := ((n*2).factorial:ℝ)
  have hf : 0 < f := Nat.cast_pos.mpr (Nat.factorial_pos _)
  filter_upwards [large_const 2,large_const (((2:ℝ)^n)^2 * 2*f)] with q hq h
  let z := log (2+log q.K)
  have hz : 0 ≤ z := q.loglog_nn
  have he := pow_div_factorial_le_exp z hz (n*2)
  rw [pow_mul,show exp z = 2+log q.K from exp_log (by linarith)] at he
  have he' : (z^n)^2 ≤ (2+log q.K)*f := (div_le_iff₀ hf).mp he
  apply le_of_sq_le_sq _ q.log_nn
  calc
    _ = ((2:ℝ)^n)^2 * (z^n)^2 := by rw [mul_pow,mul_pow]
    _ ≤ ((2:ℝ)^n)^2 * (2*log q.K*f) := by gcongr; exact he'.trans (by gcongr; linarith)
    _ = (((2:ℝ)^n)^2 * 2*f) * log q.K := by ring
    _ ≤ _ := by rw [sq (log _)]; exact mul_le_mul_of_nonneg_right h q.log_nn

lemma large_size (n : ℕ) : ∀ᶠ q in large, q.size^n ≤ log q.K := by
  filter_upwards [large_dim (2*n),large_loglog n] with q hd hl
  unfold Regime.size
  rcases le_total (2+(q.D:ℝ)) (log (2+log q.K)) with h|h
  · exact (pow_le_pow_left₀ (by linarith [q.cast]) (by linarith) n).trans hl
  rw [pow_mul] at hd
  exact (pow_le_pow_left₀ (by linarith [q.cast,q.loglog_nn]) (by nlinarith [q.cast]) n).trans hd

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Growth
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter

structure Poly (f : Regime → ℝ) : Prop where
  nn : ∀ q, 0 ≤ f q
  bound : ∃ n : ℕ, ∀ q, f q ≤ q.size^n

structure Moderate (f : Regime → ℝ) : Prop where
  ge : ∀ q, 1 ≤ f q
  cost : Poly (fun q => log (f q))

variable {f g : Regime → ℝ} {k : Regime → ℕ} {a : ℝ}

namespace Poly

lemma cnst (ha : 0 ≤ a) : Poly (fun _ => a) := by
  refine ⟨fun _ => ha,⌈a⌉₊,fun q => (Nat.le_ceil a).trans ?_⟩
  have h : (⌈a⌉₊:ℝ) ≤ (2:ℝ)^⌈a⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h.trans (pow_le_pow_left₀ (by norm_num) (by linarith [q.size_ge]) _)

lemma le (h : Poly g) (hf : ∀ q, 0 ≤ f q) (hfg : ∀ q, f q ≤ g q) : Poly f := by
  obtain ⟨n,hn⟩ := h.bound
  exact ⟨hf,n,fun q => (hfg q).trans (hn q)⟩

lemma dim : Poly (fun q => (q.D:ℝ)) :=
  ⟨fun _ => by positivity,1,fun q => by
    rw [pow_one]; unfold Regime.size; linarith [q.loglog_nn]⟩

lemma loglog : Poly (fun q => log (2+log q.K)) :=
  ⟨Regime.loglog_nn,1,fun q => by rw [pow_one]; unfold Regime.size; linarith [q.cast]⟩

lemma add (hf : Poly f) (hg : Poly g) : Poly (fun q => f q + g q) := by
  obtain ⟨n,hn⟩ := hf.bound
  obtain ⟨m,hm⟩ := hg.bound
  refine ⟨fun q => add_nonneg (hf.nn q) (hg.nn q),n+m+1,fun q => ?_⟩
  have h₁ := (hn q).trans (pow_le_pow_right₀ q.size_one (Nat.le_add_right n m))
  have h₂ := (hm q).trans (pow_le_pow_right₀ q.size_one (Nat.le_add_left m n))
  rw [pow_succ]
  nlinarith only [h₁,h₂,q.size_ge,one_le_pow₀ (n := n+m) q.size_one]

lemma mul (hf : Poly f) (hg : Poly g) : Poly (fun q => f q * g q) := by
  obtain ⟨n,hn⟩ := hf.bound
  obtain ⟨m,hm⟩ := hg.bound
  exact ⟨fun q => mul_nonneg (hf.nn q) (hg.nn q),n+m,fun q =>
    (mul_le_mul (hn q) (hm q) (hg.nn q) ((hf.nn q).trans (hn q))).trans_eq
      (pow_add _ _ _).symm⟩

lemma pow (h : Poly f) (n : ℕ) : Poly (fun q => f q ^ n) := by
  obtain ⟨m,hm⟩ := h.bound
  exact ⟨fun q => pow_nonneg (h.nn q) _,m*n,fun q =>
    (pow_le_pow_left₀ (h.nn q) (hm q) n).trans_eq (pow_mul _ _ _).symm⟩

lemma div (h : Poly f) (ha : 0 ≤ a) : Poly (fun q => f q / a) := by
  simpa only [div_eq_mul_inv] using h.mul (cnst (inv_nonneg.mpr ha))

lemma ceil (h : Poly f) : Poly (fun q => (⌈f q⌉₊:ℝ)) :=
  (h.add (cnst zero_le_one)).le (fun _ => by positivity)
    (fun q => (Nat.ceil_lt_add_one (h.nn q)).le)

lemma logarithm (h : Poly f) (h₁ : ∀ q, 1 ≤ f q) : Poly (fun q => log (f q)) :=
  h.le (fun q => log_nonneg (h₁ q)) fun q =>
    (log_le_sub_one_of_pos (zero_lt_one.trans_le (h₁ q))).trans (sub_le_self _ zero_le_one)

lemma moderate (hf : Poly f) (h₁ : ∀ q, 1 ≤ f q) : Moderate f :=
  ⟨h₁,hf.logarithm h₁⟩

lemma exponential (h : Poly f) : Moderate (fun q => exp (f q)) :=
  ⟨fun q => one_le_exp_iff.mpr (h.nn q),by simpa only [log_exp] using h⟩

lemma room (h : Poly f) : ∀ᶠ q in large, f q ≤ log q.K := by
  obtain ⟨n,hn⟩ := h.bound
  exact (large_size n).mono fun q ht => (hn q).trans ht

end Poly

namespace Moderate

lemma pos (h : Moderate f) (q : Regime) : 0 < f q := zero_lt_one.trans_le (h.ge q)

lemma cnst (ha : 1 ≤ a) : Moderate (fun _ => a) :=
  (Poly.cnst (zero_le_one.trans ha)).moderate fun _ => ha

lemma le (h : Moderate g) (hf : ∀ q, 1 ≤ f q) (hfg : ∀ q, f q ≤ g q) : Moderate f :=
  ⟨hf,h.cost.le (fun q => log_nonneg (hf q))
    (fun q => log_le_log (zero_lt_one.trans_le (hf q)) (hfg q))⟩

lemma mul (hf : Moderate f) (hg : Moderate g) : Moderate (fun q => f q * g q) := by
  refine ⟨fun q => one_le_mul_of_one_le_of_one_le (hf.ge q) (hg.ge q),?_⟩
  simp only [log_mul (hf.pos _).ne' (hg.pos _).ne']
  exact hf.cost.add hg.cost

lemma add (hf : Moderate f) (hg : Moderate g) : Moderate (fun q => f q + g q) := by
  refine ((cnst (by norm_num : (1:ℝ) ≤ 2)).mul (hf.mul hg)).le
    (fun q => (hf.ge q).trans (le_add_of_nonneg_right (hg.pos _).le)) ?_
  intro q
  linarith only [le_mul_of_one_le_left (hg.pos q).le (hf.ge q),
    le_mul_of_one_le_right (hf.pos q).le (hg.ge q)]

lemma ceil (h : Moderate f) : Moderate (fun q => (⌈f q⌉₊:ℝ)) :=
  (h.add (cnst le_rfl)).le (fun q => (h.ge q).trans (Nat.le_ceil _))
    (fun q => (Nat.ceil_lt_add_one (h.pos q).le).le)

lemma power (hf : Moderate f) (hk : Poly (fun q => (k q:ℝ))) :
    Moderate (fun q => f q ^ k q) := by
  refine ⟨fun q => one_le_pow₀ (hf.ge q),?_⟩
  simp only [log_pow]
  exact hk.mul hf.cost

lemma pow (hf : Moderate f) (n : ℕ) : Moderate (fun q => f q ^ n) :=
  hf.power (k := fun _ => n) (Poly.cnst (by positivity))

lemma rpow (hf : Moderate f) (hg : Poly g) : Moderate (fun q => f q ^ g q) := by
  refine ⟨fun q => one_le_rpow (hf.ge q) (hg.nn q),?_⟩
  simp only [log_rpow (hf.pos _)]
  exact hg.mul hf.cost

lemma room (h : Moderate f) (ha : 0 < a) : ∀ᶠ q in large, f q ≤ q.K^a := by
  filter_upwards [(h.cost.div ha.le).room] with q hq
  rw [← log_le_log_iff (h.pos q) (rpow_pos_of_pos q.pos _),log_rpow q.pos,mul_comm]
  exact (div_le_iff₀ ha).mp hq

lemma narrow (h : Moderate f) (hg : Poly g) (hp : ∀ q, 0 < g q) :
    ∀ᶠ q in large, f q ≤ q.K^(g q)⁻¹ := by
  filter_upwards [(h.cost.mul hg).room] with q hq
  rw [← log_le_log_iff (h.pos q) (rpow_pos_of_pos q.pos _),log_rpow q.pos,mul_comm,
    ← div_eq_mul_inv,le_div_iff₀ (hp q)]
  exact hq

end Moderate

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Design
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Regime

def grade (q : Regime) := 2000 + 2000*q.D
lemma grade_eq (q : Regime) : q.grade = 2000*(q.D+1) := by unfold grade; ring
def width (q : Regime) := 20*((q.D:ℝ)+1)
def label (q : Regime) := (q.grade:ℝ)+1

end Regime

structure Rates where
  C₀ : ℝ
  C : ℝ
  B : ℕ
  U : ℕ
  hc₀ : 1 ≤ C₀
  hc : 1 ≤ C

namespace Rates

variable (c : Rates) (q : Regime)

def coefficient := exp (c.C₀*((q.D:ℝ)+1))
def loss := (residualGain q.grade (c.coefficient q))⁻¹
def delta := (8*c.loss q)⁻¹
def size := TangentCoarse.size q.K q.width (c.delta q)

def W := 8*exp (c.size q ^ c.B)
def G₀ := growth c.C (5*q.width) rate
def G := (10^6*q.label*(2+q.width)^c.B*c.G₀ q*c.W q)^8
def R := 16*c.G₀ q*c.W q
def h := (8*c.R q*c.W q)^2

def radius := 64+(q.grade:ℝ)+log (c.h q)+2*log (c.G q)
def N := ⌈c.radius q ^ 3⌉₊
def height := 1+(c.N q:ℝ)*c.h q*c.G q^2
def H := 2*q.label*c.height q ^ q.grade
def C₃ := (100*q.label*2^q.grade*c.G q)^20
def gap := 10^5*((levels q.width:ℝ)+2)*((c.N q:ℝ)+1)

def Y := 8*c.H q^2*c.loss q
def Z := 128*c.loss q
def cov := c.R q*c.G q
def shift := (c.N q:ℝ)*c.h q*c.C₃ q
def spread :=
  (2*(q.grade:ℝ)+1)^2 * c.shift q * c.H q^4 * (1+c.shift q)^(2*q.grade)
def P := 16*c.R q*q.label*c.W q*c.spread q*c.Z q^2

def T := ⌈c.h q*c.P q⌉₊
def first := ⌈exp (c.size q ^ c.U) * c.P q^3⌉₊
def last := (c.first q:ℝ)^(ratio q.width ^ c.B)
def fine := 8*c.W q*c.G q*c.H q*c.P q*c.last q

def plan : Plan where
  n := q.grade
  N := c.N q
  T := c.T q
  m₀ := c.first q
  D₀ := q.width
  G := c.G q
  G₀ := c.G₀ q
  H := c.H q
  R := c.R q
  w := (c.W q)⁻¹
  h := c.h q
  σ := (c.gap q)⁻¹
  δ := c.delta q
  η := (c.Y q)⁻¹
  ζ := (c.Z q)⁻¹
  ε₁ := (c.P q)⁻¹
  εcov := (c.cov q)⁻¹
  ε := (c.fine q)⁻¹

end Rates

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Base
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Regime

lemma grade_poly : Poly (fun q => (q.grade:ℝ)) := by
  simp only [grade_eq,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact (Poly.cnst (by norm_num)).mul (Poly.dim.add (Poly.cnst (by norm_num)))

lemma width_poly : Poly width :=
  (Poly.cnst (by norm_num)).mul (Poly.dim.add (Poly.cnst (by norm_num)))

lemma label_poly : Poly label := grade_poly.add (Poly.cnst (by norm_num))

lemma label_mod : Moderate label := label_poly.moderate fun _ => by simp [label]

lemma label_ge (q : Regime) : 1 ≤ q.label := label_mod.ge q
lemma width_ge (q : Regime) : 2 ≤ q.width := by unfold width; linarith [q.cast]
lemma grade_ge (q : Regime) : 1 ≤ q.grade := by unfold grade; omega

lemma double_mod : Moderate (fun q => 2*(q.grade:ℝ)+1) :=
  (((Poly.cnst (by norm_num)).mul grade_poly).add (Poly.cnst (by norm_num))).moderate
    fun _ => by simp

lemma ratio_poly : Poly (fun q => ratio q.width) :=
  (Poly.cnst (by norm_num)).add (width_poly.div (by norm_num [rate]))

lemma ratio_ge (q : Regime) : 1 ≤ ratio q.width := by
  unfold TangentCoarse.ratio rate
  linarith [q.width_ge]

lemma levels_poly : Poly (fun q => (levels q.width:ℝ)) := by
  have h := ((Poly.cnst (by norm_num : (0:ℝ) ≤ 100)).mul ratio_poly).logarithm
    (fun q => by linarith [q.ratio_ge])
  simp only [levels,Nat.cast_add,Nat.cast_ofNat]
  exact (Poly.cnst (by norm_num)).add (h.div (log_nonneg (by norm_num))).ceil

end Regime

namespace Rates
variable (c : Rates)

lemma coefficient_mod : Moderate c.coefficient :=
  ((Poly.cnst (zero_le_one.trans c.hc₀)).mul (Poly.dim.add (Poly.cnst zero_le_one))).exponential

lemma loss_mod : Moderate c.loss := by
  have hl : ∀ q, 1 ≤ c.loss q := fun q =>
    (one_le_inv₀ (residualGain_pos _ _)).mpr (residualGain_le_one _ _)
  have hm := ((Moderate.cnst (by norm_num : (1:ℝ) ≤ 2)).mul c.coefficient_mod).mul
    Regime.label_mod
  refine ⟨hl,(((Poly.cnst (by norm_num : (0:ℝ) ≤ 50000)).mul
    (Regime.label_poly.pow 3)).mul hm.cost).le (fun q => log_nonneg (hl q)) ?_⟩
  intro q
  apply le_trans _ (residualGain_cost q.grade (c.coefficient_mod.ge q))
  apply log_le_log (zero_lt_one.trans_le (hl q))
  unfold loss
  rw [div_eq_mul_inv]
  exact le_mul_of_one_le_left (inv_nonneg.mpr (residualGain_pos _ _).le) (by norm_num)

lemma delta_mod : Moderate (fun q => 8*c.loss q) :=
  (Moderate.cnst (by norm_num)).mul c.loss_mod

lemma delta_pos (q : Regime) : 0 < c.delta q := inv_pos.mpr (c.delta_mod.pos q)

lemma delta_le (q : Regime) : c.delta q ≤ 1/4 := by
  unfold delta
  rw [← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [c.loss_mod.ge q])

lemma size_poly : Poly c.size := by
  unfold size
  simp only [TangentCoarse.size,delta,div_inv_eq_mul]
  exact (Regime.width_poly.add Poly.loglog).add
    ((Moderate.cnst (by norm_num)).mul c.delta_mod).cost

lemma W_mod : Moderate c.W :=
  (Moderate.cnst (by norm_num)).mul (c.size_poly.pow c.B).exponential

lemma W_ge (q : Regime) : 8 ≤ c.W q :=
  le_mul_of_one_le_right (by norm_num) ((c.size_poly.pow c.B).exponential.ge q)

lemma G₀_mod : Moderate c.G₀ :=
  (Moderate.cnst (by norm_num)).mul
    (((Poly.cnst (zero_le_one.trans c.hc)).mul
      (((Poly.cnst (by norm_num)).mul Regime.width_poly).add (Poly.cnst zero_le_one))).div
        (by norm_num [rate])).exponential

lemma naming_mod : Moderate (fun q => (2+q.width)^c.B) :=
  (((Poly.cnst (by norm_num)).add Regime.width_poly).moderate
    fun q => by linarith [q.width_ge]).pow c.B

lemma G_mod : Moderate c.G :=
  (((((Moderate.cnst (by norm_num)).mul Regime.label_mod).mul c.naming_mod).mul c.G₀_mod).mul
    c.W_mod).pow 8

lemma R_mod : Moderate c.R :=
  ((Moderate.cnst (by norm_num)).mul c.G₀_mod).mul c.W_mod

lemma h_mod : Moderate c.h :=
  (((Moderate.cnst (by norm_num)).mul c.R_mod).mul c.W_mod).pow 2

lemma radius_poly : Poly c.radius :=
  (((Poly.cnst (by norm_num)).add Regime.grade_poly).add c.h_mod.cost).add
    ((Poly.cnst (by norm_num)).mul c.G_mod.cost)

lemma radius_ge (q : Regime) : 64 ≤ c.radius q := by
  unfold radius
  linarith only [c.h_mod.cost.nn q,c.G_mod.cost.nn q,Nat.cast_nonneg (α := ℝ) q.grade]

lemma N_poly : Poly (fun q => (c.N q:ℝ)) := (c.radius_poly.pow 3).ceil

lemma N_mod : Moderate (fun q => (c.N q:ℝ)) :=
  c.N_poly.moderate fun q =>
    (one_le_pow₀ (by linarith [c.radius_ge q] : 1 ≤ c.radius q)).trans (Nat.le_ceil _)

end Rates

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Factors
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Rates
variable (c : Rates)

lemma height_mod : Moderate c.height :=
  (Moderate.cnst le_rfl).add ((c.N_mod.mul c.h_mod).mul (c.G_mod.pow 2))

lemma H_mod : Moderate c.H :=
  ((Moderate.cnst (by norm_num)).mul Regime.label_mod).mul
    (c.height_mod.power Regime.grade_poly)

lemma H_ge (q : Regime) : 2 ≤ c.H q :=
  le_trans (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2) q.label_ge)
    (le_mul_of_one_le_right (mul_nonneg (by norm_num) (zero_le_one.trans q.label_ge))
      (one_le_pow₀ (c.height_mod.ge q)))

lemma C₃_mod : Moderate c.C₃ :=
  ((((Moderate.cnst (by norm_num)).mul Regime.label_mod).mul
    ((Moderate.cnst (by norm_num)).power Regime.grade_poly)).mul c.G_mod).pow 20

lemma gap_poly : Poly c.gap :=
  ((Poly.cnst (by norm_num)).mul (Regime.levels_poly.add (Poly.cnst (by norm_num)))).mul
    (c.N_poly.add (Poly.cnst zero_le_one))

lemma gap_ge (q : Regime) : 1 ≤ c.gap q := by
  unfold gap
  have h := Nat.cast_nonneg (α := ℝ) (levels q.width)
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (by linarith)) (by simp)

lemma gap_pos (q : Regime) : 0 < c.gap q := zero_lt_one.trans_le (c.gap_ge q)

lemma Y_mod : Moderate c.Y :=
  ((Moderate.cnst (by norm_num)).mul (c.H_mod.pow 2)).mul c.loss_mod

lemma Z_mod : Moderate c.Z := (Moderate.cnst (by norm_num)).mul c.loss_mod

lemma cov_mod : Moderate c.cov := c.R_mod.mul c.G_mod

lemma shift_mod : Moderate c.shift := (c.N_mod.mul c.h_mod).mul c.C₃_mod

lemma spread_mod : Moderate c.spread :=
  (((Regime.double_mod.pow 2).mul c.shift_mod).mul (c.H_mod.pow 4)).mul
    (((Moderate.cnst le_rfl).add c.shift_mod).power (k := fun q => 2*q.grade)
      (by simp only [Nat.cast_mul,Nat.cast_ofNat]
          exact (Poly.cnst (by norm_num)).mul Regime.grade_poly))

lemma P_mod : Moderate c.P :=
  (((((Moderate.cnst (by norm_num)).mul c.R_mod).mul Regime.label_mod).mul c.W_mod).mul
    c.spread_mod).mul (c.Z_mod.pow 2)

lemma T_mod : Moderate (fun q => (c.T q:ℝ)) := (c.h_mod.mul c.P_mod).ceil

lemma first_mod : Moderate (fun q => (c.first q:ℝ)) :=
  ((c.size_poly.pow c.U).exponential.mul (c.P_mod.pow 3)).ceil

lemma last_mod : Moderate c.last :=
  c.first_mod.rpow (Regime.ratio_poly.pow c.B)

lemma fine_mod : Moderate c.fine :=
  (((((Moderate.cnst (by norm_num)).mul c.W_mod).mul c.G_mod).mul c.H_mod).mul
    c.P_mod).mul c.last_mod

lemma N_pos (q : Regime) : 1 ≤ c.N q := by exact_mod_cast c.N_mod.ge q
lemma T_pos (q : Regime) : 1 ≤ c.T q := by exact_mod_cast c.T_mod.ge q
lemma first_pos (q : Regime) : 1 ≤ c.first q := by exact_mod_cast c.first_mod.ge q

end Rates

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Doubling
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

lemma log_two_lower : 1/2 ≤ log 2 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 1/2)
  rw [log_div one_ne_zero (by norm_num),log_one] at h
  linarith

lemma log_two_upper : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma log_ceil_cube {x : ℝ} (hx : 1 ≤ x) : log ⌈x^3⌉₊ ≤ 1+3*x := by
  have hp := zero_lt_one.trans_le hx
  have hx' : 1 ≤ x^3 := one_le_pow₀ hx
  have he := Nat.le_ceil (x^3)
  have hh : (⌈x^3⌉₊:ℝ) ≤ 2*x^3 := by
    linarith only [hx',Nat.ceil_lt_add_one (by positivity : 0 ≤ x^3)]
  refine (log_le_log (by linarith : 0 < (⌈x^3⌉₊:ℝ)) hh).trans ?_
  rw [log_mul (by norm_num) (by positivity),log_pow]
  push_cast
  linarith [log_le_sub_one_of_pos hp,log_two_upper]

lemma cube_room {x : ℝ} (hx : 64 ≤ x) :
    3+x + x*(5*x) < (⌈x^3⌉₊:ℝ) * log 2 := by
  have hs : x ≤ x^2 := le_self_pow₀ (by linarith) (by decide)
  have he : 64*x^2 ≤ x^3 := by rw [pow_succ]; nlinarith
  nlinarith only [hx,hs,he,Nat.le_ceil (x^3),
    mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg (α := ℝ) ⌈x^3⌉₊)]

namespace Rates
variable (c : Rates) (q : Regime)

lemma grade_radius : (q.grade:ℝ) ≤ c.radius q := by
  unfold radius
  linarith only [c.h_mod.cost.nn q,c.G_mod.cost.nn q]

lemma height_log : log (c.height q) ≤ 5*c.radius q := by
  have hs : 1 ≤ (c.N q:ℝ)*c.h q*c.G q^2 :=
    ((c.N_mod.mul c.h_mod).mul (c.G_mod.pow 2)).ge q
  have ht : c.height q ≤ 2*((c.N q:ℝ)*c.h q*c.G q^2) := by
    unfold height
    linarith only [hs]
  refine (log_le_log (c.height_mod.pos q) ht).trans ?_
  have hn := c.N_mod.pos q
  have hh := c.h_mod.pos q
  have hg := c.G_mod.pos q
  rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow]
  push_cast
  have he : log (c.N q) ≤ 1+3*c.radius q := log_ceil_cube (by linarith [c.radius_ge q])
  unfold radius at he ⊢
  linarith only [he,log_two_upper,Nat.cast_nonneg (α := ℝ) q.grade,
    c.h_mod.cost.nn q,c.G_mod.cost.nn q]

theorem stop : 2*c.H q < (2:ℝ)^c.N q * (1/2) := by
  suffices 4*c.H q < (2:ℝ)^c.N q by linarith only [this]
  have hh := (Moderate.pos (f := c.H) c.H_mod q)
  have hl := Regime.label_mod.pos q
  have hr := c.height_mod.pos q
  rw [← log_lt_log_iff (by positivity) (by positivity),H,
    log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by norm_num) (by positivity),log_pow,log_pow]
  refine lt_of_le_of_lt ?_ (cube_room (c.radius_ge q))
  have he : log q.label ≤ c.radius q := by
    refine (log_le_sub_one_of_pos hl).trans ?_
    unfold Regime.label
    linarith only [c.grade_radius q]
  have hl' : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    push_cast
    linarith [log_two_upper]
  linarith only [hl',he,log_two_upper,
    mul_le_mul (c.grade_radius q) (c.height_log q) (c.height_mod.cost.nn q)
      (c.radius_poly.nn q)]

end Rates

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Endpoint
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

lemma cube_decay {x y : ℝ} (hx : 1 ≤ x) (hy : x^3 ≤ y) :
    y^(-0.4:ℝ) ≤ x⁻¹ := by
  have hp := zero_lt_one.trans_le hx
  refine (rpow_le_rpow_of_nonpos (by positivity) hy (by norm_num : (-0.4:ℝ) ≤ 0)).trans ?_
  rw [← rpow_natCast,← rpow_mul hp.le,← rpow_neg_one]
  exact rpow_le_rpow_of_exponent_le hx (by norm_num)

namespace Rates
variable (c : Rates) (q : Regime)

lemma reserve : 16*c.R q*q.label*c.W q ≤ c.P q := by
  have h : 1 ≤ c.spread q*c.Z q^2 := (c.spread_mod.mul (c.Z_mod.pow 2)).ge q
  rw [P,mul_assoc (16*c.R q*q.label*c.W q)]
  exact le_mul_of_one_le_right (by
    have := c.R_mod.pos q
    have := Regime.label_mod.pos q
    have := c.W_mod.pos q
    positivity) h

lemma reserve_bad : 3*c.spread q*c.Z q^2 ≤ c.P q := by
  have hr : 3 ≤ 16*c.R q*q.label*c.W q := by
    have h := ((c.R_mod.mul Regime.label_mod).mul c.W_mod).ge q
    linarith only [h]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr ((Moderate.pos (f := c.spread) c.spread_mod q)).le) (sq_nonneg _)

lemma T_bound : c.h q*c.P q ≤ c.T q := Nat.le_ceil _

lemma h_le : c.h q ≤ c.T q :=
  (le_mul_of_one_le_right (c.h_mod.pos q).le (c.P_mod.ge q)).trans (c.T_bound q)

lemma initial_degree : c.size q ^ c.U ≤ log (c.first q) := by
  have he := (le_mul_of_one_le_right (exp_pos (c.size q^c.U)).le
    (one_le_pow₀ (n := 3) (c.P_mod.ge q))).trans (Nat.le_ceil _)
  exact (le_log_iff_exp_le (c.first_mod.pos q)).mpr he

lemma first_bound : c.P q ^ 3 ≤ c.first q :=
  (le_mul_of_one_le_left (pow_nonneg ((Moderate.pos (f := c.P) c.P_mod q)).le 3)
    ((c.size_poly.pow c.U).exponential.ge q)).trans (Nat.le_ceil _)

lemma step_bound : (c.plan q).s ≤ (c.P q)⁻¹ := by
  change c.h q / c.T q ≤ _
  rw [div_le_iff₀ (c.T_mod.pos q),le_inv_mul_iff₀ ((Moderate.pos (f := c.P) c.P_mod q)),mul_comm]
  exact c.T_bound q

lemma err_bound : (c.plan q).err ≤ 3*(c.P q)⁻¹ := by
  have hp := c.P_mod.ge q
  have h₁ := cube_decay hp (c.first_bound q)
  have h₂ := c.step_bound q
  have h₃ : ((c.P q)⁻¹)^2 ≤ (c.P q)⁻¹ :=
    pow_le_of_le_one (inv_nonneg.mpr (zero_le_one.trans hp))
      (inv_le_one_of_one_le₀ hp) (by decide)
  change (c.first q:ℝ)^(-0.4:ℝ) + ((c.P q)⁻¹)^2 + (c.plan q).s ≤ _
  linarith only [h₁,h₂,h₃]

lemma steps_time : ((c.N q*c.T q:ℕ):ℝ)*(c.plan q).s = (c.N q:ℝ)*c.h q := by
  have ht := c.T_mod.pos q
  change ((c.N q*c.T q:ℕ):ℝ)*(c.h q / c.T q) = _
  rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ ht.ne']

lemma coefficient_bound :
    ((q.grade:ℝ)+1)^2 * (c.plan q).a (c.N q*c.T q) q.grade ≤ c.H q ^ 2 := by
  have he : (c.plan q).a (c.N q*c.T q) q.grade = 4*c.height q ^ q.grade := by
    rw [Plan.a,curve,← mul_assoc ((c.N q*c.T q:ℕ):ℝ),steps_time]
    rfl
  rw [he]
  have hp := Regime.label_mod.pos q
  calc
    _ = (2*q.label)^2 * c.height q ^ q.grade := by unfold Regime.label; ring
    _ ≤ (2*q.label)^2 * (c.height q ^ q.grade)^2 :=
      mul_le_mul_of_nonneg_left (le_self_pow₀ (one_le_pow₀ (c.height_mod.ge q))
        (by decide)) (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

lemma product_eq : (2*(q.grade:ℝ)+1)^2 * (c.plan q).b (c.N q*c.T q) (2*q.grade) =
    c.spread q * (c.plan q).err := by
  have he : ((c.N q*c.T q:ℕ):ℝ)*((c.plan q).s*(c.plan q).C₃) = c.shift q := by
    rw [← mul_assoc,steps_time]
    rfl
  rw [Plan.b,forced,curve,he,← mul_assoc ((c.N q*c.T q:ℕ):ℝ),
    ← mul_assoc ((c.N q*c.T q:ℕ):ℝ),he,spread]
  change _ * (_ * _ * (1+c.shift q)^(2*q.grade)) = _
  rw [show (c.plan q).H = c.H q from rfl]
  ring

lemma product_bound : (2*(q.grade:ℝ)+1)^2 * (c.plan q).b (c.N q*c.T q) (2*q.grade) ≤
    ((c.Z q)⁻¹)^2 := by
  rw [c.product_eq]
  refine (mul_le_mul_of_nonneg_left (c.err_bound q) ((Moderate.pos (f := c.spread) c.spread_mod q)).le).trans ?_
  rw [← mul_assoc,mul_inv_le_iff₀ ((Moderate.pos (f := c.P) c.P_mod q)),inv_pow,le_inv_mul_iff₀]
  · linarith only [c.reserve_bad q]
  exact pow_pos (c.Z_mod.pos q) _

end Rates

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Fixed
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Rates
variable (c : Rates) (q : Regime)

lemma signal : c.delta q = residualGain q.grade (c.coefficient q) / 8 := by
  rw [delta,loss,szRealInv,inv_inv,div_eq_mul_inv]

lemma accuracy :
    c.H q ^ 2 * (c.Y q)⁻¹ ≤ residualGain q.grade (c.coefficient q) * (1/2)^2 := by
  have hp := (Moderate.pos (f := c.H) c.H_mod q)
  have hv := c.loss_mod.pos q
  rw [show residualGain q.grade (c.coefficient q) = (c.loss q)⁻¹ from (inv_inv _).symm,Y]
  field_simp
  norm_num

lemma gain : 8*(c.W q)⁻¹ = TangentCoarse.gain q.K q.width (c.delta q) c.B := by
  rw [TangentCoarse.gain,exp_neg,W,szRealInv,mul_left_comm,mul_inv_cancel₀ (by norm_num),
    mul_one]
  rfl

lemma markov :
    (10^6*((q.grade:ℝ)+1)*(2+q.width)^c.B*c.G₀ q/(c.W q)⁻¹)^8 ≤ c.G q := by
  rw [div_inv_eq_mul]
  exact le_rfl

lemma R_lower : 2*c.W q ≤ c.R q := by
  unfold R
  exact mul_le_mul_of_nonneg_right (by linarith [c.G₀_mod.ge q]) (c.W_mod.pos _).le

lemma covariance : (c.cov q)⁻¹*c.G q ≤ (c.W q)⁻¹ / 2 := by
  have hr := c.R_mod.pos q
  have hg := c.G_mod.pos q
  have hw := c.W_mod.pos q
  rw [cov]
  field_simp
  linarith only [c.R_lower q]

lemma clip : 2/c.R q^2+((c.cov q)⁻¹)^2 ≤ ((c.W q)⁻¹/(4*c.G₀ q))^2 := by
  have hr := c.R_mod.pos q
  have hg := c.G₀_mod.pos q
  have hw := c.W_mod.pos q
  have h : c.R q ≤ c.cov q := le_mul_of_one_le_right hr.le (c.G_mod.ge q)
  have he : (c.cov q)⁻¹ ≤ (c.R q)⁻¹ := (inv_le_inv₀ (c.cov_mod.pos q) hr).mpr h
  have ht : (c.W q)⁻¹/(4*c.G₀ q) = 4/c.R q := by
    rw [R]
    field_simp
    ring
  rw [ht]
  refine (add_le_add_right (pow_le_pow_left₀ (inv_nonneg.mpr (c.cov_mod.pos q).le) he 2)
    _).trans ?_
  field_simp
  norm_num

lemma perturb : 16*c.R q*((q.grade:ℝ)+1)*(c.P q)⁻¹ ≤ (c.W q)⁻¹ := by
  rw [mul_inv_le_iff₀ ((Moderate.pos (f := c.P) c.P_mod q)),le_inv_mul_iff₀ (c.W_mod.pos q),mul_comm]
  exact c.reserve q

lemma double : 8*c.R q ≤ (c.W q)⁻¹ * √(c.h q) := by
  have hr := c.R_mod.pos q
  have hw := c.W_mod.pos q
  rw [h,sqrt_sq (by positivity),le_inv_mul_iff₀ hw,mul_comm]

lemma compress : c.G q*c.H q*(c.fine q)⁻¹ ≤ (c.P q)⁻¹ := by
  rw [mul_inv_le_iff₀ ((Moderate.pos (f := c.fine) c.fine_mod q)),le_inv_mul_iff₀ ((Moderate.pos (f := c.P) c.P_mod q))]
  have he : 1 ≤ 8*c.W q*c.last q := by
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) (c.W_mod.ge q)) (c.last_mod.ge q)
  have hh := (Moderate.pos (f := c.H) c.H_mod q)
  have hg := c.G_mod.pos q
  have hp := (Moderate.pos (f := c.P) c.P_mod q)
  unfold fine
  exact (le_mul_of_one_le_right (by positivity) he).trans_eq (by ring)

lemma epsilon_le : (c.fine q)⁻¹ ≤ (c.W q)⁻¹/8 := by
  have h : 1 ≤ c.G q*c.H q*c.P q*c.last q :=
    (((c.G_mod.mul c.H_mod).mul c.P_mod).mul c.last_mod).ge q
  rw [div_eq_mul_inv,← szRealInv]
  have hw := c.W_mod.pos q
  apply (inv_le_inv₀ ((Moderate.pos (f := c.fine) c.fine_mod q)) (by positivity : 0 < 8*c.W q)).mpr
  unfold fine
  exact (le_mul_of_one_le_right (by positivity) h).trans_eq (by ring)

lemma fine_ge : c.last q ≤ c.fine q := by
  have h : 1 ≤ 8*c.W q*c.G q*c.H q*c.P q :=
    ((((Moderate.cnst (by norm_num)).mul c.W_mod).mul c.G_mod).mul c.H_mod).mul
      c.P_mod |>.ge q
  exact le_mul_of_one_le_left (c.last_mod.pos _).le h

lemma precision {m : ℕ} (hm : (c.plan q).possible c.B m) :
    (c.fine q)⁻¹ ≤ (m:ℝ)^(-0.225:ℝ) ∧ (m:ℝ)^(-0.225:ℝ) ≤ 1 := by
  have hu : (1:ℝ) ≤ m :=
    (c.first_mod.ge q).trans (Nat.cast_le.mpr hm.1)
  have hl : (m:ℝ) ≤ c.last q := hm.2
  constructor
  · rw [rpow_neg (by positivity)]
    apply (inv_le_inv₀ ((Moderate.pos (f := c.fine) c.fine_mod q)) (by positivity)).mpr
    have ht := rpow_le_rpow_of_exponent_le hu (by norm_num : (0.225:ℝ) ≤ 1)
    rw [rpow_one] at ht
    exact ht.trans (hl.trans (c.fine_ge q))
  exact rpow_le_one_of_one_le_of_nonpos hu (by norm_num)

end Rates

end LogRank.TangentBudget
end

-- LogRank.TangentBudget.Initial
noncomputable section
namespace LogRank.TangentBudget
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets ScaleAlgebra TangentAlgebra
open Finset Matrix Real ScaleNuclear ScaleBalance
open scoped Classical Matrix Kronecker ComplexOrder

open Function

open Filter
open TangentCoarse (rate levels ratio)
open TangentQuantum (growth)

namespace Regime

lemma terminal (q : Regime) : q.K^((q.D:ℝ)+1-(q.grade:ℝ)*rate/2) < 1 := by
  apply rpow_lt_one_of_one_lt_of_neg (by linarith [q.two])
  rw [grade_eq]; unfold rate
  push_cast
  linarith [q.cast]

lemma dimension :
    ∀ᶠ q : Regime in large, (2*(q.grade:ℝ)+2)^2 * (q.K^(q.D+1))^2 ≤ q.K^q.width := by
  have hf := ((double_mod.add (Moderate.cnst le_rfl)).pow 2).room (a := 1) zero_lt_one
  filter_upwards [hf] with q hq
  rw [show 2*(q.grade:ℝ)+1+1 = 2*q.grade+2 by ring,rpow_one] at hq
  refine (mul_le_mul_of_nonneg_right hq (sq_nonneg _)).trans ?_
  rw [← pow_mul,← pow_succ',← rpow_natCast]
  apply rpow_le_rpow_of_exponent_le q.one
  unfold width
  push_cast
  linarith [q.cast]

lemma product_mod : Moderate (fun q => productBound q.grade) :=
  label_mod.mul ((Moderate.cnst (by norm_num)).power grade_poly)

end Regime

namespace Rates
variable (c : Rates)

lemma relative (L₀ : ℕ) :
    ∀ᶠ q in large, (2+(q.D:ℝ)+log (2/(c.Y q)⁻¹))^L₀ ≤ log q.K := by
  simp only [div_inv_eq_mul]
  exact ((((Poly.cnst (by norm_num)).add Poly.dim).add
    ((Moderate.cnst (by norm_num)).mul c.Y_mod).cost).pow L₀).room

lemma projection :
    ∀ᶠ q in large, 9*(c.Z q)⁻¹ + productBound q.grade*c.H q^2*q.K^(-(1/16:ℝ)) ≤
      residualGain q.grade (c.coefficient q) * (1/2)^2 := by
  have hf := (((Moderate.cnst (by norm_num : (1:ℝ) ≤ 8)).mul
    Regime.product_mod).mul (c.H_mod.pow 2)).mul c.loss_mod
  filter_upwards [hf.room (by norm_num : (0:ℝ) < 1/16)] with q hq
  have hv := c.loss_mod.pos q
  have hk : 0 < q.K^(1/16:ℝ) := rpow_pos_of_pos q.pos _
  have he : productBound q.grade*c.H q^2*q.K^(-(1/16:ℝ)) ≤ (c.loss q)⁻¹/8 := by
    rw [rpow_neg q.pos.le]
    field_simp
    linarith only [hq]
  rw [Z,szRealInv,
    show residualGain q.grade (c.coefficient q) = (c.loss q)⁻¹ from (inv_inv _).symm]
  linarith only [he,inv_pos.mpr hv]

lemma sigma (q : Regime) : (c.gap q)⁻¹ ≤ 1/(10^4*((levels q.width:ℝ)+1)) := by
  rw [← one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  unfold gap
  have hl := Nat.cast_nonneg (α := ℝ) (levels q.width)
  exact le_trans (by linarith) (le_mul_of_one_le_right (by positivity)
    (by simp : (1:ℝ) ≤ (c.N q:ℝ)+1))

lemma block_gap (q : Regime) :
    100*((levels q.width:ℝ)+2)*((c.N q:ℝ)+1)*(c.gap q)⁻¹ ≤ 1/100 := by
  rw [mul_inv_le_iff₀ (c.gap_pos q),gap]
  have h : 0 ≤ ((levels q.width:ℝ)+2)*((c.N q:ℝ)+1) := by positivity
  linarith only [h]

lemma log_gap :
    ∀ᶠ q in large, 10^7/(c.gap q)⁻¹ ≤ log q.K := by
  simp only [div_inv_eq_mul]
  exact ((Poly.cnst (by norm_num)).mul c.gap_poly).room

lemma regularize (J : ℕ) :
    ∀ᶠ q in large, (2 + log (2+1) + log (2*q.width) + 1/(c.gap q)⁻¹)^J ≤ log q.K := by
  simp only [div_inv_eq_mul,one_mul]
  have hw := ((Poly.cnst (by norm_num : (0:ℝ) ≤ 2)).mul Regime.width_poly).logarithm
    (fun q => by linarith [q.width_ge])
  exact ((((Poly.cnst (by norm_num)).add (Poly.cnst (log_nonneg (by norm_num)))).add
    hw).add c.gap_poly).pow J |>.room

end Rates

end LogRank.TangentBudget
end
