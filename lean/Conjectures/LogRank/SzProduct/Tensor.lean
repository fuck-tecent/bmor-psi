import Conjectures.LogRank.SzProduct.Base
import Conjectures.LogRank.SzProduct.TraceFirst

/- The mixed identity and quadratic estimates for the two margins. -/

namespace SZC.Mixed
open Finset
open scoped Classical
noncomputable section

open Matrix
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

def cross (t u v : I → ℝ) := ∑ i, t i * u i * v i

def pair (t : I → ℝ) (A B : Matrix I I ℝ) :=
  ∑ i, ∑ j, t i * t j * A i j * B i j

def vec (a : X → I → ℝ) (c : X → ℝ) := ∑ i, c i • a i

def mat (a : X → I → ℝ) (c : X → ℝ) := ∑ i, c i • vecMulVec (a i) (a i)

lemma vec_dot (a : X → I → ℝ) (c : X → ℝ) (v : I → ℝ) :
    vec a c ⬝ᵥ v = ∑ i, c i * (a i ⬝ᵥ v) := by
  simp only [vec, sum_dotProduct,smul_dotProduct,smul_eq_mul]

lemma mat_mv (a : X → I → ℝ) (c : X → ℝ) (v : I → ℝ) :
    mat a c *ᵥ v = vec a (fun i => c i * (a i ⬝ᵥ v)) := by
  unfold mat vec
  rw [sum_mulVec]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_mulVec,vecMulVec_mulVec]
  ext j
  simp [mul_comm,mul_left_comm]

lemma cross_vec (t : I → ℝ) (a : X → I → ℝ) (c : X → ℝ) (v : I → ℝ) :
    cross t (vec a c) v = ∑ i, c i * cross t (a i) v := by
  simp only [cross,vec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma cross_comm (t u v : I → ℝ) : cross t u v = cross t v u :=
  sum_congr rfl fun _ _ => by ring

lemma pair_mat (t : I → ℝ) (a : X → I → ℝ) (c : X → ℝ) (B : Matrix I I ℝ) :
    pair t (mat a c) B = ∑ i, c i * pair t (vecMulVec (a i) (a i)) B := by
  simp only [pair,mat,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma pair_comm (t : I → ℝ) (A B : Matrix I I ℝ) : pair t A B = pair t B A :=
  sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma pair_unit (t u v : I → ℝ) :
    pair t (vecMulVec u u) (vecMulVec v v) = cross t u v ^ 2 := by
  unfold pair cross
  rw [sq,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by simp only [vecMulVec_apply]; ring

end
end SZC.Mixed

namespace SZC.Mixed
open Finset
open scoped Classical
noncomputable section

open Matrix
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

def delta (σ u w : I → ℝ) (i : I) := σ i * (u i - w i) / 2

lemma diff (σ u w v : I → ℝ) :
    cross σ u v - 2 * (delta σ u w ⬝ᵥ v) = cross σ w v := by
  simp only [cross,dotProduct,delta,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

lemma fourth (σ : I → ℝ) (hσ : ∀ i, 0 < σ i) (u w v z : I → ℝ) :
    cross σ u v - 2 * (delta σ u w ⬝ᵥ v) - 2 * (delta σ v z ⬝ᵥ u) +
      4 * cross (fun i => (σ i)⁻¹) (delta σ u w) (delta σ v z) = cross σ w z := by
  simp only [cross,dotProduct,delta,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  have h := (hσ i).ne'
  field_simp
  ring

lemma grid {s : ℝ} {u v t : I → ℝ} {a b : I → ℝ}
    (h₀ : s^2 = 1)
    (h₁ : (s - 2 * (a ⬝ᵥ v))^2 = 1)
    (h₂ : (s - 2 * (b ⬝ᵥ u))^2 = 1)
    (h₃ : (s - 2 * (a ⬝ᵥ v) - 2 * (b ⬝ᵥ u) + 4 * cross t a b)^2 = 1) :
    (a ⬝ᵥ v) * (b ⬝ᵥ u) + s * cross t a b + 2 * (cross t a b)^2 =
      2 * (a ⬝ᵥ v) * cross t a b + 2 * (b ⬝ᵥ u) * cross t a b := by
  linarith only [h₀,h₁,h₂,h₃]

lemma expand (t : I → ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) (c : X → ℝ) (d : Y → ℝ) :
    cross t (vec a c) (vec b d) = ∑ i, ∑ j, c i * d j * cross t (a i) (b j) := by
  rw [cross_vec]
  refine sum_congr rfl fun i _ => ?_
  rw [cross_comm, cross_vec, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [cross_comm t (b j),mul_assoc]

lemma expand_sq (t : I → ℝ) (a : X → I → ℝ) (b : Y → I → ℝ) (c : X → ℝ) (d : Y → ℝ) :
    pair t (mat a c) (mat b d) = ∑ i, ∑ j, c i * d j * (cross t (a i) (b j))^2 := by
  rw [pair_mat]
  refine sum_congr rfl fun i _ => ?_
  rw [pair_comm, pair_mat, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pair_unit,cross_comm t (b j),mul_assoc]

end
end SZC.Mixed

namespace SZC.Mixed
open Finset
open scoped Classical
noncomputable section

open Matrix
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

lemma sum_grid {s : ℝ} {u v t : I → ℝ} {a : X → I → ℝ} {b : Y → I → ℝ}
    (c : X → ℝ) (d : Y → ℝ)
    (h₀ : s^2 = 1)
    (h₁ : ∀ i, (s - 2 * (a i ⬝ᵥ v))^2 = 1)
    (h₂ : ∀ j, (s - 2 * (b j ⬝ᵥ u))^2 = 1)
    (h₃ : ∀ i j, (s - 2 * (a i ⬝ᵥ v) - 2 * (b j ⬝ᵥ u) + 4 * cross t (a i) (b j))^2 = 1) :
    (vec a c ⬝ᵥ v) * (vec b d ⬝ᵥ u) +
      s * cross t (vec a c) (vec b d) + 2 * pair t (mat a c) (mat b d) =
      2 * cross t (mat a c *ᵥ v) (vec b d) + 2 * cross t (vec a c) (mat b d *ᵥ u) := by
  rw [vec_dot,vec_dot,mat_mv,mat_mv,expand_sq,expand,expand,expand,sum_mul]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  linear_combination c i * d j * grid h₀ (h₁ i) (h₂ j) (h₃ i j)

theorem identity (σ : I → ℝ) (U : X → I → ℝ) (V : Y → I → ℝ)
    (hσ : ∀ i, 0 < σ i)
    (hS : ∀ x y, (cross σ (U x) (V y)) ^ 2 = 1)
    (x : X) (y : Y) (c : X → ℝ) (d : Y → ℝ) :
    let a := fun i => delta σ (U x) (U i)
    let b := fun j => delta σ (V y) (V j)
    let inv := fun i => (σ i)⁻¹
    (vec a c ⬝ᵥ V y) * (vec b d ⬝ᵥ U x) +
      cross σ (U x) (V y) * cross inv (vec a c) (vec b d) + 2 * pair inv (mat a c) (mat b d) =
      2 * cross inv (mat a c *ᵥ V y) (vec b d) + 2 * cross inv (vec a c) (mat b d *ᵥ U x) := by
  dsimp only
  apply sum_grid c d (hS x y)
  · intro i
    rw [diff,hS]
  · intro j
    rw [cross_comm σ, diff,cross_comm σ, hS]
  · intro i j
    rw [fourth σ hσ,hS]

end
end SZC.Mixed

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

def E (p f : X → ℝ) := ∑ i, p i * f i

variable {p : X → ℝ}

lemma fixed (hp : Law p) (r : ℝ) : E p (fun _ => r) = r := by
  rw [E,← sum_mul,hp.2,one_mul]

lemma law_le (hp : Law p) {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    E p f ≤ E p g := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.1 i)

lemma bounded (hp : Law p) {f : X → ℝ} {r : ℝ} (h : ∀ x, f x ≤ r) :
    E p f ≤ r := (law_le hp h).trans_eq (fixed hp r)

lemma E_add (p f g : X → ℝ) : E p (fun i => f i + g i) = E p f + E p g := by
  simp only [E,mul_add,sum_add_distrib]

lemma E_sub (p f g : X → ℝ) : E p (fun i => f i - g i) = E p f - E p g := by
  simp only [E,mul_sub,sum_sub_distrib]

lemma E_mul (p : X → ℝ) (r : ℝ) (f : X → ℝ) :
    E p (fun i => r * f i) = r * E p f := by
  rw [E,E,mul_sum]
  exact sum_congr rfl fun i _ => by ring

lemma E_right (p : X → ℝ) (f : X → ℝ) (r : ℝ) :
    E p (fun i => f i * r) = E p f * r := by
  rw [E,E,sum_mul]
  exact sum_congr rfl fun i _ => by ring

lemma E_sum (p : X → ℝ) (f : X → I → ℝ) :
    E p (fun x => ∑ i, f x i) = ∑ i, E p (fun x => f x i) := by
  simp only [E,mul_sum]
  rw [sum_comm]

lemma flip (p : X → ℝ) (q : Y → ℝ) (f : X → Y → ℝ) :
    E p (fun x => E q (f x)) = E q (fun y => E p (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma center (hp : Law p) (f : X → ℝ) (r : ℝ) :
    E p (fun x => (f x - E p f)^2) ≤ E p (fun x => (f x - r)^2) := by
  have he (s : ℝ) : E p (fun x => (f x - s)^2) = E p (fun x => f x ^ 2) -
      2 * E p f * s + s^2 := by
    simp only [sub_sq,E_add,E_sub,E_right,E_mul,fixed hp]
  rw [he,he]
  linarith only [sq_nonneg (E p f - r)]

lemma E_sq (hp : Law p) (f : X → ℝ) :
    E p f ^ 2 ≤ E p (fun x => f x ^ 2) := by
  have he : 0 ≤ E p (fun x => (f x - E p f)^2) :=
    sum_nonneg fun x _ => mul_nonneg (hp.1 _) (sq_nonneg _)
  simp only [sub_sq, E_add,E_sub,E_right,E_mul,fixed hp] at he
  linarith only [he]

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

def qf (A : Matrix I I ℝ) (v : I → ℝ) := v ⬝ᵥ (A *ᵥ v)

def ns (x : I → ℝ) := ∑ i, x i ^ 2

def hs (A : Matrix I I ℝ) := ∑ i, ∑ j, A i j ^ 2

structure Moments (V : ℝ) (p : X → ℝ) (u : X → I → ℝ) : Prop where
  law : Law p
  iso : ∀ a, E p (fun x => (a ⬝ᵥ u x)^2) ≤ 4 * ns a
  var : ∀ A : Matrix I I ℝ, E p (fun x => (qf A (u x) - trace A)^2) ≤ 4 * V * hs A

variable {V : ℝ} {p : X → ℝ} {u : X → I → ℝ}

lemma Moments.norm (h : Moments V p u) :
    E p (fun x => ns (u x)) ≤ 4 * Fintype.card I := by
  have he (i : I) : E p (fun x => u x i ^ 2) ≤ 4 := by
    let a (j : I) := if i = j then (1:ℝ) else 0
    have ha : ns a = 1 := by simp [ns,a,ite_pow]
    have hb (x : X) : a ⬝ᵥ u x = u x i := by simp [dotProduct,a]
    simpa only [ha,hb,mul_one] using h.iso a
  unfold ns
  rw [E_sum]
  refine (sum_le_sum fun i _ => he i).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]

lemma Moments.mv (h : Moments V p u) (A : Matrix I I ℝ) (i : I) :
    E p (fun x => ((A *ᵥ u x) i)^2) ≤ 4 * ∑ j, A i j ^ 2 := h.iso (A.row i)

lemma Moments.hs (h : Moments V p u) (A : Matrix I I ℝ) :
    E p (fun x => ns (A *ᵥ u x)) ≤ 4 * hs A := by
  unfold ns Tensor.hs
  rw [E_sum,mul_sum]
  exact sum_le_sum fun i _ => h.mv A i

lemma qf_mul (R : Matrix I I ℝ) (v : I → ℝ) :
    qf (Rᵀ*R) v = ns (R *ᵥ v) := by
  rw [qf,← Matrix.mulVec_mulVec, dotProduct_mulVec,Matrix.vecMul_transpose]
  simp only [dotProduct,ns,sq]

open scoped MatrixOrder in
lemma factor {C : Matrix I I ℝ} (hc : C.PosSemidef) :
    ∃ R : Matrix I I ℝ, C = Rᵀ*R := by
  have hn : 0 ≤ C := nonneg_iff_posSemidef.mpr hc
  let R := CFC.sqrt C
  have hr : Rᵀ = R := by
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using
      (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
  exact ⟨R,by rw [hr]; exact (CFC.sqrt_mul_sqrt_self C hn).symm⟩

lemma trace_gram (R : Matrix I I ℝ) : trace (Rᵀ * R) = hs R := by
  simp only [trace,hs,diag_apply,Matrix.mul_apply,transpose_apply,sq]
  rw [sum_comm]

lemma qf_bound {p : X → ℝ} {u : X → I → ℝ} {L : ℝ}
    (h : ∀ a, E p (fun x => (a ⬝ᵥ u x)^2) ≤ L * ns a)
    {C : Matrix I I ℝ} (hc : C.PosSemidef) (ht : C.trace = 1) :
    E p (fun x => qf C (u x)) ≤ L := by
  obtain ⟨R,rfl⟩ := factor hc
  rw [trace_gram] at ht
  simp only [qf_mul,ns,E_sum]
  calc
    _ ≤ ∑ i, L * ns (R.row i) := sum_le_sum fun i _ => h (R.row i)
    _ = _ := by rw [← mul_sum,show (∑ i, ns (R.row i)) = 1 from ht,mul_one]

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

abbrev Rack (I : Type) := I → Matrix I I ℝ

def mix (A : Rack I) (v : I → ℝ) := ∑ i, v i • A i

lemma mix_apply (A : Rack I) (v : I → ℝ) (i j : I) :
    mix A v i j = (fun k => A k i j) ⬝ᵥ v := by
  simp only [mix,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,dotProduct]
  exact sum_congr rfl fun _ _ => mul_comm _ _

def twist (t : I → ℝ) (A : Rack I) (v : I → ℝ) (i : I) :=
  t i * (mix A v *ᵥ v) i

def abc (t : I → ℝ) (A : Rack I) := ∑ i, ∑ j, ∑ k, (t i * A k i j)^2

def dir (t : I → ℝ) (A : Rack I) (w : I → ℝ) (k j : I) :=
  ∑ i, w i * (t i * A k i j)

def test (d : ℝ) (t : I → ℝ) (A : Rack I) (w : I → ℝ) :=
  d * ∑ k, ns (dir t A w k)

def weight (t : I → ℝ) (B : Matrix I I ℝ) :=
  ∑ i, t i * ∑ j, B i j ^ 2

def margin (t : I → ℝ) (B : Matrix I I ℝ) (v : I → ℝ) :=
  ∑ i, t i * ((B *ᵥ v) i)^2

def bill (t : I → ℝ) (A : Rack I) (v : I → ℝ) :=
  ∑ i, ∑ j, (t i * mix A v i j)^2

structure Witness (V : ℝ) (t : I → ℝ) (p : X → ℝ) (u : X → I → ℝ)
    (B : X → Matrix I I ℝ) (A : X → Rack I) : Prop where
  mom : Moments V p u
  pos : ∀ x, (B x).PosSemidef
  unit : ∀ x, trace (B x) = 1
  small : ∀ x, V * hs (B x) ≤ 1/100000
  wsmall : ∀ x, weight t (B x) ≤ 1/100000
  symm : ∀ x k i j, A x k i j = A x k j i
  dir_small : ∀ w, E p (fun x => test (Fintype.card I) t (A x) w) ≤ ns w/100000

variable {V : ℝ} {t : I → ℝ} {p : X → ℝ} {u : X → I → ℝ}
    {B : X → Matrix I I ℝ} {A : X → Rack I}

lemma Witness.abc_le [Nonempty I] (h : Witness V t p u B A) :
    E p (fun x => abc t (A x)) ≤ 1/100000 := by
  let e (i j : I) : ℝ := if i = j then 1 else 0
  have he (i : I) : ns (e i) = 1 := by simp [ns,e,ite_pow]
  have hd (i k j : I) (x : X) : dir t (A x) (e i) k j = t i * A x k i j := by
    simp [dir,e]
  have hb := sum_le_sum (s := univ) fun i _ => h.dir_small (e i)
  simp only [he] at hb
  simp only [test,ns,hd,E_mul,E_sum] at hb
  rw [← mul_sum,sum_const,card_univ,nsmul_eq_mul] at hb
  have ht := le_of_mul_le_mul_left hb (by positivity)
  simp only [abc,E_sum]
  refine le_trans (le_of_eq ?_) ht
  exact sum_congr rfl fun i _ => sum_comm

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

variable {V : ℝ} {t : I → ℝ} {p : X → ℝ} {u : X → I → ℝ}
    {B : X → Matrix I I ℝ} {A : X → Rack I}
    {q : Y → ℝ} {v : Y → I → ℝ}
    {C : Y → Matrix I I ℝ} {D : Y → Rack I}

lemma Moments.bill_le (h : Moments V q v) (t : I → ℝ) (M : Rack I) :
    E q (fun y => bill t M (v y)) ≤ 4 * abc t M := by
  unfold bill abc
  rw [E_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [E_sum,mul_sum]
  refine sum_le_sum fun j _ => ?_
  have he (y : Y) : t i * mix M (v y) i j = (fun k => t i * M k i j) ⬝ᵥ v y := by
    rw [mix_apply]
    simp only [dotProduct,mul_sum,mul_assoc]
  simp_rw [he]
  exact h.iso _

lemma Moments.margin_le (h : Moments V q v) (ht : ∀ i, 0 ≤ t i) (M : Matrix I I ℝ) :
    E q (fun y => margin t M (v y)) ≤ 4 * weight t M := by
  unfold margin weight
  rw [E_sum,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [E_mul,mul_left_comm (4:ℝ)]
  exact mul_le_mul_of_nonneg_left (h.mv M i) (ht i)

lemma Witness.total_bill [Nonempty I] (h : Witness V t p u B A) (g : Moments V q v) :
    E p (fun x => E q (fun y => bill t (A x) (v y))) ≤ 4/100000 := by
  refine (law_le h.mom.law fun x => g.bill_le t (A x)).trans ?_
  rw [E_mul]
  linarith only [h.abc_le]

lemma Witness.total_margin (h : Witness V t p u B A)
    (g : Moments V q v) (ht : ∀ i, 0 ≤ t i) :
    E p (fun x => E q (fun y => margin t (B x) (v y))) ≤ 4/100000 := by
  refine bounded h.mom.law fun x => (g.margin_le ht (B x)).trans ?_
  linarith only [h.wsmall x]

lemma Witness.quadratic (h : Witness V t p u B A) (g : Moments V q v) :
    E p (fun x => E q (fun y => (qf (B x) (v y) - 1)^2)) ≤ 4/100000 := by
  refine bounded h.mom.law fun x => ?_
  have hh := g.var (B x)
  rw [h.unit x] at hh
  exact hh.trans (by linarith only [h.small x])

lemma Witness.dual (h : Witness V t p u B A) (g : Moments V q v) (hv : 0 ≤ V) :
    V * E p (fun x => E q (fun y => ns (B x *ᵥ v y))) ≤ 4/100000 := by
  rw [← E_mul]
  refine bounded h.mom.law fun x => (mul_le_mul_of_nonneg_left (g.hs (B x)) hv).trans ?_
  linarith only [h.small x]

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

variable {V : ℝ} {t : I → ℝ} {p : X → ℝ} {u : X → I → ℝ}
    {B : X → Matrix I I ℝ} {A : X → Rack I}
    {q : Y → ℝ} {v : Y → I → ℝ}
    {C : Y → Matrix I I ℝ} {D : Y → Rack I}

def avg (q : Y → ℝ) (f : Y → I → ℝ) (i : I) := E q (fun y => f y i)

lemma avg_dot (q : Y → ℝ) (f : Y → I → ℝ) (w : I → ℝ) :
    w ⬝ᵥ avg q f = E q (fun y => w ⬝ᵥ f y) := by
  simp only [dotProduct,avg,E_sum,E_mul]

lemma bilinear (q : Y → ℝ) (hq : Law q) (f g : Y → I → ℝ) :
    E q (fun y => f y ⬝ᵥ g y) ^ 2 ≤
      E q (fun y => ns (f y)) * E q (fun y => ns (g y)) := by
  let w (a : Y → I → ℝ) (i : Y × I) := Real.sqrt (q i.1) * a i.1 i.2
  have hdot (a b : Y → I → ℝ) :
      (∑ i, w a i * w b i) = E q (fun y => a y ⬝ᵥ b y) := by
    rw [Fintype.sum_prod_type,E]
    refine sum_congr rfl fun i _ => ?_
    rw [dotProduct,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    unfold w
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hq.1 _)]
  have he (a : Y → I → ℝ) : (∑ i, w a i ^ 2) = E q (fun y => ns (a y)) := by
    simp only [sq,hdot,ns,dotProduct]
  rw [← hdot,← he,← he]
  exact sum_mul_sq_le_sq_mul_sq _ _ _

lemma twist_dot (t w v : I → ℝ) (M : Rack I) :
    w ⬝ᵥ twist t M v = v ⬝ᵥ (fun k => dir t M w k ⬝ᵥ v) := by
  simp only [dotProduct,twist,dir,Matrix.mulVec_apply,Matrix.row_apply,mix_apply,mul_sum,sum_mul]
  conv_rhs => rw [sum_comm]
  conv_rhs =>
    arg 2
    ext
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun _ _ => ?_
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Moments.twist_avg (g : Moments V q v) (t w : I → ℝ) (M : Rack I) :
    (w ⬝ᵥ avg q (fun y => twist t M (v y)))^2 ≤
      16 * test (Fintype.card I) t M w := by
  rw [avg_dot]
  simp_rw [twist_dot]
  refine (bilinear q g.law v (fun y k => dir t M w k ⬝ᵥ v y)).trans ?_
  have hh : E q (fun y => ns (fun k => dir t M w k ⬝ᵥ v y)) ≤
      4 * ∑ k, ns (dir t M w k) := by
    simp only [ns,E_sum]
    rw [mul_sum]
    exact sum_le_sum fun k _ => g.iso (dir t M w k)
  refine (mul_le_mul g.norm hh
    (sum_nonneg fun y _ => mul_nonneg (g.law.1 y)
      (sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)).trans_eq ?_
  unfold test
  ring

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

variable {V : ℝ} {t : I → ℝ} {p : X → ℝ} {u : X → I → ℝ}
    {B : X → Matrix I I ℝ} {A : X → Rack I}
    {q : Y → ℝ} {v : Y → I → ℝ}
    {C : Y → Matrix I I ℝ} {D : Y → Rack I}

def quadCoef (t : I → ℝ) (M : Rack I) (i : I) : Matrix I I ℝ :=
  Matrix.of fun k j => t i * M k i j

lemma twist_qf (t : I → ℝ) (M : Rack I) (i : I) (v : I → ℝ) :
    twist t M v i = qf (quadCoef t M i) v := by
  simp only [qf,quadCoef,Matrix.of_apply,dotProduct,twist,Matrix.mulVec_apply,
    Matrix.row_apply,mix_apply,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma Moments.center_le (g : Moments V q v) (t : I → ℝ) (M : Rack I) :
    E q (fun y => ns (twist t M (v y) - avg q (fun z => twist t M (v z)))) ≤
      4 * V * abc t M := by
  have ha : abc t M = ∑ i, Tensor.hs (quadCoef t M i) := by
    unfold Tensor.hs abc
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    rfl
  rw [ha,mul_sum]
  simp only [ns,Pi.sub_apply,avg,E_sum,twist_qf]
  exact sum_le_sum fun i _ => (center g.law _ _).trans (g.var (quadCoef t M i))

def aim (t : I → ℝ) (q : Y → ℝ) (v : Y → I → ℝ) (A : X → Rack I) (x : X) :=
  avg q fun y => twist t (A x) (v y)

lemma Witness.aim_le (h : Witness V t p u B A) (g : Moments V q v) (w : I → ℝ) :
    E p (fun x => (w ⬝ᵥ aim t q v A x)^2) ≤ 16/100000 * ns w := by
  refine (law_le h.mom.law fun x => g.twist_avg t w (A x)).trans ?_
  rw [E_mul]
  linarith only [h.dir_small w]

lemma Witness.deviation [Nonempty I] (h : Witness V t p u B A) (g : Moments V q v)
    (hv : 0 ≤ V) :
    E p (fun x => E q (fun y => ns (twist t (A x) (v y) - aim t q v A x))) ≤
      4/100000 * V := by
  refine (law_le h.mom.law fun x => g.center_le t (A x)).trans ?_
  rw [E_mul]
  exact (mul_le_mul_of_nonneg_left h.abc_le (by positivity : 0 ≤ 4 * V)).trans_eq (by ring)

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

variable {V : ℝ} {t : I → ℝ} {p : X → ℝ} {u : X → I → ℝ}
    {B : X → Matrix I I ℝ} {A : X → Rack I}
    {q : Y → ℝ} {v : Y → I → ℝ}
    {C : Y → Matrix I I ℝ} {D : Y → Rack I}

lemma qf_scale {M : Matrix I I ℝ} (hm : M.PosSemidef) (a b : I → ℝ) :
    a ⬝ᵥ (M *ᵥ b) ≤ 100 * qf M a + (1 / 400) * qf M b := by
  obtain ⟨R,rfl⟩ := factor hm
  rw [qf_mul,qf_mul,← Matrix.mulVec_mulVec, dotProduct_mulVec, Matrix.vecMul_transpose,
    ns, ns, mul_sum,mul_sum,← sum_add_distrib,dotProduct]
  refine sum_le_sum fun i _ => ?_
  linarith only [sq_nonneg (200*(R *ᵥ a) i - (R *ᵥ b) i)]

lemma Witness.mainTerm (h : Witness V t p u B A) (g : Witness V t q v C D) :
    E p (fun x => E q (fun y => aim t q v A x ⬝ᵥ (C y *ᵥ u x))) ≤ 3/100 := by
  rw [flip]
  refine bounded g.mom.law fun y => ?_
  refine (law_le h.mom.law fun x =>
    qf_scale (g.pos y) (aim t q v A x) (u x)).trans ?_
  rw [E_add,E_mul,E_mul]
  linarith only [qf_bound (h.aim_le g.mom) (g.pos y) (g.unit y),
    qf_bound h.mom.iso (g.pos y) (g.unit y)]

lemma xy_le {V : ℝ} (hv : 0 < V) (a b : I → ℝ) :
    a ⬝ᵥ b ≤ V⁻¹ * ns a + V * ns b := by
  rw [ns,ns,mul_sum,mul_sum,← sum_add_distrib,dotProduct]
  refine sum_le_sum fun i _ => ?_
  apply le_of_mul_le_mul_left _ hv
  rw [mul_add, mul_inv_cancel_left₀ hv.ne']
  linarith only [sq_nonneg (a i - V * b i), sq_nonneg (a i), sq_nonneg (V * b i)]

lemma Witness.errorTerm [Nonempty I] (h : Witness V t p u B A)
    (g : Witness V t q v C D) (hv : 0 < V) :
    E p (fun x => E q (fun y =>
      (twist t (A x) (v y) - aim t q v A x) ⬝ᵥ (C y *ᵥ u x))) ≤ 8/100000 := by
  refine (law_le h.mom.law fun x => law_le g.mom.law fun y =>
    xy_le hv (twist t (A x) (v y) - aim t q v A x) (C y *ᵥ u x)).trans ?_
  simp only [E_add, E_mul]
  have h₁ := h.deviation g.mom hv.le
  have h₂ := g.dual h.mom hv.le
  rw [flip q p] at h₂
  have h₃ := mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hv.le)
  rw [mul_comm (4/100000:ℝ),inv_mul_cancel_left₀ hv.ne'] at h₃
  linarith only [h₃,h₂]

lemma Witness.twisted [Nonempty I] (h : Witness V t p u B A)
    (g : Witness V t q v C D) (hv : 0 < V) :
    E p (fun x => E q (fun y =>
      twist t (A x) (v y) ⬝ᵥ (C y *ᵥ u x))) ≤ 1/25 := by
  have h₁ := h.errorTerm g hv
  simp only [sub_dotProduct,E_sub] at h₁
  linarith only [h₁,h.mainTerm g]

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

variable {V : ℝ} {t : I → ℝ} {p : X → ℝ} {u : X → I → ℝ}
    {B : X → Matrix I I ℝ} {A : X → Rack I}
    {q : Y → ℝ} {v : Y → I → ℝ}
    {C : Y → Matrix I I ℝ} {D : Y → Rack I}

def side (t : I → ℝ) (u v : I → ℝ) (B C : Matrix I I ℝ) (A : Rack I) :=
  (qf B v - 1)^2 + margin t B v + bill t A v + 2 * (twist t A v ⬝ᵥ (C *ᵥ u))

lemma Witness.side_le [Nonempty I] (h : Witness V t p u B A)
    (g : Witness V t q v C D) (hv : 0 < V) (ht : ∀ i, 0 ≤ t i) :
    E p (fun x => E q (fun y => side t (u x) (v y) (B x) (C y) (A x))) ≤ 1/10 := by
  simp only [side,E_add,E_mul]
  linarith only [h.quadratic g.mom,h.total_margin g.mom ht,h.total_bill g.mom,h.twisted g hv]

lemma charge_L (t : I → ℝ) (ht : ∀ i, 0 ≤ t i) {s : ℝ} (hs : s^2 = 1)
    (M N : Matrix I I ℝ) (u v : I → ℝ) :
    -(s * cross t (M *ᵥ v) (N *ᵥ u)) ≤ margin t M v + margin t N u := by
  rw [cross, mul_sum,← sum_neg_distrib,margin,margin,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h (a b : ℝ) : -(s * (t i * a * b)) ≤ t i * a ^ 2 + t i * b ^ 2 := by
    have he : 0 ≤ (s*a+b)^2 := sq_nonneg _
    rw [add_sq,mul_pow,hs] at he
    have hf : -(s*a*b) ≤ a^2+b^2 := by linarith only [he,sq_nonneg a,sq_nonneg b]
    linarith only [mul_le_mul_of_nonneg_left hf (ht i)]
  exact h _ _

lemma charge_Q (t : I → ℝ) (M N : Rack I)
    (hn : ∀ k i j, N k i j = N k j i) (u v : I → ℝ) :
    -(2 * pair t (mix M v) (mix N u)) ≤ bill t M v + bill t N u := by
  have hn' (i j : I) : mix N u i j = mix N u j i := by
    simp only [mix_apply]
    exact congrArg (fun z => z ⬝ᵥ u) (funext fun k => hn k i j)
  unfold bill
  conv_rhs => rhs; rw [sum_comm]
  rw [pair,mul_sum,← sum_neg_distrib,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,← sum_neg_distrib,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  rw [hn' j i]
  linarith only [sq_nonneg (t i * mix M v i j + t j * mix N u i j)]

def Joined (t : I → ℝ) (u v : I → ℝ) (B C : Matrix I I ℝ)
    (A D : Rack I) : Prop :=
  ∃ s : ℝ, s^2 = 1 ∧
    qf B v * qf C u + s * cross t (B *ᵥ v) (C *ᵥ u) +
      2 * pair t (mix A v) (mix D u) =
        2 * (twist t A v ⬝ᵥ (C *ᵥ u)) + 2 * (twist t D u ⬝ᵥ (B *ᵥ v))

lemma Witness.impossible [Nonempty I] (h : Witness V t p u B A)
    (g : Witness V t q v C D) (hv : 0 < V) (ht : ∀ i, 0 ≤ t i)
    (he : ∀ x y, Joined t (u x) (v y) (B x) (C y) (A x) (D y)) : False := by
  have hl (x : X) (y : Y) : (1:ℝ)/2 ≤
      side t (u x) (v y) (B x) (C y) (A x) + side t (v y) (u x) (C y) (B x) (D y) := by
    obtain ⟨s,hs,ha⟩ := he x y
    have h₀ (a b : ℝ) : 1/2 ≤ a*b + (a-1)^2 + (b-1)^2 := by
      linarith only [sq_nonneg (a-b),sq_nonneg (3*(a+b)-4)]
    unfold side
    linarith only [h₀ (qf (B x) (v y)) (qf (C y) (u x)),ha,
      charge_L t ht hs (B x) (C y) (u x) (v y),charge_Q t (A x) (D y) (g.symm y) (u x) (v y)]
  have hh := law_le h.mom.law fun x => law_le g.mom.law (hl x)
  simp only [E_add,fixed g.mom.law,fixed h.mom.law] at hh
  have h₂ := g.side_le h hv ht
  rw [flip] at h₂
  linarith only [hh,h.side_le g hv ht,h₂]

end
end SZC.Tensor

namespace SZC.Tensor
open Finset
open scoped Classical
noncomputable section

open Matrix SZC.Mixed
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

open SZC.Trace

def contract (v : I → ℝ) (c : I → X → ℝ) (x : X) := ∑ i, v i * c i x

lemma contract_vec (a : X → I → ℝ) (c : I → X → ℝ) (v : I → ℝ)
    (h : (rows a c).PosSemidef) : vec a (contract v c) = rows a c *ᵥ v := by
  have ht : (rows a c)ᵀ = rows a c := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq
  rw [← ht]
  ext j
  simp only [SZC.Mixed.vec,Finset.sum_apply, Pi.smul_apply, smul_eq_mul,contract,
    Matrix.mulVec_apply, dotProduct, Matrix.row_apply,transpose_apply, rows,
    Matrix.of_apply,moment,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma contract_mat (a : X → I → ℝ) (c : I → X → ℝ) (v : I → ℝ) :
    mat a (contract v c) = mix (fun i => moment₂ a (c i)) v := by
  ext i j
  rw [mix_apply]
  simp only [mat,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply,
    contract,moment₂,dotProduct,Matrix.of_apply,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma contract_dot (a : X → I → ℝ) (c : I → X → ℝ) (v : I → ℝ)
    (h : (rows a c).PosSemidef) :
    vec a (contract v c) ⬝ᵥ v = qf (rows a c) v := by
  rw [contract_vec a c v h, dotProduct_comm]
  rfl

lemma joined_svd (σ : I → ℝ) (U : X → I → ℝ) (V : Y → I → ℝ)
    (hσ : ∀ i, 0 < σ i) (hS : ∀ x y, (cross σ (U x) (V y)) ^ 2 = 1)
    (x : X) (y : Y) (c : I → X → ℝ) (d : I → Y → ℝ)
    (hc : (rows (fun i => delta σ (U x) (U i)) c).PosSemidef)
    (hd : (rows (fun j => delta σ (V y) (V j)) d).PosSemidef) :
    let a := fun i => delta σ (U x) (U i)
    let b := fun j => delta σ (V y) (V j)
    Joined (fun i => (σ i)⁻¹) (U x) (V y) (rows a c) (rows b d)
      (fun k => moment₂ a (c k)) (fun k => moment₂ b (d k)) := by
  intro a b
  refine ⟨_,hS x y,?_⟩
  have he := SZC.Mixed.identity σ U V hσ hS x y (contract (V y) c) (contract (U x) d)
  dsimp only at he
  rw [contract_dot a c _ hc, contract_dot b d _ hd,contract_vec a c _ hc,
    contract_vec b d _ hd,contract_mat,contract_mat] at he
  conv at he =>
    rhs
    rhs
    rhs
    rw [cross_comm]
  exact he

end
end SZC.Tensor
