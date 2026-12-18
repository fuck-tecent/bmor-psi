import Conjectures.Goldbach.FfsumOdd.DoubleRows
import Conjectures.Goldbach.FfsumOdd.RowParameters
import Conjectures.Goldbach.FfsumOdd.DoubleExceptions
import Conjectures.Goldbach.FfsumOdd.FieldAndSieve
import Conjectures.Goldbach.FfsumOdd.SliceTail
import Conjectures.Goldbach.FfsumOdd.LayerBounds
import Conjectures.Goldbach.FfsumOdd.WindowSupply
import Conjectures.Goldbach.FfsumOdd.UnitWindows

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalSliceFixed in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalDuoMove

/-!
# 双行平移恒等式

对一个共同的素方向 P、附加乘数 R，先在 x 上写出加强选取与筛权。
用 x 加上 P R² z³ 作平移，选取条件保持，原相位拆为起点部分和平移部分。
得到的内和恰好等于按条目分组时所用的函数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

/-- 双行上的两个莫比乌斯符号。 -/
def duoSign (p : Duo) (Y Z x : Poly) : ℂ := (μ (Y-p.A*x):ℂ)*(μ (Z-p.B*x):ℂ)

/-- 双行符号的绝对值至多一。 -/
theorem duoSign_bound (p : Duo) (Y Z x : Poly) : ‖duoSign p Y Z x‖ ≤ 1 := by
  simp only [duoSign,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_of_le_one_left (abs_nonneg _) (mu_le _)).trans (mu_le _)

/-- 双行上的三侧截断筛权。 -/
def duoSoft (p : Duo) (X Y Z : Poly) (z y L : ℕ) (w : Finset Poly → ℝ) (x : Poly) :=
  triWeight y L w (fun P => P.natDegree ≤ z) (X+p.J*p.M*x) (Y-p.A*x) (Z-p.B*x)

/-- 将方向权、截断筛与两个符号相乘。 -/
def duoTerm (p : Duo) (X Y Z : Poly) (z y L : ℕ) (w : Finset Poly → ℝ)
    (G : Poly → ℂ) (x : Poly) : ℂ :=
  G x * (duoSoft p X Y Z z y L w x:ℂ) * duoSign p Y Z x

/-- 一个方向的加强选取指示。 -/
def duoGate (p : Duo) (Z P R : Poly) (a T b t : ℕ) (x : Poly) : ℂ :=
  if duoEligible p.B p.A P R a T b t (Z-p.B*x) then 1 else 0

/-- 把起点相位并入外部系数。 -/
def duoModulate (U : Duo → ℂ) (f : Duo → Frequency) (i : DuoEntry) : ℂ :=
  U i.1 * phase (f i.1) i.2

/-- 平移恒等式逐点形式。 -/
theorem duo_move (p : Duo) (X Y Z : Duo → Poly) (P R x l : Poly)
    (z y L a T b t : ℕ) (w : Finset Poly → ℝ) (U : Duo → ℂ) (f : Duo → Frequency) :
    U p * (duoTerm p (X p) (Y p) (Z p) z y L w (duoGate p (Z p) P R a T b t)
      (x+P*R^(𝓹-1)*l^𝓹) * phase (f p) (x+P*R^(𝓹-1)*l^𝓹)) =
      if duoEligible p.B p.A P R a T b t (Z p-p.B*x) then
        duoCell (rowFrame X Y Z) Y P R y L w (fun Q => Q.natDegree ≤ z)
          (duoModulate U f) (fun i => pull P R (f i.1)) (p,x) l else 0 := by
  have hx : X p+p.J*p.M*(x+P*R^(𝓹-1)*l^𝓹) =
      X p+p.J*p.M*x+p.J*p.M*(P*R^(𝓹-1)*l^𝓹) := by ring
  have hy : Y p-p.A*(x+P*R^(𝓹-1)*l^𝓹) = Y p-p.A*x-p.A*P*R^(𝓹-1)*l^𝓹 := by ring
  have hz : Z p-p.B*(x+P*R^(𝓹-1)*l^𝓹) = Z p-p.B*x-p.B*P*R^(𝓹-1)*l^𝓹 := by ring
  simp only [duoTerm,duoSoft,duoSign,duoGate,duoCell,sharedSign,rowLabel,rowFrame,
    Duo.frame,Trio.signed,Trio.weight,duoModulate,hx,hy,hz,duoEligible_shift,
    phase_add,pull_phase,Complex.ofReal_mul]
  rw [← show p.A = p.E*p.M from rfl]
  rw [show p.A*(P*R^(𝓹-1)*l^𝓹) = p.A*P*R^(𝓹-1)*l^𝓹 by ring,
    show p.B*(P*R^(𝓹-1)*l^𝓹) = p.B*P*R^(𝓹-1)*l^𝓹 by ring]
  split <;> ring

set_option maxHeartbeats 550000 in
/-- 对原窗口取全和后，可无损插入平移平均。 -/
theorem duo_translate {P R : Poly} {s r c m y : ℕ} (q : Step P R s r y)
    (hm : s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1)) (S : Finset Duo) (X Y Z : Duo → Poly)
    (z L a T b t : ℕ) (w : Finset Poly → ℝ) (U : Duo → ℂ) (f : Duo → Frequency) :
    ∑ i ∈ duoKept S m Z R a T b t P, ∑ l ∈ vectors c,
      duoCell (rowFrame X Y Z) Y P R y L w (fun Q => Q.natDegree ≤ z)
        (duoModulate U f) (fun i => pull P R (f i.1)) i l =
      (𝓺:ℂ)^c * ∑ p ∈ S, U p *
        correlation m (duoTerm p (X p) (Y p) (Z p) z y L w
          (duoGate p (Z p) P R a T b t)) (f p) := by
  rw [sum_comm,show (𝓺:ℂ)^c = ((vectors c).card:ℂ) by rw [card_vectors,Nat.cast_pow],
    ← nsmul_eq_mul,← sum_const]
  refine sum_congr rfl fun l hl => ?_
  rw [duoKept,sum_filter,sum_product]
  refine sum_congr rfl fun p _ => ?_
  have ht := step_mem q.prime q.mult hm hl
  unfold correlation
  rw [← sum_shift ht (fun x => duoTerm p (X p) (Y p) (Z p) z y L w
    (duoGate p (Z p) P R a T b t) x * phase (f p) x),mul_sum]
  exact sum_congr rfl fun x _ => (duo_move p X Y Z P R x l z y L a T b t w U f).symm

end
end OddGoldbach.Critical

end CriticalDuoMove

section CriticalDuoDirection

/-!
# 双行加强选取相关的最终上界

选择相位把每个方向、每个双行上的相关绝对值改写为一个复数和。
插入无损的平移平均后，应用起点分组估计，抵消共同的平移方向数。
最后在辅助槽上求和，得到直接以原方向总数为单位的误差。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick

variable {v u w h₁ h₂ z y s r m c a d n K T b t L : ℕ} {F R : Poly}
    {X Y Z : Duo → Poly} {S : Finset Duo} {W : Finset Poly → ℝ}

/-- 固定附加乘数 R 的绝对值总和界。 -/
theorem DuoShape.on_mult (g : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K L)
    (h : ∀ p ∈ S, p.Valid F (X p) (Y p) (Z p) v u w h₁ h₂ z y)
    (q : ∀ P ∈ primes s, Step P R s r y) (hr : rough y R)
    (hw : ∀ I, |W I| ≤ 1) (f : Duo → Frequency) :
    ∑ P ∈ primes s, ∑ p ∈ S, ‖correlation m
      (duoTerm p (X p) (Y p) (Z p) z y L W (duoGate p (Z p) P R a T b t)) (f p)‖ ≤
      (primes s).card * ((𝓺:ℝ)^(m+2*v+u+w)*duoCellCost v w h₂ m y s b) := by
  let G (P : Poly) (p : Duo) := correlation m
    (duoTerm p (X p) (Y p) (Z p) z y L W (duoGate p (Z p) P R a T b t)) (f p)
  let U (P : Poly) (p : Duo) := turn (G P p)
  have hU (P i) : ‖duoModulate (U P) f i‖ ≤ 1 := by
    rw [duoModulate,norm_mul,phase_norm,mul_one]
    exact turn_norm _
  have hh := g.cells h q hr hw (fun Q => Q.natDegree ≤ z) hU
    (fun P i => pull P R (f i.1))
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (𝓺:ℝ)^c)
  rw [mul_sum]
  apply le_trans _ (hh.trans_eq (by ring))
  refine sum_le_sum fun P hp => ?_
  rw [duo_translate (q P hp) g.step S X Y Z z L a T b t W (U P) f,norm_mul,norm_pow,
    Complex.norm_natCast]
  change (𝓺:ℝ)^c * ∑ p ∈ S, ‖G P p‖ ≤ _
  rw [turn_sum]

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {j i H U : ℕ}

/-- 乘加强方向总质量的双行截断相关函数。 -/
def duoSelected (p : Duo) (X Y Z : Poly) (z y L a T b t s : ℕ) (D : ι → ℕ)
    (W : Finset Poly → ℝ) :=
  duoTerm p X Y Z z y L W (duoTested p.B p.A Z a T b t s D)

/-- 将加强选取的相关拆成单方向相关。 -/
theorem duo_corr_sum (p : Duo) (X Y Z : Poly) (z y L a T b t s m : ℕ)
    (D : ι → ℕ) (W : Finset Poly → ℝ) (f : Frequency) :
    correlation m (duoSelected p X Y Z z y L a T b t s D W) f =
      ∑ l ∈ directions s D, correlation m
        (duoTerm p X Y Z z y L W (duoGate p Z l.1 (slotProduct l.2) a T b t)) f := by
  simp only [correlation,duoSelected,duoTerm,duoTested,sum_mul]
  rw [sum_comm]
  rfl

/-- 在全部辅助素槽上平均的双行加强选取消去。 -/
theorem DuoShape.direction_bound (g : DuoShape v u w m h₁ h₂ z y s r a d T b t c n K L)
    (q : Panel D (v+u) (v+w) s r h₂ j i H U z)
    (h : ∀ p ∈ S, p.Valid F (X p) (Y p) (Z p) v u w h₁ h₂ z y)
    (hy : y < s) (hD : ∀ i, y < D i) (hw : ∀ I, |W I| ≤ 1) (f : Duo → Frequency) :
    ∑ p ∈ S, ‖correlation m (duoSelected p (X p) (Y p) (Z p) z y L a T b t s D W) (f p)‖ ≤
      (directions s D).card * ((𝓺:ℝ)^(m+2*v+u+w)*duoCellCost v w h₂ m y s b) := by
  simp_rw [duo_corr_sum]
  refine le_trans (sum_le_sum fun _ _ => norm_sum_le _ _) ?_
  rw [sum_comm,directions,sum_product,sum_comm,card_product,Nat.cast_mul,
    mul_comm ((primes s).card:ℝ),mul_assoc,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun l hl => g.on_mult h ?_ (slot_rough hD hl) hw f
  intro P hp
  obtain ⟨hm,hi,hd⟩ := mem_primes.mp hp
  obtain ⟨hl₁,hl₂⟩ := slot_degree hl
  exact ⟨⟨hm,hd⟩,⟨hl₁,hl₂.trans q.length⟩,hi.squarefree,disjoint_square q.distinct hl univ,
    (q.prime_coprime hp hl).symm,prime_rough hp hy,slot_rough hD hl⟩

end
end OddGoldbach.Critical

end CriticalDuoDirection

section FFTriApprox

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52BinnedEventPolynomial
open SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part63.S86CaseTwo

open Critical


namespace Trunc

open OddGoldbach.Crt

theorem prob_tri {z : ℕ} (U : Tests) (hz : 1 ≤ z) :
    prob z U (triProb U) = triMass z U := by
  have he (P : Poly) (hp : P ∈ primeSet tinyCut) :
      freq P (U P)ᶜ = 1 - freq P (U P) := by
    have hm := (mem_primeSet.mp hp).1
    have : Finite (AdjoinRoot P) := (Nat.card_pos_iff.mp (by rw [rc hm]; positivity)).2
    have hc : (U P).ncard ≤ 𝓺^P.natDegree := by rw [← rc hm];exact Set.ncard_le_card _
    rw [freq,Set.ncard_compl _ (Set.toFinite _),rc hm,Nat.cast_sub hc,Nat.cast_pow,
      sub_div,div_self (by positivity)]
    rfl
  rw [prob,prod_congr rfl he]
  unfold model triProb larger triMass
  rw [← prod_union sdiff_disjoint.symm,union_sdiff_of_subset (tiny_subset hz)]

theorem tri_middle_error {d z k : ℕ} {U : Tests}
    (hz : 1 ≤ z) (hd : 3+4*(k+2)*z ≤ d) (hu : TriLive z U) :
    (∑ x ∈ vectors d, |middle z k U x - direct z U x|) ≤
      (𝓺:ℝ)^d * triMass z U * rate 3 k := by
  rw [← prob_tri U hz]
  let L := primeSet tinyCut
  let S := primeSet z \ primeSet tinyCut
  let Z := (𝓺:ℝ)^d * ∏ P ∈ L, freq P (U P)ᶜ
  have hZ : 0 ≤ Z := by
    unfold Z
    exact mul_nonneg (by positivity) (prod_nonneg fun P _ => by unfold freq; positivity)
  have hw (x : Poly) (_ : x ∈ vectors d) : 0 ≤ initialWeight U L x := by
    unfold initialWeight
    split <;> norm_num
  have hl {j : ℕ} {P : Poly} (hp : P ∈ bin tinyProduct z j) : P ∈ larger z := by
    have ht := (in_bin.mp hp).1
    rwa [density_eq] at ht
  have h := total_error (range (z+1)) (bin tinyProduct z)
    (fun _ _ _ _ h => bins_disjoint _ _ h) k (triProb U) (triProb_nonneg U)
    (fun _ _ _ hp => hu.half (hl hp)) (by norm_num : (0:ℝ) ≤ 3)
    (fun j _ => (sum_le_sum (fun _ hP => hu.three (mem_sdiff.mp (hl hP)).1)).trans
      (tri_band _ j)) (vectors d) (initialWeight U L) (failures U S) hZ hw
  rw [part_all,larger] at h

  have hL : L ⊆ primeSet z := tiny_subset hz
  have hh : ∀ D ⊆ S, admissible (range (z+1)) (bin tinyProduct z) k D →
      joint (vectors d) (initialWeight U L) (failures U S) D = Z * ∏ P ∈ D, triProb U P := by
    intro D hD hc
    have hp (P : Poly) (hP : P ∈ L ∪ D) : P.Monic ∧ Irreducible P := by
      have hP' : P ∈ primeSet z := (union_subset hL (hD.trans sdiff_subset)) hP
      obtain ⟨hm,hi,_⟩ := mem_primeSet.mp hP'
      exact ⟨hm,hi⟩
    rw [joint_product U L S D sdiff_disjoint.symm hD d hp ((degree_cost z k D hD hc hz).trans hd)]
    rfl
  simp_rw [direct_eq z hz]
  rw [prob,← mul_assoc]
  exact h hh

end Trunc

end
end OddGoldbach

end FFTriApprox

section FFTriError

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

open Sieve SuperPolyChar2.Part52JointEventPolynomial
open SuperPolyChar2.Part52JointBinBound SuperPolyChar2.Part52BinnedEventPolynomial
open SuperPolyChar2.Part52DyadicModel SuperPolyChar2.Part63.S86CaseTwo

open Critical


namespace Trunc

theorem tri_eval {A : Poly → Prop} {y k : ℕ} {X Y Z : Poly} (W : Finset Poly)
    (hw : ∀ P ∈ primeSet y, P ∈ W ↔ (A P ∧ P ∣ X) ∨ (P ∣ Y ∨ P ∣ Z)) :
    triWeight y (3+4*(k+2)*y) (coeff y k) A X Y Z = evalPoly (primeSet y) (coeff y k) W := by
  rw [triWeight,sum_filter,evalPoly]
  refine sum_congr rfl fun T ht => ?_
  have hs := mem_powerset.mp ht
  have he : (∀ P ∈ T, (A P ∧ P ∣ X) ∨ (P ∣ Y ∨ P ∣ Z)) ↔ T ⊆ W :=
    ⟨fun h P hp => (hw P (hs hp)).mpr (h P hp),fun h P hp => (hw P (hs hp)).mp (h hp)⟩
  by_cases hn : coeff y k T = 0
  · simp [hn]
  · by_cases hW : T ⊆ W <;> simp [coeff_support _ _ hs hn,he,hW]


theorem middle_tri {z y : ℕ} (hy : 1 ≤ y) (A C C' U B' B x : Poly) (k : ℕ) :
    middle y k (Pick.triTests z A C C' U B' B) x =
      triWeight y (3+4*(k+2)*y) (coeff y k) (fun P => P.natDegree ≤ z)
        (A+U*x) (C-B'*x) (C'-B*x) := by
  let V := Pick.triTests z A C C' U B' B
  let W := failures V (primeSet y) x
  have hw : ∀ P ∈ primeSet y, P ∈ W ↔
      (P.natDegree ≤ z ∧ P ∣ A+U*x) ∨ P ∣ C-B'*x ∨ P ∣ C'-B*x :=
    fun P hp => (mem_filter.trans (and_iff_right hp)).trans (Pick.tri_iff _ _ _ _ _ _ _ _ _)
  rw [tri_eval W hw,weight_split _ _ hy,eval_sub]
  have he (S : Finset Poly) (hs : S ⊆ primeSet y) : W ∩ S = failures V S x := by
    ext P
    simp only [W,failures,mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨hs h.1,h.2⟩,h.1⟩⟩
  have ht : clean (primeSet tinyCut) W = initialWeight V (primeSet tinyCut) x := by
    have hh : Disjoint W (primeSet tinyCut) ↔ survives V (primeSet tinyCut) x := by
      rw [disjoint_iff_inter_eq_empty,he (primeSet tinyCut) (tiny_subset hy),survives_iff,
        disjoint_iff_inter_eq_empty]
      have ht : failures V (primeSet tinyCut) x ⊆ primeSet tinyCut := filter_subset _ _
      rw [inter_eq_left.mpr ht]
    unfold initialWeight clean
    by_cases h : survives V (primeSet tinyCut) x <;> simp [hh,h]
  rw [he (larger y) sdiff_subset,ht]
  rfl


end Trunc

namespace Pick

theorem tri_error {m z y k : ℕ} {A C C' U B' B : Poly}
    (hy : 1 ≤ y) (hz : z ≤ y) (hm : 3+4*(k+2)*y ≤ m)
    (hu : TriLive y (triTests z A C C' U B' B)) :
    (∑ x ∈ vectors m, |triWeight y (3+4*(k+2)*y) (Trunc.coeff y k) (fun P => P.natDegree ≤ z)
      (A+U*x) (C-B'*x) (C'-B*x) -
      (if rough z (A+U*x) ∧ rough y (C-B'*x) ∧ rough y (C'-B*x) then 1 else 0)|) ≤
      (𝓺:ℝ)^m * triMass y (triTests z A C C' U B' B) * rate 3 k := by
  have he (x : Poly) : Trunc.direct y (triTests z A C C' U B' B) x =
      (if rough z (A+U*x) ∧ rough y (C-B'*x) ∧ rough y (C'-B*x) then 1 else 0) := by
    simp only [Trunc.direct,tri_survive hz]
  simp_rw [← Trunc.middle_tri hy,← he]
  exact Trunc.tri_middle_error hy hm hu


end Pick

end
end OddGoldbach

end FFTriError

section CriticalDuoInsertion

/-!
# 三侧相关的投影插入

在每条生存行上先以原光滑命中率的投影作分母。
误差依次来自方向平均的偏差、加强选取的遗漏和三侧截断筛的误差。
此时只需要投影倒数的上界，之后才将倒数展开为有限个加性特征。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick SuperPolyChar2.Part52JointBinBound

/-- 原始三侧粗糙指示。 -/
def duoPass (q : Duo) (X Y Z : Poly) (z y : ℕ) (x : Poly) : ℂ :=
  if rough z (X+q.J*q.M*x) ∧ rough y (Y-q.A*x) ∧ rough y (Z-q.B*x) then 1 else 0

/-- 原始相关的等价写法。 -/
theorem duoRow_eq (q : Duo) (X Y Z : Poly) (m z y : ℕ) (f : Frequency) :
    duoRow q X Y Z m z y f =
      ‖correlation m (fun x => duoPass q X Y Z z y x*duoSign q Y Z x) f‖ := by
  unfold duoRow correlation
  apply congrArg (fun z : ℂ => ‖z‖)
  refine sum_congr rfl fun x _ => ?_
  simp only [Duo.frame,duoPass,duoSign]
  by_cases hp : rough z (X+q.J*q.M*x) ∧ rough y (Y-q.A*x) ∧ rough y (Z-q.B*x) <;>
    simp [hp]

/-- 原始三侧相关的平凡界。 -/
theorem duoRow_le (q : Duo) (X Y Z : Poly) (m z y : ℕ) (f : Frequency) :
    duoRow q X Y Z m z y f ≤ (𝓺:ℝ)^m := by
  rw [duoRow_eq]
  unfold correlation
  have he : (𝓺:ℝ)^m = ∑ _ ∈ vectors m, (1:ℝ) := by simp [card_vectors]
  refine (norm_sum_le _ _).trans ?_
  rw [he]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,phase_norm,mul_one,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (duoSign_bound _ _ _ _)
  unfold duoPass
  split <;> simp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {m z y k a T b t s n : ℕ} {X Y Z I : Poly} {q : Duo} {L R : ℝ}

set_option maxHeartbeats 500000 in
/-- 在展开倒数之前，估计原始相关与加强选取相关的差。 -/
theorem duo_insert (ht : thick q.B q.A Z I a m n s D L) (hl : 0 ≤ L)
    (hy : 1 ≤ y) (hz : z ≤ y) (hm : 3+4*(k+2)*y ≤ m)
    (hu : TriLive y (q.tests z X Y Z)) (T b t : ℕ) :
    (∑ x ∈ vectors m, ‖((directions s D).card:ℂ)*(duoPass q X Y Z z y x*duoSign q Y Z x) -
      restore q.B q.A Z I a m n s D x *
        duoSelected q X Y Z z y (3+4*(k+2)*y) a T b t s D (Trunc.coeff y k) x‖) ≤
      L*(deviation q.B q.A Z I a m n s D (triSift m y (q.tests z X Y Z)) +
        omission q.B q.A Z a m s D (duoTested q.B q.A Z a T b t s D) +
        (directions s D).card*((𝓺:ℝ)^m*triMass y (q.tests z X Y Z)*rate 3 k)) := by
  have hh := tri_error (A := X) (C := Y) (C' := Z) (U := q.J*q.M) (B' := q.A) (B := q.B) hy hz hm hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _))) hl)
  rw [deviation,triSift,sum_filter,omission,mul_sum (s := vectors m) (a := ((directions s D).card:ℝ)),
    ← sum_add_distrib,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨h₁,h₂⟩ := restore_eval ht hl hx
  rw [← Complex.ofReal_natCast] at h₂
  have he := insertion (w := duoSoft q X Y Z z y (3+4*(k+2)*y) (Trunc.coeff y k) x)
    (duoSign_bound q Y Z x) (duoTested_bound q.B q.A Z a T b t s D x) h₁ hl h₂
    (hit q.B q.A Z a s D x)
    (rough z (X+q.J*q.M*x) ∧ rough y (Y-q.A*x) ∧ rough y (Z-q.B*x))
  rw [Duo.tests,tri_survive hz,← Complex.ofReal_natCast]
  by_cases hp : rough z (X+q.J*q.M*x) ∧ rough y (Y-q.A*x) ∧ rough y (Z-q.B*x) <;>
    simpa only [duoPass,duoSelected,duoTerm,duoSoft,hp,ite_true,ite_false] using he

/-- 以任意相位下的加强相关界为输入，撤去投影分母。 -/
theorem duo_transfer_row (ht : thick q.B q.A Z I a m n s D L) (hl : 0 ≤ L)
    (hn : n ≤ m) (hy : 1 ≤ y) (hz : z ≤ y) (hm : 3+4*(k+2)*y ≤ m)
    (hu : TriLive y (q.tests z X Y Z))
    (hR : ∀ f, ‖correlation m (duoSelected q X Y Z z y (3+4*(k+2)*y)
      a T b t s D (Trunc.coeff y k)) f‖ ≤ R) (f : Frequency) :
    (directions s D).card * duoRow q X Y Z m z y f ≤
      L*(deviation q.B q.A Z I a m n s D (triSift m y (q.tests z X Y Z)) +
        omission q.B q.A Z a m s D (duoTested q.B q.A Z a T b t s D) +
        (directions s D).card*((𝓺:ℝ)^m*triMass y (q.tests z X Y Z)*rate 3 k)) +
      (keptModes m I n).card*(L*R) := by
  have he := duo_insert ht hl hy hz hm hu T b t
  simp_rw [← Complex.ofReal_natCast (directions s D).card] at he
  rw [duoRow_eq]
  exact band_transfer hn (restore_periodic _ _ _ _ _ _ _ _ _)
    (fun _ hx => (restore_eval ht hl hx).1) hl (Nat.cast_nonneg _) _ he hR f

end
end OddGoldbach.Critical

end CriticalDuoInsertion

section CriticalSliceNear

/-!
# 两个标记长度接近时的三侧粗糙计数

在根号宽度以内不要求振荡消去，直接数满足三个粗糙条件的点。
若一次素因子上的禁类已覆盖全域，内积为零。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

open Pick

variable {v u w m h₁ h₂ y : ℕ} {F X Y Z : Poly} {q : Duo}

/-- 带相位的双重符号和不超过三侧筛的实际点数。 -/
theorem near_card (q : Duo) (X Y Z : Poly) (m y : ℕ) (f : Frequency) :
    duoRow q X Y Z m y y f ≤ (triSift m y (q.tests y X Y Z)).card := by
  rw [duoRow_eq]
  unfold correlation
  refine (norm_sum_le _ _).trans ?_
  rw [triSift,← sum_boole]
  refine sum_le_sum fun x _ => ?_
  rw [norm_mul,phase_norm,mul_one,norm_mul]
  unfold Duo.tests duoPass
  rw [Pick.tri_survive le_rfl]
  split
  · rw [norm_one,one_mul]
    exact duoSign_bound _ _ _ _
  · simp

/-- 足够长的自由窗口内，非振荡上界也只比主项多一个绝对常量。 -/
theorem near_row (h : q.Valid F X Y Z v u w h₁ h₂ y y)
    (hy : 1 ≤ y) (hm : 3+8*y+𝓹*y ≤ m) (f : Frequency) :
    duoRow q X Y Z m y y f ≤ (𝓺:ℝ)^m*triMass y (q.tests y X Y Z)*triFactor 0 := by
  by_cases ht : TriLive y (q.tests y X Y Z)
  · have hr : Room m y (3+8*y) y 0 := ⟨hy,by omega,le_rfl,by omega⟩
    exact (near_card _ _ _ _ _ _ _).trans (tri_card hr ht)
  rw [h.dead le_rfl ht]
  exact mul_nonneg (mul_nonneg (by positivity) (triMass_nonneg _ _)) (triFactor_pos _).le

/-- 接近对角线时也使用相同的接口，相对代价为固定常数。 -/
theorem near_estimate (hy : 1 ≤ y) (hm : 3+8*y+𝓹*y ≤ m) :
    DuoEstimate v u w m h₁ h₂ y y (triFactor 0) 0 := by
  intro F S X Y Z h f
  rw [mul_zero,add_zero,mul_sum,sum_mul]
  exact sum_le_sum fun q hq => near_row (h q hq) hy hm (f q)

end
end OddGoldbach.Critical.Slice

end CriticalSliceNear

section CriticalSlicePosition

/-!
# 标记次数区间的几何约束

两个标记次数任意排列，先将较长者记作 w。
二者相距至多主次数的一个固定小比例，
所以共同坐标的剩余长度同时足以容纳粗糙计数和双行消去。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

/-- 相邻的两个端点次数。 -/
def Adjacent (n d j : ℕ) : Prop :=
  (d=n ∧ j=n-1) ∨ (d=n-1 ∧ j=n)

/-- 一对有序的标记次数及共同窗口。 -/
structure Position (n A v w u d j m : ℕ) : Prop where
  edge : Adjacent n d j
  small : v ≤ u
  order : u ≤ w
  cutoff : v+2*w+n/A ≤ n-1
  width : w ≤ u+n/(100*𝓹*A)
  sum : v+u+w+m=n-1

variable {n A Q v w u d j m : ℕ}

/-- 一对允许的标记次数决定唯一的窗口长度。 -/
theorem position (he : Adjacent n d j) (hv : v ≤ u) (hw : u ≤ w)
    (hl : v+2*w+n/A ≤ n-1) (hc : w ≤ u+n/(100*𝓹*A)) :
    Position n A v w u d j (n-1-(v+u+w)) :=
  ⟨he,hv,hw,hl,hc,Nat.add_sub_of_le ((show v+u+w ≤ v+2*w by omega).trans
    ((Nat.le_add_right _ _).trans hl))⟩

variable (p : Position n A v w u d j m)
include p

/-- 去掉第一枚素因子与两枚标记后的次数满足自由窗口的精确约束。 -/
theorem Position.dimensions : Size v w u (d-v) (j-w) (j-u) m := by
  obtain ⟨he,_,_,_,_,hh⟩ := p
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact ⟨by omega,by omega,by omega,Or.inr (by omega)⟩
  · exact ⟨by omega,by omega,by omega,Or.inl (by omega)⟩

/-- 第一端次数在主次数以内，且共同坐标长度至少为 v。 -/
theorem Position.outer :
    v+(d-v) ≤ n ∧ v ≤ d-v ∧ 2*v+(d-v) ≤ n+v := by
  obtain ⟨he,hv,hw,_,_,hh⟩ := p
  unfold Adjacent at he
  omega

/-- 两个端点余因子的次数各只可能相差一个首端系数。 -/
theorem Position.upper : j-w ≤ v+u+m+1 ∧ j-u ≤ v+w+m+1 := by
  have he := p.edge
  unfold Adjacent at he
  have hh := p.sum
  omega

/-- 所有标记次数对均保留足够的线性长度。 -/
theorem Position.room : n/A ≤ m := by
  have hw := p.order
  have hl := p.cutoff
  have hh := p.sum
  omega

/-- 标记次数差只用掉共同窗口的一小部分。 -/
theorem Position.gap :
    (𝓹-1)*(w-u)+30*(𝓹*(n/(400*𝓹*A))) ≤ m := by
  have gen (c : ℕ) : c*(𝓹*(n/(c*𝓹*A))) ≤ n/A := by
    rw [← mul_assoc,Nat.mul_comm (c*𝓹) A,← Nat.div_div_eq_div_mul]
    exact Nat.mul_div_le _ _
  have h₁ := gen 100
  have h₂ := gen 400
  have hw := Nat.mul_le_mul (Nat.sub_le 𝓹 1)
    (show w-u ≤ n/(100*𝓹*A) by rw [Nat.sub_le_iff_le_add'];exact p.width)
  have hm := p.room
  omega

/-- 极短间隔上的非振荡三侧上筛也能装入共同窗口。 -/
theorem Position.near (ha : 0 < A) (hq : (16+𝓹)*A ≤ Q) (hy : 1 ≤ n/Q) :
    3+8*(n/Q)+𝓹*(n/Q) ≤ m := by
  have h : (16+𝓹)*(n/Q) ≤ n/A := by
    rw [Nat.le_div_iff_mul_le ha]
    refine le_trans ?_ (Nat.mul_div_le n Q)
    rw [show (16+𝓹)*(n/Q)*A=(16+𝓹)*A*(n/Q) by ring]
    exact Nat.mul_le_mul_right _ hq
  rw [add_mul] at h
  exact le_trans (by omega) p.room

end
end OddGoldbach.Critical.Slice

end CriticalSlicePosition

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalSliceFixed in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalDuoAssemble

/-!
# 非异常双行的估计

按每条双行选择一个使加强相关最大的相位，再将各行的误差相加。
局部测试全覆盖时，原始行相关等于零。因而这里无需假设行选择已经
预先删去这些行，也不必比较全覆盖行的截断筛多项式。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick SuperPolyChar2.Part52JointBinBound

namespace DuoParameters

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {v u w m h₁ h₂ z y : ℕ} {F : Poly} {S : Finset Duo}
  {X Y Z : Duo → Poly} (p : DuoParameters D v u w m h₁ h₂ z y)

/-- 选入加强测试的行函数。 -/
def active (q : Duo) (X Y Z : Poly) :=
  duoSelected q X Y Z z y (3+4*(p.k+2)*y) p.a p.T p.b p.t p.s D (Trunc.coeff y p.k)

/-- 整行归一化的遗漏上界。 -/
def rowLeak : ℝ := duoOmitCost (v+w) p.s p.r h₂ m p.T p.t / (𝓺:ℝ)^p.b

/-- 整行遗漏上界非负。 -/
theorem rowLeak_nonneg : 0 ≤ p.rowLeak :=
  div_nonneg (duoOmitCost_nonneg _ _ _ _ _ _ _) (by positivity)

/-- 收束单行误差，允许禁类全覆盖。 -/
theorem one {q : Duo} {X Y Z : Poly} {R : ℝ} (hq : q.Valid F X Y Z v u w h₁ h₂ z y)
    (he : ¬p.excluded F q) (hR : ∀ g, ‖correlation m (p.active q X Y Z) g‖ ≤ R) (f : Frequency) :
    (directions p.s D).card * duoRow q X Y Z m z y f ≤
      p.multiplier*((𝓺:ℝ)^m*triMass y (q.tests z X Y Z)*(directions p.s D).card*p.ε +
        (directions p.s D).card*((𝓺:ℝ)^m*p.rowLeak) +
        (directions p.s D).card*((𝓺:ℝ)^m*triMass y (q.tests z X Y Z)*rate 3 p.k)) +
      (keptModes m (p.M^𝓹) p.o).card*(p.multiplier*R) := by
  by_cases hlive : TriLive y (q.tests z X Y Z)
  · have hh := duo_transfer_row (T := p.T) (b := p.b) (t := p.t)
      (p.dense hq he) p.multiplier_nonneg p.free p.shape.trial.positive p.lower p.room hlive hR f
    exact hh.trans (add_le_add (mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (p.bound _ _ _ _ hlive) (p.omitted hq)) le_rfl)
      p.multiplier_nonneg) le_rfl)
  rw [hq.dead p.lower hlive,mul_zero]
  have h₀ := (norm_nonneg _).trans (hR f)
  have hu₁ := p.multiplier_nonneg
  have hu₂ := p.rowLeak_nonneg
  have h₃ := p.error
  have h₄ := triMass_nonneg y (q.tests z X Y Z)
  have h₅ := tri_rate p.k
  positivity

set_option maxHeartbeats 550000 in
/-- 任何没有短缺异常的行集合满足生存率相对估计。 -/
theorem retained (h : ∀ q ∈ S, q.Valid F (X q) (Y q) (Z q) v u w h₁ h₂ z y)
    (he : ∀ q ∈ S, ¬p.excluded F q) (f : Duo → Frequency) :
    ∑ q ∈ S, duoRow q (X q) (Y q) (Z q) m z y (f q) ≤
      (𝓺:ℝ)^m * (∑ q ∈ S, triMass y (q.tests z (X q) (Y q) (Z q))) * p.scale +
        (𝓺:ℝ)^(m+2*v+u+w)*p.leakage := by
  choose ξ hξ using fun q => maximize m (p.active q (X q) (Y q) (Z q))
  have hc : (S.card:ℝ) ≤ (𝓺:ℝ)^(2*v+u+w) := by
    exact_mod_cast duo_card (fun q hq => (h q hq).clean)
  have hh := p.shape.direction_bound p.panel h p.prime p.slots (Trunc.abs_coeff y p.k) ξ
  rw [show m+2*v+u+w=m+(2*v+u+w) by omega,pow_add] at hh ⊢
  exact duo_collect (ε := p.ε) (ρ := rate 3 p.k) (p := (𝓺:ℝ)^m)
    (R := duoCellCost v w h₂ m y p.s p.b) p.panel.pos (by positivity) p.multiplier_nonneg p.rowLeak_nonneg
    (Nat.cast_nonneg (keptModes m (p.M^𝓹) p.o).card) hc
    (fun q => duoRow q (X q) (Y q) (Z q) m z y (f q))
    (fun q => triMass y (q.tests z (X q) (Y q) (Z q)))
    (fun q => ‖correlation m (p.active q (X q) (Y q) (Z q)) (ξ q)‖)
    (fun q hq => p.one (h q hq) (he q hq) (hξ q) (f q)) hh

end DuoParameters

end
end OddGoldbach.Critical

end CriticalDuoAssemble

section CriticalDuoEstimate

/-!
# 双行消去估计的参数版本

将异常行按起点总量的平凡界计入绝对误差。
剩余行由共同投影和第二次分组控制，其生存率之和可以放大到原集合。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

namespace DuoParameters

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {D : ι → ℕ}
  {v u w m h₁ h₂ z y : ℕ} {F : Poly} {S : Finset Duo}
  {X Y Z : Duo → Poly} {η τ : ℝ} (p : DuoParameters D v u w m h₁ h₂ z y)

/-- 异常行的平凡贡献。 -/
theorem discarded (h : ∀ q ∈ S, q.Valid F (X q) (Y q) (Z q) v u w h₁ h₂ z y)
    (f : Duo → Frequency) :
    ∑ q ∈ S.filter (p.excluded F), duoRow q (X q) (Y q) (Z q) m z y (f q) ≤
      (𝓺:ℝ)^(m+2*v+u+w)*(1/(𝓺:ℝ)^(5*p.U)) := by
  refine (sum_le_sum fun q _ => duoRow_le q (X q) (Y q) (Z q) m z y (f q)).trans ?_
  have hc : ((S.filter (p.excluded F)).card:ℝ)*(𝓺:ℝ)^(5*p.U) ≤ (𝓺:ℝ)^(2*v+u+w) := by
    exact_mod_cast p.count h
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),
    mul_right_comm,show m+2*v+u+w = 2*v+u+w+m by omega,pow_add]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- 对任意双行子集与任意相位给出相对和绝对误差。 -/
theorem estimate (hη : p.scale ≤ η) (hτ : p.leakage+1/(𝓺:ℝ)^(5*p.U) ≤ τ) :
    DuoEstimate v u w m h₁ h₂ z y η τ := by
  intro F S X Y Z h f
  let S₀ := S.filter fun q => ¬p.excluded F q
  have hg (q) (hq : q ∈ S₀) := h q (mem_filter.mp hq).1
  have ht := p.retained hg (fun _ hq => (mem_filter.mp hq).2) f
  have he := p.discarded h f
  rw [← sum_filter_add_sum_filter_not S (p.excluded F),add_comm]
  refine (add_le_add ht he).trans ?_
  rw [add_assoc,← mul_add]
  have hm (q : Duo) := triMass_nonneg y (q.tests z (X q) (Y q) (Z q))
  apply add_le_add _ (mul_le_mul_of_nonneg_left hτ (by positivity))
  apply mul_le_mul _ hη p.scale_nonneg (mul_nonneg (by positivity) (sum_nonneg fun q _ => hm q))
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun q _ _ => hm q)) (by positivity)

end DuoParameters

end
end OddGoldbach.Critical

end CriticalDuoEstimate

section CriticalDuoRate

/-!
# 三侧筛的参数消去顺序

先令筛阶随外部固定参数 Q 线性增长，吸收投影倒数的损失。
给定 Q 后，选取统一秩截断点 j。即使改为三侧测试，
所需的同余模数及高位数字个数仍与主次数无关。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Filter Pick SuperPolyChar2.Part52JointBinBound
open Pattern.Degree (PolyBound)

/-- 三侧筛误差也被统一几何尾项控制。 -/
theorem tri_geometric :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, rate 3 k ≤ M*(1/2)^k := by
  let B : ℝ := (4/3)*Real.exp (4*3)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨Real.exp B * B,by positivity,fun k => ?_⟩
  let E := B*(1/2:ℝ)^(2*k+2)
  have he : E ≤ B := mul_le_of_le_one_right hb (pow_le_one₀ (by norm_num) (by norm_num))
  have ht : E ≤ B*(1/2)^k := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hb
  change Real.exp E * E ≤ _
  rw [mul_assoc (Real.exp B)]
  exact mul_le_mul (Real.exp_le_exp.mpr he) ht (by unfold E; positivity) (by positivity)

/-- 调整筛截断阶数后可吸收给定的任意固定 Q 次幂。 -/
theorem tri_enough (C B : ℕ) {A : ℕ} (hA : 0 < A) :
    ∀ᶠ Q : ℕ in atTop, factorCap C Q * (rate 3 (Q/(16*A)) + rate 3 (Q/(16*A))) ≤
      1 / (Q:ℝ)^B := by
  let f (Q : ℕ) := (Q:ℝ)^B * (factorCap C Q*2)
  have hp : PolyBound f :=
    (PolyBound.arg.pow B).mul
      (((PolyBound.const (16*(C:ℝ)*160000)).mul PolyBound.arg).mul (PolyBound.const 2))
  obtain ⟨M,hm,h⟩ := tri_geometric
  filter_upwards [(hp.mul (PolyBound.const M)).decay (show 0 < 16*A by positivity)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (show (0:ℝ) < 1 by norm_num),
    eventually_ge_atTop 1] with Q he hq
  rw [abs_mul,abs_of_nonneg hm,mul_assoc] at he
  have hh : f Q * rate 3 (Q/(16*A)) ≤ 1 :=
    (mul_le_mul (le_abs_self _) (h _) (tri_rate _).le (abs_nonneg _)).trans he
  rw [le_div_iff₀ (by positivity)]
  unfold f at hh
  linarith only [hh]

/-- 对任意三侧局部测试集合生效的投影条件。 -/
def DuoFlat (A B k j : ℕ) (ε : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {D : ι → ℕ} {s m y c r : ℕ},
    DirectionSize s c A B D → (∑ i, D i) = r → Room m y (s+(𝓹-1)*r) c k →
    j < c → ((fixedMod j)^𝓹).natDegree+𝓹 ≤ s+(𝓹-1)*r →
    m ≤ s+(𝓹-1)*r+𝓹*c → s+(𝓹-1)*r+𝓹*c ≤ m+(𝓹-1) →
    ∀ (a : ℕ) (E J C : Poly) (O : Tests), TriLive y O →
      deviation E J C ((fixedMod j)^𝓹) a m (m-𝓹*(j+1)) s D (triSift m y O) ≤
        (𝓺:ℝ)^m * triMass y O * (directions s D).card * ε

/-- 三侧投影只需一次统一选取截断秩。 -/
theorem exists_duo_flat (A B k : ℕ) (hb : 0 < B) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, DuoFlat A B k j ε := by
  obtain ⟨j,hj⟩ := tri_direction_mean A B k hb hε
  refine ⟨j,?_⟩
  intro ι _ _ D s m y c r hd hr hw hc hi hm hl a E J C O he
  subst r
  exact hj hd hw he le_rfl hc (fixedMod_universal j) hi hm
    (fun l _ x _ => signal_bound E J C a l x)
    (signal_stable E J C a hl)

end
end OddGoldbach.Critical

end CriticalDuoRate

section CriticalDuoScale

/-!
# 双行碰撞预算与临界多项式尺寸

固定外层 Q 后，次数超过 5000Q 的不同素因子不超过 U 个；
其余素因子的幂次选择只造成关于主次数的固定次多项式损失。
因此单行窗口也足以容纳双行碰撞和三侧测试。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Filter Pick

/-- 小素因子部分的幂次选择被四次根尺度吸收。 -/
theorem duo_power (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, (N+1)^d ≤ 𝓺^fourth N := by
  filter_upwards [fourth_exp (2^d) d,eventually_ge_atTop 1] with N ht hn
  exact (Nat.pow_le_pow_left (show N+1 ≤ 2*N by omega) _).trans
    ((mul_pow 2 N d).trans_le ht)

/-- 碰撞除数上界被少量投影预算吸收。 -/
theorem duo_divisor (Q : ℕ) (hq : 0 < Q) :
    ∀ᶠ N : ℕ in atTop, ∀ {x U : ℕ}, x ≤ N → fourth N ≤ U → U=N/Q/5000 → 1 ≤ U →
      x+divisorLoss (5000*Q) N ≤ 𝓺^(4*U) := by
  filter_upwards [duo_power (𝓺^(5000*Q+1)),duo_power 1] with N hd hn
  intro x U hx hU hu hh
  have hq' : 0 < 5000*Q := by positivity
  have h : N/(5000*Q+1) ≤ U := by
    rw [hu,Nat.div_div_eq_div_mul,Nat.mul_comm Q]
    exact Nat.div_le_div_left (Nat.le_succ _) hq'
  have hl : 2^(N/(5000*Q+1)) ≤ 𝓺^U :=
    (Nat.pow_le_pow_left (by have := order_ge; omega : 2 ≤ 𝓺) _).trans
      (Nat.pow_le_pow_right order_pos h)
  have hp := Nat.pow_le_pow_right order_pos hU
  have ht : divisorLoss (5000*Q) N ≤ 𝓺^(2*U) := by
    rw [two_mul,pow_add]
    exact Nat.mul_le_mul (hd.trans hp) hl
  rw [pow_one] at hn
  have hx' : x ≤ 𝓺^(2*U) := hx.trans ((Nat.le_succ N).trans ((hn.trans hp).trans
    (Nat.pow_le_pow_right order_pos (by omega))))
  refine le_trans ?_ (Nat.pow_le_pow_right order_pos
    (show 2*U+1 ≤ 4*U by omega))
  rw [pow_succ]
  have := Nat.mul_le_mul_left (𝓺^(2*U)) (show 2 ≤ 𝓺 by have := order_ge;omega)
  rw [mul_two] at this
  omega

/-- 极小因子截断最终小于共同的粗糙度门槛。 -/
theorem duo_depth (K : ℕ) {Q : ℕ} (hq : 0 < Q) :
    ∀ᶠ N : ℕ in atTop, smallDepth K (fourth N) ≤ N/Q := by
  filter_upwards [fourth_negligible (2^(K+K+2)) hq] with N h
  rw [smallDepth,mul_comm]
  exact (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 2 ≠ 0) _)).trans h

variable {N A Q b d k m v u w h₁ h₂ y r s K c n U Δ a j : ℕ}

/-- 单行参数给出双行组合中所需的高度、体积与模三条件。 -/
theorem duo_shape (p : RowScale N A Q b k U y a K j)
    (g : Region N A (v+u) (v+w) m h₁ h₂ N)
    (l : Lengths N (v+u) (v+w) m h₂ a Δ s r c d n)
    (ht : smallDepth K b ≤ y) :
    DuoShape v u w m h₁ h₂ y y s r a d (testDepth b) b (smallDepth K b) c n K
      (3+4*(k+2)*y) := by
  obtain ⟨hb,hy,ha⟩ := p.Bbound
  have hp := l.prime
  have hn := l.total
  have hs := p.small
  have hc := l.room
  have hl := p.sieve
  have hm := l.length
  have hd := g.separated
  have hf := p.depth
  have hpt := Nat.mul_le_mul_left 𝓹 (ht.trans ha.le)
  have hpm := l.high
  have hpa := Cost.scaled a
  unfold testDepth at hf
  exact ⟨⟨hb.trans hy,by omega,by omega,p.positive,by omega,le_rfl⟩,g.left,g.left',
    g.right,by omega,ht,by omega,l.upper,l.mod,l.diff,l.total,l.max.trans p.limit,by omega⟩

end
end OddGoldbach.Critical

end CriticalDuoScale

section CriticalDuoWitness

/-!
# 单行参数向双行参数的提升

把合并分母的两个次数 v+u 与 v+w 代入单行方向选择。
第一层因子的次数 v 在两侧各出现一次，但做碰撞计数时
额外的因子次数仅为 v，因此主次数仍足以界定除数预算。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Filter Pick SuperPolyChar2.Part52JointBinBound

variable {N A Q b d k m v u w h₁ h₂ y r s K c n U Δ a j z : ℕ} {D : Fin z → ℕ}

/-- 统一参数的见证。全部方向只取决于各次数，与行的系数无关。 -/
def duo_parameters (hd : DirectionSize s c (4*A+3) (rankFactor A) D)
    (q : Panel D (v+u) (v+w) s r h₂ (labelLength h₂ (v+w) m j) ((fixedMod j)^𝓹).natDegree
        (Cost.marginalPrice K*n) U y)
    (hnarrow : v+w+32*U ≤ v+u+r)
    (hf : DuoFlat (4*A+3) (rankFactor A) k j (rate 3 k))
    (p : RowScale N A Q b k U y a K j)
    (g : Region N A (v+u) (v+w) m h₁ h₂ N)
    (l : Lengths N (v+u) (v+w) m h₂ a Δ s r c d n)
    (ht : smallDepth K b ≤ y) (hv : v ≤ u) (hn : 2*v+u ≤ N)
    (hb : v+u+divisorLoss (5000*Q) N ≤ 𝓺^(4*U)) :
    DuoParameters D v u w m h₁ h₂ y y where
  s := s
  r := r
  k := k
  U := U
  H := Cost.marginalPrice K*n
  a := a
  d := d
  K := K
  n := n
  c := c
  b := b
  t := smallDepth K b
  T := testDepth b
  l := 4*b
  o := freeLength m j
  j := labelLength h₂ (v+w) m j
  M := fixedMod j
  ε := rate 3 k
  N := N
  g := 5000*Q
  shape := duo_shape p g l ht
  panel := q
  narrow := hnarrow
  ctrl := p.ctrl l
  order := hv
  lower := le_rfl
  prime := q.big
  slots := q.lower
  room := p.enough l
  free := Nat.sub_le _ _
  leading := (p.label g.area l).1
  monic := fixedMod_monic j
  error := (tri_rate k).le
  cap := hn
  budget := hb
  supply := fun _ he hk hr => p.supplies g.area l he hk hr
  bound := hf hd q.length (p.room_for_sieve l) (p.jet l).1 (p.jet l).2 l.lower l.upper a

/-- 原始次数约束保证合并分母后仍在单行参数区间内。 -/
theorem duo_region (hs : u+Nat.sqrt N ≤ w) (hd : v+u+w+m=N-1)
    (hm : (𝓹-1)*(w-u)+30*(𝓹*(N/A)) ≤ m)
    (hl : v+u+m ≤ h₁) (hl' : h₁ ≤ v+u+m+1)
    (hr : v+w+m ≤ h₂) (hr' : h₂ ≤ v+w+m+1) :
    Region N A (v+u) (v+w) m h₁ h₂ N := by
  refine ⟨le_rfl,by omega,by omega,hl,hl',hr,hr',by omega,?_⟩
  rw [Nat.add_sub_add_left]
  exact hm

end
end OddGoldbach.Critical

end CriticalDuoWitness

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.CriticalSliceFixed in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section CriticalDuoEnvelope

/-!
# 双行误差的多项式包络

所有长度均不超过主次数的八倍时，遗漏项可直接用单行估计的次数上界。
此外，双行起点的代价包含一个十二次因子，分母重数及共享大素因子的
代价包含一个二次因子。在开平方之前一并用固定多项式控制它们。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick
open Pattern.Degree (PolyBound)

/-- 十二次截断筛因子。 -/
def triEnvelope (x : ℝ) (N : ℕ) := (8*(N:ℝ)*x)^12

/-- 大平方起点的多项式因子。 -/
def startEnvelope (x : ℝ) (N : ℕ) := (32*(N:ℝ)+1)*(1+triEnvelope x N)

/-- 开平方之前的组内二阶矩因子。 -/
def groupEnvelope (x : ℝ) (N : ℕ) :=
  triEnvelope x N * ((𝓺:ℝ)*(8*(N:ℝ)) + (12*(8*(N:ℝ))*(8*(N:ℝ))+3))

/-- 三侧截断筛的多项式增长。 -/
theorem triEnvelope_poly (x : ℝ) : PolyBound (triEnvelope x) :=
  (((PolyBound.const 8).mul PolyBound.arg).mul (PolyBound.const x)).pow 12

/-- 起点误差的多项式增长。 -/
theorem startEnvelope_poly (x : ℝ) : PolyBound (startEnvelope x) :=
  (((PolyBound.const 32).mul PolyBound.arg).add (PolyBound.const 1)).mul
    ((PolyBound.const 1).add (triEnvelope_poly x))

/-- 组内二阶矩的多项式增长。 -/
theorem groupEnvelope_poly (x : ℝ) : PolyBound (groupEnvelope x) :=
  (triEnvelope_poly x).mul (((PolyBound.const (𝓺:ℝ)).mul ((PolyBound.const 8).mul PolyBound.arg)).add
    ((((PolyBound.const 12).mul ((PolyBound.const 8).mul PolyBound.arg)).mul
      ((PolyBound.const 8).mul PolyBound.arg)).add (PolyBound.const 3)))

variable {N v w b s r h m t T y : ℕ}

/-- 方向遗漏的分子不超过已有的单行高度包络。 -/
theorem duo_height (hv : v ≤ 8*N) (hs : s ≤ 8*N) (hr : r ≤ 8*N) (hh : h ≤ 8*N)
    (hm : m ≤ 8*N) (hT : T ≤ 8*N) (ht : t ≤ 8*N) :
    duoOmitCost v s r h m T t ≤ heightLoss (euler 1)⁻¹ N := by
  refine le_trans ?_ (height_loss (Nat.zero_le _) hv hs hr hh hm hT ht)
  unfold duoOmitCost omitCost
  push_cast
  linarith only [Nat.cast_nonneg (α := ℝ) s,Nat.cast_nonneg (α := ℝ) r]

/-- 由筛截断长度得出十二次因子的包络。 -/
theorem tri_envelope (hy : y ≤ 8*N) : triCost y ≤ triEnvelope (euler 1)⁻¹ N :=
  pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (euler_pos _).le) (inverse_mono hy) _

/-- 起点大平方例外在同一预算下的误差。 -/
theorem start_envelope (hv : v+w ≤ 8*N) (hh : h ≤ 8*N) (hm : m ≤ 8*N)
    (hy : y ≤ 8*N) (b : ℕ) :
    startLoss v w h m b * (1+triCost y) ≤ startEnvelope (euler 1)⁻¹ N / (𝓺:ℝ)^b := by
  have h₁ : ((2*(v+w)+h+m+1:ℕ):ℝ) ≤ 32*N+1 :=
    by exact_mod_cast (show 2*(v+w)+h+m+1 ≤ 32*N+1 by omega)
  have hp := triCost_nonneg y
  rw [startLoss,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right
    (mul_le_mul h₁ (add_le_add le_rfl (tri_envelope hy)) (by positivity) (by positivity))
    (by positivity)

/-- 第二次分组开平方误差的包络。 -/
theorem group_envelope (hv : v+w+h ≤ 8*N) (hs : s ≤ 8*N) (hy : y ≤ 8*N) (b : ℕ) :
    duoRate y s (v+w+h) b (v+w) ≤ Real.sqrt (groupEnvelope (euler 1)⁻¹ N / (𝓺:ℝ)^b) := by
  have h₁ : ((v+w:ℕ):ℝ) ≤ 8*N := by exact_mod_cast (show v+w ≤ 8*N by omega)
  have h₂ : ((v+w+h:ℕ):ℝ) ≤ 8*N := by exact_mod_cast hv
  have h₃ : (s:ℝ) ≤ 8*N := by exact_mod_cast hs
  have hp := (triCost_nonneg y).trans (tri_envelope hy)
  unfold duoRate triLoss groupEnvelope
  rw [← add_div,← mul_div_assoc]
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul (tri_envelope hy) _ (by positivity) hp
  gcongr

end
end OddGoldbach.Critical

end CriticalDuoEnvelope

section CriticalDuoDecay

/-!
# 双行消去的绝对误差

先把没有开平方的遗漏项、起点项合并为单个多项式；
再把二阶矩的根式与短缺计数分别估计。三个界均可分配
目标误差的三分之一，且对区域内所有长度一致。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Pick Filter
open Pattern.Degree (PolyBound)

/-- 固定投影放大率与频率个数上界后，聚合损失小于任意给定负幂。 -/
theorem duo_fractions {x y z : ℕ → ℝ} (hx : PolyBound x) (hy : PolyBound y)
    (hz : PolyBound z) (L V : ℝ) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, 0 ≤ z N →
      (L*(x N / (𝓺:ℝ)^fourth N) +
        V*(L*(Real.sqrt (z N / (𝓺:ℝ)^fourth N)+y N/(𝓺:ℝ)^fourth N))) +
        1/(𝓺:ℝ)^fourth N ≤ 1/(N:ℝ)^d := by
  have h := ((PolyBound.const L).mul hx).add
    ((PolyBound.const V).mul ((PolyBound.const L).mul hy))
  filter_upwards [fourth_fraction h d, fourth_sqrt hz (V*L) d,
    fourth_fraction (PolyBound.const 1) d] with N h₁ h₂ h₃
  intro hp
  refine le_trans ?_ ((add_le_add (add_le_add h₁ (h₂ hp)) h₃).trans_eq
    (show 1/(N:ℝ)^d/3+1/(N:ℝ)^d/3+1/(N:ℝ)^d/3=1/(N:ℝ)^d by ring))
  exact le_of_eq (by ring)

/-- 区域内所有双行都服从同一个误差界，无需事先固定各行的次数。 -/
theorem duo_decay (L V : ℝ) (d : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ {p q : ℝ} {v w s r h m T t y U : ℕ},
      0 ≤ p → p ≤ L → 0 ≤ q → q ≤ V → fourth N ≤ U →
      v+w+h ≤ 8*N → s ≤ 8*N → r ≤ 8*N → m ≤ 8*N →
      T ≤ 8*N → t ≤ 8*N → y ≤ 8*N →
      p*(duoOmitCost (v+w) s r h m T t / (𝓺:ℝ)^fourth N) +
        q*(p*duoCellCost v w h m y s (fourth N)) +
        1/(𝓺:ℝ)^(5*U) ≤ 1/(N:ℝ)^d := by
  filter_upwards [duo_fractions (height_poly (euler 1)⁻¹) (startEnvelope_poly (euler 1)⁻¹)
    (groupEnvelope_poly (euler 1)⁻¹) L V d] with N hz
  intro p q v w s r h m T t y U hp hL hq hV hU hv hs hr hm hT ht hy
  have hv' : v+w ≤ 8*N := by omega
  have hh : h ≤ 8*N := by omega
  have hL' := hp.trans hL
  have ho := duo_height hv' hs hr hh hm hT ht
  have hc := add_le_add (group_envelope hv hs hy (fourth N))
    (start_envelope hv' hh hm hy (fourth N))
  have hC := duoCellCost_nonneg v w h m y s (fourth N)
  have h₀ : 0 ≤ groupEnvelope (euler 1)⁻¹ N := by
    unfold groupEnvelope triEnvelope
    exact mul_nonneg (Even.pow_nonneg (by decide : Even 12) _) (by positivity)
  refine le_trans ?_ (hz h₀)
  refine add_le_add (add_le_add ?_ ?_) (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ order_gt_one_real.le (by omega)))
  · exact mul_le_mul hL (div_le_div_of_nonneg_right ho (by positivity))
      (div_nonneg (duoOmitCost_nonneg _ _ _ _ _ _ _) (by positivity)) hL'
  · exact mul_le_mul hV (mul_le_mul hL hc hC hL') (mul_nonneg hp hC) (hq.trans hV)

end
end OddGoldbach.Critical

end CriticalDuoDecay

section CriticalDuoUniform

/-!
# 半长度区域双行估计

先增大外部参数 Q，用几何尾项获得相对误差的任意固定负幂。
对这样的 Q 统一固定投影宽度，再增大主次数，吸收遗漏项、
二阶矩及碰撞项。所得结论同时适用于所有可选的次数与行子集。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Filter Pick SuperPolyChar2.Part52JointBinBound

set_option maxHeartbeats 750000 in
/-- 三侧采用同一截断时的双行消去，保留任意逐行加性相位。 -/
theorem duo_uniform (A B D : ℕ) (ha : 0 < A) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ v u w m h₁ h₂ : ℕ,
      v ≤ u → u+Nat.sqrt n ≤ w → v+u+w+m=n-1 →
      (𝓹-1)*(w-u)+30*(𝓹*(n/A)) ≤ m →
      v+u+m ≤ h₁ → h₁ ≤ v+u+m+1 → v+w+m ≤ h₂ → h₂ ≤ v+w+m+1 →
      DuoEstimate v u w m h₁ h₂ (n/Q) (n/Q) (1/(Q:ℝ)^B) (1/(n:ℝ)^D) := by
  let K := 16*A
  have hk : 0 < K := by unfold K; positivity
  let C := Cost.marginalPrice K
  filter_upwards [tri_enough C B ha,eventually_ge_atTop 1,
    (div_to_top K hk).eventually (eventually_ge_atTop 1),
    (div_to_top K hk).eventually (eventually_ge_atTop (Cost.baseLength K))]
    with Q hr hq hk₀ hk₁
  -- 截断秩只依赖外层参数，保留频率的个数因而不随主次数增长。
  have hp : 0 < rankFactor A := by unfold rankFactor; positivity
  obtain ⟨j,hj⟩ := exists_duo_flat (4*A+3) (rankFactor A) (Q/K) hp (tri_rate (Q/K))
  filter_upwards [scales ha hq hk₀ hk₁ j,
    duo_decay (factorCap C Q) ((𝓺:ℝ)^Pick.width j) D,duo_depth K hq,
    duo_divisor Q hq] with n p hl ht hd v u w m h₁ h₂ hv hs he hm h₁l h₁r h₂l h₂r
  -- 合并分母，选择方向及临界多项式的确切次数。
  have g := duo_region hs he hm h₁l h₁r h₂l h₂r
  obtain ⟨s,c,d,t,l⟩ := choose_lengths g p.coarse p.positive
  obtain ⟨z,D₀,hD,q⟩ := p.choose_slots g.area l
  have hb := hd (show v+u ≤ n by omega) p.height rfl (p.start.trans p.height)
  let params := duo_parameters hD q (by have := p.cutoff;have := p.sparse;have := l.offset;omega) hj p g l ht hv (by omega) hb
  have hM : params.multiplier ≤ factorCap C Q := p.cap l
  have hη : params.scale ≤ 1/(Q:ℝ)^B :=
    (mul_le_mul_of_nonneg_right hM (add_nonneg
      (tri_rate (Q/K)).le (tri_rate (Q/K)).le)).trans hr
  -- 所有其余代价都有统一的多项式包络与四次根尺度的指数节省。
  have hτ : params.leakage + 1/(𝓺:ℝ)^(5*params.U) ≤ 1/(n:ℝ)^D := by
    have hy := p.ymax
    have hx := g.free
    obtain ⟨h₀,hT,ht',h₃,h₄⟩ := p.maximums g.area l
    exact hl params.multiplier_nonneg hM (Nat.cast_nonneg _) (p.power_bound l) p.height
      (show v+w+h₂ ≤ 8*n by omega) h₃ h₄ (show m ≤ 8*n by omega) hT ht'
      (show n/Q ≤ 8*n by omega)
  intro F S X Y Z h f
  exact params.estimate hη hτ h f

end
end OddGoldbach.Critical

end CriticalDuoUniform

section CriticalSliceScale

/-!
# 双行切片估计的共同尺度

粗糙度参数 Q 控制筛误差。固定 Q 后，主次数 n 可以同时保证
异常行预算、根号宽度内的比例以及其余行的消去。
把这三个条件打包，后续求和时不再改变任何截断参数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

open Filter

/-- 在取平方根前多留十次外部参数的衰减。 -/
def depth (K : ℕ) := 2*K+10

/-- 长度接近的有序对。 -/
def Near (n w u : ℕ) := w < u+Nat.sqrt n ∧ u < w+Nat.sqrt n

/-- 长度接近时用三侧筛常数，其余行保留相对误差。 -/
def charge (n Q K w u : ℕ) : ℝ :=
  3*(1/(Q:ℝ)^depth K) + if Near n w u then triFactor 0 else 0

/-- 外层参数的数值要求及所有方向上一致的消去估计。 -/
structure Scale (n A Q K : ℕ) : Prop where
  positive : 0 < A
  qpos : 0 < Q
  npos : 1 ≤ n
  small : (16+𝓹)*A ≤ Q
  cutoff : 1 ≤ n/Q
  price : 4*(𝓺:ℝ) * (4004*Real.exp 9) * 2^8 ≤ (Q:ℝ)^2
  absolute : Q^depth K ≤ n
  rare : RareBudget n (n/Q) Q
  close : (2*(Nat.sqrt n:ℝ))*triFactor 0 ≤ (n:ℝ)*(1/(Q:ℝ)^depth K)
  cancel : ∀ v u w m h₁ h₂ : ℕ, v ≤ u → u+Nat.sqrt n ≤ w → v+u+w+m=n-1 →
      (𝓹-1)*(w-u)+30*(𝓹*(n/(400*𝓹*A))) ≤ m →
      v+u+m ≤ h₁ → h₁ ≤ v+u+m+1 → v+w+m ≤ h₂ → h₂ ≤ v+w+m+1 →
      DuoEstimate v u w m h₁ h₂ (n/Q) (n/Q) (1/(Q:ℝ)^depth K) (1/(n:ℝ)^10)

/-- 根号宽度乘任何固定代价，最终被线性长度吸收。 -/
theorem close_eventually (K : ℕ) {Q : ℕ} (hq : 0 < Q) :
    ∀ᶠ n : ℕ in atTop, (2*(Nat.sqrt n:ℝ))*triFactor 0 ≤
      (n:ℝ)*(1/(Q:ℝ)^depth K) := by
  obtain ⟨C,hC⟩ := exists_nat_gt (2*triFactor 0*(Q:ℝ)^depth K)
  filter_upwards [eventually_ge_atTop (C^2)] with n hn
  have hh : 2*triFactor 0*(Q:ℝ)^depth K ≤ Nat.sqrt n :=
    hC.le.trans (by exact_mod_cast Nat.le_sqrt'.mpr hn)
  rw [← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
  have ht : (Nat.sqrt n:ℝ)*(Nat.sqrt n:ℝ) ≤ n := by exact_mod_cast Nat.sqrt_le n
  exact (le_of_eq (by ring : 2*(Nat.sqrt n:ℝ)*triFactor 0*Q^depth K =
    (Nat.sqrt n:ℝ)*(2*triFactor 0*Q^depth K))).trans
      ((mul_le_mul_of_nonneg_left hh (by positivity)).trans ht)

/-- 先取充分大的 Q，随后再统一选取 n。 -/
theorem exists_scale (A K : ℕ) (ha : 0 < A) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, Scale n A Q K := by
  obtain ⟨C,hC⟩ := exists_nat_gt (4*(𝓺:ℝ)*(4004*Real.exp 9)*2^8)
  filter_upwards [duo_uniform (400*𝓹*A) (depth K) 10 (by have := char_pos; positivity),
    eventually_ge_atTop 1,eventually_ge_atTop ((16+𝓹)*A),eventually_ge_atTop C]
    with Q hc hq hs ht
  have hp : 4*(𝓺:ℝ)*(4004*Real.exp 9)*2^8 ≤ (Q:ℝ)^2 :=
    hC.le.trans (by exact_mod_cast ht.trans (Nat.le_self_pow (by decide : 2 ≠ 0) Q))
  filter_upwards [hc,eventually_ge_atTop 1,(div_to_top Q hq).eventually
    (eventually_ge_atTop 1),eventually_ge_atTop (Q^depth K),rare_eventually hq,
    close_eventually K hq] with n hn h₁ hy h₂ hr hw
  exact ⟨ha,hq,h₁,hs,hy,hp,h₂,hr,hw,hn⟩

end
end OddGoldbach.Critical.Slice

end CriticalSliceScale

section CriticalSliceMarked

/-!
# 异常坐标上的重数

第一端的坐标与素因子一经确定，第二端的多项式也就确定。
每个非零行仅标记该多项式的一个粗糙因子，
故标记重数至多为二的固定次幂。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

variable {n y e v u w h h₁ h₂ Q : ℕ} {F E D X : Poly}

/-- 余式非零，否则外部素因子将整除目标。 -/
theorem residual_ne (he : E ∈ outer v F) (X : Poly) : F-E*X ≠ 0 := by
  have hi := (mem_primes.mp (mem_filter.mp he).1).2.1
  intro hz
  exact hi.not_isUnit ((mem_filter.mp he).2.isUnit_of_dvd' (dvd_refl E)
    (show E ∣ F by rw [sub_eq_zero.mp hz];exact dvd_mul_right _ _))

/-- 固定主次数上的外部标记重数界。 -/
theorem marked_sum (hf : monicAt n F) (he : E ∈ outer v F)
    (hx : X ∈ support y e) (hl : v+e ≤ n) (hQ : n/(y+1) ≤ Q) (u h : ℕ) :
    ∑ J ∈ marks y u F, |sign y h F E J X| ≤ (2:ℝ)^Q := by
  let S := (marks y u F).filter fun J => sign y h F E J X ≠ 0
  have hd : (F-E*X).natDegree ≤ n :=
    (natDegree_sub_le F (E*X)).trans (max_le hf.2.le
      (natDegree_mul_le.trans ((Nat.add_le_add (outer_monic he).2.le
        (mem_monics.mp (mem_filter.mp hx).1).2.le).trans hl)))
  have hc : S.card ≤ 2^Q := by
    refine (rough_divisors (a := y) (residual_ne he X) ?_).trans
      (Nat.pow_le_pow_right (by decide) ((Nat.div_le_div_right hd).trans hQ))
    intro J hj
    obtain ⟨hj,hs⟩ := mem_filter.mp hj
    obtain ⟨Y,_,he,_⟩ := sign_witness hs
    exact ⟨(marks_monic hj).1,⟨Y,by linear_combination -he⟩,marks_rough hj⟩
  calc
    _ = ∑ J ∈ S, |sign y h F E J X| := by
      symm
      refine sum_subset (filter_subset _ _) fun J hj hn => ?_
      have hz : sign y h F E J X = 0 := Classical.byContradiction (fun he => hn (mem_filter.mpr ⟨hj,he⟩))
      exact abs_eq_zero.mpr hz
    _ ≤ ∑ _ ∈ S, (1:ℝ) := sum_le_sum fun J hj =>
      sign_bound y h F E X (marks_monic (mem_filter.mp hj).1).1.ne_zero
    _ ≤ (2:ℝ)^Q := by rw [sum_const,nsmul_eq_mul,mul_one]; exact_mod_cast hc

/-- 异常点处所有标记对的总贡献。 -/
theorem marked_pair (hf : monicAt n F) (he : E ∈ outer v F)
    (hd : D ∈ outer v F) (hx : X ∈ support y e) (hl : v+e ≤ n) (hQ : n/(y+1) ≤ Q)
    (w u h₁ h₂ : ℕ) :
    ∑ J ∈ marks y w F, ∑ M ∈ marks y u F,
      |factor y h₁ h₂ F ⟨D,J,E,M⟩ X| ≤ ((2:ℝ)^Q)^2 := by
  simp only [factor,abs_mul,← mul_sum,← sum_mul,sq]
  exact mul_le_mul (marked_sum hf he hx hl hQ w h₁) (marked_sum hf hd hx hl hQ u h₂)
    (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)

end
end OddGoldbach.Critical.Slice

end CriticalSliceMarked

section CriticalSliceHit

/-!
# 例外坐标的计数

一旦某行非零，仿射余式 F−EX 首一且粗糙。若它不与固定的 H 互素，
则与 H 共享一枚次数大于门槛的素因子。即使素因子的次数超过窗口，
满足对应条件的坐标也至多有一个。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

/-- 余式与 H 共享大素因子的所有坐标。 -/
def hits (y e : ℕ) (F E H : Poly) :=
  (monics e).filter fun X => ∃ P ∈ factors H, y < P.natDegree ∧ P ∣ F-E*X

variable {y e v u h : ℕ} {F E H X J P : Poly}

/-- 一个大素因子只允许一个剩余类，首项在两坐标相减时抵消。 -/
theorem hit_count (he : IsCoprime E F) (e : ℕ)
    (hi : Irreducible P) (hy : y < P.natDegree) :
    ((monics e).filter fun X => P ∣ F-E*X).card ≤ 𝓺^(e-y) := by
  let T := (monics e).filter fun X => P ∣ F-E*X
  by_cases hn : T.Nonempty
  · obtain ⟨A,hA⟩ := hn
    obtain ⟨hm,hd⟩ := mem_filter.mp hA
    have hc : IsCoprime P E := hi.coprime_iff_not_dvd.mpr fun h =>
      hi.not_isUnit (he.isUnit_of_dvd' h ((dvd_sub_left (dvd_mul_of_dvd_left h A)).mp hd))
    have hs : T ⊆ (vectors (e-y)).image (fun t => A+P*t) := by
      intro X hx
      obtain ⟨hx,hp⟩ := mem_filter.mp hx
      have hq : P ∣ E*(X-A) := by
        rw [show E*(X-A)=(F-E*A)-(F-E*X) by ring]
        exact dvd_sub hd hp
      obtain ⟨t,ht⟩ := hc.dvd_of_dvd_mul_left hq
      refine mem_image.mpr ⟨t,?_,by rw [← ht];ring⟩
      have hl := diff_degree (N := e) (mem_monics.mp hx) (mem_monics.mp hm)
      rw [ht] at hl
      exact (vector_mul hi.ne_zero).mp (vector_raise (mem_vectors.mpr hl) (by omega))
    exact (card_le_card hs).trans (card_image_le.trans_eq (card_vectors _))
  · change T.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hn,card_empty]
    exact Nat.zero_le _

/-- 对固定多项式的全部大素因子求并。 -/
theorem hits_count (he : IsCoprime E F) (hh : H ≠ 0) (e y : ℕ) :
    (hits y e F E H).card ≤ H.natDegree * 𝓺^(e-y) := by
  let S := (factors H).filter fun P => y < P.natDegree
  have ht : hits y e F E H ⊆ S.biUnion (fun P => (monics e).filter fun X => P ∣ F-E*X) := by
    intro X hx
    obtain ⟨hx,P,hp,hy,hd⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨P,mem_filter.mpr ⟨hp,hy⟩,mem_filter.mpr ⟨hx,hd⟩⟩
  refine (card_le_card ht).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (g := fun _ => 𝓺^(e-y)) fun P hp => ?_).trans ?_
  · obtain ⟨hP,hy⟩ := mem_filter.mp hp
    exact hit_count he e ((mem_factors hh).mp hP).2.1 hy
  · rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card (filter_subset _ _)).trans (factors_card hh))

/-- 非零标记意味着相应余式已粗糙，所有例外因子都必须在门槛之外。 -/
theorem hit_of_sign (hj : J ∈ marks y u F) (hx : X ∈ support y e)
    (hh : H ≠ 0) (hs : sign y h F E J X ≠ 0) (hc : ¬IsCoprime (F-E*X) H) :
    X ∈ hits y e F E H := by
  obtain ⟨Y,hy,he,hr⟩ := sign_witness hs
  have he' : F-E*X=J*Y := by linear_combination -he
  rw [he'] at hc
  have hm := (marks_monic hj).1.mul hy.1
  obtain ⟨P,hp,hd⟩ := shared_factor hm hc
  obtain ⟨hpm,hpi,hpd⟩ := (mem_factors hm.ne_zero).mp hp
  have hl : y < P.natDegree := lt_of_not_ge fun h =>
    ((marks_rough hj).mul hr) P (mem_primeSet.mpr ⟨hpm,hpi,h⟩) hpd
  exact mem_filter.mpr ⟨(mem_filter.mp hx).1,P,(mem_factors hh).mpr ⟨hpm,hpi,hd⟩,hl,
    he'.symm ▸ hpd⟩

end
end OddGoldbach.Critical.Slice

end CriticalSliceHit

section CriticalSliceTrouble

/-!
# 双行不可用的坐标集合

对角素因子对直接取所有首一共同坐标。
非对角素因子对取两侧余式的异常坐标并集。
所选集合与外部标记及其次数无关。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

/-- 不可能归入有效双行的共同坐标的覆盖集合。 -/
def trouble (y e : ℕ) (F E D : Poly) :=
  if E=D then monics e else
    hits y e F E (mask F E D) ∪ hits y e F D (mask F E D)

variable {n y e v u w h₁ h₂ : ℕ} {F E D X : Poly} {q : Duo}

/-- 非对角时固定例外多项式非零。 -/
theorem mask_ne (hf : F ≠ 0) (he : E ∈ outer v F) (hd : D ∈ outer v F) (hne : E ≠ D) :
    mask F E D ≠ 0 :=
  mul_ne_zero ((outer_monic he).1.mul (outer_monic hd).1).ne_zero
    (mul_ne_zero hf (sub_ne_zero.mpr hne))

/-- 固定例外多项式的次数至多是主次数的四倍。 -/
theorem mask_degree (hf : monicAt n F) (he : E ∈ outer v F)
    (hd : D ∈ outer v F) (hv : v ≤ n) :
    (mask F E D).natDegree ≤ 4*n := by
  have hE := (outer_monic he).2
  have hD := (outer_monic hd).2
  have hF := hf.2
  unfold mask
  refine natDegree_mul_le.trans ((Nat.add_le_add natDegree_mul_le
    (natDegree_mul_le.trans (Nat.add_le_add_left (natDegree_sub_le E D) F.natDegree))).trans ?_)
  omega

/-- 非零的不可用条目必出现在覆盖集合中。 -/
theorem trouble_of_unusable (hf : F ≠ 0) (hq : q ∈ rows y v w u F)
    (hv : y < v) (hx : X ∈ support y e)
    (hg : factor y h₁ h₂ F q X ≠ 0) (hb : ¬usable y v w u e h₁ h₂ F q) :
    X ∈ trouble y e F q.E q.D := by
  unfold trouble
  split
  · exact (mem_filter.mp hx).1
  · rename_i hn
    obtain ⟨he,hd,hj,hm⟩ := mem_rows.mp hq
    have hne := mask_ne hf he hd hn
    have hc : ¬clearAt F q.E q.D X := fun ht => hb (usable_of_factor hq hv hn hx ht hg)
    by_cases hl : IsCoprime (F-q.E*X) (mask F q.E q.D)
    · exact mem_union_right _ (hit_of_sign hm hx hne (right_ne_zero_of_mul hg)
        (fun hr => hc ⟨hl,hr⟩))
    · exact mem_union_left _ (hit_of_sign hj hx hne (left_ne_zero_of_mul hg) hl)

/-- 在有效外部次数区间，每个非对角素因子对的异常坐标数均指数小。 -/
theorem trouble_count (hf : monicAt n F) (he : E ∈ outer v F) (hd : D ∈ outer v F)
    (hv : v ≤ n) (e y : ℕ) :
    (trouble y e F E D).card ≤
      (if D=E then 𝓺^e else 0) + 8*n*𝓺^(e-y) := by
  unfold trouble
  split
  · rename_i hn
    rw [ite_eq_left hn.symm,card_monics]
    exact Nat.le_add_right _ _
  · rename_i hn
    have hh := mask_ne hf.1.ne_zero he hd hn
    have ht := Nat.mul_le_mul_right (𝓺^(e-y)) (mask_degree hf he hd hv)
    refine (card_union_le _ _).trans ((Nat.add_le_add
      ((hits_count (mem_filter.mp he).2 hh e y).trans ht)
      ((hits_count (mem_filter.mp hd).2 hh e y).trans ht)).trans ?_)
    rw [← add_mul,show 4*n+4*n=8*n by omega]
    exact Nat.le_add_left _ _

end
end OddGoldbach.Critical.Slice

end CriticalSliceTrouble

section CriticalSliceReject

/-!
# 固定素因子对上的不可用行

先对共同坐标求三角不等式，再把求和次序交换到标记之前。
只有例外坐标集合中的项可能非零，并且每一项已有重数上界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

variable {n y e v u w h₁ h₂ Q : ℕ} {F E D : Poly} {q : Duo}

/-- 若行不可用，内积仅在可能有问题的坐标上求和即可。 -/
theorem reject_one (hf : F ≠ 0) (hq : q ∈ rows y v w u F) (hv : y < v) (e h₁ h₂ : ℕ) :
    (if ¬usable y v w u e h₁ h₂ F q then line y h₁ h₂ e F q else 0) ≤
      ∑ X ∈ support y e ∩ trouble y e F q.E q.D, |factor y h₁ h₂ F q X| := by
  split
  · rename_i hb
    refine (abs_sum_le_sum_abs _ _).trans_eq ?_
    symm
    refine sum_subset inter_subset_left fun X hx hn => ?_
    exact abs_eq_zero.mpr (Classical.byContradiction fun hh =>
      hn (mem_inter.mpr ⟨hx,trouble_of_unusable hf hq hv hx hh hb⟩))
  · exact sum_nonneg fun _ _ => abs_nonneg _

/-- 两枚素因子固定时，所有异常标记对都由同一个小集合控制。 -/
theorem reject_fixed (hf : monicAt n F) (he : E ∈ outer v F) (hd : D ∈ outer v F)
    (hv : y < v) (hl : v+e ≤ n) (hQ : n/(y+1) ≤ Q) (w u h₁ h₂ : ℕ) :
    (∑ J ∈ marks y w F, ∑ M ∈ marks y u F,
      if ¬usable y v w u e h₁ h₂ F ⟨D,J,E,M⟩ then line y h₁ h₂ e F ⟨D,J,E,M⟩ else 0) ≤
      (trouble y e F E D).card * ((2:ℝ)^Q)^2 := by
  have hh (J) (hj : J ∈ marks y w F) (M) (hm : M ∈ marks y u F) :=
    reject_one hf.1.ne_zero (q := ⟨D,J,E,M⟩) (mem_rows.mpr ⟨he,hd,hj,hm⟩) hv e h₁ h₂
  refine (sum_le_sum fun J hj => sum_le_sum fun M hm => hh J hj M hm).trans ?_
  let S := support y e ∩ trouble y e F E D
  change ∑ J ∈ marks y w F, ∑ M ∈ marks y u F, ∑ X ∈ S,
    |factor y h₁ h₂ F ⟨D,J,E,M⟩ X| ≤ _
  have ht := sum_le_sum (s := S) (fun X hx =>
    marked_pair hf he hd (mem_inter.mp hx).1 hl hQ w u h₁ h₂)
  rw [sum_comm,sum_const,nsmul_eq_mul] at ht
  refine le_trans ?_ (ht.trans (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_le_card inter_subset_right)) (by positivity)))
  exact le_of_eq (sum_congr rfl fun _ _ => sum_comm)

end
end OddGoldbach.Critical.Slice

end CriticalSliceReject

section CriticalSliceWaste

/-!
# 三侧消去前的全部异常费用

不同素因子时，两侧各支付一次固定多项式的大因子费用；
相同素因子时，直接按一枚外部素因子计数。
两者都能保留门槛长度对应的指数节省。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

variable {n y e v u w h₁ h₂ Q : ℕ} {F : Poly}

/-- 对角项只含一枚外部素因子。 -/
theorem outer_size (v : ℕ) (F : Poly) : (outer v F).card ≤ 𝓺^v :=
  (card_le_card ((filter_subset _ _).trans (filter_subset _ _))).trans_eq (card_monics _)

/-- 对两个外部素因子求和，保留至少 y 个自由系数的节省。 -/
theorem trouble_total (hf : monicAt n F) (hv : y < v) (hl : v+e ≤ n) (he : y ≤ e) :
    ∑ E ∈ outer v F, ∑ D ∈ outer v F, (trouble y e F E D).card ≤
      (1+8*n) * 𝓺^(2*v+e-y) := by
  have hs := outer_size v F
  have h₁ : ∑ E ∈ outer v F, ∑ D ∈ outer v F, (trouble y e F E D).card ≤
      ∑ _E ∈ outer v F, (𝓺^e + 𝓺^v*(8*n*𝓺^(e-y))) := by
    refine sum_le_sum fun E he => ?_
    refine (sum_le_sum fun D hd => trouble_count hf he hd (by omega) e y).trans ?_
    rw [sum_add_distrib,sum_ite_eq',ite_eq_left he,sum_const,smul_eq_mul]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hs) _
  rw [sum_const,smul_eq_mul] at h₁
  refine h₁.trans ((Nat.mul_le_mul_right _ hs).trans ?_)
  rw [mul_add,← pow_add,add_mul,one_mul]
  refine Nat.add_le_add (Nat.pow_le_pow_right order_pos (by omega)) ?_
  rw [show 2*v+e-y=v+v+(e-y) by omega,pow_add,pow_add]
  exact le_of_eq (by ring)

/-- 异常行的总贡献，其中 Q 是标记重数的对数上界。 -/
theorem reject_total (hf : monicAt n F) (hv : y < v) (hl : v+e ≤ n) (he : y ≤ e)
    (hQ : n/(y+1) ≤ Q) (w u h₁ h₂ : ℕ) :
    ∑ q ∈ (rows y v w u F).filter (fun q => ¬usable y v w u e h₁ h₂ F q),
      line y h₁ h₂ e F q ≤
      (1+8*(n:ℝ))*(𝓺:ℝ)^(2*v+e-y) * ((2:ℝ)^Q)^2 := by
  rw [sum_filter,sum_rows]
  refine (sum_le_sum fun E hE => sum_le_sum fun D hD =>
    reject_fixed hf hE hD hv hl hQ w u h₁ h₂).trans ?_
  simp_rw [← sum_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact_mod_cast trouble_total hf hv hl he

end
end OddGoldbach.Critical.Slice

end CriticalSliceWaste

section CriticalSliceFixed

/-!
# 固定标记次数对的内积

把不可用行的统一计数与有效行的三侧生存率上界相加。
远离对角线时，使用双行估计给出的任意次负幂。
接近对角线时，保留固定的上筛常数，留待下一步统计次数对。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

variable {n A Q K v w u d j m : ℕ} {F : Poly} {a : Poly → ℝ}
  {η τ : ℝ}

/-- 固定的参数和次数约束给出绝对误差的统一上界。 -/
theorem fixed_error (k : Scale n A Q K) (p : Position n A v w u d j m)
    (hv : n/Q < v) (hf : monicAt n F) :
    ∑ q ∈ (rows (n/Q) v w u F).filter
      (fun q => ¬usable (n/Q) v w u (d-v) (j-w) (j-u) F q),
      line (n/Q) (j-w) (j-u) (d-v) F q ≤
      (𝓺:ℝ)^(n-1+v)*(1/(n:ℝ)^10) := by
  have he := hv.le.trans p.outer.2.1
  exact (reject_total hf hv p.outer.1 he (order_bound k.qpos n) w u (j-w) (j-u)).trans
    (k.rare.pay k.npos he p.outer.2.2)

/-- 对近对角与远对角共用的内积估计。 -/
theorem fixed_pair (k : Scale n A Q K) (p : Position n A v w u d j m)
    (hv : n/Q < v) (hf : monicAt n F) (ha : ∀ J, |a J| ≤ 1)
    (hh : DuoEstimate v u w m (j-w) (j-u) (n/Q) (n/Q) η τ) (hη : 0 ≤ η) :
    |pair (n/Q) v w u (d-v) j F a| ≤
      (𝓺:ℝ)^(n-1+v)*(price (n/Q) n F * η + τ + 1/(n:ℝ)^10) := by
  have hu := hv.trans_le p.small
  have hw := hu.trans_le p.order
  have ht := retained_total p.dimensions k.cutoff hv (Nat.zero_le _ |>.trans_lt hw)
    (Nat.zero_le _ |>.trans_lt hu) (Nat.div_le_self n Q) hh hη F
  have hb := fixed_error k p hv hf
  have hd := p.sum
  rw [show m+2*v+u+w=n-1+v by omega] at ht
  refine (pair_bound _ _ _ _ _ _ F ha).trans ?_
  rw [← sum_filter_add_sum_filter_not (rows (n/Q) v w u F)
    (usable (n/Q) v w u (d-v) (j-w) (j-u) F)]
  exact (add_le_add ht hb).trans_eq (mul_add _ _ _).symm

/-- 每个有序次数对的统一误差。 -/
theorem ordered_pair (k : Scale n A Q K) (p : Position n A v w u d j m)
    (hv : n/Q < v) (hf : monicAt n F) (ha : ∀ J, |a J| ≤ 1) :
    |pair (n/Q) v w u (d-v) j F a| ≤
      (𝓺:ℝ)^(n-1+v)*price (n/Q) n F * charge n Q K w u := by
  have he := absorb_error F k.npos k.cutoff (Nat.div_le_self n Q) k.qpos k.absolute
  rw [mul_assoc]
  by_cases h : u+Nat.sqrt n ≤ w
  · have hg := p.dimensions
    have hh : DuoEstimate v u w m (j-w) (j-u) (n/Q) (n/Q) (1/(Q:ℝ)^depth K) (1/(n:ℝ)^10) := by
      intro F S X Y Z hs f
      exact k.cancel v u w m (j-w) (j-u) p.small h p.sum p.gap hg.left p.upper.1
        hg.right p.upper.2 hs f
    refine (fixed_pair k p hv hf ha hh (by positivity)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hn : ¬Near n w u := fun ht => h.not_gt ht.1
    rw [charge,ite_eq_right hn]
    linarith only [he]
  · have hh : DuoEstimate v u w m (j-w) (j-u) (n/Q) (n/Q) (triFactor 0) 0 :=
      near_estimate k.cutoff (p.near k.positive k.small k.cutoff)
    refine (fixed_pair k p hv hf ha hh (triFactor_pos _).le).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hu := p.order
    have hn : Near n w u := ⟨by omega,by omega⟩
    rw [charge,ite_eq_left hn]
    linarith only [he,show (0:ℝ) ≤ 1/n^10 by positivity]

end
end OddGoldbach.Critical.Slice

end CriticalSliceFixed

end
