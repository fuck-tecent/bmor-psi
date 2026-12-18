import Conjectures.Goldbach.FfsumOdd.CutGrowth
import Conjectures.Goldbach.FfsumOdd.SliceTail
import Conjectures.Goldbach.FfsumOdd.SliceEstimates
import Conjectures.Goldbach.FfsumOdd.HalfShift

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFUnequalTransfer in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFSignCut

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}


def rest (d : ℕ) (r : ℝ) (S : Finset Poly) := S.filter fun P => r ≤ normDeg d P

def sieveMark (d : ℕ) (r : ℝ) (b : Test Poly) : Test Poly := fun S =>
  sign (tiny d r S) * b (rest d r S)

def limited (K d : ℕ) (r : ℝ) (b : Test Poly) : Test Poly := fun S =>
  if (tiny d r S).card ≤ K then sieveMark d r b S else 0

theorem cut_good (h : Large (normDeg d) r S) (b : Test Poly) :
    sieveMark d r b S = b S := by
  have hl : tiny d r S = ∅ := eq_empty_iff_forall_notMem.mpr fun P hp =>
    (not_lt_of_ge (h _ (mem_filter.mp hp).1)) (mem_filter.mp hp).2
  have hh : rest d r S = S := filter_true_of_mem h
  simp [sieveMark,hl,hh,sign]

theorem cut_insert (hp : P ∉ S) (hs : normDeg d P < r) (b : Test Poly) :
    sieveMark d r b (insert P S) = -sieveMark d r b S := by
  have hn : P ∉ tiny d r S := fun h => hp (mem_filter.mp h).1
  have hl : tiny d r (insert P S) = insert P (tiny d r S) := by
    rw [tiny,tiny,filter_insert,ite_eq_left hs]
  have hh : rest d r (insert P S) = rest d r S := by
    rw [rest,rest,filter_insert,ite_eq_right hs.not_ge]
  rw [sieveMark,sieveMark,hl,hh,sign_insert hn,neg_mul]

theorem sieve_cut (d : ℕ) (r : ℝ) (b : Test Poly) :
    retain (normDeg d) r (signed b) = signed (sieveMark d r b) := by
  funext S
  rw [retain]
  split
  next h =>
    rw [signed,signed,unsigned,unsigned]
    exact congrArg (_ * ·) (sum_congr rfl fun T ht =>
      (cut_good (fun P hp => h P (mem_powerset.mp ht hp)) b).symm)
  next h =>
    unfold Large at h
    push Not at h
    obtain ⟨P,hp,hs⟩ := h
    rw [signed,unsigned]
    rw [← insert_erase hp, sum_powerset_insert (notMem_erase P S),← sum_add_distrib]
    symm
    refine mul_eq_zero_of_right _ (sum_eq_zero fun T ht => ?_)
    rw [cut_insert (notMem_mono (mem_powerset.mp ht) (notMem_erase P S)) hs,add_neg_cancel]

theorem sieveMark_le (hb : ∀ S, |b S| ≤ 1) (d : ℕ) (r : ℝ) (S : Finset Poly) :
    |sieveMark d r b S| ≤ 1 := by
  rw [sieveMark,abs_mul,show |sign (tiny d r S)|=1 by simp [sign,abs_pow],one_mul]
  exact hb _

theorem limited_le (hb : ∀ S, |b S| ≤ 1) (K d : ℕ) (r : ℝ) (S : Finset Poly) :
    |limited K d r b S| ≤ 1 := by
  unfold limited
  split
  · exact sieveMark_le hb d r S
  · norm_num

theorem limit_error (hb : ∀ S, |b S| ≤ 1) (K d : ℕ) (r : ℝ) :
    Growth 2 (1/(2:ℝ)^K) (sieveMark d r b - limited K d r b) := by
  intro S
  rw [Pi.sub_apply,limited]
  split
  · rw [sub_self,abs_zero];unfold colors;positivity
  next hh =>
    have he : K ≤ S.card := (le_of_not_ge hh).trans (card_le_card (filter_subset _ _))
    rw [sub_zero]
    refine (sieveMark_le hb _ _ _).trans ?_
    rw [colors,div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity),one_mul,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) he

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFSignCut

section FFOldThreshold

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}


theorem old_range (hq : 400 ≤ Q) (hn : Q ≤ n) (hd : n-1 ≤ d) :
    0 < oldCut Q n d ∧ oldCut Q n d ≤ 4/(Q:ℝ) := by
  have hq' : 0 < Q := by omega
  have hd' : 0 < d := by omega
  have h₁ : (↑(n/Q):ℝ)*Q ≤ n := by exact_mod_cast Nat.div_mul_le_self n Q
  have h₂ : (Q:ℝ) ≤ n := by exact_mod_cast hn
  have h₃ : (n:ℝ) ≤ 2*d := by exact_mod_cast (show n ≤ 2*d by omega)
  unfold oldCut
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [h₁,h₂,h₃]

theorem tiny_mass (hr : 0 ≤ r) (ht : r ≤ 4/(Q:ℝ))
    (hq : 400 ≤ Q) (hc : (tiny j r S).card ≤ Q/100) :
    mass (normDeg j) (tiny j r S) ≤ 4/100 := by
  have h₁ : ((tiny j r S).card:ℝ)*100 ≤ Q := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mp hc
  have h₂ : ((tiny j r S).card:ℝ) ≤ Q/100 := by linarith only [h₁]
  refine (sum_le_sum (s := tiny j r S) (f := normDeg j) (g := fun _ => r)
    (fun P hp => (mem_filter.mp hp).2.le)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul h₂ ht hr (by positivity)).trans_eq (by field_simp)

theorem tiny_decomp (d : ℕ) (r : ℝ) (S : Finset Poly) :
    mass (normDeg d) S =
    mass (normDeg d) (tiny d r S) + mass (normDeg d) (rest d r S) := by
  have he := sum_filter_add_sum_filter_not S (fun P => normDeg d P < r) (normDeg d)
  simpa only [not_lt,tiny,rest,mass] using he.symm

theorem limited_mass (hr : 0 < r) (ht : r ≤ 4/(Q:ℝ)) (hq : 400 ≤ Q)
    (hs : ∀ T, b T ≠ 0 → mass (normDeg j) T ≤ 45/100)
    (hb : limited (Q/100) j r b S ≠ 0) : mass (normDeg j) S ≤ 49/100 := by
  rw [limited] at hb
  split at hb
  next hc =>
    have hv : b (rest j r S) ≠ 0 := right_ne_zero_of_mul hb
    rw [tiny_decomp j r S]
    exact (add_le_add (tiny_mass hr.le ht hq hc) (hs _ hv)).trans (by norm_num)
  · contradiction

theorem limit_band (hh : Goal n d j) (hq : 400 ≤ Q) (hn : Q ≤ n)
    (hs : ∀ T, b T ≠ 0 → mass (normDeg j) T ≤ 45/100) :
    EraseBand j (oldCut Q n d) (limited (Q/100) j (oldCut Q n j) b) := by
  intro S ht
  obtain ⟨l,h⟩ := adj hh
  obtain ⟨hd,_,hj,_,_⟩ := h.range
  obtain ⟨hr,h₁⟩ := old_range hq hn hj
  have hm := limited_mass hr h₁ hq hs ht
  have hn₀ : 0 ≤ mass (normDeg j) S :=
    sum_nonneg fun _ _ => by unfold normDeg;positivity
  have h₂ := (old_range hq hn hd).2
  have h₃ : 4/(Q:ℝ) ≤ 1/100 := by
    rw [div_le_iff₀ (by positivity)]
    have hp : (400:ℝ) ≤ Q := by exact_mod_cast hq
    linarith
  have hg : margin ≤ 1/100 := by norm_num [margin,Grid.q,Grid.D]
  constructor <;> linarith only [hm,hn₀,h₂,h₃,hg]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFOldThreshold

section FFClipError

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}


theorem signed_minus (a b : Test Poly) : signed (a-b) = signed a - signed b := by
  funext X
  simp only [signed,unsigned,Pi.sub_apply,sum_sub_distrib,mul_sub]

theorem deleted_minus (w : Poly → ℝ) (r : ℝ) (a b : Test Poly) :
    deleted w r (a-b) = deleted w r a - deleted w r b := by
  funext X
  unfold deleted
  rw [Pi.sub_apply,Pi.sub_apply]
  split <;> simp

theorem deleted_scale (w : Poly → ℝ) (r Z₀ : ℝ) (a : Test Poly) :
    deleted w r (Z₀ • a) = Z₀ • deleted w r a := by
  funext X
  simp [deleted,mul_ite]

theorem signed_scale (Z₀ : ℝ) (a : Test Poly) : signed (Z₀ • a) = Z₀ • signed a := by
  funext X
  simp only [signed,unsigned,Pi.smul_apply,smul_eq_mul,← mul_sum]
  rw [mul_left_comm]

theorem clipped_identity (Γ : Pairing Poly Poly) (w : Poly → ℝ) (r : ℝ)
    (hz : 0 < Z₀) (G b : Test Poly) :
    Γ (deleted w r (clip Z₀ G)) (signed (clip Z₀ b)) =
      Z₀^2 * Γ (deleted w r (shrink Z₀ G)) (signed (shrink Z₀ b)) := by
  rw [clip_scale hz,clip_scale hz,deleted_scale,signed_scale,map_smul Γ,LinearMap.smul_apply,
    map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,sq]

theorem clipped_error (hh : Dominates Γ)
    (hp : Γ (colors 256) (colors 256) ≤ M) (hg : Growth 16 16 G) (hb : Growth 8 1 b)
    (hz : 0 < Z₀) (d : ℕ) (r : ℝ) :
    |Γ (deleted (normDeg d) r G) (signed b) -
      Γ (deleted (normDeg d) r (clip Z₀ G)) (signed (clip Z₀ b))| ≤
        (272 / Z₀) * M := by
  have h₁ := moment_bound hh hp (deleted_growth (clip_error hg hz) d r)
    ((hb.signed (by decide) zero_le_one).enlarge zero_le_one (by decide) le_rfl)
      (by positivity) zero_le_one
  have h₂ := moment_bound hh hp
    ((deleted_growth (clip_growth hg Z₀) d r).enlarge (by norm_num) (by decide) le_rfl)
    (((clip_error hb hz).signed (by decide) (by positivity)).enlarge
      (by positivity) (by decide) le_rfl) (by norm_num) (by positivity)
  rw [deleted_minus,map_sub,LinearMap.sub_apply] at h₁
  rw [signed_minus,map_sub] at h₂
  refine ((abs_sub_le _ _ _).trans (add_le_add h₁ h₂)).trans_eq ?_
  ring

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFClipError

section FFPrimeLayer

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}


theorem prime_sub (hv : y < v) (F : Poly) :
    (primes v).filter (fun E => IsCoprime E F) ⊆ validSet y v F := by
  intro E he
  obtain ⟨he,hc⟩ := mem_filter.mp he
  obtain ⟨hm,hi,hd⟩ := mem_primes.mp he
  exact mem_valid.mpr ⟨⟨hm,hd⟩,prime_rough he hv,hi.squarefree,hc⟩

theorem prime_cell (hv : y < v) (hr : v/(d:ℝ) < r)
    (u e h : ℕ) (F : Poly) (W b₀ : Poly → ℝ) :
    cell y v u e h F (sep F (primeCut d r) W) (sep F b₀ μ) =
      Critical.duoSlice y v u e h F W b₀ := by
  rw [cell_sum,Critical.duoSlice]
  have hz (E) (he : E ∈ validSet y v F) (hn : E ∉ (primes v).filter (fun E => IsCoprime E F)) :
      primeCut d r E = 0 := by
    obtain ⟨⟨hm,hd⟩,_,_,hc⟩ := mem_valid.mp he
    exact ite_eq_right fun h => hn (mem_filter.mpr ⟨mem_primes.mpr ⟨hm,h.1,hd⟩,hc⟩)
  rw [← sum_subset (prime_sub hv F) (fun E he hn => by rw [hz E he hn];simp)]
  refine sum_congr rfl fun E he => sum_congr rfl fun J _ => ?_
  obtain ⟨_,hi,hd⟩ := mem_primes.mp (mem_filter.mp he).1
  have ht : normDeg d E < r := by rw [normDeg,hd];exact hr
  rw [primeCut,ite_eq_left ⟨hi,ht⟩,one_mul,strand_double]
  simp only [mul_sum,mul_ite,mul_zero]
  refine sum_congr rfl fun X _ => sum_congr rfl fun Y _ => ?_
  rw [mul_left_comm (b₀ J)]

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFPrimeLayer

section CriticalSliceBand

/-!
# 窄带内的标记次数对数目

任意一个标记次数固定后，不可直接使用消去的另一标记
位于同一长度约两倍根号的整数区间内。故先按另一标记求和，
可以用外部参数指定的负幂吸收固定的上筛常数。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

/-- 同一段上的标记次数必须满足下界、上界和直径要求。 -/
structure Band (n A v : ℕ) (U : Finset ℕ) : Prop where
  place : ∀ u ∈ U, v ≤ u ∧ v+2*u+n/A ≤ n-1
  width : ∀ u ∈ U, ∀ w ∈ U, w ≤ u+n/(100*𝓹*A)

variable {n A v Q K w u : ℕ} {U : Finset ℕ}

/-- 每个次数的额外费用非负。 -/
theorem charge_nonneg (n Q K w u : ℕ) : 0 ≤ charge n Q K w u := add_nonneg (by positivity) (by split; exact (triFactor_pos _).le; exact le_rfl)

/-- 调换标记不会改变额外费用。 -/
theorem charge_swap (n Q K w u : ℕ) :
    charge n Q K w u = charge n Q K u w := by
  have h : Near n w u ↔ Near n u w := and_comm
  simp only [charge,h]

/-- 一段的次数至多有 n 种。 -/
theorem Band.card (h : Band n A v U) (hn : 1 ≤ n) : U.card ≤ n := by
  rw [← card_range n]
  refine card_le_card fun k hk => mem_range.mpr ?_
  have hh : v+2*k ≤ n-1 := (Nat.le_add_right _ _).trans (h.place k hk).2
  exact lt_of_le_of_lt (show k ≤ v+2*k by omega) (hh.trans_lt (by omega))

/-- 固定一个次数后的近对角对数目。 -/
theorem near_count (n w : ℕ) (U : Finset ℕ) :
    (U.filter (Near n w)).card ≤ 2*Nat.sqrt n := by
  have hs : U.filter (Near n w) ⊆ Ico (w-Nat.sqrt n) (w+Nat.sqrt n) := by
    intro u hu
    obtain ⟨hw,hu⟩ := (mem_filter.mp hu).2
    exact mem_Ico.mpr ⟨by omega,hu⟩
  refine (card_le_card hs).trans ?_
  rw [Nat.card_Ico]
  omega

/-- 固定较外层的标记次数，支付同伴次数的全部误差。 -/
theorem charge_row (k : Scale n A Q K) (h : Band n A v U) (w : ℕ) :
    ∑ u ∈ U, charge n Q K w u ≤ 4*(n:ℝ)*(1/(Q:ℝ)^depth K) := by
  have hc : (U.card:ℝ) ≤ n := by exact_mod_cast h.card k.npos
  have hr : ((U.filter (Near n w)).card:ℝ) ≤ 2*Nat.sqrt n :=
    by exact_mod_cast near_count n w U
  unfold charge
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  have hl := mul_le_mul_of_nonneg_right hc
    (by positivity : (0:ℝ) ≤ 3*(1/(Q:ℝ)^depth K))
  have hh := (mul_le_mul_of_nonneg_right hr (triFactor_pos _).le).trans k.close
  exact (add_le_add hl hh).trans_eq (by ring)

/-- 两个次数的额外费用总和。 -/
theorem charge_whole (k : Scale n A Q K) (h : Band n A v U) :
    ∑ w ∈ U, ∑ u ∈ U, charge n Q K w u ≤ 4*(n:ℝ)^2*(1/(Q:ℝ)^depth K) := by
  refine (sum_le_sum fun w _ => charge_row k h w).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have hc : (U.card:ℝ) ≤ n := by exact_mod_cast h.card k.npos
  exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

end
end OddGoldbach.Critical.Slice

end CriticalSliceBand

section CriticalSliceSquare

/-!
# 共同余因子上的柯西不等式

将系数 f(X) 从全部标记中提取出来。平方后只需要控制
每两个标记次数对应的内积，允许对每个内积单独取绝对值。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

variable {y v w u e h j : ℕ} {F E J : Poly} {a f : Poly → ℝ}

/-- 外部因子本身已经粗糙，因此只须筛掉两个余因子上的小素因子。 -/
theorem fixed_slice (hv : y < v) (he : E ∈ outer v F) (hj : J ∈ marks y u F)
    (e h : ℕ) (f a : Poly → ℝ) :
    (∑ X ∈ monics e, ∑ Y ∈ monics h,
      if E*X+J*Y=F ∧ rough y (E*X) ∧ rough y (J*Y) then
        f X * (a J * μ Y) else 0) =
    ∑ X ∈ support y e, f X * (a J * sign y h F E J X) := by
  have hr := Pick.prime_rough (mem_filter.mp he).1 hv
  have ht := marks_rough hj
  rw [support,sum_filter]
  refine sum_congr rfl fun X _ => ?_
  by_cases hx : rough y X
  · rw [ite_eq_left hx,sign,mul_sum,mul_sum]
    refine sum_congr rfl fun Y _ => ?_
    simp [rough_mul,hr,ht,hx,mul_ite]
  · rw [ite_eq_right hx]
    exact sum_eq_zero fun Y _ => ite_eq_right fun h => hx (rough_mul.mp h.2.1).2

/-- 单个切片等于共同坐标上两个函数的内积。 -/
theorem slice_eq (hv : y < v) (u e h : ℕ) (F : Poly) (f a : Poly → ℝ) :
    duoSlice y v u e h F f a =
      ∑ X ∈ support y e, f X * strand y v u h F a X := by
  have ht : duoSlice y v u e h F f a =
      ∑ E ∈ outer v F, ∑ J ∈ marks y u F,
        ∑ X ∈ support y e, f X * (a J * sign y h F E J X) :=
    sum_congr rfl fun _ he => sum_congr rfl fun _ hj => fixed_slice hv he hj e h f a
  rw [ht]
  simp_rw [strand,mul_sum]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

/-- 所有切片共用的第一个坐标消去后，仅留下次数对的内积。 -/
theorem square_bound (hv : y < v) (j e : ℕ) (F : Poly) (U : Finset ℕ)
    (hf : ∀ X, |f X| ≤ 1) (a : Poly → ℝ) :
    |∑ u ∈ U, duoSlice y v u e (j-u) F f a|^2 ≤
      (support y e).card * ∑ w ∈ U, ∑ u ∈ U, |pair y v w u e j F a| := by
  let H (X : Poly) := ∑ u ∈ U, strand y v u (j-u) F a X
  have he : ∑ u ∈ U, duoSlice y v u e (j-u) F f a =
      ∑ X ∈ support y e, f X * H X := by
    simp_rw [slice_eq hv]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  have hs : ∑ X ∈ support y e, (f X)^2 ≤ (support y e).card := by
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun X _ => ?_).trans_eq (by simp)
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (hf X)
  have hh : ∑ X ∈ support y e, (H X)^2 =
      ∑ w ∈ U, ∑ u ∈ U, pair y v w u e j F a := by
    simp_rw [H,sq,sum_mul,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,sq_abs]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_mul hs ?_ (sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))
  rw [hh]
  exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => le_abs_self _

end
end OddGoldbach.Critical.Slice

end CriticalSliceSquare

section CriticalSliceNumeric

/-!
# 平方估计的常数与尺度

两个标记次数的求和至多消耗 n²。七次门槛负幂再乘以
第一端粗糙计数的一次门槛负幂，足以留下 n 的六次负幂。
相邻端点交换至多另付一个域阶因子。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

variable {n A Q K v e : ℕ}

/-- 把八次门槛损失转为十次外层参数预算。 -/
theorem numeric_budget (k : Scale n A Q K) :
    (4*(𝓺:ℝ)*(4004*Real.exp 9))*(n:ℝ)^8 / ((Q:ℝ)^10*((n/Q:ℕ):ℝ)^8) ≤ 1 := by
  have hy : (0:ℝ) < (n/Q:ℕ) := by exact_mod_cast k.cutoff
  have hq : (0:ℝ) < Q := by exact_mod_cast k.qpos
  have hh : (n:ℝ) ≤ 2*Q*(n/Q:ℕ) := by exact_mod_cast coarse_bound k.qpos k.cutoff
  rw [div_le_iff₀ (by positivity),one_mul]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg n) hh 8)
    (by positivity : (0:ℝ) ≤ 4*(𝓺:ℝ)*(4004*Real.exp 9))).trans ?_
  rw [mul_pow,mul_pow,← mul_assoc,← mul_assoc]
  rw [show (Q:ℝ)^10 = (Q:ℝ)^2*Q^8 by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right k.price
    (pow_nonneg hq.le _)) (pow_nonneg hy.le _)

/-- 消去与筛估计的全部归一化误差，在去掉域阶的主幂以后。 -/
theorem numeric_price (k : Scale n A Q K) (F : Poly) :
    ((𝓺:ℝ)/((n/Q:ℕ):ℝ))*price (n/Q) n F * (4*(n:ℝ)^2*(1/(Q:ℝ)^depth K)) ≤
      (singular n F / (n:ℝ)^3 / (Q:ℝ)^K)^2 := by
  have hn : (0:ℝ) < n := by exact_mod_cast k.npos
  have hy : (0:ℝ) < (n/Q:ℕ) := by exact_mod_cast k.cutoff
  have hq : (0:ℝ) < Q := by exact_mod_cast k.qpos
  refine le_trans ?_ (mul_le_of_le_one_right (sq_nonneg _) (numeric_budget k))
  unfold price depth
  rw [pow_add,Nat.mul_comm 2 K,pow_mul]
  exact le_of_eq (by field_simp)

/-- 首端次数的误差至多为一个域阶因子。 -/
theorem numeric_count (k : Scale n A Q K) (F : Poly) (hl : v+e ≤ n) :
    (𝓺:ℝ)^e/((n/Q:ℕ):ℝ) * ((𝓺:ℝ)^(n-1+v)*price (n/Q) n F *
      (4*(n:ℝ)^2*(1/(Q:ℝ)^depth K))) ≤
      ((𝓺:ℝ)^(n-1)*singular n F / (n:ℝ)^3 / (Q:ℝ)^K)^2 := by
  have hn := k.npos
  have hp : (𝓺:ℝ)^e * (𝓺:ℝ)^(n-1+v) ≤ ((𝓺:ℝ)^(n-1))^2*(𝓺:ℝ) := by
    rw [← pow_add,← pow_mul,← pow_succ]
    exact pow_le_pow_right₀ order_gt_one_real.le (by omega)
  have hx := price_nonneg (n/Q) n F
  have hc := mul_le_mul_of_nonneg_right hp
    (show (0:ℝ) ≤ 1/(n/Q:ℕ)*price (n/Q) n F*(4*(n:ℝ)^2*(1/(Q:ℝ)^depth K))
      by positivity)
  have hh := mul_le_mul_of_nonneg_left (numeric_price k F)
    (sq_nonneg ((𝓺:ℝ)^(n-1)))
  refine le_trans ?_ (hc.trans (le_trans ?_ (hh.trans_eq ?_)))
  · exact le_of_eq (by ring)
  · exact le_of_eq (by ring)
  · ring

end
end OddGoldbach.Critical.Slice

end CriticalSliceNumeric

section CriticalSliceTotal

/-!
# 共同余因子平方和的收束

先交换标记次序，使得较长标记位于第一行。
对所有内积分别估计并合计次数，最后用第一次柯西不等式并开平方。
未规定第一端系数的符号，只用其模长上界。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical.Slice

noncomputable section

variable {n A Q K v w u d j : ℕ} {F : Poly} {a f : Poly → ℝ} {U : Finset ℕ}

/-- 窄带内每一对标记次数允许调换顺序。 -/
theorem band_pair (k : Scale n A Q K) (h : Band n A v U)
    (hv : n/Q < v) (hf : monicAt n F) (ha : ∀ J, |a J| ≤ 1) (hj : Adjacent n d j)
    (hw : w ∈ U) (hu : u ∈ U) :
    |pair (n/Q) v w u (d-v) j F a| ≤
      (𝓺:ℝ)^(n-1+v)*price (n/Q) n F * charge n Q K w u := by
  rcases Nat.le_total u w with hl|hl
  · exact ordered_pair k (position hj (h.place u hu).1 hl (h.place w hw).2
      (h.width u hu w hw)) hv hf ha
  · rw [pair_swap,charge_swap]
    exact ordered_pair k (position hj (h.place w hw).1 hl (h.place u hu).2
      (h.width w hw u hu)) hv hf ha

/-- 有序标记次数对的绝对内积总和。 -/
theorem band_total (k : Scale n A Q K) (h : Band n A v U)
    (hv : n/Q < v) (hf : monicAt n F) (ha : ∀ J, |a J| ≤ 1) (hj : Adjacent n d j) :
    ∑ w ∈ U, ∑ u ∈ U, |pair (n/Q) v w u (d-v) j F a| ≤
      (𝓺:ℝ)^(n-1+v)*price (n/Q) n F * (4*(n:ℝ)^2*(1/(Q:ℝ)^depth K)) := by
  refine (sum_le_sum fun w hw => sum_le_sum fun u hu => band_pair k h hv hf ha hj hw hu).trans ?_
  simp_rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (charge_whole k h)
    (mul_nonneg (by positivity) (price_nonneg _ _ _))

/-- 第一次柯西不等式和次数对的估计共同给出所需负幂节省。 -/
theorem band_bound (k : Scale n A Q K) (h : Band n A v U)
    (hv : n/Q < v) (hf : monicAt n F) (ha : ∀ J, |a J| ≤ 1) (hj : Adjacent n d j)
    (hx : ∀ X, |f X| ≤ 1) :
    |∑ u ∈ U, duoSlice (n/Q) v u (d-v) (j-u) F f a| ≤
      (𝓺:ℝ)^(n-1)*singular n F / (n:ℝ)^3 / (Q:ℝ)^K := by
  have hp := singular_pos n F
  by_cases hn : U.Nonempty
  · obtain ⟨u,hu⟩ := hn
    have g := position hj (h.place u hu).1 le_rfl (h.place u hu).2 (h.width u hu u hu)
    have he : 0 < d-v := (Nat.zero_le _ |>.trans_lt hv).trans_le g.outer.2.1
    apply le_of_sq_le_sq _ (by positivity)
    exact (square_bound hv j (d-v) F U hx a).trans
      ((mul_le_mul (support_size k.cutoff he) (band_total k h hv hf ha hj)
        (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).trans
          (numeric_count k F g.outer.1))
  rw [not_nonempty_iff_eq_empty.mp hn,sum_empty,abs_zero]
  positivity

end
end OddGoldbach.Critical.Slice

end CriticalSliceTotal

section CriticalSliceUniform

/-!
# 第一端共同系数下的有符号切片估计

在每段允许的标记次数上同时使用统一参数。
只要求段的直径足够小，段内的次数可以不连续，
两个端点的长短次序也可任意。
-/

open Polynomial Finset
open scoped Classical

namespace OddGoldbach.Critical

noncomputable section

open Filter

/-- 共同余因子权与第二端标记权均只要求绝对值不超过一。 -/
theorem slice_uniform (A K : ℕ) (ha : 0 < A) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F →
      ∀ d j : ℕ, ((d=n ∧ j=n-1) ∨ (d=n-1 ∧ j=n)) →
      ∀ v : ℕ, n/Q < v → ∀ U : Finset ℕ,
      (∀ u ∈ U, v ≤ u ∧ v+2*u+n/A ≤ n-1) →
      (∀ u ∈ U, ∀ w ∈ U, w ≤ u+n/(100*𝓹*A)) →
      ∀ f a : Poly → ℝ, (∀ X, |f X| ≤ 1) → (∀ J, |a J| ≤ 1) →
      |∑ u ∈ U, duoSlice (n/Q) v u (d-v) (j-u) F f a| ≤
        (𝓺:ℝ)^(n-1)*singular n F / (n:ℝ)^3 / (Q:ℝ)^K := by
  filter_upwards [Slice.exists_scale A K ha] with Q hQ
  filter_upwards [hQ] with n k F hf d j hj v hv U hu hw f a hx ha
  exact Slice.band_bound k ⟨hu,hw⟩ hv hf ha hj hx

end
end OddGoldbach.Critical

end CriticalSliceUniform

section FFBandCover

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}


def pieces := 100*𝓹*widthConst

theorem pieces_pos : 0 < pieces := Nat.mul_pos (by have := char_pos; positivity) width_pos

def part (n u : ℕ) := u/(n/pieces+1)

theorem part_range (hu : u ≤ n) : part n u ∈ range pieces :=
  mem_range.mpr ((Nat.div_lt_iff_lt_mul (Nat.succ_pos _)).mpr
    (hu.trans_lt (Nat.lt_mul_div_succ _ pieces_pos)))

theorem part_diam (hp : part n u = part n w) : w ≤ u+n/pieces := by
  let k := n/pieces+1
  have h₀ := Nat.mod_add_div u k
  have h₁ := Nat.mod_add_div w k
  have h₂ := Nat.mod_lt w (show 0 < k from Nat.succ_pos _)
  rw [show u/k=w/k from hp] at h₀
  omega

def SliceAt (Q n K : ℕ) (F : Poly) : Prop :=
  ∀ d j, Goal n d j → ∀ v : ℕ, n/Q < v → ∀ U : Finset ℕ,
    (∀ u ∈ U, v ≤ u ∧ v+2*u+n/widthConst ≤ n-1) →
    (∀ u ∈ U, ∀ w ∈ U, w ≤ u+n/pieces) →
    ∀ W b₀ : Poly → ℝ, Unit W → Unit b₀ →
      |∑ u ∈ U, Critical.duoSlice (n/Q) v u (d-v) (j-u) F W b₀| ≤
        base n F/(n:ℝ)^3/(Q:ℝ)^K

theorem slices (K : ℕ) : ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ F : Poly, monicAt n F → SliceAt Q n K F :=
  Critical.slice_uniform widthConst K width_pos

theorem slice_all (hh : Goal n d j) (hv : n/Q < v)
    (hf : SliceAt Q n K F) (hw : Unit W) (hb : Unit b₀)
    {U : Finset ℕ} (hu : ∀ u ∈ U, v ≤ u ∧ v+2*u+n/widthConst ≤ n-1) :
    |∑ u ∈ U, Critical.duoSlice (n/Q) v u (d-v) (j-u) F W b₀| ≤
      pieces * (base n F/(n:ℝ)^3/(Q:ℝ)^K) := by
  have ht (u) (hm : u ∈ U) : part n u ∈ range pieces :=
    part_range (by have := hu u hm; have hh₀ := Nat.zero_le (n/widthConst); omega)
  rw [← sum_fiberwise_of_maps_to ht]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hz (i) (_ : i ∈ range pieces) :=
    hf d j hh v hv (U.filter fun u => part n u=i)
      (fun u h => hu u (mem_filter.mp h).1)
      (fun _ h _ h' => part_diam ((mem_filter.mp h).2.trans (mem_filter.mp h').2.symm))
      W b₀ hw hb
  exact (sum_le_sum hz).trans_eq (by rw [sum_const,nsmul_eq_mul,card_range])

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFBandCover

end

section

/-!
Adapted for arbitrary finite fields of odd order from
Conjectures.Goldbach.FfsumMass.FFUnequalTransfer in CGandGameEngineLearner/goldbach-proofs,
commit 275fa8c, under the Apache License, Version 2.0.
The analytic argument follows Sihan Chen,
Critical polynomials and factorization patterns,
https://hexagonmath.org/2612.01695v1, CC BY 4.0.
-/

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]


section FFDoubleCover

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}


def eraseRow (Q n d j : ℕ) (F : Poly) (r : ℝ) (G b : Test Poly) (v u : ℕ) :=
  layer Q n d j F (pluck F d r G) (twist F b) v u

theorem Control.first_cost (p : Control Q n K) (hh : Goal n d j) (hf : monicAt n F)
    (hv : v ≤ d) (hu : u ≤ j) (hvu : u ≤ v) (hs : EraseBand j r b)
    (hg : ∀ S, |G S| ≤ 1) (hb : ∀ S, |b S| ≤ 1) :
    |eraseRow Q n d j F r G b v u| ≤ fee Q n K v u := by
  unfold eraseRow
  by_cases hz : layer Q n d j F (pluck F d r G) (twist F b) v u = 0
  · rw [hz,abs_zero];exact fee_nonneg ..
  obtain ⟨E,he,J,hj,h₁,h₂,h₃⟩ := hit_degree hz
  have ht := (hs _ h₃).1
  rw [mass_sample _ (mem_filter.mp hj).1] at ht
  rw [pluck_cell]
  exact p.cover hh hf hv hu (lt_of_le_of_lt (Nat.zero_le _) h₁) hvu he hj
    (by linarith only [ht,h₂]) (cut_unit d r) (share_bound d r hg _) (coeff_unit hb)

theorem Control.double_fit (p : Control Q n K) (hh : Goal n d j)
    (hv : v ≤ d) (hu : u ≤ j) (hs : EraseBand j r b)
    (hz : eraseRow Q n d j F r G b v u ≠ 0) :
    v+2*u+n/widthConst ≤ n-1 := by
  obtain ⟨_,_,J,hj,_,ht,hh'⟩ := hit_degree hz
  have h₀ := (hs _ hh').2
  rw [mass_sample _ (mem_filter.mp hj).1] at h₀
  exact p.three hh hv hu ht.le h₀

theorem erase_double (hv : n/Q < v) (ht : v/(d:ℝ) < r)
    (j : ℕ) (F : Poly) (G b : Test Poly) (u : ℕ) :
    eraseRow Q n d j F r G b v u =
    unitWeight n F * Critical.duoSlice (n/Q) v u (d-v) (j-u) F
      (share d r G v) (coeff b) := by
  rw [eraseRow,pluck_cell,layer,prime_cell hv ht]

theorem double_price (hn : 1 ≤ n) (F : Poly) (Q K : ℕ) :
    unitWeight n F * (pieces * (base n F/(n:ℝ)^3/(Q:ℝ)^K)) ≤
      (pieces:ℝ)/n/(Q:ℝ)^K := by
  have hp := base_pos n F
  refine (mul_le_mul_of_nonneg_right (weight_le n F) (by positivity)).trans_eq ?_
  rw [← mul_div_assoc,← mul_div_assoc]
  apply congrArg (· / (Q:ℝ)^K)
  field_simp

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFDoubleCover

section FFEraseSheet

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}


theorem Control.double_sum (p : Control Q n K) (hh : Goal n d j) (hf : SliceAt Q n K F)
    (hv : v ≤ d) (hs : EraseBand j r b) (hg : ∀ S, |G S| ≤ 1) (hb : ∀ S, |b S| ≤ 1) :
    |∑ u ∈ (range (j+1)).filter (fun u => v ≤ u), eraseRow Q n d j F r G b v u| ≤
      (pieces:ℝ)/n/(Q:ℝ)^K := by
  let z := eraseRow Q n d j F r G b v
  let T := (range (j+1)).filter fun u => v ≤ u
  let U := T.filter fun u => z u ≠ 0
  have hx : ∑ u ∈ T, z u = ∑ u ∈ U, z u :=
    (sum_subset (filter_subset _ _) (fun u hu hn => by
      by_contra he; exact hn (mem_filter.mpr ⟨hu,he⟩))).symm
  change |∑ u ∈ T, z u| ≤ _
  rw [hx]
  by_cases he : U.Nonempty
  · obtain ⟨i,hi⟩ := he
    obtain ⟨_,_,_,_,hv',hr,_⟩ := hit_degree (mem_filter.mp hi).2
    have hu (u) (ht : u ∈ U) : v ≤ u ∧ v+2*u+n/widthConst ≤ n-1 := by
      obtain ⟨hu,hz⟩ := mem_filter.mp ht
      obtain ⟨hu',hv₀⟩ := mem_filter.mp hu
      exact ⟨hv₀,p.double_fit hh hv (Nat.le_of_lt_succ (mem_range.mp hu')) hs hz⟩
    have hq := slice_all hh hv' hf (share_bound d r hg v) (coeff_unit hb) hu
    unfold z
    simp_rw [erase_double hv' hr,← mul_sum]
    exact (weighted hq n F).trans (double_price (by have := p.nPos;omega) F Q K)
  · rw [not_nonempty_iff_eq_empty.mp he,sum_empty,abs_zero]; positivity

theorem Control.erase_row (p : Control Q n K) (hh : Goal n d j) (ht : monicAt n F)
    (hf : SliceAt Q n K F) (hv : v ≤ d) (hs : EraseBand j r b)
    (hg : ∀ S, |G S| ≤ 1) (hb : ∀ S, |b S| ≤ 1) :
    |∑ u ∈ range (j+1), eraseRow Q n d j F r G b v u| ≤
      (pieces:ℝ)/n/(Q:ℝ)^K + ∑ u ∈ range (j+1), fee Q n K v u := by
  rw [← sum_filter_add_sum_filter_not (range (j+1)) (fun u => v ≤ u)]
  refine (abs_add_le _ _).trans (add_le_add (p.double_sum hh hf hv hs hg hb) ?_)
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun u _ _ => fee_nonneg Q n K v u)))
  intro u hu
  obtain ⟨hr,hu'⟩ := mem_filter.mp hu
  exact p.first_cost hh ht hv (Nat.le_of_lt_succ (mem_range.mp hr))
    (le_of_not_ge hu') hs hg hb

def charge : ℝ := 2*pieces+49

theorem Control.erase_sheet (p : Control Q n K) (hh : Goal n d j) (ht : monicAt n F)
    (hf : SliceAt Q n K F) (hs : EraseBand j r b)
    (hg : ∀ S, |G S| ≤ 1) (hb : ∀ S, |b S| ≤ 1) :
    |unitWeight n F * sheet (n/Q) d j F (pluck F d r G) (twist F b)| ≤
      charge/(Q:ℝ)^K := by
  rw [layer_total]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun v hv =>
    p.erase_row hh ht hf (Nat.le_of_lt_succ (mem_range.mp hv)) hs hg hb).trans ?_)
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  obtain ⟨l,h⟩ := adj hh
  have hn := p.nPos
  have hd := h.range.2.1
  have he : ((d.succ:ℕ):ℝ) ≤ 2*n := by exact_mod_cast (show d.succ ≤ 2*n by omega)
  refine (add_le_add (mul_le_mul_of_nonneg_right he (by positivity)) (p.charges d j hh)).trans_eq ?_
  unfold charge
  have hq := p.q
  field_simp

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEraseSheet

section FFEraseUnit

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}


theorem act_sample (o : Bool) (Q n : ℕ) (F : Poly) (a b : Test Poly) :
    actAt o Q n F a b = sampleValue (n/Q) n (leftDegree o n) (rightDegree o n) F a b := by
  cases o
  · exact (sample_short _ _ _ _ _).symm
  · exact (sample_long _ _ _ _ _).symm

def UnitErase (o : Bool) (Q n K : ℕ) (F : Poly) : Prop :=
  ∀ (r : ℝ) (G b : Test Poly), ByDegree G → EraseBand (rightDegree o n) r b →
    (∀ S, |G S| ≤ 1) → (∀ S, |b S| ≤ 1) →
    |actAt o Q n F (deleted (leftMass o n) r G) (signed b)| ≤
      (charge+1)/(Q:ℝ)^K

theorem unit_erase (hrw : RowExtension) (K : ℕ) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly,
      monicAt n F → ∀ o, UnitErase o Q n K F := by
  filter_upwards [control hrw K,slices K,eventually_ge_atTop 1] with Q h₀ h₁ hq
  filter_upwards [h₀,h₁,discard_small hq 1 1 (by positivity : (0:ℝ) < 1/(Q:ℝ)^K)]
    with n p hp hd F hf o r G b hG hs hg hb
  rw [act_sample,leftMass]
  have hh := goal_of o n
  obtain ⟨l,h⟩ := adj hh
  have he := (sample_error h hf (pluck_lift hG _ _ _ r) (twist_lift _ _ _ b)
    (pluck_bounded hg _ _ _ _) (twist_bounded hb _ _ _) zero_le_one zero_le_one
    (factor_capacity hq h.range.2.1) (factor_capacity hq h.range.2.2.2.1)).trans hd
  exact (add_error (p.erase_sheet hh hf (hp F hf) hs hg hb) he).trans_eq (by ring)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEraseUnit

section FFEraseActual

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}


theorem unit_clipped (hu : UnitErase o Q n (2*(K+1)+1) F) (hq : 1 ≤ Q)
    (hs : EraseBand (rightDegree o n) r b) (hG : ByDegree G) :
    |actAt o Q n F (deleted (leftMass o n) r (clip ((Q:ℝ)^(K+1)) G))
      (signed (clip ((Q:ℝ)^(K+1)) b))| ≤ (charge+1)/(Q:ℝ) := by
  have hz : 0 < (Q:ℝ)^(K+1) := by positivity
  have hx := hu r _ _ (shrink_degree hG _) (shrink_band hs _)
    (shrink_le hz G) (shrink_le hz b)
  rw [clipped_identity _ _ _ hz,abs_mul,abs_of_pos (pow_pos hz 2)]
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq ?_
  rw [pow_succ _ (2*(K+1)),mul_comm 2 (K+1),pow_mul]
  field_simp

theorem actual_erase (hu : UnitErase o Q n (2*(K+1)+1) F) (hq : 1 ≤ Q)
    (ht : actAt o Q n F (colors 256) (colors 256) ≤ (Q:ℝ)^K)
    (hs : EraseBand (rightDegree o n) r b) (hG : ByDegree G)
    (hg : Growth 16 16 G) (hb : Growth 8 1 b) :
    |actAt o Q n F (deleted (leftMass o n) r G) (signed b)| ≤ (charge+273)/(Q:ℝ) := by
  have hz : 0 < (Q:ℝ)^(K+1) := by positivity
  have he := clipped_error (dominates_act o Q n F) ht hg hb hz (leftDegree o n) r
  have hm : 272/(Q:ℝ)^(K+1)*Q^K = 272/(Q:ℝ) := by rw [pow_succ];field_simp
  rw [hm] at he
  exact (add_error (unit_clipped hu hq hs hG) he).trans_eq (by ring)

def EraseAt (o : Bool) (Q n : ℕ) (F : Poly) (ε : ℝ) : Prop :=
  ∀ (r : ℝ) (G b : Test Poly), 0 < r → ByDegree G → Growth 16 16 G → Growth 8 1 b →
    EraseBand (rightDegree o n) r b →
      |oriented o Q n F (deleted (leftMass o n) r G) (signed b)| ≤ ε

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEraseActual

section FFEraseModel

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}


theorem erase_short (hr : 0 < r) (hs : EraseBand j r b) :
    ∀ T, b T ≠ 0 → mass (normDeg j) T ≤ 6/10 := by
  intro T ht
  have hm : 0 ≤ margin := by norm_num [margin,Grid.q,Grid.D]
  linarith only [hm,hr,(hs T ht).2]

theorem erase_model_one (hh : Goal n d j) (hq : 4 ≤ Q) (hy : 1 ≤ n/Q)
    (hm : SmallModel Q n (K+1)) (hk : meanPrice 16 Q ≤ (Q:ℝ)^K)
    (hr : 0 < r) (hs : EraseBand j r b) (hg : Growth 16 16 G) (hb : Growth 8 1 b) :
    |model (n/Q) d (deleted (normDeg d) r G) * model (n/Q) j (signed b)| ≤ 1/(Q:ℝ) := by
  obtain ⟨l,h⟩ := adj hh
  have ha : (16:ℝ) ≤ amplitude Q := by
    have hz : (4:ℝ) ≤ Q := by exact_mod_cast hq
    unfold amplitude
    nlinarith
  have hh' := (deleted_growth hg d r).enlarge (by norm_num) le_rfl ha
  have h₁ := (model_abs (f := deleted (normDeg d) r G)
    (g := fun S => |deleted (normDeg d) r G S|) (fun _ _ => le_rfl)).trans
      ((meanPrice_model (by omega) hy h.range.2.1 hh').trans hk)
  have h₂ := hm j h.range.2.2.1 h.range.2.2.2.1 b
    (hb.enlarge zero_le_one le_rfl (by norm_num)) (erase_short hr hs)
  rw [abs_mul]
  refine (mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [pow_succ]
  field_simp

def ModelErase (Q n : ℕ) : Prop :=
  ∀ o : Bool, ∀ (r : ℝ) (G b : Test Poly), 0 < r → EraseBand (rightDegree o n) r b →
    Growth 16 16 G → Growth 8 1 b →
    |modAt o Q n (deleted (leftMass o n) r G) (signed b)| ≤ 1/(Q:ℝ)

theorem erase_model (hm : ModelEstimate) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ModelErase Q n := by
  obtain ⟨K,hK⟩ := (meanPrice_poly 16).eventual_power
  filter_upwards [hK,hm (K+1),eventually_ge_atTop 4] with Q hk hp hq
  filter_upwards [hp,eventually_ge_atTop Q] with n ht hn o r G b hr hs hg hb
  rw [modAt,product_apply,leftMass]
  exact erase_model_one (goal_of o n) hq (Nat.div_pos hn (by omega)) ht hk hr hs hg hb

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEraseModel

section FFEraseTransfer

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}


theorem erase_transfer (hrw : RowExtension) (hm : ModelEstimate) (he : 0 < ε) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ F : Poly, monicAt n F →
      ∀ o, EraseAt o Q n F ε := by
  obtain ⟨K,hK⟩ := moments 256
  filter_upwards [hK,erase_model hm,unit_erase hrw (2*(K+1)+1),
    inv_limit he (charge+274),eventually_ge_atTop 1] with Q ht hp hu hq hs
  filter_upwards [ht,hp,hu] with n h₁ h₂ h₃ F hf o r G b hr hG hg hb hb'
  have ha := actual_erase (h₃ F hf o) hs (h₁ F hf o).1 hb' hG hg hb
  have hm' := h₂ o r G b hr hb' hg hb
  rw [oriented_eq,LinearMap.sub_apply,LinearMap.sub_apply]
  refine ((abs_sub _ _).trans (add_le_add ha hm')).trans (le_trans (le_of_eq ?_) hq)
  ring

theorem erase_of (hs : EraseAt o Q n F rowError) : Erase o Q n F :=
  fun r G b hr hG _ hg hb he => hs r G b hr hG hg hb he

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFEraseTransfer

section FFSignRemainder

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}


theorem color_error (ha : ∀ S, |a S| ≤ 1) (hb : ∀ T, |b T| ≤ 1)
    (h : Dominates Γ) (hh : Γ (colors 4) (colors 4) ≤ M)
    (d j K : ℕ) (r s : ℝ) :
    |Γ (deleted (normDeg d) r (unsigned a))
      (signed (sieveMark j s b - limited K j s b))| ≤ M * (1/2:ℝ)^K := by
  have hx : Growth 4 1 (deleted (normDeg d) r (unsigned a)) :=
    (deleted_growth ((unit_growth ha).unsigned le_rfl zero_le_one) d r).enlarge
      zero_le_one (by decide) le_rfl
  have hy := (limit_error hb K j s).signed (by decide) (by positivity)
  refine (moment_bound h hh hx hy zero_le_one (by positivity)).trans_eq ?_
  rw [one_mul,mul_comm,div_pow,one_pow]

theorem cut_error (ha : ∀ S, |a S| ≤ 1) (hb : ∀ T, |b T| ≤ 1)
    (hx : actAt o A n F (colors 4) (colors 4) ≤ M) (hy : modAt o A n (colors 4) (colors 4) ≤ M)
    (d j K : ℕ) (r s : ℝ) :
    |oriented o A n F (deleted (normDeg d) r (unsigned a))
      (retain (normDeg j) s (signed b)) -
     oriented o A n F (deleted (normDeg d) r (unsigned a))
      (signed (limited K j s b))| ≤ (2*M) * (1/2:ℝ)^K := by
  rw [sieve_cut,← map_sub,← signed_minus,oriented_eq,LinearMap.sub_apply,LinearMap.sub_apply]
  refine ((abs_sub _ _).trans (add_le_add
    (color_error ha hb (dominates_act o A n F) hx d j K r s)
    (color_error ha hb (dominates_mod o A n) hy d j K r s))).trans_eq ?_
  ring

theorem cut_decay (K : ℕ) :
    ∀ᶠ Q : ℕ in atTop, (2*(Q:ℝ)^K)*(1/2:ℝ)^(Q/100) ≤ rowError/2 := by
  filter_upwards [((PolyBound.const 2).mul (PolyBound.arg.pow K)).decay
    (by decide : 0 < 100) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) half_pos] with Q hq
  rw [abs_of_nonneg (by positivity : 0 ≤ 2*(Q:ℝ)^K)] at hq
  exact hq

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFSignRemainder

section FFUnequalTransfer

namespace OddGoldbach

open Finset Polynomial
open scoped Classical
noncomputable section

namespace Pattern.Degree.Assembly
open Filter UniqueFactorizationMonoid

variable {n d j e h y v u m A Q l B K D i w : ℕ}
  {X Y E J Z F : Poly} {a b : Test Poly} {L M : ℝ}

variable {k t : Kernel}

variable {P R x : Poly}
open Pick

variable {c b₀ W : Poly → ℝ}

variable {G : Test Poly} {r : ℝ} {S T : Finset Poly}

variable {Γ : Pairing Poly Poly} {Z₀ ε : ℝ} {C : ℕ} {o : Bool}


theorem old_transfer (hrw : RowExtension) (hm : ModelEstimate) :
    ∀ᶠ Q : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
      ∀ F : Poly, monicAt n F → ∀ o, UnequalErase o Q n F := by
  obtain ⟨K,hK⟩ := moments_scaled 4 10 (by decide)
  obtain ⟨Q₀,h₀⟩ := eventually_atTop.mp (erase_transfer hrw hm half_pos)
  filter_upwards [hK,cut_decay K,eventually_ge_atTop Q₀,eventually_ge_atTop 400]
    with Q hp hq hQ hQ'
  have hu := h₀ (Q^10) (hQ.trans (Nat.le_self_pow (by decide : 10 ≠ 0) _))
  filter_upwards [hp,hu,eventually_ge_atTop Q]
    with n hx hy hn F hf o a b hA _ ha hb _ hs
  let d := leftDegree o n
  let j := rightDegree o n
  let r := oldCut Q n d
  let s := oldCut Q n j
  have hh : Goal n d j := goal_of o n
  obtain ⟨l,h⟩ := adj hh
  have hr := (old_range hQ' hn h.range.1).1
  have h₁ := limit_band (b := b) hh hQ' hn hs
  have h₂ : Growth 16 16 (unsigned a) :=
    ((unit_growth ha).unsigned le_rfl zero_le_one).enlarge zero_le_one (by decide) (by norm_num)
  have h₃ : Growth 8 1 (limited (Q/100) j s b) :=
    (unit_growth (limited_le hb _ _ _)).enlarge zero_le_one (by decide) le_rfl
  have hm' := hy F hf o r (unsigned a) _ hr hA.plain h₂ h₃ h₁
  obtain ⟨hw,hz⟩ := hx F hf o
  have he := (cut_error ha hb hw hz d j (Q/100) r s).trans hq
  exact (add_error hm' he).trans_eq (by ring)

end Pattern.Degree.Assembly
end
end OddGoldbach

end FFUnequalTransfer

end
