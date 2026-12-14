import Conjectures.Goldbach.RoughSemiprimeJointTenth.MovingResidue
import Conjectures.Goldbach.RoughSemiprimeJointTenth.RosserAllocation

/-! Distribution of bilinear products for the two Rosser levels. -/

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pack
open Variance Rates

/-! Only upper bounds on the individual weights are needed. A
nonzero term witnesses all four lower bounds at the same modulus. -/

structure Size (H N Q R W T A D : ℕ) : Prop where
  n : 8/100 ≤ r6Log H N ∧ r6Log H N ≤ 4286/10000
  p : 0 < N
  q : 0 < Q
  r : 0 < R
  w : 0 < W
  t : 0 < T
  a : 0 < A
  d : 0 < D
  qmax : R6Up H Q (r6Log H N - 12*r6η)
  rmax : R6Up H R (57135/100000-r6Log H N)
  aw : R6Up H ((A*W:ℕ):ℝ) (1-2*r6Log H N-10*r6η)
  dual : (r6Log H D + r6Log H T)/2 + (2*(r6Log H N+r6Log H R)-1) ≤ 24893/100000
  bound : r6Log H D + r6Log H T ≤ 228/1000
  single : r6Log H T = 0
  wt : R ≤ 4*W*T ∧ W*T ≤ 2*R
  ad : R ≤ 4*A*D ∧ A*D ≤ 2*R

variable {H M N Q R W T A D P : ℕ} [hh : R6Large H]

include hh in
lemma product_range {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : c ≤ 4*a*b ∧ a*b ≤ 2*c) :
    r6Log H c-r6ι ≤ r6Log H a+r6Log H b ∧
    r6Log H a+r6Log H b ≤ r6Log H c+r6ι := by
  have h4 := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 4) (by norm_num)
  have h2 := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  have hx := ((h4.times (r6_up ha)).times (r6_up hb)).of_le (Nat.cast_nonneg c)
    (by exact_mod_cast h.1)
  have hy := (h2.times (r6_up hc)).of_le (Nat.cast_nonneg (a*b)) (by exact_mod_cast h.2)
  have hx' := r6_exp_le ((r6_log_eq hc).le.trans hx.le)
  have hy' := r6_exp_le ((prod_eq (r6_log_eq ha) (r6_log_eq hb)).le.trans hy.le)
  constructor <;> linarith

include hh in
lemma Size.qhi (h : Size H N Q R W T A D) : r6Log H Q+10*r6η ≤ r6Log H N := by
  have he := r6_exp_le ((r6_log_eq h.q).le.trans h.qmax.le)
  unfold r6η at he ⊢;linarith only [he]

include hh in
lemma Size.total (h : Size H N Q R W T A D) : r6Log H N+r6Log H R ≤ 57135/100000 := by
  have he := r6_exp_le ((r6_log_eq h.r).le.trans h.rmax.le)
  linarith only [he]

include hh in
lemma Size.diag (h : Size H N Q R W T A D) :
    2*(r6Log H N+r6Log H R)-1+4*r6η ≤ r6Log H D+r6Log H T := by
  have he := r6_exp_le ((prod_eq (r6_log_eq h.a) (r6_log_eq h.w)).le.trans h.aw.le)
  have h₁ := (product_range (H:=H) h.a h.d h.r h.ad).1
  have h₂ := (product_range (H:=H) h.w h.t h.r h.wt).1
  unfold r6ι at h₁ h₂;unfold r6η at he ⊢;linarith only [he,h₁,h₂]

def Size.axis (h : Size H N Q R W T A D) : Axis :=
  ⟨r6Log H N,r6Log H Q,r6Log H R,r6Log H W,r6Log H T,r6Log H A,r6Log H D,
    h.n.1,by linarith only [h.n.2],r6_log_nn h.q,h.qhi,r6_log_nn h.r,
    by linarith only [h.total],r6_log_nn h.w,r6_log_nn h.t,r6_log_nn h.a,r6_log_nn h.d,
    product_range h.w h.t h.r h.wt,product_range h.a h.d h.r h.ad,h.diag,h.dual,h.bound,h.single⟩

variable {b c : ℕ → ℝ}

lemma Size.fit (h : Size H N Q R W T A D) (hp : Physical H P M N b c)
    (hP : 4*(Real.log H)^P ≤ (H:ℝ)^r6ι) :
    Fit h.axis H M N Q R W T A D := by
  have hn := h.p
  have hN := r6_log_eq (H:=H) hn
  refine ⟨hN,r6_log_eq h.q,r6_log_eq h.r,r6_log_eq h.w,r6_log_eq h.t,
    r6_log_eq h.a,r6_log_eq h.d,?_,?_,h.wt.1,h.ad.2⟩
  · change (H:ℝ)^(1-r6Log H N-r6ι) ≤ M
    rw [Real.rpow_sub r6_pos,Real.rpow_sub r6_pos,Real.rpow_one,hN]
    apply (div_le_iff₀ (Real.rpow_pos_of_pos r6_pos _)).mpr
    apply (div_le_iff₀ (by positivity : 0 < (N:ℝ))).mpr
    exact hp.lower.trans (by
      rw [show 4*(M:ℝ)*N*(Real.log H)^P = M*(4*(Real.log H)^P)*N by ring]
      gcongr)
  · refine ⟨by positivity,?_⟩
    change (M:ℝ) ≤ (H:ℝ)^(1-r6Log H N)
    rw [Real.rpow_sub r6_pos,Real.rpow_one,hN,le_div_iff₀ (by positivity : 0 < (N:ℝ))]
    exact_mod_cast hp.upper

include hh in
lemma Size.scale (h : Size H N Q R W T A D) : Scale H N Q 1 R := by
  have he : Real.log N / Real.log H < 4399/10000 := by
    change r6Log H N < _;linarith only [h.n.2]
  have he' : r4ZeroE H N = 1 := ite_eq_left he
  have h₂ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 2) (by norm_num)
  refine ⟨h.q,one_pos,h.r,rfl,?_,?_,he,?_⟩
  · exact_mod_cast ((h₂.times h.rmax).raise (b:=1)
      (by unfold r6ι;linarith only [h.n.1])).le.trans_eq (Real.rpow_one _)
  · exact_mod_cast ((h₂.times h.qmax).raise (b:=r6Log H N)
      (by unfold r6ι r6η;linarith)).le.trans_eq (r6_log_eq h.p)
  · rw [he',mul_one,mul_one]
    exact ((h.qmax.times (r6_exact H (1/1000000))).raise (b:=r6Log H N)
      (by unfold r6η;linarith)).le.trans_eq (r6_log_eq h.p)

include hh in
lemma Size.mixed (h : Size H N Q R W T A D) (hp : Physical H P M N b c)
    (hP : 4*(Real.log H)^P ≤ (H:ℝ)^r6ι) : Mixed H M Q 1 R := by
  have he := (h.fit hp hP).ml
  have h₈ := r6_cst (H:=H) (by norm_num : (0:ℝ) ≤ 8) (by norm_num)
  have hx := (r6_exact H (2*r6η)).times ((h₈.times h.qmax).times h.rmax)
  unfold Mixed
  rw [mul_one,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
  exact (hx.raise (b:=1-r6Log H N-r6ι)
    (by unfold r6η r6ι;linarith only [h.n.2])).le.trans he

end JointTenth.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pack
open Variance Rates

/-! A coefficient in a short multiplicative interval. The product
of two such intervals has ratio at most 25/16 and therefore lies
in an interval with endpoint ratio two. -/

abbrev Weight := ArithmeticFunction ℝ
def Small (J : ℕ) (f : Weight) := ∀ n, |f n| ≤ (n.divisors.card:ℝ)^J
def Unit (L : ℕ) (f : Weight) := ∀ n, f n ≠ 0 → L.Coprime n
def Rough (H : ℕ) (f : Weight) := ∀ n, f n ≠ 0 → PrimeSupport H n
def Thin (f : Weight) := ∀ m n, f m ≠ 0 → f n ≠ 0 → 4*m ≤ 5*n
def Capped (H : ℕ) (u : ℝ) (f : Weight) := ∀ n, f n ≠ 0 → R6Up H n u
def Active (f : Weight) := ∃ n, f n ≠ 0

structure Atom (H L J : ℕ) (u : ℝ) (f : Weight) : Prop where
  small : Small J f
  unit : Unit L f
  cap : Capped H u f
  rough : Rough H f
  thin : Thin f

variable {f g a b c : Weight} {H J K L n m : ℕ} {u v : ℝ}

lemma pos (h : f n ≠ 0) : 0 < n := Nat.pos_of_ne_zero fun e => h (by simp [e])

lemma mul_item (h : (f*g) n ≠ 0) : ∃ x y, x*y = n ∧ f x ≠ 0 ∧ g y ≠ 0 := by
  rw [ArithmeticFunction.mul_apply] at h
  obtain ⟨z,hz,hn⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨z.1,z.2,(Nat.mem_divisorsAntidiagonal.mp hz).1,
    left_ne_zero_of_mul hn,right_ne_zero_of_mul hn⟩

lemma Small.increase (h : Small J f) (le : J ≤ K) : Small K f := by
  intro n
  by_cases hn : f n = 0
  · rw [hn,abs_zero];positivity
  exact (h _).trans (WangS1.Trilinear.up_tau le (pos hn))

lemma mul_eval (f g : Weight) (n : ℕ) :
    (f*g) n = divisorConvolution f g n := by
  rw [mul_comm f g, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun d e => g d * f e)]
  exact sum_congr rfl fun _ _ => mul_comm _ _

lemma Small.times (h : Small J f) (h' : Small J g) : Small (J+J+1) (f*g) := by
  intro n
  rw [mul_eval]
  exact WangS1.Trilinear.conv_size (W:=f) (T:=g) le_rfl (fun i => ⟨h i,h' i⟩)

lemma Unit.times (h : Unit L f) (h' : Unit L g) : Unit L (f*g) := by
  intro n hn
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hn
  exact (h _ hx).mul_right (h' _ hy)

lemma Rough.times (h : Rough H f) (h' : Rough H g) : Rough H (f*g) := by
  intro n hn
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hn
  exact ⟨Nat.mul_pos (pos hx) (pos hy),rough_product (h _ hx) (h' _ hy)⟩

lemma Capped.times [R6Large H] (h : Capped H u f) (h' : Capped H v g) :
    Capped H (u+v) (f*g) := by
  intro n hn
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hn
  rw [Nat.cast_mul]
  exact (h _ hx).times (h' _ hy)

def Tight (f : Weight) := ∀ m n, f m ≠ 0 → f n ≠ 0 → m < 2*n

lemma Thin.tight (h : Thin f) : Tight f := by
  intro m n hm hn
  have := h _ _ hm hn
  have := pos hn
  omega

lemma Thin.times (h : Thin f) (h' : Thin g) : Tight (f*g) := by
  intro m n hm hn
  have hn' := pos hn
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hm
  obtain ⟨s,t,rfl,hs,ht⟩ := mul_item hn
  have he := Nat.mul_le_mul (h _ _ hx hs) (h' _ _ hy ht)
  linarith only [he,hn']

lemma Tight.box (h : Tight f) (ha : Active f) :
    ∃ n, 0 < n ∧ f n ≠ 0 ∧ InBox n f := by
  have he : ∃ n, f n ≠ 0 := ha
  have h₀ := Nat.find_spec he
  exact ⟨Nat.find he,pos h₀,h₀,fun _ hx => ⟨Nat.find_min' he hx,h _ _ hx h₀⟩⟩

def Index (J : ℕ) := (J+J+1)+(J+J+1)+1

lemma Atom.triple {w : ℝ} (h : Atom H L J u a) (h' : Atom H L J v b) (h'' : Atom H L J w c) :
    Small (Index J) (a*b*c) ∧ Unit L (a*b*c) ∧ Rough H (a*b*c) :=
  ⟨(h.small.times h'.small).times (h''.small.increase (by omega)),
    (h.unit.times h'.unit).times h''.unit,(h.rough.times h'.rough).times h''.rough⟩

lemma mul_lengths {A B R : ℕ} (h : InBox A f) (h' : InBox B g)
    (hn : n ∈ r4Rs H R) (hm : (f*g) n ≠ 0) : R ≤ 4*A*B ∧ A*B ≤ 2*R := by
  obtain ⟨x,y,rfl,hx,hy⟩ := mul_item hm
  obtain ⟨h₁,h₂⟩ := mem_Ico.mp (mem_filter.mp (mem_filter.mp hn).1).1
  exact ⟨h₁.trans ((Nat.mul_le_mul (h _ hx).2.le (h' _ hy).2.le).trans_eq (by ring)),
    (Nat.mul_le_mul (h _ hx).1 (h' _ hy).1).trans h₂.le⟩

def right (f : Weight) (_ r : ℕ) : ℂ := f r
def left (f : Weight) (q _ : ℕ) : ℂ := f q

lemma Small.rightBound (h : Small J f) (R H : ℕ) : R4Lambda J 1 R H (right f) := by
  intro d hd r _
  have hd' := (mem_filter.mp (mem_filter.mp hd).1).2.1.pos
  have hc : 1 ≤ d.divisors.card := card_pos.mpr ⟨d,Nat.mem_divisors.mpr ⟨dvd_refl d,hd'.ne'⟩⟩
  rw [right,Complex.norm_real,Real.norm_eq_abs]
  exact (h r).trans (le_mul_of_one_le_left (by positivity)
    (one_le_pow₀ (by exact_mod_cast hc)))

lemma Small.leftBound (h : Small J f) (Q H : ℕ) : R4Gamma J Q 1 H (left f) := by
  intro q _ _ _
  rw [left,Complex.norm_real,Real.norm_eq_abs]
  exact h q

lemma Unit.rightUnits (h : Unit L f) : RightUnits L (right f) := by
  intro d r hr
  exact h r (fun he => hr (by simp [right,he]))

end JointTenth.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pack
open Variance Rates

/-! Pairing a modulus coefficient with the discrepancy, and summing
the individual factor intervals without boundary errors. -/

def assess (H : ℕ) (f : Weight) (p : ℕ → ℝ) := ∑ d ∈ Icc 1 H, f d * p d
def part (H L Q R : ℕ) (f g : Weight) (p : ℕ → ℝ) :=
  ∑ i ∈ qBand L Q, ∑ j ∈ r4Rs H R, f i * g j * p (i*j)
def scales (k : ℕ) := (range (k+1)).image fun i => (2:ℕ)^i

variable {H L Q R k J : ℕ} {f g : Weight} {p : ℕ → ℝ}

lemma assess_rows (h : ∀ i j, f i ≠ 0 → g j ≠ 0 → i*j ≤ H) :
    assess H (f*g) p = ∑ i ∈ Icc 1 H, ∑ j ∈ Icc 1 H, f i*g j*p (i*j) := by
  let S := Icc 1 H ×ˢ Icc 1 H
  let T := S.filter fun x => x.1*x.2 ≤ H
  let F (x : ℕ × ℕ) := f x.1*g x.2*p (x.1*x.2)
  have hf : ∀ x ∈ T, x.1*x.2 ∈ Icc 1 H := by
    intro x hx
    obtain ⟨hx,ho⟩ := mem_filter.mp hx
    obtain ⟨ha,hb⟩ := mem_product.mp hx
    exact mem_Icc.mpr ⟨Nat.mul_pos (mem_Icc.mp ha).1 (mem_Icc.mp hb).1,ho⟩
  have ht : ∑ x ∈ T, F x = ∑ x ∈ S, F x := by
    refine sum_subset (filter_subset _ _) fun x hx hn => ?_
    by_cases hz : f x.1 = 0
    · simp [F,hz]
    by_cases hv : g x.2 = 0
    · simp [F,hv]
    exact (hn (mem_filter.mpr ⟨hx,h x.1 x.2 hz hv⟩)).elim
  rw [← sum_product (f:=F)]
  change _ = ∑ x ∈ S, F x
  rw [← ht,← sum_fiberwise_of_maps_to hf]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  have he : T.filter (fun x => x.1*x.2=d) = d.divisorsAntidiagonal := by
    ext x
    rw [mem_filter,Nat.mem_divisorsAntidiagonal]
    refine ⟨fun h => ⟨h.2,Nat.ne_of_gt h₁⟩,fun h => ⟨?_,h.1⟩⟩
    have h₃ : x.1*x.2 ≤ H := h.1.trans_le h₂
    have h₄ : 0 < x.1*x.2 := h₁.trans_eq h.1.symm
    have hb := Nat.pos_of_mul_pos_left h₄
    have ha := Nat.pos_of_mul_pos_right h₄
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr
      ⟨ha,(Nat.le_mul_of_pos_right _ hb).trans h₃⟩,mem_Icc.mpr
      ⟨hb,(Nat.le_mul_of_pos_left _ ha).trans h₃⟩⟩,h₃⟩
  rw [he,ArithmeticFunction.mul_apply,sum_mul]
  exact sum_congr rfl fun x hx => by unfold F;rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]

lemma d_eq [hh : R6Large H] : dBand H L 1 = {1} := by
  ext i
  rw [mem_singleton]
  constructor
  · intro h
    have := mem_Ico.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp h).1).1).1
    omega
  rintro rfl
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨r4_mem_band (by decide) (by simp [r4Dyad]),?_,?_⟩,
    Nat.coprime_one_right L⟩
  · rw [Nat.cast_one]
    exact Real.one_le_rpow hh.large.le (by norm_num)
  · rw [smoothMask_apply]
    exact ite_eq_left ⟨one_ne_zero,fun p hp hd => (hp.ne_one (Nat.eq_one_of_dvd_one hd)).elim⟩

lemma part_eq [R6Large H] :
    (part H L Q R f g p:ℂ) = moveForm H L Q 1 R (left f) (right g) p := by
  simp only [part,moveForm,d_eq,sum_singleton,one_mul,left,right,Complex.ofReal_sum,
    Complex.ofReal_mul]

lemma scales_mem {n : ℕ} (hn : n ≤ 2^k) : r4Dyad n ∈ scales k := by
  have ht := Nat.log_mono_right (b:=2) hn
  rw [Nat.log_pow (by decide)] at ht
  exact mem_image.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le ht),rfl⟩

lemma dyads (t : ℕ → ℝ) (S : Finset ℕ) (B : ℕ → Finset ℕ)
    (hs : S ⊆ Icc 1 (2^k)) (hb : ∀ Q n, n ∈ B Q → r4Dyad n = Q)
    (ht : ∀ n, t n ≠ 0 → n ∈ S ∧ n ∈ B (r4Dyad n)) :
    ∑ n ∈ S, t n = ∑ Q ∈ scales k, ∑ n ∈ B Q, t n := by
  rw [← sum_fiberwise_of_maps_to (fun i hi => scales_mem (mem_Icc.mp (hs hi)).2) t]
  refine sum_congr rfl fun q hq => ?_
  rw [← sum_filter_ne_zero,← sum_filter_ne_zero (s:=B q)]
  congr 1
  ext i
  simp only [mem_filter]
  exact ⟨fun h => ⟨h.1.2 ▸ (ht i h.2).2,h.2⟩,
    fun h => ⟨⟨(ht i h.2).1,hb q i h.1⟩,h.2⟩⟩

end JointTenth.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pack
open Variance Rates

/-! One factor is kept in the common modulus. Three further factors
supply two cuts by associativity of Dirichlet convolution. -/

structure Limits (ν q u v w : ℝ) : Prop where
  small : q ≤ ν-12*r6η
  span : u+v+w ≤ 57135/100000-ν
  near : u+v/2 ≤ 499995/1000000-ν
  dual : (v+w+w)/2 + (2*(ν+(u+v+w))-1) ≤ 24893/100000
  bound : v+w+w ≤ 228/1000
  single : w ≤ 0

structure Packet (H L J : ℕ) (ν : ℝ) (f a b c : Weight) : Prop where
  sizes : ∃ q u v w : ℝ, Limits ν q u v w ∧
    Small J f ∧ Unit L f ∧ Capped H q f ∧
    Atom H L J u a ∧ Atom H L J v b ∧ Atom H L J w c

variable {f a b c : Weight} {H J L M N P Q R : ℕ}
    {ν q u v w : ℝ} {α β : ℕ → ℝ}

lemma Packet.bounds (h : Packet H L J ν f a b c) :
    Small (Index J) f ∧ Unit L f ∧ Small (Index J) (a*b*c) ∧
    Unit L (a*b*c) ∧ Rough H (a*b*c) := by
  obtain ⟨_,_,_,_,_,hs,hu,_,ha,hb,hc⟩ := h.sizes
  exact ⟨hs.increase (by unfold Index;omega),hu,ha.triple hb hc⟩

lemma Packet.cap [R6Large H] (h : Packet H L J ν f a b c) :
    Capped H (ν-12*r6η) f ∧ Capped H (57135/100000-ν) (a*b*c) := by
  obtain ⟨_,_,_,_,z,_,_,hf,ha,hb,hc⟩ := h.sizes
  exact ⟨fun _ he => (hf _ he).raise z.small,
    fun _ he => (((ha.cap.times hb.cap).times hc.cap) _ he).raise z.span⟩

lemma Packet.size [R6Large H] (h : Packet H L J (r6Log H N) f a b c)
    (hn : 8/100 ≤ r6Log H N ∧ r6Log H N ≤ 4286/10000) (hp : 0 < N)
    {i j : ℕ} (hi : i ∈ qBand L Q) (hq : f i ≠ 0) (hj : j ∈ r4Rs H R) (hr : (a*b*c) j ≠ 0) :
    ∃ W T A D : ℕ, Size H N Q R W T A D ∧ InBox W ⇑(a*b : Weight) ∧ InBox T c ∧
      InBox A a ∧ InBox D ⇑(b*c : Weight) := by
  obtain ⟨q,u,v,w,z,_,_,_,ha,hb,hc⟩ := h.sizes
  have hi' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hi).1).1
  have hj' := mem_Ico.mp (mem_filter.mp (mem_filter.mp hj).1).1
  have hpq : 0 < Q := by have := hi'.2;omega
  have hpr : 0 < R := by have := hj'.2;omega
  obtain ⟨l,r,_,hl,ht⟩ := mul_item hr
  have hr' : (a*(b*c)) j ≠ 0 := by rw [← mul_assoc]; exact hr
  obtain ⟨e,d,_,he,hd⟩ := mul_item hr'
  obtain ⟨W,hW,h₁,hw⟩ := (ha.thin.times hb.thin).box ⟨l,hl⟩
  obtain ⟨T,hT,h₂,ht'⟩ := hc.thin.tight.box ⟨r,ht⟩
  obtain ⟨A,hA,h₃,ha'⟩ := ha.thin.tight.box ⟨e,he⟩
  obtain ⟨D,hD,h₄,hd'⟩ := (hb.thin.times hc.thin).box ⟨d,hd⟩
  have hD' := r6_exp_le ((r6_log_eq hD).le.trans ((hb.cap.times hc.cap) _ h₄).le)
  have hT' := r6_exp_le ((r6_log_eq hT).le.trans (hc.cap _ h₂).le)
  have hR' : r6Log H R ≤ u+v+w := by
    apply r6_exp_le (H:=H)
    exact (r6_log_eq hpr).le.trans ((Nat.cast_le.mpr hj'.1).trans
      (((ha.cap.times hb.cap).times hc.cap) _ hr).le)
  refine ⟨W,T,A,D,⟨hn,hp,hpq,hpr,hW,hT,hA,hD,
    (h.cap.1 _ hq).of_le (by positivity) (Nat.cast_le.mpr hi'.1),
    (h.cap.2 _ hr).of_le (by positivity) (Nat.cast_le.mpr hj'.1),?_,?_,?_,?_,
    mul_lengths hw ht' hj hr,mul_lengths ha' hd' hj hr'⟩,hw,ht',ha',hd'⟩
  · rw [Nat.cast_mul]
    exact ((ha.cap _ h₃).times ((ha.cap.times hb.cap) _ h₁)).raise
      (by unfold r6η;linarith only [z.near])
  · linarith only [z.dual,hD',hT',hR']
  · linarith only [z.bound,hD',hT']
  · exact le_antisymm (hT'.trans z.single) (r6_log_nn hT)

lemma Packet.contract [hh : R6Large H] (h : Packet H L J (r6Log H N) f a b c)
    (hn : 8/100 ≤ r6Log H N ∧ r6Log H N ≤ 4286/10000)
    (hp : Physical H P M N β α) (hP : 4*(Real.log H)^P ≤ (H:ℝ)^r6ι)
    {i j : ℕ} (hi : i ∈ qBand L Q) (hq : f i ≠ 0) (hj : j ∈ r4Rs H R) (hr : (a*b*c) j ≠ 0) :
    Scale H N Q 1 R ∧ Mixed H M Q 1 R ∧ Contract H (Index J) M N Q R (right (a*b*c)) := by
  obtain ⟨_,_,_,_,_,_,_,_,ha,hb,hc⟩ := h.sizes
  obtain ⟨W,T,A,D,s,hw,ht,ha',hd⟩ :=
    h.size hn (by have := hp.short; omega) hi hq hj hr
  have hl : J+J+1 ≤ Index J := by unfold Index;omega
  have hk : J ≤ Index J := by unfold Index;omega
  refine ⟨s.scale,s.mixed hp hP,s.axis,W,T,A,D,s.fit hp hP,s.wt.2,
    ⟨⟨⇑(a*b : Weight),c,(ha.small.times hb.small).increase hl,hc.small.increase hk,
      ha.rough.times hb.rough,hc.rough,hw,ht,?_⟩⟩,
    ⟨⟨a,⇑(b*c : Weight),ha.small.increase hk,(hb.small.times hc.small).increase hl,
      ha.rough,hb.rough.times hc.rough,ha',hd,?_⟩⟩⟩
  · intro r _;rw [right,mul_eval]
  · intro r _;rw [right,mul_assoc,mul_eval]

end JointTenth.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pack
open Variance Rates

variable {f g a b c : Weight} {H J L M N P Q R k : ℕ} {ν : ℝ} {p : ℕ → ℝ}

lemma Unit.odd (h : Unit L f) (he : Even L) (i : ℕ) (hi : f i ≠ 0) : Odd i :=
  Nat.coprime_two_right.mp (Nat.Coprime.of_dvd_right (even_iff_two_dvd.mp he) (h _ hi).symm)

lemma Packet.total [R6Large H] (h : Packet H L J ν f a b c)
    (i j : ℕ) (hi : f i ≠ 0) (hj : (a*b*c) j ≠ 0) : i*j ≤ H := by
  have ht := (h.cap.1 _ hi).times (h.cap.2 _ hj)
  rw [← Nat.cast_mul] at ht
  exact le_nat ht (by unfold r6η;linarith)

lemma sum_scales (he : Even L) (hf : Unit L f) (hg : Unit L g) (hr : Rough (2^k) g)
    (h : ∀ i j, f i ≠ 0 → g j ≠ 0 → i*j ≤ 2^k) :
    assess (2^k) (f*g) p = ∑ Q ∈ scales k, ∑ R ∈ scales k, part (2^k) L Q R f g p := by
  rw [assess_rows h]
  have ht (i : ℕ) (hi : (∑ j ∈ Icc 1 (2^k), f i*g j*p (i*j)) ≠ 0) :
      i ∈ Icc 1 (2^k) ∧ i ∈ qBand L (r4Dyad i) := by
    obtain ⟨j,hj,hz⟩ := exists_ne_zero_of_sum_ne_zero hi
    have hv := left_ne_zero_of_mul hz
    have ha := left_ne_zero_of_mul hv
    have hb := right_ne_zero_of_mul hv
    exact ⟨mem_Icc.mpr ⟨pos ha,(Nat.le_mul_of_pos_right _ (pos hb)).trans (h _ _ ha hb)⟩,
      mem_filter.mpr ⟨r4_mem_band (hf.odd he i ha) rfl,hf _ ha⟩⟩
  rw [dyads (fun i => ∑ j ∈ Icc 1 (2^k), f i*g j*p (i*j)) _ (qBand L)
    (Subset.refl _) (fun _ _ hu => (mem_filter.mp (mem_filter.mp hu).1).2.2) ht]
  refine sum_congr rfl fun Q _ => ?_
  unfold part
  rw [sum_comm (s:=scales k)]
  refine sum_congr rfl fun i _ => dyads _ _ (r4Rs (2^k)) (Subset.refl _)
    (fun _ _ hu => (mem_filter.mp (mem_filter.mp hu).1).2.2) ?_
  intro j hz
  have hv := left_ne_zero_of_mul hz
  have ha := left_ne_zero_of_mul hv
  have hb := right_ne_zero_of_mul hv
  exact ⟨mem_Icc.mpr ⟨pos hb,(Nat.le_mul_of_pos_left _ (pos ha)).trans (h _ _ ha hb)⟩,
    mem_filter.mpr ⟨r4_mem_band (hg.odd he j hb) rfl,(hr _ hb).2⟩⟩

lemma Packet.sum [R6Large (2^k)] (he : Even L) (h : Packet (2^k) L J ν f a b c) :
    assess (2^k) (f*(a*b*c)) p =
      ∑ Q ∈ scales k, ∑ R ∈ scales k, part (2^k) L Q R f (a*b*c) p :=
  sum_scales he h.bounds.2.1 h.bounds.2.2.2.1 h.bounds.2.2.2.2 h.total

lemma norm_part (H L Q R : ℕ) [R6Large H] (f g : Weight) (p : ℕ → ℝ) :
    |part H L Q R f g p| = ‖moveForm H L Q 1 R (left f) (right g) p‖ := by
  rw [← part_eq,Complex.norm_real,Real.norm_eq_abs]

lemma witnesses (h : part H L Q R f g p ≠ 0) :
    ∃ i ∈ qBand L Q, ∃ j ∈ r4Rs H R, f i ≠ 0 ∧ g j ≠ 0 := by
  obtain ⟨i,hi,hf⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j,hj,hg⟩ := exists_ne_zero_of_sum_ne_zero hf
  have he := left_ne_zero_of_mul hg
  exact ⟨i,hi,j,hj,left_ne_zero_of_mul he,right_ne_zero_of_mul he⟩

lemma sum_charge {C : ℝ} (hc : 0 ≤ C) (F : ℕ → ℕ → ℝ)
    (h : ∀ Q R, |F Q R| ≤ C) :
    |∑ Q ∈ scales k, ∑ R ∈ scales k, F Q R| ≤ ((k:ℝ)+1)^2*C := by
  have ht : ((scales k).card : ℝ) ≤ (k:ℝ)+1 := by
    exact_mod_cast (show (scales k).card ≤ k+1 from card_image_le.trans_eq (card_range _))
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun Q _ =>
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun R _ => h Q R)).trans ?_)
  rw [sum_const,nsmul_eq_mul,sum_const,nsmul_eq_mul,← mul_assoc,← sq]
  gcongr

end JointTenth.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pack
open Variance Rates

variable {H P M N L : ℕ} {A B : Weight}

lemma physical_eq (he : Even L) (hL : H ≤ 2*L)
    (hp : Physical H P M N B A) (hi : Inside L B A) (hu : ShortUnits L A) :
    (fun d => hbCentered L d (B*A)) = r4Rect L M N B A := by
  have hm : 2*M ≤ L := by
    have := (Nat.mul_le_mul_left M hp.short).trans (hp.upper.trans hL)
    omega
  have hn : 2*N ≤ L := (Nat.mul_le_mul_left 2 hp.order).trans hm
  funext d
  exact r4_rect_eq hm hn hp.right hp.left (Unit.odd (f:=A) hu he) hi d

def price (J a : ℕ) := work (Index J) (a+4)+1
def middle (H N : ℕ) : Prop := 8/100 ≤ r6Log H N ∧ r6Log H N ≤ 4286/10000

theorem packet_estimate (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : Weight), Physical H P M N B A → Inside L B A →
      ShortUnits L A → Budget (Index J) (price J a) H N A → middle H N →
      ∀ f b c d : Weight, Packet H L J (r6Log H N) f b c d →
      |assess H (f*(b*c*d)) (fun i => hbCentered L i (B*A))| ≤ (H:ℝ)/(Real.log H)^a := by
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide)
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp ht
  filter_upwards [ht.eventually r6_large,distributed (Index J) P (a+4),r4_log_budget a,
    hu.eventually (abl_eventually_logPower_mul_le_rpow P (C := 4) (by norm_num) r6_ιpos)]
    with k hh hdist hlog hP H L he hlo hup M N B A hp hi hu' ha hN f b c d pkt
  have : R6Large H := hh
  have hl : 0 < Real.log H := Real.log_pos this.large
  rw [physical_eq he hlo hp hi hu',pkt.sum he]
  let C := (H:ℝ)/(Real.log H)^(a+4)
  have hc : 0 ≤ C := by unfold C; positivity
  refine (sum_charge hc _ ?_).trans ((mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (by simp : (1:ℝ) ≤ (k:ℝ)+1) (by decide : 2 ≤ 3)) hc).trans
      (hlog.trans (half_le_self (by positivity))))
  intro Q R
  by_cases hz : part (2^k) L Q R f (b*c*d) (r4Rect L M N B A) = 0
  · simpa only [hz,abs_zero] using hc
  obtain ⟨i,hi',j,hj,hq,hr⟩ := witnesses hz
  obtain ⟨hsc,hm,hct⟩ := pkt.contract hN hp hP hi' hq hj hr
  rw [norm_part]
  exact hdist L he hlo hup M N B A hp hi hu' ha Q 1 R hsc hm
    (left f) (right (b*c*d)) (pkt.bounds.1.leftBound Q H)
    (pkt.bounds.2.2.1.rightBound R H) pkt.bounds.2.2.2.1.rightUnits hct

end JointTenth.Pack

end
end

section
/-!
Adapted from WangS1.Split and WangS1.Split565 in Goldbach-Proofs,
PortWangSieveS1BaseCountLowerPremise and WeakChenLi2026S1SieveLower,
commit d4e785c37e7733e64e175f86b07156eb324f7f0f, Apache-2.0.
-/

open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (term acc term_eq term_nil acc_zero acc_succ acc_fin term_out term_fin
  initial mem_initial mass)
open scoped Classical
noncomputable section
namespace JointTenth.Sort

open WangS1.Split (Choice signed signed_le Bounded Length Rough size_mul divide_right
  Rows support_iff Grid fourier_tuple coord output conv_apply_real
  coord_zero coord_le expand_coord rough_one length_one one_value split_mul cost liftSeed)
variable {u : Bool}

open JointTenth.Pack (Weight Small Limits Capped)

def Simple (k J : ℕ) (ν : ℝ) (w : Weight) : Prop :=
  ∃ (f a b : Weight) (q x y : ℝ), Limits ν q x y 0 ∧
  Small J f ∧ Small J a ∧ Small J b ∧ Capped (2^k) q f ∧
  Capped (2^k) x a ∧ Capped (2^k) y b ∧
  Pack.Rough (2^k) a ∧ Pack.Rough (2^k) b ∧ w = f*(a*b)

def Prepared (J k : ℕ) (ν : ℝ) (f g h : ArithmeticFunction ℂ) : Prop :=
  ∃ q x y : ℝ, Limits ν q x y 0 ∧ Bounded J f ∧ Bounded J g ∧ Bounded J h ∧
    Length k q f ∧ Length k x g ∧ Length k y h ∧ Rough k g ∧ Rough k h

theorem ready {k M J : ℕ} {ν : ℝ} {f g h : ArithmeticFunction ℂ}
    (hp : Prepared M k ν f g h) (hJ : M ≤ J) (v : Choice) :
    Simple k J ν (coord v.1 f * (coord v.2.1 g * coord v.2.2 h)) := by
  obtain ⟨q,x,y,ht,hf,hg,hh,hl,ha,hb,hs,hr⟩ := hp
  exact ⟨_,_,_,q,x,y,ht,coord_le v.1 (hf.mono hJ),coord_le v.2.1 (hg.mono hJ),
    coord_le v.2.2 (hh.mono hJ),fun n hn => ⟨by positivity,by simpa using hl n (coord_zero v.1 hn)⟩,
    fun n hn => ⟨by positivity,by simpa using ha n (coord_zero v.2.1 hn)⟩,
    fun n hn => ⟨by positivity,by simpa using hb n (coord_zero v.2.2 hn)⟩,
    fun n hn => hs n (coord_zero v.2.1 hn),fun n hn => hr n (coord_zero v.2.2 hn),rfl⟩

theorem limits {x y ν : ℝ} (h : x + y ≤ right u ν)
    (h' : x + y/2 ≤ 49995/100000-ν) (h'' : y ≤ last u) :
    Limits ν (ν-2/100000) x y 0 := by
  cases u <;> norm_num [right,top,last,level] at h h'' <;> constructor <;>
    norm_num [r6η] <;> linarith

section
variable {k r : ℕ} {ν : ℝ} {v : Fin r → ℝ} {g : Fin r → ArithmeticFunction ℂ}
  {seed : ArithmeticFunction ℂ}

theorem prepare_list {ι : Type*} {v : ι → ℝ} {g : ι → ArithmeticFunction ℂ}
    {xs : List ι} (hg : Rows k v g) (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    (hν : 8/100 ≤ ν) (hν' : ν ≤ 4286/10000)
    (hp : Profile v xs (capacity u) (last u)) :
    ∃ f W T : ArithmeticFunction ℂ, Prepared (xs.length+1) k ν f W T ∧
      f * (W*T) = seed * (xs.map g).prod := by
  obtain ⟨l,s,t,he,ha,hw,hu,hd⟩ := partition u hν hν' hp
  let f := seed * (l.map g).prod
  let A := (s.map g).prod
  let B := (t.map g).prod
  have hlen : l.length + s.length + t.length = xs.length := by
    simpa [Nat.add_assoc] using he.length_eq.symm
  have hf : Bounded (xs.length+1) f := by
    have ht : Bounded (0+l.length+1) f :=
      convolution_norm_le_divisors_pow hs (hg.bound_list l)
    exact ht.mono (by omega)
  have hf' : Length k (ν-2/100000) f :=
    (hl.mul (hg.length_list l)).mono (by unfold left at ha; linarith)
  have hmul : f * (A*B) = seed * (xs.map g).prod := by
    have hh := (he.map g).prod_eq
    rw [List.map_append,List.map_append,List.prod_append,List.prod_append] at hh
    unfold f A B
    rw [hh]
    ac_rfl

  exact ⟨f,A,B,⟨_,_,_,limits hw hu hd,hf,(hg.bound_list s).mono (by omega),
    (hg.bound_list t).mono (by omega),hf',hg.length_list s,hg.length_list t,
    hg.rough_list s,hg.rough_list t⟩,hmul⟩

theorem prepare (hg : Rows k v g) (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    (hν : 8/100 ≤ ν) (hν' : ν ≤ 4286/10000)
    (hp : Profile v (List.finRange r) (capacity u) (last u)) :
    ∃ f W T : ArithmeticFunction ℂ, Prepared (r+1) k ν f W T ∧
      f * (W*T) = seed * ∏ i, g i := by
  simpa [Fin.prod_univ_def] using prepare_list hg hs hl hν hν' hp

end

end JointTenth.Sort

end
end

section
/-!
Adapted from WangS1.Split and WangS1.Split565 in Goldbach-Proofs,
PortWangSieveS1BaseCountLowerPremise and WeakChenLi2026S1SieveLower,
commit d4e785c37e7733e64e175f86b07156eb324f7f0f, Apache-2.0.
-/

open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (term acc term_eq term_nil acc_zero acc_succ acc_fin term_out term_fin
  initial mem_initial mass)
open scoped Classical
noncomputable section
namespace JointTenth.Sort

open WangS1.Split (Choice signed signed_le Bounded Length Rough size_mul divide_right
  Rows support_iff Grid fourier_tuple coord output conv_apply_real
  coord_zero coord_le expand_coord rough_one length_one one_value split_mul cost liftSeed)
variable {u : Bool}
open JointTenth.Pack (Weight)
section
def Expansion (k J : ℕ) (ν : ℝ) (c : ℕ → ℝ) (C : ℝ) : Prop :=
  ∃ (N : ℕ) (b : Fin N → ℝ) (α : Fin N → Weight),
    (∑ i, |b i|) ≤ C ∧
    (∀ i, Simple k J ν (α i)) ∧
    ∀ r, c r = ∑ i, b i * α i r

variable {k J : ℕ} {ν C C' : ℝ} {c c' : ℕ → ℝ}

theorem Expansion.mk {ι : Type*} [Fintype ι] (b : ι → ℝ) (α : ι → Weight)
    (h : (∑ i, |b i|) ≤ C)
    (hf : ∀ i, Simple k J ν (α i))
    (he : ∀ r, c r = ∑ i, b i * α i r) :
    Expansion k J ν c C := by
  classical
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,b ∘ e,α ∘ e,?_,fun i => hf (e i),?_⟩
  · change (∑ i, |b (e i)|) ≤ _
    rwa [e.sum_comp (fun i => |b i|)]
  intro r
  exact (he r).trans (e.sum_comp (fun i => b i * α i r)).symm

theorem Expansion.sum {ι : Type*} [Fintype ι] (a : ι → ℕ → ℝ) (d : ι → ℝ)
    (h : ∀ i, Expansion k J ν (a i) (d i)) :
    Expansion k J ν (fun n => ∑ i, a i n) (∑ i, d i) := by
  classical
  choose N b A hb hf he using h
  apply Expansion.mk (fun i : Σ j, Fin (N j) => b i.1 i.2)
    (fun i => A i.1 i.2)
  · rw [Fintype.sum_sigma]
    exact sum_le_sum fun i _ => hb i
  · exact fun i => hf i.1 i.2
  intro r
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => he i r

theorem Expansion.transfer (h : Expansion k J ν c C) (hle : C ≤ C')
    (he : ∀ n, c' n = c n) : Expansion k J ν c' C' := by
  obtain ⟨N,b,A,hb,hf,heq⟩ := h
  exact ⟨N,b,A,hb.trans hle,hf,fun n => (he n).trans (heq n)⟩

theorem Expansion.scale (h : Expansion k J ν c C) (s : ℝ) (hs : |s| = 1) :
    Expansion k J ν (fun n => s * c n) C := by
  obtain ⟨N,b,A,hb,hf,heq⟩ := h
  refine ⟨N,fun i => s*b i,A,?_,hf,?_⟩
  · simpa only [abs_mul,hs,one_mul]
  intro r
  simp only [heq,mul_sum,mul_assoc]

theorem packet {M : ℕ} {f g h : ArithmeticFunction ℂ}
    (hp : Prepared M k ν f g h) (hJ : M ≤ J) (z : ℂ) :
    Expansion k J ν (fun n => (z * (f*(g*h)) n).re) (8*‖z‖) := by
  refine Expansion.mk (fun v : Choice => signed v z)
    (fun v => coord v.1 f * (coord v.2.1 g * coord v.2.2 h)) ?_ (ready hp hJ) ?_
  · refine (sum_le_sum (fun i _ => signed_le i z)).trans_eq ?_
    rw [sum_const,nsmul_eq_mul,card_univ]
    norm_num [Choice,Fintype.card_prod]
  intro n
  rw [expand_coord]
  apply sum_congr rfl
  intro v _
  rw [output, show divisorConvolution (coord v.2.1 g) (coord v.2.2 h) =
    (↑(coord v.2.1 g * coord v.2.2 h) : ℕ → ℝ) from funext (conv_apply_real _ _),conv_apply_real]

end

end JointTenth.Sort

end
end

section
/-!
Adapted from WangS1.Split and WangS1.Split565 in Goldbach-Proofs,
PortWangSieveS1BaseCountLowerPremise and WeakChenLi2026S1SieveLower,
commit d4e785c37e7733e64e175f86b07156eb324f7f0f, Apache-2.0.
-/

open Finset WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (term acc term_eq term_nil acc_zero acc_succ acc_fin term_out term_fin
  initial mem_initial mass)
open scoped Classical
noncomputable section
namespace JointTenth.Sort

open WangS1.Split (Choice signed signed_le Bounded Length Rough size_mul divide_right
  Rows support_iff Grid fourier_tuple coord output conv_apply_real
  coord_zero coord_le expand_coord rough_one length_one one_value split_mul cost liftSeed)
variable {u : Bool}
variable {k D r J R : ℕ} {P : Finset ℕ} {ν η : ℝ} {seed : ArithmeticFunction ℂ}

theorem box_expansion (f : Frame u k D P) (hk : (r+2)*100000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : r+1 ≤ J)
    (hν : 8/100 ≤ ν) (hν' : ν ≤ 4286/10000)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed)
    {j : Fin r → ℕ} (hj : j ∈ boxes u k D r P) :
    Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * rosserBoxCount P j D u (n/d)).re)
      (cost k r) := by
  obtain ⟨w,g,hw,hg,he⟩ := fourier f j
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
  have hp := frame_profile f hk hx ht
  let component (a : Grid k r) (n : ℕ) :=
    (w a * (seed * ∏ i, g a i) n).re
  have hpiece (a : Grid k r) : Expansion k J ν (component a) (8 * ‖w a‖) := by
    have hr := rows_of_bin f (by omega : 0 < k) hrough (hg a)
    obtain ⟨l,s,t,ht,h⟩ := prepare hr hs hl hν hν' hp
    unfold component
    rw [← h]
    exact packet ht hJ (w a)
  apply (Expansion.sum component (fun a => 8*‖w a‖) hpiece).transfer
  · rw [← mul_sum,cost]
    exact mul_le_mul_of_nonneg_left hw (by norm_num)
  intro n
  simp_rw [he,mul_sum]
  rw [sum_comm,Complex.re_sum]
  apply sum_congr rfl
  intro a _
  rw [show component a n = (w a * (seed * ∏ i, g a i) n).re from rfl,
    convolution_apply,mul_sum]
  exact congrArg Complex.re (sum_congr rfl fun d _ => by ring)

theorem degree_expansion (f : Frame u k D P) (hk : (r+2)*100000 ≤ k)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : r+1 ≤ J)
    (hν : 8/100 ≤ ν) (hν' : ν ≤ 4286/10000)
    (hs : Bounded 0 seed) (hl : Length k (1/100000) seed) :
    Expansion k J ν
      (fun n => (∑ d ∈ n.divisors, seed d * selected u k D r P (n/d)).re)
      (2 * rosserExpansionCost (2^k) r) := by
  let F := boxes u k D r P
  let c (j : F) (n : ℕ) := (∑ d ∈ n.divisors,
    seed d * rosserBoxCount P j.val D u (n/d)).re
  have hc (j : F) : Expansion k J ν (c j) (cost k r) :=
    box_expansion f hk hrough hJ hν hν' hs hl j.property
  apply (Expansion.sum c (fun _ => cost k r) hc).transfer
  · have hcnt : F.card ≤ (Nat.log 2 (2^k) + 1)^r := by
      unfold F boxes boxProfiles
      refine (card_le_card (filter_subset ..)).trans_eq ?_
      simp [Fintype.card_piFinset,prod_const]
    have hcost : 0 ≤ cost k r := by
      have hlog : 0 ≤ Real.log (rosserGridModulus (2^k) r) :=
        Real.log_nonneg (by exact_mod_cast NeZero.pos (rosserGridModulus (2^k) r))
      unfold cost
      positivity
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_coe]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hcnt) hcost).trans_eq ?_
    rw [Nat.cast_pow,rosserExpansionCost,cost]
    ring
  intro n
  simp only [selected,mul_sum]
  rw [sum_comm,Complex.re_sum,← sum_attach F]
  rfl

theorem raw (f : Frame u k D P) (hk : (R+2)*100000 ≤ k)
    (hη : 0 < η) (hR : ⌈1/η⌉₊ ≤ R) (hp : ∀ p ∈ P, ((2^k:ℕ) : ℝ)^η ≤ p)
    (hrough : ∀ p ∈ P, p ∉ r3Primes (2^k))
    (hJ : R+1 ≤ J)
    (hcost : 2 * (∑ r : Fin (R+1), rosserExpansionCost (2^k) r.val) ≤ (1+(k:ℝ))^J)
    (s : ArithmeticFunction ℝ) (hs : Bounded 0 (liftSeed s))
    (hl : Length k (1/100000) (liftSeed s)) :
    ∀ ν : ℝ, 8/100 ≤ ν → ν ≤ 4286/10000 →
    Expansion k J ν (↑(s * rosserArithmeticWeight P D u) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
  intro ν hν hν'
  let c (r : Fin (R+1)) (n : ℕ) :=
    (-1:ℝ)^r.val * (∑ d ∈ n.divisors, liftSeed s d * selected u k D r.val P (n/d)).re
  have hh (r : Fin (R+1)) : Expansion k J ν (c r) (2*rosserExpansionCost (2^k) r.val) := by
    have he := (Nat.mul_le_mul_right _ (Nat.add_le_add_right (show r.val ≤ R by omega) 2)).trans hk
    exact (degree_expansion f he hrough (by omega) hν hν' hs hl).scale _
      (by simp [abs_pow])
  have e : Expansion k J ν (↑(s * rosserArithmeticWeight P D u) : ℕ → ℝ) ((1+(k:ℝ))^J) := by
    apply (Expansion.sum c _ hh).transfer
    · rwa [← mul_sum]
    intro n
    rw [convolution_apply]
    simp_rw [rank_expansion f hη hR hp,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    simp only [c,Complex.re_sum,mul_sum]
    refine sum_congr rfl fun d _ => ?_
    rw [show liftSeed s d = (s d : ℂ) from rfl, Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  exact e

end JointTenth.Sort

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pack
open Variance Rates

variable {n m k H L i J : ℕ} {f g : Weight} {x : ℝ}

def keep (p : ℕ → Prop) (f : Weight) : Weight where
  toFun n := if p n then f n else 0
  map_zero' := by simp

lemma keep_ne {p : ℕ → Prop} (hn : keep p f n ≠ 0) : p n ∧ f n ≠ 0 := by
  change (if p n then f n else 0) ≠ 0 at hn
  split at hn <;> simp_all

lemma Small.keep_on (h : Small J f) (p : ℕ → Prop) : Small J (keep p f) := by
  intro n
  change |if p n then f n else 0| ≤ _
  split
  · exact h n
  · rw [abs_zero];positivity

lemma Capped.keep_on (h : Capped H x f) (p : ℕ → Prop) : Capped H x (keep p f) :=
  fun n hn => h n (keep_ne hn).2

lemma Rough.keep_on (h : Rough H f) (p : ℕ → Prop) : Rough H (keep p f) :=
  fun n hn => h n (keep_ne hn).2

def clean (L : ℕ) := keep (Nat.Coprime L)

lemma clean_apply (L : ℕ) (f : Weight) (n : ℕ) :
    clean L f n = if L.Coprime n then f n else 0 := by
  simp [clean,keep]

lemma clean_mul (L : ℕ) (f g : Weight) : clean L (f*g) = clean L f * clean L g := by
  ext n
  rw [clean_apply,ArithmeticFunction.mul_apply,ArithmeticFunction.mul_apply]
  have heq : (if L.Coprime n then ∑ z ∈ n.divisorsAntidiagonal, f z.1*g z.2 else 0) =
      ∑ z ∈ n.divisorsAntidiagonal, if L.Coprime n then f z.1*g z.2 else 0 := by
    by_cases h : L.Coprime n <;> simp [h]
  rw [heq]
  apply sum_congr rfl
  intro z hz
  have he : L.Coprime n ↔ L.Coprime z.1 ∧ L.Coprime z.2 :=
    (Nat.mem_divisorsAntidiagonal.mp hz).1 ▸ Nat.coprime_mul_iff_right
  simp only [clean_apply,he]
  split_ifs <;> simp_all

lemma clean_unit (L : ℕ) (f : Weight) : Unit L (clean L f) :=
  fun _ hn => (keep_ne hn).1

lemma Unit.clean_eq (h : Unit L f) : clean L f = f := by
  ext n
  rw [clean_apply]
  split
  · rfl
  exact (not_not.mp (mt (h n) ‹¬ L.Coprime n›)).symm

def bandIndex (n : ℕ) := Nat.log 2 (n^4)
def slice (i : ℕ) := keep (fun n => bandIndex n = i)

lemma band_le (h : n ≤ 2^k) : bandIndex n ≤ k*4 := by
  have he := Nat.log_mono_right (b:=2) (Nat.pow_le_pow_left h 4)
  rwa [← pow_mul,Nat.log_pow (by decide : 1 < 2)] at he

lemma ratio (hn : 0 < n) (h : bandIndex m = bandIndex n) : 4*m ≤ 5*n := by
  have ht := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (m^4)
  unfold bandIndex at h
  rw [h,pow_succ 2 (Nat.log 2 (n^4))] at ht
  have hd := ht.trans_le (Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2
    (by positivity : n^4 ≠ 0)))
  by_contra! hx
  have hy := Nat.pow_le_pow_left hx.le 4
  rw [mul_pow,mul_pow] at hy
  omega

lemma slice_thin (i : ℕ) (f : Weight) : Thin (slice i f) :=
  fun _ _ hm hn => ratio (pos hn) ((keep_ne hm).1.trans (keep_ne hn).1.symm)

def slabs (k : ℕ) := range (k*4+1)

lemma slice_sum (h : n ≤ 2^k) (f : Weight) :
    (∑ i ∈ slabs k, slice i f n) = f n := by
  rw [slabs,sum_eq_single_of_mem (bandIndex n) (mem_range.mpr (Nat.lt_succ_of_le (band_le h)))]
  · simp [slice,keep]
  intro i _ hi
  simp [slice,keep,Ne.symm hi]

lemma sliced (hs : Small J f) (hc : Capped H x f) (hr : Rough H f)
    (L i : ℕ) : Atom H L J x (slice i (clean L f)) :=
  ⟨(hs.keep_on _).keep_on _,fun _ hn => clean_unit L f _ (keep_ne hn).2,
    (hc.keep_on _).keep_on _,(hr.keep_on _).keep_on _,slice_thin _ _⟩

end JointTenth.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pack
open Variance Rates

variable {k H J L : ℕ} {f g a b : Weight} {p : ℕ → ℝ} {C : ℝ}

lemma atom_one (k L J : ℕ) : Atom (2^k) L J 0 1 := by
  have ho {n : ℕ} (hn : (1:Weight) n ≠ 0) : n = 1 := by
    by_contra h
    exact hn (ArithmeticFunction.one_apply_ne h)
  constructor
  · intro n
    by_cases h : n = 1
    · simp [h]
    rw [ArithmeticFunction.one_apply_ne h,abs_zero];positivity
  · intro n hn
    rw [ho hn]
    exact Nat.coprime_one_right _
  · intro n hn
    rw [ho hn,Nat.cast_one]
    exact r6_unit _
  · intro n hn
    rw [ho hn,WangS1.Split.support_iff]
    exact ⟨by decide,fun p hp he => False.elim (hp.not_dvd_one he)⟩
  · intro n m hn hm
    rw [ho hn,ho hm];norm_num

lemma assess_slice (k : ℕ) (p : ℕ → ℝ) (f g : Weight) :
    assess (2^k) (f*g) p = ∑ i ∈ slabs k, assess (2^k) (f*slice i g) p := by
  unfold assess
  rw [sum_comm (s:=slabs k)]
  refine sum_congr rfl fun n hn => ?_
  rw [← sum_mul,ArithmeticFunction.mul_apply]
  simp_rw [ArithmeticFunction.mul_apply]
  rw [sum_comm (s:=slabs k)]
  apply congrArg (· * p n)
  refine sum_congr rfl fun z hz => ?_
  have hm := (Nat.mem_divisorsAntidiagonal.mp hz).1
  have hpos : 0 < z.1*z.2 := (mem_Icc.mp hn).1.trans_eq hm.symm
  have hb := (Nat.le_mul_of_pos_left z.2 (Nat.pos_of_mul_pos_right hpos)).trans
    (hm.trans_le (mem_Icc.mp hn).2)
  rw [← mul_sum,slice_sum hb]

lemma both_slices (k : ℕ) (p : ℕ → ℝ) (f a b : Weight) :
    assess (2^k) (f*(a*b)) p =
      ∑ i ∈ slabs k, ∑ j ∈ slabs k, assess (2^k) (f*(slice i a*slice j b)) p := by
  rw [mul_comm a b,← mul_assoc,assess_slice]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_assoc,mul_comm b,← mul_assoc,assess_slice]
  exact sum_congr rfl fun j _ => by rw [mul_assoc]

lemma slab_count (h : ∀ i j, |assess (2^k) (f*(slice i a*slice j b)) p| ≤ C) :
    |assess (2^k) (f*(a*b)) p| ≤ ((k:ℝ)*4+1)^2*C := by
  rw [both_slices]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ =>
    (abs_sum_le_sum_abs ..).trans (sum_le_sum fun j _ => h i j)).trans_eq ?_)
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,slabs,card_range]
  push_cast
  ring

end JointTenth.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pack
open Variance Rates

variable {k J L : ℕ} {C ν D : ℝ} {p : ℕ → ℝ} {w : Weight}

def Tested (k L J : ℕ) (ν : ℝ) (p : ℕ → ℝ) (C : ℝ) : Prop :=
  ∀ f a b c : Weight, Packet (2^k) L J ν f a b c →
    |assess (2^k) (f*(a*b*c)) p| ≤ C

lemma Tested.simple (h : Tested k L J ν p C) (hw : Sort.Simple k J ν w) :
    |assess (2^k) (clean L w) p| ≤ ((k:ℝ)*4+1)^2*C := by
  obtain ⟨f,a,b,q,x,y,hl,hf,ha,hb,hq,hx,hy,hra,hrb,rfl⟩ := hw
  rw [clean_mul,clean_mul]
  apply slab_count
  intro i j
  simpa only [mul_one] using h (clean L f) (slice i (clean L a)) (slice j (clean L b)) 1
    ⟨q,x,y,0,hl,hf.keep_on _,clean_unit _ _,hq.keep_on _,
      sliced ha hx hra _ _,sliced hb hy hrb _ _,atom_one _ _ _⟩

lemma Tested.transfer (h : Tested k L J ν p C) (hc : 0 ≤ C)
    (hw : Sort.Expansion k J ν w D) (hu : Unit L w) :
    |assess (2^k) w p| ≤ D*(((k:ℝ)*4+1)^2*C) := by
  obtain ⟨n,b,A,hb,hA,he⟩ := hw
  have hsum (d : ℕ) : w d = ∑ i, b i * clean L (A i) d := by
    by_cases hd : L.Coprime d
    · simpa only [clean_apply,ite_eq_left hd] using he d
    simp [clean_apply,hd,not_not.mp (mt (hu _) hd)]
  have heq : assess (2^k) w p = ∑ i, b i * assess (2^k) (clean L (A i)) p := by
    simp_rw [assess,hsum,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  rw [heq]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => ?_)).trans
    ((sum_mul (s:=univ) (f:=fun i => |b i|) (a:=((k:ℝ)*4+1)^2*C)).ge.trans
    (mul_le_mul_of_nonneg_right hb (by positivity))))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.simple (hA i)) (abs_nonneg _)

end JointTenth.Pack

end
end

section
open Goldbach.Dyadic2k.HighModulus Finset WangS1 WangS1.Phase FIGold Real Filter
open scoped Classical
noncomputable section
namespace JointTenth.Pack
open Variance Rates

open WangSieve

/-- Data supplied by a single Rosser term, including the initial Brun factor. -/
structure Ready (k L J : ℕ) (w : Weight) : Prop where
  unit : Unit L w
  small : Small 1 w
  level : Capped (2^k) (57102/100000) w
  expands : ∀ ν : ℝ, 8/100 ≤ ν → ν ≤ 4286/10000 →
    Sort.Expansion k J ν w ((1+(k:ℝ))^J)

def loss (J a : ℕ) := 2*J+4+a
def save (H a : ℕ) := (H:ℝ)/(Real.log H)^a

theorem k_log :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)*4+1 ≤ (Real.log ((2^k:ℕ):ℝ))^2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (5 / (Real.log 2)^2)
  filter_upwards [hk,eventually_ge_atTop 1] with k h h'
  have he : (1:ℝ) ≤ k := by exact_mod_cast h'
  have hu : 5 ≤ (k:ℝ)*(Real.log 2)^2 := (div_le_iff₀ (by positivity)).mp h
  simp only [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  nlinarith only [he,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg k)]

theorem absorb (J a : ℕ) :
    ∀ᶠ k : ℕ in atTop, (1+(k:ℝ))^J * (((k:ℝ)*4+1)^2*save (2^k) (loss J a)) ≤
      save (2^k) a := by
  filter_upwards [k_log,eventually_ge_atTop 1] with k h hk
  let H := (2^k:ℕ)
  have hl := Real.log_pos (show (1:ℝ) < H from by
    exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : k ≠ 0)))
  have ht : (k:ℝ)*4+1 ≤ (Real.log H)^2 := h
  have hs : 1+(k:ℝ) ≤ (Real.log H)^2 := by linarith
  have hv : 0 ≤ save H (loss J a) := by unfold save;positivity
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hs J)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 2) hv)
    (by positivity) (by positivity)).trans_eq ?_
  change _ = save H a
  unfold save loss
  rw [pow_add,pow_add,pow_mul]
  field_simp

def pay (J a : ℕ) := price J (loss J a)

theorem medium (J P a : ℕ) :
    ∀ᶠ k : ℕ in atTop, let H : ℕ := 2^k
      ∀ L : ℕ, Even L → H ≤ 2*L → L ≤ H →
      ∀ (M N : ℕ) (B A : Weight), Physical H P M N B A → Inside L B A →
      ShortUnits L A → Budget (Index J) (pay J a) H N A → middle H N →
      ∀ w : Weight, Ready k L J w →
      |assess H w (fun i => hbCentered L i (B*A))| ≤ save H a := by
  filter_upwards [packet_estimate J P (loss J a),absorb J a,
    eventually_ge_atTop 1] with k hp ha hk H L he hl hu M N B A hB hi hU hc hN w hw
  have ht : Tested k L J (r6Log H N) (fun i => hbCentered L i (B*A)) (save H (loss J a)) :=
    hp L he hl hu M N B A hB hi hU hc hN
  have hlog : 0 < Real.log H := Real.log_pos (by
    exact_mod_cast (one_lt_pow₀ (by decide : 1 < (2:ℕ)) (by omega : k ≠ 0)))
  exact (ht.transfer (by unfold save;positivity) (hw.expands _ hN.1 hN.2) hw.unit).trans ha

end JointTenth.Pack

end
end
