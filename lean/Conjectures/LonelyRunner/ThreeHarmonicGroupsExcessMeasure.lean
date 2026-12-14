import Mathlib

-- A finite-field rectangle argument for three parallel families in the fibres.
-- The polynomial step uses Lagrange interpolation on the two axes.
-- Developed with OpenAI Codex. Motivation: the three-harmonic-groups task.
noncomputable section
namespace HarmonicGrid
open Finset Polynomial
open scoped Classical

section Field
variable {K : Type} [Field K]

def wt (s : Finset K) (k : ℕ) (x : K) := (Lagrange.basis s id x).coeff k

lemma weights {s : Finset K} {k : ℕ} (hk : k < s.card) {i : ℕ} (hi : i ≤ k) :
    ∑ x ∈ s, wt s k x * x^i = if i = k then 1 else 0 := by
  have h := Lagrange.eq_interpolate (f := (X:K[X])^i) (Set.injOn_id (s : Set K))
    (by rw [degree_X_pow]; exact_mod_cast hi.trans_lt hk)
  have he := congrArg (fun P : K[X] => P.coeff k) h
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,
    coeff_X_pow,eval_X_pow,id_eq] at he
  simpa only [wt,mul_comm,eq_comm] using he.symm

variable {s t : Finset K} {k l : ℕ}

def evalSum (s t : Finset K) (k l : ℕ) (f : K → K → K) (i j : ℕ) : K :=
  ∑ x ∈ s, ∑ y ∈ t, wt s k x * wt t l y * (x^i * y^j) * f x y

def TopTerm (s t : Finset K) (k l n : ℕ) (f : K → K → K) (P : K[X]) :=
  ∀ i j : ℕ, i+j+n ≤ k+l → evalSum s t k l f i j =
    if i+j+n = k+l then (X^i * P).coeff k else 0

lemma startTop (hk : k < s.card) (hl : l < t.card) :
    TopTerm s t k l 0 (fun _ _ => 1) 1 := by
  intro i j hij
  have he : evalSum s t k l (fun _ _ => 1) i j =
      (∑ x ∈ s, wt s k x * x^i) * (∑ y ∈ t, wt t l y * y^j) := by
    rw [evalSum,sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    exact sum_congr rfl (fun y _ => by ring)
  rw [he,mul_one,coeff_X_pow]
  by_cases hi : i < k
  · rw [weights hk hi.le,ite_eq_right hi.ne,zero_mul,ite_eq_right hi.ne']
    simp
  by_cases hj : j < l
  · rw [weights hl hj.le,ite_eq_right hj.ne,mul_zero]
    split_ifs <;> first | rfl | omega
  obtain rfl : i = k := by omega
  obtain rfl : j = l := by omega
  rw [weights hk le_rfl,weights hl le_rfl]
  simp

lemma addFactor {n : ℕ} {f : K → K → K} {P : K[X]}
    (h : TopTerm s t k l n f P) (a b : K) :
    TopTerm s t k l (n+1) (fun x y => (x + a*y - b) * f x y) ((X + C a)*P) := by
  intro i j hij
  have he : evalSum s t k l (fun x y => (x + a*y - b) * f x y) i j =
      evalSum s t k l f (i+1) j + a * evalSum s t k l f i (j+1) - b * evalSum s t k l f i j := by
    unfold evalSum
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl (fun y _ => by ring)
  rw [he,h _ _ (by omega),h _ _ (by omega),h _ _ (by omega),
    show i+1+j+n = i+j+(n+1) by omega,
    show i+(j+1)+n = i+j+(n+1) by omega,
    ite_eq_right (show i+j+n ≠ k+l by omega)]
  split_ifs
  · rw [show X^i * ((X + C a)*P) = X^(i+1)*P + C a * (X^i*P) by ring,
      coeff_add,coeff_C_mul]
    ring
  · ring

lemma addFamily {n : ℕ} {f : K → K → K} {P : K[X]}
    (h : TopTerm s t k l n f P) (a : K) (B : Finset K) :
    TopTerm s t k l (n+B.card) (fun x y => (∏ b ∈ B, (x+a*y-b)) * f x y)
      ((X+C a)^B.card * P) := by
  induction B using Finset.induction_on with
  | empty => simpa using h
  | @insert b B hb ih =>
    simp only [prod_insert hb,card_insert_of_notMem hb,pow_succ',← Nat.add_assoc,mul_assoc]
    exact addFactor ih a b

lemma zero_top {a b : K} {S T B E : Finset K}
    (hc : ∀ x ∈ S, ∀ y ∈ T, x+a*y ∈ B ∨ x+b*y ∈ E)
    (hk : k < S.card) (hl : l < T.card) (he : k+l=B.card+E.card) :
    ((X+C a)^B.card * (X+C b)^E.card).coeff k = 0 := by
  have hz := addFamily (addFamily (startTop hk hl) b E) a B
  have h := hz 0 0 (by omega)
  rw [ite_eq_left (by omega),pow_zero,one_mul,mul_one] at h
  rw [← h,evalSum]
  refine sum_eq_zero fun x hx => sum_eq_zero fun y hy => ?_
  rcases hc x hx y hy with hA|hB
  · simp [prod_eq_zero hA (show x+a*y-(x+a*y) = 0 from sub_self _)]
  · simp [prod_eq_zero hB (show x+b*y-(x+b*y) = 0 from sub_self _)]

def form (a b : K) (m n : ℕ) : K[X] := (X+C a)^m * (X+C b)^n

lemma deriv_power (a : K) (m : ℕ) :
    (X+C a) * derivative ((X+C a)^m) = C (m:K)*(X+C a)^m := by
  cases m with
  | zero => simp
  | succ m =>
    rw [derivative_pow,derivative_add,derivative_X,derivative_C,Nat.add_sub_cancel]
    rw [pow_succ (X+C a) m]
    ring

lemma deriv_identity (a b : K) (m n : ℕ) :
    let P := form a b m n
    X * (X * derivative P) + C (a+b) * (X * derivative P) + C (a*b) * derivative P =
      C ((m+n:ℕ):K) * (X * P) + C ((m:K)*b + n*a) * P := by
  intro P
  unfold P form
  rw [derivative_mul]
  push_cast
  simp only [map_add, map_mul]
  linear_combination (X+C b)*(X+C b)^n * deriv_power a m +
    (X+C a)*(X+C a)^m * deriv_power b n

lemma deriv_gap {a b : K} {m n i : ℕ}
    (hi : (i:K) ≠ ((m+n:ℕ):K))
    (h1 : (form a b m n).coeff (i+1) = 0)
    (h2 : (form a b m n).coeff (i+1+1) = 0) :
    (form a b m n).coeff i = 0 := by
  have hd := congrArg (fun P : K[X] => P.coeff (i+1)) (deriv_identity a b m n)
  have hh (P : K[X]) : (X * derivative P).coeff i = P.coeff i * i := by
    cases i with
    | zero => simp
    | succ j => rw [coeff_X_mul,coeff_derivative,Nat.cast_succ]
  simp only [coeff_add,coeff_C_mul,coeff_X_mul,hh,coeff_derivative,h1,h2,
    zero_mul,mul_zero,add_zero] at hd
  by_contra h
  apply hi
  apply mul_left_cancel₀ h
  linear_combination hd

end Field
section Modular

variable {p : ℕ} [Fact p.Prime]

lemma two_gaps {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    {m n : ℕ} (hp : m+n < p) (i : ℕ) (hi : i ≤ m+n)
    (h0 : (form a b m n).coeff i = 0)
    (h1 : (form a b m n).coeff (i+1) = 0) : False := by
  induction i with
  | zero =>
    rw [coeff_zero_eq_eval_zero,form] at h0
    simp [ha,hb] at h0
  | succ i ih =>
    have hn : (i : ZMod p) ≠ ((m+n:ℕ):ZMod p) := by
      intro h
      have hh := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt (by omega : i < p),ZMod.val_natCast_of_lt hp] at hh
      omega
    exact ih (by omega) (deriv_gap hn h0 h1) h0

lemma rectangle {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (S T B E : Finset (ZMod p)) (hs : S.Nonempty) (ht : T.Nonempty)
    (hc : ∀ x ∈ S, ∀ y ∈ T, x+a*y ∈ B ∨ x+b*y ∈ E) (hp : B.card+E.card < p) :
    S.card+T.card ≤ B.card+E.card+2 := by
  by_contra! hn
  have hS := card_pos.mpr hs
  have hT := card_pos.mpr ht
  let i := B.card+E.card+1-T.card
  have hi : i ≤ B.card+E.card := by unfold i; omega
  by_cases hi0 : i = 0
  · have h := zero_top (k := 0) (l := B.card+E.card) hc hS (by unfold i at hi0;omega) (by omega)
    rw [coeff_zero_eq_eval_zero] at h
    simp [ha,hb] at h
  apply two_gaps ha hb hp i hi
  · exact zero_top (l := B.card+E.card-i) hc (by unfold i;omega) (by unfold i;omega) (by omega)
  · by_cases h : i < B.card+E.card
    · exact zero_top (l := B.card+E.card-(i+1)) hc (by unfold i;omega) (by unfold i;omega) (by omega)
    · apply coeff_eq_zero_of_natDegree_lt
      rw [form]
      exact lt_of_le_of_lt (natDegree_mul_le) (by simp [natDegree_pow]; omega)

lemma rectangle_bound {a b : ZMod p} (ha : a ≠ 0) (hb : b ≠ 0)
    (A B E T : Finset (ZMod p)) (hs : A.card < p) (ht : T.Nonempty)
    (hc : ∀ x, ∀ y ∈ T, x ∈ A ∨ x+a*y ∈ B ∨ x+b*y ∈ E) (hp : B.card+E.card < p) :
    p+T.card ≤ A.card+B.card+E.card+2 := by
  have hr : (Aᶜ : Finset (ZMod p)).card = p-A.card := by rw [card_compl,ZMod.card]
  have hh := rectangle ha hb Aᶜ T B E (card_pos.mp (by omega)) ht
    (fun x hx y hy => (hc x y hy).resolve_left (mem_compl.mp hx)) hp
  omega

lemma finite_bound (h3 : 2 < p)
    (A B E T : Finset (ZMod p)) (ha : A.card < p) (hb : B.card < p) (he : E.card < p)
    (ht : T.Nonempty) (hs : 2*(A.card+B.card+E.card) < 3*p)
    (hc : ∀ x, ∀ y ∈ T, x ∈ A ∨ x+y ∈ B ∨ x+2*y ∈ E) :
    p+T.card ≤ A.card+B.card+E.card+2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h := ZMod.val_natCast_of_lt h3
    push_cast at h
    intro hzero
    rw [hzero,ZMod.val_zero] at h
    omega
  by_cases h : B.card+E.card < p
  · refine rectangle_bound (a := 1) (b := 2) one_ne_zero h2 A B E T ha ht ?_ h
    intro x y hy
    simpa only [one_mul] using hc x y hy
  by_cases h' : A.card+E.card < p
  · have hh := rectangle_bound (a := -1) (b := 1) (by simp) one_ne_zero B A E T hb ht
      (fun x y hy => by
        have hz := hc (x-y) y hy
        rw [sub_add_cancel,show x-y+2*y=x+y by ring] at hz
        rw [neg_one_mul,one_mul,← sub_eq_add_neg]
        tauto) h'
    omega
  have hh := rectangle_bound (a := -2) (b := -1) (neg_ne_zero.mpr h2) (by simp) E A B T he ht
    (fun x y hy => by
      have hz := hc (x-2*y) y hy
      rw [sub_add_cancel,show x-2*y+y=x-y by ring] at hz
      rw [neg_mul,neg_one_mul,← sub_eq_add_neg,← sub_eq_add_neg]
      tauto) (by omega)
  omega
end Modular

open MeasureTheory Filter
open scoped Topology

def unitSeg := Set.Ico (0:ℝ) 1
def size (A : Set ℝ) := volume.real (unitSeg ∩ A)
def repeats (A : Set ℝ) := ∀ (x : ℝ) (n : ℤ), x + n ∈ A ↔ x ∈ A

lemma vseg : volume unitSeg = 1 := by simp [unitSeg,Real.volume_Ico]

lemma average_le {f : ℝ → ℝ} (hi : IntegrableOn f unitSeg) :
    ∃ x, (∫ t in unitSeg, f t) ≤ f x := by
  obtain ⟨x,_,hx⟩ := exists_setAverage_le (by rw [vseg]; simp) (by rw [vseg]; simp) hi
  exact ⟨x,by simpa [setAverage_eq,measureReal_def,vseg] using hx⟩

lemma le_average {f : ℝ → ℝ} (hi : IntegrableOn f unitSeg) :
    ∃ x, f x ≤ ∫ t in unitSeg, f t := by
  obtain ⟨x,_,hx⟩ := exists_le_setAverage (by rw [vseg]; simp) (by rw [vseg]; simp) hi
  exact ⟨x,by simpa [setAverage_eq,measureReal_def,vseg] using hx⟩

lemma arc_int {A : Set ℝ} (hr : repeats A) (hc : IsClosed A) (b : ℝ) :
    (∫ x in unitSeg, A.indicator (fun _ => (1:ℝ)) (x+b)) = size A := by
  let f := A.indicator (fun _ => (1:ℝ))
  have hf : Function.Periodic f 1 := by
    intro t
    have h : t+1 ∈ A ↔ t ∈ A := by simpa using hr t 1
    simp only [f,Set.indicator,h]
  trans ∫ x in unitSeg, f x
  · unfold unitSeg
    rw [integral_Ico_eq_integral_Ioc,integral_Ico_eq_integral_Ioc (f := f),
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    rw [intervalIntegral.integral_comp_add_right f b]
    simpa [add_comm] using hf.intervalIntegral_add_eq b 0
  · unfold f
    rw [setIntegral_indicator hc.measurableSet,setIntegral_const,smul_eq_mul,mul_one,size]

section Grid
variable {p : ℕ} [Fact p.Prime]

def liftR (i : ZMod p) : ℝ := (i.val : ℝ)/p
def sample (p : ℕ) [Fact p.Prime] (A : Set ℝ) (x : ℝ) :=
  (univ : Finset (ZMod p)).filter (fun i => x + liftR i ∈ A)

lemma grid_mean (p : ℕ) [Fact p.Prime] {A : Set ℝ}
    (hr : repeats A) (hc : IsClosed A) (b : ℝ) :
    IntegrableOn (fun x => ((sample p A (x+b)).card:ℝ)) unitSeg ∧
    (∫ x in unitSeg, ((sample p A (x+b)).card:ℝ)) = p * size A := by
  let f := fun (i : ZMod p) (x : ℝ) => A.indicator (fun _ => (1:ℝ)) (x+(b+liftR i))
  have hi (i : ZMod p) : IntegrableOn (f i) unitSeg := by
    have hm : MeasurableSet ((fun x => x+(b+liftR i)) ⁻¹' A) :=
      (hc.preimage (by fun_prop)).measurableSet
    exact (integrableOn_const (C := (1:ℝ)) (by rw [vseg];simp)).indicator hm
  have he : (fun x => ((sample p A (x+b)).card:ℝ)) =
      fun x => ∑ i : ZMod p, f i x := by
    funext x
    rw [sample,← sum_boole]
    simp only [f,Set.indicator,add_assoc]
  rw [he]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [f,arc_int hr hc,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

lemma lift_congr {A : Set ℝ} (hr : repeats A) (x : ℝ) (i : ZMod p) (k : ℤ)
    (hk : (k:ZMod p) = i) :
    x + liftR i ∈ A ↔ x + (k:ℝ)/p ∈ A := by
  have h : ((i.val:ℤ) : ZMod p) = (k:ZMod p) := by
    rw [Int.cast_natCast,ZMod.natCast_zmod_val,hk]
  obtain ⟨n,hn⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h
  have hn' : (k:ℝ) - i.val = (p:ℝ)*n := by exact_mod_cast hn
  have hp := NeZero.pos p
  have e : x + (k:ℝ)/p = x + liftR i + n := by
    unfold liftR
    field_simp
    linarith only [hn']
  rw [e,hr]

lemma gap {A : Set ℝ} (hr : repeats A) (hc : IsClosed A) (hw : size A < 1) :
    ∃ M : ℕ, ∀ (p : ℕ) [Fact p.Prime], M ≤ p → ∀ x : ℝ, (sample p A x).card < p := by
  have hA : A ≠ Set.univ := by
    intro he
    simp [size,he,measureReal_def,vseg] at hw
  obtain ⟨u,hu⟩ := Set.nonempty_compl.mpr hA
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hc.isOpen_compl u hu
  obtain ⟨M,hM⟩ := exists_nat_gt (1/ε)
  refine ⟨M,?_⟩
  intro p inst hp x
  have hp' : 0 < (p:ℝ) := by exact_mod_cast NeZero.pos p
  have hbig := hM.trans_le (show (M:ℝ) ≤ p by exact_mod_cast hp)
  rw [div_lt_iff₀ hε] at hbig
  let k : ℤ := ⌊(u-x)*p⌋
  have hk : x + (k:ℝ)/p ∉ A := by
    apply hball
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have hl : (k:ℝ) ≤ (u-x)*p := Int.floor_le _
    have hh : (u-x)*p < (k:ℝ)+1 := Int.lt_floor_add_one _
    constructor
    · rw [lt_sub_iff_add_lt,← sub_lt_iff_lt_add',lt_div_iff₀ hp']
      linarith only [hh,hbig]
    · rw [sub_lt_iff_lt_add,← lt_sub_iff_add_lt',div_lt_iff₀ hp']
      linarith only [hl,hbig]
  have hm : (k:ZMod p) ∉ sample p A x := fun h =>
    hk ((lift_congr hr x (k:ZMod p) k rfl).mp (mem_filter.mp h).2)
  simpa only [ZMod.card] using card_lt_univ_of_notMem hm

lemma grid_add {A : Set ℝ} (hr : repeats A) (x y : ℝ) (i j : ZMod p) (m : ℕ)
    (h : x + liftR i + m * (y + liftR j) ∈ A) :
    i + m*j ∈ sample p A (x+(m:ℝ)*y) := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [lift_congr hr _ _ ((i.val:ℤ) + (m:ℤ) * j.val) (by push_cast; simp)]
  push_cast
  convert h using 1
  unfold liftR
  ring

end Grid

def overSet (A B E : Set ℝ) := {y : ℝ | ∀ x : ℝ, x ∈ A ∨ x+y ∈ B ∨ x+2*y ∈ E}

lemma over_closed (A B E : Set ℝ) (hb : IsClosed B) (he : IsClosed E) :
    IsClosed (overSet A B E) := by
  have h : overSet A B E = ⋂ x : ℝ, {y : ℝ | x ∈ A ∨ x+y ∈ B ∨ x+2*y ∈ E} := by
    ext; simp only [overSet,Set.mem_ofPred_eq,Set.mem_iInter]
  rw [h]
  apply isClosed_iInter
  intro x
  by_cases hx : x ∈ A
  · simp [hx]
  · simp only [hx,false_or]
    exact (hb.preimage (show Continuous (fun y : ℝ => x+y) by fun_prop)).union
      (he.preimage (show Continuous (fun y : ℝ => x+2*y) by fun_prop))

lemma over_repeats (A B E : Set ℝ) (hb : repeats B) (he : repeats E) :
    repeats (overSet A B E) := by
  intro y k
  simp only [overSet,Set.mem_ofPred_eq]
  refine forall_congr' fun x => ?_
  rw [← add_assoc,hb,show x+2*(y+k) = x+2*y+((2*k:ℤ):ℝ) by push_cast;ring,he]

lemma sample_hi (p : ℕ) [Fact p.Prime] {A : Set ℝ}
    (ha : repeats A) (hA : IsClosed A) :
    ∃ y, (p:ℝ) * size A ≤ ((sample p A y).card:ℝ) := by
  have h := grid_mean p ha hA 0
  simp only [add_zero] at h
  obtain ⟨y,hy⟩ := average_le h.1
  rw [h.2] at hy
  exact ⟨y,hy⟩

lemma sample_lo (p : ℕ) [Fact p.Prime] {A B E : Set ℝ}
    (ha : repeats A) (hb : repeats B) (he : repeats E)
    (hA : IsClosed A) (hB : IsClosed B) (hE : IsClosed E) (y : ℝ) :
    ∃ x, ((sample p A x).card:ℝ) + (sample p B (x+y)).card +
      (sample p E (x+2*y)).card ≤ p * (size A + size B + size E) := by
  have a := grid_mean p ha hA 0
  have b := grid_mean p hb hB y
  have e := grid_mean p he hE (2*y)
  simp only [add_zero] at a
  obtain ⟨x,hx⟩ := le_average ((a.1.add b.1).add e.1)
  refine ⟨x,?_⟩
  simp only [Pi.add_apply] at hx
  have h : IntegrableOn (fun t => ((sample p A t).card:ℝ) + (sample p B (t+y)).card)
      unitSeg := a.1.add b.1
  rw [integral_add h e.1,integral_add a.1 b.1,a.2,b.2,e.2] at hx
  linarith only [hx]

lemma sample_cover (p : ℕ) [Fact p.Prime] {A B E : Set ℝ}
    (hb : repeats B) (he : repeats E) (x y : ℝ) :
    ∀ i : ZMod p, ∀ j ∈ sample p (overSet A B E) y,
      i ∈ sample p A x ∨ i+j ∈ sample p B (x+y) ∨ i+2*j ∈ sample p E (x+2*y) := by
  intro i j hj
  rcases (mem_filter.mp hj).2 (x+liftR i) with h|h|h
  · exact Or.inl (mem_filter.mpr ⟨mem_univ _,h⟩)
  · right; left
    simpa only [Nat.cast_one,one_mul] using
      grid_add hb x y i j 1 (by simpa using h)
  · right; right
    simpa using grid_add he x y i j 2 (by simpa using h)

-- The loss of two grid points disappears as the auxiliary prime grows.
theorem circle (A B E : Set ℝ) (ha : repeats A) (hb : repeats B) (he : repeats E)
    (hA : IsClosed A) (hB : IsClosed B) (hE : IsClosed E)
    (a1 : size A < 1) (b1 : size B < 1) (e1 : size E < 1)
    (hlo : 1 < size A + size B + size E) (hhi : size A + size B + size E < 3/2) :
    size (overSet A B E) ≤ size A + size B + size E - 1 := by
  let W := size A + size B + size E
  let D := overSet A B E
  by_contra! bad
  have hδ : 0 < size D - (W-1) := sub_pos.mpr bad
  obtain ⟨a,hu⟩ := gap ha hA a1
  obtain ⟨b,hv⟩ := gap hb hB b1
  obtain ⟨c,hw⟩ := gap he hE e1
  obtain ⟨m,hm⟩ := exists_nat_gt (2/(size D-(W-1)))
  obtain ⟨p,hp,hpr⟩ := Nat.exists_infinite_primes (m+a+b+c+3)
  let _ : Fact p.Prime := ⟨hpr⟩
  have hp0 : (0:ℝ) < p := by exact_mod_cast hpr.pos
  have hbig := (div_lt_iff₀ hδ).mp (hm.trans_le (show (m:ℝ) ≤ (p:ℝ) by exact_mod_cast (show m ≤ p by omega)))
  obtain ⟨y,hy⟩ := sample_hi p (over_repeats A B E hb he) (over_closed A B E hB hE)
  obtain ⟨x,hx⟩ := sample_lo p ha hb he hA hB hE y
  let U := sample p A x
  let V := sample p B (x+y)
  let Z := sample p E (x+2*y)
  let T := sample p D y
  change (p:ℝ) * size D ≤ T.card at hy
  change (U.card:ℝ) + V.card + Z.card ≤ p*W at hx
  have hpos : 0 < size D := by change 1 < W at hlo; linarith
  have ht : T.Nonempty := card_pos.mp (by exact_mod_cast (mul_pos hp0 hpos).trans_le hy)
  have hs : 2*(U.card+V.card+Z.card) < 3*p := by
    have hh : (2:ℝ)*((U.card:ℝ)+V.card+Z.card) < 3*p := by
      change W < 3/2 at hhi
      linarith only [hx,mul_lt_mul_of_pos_left hhi hp0]
    exact_mod_cast hh
  have hd := finite_bound (by omega : 2 < p) U V Z T (hu p (by omega) _)
    (hv p (by omega) _) (hw p (by omega) _) ht hs (sample_cover p hb he x y)
  have hr : (p:ℝ)+T.card ≤ (U.card:ℝ)+V.card+Z.card+2 := by exact_mod_cast hd
  linarith only [hr,hbig,hx,hy]

def radius (x : ℝ) := min (Int.fract x) (1 - Int.fract x)

lemma rad_cont : Continuous radius := by
  have h (x y : ℝ) : radius x - radius y ≤ |x-y| := by
    unfold radius
    rw [← abs_sub_round_eq_min,← abs_sub_round_eq_min]
    linarith only [round_le x (round y),abs_sub_le x y (round y:ℝ)]
  refine Metric.continuous_iff.mpr fun y ε he => ⟨ε,he,fun x hx => ?_⟩
  rw [Real.dist_eq] at hx ⊢
  exact lt_of_le_of_lt (abs_le.mpr ⟨by linarith only [h y x,abs_sub_comm x y],h x y⟩) hx

def groupSet (G : Finset ℕ) (δ : ℕ → ℝ) := {x : ℝ | ∃ r ∈ G, radius (r*x) ≤ δ r}

lemma group_closed (G : Finset ℕ) (δ : ℕ → ℝ) : IsClosed (groupSet G δ) := by
  have h : groupSet G δ = ⋃ r ∈ G, {x : ℝ | radius (r*x) ≤ δ r} := by
    ext; simp only [groupSet,Set.mem_ofPred_eq,Set.mem_iUnion,exists_prop]
  rw [h]
  exact isClosed_biUnion_finset (fun r _ => isClosed_le
    (rad_cont.comp (continuous_const.mul continuous_id)) continuous_const)

lemma group_per (G : Finset ℕ) (δ : ℕ → ℝ) : repeats (groupSet G δ) := by
  intro x k
  unfold groupSet
  simp only [Set.mem_ofPred_eq]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  rw [show (r:ℝ)*(x+k)= r*x+(((r:ℤ)*k:ℤ):ℝ) by push_cast;ring]
  simp only [radius,Int.fract_add_intCast]

lemma in_over {A : Fin 3 → Set ℝ} (h : ∀ j, repeats (A j)) (y : ℝ) :
    (∀ x ∈ unitSeg, ∃ j : Fin 3, x+(j.val:ℝ)*y ∈ A j) ↔
      y ∈ overSet (A 0) (A 1) (A 2) := by
  constructor
  · intro ht x
    obtain ⟨j,hj⟩ := ht (Int.fract x) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    have hx : x+(j.val:ℝ)*y ∈ A j := by
      have hg := (h j (Int.fract x + (j.val:ℝ)*y) ⌊x⌋).mpr hj
      rwa [add_right_comm,Int.fract_add_floor] at hg
    fin_cases j
    · left; simpa using hx
    · right;left;simpa using hx
    · right;right;simpa using hx
  · intro hh x _
    rcases hh x with ha|hb|he
    · exact ⟨0,by simpa using ha⟩
    · exact ⟨1,by simpa using hb⟩
    · exact ⟨2,by simpa using he⟩

end HarmonicGrid
end

open HarmonicGrid MeasureTheory

theorem Conjectures.LonelyRunner.ThreeHarmonicGroupsExcessMeasure : (by
  classical
  exact
    let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
    ∀ N p : ℕ, 20 ≤ N → p.Prime → N ^ 2 < p →
    let c := 2 * N / 5
    ∀ G : Fin 3 → Finset ℕ, (∀ j, (G j).Nonempty) →
    (∀ j, ∀ r ∈ G j, 0 < r ∧ r < p) → (∑ j, (G j).card) = N - 1 - c →
    let I := Set.Ico (0 : ℝ) 1
    let bad := fun (j : Fin 3) (x : ℝ) =>
      ∃ r ∈ G j, ρ ((r : ℝ) * x) ≤ 1 / (N : ℝ) + r / (2 * (p : ℝ))
    let vol := fun S : Set ℝ => (MeasureTheory.volume S).toReal
    let w := fun j => vol {x ∈ I | bad j x}
    let W := ∑ j, w j
    (∀ j, w j < 1) → 1 < W → W - 1 < 1 - 2 * (c : ℝ) / N →
    vol {y ∈ I | ∀ x ∈ I, ∃ j : Fin 3, bad j (x + (j.val : ℝ) * y)} ≤ W - 1) := by
  classical
  intro ρ N p hn _ _ c G _ _ _ I bad vol w W hw hlo hhi
  let δ := fun r : ℕ => 1 / (N:ℝ) + (r:ℝ)/(2*p)
  let A := fun j : Fin 3 => groupSet (G j) δ
  have hp (j : Fin 3) : repeats (A j) := group_per _ _
  have hc (j : Fin 3) : IsClosed (A j) := group_closed _ _
  have hs : W = size (A 0) + size (A 1) + size (A 2) := Fin.sum_univ_three w
  have hN : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hq : (1:ℝ)/2 ≤ 2*c / (N:ℝ) := by
    rw [le_div_iff₀ hN]
    have h : (N:ℝ) ≤ 4*(c:ℝ) := by exact_mod_cast (show N ≤ 4*c by unfold c;omega)
    linarith
  have htop : W < 3/2 := by linarith
  have eq : {y ∈ I | ∀ x ∈ I, ∃ j : Fin 3, bad j (x+(j.val:ℝ)*y)} =
      unitSeg ∩ overSet (A 0) (A 1) (A 2) := by
    ext y
    exact and_congr_right fun _ => in_over hp y
  rw [eq,hs]
  exact circle (A 0) (A 1) (A 2) (hp 0) (hp 1) (hp 2) (hc 0) (hc 1) (hc 2)
    (hw 0) (hw 1) (hw 2) (by rwa [← hs]) (by rwa [← hs])
