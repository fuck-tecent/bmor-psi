import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Push
import Mathlib.Tactic.Bound

namespace PairSigns
open Finset
open scoped BigOperators
noncomputable section

def wave (j : ℕ) (t : ℝ) : ℂ := Complex.exp (2*Real.pi*Complex.I*j*t)
def paired (m : ℕ) (e : ℕ → ℝ) := ∀ i ∈ Finset.Icc 1 m,
     (e (2*i-1)=1 ∨ e (2*i-1)= -1) ∧ e (2*i)= -e (2*i-1)
def val (m : ℕ) (n : ℕ → ℕ) (a : ℕ → ℂ) (e : ℕ → ℝ) (t : ℝ) :=
     ‖∑ j ∈ Finset.Icc 1 (2*m), (e j:ℂ)*a j*wave (n j) t‖

theorem wave_norm (j : ℕ) (t : ℝ) : ‖wave j t‖ = 1 := by
  rw [wave, Complex.norm_exp]
  simp [Complex.mul_re, Complex.mul_im]

/- Product estimate for the real exponential moment of a sign sum. -/
open scoped Classical in
theorem signMGF {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, |a i| ≤ 1) (w : ℝ) :
    (∑ e : ι → Bool, Real.exp (w * ∑ i, (if e i then 1 else (-1:ℝ))*a i)) ≤
      (Fintype.card (ι → Bool):ℝ) * Real.exp (Fintype.card ι * w^2/2) := by
  let f : ι → Bool → ℝ := fun i b => Real.exp (w * ((if b then 1 else (-1:ℝ))*a i))
  have hbound (i : ι) : (∑ b : Bool, f i b) ≤ 2 * Real.exp (w^2/2) := by
    have hsq : (a i)^2 ≤ 1 := by
      simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg (a i)) (ha i) 2
    have harg : (w*a i)^2/2 ≤ w^2/2 := by
      rw [mul_pow]
      linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg w)]
    have hc := (Real.cosh_le_exp_half_sq (w*a i)).trans (Real.exp_le_exp.mpr harg)
    rw [Real.cosh_eq] at hc
    rw [Fintype.sum_bool]
    change Real.exp (w*(1*a i)) + Real.exp (w*((-1)*a i)) ≤ _
    rw [one_mul, neg_one_mul, mul_neg]
    linarith only [hc]
  calc
    _ = ∏ i, ∑ b : Bool, f i b := by
      rw [Fintype.prod_sum (κ := fun _ : ι => Bool) f]
      refine Finset.sum_congr rfl ?_
      intro e _
      simp only [Finset.mul_sum, Real.exp_sum, f]
    _ ≤ ∏ _i : ι, 2 * Real.exp (w^2/2) := by
      refine Finset.prod_le_prod₀ ?_ (fun i _ => hbound i)
      exact fun i _ => Finset.sum_nonneg fun b _ => (Real.exp_pos _).le
    _ = _ := by
      simp only [Finset.prod_const, Finset.card_univ, mul_pow, Fintype.card_fun,
        Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat, ← Real.exp_nat_mul, mul_div_assoc]

/- An integer label records the side and distance from the central interval. -/
def spin (b : Bool) : ℝ := if b then 1 else -1

def response {I : Type} [Fintype I] (a : I → ℝ) (e : I → Bool) : ℝ :=
  ∑ i, spin (e i) * a i

def bucket (D x : ℝ) : ℕ :=
  if 0 ≤ x then 2 * ⌊x/D⌋₊ else 2 * ⌊-x/D⌋₊ - 1

theorem bucket_close {x y D : ℝ} (hd : 0 < D) (h : bucket D x = bucket D y) :
    |(x-y)/2| ≤ D := by
  have bound (z : ℝ) (hz : 0 ≤ z) :
      (⌊z/D⌋₊:ℝ)*D ≤ z ∧ z < ((⌊z/D⌋₊:ℝ)+1)*D :=
    ⟨(le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hz hd.le)),
     (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)⟩
  unfold bucket at h
  split_ifs at h with hx hy hy
  · have eq : ⌊x/D⌋₊ = ⌊y/D⌋₊ := by omega
    have b := bound x hx
    rw [eq] at b
    exact abs_le.mpr ⟨by linarith [(bound y hy).1, (bound y hy).2],
      by linarith [(bound y hy).1, (bound y hy).2]⟩
  · have b := (bound x hx).2
    have c := (bound (-y) (by linarith)).2
    rw [show ⌊x/D⌋₊ = 0 by omega, Nat.cast_zero] at b
    rw [show ⌊-y/D⌋₊ = 0 by omega, Nat.cast_zero] at c
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have b := (bound (-x) (by linarith)).2
    have c := (bound y hy).2
    rw [show ⌊-x/D⌋₊ = 0 by omega, Nat.cast_zero] at b
    rw [show ⌊y/D⌋₊ = 0 by omega, Nat.cast_zero] at c
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · have eq : ⌊-x/D⌋₊ = ⌊-y/D⌋₊ := by omega
    obtain ⟨bx,cx⟩ := bound (-x) (by linarith)
    obtain ⟨by',cy⟩ := bound (-y) (by linarith)
    rw [eq] at bx cx
    exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem bucket_pay {D l : ℝ} (hd : 0 < D) (hl : 1 ≤ l*D) (x : ℝ) :
    (bucket D x:ℝ) ≤ 2 * Real.exp (-(l*D)) * (Real.exp (l*x) + Real.exp (-l*x)) := by
  have single (z : ℝ) (hz : 0 ≤ z) :
      (⌊z/D⌋₊:ℝ) ≤ Real.exp (-(l*D)) * Real.exp (l*z) := by
    rw [← Real.exp_add]
    by_cases hm : ⌊z/D⌋₊ = 0
    · rw [hm,Nat.cast_zero]; exact (Real.exp_pos _).le
    have hm1 : (1:ℝ) ≤ ⌊z/D⌋₊ := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
    have hle := (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg hz hd.le))
    have hp : 0 ≤ l := by nlinarith
    have h₁ := mul_le_mul_of_nonneg_left hle hp
    have h₂ := mul_nonneg (sub_nonneg.mpr hm1) (sub_nonneg.mpr hl)
    linarith [Real.add_one_le_exp (-(l*D)+l*z)]
  unfold bucket
  split
  · rename_i hx
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_add]
    exact (show 2*(⌊x/D⌋₊:ℝ) ≤ 2 * Real.exp (-(l*D)) * Real.exp (l*x) by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (single x hx) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  · rename_i hx
    have hh := single (-x) (by linarith)
    rw [show l * -x = -l * x by ring] at hh
    have hle : (↑(2*⌊-x/D⌋₊-1) : ℝ) ≤ 2*(⌊-x/D⌋₊:ℝ) := by
      exact_mod_cast (Nat.sub_le (2*⌊-x/D⌋₊) 1)
    rw [mul_add]
    refine hle.trans (le_add_of_nonneg_of_le (by positivity) ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)

open scoped Classical in
theorem rowCost {I : Type} [Fintype I] (a : I → ℝ) (ha : ∀ i, |a i| ≤ 1)
    {A D : ℝ} (hA : 2 ≤ A) (hr : 0 < (Fintype.card I:ℝ))
    (hd : 0 < D) (hD : D^2 = 16 * Fintype.card I * A) :
    A * (∑ e : I → Bool, (bucket D (response a e):ℝ)) ≤
    (Fintype.card (I → Bool):ℝ) * Real.exp (-A) := by
  classical
  let r : ℝ := Fintype.card I
  let l := D/r
  let n : ℝ := Fintype.card (I → Bool)
  have hr' : 0 < r := hr
  change D^2 = 16*r*A at hD
  have h₁ : l*D = 16*A := by
    unfold l
    field_simp
    linarith
  have h₂ : r*l^2/2 = 8*A := by
    unfold l
    field_simp
    linarith
  have mg (c : ℝ) : (∑ e, Real.exp (c * response a e)) ≤ n * Real.exp (r*c^2/2) :=
    signMGF a ha c
  have hu := Finset.sum_le_sum (s := (Finset.univ : Finset (I → Bool)))
    (fun e _ => bucket_pay hd (show 1 ≤ l*D by linarith) (response a e))
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hu
  have hm := mg l
  have hn := mg (-l)
  rw [neg_sq] at hn
  have h3 := hu.trans (mul_le_mul_of_nonneg_left (add_le_add hm hn) (by positivity))
  rw [h₁,h₂] at h3
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hex : 4*A ≤ Real.exp (7*A) := by linarith [Real.add_one_le_exp (7*A)]
  calc
    _ ≤ A * (2 * Real.exp (-(16*A)) * (n * Real.exp (8*A) + n * Real.exp (8*A))) :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    _ = n * (4*A * Real.exp (-8*A)) := by
      rw [show -8*A = -(16*A)+8*A by ring, Real.exp_add]
      ring
    _ ≤ n * (Real.exp (7*A)*Real.exp (-8*A)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hex (Real.exp_pos _).le) hn0
    _ = _ := by rw [← Real.exp_add, show 7*A + -8*A = -A by ring]

/- Compare the total exponential weight of codes with the weight of the sign cube. -/
private theorem oppBucketGeom (q : ℝ) (hq : 0 ≤ q) (hsmall : 2*q ≤ 1) (K : ℕ) :
    (∑ i ∈ Finset.range K, q^i) ≤ Real.exp (2*q) := by
  refine le_trans ?_ (Real.add_one_le_exp (2*q))
  induction K with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty]
    linarith
  | succ K ih =>
    rw [Finset.sum_range_succ']
    simp only [pow_succ, pow_zero, ← Finset.sum_mul]
    linarith only [mul_le_mul_of_nonneg_right ih hq, mul_le_mul_of_nonneg_right hsmall hq]

open scoped Classical in
private theorem oppBucketWeight {J : Type} [Fintype J] (A : ℝ) (hA : 2 ≤ A) (K : ℕ) :
    (∑ k ∈ Fintype.piFinset (δ := fun _ : J => ℕ) (fun _ => Finset.range K),
      Real.exp (-A * ∑ j, (k j : ℝ))) ≤
    Real.exp (2 * ((Fintype.card J : ℝ) * Real.exp (-A))) := by
  let q := Real.exp (-A)
  have hq : 0 ≤ q := (Real.exp_pos _).le
  have hs : 2*q ≤ 1 := by
    have h : 2 ≤ Real.exp A := by linarith only [hA, Real.add_one_le_exp A]
    have h' := mul_le_mul_of_nonneg_right h hq
    have he : Real.exp A * q = 1 := by
      unfold q
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    exact h'.trans he.le
  let T := Fintype.piFinset (δ := fun _ : J => ℕ) (fun _ => Finset.range K)
  calc
    _ = ∑ k ∈ T, ∏ j, q^(k j) := by
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl ?_
      intro j _
      unfold q
      rw [mul_comm, Real.exp_nat_mul]
    _ = (∑ i ∈ Finset.range K, q^i) ^ Fintype.card J := by
      unfold T
      rw [Finset.sum_prod_piFinset (Finset.range K) (fun (_ : J) (i : ℕ) => q^i)]
      simp only [Finset.prod_const, Finset.card_univ]
    _ ≤ Real.exp (2*q) ^ Fintype.card J :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun i _ => pow_nonneg hq i)
        (oppBucketGeom q hq hs K) _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      unfold q
      congr 1
      ring

open scoped Classical in
theorem largeFiber {E J : Type} [Fintype E] [Fintype J] [Nonempty E]
    (code : E → J → ℕ) (A r : ℝ) (hr : 0 < r) (hA : 2 ≤ A)
    (hq : (Fintype.card J:ℝ) * Real.exp (-A) = r/64)
    (hbudget : A * (∑ e, ∑ j, (code e j:ℝ)) ≤ (Fintype.card E:ℝ) * (r/64)) :
    ∃ e, (Fintype.card E:ℝ) * Real.exp (-r/8) <
      (((Finset.univ : Finset E).filter (fun y => code y = code e)).card : ℝ) := by
  let N : ℝ := Fintype.card E
  have hN : 0 < N := by
    unfold N
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card E)
  let W := fun k : J → ℕ => Real.exp (-A * ∑ j, (k j : ℝ))
  have hlower : N ≤ Real.exp (r/64) * ∑ e, W (code e) := by
    calc
      _ ≤ ∑ e, (r/64 + -A * (∑ j, (code e j : ℝ)) + 1) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul, ← Finset.mul_sum]
        unfold N
        linarith only [hbudget]
      _ ≤ _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro e _
        unfold W
        rw [← Real.exp_add]
        exact Real.add_one_le_exp _
  let K := (∑ e, ∑ j, code e j) + 1
  let T := Fintype.piFinset (δ := fun _ : J => ℕ) (fun _ => Finset.range K)
  have hm : ∀ e ∈ (Finset.univ : Finset E), code e ∈ T := by
    intro e he
    apply Fintype.mem_piFinset.mpr
    intro j
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    calc
      code e j ≤ ∑ i, code e i :=
        Finset.single_le_sum (f := code e) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      _ ≤ ∑ y, ∑ i, code y i :=
        Finset.single_le_sum (f := fun y => ∑ i, code y i) (fun _ _ => Nat.zero_le _) he
  have htotal : (∑ k ∈ T, W k) ≤ Real.exp (2 * (r/64)) := by
    have h := oppBucketWeight (J := J) A hA K
    rw [hq] at h
    exact h
  by_contra! hall
  have hf (k : J → ℕ) :
      (((Finset.univ : Finset E).filter (fun y => code y = k)).card : ℝ) ≤
        N * Real.exp (-r/8) := by
    by_cases hk : ∃ e, code e = k
    · obtain ⟨e,rfl⟩ := hk
      exact hall e
    · have hempty : (Finset.univ : Finset E).filter (fun y => code y = k) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro e he
        exact hk ⟨e,(Finset.mem_filter.mp he).2⟩
      rw [hempty, Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hN.le (Real.exp_pos _).le
  have hupper : (∑ e, W (code e)) ≤ N * Real.exp (-r/8) * Real.exp (2 * (r/64)) := by
    calc
      _ = ∑ k ∈ T, ∑ _e ∈ (Finset.univ : Finset E).filter (fun y => code y = k),
            W k := (Finset.sum_fiberwise_of_maps_to' (g := code) hm W).symm
      _ ≤ N * Real.exp (-r/8) * ∑ k ∈ T, W k := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum ?_
        intro k _
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hf k) (Real.exp_pos _).le
      _ ≤ _ := mul_le_mul_of_nonneg_left htotal (mul_nonneg hN.le (Real.exp_pos _).le)
  apply (lt_irrefl N)
  calc
    N ≤ Real.exp (r/64) * ∑ e, W (code e) := hlower
    _ ≤ Real.exp (r/64) * (N * Real.exp (-r/8) * Real.exp (2 * (r/64))) :=
      mul_le_mul_of_nonneg_left hupper (Real.exp_pos _).le
    _ = N * Real.exp (r/64 + (-r/8 + 2 * (r/64))) := by
      rw [Real.exp_add, Real.exp_add]
      ring
    _ < N := by
      have hlt := Real.exp_lt_one_iff.mpr (show r/64 + (-r/8 + 2 * (r/64)) < 0 by linarith)
      simpa only [mul_one] using mul_lt_mul_of_pos_left hlt hN

/- Find two distant sign vectors in a common fiber, then color the coordinates on which they differ. -/
theorem fiber_pair {I J : Type} [Fintype I] [Fintype J] (a : J → I → ℝ)
    (ha : ∀ j i, |a j i| ≤ 1) {A D : ℝ} (hA : 2 ≤ A)
    (hr : 0 < (Fintype.card I:ℝ)) (hd : 0 < D) (hD : D^2 = 16 * Fintype.card I * A)
    (hq : (Fintype.card J:ℝ) * Real.exp (-A) = (Fintype.card I:ℝ)/64) :
    ∃ e f : I → Bool, response (fun i => spin (e i)) f < (Fintype.card I:ℝ)/2 ∧
    ∀ j, |(response (a j) e - response (a j) f)/2| ≤ D := by
  classical
  let code := fun (e : I → Bool) (j : J) => bucket D (response (a j) e)
  have budget : A * (∑ e, ∑ j, (code e j:ℝ)) ≤
      (Fintype.card (I → Bool):ℝ) * ((Fintype.card I:ℝ)/64) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hb := Finset.sum_le_sum (s := (Finset.univ : Finset J))
      (fun j _ => rowCost (a j) (ha j) hA hr hd hD)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hb
    refine hb.trans ?_
    rw [← hq]
    exact le_of_eq (by ring)
  obtain ⟨e,he⟩ := largeFiber code A _ hr hA hq budget
  let T := (Finset.univ : Finset (I → Bool)).filter (fun f => code f = code e)
  let b := fun i => spin (e i)
  let r : ℝ := Fintype.card I
  let N : ℝ := Fintype.card (I → Bool)
  have hb (i : I) : |b i| ≤ 1 := by unfold b spin; split <;> norm_num
  have mg : (∑ f, Real.exp ((1/2:ℝ)*response b f)) ≤ N * Real.exp (r/8) := by
    have h := signMGF b hb (1/2)
    rw [show (Fintype.card I:ℝ) * (1/2:ℝ)^2 / 2 = r/8 by unfold r; ring] at h
    exact h
  have far : ∃ f ∈ T, response b f < r/2 := by
    by_contra! near
    have hlow : (T.card:ℝ) * Real.exp (r/4) ≤ ∑ f, Real.exp ((1/2:ℝ)*response b f) := by
      calc
        _ = ∑ _f ∈ T, Real.exp (r/4) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ f ∈ T, Real.exp ((1/2:ℝ)*response b f) :=
          Finset.sum_le_sum (fun f hf => Real.exp_le_exp.mpr (by linarith [near f hf]))
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ T)
          (fun _ _ _ => (Real.exp_pos _).le)
    have hh : N * Real.exp (-r/8) < (T.card:ℝ) := he
    have bad := (mul_lt_mul_of_pos_right hh (Real.exp_pos (r/4))).trans_le (hlow.trans mg)
    rw [mul_assoc, ← Real.exp_add, show -r/8+r/4=r/8 by ring] at bad
    exact lt_irrefl _ bad
  obtain ⟨f,hf,hh⟩ := far
  refine ⟨e,f,hh,fun j => bucket_close hd ?_⟩
  exact congrFun (Finset.mem_filter.mp hf).2.symm j

def unroll (S : Finset ℕ) (e : ↥S → Bool) (i : ℕ) : Bool :=
  if hi : i ∈ S then e ⟨i,hi⟩ else false

theorem unroll_sum (S : Finset ℕ) (a : ℕ → ℝ) (e : ↥S → Bool) :
    (∑ i ∈ S, spin (unroll S e i)*a i) = response (fun i : ↥S => a i.val) e := by
  rw [← Finset.sum_attach]
  unfold response
  apply Finset.sum_congr (show S.attach = Finset.univ from rfl)
  intro i _
  simp [unroll,i.property]

theorem paintStep {J : Type} [Fintype J] (S : Finset ℕ) (a : J → ℕ → ℝ)
    (ha : ∀ j, ∀ i ∈ S, |a j i| ≤ 1) {A D : ℝ} (hA : 2 ≤ A)
    (hr : 0 < (S.card:ℝ)) (hd : 0 < D) (hD : D^2 = 16 * S.card * A)
    (hq : (Fintype.card J:ℝ) * Real.exp (-A) = (S.card:ℝ)/64) :
    ∃ (T : Finset ℕ) (c : ℕ → ℝ), T ⊆ S ∧ 4*T.card < 3*S.card ∧
    (∀ i, (i ∈ T → c i = 0) ∧ (i ∈ S → i ∉ T → c i = 1 ∨ c i = -1)) ∧
    ∀ j, |∑ i ∈ S, c i * a j i| ≤ D := by
  classical
  have hc : Fintype.card ↥S = S.card := Fintype.card_coe S
  obtain ⟨e,f,far,close⟩ := fiber_pair (fun j (i : ↥S) => a j i.val)
    (fun j i => ha j i.val i.property) hA (by rw [hc]; exact hr) hd
    (by rw [hc]; exact hD) (by rw [hc]; exact hq)
  let T := S.filter fun i => unroll S e i = unroll S f i
  let c := fun i => (spin (unroll S e i)-spin (unroll S f i))/2
  refine ⟨T,c,Finset.filter_subset _ _,?_,?_,?_⟩
  · have hrow : response (fun i => spin (e i)) f =
        ∑ i ∈ S, ((if unroll S e i = unroll S f i then (2:ℝ) else 0)-1) := by
      trans ∑ i ∈ S, spin (unroll S f i) * spin (unroll S e i)
      · rw [unroll_sum]
        simp [unroll]
      · apply Finset.sum_congr rfl
        intro i _
        unfold spin
        cases unroll S e i <;> cases unroll S f i <;> norm_num
    rw [hrow, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const,
      Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hc] at far
    have hh : 4 * (T.card:ℝ) < 3 * S.card := by unfold T; linarith
    exact_mod_cast hh
  · intro i
    constructor
    · intro hi
      unfold c
      rw [(Finset.mem_filter.mp hi).2]
      ring
    · intro hi hn
      have hne : unroll S e i ≠ unroll S f i := fun he => hn (Finset.mem_filter.mpr ⟨hi,he⟩)
      unfold c spin
      cases h₁ : unroll S e i <;> cases h₂ : unroll S f i
      · exact (hne (h₁.trans h₂.symm)).elim
      · norm_num
      · norm_num
      · exact (hne (h₁.trans h₂.symm)).elim
  · intro j
    have hh := close j
    rw [← unroll_sum S (a j) e, ← unroll_sum S (a j) f, ← Finset.sum_sub_distrib,
      Finset.sum_div] at hh
    convert hh using 2
    apply Finset.sum_congr rfl
    intro i _
    unfold c
    ring

/- The undecided set shrinks by a factor of at least four thirds at each step. -/
theorem logLevel {r d : ℝ} (hr : 0 < r) (hd : r ≤ d) :
    2 ≤ Real.log (64*d/r) ∧ d * Real.exp (-Real.log (64*d/r)) = r/64 := by
  have pd := hr.trans_le hd
  have h : 64 ≤ 64*d/r := (le_div_iff₀ hr).mpr (by linarith)
  constructor
  · have hl := Real.log_le_log (show (0:ℝ) < 64 by norm_num) h
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow] at hl
    have hh := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at hh
    norm_num at hl hh
    linarith
  · rw [Real.exp_neg, Real.exp_log (by positivity)]
    field_simp

theorem smallerLevel {v r d : ℝ} (hv : 0 ≤ v) (hr : 0 < r)
    (hd : r ≤ d) (hs : 4*v ≤ 3*r) :
    4 * Real.sqrt (r * Real.log (64*d/r)) + 64 * Real.sqrt (v * Real.log (64*d/v)) ≤
      64 * Real.sqrt (r * Real.log (64*d/r)) := by
  have hA := (logLevel hr hd).1
  have pos : 0 ≤ r * Real.log (64*d/r) := mul_nonneg hr.le (by linarith)
  by_cases vz : v = 0
  · rw [vz, zero_mul, Real.sqrt_zero]
    linarith [Real.sqrt_nonneg (r * Real.log (64*d/r))]
  have vp : 0 < v := lt_of_le_of_ne hv (Ne.symm vz)
  have pd := hr.trans_le hd
  have hL : Real.log (64*d/v) ≤ Real.log (64*d/r) + (r/v-1) := by
    rw [show 64*d/v = (64*d/r)*(r/v) by field_simp,
      Real.log_mul (by positivity) (by positivity)]
    exact add_le_add_right (Real.log_le_sub_one_of_pos (by positivity)) _
  have hU := mul_le_mul_of_nonneg_left hL hv
  rw [mul_add, mul_sub, mul_div_cancel₀ _ vp.ne', mul_one] at hU
  have hb : v * Real.log (64*d/v) ≤ (15/16:ℝ)^2 * (r * Real.log (64*d/r)) := by
    have hc := mul_nonneg (sub_nonneg.mpr hs)
      (show 0 ≤ Real.log (64*d/r)-1 by linarith)
    have he := mul_le_mul_of_nonneg_left hA hr.le
    linarith
  have h := Real.sqrt_le_sqrt hb
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ (15/16)^2), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 15/16)] at h
  linarith

theorem color {J : Type} [Fintype J] (S : Finset ℕ) (a : J → ℕ → ℝ)
    (hsize : S.card ≤ Fintype.card J) (h : ∀ j, ∀ i ∈ S, |a j i| ≤ 1) :
    ∃ e : ℕ → ℝ, (∀ i ∈ S, e i = 1 ∨ e i = -1) ∧
      ∀ j, |∑ i ∈ S, e i * a j i| ≤ 64 * Real.sqrt (S.card * Real.log (64*(Fintype.card J:ℝ)/S.card)) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hempty : S = ∅
    · subst S
      exact ⟨fun _ => 1, by simp, by simp⟩
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hempty)
    have hr : 0 < (S.card:ℝ) := by exact_mod_cast hp
    have hd : (S.card:ℝ) ≤ Fintype.card J := by exact_mod_cast hsize
    let A := Real.log (64*(Fintype.card J:ℝ)/S.card)
    let D := 4 * Real.sqrt (S.card * A)
    obtain ⟨hA,hq⟩ := logLevel hr hd
    have hA' : 0 < A := by unfold A; linarith
    have hdpos : 0 < D := by unfold D; positivity
    have hD : D^2 = 16 * S.card * A := by
      unfold D
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      ring
    obtain ⟨T,c,hsub,hcard,hc,hu⟩ := paintStep S a h hA hr hdpos hD hq
    have hlt : T.card < S.card := by omega
    have hss : T ⊂ S := ⟨hsub, fun hrev => hlt.not_ge (Finset.card_le_card hrev)⟩
    obtain ⟨u,hsign,hb⟩ := ih T hss (hlt.le.trans hsize) (fun j i hi => h j i (hsub hi))
    let e := fun i => c i + if i ∈ T then u i else 0
    refine ⟨e,?_,?_⟩
    · intro i hi
      by_cases hit : i ∈ T
      · simpa [e, hit, (hc i).1 hit] using hsign i hit
      · simpa [e, hit] using (hc i).2 hi hit
    · intro j
      have splitSum : (∑ i ∈ S, e i * a j i) =
          (∑ i ∈ S, c i * a j i)+(∑ i ∈ T, u i * a j i) := by
        simp only [e, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib]
        rw [← Finset.sum_filter]
        have eq : S.filter (fun i => i ∈ T) = T := by
          ext i
          simp only [Finset.mem_filter]
          exact ⟨And.right,fun hi => ⟨hsub hi,hi⟩⟩
        rw [eq]
      rw [splitSum]
      refine (abs_add_le _ _).trans ((add_le_add (hu j) (hb j)).trans ?_)
      exact smallerLevel (Nat.cast_nonneg T.card) hr hd (by exact_mod_cast hcard.le)

/- Discrete orthogonality and the exact second moment on a finite grid. -/
theorem waveOrtho {N j k : ℕ} (hj : j < N) (hk : k < N) :
    (∑ r ∈ Finset.range N, wave j ((r:ℝ)/N) * star (wave k ((r:ℝ)/N))) =
      if j = k then (N:ℂ) else 0 := by
  have hN : N ≠ 0 := Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le j) hj)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hz : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hN
  have hgrid (i r : ℕ) : wave i ((r:ℝ)/N) = (ζ ^ i) ^ r := by
    unfold wave ζ
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hrewrite (r : ℕ) : wave j ((r:ℝ)/N) * star (wave k ((r:ℝ)/N)) =
      (ζ ^ j * star (ζ ^ k)) ^ r := by
    rw [hgrid, hgrid, star_pow, mul_pow]
  have hunit : ζ ^ k * star (ζ ^ k) = 1 := by
    rw [Complex.star_def, Complex.mul_conj', norm_pow, hz.norm'_eq_one hN]
    simp
  simp_rw [hrewrite]
  by_cases he : j = k
  · subst j
    simp only [hunit, one_pow]
    simp
  · have hne : ζ ^ j * star (ζ ^ k) ≠ 1 := by
      intro h
      apply he
      apply hz.pow_inj hj hk
      calc
        ζ ^ j = ζ ^ j * (ζ ^ k * star (ζ ^ k)) := by rw [hunit, mul_one]
        _ = (ζ ^ j * star (ζ ^ k)) * ζ ^ k := by ring
        _ = ζ ^ k := by rw [h, one_mul]
    have hpow (i : ℕ) : (ζ ^ i) ^ N = 1 := by
      rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
    rw [ite_eq_right he, geom_sum_eq hne, mul_pow, ← star_pow, hpow, hpow, star_one,
      mul_one, sub_self, zero_div]

theorem waveParseval {N : ℕ} (S : Finset ℕ) (hS : ∀ j ∈ S, j < N) (c : ℕ → ℂ) :
    (∑ r ∈ Finset.range N, ‖∑ j ∈ S, c j * wave j ((r:ℝ)/N)‖^2) =
      N * ∑ j ∈ S, ‖c j‖^2 := by
  have hnorm (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
    simp only [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_sum]
  simp_rw [hnorm, star_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j hj
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ k ∈ S, (c j * star (c k)) * (if j = k then (N:ℂ) else 0)
  · refine Finset.sum_congr rfl ?_
    intro k hk
    rw [← waveOrtho (hS j hj) (hS k hk), Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [star_mul]
    ring
  · rw [Finset.sum_eq_single_of_mem j hj]
    · rw [ite_eq_left rfl, mul_comm _ (N:ℂ)]
    · intro k _ hkj
      rw [ite_eq_right (Ne.symm hkj), mul_zero]

/- Choose a preimage of each angle under tripling to align every signed real part. -/
private theorem sparseCosNear {x : ℝ} (hx : |x| ≤ Real.pi / 3) :
    (1:ℝ) / 2 ≤ Real.cos x := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x)
    (show Real.pi / 3 ≤ Real.pi by linarith [Real.pi_pos]) hx
  rwa [Real.cos_pi_div_three, Real.cos_abs] at h

private theorem sparsePreimage (u y : ℝ) (hu : u = 1 ∨ u = -1)
    (hy : |y| ≤ Real.pi) :
    ∃ x : ℝ, |x| ≤ Real.pi ∧ 1 / 2 ≤ u * Real.cos x ∧
      ∀ k : ℕ, Real.cos ((k:ℝ) * (3*x)) = Real.cos ((k:ℝ) * y) := by
  obtain ⟨hlo,hhi⟩ := abs_le.mp hy
  have hp := Real.pi_pos
  rcases hu with rfl | rfl
  · refine ⟨y/3,abs_le.mpr ⟨by linarith,by linarith⟩,?_,?_⟩
    · rw [one_mul]
      exact sparseCosNear (abs_le.mpr ⟨by linarith,by linarith⟩)
    · intro k
      rw [show 3*(y/3) = y by ring]
  · by_cases h : 0 ≤ y
    · let x := (y+2*Real.pi)/3
      have hx : |x - Real.pi| ≤ Real.pi/3 := by
        unfold x
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      refine ⟨x,?_,?_,?_⟩
      · unfold x
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · rw [neg_one_mul, ← Real.cos_sub_pi]
        exact sparseCosNear hx
      · intro k
        rw [show 3*x = y+2*Real.pi by unfold x; ring, mul_add,
          Real.cos_add_nat_mul_two_pi]
    · let x := (y-2*Real.pi)/3
      have hx : |x + Real.pi| ≤ Real.pi/3 := by
        unfold x
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      refine ⟨x,?_,?_,?_⟩
      · unfold x
        exact abs_le.mpr ⟨by linarith,by linarith⟩
      · rw [neg_one_mul, ← Real.cos_add_pi]
        exact sparseCosNear hx
      · intro k
        rw [show 3*x = y-2*Real.pi by unfold x; ring, mul_sub,
          Real.cos_sub_nat_mul_two_pi]

private theorem sparseAngles (n : ℕ) (e : ℕ → ℝ)
    (he : ∀ j : ℕ, j < n → e j = 1 ∨ e j = -1) :
    ∃ x : ℝ, |x| ≤ Real.pi ∧ ∀ j : ℕ, j < n →
      1/2 ≤ e j * Real.cos ((↑((3:ℕ)^j) : ℝ)*x) := by
  induction n generalizing e with
  | zero =>
      exact ⟨0,by rw [abs_zero]; exact Real.pi_pos.le,fun j hj => by omega⟩
  | succ n ih =>
      obtain ⟨y,hy,hcos⟩ := ih (fun j => e (j+1)) (fun j hj => he (j+1) (by omega))
      obtain ⟨x,hx,hfirst,hnext⟩ := sparsePreimage (e 0) y (he 0 (by omega)) hy
      refine ⟨x,hx,?_⟩
      intro j hj
      cases j with
      | zero => simpa only [pow_zero, Nat.cast_one, one_mul] using hfirst
      | succ j =>
          have harg : (↑((3:ℕ)^(j+1)) : ℝ)*x = (↑((3:ℕ)^j) : ℝ)*(3*x) := by
            rw [pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_assoc]
          rw [harg, hnext]
          exact hcos j (by omega)

private theorem sparseTermRe (u x : ℝ) (k : ℕ) :
    ((u : ℂ) * Complex.exp (2*Real.pi*Complex.I*k*(↑(x/(2*Real.pi)) : ℂ))).re =
      u * Real.cos ((k:ℝ)*x) := by
  have harg : (2*Real.pi*Complex.I*k*(↑(x/(2*Real.pi)) : ℂ)) =
      (↑((k:ℝ)*x) : ℂ)*Complex.I := by
    have hcancel : (2*Real.pi)*(x/(2*Real.pi)) = x := by
      rw [mul_div_cancel₀ _ (show (2:ℝ)*Real.pi ≠ 0 by positivity)]
    calc
      _ = (↑((k:ℝ)*((2*Real.pi)*(x/(2*Real.pi)))) : ℂ)*Complex.I := by
        push_cast
        ring
      _ = _ := by rw [hcancel]
  rw [harg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.exp_re]
  simp [Complex.mul_re, Complex.mul_im]

theorem sparseLower {m : ℕ} (e : ℕ → ℝ)
    (he : ∀ j ∈ Finset.Icc 1 (2*m), e j = 1 ∨ e j = -1) :
    ∃ t : ℝ, (m:ℝ) ≤ ‖∑ j ∈ Finset.Icc 1 (2*m),
      (e j:ℂ)*Complex.exp (2*Real.pi*Complex.I*((3:ℕ)^(j-1):ℕ)*t)‖ := by
  obtain ⟨x,_,hx⟩ := sparseAngles (2*m) (fun j => e (j+1))
    (fun j hj => he (j+1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩))
  refine ⟨x/(2*Real.pi), le_trans ?_ (Complex.re_le_norm _)⟩
  rw [← Complex.reCLM_apply, map_sum]
  calc
    (m:ℝ) = ∑ _j ∈ Finset.Icc 1 (2*m), (1:ℝ)/2 := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
      push_cast
      ring
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj
      rw [Complex.reCLM_apply, sparseTermRe]
      have h := hx (j-1) (by omega)
      rwa [Nat.sub_add_cancel hlo] at h

/- An exact reproducing kernel transfers the grid estimate to the full circle. -/
private noncomputable def gridD (l : ℕ) (t u : ℝ) : ℂ :=
  ∑ a ∈ Finset.range l, star (wave a t) * wave a u

private noncomputable def gridK (X : ℕ) (t u : ℝ) : ℂ :=
  gridD X t u * star (gridD (2*X) t u)

private theorem gridD_energy {N l : ℕ} (hl : l ≤ N) (t : ℝ) :
    (∑ r ∈ Finset.range N, ‖gridD l t ((r:ℝ)/N)‖ ^ 2) = (N:ℝ) * l := by
  have hs : ∀ a ∈ Finset.range l, a < N :=
    fun a ha => lt_of_lt_of_le (Finset.mem_range.mp ha) hl
  unfold gridD
  rw [waveParseval (Finset.range l) hs (fun a => star (wave a t))]
  simp [wave_norm]

private theorem gridD_reproduce {N l i : ℕ} (hi : i < l) (hl : l ≤ N) (t : ℝ) :
    (∑ r ∈ Finset.range N,
      wave i ((r:ℝ)/N) * star (gridD l t ((r:ℝ)/N))) = (N:ℂ) * wave i t := by
  unfold gridD
  simp_rw [star_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  trans ∑ a ∈ Finset.range l, (if i = a then (N:ℂ) else 0) * wave a t
  · refine Finset.sum_congr rfl ?_
    intro a ha
    have hi' := lt_of_lt_of_le hi hl
    have ha' := lt_of_lt_of_le (Finset.mem_range.mp ha) hl
    rw [← waveOrtho hi' ha', Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [star_mul, star_star, mul_assoc]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi)]
    · rw [ite_eq_left rfl]
    · intro a _ hai
      rw [ite_eq_right (Ne.symm hai), zero_mul]

private theorem grid_wave_add (i b : ℕ) (u : ℝ) :
    wave (i+b) u = wave i u * wave b u := by
  unfold wave
  rw [← Complex.exp_add, Nat.cast_add]
  congr 1
  ring

private theorem gridK_reproduce {X i : ℕ} (hi : i ≤ X) (t : ℝ) :
    (∑ r ∈ Finset.range (4*X),
      wave i ((r:ℝ)/(4*X:ℕ)) * gridK X t ((r:ℝ)/(4*X:ℕ))) =
        (X:ℂ) * (↑(4*X:ℕ):ℂ) * wave i t := by
  let u (r : ℕ) : ℝ := (r:ℝ)/(4*X:ℕ)
  calc
    _ = ∑ r ∈ Finset.range (4*X), ∑ b ∈ Finset.range X,
          (wave (i+b) (u r) * star (gridD (2*X) t (u r))) * star (wave b t) := by
      refine Finset.sum_congr rfl ?_
      intro r _
      have hd : gridD X t (u r) =
          ∑ b ∈ Finset.range X, star (wave b t) * wave b (u r) := rfl
      change wave i (u r) * gridK X t (u r) = _
      rw [gridK, hd, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro b _
      rw [grid_wave_add]
      ring
    _ = ∑ _b ∈ Finset.range X, (↑(4*X:ℕ):ℂ) * wave i t := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro b hb
      have hb' := Finset.mem_range.mp hb
      have hib : i+b < 2*X := by omega
      have hbunit : wave b t * star (wave b t) = 1 := by
        rw [Complex.star_def, Complex.mul_conj', wave_norm]
        simp
      rw [← Finset.sum_mul]
      unfold u
      rw [gridD_reproduce hib (show 2*X ≤ 4*X by omega), grid_wave_add,
          mul_assoc, mul_assoc, hbunit, mul_one]
    _ = _ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]

private theorem gridK_sum {X : ℕ} (S : Finset ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ)
    (hn : ∀ j ∈ S, n j ≤ X) (t : ℝ) :
    (X:ℂ) * (↑(4*X:ℕ):ℂ) * (∑ j ∈ S, c j * wave (n j) t) =
      ∑ r ∈ Finset.range (4*X),
        (∑ j ∈ S, c j * wave (n j) ((r:ℝ)/(4*X:ℕ))) * gridK X t ((r:ℝ)/(4*X:ℕ)) := by
  let u (r : ℕ) : ℝ := (r:ℝ)/(4*X:ℕ)
  calc
    _ = ∑ j ∈ S, c j * ((X:ℂ) * (↑(4*X:ℕ):ℂ) * wave (n j) t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _
      ring
    _ = ∑ j ∈ S, ∑ r ∈ Finset.range (4*X),
        (c j * wave (n j) (u r)) * gridK X t (u r) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      rw [← gridK_reproduce (hn j hj) t, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      unfold u
      rw [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro r _
      unfold u
      rw [Finset.sum_mul]

private theorem gridK_norm_sum (X : ℕ) (t : ℝ) :
    (∑ r ∈ Finset.range (4*X), ‖gridK X t ((r:ℝ)/(4*X:ℕ))‖) ≤
      (X:ℝ) * (↑(4*X:ℕ):ℝ) * 2 := by
  let u (r : ℕ) : ℝ := (r:ℝ)/(4*X:ℕ)
  calc
    _ ≤ ∑ r ∈ Finset.range (4*X),
        (‖gridD X t (u r)‖^2 + ‖gridD (2*X) t (u r)‖^2 / 2) := by
      refine Finset.sum_le_sum ?_
      intro r _
      change ‖gridK X t (u r)‖ ≤ _
      rw [gridK, norm_mul, norm_star]
      linarith only [sq_nonneg ‖gridD X t (u r)‖,
        sq_nonneg (‖gridD X t (u r)‖ - ‖gridD (2*X) t (u r)‖)]
    _ = _ := by
      unfold u
      rw [Finset.sum_add_distrib, ← Finset.sum_div,
        gridD_energy (show X ≤ 4*X by omega), gridD_energy (show 2*X ≤ 4*X by omega)]
      push_cast
      ring

theorem extendGrid {X : ℕ} (hX : 0 < X) (S : Finset ℕ) (n : ℕ → ℕ) (c : ℕ → ℂ)
    (hn : ∀ j ∈ S, n j ≤ X) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ r : Fin (4*X), ‖∑ j ∈ S, c j * wave (n j) ((r.val:ℝ)/(4*X:ℕ))‖ ≤ B)
    (t : ℝ) : ‖∑ j ∈ S, c j * wave (n j) t‖ ≤ 2*B := by
  let u (r : ℕ) : ℝ := (r:ℝ)/(4*X:ℕ)
  let P (v : ℝ) : ℂ := ∑ j ∈ S, c j * wave (n j) v
  have hpos : 0 < (X:ℝ) * (↑(4*X:ℕ):ℝ) := by positivity
  apply (mul_le_mul_iff_right₀ hpos).mp
  calc
    _ = ‖(X:ℂ) * (↑(4*X:ℕ):ℂ) * (∑ j ∈ S, c j * wave (n j) t)‖ := by
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    _ = ‖∑ r ∈ Finset.range (4*X), P (u r) * gridK X t (u r)‖ := by
      unfold P u
      rw [gridK_sum S n c hn t]
    _ ≤ ∑ r ∈ Finset.range (4*X), ‖P (u r) * gridK X t (u r)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ r ∈ Finset.range (4*X), B * ‖gridK X t (u r)‖ := by
      refine Finset.sum_le_sum ?_
      intro r hr
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (h ⟨r, Finset.mem_range.mp hr⟩) (norm_nonneg _)
    _ = B * ∑ r ∈ Finset.range (4*X), ‖gridK X t (u r)‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ B * ((X:ℝ) * (↑(4*X:ℕ):ℝ) * 2) :=
      mul_le_mul_of_nonneg_left (gridK_norm_sum X t) hB
    _ = _ := by ring

/- Represent each opposite pair by one column and use real and imaginary rows. -/
private theorem oppPairsSum (f : ℕ → ℂ) (m : ℕ) :
    (∑ j ∈ Finset.Icc 1 (2*m), f j) =
      ∑ i ∈ Finset.Icc 1 m, (f (2*i-1) + f (2*i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [show 2*m.succ = (2*m+1)+1 by omega,
        Finset.sum_Icc_succ_top (show 1 ≤ (2*m+1)+1 by omega) f,
        Finset.sum_Icc_succ_top (show 1 ≤ 2*m+1 by omega) f, ih,
        Finset.sum_Icc_succ_top (show 1 ≤ m+1 by omega)
          (fun i => f (2*i-1) + f (2*i)),
        show 2*(m+1)-1 = 2*m+1 by omega, show 2*(m+1) = (2*m+1)+1 by omega, add_assoc]

private theorem oppComplexRows {J : Type} [Fintype J] (S : Finset ℕ)
    (d : J → ℕ → ℂ) (hsize : S.card ≤ Fintype.card (J × Bool))
    (hd : ∀ j, ∀ i ∈ S, ‖d j i‖ ≤ 2) :
    ∃ u : ℕ → ℝ, (∀ i ∈ S, u i = 1 ∨ u i = -1) ∧
      ∀ j, ‖∑ i ∈ S, (u i : ℂ) * d j i‖ ≤
        4 * (64 * Real.sqrt (S.card * Real.log (64*(Fintype.card (J × Bool):ℝ)/S.card))) := by
  let r : (J × Bool) → ℕ → ℝ := fun z i =>
    if z.2 then (d z.1 i).re / 2 else (d z.1 i).im / 2
  have hr : ∀ z, ∀ i ∈ S, |r z i| ≤ 1 := by
    rintro ⟨j,b⟩ i hi
    have hj := hd j i hi
    cases b
    · change |(d j i).im / 2| ≤ 1
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [Complex.abs_im_le_norm (d j i)]
    · change |(d j i).re / 2| ≤ 1
      rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [Complex.abs_re_le_norm (d j i)]
  obtain ⟨u,hu,hb⟩ := color S r hsize hr
  refine ⟨u,hu,?_⟩
  intro j
  have hre : (∑ i ∈ S, (u i : ℂ) * d j i).re =
      2 * ∑ i ∈ S, u i * r (j,true) i := by
    rw [Complex.re_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    change u i * (d j i).re - 0 * (d j i).im = 2 * (u i * ((d j i).re / 2))
    ring
  have him : (∑ i ∈ S, (u i : ℂ) * d j i).im =
      2 * ∑ i ∈ S, u i * r (j,false) i := by
    rw [Complex.im_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    change u i * (d j i).im + 0 * (d j i).re = 2 * (u i * ((d j i).im / 2))
    ring
  refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
  rw [hre,him,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [hb (j,true), hb (j,false)]

private theorem oppLogBudget {m s X : ℕ} (hm : 0 < m) (hs : 0 < s)
    (hX : 2*m ≤ X) :
    2 * (4 * (64 * Real.sqrt
        ((m:ℝ) * Real.log (64*(Fintype.card ((Fin s × Fin (4*X)) × Bool):ℝ)/m)))) ≤
      4096 * Real.sqrt (m * Real.log (2*(s:ℝ)*X/m)) := by
  let B : ℝ := 2*(s:ℝ)*X/m
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hX' : 2*(m:ℝ) ≤ X := by exact_mod_cast hX
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hB : 4 ≤ B := by
    unfold B
    apply (le_div_iff₀ hm').mpr
    nlinarith [mul_le_mul_of_nonneg_right hs' (Nat.cast_nonneg X : (0:ℝ) ≤ X)]
  have hBpos : (0:ℝ) < B := by linarith
  have hlog : Real.log ((4:ℝ)^4 * B) ≤ 64 * Real.log B := by
    rw [Real.log_mul (by norm_num : (4:ℝ)^4 ≠ 0) hBpos.ne', Real.log_pow]
    have hL := Real.log_nonneg (show 1 ≤ B by linarith)
    have h4 := Real.log_le_log (show (0:ℝ)<4 by norm_num) hB
    norm_num
    linarith
  have hD : 64*(Fintype.card ((Fin s × Fin (4*X)) × Bool):ℝ)/m = 4^4*B := by
    simp only [Fintype.card_prod, Fintype.card_fin, show Fintype.card Bool = 2 by decide, B]
    push_cast
    ring
  have hR : Real.sqrt ((m:ℝ)*Real.log ((4:ℝ)^4*B)) ≤
      8*Real.sqrt ((m:ℝ)*Real.log B) := by
    calc
      _ ≤ Real.sqrt (8^2*((m:ℝ)*Real.log B)) := by
        apply Real.sqrt_le_sqrt
        nlinarith only [mul_le_mul_of_nonneg_left hlog hm'.le]
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤8^2),Real.sqrt_sq (by norm_num : (0:ℝ)≤8)]
  rw [hD]
  change 2 * (4 * (64 * Real.sqrt ((m:ℝ)*Real.log (4^4*B)))) ≤
    4096 * Real.sqrt ((m:ℝ)*Real.log B)
  linarith only [hR]

set_option maxHeartbeats 1000000 in
theorem mainUpper :
    ∀ (m s X : ℕ) (n : ℕ → ℕ) (a : Fin s → ℕ → ℂ), 0 < m → 0 < s → 0 < X →
     let I := Finset.Icc 1 (2*m)
     StrictMonoOn n I → (∀ j ∈ I, 1 ≤ n j ∧ n j ≤ X) → (∀ k, ∀ j ∈ I, ‖a k j‖ ≤ 1) →
     ∃ e, paired m e ∧ ∀ k t, val m n (a k) e t ≤ 4096*Real.sqrt (m*Real.log (2*(s:ℝ)*X/m)) := by
  intro m s X n a hm hs hX I hmono hn ha
  have hx : 2*m ≤ X := by
    have hc : (Finset.Icc 1 (2*m)).card ≤ (Finset.Icc 1 X).card :=
      Finset.card_le_card_of_injOn n
        (fun j hj => Finset.mem_Icc.mpr (hn j hj)) hmono.injOn
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hc
  let S := Finset.Icc 1 m
  let J := Fin s × Fin (4*X)
  have hS : S.card = m := by rw [show S = Finset.Icc 1 m from rfl, Nat.card_Icc, Nat.add_sub_cancel]
  have hsize : S.card ≤ Fintype.card (J × Bool) := by
    rw [hS]
    change m ≤ Fintype.card ((Fin s × Fin (4*X)) × Bool)
    simp only [Fintype.card_prod,Fintype.card_fin,show Fintype.card Bool = 2 by decide]
    nlinarith [Nat.mul_le_mul_right X (show 1 ≤ s by omega)]
  let grid (r : Fin (4*X)) : ℝ := (r.val:ℝ)/(4*X:ℕ)
  let f (z : J) (j : ℕ) : ℂ := a z.1 j * wave (n j) (grid z.2)
  let d (z : J) (i : ℕ) : ℂ := f z (2*i-1) - f z (2*i)
  have hf : ∀ z, ∀ j ∈ I, ‖f z j‖ ≤ 1 := by
    intro z j hj
    unfold f
    rw [norm_mul, wave_norm, mul_one]
    exact ha z.1 j hj
  have hd : ∀ z, ∀ i ∈ S, ‖d z i‖ ≤ 2 := by
    intro z i hi
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hi
    have ho := hf z (2*i-1) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    have he := hf z (2*i) (Finset.mem_Icc.mpr ⟨by omega,by omega⟩)
    exact (norm_sub_le _ _).trans (by linarith only [ho,he])
  obtain ⟨u,hu,hrows⟩ := oppComplexRows S d hsize hd
  let e : ℕ → ℝ := fun j => if j % 2 = 0 then -u (j/2) else u ((j+1)/2)
  have hoe (i : ℕ) (hi : 1 ≤ i) : e (2*i-1) = u i := by
    unfold e
    rw [ite_eq_right (show (2*i-1) % 2 ≠ 0 by omega),
      show (2*i-1+1)/2 = i by omega]
  have hee (i : ℕ) : e (2*i) = -u i := by
    unfold e
    rw [ite_eq_left (show (2*i) % 2 = 0 by omega), show 2*i/2 = i by omega]
  refine ⟨e,?_,?_⟩
  · intro i hi
    rw [hoe i (Finset.mem_Icc.mp hi).1, hee]
    exact ⟨hu i hi, rfl⟩
  intro k t
  let c : ℕ → ℂ := fun j => (e j:ℂ)*a k j
  let B : ℝ := 4 * (64 * Real.sqrt ((m:ℝ) * Real.log (64*(Fintype.card (J × Bool):ℝ)/m)))
  have hB : 0 ≤ B := by unfold B; positivity
  have hgrid : ∀ r : Fin (4*X), ‖∑ j ∈ I, c j * wave (n j) (grid r)‖ ≤ B := by
    intro r
    have heq : (∑ j ∈ I, c j * wave (n j) (grid r)) =
        ∑ i ∈ S, (u i:ℂ) * d (k,r) i := by
      unfold I
      rw [oppPairsSum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [c, hoe i (Finset.mem_Icc.mp hi).1, hee, Complex.ofReal_neg, d, f]
      ring
    rw [heq]
    have hr := hrows (k,r)
    rw [hS] at hr
    exact hr
  exact (extendGrid hX I n c (fun j hj => (hn j hj).2) B hB hgrid t).trans
    (oppLogBudget hm hs hx)

/- The dense and lacunary examples have the required lower and upper bounds. -/
private theorem oppPairUnits {m : ℕ} {e : ℕ → ℝ} (he : paired m e) :
    ∀ j ∈ Finset.Icc 1 (2*m), e j = 1 ∨ e j = -1 := by
  intro j hj
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hj
  let i := (j+1)/2
  have hi : i ∈ Finset.Icc 1 m := by
    unfold i
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨ho,hev⟩ := he i hi
  have hj' : j = 2*i-1 ∨ j = 2*i := by unfold i; omega
  rcases hj' with hj' | hj'
  · rw [hj']
    exact ho
  · rw [hj',hev]
    rcases ho with h | h
    · exact Or.inr (by rw [h])
    · exact Or.inl (by rw [h,neg_neg])

private theorem oppPairNorm {m : ℕ} {e : ℕ → ℝ} (he : paired m e) (j : ℕ)
    (hj : j ∈ Finset.Icc 1 (2*m)) : ‖(e j : ℂ)‖ = 1 := by
  rcases oppPairUnits he j hj with h | h <;> simp [h]

private theorem oppDenseLower {m : ℕ} {e : ℕ → ℝ} (he : paired m e) :
    ∃ t : ℝ, Real.sqrt (2*m) ≤ val m id 1 e t := by
  let N := 2*m+1
  let S := Finset.Icc 1 (2*m)
  have hS : ∀ j ∈ S, j < N := by
    intro j hj
    exact Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2
  have hcoeff : (∑ j ∈ S, ‖(e j : ℂ)‖^2) = 2*(m:ℝ) := by
    calc
      _ = ∑ _j ∈ S, (1:ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [oppPairNorm he j hj, one_pow]
      _ = _ := by
        unfold S
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel, mul_one]
        simp only [Nat.cast_mul, Nat.cast_ofNat]
  have henergy : (∑ r ∈ Finset.range N, val m id 1 e ((r:ℝ)/N)^2) =
      (N:ℝ) * (2*m) := by
    have h := waveParseval S hS (fun j => (e j : ℂ))
    rw [hcoeff] at h
    simpa only [val, id_eq, Pi.one_apply, mul_one, S] using h
  by_contra! hsmall
  have hne : (Finset.range N).Nonempty :=
    ⟨0, Finset.mem_range.mpr (by unfold N; omega)⟩
  have hlt : (∑ r ∈ Finset.range N, val m id 1 e ((r:ℝ)/N)^2) <
      ∑ _r ∈ Finset.range N, 2*(m:ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty hne ?_
    intro r _
    have hnonneg : 0 ≤ val m id 1 e ((r:ℝ)/N) := norm_nonneg _
    exact lt_of_not_ge fun h => (not_le_of_gt (hsmall ((r:ℝ)/N)))
      ((Real.sqrt_le_left hnonneg).mpr h)
  rw [henergy, Finset.sum_const, nsmul_eq_mul, Finset.card_range] at hlt
  exact (lt_irrefl _) hlt

theorem examples (m : ℕ) (hm : 1 ≤ m) :
    let n := fun j : ℕ => (3:ℕ)^(j-1)
    Real.log (n (2*m)) ≤ 2*m*Real.log 3 ∧
    (∀ e, paired m e → (∃ t, Real.sqrt (2*m) ≤ val m id 1 e t) ∧
      (∃ t, (m:ℝ) ≤ val m n 1 e t)) ∧
    (∃ e, paired m e ∧ ∀ t, val m id 1 e t ≤ 4096*Real.sqrt (m*Real.log 4)) ∧
    (∀ e, paired m e → ∀ t, val m n 1 e t ≤ 2*(m:ℝ)) := by
  intro n
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hle : ((2*m-1:ℕ):ℝ) ≤ 2*(m:ℝ) := by
      exact_mod_cast (Nat.sub_le (2*m) 1)
    simp only [n, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    exact mul_le_mul_of_nonneg_right hle (Real.log_nonneg (by norm_num))
  · intro e he
    refine ⟨oppDenseLower he, ?_⟩
    simpa only [val, n, wave, Pi.one_apply, mul_one] using
      (sparseLower (m := m) e (oppPairUnits he))
  · obtain ⟨e,he,h⟩ := mainUpper m 1 (2*m) id (fun _ => 1) hm (by decide) (by omega)
      (by intro i hi j hj hij; exact hij)
      (fun j hj => Finset.mem_Icc.mp hj) (by intro k j hj; simp)
    refine ⟨e,he,?_⟩
    intro t
    have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m from hm)
    have harg : 2*((1:ℕ):ℝ)*((2*m:ℕ):ℝ)/m = 4 := by
      rw [div_eq_iff hm'.ne']
      push_cast
      ring
    have hb := h (0 : Fin 1) t
    rw [harg] at hb
    exact hb
  · intro e he t
    unfold val
    refine le_trans (norm_sum_le _ _) ?_
    calc
      _ = ∑ _j ∈ Finset.Icc 1 (2*m), (1:ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro j hj
        rw [Pi.one_apply, mul_one, norm_mul, wave_norm, oppPairNorm he j hj, one_mul]
      _ ≤ 2*(m:ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]

end
end PairSigns

theorem Conjectures.TwinPrimes.OppositeSignsOnConsecutivePairsInFrequencyLists : (by
  classical
  exact
    let paired := fun (m : ℕ) (e : ℕ → ℝ) => ∀ i ∈ Finset.Icc 1 m,
     (e (2*i-1)=1 ∨ e (2*i-1)= -1) ∧ e (2*i)= -e (2*i-1)
    let val := fun (m : ℕ) (n : ℕ → ℕ) (a : ℕ → ℂ) (e : ℕ → ℝ) (t : ℝ) =>
     ‖∑ j ∈ Finset.Icc 1 (2*m), (e j:ℂ)*a j*Complex.exp (2*Real.pi*Complex.I*n j*t)‖
    (∀ (m s X : ℕ) (n : ℕ → ℕ) (a : Fin s → ℕ → ℂ), 0 < m → 0 < s → 0 < X →
     let I := Finset.Icc 1 (2*m)
     StrictMonoOn n I → (∀ j ∈ I, 1 ≤ n j ∧ n j ≤ X) → (∀ k, ∀ j ∈ I, ‖a k j‖ ≤ 1) →
     ∃ e, paired m e ∧ ∀ k t, val m n (a k) e t ≤ 4096*Real.sqrt (m*Real.log (2*(s:ℝ)*X/m))) ∧
    ∀ m : ℕ, 1 ≤ m →
    let n := fun j : ℕ => (3:ℕ)^(j-1)
    Real.log (n (2*m)) ≤ 2*m*Real.log 3 ∧
    (∀ e, paired m e → (∃ t, Real.sqrt (2*m) ≤ val m id 1 e t) ∧ (∃ t, (m:ℝ) ≤ val m n 1 e t)) ∧
    (∃ e, paired m e ∧ ∀ t, val m id 1 e t ≤ 4096*Real.sqrt (m*Real.log 4)) ∧
    (∀ e, paired m e → ∀ t, val m n 1 e t ≤ 2*(m:ℝ))) := by
  exact ⟨PairSigns.mainUpper, PairSigns.examples⟩
