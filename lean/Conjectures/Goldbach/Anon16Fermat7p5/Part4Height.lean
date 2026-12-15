import Conjectures.Goldbach.Anon16Fermat7p5.Part4Duplication

noncomputable section
namespace Fermat75.Descent
open Polynomial Kum Height
open scoped Classical
variable {p : K[X]} {l : K}
local instance fieldK : NumberField K := DotFaltMumford.supportRootNumberField Fermat75.f

/- The bound for addition only needs a uniform linear constant. We bound
families of polynomials of bounded degree coefficient by coefficient.
Long division, bounded Euclidean descent, composition and reduction
preserve these bounds. Iterated duplication can then dominate the
constant in the bound for addition. -/

section
variable {ι : Type} {B : ι → ℝ} {f g : ι → K}

def Bound (B : ι → ℝ) (f : ι → K) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ ∀ a, logHeight₁ (f a) ≤ c*(1+|B a|)

theorem Bound.const (B : ι → ℝ) (x : K) : Bound B (fun _ => x) :=
  ⟨logHeight₁ x,zero_le_logHeight₁ _,fun a => by
    nlinarith [mul_nonneg (zero_le_logHeight₁ x) (abs_nonneg (B a))]⟩

theorem Bound.mul (hf : Bound B f) (hg : Bound B g) : Bound B (fun i => f i * g i) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  exact ⟨a+b,add_nonneg ha hb,fun i => (logHeight₁_mul_le _ _).trans
    (by rw [add_mul]; exact add_le_add (hf i) (hg i))⟩

theorem Bound.pow (hf : Bound B f) (n : ℕ) : Bound B (fun i => f i ^ n) := by
  obtain ⟨a,ha,hf⟩ := hf
  exact ⟨n*a,by positivity,fun i => by
    rw [logHeight₁_pow,mul_assoc]; exact mul_le_mul_of_nonneg_left (hf i) (by positivity)⟩

theorem Bound.sqrt (hf : Bound B (fun i => f i ^ 2)) : Bound B f := by
  obtain ⟨a,ha,hf⟩ := hf
  refine ⟨a,ha,fun i => ?_⟩
  have h := hf i
  rw [logHeight₁_pow,Nat.cast_ofNat] at h
  linarith [zero_le_logHeight₁ (f i)]

theorem Bound.inv (hf : Bound B f) : Bound B (fun i => (f i)⁻¹) := by
  simpa [Bound,logHeight₁_inv] using hf

theorem Bound.neg (hf : Bound B f) : Bound B (fun i => -(f i)) := by
  simpa [Bound,logHeight₁_neg] using hf

theorem Bound.add (hf : Bound B f) (hg : Bound B g) : Bound B (fun i => f i + g i) := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  let c := (totalWeight K:ℝ) * Real.log 2
  refine ⟨|c|+a+b,by positivity,fun i => (logHeight₁_add_le _ _).trans ?_⟩
  change c + _ + _ ≤ _
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add (by nlinarith [le_abs_self c,mul_nonneg (abs_nonneg c) (abs_nonneg (B i))]) (hf i)) (hg i)

theorem Bound.sub (hf : Bound B f) (hg : Bound B g) : Bound B (fun i => f i - g i) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Bound.branch (hf : Bound B f) (hg : Bound B g) {v : ι → K}
    (he : ∀ i, v i = f i ∨ v i = g i) : Bound B v := by
  obtain ⟨a,ha,hf⟩ := hf
  obtain ⟨b,hb,hg⟩ := hg
  refine ⟨a+b,by positivity,fun i => ?_⟩
  have H := add_le_add (hf i) (hg i)
  rw [add_mul]
  rcases he i with e|e <;> rw [e] <;>
    linarith [zero_le_logHeight₁ (f i),zero_le_logHeight₁ (g i)]

theorem Bound.sum {α : Type} (s : Finset α) (f : α → ι → K)
    (hf : ∀ j, Bound B (f j)) : Bound B (fun i => ∑ j ∈ s, f j i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Bound.const B 0
  | insert x s h ih => simpa only [Finset.sum_insert h] using (hf x).add ih

theorem Bound.choose (n : ℕ) (f : ℕ → ι → K) (hf : ∀ j, Bound B (f j)) (k : ι → ℕ)
    (hk : ∀ i, k i ≤ n) : Bound B (fun i => f (k i) i) := by
  induction n generalizing k with
  | zero => simpa [show k = fun _ => 0 from funext fun i => Nat.eq_zero_of_le_zero (hk i)] using hf 0
  | succ n ih =>
    apply (hf (n+1)).branch (ih (fun i => min (k i) n) (fun _ => min_le_right _ _))
    intro i
    by_cases h : k i ≤ n
    · right; rw [min_eq_left h]
    · left; rw [show k i = n+1 by specialize hk i; omega]

structure PB (B : ι → ℝ) (P : ι → K[X]) : Prop where
  deg : ∃ n, ∀ i, (P i).natDegree ≤ n
  coeff : ∀ n, Bound B (fun i => (P i).coeff n)

variable {P Q : ι → K[X]}

theorem PB.const (B : ι → ℝ) (p : K[X]) : PB B (fun _ => p) :=
  ⟨⟨_,fun _ => le_rfl⟩,fun _ => Bound.const _ _⟩

theorem Bound.C (hf : Bound B f) : PB B (fun i => Polynomial.C (f i)) := by
  refine ⟨⟨0,fun i => by simp⟩,fun n => ?_⟩
  by_cases h : n = 0
  · simpa [h] using hf
  · simpa [coeff_C,h] using Bound.const B 0

theorem PB.add (hp : PB B P) (hq : PB B Q) : PB B (fun i => P i+Q i) := by
  obtain ⟨a,ha⟩ := hp.deg
  obtain ⟨b,hb⟩ := hq.deg
  exact ⟨⟨max a b,fun i => (natDegree_add_le _ _).trans (max_le_max (ha i) (hb i))⟩,
    fun n => by simpa only [coeff_add] using (hp.coeff n).add (hq.coeff n)⟩

theorem PB.neg (hp : PB B P) : PB B (fun i => -P i) :=
  ⟨by simpa using hp.deg,fun n => by simpa only [coeff_neg] using (hp.coeff n).neg⟩

theorem PB.sub (hp : PB B P) (hq : PB B Q) : PB B (fun i => P i-Q i) := by
  simpa only [sub_eq_add_neg] using hp.add hq.neg

set_option maxHeartbeats 800000 in
theorem PB.mul (hp : PB B P) (hq : PB B Q) : PB B (fun i => P i*Q i) := by
  obtain ⟨a,ha⟩ := hp.deg
  obtain ⟨b,hb⟩ := hq.deg
  refine ⟨⟨a+b,fun i => natDegree_mul_le.trans (Nat.add_le_add (ha i) (hb i))⟩,fun n => ?_⟩
  simp only [coeff_mul]
  exact Bound.sum (Finset.HasAntidiagonal.antidiagonal n) (fun (j : ℕ × ℕ) i => (P i).coeff j.1*(Q i).coeff j.2)
    (fun j => (hp.coeff j.1).mul (hq.coeff j.2))

theorem PB.branch (hp : PB B P) (hq : PB B Q) {R : ι → K[X]}
    (he : ∀ i, R i = P i ∨ R i = Q i) : PB B R := by
  obtain ⟨a,ha⟩ := hp.deg
  obtain ⟨b,hb⟩ := hq.deg
  refine ⟨⟨max a b,fun i => ?_⟩,fun n => (hp.coeff n).branch (hq.coeff n) (fun i => ?_)⟩
  · rcases he i with e|e <;> rw [e] <;> specialize ha i <;> specialize hb i <;> omega
  · rcases he i with e|e <;> simp [e]

theorem PB.lc (hp : PB B P) : Bound B (fun i => (P i).leadingCoeff) := by
  obtain ⟨a,ha⟩ := hp.deg
  simpa only [coeff_natDegree] using Bound.choose a _ hp.coeff _ ha

set_option maxHeartbeats 1400000 in
theorem PB.divAux (n : ℕ) (hp : PB B P) (hq : PB B Q)
    (hd : ∀ i, P i = 0 ∨ (P i).natDegree < n) : PB B (fun i => P i / Q i) := by
  induction n generalizing P with
  | zero =>
    have he : P = fun _ => 0 := funext fun i => (hd i).resolve_right (Nat.not_lt_zero _)
    simpa [he] using PB.const B 0
  | succ n ih =>
    let A (i : ι) := Q i ≠ 0 ∧ (Q i).degree ≤ (P i).degree
    let k (i : ι) := (P i).natDegree - (Q i).natDegree
    have hk : ∀ i, k i ≤ n := by
      intro i; dsimp [k]
      rcases hd i with e|e
      · simp [e]
      · omega
    let T (i : ι) := C ((P i).leadingCoeff * (Q i).leadingCoeff⁻¹)*X^(k i)
    have ht : PB B T := by
      apply PB.mul (hp.lc.mul hq.lc.inv).C
      refine ⟨⟨n,fun i => by simpa using hk i⟩,fun j => ?_⟩
      exact Bound.choose n (fun a i => ((X : K[X])^a).coeff j) (fun _ => Bound.const _ _) k hk
    let R (i : ι) := if A i then P i-Q i*T i else 0
    have hr : PB B R := (hp.sub (hq.mul ht)).branch (PB.const B 0) (by intro i; unfold R; split <;> simp)
    have hrd : ∀ i, R i = 0 ∨ (R i).natDegree < n := by
      intro i
      by_cases h : A i
      · obtain ⟨hn,hle⟩ := h
        have hpn : P i ≠ 0 := by
          intro e
          rw [e,degree_zero,le_bot_iff,degree_eq_bot] at hle
          exact hn hle
        have hl := leadingCoeff_ne_zero.mpr hn
        have hw := mul_ne_zero (leadingCoeff_ne_zero.mpr hpn) (inv_ne_zero hl)
        have he : (P i).degree = (Q i*T i).degree := by
          rw [degree_eq_natDegree hn,degree_eq_natDegree hpn,Nat.cast_le] at hle
          rw [degree_eq_natDegree hpn,degree_mul,degree_eq_natDegree hn]
          dsimp [T,k]
          rw [degree_C_mul_X_pow _ hw,← Nat.cast_add,Nat.add_sub_of_le hle]
        have hlc : (P i).leadingCoeff = (Q i * T i).leadingCoeff := by
          dsimp only [T]
          rw [leadingCoeff_mul,leadingCoeff_C_mul_X_pow,mul_left_comm,mul_inv_cancel₀ hl,mul_one]
        have hl' := degree_sub_lt_left he hpn hlc
        rw [show R i = P i-Q i*T i from ite_eq_left (show A i from ⟨hn,hle⟩)]
        by_cases e : P i-Q i*T i = 0
        · exact Or.inl e
        · rw [degree_eq_natDegree e,degree_eq_natDegree hpn,Nat.cast_lt] at hl'
          exact Or.inr (by have := (hd i).resolve_left hpn; omega)
      · exact Or.inl (ite_eq_right h)
    have hd' := ih hr hrd
    apply (ht.add hd').branch (PB.const B 0)
    intro i
    by_cases h : A i
    · left
      rw [show R i = P i-Q i*T i from ite_eq_left h]
      have hm : P i % Q i = (P i-Q i*T i) % Q i :=
        Polynomial.mod_eq_of_dvd_sub (by rw [sub_sub_cancel]; exact dvd_mul_right _ _)
      apply mul_left_cancel₀ h.1
      linear_combination EuclideanDomain.mod_add_div (P i) (Q i) -
        EuclideanDomain.mod_add_div (P i-Q i*T i) (Q i) - hm
    · right
      by_cases e : Q i = 0
      · rw [e]; exact EuclideanDomain.div_zero _
      · exact (Polynomial.div_eq_zero_iff e).mpr (lt_of_not_ge fun he => h ⟨e,he⟩)

theorem PB.div (hp : PB B P) (hq : PB B Q) : PB B (fun i => P i / Q i) := by
  obtain ⟨n,hn⟩ := hp.deg
  exact PB.divAux (n+1) hp hq (fun i => Or.inr (Nat.lt_succ_of_le (hn i)))

theorem PB.mod (hp : PB B P) (hq : PB B Q) : PB B (fun i => P i % Q i) := by
  have e : (fun i => P i % Q i) = fun i => P i-Q i*(P i/Q i) :=
    funext fun i => eq_sub_of_add_eq (EuclideanDomain.mod_add_div _ _)
  rw [e]
  exact hp.sub (hq.mul (hp.div hq))

theorem PB.bezoutAux (n : ℕ) (hp : PB B P) (hq : PB B Q)
    (hd : ∀ i, Q i = 0 ∨ (Q i).natDegree < n) :
    ∃ a b : ι → K[X], PB B a ∧ PB B b ∧
      ∀ i, (a i*P i+b i*Q i) ∣ P i ∧ (a i*P i+b i*Q i) ∣ Q i := by
  induction n generalizing P Q with
  | zero =>
    refine ⟨_,_,PB.const B 1,PB.const B 0,fun i => ?_⟩
    simp [(hd i).resolve_right (Nat.not_lt_zero _)]
  | succ n ih =>
    let R (i : ι) := if Q i = 0 then 0 else P i % Q i
    have hr : PB B R := (PB.const B 0).branch (hp.mod hq) (by intro i; unfold R; split <;> simp)
    have hrd (i : ι) : R i = 0 ∨ (R i).natDegree < n := by
      unfold R
      split
      · exact Or.inl rfl
      · rename_i he
        by_cases e : P i % Q i = 0
        · exact Or.inl e
        · have hlt := degree_mod_lt (P i) he
          rw [degree_eq_natDegree e,degree_eq_natDegree he,Nat.cast_lt] at hlt
          exact Or.inr (by have := (hd i).resolve_left he; omega)
    obtain ⟨a,b,ha,hb,hg⟩ := ih hq hr hrd
    let x (i : ι) := if Q i = 0 then (1:K[X]) else b i
    let y (i : ι) := if Q i = 0 then (0:K[X]) else a i-b i*(P i/Q i)
    have hx : PB B x := (PB.const B 1).branch hb (by intro i; unfold x; split <;> simp)
    have hy : PB B y := (PB.const B 0).branch (ha.sub (hb.mul (hp.div hq)))
      (by intro i; unfold y; split <;> simp)
    refine ⟨x,y,hx,hy,fun i => ?_⟩
    by_cases e : Q i = 0
    · simp [x,y,e]
    have h1 : x i * P i + y i * Q i = a i * Q i + b i * R i := by
      simp only [x,y,R,ite_eq_right e]
      linear_combination -b i * EuclideanDomain.mod_add_div (P i) (Q i)
    have h2 : R i + Q i * (P i / Q i) = P i := by
      simpa [R,e] using EuclideanDomain.mod_add_div (P i) (Q i)
    rw [h1]
    exact ⟨h2 ▸ dvd_add (hg i).2 (dvd_mul_of_dvd_left (hg i).1 _),(hg i).1⟩

theorem PB.bezout (hp : PB B P) (hq : PB B Q) :
    ∃ a b : ι → K[X], PB B a ∧ PB B b ∧
      ∀ i, (a i*P i+b i*Q i) ∣ P i ∧ (a i*P i+b i*Q i) ∣ Q i := by
  obtain ⟨n,hn⟩ := hq.deg
  exact PB.bezoutAux (n+1) hp hq (fun i => Or.inr (Nat.lt_succ_of_le (hn i)))

theorem PB.norm (hp : PB B P) (h0 : ∀ i, P i ≠ 0) : PB B (fun i => normalize (P i)) := by
  have he : (fun i => normalize (P i)) = fun i => P i*C (P i).leadingCoeff⁻¹ := by
    funext i; simp [normalize_apply,normUnit,leadingCoeff_ne_zero.mpr (h0 i)]
  rw [he]
  exact hp.mul hp.lc.inv.C

end

def joined (p u v a b r s t : K[X]) := r*u*b + s*a*v + t*(v*b+p)
def content (u v a b r s t : K[X]) := r*u + s*a + t*(v+b)

theorem joined_mem (p u v a b r s t : K[X]) :
    (⟨joined p u v a b r s t,content u v a b r s t⟩ : Coord p) ∈ mum p u v * mum p a b := by
  have h1 : base p u ∈ mum p u v := Ideal.subset_span (by simp)
  have h2 : base p v + Y p ∈ mum p u v := Ideal.subset_span (by simp)
  have h3 : base p a ∈ mum p a b := Ideal.subset_span (by simp)
  have h4 : base p b + Y p ∈ mum p a b := Ideal.subset_span (by simp)
  let I := mum p u v * mum p a b
  have e := I.add_mem (I.add_mem (I.mul_mem_left (base p r) (Ideal.mul_mem_mul h1 h4))
    (I.mul_mem_left (base p s) (Ideal.mul_mem_mul h2 h3)))
    (I.mul_mem_left (base p t) (Ideal.mul_mem_mul h2 h4))
  convert e using 1
  apply QuadraticAlgebra.ext <;> simp [base,Y,joined,content,QuadraticAlgebra.re_mul,
    QuadraticAlgebra.im_mul]; ring

theorem im_dvd {u v a b w : K[X]} (hv : u ∣ p-v^2) (hb : a ∣ p-b^2)
    (hu : w ∣ u) (ha : w ∣ a) (hs : w ∣ v+b)
    {z : Coord p} (hz : z ∈ mum p u v * mum p a b) : w ∣ z.im := by
  refine Submodule.smul_induction_on hz ?_ ?_
  · intro x hx y hy
    have h1 := hu.trans ((re_mem u v hv x).mp hx)
    have h2 := ha.trans ((re_mem a b hb y).mp hy)
    change w ∣ (x*y).im
    rw [show (x*y).im = (x.re-v*x.im)*y.im+x.im*(y.re-b*y.im)+(v+b)*x.im*y.im by
      simp [QuadraticAlgebra.im_mul]; ring]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_right h2 _))
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hs _) _)
  · intro x y hx hy
    exact dvd_add hx hy

set_option maxHeartbeats 1000000 in
theorem primitive_sum (h : Target p) {P Q : Jac p} {u v a b : K[X]}
    (hp : Reduced P u v) (hq : Reduced Q a b) (r s t : K[X])
    (w : K[X]) (hw : w = content u v a b r s t)
    (hu : w ∣ u) (ha : w ∣ a) (hs : w ∣ v+b) :
    let m := (u*a)/(w*w)
    let z := joined p u v a b r s t / w
    m ≠ 0 ∧ m.natDegree ≤ 4 ∧ m ∣ p-z^2 ∧ cls (mum p m z) = P + Q := by
  let I := mum p u v * mum p a b
  have hi := nonzero_mul h (mum_ne p u v) (mum_ne p a b)
  obtain ⟨f,c,d,hf,hc,hd,he⟩ := frame h I hi
  have hfw : f ∣ w := by
    have hm := joined_mem p u v a b r s t
    rw [← hw,show mum p u v * mum p a b = _ from he] at hm
    obtain ⟨y,_,hy⟩ := Ideal.mem_span_singleton_mul.mp hm
    refine ⟨y.im,?_⟩
    simpa [base,QuadraticAlgebra.im_mul] using congrArg QuadraticAlgebra.im hy.symm
  have hwf : w ∣ f := by
    have hm : base p f * (base p d + Y p) ∈ I := by
      rw [he]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (Ideal.subset_span (by simp))
    simpa [base,Y,QuadraticAlgebra.im_mul] using im_dvd hp.dvd hq.dvd hu ha hs hm
  have hn : w ≠ 0 := fun e => hf (zero_dvd_iff.mp (e ▸ hwf))
  have hspan : Ideal.span {base p f} = Ideal.span {base p w} :=
    le_antisymm (Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ hwf))
      (Ideal.span_singleton_le_span_singleton.mpr (map_dvd _ hfw))
  rw [hspan] at he
  have hm := joined_mem p u v a b r s t
  rw [← hw,show mum p u v * mum p a b = _ from he] at hm
  obtain ⟨y,hy,heq⟩ := Ideal.mem_span_singleton_mul.mp hm
  have hyi : y.im = 1 := by
    apply mul_left_cancel₀ hn
    simpa [base,QuadraticAlgebra.im_mul] using congrArg QuadraticAlgebra.im heq
  have hyr : y.re = joined p u v a b r s t / w := by
    apply EuclideanDomain.eq_div_of_mul_eq_right hn
    simpa [base,QuadraticAlgebra.re_mul] using congrArg QuadraticAlgebra.re heq
  let z := joined p u v a b r s t / w
  have hv : c ∣ z-d := by simpa only [hyi,hyr,mul_one] using (re_mem _ _ hd _).mp hy
  have hcn := norm_mul (norm_mum h u v hp.dvd) (norm_mum h a b hq.dvd)
  rw [show mum p u v * mum p a b = _ from he,norm_frame h w c d hd,sq] at hcn
  have hass := assoc_base _ _ hcn
  let m := (u*a)/(w*w)
  have hmd : w*w*m = u*a := EuclideanDomain.mul_div_cancel' (mul_ne_zero hn hn) (mul_dvd_mul hu ha)
  have hmz : m ≠ 0 := by
    intro e
    apply mul_ne_zero hp.mon.ne_zero hq.mon.ne_zero
    rw [← hmd,e,mul_zero]
  have hmdeg : m.natDegree ≤ 4 := by
    have hle := natDegree_le_of_dvd (show m ∣ u*a from ⟨_,hmd.symm.trans (mul_comm _ _)⟩)
      (mul_ne_zero hp.mon.ne_zero hq.mon.ne_zero)
    exact hle.trans (natDegree_mul_le.trans (Nat.add_le_add hp.bound hq.bound))
  rw [← hmd] at hass
  have hcm := hass.of_mul_left (Associated.refl _) (mul_ne_zero hn hn)
  refine ⟨hmz,hmdeg,hcm.symm.dvd.trans ?_,?_⟩
  · change c ∣ p-z^2
    rw [show p-z^2 = p-d^2-(z-d)*(z+d) by ring]
    exact dvd_sub hd (dvd_mul_of_dvd_left hv _)
  · have hc' : mum p m z = mum p c d := by
      rw [← mum_norm h m z,← mum_norm h c d,normalize_eq_normalize hcm.symm.dvd hcm.dvd,mum_norm h c z,
        mum_norm h c d,mum_congr _ _ _ hv]
    have H := cls_mul (mum_ne p u v) (mum_ne p a b)
    rw [show mum p u v * mum p a b = _ from he,
      cls_mul (mt Ideal.span_singleton_eq_bot.mp (base_ne hn)) (mum_ne _ _ _),
      cls_principal,zero_add,hp.eq,hq.eq] at H
    exact (congrArg cls hc').trans H

def shorten (p u z : K[X]) := if u.natDegree ≤ 2 then u else (p-(z % u)^2)/u
def newOrd (u z : K[X]) := if u.natDegree ≤ 2 then z else -(z % u)

theorem normalized_red (h : Target p) (P : Jac p) (u z : K[X])
    (hu : u ≠ 0) (hd : u.natDegree ≤ 2) (hz : u ∣ p-z^2) (he : cls (mum p u z) = P) :
    Reduced P (normalize u) (z % normalize u) := by
  have hv : normalize u ∣ p-z^2 := normalize_dvd_iff.mpr hz
  refine ⟨monic_normalize hu,by simpa using hd,?_,rem_dvd hv,?_⟩
  · by_cases e : (normalize u).natDegree = 0
    · left; rw [(monic_normalize hu).natDegree_eq_zero.mp e]; simp
    · exact Or.inr (natDegree_mod_lt _ e)
  · rwa [← mum_congr _ _ _ (rem_congr _ _),mum_norm h]

theorem shortened_red (h : Target p) (P : Jac p) (u z : K[X])
    (hu : u ≠ 0) (hd : u.natDegree ≤ 4) (hz : u ∣ p-z^2) (he : cls (mum p u z) = P) :
    shorten p u z ≠ 0 ∧
    Reduced P (normalize (shorten p u z)) (newOrd u z % normalize (shorten p u z)) := by
  unfold shorten newOrd
  split
  · exact ⟨hu,normalized_red h P u z hu (by assumption) hz he⟩
  · rename_i hdeg
    let r := z % u
    let q := (p-r^2)/u
    have hq : p-r^2 = u*q := (EuclideanDomain.mul_div_cancel' hu (rem_dvd hz)).symm
    have hq0 : q ≠ 0 := by
      intro e
      rw [e,mul_zero,sub_eq_zero] at hq
      have hdeg' := quintic h
      rw [hq,natDegree_pow] at hdeg'
      omega
    have hqd : q.natDegree ≤ 2 := by
      have hm := natDegree_sub_le p (r^2)
      rw [hq,natDegree_mul hu hq0,quintic h,natDegree_pow] at hm
      have hr : r.natDegree < u.natDegree := natDegree_mod_lt z (by omega)
      omega
    have hqr : q ∣ p-r^2 := ⟨_,hq.trans (mul_comm _ _)⟩
    refine ⟨hq0,normalized_red h P q (-r) hq0 hqd (by simpa using hqr) ?_⟩
    rw [neg_mum h _ _ hqr, ← he,mum_congr _ _ _ (rem_congr u z)]
    have hh := cls_mul (mum_ne p u r) (mum_ne p q r)
    rw [(products h u r q hq).2, cls_principal] at hh
    exact (eq_neg_of_add_eq_zero_left hh.symm).symm

section
variable {ι : Type} {B : ι → ℝ} {P Q : ι → Jac p} {u z a b : ι → K[X]}

theorem bound_shorten (h : Target p) (hu : PB B u) (hz : PB B z)
    (he : ∀ i, u i ≠ 0 ∧ (u i).natDegree ≤ 4 ∧ u i ∣ p-(z i)^2 ∧
      cls (mum p (u i) (z i)) = P i) :
    PB B (fun i => U h (P i)) ∧ PB B (fun i => V h (P i)) := by
  have hq (i : ι) := shortened_red h (P i) _ _ (he i).1 (he i).2.1 (he i).2.2.1 (he i).2.2.2
  have hr := hz.mod hu
  have hs : PB B (fun i => shorten p (u i) (z i)) :=
    hu.branch (((PB.const B p).sub (hr.mul hr)).div hu)
      (by intro i; unfold shorten; split <;> simp [sq])
  have hv : PB B (fun i => newOrd (u i) (z i)) :=
    hz.branch hr.neg (by intro i; unfold newOrd; split <;> simp)
  have hn := hs.norm (fun i => (hq i).1)
  have hut := fun i => (UV h (P i)).unique h (hq i).2
  rw [funext (fun i => (hut i).1),funext (fun i => (hut i).2)]
  exact ⟨hn,hv.mod hn⟩

set_option maxHeartbeats 1200000 in
theorem bound_add (h : Target p) (hp : ∀ i, Reduced (P i) (u i) (z i))
    (hq : ∀ i, Reduced (Q i) (a i) (b i))
    (hu : PB B u) (hz : PB B z) (ha : PB B a) (hb : PB B b) :
    PB B (fun i => U h (P i+Q i)) ∧ PB B (fun i => V h (P i+Q i)) := by
  obtain ⟨r,s,hr,hs,hg⟩ := hu.bezout ha
  obtain ⟨x,t,hx,ht,hg'⟩ := ((hr.mul hu).add (hs.mul ha)).bezout (hz.add hb)
  let R i := x i*r i
  let S i := x i*s i
  let w i := content (u i) (z i) (a i) (b i) (R i) (S i) (t i)
  let c i := joined p (u i) (z i) (a i) (b i) (R i) (S i) (t i)
  have hR := hx.mul hr
  have hS := hx.mul hs
  have hw : PB B w := ((hR.mul hu).add (hS.mul ha)).add (ht.mul (hz.add hb))
  have hc : PB B c := (((hR.mul hu).mul hb).add ((hS.mul ha).mul hz)).add
    (ht.mul ((hz.mul hb).add (PB.const B p)))
  apply bound_shorten h ((hu.mul ha).div (hw.mul hw)) (hc.div hw)
  intro i
  have hwi : w i = x i*(r i*u i+s i*a i) + t i*(z i+b i) := by
    unfold w content R S; ring
  apply primitive_sum h (hp i) (hq i) (R i) (S i) (t i) (w i) rfl
  · rw [hwi]; exact (hg' i).1.trans (hg i).1
  · rw [hwi]; exact (hg' i).1.trans (hg i).2
  · rw [hwi]; exact (hg' i).2

end

theorem height_component (l : K) (u z : K[X]) (j : Fin 4) :
    logHeight₁ (chart l u z j) ≤ logHeight (chart l u z) := by
  have he : ∃ k, chart l u z k = 1 := by
    unfold chart
    split
    · exact ⟨3,rfl⟩
    · split
      · exact ⟨1,rfl⟩
      · exact ⟨0,rfl⟩
  obtain ⟨k,hk⟩ := he
  rw [logHeight₁_eq_logHeight,← hk]
  have he' : ![chart l u z j, chart l u z k] = (chart l u z) ∘ ![j,k] := by
    ext i; fin_cases i <;> rfl
  rw [he']
  exact logHeight_comp_le _ _

theorem cases_red {P : Jac p} {u z : K[X]} (hr : Reduced P u z) :
    (u.natDegree = 0 ∧ u = 1 ∧ z = 0) ∨
    (u.natDegree = 1 ∧ ∃ a b, u = X-C a ∧ z = C b) ∨
    (u.natDegree = 2 ∧ ∃ s t m n, u = quad s t ∧ z = lin m n) := by
  obtain ⟨hu,hd,hz,_,_⟩ := hr
  rcases (show u.natDegree = 0 ∨ u.natDegree = 1 ∨ u.natDegree = 2 by omega) with e|e|e
  · exact Or.inl ⟨e,hu.natDegree_eq_zero.mp e,hz.resolve_right (by omega)⟩
  · have hz0 : z.natDegree = 0 := by rcases hz with rfl|hx; simp; omega
    exact Or.inr (Or.inl ⟨e,_,_,deg_one_form u hu e,eq_C_of_natDegree_eq_zero hz0⟩)
  · have hz1 : z.natDegree ≤ 1 := by rcases hz with rfl|hx; simp; omega
    exact Or.inr (Or.inr ⟨e,_,_,_,_,deg_two_form u hu e,lin_form z hz1⟩)

theorem retrieve {P : Jac p} {u z : K[X]} (hr : Reduced P u z) (hl : p = 1+C l*X^5) :
    let s := chart l u z 1
    let t := chart l u z 2
    let d := chart l u z 3
    (u = 1 ∨ u = X-C t ∨ u = quad s t) ∧
    ((z.coeff 1)^2 = 0 ∨ (z.coeff 1)^2 = d+l*s*(s^2-t)) ∧
    ((z.coeff 0)^2 = 0 ∨ (z.coeff 0)^2 = 1+l*t^5 ∨ (z.coeff 0)^2 = 1+l*s*t^2+t*d) := by
  dsimp only
  rcases cases_red hr with ⟨_,rfl,rfl⟩|⟨_,a,b,rfl,rfl⟩|⟨_,s,t,m,n,rfl,rfl⟩
  · simp
  · have hb := hr.dvd
    rw [hl,dvd_iff_isRoot,IsRoot.def] at hb
    have e : 1+l*a^5=b^2 := by simpa [sub_eq_zero] using hb
    simp [chart_one,e]
  · have he := on_quad hl s t m n hr.dvd
    rw [chart_quad]
    simp only [Matrix.cons_val_one,Matrix.cons_val_zero]
    refine ⟨Or.inr (Or.inr rfl),Or.inr ?_,Or.inr (Or.inr ?_)⟩
    · simp [lin]
    · simpa [lin] using he.hN

section
variable {ι : Type} {B : ι → ℝ}

theorem Bound.three {a b c f : ι → K} (ha : Bound B a) (hb : Bound B b) (hc : Bound B c)
    (e : ∀ i, f i = a i ∨ f i = b i ∨ f i = c i) : Bound B f := by
  let g i := if f i = b i then b i else c i
  have hg : Bound B g := hb.branch hc (by intro i; unfold g; split <;> simp)
  apply ha.branch hg
  intro i
  unfold g
  split <;> specialize e i <;> tauto

theorem PB.three {a b c f : ι → K[X]} (ha : PB B a) (hb : PB B b) (hc : PB B c)
    (e : ∀ i, f i = a i ∨ f i = b i ∨ f i = c i) : PB B f := by
  let g i := if f i = b i then b i else c i
  have hg : PB B g := hb.branch hc (by intro i; unfold g; split <;> simp)
  apply ha.branch hg
  intro i
  unfold g
  split <;> specialize e i <;> tauto

set_option maxHeartbeats 1200000 in
theorem bound_uv (h : Target p) (hl : p = 1+C l*X^5) (P : ι → Jac p)
    (he : ∀ i, ht h l (P i) ≤ |B i|) : PB B (fun i => U h (P i)) ∧ PB B (fun i => V h (P i)) := by
  let a (j : Fin 4) i := chart l (U h (P i)) (V h (P i)) j
  have ha (j : Fin 4) : Bound B (a j) := by
    refine ⟨1,by norm_num,fun i => (height_component l _ _ _).trans ?_⟩
    rw [one_mul]
    exact (he i).trans (by linarith)
  have hret i := retrieve (UV h (P i)) hl
  have hX := PB.const B X
  have hL := Bound.const B l
  have hO := Bound.const B 1
  constructor
  · exact (PB.const B 1).three (hX.sub (ha 2).C)
      (((PB.const B (X^2)).sub ((ha 1).C.mul hX)).add (ha 2).C) (fun i => (hret i).1)
  · have hm : Bound B (fun i => (V h (P i)).coeff 1) :=
      Bound.sqrt ((Bound.const B 0).branch
        ((ha 3).add ((hL.mul (ha 1)).mul (((ha 1).pow 2).sub (ha 2)))) (fun i => (hret i).2.1))
    have hn : Bound B (fun i => (V h (P i)).coeff 0) :=
      Bound.sqrt ((Bound.const B 0).three (hO.add (hL.mul ((ha 2).pow 5)))
        ((hO.add ((hL.mul (ha 1)).mul ((ha 2).pow 2))).add ((ha 2).mul (ha 3)))
        (fun i => (hret i).2.2))
    have hv (i : ι) : V h (P i) = lin ((V h (P i)).coeff 1) ((V h (P i)).coeff 0) := by
      apply lin_form
      have hd := (UV h (P i)).bound
      rcases (UV h (P i)).small with e|e
      · simp [e]
      · omega
    rw [funext hv]
    exact (hm.C.mul hX).add hn.C

theorem tuple_le (x : Fin 4 → K) : logHeight x ≤ ∑ j, logHeight₁ (x j) := by
  let y (j : Fin 4) := ![x j, (1:K)]
  have hy (j : Fin 4) : y j ≠ 0 := fun e =>
    one_ne_zero (congrFun e 1 : (1:K) = 0)
  let f (j i : Fin 4) : Fin 2 := if i = j then 0 else 1
  let z (I : Fin 4 → Fin 2) : K := ∏ a, y a (I a)
  have e : x = z ∘ f := by
    ext j
    simp only [Function.comp_apply,z]
    rw [Finset.prod_eq_single j]
    · simp [f,y]
    · intro i _ hij; simp [f,hij,y]
    · simp
  calc
    _ = logHeight (z ∘ f) := congrArg logHeight e
    _ ≤ logHeight z := logHeight_comp_le _ _
    _ = _ := by
      simp only [logHeight₁_eq_logHeight]
      exact logHeight_fun_prod_eq hy

theorem bound_chart {u z : ι → K[X]} (hu : PB B u) (hz : PB B z) (l : K) (j : Fin 4) :
    Bound B (fun i => chart l (u i) (z i) j) := by
  have hs := (hu.coeff 1).neg
  have ht := hu.coeff 0
  have hd := ((hz.coeff 1).pow 2).sub
    (((Bound.const B l).mul hs).mul ((hs.pow 2).sub ht))
  let a : Fin 4 → K := ![0,0,0,1]
  let b (i : ι) : Fin 4 → K := ![0,1,-(u i).coeff 0,l*((u i).coeff 0)^2]
  let c (i : ι) : Fin 4 → K := ![1,-(u i).coeff 1,(u i).coeff 0,
    ((z i).coeff 1)^2-l*(-(u i).coeff 1)*((-(u i).coeff 1)^2-(u i).coeff 0)]
  have hb : Bound B (fun i => b i j) := by
    fin_cases j
    · exact Bound.const B 0
    · exact Bound.const B 1
    · exact ht.neg
    · exact (Bound.const B l).mul (ht.pow 2)
  have hc : Bound B (fun i => c i j) := by
    fin_cases j
    · exact Bound.const B 1
    · exact hs
    · exact ht
    · exact hd
  apply (Bound.const B (a j)).three hb hc
  intro i
  unfold chart
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

theorem bound_ht (h : Target p) (hl : p = 1+C l*X^5) (P Q : ι → Jac p)
    (hp : ∀ i, ht h l (P i) ≤ |B i|) (hq : ∀ i, ht h l (Q i) ≤ |B i|) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ i, ht h l (P i + Q i) ≤ c*(1+|B i|) := by
  obtain ⟨hu,hv⟩ := bound_uv h hl P hp
  obtain ⟨ha,hb⟩ := bound_uv h hl Q hq
  obtain ⟨h1,h2⟩ := bound_add h (fun i => UV h (P i)) (fun i => UV h (Q i)) hu hv ha hb
  have H (j : Fin 4) := bound_chart h1 h2 l j
  unfold Bound at H
  choose c hc using H
  refine ⟨∑ j, c j,Finset.sum_nonneg (fun j _ => (hc j).1),fun i => ?_⟩
  rw [Finset.sum_mul]
  exact (tuple_le _).trans (Finset.sum_le_sum (fun j _ => (hc j).2 i))
end

set_option maxHeartbeats 1200000 in
theorem coarse_add (h : Target p) (hl : p = 1+C l*X^5) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ P Q : Jac p, ht h l (P+Q) ≤ c*(1+ht h l P+ht h l Q) := by
  let B (x : Jac p × Jac p) := ht h l x.1 + ht h l x.2
  have h0 (P : Jac p) : 0 ≤ ht h l P := logHeight_nonneg _
  obtain ⟨c,hc,he⟩ := bound_ht (B := B) h hl Prod.fst Prod.snd
    (fun i => le_trans (le_add_of_nonneg_right (h0 _)) (le_abs_self _))
    (fun i => le_trans (le_add_of_nonneg_left (h0 _)) (le_abs_self _))
  refine ⟨c,hc,fun P Q => ?_⟩
  simpa only [B, abs_of_nonneg (add_nonneg (h0 P) (h0 Q)), add_assoc] using he (P,Q)

theorem PB.finite_image {ι : Type} {B : ι → ℝ} {f : ι → K[X]} (hf : PB B f)
    (hB : ∀ i, 0 ≤ B i) (R : ℝ) : Set.Finite (f '' {P | B P ≤ R}) := by
    obtain ⟨n,hn⟩ := hf.deg
    have he (j : Fin (n+1)) := hf.coeff j.val
    unfold Bound at he
    choose c hc using he
    let X (j : Fin (n+1)) := {x : K | logHeight₁ x ≤ c j*(1+R)}
    have hi (j : Fin (n+1)) : Finite (X j) := Northcott.finite_le (h := logHeight₁ (K := K)) (c j*(1+R))
    let Y := f '' {P | B P ≤ R}
    have mem (y : Y) (j : Fin (n+1)) : y.val.coeff j.val ∈ X j := by
      obtain ⟨y,⟨P,hp,rfl⟩⟩ := y
      have h0 := hB P
      refine ((hc j).2 P).trans (mul_le_mul_of_nonneg_left ?_ (hc j).1)
      rw [abs_of_nonneg h0]
      exact add_le_add_right (show B P ≤ R from hp) 1
    change Finite Y
    apply Finite.of_injective (fun (y : Y) (j : Fin (n+1)) => (⟨_,mem y j⟩ : X j))
    intro a b hab
    apply Subtype.ext
    ext j
    by_cases hj : j ≤ n
    · exact congrArg Subtype.val (congrFun hab ⟨j,Nat.lt_succ_of_le hj⟩)
    · have hz (y : Y) : y.val.coeff j = 0 := by
        obtain ⟨y,⟨P,hp,rfl⟩⟩ := y
        exact coeff_eq_zero_of_natDegree_lt ((hn P).trans_lt (by omega))
      rw [hz,hz]

theorem northcott_ht (h : Target p) (hl : p = 1+C l*X^5) : Northcott (ht h l) := by
  let B := ht h l
  have hB (P : Jac p) : 0 ≤ B P := logHeight_nonneg _
  obtain ⟨hu,hv⟩ := bound_uv (B := B) h hl id (fun i => le_abs_self (B i))
  have aux (f : Jac p → K[X]) (hf : PB B f) (R : ℝ) : Set.Finite (f '' {P | B P ≤ R}) :=
    hf.finite_image hB R
  constructor
  intro R
  have hfin := (aux (U h) hu R).prod (aux (V h) hv R)
  apply (hfin.image (fun z => cls (mum p z.1 z.2))).subset
  intro P hp
  exact ⟨(U h P,V h P),⟨⟨P,hp,rfl⟩,⟨P,hp,rfl⟩⟩,(UV h P).eq⟩

section
variable {G : Type} [AddCommGroup G]

theorem reps_pow (hf : (nsmulAddMonoidHom (α := G) 2).range.FiniteIndex) (n : ℕ) :
    ∃ S : Set G, S.Finite ∧ ∀ x : G, ∃ y ∈ S, ∃ t : G, x = y + (2^n:ℕ) • t := by
  classical
  induction n with
  | zero =>
    exact ⟨{0},Set.finite_singleton _,fun x => ⟨0,Set.mem_singleton _,x,by simp⟩⟩
  | succ n ih =>
    obtain ⟨S,hS,hcov⟩ := ih
    let N := (nsmulAddMonoidHom (α := G) 2).range
    have : Finite (G ⧸ N) := AddSubgroup.finiteIndex_iff_finite_quotient.mp hf
    let q : G → G ⧸ N := QuotientAddGroup.mk
    have hsur : Function.Surjective q := QuotientAddGroup.mk_surjective
    let r := Function.surjInv hsur
    let T := Set.range r
    let F (a : G × G) := a.1 + (2^n:ℕ) • a.2
    refine ⟨F '' (S ×ˢ T),(hS.prod (Set.finite_range r)).image F,fun x => ?_⟩
    obtain ⟨y,hy,t,e⟩ := hcov x
    have hq : q t = q (r (q t)) := (Function.surjInv_eq hsur _).symm
    obtain ⟨u,hu⟩ := (show t-r (q t) ∈ N from QuotientAddGroup.eq_iff_sub_mem.mp hq)
    have ht : t = (2:ℕ) • u + r (q t) := sub_eq_iff_eq_add.mp hu.symm
    refine ⟨_,⟨(y,r (q t)),⟨hy,Set.mem_range_self _⟩,rfl⟩,u,?_⟩
    change x = y + (2^n:ℕ) • r (q t) + (2^(n+1):ℕ) • u
    rw [e,pow_succ,mul_smul,add_assoc,add_comm ((2^n:ℕ) • r _),← smul_add,← ht]

theorem pow_index (hf : (nsmulAddMonoidHom (α := G) 2).range.FiniteIndex) (n : ℕ) :
    (nsmulAddMonoidHom (α := G) (2^n)).range.FiniteIndex := by
  obtain ⟨S,hS,hcov⟩ := reps_pow hf n
  let N := (nsmulAddMonoidHom (α := G) (2^n)).range
  have : Finite S := hS
  apply AddSubgroup.finiteIndex_iff_finite_quotient.mpr
  apply Finite.of_surjective (fun s : S => (QuotientAddGroup.mk s.val : G ⧸ N))
  intro q
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective q
  obtain ⟨y,hy,t,e⟩ := hcov x
  refine ⟨⟨y,hy⟩,?_⟩
  have ht : (2^n:ℕ) • t ∈ N := ⟨t,rfl⟩
  rw [e,QuotientAddGroup.mk_add,(QuotientAddGroup.eq_zero_iff _).mpr ht,add_zero]

theorem descent (H : G → ℝ) (hn : Northcott H)
    (hf : (nsmulAddMonoidHom (α := G) 2).range.FiniteIndex)
    (hg : ∃ c : ℝ, ∀ x, 4*H x-c ≤ H ((2:ℕ) • x))
    (ha : ∃ a : ℝ, 0 ≤ a ∧ ∀ x y, H (x+y) ≤ a*(1+H x+H y)) :
    Module.Finite ℤ G := by
  obtain ⟨a,ha,hadd⟩ := ha
  obtain ⟨c,hc⟩ := hg
  obtain ⟨n,hn'⟩ := pow_unbounded_of_one_lt a (show (1:ℝ) < 4 by norm_num)
  have grow (k : ℕ) : ∃ b : ℝ, ∀ x, 4^k * H x - b ≤ H ((2^k:ℕ) • x) := by
    induction k with
    | zero => exact ⟨0,fun x => by simp⟩
    | succ k ih =>
      obtain ⟨b,hb⟩ := ih
      refine ⟨4*b+c,fun x => ?_⟩
      rw [pow_succ',pow_succ',mul_smul]
      linarith only [hb x,hc ((2^k:ℕ) • x)]
  obtain ⟨b,hb⟩ := grow n
  apply Module.Finite.iff_addGroup_fg.mpr
  refine AddCommGroup.fg_of_descent (h := H) (c := fun g => a*(1+H (-g)))
    ha hn' (pow_index hf n) ?_ hb
  intro g x
  have h := hadd (-g) (g+x)
  rw [neg_add_cancel_left] at h
  linarith only [h]
end

end Fermat75.Descent
end
