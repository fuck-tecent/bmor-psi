import Conjectures.TwinPrimes.F3bgcWeilTwoFullModulusMoment.PolynomialRank

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Forms FullMoment.Affine
open scoped Classical
noncomputable section

def Height (p : BiPoly) (n : ℕ) := ∀ i, (p.coeff i).natDegree ≤ n

namespace Height
variable {p q : BiPoly} {m n : ℕ}

lemma some (p : BiPoly) : ∃ n, Height p n := by
  refine ⟨∑ j ∈ p.support, (p.coeff j).natDegree, fun i => ?_⟩
  by_cases hi : i ∈ p.support
  · exact single_le_sum (f := fun j => (p.coeff j).natDegree) (fun _ _ => Nat.zero_le _) hi
  · rw [notMem_support_iff.mp hi,natDegree_zero]
    exact Nat.zero_le _

lemma finite {I : Type} [Fintype I] (f : I → BiPoly) : ∃ m, ∀ i, Height (f i) m := by
  choose n hn using fun i => some (f i)
  exact ⟨∑ i, n i,fun i j => (hn i j).trans
    (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ i))⟩

lemma mono (hp : Height p n) (h : n ≤ m) : Height p m := fun i => (hp i).trans h

lemma zero (n : ℕ) : Height 0 n := by intro i; simp

lemma add (hp : Height p n) (hq : Height q n) : Height (p+q) n := by
  intro i
  rw [coeff_add]
  exact natDegree_add_le_of_degree_le (hp i) (hq i)

lemma sub (hp : Height p n) (hq : Height q n) : Height (p-q) n := by
  intro i
  rw [coeff_sub]
  exact (natDegree_sub_le _ _).trans (max_le (hp i) (hq i))

lemma smul (hp : Height p n) (a : K) : Height (a • p) n := by
  intro i
  rw [AddMonoidAlgebra.coeff_smul_apply]
  exact (natDegree_smul_le _ _).trans (hp i)

lemma mul (hp : Height p n) (hq : Height q m) : Height (p*q) (n+m) := by
  intro i
  rw [coeff_mul]
  apply natDegree_sum_le_of_forall_le
  exact fun x _ => natDegree_mul_le.trans (Nat.add_le_add (hp x.1) (hq x.2))

lemma sum {I : Type} (s : Finset I) (f : I → BiPoly) (h : ∀ i ∈ s, Height (f i) n) :
    Height (∑ i ∈ s, f i) n := by
  intro j
  rw [finsetSum_coeff]
  exact natDegree_sum_le_of_forall_le _ _ fun i hi => h i hi j

lemma pow (hp : Height p n) (a : ℕ) : Height (p^a) (a*n) := by
  induction a with
  | zero =>
    intro j
    rw [pow_zero, coeff_one]
    split <;> simp
  | succ a ih => rw [pow_succ,Nat.succ_mul]; exact ih.mul hp

lemma monomial (a : RingT) (k : ℕ) (h : a.natDegree ≤ n) :
    Height (C a*X^k) n := by
  intro i
  rw [coeff_C_mul_X_pow]
  split
  · exact h
  · simp

lemma const (a : RingT) (h : a.natDegree ≤ n) : Height (C a) n := by
  simpa using monomial a 0 h

lemma power (k : ℕ) : Height (X^k) 0 := by
  simpa using monomial (1 : RingT) k (n:=0) (by simp)

lemma dx (hp : Height p n) : Height (derivative p) n := by
  intro i
  rw [coeff_derivative,← Nat.cast_succ]
  refine natDegree_mul_le.trans ?_
  simpa using hp (i+1)

end Height

def halfShift (a : ℕ) : K := 1/2 - a
def kov (G : BiPoly) (a : ℕ) (q : BiPoly) : BiPoly :=
  G * derivative q + halfShift a • (derivative G * q)

lemma halfShift_ne (a : ℕ) : halfShift a ≠ 0 := by
  intro h
  have h₁ : (1:K) = (a:K) * 2 := (div_eq_iff (by norm_num : (2:K) ≠ 0)).mp (sub_eq_zero.mp h)
  have h₂ : 1 = a * 2 := by exact_mod_cast h₁
  omega

lemma kov_advance (G q : BiPoly) (a : ℕ) : kov G (a+1) (G*q) = G * kov G a q := by
  rw [kov,kov,derivative_mul,halfShift,halfShift,Nat.cast_add,Nat.cast_one,
    show 1/2-((a:K)+1) = (1/2-a)-1 by ring,sub_smul,one_smul,
    mul_add,mul_add,mul_smul_comm, mul_left_comm (derivative G) G]
  abel

lemma kov_const (G : BiPoly) (a : ℕ) (c : RingT) (p : BiPoly) :
    kov G a (C c * p) = C c * kov G a p := by
  rw [kov,kov,derivative_mul,derivative_C,zero_mul,zero_add,
    mul_add,mul_smul_comm,mul_left_comm G (C c),mul_left_comm (derivative G) (C c)]

lemma kov_add (G : BiPoly) (a : ℕ) (p q : BiPoly) :
    kov G a (p+q) = kov G a p + kov G a q := by
  simp only [kov,map_add,mul_add,smul_add]
  abel

end
end FullMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Forms FullMoment.Affine
open scoped Classical
noncomputable section
variable {G p : BiPoly} {S : RingT}

def Separator (G : BiPoly) (S : RingT) : Prop :=
  ∃ U V : BiPoly, C S = derivative G * U + G * V

lemma sep_delta {ι : Type} [Fintype ι] {B : ι → RingT} {D : RingT}
    (hb : Function.Injective B) (he : 0 < Fintype.card ι) (hd : ∀ i, delta B i ∣ D) :
    Separator (biRoots B) (D^2) := by
  rw [Separator,pow_two,map_mul C]
  exact bezout hb he hd

lemma separate_one (hm : G.Monic) (he : 1 < G.natDegree) (hs : Separator G S)
    (hp : p.natDegree < G.natDegree) :
    ∃ y z : BiPoly, y.natDegree < G.natDegree ∧ z.natDegree+1 < G.natDegree ∧
      C S * p = derivative G * y + G * z := by
  obtain ⟨U,V,h⟩ := hs
  have hg : G ≠ 1 := fun hx => by rw [hx,natDegree_one] at he; omega
  let y := modByMonic (U*p) G
  let z := derivative G * ((U*p) /ₘ G) + V*p
  have hy : y.natDegree < G.natDegree := natDegree_modByMonic_lt _ hm hg
  have hz : C S*p = derivative G*y + G*z := by
    have hh : y = U*p - G*((U*p) /ₘ G) := eq_sub_of_add_eq (modByMonic_add_div _ _)
    rw [h,hh]
    unfold z
    ring
  refine ⟨y,z,hy,?_,hz⟩
  by_cases h0 : z = 0
  · rw [h0,natDegree_zero]
    exact he
  have hv := (natDegree_sub_le (C S*p) (derivative G*y))
  rw [sub_eq_iff_eq_add'.mpr hz,natDegree_mul hm.ne_zero h0] at hv
  have h₁ := natDegree_derivative_le G
  have h₂ : (derivative G*y).natDegree ≤ (derivative G).natDegree + y.natDegree := natDegree_mul_le
  have h₃ := natDegree_C_mul_le S p
  omega

lemma uniform_division (hm : G.Monic) (he : 1 < G.natDegree) (hs : Separator G S) :
    ∃ M : ℕ, ∀ (p : BiPoly) (n : ℕ), Height p n → p.natDegree < G.natDegree →
      ∃ y z : BiPoly, y.natDegree < G.natDegree ∧ z.natDegree+1 < G.natDegree ∧
        Height y (n+M) ∧ Height z (n+M) ∧ C S * p = derivative G * y + G * z := by
  have hx (i : Fin G.natDegree) : (X^(i:ℕ) : BiPoly).natDegree < G.natDegree := by
    rw [natDegree_X_pow]
    exact i.isLt
  choose y z hy hz hv using fun i => separate_one hm he hs (hx i)
  obtain ⟨m,hy'⟩ := Height.finite y
  obtain ⟨l,hz'⟩ := Height.finite z
  refine ⟨max m l, fun p n hpn hp => ?_⟩
  let c := fun i : Fin G.natDegree => C (p.coeff (i:ℕ))
  have hc (i) : Height (c i) n := Height.const _ (hpn _)
  refine ⟨∑ i, c i * y i,∑ i, c i * z i,?_,?_,?_,?_,?_⟩
  · apply lt_of_le_of_lt _ (Nat.sub_lt (by omega : 0 < G.natDegree) (by decide : 0 < 1))
    apply natDegree_sum_le_of_forall_le
    exact fun i _ => (natDegree_C_mul_le _ _).trans (Nat.le_sub_one_of_lt (hy i))
  · have hq : (∑ i, c i * z i).natDegree ≤ G.natDegree - 2 := by
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans (by have := hz i; omega)
    omega
  · exact Height.sum _ _ fun i _ => (hc i).mul ((hy' i).mono (le_max_left _ _))
  · exact Height.sum _ _ fun i _ => (hc i).mul ((hz' i).mono (le_max_right _ _))
  · have hrep : p = ∑ i : Fin G.natDegree, c i * X^(i:ℕ) := by
      exact (p.as_sum_range_C_mul_X_pow' hp).trans
        (Fin.sum_univ_eq_sum_range (fun i => C (p.coeff i) * X^i) G.natDegree).symm
    conv_lhs => rw [hrep]
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [mul_left_comm (C S),hv]
    ring

end
end FullMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Forms FullMoment.Affine
open scoped Classical
noncomputable section
variable {G p : BiPoly} {M n : ℕ}

lemma twice_kov (G q : BiPoly) : kov G 0 (q+q) = step G q := by
  rw [kov_add,kov,step,derivative_mul,halfShift,Nat.cast_zero,sub_zero]
  module

lemma step_bounds_all (hm : G.Monic) (he : 1 < G.natDegree)
    (a : RingT) (k : ℕ) :
    (step G (C a * X^k)).natDegree ≤ G.natDegree + k - 1 ∧
    (step G (C a * X^k)).coeff (G.natDegree + k - 1) =
      a * (↑(G.natDegree + k : ℕ) + (k:RingT)) := by
  cases k with
  | succ k =>
    rw [← Nat.add_assoc, Nat.add_sub_cancel]
    exact step_bounds hm k a
  | zero =>
    rw [Nat.add_zero,pow_zero,mul_one,step,derivative_C,mul_zero,add_zero]
    constructor
    · rw [derivative_mul,derivative_C,mul_zero,add_zero]
      exact (natDegree_mul_C_le _ _).trans (natDegree_derivative_le _)
    · rw [coeff_derivative,Nat.sub_add_cancel (by omega : 1 ≤ G.natDegree),
        coeff_mul_C,hm.coeff_natDegree,← Nat.cast_succ, Nat.succ_eq_add_one,
        Nat.sub_add_cancel (by omega : 1 ≤ G.natDegree)]
      simp

lemma step_height (hg : Height G M) (hq : Height p n) : Height (step G p) (n+M) := by
  rw [step,Nat.add_comm]
  exact (hg.mul hq).dx.add (hg.mul hq.dx)

lemma poly_decrease (hm : G.Monic) (he : 1 < G.natDegree) (hg : Height G M)
    (hp : Height p n) (h : G.natDegree ≤ p.natDegree+1) :
    ∃ u : BiPoly, u.natDegree ≤ p.natDegree+1-G.natDegree ∧ Height u n ∧
      (p - step G u).natDegree < p.natDegree ∧ Height (p - step G u) (n+M) := by
  let k := p.natDegree+1-G.natDegree
  let N := G.natDegree+k+k
  have hN : (N : K) ≠ 0 := by
    exact_mod_cast (show N ≠ 0 by unfold N; omega)
  let a := p.coeff p.natDegree * C ((N:K)⁻¹)
  have ha : a.natDegree ≤ n := (natDegree_mul_C_le _ _).trans (hp _)
  obtain ⟨h1,h2⟩ := step_bounds_all hm he a k
  have hx : G.natDegree+k-1 = p.natDegree := by unfold k; omega
  rw [hx] at h1
  rw [hx,← Nat.cast_add,show G.natDegree+k+k = N from rfl] at h2
  have heq : a * (N:RingT) = p.coeff p.natDegree := by
    unfold a
    rw [mul_assoc,← map_natCast (C : K →+* RingT),← map_mul,inv_mul_cancel₀ hN,map_one,mul_one]
  rw [heq] at h2
  have hu := Height.monomial a k ha
  refine ⟨_,natDegree_C_mul_X_pow_le a k,hu,?_,(hp.mono (Nat.le_add_right _ _)).sub (step_height hg hu)⟩
  refine lt_of_le_of_lt ?_ (Nat.sub_lt (by omega : 0 < p.natDegree) (by decide : 0 < 1))
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [coeff_sub]
  rcases (show p.natDegree ≤ j by omega).eq_or_lt with hh|hh
  · rw [← hh,h2,sub_self]
  · rw [coeff_eq_zero_of_natDegree_lt hh,coeff_eq_zero_of_natDegree_lt (h1.trans_lt hh),sub_self]

lemma positive_solve (hm : G.Monic) (he : 1 < G.natDegree) (hg : Height G M)
    (p : BiPoly) (n : ℕ) (hp : Height p n) :
    ∃ q v : BiPoly, p = kov G 0 q + v ∧ q.natDegree ≤ p.natDegree+1-G.natDegree ∧
      v.natDegree+1 < G.natDegree ∧ Height q (n+p.natDegree*M) ∧ Height v (n+p.natDegree*M) := by
  by_cases h : G.natDegree ≤ p.natDegree+1
  · obtain ⟨u,hu,hu',hs,hs'⟩ := poly_decrease hm he hg hp h
    obtain ⟨q,v,heq,hq,hv,hqn,hvn⟩ := positive_solve hm he hg _ _ hs'
    have hn : n+M+(p-step G u).natDegree*M ≤ n+p.natDegree*M := by
      have hl := Nat.mul_le_mul_right M hs
      rw [Nat.succ_mul] at hl
      omega
    have hut := hu'.mono (Nat.le_add_right n (p.natDegree*M))
    refine ⟨q+(u+u),v,?_,?_,hv,(hqn.mono hn).add (hut.add hut),hvn.mono hn⟩
    · rw [kov_add,twice_kov]
      linear_combination (norm := abel) heq
    · exact natDegree_add_le_of_degree_le (hq.trans (by omega))
        (natDegree_add_le_of_degree_le hu hu)
  · refine ⟨0,p,?_,by simp,by omega,Height.zero _,hp.mono (Nat.le_add_right _ _)⟩
    simp [kov]
termination_by p.natDegree

end
end FullMoment.Connection

namespace FullMoment.Connection
open Polynomial Finset FullMoment.Forms FullMoment.Affine
open scoped Classical
noncomputable section
variable {G p : BiPoly} {S : RingT} {M n : ℕ}

structure Division (G : BiPoly) (S : RingT) (M : ℕ) : Prop where
  pos : 1 < G.natDegree
  hG : Height G M
  hS : S.natDegree ≤ M
  divide : ∀ (p : BiPoly) (n : ℕ), Height p n → p.natDegree < G.natDegree →
    ∃ y z : BiPoly, y.natDegree < G.natDegree ∧ z.natDegree+1 < G.natDegree ∧
    Height y (n+M) ∧ Height z (n+M) ∧ C S*p = derivative G*y + G*z

lemma division_exists (hm : G.Monic) (he : 1 < G.natDegree) (hs : Separator G S) :
    ∃ M, Division G S M := by
  obtain ⟨A,hA⟩ := uniform_division hm he hs
  obtain ⟨B,hB⟩ := Height.some G
  refine ⟨A+B+S.natDegree,he,hB.mono (by omega),by omega,fun p n hp h => ?_⟩
  obtain ⟨y,z,hy,hz,hy',hz',heq⟩ := hA p n hp h
  exact ⟨y,z,hy,hz,hy'.mono (by omega),hz'.mono (by omega),heq⟩

lemma pole_step (hd : Division G S M) (hp : Height p n) (h : p.natDegree < G.natDegree)
    (a : ℕ) :
    ∃ q v : BiPoly, C S*p = kov G a q + G*v ∧ q.natDegree < G.natDegree ∧
    v.natDegree+1 < G.natDegree ∧ Height q (n+M) ∧ Height v (n+M) := by
  obtain ⟨y,z,hy,hz,hy',hz',heq⟩ := hd.divide p n hp h
  let q := (halfShift a)⁻¹ • y
  have hq : q.natDegree < G.natDegree := (natDegree_smul_le _ _).trans_lt hy
  have hq' : Height q (n+M) := hy'.smul _
  refine ⟨q,z-derivative q,?_,hq,?_,hq',hz'.sub hq'.dx⟩
  · have hh : halfShift a • (derivative G * q) = derivative G * y := by
      rw [mul_smul_comm,smul_inv_smul₀ (halfShift_ne a)]
    rw [heq,kov,hh,mul_sub]
    abel
  · have hd' := natDegree_derivative_le q
    have hh := natDegree_sub_le z (derivative q)
    omega

lemma pole_solve (hd : Division G S M) (a : ℕ) (p : BiPoly) (n : ℕ) (hp : Height p n)
    (h : p.natDegree < G.natDegree) :
    ∃ q v : BiPoly, C (S^(a+1))*p = kov G (a+1) q + G^(a+1)*v ∧
      q.natDegree < G.natDegree*(a+1) ∧ v.natDegree+1 < G.natDegree ∧
      Height q (n+(a+1)*(2*M)) ∧ Height v (n+(a+1)*(2*M)) := by
  induction a generalizing p n with
  | zero =>
    obtain ⟨q,v,he,hq,hv,hq',hv'⟩ := pole_step hd hp h 1
    simp only [zero_add,pow_one,mul_one,one_mul]
    exact ⟨q,v,he,hq,hv,hq'.mono (by omega),hv'.mono (by omega)⟩
  | succ a ih =>
    obtain ⟨r,w,he,hr,hw,hr',hw'⟩ := pole_step hd hp h (a+1+1)
    obtain ⟨q,v,heq,hq,hv,hq',hv'⟩ := ih w _ hw' (by omega)
    have hsn : (S^(a+1)).natDegree ≤ (a+1)*M := by
      rw [natDegree_pow]
      exact Nat.mul_le_mul_left _ hd.hS
    refine ⟨C (S^(a+1))*r + G*q,v,?_,?_,hv,?_,?_⟩
    · rw [pow_succ S (a+1),map_mul C,mul_assoc,he,kov_add,kov_const,kov_advance,
        mul_add,mul_left_comm (C _) G w,heq,pow_succ' G (a+1)]
      ring
    · have hg := hd.pos
      rw [Nat.mul_succ G.natDegree (a+1)]
      have hr'' := natDegree_C_mul_le (S^(a+1)) r
      have hq'' : (G*q).natDegree ≤ G.natDegree+q.natDegree := natDegree_mul_le
      have := natDegree_add_le (C (S^(a+1))*r) (G*q)
      omega
    · rw [Nat.succ_mul (a+1) (2*M),← Nat.mul_assoc, mul_comm (a+1) 2, Nat.mul_assoc]
      exact (((Height.const _ hsn).mul hr').mono (by omega)).add
        ((hd.hG.mul hq').mono (by ring_nf; omega))
    · exact hv'.mono (by rw [Nat.succ_mul (a+1) (2*M)]; omega)

end
end FullMoment.Connection
