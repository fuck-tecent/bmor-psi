import Conjectures.Erdos.Oai14Beal.JetsPart01
import Conjectures.Erdos.P364.Coordinate
import Conjectures.Erdos.P364.Height
import Mathlib.RingTheory.RootsOfUnity.Lemmas

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, specialize the EMW inequality and prove step-one bounds.
-/

/- Derivation.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal
noncomputable section

variable {p : ℕ} [Fact p.Prime] {J : Jet p} {x y : PadicAlgCl p}
variable {a b c d e : ℝ} {dx dy : ℂ_[p]}

structure Guard (J : Jet p) (x : PadicAlgCl p) (a d : ℝ) : Prop where
  val : VBound p x a
  der : VBound p (J.D x) d

lemma proxy_eq (hx : J.Proxy x dx a) (he : dx = dy) : J.Proxy x dy a := he ▸ hx

lemma proxy_solve (hx : J.Proxy x dx a) (hy : J.Proxy y dy a) (he : x = y) :
    VBound p (dx-dy) a := by
  subst y
  exact (hy.err.sub hx.err).congr (by ring)

lemma proxy_zero (hx : J.Proxy x dx a) (he : x = 0) : VBound p dx a := by
  simpa using proxy_solve hx (Jet.Proxy.zero (j := J)) he

lemma guard_of_proxy (hx : J.Proxy x dx a) (hd : d ≤ a) (hb : VBound p dx d) :
    Guard J x a d := ⟨hx.val,(hx.der_iff hd).mpr hb⟩

lemma proxy_clear (hx : J.Proxy x dx a) (hb : VBound p dx a) : J.Proxy x 0 a :=
  ⟨hx.val,by rw [sub_zero]; exact (hx.der_iff le_rfl).mpr hb⟩

namespace Guard

lemma arbitrary (hx : JBound x a d) (J : Jet p) : Guard J x a d := ⟨hx.val,hx.der J⟩
lemma nat (n : ℕ) : Guard J (n : PadicAlgCl p) 0 0 := arbitrary (JBound.natCast n) _
lemma int (n : ℤ) : Guard J (n : PadicAlgCl p) 0 0 := arbitrary (JBound.intCast n) _
lemma zero : Guard J 0 a d := arbitrary JBound.zero _
lemma one : Guard J 1 0 0 := arbitrary JExact.one.bound _
lemma mono (hx : Guard J x a d) (ha : b ≤ a) (hd : e ≤ d) : Guard J x b e :=
  ⟨hx.val.mono ha,hx.der.mono hd⟩
lemma congr (hx : Guard J x a d) (he : x = y) : Guard J y a d := he ▸ hx
lemma clear (hx : Guard J x a d) (he : c ≤ a) (hf : c ≤ d) : J.Proxy x 0 c :=
  ⟨hx.val.mono he,by rw [sub_zero]; exact hx.der.mono hf⟩
lemma flat (hx : Guard J x a a) : J.Proxy x 0 a := hx.clear le_rfl le_rfl
lemma neg (hx : Guard J x a d) (hd : d ≤ a := by first | exact le_rfl | linarith) :
    Guard J (-x) a d :=
  guard_of_proxy (J.proxy hx.val).neg hd hx.der.neg
lemma add (hx : Guard J x a d) (hy : Guard J y a d)
    (hd : d ≤ a := by first | exact le_rfl | linarith) : Guard J (x+y) a d :=
  guard_of_proxy ((J.proxy hx.val).add (J.proxy hy.val)) hd (hx.der.add hy.der)
lemma sub (hx : Guard J x a d) (hy : Guard J y a d)
    (hd : d ≤ a := by first | exact le_rfl | linarith) : Guard J (x-y) a d :=
  guard_of_proxy ((J.proxy hx.val).sub (J.proxy hy.val)) hd (hx.der.sub hy.der)

lemma mul (hx : Guard J x a d) (hy : Guard J y b e)
    (h₁ : c ≤ a + b) (h₂ : c ≤ a + e) (h₃ : c ≤ b + d) :
    Guard J (x*y) (a+b) c :=
  guard_of_proxy ((J.proxy hx.val).mul (J.proxy hy.val)) h₁
    (((hx.val.coe.mul hy.der).mono h₂).add ((hy.val.coe.mul hx.der).mono h₃))

lemma mul_flat (hx : Guard J x a a) (hy : Guard J y b b) : Guard J (x*y) (a+b) (a+b) :=
  hx.mul hy le_rfl le_rfl (add_comm ..).le

lemma mul_zero (hx : Guard J x 0 0) (hy : Guard J y 0 0) : Guard J (x*y) 0 0 := by
  simpa using hx.mul_flat hy

lemma mul_left (hx : Guard J x a d) (hy : Guard J y 0 0) (hd : d ≤ a) :
    Guard J (y*x) a d := by
  simpa using hy.mul hx (c := d) (by linarith) (by linarith) (by linarith)

lemma mul_right (hx : Guard J x a d) (hy : Guard J y 0 0) (hd : d ≤ a) :
    Guard J (x*y) a d := by rw [mul_comm]; exact hx.mul_left hy hd

lemma pow_unit (hx : Guard J x 0 0) (k : ℕ) : Guard J (x^k) 0 0 := by
  induction k with
  | zero => rw [pow_zero]; exact one
  | succ k ih => rw [pow_succ]; exact ih.mul_zero hx

lemma inv_unit (hx : Guard J x 0 d) (he : VExact p x 0) (hd : d ≤ 0) :
    Guard J x⁻¹ 0 d := by
  have hp := (J.proxy hx.val).inv he
  rw [neg_zero] at hp
  refine guard_of_proxy hp hd ?_
  have hc := (he.coe.inv.pow 2).bound.neg.mul hx.der
  simpa using hc

lemma div_unit (hx : Guard J x a d) (hy : Guard J y 0 e) (he : VExact p y 0)
    (hd : d ≤ a) (hf : e ≤ 0) (hg : d ≤ a + e) : Guard J (x/y) a d := by
  rw [div_eq_mul_inv]
  simpa using hx.mul (hy.inv_unit he hf) (c := d) (by simpa using hd) hg (by simp)

end Guard

end
end BealWork.Cover
end

/- Proximity.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal BealWork.Triples
open Finset Polynomial
noncomputable section

section
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {u t z : K}

omit [IsUltrametricDist K] in
lemma norm_one_of_twelve (ht : t^12 = 1) : ‖t‖ = 1 := by
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : 12 ≠ 0)).mp
  rw [← norm_pow,ht,norm_one,one_pow]

lemma root_distance (hu : IsPrimitiveRoot u 12) (z : K) :
    ∃ j : ℕ, j < 12 ∧ ‖z-u^j‖*‖(12:K)‖ ≤ ‖z^12-1‖ := by
  obtain ⟨j,hj,hmin⟩ := exists_min_image (range 12) (fun j => ‖z-u^j‖)
    (nonempty_range_iff.mpr (by decide))
  let t := u^j
  have ht : t^12 = 1 := by rw [show t = u^j from rfl,← pow_mul,mul_comm,pow_mul,hu.pow_eq_one,one_pow]
  have hn := norm_one_of_twelve ht
  have h1 (w : K) (hw : w^12 = 1) : ‖z-t‖ ≤ ‖z-w‖ := by
    obtain ⟨r,hr,rfl⟩ := hu.eq_pow_of_pow_eq_one hw
    exact hmin _ (mem_range.mpr hr)
  have h2 (k : ℕ) : ‖1-u^(k+1)‖ ≤ ‖z-u^(k+1)*t‖ := by
    have hv : (u^(k+1)*t)^12 = 1 := by
      rw [mul_pow,ht,← pow_mul,mul_comm (k+1),pow_mul,hu.pow_eq_one,one_pow,one_mul]
    calc
      _ = ‖t-u^(k+1)*t‖ := by rw [show t-u^(k+1)*t = (1-u^(k+1))*t by ring,norm_mul,hn,mul_one]
      _ ≤ max ‖t-z‖ ‖z-u^(k+1)*t‖ := by
        simpa using IsUltrametricDist.norm_add_le_max (t-z) (z-u^(k+1)*t)
      _ = _ := max_eq_right (by rw [norm_sub_rev]; exact h1 _ hv)
  have he : z^12-1 = (∏ k ∈ range 11, (z-u^(k+1)*t))*(z-t) := by
    have hp := X_pow_sub_C_eq_prod hu (by decide) ht
    apply_fun Polynomial.eval z at hp
    rw [show 12 = 11+1 from rfl,prod_range_succ'] at hp
    simpa only [eval_sub,eval_pow,eval_X,eval_C,eval_mul,eval_prod,pow_zero,one_mul] using hp
  have hr : ∏ k ∈ range 11, (1-u^(k+1)) = (12:K) := by
    rw [IsPrimitiveRoot.prod_one_sub_pow_eq_order (n := 11) hu]
    norm_num
  refine ⟨j,mem_range.mp hj,?_⟩
  change ‖z-t‖*‖(12:K)‖ ≤ _
  rw [he,norm_mul,mul_comm,← hr,norm_prod,norm_prod]
  exact mul_le_mul_of_nonneg_right (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun k _ => h2 k))
    (norm_nonneg _)

end

variable {p : ℕ} [hp : Fact p.Prime] {s i z : PadicAlgCl p} {n : ℕ}

def twoVal (p : ℕ) : ℝ := if p = 2 then 1 else 0
def threeVal (p : ℕ) : ℝ := if p = 3 then 1 else 0

lemma two_exact : VExact p (2 : PadicAlgCl p) (twoVal p) := VExact.two
lemma three_exact : VExact p (3 : PadicAlgCl p) (threeVal p) := by
  simpa only [Nat.cast_ofNat,threeVal] using VExact.prime (p:=p) Nat.prime_three

lemma twelve_exact : VExact p (12 : PadicAlgCl p) (2*twoVal p + threeVal p) := by
  have ht := ((two_exact (p := p)).pow 2).mul three_exact
  norm_num at ht
  exact ht

lemma val_nat {q : ℕ} (hq : q ≠ 0) :
    VExact p (q:PadicAlgCl p) (q.factorization p) := by
  rw [Nat.factorization_def _ hp.out]
  exact VExact.natCast hq

lemma imag_exact (hi : i^2 = -1) : VExact p i 0 := by
  have he : VExact p (i^2) 0 := hi.symm ▸ VExact.one.neg
  simpa using he.of_pow (by decide)

lemma Point.exact_unit (h : Point i n z) : VExact p z 0 := by
  obtain ⟨a,ha⟩ := VExact.exists (p := p) h.ne
  have h2 : VBound p (2:PadicAlgCl p) 0 := by simpa using VBound.natCast (p:=p) (K:=PadicAlgCl p) 2
  have hb : VBound p (z^6 - (z^6)⁻¹) 0 := by
    rw [h.equation]
    simpa using (h2.mul (imag_exact h.imag_sq).bound).mul (VBound.natCast n)
  by_cases e : a = 0
  · rwa [← e]
  have hu := ha.pow 6
  have hv := hu.sub_of_ne hu.inv (by norm_num; intro he; apply e; linarith)
  have := hv.bound_iff.mp hb
  rw [le_min_iff] at this
  norm_num at this
  exfalso; apply e; linarith

lemma proximity_eq {m : ℕ} (p : ℕ) (hm : 2 ≤ m) :
    proximity p m = (m:ℝ) - twoVal p - threeVal p := by
  unfold proximity twoVal threeVal
  split_ifs <;> grind

theorem active_proximity (a : Axis s i) (h : Point i n z) (hm : 2 ≤ n.factorization p) :
    ∃ j : ℕ, j < 12 ∧ VBound p (z-phase s i^j) (proximity p (n.factorization p)) := by
  obtain ⟨j,hj,hb⟩ := root_distance a.phase_primitive z
  have he : z^12-1 = 2*i*(n:PadicAlgCl p)*z^6 := by linear_combination h.eqn
  have hv := ((two_exact.mul (imag_exact a.imag_sq)).mul (val_nat (p := p)
    (by have := h.large; omega : n ≠ 0))).mul (h.exact_unit.pow 6)
  rw [← he,add_zero,mul_zero,add_zero] at hv
  have hr : VBound p ((12:PadicAlgCl p)*(z-phase s i^j)) (twoVal p + n.factorization p) :=
    hv.bound.of_norm_le (by rw [norm_mul,mul_comm]; exact hb)
  refine ⟨j,hj,twelve_exact.cancel_left ?_⟩
  apply hr.mono
  rw [proximity_eq _ hm]
  linarith

end
end BealWork.Cover
end

/- QuadraticJet.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {s i t : PadicAlgCl p} {J : Jet p}

def loss (p : ℕ) : ℝ := if p = 2 then 0 else if p = 3 then 1/2 else 1
lemma loss_nonneg (p : ℕ) : 0 ≤ loss p := by unfold loss; split_ifs <;> norm_num
lemma two_nonneg (p : ℕ) : 0 ≤ twoVal p := by unfold twoVal; split_ifs <;> norm_num
lemma three_nonneg (p : ℕ) : 0 ≤ threeVal p := by unfold threeVal; split_ifs <;> norm_num

lemma sqrt_exact (hs : s^2 = 3) : VExact p s (threeVal p/2) := by
  have hx : VExact p (s^2) (threeVal p) := hs.symm ▸ three_exact
  simpa using hx.of_pow (by decide)

lemma axis_guard (hs : s^2 = 3) (hJ : VBound p (J.D s) 0) : Guard J s 0 0 :=
  ⟨(sqrt_exact hs).bound.mono (div_nonneg (three_nonneg p) (by norm_num)),hJ⟩

lemma root_unit (ht : t^12 = 1) : VExact p t 0 := by
  simp [VExact,norm_one_of_twelve ht]

lemma phase_guard (a : Axis s i) (hJ : Guard J s 0 0) : Guard J (phase s i) 0 0 := by
  let u := phase s i
  have he : u*u-s*u+1=0 := by
    dsimp [u]
    linear_combination (phase s i) * a.phase_sum - a.phase_pair
  have hv : VBound p u 0 := (root_unit a.phase_twelve).bound
  have hu := J.proxy hv
  have hq := (hu.mul hu).sub (hJ.flat.mul hu)
  rw [zero_add] at hq
  have hd := proxy_zero (hq.add Jet.Proxy.one) he
  have hc : u+u-s=i := by unfold u phase; ring
  refine ⟨hv,(imag_exact a.imag_sq).coe.cancel_left ?_⟩
  change VBound p ((i:ℂ_[p])*J.D u) (0+0)
  rw [zero_add,← hc]
  apply hd.congr
  simp only [PadicComplex.coe_eq,map_sub,map_add]
  ring

lemma imag_guard (a : Axis s i) (hJ : Guard J s 0 0) : Guard J i 0 0 :=
  ((phase_guard a hJ).pow_unit 3).congr a.phase_cube

lemma phase_bar_guard (a : Axis s i) (hJ : Guard J s 0 0) : Guard J (phase s (-i)) 0 0 :=
  phase_guard ⟨a.real_sq,by rw [neg_sq,a.imag_sq]⟩ hJ

lemma two_guard (hs : s^2 = 3) (hJ : Guard J s 0 0) :
    Guard J 2 (twoVal p) (twoVal p) := by
  by_cases hp2 : p = 2
  · have h₂ : VExact p (2 : PadicAlgCl p) 1 := by simpa [twoVal,hp2] using two_exact (p := p)
    have hs₀ : VExact p s 0 := by simpa [threeVal,hp2] using sqrt_exact hs
    have hu : VExact p (2-s) 0 := by
      rw [← neg_sub s 2]
      exact (hs₀.sub_of_lt h₂.bound (by norm_num)).neg
    have he : (s-1)^2 = (2-s)*2 := by linear_combination hs
    have hx : VExact p (s-1) (1/2) := by
      have hg := hu.mul h₂
      rw [← he,zero_add] at hg
      simpa using hg.of_pow (by decide)
    have ht : Guard J (2:PadicAlgCl p) 0 0 := by simpa using Guard.nat (J := J) 2
    have hf := (J.proxy hx.bound).pow 2
    norm_num at hf
    have hy : J.Proxy ((s-1)^2) 0 1 := by
      apply proxy_clear hf
      have hh := (h₂.coe.bound.mul hx.coe.bound).mul (hJ.sub Guard.one).der
      rw [PadicComplex.coe_eq,map_ofNat] at hh
      exact hh.mono (by norm_num)
    have hz := (ht.sub hJ).flat.mul (J.proxy h₂.bound)
    rw [zero_add] at hz
    have hd := proxy_solve hz hy he.symm
    rw [twoVal,ite_eq_left hp2]
    refine ⟨h₂.bound,hu.coe.cancel_left ?_⟩
    simpa using hd
  rw [twoVal,ite_eq_right hp2]
  simpa using Guard.nat (J := J) 2

lemma three_guard (hs : s^2 = 3) (hJ : Guard J s 0 0) :
    Guard J 3 (threeVal p) (threeVal p/2) := by
  have hv : Guard J s (threeVal p/2) 0 := ⟨(sqrt_exact hs).bound,hJ.der⟩
  have ht := hv.mul hv (c := threeVal p/2) (by linarith [three_nonneg p]) (by simp) (by simp)
  rw [← sq,hs,add_halves] at ht
  exact ht

lemma base_prime_guard (hs : s^2 = 3) (hJ : Guard J s 0 0) :
    Guard J (p : PadicAlgCl p) 1 (1-loss p) := by
  by_cases h2 : p = 2
  · rw [show (p:PadicAlgCl p) = 2 by exact_mod_cast h2]
    simpa [loss,twoVal,h2] using two_guard hs hJ
  by_cases h3 : p = 3
  · rw [show (p:PadicAlgCl p) = 3 by exact_mod_cast h3]
    convert three_guard hs hJ using 1 <;> norm_num [loss,threeVal,h3]
  rw [loss,ite_eq_right h2,ite_eq_right h3]
  exact Guard.arbitrary JExact.self.bound _

end
end BealWork.Cover
end

/- PowerGuard.lean -/
section
private lemma emw_pow_zero {A : Type*} [Monoid A] (z : A) : z^0 = 1 := pow_zero _

 
namespace BealWork.Cover
open OAI.NumberTheory.Beal
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {x y : PadicAlgCl p} {J : Jet p} {a b L : ℝ}

lemma Guard.mul_loss (hx : Guard J x a (a-L)) (hy : Guard J y b (b-L)) (hl : 0 ≤ L) :
    Guard J (x*y) (a+b) (a+b-L) :=
  hx.mul hy (by linarith) (by linarith) (by linarith)

lemma Guard.pow_loss (hx : Guard J x a (a-L)) (hl : 0 ≤ L) (k : ℕ) :
    Guard J (x^k) (k*a) (k*a-L) := by
  induction k with
  | zero =>
    rw [emw_pow_zero,Nat.cast_zero,zero_mul]
    exact one.mono le_rfl (by linarith)
  | succ k ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact ih.mul_loss hx hl

lemma Guard.nat_multiple (hJ : Guard J (p : PadicAlgCl p) 1 (1-L)) (hl : 0 ≤ L)
    {n m : ℕ} (hd : p^m ∣ n) :
    Guard J (n:PadicAlgCl p) (m:ℝ) ((m:ℝ)-L) := by
  obtain ⟨k,hk⟩ := hd
  rw [hk,Nat.cast_mul,Nat.cast_pow]
  simpa only [mul_one,add_zero] using
    (hJ.pow_loss hl m).mul_right (Guard.nat k) (by linarith)

lemma Guard.nat_factor (hJ : Guard J (p : PadicAlgCl p) 1 (1-L)) (hl : 0 ≤ L) (n : ℕ) :
    Guard J (n:PadicAlgCl p) (n.factorization p) ((n.factorization p:ℝ)-L) :=
  hJ.nat_multiple hl (Nat.ordProj_dvd _ _)

lemma Guard.square_root {d : ℝ} (hv : VExact p x a) (he : Guard J (x^2) (2*a) d)
    (hd : d ≤ 2*a) : Guard J x a (d-twoVal p-a) := by
  refine ⟨hv.bound,?_⟩
  have ht := (J.proxy hv.bound).pow 2
  norm_num at ht
  have hf := (ht.der_iff hd).mp he.der
  have hc := (two_exact (p := p)).coe.mul hv.coe
  rw [PadicComplex.coe_eq,map_ofNat] at hc
  apply hc.cancel_left
  rw [show twoVal p + a + (d-twoVal p-a) = d by ring]
  exact hf

lemma Guard.power_root {d w : ℝ} {r : ℕ} (hv : VExact p x 0)
    (he : Guard J (x^r) 0 d) (hd : d ≤ 0) (hr : VExact p (r:PadicAlgCl p) w) :
    Guard J x 0 (d-w) := by
  refine ⟨hv.bound,?_⟩
  have ht := (J.proxy hv.bound).pow r
  simp only [show (↑r:ℝ)*0=0 by simp] at ht
  have hc := hr.coe.mul (hv.coe.pow (r-1))
  rw [PadicComplex.coe_eq,map_natCast,show (↑(r-1):ℝ)*0=0 by simp,add_zero] at hc
  apply hc.cancel_left
  rw [show w + (d-w) = d by ring]
  exact (ht.der_iff hd).mp he.der

end
end BealWork.Cover
end

/- Eta.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal BealWork.Triples
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {s i z : PadicAlgCl p} {J : Jet p}
variable {n : ℕ}

def eta (i z : PadicAlgCl p) (n : ℕ) := z^6-i*(n:PadicAlgCl p)
def rVal (p n : ℕ) := (n^2-1).factorization p

lemma Point.eta_sq (h : Point i n z) : (eta i z n)^2 = 1-(n:PadicAlgCl p)^2 := by
  unfold eta
  linear_combination h.eqn + (n:PadicAlgCl p)^2 * h.imag_sq

lemma n_sq_ne (hn : 1 < n) : n^2-1 ≠ 0 :=
  (Nat.sub_pos_of_lt (one_lt_pow₀ hn (by decide : (2:ℕ) ≠ 0))).ne'

lemma sq_sub_cast (p : ℕ) [Fact p.Prime] (hn : 1 < n) :
    ((n^2-1:ℕ) : PadicAlgCl p) = (n:PadicAlgCl p)^2-1 := by
  rw [Nat.cast_sub (one_lt_pow₀ hn (by decide : (2:ℕ) ≠ 0)).le,Nat.cast_pow,Nat.cast_one]

lemma Point.eta_val (h : Point i n z) : VExact p (eta i z n) ((rVal p n:ℝ)/2) := by
  have he := (val_nat (p := p) (n_sq_ne h.large)).neg
  rw [sq_sub_cast p h.large,neg_sub,← h.eta_sq] at he
  simpa [rVal] using he.of_pow (by decide)

lemma eta_der (hs : s^2 = 3) (hJ : Guard J s 0 0) (h : Point i n z) (hp2 : p ≠ 2) :
    Guard J (eta i z n) ((rVal p n:ℝ)/2) ((rVal p n:ℝ)/2-loss p) := by
  have he := ((base_prime_guard hs hJ).nat_factor (loss_nonneg _) (n^2-1)).neg
    (by linarith [loss_nonneg p])
  rw [sq_sub_cast p h.large,neg_sub,← h.eta_sq] at he
  let r := (rVal p n:ℝ)
  have hr : 2*(r/2) = (rVal p n:ℝ) := by dsimp [r]; ring
  have hg : Guard J (eta i z n ^ 2) (2*(r/2)) (r-loss p) := by rw [hr]; exact he
  have hu := Guard.square_root h.eta_val hg (by rw [hr]; unfold r; linarith [loss_nonneg p])
  convert hu using 1
  unfold twoVal r
  rw [ite_eq_right hp2]
  ring

lemma eta_zero (h : Point i n z) (hp2 : p ≠ 2) (hr : rVal p n = 0) :
    Guard J (eta i z n) 0 0 := by
  have ht : VExact p (eta i z n) 0 := by simpa [hr] using h.eta_val
  have he : Guard J (eta i z n ^ 2) (2*0) 0 := by
    rw [h.eta_sq,mul_zero]
    exact Guard.one.sub ((Guard.nat n).pow_unit _)
  simpa [twoVal,hp2] using Guard.square_root ht he (by norm_num)

lemma eta_integer (hs : s^2 = 3) (hJ : Guard J s 0 0) (h : Point i n z) (hp2 : p ≠ 2)
    (hr : loss p ≤ (rVal p n:ℝ)/2 ∨ rVal p n = 0) : Guard J (eta i z n) 0 0 := by
  rcases hr with hr|hr
  · exact (eta_der hs hJ h hp2).mono (by positivity) (by linarith)
  exact eta_zero h hp2 hr

lemma eta_three_integer (hs : s^2 = 3) (hJ : Guard J s 0 0) (h : Point i n z) (hp3 : p = 3) :
    Guard J (eta i z n) 0 0 := by
  apply eta_integer hs hJ h (by omega)
  by_cases he : rVal p n = 0
  · exact Or.inr he
  left
  have hm : (1:ℝ) ≤ rVal p n := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr he)
  simp only [loss,ite_eq_right (by omega : p ≠ 2),ite_eq_left hp3]
  linarith

lemma inactive_large (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hp2 : p ≠ 2) (hp3 : p ≠ 3) :
    Guard J z 0 (-defect p (n.factorization p) (rVal p n)) := by
  let d := -defect p (n.factorization p) (rVal p n)
  have hd : d ≤ 0 := neg_nonpos.mpr (defect_nonneg _ _ _)
  have he : Guard J (eta i z n) 0 d := by
    by_cases hr : rVal p n = 0
    · exact (eta_zero (J := J) h hp2 hr).mono le_rfl hd
    have hg := eta_der a.real_sq hJ h hp2
    apply hg.mono (by positivity)
    unfold d defect loss
    rw [ite_eq_right hp3,ite_eq_right hp2,ite_eq_right hp3]
    split
    · next hr1 => rw [hr1]; norm_num
    next hr1 =>
      have hr2 : (2:ℝ) ≤ rVal p n := by exact_mod_cast (show 2 ≤ rVal p n by omega)
      linarith
  have hy : Guard J (z^6) 0 d := by
    have hn := ((imag_guard a hJ).mul_zero (Guard.nat n)).mono le_rfl hd
    exact (he.add hn hd).congr (sub_add_cancel _ _)
  have h6 : VExact p (↑(6:ℕ):PadicAlgCl p) 0 := by
    have hf := (two_exact (p := p)).mul three_exact
    norm_num [twoVal,threeVal,hp2,hp3] at hf ⊢
    exact hf
  simpa only [sub_zero] using Guard.power_root h.exact_unit hy hd h6

end
end BealWork.Cover
end

/- SignThree.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal BealWork.Triples
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime] {s i z u t : PadicAlgCl p} {J : Jet p}
variable {n : ℕ} {r : ℝ}

lemma sign_near (hp2 : p ≠ 2) (hu : VBound p u 0) (hr : VExact p (u^2-1) r) :
    ∃ t : PadicAlgCl p, (t = 1 ∨ t = -1) ∧ VExact p (u-t) r ∧ VExact p (u+t) 0 := by
  have h₂ : VExact p (2:PadicAlgCl p) 0 := by simpa [twoVal,hp2] using two_exact (p := p)
  rw [show u^2-1=(u-1)*(u+1) by ring] at hr
  obtain ⟨a,ha⟩ := VExact.exists (p := p) (left_ne_zero_of_mul hr.ne)
  obtain ⟨b,hb⟩ := VExact.exists (p := p) (right_ne_zero_of_mul hr.ne)
  have h₁ : 0 ≤ a := ha.bound_iff.mp (hu.sub VExact.one.bound)
  have h₀ : 0 ≤ b := hb.bound_iff.mp (hu.add VExact.one.bound)
  have hab := hr.unique (ha.mul hb)
  have hv := hb.bound.sub_min ha.bound
  rw [show (u+1)-(u-1)=2 by ring] at hv
  have hs := h₂.bound_iff.mp hv
  rcases min_le_iff.mp hs with h|h
  · refine ⟨1,Or.inl rfl,?_,?_⟩
    · rwa [show r = a by linarith]
    rwa [show (0:ℝ) = b by linarith]
  refine ⟨-1,Or.inr rfl,?_,?_⟩
  · rw [sub_neg_eq_add,show r=b by linarith]
    exact hb
  rw [← sub_eq_add_neg,show (0:ℝ)=a by linarith]
  exact ha

lemma sign_int (ht : t = 1 ∨ t = -1) : Guard J t 0 0 := by
  rcases ht with rfl|rfl
  · exact Guard.one
  exact Guard.one.neg

lemma nat_shift_guard (hJ : Guard J (p:PadicAlgCl p) 1 (1-loss p)) (hn : 1 < n)
    (ht : t = 1 ∨ t = -1) (hr : VExact p ((n:PadicAlgCl p)-t) r) :
    Guard J ((n:PadicAlgCl p)-t) r (r-loss p) := by
  obtain ⟨m,hm,he⟩ : ∃ m : ℕ, m ≠ 0 ∧ (n:PadicAlgCl p)-t = m := by
    rcases ht with rfl|rfl
    · exact ⟨n-1,by omega,by rw [Nat.cast_sub hn.le,Nat.cast_one]⟩
    exact ⟨n+1,by omega,by rw [Nat.cast_add,Nat.cast_one,sub_neg_eq_add]⟩
  rw [he] at hr ⊢
  rw [hr.unique (val_nat hm)]
  exact hJ.nat_factor (loss_nonneg _) _

lemma sign_cube (ht : t = 1 ∨ t = -1) : t^3 = t := by
  rcases ht with rfl|rfl <;> norm_num

lemma sign_val (ht : t = 1 ∨ t = -1) : VExact p t 0 := by
  rcases ht with rfl|rfl
  · exact VExact.one
  exact VExact.one.neg

lemma sign_branch (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hp3 : p = 3) :
    ∃ w : PadicAlgCl p, VExact p w 0 ∧ Guard J w 0 0 ∧
      Guard J (z^6-w^3) ((rVal p n:ℝ)/2) ((rVal p n:ℝ)/2-1/2) := by
  have hp2 : p ≠ 2 := by omega
  have hv := val_nat (p := p) (n_sq_ne h.large)
  rw [sq_sub_cast p h.large] at hv
  obtain ⟨t,ht,hr,_⟩ := sign_near hp2 (VBound.natCast n) hv
  have hx := nat_shift_guard (base_prime_guard a.real_sq hJ) h.large ht hr
  have hy := eta_der a.real_sq hJ h hp2
  have hl : loss p = 1/2 := by norm_num [loss,hp3]
  rw [hl] at hx hy
  let r := (rVal p n:ℝ)
  have hn : 0 ≤ r := by unfold r; positivity
  have hu : Guard J ((n:PadicAlgCl p)-t) (r/2) (r/2-1/2) :=
    hx.mono (show r/2 ≤ r by linarith) (show r/2-1/2 ≤ r-1/2 by linarith)
  have hi := imag_guard a hJ
  refine ⟨-i*t,?_,hi.neg.mul_zero (sign_int ht),?_⟩
  · simpa using (imag_exact a.imag_sq).neg.mul (sign_val ht)
  have he : (-i*t)^3 = i*t := by
    rw [mul_pow,neg_pow,show i^3 = i^2*i by ring,a.imag_sq,sign_cube ht]
    norm_num
  rw [he]
  exact (hy.add (hu.mul_left hi (by linarith)) (by linarith)).congr (by unfold eta; ring)

lemma sign_center (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hp3 : p = 3) (hm : n.factorization p = 1) :
    ∃ w : PadicAlgCl p, VExact p w 0 ∧ Guard J w 0 0 ∧ Guard J (z^6-w^3) 1 (1/2) := by
  have hu := eta_three_integer a.real_sq hJ h hp3
  have hv := val_nat (p := p) (show n ≠ 0 by have := h.large; omega)
  rw [hm,Nat.cast_one] at hv
  have ht : VExact p (eta i z n ^ 2-1) 2 := by
    rw [h.eta_sq,sub_right_comm,sub_self,zero_sub]
    simpa using (hv.pow 2).neg
  obtain ⟨t,hs,_,hd⟩ := sign_near (by omega) hu.val ht
  refine ⟨t,sign_val hs,sign_int hs,?_⟩
  have hn := (base_prime_guard a.real_sq hJ).nat_factor (loss_nonneg _) n
  rw [hm,Nat.cast_one,show 1-loss p = 1/2 by norm_num [loss,hp3]] at hn
  have hf := (hn.mul hn (c := 1/2) (by norm_num) (by norm_num) (by norm_num)).neg
    (by norm_num)
  have hg := hf.div_unit (hu.add (sign_int hs)) hd (by norm_num) le_rfl (by norm_num)
  have he : Guard J (eta i z n-t) 1 (1/2) := by
    apply (hg.mono (by norm_num : (1:ℝ) ≤ 1+1) le_rfl).congr
    apply (div_eq_iff hd.ne).mpr
    have ht2 : t^2 = 1 := by rcases hs with rfl|rfl <;> norm_num
    linear_combination -h.eta_sq + ht2
  rw [sign_cube hs]
  exact (he.add (hn.mul_left (imag_guard a hJ) (by norm_num)) (by norm_num)).congr
    (by unfold eta; ring)

end
end BealWork.Cover
end

/- ShiftTaylor.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal
noncomputable section

variable {p : ℕ} [Fact p.Prime] {J : Jet p}
variable {s x : PadicAlgCl p} {dx : ℂ_[p]} {a b c : ℝ}

lemma shift_square (h : J.Proxy (x-1) dx a) (ht : J.Proxy 2 0 b)
    (hc : c ≤ 2*a) (hc' : c ≤ b+a) :
    J.Proxy (x^2-1) (2*(x:ℂ_[p])*dx) c := by
  have he := ((h.pow 2).mono (by norm_num; exact hc : c ≤ (↑(2:ℕ):ℝ)*a)).add
    ((ht.mul h).mono hc')
  convert he using 1
  · ring
  · simp only [PadicComplex.coe_eq,map_sub,map_one,map_ofNat,Nat.cast_ofNat]
    norm_num
    ring

lemma shift_cube (h : J.Proxy (x-1) dx a) (ht : J.Proxy 3 0 b)
    (hc : c ≤ 3*a) (hc' : c ≤ b+2*a) (hc'' : c ≤ b+a) :
    J.Proxy (x^3-1) (3*(x:ℂ_[p])^2*dx) c := by
  have h1 := (h.pow 3).mono (by norm_num; exact hc : c ≤ (↑(3:ℕ):ℝ)*a)
  have h2 := (ht.mul (h.pow 2)).mono (by norm_num; exact hc' : c ≤ b+(↑(2:ℕ):ℝ)*a)
  have h3 := (ht.mul h).mono hc''
  convert (h1.add h2).add h3 using 1
  · ring
  · simp only [PadicComplex.coe_eq,map_sub,map_one,map_ofNat,map_pow,Nat.cast_ofNat]
    norm_num
    ring

lemma shift_twelve (hs : s^2 = 3) (hJ : Guard J s 0 0)
    (h : J.Proxy (x-1) dx a) (ha : 1 ≤ a) :
    J.Proxy (x^12-1) (12*(x:ℂ_[p])^11*dx) (a+2*twoVal p+threeVal p/2) := by
  have h₂ := (two_guard hs hJ).flat
  have h₃ := (three_guard hs hJ).clear (by linarith [three_nonneg p] : threeVal p/2 ≤ threeVal p)
    le_rfl
  have hv : twoVal p ≤ 1 := by unfold twoVal; split <;> norm_num
  have hw : threeVal p ≤ 1 := by unfold threeVal; split <;> norm_num
  have he := two_nonneg p
  have hf := three_nonneg p
  have h2 := shift_square h h₂ (c := a+twoVal p) (by linarith) (by linarith)
  have h4 := shift_square h2 h₂ (c := a+2*twoVal p) (by linarith) (by linarith)
  have h12 := shift_cube h4 h₃ (c := a+2*twoVal p+threeVal p/2)
    (by linarith) (by linarith) (by linarith)
  convert h12 using 1
  · ring
  · simp only [PadicComplex.coe_eq,map_pow]
    ring

end
end BealWork.Cover
end

/- CubeThree.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal
noncomputable section

variable {p : ℕ} [Fact p.Prime] {x s z w : PadicAlgCl p} {J : Jet p} {r : ℝ}

lemma cube_near (hp3 : p = 3) (hx : VExact p x 0) (hr : r ≤ 3/2)
    (hy : VBound p (x^3-1) r) : VBound p (x-1) (r/3) := by
  by_cases h0 : x-1=0
  · rw [h0]; exact VBound.zero
  obtain ⟨a,ha⟩ := VExact.exists (p := p) h0
  apply ha.bound_iff.mpr
  by_contra! hh
  have h3 : VExact p (3:PadicAlgCl p) 1 := by simpa [threeVal,hp3] using three_exact (p := p)
  have h1 := (ha.pow 3).add_of_lt ((h3.mul hx).mul ha).bound (by norm_num; linarith)
  rw [show (x-1)^3+3*x*(x-1)=x^3-1 by ring] at h1
  have h2 := h1.bound_iff.mp hy
  norm_num at h2
  linarith

lemma cube_guard (hs : s^2 = 3) (hJ : Guard J s 0 0) (hp3 : p = 3)
    (hx : VExact p x 0) (hr : r ≤ 3/2) (hy : Guard J (x^3-1) r (r-1/2)) :
    Guard J x 0 (r-3/2) := by
  have hv := cube_near hp3 hx hr hy.val
  have ht : J.Proxy 3 0 (1/2) := by
    have hf := three_guard hs hJ
    rw [show threeVal p = 1 by simp [threeVal,hp3]] at hf
    exact hf.clear (by norm_num) le_rfl
  have hu := shift_cube (J.proxy hv) ht (c := r-1/2) (by linarith) (by linarith) (by linarith)
  have hd := (hu.der_iff le_rfl).mp hy.der
  have hc := (three_exact (p := p)).coe.mul (hx.coe.pow 2)
  rw [PadicComplex.coe_eq,map_ofNat,show threeVal p = 1 by simp [threeVal,hp3],mul_zero,add_zero] at hc
  have hf : VBound p (J.D (x-1)) (r-3/2) := by
    apply hc.cancel_left
    rw [show 1+(r-3/2)=r-1/2 by ring]
    exact hd
  have hz : Guard J (x-1) 0 (r-3/2) := ⟨hx.bound.sub VExact.one.bound,hf⟩
  exact (hz.add (Guard.one.mono le_rfl (by linarith)) (by linarith)).congr (sub_add_cancel _ _)

lemma sixth_guard (hs : s^2 = 3) (hJ : Guard J s 0 0) (hp3 : p = 3)
    (hz : VExact p z 0) (hw : VExact p w 0) (hg : Guard J w 0 0)
    (hr : r ≤ 3/2) (hy : Guard J (z^6-w^3) r (r-1/2)) :
    Guard J z 0 (r-3/2) := by
  have hu : VExact p (w^3) 0 := by simpa using hw.pow 3
  have hh : Guard J ((z^2/w)^3-1) r (r-1/2) := by
    rw [div_pow,← pow_mul,show 2*3=6 from rfl,← div_self hu.ne,← sub_div]
    exact hy.div_unit (hg.pow_unit _) hu (by linarith) le_rfl (by linarith)
  have hx : VExact p (z^2/w) 0 := by simpa using (hz.pow 2).div hw
  have he := cube_guard hs hJ hp3 hx hr hh
  have hd : Guard J (z^2) 0 (r-3/2) :=
    (he.mul_right hg (by linarith)).congr (div_mul_cancel₀ _ hw.ne)
  have h2 : VExact p (↑(2:ℕ):PadicAlgCl p) 0 := by simpa [twoVal,hp3] using two_exact (p := p)
  simpa only [sub_zero] using Guard.power_root hz hd (by linarith) h2

end
end BealWork.Cover
end

/- ActiveJet.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal BealWork.Triples
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {s i x z t c : PadicAlgCl p} {J : Jet p}
variable {m n : ℕ}

lemma slope_eq (hm : 2 ≤ m) (p r : ℕ) :
    BealWork.Triples.slope p m r = proximity p m - loss p := by
  rw [proximity_eq _ hm]
  unfold BealWork.Triples.slope twoVal threeVal loss
  split_ifs <;> grind

lemma proximity_one (p : ℕ) (hm : 2 ≤ m) : 1 ≤ proximity p m := by
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  unfold proximity
  rw [ite_eq_left hm]
  split <;> linarith

lemma normalized_derivative (hs : s^2 = 3) (hJ : Guard J s 0 0) (hm : 2 ≤ m)
    (hc : Guard J c m ((m:ℝ)-loss p)) (he : x^12-1 = 2*c*x^6)
    (hn : VBound p (x-1) (proximity p m)) :
    Guard J (x-1) (proximity p m) (proximity p m - loss p) := by
  have ha := proximity_one p hm
  have hm' : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hx : VExact p x 0 := by
    simpa using VExact.one.add_of_lt hn (by linarith : 0 < proximity p m)
  let d := J.D (x-1)
  have hy : J.Proxy x d 0 := by
    simpa [d] using ((J.proxy hn).mono (by linarith : 0 ≤ proximity p m)).add Jet.Proxy.one
  let D := twoVal p + m - loss p
  have hl := loss_nonneg p
  have hb : D ≤ proximity p m + 2*twoVal p + threeVal p/2 := by
    unfold D
    rw [proximity_eq _ hm]
    unfold twoVal threeVal loss
    split_ifs <;> grind
  have hL := (shift_twelve hs hJ (J.proxy hn) ha).mono hb
  have hC : Guard J (2*c) (twoVal p + m) D :=
    (two_guard hs hJ).mul hc (by unfold D; linarith) (by unfold D; linarith) (by unfold D; linarith)
  have hR := (hC.clear (by unfold D; linarith : D ≤ twoVal p + m) le_rfl).mul (hy.pow 6)
  simp only [mul_zero,add_zero] at hR
  have hD := proxy_solve hL hR he
  have hv := (hx.pow 6).sub_of_lt hc.val (by simpa using hm')
  have hu := ((twelve_exact (p := p)).mul (hx.pow 5)).mul hv
  simp only [mul_zero,add_zero] at hu
  refine ⟨hn,hu.coe.cancel_left ?_⟩
  rw [show 2*twoVal p+threeVal p+(proximity p m-loss p) = D by
    unfold D; rw [proximity_eq _ hm]; ring]
  apply hD.congr
  simp only [d,PadicComplex.coe_eq,map_mul,map_pow,map_sub,map_ofNat,Nat.cast_ofNat]
  norm_num
  ring

lemma active_guard (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hm : 2 ≤ n.factorization p) (ht : t^12 = 1) (hg : Guard J t 0 0)
    (hn : VBound p (z-t) (proximity p (n.factorization p))) :
    Guard J (z-t) (proximity p (n.factorization p)) (proximity p (n.factorization p)-loss p) := by
  let x := z/t
  have h₁ := root_unit ht
  have ht0 := h₁.ne
  have hp' := base_prime_guard a.real_sq hJ
  have hN := hp'.nat_factor (loss_nonneg p) n
  have hL := loss_nonneg p
  have hc := (hN.mul_left (imag_guard a hJ) (by linarith)).mul_right (hg.pow_unit 6) (by linarith)
  have hx : x*t = z := div_mul_cancel₀ _ ht0
  have he : x^12-1 = 2*(i*(n:PadicAlgCl p)*t^6)*x^6 := by
    have hh := h.eqn
    rw [← hx,mul_pow,mul_pow,ht,mul_one] at hh
    linear_combination hh
  have hv := hn.div h₁
  rw [sub_div,div_self ht0,sub_zero] at hv
  have hk := normalized_derivative a.real_sq hJ hm hc he hv
  exact (hk.mul_right hg (by linarith)).congr (by rw [sub_mul,one_mul,hx])

theorem active_root_guard (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hm : 2 ≤ n.factorization p) (j r : ℕ)
    (hn : VBound p (z-phase s i^j) (proximity p (n.factorization p))) :
    Guard J (z-phase s i^j) (proximity p (n.factorization p))
      (BealWork.Triples.slope p (n.factorization p) r) := by
  rw [slope_eq hm]
  exact active_guard a hJ h hm (by rw [← pow_mul,mul_comm j,pow_mul,a.phase_twelve,one_pow])
    ((phase_guard a hJ).pow_unit _) hn

end
end BealWork.Cover
end

/- InactiveJet.lean -/
section
namespace BealWork.Cover
open OAI.NumberTheory.Beal BealWork.Triples
noncomputable section

variable {p : ℕ} [Fact p.Prime] {s i z : PadicAlgCl p} {J : Jet p}
variable {n : ℕ}

lemma inactive_three (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hp3 : p = 3) :
    Guard J z 0 (-defect p (n.factorization p) (rVal p n)) := by
  unfold defect
  rw [ite_eq_left hp3]
  split_ifs with hm
  · obtain ⟨w,hw,hg,hy⟩ := sign_center a hJ h hp3 hm
    have hu : Guard J (z^6-w^3) 1 (1-1/2) := by convert hy using 1; norm_num
    convert sixth_guard a.real_sq hJ hp3 h.exact_unit hw hg (by norm_num) hu using 1
    norm_num
  obtain ⟨w,hw,hg,hy⟩ := sign_branch a hJ h hp3
  let c := min (3/2:ℝ) ((rVal p n:ℝ)/2)
  have hc : c ≤ 3/2 := min_le_left _ _
  have hv : c ≤ (rVal p n:ℝ)/2 := min_le_right _ _
  have hu := sixth_guard a.real_sq hJ hp3 h.exact_unit hw hg hc
    (hy.mono hv (by linarith))
  rw [show -max 0 (3/2-(rVal p n:ℝ)/2) = c-3/2 by unfold c; grind]
  exact hu

theorem inactive_guard (a : Axis s i) (hJ : Guard J s 0 0) (h : Point i n z)
    (hd : 4 ∣ n) (hm : ¬ 2 ≤ n.factorization p) :
    Guard J z 0 (BealWork.Triples.slope p (n.factorization p) (rVal p n)) := by
  rw [BealWork.Triples.slope,ite_eq_right hm]
  have hp2 : p ≠ 2 := by
    intro e
    apply hm
    rw [e]
    exact two_center h.large hd
  by_cases hp3 : p = 3
  · exact inactive_three a hJ h hp3
  exact inactive_large a hJ h hp2 hp3

end
end BealWork.Cover
end
