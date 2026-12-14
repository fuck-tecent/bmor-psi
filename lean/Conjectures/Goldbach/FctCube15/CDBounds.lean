import Conjectures.Goldbach.FctCube15.CD
import Conjectures.Goldbach.FctCube15.Orientations
import Conjectures.Goldbach.FctCube9.AP3Strict

namespace FctCube15.CD

open FctCube9
open NumberField Algebra IsCyclotomicExtension IsCyclotomicExtension.Rat

/- For ω² + ω + 1 = 0, these are the first coordinate and the sum
of the coordinates of the fifth power of u + vω in the basis 1, ω. -/
def first5 {K : Type*} [CommRing K] (u v : K) :=
  u^5 - 10*u^3*v^2 + 10*u^2*v^3 - v^5

def total5 {K : Type*} [CommRing K] (u v : K) :=
  first5 u v + 5*u^4*v - 10*u^3*v^2 + 5*u*v^4 - v^5

section
variable {K : Type*} [CommRing K]

theorem fifth_expand (w : K) (hw : w^2+w+1=0) (u v : K) :
    (u+v*w)^5 = first5 u v + (total5 u v - first5 u v)*w := by
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  have h4 : w^4 = w := by linear_combination w*h3
  have h5 : w^5 = w^2 := by linear_combination w^2*h3
  unfold total5 first5
  linear_combination (10*u^3*v^2 + v^5)*hw + 10*u^2*v^3*h3 + 5*u*v^4*h4 + v^5*h5

private theorem fifth_unit (w : K) (hw : w^2+w+1=0) (e : K)
    (he : e=1 ∨ e= -1 ∨ e=w ∨ e= -w ∨ e=w^2 ∨ e= -w^2) :
    (e^5)^5=e := by
  have h3 : w^3 = 1 := by linear_combination (w-1)*hw
  have h6 : w^6 = 1 := by rw [show 6 = 3*2 by decide, pow_mul,h3, one_pow]
  have he6 : e^6 = 1 := by
    rcases he with h|h|h|h|h|h <;> rw [h] <;>
      norm_num [show (w^2)^6 = 1 by rw [← pow_mul, mul_comm, pow_mul,h6,one_pow], h6]
  rw [← pow_mul, show 5 * 5 = 6 * 4 + 1 by decide, pow_succ, pow_mul, he6, one_pow, one_mul]

private theorem fifth_factors (w : K) (hw : w^2+w+1=0) (a r : K)
    (hc : IsCoprime a r) (h3 : IsCoprime r 3) :
    IsCoprime (a+(r-a)*w) (a+(r-a)*w^2) := by
  let x := a+(r-a)*w
  let y := a+(r-a)*w^2
  have he : x*y = 3*a^2-3*a*r+r^2 := by
    dsimp [x,y]
    linear_combination a*(r-a)*hw + (r-a)^2*(w-1)*hw
  have ht : IsCoprime a (r-a) := by
    simpa [sub_eq_add_neg] using hc.add_mul_left_right (-1)
  have hb : IsCoprime (x*y) (r-a) := by
    rw [he,show 3*a^2-3*a*r+r^2 = a^2+(r-a)*(r-2*a) by ring]
    exact ht.pow_left.add_mul_left_left _
  have hd : IsCoprime (x*y) 3 := by
    rw [he,show 3*a^2-3*a*r+r^2 = r^2+3*(a^2-a*r) by ring]
    exact h3.pow_left.add_mul_left_left _
  have hw' : (1+2*w)^2 = -3 := by linear_combination 4*hw
  have hd' := hd.neg_right.of_isCoprime_of_dvd_right
    (show 1+2*w ∣ -3 by rw [← hw']; exact dvd_pow_self _ (by decide : 2 ≠ 0))
  have h : IsCoprime x (x-y) := by
    rw [show x-y = (r-a)*(1+2*w) by dsimp [x,y]; linear_combination -(r-a)*hw]
    exact (hb.mul_right hd').of_mul_left_left
  have hxy : IsCoprime x (-y+x*1) := by simpa [sub_eq_add_neg,add_comm] using h
  simpa using hxy.of_add_mul_left_right.neg_right

end

private theorem fifth_generic {K : Type*} [CommRing K] [CharZero K] [IsDomain K]
    [IsPrincipalIdealRing K] (w : K) (hw : w^2+w+1=0)
    (hs : Function.Surjective (fun p : ℤ × ℤ => (p.1 : K)+(p.2 : K)*w))
    (hu : ∀ e : Kˣ, (e : K)=1 ∨ (e : K)= -1 ∨ (e : K)=w ∨
      (e : K)= -w ∨ (e : K)=w^2 ∨ (e : K)= -w^2)
    {A R c : ℤ} (hc : IsCoprime A R) (h3 : ¬ (3:ℤ) ∣ R)
    (hq : 3*A^2-3*A*R+R^2=c^5) :
    ∃ u v : ℤ, A = first5 u v ∧ R = total5 u v := by
  have hc' : IsCoprime (A : K) R := by simpa using hc.map (Int.castRingHom K)
  have h3' : IsCoprime (R : K) 3 := by
    simpa using (Int.prime_three.coprime_iff_not_dvd.mpr h3).symm.map (Int.castRingHom K)
  have hq' : 3*(A:K)^2-3*(A:K)*R+(R:K)^2=(c:K)^5 := by
    simpa using congrArg (Int.castRingHom K) hq
  have hn : ((A:K)+(R-A:K)*w)*((A:K)+(R-A:K)*w^2)=(c:K)^5 := by
    linear_combination hq' + (A:K)*(R-A:K)*hw + (R-A:K)^2*(w-1)*hw
  obtain ⟨b,⟨e,he⟩⟩ := exists_associated_pow_of_mul_eq_pow' (fifth_factors w hw _ _ hc' h3') hn
  obtain ⟨⟨u,v⟩,heq⟩ := hs (b*(e:K)^5)
  change (u:K)+(v:K)*w=b*(e:K)^5 at heq
  have h := congrArg (fun x : K => x^5) heq
  rw [mul_pow,fifth_unit w hw _ (hu e),he,fifth_expand w hw] at h
  have hv : ((A,R-A) : ℤ × ℤ) = (first5 u v,total5 u v-first5 u v) := by
    apply eisenstein_coord_inj w hw
    dsimp only
    unfold total5 first5 at h ⊢
    push_cast
    exact h.symm
  rw [Prod.mk.injEq] at hv
  refine ⟨u,v,?_⟩
  omega

theorem fifth_param {A R c : ℤ} (hc : IsCoprime A R) (h3 : ¬ (3:ℤ) ∣ R)
    (hq : 3*A^2-3*A*R+R^2=c^5) :
    ∃ u v : ℤ, A = first5 u v ∧ R = total5 u v := by
  let F := CyclotomicField 3 ℚ
  let _ : IsCyclotomicExtension {3} ℚ F := CyclotomicField.isCyclotomicExtension 3 ℚ
  let _ : NumberField F := IsCyclotomicExtension.numberField {3} ℚ _
  let _ : IsPrincipalIdealRing (𝓞 F) := three_pid F
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hζ := IsCyclotomicExtension.zeta_spec 3 ℚ F
  let η := (IsPrimitiveRoot.isUnit (hζ.toInteger_isPrimitiveRoot) (by decide)).unit
  have hw : (η:𝓞 F)^2+(η:𝓞 F)+1=0 := Three.eta_sq_add_eta_add_one hζ
  have hs := eisenstein_surj_integral (η:𝓞 F) hw (isIntegralClosure_adjoin_singleton_of_prime hζ)
  have hu := eisenstein_units η (fun e => Three.Units.mem hζ e)
  exact fifth_generic (η:𝓞 F) hw hs hu hc h3 hq

private theorem fifth_mod (a : ℤ) (k : ZMod 25) :
    (k*(a : ZMod 25)^5)^5=k^4*(k*(a : ZMod 25)^5) := by
  have h : ∀ x : ZMod 25, (x^5)^5=x^5 := by decide +kernel
  rw [mul_pow,h]
  ring

set_option maxHeartbeats 1000000 in
private theorem table : ∀ u v : ZMod 25,
    let A := first5 u v
    let R := total5 u v
    (A^5=A → R^5=R → A=0 ∨ A=R) ∧
    (A^5=A → R^5=8^4*R → A=0 ∧ R=0) ∧
    (A^5=8^4*A → R^5=R → A=0) := by decide +kernel

private theorem fifth_mod_one {a x : ℤ} (h : x=a^5) :
    (x:ZMod 25)^5=x := by simpa [h] using fifth_mod a 1

private theorem fifth_mod_eight {a x : ℤ} (h : x=8*a^5) :
    (x:ZMod 25)^5=8^4*x := by simpa [h] using fifth_mod a 8

theorem test25 {A R c : ℤ} (hc : IsCoprime A R) (h3 : ¬ (3:ℤ) ∣ R)
    (hq : 3*A^2-3*A*R+R^2=c^5) :
    let x := (A : ZMod 25)
    let y := (R : ZMod 25)
    (x^5=x → y^5=y → x=0 ∨ x=y) ∧
    (x^5=x → y^5=8^4*y → x=0 ∧ y=0) ∧
    (x^5=8^4*x → y^5=y → x=0) := by
  obtain ⟨u,v,hA,hR⟩ := fifth_param hc h3 hq
  have hA' : (A : ZMod 25) = first5 (u : ZMod 25) v := by
    rw [hA]; unfold first5; push_cast; rfl
  have hR' : (R : ZMod 25) = total5 (u : ZMod 25) v := by
    rw [hR]; unfold total5 first5; push_cast; rfl
  rw [hA',hR']
  exact table _ _

open FctCube9.Mordell

theorem restrictC {s t z : ℤ} (hc : IsCoprime s t) (ho : s % 2 = 1)
    (hn : ¬ (3:ℤ) ∣ s-t) (he : C s t = z^5) :
    (25:ℤ) ∣ s ∨ (25:ℤ) ∣ t := by
  obtain ⟨a,b,r,ha,hb,hr⟩ := extractC hc ho hn he
  have hc' : IsCoprime s (s+2*t) := by
    simpa [add_comm] using ((copTwo ho).mul_right hc).add_mul_left_right 1
  have hq : 3*s^2-3*s*(s+2*t)+(s+2*t)^2=b^5 := by rw [← hb]; unfold norm; ring
  rcases (test25 hc' (by omega) hq).1 (fifth_mod_one ha) (fifth_mod_one hr) with h|h
  · exact .inl ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h)
  · have h' : ((s-(s+2*t) : ℤ) : ZMod 25) = 0 := by rw [Int.cast_sub,sub_eq_zero]; exact h
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h'
    right
    omega

theorem restrictD {s t z : ℤ} (hc : IsCoprime s t) (ho : s % 2 = 1)
    (hn : ¬ (3:ℤ) ∣ s-t) (he : D s t = z^5) :
    (50:ℤ) ∣ t := by
  obtain ⟨a,b,r,hb,h⟩ := extractD hc ho hn he
  have hc' : IsCoprime t (t-s) := by
    simpa [sub_eq_add_neg, add_comm] using hc.symm.neg_right.add_mul_left_right 1
  have hq : 3*t^2-3*t*(t-s)+(t-s)^2=b^5 := by rw [← hb]; unfold norm; ring
  have ht := test25 hc' (by omega) hq
  rcases h with ⟨_,ha,hr⟩|⟨ha,hr⟩
  · obtain ⟨h1,h2⟩ := ht.2.1 (fifth_mod_one ha) (fifth_mod_eight hr)
    have hd1 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h1
    have hd2 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h2
    have hunit := hc'.isUnit_of_dvd' hd1 hd2
    norm_num [Int.isUnit_iff] at hunit
  · have h1 := ht.2.2 (fifth_mod_eight ha) (fifth_mod_one hr)
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mp h1
    omega

end FctCube15.CD

namespace FctCube15

open FctCube9.Mordell

theorem cd5 {s t z : ℤ} (hcand : CDCandidate s t z) :
    (C s t = z^5 ∧ (5:ℤ) ∣ s*t) ∨ (D s t = z^5 ∧ (10:ℤ) ∣ t) := by
  obtain ⟨hc,ho,hn,_,he|he⟩ := hcand
  · refine .inl ⟨he,?_⟩
    rcases CD.restrictC hc ho hn he with h|h
    · exact dvd_mul_of_dvd_left (by omega) _
    · exact dvd_mul_of_dvd_right (by omega) _
  · have := CD.restrictD hc ho hn he
    exact .inr ⟨he,by omega⟩

namespace CD

/- The trace and norm of the negative of the square of ω times the
Eisenstein root are u−2v and u²−uv+v². Their fifth-power identity
allows the two branches to share a single rational curve condition. -/
theorem trace_fifth (u v : ℤ) :
    let r := u-2*v
    let n := u^2-u*v+v^2
    5*r*(r^2-2*n)^2 = 4*total5 u v + r^5 := by
  dsimp only [total5,first5]
  ring

def TraceBound : Prop := ∀ r n b : ℤ, r % 2 = 1 → b % 2 = 1 →
  5*r*(r^2-2*n)^2 = 4*b^5 + r^5 → b=r

theorem trace_collapse (h5 : TraceBound)
    {A R c b : ℤ} (hc : IsCoprime A R) (h3 : ¬ (3:ℤ) ∣ R)
    (hq : 3*A^2-3*A*R+R^2=c^5) (hr : R = b^5) (ho : R % 2 = 1) :
    A = 0 ∨ A = R := by
  obtain ⟨u,v,hA,hR⟩ := fifth_param hc h3 hq
  let r := u-2*v
  let n := u^2-u*v+v^2
  have he : 5*r*(r^2-2*n)^2 = 4*b^5 + r^5 := by
    rw [← hr,hR]
    exact trace_fifth u v
  have hd : r ∣ R := by
    refine ⟨u^4+7*u^3*v-6*u^2*v^2-2*u*v^3+v^4,?_⟩
    rw [hR]
    unfold total5 first5 r
    ring
  have hd' : b ∣ R := by rw [hr]; exact dvd_pow_self _ (by decide : 5 ≠ 0)
  have odd_of_dvd : ∀ k : ℤ, k ∣ R → k % 2 = 1 := by
    intro k hk
    by_contra H
    have := dvd_trans (by omega : (2:ℤ) ∣ k) hk
    omega
  have hro := odd_of_dvd r hd
  have hne : r ≠ 0 := by omega
  have heq := h5 r n b hro (odd_of_dvd b hd') he
  rw [heq] at he
  have hn : n ≠ 0 := by
    have hnr : r^2 ≤ 4*n := by dsimp only [r,n]; nlinarith [sq_nonneg u]
    nlinarith [sq_pos_of_ne_zero hne]
  have hprod : r*n*(n-r^2)=0 := by linarith only [he]
  have hnorm : n = r^2 := sub_eq_zero.mp
    ((mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hne hn))
  dsimp only [n,r] at hnorm
  have hv : v*(u-v)=0 := by linarith only [hnorm]
  rcases mul_eq_zero.mp hv with hv|hu
  · right
    rw [hA,hR,hv]
    unfold total5 first5
    ring
  · left
    rw [hA,sub_eq_zero.mp hu]
    unfold first5
    ring

end CD

theorem excludeCDTrace (h5 : CD.TraceBound)
    {s t z : ℤ} (hcand : CDCandidate s t z) : False := by
  obtain ⟨hc,ho,hn,hz,he|he⟩ := hcand
  · obtain ⟨_,b,r,_,hb,hr⟩ := CD.extractC hc ho hn he
    have hc' : IsCoprime s (s+2*t) := by
      simpa [add_comm] using ((CD.copTwo ho).mul_right hc).add_mul_left_right 1
    have hq : 3*s^2-3*s*(s+2*t)+(s+2*t)^2=b^5 := by
      rw [← hb]; unfold CD.norm; ring
    have h := CD.trace_collapse h5 hc' (by omega) hq hr (by omega)
    have ht : t = 0 := by omega
    subst t
    have hunit := Int.isUnit_iff.mp (hc.isUnit_of_dvd (dvd_zero s))
    have e : z^5 = (1:ℤ)^5 := by
      rw [← he]
      rcases hunit with rfl|rfl <;> norm_num [C]
    have := (show Odd (5 : ℕ) by decide).pow_injective e
    simp [this] at hz
  · have ht := CD.restrictD hc ho hn he
    obtain ⟨_,b,r,hb,⟨ht',_,_⟩|⟨_,hr⟩⟩ := CD.extractD hc ho hn he
    · omega
    have hc' : IsCoprime t (t-s) := by
      simpa [sub_eq_add_neg, add_comm] using hc.symm.neg_right.add_mul_left_right 1
    have hq : 3*t^2-3*t*(t-s)+(t-s)^2=b^5 := by
      rw [← hb]; unfold CD.norm; ring
    have h := CD.trace_collapse h5 hc' (by omega) hq hr (by omega)
    have h0 : t = 0 := by omega
    have ez : z^5 = 0 := by rw [← he,h0]; simp [D]
    have hz0 := eq_zero_of_pow_eq_zero ez
    simp [hz0] at hz

end FctCube15
