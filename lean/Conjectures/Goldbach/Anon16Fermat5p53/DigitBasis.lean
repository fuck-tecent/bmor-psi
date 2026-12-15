import Conjectures.Goldbach.Anon16Fermat5p53.RealField
import Conjectures.Goldbach.Anon16Fermat5p11.Part031

/- Adapted from quietsmile, Anon16Fermat5p43 (77218fb19). -/
/- Real cyclotomic unit criterion, after Anon16Fermat5p17.BPrimary.
   Explicit units and inverses over the degree 26 real field. -/
section
noncomputable section
namespace F553Real.Digits

def Digit (i : ℕ) (u : R) : Prop :=
  ∃ e : R, ¬ lam ∣ e ∧ u = 1 + lam^i*e

theorem mk_digit {i : ℕ} (hi : i+1 ≤ 26) (u : R) (c : ℤ) (hc : ¬ (53:ℤ) ∣ c)
    (d w : R) (h : u = 1 + lam^i*(c:R) + lam^(i+1)*w + 53*d) : Digit i u := by
  obtain ⟨t,ht⟩ := dvd_trans (pow_dvd_pow lam hi) lam_ramified.dvd
  refine ⟨c+lam*(w+t*d),?_,?_⟩
  · intro hd
    apply hc
    apply (lam_dvd_iff c).mp
    simpa only [add_sub_cancel_right] using dvd_sub hd (dvd_mul_right lam (w+t*d))
  · rw [h,ht,pow_succ]
    ring

theorem power {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u) (a : ℕ) :
    ∃ e : R, ¬ lam ∣ e ∧ ∃ t : R, u^a=1+lam^i*(a*e+lam*t) := by
  obtain ⟨e,he,rfl⟩ := h
  refine ⟨e,he,?_⟩
  obtain ⟨b,hb⟩ := dvd_pow_self lam hi.ne'
  induction a with
  | zero => exact ⟨0,by simp⟩
  | succ a ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+b*e*(a*e+lam*t),?_⟩
    rw [pow_succ,ht,Nat.cast_succ,hb]
    ring

theorem near {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u) (a : ℕ) :
    lam^i ∣ u^a - 1 := by
  obtain ⟨e,_,t,ht⟩ := power hi h a
  rw [ht,add_sub_cancel_left]
  exact dvd_mul_right _ _

theorem sep {i : ℕ} (hi : 0 < i) {u : R} (h : Digit i u)
    {a : ℕ} (ha : a<53) (hd : lam^(i+1) ∣ u^a - 1) : a=0 := by
  obtain ⟨e,he,t,ht⟩ := power hi h a
  rw [ht,add_sub_cancel_left,pow_succ] at hd
  have hm := (mul_dvd_mul_iff_left (pow_ne_zero _ lam_prime.ne_zero)).mp hd
  have hd' : lam ∣ (a:R)*e := by
    simpa only [add_sub_cancel_right] using dvd_sub hm (dvd_mul_right lam t)
  have hc := (lam_dvd_iff a).mp (by rw [Int.cast_natCast]; exact (lam_prime.dvd_or_dvd hd').resolve_right he)
  omega

theorem mul_near {d x y : R} (hx : d ∣ x-1) (hy : d ∣ y-1) : d ∣ x*y-1 := by
  rw [show x*y-1 = (x-1)*y+(y-1) by ring]
  exact dvd_add (dvd_mul_of_dvd_left hx _) hy

theorem peel {i : ℕ} (hi : 0 < i) (hj : i+1 ≤ 26) {u : R} (hu : IsUnit u)
    (h : Digit i u) {x y : R} (hx : lam^(i+1) ∣ x-1) (hy : lam^(i+1) ∣ y-1)
    {a b : Fin 53} (hd : lam^26 ∣ u^a.val*x-u^b.val*y) :
    a=b ∧ lam^26 ∣ x-y := by
  have hd' : lam^(i+1) ∣ u^a.val-u^b.val := by
    rw [show u^a.val-u^b.val = u^a.val*x-u^b.val*y-u^a.val*(x-1)+u^b.val*(y-1) by ring]
    exact dvd_add (dvd_sub ((pow_dvd_pow lam hj).trans hd) (dvd_mul_of_dvd_right hx _))
      (dvd_mul_of_dvd_right hy _)
  have step {a b : Fin 53} (hab : b.val ≤ a.val) (hh : lam^(i+1) ∣ u^a.val-u^b.val) : a=b := by
    have he : u^a.val-u^b.val = (u^(a.val-b.val)-1)*u^b.val := by
      rw [sub_mul,←pow_add,Nat.sub_add_cancel hab,one_mul]
    rw [he] at hh
    have hd'' := (hu.pow b.val).dvd_mul_right.mp hh
    have := sep hi h (a:=a.val-b.val) (by omega) hd''
    omega
  have he : a=b := by
    rcases le_total b.val a.val with hh|hh
    · exact step hh hd'
    · exact (step hh (dvd_sub_comm.mp hd')).symm
  subst b
  rw [←mul_sub] at hd
  exact ⟨rfl,(hu.pow a.val).dvd_mul_left.mp hd⟩

theorem rational_pow (x : R) : ∃ n : ℤ, lam^26 ∣ x^53-n := by
  obtain ⟨n,y,hy⟩ := lam_residue x
  let a : R := n
  let b := lam*y
  have he : x = a+b := by unfold a b; linear_combination hy
  refine ⟨n^53,?_⟩
  rw [he,Int.cast_pow]
  change lam^26 ∣ (a+b)^53-a^53
  rw [show (a+b)^53-a^53 = b^53+53*(1*a^52*b^1 +
    26*a^51*b^2 +
    442*a^50*b^3 +
    5525*a^49*b^4 +
    54145*a^48*b^5 +
    433160*a^47*b^6 +
    2908360*a^46*b^7 +
    16723070*a^45*b^8 +
    83615350*a^44*b^9 +
    367907540*a^43*b^10 +
    1438184020*a^42*b^11 +
    5033644070*a^41*b^12 +
    15875338990*a^40*b^13 +
    45358111400*a^39*b^14 +
    117931089640*a^38*b^15 +
    280086337895*a^37*b^16 +
    609599676595*a^36*b^17 +
    1219199353190*a^35*b^18 +
    2245893545350*a^34*b^19 +
    3818019027095*a^33*b^20 +
    5999744185435*a^32*b^21 +
    8726900633360*a^31*b^22 +
    11762344331920*a^30*b^23 +
    14702930414900*a^29*b^24 +
    17055399281284*a^28*b^25 +
    18367353072152*a^27*b^26 +
    18367353072152*a^26*b^27 +
    17055399281284*a^25*b^28 +
    14702930414900*a^24*b^29 +
    11762344331920*a^23*b^30 +
    8726900633360*a^22*b^31 +
    5999744185435*a^21*b^32 +
    3818019027095*a^20*b^33 +
    2245893545350*a^19*b^34 +
    1219199353190*a^18*b^35 +
    609599676595*a^17*b^36 +
    280086337895*a^16*b^37 +
    117931089640*a^15*b^38 +
    45358111400*a^14*b^39 +
    15875338990*a^13*b^40 +
    5033644070*a^12*b^41 +
    1438184020*a^11*b^42 +
    367907540*a^10*b^43 +
    83615350*a^9*b^44 +
    16723070*a^8*b^45 +
    2908360*a^7*b^46 +
    433160*a^6*b^47 +
    54145*a^5*b^48 +
    5525*a^4*b^49 +
    442*a^3*b^50 +
    26*a^2*b^51 +
    1*a^1*b^52) by ring]
  exact dvd_add ((pow_dvd_pow lam (by decide : 26≤53)).trans (pow_dvd_pow_of_dvd
    (dvd_mul_right lam y) _)) (dvd_mul_of_dvd_left lam_ramified.dvd _)

theorem rigid {x y t : R} (hx : lam ∣ x-1) (hy : lam ∣ y-1)
    (he : x=y*t) (ht : ∃ n : ℤ, lam^26 ∣ t-n) : lam^26 ∣ x-y := by
  obtain ⟨n,hn⟩ := ht
  have hn' : lam ∣ ((n-1:ℤ):R) := by
    rw [Int.cast_sub,Int.cast_one]
    rw [show (n:R)-1=x-1-(y-1)*t-(t-n) by rw [he];ring]
    exact dvd_sub (dvd_sub hx (dvd_mul_of_dvd_left hy _))
      ((dvd_pow_self lam (by decide : 26≠0)).trans hn)
  have h6 : lam^26 ∣ (n:R)-1 := by
    obtain ⟨k,hk⟩ := (lam_dvd_iff _).mp hn'
    apply lam_ramified.dvd.trans
    exact ⟨k,by exact_mod_cast hk⟩
  rw [he,show y*t-y=y*((t-n)+((n:R)-1)) by ring]
  exact dvd_mul_of_dvd_right (dvd_add hn h6) _

open Fermat511.NormCert

def UPoly : List ℤ := [53, -6201, 217035, -3596580, 34467225, -213696795, 920540040, -2893125840, 6871173870, -12657425550, 18443677230, -21578373360, 20499454692, -15944020316, 10210456360, -5401660784, 2363226593, -853939021, 253873763, -61669740, 12108327, -1890669, 229172, -20776, 1325, -53, 1]

theorem root_eval : valAt lam UPoly = 0 := by
  norm_num [UPoly, valAt]
  linear_combination lam_eq

theorem zero_eval (n : ℕ) : valAt lam (List.replicate n 0) = 0 := by
  induction n with
  | zero => simp [valAt]
  | succ n ih => rw [List.replicate_succ,valAt,ih]; simp

def HasDigit (i : ℕ) := ∃ u : Rˣ, Digit i (u:R)

theorem certificate {i : ℕ} (hi : i+1 ≤ 26)
    (a b q d : List ℤ) (c : ℤ) (t : List ℤ)
    (hc : ¬ (53:ℤ) ∣ c)
    (hinv : times a b = plus [1] (times UPoly q))
    (he : a = plus [1] (plus (List.replicate i 0 ++ c :: t) (d.map (53 * ·)))) : HasDigit i := by
  have h : valAt lam a * valAt lam b = 1 := by
    rw [← valAt_times,hinv,valAt_plus,valAt_times,root_eval,zero_mul,add_zero]
    simp [valAt]
  refine ⟨⟨_,_,h,by rw [mul_comm,h]⟩,?_⟩
  change Digit i (valAt lam a)
  refine mk_digit hi _ c hc (valAt lam d) (valAt lam t) ?_
  rw [he,valAt_plus,valAt_plus,valAt_append,zero_eval,List.length_replicate,valAt_scale]
  norm_num [valAt]
  ring

def Family (i m : ℕ) (I : Type) [Fintype I] : Prop :=
  Fintype.card I = 53^m ∧ ∃ f : I → Rˣ, (∃ z : I, f z = 1) ∧
   (∀ a, lam^i ∣ (f a:R) - 1) ∧ (∀ a b, lam^26 ∣ (f a:R)-(f b:R) → a=b)

theorem family_nil : Family 26 0 Unit := by
  exact ⟨by simp,fun _ => 1,⟨(),rfl⟩,by simp,fun a b _ => Subsingleton.elim a b⟩

theorem family_step {i m : ℕ} {I : Type} [Fintype I] (hi : 0 < i) (hj : i+1 ≤ 26)
    (hu : HasDigit i) (hf : Family (i+1) m I) : Family i (m+1) (Fin 53 × I) := by
  obtain ⟨u,hu⟩ := hu
  obtain ⟨hc,f,⟨z,hz⟩,hn,hinj⟩ := hf
  refine ⟨?_,fun a => u ^ a.1.val * f a.2,⟨(0,z),by simp [hz]⟩,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_fin,hc,pow_succ']
  · intro a
    rw [Units.val_mul,Units.val_pow_eq_pow_val]
    exact mul_near (near hi hu _) ((pow_dvd_pow lam (by omega : i ≤ i+1)).trans (hn _))
  · rintro ⟨a,b⟩ ⟨x,y⟩ hd
    simp only [Units.val_mul,Units.val_pow_eq_pow_val] at hd
    obtain ⟨e,d⟩ := peel hi hj u.isUnit hu (hn b) (hn y) hd
    exact Prod.ext e (hinj _ _ d)

end F553Real.Digits
end
end
