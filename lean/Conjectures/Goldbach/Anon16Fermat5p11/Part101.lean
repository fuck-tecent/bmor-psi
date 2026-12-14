import Conjectures.Goldbach.Anon16Fermat5p11.Part096

/-! The three local endgames depend only on parity of the finite valuations
of the usual signed Mumford class. -/
noncomputable section
namespace F511Quintic
open F511Field F511Half Polynomial NumberField Module
open F511Delta (SignEq)
local instance hirForDyadicFinish : Fact (Irreducible F511Half.f) := F511Quintic.hir

def EvenInput : Prop := ∀ {A V:ℚ[X]}, A.Monic → 1 ≤ A.natDegree → A.natDegree ≤ 2 →
    A ∣ f - V^2 → EvenValuation (AdjoinRoot.mk f ((-1)^A.natDegree*A))

theorem compare_scaled {e d:O} {z:K} {r:ℚ} {a:ℤ} {w:O4}
    (he:IsUnit e) (hz:z≠0) (h : (e:K)*z^2=(r:K)*(d:K))
    (ha:Odd a) (hd:res4 d=(a:O4)*w) (hw:w^62=1) :
    SignEq ((res4 e)^31) (w^31) := by
  have hd' : (res4 d)^62 = 1 := by
    rw [hd]
    rcases int_sign ha with h'|h' <;> rw [h',mul_pow,hw] <;> norm_num
  have hc := compare_sign he hz h hd'
  rw [hd] at hc
  rcases int_sign ha with h'|h'
  · rw [h',one_mul] at hc; exact hc
  · rw [h',neg_mul,one_mul,Odd.neg_pow (by decide : Odd (31:ℕ)),SignEq,neg_neg] at hc
    exact Or.symm hc

theorem mkC (a:ℚ) : AdjoinRoot.mk f (C a) = (a:K) :=
  (AdjoinRoot.mk_C _).trans (ratK _)

theorem signed_ne {A:ℚ[X]} (h:A.Monic) (hd:A.natDegree≤2) :
    AdjoinRoot.mk f ((-1)^A.natDegree*A) ≠ 0 := by
  rw [map_mul,map_pow,map_neg,map_one]
  refine mul_ne_zero (by simp) ?_
  intro he
  exact h.ne_zero (eq_zero_of_dvd_of_natDegree_lt (AdjoinRoot.mk_eq_zero.mp he)
    (by rw [f_deg];omega))

theorem near_of_even (hE : EvenInput) : NearInput := by
  intro m A V hm hA hl hd hv h
  obtain ⟨e,he,z,hz⟩ := representatives_real hA hl hd hv (hE hA hl hd hv)
  have hn : z≠0 := by
    intro h0
    exact signed_ne hA hd (by rw [hz,h0];norm_num)
  let w := (-1:ℚ[X])^A.natDegree*A
  have hw : w=C ((-1:ℚ)^A.natDegree)*A := by simp [w]
  have hshape : Shape m w := hw ▸ h.scale (by positivity : (-1:ℚ)^A.natDegree ≠ 0)
  have hdw : w.natDegree≤2 := by rw [hw]; exact (natDegree_C_mul_le _ _).trans hd
  obtain ⟨a,b,c,ha,_,hrep⟩ := hshape.normalized hdw
  let d : O := a + (2^(2*m)*b:ℤ)*beta + (2^(4*m)*c:ℤ)*beta^2
  have hde : (d:K) = ((a:ℤ):K) + ((2^(2*m)*b:ℤ):K)*B + ((2^(4*m)*c:ℤ):K)*B^2 := by
    change algebraMap O K d = _
    simp only [d,map_add,map_mul,map_pow,map_intCast]
    rfl
  have hk := congrArg (AdjoinRoot.mk f) hrep
  simp only [map_mul,map_add,map_pow,mkC,AdjoinRoot.mk_X,Rat.cast_intCast] at hk
  have hk' : (a:K) * ((e:K)*z^2) = ((w.coeff 0):K) * (d:K) := by
    rw [←hz,hde]; exact hk
  have ha0 : a≠0 := by intro h0;simp [h0] at ha
  have heq : (e:K)*z^2 = ((w.coeff 0 / a:ℚ):K)*(d:K) := by
    rw [Rat.cast_div,Rat.cast_intCast,div_mul_eq_mul_div]
    exact (eq_div_iff (by exact_mod_cast ha0 : (a:K)≠0)).mpr (by rw [mul_comm]; exact hk')
  have hzero (i:ℕ) (hi : 2 ≤ i) : (2:O4)^i = 0 := by
    rw [show i=2+(i-2) by omega,pow_add,show (2:O4)^2=0 by norm_num;exact four_eq,zero_mul]
  have hd0 : res4 d = (a:O4)*1 := by
    simp only [d,map_add,map_mul,map_pow,map_intCast]
    push_cast
    rw [hzero (2*m) (by omega),hzero (4*m) (by omega)]
    simp
  have hs := compare_scaled (candidate_unit he) hn heq ha hd0 (one_pow 62)
  rw [one_pow] at hs
  obtain ⟨hu,hv',huv⟩ := F511Delta.near_ex (res4 theta) theta_mod4 four_eq two_ne
  rcases he with rfl|rfl|rfl|rfl
  · rw [hz]; refine ⟨z,?_⟩; simp [pow_two]
  · rw [map_add,map_one] at hs; exact (hu hs).elim
  · rw [map_sub,map_one] at hs; exact (hv' hs).elim
  · rw [map_mul,map_add,map_sub,map_one] at hs; exact (huv hs).elim

theorem terminal_of_even (hE : EvenInput) : TerminalInput := by
  intro A V hA hv h
  obtain ⟨hd,a,b,c,ha,h1,h0⟩ := h
  obtain ⟨e,he,z,hz⟩ := representatives_real hA (by omega) hd.le hv (hE hA (by omega) hd.le hv)
  have hn : z≠0 := by
    intro h0
    exact signed_ne hA hd.le (by rw [hz,h0];norm_num)
  rw [hd,neg_sq,one_pow,one_mul] at hz
  have h2 := hA.coeff_natDegree
  rw [hd] at h2
  let d : O := (2*a+4*c:ℤ)+(a+4*b:ℤ)*beta+a*beta^2
  have hde : (d:K) = ((2*a+4*c:ℤ):K)+((a+4*b:ℤ):K)*B+(a:K)*B^2 := by
    change algebraMap O K d = _
    simp only [d,map_add,map_mul,map_pow,map_intCast];rfl
  have hrep : C (a:ℚ)*A=C ((2*a+4*c:ℤ):ℚ)+C ((a+4*b:ℤ):ℚ)*X+C (a:ℚ)*X^2 := by
    ext i
    simp only [coeff_C_mul,coeff_add,coeff_X_pow,coeff_X,coeff_C]
    by_cases hi : i ≤ 2
    · interval_cases i
      · simpa [h2] using h0
      · simpa [h2] using h1
      · simp [h2]
    · rw [coeff_eq_zero_of_natDegree_lt (by omega : A.natDegree < i)]
      simp [show i≠0 by omega,show 1≠i by omega,show i≠2 by omega]
  have hk := congrArg (AdjoinRoot.mk f) hrep
  simp only [map_mul,map_add,map_pow,mkC,AdjoinRoot.mk_X,Rat.cast_intCast] at hk
  have hk' : (a:K) * ((e:K)*z^2) = (d:K) := by rw [←hz,hde];exact hk
  have ha0 : a≠0 := by intro h0;simp [h0] at ha
  have heq : (e:K)*z^2 = ((a:ℚ)⁻¹:ℚ)*(d:K) := by
    rw [Rat.cast_inv,Rat.cast_intCast]
    rw [←hk',inv_mul_cancel_left₀ (by exact_mod_cast ha0 : (a:K)≠0)]
  let t := F511Delta.beta (res4 theta)
  have hd0 : res4 d = (a:O4)*((2-t)*(5-t)) := by
    simp only [d,map_add,map_mul,map_pow,map_intCast,beta_mod4]
    push_cast
    change 2*(a:O4)+4*c+(a+4*b)*t+a*t^2=_
    linear_combination ((c:O4)+b*t+2*a*t-2*a)*four_eq
  obtain ⟨h2',h5'⟩ := F511Delta.local_pow (res4 theta) theta_mod4 four_eq
  have hs := compare_scaled (candidate_unit he) hn heq ha hd0
    (by rw [mul_pow];simp [t,h2',h5'])
  obtain ⟨h1',hu,hv',huv⟩ := F511Delta.end_ex (res4 theta) theta_mod4 four_eq two_ne
  rcases he with rfl|rfl|rfl|rfl
  · rw [map_one,one_pow] at hs; exact h1' hs
  · rw [map_add,map_one] at hs; exact hu hs
  · rw [map_sub,map_one] at hs; exact hv' hs
  · rw [map_mul,map_add,map_sub,map_one] at hs; exact huv hs


theorem integral_of_even (hE : EvenInput) : IntegralInput := by
  intro x y hx hy hh
  obtain ⟨a,b,ha,hx',hxy⟩ := hh
  have hp : X-C x ∣ f-C y^2 := by
    rw [dvd_iff_isRoot]
    change eval x (f-C y^2) = 0
    rw [eval_sub,eval_pow,eval_C,hy,sub_self]
  have hs : AdjoinRoot.mk f ((-1)^(X-C x).natDegree*(X-C x)) = (x:K)-B := by
    rw [natDegree_X_sub_C,pow_one,neg_one_mul,map_neg,map_sub,AdjoinRoot.mk_X,mkC,neg_sub]
    rfl
  have hm := monic_X_sub_C x
  have hd : (X-C x).natDegree ≤ 2 := by rw [natDegree_X_sub_C]; decide
  have h := hE hm (by rw [natDegree_X_sub_C]) hd hp
  rw [hs] at h
  obtain ⟨z,hz⟩ := square_real hx h
  rw [←pow_two] at hz
  have hn : z≠0 := by
    intro h0
    exact signed_ne hm hd (by rw [hs,hz,h0];norm_num)
  let d : O := b-a*beta
  have hde : (d:K) = (b:K)-(a:K)*B := by
    change algebraMap O K d = _
    simp only [d,map_sub,map_mul,map_intCast];rfl
  have hk' : (a:K)*z^2 = (d:K) := by
    rw [←hz,hde,mul_sub]
    have hq := congrArg (algebraMap ℚ K) hx'
    simp only [map_mul,map_intCast,ratK] at hq
    rw [hq]
  have ha0 : a≠0 := by intro h0;simp [h0] at ha
  have heq : ((1:O):K)*z^2 = ((a:ℚ)⁻¹:ℚ)*(d:K) := by
    rw [Rat.cast_inv,Rat.cast_intCast,←hk',inv_mul_cancel_left₀ (by exact_mod_cast ha0 : (a:K)≠0)]
    simp
  obtain ⟨h2,h5⟩ := F511Delta.local_pow (res4 theta) theta_mod4 four_eq
  obtain ⟨he2,he5⟩ := F511Delta.point_ex (res4 theta) theta_mod4 four_eq two_ne
  have he (j:O4) (hu : (j-F511Delta.beta (res4 theta))^62=1) (hb:(b:O4)=a*j) :
      SignEq (1:O4) ((j-F511Delta.beta (res4 theta))^31) := by
    have hd0 : res4 d = (a:O4)*(j-F511Delta.beta (res4 theta)) := by
      rw [show d=(b:O)-a*beta from rfl,map_sub,map_mul,map_intCast,map_intCast,beta_mod4,hb]
      ring
    have hc := compare_scaled isUnit_one hn heq ha hd0 hu
    rw [map_one,one_pow] at hc
    exact hc
  rcases hxy with ⟨c,hc⟩|⟨c,hc⟩
  · apply he2 (he _ h2 _)
    have hc' := congrArg (Int.castRingHom O4) hc
    simp only [map_sub,map_mul,map_ofNat,Int.coe_castRingHom,four_eq,zero_mul] at hc'
    linear_combination hc'
  · apply he5 (he _ h5 _)
    have hc' := congrArg (Int.castRingHom O4) hc
    simp only [map_sub,map_mul,map_ofNat,Int.coe_castRingHom,four_eq,zero_mul] at hc'
    linear_combination hc' - a*four_eq

theorem ramified_of_even (hE:EvenInput) : Fermat511.NoRamified :=
  ramified (near_of_even hE) (terminal_of_even hE) (integral_of_even hE)

end F511Quintic
