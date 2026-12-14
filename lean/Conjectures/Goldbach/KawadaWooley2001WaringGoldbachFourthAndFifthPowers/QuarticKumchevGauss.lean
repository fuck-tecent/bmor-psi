import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.QuarticKumchevFactorCut

section
namespace KawadaWooley.QuarticShift
open Finset
noncomputable section

def dividedDiff (n l : ℕ) := 4*n^3+6*n^2*l+4*n*l^2+l^3

theorem shifted_fourth (n l : ℕ) :
    (n+l)^4=n^4+l*dividedDiff n l := by unfold dividedDiff; ring

theorem left_coprime {n l d : ℕ} (hn : n.Coprime l) (hd : d ∣ dividedDiff n l) :
    n.Coprime d := by
  apply Nat.Coprime.of_dvd_right hd
  have he : dividedDiff n l = l^3+(4*n^2+6*n*l+4*l^2)*n := by unfold dividedDiff; ring
  rw [Nat.Coprime,he,Nat.gcd_add_mul_right_right]
  exact (hn.pow_right 3).gcd_eq_one

theorem gcd_shift_divides_four {n l d : ℕ} (hn : n.Coprime l) (hd : d ∣ dividedDiff n l) :
    d.gcd l ∣ 4 := by
  have he : dividedDiff n l = (4*n^3)+(6*n^2+4*n*l+l^2)*l := by unfold dividedDiff; ring
  have h := Nat.gcd_dvd_gcd_of_dvd_right l hd
  rw [he,Nat.gcd_add_mul_right_right,Nat.Coprime.gcd_mul_right_cancel_right 4 (hn.pow_left 3),Nat.gcd_comm l d] at h
  exact h.trans (Nat.gcd_dvd_right l 4)

/-- Every solution determines a fourth root of unity whose multiplication lifts n to n+l. -/
theorem exists_rotation {n l d : ℕ} (hn : n.Coprime l) (hd : d ∣ dividedDiff n l) :
    ∃ y : (ZMod d)ˣ, y^4=1 ∧ (y:ZMod d)*n=(n:ZMod d)+l := by
  let u := ZMod.unitOfCoprime n (left_coprime hn hd)
  have hu : (u:ZMod d) = n := rfl
  let t := ((n:ZMod d)+l)*(↑u⁻¹:ZMod d)
  have ht : t*(n:ZMod d) = (n:ZMod d)+l := by
    have hc : (↑u⁻¹:ZMod d)*(n:ZMod d) = 1 := by rw [←hu]; simp
    dsimp only [t]
    rw [mul_assoc,hc,mul_one]
  have hpow : ((n:ZMod d)+l)^4=(n:ZMod d)^4 := by
    have h : (((n+l)^4:ℕ):ZMod d) = ((n^4+l*dividedDiff n l:ℕ):ZMod d) := congrArg (fun k : ℕ => (k:ZMod d)) (shifted_fourth n l)
    simpa only [Nat.cast_pow,Nat.cast_add,Nat.cast_mul,(ZMod.natCast_eq_zero_iff ..).mpr hd,mul_zero,add_zero] using h
  have ht4 : t^4=1 := by
    dsimp only [t]
    rw [mul_pow,hpow,←hu,←mul_pow]
    simp
  let y : (ZMod d)ˣ := ⟨t,t^3,by simpa only [←pow_succ'] using ht4,by simpa only [←pow_succ] using ht4⟩
  exact ⟨y,Units.ext (by change t^4=1; exact ht4),ht⟩

theorem same_rotation {n m l d : ℕ} (hd : 0 < d) (y : (ZMod d)ˣ)
    (hn : (y:ZMod d)*n=(n:ZMod d)+l) (hm : (y:ZMod d)*m=(m:ZMod d)+l) :
    n ≡ m [MOD d / d.gcd l] := by
  have he : (l:ZMod d)*n=(l:ZMod d)*m := by
    linear_combination (m:ZMod d)*hn-(n:ZMod d)*hm
  have h : l*n ≡ l*m [MOD d] := (ZMod.natCast_eq_natCast_iff ..).mp (by push_cast; exact he)
  exact h.cancel_left_div_gcd hd

end
end KawadaWooley.QuarticShift
end

section
namespace KawadaWooley.QuarticKumchev
open Finset Complex
open scoped Classical
noncomputable section
variable {q : ℕ} [NeZero q]

/-- The twisted complete sum in (5.6), for an arbitrary modulus. -/
def twistedQuartic (χ : (ZMod q)ˣ → ℂ) (a : ZMod q) :=
  ∑ u : (ZMod q)ˣ, χ u*ZMod.stdAddChar (a*(u:ZMod q)^4)

private theorem twisted_energy (χ : (ZMod q)ˣ → ℂ) (hχ : ∀ u,‖χ u‖=1) {A : ℝ}
    (hA : ∀ y : (ZMod q)ˣ,((univ.filter (fun x : (ZMod q)ˣ => x^4=y^4)).card:ℝ)≤A) :
    ∑ a : ZMod q, ‖twistedQuartic χ a‖^2 ≤ (Fintype.card (ZMod q)ˣ:ℝ)*((q:ℝ)*A) := by
  let ψ := ZMod.stdAddChar (N:=q)
  have hnorm (a : ZMod q) : (Complex.normSq (twistedQuartic χ a):ℂ)=
      ∑ x : (ZMod q)ˣ, ∑ y : (ZMod q)ˣ,
        (starRingEnd ℂ (χ x)*χ y)*ψ (a*((y:ZMod q)^4-(x:ZMod q)^4)) := by
    rw [Complex.normSq_eq_conj_mul_self,twistedQuartic]
    simp only [map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    rw [←AddChar.map_neg_eq_conj]
    calc _=(starRingEnd ℂ (χ x)*χ y)*(ψ (-(a*(x:ZMod q)^4))*ψ (a*(y:ZMod q)^4)) := by dsimp only [ψ];ring
         _=_ := by rw [←AddChar.map_add_eq_mul];congr 2;ring
  have hiden : ((∑ a : ZMod q, ‖twistedQuartic χ a‖^2:ℝ):ℂ)=
      ∑ x : (ZMod q)ˣ, ∑ y ∈ univ.filter (fun y : (ZMod q)ˣ => y^4=x^4),
        (starRingEnd ℂ (χ x)*χ y)*(q:ℂ) := by
    simp only [←Complex.normSq_eq_norm_sq,Complex.ofReal_sum,hnorm]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [sum_comm,sum_filter]
    apply sum_congr rfl
    intro y _
    rw [←mul_sum,AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar q),ZMod.card]
    have he : (y:ZMod q)^4-(x:ZMod q)^4=0 ↔ y^4=x^4 := by
      rw [sub_eq_zero];exact ⟨fun hh => Units.ext hh,fun hh => congrArg (fun u : (ZMod q)ˣ => (u:ZMod q)) hh⟩
    by_cases h : y^4=x^4 <;> simp [he,h]
  calc
    _ = ‖((∑ a : ZMod q, ‖twistedQuartic χ a‖^2:ℝ):ℂ)‖ := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sum_nonneg fun _ _ => sq_nonneg _)]
    _ ≤ ∑ x : (ZMod q)ˣ, ∑ y ∈ univ.filter (fun y : (ZMod q)ˣ => y^4=x^4),(q:ℝ) := by
      rw [hiden]
      apply (norm_sum_le _ _).trans
      apply sum_le_sum
      intro x _
      apply (norm_sum_le _ _).trans_eq
      simp only [norm_mul,Complex.norm_conj,hχ,one_mul,Complex.norm_natCast]
    _ ≤ ∑ _x : (ZMod q)ˣ,(q:ℝ)*A := sum_le_sum fun x _ => by
      simpa only [sum_const,nsmul_eq_mul,mul_comm (q:ℝ)] using
        mul_le_mul_of_nonneg_right (hA x) (Nat.cast_nonneg q)
    _=_ := by simp only [sum_const,card_univ,nsmul_eq_mul]

private theorem twisted_orbit (χ : (ZMod q)ˣ → ℂ) (hχ : ∀ u,‖χ u‖=1)
    (hm : ∀ u v,χ (u*v)=χ u*χ v) (a : ZMod q) (c : (ZMod q)ˣ) :
    ‖twistedQuartic χ (a*(c:ZMod q)^4)‖=‖twistedQuartic χ a‖ := by
  have he : χ c * twistedQuartic χ (a*(c:ZMod q)^4)= twistedQuartic χ a := by
    rw [twistedQuartic,twistedQuartic,mul_sum]
    refine sum_bij (fun x _ => c*x) (fun _ _ => mem_univ _) (fun _ _ _ _ h => mul_left_cancel h) ?_ ?_
    · intro y _
      exact ⟨c⁻¹*y,mem_univ _,by simp⟩
    · intro x _
      rw [hm,Units.val_mul,mul_pow]
      simp only [mul_assoc]
  rw [←he,norm_mul,hχ,one_mul]

/-- Kumchev (5.6) in degree four. Multiplication by fourth powers of units
preserves the magnitude of the character sum, and additive Parseval bounds its
energy over all frequencies. Both multiplicity losses are bounded by the same
fourth-power fibre cardinality. -/
theorem twisted_quartic_bound {ε : ℝ} (hε : 0<ε) :
    ∃ C : ℝ,0<C ∧ ∀ (q : ℕ) [NeZero q] (χ : (ZMod q)ˣ → ℂ) (a : (ZMod q)ˣ),
      (∀ u,‖χ u‖=1) → (∀ u v,χ (u*v)=χ u*χ v) →
      ‖twistedQuartic χ (a:ZMod q)‖ ≤ C*(q:ℝ)^(1/2+ε) := by
  obtain ⟨C,hC,hf⟩ := QuarticRootFiber.unit_fiber_bound hε
  refine ⟨C,hC,?_⟩
  intro q hq χ a hχ hm
  let A := C*(q:ℝ)^ε
  let G := (ZMod q)ˣ
  let f (x : G) : ZMod q := (a:ZMod q)*(x:ZMod q)^4
  let E (k : ZMod q) := ‖twistedQuartic χ k‖^2
  have hA : 0<A := mul_pos hC (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q))) _)
  have hcard (k : ZMod q) : ((univ.filter (fun x : G => f x=k)).card:ℝ)≤A := by
    by_cases h : ∃ y : G,f y=k
    · obtain ⟨y,rfl⟩ := h
      have he (x : G) : f x=f y ↔ x^4=y^4 := by
        change ↑(a*x^4)=(↑(a*y^4):ZMod q) ↔ _
        rw [Units.val_inj,mul_right_inj]
      simpa only [he] using hf q y
    · have h₀ : univ.filter (fun x : G => f x=k)=∅ := filter_eq_empty_iff.mpr fun x _ hx => h ⟨x,hx⟩
      rw [h₀,card_empty,Nat.cast_zero];exact hA.le
  have horb : (Fintype.card G:ℝ)*E a=∑ x : G,E (f x) := by
    simp only [E,f,twisted_orbit χ hχ hm,sum_const,card_univ,nsmul_eq_mul]
  have hs : (Fintype.card G:ℝ)*E a ≤ A*((Fintype.card G:ℝ)*((q:ℝ)*A)) := by
    rw [horb,←sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=f) (fun _ _ => mem_univ _)]
    calc
      _ ≤ ∑ k : ZMod q,A*E k := sum_le_sum fun k _ => by
        calc _=∑ _x ∈ univ.filter (fun x : G => f x=k),E k := sum_congr rfl fun x hx => congrArg E (mem_filter.mp hx).2
             _≤_ := by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (hcard k) (sq_nonneg _)
      _≤_ := by rw [←mul_sum];exact mul_le_mul_of_nonneg_left (twisted_energy χ hχ (hf q)) hA.le
  have hc : (0:ℝ)<Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hpow : ((q:ℝ)^(1/2:ℝ))^2=q := by rw [←Real.rpow_mul_natCast (Nat.cast_nonneg _)];norm_num
  have he : ‖twistedQuartic χ (a:ZMod q)‖^2 ≤ ((q:ℝ)^(1/2:ℝ)*A)^2 := by
    apply (mul_le_mul_iff_right₀ hc).mp
    rw [mul_pow,hpow];convert hs using 1;ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp he |>.trans_eq ?_
  rw [Real.rpow_add (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne q)))];dsimp only [A];ring

end
end KawadaWooley.QuarticKumchev
end
