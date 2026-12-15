import Conjectures.Goldbach.Anon16Fermat5p41.Part7Twists
import Conjectures.Goldbach.Anon16Fermat5p41.Part8Halving
import Conjectures.Goldbach.Anon16Fermat5p41.Part6Window

/- A comparison of the normalized top four coefficients with the
   corresponding unit modulo the fiftieth power of a uniformizer. -/
noncomputable section
namespace F541Half.COverlap
open Polynomial CLocalTwo F541Profile Fermat541.C41
open LocalTwo (B down)
local instance : CharZero B := baseZero

variable {D K : Type*} [CommRing D] [Field K] [Algebra D K]
variable {b : D} {ι : B →+* D} {t : K} {p E : B[X]} {L : Ideal Rational} {G : Integral}

def fullSum (b : D) := b^8+b^6+b^4+b^2
def halfSum (b : D) := b^8+b^6+b^2

private def fullLift : B[X] :=
  (-5)*X^3+(-5)^2*X^2+(-5)^3*X+(-5)^4
private def halfLift : B[X] :=
  (-5)*X^3+(-5)^3*X+(-5)^4

private theorem full_mod : fullLift.map down = allBits := by
  have h : (-5:GoodTwo.K[X])=1 := by
    rw [← map_ofNat (C : GoodTwo.K →+* GoodTwo.K[X]) 5,←map_neg,
      show (-5:GoodTwo.K)=1 by decide,map_one]
  simp only [fullLift,allBits,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_neg,Polynomial.map_ofNat,map_X,h,one_pow,one_mul]

private theorem half_mod : halfLift.map down = halfBits := by
  have h : (-5:GoodTwo.K[X])=1 := by
    rw [← map_ofNat (C : GoodTwo.K →+* GoodTwo.K[X]) 5,←map_neg,
      show (-5:GoodTwo.K)=1 by decide,map_one]
  simp only [halfLift,halfBits,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,
    Polynomial.map_neg,Polynomial.map_ofNat,map_X,h,one_pow,one_mul]

private theorem full_weight (ι : B →+* D) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) :
    weighted ι b 4 fullLift = (-5)^4*fullSum b := by
  apply hl
  rw [weighted_eval _ _ _ ht (by unfold fullLift;compute_degree!)]
  simp only [fullLift,fullSum,eval₂_add,eval₂_mul,eval₂_pow,eval₂_neg,eval₂_ofNat,eval₂_X,
    map_mul,map_pow,map_neg,map_ofNat,map_add,←ht]
  ring

private theorem half_weight (ι : B →+* D) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) :
    weighted ι b 4 halfLift = (-5)^4*halfSum b := by
  apply hl
  rw [weighted_eval _ _ _ ht (by unfold halfLift;compute_degree!)]
  simp only [halfLift,halfSum,eval₂_add,eval₂_mul,eval₂_pow,eval₂_neg,eval₂_ofNat,eval₂_X,
    map_mul,map_pow,map_neg,map_ofNat,map_add,←ht]
  ring

private theorem lift_relation {n : ℕ} {q T : B[X]} {d : D}
    (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) (hu : ∀ d : D, ¬ b ∣ d → IsUnit d)
    (he : E.natDegree ≤ n) (hq : q.natDegree ≤ n) (hT : T.natDegree ≤ 4)
    (hh : Lo n (E.map down*X^4-q.map down*T.map down))
    (hw : weighted ι b 4 T = (-5)^4*d) :
    b^10 ∣ weighted ι b n E - weighted ι b n q*d := by
  let U := E*X^4-q*T
  have hU : U.natDegree ≤ n+4 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add he (natDegree_X_pow _).le)
    · exact natDegree_mul_le.trans (Nat.add_le_add hq hT)
  have hred : Lo n (U.map down) := by
    simpa only [U,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X] using hh
  have hD : b^10 ∣ weighted ι b (n+4) U := by
    apply Finset.dvd_sum
    intro j _
    by_cases hj : n ≤ j
    · rw [Lo,degree_lt_iff_coeff_zero] at hred
      have hz := hred j hj
      rw [coeff_map] at hz
      have h2 := h.zero _ hz
      rw [← h.two] at h2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((pow_dvd_pow b (show 10 ≤ 41 by decide)).trans h2) _) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _
  have hv : weighted ι b (n+4) U =
      (-5)^4*(weighted ι b n E - weighted ι b n q*d) := by
    rw [mul_sub,mul_left_comm ((-5:D)^4) _ d,←hw]
    apply hl
    rw [weighted_eval _ _ _ ht hU,map_sub,map_mul,map_pow,map_neg,map_ofNat,
      weighted_eval _ _ _ ht he,map_mul,weighted_eval _ _ _ ht hq,
      weighted_eval _ _ _ ht hT,←ht]
    unfold U
    rw [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_mul,mul_add 2 n 4,pow_add]
    ring
  rw [hv] at hD
  obtain ⟨r,hr⟩ := ((hu _ h.odd).pow 4).exists_left_inv
  simpa only [←mul_assoc,hr,one_mul] using dvd_mul_of_dvd_right hD r

private theorem shift_gap [IsDomain D] {s u d Q e : D} (h : Dyadic ι down b)
    (he : Q = s^2+2*u) (hn : ¬ b ∣ Q) (hd : b^10 ∣ u-Q*d)
    {r : ℕ} (hr : r = 22 ∨ r = 24) (hg : Gap b r (e*(1+2*d))) : Gap b r (e*Q) := by
  have hs : ¬ b ∣ s := by
    intro hx
    apply hn
    rw [he,←h.two]
    exact dvd_add (dvd_pow hx (by decide)) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  apply (hg.mul_square h.prime hs).shift
  have hc : b^10 ∣ u-s^2*d := by
    have h2 : b^10 ∣ 2*u*d := by
      rw [← h.two]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _) _
    rw [show u-s^2*d=(u-Q*d)+2*u*d by rw [he];ring]
    exact dvd_add hd h2
  rw [show e*Q-e*(1+2*d)*s^2=e*(2*(u-s^2*d)) by rw [he];ring,←h.two]
  refine dvd_mul_of_dvd_right ?_ _
  apply dvd_trans (pow_dvd_pow b (show 2*r+2 ≤ 41+10 by omega))
  rw [pow_add]
  exact mul_dvd_mul_left _ hc

variable [IsDomain D]

theorem Ready.window (a : Ready L p G E) (h : Dyadic ι down b)
    (hl : Function.Injective (algebraMap D K)) (ht : (algebraMap D K b)^2*t= -5)
    (hu : ∀ d : D, ¬ b ∣ d → IsUnit d) (hp : p.Monic)
    (hZ : ∀ Z : D, Z = allZ b ∨ Z = halfZ b →
      ∃ e : D, ∃ r : ℕ, (r = 22 ∨ r = 24) ∧ Gap b r (e*Z) ∧ ¬ Gap b r
        (e*weighted ι b (p^exponent).natDegree (C G.norm.leadingCoeff*p^exponent))) :
    ∃ t : GoodTwo.K[X], Choice t ∧ Window 1 (p^exponent).natDegree
      (C G.norm.leadingCoeff*p^exponent) G.norm t := by
  let q := C G.norm.leadingCoeff*p^exponent
  let n := (p^exponent).natDegree
  have hq : q.natDegree=n := natDegree_C_mul a.unit.ne_zero
  have hfull : Full down n q := by
    apply full_unit hq
    rw [show q=C G.norm.leadingCoeff*p^exponent from rfl,coeff_C_mul,(hp.pow _).coeff_natDegree,mul_one]
    exact a.unit
  have hred : q.map down = G.norm.map down := by
    unfold q
    rw [a.error,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_ofNat,
      two_poly (by decide : (2:GoodTwo.K)=0),zero_mul,add_zero]
  have hm : (q.map down).Monic :=
    (by decide : ∀ u : GoodTwo.K, u ≠ 0 → u = 1) _ (leadingCoeff_ne_zero.mpr hfull.1)
  let v := E.map down * X^4 /ₘ q.map down
  have hv : Lo n (E.map down*X^4-q.map down*v) := by
    have hdeg := degree_modByMonic_lt (E.map down*X^4) hm
    rw [modByMonic_eq_sub_mul_div,degree_eq_natDegree hfull.1,hfull.2] at hdeg
    exact hdeg
  refine ⟨v,?_,E,by rw [pow_one];exact a.error,by rw [←hred];exact hv⟩
  obtain ⟨u,hz,hbu⟩ := h.low (E:=q) (n:=n) (i:=0) (by decide) hfull.1
    (by rw [hfull.2,add_zero])
  rw [mul_zero,pow_zero,one_mul] at hz
  have hw : ¬ b ∣ weighted ι b n q := by rw [hz];exact hbu
  have hbound := (integralBounds G n).mp a.degree.le
  have hh : q=G.re^2-5^20*G.re*G.im-(X^41+5^40)*G.im^2+2*E := by
    unfold q
    rw [a.error,QuadraticAlgebra.norm_def]
    ring
  obtain ⟨s,hs⟩ := weighted_norm ι hl ht h.two hq.le a.height hbound.1 hbound.2 hh
  constructor
  · intro he
    obtain ⟨e,r,hr,hg,hn⟩ := hZ (allZ b) (Or.inl rfl)
    rw [he,← full_mod] at hv
    have hD := lift_relation h hl ht hu a.height hq.le
      (show fullLift.natDegree ≤ 4 by unfold fullLift; compute_degree!) hv (full_weight ι hl ht)
    exact hn (shift_gap h hs hw hD hr hg)
  · intro he
    obtain ⟨e,r,hr,hg,hn⟩ := hZ (halfZ b) (Or.inr rfl)
    rw [he,← half_mod] at hv
    have hD := lift_relation h hl ht hu a.height hq.le
      (show halfLift.natDegree ≤ 4 by unfold halfLift; compute_degree!) hv (half_weight ι hl ht)
    exact hn (shift_gap h hs hw hD hr hg)

theorem Pinned.window_frontier [IsIntegrallyClosedIn D K]
    (hi : Pinned L p) (hp : p.Monic)
    (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) (hu : ∀ d : D, ¬ b ∣ d → IsUnit d)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t))
    (hZ : ∀ G E, Ready L p G E → ∀ Z : D, Z = allZ b ∨ Z = halfZ b →
      ∃ e : D, ∃ r : ℕ, (r = 22 ∨ r = 24) ∧ Gap b r (e*Z) ∧ ¬ Gap b r
        (e*weighted ι b (p^exponent).natDegree (C G.norm.leadingCoeff*p^exponent))) :
    WindowFrontier L := by
  obtain ⟨G,E,a⟩ := hi.prepare hp
  obtain ⟨hne,j,hj,hd⟩ := a.gap h hl ht hu hp hc
  refine ⟨p,G,j,hp,hi,hj,?_,fun _ => a.window h hl ht hu hp (hZ G E a)⟩
  exact ⟨by decide,by omega,a.near,a.degree,a.unit,
    E,by rw [pow_one];exact a.error,hne,hd⟩

end F541Half.COverlap
