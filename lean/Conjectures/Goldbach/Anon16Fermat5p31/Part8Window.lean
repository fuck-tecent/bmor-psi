import Conjectures.Goldbach.Anon16Fermat5p31.Part7Twists
import Conjectures.Goldbach.Anon16Fermat5p31.Part8Halving
import Conjectures.Goldbach.Anon16Fermat5p31.Part6Window

/- A comparison of the normalized top eleven coefficients with the
   corresponding unit modulo the fifty-fourth power of a uniformizer. -/
noncomputable section
namespace F531Half.COverlap
open Polynomial CLocalTwo F531Profile Fermat531.C31
open LocalTwo (B down)
local instance : CharZero B := baseZero

variable {D K : Type*} [CommRing D] [Field K] [Algebra D K]
variable {b : D} {ι : B →+* D} {t : K} {p E : B[X]} {L : Ideal Rational} {G : Integral}

def fullSum (b : D) := b^22+b^20+b^18+b^16+b^14+b^12+b^10+b^8+b^6+b^4+b^2
def halfSum (b : D) := b^22+b^18+b^14+b^10+b^8+b^6+b^2

private def fullLift : B[X] :=
  (-5)*X^10+(-5)^2*X^9+(-5)^3*X^8+(-5)^4*X^7+(-5)^5*X^6+(-5)^6*X^5+
  (-5)^7*X^4+(-5)^8*X^3+(-5)^9*X^2+(-5)^10*X+(-5)^11
private def halfLift : B[X] :=
  (-5)*X^10+(-5)^3*X^8+(-5)^4*X^7+(-5)^5*X^6+(-5)^7*X^4+(-5)^9*X^2+(-5)^11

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
    weighted ι b 11 fullLift = (-5)^11*fullSum b := by
  apply hl
  rw [weighted_eval _ _ _ ht (by unfold fullLift;compute_degree!)]
  simp only [fullLift,fullSum,eval₂_add,eval₂_mul,eval₂_pow,eval₂_neg,eval₂_ofNat,eval₂_X,
    map_mul,map_pow,map_neg,map_ofNat,map_add,←ht]
  ring

private theorem half_weight (ι : B →+* D) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) :
    weighted ι b 11 halfLift = (-5)^11*halfSum b := by
  apply hl
  rw [weighted_eval _ _ _ ht (by unfold halfLift;compute_degree!)]
  simp only [halfLift,halfSum,eval₂_add,eval₂_mul,eval₂_pow,eval₂_neg,eval₂_ofNat,eval₂_X,
    map_mul,map_pow,map_neg,map_ofNat,map_add,←ht]
  ring

private theorem lift_relation {n : ℕ} {q T : B[X]} {d : D}
    (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) (hu : ∀ d : D, ¬ b ∣ d → IsUnit d)
    (he : E.natDegree ≤ n) (hq : q.natDegree ≤ n) (hT : T.natDegree ≤ 11)
    (hh : Lo n (E.map down*X^11-q.map down*T.map down))
    (hw : weighted ι b 11 T = (-5)^11*d) :
    b^24 ∣ weighted ι b n E - weighted ι b n q*d := by
  let U := E*X^11-q*T
  have hU : U.natDegree ≤ n+11 := by
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_mul_le.trans (Nat.add_le_add he (natDegree_X_pow _).le)
    · exact natDegree_mul_le.trans (Nat.add_le_add hq hT)
  have hred : Lo n (U.map down) := by
    simpa only [U,Polynomial.map_sub,Polynomial.map_mul,Polynomial.map_pow,map_X] using hh
  have hD : b^24 ∣ weighted ι b (n+11) U := by
    apply Finset.dvd_sum
    intro j _
    by_cases hj : n ≤ j
    · rw [Lo,degree_lt_iff_coeff_zero] at hred
      have hz := hred j hj
      rw [coeff_map] at hz
      have h2 := h.zero _ hz
      rw [← h.two] at h2
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        ((pow_dvd_pow b (show 24 ≤ 31 by decide)).trans h2) _) _
    · exact dvd_mul_of_dvd_right (pow_dvd_pow b (by omega)) _
  have hv : weighted ι b (n+11) U =
      (-5)^11*(weighted ι b n E - weighted ι b n q*d) := by
    rw [mul_sub,mul_left_comm ((-5:D)^11) _ d,←hw]
    apply hl
    rw [weighted_eval _ _ _ ht hU,map_sub,map_mul,map_pow,map_neg,map_ofNat,
      weighted_eval _ _ _ ht he,map_mul,weighted_eval _ _ _ ht hq,
      weighted_eval _ _ _ ht hT,←ht]
    unfold U
    rw [eval₂_sub,eval₂_mul,eval₂_pow,eval₂_X,eval₂_mul,mul_add 2 n 11,pow_add]
    ring
  rw [hv] at hD
  obtain ⟨r,hr⟩ := ((hu _ h.odd).pow 11).exists_left_inv
  simpa only [←mul_assoc,hr,one_mul] using dvd_mul_of_dvd_right hD r

private theorem shift_gap [IsDomain D] {s u d Q e : D} (h : Dyadic ι down b)
    (he : Q = s^2+2*u) (hn : ¬ b ∣ Q) (hd : b^24 ∣ u-Q*d)
    (hg : Gap b 26 (e*(1+2*d))) : Gap b 26 (e*Q) := by
  have hs : ¬ b ∣ s := by
    intro hx
    apply hn
    rw [he,←h.two]
    exact dvd_add (dvd_pow hx (by decide)) (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide)) _)
  apply (hg.mul_square h.prime hs).shift
  have hc : b^24 ∣ u-s^2*d := by
    have h2 : b^24 ∣ 2*u*d := by
      rw [← h.two]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by decide)) _) _
    rw [show u-s^2*d=(u-Q*d)+2*u*d by rw [he];ring]
    exact dvd_add hd h2
  rw [show e*Q-e*(1+2*d)*s^2=e*(2*(u-s^2*d)) by rw [he];ring,←h.two]
  refine dvd_mul_of_dvd_right ?_ _
  apply dvd_trans (pow_dvd_pow b (show 2*26+2 ≤ 31+24 by decide))
  rw [pow_add]
  exact mul_dvd_mul_left _ hc

variable [IsDomain D]

theorem Ready.window (a : Ready L p G E) (h : Dyadic ι down b)
    (hl : Function.Injective (algebraMap D K)) (ht : (algebraMap D K b)^2*t= -5)
    (hu : ∀ d : D, ¬ b ∣ d → IsUnit d) (hp : p.Monic)
    (hZ : ∀ Z : D, Z = allZ b ∨ Z = halfZ b →
      ∃ e : D, Gap b 26 (e*Z) ∧ ¬ Gap b 26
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
  let v := E.map down * X^11 /ₘ q.map down
  have hv : Lo n (E.map down*X^11-q.map down*v) := by
    have hdeg := degree_modByMonic_lt (E.map down*X^11) hm
    rw [modByMonic_eq_sub_mul_div,degree_eq_natDegree hfull.1,hfull.2] at hdeg
    exact hdeg
  refine ⟨v,?_,E,by rw [pow_one];exact a.error,by rw [←hred];exact hv⟩
  obtain ⟨u,hz,hbu⟩ := h.low (E:=q) (n:=n) (i:=0) (by decide) hfull.1
    (by rw [hfull.2,add_zero])
  rw [mul_zero,pow_zero,one_mul] at hz
  have hw : ¬ b ∣ weighted ι b n q := by rw [hz];exact hbu
  have hbound := (integralBounds G n).mp a.degree.le
  have hh : q=G.re^2-5^15*G.re*G.im-(X^31+5^30)*G.im^2+2*E := by
    unfold q
    rw [a.error,QuadraticAlgebra.norm_def]
    ring
  obtain ⟨s,hs⟩ := weighted_norm ι hl ht h.two hq.le a.height hbound.1 hbound.2 hh
  constructor
  · intro he
    obtain ⟨e,hg,hn⟩ := hZ (allZ b) (Or.inl rfl)
    rw [he,← full_mod] at hv
    have hD := lift_relation h hl ht hu a.height hq.le
      (show fullLift.natDegree ≤ 11 by unfold fullLift; compute_degree!) hv (full_weight ι hl ht)
    exact hn (shift_gap h hs hw hD hg)
  · intro he
    obtain ⟨e,hg,hn⟩ := hZ (halfZ b) (Or.inr rfl)
    rw [he,← half_mod] at hv
    have hD := lift_relation h hl ht hu a.height hq.le
      (show halfLift.natDegree ≤ 11 by unfold halfLift; compute_degree!) hv (half_weight ι hl ht)
    exact hn (shift_gap h hs hw hD hg)

theorem Pinned.window_frontier [IsIntegrallyClosedIn D K]
    (hi : Pinned L p) (hp : p.Monic)
    (h : Dyadic ι down b) (hl : Function.Injective (algebraMap D K))
    (ht : (algebraMap D K b)^2*t= -5) (hu : ∀ d : D, ¬ b ∣ d → IsUnit d)
    (hc : Bad b ((-1:K)^p.natDegree*p.eval₂ ((algebraMap D K).comp ι) t))
    (hZ : ∀ G E, Ready L p G E → ∀ Z : D, Z = allZ b ∨ Z = halfZ b →
      ∃ e : D, Gap b 26 (e*Z) ∧ ¬ Gap b 26
        (e*weighted ι b (p^exponent).natDegree (C G.norm.leadingCoeff*p^exponent))) :
    WindowFrontier L := by
  obtain ⟨G,E,a⟩ := hi.prepare hp
  obtain ⟨hne,j,hj,hd⟩ := a.gap h hl ht hu hp hc
  refine ⟨p,G,j,hp,hi,hj,?_,fun _ => a.window h hl ht hu hp (hZ G E a)⟩
  exact ⟨by decide,by omega,a.near,a.degree,a.unit,
    E,by rw [pow_one];exact a.error,hne,hd⟩

end F531Half.COverlap
