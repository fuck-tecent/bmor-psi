import Conjectures.Goldbach.Anon16Fermat7p5.Part7Point

noncomputable section
namespace Fermat75.Ram13
open Polynomial DescentD4

local instance : Fact (Irreducible d4) := ⟨Descent.d4_irreducible⟩
local instance sqPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

abbrev F := ZMod 13

def den (a x y : F) := x^2+(1-a-a^2)*x*y+y^2
def ord (a x y : F) :=
  ((2*a^2+2*a-3)*(x^2+y^2)+(-a^2-a+3)*(x*y)) * (den a x y)^11
def test (b z : F) := ((1-(1-z^2)^5)*(1+b+b^2+b^3+b^4))^6 ≠ -1

set_option maxHeartbeats 12000000 in
theorem den_ne : ∀ x y : F, (x ≠ 0 ∨ y ≠ 0) →
    den 7 x y ≠ 0 ∧ den 8 x y ≠ 0 ∧ den 10 x y ≠ 0 := by decide

set_option maxHeartbeats 12000000 in
theorem sieve : ∀ x y : F, test 5 (ord 7 x y) → test 1 (ord 8 x y) →
    test 5 (ord 10 x y) → ord 8 x y = 0 := by
  unfold test
  decide

theorem sq {u : ℤ_[13]} (h : IsSquare (u : ℚ_[13])) :
    (PadicInt.toZMod u)^6 ≠ -1 := by
  obtain ⟨a,ha⟩ := h
  have hn : ‖a‖ ≤ 1 := by
    have h : ‖(u : ℚ_[13])‖ ≤ 1 := u.2
    rw [ha,norm_mul] at h
    nlinarith
  have hs : IsSquare u := ⟨⟨a,hn⟩,Subtype.ext ha⟩
  obtain ⟨z,hz⟩ := hs.map PadicInt.toZMod
  rw [hz]
  exact (by decide : ∀ z : F, (z*z)^6 ≠ -1) z

/-- Multiply by the geometric sum so that we can reduce the square even when
the chosen fifth root is one in the residue field. -/
theorem sqtest (b : ℤ_[13]) (w : ℚ_[13]) (z : ℤ_[13]) (v : ℚ_[13])
    (hw : w^5 = 1-(z:ℚ_[13])^2)
    (hv : 1-(b:ℚ_[13])^5 = v^2)
    (hs : ∃ e : ℚ_[13], 1-w = (1-(b:ℚ_[13]))*e^2) :
    test (PadicInt.toZMod b) (PadicInt.toZMod z) := by
  have hn : ‖w‖ ≤ 1 := by
    apply le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) zero_le_one
    rw [← norm_pow,hw,one_pow]
    simpa using (show ‖((1-z^2:ℤ_[13]) : ℚ_[13])‖ ≤ 1 from (1-z^2:ℤ_[13]).2)
  let u : ℤ_[13] := ⟨w,hn⟩
  have hu : u^5 = 1-z^2 := by apply Subtype.ext; rw [PadicInt.coe_pow,PadicInt.coe_sub,PadicInt.coe_one,PadicInt.coe_pow]; exact hw
  have hr := congrArg PadicInt.toZMod hu
  simp only [map_pow,map_sub,map_one] at hr
  have hf : PadicInt.toZMod u = (1-(PadicInt.toZMod z)^2)^5 := by
    rw [← hr]
    exact (by decide : ∀ x : F, x = (x^5)^5) _
  unfold test
  rw [← hf]
  have h : IsSquare (((1-u)*(1+b+b^2+b^3+b^4) : ℤ_[13]) : ℚ_[13]) := by
    obtain ⟨e,he⟩ := hs
    refine ⟨v*e,?_⟩
    simp only [PadicInt.coe_mul,PadicInt.coe_add,PadicInt.coe_sub,PadicInt.coe_one,PadicInt.coe_pow,show (u:ℚ_[13]) = w from rfl]
    rw [he]
    linear_combination e^2*hv
  simpa only [map_mul,map_sub,map_add,map_pow,map_one] using sq h

private theorem reduces_zero (z : ℤ_[13]) : PadicInt.toZMod z = 0 ↔ ‖z‖ < 1 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton, PadicInt.norm_lt_one_iff_dvd]

private theorem simple (g : Polynomial ℤ_[13]) (a : ℤ_[13])
    (h : PadicInt.toZMod (g.aeval a) = 0)
    (hd : PadicInt.toZMod (g.derivative.aeval a) ≠ 0) :
    ∃ z : ℤ_[13], g.aeval z = 0 ∧ PadicInt.toZMod z = PadicInt.toZMod a := by
  have h1 : ‖g.derivative.aeval a‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (mt (reduces_zero _).mpr hd))
  have h2 : ‖g.aeval a‖ < ‖g.derivative.aeval a‖^2 := by
    rw [h1,one_pow,← reduces_zero]; exact h
  obtain ⟨z,hz,hm,_⟩ := hensels_lemma h2
  rw [h1,← reduces_zero,map_sub,sub_eq_zero] at hm
  exact ⟨z,hz,hm⟩

theorem lift (r : ℤ_[13]) (hr : PadicInt.toZMod r = 7 ∨ PadicInt.toZMod r = 8 ∨
    PadicInt.toZMod r = 10) :
    ∃ i : K →+* ℚ_[13], ∃ a : ℤ_[13], i t = a ∧ PadicInt.toZMod a = PadicInt.toZMod r := by
  let g : Polynomial ℤ_[13] := X^3+X^2-2*X-1
  obtain ⟨a,ha,hs⟩ := simple g r
    (by rcases hr with h|h|h <;> simp [g,map_ofNat,h] <;> decide)
    (by rcases hr with h|h|h <;> simp [g,map_ofNat,h,derivative_pow,derivative_mul] <;> decide)
  have ht : (a:ℚ_[13])^3+(a:ℚ_[13])^2-2*(a:ℚ_[13])-1 = 0 := by
    have h := congrArg (algebraMap ℤ_[13] ℚ_[13]) ha
    simp [g] at h
    exact h
  have hf : f.eval₂ (algebraMap ℚ ℚ_[13]) (2-(a:ℚ_[13])) = 0 := by
    rw [f_rat]
    simp only [eval₂_sub,eval₂_add,eval₂_mul,eval₂_ofNat,eval₂_X,eval₂_pow]
    linear_combination -ht
  refine ⟨AdjoinRoot.lift _ _ hf,a,?_,hs⟩
  rw [t,map_sub,map_ofNat,AdjoinRoot.lift_root,sub_sub_cancel]

theorem lift5 (a r : ℤ_[13])
    (hr : (PadicInt.toZMod a = 7 ∧ PadicInt.toZMod r = 5) ∨
      (PadicInt.toZMod a = 8 ∧ PadicInt.toZMod r = 1) ∨
      (PadicInt.toZMod a = 10 ∧ PadicInt.toZMod r = 5)) :
    ∃ b : ℤ_[13], (b:ℚ_[13])^5 = 4*(20*(a:ℚ_[13])^2+11*(a:ℚ_[13])-45) ∧
      PadicInt.toZMod b = PadicInt.toZMod r ∧ (b:ℚ_[13]) ≠ 0 := by
  let g : Polynomial ℤ_[13] := X^5-C (4*(20*a^2+11*a-45))
  obtain ⟨b,hb,hs⟩ := simple g r
    (by rcases hr with ⟨h,k⟩|⟨h,k⟩|⟨h,k⟩ <;> simp [g,map_ofNat,h,k] <;> decide)
    (by rcases hr with ⟨_,k⟩|⟨_,k⟩|⟨_,k⟩ <;> simp [g,map_ofNat,k,derivative_pow] <;> decide)
  refine ⟨b,?_,hs,?_⟩
  · have h := congrArg (algebraMap ℤ_[13] ℚ_[13]) hb
    simp [g,map_ofNat,sub_eq_zero] at h
    exact h
  · rw [PadicInt.coe_ne_zero]
    intro e
    rw [e,map_zero] at hs
    rcases hr with ⟨_,k⟩|⟨_,k⟩|⟨_,k⟩ <;> rw [k] at hs <;> revert hs <;> decide

theorem condition {x y : K} (i : K →+* ℚ_[13]) (a b z : ℤ_[13])
    (ha : i t = a) (hz : i y = z)
    (ht : (b:ℚ_[13])^5 = 4*(20*(a:ℚ_[13])^2+11*(a:ℚ_[13])-45))
    (hn : (b:ℚ_[13]) ≠ 0) (h : OnD4 x y) (hs : Same d4 (X-C x) (X-1)) :
    test (PadicInt.toZMod b) (PadicInt.toZMod z) := by
  have hf : d4.eval₂ i (b:ℚ_[13])⁻¹ = 0 := by
    rw [d4,eval₂_sub,eval₂_one,eval₂_mul,eval₂_C,eval₂_pow,eval₂_X]
    simp only [map_mul,map_sub,
      map_add,map_pow,map_ofNat,ha,← ht,inv_pow,mul_inv_cancel₀ (pow_ne_zero 5 hn),sub_self]
  apply sqtest b ((b:ℚ_[13])*i x) z (i (-(6*t^2+4*t-13)))
  · unfold OnD4 at h
    have he := congrArg i h
    simp only [map_mul,map_sub,map_add,map_pow,map_ofNat,map_one,ha,← ht,hz] at he
    rw [mul_pow]
    linear_combination he
  · have hk := knownD4
    unfold OnD4 at hk
    rw [← map_pow,hk]
    simp only [map_sub,map_mul,map_add,map_pow,map_ofNat,map_one,ha,← ht,one_pow,mul_one]
  · obtain ⟨w,hw⟩ := hs
    refine ⟨AdjoinRoot.lift _ _ hf w,?_⟩
    have hu : (AdjoinRoot.of d4) (4*Descent.uD) ≠ 0 := by
      exact left_ne_zero_of_mul (show (AdjoinRoot.of d4) (4*Descent.uD) *
         AdjoinRoot.root d4 ^ 5 ≠ 0 from root_eq.trans_ne one_ne_zero)
    rw [value,value,natDegree_X_sub_C,show (X-1:K[X]).natDegree = 1 by compute_degree!,
      leading,neg_neg,pow_one,map_mul (AdjoinRoot.mk d4),map_mul (AdjoinRoot.mk d4),AdjoinRoot.mk_C,mul_assoc] at hw
    have hc := congrArg (AdjoinRoot.lift _ _ hf) (mul_left_cancel₀ hu hw)
    simp only [map_sub,map_mul,map_one,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C,
      AdjoinRoot.lift_root,AdjoinRoot.lift_of] at hc
    have h1 := mul_inv_cancel₀ hn
    linear_combination (b:ℚ_[13])*hc + ((AdjoinRoot.lift _ _ hf w)^2-1)*h1

theorem ordinate {x y : ℤ} {Y : K} (i : K →+* ℚ_[13]) (a : ℤ_[13])
    (ha : i t = a) (hd : den (PadicInt.toZMod a) x y ≠ 0)
    (he : Y * Q t₃ x y = (2*t^2+2*t-3)*((x:K)^2+(y:K)^2)+(-t^2-t+3)*((x:K)*y)) :
    ∃ z : ℤ_[13], i Y = z ∧ PadicInt.toZMod z = ord (PadicInt.toZMod a) x y := by
  let d : ℤ_[13] := x^2+(1-a-a^2)*x*y+y^2
  let n : ℤ_[13] := (2*a^2+2*a-3)*((x:ℤ_[13])^2+(y:ℤ_[13])^2)+(-a^2-a+3)*(x*y)
  have hr : PadicInt.toZMod d = den (PadicInt.toZMod a) x y := by
    simp [d,den]
  have hn : ‖(d:ℚ_[13])‖ = 1 := by
    rw [← PadicInt.norm_def]
    exact le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (mt (reduces_zero _).mpr (hr.trans_ne hd)))
  have hm : i Y * (d:ℚ_[13]) = n := by
    unfold Q t₃ at he
    have h := congrArg i he
    simpa [map_ofNat,ha,d,n,show ((2:ℤ_[13]):ℚ_[13]) = 2 from PadicInt.coe_natCast 2,
      show ((3:ℤ_[13]):ℚ_[13]) = 3 from PadicInt.coe_natCast 3] using h
  have hi : ‖i Y‖ ≤ 1 := by
    have h := congrArg norm hm
    rw [norm_mul,hn,mul_one] at h
    exact h.trans_le n.2
  let z : ℤ_[13] := ⟨i Y,hi⟩
  refine ⟨z,rfl,?_⟩
  have h : z*d = n := by
    apply Subtype.ext
    rw [PadicInt.coe_mul]
    exact hm
  have h1 := congrArg PadicInt.toZMod h
  rw [map_mul,hr] at h1
  have h2 : (den (PadicInt.toZMod a) x y)^12 = 1 :=
    (by decide : ∀ a : F, a ≠ 0 → a^12 = 1) _ hd
  rw [ord,show (2*PadicInt.toZMod a^2+2*PadicInt.toZMod a-3)*((x:F)^2+(y:F)^2)+
      (-(PadicInt.toZMod a)^2-PadicInt.toZMod a+3)*((x:F)*y) = PadicInt.toZMod n by
        simp [n,map_ofNat],← h1,mul_assoc,← pow_succ',h2,mul_one]

theorem branch {x y : ℤ} {u Y : K} (r s : ℤ_[13])
    (hr : (PadicInt.toZMod r = 7 ∧ PadicInt.toZMod s = 5) ∨
      (PadicInt.toZMod r = 8 ∧ PadicInt.toZMod s = 1) ∨
      (PadicInt.toZMod r = 10 ∧ PadicInt.toZMod s = 5))
    (hd : den (PadicInt.toZMod r) x y ≠ 0) (h : OnD4 u Y)
    (he : Y * Q t₃ x y = (2*t^2+2*t-3)*((x:K)^2+(y:K)^2)+(-t^2-t+3)*((x:K)*y))
    (hs : Same d4 (X - C u) (X-1)) :
    test (PadicInt.toZMod s) (ord (PadicInt.toZMod r) x y) ∧
      ∃ (i : K →+* ℚ_[13]) (a z : ℤ_[13]), i t = a ∧ PadicInt.toZMod a = PadicInt.toZMod r ∧
        i Y = z ∧ PadicInt.toZMod z = ord (PadicInt.toZMod r) x y := by
  obtain ⟨i,a,ha,ha'⟩ := lift r (hr.imp And.left (Or.imp And.left And.left))
  obtain ⟨b,hb,hb',hn⟩ := lift5 a s (by rwa [ha'])
  obtain ⟨z,hz,hz'⟩ := ordinate i a ha (by rwa [ha']) he
  have ht := condition i a b z ha hz hb hn h hs
  rw [ha'] at hz'
  rw [hb',hz'] at ht
  exact ⟨ht,i,a,z,ha,ha',hz,hz'⟩

end Fermat75.Ram13

namespace Fermat75
open Ram13
local instance sqPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- The three places above thirteen force the ramified image into the disc
of the known point at the middle place. -/
theorem square13 {x y : ℤ} {X Y : K} (hc : IsCoprime x y) (h : OnD4 X Y)
    (he : Y * Q t₃ x y = (2*t^2+2*t-3)*((x:K)^2+(y:K)^2)+(-t^2-t+3)*((x:K)*y))
    (hs : Same d4 (Polynomial.X - Polynomial.C X) (Polynomial.X-1)) :
    ∃ (i : K →+* ℚ_[13]) (a b : ℤ_[13]), i t = a ∧ PadicInt.toZMod a = 8 ∧
      i Y = b ∧ PadicInt.toZMod b = 0 := by
  have hxy : (x:F) ≠ 0 ∨ (y:F) ≠ 0 := by
    by_contra! h0
    have hm := hc.map (Int.castRingHom F)
    simp only [Int.coe_castRingHom,h0.1,h0.2] at hm
    exact not_isCoprime_zero_zero hm
  obtain ⟨h7,h8,h10⟩ := den_ne _ _ hxy
  have hr7 := branch 7 5 (.inl (by simp [map_ofNat])) (by simpa [map_ofNat] using h7) h he hs
  have hr8 := branch 8 1 (.inr (.inl (by simp [map_ofNat]))) (by simpa [map_ofNat] using h8) h he hs
  have hr10 := branch 10 5 (.inr (.inr (by simp [map_ofNat]))) (by simpa [map_ofNat] using h10) h he hs
  simp only [map_ofNat,map_one] at hr7 hr8 hr10
  obtain ⟨i,a,b,ht,ha,hY,hb⟩ := hr8.2
  exact ⟨i,a,b,ht,ha,hY,hb.trans (Ram13.sieve _ _ hr7.1 hr8.1 hr10.1)⟩

end Fermat75
end
