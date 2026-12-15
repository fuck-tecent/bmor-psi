import Conjectures.Goldbach.Anon16Fermat7p11.Part9DGlobal

noncomputable section
namespace F711.D4
open Polynomial
open Descent (uD)

def point := abel d4 1 (-(6*t^2+4*t-13))

private theorem point_adjust :
    candidate (X-C 1) = (AdjoinRoot.root d4 - 1) * algebraMap K L (4*uD) := by
  rw [candidate, Descent.adjust,(monic_X_sub_C (1:K)).leadingCoeff,one_mul,
    leading,neg_neg,natDegree_X_sub_C,pow_one,map_mul,map_sub,AdjoinRoot.mk_X,
    AdjoinRoot.mk_C,AdjoinRoot.mk_C,map_one]
  rfl

theorem point_image :
    δ point = Descent.sc ((AdjoinRoot.root d4 - 1) * algebraMap K L (4*uD)) := by
  let Y := -(6*t^2+4*t-13)
  have ha := monic_X_sub_C (1:K)
  have hc : IsCoprime d4 (X-C 1) := by
    apply Descent.d4_irreducible.coprime_iff_not_dvd.mpr
    intro hd
    have h := natDegree_le_of_dvd hd ha.ne_zero
    rw [degree,natDegree_X_sub_C] at h
    omega
  have hv : X-C 1 ∣ d4-(C Y)^2 := by
    apply dvd_iff_isRoot.mpr
    rw [IsRoot.def,eval_sub,eval_pow,eval_C,d4,eval_sub,eval_one,eval_mul,eval_C,eval_pow,
      eval_X,one_pow,mul_one,sub_eq_zero]
    simpa only [one_pow,mul_one] using knownD4.symm
  exact (Descent.delta_pair odd ha hc hv).trans (congrArg Descent.sc point_adjust)

section
variable {p : ℕ} [Fact p.Prime]

private theorem residue_zero (x : ℤ_[p]) :
    PadicInt.toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

private theorem lift_simple (F : ℤ_[p][X]) (a : ℤ_[p])
    (hz : PadicInt.toZMod (aeval a F) = 0)
    (hd : PadicInt.toZMod (aeval a (derivative F)) ≠ 0) :
    ∃ b : ℤ_[p], aeval b F = 0 ∧ PadicInt.toZMod b = PadicInt.toZMod a := by
  have h1 : ‖aeval a (derivative F)‖ = 1 :=
    le_antisymm (PadicInt.norm_le_one _) (not_lt.mp (mt (residue_zero _).mpr hd))
  obtain ⟨b,hb,he,_⟩ := hensels_lemma (F := F) (a := a)
    (by rw [h1,one_pow]; exact (residue_zero _).mp hz)
  rw [h1] at he
  exact ⟨b,hb,sub_eq_zero.mp (by rw [← map_sub]; exact (residue_zero _).mpr he)⟩

private theorem square_residue (x : ℤ_[p]) (h : IsSquare (x : ℚ_[p])) :
    IsSquare (PadicInt.toZMod x) := by
  obtain ⟨z,hz⟩ := h
  have hn : ‖z‖ ≤ 1 := by
    have he := PadicInt.norm_le_one x
    rw [← PadicInt.norm_coe,hz,norm_mul] at he
    nlinarith
  let w : ℤ_[p] := ⟨z,hn⟩
  have hw : x = w*w := PadicInt.coe_inj.mp hz
  exact ⟨PadicInt.toZMod w, by rw [hw,map_mul]⟩

end

local instance : Fact (Nat.Prime 463) := ⟨by norm_num⟩

private theorem lift_cubic : ∃ a : ℤ_[463],
    a^3+a^2-2*a-1 = 0 ∧ PadicInt.toZMod a = 67 := by
  let F : ℤ_[463][X] := X^3+X^2-2*X-1
  have hz : PadicInt.toZMod (aeval (67:ℤ_[463]) F) = 0 := by
    simp only [F,map_sub,map_mul,map_add,map_pow,aeval_X,map_one,map_ofNat]
    decide
  have hd : PadicInt.toZMod (aeval (67:ℤ_[463]) (derivative F)) ≠ 0 := by
    simp only [F,map_sub,map_mul,map_add,map_pow,aeval_X,map_one,map_ofNat,
      derivative_X_pow,derivative_mul,derivative_X,derivative_ofNat,derivative_one,
      map_zero,map_natCast]
    decide
  obtain ⟨b,hb,he⟩ := lift_simple F _ hz hd
  rw [map_ofNat] at he
  exact ⟨b,by simpa only [F,map_sub,map_mul,map_add,map_pow,aeval_X,map_ofNat,map_one] using hb, he⟩

private theorem lift_branch (c : ℤ_[463]) (hc : PadicInt.toZMod c = 285) :
    ∃ b : ℤ_[463], 1-c*b^11 = 0 ∧ PadicInt.toZMod b = 401 := by
  let F : ℤ_[463][X] := 1-C c*X^11
  have hz : PadicInt.toZMod (aeval (401:ℤ_[463]) F) = 0 := by
    simp only [F,map_sub,map_mul,map_pow,aeval_X,aeval_C,show algebraMap ℤ_[463] ℤ_[463] c = c from rfl,map_one,map_ofNat,hc]
    decide
  have hd : PadicInt.toZMod (aeval (401:ℤ_[463]) (derivative F)) ≠ 0 := by
    simp only [F,map_sub,map_mul,map_add,map_pow,aeval_X,aeval_C,show algebraMap ℤ_[463] ℤ_[463] c = c from rfl,map_ofNat,
      derivative_X_pow,derivative_mul,derivative_C,derivative_one,map_zero,map_natCast,hc]
    decide
  obtain ⟨b,hb,he⟩ := lift_simple F _ hz hd
  rw [map_ofNat] at he
  exact ⟨b,by simpa only [F,map_sub,map_mul,map_pow,aeval_X,aeval_C,show algebraMap ℤ_[463] ℤ_[463] c = c from rfl,map_one] using hb,he⟩

private theorem nonsquare : ¬ IsSquare (102 : ZMod 463) := by
  rintro ⟨z,hz⟩
  have hn : z ≠ 0 := by
    intro he
    rw [he,zero_mul] at hz
    exact (by decide : (102:ZMod 463) ≠ 0) hz
  have hp : (102:ZMod 463)^231 = 1 := by
    rw [hz,← sq,← pow_mul]
    exact ZMod.pow_card_sub_one_eq_one hn
  exact (by decide : (102:ZMod 463)^231 ≠ 1) hp

/-- The place at 463 with t reducing to 67 and the branch coordinate
reducing to 401 witnesses nontriviality of the point modulo doubling. -/
theorem point_nonzero : δ point ≠ 0 := by
  intro h
  rw [point_image] at h
  have hs := Descent.square_of_sc h
  obtain ⟨a,ha,ha'⟩ := lift_cubic
  let c := 4*(20*a^2+11*a-45)
  have hc : PadicInt.toZMod c = 285 := by
    simp only [c,map_sub,map_add,map_pow,map_ofNat,map_mul,ha']
    decide
  obtain ⟨b,hb,hb'⟩ := lift_branch c hc
  let i := algebraMap ℚ ℚ_[463]
  have hf : f.eval₂ i (2-(a:ℚ_[463])) = 0 := by
    have haQ : (a:ℚ_[463])^3+a^2-2*a-1 = 0 := PadicInt.coe_inj.mpr ha
    rw [f_rat,eval₂_sub,eval₂_add,eval₂_sub,eval₂_mul,eval₂_mul,eval₂_pow,eval₂_pow,
      eval₂_X,eval₂_ofNat,eval₂_ofNat]
    linear_combination -haQ
  let j : K →+* ℚ_[463] := AdjoinRoot.lift i _ hf
  have ht : j t = a := by
    rw [t,map_sub,map_ofNat,show j (AdjoinRoot.root f) = 2-(a:ℚ_[463])
      from AdjoinRoot.lift_root hf,sub_sub_cancel]
  have hj : j (4*uD) = c := by
    simp only [uD,map_sub,map_mul,map_pow,map_ofNat,map_add,ht,c]
    push_cast
    rfl
  have hp : d4.eval₂ j b = 0 := by
    change (1-C (4*uD)*X^11).eval₂ j b = 0
    rw [eval₂_sub,eval₂_one,eval₂_mul,eval₂_C,hj,eval₂_pow,eval₂_X]
    exact PadicInt.coe_inj.mpr hb
  let k : L →+* ℚ_[463] := AdjoinRoot.lift j _ hp
  have hk := hs.map k
  have hroot : k (AdjoinRoot.root d4) = b := AdjoinRoot.lift_root hp
  have hi : k (algebraMap K L (4*uD)) = j (4*uD) := AdjoinRoot.lift_of hp
  rw [map_mul,map_sub,map_one,hroot,hi,hj] at hk
  have hr := square_residue ((b-1)*c) (by push_cast; exact hk)
  rw [map_mul,map_sub,map_one,hb',hc,show ((401:ZMod 463)-1)*285 = 102 by decide] at hr
  exact nonsquare hr

end F711.D4
end
