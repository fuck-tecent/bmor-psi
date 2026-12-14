import Conjectures.Goldbach.FctCube15.GoldenEuclid

namespace FctCube15.Golden
open QuadraticAlgebra

private theorem inert (p : ℤ) (hp : Prime p) (h : ∀ a b : ZMod p.natAbs,
    a*a+a*b-b*b=0 → a=0 ∧ b=0) : Prime (p:R) := by
  have dvd {x : R} (h1 : p ∣ x.norm) : (p:R) ∣ x := by
    have hd : (x.norm : ZMod p.natAbs)=0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (by rwa [Int.natCast_natAbs,abs_dvd])
    rw [norm_def] at hd
    push_cast at hd
    rw [one_mul,one_mul] at hd
    obtain ⟨h2,h3⟩ := h _ _ hd
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_natAbs,abs_dvd] at h2 h3
    obtain ⟨a,ha⟩ := h2
    obtain ⟨b,hb⟩ := h3
    exact ⟨⟨a,b⟩,by ext <;> simp [ha,hb]⟩
  refine ⟨?_,?_,?_⟩
  · intro h0
    have he := congrArg QuadraticAlgebra.re h0
    exact hp.ne_zero (by simpa using he)
  · intro hu
    have he := isUnit_iff_norm_isUnit.mp hu
    rw [norm_intCast] at he
    rw [sq] at he
    exact hp.not_isUnit (isUnit_of_mul_isUnit_left he)
  · intro x y hd
    have hxy : p^2 ∣ x.norm * y.norm := by
      rw [←map_mul,show p^2 = QuadraticAlgebra.norm (p:R) by simp]
      exact map_dvd QuadraticAlgebra.norm hd
    exact (hp.dvd_or_dvd ((dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans hxy)).imp dvd dvd

theorem prime_two : Prime (2:R) := by
  simpa using inert 2 Int.prime_two (by decide +kernel)

theorem prime_three : Prime (3:R) := by
  simpa using inert 3 Int.prime_three (by decide +kernel)

theorem prime_delta : Prime delta := by
  let _ := domain
  let _ := principal
  have hn : Prime delta.norm := by
    rw [show delta.norm= -5 by decide]
    exact Int.prime_iff_natAbs_prime.mpr (by decide)
  apply Irreducible.prime
  refine ⟨fun h => hn.not_isUnit (isUnit_iff_norm_isUnit.mp h),?_⟩
  intro a b he
  rw [isUnit_iff_norm_isUnit,isUnit_iff_norm_isUnit]
  exact hn.irreducible.isUnit_or_isUnit (by rw [he,map_mul])

private def U (x : R) : Prop :=
  ∃ r z : R, (r=1 ∨ r= -1 ∨ r=phi ∨ r= -phi) ∧ x=r*z^2

private theorem phi_id : phi*(phi-1)=1 := by decide

private theorem times_phi {x : R} (h : U x) : U (phi*x) := by
  obtain ⟨r,z,hr,rfl⟩ := h
  rcases hr with rfl|rfl|rfl|rfl
  · exact ⟨phi,z,by tauto,by ring⟩
  · exact ⟨-phi,z,by tauto,by ring⟩
  · exact ⟨1,phi*z,by tauto,by ring⟩
  · exact ⟨-1,phi*z,by tauto,by ring⟩

private theorem back {x : R} (h : U (phi*x)) : U x := by
  obtain ⟨r,z,hr,he⟩ := times_phi h
  refine ⟨r,(phi-1)*z,hr,?_⟩
  rw [mul_pow,mul_left_comm,← he]
  linear_combination -(phi*(phi-1)+1)*x*phi_id

private theorem reduce {a b : ℤ} (h : a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1)
    (hb : 1 < b.natAbs) : a.natAbs < b.natAbs ∨ (a+b).natAbs < b.natAbs := by
  by_contra! hn
  have ha : a.natAbs * (a+b).natAbs ≤ b.natAbs*b.natAbs+1 := by
    rw [← Int.natAbs_mul,← Int.natAbs_mul,show a*(a+b)=a*a+a*b by ring]
    have := mul_self_nonneg b
    omega
  have aux (x y : ℕ) (hx : b.natAbs < x) (hy : b.natAbs ≤ y) :
      b.natAbs*b.natAbs+1 < x*y := by nlinarith
  have ha' : a.natAbs ≤ b.natAbs := le_of_not_gt fun he => (aux _ _ he hn.2).not_ge ha
  have hb' : (a+b).natAbs ≤ b.natAbs := le_of_not_gt fun he =>
    (aux _ _ he hn.1).not_ge (by rwa [mul_comm (a+b).natAbs])
  omega

set_option maxHeartbeats 1000000 in
private theorem unit_step (x : R) (hu : IsUnit x) : U x := by
  have hn := Int.isUnit_iff.mp (isUnit_iff_norm_isUnit.mp hu)
  simp only [norm_def,one_mul] at hn
  by_cases hb : 1 < x.im.natAbs
  · rcases reduce hn hb with h|h
    · have h' : ((phi-1)*x).im.natAbs < x.im.natAbs := by simpa [phi] using h
      have hh := unit_step ((phi-1)*x) ((isUnit_of_mul_isUnit_right
        (show IsUnit (phi*(phi-1)) by rw [phi_id]; exact isUnit_one)).mul hu)
      simpa only [← mul_assoc,phi_id,one_mul] using times_phi hh
    · have h' : (phi*x).im.natAbs < x.im.natAbs := by simpa [phi] using h
      exact back (unit_step (phi*x) ((isUnit_of_mul_isUnit_left
        (show IsUnit (phi*(phi-1)) by rw [phi_id]; exact isUnit_one)).mul hu))
  · obtain ⟨a,b⟩ := x
    change ¬ 1 < b.natAbs at hb
    change a*a+a*b-b*b=1 ∨ a*a+a*b-b*b= -1 at hn
    have hs : -1 ≤ b ∧ b ≤ 1 := by omega
    have ha : -2 ≤ a ∧ a ≤ 2 := by
      have : b*b ≤ 1 := by nlinarith
      constructor <;> rcases hn with h|h <;> nlinarith [sq_nonneg (a+b)]
    obtain ⟨hb1,hb2⟩ := hs
    obtain ⟨ha1,ha2⟩ := ha
    interval_cases b <;> interval_cases a <;> norm_num at hn
    all_goals
      first
      | exact ⟨1,1,by tauto,by decide⟩
      | exact ⟨-1,1,by tauto,by decide⟩
      | exact ⟨phi,1,by tauto,by decide⟩
      | exact ⟨-phi,1,by tauto,by decide⟩
      | exact ⟨1,phi,by tauto,by decide⟩
      | exact ⟨-1,phi,by tauto,by decide⟩
      | exact ⟨phi,phi-1,by tauto,by decide⟩
      | exact ⟨-phi,phi-1,by tauto,by decide⟩
      | exact ⟨1,phi-1,by tauto,by decide⟩
      | exact ⟨-1,phi-1,by tauto,by decide⟩
termination_by x.im.natAbs

theorem unit_class {u : R} (hu : IsUnit u) :
    ∃ r z : R, (r=1 ∨ r= -1 ∨ r=phi ∨ r= -phi) ∧ u=r*z^2 :=
  unit_step u hu

end FctCube15.Golden
