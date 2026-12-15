import Conjectures.Goldbach.Anon16Fermat7p11.Part12D4Lift

noncomputable section
namespace F711.J4
open Polynomial LocalC Descent
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem pid_r : IsPrincipalIdealRing R := by
  classical
  constructor
  intro I
  by_cases e : I = ⊥
  · rw [e]
    infer_instance
  obtain ⟨x,hx,hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot e
  have h : ∃ m : ℕ, rho^m ∈ I := by
    obtain ⟨m,hm⟩ := clear (inc x)⁻¹
    have he : rho^m = (⟨_,hm⟩ : R)*x := by
      apply inc_inj
      rw [map_pow,map_mul]
      change piC^m = piC^m*(inc x)⁻¹*inc x
      rw [mul_assoc,inv_mul_cancel₀ ((map_ne_zero_iff inc inc_inj).mpr hx0),mul_one]
    exact ⟨m,he ▸ I.mul_mem_left _ hx⟩
  refine ⟨⟨rho^(Nat.find h),le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr (Nat.find_spec h))⟩⟩
  intro z hz
  rw [Ideal.mem_span_singleton]
  suffices ∀ n : ℕ, n ≤ Nat.find h → rho^n ∣ z from this _ le_rfl
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hn
    obtain ⟨w,hw⟩ := ih (by omega)
    have hr : red w = 0 := by
      by_contra hu
      rw [hw] at hz
      obtain ⟨a,ha⟩ := (unit hu).exists_right_inv
      have hm := I.mul_mem_right a hz
      rw [mul_assoc,ha,mul_one] at hm
      exact Nat.find_min h (by omega) hm
    rw [hw,pow_succ]
    exact mul_dvd_mul_left _ ((red_zero _).mp hr)
variable {I : Ideal B} {D : R[X]}
theorem finite_ideal (h : Good I D) : Module.Finite R (A ⧸ I.comap j) := by
  let L := I.comap j
  let f := Ideal.Quotient.mkₐ R L
  let g : R[X] →ₐ[R] A := IsScalarTower.toAlgHom R R[X] A
  let J := Ideal.span {D}
  have hz : ∀ a ∈ J, (f.comp g) a = 0 := by
    change J ≤ RingHom.ker (f.comp g)
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change Ideal.Quotient.mk L (alg p D) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change j (alg p D) ∈ I
    rw [js]
    apply (Ideal.mul_le_left : I*conjIdeal I ≤ I)
    rw [h.eq]
    exact Ideal.mem_span_singleton_self _
  let u := Ideal.Quotient.liftₐ J (f.comp g) hz
  let t : ((R[X] ⧸ J) × (R[X] ⧸ J)) →ₗ[R] A ⧸ L :=
    u.toLinearMap.coprod ((LinearMap.mulRight R (f (om p))).comp u.toLinearMap)
  have : Module.Finite R (R[X] ⧸ J) := h.mon.finite_quotient
  apply Module.Finite.of_surjective t
  intro x
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mkₐ_surjective R L x
  refine ⟨(Ideal.Quotient.mk J y.re,Ideal.Quotient.mk J y.im),?_⟩
  change f (alg p y.re) + f (alg p y.im)*f (om p) = f y
  rw [← map_mul,← map_add]
  apply congrArg f
  apply QuadraticAlgebra.ext <;> simp [alg,om]

def bounded (d : ℕ) : Submodule R A := {
  carrier := {w | w.norm.natDegree ≤ d}, add_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq,← sub_neg_eq_add]
    apply pole_sub degp ha
    simpa using (show b.norm.natDegree ≤ d from hb),
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    rw [Set.mem_ofPred_eq,Algebra.smul_def]
    change (con p c*x).norm.natDegree ≤ d
    by_cases hc : c = 0
    · simp [hc]
    rw [pole_con hc]
    exact hx }

theorem short_principal (h : Good I D) {x : A} (hx : j x ∈ I)
    (hr : r x ≠ 0) (hd : x.norm.natDegree ≤ D.natDegree) : cls I = 0 := by
  obtain ⟨a,ha⟩ := h.dv hx
  have hu := nz0 hr
  rw [ha,Polynomial.map_mul] at hu
  have hn : a ≠ 0 := by intro e; simp [e] at hu
  rw [ha,natDegree_mul h.ne hn] at hd
  rw [eq_C_of_natDegree_eq_zero (show a.natDegree = 0 by omega)] at ha hu
  rw [map_C] at hu
  have ht : Test I D x (C (a.coeff 0)) := ⟨hx,ha⟩
  have hc := unit (C_ne_zero.mp (right_ne_zero_of_mul hu))
  have hi : I = Ideal.span {j x} := by
    apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    intro y hy
    rw [Ideal.mem_span_singleton]
    by_cases e : y = 0
    · rw [e]; exact dvd_zero _
    obtain ⟨z,c,hz,_,hc',he⟩ := section_scale hy e
    have hm := map_dvd j (divides_section h hc ht z hz)
    rw [he] at hm
    exact (((isUnit_iff_ne_zero.mpr hc').map C).map (alg d4)).dvd_mul_left.mp hm
  rw [hi]
  exact cls_principal _

set_option maxHeartbeats 1300000 in
theorem head_separated : HeadSeparated := by
  intro I D h ha
  let L := I.comap j
  let f := (Ideal.Quotient.mkₐ R L).toLinearMap
  let N := (bounded D.natDegree).map f
  let : IsPrincipalIdealRing R := pid_r
  let : Module.Finite R (A ⧸ L) := finite_ideal h
  obtain ⟨k,hk⟩ := (Ideal.span {rho}).exists_pow_inf_eq_pow_smul N
  obtain ⟨w,y,hx,hw,hr,_⟩ := ha k
  have hm : f w ∈ (Ideal.span {rho})^(k+1) • ⊤ ⊓ N := by
    refine ⟨?_,Submodule.mem_map.mpr ⟨w,hw,rfl⟩⟩
    rw [Ideal.span_singleton_pow,Submodule.ideal_span_singleton_smul]
    apply (Submodule.mem_smul_pointwise_iff_exists _ (rho^(k+1)) (⊤ : Submodule R (A ⧸ L))).mpr
    refine ⟨f (-y),Submodule.mem_top,?_⟩
    rw [← map_smul,Algebra.smul_def]
    change Ideal.Quotient.mk L (con p (rho^(k+1)) * -y) = Ideal.Quotient.mk L w
    symm
    rw [Ideal.Quotient.eq,map_pow,mul_neg,sub_neg_eq_add]
    exact hx
  rw [hk _ (by omega),Nat.add_sub_cancel_left,pow_one,
    Submodule.ideal_span_singleton_smul,Submodule.mem_smul_pointwise_iff_exists] at hm
  obtain ⟨b,hb,he⟩ := hm
  obtain ⟨u,hu,rfl⟩ := Submodule.mem_map.mp hb.2
  rw [← map_smul] at he
  apply short_principal h (x := w - rho • u)
  · exact Ideal.Quotient.eq.mp he.symm
  · rw [Algebra.smul_def]
    change r (w-ϖ*u) ≠ 0
    rwa [map_sub,map_mul,rpi,zero_mul,sub_zero]
  · apply pole_sub degp hw
    rw [Algebra.smul_def]
    change (con p rho*u).norm.natDegree ≤ _
    rw [pole_con rho_ne]
    exact hu

end F711.J4
end
