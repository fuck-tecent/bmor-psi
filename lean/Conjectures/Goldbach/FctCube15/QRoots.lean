import Conjectures.Goldbach.FctCube15.CDFifth

open Polynomial

namespace FctCube15.Quintic

variable {K L : Type*} [Field K] [Field L] [Algebra ℚ K] [Algebra K L]
  [Algebra ℚ L] [IsScalarTower ℚ K L]

private theorem shifted {U V : ℚ[X]} (he : U ∣ V^2 + CD.A*V-X^5) {θ α : L}
    (hθ : aeval θ CD.F=0) (ha : aeval α U=0) :
    let d := α-θ
    (aeval α (2*V+CD.A))^2 = 4*d^5+20*(θ+5)*d^4+40*(θ+5)^2*d^3+
      40*(θ+5)^3*d^2+20*(θ+5)^4*d := by
  have hx := aeval_dvd α he
  rw [ha, zero_dvd_iff] at hx
  dsimp only
  unfold CD.F at hθ
  unfold CD.A at hθ hx ⊢
  simp only [map_pow,map_add,map_mul,map_sub,map_ofNat,aeval_X] at hθ hx ⊢
  linear_combination 4*hx + hθ

private theorem linear_remainder {U : ℚ[X]} (hu : U.Monic) (hdeg : U.natDegree = 2)
    (W : ℚ[X]) :
    ∃ m b : ℚ, ∀ z : L, aeval z U = 0 →
      aeval z W = algebraMap ℚ L m * z + algebraMap ℚ L b := by
  have h := natDegree_modByMonic_lt W hu (by rintro rfl; simp at hdeg)
  have hp := eq_X_add_C_of_natDegree_le_one (show (W %ₘ U).natDegree ≤ 1 by omega)
  refine ⟨(W %ₘ U).coeff 1,(W %ₘ U).coeff 0, fun z hz => ?_⟩
  have hw := congrArg (aeval z) (modByMonic_add_div W U)
  rw [map_add,map_mul,hz,zero_mul,add_zero] at hw
  rw [hp,map_add,map_mul,aeval_C,aeval_X,aeval_C] at hw
  exact hw.symm

private theorem quadratic_pair [IsAlgClosed L] {U : ℚ[X]} (hu : U.Monic) (hdeg : U.natDegree=2) :
    ∃ α β : L, aeval α U = 0 ∧ aeval β U = 0 ∧
      α+β= -algebraMap ℚ L (U.coeff 1) ∧ α*β=algebraMap ℚ L (U.coeff 0) ∧
      ∀ z : L, (α-z)*(β-z)=aeval z U := by
  have hp := eq_quadratic_of_degree_le_two
    (show U.degree ≤ 2 by rw [degree_eq_natDegree hu.ne_zero,hdeg]; norm_num)
  rw [show U.coeff 2=1 by rw [← hdeg,hu.coeff_natDegree], map_one, one_mul] at hp
  have hr (z : L) : aeval z U = z^2 + algebraMap ℚ L (U.coeff 1)*z +
      algebraMap ℚ L (U.coeff 0) := by
    have h := congrArg (aeval z) hp
    rw [map_add,map_add,map_pow,map_mul,aeval_X,aeval_C,aeval_C] at h
    exact h
  have hd : (U.map (algebraMap ℚ L)).degree ≠ 0 := by
    rw [degree_eq_natDegree (hu.map _).ne_zero,hu.natDegree_map,hdeg]
    norm_num
  obtain ⟨α,hα⟩ := IsAlgClosed.exists_root _ hd
  have ha : aeval α U=0 := by
    rw [aeval_def,←eval_map]
    exact hα
  let β := -algebraMap ℚ L (U.coeff 1)-α
  refine ⟨α,β,ha,?_,?_,?_,?_⟩
  all_goals rw [hr] at ha
  · rw [hr]; unfold β; linear_combination ha
  · unfold β; ring
  · unfold β; linear_combination -ha
  · intro z; rw [hr]; unfold β; linear_combination -ha

theorem pair_roots [IsAlgClosed L] (θ : K) (hθ : aeval θ CD.F = 0)
    {U V : ℚ[X]} (hu : U.Monic) (hdeg : U.natDegree = 2) (he : U ∣ V^2 + CD.A*V-X^5) :
    ∃ d e x y : L, d*e = algebraMap K L (aeval θ U) ∧ d+e ∈ (algebraMap K L).range ∧
      x+y ∈ (algebraMap K L).range ∧ x*y ∈ (algebraMap K L).range ∧
      e*x+d*y ∈ (algebraMap K L).range ∧
      x^2 = 4*d^5+20*(algebraMap K L θ+5)*d^4+40*(algebraMap K L θ+5)^2*d^3+
        40*(algebraMap K L θ+5)^3*d^2+20*(algebraMap K L θ+5)^4*d ∧
      y^2 = 4*e^5+20*(algebraMap K L θ+5)*e^4+40*(algebraMap K L θ+5)^2*e^3+
        40*(algebraMap K L θ+5)^3*e^2+20*(algebraMap K L θ+5)^4*e := by
  obtain ⟨α,β,ha,hb,hs,hp,hz⟩ := quadratic_pair (L:=L) hu hdeg
  let t := algebraMap K L θ
  have hθ' : aeval t CD.F=0 := by rw [show t=algebraMap K L θ from rfl,aeval_algebraMap_apply,hθ,map_zero]
  let W := 2*V+CD.A
  obtain ⟨m,b,hm⟩ := linear_remainder (L:=L) hu hdeg W
  have hS : α+β ∈ (algebraMap K L).range :=
    ⟨-algebraMap ℚ K (U.coeff 1), by rw [map_neg,hs,IsScalarTower.algebraMap_apply ℚ K L]⟩
  have hP : α*β ∈ (algebraMap K L).range :=
    ⟨algebraMap ℚ K (U.coeff 0), by rw [hp,IsScalarTower.algebraMap_apply ℚ K L]⟩
  have hM : algebraMap ℚ L m ∈ (algebraMap K L).range :=
    ⟨algebraMap ℚ K m,(IsScalarTower.algebraMap_apply ℚ K L _).symm⟩
  have hB : algebraMap ℚ L b ∈ (algebraMap K L).range :=
    ⟨algebraMap ℚ K b,(IsScalarTower.algebraMap_apply ℚ K L _).symm⟩
  have hT : t ∈ (algebraMap K L).range := ⟨θ,rfl⟩
  refine ⟨α-t,β-t,aeval α W,aeval β W, (hz t).trans (aeval_algebraMap_apply L θ U),
    ?_,?_,?_,?_,shifted he hθ' ha,shifted he hθ' hb⟩
  · convert sub_mem hS (add_mem hT hT) using 1
    ring
  · rw [hm α ha,hm β hb]
    convert add_mem (mul_mem hM hS) (add_mem hB hB) using 1
    ring
  · rw [hm α ha,hm β hb]
    convert add_mem (add_mem (mul_mem (pow_mem hM 2) hP) (mul_mem (mul_mem hM hB) hS))
      (pow_mem hB 2) using 1
    ring
  · rw [hm α ha,hm β hb]
    convert sub_mem (add_mem (mul_mem hM (add_mem hP hP)) (mul_mem hB hS))
      (mul_mem hT (add_mem (mul_mem hM hS) (add_mem hB hB))) using 1
    ring

end FctCube15.Quintic
