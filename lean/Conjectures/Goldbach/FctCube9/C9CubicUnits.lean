import Conjectures.Goldbach.FctCube9.C9CubicPID
import Conjectures.Goldbach.FctCube9.CubicUnitMod4
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

open NumberField NumberField.InfinitePlace Module
open FctCube9.Rational
namespace FctCube9.PureCubic

theorem coeff_unique : CoeffUnique A := by
  intro r s t x y z h
  have hh := coordinates_unique A_relation (p:=r-x) (q:=s-y) (r:=t-z) (by
    push_cast
    linear_combination h)
  exact ⟨sub_eq_zero.mp hh.1,sub_eq_zero.mp hh.2.1,sub_eq_zero.mp hh.2.2⟩

theorem not_e_inv_sq (x : 𝓞 K) : e*x^2 ≠ 1 := by
  obtain ⟨r,s,t,rfl⟩ := integralCoordinates x
  simpa [e] using no_cubic_unit_twist A A_relation coeff_unique 1 0 1
    (by decide) (by decide) r s t

theorem not_e_sq (x : 𝓞 K) : e ≠ x^2 := by
  intro h
  have he := e_unit
  rw [h, sq] at he
  obtain ⟨v,hv⟩ := isUnit_of_mul_isUnit_left he
  apply not_e_inv_sq (↑(v⁻¹) : 𝓞 K)
  rw [h,← hv,← mul_pow,Units.mul_inv,one_pow]

theorem unit_rank : NumberField.Units.rank K = 1 := by
  rw [NumberField.Units.rank,card_eq_nrRealPlaces_add_nrComplexPlaces,real_places,complex_places]

noncomputable def idx : Fin (NumberField.Units.rank K) := ⟨0,by rw [unit_rank]; decide⟩
noncomputable def g := NumberField.Units.fundSystem K idx

theorem unit_powers (x : (𝓞 K)ˣ) : ∃ n : ℤ, x = g^n ∨ x = -(g^n) := by
  obtain ⟨⟨z,f⟩,h,_⟩ := NumberField.Units.exist_unique_eq_mul_prod K x
  refine ⟨f idx,?_⟩
  have ho : Odd (finrank ℚ K) := by rw [degree]; exact ⟨1,rfl⟩
  have hp : (∏ i, NumberField.Units.fundSystem K i ^ f i) = g ^ f idx := by
    rw [Finset.prod_eq_single idx]
    · rfl
    · intro i _ hi
      exact (hi (Fin.ext (by have h := i.isLt.trans_eq unit_rank; change i.val=0; omega))).elim
    · simp
  change x = (z : (𝓞 K)ˣ) * ∏ i, NumberField.Units.fundSystem K i ^ f i at h
  rw [hp] at h
  rcases NumberField.Units.torsion_eq_one_or_neg_one_of_odd_finrank ho z with hz|hz
  · left; simpa only [hz,one_mul] using h
  · right; simpa only [hz,neg_one_mul] using h

theorem norm_neg (x : 𝓞 K) : Algebra.norm ℤ (-x) = -Algebra.norm ℤ x := by
  have h1 : Algebra.norm ℤ (-1:𝓞 K)= -1 := by
    rw [show (-1:𝓞 K)=algebraMap ℤ (𝓞 K) (-1) by simp,Algebra.norm_algebraMap,
      RingOfIntegers.rank,degree]
    norm_num
  rw [← neg_one_mul x,map_mul,h1,neg_one_mul]

theorem strip_sign {x y : 𝓞 K} (hx : 0 < Algebra.norm ℤ x) (hy : 0 ≤ Algebra.norm ℤ y)
    (h : x=y ∨ x= -y) : x=y := by
  rcases h with h|h
  · exact h
  · rw [h,norm_neg] at hx; omega

theorem unit_pow_even {x : (𝓞 K)ˣ} {n : ℤ} (hx : 0 < Algebra.norm ℤ (x:𝓞 K))
    (h : x=g^n ∨ x= -(g^n)) (hn : n % 2 = 0) :
    (x:𝓞 K) = (↑(g^(n/2)) : 𝓞 K)^2 := by
  refine strip_sign hx (by rw [map_pow]; exact sq_nonneg _) ?_
  have he : g^n = (g^(n/2))^2 := by
    rw [sq,← zpow_add,show n/2+n/2=n by omega]
  rw [he] at h
  rcases h with h|h
  · left; simp [h]
  · right; simp [h]

theorem unit_cases (x : 𝓞 K) (hu : IsUnit x) (hx : 0 < Algebra.norm ℤ x) :
    (∃ z : 𝓞 K, x=z^2) ∨ (∃ z : 𝓞 K, x=e*z^2) := by
  obtain ⟨u,rfl⟩ := hu
  obtain ⟨n,h⟩ := unit_powers u
  by_cases hn : n % 2 = 0
  · exact .inl ⟨_,unit_pow_even hx h hn⟩
  right
  obtain ⟨v,hv⟩ := e_unit
  obtain ⟨m,h'⟩ := unit_powers v
  have hm : m % 2 ≠ 0 := by
    intro hm
    apply not_e_sq ((g^(m/2)): (𝓞 K)ˣ)
    exact hv.symm.trans (unit_pow_even (by rw [hv,norm_e]; decide) h' hm)
  let k := (n-m)/2
  have he : g^n=g^m*(g^k)^2 := by
    rw [sq,← zpow_add,← zpow_add,show m+(k+k)=n by unfold k; omega]
  refine ⟨↑(g^k),strip_sign hx (by rw [map_mul,map_pow,norm_e,one_mul]; exact sq_nonneg _) ?_⟩
  rw [← hv]
  rw [he] at h
  rcases h with h|h <;> rcases h' with h'|h' <;> simp [h,h']




end FctCube9.PureCubic
