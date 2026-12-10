import Mathlib
open Finset
theorem Conjectures.Goldbach.AlpogeWangComparisonRampModelPositive : (by
  classical
  exact
    let ramp (X : ℕ) (a b z : ℝ) :=
      max 0 (min 1 (min ((1000/(X : ℝ))*(z-a)) ((1000/(X : ℝ))*(b-z))))
    let J (X n : ℕ) (shift : Bool) :=
      ∑ u ∈ Finset.Icc 1 X,
        ramp X ((X : ℝ)/4) ((X : ℝ)/2) (u : ℝ) *
          ramp X ((X : ℝ)/2) (X : ℝ)
            (if shift then (u : ℝ)+n else (n : ℝ)-u)
    ∀ (X n m : ℕ) (shift : Bool) (S δ : ℝ)
      (a principalError classError : Fin m → ℝ),
      64 ≤ X →
      (if shift then (X : ℝ)/4 ≤ (n : ℝ) ∧ (n : ℝ) ≤ (X : ℝ)/2
       else (X : ℝ) ≤ (n : ℝ) ∧ (n : ℝ) ≤ 5*(X : ℝ)/4) →
      1 ≤ S → 0 < δ → δ ≤ ∑ i, a i →
      |∑ i, principalError i| ≤ δ*(X : ℝ)/128 →
      |∑ i, classError i| ≤ δ*(X : ℝ)/256 →
      (X : ℝ)/64 ≤ J X n shift ∧
        δ*(X : ℝ)/256 ≤
          ∑ i, (S * (a i * J X n shift + principalError i) + classError i)) := by
  classical
  intro ramp J X n m shift S δ a pe ce hX hn hS hδ hsum hp hc
  have hxr : 0 < (X:ℝ) := by exact_mod_cast (by omega : 0 < X)
  let I := Ico (X/3) (X/3+X/32)
  let f := fun u : ℕ => ramp X ((X:ℝ)/4) ((X:ℝ)/2) (u:ℝ) *
    ramp X ((X:ℝ)/2) X (if shift then (u:ℝ)+n else (n:ℝ)-u)
  have sub : I ⊆ Icc 1 X := by
    intro u hu
    have h := mem_Ico.mp hu
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  have one (a b z : ℝ) (ha : (X:ℝ) ≤ 1000*(z-a)) (hb : (X:ℝ) ≤ 1000*(b-z)) : ramp X a b z = 1 := by
    have p (y:ℝ) (h : (X:ℝ) ≤ 1000*y) : 1 ≤ 1000/(X:ℝ)*y := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hxr]; simpa
    dsimp only [ramp]
    rw [min_eq_left (le_min (p _ ha) (p _ hb)),max_eq_right zero_le_one]
  have eq (u) (hu : u ∈ I) : f u = 1 := by
    have hj := mem_Ico.mp hu
    have hlo : 3*(X:ℝ) ≤ 10*(u:ℝ) := by exact_mod_cast (by omega : 3*X ≤ 10*u)
    have hhi : 5*(u:ℝ) ≤ 2*(X:ℝ) := by exact_mod_cast (by omega : 5*u ≤ 2*X)
    dsimp only [f]
    rw [one _ _ _ (by linarith) (by linarith),one_mul]
    cases shift
    · change (X:ℝ) ≤ n ∧ (n:ℝ) ≤ 5*(X:ℝ)/4 at hn
      change ramp X ((X:ℝ)/2) X ((n:ℝ)-u) = 1
      apply one <;> linarith [hn.1,hn.2]
    · change (X:ℝ)/4 ≤ n ∧ (n:ℝ) ≤ (X:ℝ)/2 at hn
      change ramp X ((X:ℝ)/2) X ((u:ℝ)+n) = 1
      apply one <;> linarith [hn.1,hn.2]
  have nn (u : ℕ) : 0 ≤ f u := mul_nonneg (le_max_left ..) (le_max_left ..)
  have hcount : (X:ℝ)/64 ≤ (X/32:ℕ) := by
    have h : X ≤ 64*(X/32) := by omega
    exact (div_le_iff₀ (by norm_num : (0:ℝ)<64)).2 (by exact_mod_cast (by omega : X ≤ X/32*64))
  have hJ : (X:ℝ)/64 ≤ J X n shift := calc
    _ ≤ ((X/32:ℕ):ℝ) := hcount
    _ = ∑ u ∈ I, f u := by rw [sum_congr rfl eq]; simp [I,Nat.card_Ico]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun u _ _ => nn u)
  refine ⟨hJ,?_⟩
  have hprod := mul_le_mul hsum hJ (by positivity : 0 ≤ (X:ℝ)/64) (hδ.le.trans hsum)
  have hmid : δ*(X:ℝ)/128 ≤ (∑ i,a i)*J X n shift + ∑ i,pe i := by linarith [(abs_le.mp hp).1,hprod]
  have hp0 : 0 ≤ (∑ i,a i)*J X n shift + ∑ i,pe i := (by positivity : 0 ≤ δ*(X:ℝ)/128).trans hmid
  rw [sum_add_distrib,←mul_sum,sum_add_distrib,←sum_mul]
  nlinarith only [hmid,(abs_le.mp hc).1,mul_nonneg (sub_nonneg.mpr hS) hp0]

