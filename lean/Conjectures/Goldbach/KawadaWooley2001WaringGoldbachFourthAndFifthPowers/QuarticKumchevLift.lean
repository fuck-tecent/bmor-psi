import Conjectures.Goldbach.KawadaWooley2001WaringGoldbachFourthAndFifthPowers.DyadicAbel

namespace KawadaWooley.Comparison
open Finset
open scoped Classical
noncomputable section
variable {ι κ ι' κ' : Type*}

theorem restrict_congr {S : Finset ι} {T : Finset κ} {F G : ι → κ → ℂ} {B : ℝ}
    (he : ∀ i ∈ S,∀ j ∈ T,F i j=G i j) (h : bounded S T G B) : bounded S T F B := by
  intro u v hu hv
  have heq : box S T F u v=box S T G u v := by
    apply sum_congr rfl
    intro i hi
    exact sum_congr rfl (fun j hj => by rw [he i hi j hj])
  rw [heq]
  exact h u v hu hv

/-- The comparison with reversed inequality has the same logarithmic cost. -/
theorem gt_mask {S : Finset ι} {T : Finset κ} {F : ι → κ → ℂ} {B : ℝ}
    (h : bounded S T F B) (l : ℕ) (f : ι → ℕ) (g : κ → ℕ)
    (hf : ∀ i ∈ S,f i<2^l) (hg : ∀ j ∈ T,g j<2^l) :
    bounded S T (restrict (fun i j => g j<f i) F) (((l+1:ℕ):ℝ)*B) := by
  have hs := lt_mask h (l+1) (fun i => 2^l-f i) (fun j => 2^l-g j)
    (fun _ _ => by rw [pow_succ];have := Nat.two_pow_pos l;omega)
    (fun _ _ => by rw [pow_succ];have := Nat.two_pow_pos l;omega)
  apply restrict_congr _ hs
  intro i hi j hj
  have he : 2^l-f i<2^l-g j ↔ g j<f i := by have := hf i hi;have := hg j hj;omega
  simp [restrict,he]

/-- Truncate the row label to a column-dependent interval. -/
theorem interval_mask {S : Finset ι} {T : Finset κ} {F : ι → κ → ℂ} {B : ℝ}
    (h : bounded S T F B) (l : ℕ) (f : ι → ℕ) (lo hi : κ → ℕ)
    (hf : ∀ i ∈ S,f i<2^l) (hlo : ∀ j ∈ T,lo j<2^l) (hhi : ∀ j ∈ T,hi j<2^l) :
    bounded S T (restrict (fun i j => lo j<f i ∧ f i≤hi j) F) (((l+1:ℕ):ℝ)^2*B) := by
  have h₁ := gt_mask h l f lo hf hlo
  have h₂ := lt_mask h₁ (l+1) f (fun j => hi j+1)
    (fun i hi => by have := hf i hi;rw [pow_succ];omega)
    (fun j hj => by have := hhi j hj;rw [pow_succ];have := Nat.two_pow_pos l;omega)
  rw [←mul_assoc,←pow_two] at h₂
  apply restrict_congr _ h₂
  intro i _ j _
  by_cases ha : lo j<f i <;> by_cases hb : f i≤hi j <;>
    simp [restrict,ha,hb,Nat.lt_succ_iff]

/-- Merging equal labels turns arbitrary tuple weights into an ordinary
bilinear form, with a cost bounded by the two largest fibre cardinalities. -/
theorem lift_fibres [DecidableEq ι'] [DecidableEq κ'] {S : Finset ι} {T : Finset κ} {U : Finset ι'} {V : Finset κ'}
    (f : ι → ι') (g : κ → κ') {F : ι' → κ' → ℂ} {B L R : ℝ}
    (hL : 0<L) (hR : 0<R) (hf : ∀ i ∈ S,f i∈U) (hg : ∀ j ∈ T,g j∈V)
    (hl : ∀ m ∈ U,((S.filter (fun i => f i=m)).card:ℝ)≤L)
    (hr : ∀ n ∈ V,((T.filter (fun j => g j=n)).card:ℝ)≤R)
    (h : bounded U V F B) : bounded S T (fun i j => F (f i) (g j)) (L*R*B) := by
  intro u v hu hv
  let A m := ∑ i ∈ S.filter (fun i => f i=m),u i
  let D n := ∑ j ∈ T.filter (fun j => g j=n),v j
  have hA (m : ι') (hm : m∈U) : ‖A m‖≤L := by
    apply (norm_sum_le ..).trans
    apply le_trans (b := ∑ _ ∈ S.filter (fun i => f i=m),(1:ℝ)) (sum_le_sum (fun i hi => hu i (mem_filter.mp hi).1)) _
    simpa using hl m hm
  have hD (n : κ') (hn : n∈V) : ‖D n‖≤R := by
    apply (norm_sum_le ..).trans
    apply le_trans (b := ∑ _ ∈ T.filter (fun j => g j=n),(1:ℝ)) (sum_le_sum (fun j hj => hv j (mem_filter.mp hj).1)) _
    simpa using hr n hn
  have hb := h (fun m => A m/(L:ℂ)) (fun n => D n/(R:ℂ))
    (fun m hm => by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL];exact (div_le_one hL).mpr (hA m hm))
    (fun n hn => by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR];exact (div_le_one hR).mpr (hD n hn))
  have hleft (m : ι') (n : κ') : A m*D n*F m n =
      ∑ i ∈ S.filter (fun i => f i=m), ∑ j ∈ T.filter (fun j => g j=n),u i*v j*F m n := by
    dsimp only [A,D];rw [sum_mul,sum_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum,sum_mul]
  have hsum (i : ι) (m : ι') (hi : i∈S.filter (fun i => f i=m)) :
      (∑ j ∈ T,u i*v j*F (f i) (g j))=∑ n ∈ V,∑ j ∈ T.filter (fun j => g j=n),u i*v j*F m n := by
    rw [←sum_fiberwise_of_maps_to hg (fun j => u i*v j*F (f i) (g j))]
    apply sum_congr rfl
    intro n _
    exact sum_congr rfl (fun j hj => by rw [(mem_filter.mp hi).2,(mem_filter.mp hj).2])
  have he : box S T (fun i j => F (f i) (g j)) u v=box U V F A D := by
    unfold box
    rw [←sum_fiberwise_of_maps_to hf (fun i => ∑ j ∈ T,u i*v j*F (f i) (g j))]
    apply sum_congr rfl
    intro m _
    calc _ = ∑ i ∈ S.filter (fun i => f i=m),∑ n ∈ V,∑ j ∈ T.filter (fun j => g j=n),u i*v j*F m n :=
               sum_congr rfl (fun i hi => hsum i m hi)
         _ = _ := by rw [sum_comm];exact sum_congr rfl fun n _ => (hleft m n).symm
  have hn : box U V F A D = ((L:ℂ)*(R:ℂ))*box U V F (fun m => A m/(L:ℂ)) (fun n => D n/(R:ℂ)) := by
    unfold box;rw [mul_sum];apply sum_congr rfl;intro m _
    rw [mul_sum];apply sum_congr rfl;intro n _
    field_simp [Complex.ofReal_ne_zero.mpr hL.ne',Complex.ofReal_ne_zero.mpr hR.ne']
    <;> ring
  rw [he,hn,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hL,abs_of_pos hR]
  exact mul_le_mul_of_nonneg_left hb (mul_nonneg hL.le hR.le)

end
end KawadaWooley.Comparison
