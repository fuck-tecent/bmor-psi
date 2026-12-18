import Conjectures.Erdos.P389.Part017


                  
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {f g : AddCircle L → ℂ}
  {U : Type*} [Fintype U] {A : U → AddCircle L → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_circle_phase (L : ℝ) (k : ℤ) (x : ℝ) :
    fourier k (x : AddCircle L) = lowDigitChar ((k : ℝ) * x / L) := by
  rw [fourier_coe_apply,lowDigitChar]
  congr 1
  push_cast
  ring

omit [Fact (0 < L)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_phase_translate (k : ℤ) (x y : AddCircle L) :
    fourier k (x+y) = fourier k x * fourier k y := by
  simp only [fourier_apply,smul_add,toCircle_add,Circle.coe_mul]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_coeff_translate (f : AddCircle L → ℂ) (k : ℤ) (y : ℝ) :
    fourierCoeff (fun x => f (x + (y : AddCircle L))) k =
      lowDigitChar ((k : ℝ) * y / L) * fourierCoeff f k := by
  rw [← e396_mellin_circle_phase,fourierCoeff,fourierCoeff,← integral_const_mul]
  conv_rhs =>
    rw [← integral_add_right_eq_self (μ := haarAddCircle) _ (y : AddCircle L)]
  apply integral_congr_ae
  refine ae_of_all _ (fun x => ?_)
  dsimp only
  rw [e396_mellin_phase_translate,smul_eq_mul,smul_eq_mul]
  have h : fourier k (y : AddCircle L) * fourier (-k) (y : AddCircle L) = 1 := by
    rw [← fourier_add,add_neg_cancel,fourier_zero]
  linear_combination -(fourier (-k) x * f (x + (y : AddCircle L))) * h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_coeff_sub (hf : MemLp f 2 haarAddCircle) (hg : MemLp g 2 haarAddCircle)
    (k : ℤ) :
    fourierCoeff (f - g) k = fourierCoeff f k - fourierCoeff g k := by
  have hf' := (hf.integrable (by norm_num)).fourier_smul (-k)
  have hg' := (hg.integrable (by norm_num)).fourier_smul (-k)
  unfold fourierCoeff
  simp only [Pi.sub_apply,smul_sub]
  exact integral_sub hf' hg'

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_parseval (hf : MemLp f 2 haarAddCircle) :
    HasSum (fun k : ℤ => ‖fourierCoeff f k‖ ^ 2)
      (∫ x, ‖f x‖ ^ 2 ∂haarAddCircle) := by
  have he := hasSum_sq_fourierCoeff (hf.toLp f)
  rw [fourierCoeff_congr_ae hf.coeFn_toLp] at he
  convert he using 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_project (S : Finset ℤ) (f : AddCircle L → ℂ) : AddCircle L → ℂ :=
  ∑ k ∈ S, fourierCoeff f k • (fourier k : AddCircle L → ℂ)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_project_apply (S : Finset ℤ) (f : AddCircle L → ℂ) (x : ℝ) :
    e396_mellin_project S f (x : AddCircle L) =
      ∑ k ∈ S, fourierCoeff f k * lowDigitChar ((k : ℝ) * x / L) := by
  simp only [e396_mellin_project,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    e396_mellin_circle_phase]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_unit_L2 (k : ℤ) :
    MemLp (fourier k : AddCircle L → ℂ) 2 haarAddCircle :=
  (fourier k).memLp haarAddCircle ℂ

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_project_L2 (S : Finset ℤ) (f : AddCircle L → ℂ) :
    MemLp (e396_mellin_project S f) 2 haarAddCircle := by
  unfold e396_mellin_project
  exact memLp_finsetSum' _ (fun k _ => (e396_mellin_unit_L2 k).const_smul _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_project_coeff (S : Finset ℤ) (f : AddCircle L → ℂ) (k : ℤ) :
    fourierCoeff (e396_mellin_project S f) k = if k ∈ S then fourierCoeff f k else 0 := by
  unfold e396_mellin_project
  rw [fourierCoeff.sum _ _ (fun i _ =>
    ((e396_mellin_unit_L2 i).const_smul _).integrable (by norm_num)),Finset.sum_apply]
  simp only [fourierCoeff.const_smul,fourierCoeff_fourier,Pi.single_apply,smul_eq_mul,
    mul_ite,mul_one,mul_zero]
  simp

                                               
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_vec (v : U → ℂ) : ℝ := ∑ i, ‖v i‖^2

                                                                    
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_energy (A : U → AddCircle L → ℂ) : ℝ :=
  ∑ i, ∫ x, ‖A i x‖^2 ∂haarAddCircle

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_coeff (A : U → AddCircle L → ℂ) (k : ℤ) (i : U) : ℂ :=
  fourierCoeff (A i) k

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_truncate (S : Finset ℤ) (A : U → AddCircle L → ℂ)
    (i : U) : AddCircle L → ℂ := e396_mellin_project S (A i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_L2 (A : U → AddCircle L → ℂ) := ∀ i, MemLp (A i) 2 haarAddCircle

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_parseval_vec (hA : e396_mellin_L2 A) :
    HasSum (fun k : ℤ => e396_mellin_vec (e396_mellin_coeff A k))
      (e396_mellin_energy A) :=
  hasSum_sum (s := univ) (f := fun i k => ‖fourierCoeff (A i) k‖ ^ 2)
    (fun i _ => e396_mellin_parseval (hA i))

omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_truncate_L2 (S : Finset ℤ) (A : U → AddCircle L → ℂ) :
    e396_mellin_L2 (e396_mellin_truncate S A) :=
  fun i => e396_mellin_project_L2 S (A i)

omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_L2.sub {B : U → AddCircle L → ℂ} (hA : e396_mellin_L2 A)
    (hB : e396_mellin_L2 B) : e396_mellin_L2 (A-B) :=
  fun i => (hA i).sub (hB i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_residual (S : Finset ℤ) (hA : e396_mellin_L2 A) :
    HasSum (fun k : ℤ => if k ∈ S then 0 else e396_mellin_vec (e396_mellin_coeff A k))
      (e396_mellin_energy (A - e396_mellin_truncate S A)) := by
  refine (e396_mellin_parseval_vec (hA.sub (e396_mellin_truncate_L2 S A))).congr_fun ?_
  intro k
  have he (i : U) : e396_mellin_coeff (A - e396_mellin_truncate S A) k i =
      e396_mellin_coeff A k i - (if k ∈ S then e396_mellin_coeff A k i else 0) := by
    exact (e396_mellin_coeff_sub (hA i) (e396_mellin_project_L2 S _) k).trans
      (congrArg (fourierCoeff (A i) k - ·) (e396_mellin_project_coeff S (A i) k))
  by_cases hk : k ∈ S <;> simp [e396_mellin_vec,he,hk]


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_vec_nonneg (v : U → ℂ) : 0 ≤ e396_mellin_vec v :=
  sum_nonneg fun _ _ => sq_nonneg _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_energy_nonneg (A : U → AddCircle L → ℂ) :
    0 ≤ e396_mellin_energy A :=
  sum_nonneg fun _ _ => integral_nonneg (fun _ => sq_nonneg _)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_projection_energy (S : Finset ℤ) (A : U → AddCircle L → ℂ) :
    e396_mellin_energy (e396_mellin_truncate S A) =
      ∑ k ∈ S, e396_mellin_vec (e396_mellin_coeff A k) := by
  have hp := e396_mellin_parseval_vec (e396_mellin_truncate_L2 S A)
  have he (k : ℤ) (i : U) : e396_mellin_coeff (e396_mellin_truncate S A) k i =
      (if k ∈ S then e396_mellin_coeff A k i else 0) :=
    e396_mellin_project_coeff S (A i) k
  let f (k : ℤ) := e396_mellin_vec (e396_mellin_coeff (e396_mellin_truncate S A) k)
  have h0 (k : ℤ) (hk : k ∉ S) : f k = 0 := by simp [f,e396_mellin_vec,he,hk]
  refine (hp.unique (hasSum_sum_of_ne_finset_zero h0)).trans (sum_congr rfl ?_)
  intro k hk
  simp [e396_mellin_vec,he,hk]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_energy_split (S : Finset ℤ) (hA : e396_mellin_L2 A) :
    e396_mellin_energy (A - e396_mellin_truncate S A) +
      (∑ k ∈ S, e396_mellin_vec (e396_mellin_coeff A k)) = e396_mellin_energy A := by
  let f (k : ℤ) := if k ∈ S then e396_mellin_vec (e396_mellin_coeff A k) else 0
  have hf : HasSum f (∑ k ∈ S, e396_mellin_vec (e396_mellin_coeff A k)) := by
    have hu : HasSum f (∑ k ∈ S, f k) := hasSum_sum_of_ne_finset_zero (f := f) (s := S)
      (fun k hk => ite_eq_right hk)
    rwa [sum_congr rfl (show ∀ k ∈ S, f k = e396_mellin_vec (e396_mellin_coeff A k)
      from fun _ hk => ite_eq_left hk)] at hu
  refine HasSum.unique (((e396_mellin_residual S hA).add hf).congr_fun ?_)
    (e396_mellin_parseval_vec hA)
  intro k
  by_cases hk : k ∈ S <;> simp [f,hk]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_energy_upper (S : Finset ℤ) (hA : e396_mellin_L2 A) :
    (∑ k ∈ S, e396_mellin_vec (e396_mellin_coeff A k)) ≤ e396_mellin_energy A :=
  le_trans (le_add_of_nonneg_left (e396_mellin_energy_nonneg _))
    (e396_mellin_energy_split S hA).le


                      
end
end

                      
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {U V : Type*} [Fintype U] [Fintype V]
  {A : U → AddCircle L → ℂ} {B : V → AddCircle L → ℂ} {S K : Finset ℤ}

                                                                      
                                                                          
                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_sparse {m : ℝ} (hm : 0 ≤ m)
    (hA : e396_mellin_L2 A) (hB : e396_mellin_L2 B)
    (hfull : ∀ k, e396_mellin_vec (e396_mellin_coeff B k) ≤
      m * e396_mellin_vec (e396_mellin_coeff A k))
    (hgap : ∀ k ∈ K, k ∉ S → 2 * e396_mellin_vec (e396_mellin_coeff B k) ≤
      m * e396_mellin_vec (e396_mellin_coeff A k)) :
    m * e396_mellin_energy (A - e396_mellin_truncate S A) ≤
      m * e396_mellin_energy (A - e396_mellin_truncate K A) +
        2 * (m * e396_mellin_energy A - e396_mellin_energy B) := by
  refine hasSum_le ?_ ((e396_mellin_residual S hA).mul_left m)
    (((e396_mellin_residual K hA).mul_left m).add
      ((((e396_mellin_parseval_vec hA).mul_left m).sub
        (e396_mellin_parseval_vec hB)).mul_left 2))
  intro k
  have hn := mul_nonneg hm (e396_mellin_vec_nonneg (e396_mellin_coeff A k))
  by_cases hk : k ∈ K
  · by_cases hs : k ∈ S
    · simp only [hk,hs,ite_true]
      linarith only [hfull k]
    · simp only [hk,hs,ite_true,ite_false]
      linarith only [hgap k hk hs]
  by_cases hs : k ∈ S <;> simp only [hk,hs,ite_true,ite_false] <;>
    linarith only [hn,hfull k]


                                                                    
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_sparse_diff {m : ℝ} (hm : 0 ≤ m) (hA : e396_mellin_L2 A)
    {ι : Type*} (T : Finset ι) (D : ι → V → AddCircle L → ℂ)
    (hD : ∀ i ∈ T, e396_mellin_L2 (D i))
    (hgap : ∀ k ∈ K, k ∉ S → m * e396_mellin_vec (e396_mellin_coeff A k) ≤
      ∑ i ∈ T, e396_mellin_vec (e396_mellin_coeff (D i) k)) :
    m * e396_mellin_energy (A - e396_mellin_truncate S A) ≤
      m * e396_mellin_energy (A - e396_mellin_truncate K A) +
        ∑ i ∈ T, e396_mellin_energy (D i) := by
  refine hasSum_le ?_ ((e396_mellin_residual S hA).mul_left m)
    (((e396_mellin_residual K hA).mul_left m).add
      (hasSum_sum (s := T)
        (f := fun i k => e396_mellin_vec (e396_mellin_coeff (D i) k))
        (fun i hi => e396_mellin_parseval_vec (hD i hi))))
  intro k
  have hn := mul_nonneg hm (e396_mellin_vec_nonneg (e396_mellin_coeff A k))
  have hd : 0 ≤ ∑ i ∈ T, e396_mellin_vec (e396_mellin_coeff (D i) k) :=
    sum_nonneg (fun _ _ => e396_mellin_vec_nonneg _)
  by_cases hk : k ∈ K
  · by_cases hs : k ∈ S
    · simp [hk,hs,hd]
    · simpa only [hk,hs,ite_true,ite_false,mul_zero,zero_add] using hgap k hk hs
  by_cases hs : k ∈ S <;> simp only [hk,hs,ite_true,ite_false] <;> linarith only [hn,hd]


                      
end
end

                    
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {U V : Type*} [Fintype U] [Fintype V]
  {A : U → AddCircle L → ℂ} {S K : Finset ℤ}

                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_map (M : Matrix V U ℂ) (h : ℝ) (A : U → AddCircle L → ℂ)
    (j : V) (x : AddCircle L) : ℂ :=
  ∑ i, M j i * A i (x + (h : AddCircle L))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_combined (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (A : U → AddCircle L → ℂ) : V → AddCircle L → ℂ :=
  ∑ p ∈ P, e396_mellin_map (M p) (Real.log p) A

                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_symbol (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (L : ℝ) (k : ℤ) (v : U → ℂ) : V → ℂ :=
  ∑ p ∈ P, lowDigitChar ((k : ℝ) * Real.log (p : ℝ) / L) • (M p).mulVec v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_contract (P : Finset ℕ) (M : ℕ → Matrix V U ℂ) : Prop :=
  ∀ p ∈ P, ∀ v, e396_mellin_vec ((M p).mulVec v) ≤ e396_mellin_vec v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_sparse_symbol (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (L : ℝ) (K S : Finset ℤ) : Prop :=
  ∀ k ∈ K, k ∉ S → ∀ v, 2 * e396_mellin_vec (e396_mellin_symbol P M L k v) ≤
    (P.card : ℝ)^2 * e396_mellin_vec v

omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_map_L2 (M : Matrix V U ℂ) (h : ℝ) (hA : e396_mellin_L2 A) :
    e396_mellin_L2 (e396_mellin_map M h A) := by
  intro j
  exact memLp_finsetSum _ (f := fun i x => M j i * A i (x + (h : AddCircle L)))
    (fun i _ => ((hA i).comp_measurePreserving
      (measurePreserving_add_right haarAddCircle (h : AddCircle L))).const_mul (M j i))

omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_combined_L2 (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (hA : e396_mellin_L2 A) : e396_mellin_L2 (e396_mellin_combined P M A) := by
  intro j
  rw [e396_mellin_combined,Finset.sum_apply]
  exact memLp_finsetSum' _ (fun p _ => e396_mellin_map_L2 (M p) _ hA j)

omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_map_coeff (M : Matrix V U ℂ) (h : ℝ) (hA : e396_mellin_L2 A)
    (k : ℤ) (j : V) :
    fourierCoeff (e396_mellin_map M h A j) k =
      lowDigitChar ((k : ℝ) * h / L) * (M.mulVec (e396_mellin_coeff A k)) j := by
  let f (i : U) (x : AddCircle L) := M j i * A i (x + (h : AddCircle L))
  have hi (i : U) (_ : i ∈ univ) : Integrable (f i) haarAddCircle :=
    (((hA i).comp_measurePreserving (measurePreserving_add_right haarAddCircle
      (h : AddCircle L))).const_mul (M j i)).integrable (by norm_num)
  have he : e396_mellin_map M h A j = ∑ i, f i := by
    funext x
    rw [Finset.sum_apply]
    rfl
  rw [he,fourierCoeff.sum _ _ hi,Finset.sum_apply,Matrix.mulVec,dotProduct,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold f
  rw [fourierCoeff.const_mul (fun x => A i (x + (h : AddCircle L))),
    e396_mellin_coeff_translate,mul_left_comm]
  rfl

omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_combined_coeff (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (hA : e396_mellin_L2 A) (k : ℤ) :
    e396_mellin_coeff (e396_mellin_combined P M A) k =
      e396_mellin_symbol P M L k (e396_mellin_coeff A k) := by
  funext j
  rw [e396_mellin_coeff,e396_mellin_combined,Finset.sum_apply,fourierCoeff.sum _ _
    (fun p _ => ((e396_mellin_map_L2 _ _ hA) j).integrable (by norm_num)),Finset.sum_apply,
    e396_mellin_symbol,Finset.sum_apply]
  apply sum_congr rfl
  intro p _
  exact e396_mellin_map_coeff _ _ hA k j


                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_vec_variance (P : Finset ℕ) (f : ℕ → V → ℂ) :
    (∑ p ∈ P, ∑ q ∈ P, e396_mellin_vec (f p - f q)) =
      2 * P.card * ∑ p ∈ P, e396_mellin_vec (f p) -
        2 * e396_mellin_vec (∑ p ∈ P, f p) := by
  simp only [e396_mellin_vec,Pi.sub_apply,Finset.sum_apply]
  conv_lhs =>
    arg 2; ext p; rw [sum_comm]
  rw [sum_comm]
  conv_rhs =>
    lhs; rhs; rw [sum_comm]
  rw [mul_sum,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun j _ => e396_mellin_variance P (fun p => f p j)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_vec_bound (P : Finset ℕ) (f : ℕ → V → ℂ)
    {c : ℝ} (hc : ∀ p ∈ P, e396_mellin_vec (f p) ≤ c) :
    e396_mellin_vec (∑ p ∈ P, f p) ≤ (P.card : ℝ)^2 * c := by
  have hh : 0 ≤ ∑ p ∈ P, ∑ q ∈ P, e396_mellin_vec (f p - f q) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => e396_mellin_vec_nonneg _
  rw [e396_mellin_vec_variance] at hh
  have hu := sum_le_sum hc
  rw [sum_const,nsmul_eq_mul] at hu
  linarith only [hh,mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) P.card)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_vec_isometry {z : ℂ} (hz : ‖z‖ = 1) (v : V → ℂ) :
    e396_mellin_vec (z • v) = e396_mellin_vec v := by
  simp only [e396_mellin_vec,Pi.smul_apply,smul_eq_mul,norm_mul,hz,one_mul]

variable {P : Finset ℕ} {M : ℕ → Matrix V U ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_contract.symbol (hc : e396_mellin_contract P M)
    (L : ℝ) (k : ℤ) (v : U → ℂ) :
    e396_mellin_vec (e396_mellin_symbol P M L k v) ≤ (P.card : ℝ)^2 * e396_mellin_vec v := by
  refine e396_mellin_vec_bound _ _ (fun p hp => ?_)
  rw [e396_mellin_vec_isometry (lowDigitChar_norm _)]
  exact hc p hp v

                                                                       
                                                                      
                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_matrix_sparse (hA : e396_mellin_L2 A)
    (hc : e396_mellin_contract P M) (hg : e396_mellin_sparse_symbol P M L K S) :
    (P.card : ℝ)^2 * e396_mellin_energy (A - e396_mellin_truncate S A) ≤
      (P.card : ℝ)^2 * e396_mellin_energy (A - e396_mellin_truncate K A) +
        2 * ((P.card : ℝ)^2 * e396_mellin_energy A -
          e396_mellin_energy (e396_mellin_combined P M A)) := by
  refine e396_mellin_sparse (sq_nonneg _) hA (e396_mellin_combined_L2 P M hA) ?_ ?_
  · intro k
    rw [e396_mellin_combined_coeff P M hA]
    exact hc.symbol L k _
  intro k hk hn
  rw [e396_mellin_combined_coeff P M hA]
  exact hg k hk hn _


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_image (M : ℕ → Matrix V U ℂ) (L : ℝ)
    (k : ℤ) (v : U → ℂ) (p : ℕ) : V → ℂ :=
  lowDigitChar ((k : ℝ) * Real.log (p : ℝ) / L) • (M p).mulVec v

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_pair_gap (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (L : ℝ) (K S : Finset ℤ) : Prop :=
  ∀ k ∈ K, k ∉ S → ∀ v, (P.card : ℝ)^2 * e396_mellin_vec v ≤
    ∑ p ∈ P, ∑ q ∈ P,
      e396_mellin_vec (e396_mellin_image M L k v p - e396_mellin_image M L k v q)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_error (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (A : U → AddCircle L → ℂ) : ℝ :=
  ∑ p ∈ P, ∑ q ∈ P, e396_mellin_energy
    (e396_mellin_map (M p) (Real.log p) A - e396_mellin_map (M q) (Real.log q) A)

omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_map_diff (M : ℕ → Matrix V U ℂ) (hA : e396_mellin_L2 A)
    (p q : ℕ) (k : ℤ) :
    e396_mellin_coeff
      (e396_mellin_map (M p) (Real.log p) A - e396_mellin_map (M q) (Real.log q) A) k =
      e396_mellin_image M L k (e396_mellin_coeff A k) p -
      e396_mellin_image M L k (e396_mellin_coeff A k) q := by
  funext j
  rw [e396_mellin_coeff,Pi.sub_apply,e396_mellin_coeff_sub
    (e396_mellin_map_L2 _ _ hA j) (e396_mellin_map_L2 _ _ hA j),
    e396_mellin_map_coeff _ _ hA,e396_mellin_map_coeff _ _ hA]
  rfl

                                                                   
                                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_matrix_pairs (hA : e396_mellin_L2 A)
    (hg : e396_mellin_pair_gap P M L K S) :
    (P.card : ℝ)^2 * e396_mellin_energy (A - e396_mellin_truncate S A) ≤
      (P.card : ℝ)^2 * e396_mellin_energy (A - e396_mellin_truncate K A) +
        e396_mellin_error P M A := by
  unfold e396_mellin_error
  rw [← sum_product']
  refine e396_mellin_sparse_diff (sq_nonneg _) hA _ _
    (fun i _ => (e396_mellin_map_L2 _ _ hA).sub (e396_mellin_map_L2 _ _ hA)) ?_
  intro k hk hn
  rw [sum_product]
  simp only [e396_mellin_map_diff M hA]
  exact hg k hk hn _

omit [Fact (0 < L)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_sparse_symbol.pair_gap (hg : e396_mellin_sparse_symbol P M L K S)
    (hi : ∀ p ∈ P, ∀ v, e396_mellin_vec ((M p).mulVec v) = e396_mellin_vec v) :
    e396_mellin_pair_gap P M L K S := by
  intro k hk hn v
  have he (p : ℕ) (hp : p ∈ P) :
      e396_mellin_vec (e396_mellin_image M L k v p) = e396_mellin_vec v :=
    (e396_mellin_vec_isometry (lowDigitChar_norm _) _).trans (hi p hp v)
  rw [e396_mellin_vec_variance,sum_congr rfl he,sum_const,nsmul_eq_mul]
  have hu := hg k hk hn v
  change 2 * e396_mellin_vec (∑ p ∈ P, e396_mellin_image M L k v p) ≤ _ at hu
  linarith only [hu]


                      
end
end

                   
section
open Filter Finset Topology
open scoped ComplexConjugate Matrix

noncomputable section

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_vec_self (v : U → ℂ) :
    (e396_mellin_vec v : ℂ) = star v ⬝ᵥ v := by
  rw [e396_mellin_vec,Complex.ofReal_sum,dotProduct]
  exact sum_congr rfl fun i _ => by
    rw [Complex.sq_norm,← Complex.mul_conj,Pi.star_apply,Complex.star_def,mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_dot (v w : U → ℂ) :
    ‖v ⬝ᵥ w‖^2 ≤ e396_mellin_vec v * e396_mellin_vec w := by
  rw [dotProduct]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  exact sum_mul_sq_le_sq_mul_sq univ (fun i => ‖v i‖) (fun i => ‖w i‖)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_gram (M : Matrix V U ℂ) (v : U → ℂ) :
    e396_mellin_vec (M *ᵥ v)^2 ≤
      e396_mellin_vec v * e396_mellin_vec (Mᴴ *ᵥ (M *ᵥ v)) := by
  have he : (e396_mellin_vec (M *ᵥ v) : ℂ) = star v ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ v)) := by
    rw [e396_mellin_vec_self, Matrix.star_mulVec, Matrix.dotProduct_mulVec (star v) Mᴴ]
  have hi := e396_mellin_dot (star v) (Mᴴ *ᵥ (M *ᵥ v))
  rw [← he,Complex.norm_real,Real.norm_of_nonneg (e396_mellin_vec_nonneg _)] at hi
  simpa only [e396_mellin_vec,Pi.star_apply,norm_star] using hi

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_adjoint {M : Matrix V U ℂ}
    (hc : ∀ v, e396_mellin_vec (M *ᵥ v) ≤ e396_mellin_vec v) (w : V → ℂ) :
    e396_mellin_vec (Mᴴ *ᵥ w) ≤ e396_mellin_vec w := by
  have hh := e396_mellin_gram Mᴴ w
  rw [Matrix.conjTranspose_conjTranspose] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left (hc _) (e396_mellin_vec_nonneg _))
  rw [sq] at hu
  rcases (e396_mellin_vec_nonneg (Mᴴ *ᵥ w)).eq_or_lt with h|h
  · rw [← h]
    exact e396_mellin_vec_nonneg _
  exact le_of_mul_le_mul_right hu h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_advance {M : Matrix V U ℂ} {v : U → ℂ} {c : ℝ}
    (h : c * e396_mellin_vec v ≤ e396_mellin_vec (M *ᵥ v)) :
    c * e396_mellin_vec (M *ᵥ v) ≤ e396_mellin_vec (Mᴴ *ᵥ (M *ᵥ v)) := by
  have hh := e396_mellin_gram M v
  rcases (e396_mellin_vec_nonneg v).eq_or_lt with hv|hv
  · rw [← hv,zero_mul] at hh
    have hz := sq_eq_zero_iff.mp (le_antisymm hh (sq_nonneg _))
    rw [hz,mul_zero]
    exact e396_mellin_vec_nonneg _
  apply le_of_mul_le_mul_left _ hv
  rw [← mul_assoc,mul_comm (e396_mellin_vec v)]
  rw [sq] at hh
  exact (mul_le_mul_of_nonneg_right h (e396_mellin_vec_nonneg _)).trans hh

                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_frob (M : Matrix V U ℂ) := ∑ i, e396_mellin_vec (M i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_frob_bound (M : Matrix V U ℂ) (v : U → ℂ) :
    e396_mellin_vec (M *ᵥ v) ≤ e396_mellin_frob M * e396_mellin_vec v := by
  rw [e396_mellin_frob,sum_mul]
  exact sum_le_sum fun i _ => e396_mellin_dot (M i) v


                                                                      
                                                                  
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_frob_power [DecidableEq U] {M : Matrix V U ℂ} {v : U → ℂ}
    {c : ℝ} (hc : 0 ≤ c) (h : c * e396_mellin_vec v < e396_mellin_vec (M *ᵥ v)) (j : ℕ) :
    (c^2)^j ≤ e396_mellin_frob ((Mᴴ * M)^j) := by
  have hv : 0 < e396_mellin_vec v := by
    rcases (e396_mellin_vec_nonneg v).eq_or_lt with he|he
    · have h' := e396_mellin_frob_bound M v
      rw [← he,mul_zero] at h' h
      exact False.elim (h.not_ge h')
    exact he
  let T (m : ℕ) := (Mᴴ * M)^m *ᵥ v
  have ht (m : ℕ) : (c^2)^m * e396_mellin_vec v ≤ e396_mellin_vec (T m) ∧
      c * e396_mellin_vec (T m) ≤ e396_mellin_vec (M *ᵥ T m) := by
    induction m with
    | zero => simpa [T] using h.le
    | succ m ih =>
      have he : T (m+1) = Mᴴ *ᵥ (M *ᵥ T m) := by
        unfold T
        rw [pow_succ',Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
      rw [he]
      have h₁ := e396_mellin_advance ih.2
      have h₂ := e396_mellin_advance h₁
      rw [Matrix.conjTranspose_conjTranspose] at h₂
      refine ⟨?_,h₂⟩
      rw [pow_succ' (c^2),mul_assoc]
      conv_lhs => lhs; rw [sq]
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left ih.1 hc).trans ih.2) hc).trans h₁
  exact le_of_mul_le_mul_right ((ht j).1.trans (e396_mellin_frob_bound _ v)) hv

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_contraction_entry {M : Matrix V U ℂ}
    (hc : ∀ v, e396_mellin_vec (M *ᵥ v) ≤ e396_mellin_vec v)
    (i : V) (j : U) : ‖M i j‖ ≤ 1 := by
  classical
  have he : e396_mellin_vec (Pi.single j (1 : ℂ)) = 1 := by
    unfold e396_mellin_vec
    rw [sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Pi.single_eq_of_ne hkj]
    · simp
  have hv := hc (Pi.single j (1 : ℂ))
  rw [he,Matrix.mulVec_single,show MulOpposite.op (1:ℂ) = 1 from rfl,one_smul] at hv
  have hx : ‖M i j‖^2 ≤ e396_mellin_vec (M.col j) :=
    single_le_sum (f := fun a => ‖M.col j a‖^2) (fun _ _ => sq_nonneg _) (mem_univ i)
  nlinarith only [hx,hv]


                      
end
end

                  
section
open Finset Filter Topology

                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_grid (K : ℕ) : Finset ℤ := Icc (-(K:ℤ)) K

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_mellin_kernel (K : ℕ) (x : ℝ) : ℂ :=
  ∑ k ∈ e396_mellin_grid K, lowDigitChar ((k:ℝ)*x)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_grid_card (K : ℕ) : (e396_mellin_grid K).card = 2*K + 1 := by
  rw [e396_mellin_grid, Int.card_Icc]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_kernel_card (K : ℕ) (x : ℝ) :
    ‖e396_mellin_kernel K x‖ ≤ 2*(K:ℝ) + 1 := by
  refine (norm_sum_le _ _).trans ?_
  simp only [lowDigitChar_norm, Finset.sum_const, nsmul_eq_mul, e396_mellin_grid_card]
  push_cast
  simp

                                                                    
                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_chord {x : ℝ} (hx : |x| ≤ 1/2) :
    4 * |x| ≤ ‖lowDigitChar x - 1‖ := by
  have hp := Real.pi_pos
  rw [lowDigitChar,mul_comm _ Complex.I,Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * x / 2 = Real.pi*x by ring,Real.norm_eq_abs,abs_mul,abs_of_pos
      (by norm_num : (0:ℝ)<2)]
  have he : |Real.pi*x| ≤ Real.pi / 2 := by
    rw [abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left hx hp.le).trans_eq (by ring)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin he) (by norm_num))
  rw [abs_mul,abs_of_pos hp]
  exact le_of_eq (by field_simp; ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_geom (K : ℕ) (x : ℝ) :
    e396_mellin_kernel K x = lowDigitChar (-(K:ℝ)*x) *
      ∑ i ∈ range (2*K+1), (lowDigitChar x)^i := by
  symm
  rw [Finset.mul_sum,e396_mellin_kernel]
  refine Finset.sum_bij (fun i _ => (i:ℤ) - K) ?_ ?_ ?_ ?_
  · intro i hi
    have := mem_range.mp hi
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  · intro i _ j _ he
    omega
  · intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    exact ⟨(k+K).toNat,mem_range.mpr (by omega),by omega⟩
  · intro i _
    rw [← lowDigitChar_nat_mul,← lowDigitChar_add]
    push_cast
    congr 1
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_kernel_small (K : ℕ) {x : ℝ} (h0 : 0 < |x|) (hx : |x| ≤ 1/2) :
    ‖e396_mellin_kernel K x‖ * |x| ≤ 1 := by
  have hh := e396_mellin_chord hx
  have hu : ‖e396_mellin_kernel K x‖ * ‖lowDigitChar x - 1‖ ≤ 2 := by
    rw [e396_mellin_geom,norm_mul,lowDigitChar_norm,one_mul,← norm_mul,geom_sum_mul]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_pow,lowDigitChar_norm,one_pow,norm_one]
    norm_num
  have hb := (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans hu
  linarith

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_log_lower {a b N : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ N) :
    (b:ℝ) - a ≤ (N:ℝ) * (Real.log b - Real.log a) := by
  have hpa : 0 < (a:ℝ) := by positivity
  have hpb : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have he := Real.log_le_sub_one_of_pos (div_pos hpa hpb)
  rw [Real.log_div hpa.ne' hpb.ne', le_sub_iff_add_le, le_div_iff₀ hpb] at he
  refine le_trans (b:=(b:ℝ)*(Real.log b - Real.log a)) (by linarith) ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb)
    (sub_nonneg.mpr (Real.log_le_log hpa (by exact_mod_cast hab)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_log_gap {a b N : ℕ} (ha : a ∈ Icc 1 N) (hb : b ∈ Icc 1 N) :
    |(a:ℝ) - b| ≤ (N:ℝ) * |Real.log a - Real.log b| := by
  obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
  obtain ⟨hb,hb'⟩ := mem_Icc.mp hb
  rcases le_total a b with h | h
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (a:ℝ) ≤ b)),
      abs_sub_comm (Real.log _)]
    exact (e396_mellin_log_lower ha h hb').trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
  · rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h : (b:ℝ) ≤ a))]
    exact (e396_mellin_log_lower hb h ha').trans
      (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_mellin_majorant (K N : ℕ) (L : ℝ) (a b : ℕ) : ℝ :=
  (if b = a then 2*(K:ℝ)+1 else 0) +
    L*N*(((a-b:ℕ):ℝ)⁻¹ + ((b-a:ℕ):ℝ)⁻¹)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_majorant_nn (K N : ℕ) {L : ℝ} (hL : 0 < L) (a b : ℕ) :
    0 ≤ e396_mellin_majorant K N L a b := by
  unfold e396_mellin_majorant
  split <;> positivity

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_majorant_bound (K : ℕ) {a b N : ℕ} (ha : a ∈ Icc 1 N)
    (hb : b ∈ Icc 1 N) {L : ℝ} (hL : 0 < L)
    (hgap : 2 * |Real.log a - Real.log b| ≤ L) :
    ‖e396_mellin_kernel K ((Real.log a - Real.log b)/L)‖ ≤
      e396_mellin_majorant K N L a b := by
  by_cases he : b = a
  · subst b
    simpa [e396_mellin_majorant] using e396_mellin_kernel_card K
      ((Real.log a - Real.log a)/L)
  have hp : 0 < |(a:ℝ)-b| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast (Ne.symm he)))
  have hg := e396_mellin_log_gap ha hb
  have hl : 0 < |Real.log a - Real.log b| :=
    pos_of_mul_pos_right (hp.trans_le hg) (by positivity)
  have hs : |(Real.log a - Real.log b)/L| ≤ 1/2 := by
    rw [abs_div,abs_of_pos hL,div_le_iff₀ hL]
    linarith
  have hv : 0 < |(Real.log a - Real.log b)/L| := by
    rw [abs_div]
    positivity
  have hk := e396_mellin_kernel_small K hv hs
  rw [abs_div,abs_of_pos hL,← mul_div_assoc,div_le_iff₀ hL,one_mul] at hk
  have hr : ((a-b:ℕ):ℝ)⁻¹ + ((b-a:ℕ):ℝ)⁻¹ = |(a:ℝ)-b|⁻¹ := by
    rcases le_total a b with hab | hba
    · rw [Nat.sub_eq_zero_of_le hab,Nat.cast_zero,inv_zero,zero_add,Nat.cast_sub hab,
        abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hab))]
    · rw [Nat.sub_eq_zero_of_le hba,Nat.cast_zero,inv_zero,add_zero,Nat.cast_sub hba,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hba))]
  rw [e396_mellin_majorant,ite_eq_right he,zero_add,hr,← div_eq_mul_inv,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left hg (norm_nonneg _)).trans ?_
  rw [mul_left_comm,mul_comm L]
  exact mul_le_mul_of_nonneg_left hk (by positivity)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_recip {N : ℕ} (f : ℕ → ℕ)
    (hu : ∀ b ∈ Icc 1 N, f b ≤ N) (hi : ∀ b c, f b ≠ 0 → f b = f c → b = c) :
    (∑ b ∈ Icc 1 N, (f b:ℝ)⁻¹) ≤ 1 + Real.log N := by
  have he : (∑ b ∈ (Icc 1 N).filter (fun b => f b ≠ 0), (f b:ℝ)⁻¹) =
      ∑ b ∈ Icc 1 N, (f b:ℝ)⁻¹ := by
    refine sum_subset (filter_subset _ _) ?_
    intro b hb h
    have hz : f b = 0 := by_contra (fun he => h (mem_filter.mpr ⟨hb,he⟩))
    simp [hz]
  rw [← he]
  have h := harmonic_le_one_add_log N
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  refine le_trans ?_ h
  refine sum_le_sum_of_injOn f ?_ ?_ (fun _ _ => le_rfl) (fun _ _ _ => by positivity)
  · intro b hb c _ e
    exact hi b c (mem_filter.mp hb).2 e
  · intro i hi
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hi
    obtain ⟨hb,hn⟩ := mem_filter.mp hb
    exact mem_Icc.mpr ⟨by omega,hu b hb⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_mellin_cost (K N : ℕ) (L : ℝ) : ℝ :=
  (2*(K:ℝ)+1) + 2*L*N*(1+Real.log N)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_majorant_sum (K : ℕ) {a N : ℕ} (ha : a ∈ Icc 1 N)
    {L : ℝ} (hL : 0 < L) :
    (∑ b ∈ Icc 1 N, e396_mellin_majorant K N L a b) ≤ e396_mellin_cost K N L := by
  have h₁ := e396_mellin_recip (N:=N) (fun b => a-b)
    (fun b _ => (Nat.sub_le _ _).trans (mem_Icc.mp ha).2) (fun _ _ _ _ => by omega)
  have h₂ := e396_mellin_recip (N:=N) (fun b => b-a)
    (fun b hb => (Nat.sub_le _ _).trans (mem_Icc.mp hb).2) (fun _ _ _ _ => by omega)
  simp only [e396_mellin_majorant,Finset.sum_add_distrib,Finset.sum_ite_eq',
    ite_eq_left ha,← Finset.mul_sum,e396_mellin_cost]
  refine add_le_add le_rfl ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (by positivity : 0 ≤ L*N)).trans_eq ?_
  ring
end

              
section
open Finset Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_mellin_wave {ι : Type*} (d : ι → ℕ) (f : ι → ℂ)
    (L : ℝ) (k : ℤ) (x : ι) : ℂ :=
  f x * lowDigitChar ((k:ℝ) * Real.log (d x:ℝ) / L)

                                                                   
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_cross {ι : Type*} (d : ι → ℕ) (f : ι → ℂ)
    (L : ℝ) (K : ℕ) (x y : ι) :
    (∑ k ∈ e396_mellin_grid K,
      e396_mellin_wave d f L k x * (starRingEnd ℂ) (e396_mellin_wave d f L k y)) =
    (f x * (starRingEnd ℂ) (f y)) *
      e396_mellin_kernel K ((Real.log (d x) - Real.log (d y))/L) := by
  rw [e396_mellin_kernel, mul_sum]
  refine sum_congr rfl ?_
  intro k _
  have he : (k:ℝ) * ((Real.log (d x) - Real.log (d y))/L) =
      (k:ℝ)*Real.log (d x)/L + -((k:ℝ)*Real.log (d y)/L) := by ring
  simp only [e396_mellin_wave,map_mul,lowDigitChar_conj,he,lowDigitChar_add]
  ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_l2_expansion {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → ℂ)
    (L : ℝ) (K : ℕ) :
    ((∑ k ∈ e396_mellin_grid K, ‖∑ x ∈ s, e396_mellin_wave d f L k x‖^2:ℝ):ℂ) =
    ∑ x ∈ s, ∑ y ∈ s, (f x * (starRingEnd ℂ) (f y)) *
      e396_mellin_kernel K ((Real.log (d x) - Real.log (d y))/L) := by
  rw [Complex.ofReal_sum]
  simp only [Complex.sq_norm,← Complex.mul_conj,map_sum,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl ?_
  intro x _
  rw [Finset.sum_comm]
  exact sum_congr rfl fun y _ => e396_mellin_cross d f L K x y

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_l2_row {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → ℂ)
    {N D : ℕ} (hd : ∀ x ∈ s, d x ∈ Icc 1 N)
    (hr : ∀ b : ℕ, (s.filter (fun x => d x = b)).card ≤ D)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ 1) {L : ℝ} (hL : 0 < L)
    (hgap : ∀ x ∈ s, ∀ y ∈ s, 2 * |Real.log (d x) - Real.log (d y)| ≤ L)
    (K : ℕ) (x : ι) (hx : x ∈ s) :
    ‖∑ y ∈ s, (f x * (starRingEnd ℂ) (f y)) *
      e396_mellin_kernel K ((Real.log (d x) - Real.log (d y))/L)‖ ≤
      e396_mellin_cost K N L * D := by
  refine (norm_sum_le _ _).trans ?_
  trans ∑ y ∈ s, e396_mellin_majorant K N L (d x) (d y)
  · refine sum_le_sum ?_
    intro y hy
    rw [norm_mul,norm_mul,Complex.norm_conj]
    have hc : ‖f x‖ * ‖f y‖ ≤ 1 :=
      (mul_le_of_le_one_left (norm_nonneg _) (hf x hx)).trans (hf y hy)
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans
      (e396_mellin_majorant_bound K (hd x hx) (hd y hy) hL (hgap x hx y hy))
  rw [← Finset.sum_fiberwise_of_maps_to' hd (e396_mellin_majorant K N L (d x))]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (e396_mellin_majorant_sum K (hd x hx) hL) (Nat.cast_nonneg D))
  rw [Finset.sum_mul]
  refine sum_le_sum ?_
  intro b _
  rw [sum_const,nsmul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr b) (e396_mellin_majorant_nn K N hL _ _)


                                                                    
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_l2 {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → ℂ)
    {N D : ℕ} (hd : ∀ x ∈ s, d x ∈ Icc 1 N)
    (hr : ∀ b : ℕ, (s.filter (fun x => d x = b)).card ≤ D)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ 1) {L : ℝ} (hL : 0 < L)
    (hgap : ∀ x ∈ s, ∀ y ∈ s, 2 * |Real.log (d x) - Real.log (d y)| ≤ L)
    (K : ℕ) :
    (∑ k ∈ e396_mellin_grid K, ‖∑ x ∈ s, e396_mellin_wave d f L k x‖^2) ≤
      e396_mellin_cost K N L * D * s.card := by
  rw [← Real.norm_of_nonneg (show 0 ≤ ∑ k ∈ e396_mellin_grid K,
    ‖∑ x ∈ s, e396_mellin_wave d f L k x‖^2 from sum_nonneg fun _ _ => sq_nonneg _),
    ← Complex.norm_real, e396_mellin_l2_expansion]
  refine (norm_sum_le _ _).trans ((sum_le_sum
    (e396_mellin_l2_row s d f hd hr hf hL hgap K)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul,mul_comm]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_log_bounds {a N : ℕ} (ha : a ∈ Icc 1 N) :
    0 ≤ Real.log a ∧ Real.log a ≤ Real.log N := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp ha
  exact ⟨Real.log_natCast_nonneg _,Real.log_le_log (by positivity) (by exact_mod_cast hu)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_full_gap {a b N : ℕ} (ha : a ∈ Icc 1 N) (hb : b ∈ Icc 1 N)
    {L : ℝ} (hL : 2 * Real.log N ≤ L) :
    2 * |Real.log a - Real.log b| ≤ L := by
  have ha' := e396_mellin_log_bounds ha
  have hb' := e396_mellin_log_bounds hb
  exact (mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩)
    (by norm_num : (0:ℝ) ≤ 2)).trans hL

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_l2_cell {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → ℂ)
    {N D : ℕ} (hd : ∀ x ∈ s, d x ∈ Icc 1 N)
    (hr : ∀ b : ℕ, (s.filter (fun x => d x = b)).card ≤ D)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ 1) {L : ℝ} (hL : 1 ≤ L)
    (K i : ℕ) :
    let t := s.filter (fun x => ⌊2 * Real.log (d x)⌋₊ = i)
    (∑ k ∈ e396_mellin_grid K, ‖∑ x ∈ t, e396_mellin_wave d f L k x‖^2) ≤
      e396_mellin_cost K N L * D * t.card := by
  intro t
  have hsub : t ⊆ s := filter_subset _ _
  refine e396_mellin_l2 t d f (fun x hx => hd x (hsub hx)) ?_
    (fun x hx => hf x (hsub hx)) (by linarith) ?_ K
  · intro b
    refine le_trans (card_le_card ?_) (hr b)
    intro x hx
    exact mem_filter.mpr ⟨hsub (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
  · intro x hx y hy
    have H (z : ι) (hz : z ∈ t) :
        (i:ℝ) ≤ 2 * Real.log (d z) ∧ 2 * Real.log (d z) < i+1 := by
      rw [← (show ⌊2 * Real.log (d z)⌋₊ = i from (mem_filter.mp hz).2)]
      exact ⟨Nat.floor_le (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)),
        Nat.lt_floor_add_one _⟩
    have hx' := H x hx
    have hy' := H y hy
    rw [← abs_of_pos (by norm_num : (0:ℝ)<2),← abs_mul]
    exact abs_le.mpr ⟨by linarith,by linarith⟩


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_cs {ι : Type*} (T : Finset ι) (V : ι → ℂ) :
    ‖∑ i ∈ T, V i‖ ^ 2 ≤ T.card * ∑ i ∈ T, ‖V i‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simpa only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (fun i => ‖V i‖)

                                                                       
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_l2_short {ι : Type*} (s : Finset ι) (d : ι → ℕ) (f : ι → ℂ)
    {N D : ℕ} (hd : ∀ x ∈ s, d x ∈ Icc 1 N)
    (hr : ∀ b : ℕ, (s.filter (fun x => d x = b)).card ≤ D)
    (hf : ∀ x ∈ s, ‖f x‖ ≤ 1) {L : ℝ} (hL : 1 ≤ L) (K : ℕ) :
    (∑ k ∈ e396_mellin_grid K, ‖∑ x ∈ s, e396_mellin_wave d f L k x‖^2) ≤
      (2*Real.log N+1) * (e396_mellin_cost K N L * D * s.card) := by
  let T := range (⌊2 * Real.log N⌋₊+1)
  let c (x : ι) := ⌊2 * Real.log (d x)⌋₊
  let S (i : ℕ) := s.filter (fun x => c x = i)
  have hc : ∀ x ∈ s, c x ∈ T := by
    intro x hx
    exact mem_range.mpr (Nat.lt_succ_iff.mpr (Nat.floor_mono
      (mul_le_mul_of_nonneg_left (e396_mellin_log_bounds (hd x hx)).2 (by norm_num))))
  have hcard : (T.card:ℝ) ≤ 2*Real.log N+1 := by
    rw [show T = range (⌊2 * Real.log N⌋₊+1) from rfl,card_range,Nat.cast_succ]
    exact add_le_add_left (Nat.floor_le (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))) _
  have hsum : (∑ i ∈ T, ((S i).card:ℝ)) = s.card := by
    simpa only [S,sum_const,nsmul_eq_mul,mul_one] using
      Finset.sum_fiberwise_of_maps_to hc (fun _ => (1:ℝ))
  trans ∑ k ∈ e396_mellin_grid K, (T.card:ℝ) *
    ∑ i ∈ T, ‖∑ x ∈ S i, e396_mellin_wave d f L k x‖^2
  · refine sum_le_sum ?_
    intro k _
    rw [← Finset.sum_fiberwise_of_maps_to hc (e396_mellin_wave d f L k)]
    exact e396_mellin_cs T _
  rw [← Finset.mul_sum,Finset.sum_comm]
  refine mul_le_mul hcard ?_ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
    (hcard.trans' (Nat.cast_nonneg _))
  refine (sum_le_sum (fun i _ => e396_mellin_l2_cell s d f hd hr hf hL K i)).trans_eq ?_
  change ∑ i ∈ T, e396_mellin_cost K N L * D * (S i).card = _
  rw [← Finset.mul_sum,hsum]
end

            
section
open Finset Filter Topology

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_product_mem {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {R : ℕ} (hR : ∀ p ∈ P, p ≤ 2*R) {j : ℕ} (q : Fin j → ℕ)
    (hq : q ∈ e396_mellin_tuples P j) : (∏ i, q i) ∈ Icc 1 ((2*R)^j) := by
  refine mem_Icc.mpr ⟨prod_pos (fun i _ => (e396_mellin_tuples_prime hP hq i).pos),?_⟩
  have he : (∏ i, q i) ≤ ∏ _i : Fin j, 2*R :=
    Finset.prod_le_prod fun i _ => hR _ (Fintype.mem_piFinset.mp hq i)
  simpa only [prod_const,card_univ,Fintype.card_fin] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_product_norm {P : Finset ℕ} {a : ℕ → ℂ} (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    {j : ℕ} (q : Fin j → ℕ) (hq : q ∈ e396_mellin_tuples P j) :
    ‖∏ i, a (q i)‖ ≤ 1 := by
  rw [norm_prod]
  exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ha _ (Fintype.mem_piFinset.mp hq i))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_pow_norm {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (a : ℕ → ℂ) (L : ℝ) (j : ℕ) (k : ℤ) :
    ‖e396_mellin_sum P a L k‖ ^ (2*j) =
      ‖∑ q ∈ e396_mellin_tuples P j,
        e396_mellin_wave (fun q : Fin j → ℕ => ∏ i, q i)
          (fun q => ∏ i, a (q i)) L k q‖ ^ 2 := by
  rw [mul_comm 2 j,pow_mul,← norm_pow,e396_mellin_sum_pow hP]
  rfl

                                                                     
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_high_moment {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {R : ℕ} (hR : ∀ p ∈ P, p ≤ 2*R) {a : ℕ → ℂ} (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (K j : ℕ) {L : ℝ} (hL : 2*Real.log (↑((2*R)^j:ℕ):ℝ)+1 ≤ L) :
    (∑ k ∈ e396_mellin_grid K, ‖e396_mellin_sum P a L k‖^(2*j)) ≤
      e396_mellin_cost K ((2*R)^j) L * (j.factorial:ℝ) * (P.card:ℝ)^j := by
  have hL' := Real.log_natCast_nonneg ((2*R)^j)
  have he := e396_mellin_l2 (e396_mellin_tuples P j)
    (fun q => ∏ i, q i) (fun q => ∏ i, a (q i)) (e396_mellin_product_mem hP hR)
    (e396_mellin_tuples_fiber hP j) (e396_mellin_product_norm ha)
    (by linarith : 0 < L)
    (fun x hx y hy => e396_mellin_full_gap (e396_mellin_product_mem hP hR x hx)
      (e396_mellin_product_mem hP hR y hy) (by linarith)) K
  simp_rw [e396_mellin_pow_norm hP]
  simpa only [e396_mellin_tuples_card,Nat.cast_pow] using he



                                                                        
                                                                             
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_high_moment_short {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {R : ℕ} (hR : ∀ p ∈ P, p ≤ 2*R) {a : ℕ → ℂ} (ha : ∀ p ∈ P, ‖a p‖ ≤ 1)
    (K j : ℕ) {L : ℝ} (hL : 1 ≤ L) :
    (∑ k ∈ e396_mellin_grid K, ‖e396_mellin_sum P a L k‖^(2*j)) ≤
      (2*Real.log (↑((2*R)^j:ℕ):ℝ)+1) *
        (e396_mellin_cost K ((2*R)^j) L * (j.factorial:ℝ) * (P.card:ℝ)^j) := by
  have he := e396_mellin_l2_short (e396_mellin_tuples P j)
    (fun q => ∏ i, q i) (fun q => ∏ i, a (q i)) (e396_mellin_product_mem hP hR)
    (e396_mellin_tuples_fiber hP j) (e396_mellin_product_norm ha) hL K
  simp_rw [e396_mellin_pow_norm hP]
  simpa only [e396_mellin_tuples_card,Nat.cast_pow] using he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def e396_mellin_large (P : Finset ℕ) (a : ℕ → ℂ) (L : ℝ) (K : ℕ) :
    Finset ℤ :=
  (e396_mellin_grid K).filter (fun k => 1/2 ≤ ‖(P.card:ℂ)⁻¹ * e396_mellin_sum P a L k‖)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_markov {P : Finset ℕ} (hp : P.Nonempty)
    {a : ℕ → ℂ} {L : ℝ} (K j : ℕ) {C : ℝ}
    (h : (∑ k ∈ e396_mellin_grid K, ‖e396_mellin_sum P a L k‖^(2*j)) ≤ C*(P.card:ℝ)^j) :
    ((e396_mellin_large P a L K).card:ℝ) ≤ 4^j * C / (P.card:ℝ)^j := by
  let S := e396_mellin_large P a L K
  have hM : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  have hs : (S.card:ℝ) * (P.card:ℝ)^(2*j) ≤
      (4:ℝ)^j * ∑ k ∈ e396_mellin_grid K, ‖e396_mellin_sum P a L k‖^(2*j) := by
    rw [← nsmul_eq_mul,← Finset.sum_const,Finset.mul_sum]
    have hsub : S ⊆ e396_mellin_grid K := fun k h => (mem_filter.mp h).1
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => by positivity))
    refine sum_le_sum ?_
    intro k hk
    have hh := (mem_filter.mp hk).2
    rw [norm_mul,norm_inv,Complex.norm_natCast,inv_mul_eq_div,le_div_iff₀ hM] at hh
    have hh' : (P.card:ℝ) ≤ 2 * ‖e396_mellin_sum P a L k‖ := by linarith
    refine (pow_le_pow_left₀ hM.le hh' (2*j)).trans_eq ?_
    rw [mul_pow,pow_mul (2:ℝ)]
    norm_num
  have ht := hs.trans (mul_le_mul_of_nonneg_left h (by positivity))
  rw [le_div_iff₀ (pow_pos hM _)]
  apply le_of_mul_le_mul_right _ (pow_pos hM j)
  rw [mul_assoc,← pow_add,← two_mul,mul_assoc ((4:ℝ)^j)]
  exact ht


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_large_card {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hp : P.Nonempty) {R : ℕ} (hR : ∀ p ∈ P, p ≤ 2*R)
    {a : ℕ → ℂ} (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (K j : ℕ)
    {L : ℝ} (hL : 2*Real.log (↑((2*R)^j:ℕ):ℝ)+1 ≤ L) :
    ((e396_mellin_large P a L K).card:ℝ) ≤
      4^j * (e396_mellin_cost K ((2*R)^j) L * (j.factorial:ℝ)) / (P.card:ℝ)^j :=
  e396_mellin_markov hp K j (e396_mellin_high_moment hP hR ha K j hL)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_large_card_short {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (hp : P.Nonempty) {R : ℕ} (hR : ∀ p ∈ P, p ≤ 2*R)
    {a : ℕ → ℂ} (ha : ∀ p ∈ P, ‖a p‖ ≤ 1) (K j : ℕ)
    {L : ℝ} (hL : 1 ≤ L) :
    ((e396_mellin_large P a L K).card:ℝ) ≤
      4^j * ((2*Real.log (↑((2*R)^j:ℕ):ℝ)+1) *
        (e396_mellin_cost K ((2*R)^j) L * (j.factorial:ℝ))) / (P.card:ℝ)^j := by
  refine e396_mellin_markov hp K j ?_
  rw [mul_assoc (2*Real.log _+1)]
  exact e396_mellin_high_moment_short hP hR ha K j hL

                                                                   
                                     
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_large_iff_centered {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (a : ℕ → ℂ) (L : ℝ) (K : ℕ) {r : ℝ} (hr : 0 < r) (k : ℤ) :
    k ∈ e396_mellin_large P a L K ↔ k ∈ Icc (-(K:ℤ)) K ∧
      1/2 ≤ ‖(P.card:ℂ)⁻¹ * ∑ p ∈ P, a p * lowDigitChar
        ((k:ℝ)*Real.log ((p:ℝ)/r)/L)‖ := by
  have he : (∑ p ∈ P, a p * lowDigitChar ((k:ℝ)*Real.log ((p:ℝ)/r)/L)) =
      e396_mellin_sum P a L k * lowDigitChar (-((k:ℝ)*Real.log r/L)) := by
    rw [e396_mellin_sum, Finset.sum_mul]
    refine sum_congr rfl ?_
    intro p hp
    rw [Real.log_div (by exact_mod_cast (hP _ hp).ne_zero) hr.ne',mul_sub,sub_div,
      sub_eq_add_neg,lowDigitChar_add,mul_assoc]
  rw [he,← mul_assoc,norm_mul,lowDigitChar_norm,mul_one]
  exact mem_filter
end

                 
section
open Filter Finset Topology
open scoped ComplexConjugate Matrix

noncomputable section

variable {U V W : Type*} [Fintype U] [Fintype V] [Fintype W]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_cons_sum {G : Type*} [AddCommMonoid G] (P : Finset ℕ) (j : ℕ)
    (f : (Fin (j+1) → ℕ) → G) :
    (∑ q ∈ e396_mellin_tuples P (j+1), f q) =
      ∑ p ∈ P, ∑ q ∈ e396_mellin_tuples P j, f (Fin.cons p q) := by
  rw [← sum_product']
  refine sum_bij' (fun q _ => (q 0, Fin.tail q)) (fun v _ => Fin.cons v.1 v.2)
    ?_ ?_ ?_ ?_ ?_
  · intro q hq
    have h := Fintype.mem_piFinset.mp hq
    exact mem_product.mpr ⟨h 0,Fintype.mem_piFinset.mpr fun i => h i.succ⟩
  · intro v hv
    have h := mem_product.mp hv
    apply Fintype.mem_piFinset.mpr
    intro i
    refine Fin.cases ?_ (fun i => ?_) i
    · simpa only [Fin.cons_zero] using h.1
    · simpa only [Fin.cons_succ] using Fintype.mem_piFinset.mp h.2 i
  · exact fun q _ => Fin.cons_self_tail q
  · intro v _
    simp only [Fin.cons_zero,Fin.tail_cons,Prod.mk.eta]
  · intro q _
    rw [Fin.cons_self_tail]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_tuples_zero (P : Finset ℕ) :
    e396_mellin_tuples P 0 = {fun _ => 0} := by
  ext x
  simp [e396_mellin_tuples,Subsingleton.elim x (fun _ => 0)]
  exact Subsingleton.elim _ _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_matrix (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (L : ℝ) (k : ℤ) : Matrix V U ℂ :=
  ∑ p ∈ P, lowDigitChar ((k : ℝ) * Real.log (p : ℝ) / L) • M p

omit [Fintype V] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_matrix_action (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (L : ℝ) (k : ℤ) (v : U → ℂ) :
    e396_mellin_matrix P M L k *ᵥ v = e396_mellin_symbol P M L k v := by
  simp only [e396_mellin_matrix,Matrix.sum_mulVec,Matrix.smul_mulVec,e396_mellin_symbol]

variable [DecidableEq U] {P : Finset ℕ} {M : ℕ → Matrix V U ℂ}

                                                                    
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_word (M : ℕ → Matrix V U ℂ) :
    ∀ j : ℕ, (Fin j → ℕ) → (Fin j → ℕ) → Matrix U U ℂ
  | 0, _, _ => 1
  | j+1, q, p => ((M (q 0))ᴴ * M (p 0)) *
      e396_mellin_word M j (Fin.tail q) (Fin.tail p)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_word_bound (hc : e396_mellin_contract P M)
    {j : ℕ} {q p : Fin j → ℕ} (hq : q ∈ e396_mellin_tuples P j)
    (hp : p ∈ e396_mellin_tuples P j) (v : U → ℂ) :
    e396_mellin_vec (e396_mellin_word M j q p *ᵥ v) ≤ e396_mellin_vec v := by
  induction j with
  | zero => rw [e396_mellin_word,Matrix.one_mulVec]
  | succ j ih =>
    have hq' := Fintype.mem_piFinset.mp hq
    have hp' := Fintype.mem_piFinset.mp hp
    rw [e396_mellin_word,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact (e396_mellin_adjoint (hc _ (hq' 0)) _).trans
      ((hc _ (hp' 0) _).trans (ih
        (Fintype.mem_piFinset.mpr fun i => hq' i.succ)
        (Fintype.mem_piFinset.mpr fun i => hp' i.succ)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_word_entry (hc : e396_mellin_contract P M)
    {j : ℕ} {q p : Fin j → ℕ} (hq : q ∈ e396_mellin_tuples P j)
    (hp : p ∈ e396_mellin_tuples P j) (x y : U) :
    ‖e396_mellin_word M j q p x y‖ ≤ 1 :=
  e396_mellin_contraction_entry (e396_mellin_word_bound hc hq hp) x y


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_words (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (z : ℕ → ℂ) (j : ℕ) :
    ((∑ p ∈ P, z p • M p)ᴴ * (∑ p ∈ P, z p • M p))^j =
      ∑ q ∈ e396_mellin_tuples P j, ∑ p ∈ e396_mellin_tuples P j,
      (star (∏ i, z (q i)) * ∏ i, z (p i)) • e396_mellin_word M j q p := by
  induction j with
  | zero => simp [e396_mellin_tuples_zero,e396_mellin_word]
  | succ j ih =>
    rw [pow_succ',ih]
    conv_rhs =>
      rw [e396_mellin_cons_sum]
      arg 2; ext q; arg 2; ext u
      rw [e396_mellin_cons_sum]
    simp only [Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,Matrix.sum_mul]
    simp only [Matrix.mul_sum P]
    simp only [Matrix.sum_mul]
    simp only [Matrix.mul_sum]
    apply sum_congr rfl
    intro q _
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro v _
    rw [Fin.prod_univ_succ,Fin.prod_univ_succ,e396_mellin_word]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.tail_cons,Matrix.smul_mul,Matrix.mul_smul,
      smul_smul,star_mul]
    congr 1
    ring

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_prod_char (hP : ∀ p ∈ P, Nat.Prime p)
    {j : ℕ} {p : Fin j → ℕ} (hp : p ∈ e396_mellin_tuples P j) (L : ℝ) (k : ℤ) :
    (∏ i, lowDigitChar ((k : ℝ)*Real.log (p i)/L)) =
      lowDigitChar ((k : ℝ)*Real.log (↑(∏ i, p i) : ℝ)/L) := by
  have hn (i : Fin j) (_ : i ∈ univ) : (p i : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (e396_mellin_tuples_prime hP hp i).ne_zero
  rw [Nat.cast_prod,Real.log_prod hn,Finset.mul_sum,sum_div,e396_mellin_char_sum]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_words_entry (hP : ∀ p ∈ P, Nat.Prime p)
    (M : ℕ → Matrix V U ℂ) (L : ℝ) (k : ℤ) (j : ℕ) (x y : U) :
    let T := e396_mellin_matrix P M L k
    ((Tᴴ * T)^j) x y =
      ∑ q ∈ e396_mellin_tuples P j,
        star (∏ i, lowDigitChar ((k : ℝ) * Real.log (q i) / L)) *
          ∑ p ∈ e396_mellin_tuples P j,
            e396_mellin_wave (fun p : Fin j → ℕ => ∏ i, p i)
              (fun p => e396_mellin_word M j q p x y) L k p := by
  dsimp only [e396_mellin_matrix]
  rw [e396_mellin_words,Matrix.sum_apply]
  apply sum_congr rfl
  intro q _
  rw [Matrix.sum_apply,Finset.mul_sum]
  apply sum_congr rfl
  intro p hp
  rw [e396_mellin_prod_char hP hp,Matrix.smul_apply,smul_eq_mul,e396_mellin_wave]
  ring


                      
end
end

                  
section
open Filter Finset Topology
open scoped ComplexConjugate Matrix

noncomputable section

variable {U V : Type*} [Fintype U] [Fintype V] [DecidableEq U]
  {P : Finset ℕ} {M : ℕ → Matrix V U ℂ} {L : ℝ} {R : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_moment_cost (K R j : ℕ) (L : ℝ) :=
  (2*Real.log (↑((2*R)^j:ℕ):ℝ)+1) *
    (e396_mellin_cost K ((2*R)^j) L * (j.factorial:ℝ))

                                                                 
                                                                   
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_gram_entry (hP : ∀ p ∈ P, Nat.Prime p)
    (hR : ∀ p ∈ P, p ≤ 2*R) (hc : e396_mellin_contract P M)
    (hL : 1 ≤ L) (K j : ℕ) (x y : U) :
    let T := e396_mellin_matrix P M L
    (∑ k ∈ e396_mellin_grid K, ‖(((T k)ᴴ * T k)^j) x y‖^2) ≤
      e396_mellin_moment_cost K R j L * ((P.card:ℝ)^j)^3 := by
  let Q := e396_mellin_tuples P j
  let W (q : Fin j → ℕ) (k : ℤ) := ∑ p ∈ Q, e396_mellin_wave
    (fun p : Fin j → ℕ => ∏ i, p i) (fun p => e396_mellin_word M j q p x y) L k p
  have he (q : Fin j → ℕ) (hq : q ∈ Q) :
      ∑ k ∈ e396_mellin_grid K, ‖W q k‖^2 ≤
        e396_mellin_moment_cost K R j L * Q.card := by
    refine le_trans (e396_mellin_l2_short Q _ (fun p => e396_mellin_word M j q p x y)
      (e396_mellin_product_mem hP hR) (e396_mellin_tuples_fiber hP j)
      (fun p hp => e396_mellin_word_entry hc hq hp x y) hL K) ?_
    unfold e396_mellin_moment_cost
    exact le_of_eq (by ring)
  dsimp only
  trans ∑ k ∈ e396_mellin_grid K, (Q.card:ℝ) * ∑ q ∈ Q, ‖W q k‖^2
  · apply sum_le_sum
    intro k _
    rw [e396_mellin_words_entry hP]
    refine le_trans (e396_mellin_cs _ _) ?_
    simp only [norm_mul,norm_star,norm_prod,lowDigitChar_norm,prod_const_one,one_mul]
    exact le_rfl
  rw [← Finset.mul_sum,sum_comm]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum he) (Nat.cast_nonneg Q.card)).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,show Q.card = P.card^j from e396_mellin_tuples_card _ _,Nat.cast_pow]
  ring


                                                                  
                                                 
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_gram_moment (hP : ∀ p ∈ P, Nat.Prime p)
    (hR : ∀ p ∈ P, p ≤ 2*R) (hc : e396_mellin_contract P M)
    (hL : 1 ≤ L) (K j : ℕ) :
    let T := e396_mellin_matrix P M L
    (∑ k ∈ e396_mellin_grid K, e396_mellin_frob (((T k)ᴴ * T k)^j)) ≤
      (Fintype.card U:ℝ)^2 * e396_mellin_moment_cost K R j L * ((P.card:ℝ)^j)^3 := by
  dsimp only [e396_mellin_frob,e396_mellin_vec]
  rw [sum_comm]
  conv_lhs => arg 2; ext x; rw [sum_comm]
  refine (sum_le_sum (fun x _ => sum_le_sum (fun y _ =>
    e396_mellin_gram_entry hP hR hc hL K j x y))).trans_eq ?_
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,card_univ]
  ring


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_gram_bad (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (L : ℝ) (K j : ℕ) : Finset ℤ :=
  (e396_mellin_grid K).filter (fun k =>
    let T := e396_mellin_matrix P M L k
    (((P.card : ℝ)^2 / 2)^2)^j ≤ e396_mellin_frob ((Tᴴ * T)^j))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_gram_gap (P : Finset ℕ) (M : ℕ → Matrix V U ℂ)
    (L : ℝ) (K j : ℕ) :
    e396_mellin_sparse_symbol P M L (e396_mellin_grid K) (e396_mellin_gram_bad P M L K j) := by
  intro k hk hn v
  by_contra! h
  have he : (P.card : ℝ)^2 / 2 * e396_mellin_vec v <
      e396_mellin_vec (e396_mellin_matrix P M L k *ᵥ v) := by
    rw [e396_mellin_matrix_action]
    linarith only [h]
  exact hn (mem_filter.mpr ⟨hk,e396_mellin_frob_power (by positivity) he j⟩)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_mark_gram {m d C n : ℝ} (hm : 0 < m) (j : ℕ)
    (h : n * ((m^2/2)^2)^j ≤ d^2 * C * (m^j)^3) :
    n ≤ d^2 * (4^j * C) / m^j := by
  have he : ((m^2/2)^2)^j * 4^j = (m^j)^4 := by
    rw [← mul_pow,show (m^2/2)^2*4 = m^4 by ring,← pow_mul,mul_comm 4 j,pow_mul]
  have hu := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (4:ℝ)^j)
  rw [mul_assoc,he] at hu
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (m^j)^3 by positivity)
  linarith only [hu]

                                                                
                                                                     
                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_gram_card (hP : ∀ p ∈ P, Nat.Prime p) (hp : P.Nonempty)
    (hR : ∀ p ∈ P, p ≤ 2*R) (hc : e396_mellin_contract P M)
    (hL : 1 ≤ L) (K j : ℕ) :
    ((e396_mellin_gram_bad P M L K j).card:ℝ) ≤
      (Fintype.card U:ℝ)^2 * (4^j * e396_mellin_moment_cost K R j L) / (P.card:ℝ)^j := by
  apply e396_mellin_mark_gram (by exact_mod_cast card_pos.mpr hp)
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (e396_mellin_gram_moment hP hR hc hL K j)
  let T := e396_mellin_matrix P M L
  let f (k : ℤ) := e396_mellin_frob (((T k)ᴴ * T k)^j)
  refine le_trans (b := ∑ k ∈ e396_mellin_gram_bad P M L K j, f k)
    (sum_le_sum (fun k hk => (mem_filter.mp hk).2)) ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun _ _ _ => sum_nonneg fun _ _ => e396_mellin_vec_nonneg _)


                      
end
end

                
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {U : Type*} [Fintype U]
  {A : U → AddCircle L → ℂ} {K : ℕ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_shift (A : U → AddCircle L → ℂ) (h : ℝ) (i : U) (x : AddCircle L) :=
  A i (x + (h : AddCircle L))

omit [Fintype U] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_shift_L2 (hA : e396_mellin_L2 A) (h : ℝ) :
    e396_mellin_L2 (e396_mellin_shift A h) :=
  fun i => (hA i).comp_measurePreserving
    (measurePreserving_add_right haarAddCircle (h : AddCircle L))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_shift_coeff (hA : e396_mellin_L2 A) (h : ℝ) (k : ℤ) :
    e396_mellin_vec (e396_mellin_coeff (e396_mellin_shift A h - A) k) =
      ‖lowDigitChar ((k : ℝ) * h / L) - 1‖^2 * e396_mellin_vec (e396_mellin_coeff A k) := by
  rw [e396_mellin_vec,e396_mellin_vec,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [e396_mellin_coeff,Pi.sub_apply,e396_mellin_coeff_sub
    (e396_mellin_shift_L2 hA _ _) (hA i),show e396_mellin_shift A h i =
      (fun x => A i (x + (h : AddCircle L))) from rfl,e396_mellin_coeff_translate,
    ← sub_one_mul,norm_mul,mul_pow]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_outer (hA : e396_mellin_L2 A) (hK : 0 < K)
    {k : ℤ} (hk : k ∈ e396_mellin_grid (2*K)) (hn : k ∉ e396_mellin_grid K) :
    e396_mellin_vec (e396_mellin_coeff A k) ≤
      e396_mellin_vec (e396_mellin_coeff (e396_mellin_shift A (L / (4*K)) - A) k) := by
  have hL : 0 < L := Fact.out
  have he : (k : ℝ) * (L / (4*K)) / L = k / (4*(K:ℝ)) := by field_simp
  have hk' : |k| ≤ 2*(K:ℤ) := by rw [abs_le]; simp [e396_mellin_grid] at hk; omega
  have hn' : (K:ℤ) ≤ |k| := by
    simp [e396_mellin_grid] at hn
    rw [le_abs]
    omega
  have hu : |(k:ℝ) / (4*K)| ≤ 1/2 := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 4*K by positivity),div_le_iff₀ (by positivity)]
    have hk'' : |(k:ℝ)| ≤ 2*(K:ℝ) := by exact_mod_cast hk'
    linarith
  have hl : 1 ≤ 4 * |(k:ℝ) / (4*K)| := by
    rw [abs_div,abs_of_pos (show (0:ℝ) < 4*K by positivity),← mul_div_assoc,
      le_div_iff₀ (by positivity)]
    have hn'' : (K:ℝ) ≤ |(k:ℝ)| := by exact_mod_cast hn'
    linarith
  rw [e396_mellin_shift_coeff hA,he]
  exact le_mul_of_one_le_left (e396_mellin_vec_nonneg _)
    (one_le_pow₀ (hl.trans (e396_mellin_chord hu)))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_dyadic (hA : e396_mellin_L2 A) (hK : 0 < K) :
    e396_mellin_energy (A - e396_mellin_truncate (e396_mellin_grid K) A) ≤
      e396_mellin_energy (A - e396_mellin_truncate (e396_mellin_grid (2*K)) A) +
        e396_mellin_energy (e396_mellin_shift A (L / (4*K)) - A) := by
  let D := e396_mellin_shift A (L / (4*K)) - A
  have hd : e396_mellin_L2 D := (e396_mellin_shift_L2 hA _).sub hA
  simpa only [one_mul,sum_singleton] using
    (e396_mellin_sparse_diff (K := e396_mellin_grid (2*K)) (S := e396_mellin_grid K)
      zero_le_one hA {()} (fun _ => D) (fun _ _ => hd)
      (fun k hk hn => by simpa only [one_mul,sum_singleton] using
        (e396_mellin_outer hA hK hk hn)))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_grid_top :
    Tendsto e396_mellin_grid atTop atTop := by
  apply tendsto_atTop.2
  intro s
  suffices hh : ∀ᶠ n in atTop, ∀ k ∈ s, k ∈ e396_mellin_grid n from
    hh.mono (fun _ h _ hk => h _ hk)
  filter_upwards [eventually_ge_atTop (s.sup Int.natAbs)] with n hn k hk
  have : k.natAbs ≤ n := (Finset.le_sup (f := Int.natAbs) hk).trans hn
  rw [e396_mellin_grid,mem_Icc]
  omega

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_grid_tail (hA : e396_mellin_L2 A) :
    Tendsto (fun n => e396_mellin_energy (A - e396_mellin_truncate (e396_mellin_grid n) A))
      atTop (𝓝 0) := by
  have hs : Tendsto (fun s : Finset ℤ => ∑ k ∈ s, e396_mellin_vec (e396_mellin_coeff A k))
      atTop (𝓝 (e396_mellin_energy A)) := e396_mellin_parseval_vec hA
  have ht := tendsto_const_nhds (x := e396_mellin_energy A) |>.sub
    (hs.comp e396_mellin_grid_top)
  rw [sub_self] at ht
  exact ht.congr (fun n => (sub_eq_of_eq_add (e396_mellin_energy_split _ hA).symm))


                                                                      
                                                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_tail (hA : e396_mellin_L2 A) (hK : 0 < K)
    {D : ℝ} (hD : 0 ≤ D)
    (ht : ∀ N ≥ K, e396_mellin_energy (e396_mellin_shift A (L / (4*N)) - A)
      ≤ D / N) :
    e396_mellin_energy (A - e396_mellin_truncate (e396_mellin_grid K) A) ≤ 2 * D / K := by
  let F (N : ℕ) := e396_mellin_energy (A - e396_mellin_truncate (e396_mellin_grid N) A)
  have he (N : ℕ) (hN : K ≤ N) : F N - 2*D/N ≤ F (2*N) - 2*D/(↑(2*N : ℕ) : ℝ) := by
    have hu : F N ≤ F (2*N) + D/N :=
      (e396_mellin_dyadic hA (hK.trans_le hN)).trans (add_le_add_right (ht N hN) _)
    rw [Nat.cast_mul,Nat.cast_ofNat,show 2*D/(2*(N:ℝ)) = D/N by
      exact mul_div_mul_left _ _ (by norm_num : (2:ℝ) ≠ 0),mul_div_assoc]
    linarith
  let t (j : ℕ) := 2^j * K
  have htge (j : ℕ) : K ≤ t j := Nat.le_mul_of_pos_left K (by positivity)
  have hm (j : ℕ) : F K - 2*D/K ≤ F (t j) - 2*D/(t j) := by
    induction j with
    | zero => simp [t]
    | succ j ih =>
      rw [show t (j+1) = 2 * t j by simp [t,pow_succ',mul_assoc]]
      exact ih.trans (he _ (htge j))
  have htop : Tendsto t atTop atTop := by
    refine tendsto_atTop_mono (f := fun j : ℕ => (2:ℕ)^j) ?_
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2))
    exact fun j => Nat.le_mul_of_pos_right _ hK
  apply sub_nonpos.mp
  exact ge_of_tendsto ((e396_mellin_grid_tail hA).comp htop)
    (Eventually.of_forall fun j => (hm j).trans (sub_le_self _ (by positivity)))


                      
end
end

                    
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {U V : Type*} [Fintype U] [Fintype V]
  {P : Finset ℕ} {M : ℕ → Matrix V U ℂ} {L : ℝ} [Fact (0 < L)] {R K : ℕ}

                                                                         
                                                                    
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_complete (hP : ∀ p ∈ P, Nat.Prime p) (hp : P.Nonempty)
    (hR : ∀ p ∈ P, p ≤ 2*R) (hc : e396_mellin_contract P M)
    (hL : 1 ≤ L) (hK : 0 < K) (j : ℕ) :
    ∃ S ⊆ e396_mellin_grid K,
      (S.card:ℝ) ≤ (Fintype.card U:ℝ)^2 * (4^j * e396_mellin_moment_cost K R j L) /
        (P.card:ℝ)^j ∧
      ∀ A : U → AddCircle L → ℂ, e396_mellin_L2 A →
      ∀ D : ℝ, 0 ≤ D →
      (∀ N ≥ K, e396_mellin_energy (e396_mellin_shift A (L / (4*N)) - A) ≤ D / N) →
      (∑ k ∈ S, e396_mellin_vec (e396_mellin_coeff A k)) ≤ e396_mellin_energy A ∧
      e396_mellin_energy (A - e396_mellin_truncate S A) ≤ 2 * D / K +
        2 * (e396_mellin_energy A -
          e396_mellin_energy (e396_mellin_combined P M A) / (P.card:ℝ)^2) := by
  classical
  refine ⟨e396_mellin_gram_bad P M L K j, filter_subset _ _,
    e396_mellin_gram_card hP hp hR hc hL K j, ?_⟩
  intro A hA D hD ht
  refine ⟨e396_mellin_energy_upper _ hA,?_⟩
  have hm : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  have hu := e396_mellin_matrix_sparse hA hc (e396_mellin_gram_gap P M L K j)
  have he := mul_le_mul_of_nonneg_left (e396_mellin_tail hA hK hD ht) (sq_nonneg (P.card:ℝ))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  rw [mul_add,mul_left_comm ((P.card:ℝ)^2) 2,mul_sub,mul_div_cancel₀ _ (by positivity)]
  exact hu.trans (add_le_add_left he _)

                                                                     
                                          
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_complete_pairs (hP : ∀ p ∈ P, Nat.Prime p) (hp : P.Nonempty)
    (hR : ∀ p ∈ P, p ≤ 2*R)
    (hi : ∀ p ∈ P, ∀ v, e396_mellin_vec ((M p).mulVec v) = e396_mellin_vec v)
    (hL : 1 ≤ L) (hK : 0 < K) (j : ℕ) :
    ∃ S ⊆ e396_mellin_grid K,
      (S.card:ℝ) ≤ (Fintype.card U:ℝ)^2 * (4^j * e396_mellin_moment_cost K R j L) /
        (P.card:ℝ)^j ∧
      ∀ A : U → AddCircle L → ℂ, e396_mellin_L2 A →
      ∀ D : ℝ, 0 ≤ D →
      (∀ N ≥ K, e396_mellin_energy (e396_mellin_shift A (L / (4*N)) - A) ≤ D / N) →
      (∑ k ∈ S, e396_mellin_vec (e396_mellin_coeff A k)) ≤ e396_mellin_energy A ∧
      e396_mellin_energy (A - e396_mellin_truncate S A) ≤ 2 * D / K +
        e396_mellin_error P M A / (P.card:ℝ)^2 := by
  classical
  have hc : e396_mellin_contract P M := fun p hp v => (hi p hp v).le
  refine ⟨e396_mellin_gram_bad P M L K j, filter_subset _ _,
    e396_mellin_gram_card hP hp hR hc hL K j, ?_⟩
  intro A hA D hD ht
  refine ⟨e396_mellin_energy_upper _ hA,?_⟩
  have hm : 0 < (P.card:ℝ) := by exact_mod_cast card_pos.mpr hp
  have hu := e396_mellin_matrix_pairs hA ((e396_mellin_gram_gap P M L K j).pair_gap hi)
  have he := mul_le_mul_of_nonneg_left (e396_mellin_tail hA hK hD ht) (sq_nonneg (P.card:ℝ))
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hm)
  rw [mul_add,mul_div_cancel₀ _ (by positivity)]
  exact hu.trans (add_le_add_left he _)


                      
end
end

                  
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {X K : ℕ} {a δ L : ℝ} {S : Finset ℤ}

                                                                      
                                                                         
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_MellinSmall.periodic {ι : Type} (I : Finset ι) (D : ι → ℕ)
    (t : ι → ℝ) (c : ι → ℕ → ℂ) (b : ι → ℝ)
    (hI : ∀ i ∈ I, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ ∧ |t i| ≤ (X:ℝ)^a)
    (hc : ∀ i ∈ I, ∀ r < D i, ‖c i r‖ ≤ b i)
    (hb : ∑ i ∈ I, b i ≤ (X:ℝ)^δ) :
    e396_MellinSmall X a δ
      (fun n => ∑ i ∈ I, c i (n % D i) * lowDigitChar (t i * Real.log n)) := by
  refine ⟨Σ _ : ι, ℕ,I.sigma (fun i => range (D i)),
    (fun p => D p.1),(fun p => p.2),(fun p => t p.1),(fun p => c p.1 p.2),?_,?_,?_⟩
  · intro p hp
    obtain ⟨hi,hr⟩ := mem_sigma.mp hp
    exact ⟨(hI _ hi).1,mem_range.mp hr,(hI _ hi).2⟩
  · rw [sum_sigma]
    refine le_trans (sum_le_sum (fun i hi => ?_)) hb
    dsimp only
    trans ∑ r ∈ range (D i), b i * (D i:ℝ)⁻¹
    · exact sum_le_sum fun r hr => mul_le_mul_of_nonneg_right
        (hc i hi r (mem_range.mp hr)) (by positivity)
    have hd : (D i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hI i hi).1.ne'
    rw [sum_const,card_range,nsmul_eq_mul,mul_left_comm,mul_inv_cancel₀ hd,mul_one]
  intro n _
  rw [sum_sigma]
  apply sum_congr rfl
  intro i hi
  dsimp only
  have hn := Nat.mod_lt n (hI i hi).1
  rw [sum_eq_single (n % D i)]
  · rw [ite_eq_left (show n ≡ n % D i [MOD D i] by rw [Nat.ModEq,Nat.mod_mod])]
  · intro r hr hr'
    have hnr : ¬ n ≡ r [MOD D i] := by
      rw [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hr)]
      exact Ne.symm hr'
    rw [ite_eq_right hnr,mul_zero]
  · exact fun h => (h (mem_range.mpr hn)).elim

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_freq_bound (hL : 1 ≤ L) (hK : 2*(K:ℝ) ≤ (X:ℝ)^a)
    (hS : S ⊆ e396_mellin_grid K) {p q : ℤ} (hp : p ∈ S) (hq : q ∈ S) :
    |((q:ℝ)-p)/L| ≤ (X:ℝ)^a := by
  have hl : 0 < L := one_pos.trans_le hL
  rw [abs_div,abs_of_pos hl]
  refine (div_le_self (abs_nonneg _) hL).trans (le_trans ?_ hK)
  have he (k : ℤ) (hk : k ∈ S) : |(k:ℝ)| ≤ K := by
    have hu := mem_Icc.mp (hS hk)
    exact_mod_cast abs_le.mpr hu
  exact (abs_sub _ _).trans ((add_le_add (he q hq) (he p hp)).trans_eq (two_mul _).symm)


                                                                     
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_pair_phase (z w c : ℂ) (p q : ℤ) (L h x : ℝ) :
    c * (conj (z * lowDigitChar ((p:ℝ) * (x+h) / L)) *
        (w * lowDigitChar ((q:ℝ) * (x+h) / L))) =
      (c * conj z * w * lowDigitChar (((q:ℝ)-p)/L*h)) *
        lowDigitChar (((q:ℝ)-p)/L*x) := by
  rw [map_mul,lowDigitChar_conj]
  have he : lowDigitChar (-((p:ℝ)*(x+h)/L)) * lowDigitChar ((q:ℝ)*(x+h)/L) =
      lowDigitChar (((q:ℝ)-p)/L*h) * lowDigitChar (((q:ℝ)-p)/L*x) := by
    rw [← lowDigitChar_add,← lowDigitChar_add]
    congr 1
    ring
  linear_combination (c * conj z * w) * he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_pair_sum (S : Finset ℤ) (z : ℤ → ℂ) (c : ℂ) (L h x : ℝ) :
    let Z := ∑ p ∈ S, z p * lowDigitChar ((p:ℝ)*(x+h)/L)
    c * (conj Z * Z) =
      ∑ p ∈ S, ∑ q ∈ S,
        (c * conj (z p) * z q * lowDigitChar (((q:ℝ)-p)/L*h)) *
          lowDigitChar (((q:ℝ)-p)/L*x) := by
  dsimp only
  rw [map_sum,sum_mul_sum]
  simp only [Finset.mul_sum,e396_mellin_pair_phase]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_pair_cost (S : Finset ℤ) (z : ℤ → ℂ) :
    (∑ p ∈ S, ∑ q ∈ S, ‖z p‖ * ‖z q‖) ≤ S.card * ∑ p ∈ S, ‖z p‖^2 := by
  have he := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun p => ‖z p‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at he
  rw [sq,sum_mul_sum] at he
  exact he

variable {U : Type} [Fintype U]

                                                                            
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_diagonal (D : U → ℕ) (W : U → ℕ → ℂ)
    (F : U → AddCircle L → ℂ) (h : ℝ) (n : ℕ) : ℂ :=
  ∑ i, W i (n % D i) * (conj (F i ((Real.log n + h : ℝ) : AddCircle L)) *
    F i ((Real.log n + h : ℝ) : AddCircle L))

variable [Fact (0 < L)] {F : U → AddCircle L → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_diagonal_expand (S : Finset ℤ) (D : U → ℕ) (W : U → ℕ → ℂ)
    (F : U → AddCircle L → ℂ) (h : ℝ) (n : ℕ) :
    e396_mellin_diagonal D W (e396_mellin_truncate S F) h n =
      ∑ i, ∑ p ∈ S, ∑ q ∈ S,
        (W i (n % D i) * conj (e396_mellin_coeff F p i) * e396_mellin_coeff F q i *
          lowDigitChar (((q:ℝ)-p)/L*h)) * lowDigitChar (((q:ℝ)-p)/L*Real.log n) := by
  unfold e396_mellin_diagonal e396_mellin_truncate
  apply sum_congr rfl
  intro i _
  rw [e396_mellin_project_apply]
  exact e396_mellin_pair_sum S (fourierCoeff (F i)) _ _ _ _


                                                                 
                                                                      
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_diagonal_small (hF : e396_mellin_L2 F) (hL : 1 ≤ L)
    (hK : 2*(K:ℝ) ≤ (X:ℝ)^a) (hS : S ⊆ e396_mellin_grid K)
    (hE : S.card * e396_mellin_energy F ≤ (X:ℝ)^δ)
    (D : U → ℕ) (hD : ∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ)
    (W : U → ℕ → ℂ) (hW : ∀ i, ∀ r < D i, ‖W i r‖ ≤ 1) (h : ℝ) :
    e396_MellinSmall X a δ (e396_mellin_diagonal D W (e396_mellin_truncate S F) h) := by
  let I := (univ : Finset U) ×ˢ (S ×ˢ S)
  let d (v : U × ℤ × ℤ) := D v.1
  let t (v : U × ℤ × ℤ) := ((v.2.2:ℝ) - v.2.1) / L
  let c (v : U × ℤ × ℤ) (r : ℕ) :=
    W v.1 r * conj (e396_mellin_coeff F v.2.1 v.1) * e396_mellin_coeff F v.2.2 v.1 *
      lowDigitChar (t v * h)
  let b (v : U × ℤ × ℤ) :=
    ‖e396_mellin_coeff F v.2.1 v.1‖ * ‖e396_mellin_coeff F v.2.2 v.1‖
  have he : e396_mellin_diagonal D W (e396_mellin_truncate S F) h =
      fun n => ∑ v ∈ I, c v (n % d v) * lowDigitChar (t v * Real.log n) := by
    funext n
    rw [e396_mellin_diagonal_expand]
    simp only [I,c,t,d,sum_product]
  rw [he]
  refine e396_MellinSmall.periodic I d t c b ?_ ?_ ?_
  · intro v hv
    have hu := mem_product.mp (mem_product.mp hv).2
    exact ⟨(hD _).1,(hD _).2,e396_mellin_freq_bound hL hK hS hu.1 hu.2⟩
  · intro v _ r hr
    simp only [c,b,norm_mul,Complex.norm_conj,lowDigitChar_norm,mul_one]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (hW _ _ hr)) (norm_nonneg _)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (e396_mellin_energy_upper S hF)
      (Nat.cast_nonneg S.card)).trans hE)
    simp only [I,b,sum_product,e396_mellin_vec]
    conv_rhs => rhs; rw [sum_comm]
    rw [mul_sum]
    exact sum_le_sum fun i _ => e396_mellin_pair_cost S (fun k => e396_mellin_coeff F k i)


                      
end
end

                    
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {U : Type} [Fintype U] {L : ℝ} {η : ℝ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_square_transfer (x y : ℂ) (hη : 0 < η) :
    ‖conj x * x - conj y * y‖ ≤ η * ‖x‖^2 + (η⁻¹ + 1) * ‖x-y‖^2 := by
  have he : conj x * x - conj y * y = conj x * (x-y) + conj (x-y) * y := by
    rw [map_sub]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj]
  have hxy : ‖y‖ ≤ ‖x‖ + ‖x-y‖ := by
    calc
      _ = ‖x-(x-y)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := norm_sub_le _ _
  have hu : 2 * ‖x‖ * ‖x-y‖ ≤ η * ‖x‖^2 + η⁻¹ * ‖x-y‖^2 := by
    apply le_of_mul_le_mul_left _ hη
    rw [mul_add,mul_inv_cancel_left₀ hη.ne']
    linarith only [sq_nonneg (η * ‖x‖ - ‖x-y‖)]
  linarith only [hu,mul_le_mul_of_nonneg_left hxy (norm_nonneg (x-y))]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_local_energy (F : U → AddCircle L → ℂ) (h : ℝ) (n : ℕ) :=
  ∑ i, ‖F i ((Real.log n + h : ℝ) : AddCircle L)‖^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_diagonal_diff (D : U → ℕ) (hD : ∀ i, 0 < D i)
    (W : U → ℕ → ℂ) (hW : ∀ i, ∀ r < D i, ‖W i r‖ ≤ 1) (hη : 0 < η)
    (F G : U → AddCircle L → ℂ) (h : ℝ) (n : ℕ) :
    ‖e396_mellin_diagonal D W F h n - e396_mellin_diagonal D W G h n‖ ≤
      η * e396_mellin_local_energy F h n +
        (η⁻¹ + 1) * e396_mellin_local_energy (F-G) h n := by
  rw [e396_mellin_diagonal,e396_mellin_diagonal,← sum_sub_distrib,
    e396_mellin_local_energy,e396_mellin_local_energy,mul_sum,mul_sum,← sum_add_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub,norm_mul,Pi.sub_apply,Pi.sub_apply]
  exact (mul_le_of_le_one_left (norm_nonneg _) (hW _ _ (Nat.mod_lt n (hD i)))).trans
    (e396_mellin_square_transfer _ _ hη)


                      
end
end

                 
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {X B : ℕ} {L T : ℝ}

                                                                        
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_harmonic {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
    (∑ k ∈ Icc m n, (k:ℝ)⁻¹) ≤ (m:ℝ)⁻¹ + (Real.log n - Real.log m) := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ n h ih =>
    rw [sum_Icc_succ_top (show m ≤ n+1 by omega)]
    have hn : (0:ℝ) < n := by exact_mod_cast hm.trans_le h
    have hu := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/(n+1) by positivity)
    rw [Real.log_div hn.ne' (by positivity),show (n:ℝ)/(n+1) - 1 = -(n+1:ℝ)⁻¹ by
      field_simp; ring] at hu
    push_cast
    linarith only [hu,ih]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_window_cover (hX : 0 < X) (hT : (X:ℝ)⁻¹ ≤ T) (x : ℝ) :
    (∑ n ∈ (Ico X B).filter (fun n : ℕ => x ∈ Set.Ioc (Real.log n) (Real.log n+T)),
      lowDigitWeightAB X B n) ≤ 2*T/lowDigitHarm X B := by
  let I := (Ico X B).filter (fun n : ℕ => x ∈ Set.Ioc (Real.log n) (Real.log n+T))
  unfold lowDigitWeightAB
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (lowDigitHarm_nonneg _ _)
  change ∑ n ∈ I, (n:ℝ)⁻¹ ≤ _
  rcases I.eq_empty_or_nonempty with h|h
  · rw [h,sum_empty]
    have := (by positivity : 0 ≤ (X:ℝ)⁻¹).trans hT
    positivity
  let m := I.min' h
  let n := I.max' h
  have hm := mem_filter.mp (I.min'_mem h)
  have hn := mem_filter.mp (I.max'_mem h)
  have hXm : X ≤ m := (mem_Ico.mp hm.1).1
  have hmn : m ≤ n := I.min'_le _ (I.max'_mem h)
  have hi : I ⊆ Icc m n := fun i hi => mem_Icc.mpr ⟨I.min'_le _ hi,I.le_max' _ hi⟩
  have him : (m:ℝ)⁻¹ ≤ T := by
    refine le_trans ?_ hT
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast hX) (by exact_mod_cast hXm)
  have hum : x ≤ Real.log m + T := hm.2.2
  have hun : Real.log n < x := hn.2.1
  exact (sum_le_sum_of_subset_of_nonneg hi (fun _ _ _ => by positivity)).trans
    ((e396_mellin_harmonic (hX.trans_le hXm) hmn).trans (by linarith only [him,hum,hun]))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_translate_integral (g : ℝ → ℝ) (u : ℝ) (hT : 0 ≤ T) :
    (∫ h in Set.Ioc 0 T, g (u+h)) = ∫ t in Set.Ioc u (u+T), g t := by
  rw [← intervalIntegral.integral_of_le hT,intervalIntegral.integral_comp_add_left g u,
    (add_zero),intervalIntegral.integral_of_le (le_add_of_nonneg_right hT)]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_cover_integral (hX : 0 < X) (hT : (X:ℝ)⁻¹ ≤ T)
    (hL : Real.log B + T ≤ Real.log X + L)
    (f : ℝ → ℝ) (hf : ∀ t, 0 ≤ f t)
    (hi : IntegrableOn f (Set.Ioc (Real.log X) (Real.log X + L))) :
    (∑ n ∈ Ico X B, lowDigitWeightAB X B n *
      ∫ h in Set.Ioc 0 T, f (Real.log n + h)) ≤
      (2*T/lowDigitHarm X B) * ∫ t in Set.Ioc (Real.log X) (Real.log X + L), f t := by
  let C := Set.Ioc (Real.log X) (Real.log X + L)
  let W (n : ℕ) := Set.Ioc (Real.log n) (Real.log n + T)
  let g (n : ℕ) (x : ℝ) := lowDigitWeightAB X B n * (W n).indicator f x
  have hc : MeasurableSet C := measurableSet_Ioc
  have hw (n : ℕ) : MeasurableSet (W n) := measurableSet_Ioc
  have hg (n : ℕ) (_ : n ∈ Ico X B) : IntegrableOn (g n) C :=
    (hi.indicator (hw n)).const_mul _
  have hs : ∀ n ∈ Ico X B, W n ⊆ C := by
    intro n hn
    obtain ⟨hl,hu⟩ := mem_Ico.mp hn
    have hn' := hX.trans_le hl
    have hl' : Real.log X ≤ Real.log n := Real.log_le_log (by positivity) (by exact_mod_cast hl)
    have hu' : Real.log n ≤ Real.log B :=
      Real.log_le_log (by positivity) (by exact_mod_cast hu.le)
    exact Set.Ioc_subset_Ioc hl' ((add_le_add_left hu' _).trans hL)
  have he (n : ℕ) (hn : n ∈ Ico X B) :
      lowDigitWeightAB X B n * (∫ h in Set.Ioc 0 T, f (Real.log n + h)) =
        ∫ x in C, g n x := by
    rw [e396_mellin_translate_integral _ _ ((by positivity : 0 ≤ (X:ℝ)⁻¹).trans hT)]
    unfold g
    rw [integral_const_mul, setIntegral_indicator (hw n), Set.inter_eq_self_of_subset_right (hs n hn)]
  rw [sum_congr rfl he,← integral_finsetSum _ hg,← integral_const_mul]
  refine setIntegral_mono_on (integrable_finsetSum _ hg) (hi.const_mul _) hc ?_
  intro x _
  have hp := mul_le_mul_of_nonneg_right (e396_mellin_window_cover (B := B) hX hT x) (hf x)
  rw [sum_filter,sum_mul] at hp
  refine le_trans (sum_le_sum ?_) hp
  intro n _
  unfold g
  by_cases hx : x ∈ W n
  · rw [Set.indicator_of_mem hx,ite_eq_left hx]
  · rw [Set.indicator_of_notMem hx,ite_eq_right hx,mul_zero,zero_mul]


variable [Fact (0 < L)] {U : Type} [Fintype U] {F : U → AddCircle L → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_density (F : U → AddCircle L → ℂ) (x : AddCircle L) : ℝ :=
  ∑ i, ‖F i x‖^2

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_integrable (hF : e396_mellin_L2 F) :
    Integrable (e396_mellin_density F) volume :=
  integrable_finsetSum _ (f := fun i x => ‖F i x‖^2)
    (fun i _ => (memLp_haarAddCircle_iff.mp (hF i)).norm.integrable_sq)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_shift_integrable (hF : e396_mellin_L2 F) (hT : T ≤ L)
    (n : ℕ) : IntegrableOn (fun h => e396_mellin_local_energy F h n) (Set.Ioc 0 T) := by
  let u := Real.log n
  let f (x : ℝ) := e396_mellin_density F (x : AddCircle L)
  have hc : IntegrableOn f (Set.Ioc u (u+L)) :=
    (AddCircle.measurePreserving_mk L u).integrable_comp_of_integrable (e396_mellin_integrable hF)
  have hu : 0 ≤ L := (Fact.out : 0 < L).le
  have hh := ((intervalIntegrable_iff_integrableOn_Ioc_of_le
    (le_add_of_nonneg_right hu)).mpr hc).comp_add_left u
  rw [sub_self,add_sub_cancel_left,intervalIntegrable_iff_integrableOn_Ioc_of_le hu] at hh
  exact hh.mono_set (Set.Ioc_subset_Ioc le_rfl hT)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_energy_integral (hF : e396_mellin_L2 F) (u : ℝ) :
    (∫ t in Set.Ioc u (u + L), e396_mellin_density F (t : AddCircle L)) =
      L * e396_mellin_energy F := by
  rw [AddCircle.integral_preimage L u (e396_mellin_density F),volume_eq_smul_haarAddCircle,
    integral_smul_measure, ENNReal.toReal_ofReal (Fact.out : 0 < L).le,smul_eq_mul]
  unfold e396_mellin_density
  rw [integral_finsetSum _ (fun i _ => (hF i).norm.integrable_sq)]
  rfl

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_energy_cover (hX : 0 < X) (hT : (X:ℝ)⁻¹ ≤ T) (hu : T ≤ L)
    (hL : Real.log B + T ≤ Real.log X + L) (hF : e396_mellin_L2 F) :
    (∫ h in Set.Ioc 0 T, lowDigitRAvg X B (e396_mellin_local_energy F h)) ≤
      T * (2*L/lowDigitHarm X B) * e396_mellin_energy F := by
  have hi := (AddCircle.measurePreserving_mk L (Real.log X)).integrable_comp_of_integrable
    (e396_mellin_integrable hF)
  have he := e396_mellin_cover_integral hX hT hL
    (fun t => e396_mellin_density F (t : AddCircle L))
    (fun _ => sum_nonneg (fun _ _ => sq_nonneg _)) hi
  rw [e396_mellin_energy_integral hF] at he
  unfold lowDigitRAvg
  rw [integral_finsetSum _ (fun n _ => (e396_mellin_shift_integrable hF hu n).const_mul _)]
  simp_rw [integral_const_mul]
  exact he.trans_eq (by ring)


                      
end
end

                  
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {X B K : ℕ} {a δ ε η L T : ℝ} {S : Finset ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_select {g : ℝ → ℝ} {b : ℝ} (hT : 0 < T)
    (hg : IntegrableOn g (Set.Ioc 0 T))
    (hi : (∫ h in Set.Ioc 0 T, g h) ≤ T * b) :
    ∃ h ∈ Set.Ioc 0 T, g h ≤ b := by
  have hp : volume (Set.Ioc 0 T) ≠ 0 := by
    rw [Real.volume_Ioc,sub_zero]
    exact (ENNReal.ofReal_pos.mpr hT).ne'
  obtain ⟨h,hh,hl⟩ := exists_le_setAverage hp (by simp [Real.volume_Ioc]) hg
  rw [setAverage_eq, Real.volume_real_Ioc_of_le hT.le,sub_zero,smul_eq_mul] at hl
  exact ⟨h,hh,hl.trans ((inv_mul_le_iff₀ hT).mpr hi)⟩

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_avg_scale (X B : ℕ) (c : ℝ) (g : ℕ → ℝ) :
    lowDigitRAvg X B (fun n => c * g n) = c * lowDigitRAvg X B g := by
  unfold lowDigitRAvg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

variable {U : Type} [Fintype U] [Fact (0 < L)] {F G : U → AddCircle L → ℂ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_local_integrable (hF : e396_mellin_L2 F) (hu : T ≤ L) :
    IntegrableOn (fun h => lowDigitRAvg X B (e396_mellin_local_energy F h)) (Set.Ioc 0 T) :=
  integrable_finsetSum _ (f := fun n h =>
    lowDigitWeightAB X B n * e396_mellin_local_energy F h n)
    (fun n _ => (e396_mellin_shift_integrable hF hu n).const_mul _)

omit [Fact (0 < L)] in
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_diagonal_avg (D : U → ℕ) (hD : ∀ i, 0 < D i)
    (W : U → ℕ → ℂ) (hW : ∀ i, ∀ r < D i, ‖W i r‖ ≤ 1) (hη : 0 < η)
    (F G : U → AddCircle L → ℂ) (h : ℝ) (φ : ℕ → ℂ) :
    lowDigitRAvg X B (fun n => ‖φ n - e396_mellin_diagonal D W G h n‖) ≤
      lowDigitRAvg X B (fun n => ‖φ n - e396_mellin_diagonal D W F h n‖) +
        (η * lowDigitRAvg X B (e396_mellin_local_energy F h) +
          (η⁻¹ + 1) * lowDigitRAvg X B (e396_mellin_local_energy (F-G) h)) := by
  rw [← e396_mellin_avg_scale, ← e396_mellin_avg_scale, ← lowDigitRAvg_add,← lowDigitRAvg_add]
  apply lowDigitRAvg_mono
  intro n _
  let u := e396_mellin_diagonal D W F h n
  let v := e396_mellin_diagonal D W G h n
  change ‖φ n - v‖ ≤ ‖φ n - u‖ + _
  rw [show φ n - v = φ n - u + (u - v) by ring]
  exact (norm_add_le _ _).trans (add_le_add le_rfl (e396_mellin_diagonal_diff D hD W hW hη F G h n))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_select_shift (hX : 0 < X) (hT : (X:ℝ)⁻¹ ≤ T) (hu : T ≤ L)
    (hL : Real.log B + T ≤ Real.log X + L) (hF : e396_mellin_L2 F) (hG : e396_mellin_L2 G)
    (hη : 0 < η) {e : ℝ → ℝ} (he : IntegrableOn e (Set.Ioc 0 T))
    (hi : (∫ h in Set.Ioc 0 T, e h) ≤ T * ε) :
    ∃ h ∈ Set.Ioc 0 T, e h +
        (η * lowDigitRAvg X B (e396_mellin_local_energy F h) +
          (η⁻¹ + 1) * lowDigitRAvg X B (e396_mellin_local_energy G h)) ≤
      ε + (2*L/lowDigitHarm X B) *
        (η * e396_mellin_energy F + (η⁻¹ + 1) * e396_mellin_energy G) := by
  have hf := (e396_mellin_local_integrable (X := X) (B := B) hF hu).const_mul η
  have hg := (e396_mellin_local_integrable (X := X) (B := B) hG hu).const_mul (η⁻¹+1)
  apply e396_mellin_select ((by positivity : 0 < (X:ℝ)⁻¹).trans_le hT) (he.add (hf.add hg))
  rw [integral_add' he (hf.add hg),integral_add' hf hg,integral_const_mul,integral_const_mul]
  have h1 := mul_le_mul_of_nonneg_left (e396_mellin_energy_cover hX hT hu hL hF) hη.le
  have h2 := mul_le_mul_of_nonneg_left (e396_mellin_energy_cover hX hT hu hL hG)
    (by positivity : 0 ≤ η⁻¹+1)
  exact (add_le_add hi (add_le_add h1 h2)).trans_eq (by ring)

                                                                                  
                                                                            
                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_return (hX : 0 < X) (hT : (X:ℝ)⁻¹ ≤ T) (hu : T ≤ L)
    (hL : Real.log (e396_B X) + T ≤ Real.log X + L)
    (hF : e396_mellin_L2 F) (hl : 1 ≤ L)
    (hK : 2*(K:ℝ) ≤ (X:ℝ)^a) (hS : S ⊆ e396_mellin_grid K)
    (hE : S.card * e396_mellin_energy F ≤ (X:ℝ)^δ)
    (D : U → ℕ) (hD : ∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ)
    (W : ℝ → U → ℕ → ℂ) (hW : ∀ h ∈ Set.Ioc 0 T, ∀ i, ∀ r < D i, ‖W h i r‖ ≤ 1)
    (hη : 0 < η) {e : ℝ → ℝ} (he : IntegrableOn e (Set.Ioc 0 T))
    (hi : (∫ h in Set.Ioc 0 T, e h) ≤ T * ε)
    (φ : ℕ → ℂ) (herr : ∀ h ∈ Set.Ioc 0 T, lowDigitRAvg X (e396_B X)
      (fun n => ‖φ n - e396_mellin_diagonal D (W h) F h n‖) ≤ e h) :
    ∃ Z, e396_MellinSmall X a δ Z ∧ lowDigitRAvg X (e396_B X) (fun n => ‖φ n-Z n‖) ≤
      ε + (2*L/lowDigitHarm X (e396_B X)) * (η * e396_mellin_energy F +
        (η⁻¹ + 1) * e396_mellin_energy (F - e396_mellin_truncate S F)) := by
  obtain ⟨h,hh,hc⟩ := e396_mellin_select_shift hX hT hu hL hF
    (hF.sub (e396_mellin_truncate_L2 S F)) hη he hi
  refine ⟨_,e396_mellin_diagonal_small hF hl hK hS hE D hD (W h) (hW h hh) h,?_⟩
  exact (e396_mellin_diagonal_avg D (fun i => (hD i).1) (W h) (hW h hh) hη F _ h φ).trans
    ((add_le_add (herr h hh) le_rfl).trans hc)


                      
end
end

                
section
open MeasureTheory AddCircle Filter Finset Topology
open scoped ENNReal ComplexConjugate Matrix

noncomputable section

variable {X B K : ℕ} {a δ ε η L T : ℝ} {S : Finset ℤ}

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_mean (T : ℝ) (f : ℝ → ℂ) := (T:ℂ)⁻¹ * ∫ h in Set.Ioc 0 T, f h

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_mean_norm {b : ℝ} (hT : 0 < T) (f : ℝ → ℂ)
    (hf : ∀ h ∈ Set.Ioc 0 T, ‖f h‖ ≤ b) : ‖e396_mellin_mean T f‖ ≤ b := by
  have he := norm_integral_le_of_norm_le
    (μ := volume.restrict (Set.Ioc 0 T)) (f := f) (integrable_const b)
    ((ae_restrict_mem measurableSet_Ioc).mono hf)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hT.le,sub_zero,smul_eq_mul] at he
  rw [e396_mellin_mean,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT]
  exact (inv_mul_le_iff₀ hT).mpr he

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_MellinSmall.periodic_mean {ι : Type} (I : Finset ι) (D : ι → ℕ)
    (t : ι → ℝ) (c : ι → ℕ → ℝ → ℂ) (b : ι → ℝ) (hT : 0 < T)
    (hI : ∀ i ∈ I, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ ∧ |t i| ≤ (X:ℝ)^a)
    (hm : ∀ i ∈ I, ∀ r < D i, IntegrableOn (c i r) (Set.Ioc 0 T))
    (hc : ∀ i ∈ I, ∀ r < D i, ∀ h ∈ Set.Ioc 0 T, ‖c i r h‖ ≤ b i)
    (hb : ∑ i ∈ I, b i ≤ (X:ℝ)^δ) :
    e396_MellinSmall X a δ (fun n => e396_mellin_mean T (fun h =>
      ∑ i ∈ I, c i (n % D i) h * lowDigitChar (t i * Real.log n))) := by
  have he (n : ℕ) :
      e396_mellin_mean T (fun h => ∑ i ∈ I, c i (n % D i) h * lowDigitChar (t i * Real.log n)) =
      ∑ i ∈ I, e396_mellin_mean T (c i (n % D i)) * lowDigitChar (t i * Real.log n) := by
    unfold e396_mellin_mean
    rw [integral_finsetSum _ (fun i hi =>
      (hm i hi _ (Nat.mod_lt n (hI i hi).1)).mul_const _),mul_sum]
    exact sum_congr rfl fun _ _ => by rw [integral_mul_const,mul_assoc]
  simp_rw [he]
  exact e396_MellinSmall.periodic I D t (fun i r => e396_mellin_mean T (c i r)) b hI
    (fun i hi r hr => e396_mellin_mean_norm hT _ (hc i hi r hr)) hb


variable {U : Type} [Fintype U] [Fact (0 < L)] {F G : U → AddCircle L → ℂ}

                                                                       
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_mean_small (hF : e396_mellin_L2 F) (hL : 1 ≤ L) (hT : 0 < T)
    (hK : 2*(K:ℝ) ≤ (X:ℝ)^a) (hS : S ⊆ e396_mellin_grid K)
    (hE : S.card * e396_mellin_energy F ≤ (X:ℝ)^δ)
    (D : U → ℕ) (hD : ∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ)
    (W : ℝ → U → ℕ → ℂ) (hW : ∀ h ∈ Set.Ioc 0 T, ∀ i, ∀ r < D i, ‖W h i r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W h i r) (Set.Ioc 0 T)) :
    e396_MellinSmall X a δ (fun n => e396_mellin_mean T (fun h =>
      e396_mellin_diagonal D (W h) (e396_mellin_truncate S F) h n)) := by
  let I := (univ : Finset U) ×ˢ (S ×ˢ S)
  let d (v : U × ℤ × ℤ) := D v.1
  let t (v : U × ℤ × ℤ) := ((v.2.2:ℝ) - v.2.1) / L
  let c (v : U × ℤ × ℤ) (r : ℕ) (h : ℝ) :=
    W h v.1 r * conj (e396_mellin_coeff F v.2.1 v.1) * e396_mellin_coeff F v.2.2 v.1 *
      lowDigitChar (t v * h)
  let b (v : U × ℤ × ℤ) :=
    ‖e396_mellin_coeff F v.2.1 v.1‖ * ‖e396_mellin_coeff F v.2.2 v.1‖
  have he (h : ℝ) (n : ℕ) :
      e396_mellin_diagonal D (W h) (e396_mellin_truncate S F) h n =
      ∑ v ∈ I, c v (n % d v) h * lowDigitChar (t v * Real.log n) := by
    rw [e396_mellin_diagonal_expand]
    simp only [I,c,t,d,sum_product]
  simp_rw [he]
  refine e396_MellinSmall.periodic_mean I d t c b hT ?_ ?_ ?_ ?_
  · intro v hv
    have hu := mem_product.mp (mem_product.mp hv).2
    exact ⟨(hD _).1,(hD _).2,e396_mellin_freq_bound hL hK hS hu.1 hu.2⟩
  · intro v _ r hr
    have ht : Continuous (fun h => lowDigitChar (t v * h)) := by
      unfold lowDigitChar
      fun_prop
    exact (((hm _ _ hr).mul_const _).mul_const _).mul_bdd ht.aestronglyMeasurable
      (ae_of_all _ (fun h => (lowDigitChar_norm _).le))
  · intro v _ r hr h hh
    simp only [c,b,norm_mul,Complex.norm_conj,lowDigitChar_norm,mul_one]
    exact mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (norm_nonneg _) (hW h hh _ _ hr)) (norm_nonneg _)
  · refine le_trans ?_ ((mul_le_mul_of_nonneg_left (e396_mellin_energy_upper S hF)
      (Nat.cast_nonneg S.card)).trans hE)
    simp only [I,b,sum_product,e396_mellin_vec]
    conv_rhs => rhs; rw [sum_comm]
    rw [mul_sum]
    exact sum_le_sum fun i _ => e396_mellin_pair_cost S (fun k => e396_mellin_coeff F k i)


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_diagonal_integrable (hF : e396_mellin_L2 F) (hu : T ≤ L)
    (D : U → ℕ) (hD : ∀ i, 0 < D i)
    (W : ℝ → U → ℕ → ℂ) (hW : ∀ h ∈ Set.Ioc 0 T, ∀ i, ∀ r < D i, ‖W h i r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W h i r) (Set.Ioc 0 T)) (n : ℕ) :
    IntegrableOn (fun h => e396_mellin_diagonal D (W h) F h n) (Set.Ioc 0 T) := by
  unfold e396_mellin_diagonal
  refine integrable_finsetSum _ (fun i _ => ?_)
  have hf := e396_mellin_shift_integrable (F := fun _ : Unit => F i)
    (fun _ => hF i) hu n
  simp only [e396_mellin_local_energy,Fintype.sum_unique] at hf
  have hh : IntegrableOn (fun h => ((‖F i ((Real.log n + h : ℝ) : AddCircle L)‖^2:ℝ):ℂ))
      (Set.Ioc 0 T) := hf.ofReal
  simp only [Complex.conj_mul',← Complex.ofReal_pow]
  exact hh.bdd_mul (hm i _ (Nat.mod_lt n (hD i))).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioc).mono (fun h hh => hW h hh i _ (Nat.mod_lt n (hD i))))


set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_mean_dist (hT : 0 < T) (f g : ℕ → ℝ → ℂ)
    (hf : ∀ n, IntegrableOn (f n) (Set.Ioc 0 T))
    (hg : ∀ n, IntegrableOn (g n) (Set.Ioc 0 T)) :
    T * lowDigitRAvg X B (fun n => ‖e396_mellin_mean T (f n) - e396_mellin_mean T (g n)‖) ≤
      ∫ h in Set.Ioc 0 T, lowDigitRAvg X B (fun n => ‖f n h - g n h‖) := by
  unfold lowDigitRAvg
  rw [mul_sum,integral_finsetSum _ (f := fun n h => lowDigitWeightAB X B n * ‖f n h-g n h‖)
    (fun n _ => ((hf n).sub (hg n)).norm.const_mul _)]
  apply sum_le_sum
  intro n _
  rw [mul_left_comm,integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ (lowDigitWeightAB_nonneg _ _ _)
  change T * ‖e396_mellin_mean T (f n) - e396_mellin_mean T (g n)‖ ≤ _
  unfold e396_mellin_mean
  rw [← mul_sub,← integral_sub (hf n) (hg n),norm_mul,
    norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hT,mul_inv_cancel_left₀ hT.ne']
  exact norm_integral_le_integral_norm _

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def e396_mellin_profile (T : ℝ) (D : U → ℕ) (W : ℝ → U → ℕ → ℂ)
    (F : U → AddCircle L → ℂ) (n : ℕ) :=
  e396_mellin_mean T (fun h => e396_mellin_diagonal D (W h) F h n)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_profile_dist (hX : 0 < X) (hT : (X:ℝ)⁻¹ ≤ T) (hu : T ≤ L)
    (hL : Real.log B + T ≤ Real.log X + L)
    (hF : e396_mellin_L2 F) (hG : e396_mellin_L2 G)
    (D : U → ℕ) (hD : ∀ i, 0 < D i)
    (W : ℝ → U → ℕ → ℂ) (hW : ∀ h ∈ Set.Ioc 0 T, ∀ i, ∀ r < D i, ‖W h i r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W h i r) (Set.Ioc 0 T)) (hη : 0 < η) :
    lowDigitRAvg X B (fun n => ‖e396_mellin_profile T D W F n - e396_mellin_profile T D W G n‖) ≤
      (2*L/lowDigitHarm X B) * (η * e396_mellin_energy F +
        (η⁻¹ + 1) * e396_mellin_energy (F - G)) := by
  have hp : 0 < T := (by positivity : 0 < (X:ℝ)⁻¹).trans_le hT
  have hf := (e396_mellin_local_integrable (X := X) (B := B) hF hu).const_mul η
  have hg := (e396_mellin_local_integrable (X := X) (B := B) (hF.sub hG) hu).const_mul (η⁻¹+1)
  apply le_of_mul_le_mul_left _ hp
  refine (e396_mellin_mean_dist hp _ _ (e396_mellin_diagonal_integrable hF hu D hD W hW hm)
    (e396_mellin_diagonal_integrable hG hu D hD W hW hm)).trans ?_
  refine le_trans (integral_mono_of_nonneg ?_ (hf.add hg) ?_) ?_
  · exact ae_of_all _ (fun h => lowDigitRAvg_nonneg _ (fun _ => norm_nonneg _))
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with h hh
    simp only [Pi.add_apply, ← e396_mellin_avg_scale, ← lowDigitRAvg_add]
    exact lowDigitRAvg_mono (fun n _ => e396_mellin_diagonal_diff D hD _ (hW h hh) hη F G h n)
  · rw [integral_add' hf hg,integral_const_mul,integral_const_mul]
    have h1 := mul_le_mul_of_nonneg_left (e396_mellin_energy_cover hX hT hu hL hF) hη.le
    have h2 := mul_le_mul_of_nonneg_left (e396_mellin_energy_cover hX hT hu hL (hF.sub hG))
      (by positivity : 0 ≤ η⁻¹+1)
    exact (add_le_add h1 h2).trans_eq (by ring)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_l1_triangle (φ f g : ℕ → ℂ) :
    lowDigitRAvg X B (fun n => ‖φ n - g n‖) ≤ lowDigitRAvg X B (fun n => ‖φ n - f n‖) +
      lowDigitRAvg X B (fun n => ‖f n - g n‖) := by
  rw [← lowDigitRAvg_add]
  exact lowDigitRAvg_mono (fun n _ => norm_sub_le_norm_sub_add_norm_sub _ _ _)

                                                                
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem e396_mellin_return_mean (hX : 0 < X) (hT : (X:ℝ)⁻¹ ≤ T) (hu : T ≤ L)
    (hL : Real.log (e396_B X) + T ≤ Real.log X + L)
    (hF : e396_mellin_L2 F) (hl : 1 ≤ L)
    (hK : 2*(K:ℝ) ≤ (X:ℝ)^a) (hS : S ⊆ e396_mellin_grid K)
    (hE : S.card * e396_mellin_energy F ≤ (X:ℝ)^δ)
    (D : U → ℕ) (hD : ∀ i, 0 < D i ∧ (D i:ℝ) ≤ (X:ℝ)^δ)
    (W : ℝ → U → ℕ → ℂ) (hW : ∀ h ∈ Set.Ioc 0 T, ∀ i, ∀ r < D i, ‖W h i r‖ ≤ 1)
    (hm : ∀ i, ∀ r < D i, IntegrableOn (fun h => W h i r) (Set.Ioc 0 T))
    (hη : 0 < η) (φ : ℕ → ℂ) (herr : lowDigitRAvg X (e396_B X)
      (fun n => ‖φ n - e396_mellin_profile T D W F n‖) ≤ ε) :
    ∃ Z, e396_MellinSmall X a δ Z ∧ lowDigitRAvg X (e396_B X) (fun n => ‖φ n-Z n‖) ≤
      ε + (2*L/lowDigitHarm X (e396_B X)) * (η * e396_mellin_energy F +
        (η⁻¹ + 1) * e396_mellin_energy (F - e396_mellin_truncate S F)) := by
  have hp : 0 < T := (by positivity : 0 < (X:ℝ)⁻¹).trans_le hT
  refine ⟨_, e396_mellin_mean_small hF hl hp hK hS hE D hD W hW hm,?_⟩
  exact (e396_mellin_l1_triangle φ _ _).trans (add_le_add herr
    (e396_mellin_profile_dist hX hT hu hL hF (e396_mellin_truncate_L2 S F)
      D (fun i => (hD i).1) W hW hm hη))


                      
end
end
