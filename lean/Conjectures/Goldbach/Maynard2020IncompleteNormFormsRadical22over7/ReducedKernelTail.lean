import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.MinorElimination
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MinorParameterModel
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.KernelReduction
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.BoundedElimination
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.LargePrimeSlice
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.LargeGcdSplit
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsRadical22over7.MinorLocalTail
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ReducedBasis

/- Adapted for the range 3*k < n from Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.ReducedKernelTail (goldbach-proofs, commit 2089407, Apache-2.0). -/

namespace MaynardMinorLineGrid

open Finset MaynardMinorModel MaynardElimination MaynardLattice MaynardSplitRows

variable {n k m : ℕ}

def segment (r : ℕ) : Finset ℤ := Icc (-(r:ℤ)) (r:ℤ)

theorem mem_segment {r : ℕ} {z : ℤ} : z ∈ segment r ↔ |z| ≤ (r:ℤ) :=
  mem_Icc.trans abs_le.symm

theorem segment_card (r : ℕ) : (segment r).card = 2*r+1 := by
  rw [segment,Int.card_Icc]
  omega

theorem segment_eq_Ico (r : ℕ) : segment r = Ico (-(r:ℤ)) (-(r:ℤ)+((2*r+1:ℕ):ℤ)) := by
  ext z
  rw [segment,mem_Icc,mem_Ico]
  omega

def code (j : Params m) (w z : Params m → ℤ) (i : {a // a ≠ j}) : ℤ :=
  w j * z i.val - w i.val * z j

def cross (k : ℕ) (j : Params m) (R : Params m → ℕ) (i : {a // a ≠ j}) : Finset ℤ :=
  segment (2*(2*k+1)*R i.val)

theorem code_injective (j : Params m) (w : Params m → ℤ) (hwj : w j ≠ 0) :
    Function.Injective (fun z : Params m → ℤ => (code j w z,z j)) := by
  intro z z' he
  have haxis : z j = z' j := congrArg Prod.snd he
  have hrest : code j w z = code j w z' := congrArg Prod.fst he
  funext i
  by_cases hi : i = j
  · exact hi ▸ haxis
  have h := congrFun hrest ⟨i,hi⟩
  simp only [code,haxis] at h
  exact mul_left_cancel₀ hwj (sub_left_inj.mp h)

theorem code_mem (k : ℕ) (j : Params m) (R : Params m → ℕ) (w : Params m → ℤ)
    (hj : ∀ i, R j ≤ R i) (hw : ∀ i, 1 ≤ w i ∧ w i ≤ ((2*k+1:ℕ):ℤ))
    (z : Params m → ℤ) (hz : ∀ i, |z i| ≤ (R i : ℤ)) :
    (code j w z, z j) ∈ Fintype.piFinset (cross k j R) ×ˢ segment (R j) := by
  refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_segment.mpr (hz j)⟩
  intro i
  apply mem_segment.mpr
  have hw' (a : Params m) : |w a| ≤ ((2*k+1:ℕ):ℤ) := by
    rw [abs_of_nonneg (zero_le_one.trans (hw a).1)]
    exact (hw a).2
  have hmin : |z j| ≤ (R i.val:ℤ) := (hz j).trans (by exact_mod_cast hj i.val)
  calc
    _ ≤ |w j * z i.val| + |w i.val * z j| := abs_sub _ _
    _ ≤ ((2*k+1:ℕ):ℤ)*R i.val + ((2*k+1:ℕ):ℤ)*R i.val := by
      rw [abs_mul,abs_mul]
      exact add_le_add (mul_le_mul (hw' j) (hz _) (abs_nonneg _) (Nat.cast_nonneg _))
        (mul_le_mul (hw' i.val) hmin (abs_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by push_cast; ring

theorem cross_card (k : ℕ) (j : Params m) (R : Params m → ℕ) (i : {a // a ≠ j}) :
    (cross k j R i).card = 2*(2*(2*k+1)*R i.val)+1 := segment_card _

theorem cross_card_min (k : ℕ) (j : Params m) (R : Params m → ℕ)
    (hj : ∀ i, R j ≤ R i) (i : {a // a ≠ j}) : 2*R j+1 ≤ (cross k j R i).card := by
  rw [cross_card]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 ((hj i.val).trans (Nat.le_mul_of_pos_left _ (by omega)))) _

theorem cross_volume (k : ℕ) (j : Params m) (R : Params m → ℕ) :
    (∏ i, (cross k j R i).card) * (2*R j+1) ≤
      (2*(2*k+1))^(2*m) * ∏ i, (2*R i+1) := by
  let b := 2*(2*k+1)
  have hb : 1 ≤ b := by unfold b; omega
  have h (i : {a // a ≠ j}) : (cross k j R i).card ≤ b * (2*R i.val+1) := by
    rw [cross_card, Nat.mul_add, Nat.mul_one]
    change 2*(b*R i.val)+1 ≤ b*(2*R i.val)+b
    rw [mul_left_comm 2 b]
    exact Nat.add_le_add_left hb _
  calc
    _ ≤ (∏ i : {a // a ≠ j}, b * (2*R i.val+1)) * (b * (2*R j+1)) :=
      Nat.mul_le_mul (prod_le_prod fun i _ => h i) (Nat.le_mul_of_pos_left _ hb)
    _ = ∏ i, b * (2*R i+1) := by
      rw [mul_comm, Fintype.prod_eq_mul_prod_subtype_ne (fun i => b * (2*R i+1)) j]
    _ = _ := by rw [prod_mul_distrib, prod_const, card_univ]; simp [b,Params,two_mul]

theorem cross_volume_real (k : ℕ) (j : Params m) (R : Params m → ℕ) :
    (∏ i, ((cross k j R i).card : ℝ)) * ((2*R j+1:ℕ):ℝ) ≤
      ((2*(2*k+1):ℕ):ℝ)^(2*m) * ∏ i, ((2*R i+1:ℕ):ℝ) := by
  exact_mod_cast cross_volume k j R

def sampleHeight (k m θ V R₀ : ℕ) : ℕ :=
  (2*k).factorial * ((θ+1)*m*(2*(2*k+1)*R₀+(2*k+1)*(2*k))*V)^(2*k)

private theorem row_coeff_bound (v : Fin m → Fin n → ℤ) (z : Params m → ℤ) {V B : ℕ}
    (hV : ∀ i l, |v i l| ≤ (V:ℤ)) (hz : ∀ i, |z i| ≤ (B:ℤ)) (s : Fin m → Params m) (a : ℕ) :
    |coefficients (∑ i, z (s i) • (fun l => v i l)) a| ≤ ((m*B*V:ℕ):ℤ) := by
  unfold coefficients
  split
  · simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _ : Fin m, (B:ℤ)*V := by
        apply sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hz _) (hV _ _) (abs_nonneg _) (Nat.cast_nonneg _)
      _ = _ := by simp [mul_assoc]
  · rw [abs_zero]
    exact Nat.cast_nonneg _

theorem eval_form_bound (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ) {V B : ℕ}
    (hV : ∀ i l, |v i l| ≤ (V:ℤ)) (z : Params m → ℤ) (hz : ∀ i, |z i| ≤ (B:ℤ))
    (J : Cols k n) :
    (MvPolynomial.eval z (forms hkn θ v J)).natAbs ≤ (2*k).factorial * ((θ+1)*m*B*V)^(2*k) := by
  let A := (rows hkn θ v z).submatrix id J
  have hbase := row_coeff_bound v z hV hz
  have hs (s : Fin m → Params m) (i l : Fin n) :
      |rawMatrix n (θ:ℤ) (coefficients (∑ a, z (s a) • (fun b => v a b))) i l| ≤
        (((θ+1)*m*B*V:ℕ):ℤ) := by
    simp only [rawMatrix, Matrix.of_apply]
    rw [Nat.mul_assoc (θ+1) m B, Nat.mul_assoc (θ+1) (m*B) V, Nat.cast_mul]
    split
    · exact (hbase s _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by omega))
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg θ)]
      exact mul_le_mul (by omega) (hbase s _) (abs_nonneg _) (Nat.cast_nonneg _)
  have ha (i l : Fin k ⊕ Fin k) :
      (AbsoluteValue.abs : AbsoluteValue ℤ ℤ) (A i l) ≤ (((θ+1)*m*B*V:ℕ):ℤ) := by
    cases i with
    | inl i => simpa [A,rows,rawTail] using hs Sum.inl (i.castLE hkn).rev (J l)
    | inr i => simpa [A,rows,rawTail] using hs Sum.inr (i.castLE hkn).rev (J l)
  rw [eval_forms]
  apply (Nat.cast_le (α:=ℤ)).mp
  have hc : Fintype.card (Fin k ⊕ Fin k) = 2*k := by simp [two_mul]
  simpa only [A,Int.natCast_natAbs,AbsoluteValue.abs_apply,hc,nsmul_eq_mul,Nat.cast_mul,
    Nat.cast_pow] using Matrix.det_le ha

theorem sample_bound (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ)
    (j : Params m) (w : Params m → ℤ) (R : Params m → ℕ) {V R₀ : ℕ}
    (hw : ∀ i, 1 ≤ w i ∧ w i ≤ ((2*k+1:ℕ):ℤ))
    (hV : ∀ i l, |v i l| ≤ (V:ℤ)) (hR : ∀ i, R i ≤ R₀)
    (y : {a // a ≠ j} → ℤ) (hy : y ∈ Fintype.piFinset (cross k j R)) (J : Cols k n)
    (t : ℕ) (ht : t ≤ 2*k) :
    ((linePolynomial j w (forms hkn θ v J)).eval₂ (MvPolynomial.eval y) (t:ℤ)).natAbs ≤
      sampleHeight k m θ V R₀ := by
  rw [eval_linePolynomial]
  apply eval_form_bound hkn θ v hV _ _ J (B := 2*(2*k+1)*R₀ + (2*k+1)*(2*k))
  intro i
  have h₁ : |(if hi : i = j then 0 else y ⟨i,hi⟩)| ≤ ((2*(2*k+1)*R₀:ℕ):ℤ) := by
    split
    · simp
    · rename_i hi
      have h := mem_segment.mp (Fintype.mem_piFinset.mp hy ⟨i,hi⟩)
      exact h.trans (by exact_mod_cast Nat.mul_le_mul_left (2*(2*k+1)) (hR i))
  have h₂ : |w i * (t:ℤ)| ≤ (((2*k+1)*(2*k):ℕ):ℤ) := by
    rw [abs_mul,abs_of_nonneg (zero_le_one.trans (hw i).1),abs_of_nonneg (Nat.cast_nonneg _),
      Nat.cast_mul]
    exact mul_le_mul (hw i).2 (by exact_mod_cast ht) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

end MaynardMinorLineGrid

namespace MaynardSmallDirections

open Finset MvPolynomial MaynardMinorModel
open scoped Classical NNRat

variable {σ : Type*} [Fintype σ] {d p : ℕ}

noncomputable def directions (σ : Type*) [Fintype σ] (d : ℕ) : Finset (σ → ℤ) :=
  Fintype.piFinset fun _ => Icc (1:ℤ) (d+1)

theorem mem_directions {x : σ → ℤ} :
    x ∈ directions σ d ↔ ∀ i, 1 ≤ x i ∧ x i ≤ (d:ℤ)+1 := by
  simp only [directions,Fintype.mem_piFinset,mem_Icc]

theorem direction_ne_zero {x : σ → ℤ} (hx : x ∈ directions σ d) (i : σ) : x i ≠ 0 :=
  (zero_lt_one.trans_le (mem_directions.mp hx i).1).ne'

theorem directions_card (σ : Type*) [Fintype σ] (d : ℕ) :
    (directions σ d).card = (d+1)^Fintype.card σ := by
  have h : (Icc (1:ℤ) (d+1)).card = d+1 := by rw [Int.card_Icc]; omega
  simp only [directions,Fintype.card_piFinset,h,prod_const,card_univ]

private theorem grid_nonzero {K : Type*} [Field K] (P : MvPolynomial σ K)
    (hP : P ≠ 0) (S : Finset K) (hS : P.totalDegree < S.card) :
    ∃ y : σ → K, (∀ i, y i ∈ S) ∧ eval y P ≠ 0 := by
  classical
  let e := Fintype.equivFin σ
  let Q := rename e P
  have hQ : Q ≠ 0 := by
    intro he
    apply hP
    apply MvPolynomial.rename_injective e e.injective
    rwa [map_zero]
  let G := Fintype.piFinset fun _ : Fin (Fintype.card σ) => S
  have hlt : Q.totalDegree < S.card := (totalDegree_rename_le e P).trans_lt hS
  have hpos : (0:ℚ≥0) < S.card := by exact_mod_cast Nat.zero_lt_of_lt hlt
  have hlt' : (Q.totalDegree:ℚ≥0)/S.card < 1 :=
    (div_lt_one hpos).mpr (by exact_mod_cast hlt)
  have h := (schwartz_zippel_totalDegree hQ S).trans_lt hlt'
  have hh : (G.filter (fun y => eval y Q = 0)).card < G.card := by
    have hcard : G.card = S.card^(Fintype.card σ) := by simp [G]
    rw [hcard]
    exact_mod_cast (div_lt_one (pow_pos hpos _)).mp h
  obtain ⟨z,hz,hz'⟩ := exists_mem_notMem_of_card_lt_card hh
  refine ⟨z ∘ e,fun i => Fintype.mem_piFinset.mp hz (e i),?_⟩
  intro hzero
  exact hz' (mem_filter.mpr ⟨hz,(eval_rename e z P).trans hzero⟩)

omit [Fintype σ] in
private theorem eval_int_mod (F : MvPolynomial σ ℤ) (x : σ → ℤ) (p : ℕ) :
    (p:ℤ) ∣ eval x F ↔
      eval (fun i => (x i:ZMod p)) (MvPolynomial.map (Int.castRingHom (ZMod p)) F) = 0 := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,eval_map]
  exact (congrArg (· = 0) (eval₂_comp (Int.castRingHom (ZMod p)) x F)).to_iff

private noncomputable def residues (d p : ℕ) : Finset (ZMod p) :=
  (range (d+1)).image fun t : ℕ => (t:ZMod p) + 1

private theorem residues_card (h : d+1 ≤ p) : (residues d p).card = d+1 := by
  have hi : Set.InjOn (fun t : ℕ => (t:ZMod p)+1) (range (d+1)) := by
    intro i hi j hj he
    have hv := congrArg ZMod.val (add_right_cancel he : (i:ZMod p)=(j:ZMod p))
    rw [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le h),
        ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le h)] at hv
    exact hv
  rw [residues,card_image_of_injOn hi,card_range]

theorem bounded_witness [Fact p.Prime] (F : MvPolynomial σ ℤ)
    (hF : F.IsHomogeneous d) (w : σ → ℤ) (hw : ¬ (p:ℤ) ∣ eval w F) :
    ∃ x ∈ directions σ d, ¬ (p:ℤ) ∣ eval x F := by
  let P := MvPolynomial.map (Int.castRingHom (ZMod p)) F
  have hw' : eval (fun i => (w i:ZMod p)) P ≠ 0 := fun h => hw ((eval_int_mod F w p).mpr h)
  by_cases hd : d+1 ≤ p
  · have hP : P ≠ 0 := fun h => hw' (by rw [h,map_zero])
    have hdeg : P.totalDegree < (residues d p).card := by
      rw [residues_card hd]
      exact Nat.lt_succ_of_le (hF.map _).totalDegree_le
    obtain ⟨y,hy,hval⟩ := grid_nonzero P hP (residues d p) hdeg
    choose t ht ht' using fun i => mem_image.mp (hy i)
    let x := fun i => (t i:ℤ)+1
    have hx : x ∈ directions σ d := by
      apply mem_directions.mpr
      intro i
      have hti := mem_range.mp (ht i)
      unfold x
      omega
    have heq : (fun i => (x i : ZMod p)) = y := by
      funext i
      simpa only [x,Int.cast_add,Int.cast_natCast,Int.cast_one] using ht' i
    refine ⟨x,hx,fun h => hval ?_⟩
    rw [← heq]
    exact (eval_int_mod F x p).mp h
  · let x := fun i => (((w i:ZMod p)-1).val : ℤ)+1
    have hx : x ∈ directions σ d := by
      apply mem_directions.mpr
      intro i
      have hi := ((w i:ZMod p)-1).val_lt
      unfold x
      omega
    have heq : (fun i => (x i : ZMod p)) = fun i => (w i:ZMod p) := by
      funext i
      simp [x]
    refine ⟨x,hx,fun h => hw' ?_⟩
    rw [← heq]
    exact (eval_int_mod F x p).mp h

theorem minor_direction {n k m : ℕ} (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ)
    (p : ℕ) [Fact p.Prime] (hk : 0 < k) (hm : 2*k ≤ m)
    (hv : LinearIndependent (ZMod p) (fun i j => (v i j:ZMod p))) :
    ∃ w ∈ directions (Params m) (2*k), ∃ j : Cols k n, ¬ (p:ℤ) ∣ eval w (forms hkn θ v j) := by
  obtain ⟨w,j,hj⟩ := witness hkn θ v p hk hm hv
  obtain ⟨x,hx,hj'⟩ := bounded_witness (forms hkn θ v j)
    (MaynardElimination.minor_homogeneous hkn (θ:ℤ) v j) w hj
  exact ⟨x,hx,j,hj'⟩

theorem kernel_direction {n k : ℕ} (hk : 0 < k) (hn : 3*k < n) (θ : ℕ)
    (U : Matrix (Fin k) (Fin n) ℤ) (B : Module.Basis (Fin (n-k)) ℤ U.mulVecLin.ker)
    (p : ℕ) [Fact p.Prime] :
    ∃ w ∈ directions (Params (n-k)) (2*k), ∃ j : Cols k n,
      ¬ (p:ℤ) ∣ eval w (forms (by omega : k ≤ n) θ (MaynardLattice.kernelColumns U B).col j) :=
  minor_direction (by omega : k ≤ n) θ (MaynardLattice.kernelColumns U B).col p hk (by omega)
    (MaynardKernelReduction.kernel_mod_independent p U B)

end MaynardSmallDirections

namespace MaynardLargeMinor

open Finset MaynardMinorModel MaynardMinorLineGrid MaynardLargePrimeSlice
open MaynardSmallDirections MaynardElimination MaynardSylvester MaynardMinorIndex
open scoped Classical

noncomputable section

variable {n k m θ V R₀ : ℕ}

def certificateHeight (k m θ V R₀ : ℕ) : ℕ :=
  (2*(2*k)).factorial * (⌈interpolationConstant (2*k)⌉₊ * sampleHeight k m θ V R₀)^(2*(2*k))

def centered (R : Params m → ℕ) : Finset (Params m → ℤ) :=
  Fintype.piFinset (fun i => segment (R i))

theorem mem_centered {R : Params m → ℕ} {z : Params m → ℤ} :
    z ∈ centered R ↔ ∀ i, |z i| ≤ (R i:ℤ) := by
  simp only [centered, Fintype.mem_piFinset,mem_segment]

theorem centered_card (R : Params m → ℕ) : (centered R).card = ∏ i, (2*R i+1) := by
  simp only [centered,Fintype.card_piFinset,segment_card]

def chosen (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ) (R : Params m → ℕ)
    (L T : ℕ) (w : Params m → ℤ) (J : Cols k n) : Finset (Params m → ℤ) :=
  (centered R).filter fun z => ∃ p : ℕ, p.Prime ∧ L<T*p ∧
    p ∣ minorGcd (rows hkn θ v z) ∧ ¬ (p:ℤ) ∣ MvPolynomial.eval w (forms hkn θ v J)

def factor (k H T : ℕ) : ℝ :=
  ((2*(2*k)^2 : ℕ):ℝ) + (Nat.log 2 H:ℝ) * ((2*k:ℕ):ℝ) * (1+(T:ℝ))

private theorem factor_nonneg (k H T : ℕ) : 0 ≤ factor k H T := by
  unfold factor
  positivity

private theorem specialized_line (hkn : k ≤ n) (θ : ℕ) (v : Fin m → Fin n → ℤ)
    (j : Params m) (w : Params m → ℤ) (J : Cols k n)
    (hJ : MvPolynomial.eval w (forms hkn θ v J) ≠ 0) (y : {a // a ≠ j} → ℤ) :
    let f := (linePolynomial j w (forms hkn θ v J)).map (MvPolynomial.eval y)
    f.natDegree = 2*k ∧ f.leadingCoeff = MvPolynomial.eval w (forms hkn θ v J) := by
  intro f
  have hh : (forms hkn θ v J).IsHomogeneous (2*k) := minor_homogeneous hkn (θ:ℤ) v J
  have hc : f.coeff (2*k) = MvPolynomial.eval w (forms hkn θ v J) := by
    unfold f
    rw [Polynomial.coeff_map, linePolynomial_coeff j w hh, MvPolynomial.eval_C]
  have hd := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
    ((Polynomial.natDegree_map_le (p := linePolynomial j w (forms hkn θ v J))
       (f := MvPolynomial.eval y)).trans (linePolynomial_degree_le j w hh)) (hc ▸ hJ)
  exact ⟨hd, by rw [← Polynomial.coeff_natDegree, show f.natDegree=2*k from hd, hc]⟩

theorem chosen_count (hkn : k ≤ n) (hk : 0<k) (hm : 2*k < m) (hθ : 0<θ)
    (v : Fin m → Fin n → ℤ) (hv : LinearIndependent ℤ v)
    (hV : ∀ i l, |v i l| ≤ (V:ℤ)) (R : Params m → ℕ) (hR : ∀ i, R i ≤ R₀)
    (j : Params m) (hj : ∀ i, R j ≤ R i) (T : ℕ)
    (w : Params m → ℤ) (hw : w ∈ directions (Params m) (2*k)) (J : Cols k n) :
    ((chosen hkn θ v R (2*R j+1) T w J).card:ℝ) ≤
      (∏ i, ((cross k j R i).card:ℝ)) * factor k (certificateHeight k m θ V R₀) T := by
  classical
  by_cases hJ : MvPolynomial.eval w (forms hkn θ v J) = 0
  · have hempty : chosen hkn θ v R (2*R j+1) T w J = ∅ := by
      ext z
      simp [chosen,hJ]
    rw [hempty,card_empty,Nat.cast_zero]
    exact mul_nonneg (by positivity) (factor_nonneg ..)
  have hwj := direction_ne_zero hw j
  have hw' : ∀ i, 1 ≤ w i ∧ w i ≤ ((2*k+1:ℕ):ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using mem_directions.mp hw
  obtain ⟨G,hG,hdeg,hdiv,hheight⟩ :=
    bounded_minor_certificate hkn hk hm hθ v hv j w hwj ⟨J,hJ⟩
  let f := fun y => (linePolynomial j w (forms hkn θ v J)).map (MvPolynomial.eval y)
  let L := 2*R j+1
  let A := cross k j R
  let b := -(R j:ℤ)
  let H := certificateHeight k m θ V R₀
  have hH : ∀ y ∈ Fintype.piFinset A, (MvPolynomial.eval y G).natAbs ≤ H :=
    fun y hy => hheight y _ (sample_bound hkn θ v j w R hw' hV hR y hy)
  have hf (y) : (f y).natDegree = 2*k ∧ (f y).leadingCoeff = MvPolynomial.eval w (forms hkn θ v J) :=
    specialized_line hkn θ v j w J hJ y
  have hL : 0<L := Nat.succ_pos _
  have hinj : (chosen hkn θ v R L T w J).card ≤ (badPoints A b L G f L (T:ℝ)).card := by
    apply card_le_card_of_injOn (fun z => (code j w z, z j)) _ (code_injective j w hwj).injOn
    intro z hz
    obtain ⟨hz,p,hp,hlarge,hD,hpJ⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp (code_mem k j R w hj hw' z (mem_centered.mp hz))
    rw [segment_eq_Ico] at h₂
    have hall := (divisibility hkn θ v z p).mpr hD
    have hpall (i : Cols k n) : (p:ℤ) ∣
        (linePolynomial j w (forms hkn θ v i)).eval₂ (MvPolynomial.eval (code j w z)) (z j) := by
      have hh : (forms hkn θ v i).IsHomogeneous (2*k) := minor_homogeneous hkn (θ:ℤ) v i
      unfold MaynardMinorLineGrid.code
      rw [eval_linePolynomial_code j w hh]
      exact dvd_mul_of_dvd_right (hall i) _
    refine (mem_badPoints ..).mpr ⟨?_,h₂,p,hp,by exact_mod_cast hlarge,hdiv _ _ _ hpall,?_,?_⟩
    · exact Fintype.mem_piFinset.mp h₁
    · unfold f
      rw [Polynomial.eval_map]
      exact hpall J
    · rw [(hf _).2]
      exact hpJ
  have ha := badPoints_count A b L G f hG hL (cross_card_min k j R hj) (by omega : 0<2*k)
    (fun y _ => (hf y).1)
    (fun y hy => hH y (Fintype.mem_piFinset.mpr hy)) (Nat.cast_nonneg T)
  have hpos : (0:ℝ) ≤ ∏ i, ((A i).card:ℝ) := prod_nonneg fun _ _ => Nat.cast_nonneg _
  refine (Nat.cast_le.mpr hinj).trans (ha.trans (mul_le_mul_of_nonneg_left ?_ hpos))
  have hl : (L:ℝ) ≠ 0 := (Nat.cast_pos.mpr hL).ne'
  rw [mul_div_cancel_left₀ _ hl, mul_div_cancel_left₀ _ hl]
  exact add_le_add (Nat.cast_le.mpr hdeg) le_rfl

end
end MaynardLargeMinor

namespace MaynardLargeMinor

open Finset MaynardMinorModel MaynardMinorLineGrid MaynardSmallDirections MaynardMinorIndex
open MaynardLattice MaynardMinorBox MaynardDensityTail
open scoped Classical

noncomputable section

def unionConstant (n k : ℕ) : ℝ :=
  (((2*k+1)^(2*(n-k)) * Fintype.card (Cols k n) : ℕ) : ℝ) *
    ((2*(2*k+1):ℕ):ℝ)^(2*(n-k))

variable {n k θ : ℕ} (hk : 1 ≤ k) (hn : 3*k < n) (hθ : 2 ≤ θ)
  (U : Matrix (Fin k) (Fin n) ℤ) (B : Module.Basis (Fin (n-k)) ℤ U.mulVecLin.ker)
  {V R₀ : ℕ}

include hθ in
theorem kernel_large_prime (hV : ∀ i l, |(B i).val l| ≤ (V:ℤ))
    (R : Params (n-k) → ℕ) (hR : ∀ i, R i ≤ R₀) (j : Params (n-k)) (hj : ∀ i, R j ≤ R i) (T : ℕ) :
    let v := (kernelColumns U B).col
    let g := fun z : Params (n-k) → ℤ => minorGcd (rows (by omega : k ≤ n) θ v z)
    let L := 2*R j + 1
    (((centered R).filter fun z => ∃ p : ℕ, p ∣ g z ∧ p.Prime ∧ L < T*p).card:ℝ) ≤
      unionConstant n k * (factor k (certificateHeight k (n-k) θ V R₀) T / L) * (centered R).card := by
  classical
  intro v g L
  let hkn : k ≤ n := by omega
  let F := factor k (certificateHeight k (n-k) θ V R₀) T
  let P := directions (Params (n-k)) (2*k) ×ˢ (univ : Finset (Cols k n))
  let A (i : (Params (n-k) → ℤ) × Cols k n) := chosen hkn θ v R L T i.1 i.2
  let E := (centered R).filter fun z => ∃ p : ℕ, p ∣ g z ∧ p.Prime ∧ L < T*p
  have hs : E ⊆ P.biUnion A := by
    intro z hz
    obtain ⟨hz,p,hp,hprime,hlarge⟩ := mem_filter.mp hz
    let : Fact p.Prime := ⟨hprime⟩
    obtain ⟨w,hw,J,hJ⟩ := kernel_direction hk hn θ U B p
    exact mem_biUnion.mpr ⟨(w,J),mem_product.mpr ⟨hw,mem_univ _⟩,
      mem_filter.mpr ⟨hz,p,hprime,hlarge,hp,hJ⟩⟩
  have hcard : P.card = (2*k+1)^(2*(n-k)) * Fintype.card (Cols k n) := by
    simp only [P,card_product,directions_card,card_univ,Params,Fintype.card_sum,Fintype.card_fin,two_mul]
  have hF : 0 ≤ F := by unfold F factor; positivity
  have hc := cross_volume_real k j R
  have hRcard : (∏ i, ((2*R i+1:ℕ):ℝ)) = ((centered R).card:ℝ) := by
    rw [centered_card, Nat.cast_prod]
  rw [hRcard] at hc
  have hl : (0:ℝ) < L := Nat.cast_pos.mpr (Nat.succ_pos _)
  let X := ∏ i, ((cross k j R i).card:ℝ)
  have hX : X * (L:ℝ) ≤ ((2*(2*k+1):ℕ):ℝ)^(2*(n-k)) * (centered R).card := hc
  have hA (i) (hi : i ∈ P) : ((A i).card:ℝ) ≤ X * F :=
    chosen_count hkn hk (by omega) (by omega : 0 < θ) v (independent_kernelColumns U B) hV R hR
      j hj T i.1 (mem_product.mp hi).1 i.2
  calc
    _ ≤ ((P.biUnion A).card:ℝ) := Nat.cast_le.mpr (card_le_card hs)
    _ ≤ ∑ i ∈ P, ((A i).card:ℝ) := by rw [← Nat.cast_sum]; exact Nat.cast_le.mpr card_biUnion_le
    _ ≤ ∑ _i ∈ P, X*F := sum_le_sum hA
    _ = (P.card:ℝ) * (X*F) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ (P.card:ℝ) * ((((2*(2*k+1):ℕ):ℝ)^(2*(n-k)) * (centered R).card)/L * F) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ((le_div_iff₀ hl).mpr hX) hF) (Nat.cast_nonneg _)
    _ = _ := by
      rw [hcard]
      unfold unionConstant F
      ring

private theorem centered_eq_rect {m : ℕ} (R : Params m → ℕ) :
    centered R = rect (fun i => -(R i:ℤ)) (fun i => 2*R i+1) := by
  ext z
  rw [mem_centered,mem_rect]
  apply forall_congr'
  intro i
  rw [abs_le]
  omega

include hθ in
theorem kernel_gcd_tail :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : Matrix (Fin k) (Fin n) ℤ) (B : Module.Basis (Fin (n-k)) ℤ U.mulVecLin.ker)
      (V R₀ : ℕ), (∀ i l, |(B i).val l| ≤ (V:ℤ)) →
      ∀ (R : Params (n-k) → ℕ), (∀ i, R i ≤ R₀) →
      ∀ j, (∀ i, R j ≤ R i) → ∀ T : ℕ, 1 ≤ T → T < 2*R j+1 →
      let g := fun z : Params (n-k) → ℤ => minorGcd
        (rows (by omega : k ≤ n) θ (kernelColumns U B).col z)
      (((centered R).filter fun z => g z = 0 ∨ T < g z).card:ℝ) ≤
        (K * (T:ℝ)^(-delta (2*k)) +
          unionConstant n k * (factor k (certificateHeight k (n-k) θ V R₀) T / ((2*R j+1:ℕ):ℝ))) *
          (centered R).card := by
  classical
  obtain ⟨K,hK,hsmall⟩ := kernel_small_moduli hk hn hθ
  refine ⟨K,hK,?_⟩
  intro U B V R₀ hV R hR j hj T hT hL g
  let L := 2*R j+1
  let b := fun i => -(R i:ℤ)
  let Y := fun i => 2*R i+1
  have hrec : rect b Y = centered R := (centered_eq_rect R).symm
  have hs := MaynardLargeGcd.rectangle_count b Y g hT hL
  rw [hrec] at hs
  have h1 := hsmall U B b Y T hT (Ioc T L) (fun _ h => (mem_Ioc.mp h).1)
    (fun D hD i => (mem_Ioc.mp hD).2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hj i)) 1))
  have h2 := kernel_large_prime hk hn hθ U B hV R hR j hj T
  have hcard : (∏ i, (Y i:ℝ)) = (centered R).card := by rw [centered_card,Nat.cast_prod]
  rw [hcard] at h1
  rw [add_mul]
  refine (Nat.cast_le.mpr hs).trans ?_
  rw [Nat.cast_add]
  apply add_le_add h1
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) h2
  intro z hz
  exact mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.2⟩

end
end MaynardLargeMinor

namespace MaynardLargeMinor

open Finset Filter MaynardMinorModel MaynardMinorLineGrid MaynardMinorIndex MaynardLattice
open MaynardDensityTail
open scoped Classical

noncomputable section

private theorem sample_height_upper (k m θ : ℕ) {V R₀ : ℕ} {Y : ℝ}
    (hY : 1 ≤ Y) (hV : (V:ℝ) ≤ Y) (hR : (R₀:ℝ) ≤ Y) :
    (sampleHeight k m θ V R₀:ℝ) ≤ (sampleHeight k m θ 1 1:ℝ) * (Y^2)^(2*k) := by
  have hY0 := zero_le_one.trans hY
  let A := ((2*(2*k+1):ℕ):ℝ)
  let B := (((2*k+1)*(2*k):ℕ):ℝ)
  let D := (((θ+1)*m:ℕ):ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have hD : 0 ≤ D := Nat.cast_nonneg _
  have hbase : D*(A*R₀+B)*V ≤ D*(A+B)*Y^2 := by
    have hu : A*(R₀:ℝ)+B ≤ (A+B)*Y := by
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hR hA) (le_mul_of_one_le_right hB hY)
    calc
      _ ≤ D*((A+B)*Y)*Y := by gcongr
      _ = _ := by ring
  have h := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hbase (2*k))
    (Nat.cast_nonneg (2*k).factorial : (0:ℝ) ≤ _)
  rw [mul_pow (D*(A+B)) (Y^2),← mul_assoc] at h
  simp only [sampleHeight,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,Nat.cast_pow,mul_one]
  simpa only [A,B,D,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using h

theorem certificate_height_upper (k m θ : ℕ) {V R₀ : ℕ} {Y : ℝ}
    (hY : 1 ≤ Y) (hV : (V:ℝ) ≤ Y) (hR : (R₀:ℝ) ≤ Y) :
    (certificateHeight k m θ V R₀:ℝ) ≤ (certificateHeight k m θ 1 1:ℝ) *
      Y ^ ((2*(2*k))*(2*(2*k))) := by
  let A := (⌈MaynardSylvester.interpolationConstant (2*k)⌉₊:ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hs := mul_le_mul_of_nonneg_left (sample_height_upper k m θ hY hV hR) hA
  rw [← mul_assoc] at hs
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hs (2*(2*k)))
    (Nat.cast_nonneg (2*(2*k)).factorial : (0:ℝ) ≤ _)
  rw [mul_pow (A * _) _] at h
  rw [pow_mul Y (2*(2*k)),pow_mul Y 2]
  simpa only [certificateHeight,A,Nat.cast_mul,Nat.cast_pow,mul_assoc] using h

theorem log_height_bound (k m θ : ℕ) {b : ℝ} (hb : 0<b) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 1 ≤ X → ∀ V R₀ : ℕ, (V:ℝ) ≤ X^b → (R₀:ℝ) ≤ X^b →
      (Nat.log 2 (certificateHeight k m θ V R₀):ℝ) ≤ C*(1 + Real.log X) := by
  let M := max 1 (certificateHeight k m θ 1 1:ℝ)
  let e := (2*(2*k))*(2*(2*k))
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hM : 1 ≤ M := le_max_left ..
  have hM0 := zero_lt_one.trans_le hM
  have hm := Real.log_nonneg hM
  let C := (1 + Real.log M + e*b)/Real.log 2
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,fun X hx V R₀ hV hR => ?_⟩
  have hx0 := zero_lt_one.trans_le hx
  have hlog := Real.log_nonneg hx
  let H := certificateHeight k m θ V R₀
  by_cases h0 : H = 0
  · change (Nat.log 2 H:ℝ) ≤ _
    rw [h0,Nat.log_zero_right,Nat.cast_zero]
    positivity
  have hh : (H:ℝ) ≤ M * (X^b)^e := by
    apply (certificate_height_upper k m θ (Real.one_le_rpow hx hb.le) hV hR).trans
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
  have hlogH := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)) hh
  rw [Real.log_mul hM0.ne' (by positivity),Real.log_pow,Real.log_rpow hx0] at hlogH
  have hn : (Nat.log 2 H:ℝ) ≤ Real.log (H:ℝ) / Real.log 2 := by
    simpa only [Real.logb,Nat.cast_ofNat] using Real.natLog_le_logb H 2
  unfold C
  rw [div_mul_eq_mul_div]
  apply hn.trans
  apply div_le_div_of_nonneg_right _ hl.le
  have hem : 0 ≤ (e:ℝ)*b := by positivity
  have hml := mul_nonneg hm hlog
  linarith only [hem,hml,hlog,hlogH]


private theorem factor_upper (k m θ : ℕ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 1 ≤ X → ∀ V R₀ T : ℕ, (V:ℝ) ≤ X^b → (R₀:ℝ) ≤ X^b →
      (T:ℝ) ≤ X^(a/2) →
      factor k (certificateHeight k m θ V R₀) T ≤ C*X^(3*a/4) := by
  obtain ⟨D,hD,hlog⟩ := log_height_bound k m θ hb
  let A := ((2*(2*k)^2:ℕ):ℝ)
  let B := ((2*k:ℕ):ℝ)
  have hA : 0 ≤ A := Nat.cast_nonneg _
  have hB : 0 ≤ B := Nat.cast_nonneg _
  have h4 : 0<a/4 := by positivity
  refine ⟨1+A+2*D*(1+1/(a/4))*B,by positivity,fun X hX V R₀ T hV hR hT => ?_⟩
  have hx0 := zero_lt_one.trans_le hX
  have hp := Real.one_le_rpow hX h4.le
  have hp' := Real.one_le_rpow hX (by positivity : 0≤a/2)
  have haX := Real.one_le_rpow hX (by positivity : 0≤3*a/4)
  have hL : 1 + Real.log X ≤ (1+1/(a/4))*X^(a/4) := by
    have hh := add_le_add hp (Real.log_le_rpow_div hx0.le h4)
    exact hh.trans_eq (by ring)
  have hLog : (Nat.log 2 (certificateHeight k m θ V R₀) : ℝ) ≤ D*((1+1/(a/4))*X^(a/4)) :=
    (hlog X hX V R₀ hV hR).trans (mul_le_mul_of_nonneg_left hL hD.le)
  have hT' : 1+(T:ℝ) ≤ 2*X^(a/2) := by linarith
  unfold factor
  calc
    _ ≤ (1+A)*X^(3*a/4) + D*((1+1/(a/4))*X^(a/4))*B*(2*X^(a/2)) := by
      apply add_le_add
      · exact (le_add_of_nonneg_left zero_le_one).trans (le_mul_of_one_le_right (by positivity) haX)
      · exact mul_le_mul (mul_le_mul_of_nonneg_right hLog hB) hT' (by positivity) (by positivity)
    _ = _ := by
      have he : X^(3*a/4) = X^(a/4)*X^(a/2) := by rw [← Real.rpow_add hx0]; ring_nf
      rw [he]
      ring

private theorem absorb_factor {k : ℕ} (hk : 1≤k) {a X L D F t : ℝ} (ha : 0<a)
    (hX : 1 ≤ X) (hL : X^a ≤ L) (ht : 1 ≤ t) (htX : t ≤ X^(a/2))
    (hD : 0 < D) (hF : F ≤ D * X^(3*a/4)) :
    F/L ≤ D * t^(-delta (2*k)) := by
  have hx0 := zero_lt_one.trans_le hX
  have ht0 := zero_lt_one.trans_le ht
  have hl := (Real.rpow_pos_of_pos hx0 a).trans_le hL
  have hd0 : 0 < delta (2*k) := by unfold delta; positivity
  have hd : delta (2*k) ≤ 1/2 := by
    unfold delta
    have hkk : (1:ℝ) ≤ k := by exact_mod_cast hk
    apply one_div_le_one_div_of_le (by norm_num)
    push_cast
    linarith
  have hpow : t^(delta (2*k)) ≤ X^(a/4) := by
    apply (Real.rpow_le_rpow ht0.le htX hd0.le).trans
    rw [←Real.rpow_mul hx0.le]
    apply Real.rpow_le_rpow_of_exponent_le hX
    nlinarith
  rw [Real.rpow_neg ht0.le, ←div_eq_mul_inv]
  apply (div_le_div_iff₀ hl (Real.rpow_pos_of_pos ht0 _)).mpr
  calc
    _ ≤ D*X^(3*a/4)*X^(a/4) := mul_le_mul hF hpow (by positivity) (by positivity)
    _ = D*X^a := by rw [mul_assoc,←Real.rpow_add hx0]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left hL hD.le


variable {n k θ : ℕ} {a b : ℝ}

theorem kernel_gcd_saving (hk : 1 ≤ k) (hn : 3*k < n) (hθ : 2 ≤ θ)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 1 ≤ X →
      ∀ (U : Matrix (Fin k) (Fin n) ℤ) (B : Module.Basis (Fin (n-k)) ℤ U.mulVecLin.ker)
        (V R₀ : ℕ), (V:ℝ) ≤ X^b → (R₀:ℝ) ≤ X^b → (∀ i l, |(B i).val l| ≤ (V:ℤ)) →
      ∀ R : Params (n-k) → ℕ, (∀ i, R i ≤ R₀) → (∀ i, X^a ≤ ((2*R i+1:ℕ):ℝ)) →
      ∀ T : ℕ, 1 ≤ T → (T:ℝ) ≤ X^(a/2) →
      let g := fun z : Params (n-k) → ℤ => minorGcd
        (rows (by omega : k ≤ n) θ (kernelColumns U B).col z)
      (((centered R).filter fun z => g z = 0 ∨ T < g z).card:ℝ) ≤
        C * (T:ℝ)^(-delta (2*k)) * (centered R).card := by
  classical
  obtain ⟨K,hK,htail⟩ := kernel_gcd_tail hk hn hθ
  obtain ⟨D,hD,hupper⟩ := factor_upper k (n-k) θ ha hb
  let C := 1 + (K + unionConstant n k * D)
  have hc : 0 ≤ unionConstant n k := by unfold unionConstant; positivity
  have hC : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C, zero_lt_one.trans_le hC, ?_⟩
  intro X hX U B V R₀ hV hR₀ hB R hR hL T hT ht g
  have hp : (1:ℝ) ≤ T := by exact_mod_cast hT
  rcases hX.eq_or_lt with h1|h1
  · rw [← h1,Real.one_rpow] at ht
    rw [le_antisymm ht hp,Real.one_rpow,mul_one]
    exact (Nat.cast_le.mpr (card_le_card (filter_subset ..))).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) hC)
  have hn0 : Nonempty (Params (n-k)) := ⟨.inl ⟨0,by omega⟩⟩
  obtain ⟨j,_,hj⟩ := exists_min_image univ R univ_nonempty
  have hTsmall : T < 2*R j+1 := by
    have hlt : (T:ℝ) < ((2*R j+1:ℕ):ℝ) := ht.trans_lt
      ((Real.rpow_lt_rpow_of_exponent_lt h1 (by linarith : a/2<a)).trans_le (hL j))
    exact_mod_cast hlt
  have H := htail U B V R₀ hB R hR j (fun i => hj i (mem_univ _)) T hT hTsmall
  have H' := absorb_factor hk ha hX (hL j) hp ht hD (hupper X hX V R₀ T hV hR₀ ht)
  apply H.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  calc
    _ ≤ K*(T:ℝ)^(-delta (2*k)) + unionConstant n k * (D * (T:ℝ)^(-delta (2*k))) := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left H' hc)
    _ = (K+unionConstant n k * D) * (T:ℝ)^(-delta (2*k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

private theorem floor_decay {Y d : ℝ} (hY : 1 ≤ Y) (hd : 0 ≤ d) :
    (⌊Y⌋₊:ℝ)^(-d) ≤ (2:ℝ)^d * Y^(-d) := by
  have hY0 := zero_lt_one.trans_le hY
  have hfloor : 1 ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY0.le).mpr (by simpa using hY)
  have hfloor' : (1:ℝ) ≤ ⌊Y⌋₊ := by exact_mod_cast hfloor
  have hlf : Y/2 ≤ (⌊Y⌋₊:ℝ) := by linarith [Nat.lt_floor_add_one Y]
  calc
    _ ≤ (Y/2)^(-d) := Real.rpow_le_rpow_of_nonpos (by positivity) hlf (by linarith)
    _ = _ := by
      rw [Real.div_rpow hY0.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),div_inv_eq_mul]
      ring

theorem kernel_gcd_saving_real (hk : 1 ≤ k) (hn : 3*k < n) (hθ : 2 ≤ θ)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 1 ≤ X →
      ∀ (U : Matrix (Fin k) (Fin n) ℤ) (B : Module.Basis (Fin (n-k)) ℤ U.mulVecLin.ker)
        (V R₀ : ℕ), (V:ℝ) ≤ X^b → (R₀:ℝ) ≤ X^b → (∀ i l, |(B i).val l| ≤ (V:ℤ)) →
      ∀ R : Params (n-k) → ℕ, (∀ i, R i ≤ R₀) → (∀ i, X^a ≤ ((2*R i+1:ℕ):ℝ)) →
      ∀ Y : ℝ, 1 ≤ Y → Y ≤ X^(a/2) →
      let g := fun z : Params (n-k) → ℤ => minorGcd
        (rows (by omega : k ≤ n) θ (kernelColumns U B).col z)
      (((centered R).filter fun z => g z = 0 ∨ Y < (g z:ℝ)).card:ℝ) ≤
        C * Y^(-delta (2*k)) * (centered R).card := by
  obtain ⟨K,hK,h⟩ := kernel_gcd_saving hk hn hθ ha hb
  refine ⟨K * (2:ℝ)^(delta (2*k)), by positivity, ?_⟩
  intro X hX U B V R₀ hV hR₀ hB R hR hL Y hY hYX g
  have hY0 := zero_le_one.trans hY
  have ht : 1 ≤ ⌊Y⌋₊ := (Nat.le_floor_iff hY0).mpr (by simpa using hY)
  have hres := h X hX U B V R₀ hV hR₀ hB R hR hL ⌊Y⌋₊ ht ((Nat.floor_le hY0).trans hYX)
  have he : ((centered R).filter fun z => g z = 0 ∨ Y < (g z:ℝ)) =
      ((centered R).filter fun z => g z = 0 ∨ ⌊Y⌋₊ < g z) := by
    ext z
    simp only [mem_filter,Nat.floor_lt hY0]
  rw [he]
  apply hres.trans
  rw [mul_assoc K ((2:ℝ)^_)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (floor_decay hY
    (show 0 ≤ delta (2*k) by unfold delta; positivity)) hK.le) (Nat.cast_nonneg _)


private theorem threshold_subpower {D : ℝ} (ha : 0 < a) (hD : 0 < D) :
    ∀ᶠ X : ℝ in atTop, ∀ ε : ℝ, Real.exp (-(Real.log X)^((1:ℝ)/3)) ≤ ε →
      ε ≤ 1 → 1 ≤ ε^(-D) ∧ ε^(-D) ≤ X^(a/2) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1:ℝ), ht.eventually_ge_atTop (D/(a/2))] with X hX hi
  change D/(a/2) ≤ (Real.log X)^((2:ℝ)/3) at hi
  have hlog := Real.log_pos hX
  have hh := (div_le_iff₀ (by positivity : (0:ℝ)<a/2)).mp hi
  intro ε he hε
  have he0 := (Real.exp_pos _).trans_le he
  refine ⟨?_,?_⟩
  · simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos he0 hε (neg_nonpos.mpr hD.le)
  · apply (Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) he (neg_nonpos.mpr hD.le)).trans
    rw [← Real.exp_mul,Real.rpow_def_of_pos (zero_lt_one.trans hX),Real.exp_le_exp,neg_mul_neg]
    apply (mul_le_mul_of_nonneg_left hh (show 0 ≤ (Real.log X)^((1:ℝ)/3) by positivity)).trans
    rw [← mul_assoc,← Real.rpow_add hlog,show (1:ℝ)/3 + 2/3 = 1 by norm_num,Real.rpow_one]

theorem kernel_gcd_saving_epsilon (hk : 1 ≤ k) (hn : 3*k < n) (hθ : 2 ≤ θ)
    (ha : 0 < a) (hb : 0 < b) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (U : Matrix (Fin k) (Fin n) ℤ) (B : Module.Basis (Fin (n-k)) ℤ U.mulVecLin.ker)
        (V R₀ : ℕ), (V:ℝ) ≤ X^b → (R₀:ℝ) ≤ X^b → (∀ i l, |(B i).val l| ≤ (V:ℤ)) →
      ∀ R : Params (n-k) → ℕ, (∀ i, R i ≤ R₀) → (∀ i, X^a ≤ ((2*R i+1:ℕ):ℝ)) →
      ∀ ε : ℝ, Real.exp (-(Real.log X)^((1:ℝ)/3)) ≤ ε → ε ≤ 1 →
      let g := fun z : Params (n-k) → ℤ => minorGcd
        (rows (by omega : k ≤ n) θ (kernelColumns U B).col z)
      (((centered R).filter fun z => g z = 0 ∨ ε^(-D) < (g z:ℝ)).card:ℝ) ≤
        C * ε^(D/(16*(k:ℝ))) * (centered R).card := by
  obtain ⟨C,hC,h⟩ := kernel_gcd_saving_real hk hn hθ ha hb
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),threshold_subpower ha hD] with X hX hε
  intro U B V R₀ hV hR₀ hB R hR hL ε he he'
  obtain ⟨ht,ht'⟩ := hε ε he he'
  have he0 := (Real.exp_pos _).trans_le he
  have hres := h X hX U B V R₀ hV hR₀ hB R hR hL _ ht ht'
  have hpow : (-D)*(-delta (2*k)) = D/(16*(k:ℝ)) := by
    rw [neg_mul_neg,delta,Nat.cast_mul,Nat.cast_ofNat]
    ring
  rw [← Real.rpow_mul he0.le,hpow] at hres
  exact hres

end
end MaynardLargeMinor

namespace MaynardReducedKernel

open Finset Module MaynardLattice MaynardReducedBasis MaynardEuclideanLattice
open scoped Classical

noncomputable section

variable {ι κ : Type*} {m : ℕ}

def euclidean : (ι → ℤ) →ₗ[ℤ] EuclideanSpace ℝ ι where
  toFun x := WithLp.toLp 2 (fun i => (x i:ℝ))
  map_add' x y := by ext i; simp
  map_smul' t x := by ext i; simp

theorem euclidean_apply (x : ι → ℤ) (i : ι) : euclidean x i = (x i:ℝ) := rfl

theorem euclidean_injective : Function.Injective (euclidean (ι:=ι)) := by
  intro x y he
  funext i
  have hi := congrArg (fun z : EuclideanSpace ℝ ι => z i) he
  exact_mod_cast (show (x i:ℝ) = (y i:ℝ) from hi)

variable [Fintype ι]

theorem coeff_le (x : ι → ℤ) (i : ι) : |(x i:ℝ)| ≤ ‖euclidean x‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le _ i

theorem euclidean_ge_one {x : ι → ℤ} (hx : x ≠ 0) : 1 ≤ ‖euclidean x‖ := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  exact (show (1:ℝ) ≤ |(x i:ℝ)| by exact_mod_cast Int.one_le_abs hi).trans (coeff_le x i)

private def latticeMap (L : Submodule ℤ (ι → ℤ)) :=
  euclidean.comp L.subtype

private theorem latticeMap_discrete (L : Submodule ℤ (ι → ℤ)) :
    DiscreteTopology (latticeMap L).range := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  refine Metric.isOpen_singleton_iff.mpr ⟨1,zero_lt_one,?_⟩
  intro y hy
  rw [dist_zero_right] at hy
  obtain ⟨x,hx⟩ := y.property
  by_contra hne
  have hx0 : x.val ≠ 0 := by
    intro h
    apply hne
    apply Subtype.ext
    rw [←hx, latticeMap, LinearMap.comp_apply,Submodule.subtype_apply,h,map_zero]
    rfl
  have h := euclidean_ge_one hx0
  change 1 ≤ ‖latticeMap L x‖ at h
  rw [hx] at h
  exact hy.not_ge h

variable {U : Matrix κ ι ℤ}

def basisLength (b : Basis (Fin m) ℤ U.mulVecLin.ker) (i : Fin m) : ℝ :=
  ‖euclidean (b i).val‖

theorem basisLength_ge_one (b : Basis (Fin m) ℤ U.mulVecLin.ker) (i : Fin m) :
    1 ≤ basisLength b i :=
  euclidean_ge_one (fun h => b.ne_zero i (Subtype.ext h))

theorem basisLength_pos (b : Basis (Fin m) ℤ U.mulVecLin.ker) (i : Fin m) :
    0 < basisLength b i := zero_lt_one.trans_le (basisLength_ge_one b i)

theorem covolume_eq_gram (b : Basis (Fin m) ℤ U.mulVecLin.ker) :
    kernelCovolume U b = Real.sqrt (Matrix.gram ℝ (fun i => euclidean (b i).val)).det := by
  change kernelCovolume U b = Real.sqrt (Matrix.gram ℝ (intColumn (kernelColumns U b))).det
  rw [kernelCovolume_eq_sqrt_gram,intColumn_gram,← Int.cast_det]

theorem covolume_le_product (b : Basis (Fin m) ℤ U.mulVecLin.ker) :
    kernelCovolume U b ≤ ∏ i, basisLength b i := by
  rw [covolume_eq_gram]
  exact MaynardGramCoordinates.gram_hadamard (fun i => euclidean (b i).val)

structure IsReduced (b : Basis (Fin m) ℤ U.mulVecLin.ker) : Prop where
  sorted : Monotone (basisLength b)
  shortest : ∀ i : Fin m, i.val = 0 → ∀ x : U.mulVecLin.ker,
    x ≠ 0 → basisLength b i ≤ ‖euclidean x.val‖
  product_le : (∏ i, basisLength b i) ≤ reductionConstant m * kernelCovolume U b
  coordinate : ∀ x : U.mulVecLin.ker, ∀ i, |((b.repr x i:ℤ):ℝ)| * basisLength b i ≤
    reductionConstant m * ‖euclidean x.val‖

theorem exists_reduced_kernel (U : Matrix κ ι ℤ) (hm : finrank ℤ U.mulVecLin.ker = m) :
    ∃ b : Basis (Fin m) ℤ U.mulVecLin.ker, IsReduced b := by
  let L := U.mulVecLin.ker
  let F := latticeMap L
  have hF : Function.Injective F := euclidean_injective.comp Subtype.val_injective
  let e := LinearEquiv.ofInjective F hF
  have hD : DiscreteTopology F.range := latticeMap_discrete L
  have hr : finrank ℤ F.range = m := e.finrank_eq.symm.trans hm
  obtain ⟨c,hc,hc₀,hprod,hcoord⟩ := exists_sorted_reduced_basis F.range hr
  let b := c.map e.symm
  have he (x : L) : (e x).val = euclidean x.val := rfl
  have hg (i : Fin m) : euclidean (b i).val = (c i).val := by
    rw [←he,show b = c.map e.symm from rfl,Basis.map_apply,e.apply_symm_apply]
  have hz (i : Fin m) : basisLength b i = ‖(c i).val‖ := by rw [basisLength,hg]
  refine ⟨b,?_,?_,?_,?_⟩
  · simp_rw [show basisLength b = (fun i => ‖(c i).val‖) from funext hz]
    exact hc
  · intro i hi x hx
    rw [hz,←he]
    exact hc₀ i hi (e x) (fun h => hx (e.injective ((Subtype.ext h).trans (map_zero e).symm)))
  · rw [covolume_eq_gram]
    simp_rw [hz,hg]
    exact hprod
  · intro x i
    have hcoeff : (b.repr x i:ℤ) = c.repr (e x) i := rfl
    rw [hz,hcoeff,←he]
    exact hcoord (e x) i


private theorem abs_le_floor {a : ℤ} {B : ℝ} (h : |(a:ℝ)| ≤ B) : |a| ≤ (⌊B⌋₊:ℤ) := by
  have ha : a.natAbs ≤ ⌊B⌋₊ := Nat.le_floor (by rwa [Nat.cast_natAbs,Int.cast_abs])
  exact (Int.natCast_natAbs a).symm.le.trans (Int.ofNat_le.mpr ha)

def points (U : Matrix κ ι ℤ) (B : ℝ) : Finset (ι → ℤ) :=
  (Fintype.piFinset fun _ : ι => Icc (-(⌊B⌋₊:ℤ)) (⌊B⌋₊:ℤ)).filter
    (fun x => x ∈ U.mulVecLin.ker ∧ ‖euclidean x‖ ≤ B)

theorem mem_points {B : ℝ} {x : ι → ℤ} :
    x ∈ points U B ↔ x ∈ U.mulVecLin.ker ∧ ‖euclidean x‖ ≤ B := by
  rw [points,mem_filter]
  refine ⟨And.right,fun h => ⟨Fintype.mem_piFinset.mpr (fun i => ?_),h⟩⟩
  exact mem_Icc.mpr (abs_le.mp (abs_le_floor ((coeff_le x i).trans h.2)))

def radii (b : Basis (Fin m) ℤ U.mulVecLin.ker) (B : ℝ) (i : Fin m) : ℕ :=
  ⌊reductionConstant m * B / basisLength b i⌋₊

theorem repr_le_radius {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    {B : ℝ} (x : U.mulVecLin.ker) (hx : ‖euclidean x.val‖ ≤ B) (i : Fin m) :
    |b.repr x i| ≤ (radii b B i : ℤ) := by
  apply abs_le_floor
  apply (le_div_iff₀ (basisLength_pos b i)).mpr
  exact (hb.coordinate x i).trans (mul_le_mul_of_nonneg_left hx
    (zero_le_one.trans (reductionConstant_ge_one m)))

def pointCoefficients (b : Basis (Fin m) ℤ U.mulVecLin.ker) {B : ℝ} (x : ↥(points U B)) : Fin m → ℤ :=
  b.equivFun ⟨x.val,(mem_points.mp x.property).1⟩

theorem pointCoefficients_injective (b : Basis (Fin m) ℤ U.mulVecLin.ker) (B : ℝ) :
    Function.Injective (pointCoefficients b (B:=B)) := by
  intro x y he
  exact Subtype.ext (congrArg (fun z : U.mulVecLin.ker => z.val) (b.equivFun.injective he))

theorem pointCoefficients_bound {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    {B : ℝ} (x : ↥(points U B)) (i : Fin m) :
    |pointCoefficients b x i| ≤ (radii b B i:ℤ) :=
  repr_le_radius hb ⟨x.val,(mem_points.mp x.property).1⟩ (mem_points.mp x.property).2 i

theorem reconstruct_point (b : Basis (Fin m) ℤ U.mulVecLin.ker) {B : ℝ} (x : ↥(points U B)) :
    (∑ i, pointCoefficients b x i • (b i).val) = x.val := by
  have h := congrArg Subtype.val (b.sum_repr ⟨x.val,(mem_points.mp x.property).1⟩)
  simpa only [pointCoefficients,Basis.equivFun_apply,Submodule.coe_sum,Submodule.coe_smul_of_tower] using h

theorem points_card_radii {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b) (B : ℝ) :
    (points U B).card ≤ ∏ i, (2*radii b B i + 1) := by
  let S := fun i => Icc (-(radii b B i:ℤ)) (radii b B i:ℤ)
  have hs (i) : (S i).card = 2*radii b B i + 1 := by
    rw [show S i = _ from rfl,Int.card_Icc]
    omega
  calc
    _ = (points U B).attach.card := card_attach.symm
    _ ≤ (Fintype.piFinset S).card := by
      apply card_le_card_of_injOn (pointCoefficients b) _ (pointCoefficients_injective b B).injOn
      intro x _
      exact Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr (abs_le.mp (pointCoefficients_bound hb x i)))
    _ = _ := by rw [Fintype.card_piFinset]; simp only [hs]

theorem side_upper (b : Basis (Fin m) ℤ U.mulVecLin.ker) {B : ℝ} (hB : 0 ≤ B) (i : Fin m) :
    ((2*radii b B i + 1:ℕ):ℝ) ≤ 1 + 2 * reductionConstant m * B / basisLength b i := by
  have hC := zero_le_one.trans (reductionConstant_ge_one m)
  have h := Nat.floor_le (div_nonneg (mul_nonneg hC hB) (basisLength_pos b i).le)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,add_comm]
  apply add_le_add le_rfl
  rw [mul_assoc 2 (reductionConstant m),mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem points_card_product {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    {B : ℝ} (hB : 0 ≤ B) :
    ((points U B).card:ℝ) ≤ ∏ i, (1 + 2 * reductionConstant m * B / basisLength b i) := by
  apply (Nat.cast_le.mpr (points_card_radii hb B)).trans
  rw [Nat.cast_prod]
  exact prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => side_upper b hB i)

theorem points_card_minimum {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    {B L : ℝ} (hB : 0 ≤ B) (hL : 0 < L)
    (hmin : ∀ x : U.mulVecLin.ker, x ≠ 0 → L ≤ ‖euclidean x.val‖) :
    ((points U B).card:ℝ) ≤ (1 + 2 * reductionConstant m * B / L)^m := by
  have hC := zero_le_one.trans (reductionConstant_ge_one m)
  have hbasis (i) : L ≤ basisLength b i := hmin (b i) (b.ne_zero i)
  apply (points_card_product hb hB).trans
  calc
    _ ≤ ∏ _ : Fin m, (1 + 2 * reductionConstant m * B / L) := by
      apply prod_le_prod₀
      · intro i _
        have hp := basisLength_pos b i
        positivity
      · intro i _
        exact add_le_add le_rfl (div_le_div_of_nonneg_left (by positivity) hL (hbasis i))
    _ = _ := by rw [prod_const,card_univ,Fintype.card_fin]

theorem points_card_shortest {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    (hm : 0 < m) {B : ℝ} (hB : 0 ≤ B) :
    ((points U B).card:ℝ) ≤ (1 + 2 * reductionConstant m * B / basisLength b ⟨0,hm⟩)^m :=
  points_card_minimum hb hB (basisLength_pos b _) (hb.shortest _ rfl)

end
end MaynardReducedKernel

namespace MaynardReducedKernel

open Module Finset Filter MaynardReducedBasis MaynardLattice MaynardMinorModel MaynardSplitRows
open MaynardLargeMinor MaynardMinorIndex MaynardDensityTail
open scoped Classical

noncomputable section

variable {n k m θ : ℕ} {U : Matrix (Fin k) (Fin n) ℤ} {a B d X : ℝ}

def pairRadii (b : Basis (Fin m) ℤ U.mulVecLin.ker) (B : ℝ) : Params m → ℕ :=
  Sum.elim (radii b B) (radii b B)

def pairCoefficients (b : Basis (Fin m) ℤ U.mulVecLin.ker)
    (x y : ↥(points U B)) : Params m → ℤ :=
  Sum.elim (pointCoefficients b x) (pointCoefficients b y)

def decode (b : Basis (Fin m) ℤ U.mulVecLin.ker) (z : Params m → ℤ) :
    (Fin n → ℤ) × (Fin n → ℤ) :=
  (∑ i, z (.inl i) • (b i).val, ∑ i, z (.inr i) • (b i).val)

theorem reconstruct_pair (b : Basis (Fin m) ℤ U.mulVecLin.ker) (x y : ↥(points U B)) :
    decode b (pairCoefficients b x y) = (x.val,y.val) :=
  Prod.ext (reconstruct_point b x) (reconstruct_point b y)

theorem pairCoefficients_mem {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    (x y : ↥(points U B)) :
    pairCoefficients b x y ∈ centered (pairRadii b B) := by
  apply mem_centered.mpr
  intro i
  cases i with
  | inl i => exact pointCoefficients_bound hb x i
  | inr i => exact pointCoefficients_bound hb y i

theorem point_pair_transfer {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    (B : ℝ) (P : ((Fin n → ℤ) × (Fin n → ℤ)) → Prop) [DecidablePred P] :
    (((points U B) ×ˢ (points U B)).filter P).card ≤
      ((centered (pairRadii b B)).filter fun z => P (decode b z)).card := by
  apply le_trans _ (card_image_le (f:=decode b))
  apply card_le_card
  rintro ⟨x,y⟩ hxy
  obtain ⟨hp,hP⟩ := mem_filter.mp hxy
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  let X : ↥(points U B) := ⟨x,hx⟩
  let Y : ↥(points U B) := ⟨y,hy⟩
  have he : decode b (pairCoefficients b X Y) = (x,y) := reconstruct_pair b X Y
  refine mem_image.mpr ⟨pairCoefficients b X Y,mem_filter.mpr ⟨pairCoefficients_mem hb X Y,?_⟩,he⟩
  rwa [he]

def pairRows (hkn : k ≤ n) (θ : ℕ) (w : (Fin n → ℤ) × (Fin n → ℤ)) :=
  rawTail hkn (θ:ℤ) (coefficients w.1) (coefficients w.2)

theorem pairRows_decode (hkn : k ≤ n) (θ : ℕ) (b : Basis (Fin m) ℤ U.mulVecLin.ker)
    (z : Params m → ℤ) :
    pairRows hkn θ (decode b z) = rows hkn θ (kernelColumns U b).col z := by
  simp only [rows,Int.cast_id]
  rfl

def badPairs (U : Matrix (Fin k) (Fin n) ℤ) (hkn : k ≤ n) (θ : ℕ) (B T : ℝ) :
    Finset ((Fin n → ℤ) × (Fin n → ℤ)) :=
  ((points U B) ×ˢ (points U B)).filter fun w =>
    minorGcd (pairRows hkn θ w) = 0 ∨ T < (minorGcd (pairRows hkn θ w):ℝ)

theorem badPairs_card {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b)
    (hkn : k ≤ n) (θ : ℕ) (B T : ℝ) :
    let g := fun z : Params m → ℤ => minorGcd (rows hkn θ (kernelColumns U b).col z)
    (badPairs U hkn θ B T).card ≤
      ((centered (pairRadii b B)).filter fun z => g z = 0 ∨ T < (g z:ℝ)).card := by
  intro g
  unfold badPairs
  apply (point_pair_transfer hb B _).trans
  simp only [g,pairRows_decode,le_refl]

def sideConstant (m : ℕ) : ℝ := 1 + 2 * reductionConstant m

theorem sideConstant_pos (m : ℕ) : 0 < sideConstant m := by
  have h := zero_lt_one.trans_le (reductionConstant_ge_one m)
  unfold sideConstant
  positivity

theorem covolume_pos {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b) :
    0 < kernelCovolume U b := by
  have hp : 0 < ∏ i, basisLength b i := prod_pos (fun i _ => basisLength_pos b i)
  exact pos_of_mul_pos_right (hp.trans_le hb.product_le) (zero_le_one.trans (reductionConstant_ge_one _))

theorem radius_upper (b : Basis (Fin m) ℤ U.mulVecLin.ker) (hB : 0 ≤ B)
    (i : Fin m) (hi : basisLength b i ≤ B) :
    ((2*radii b B i + 1:ℕ):ℝ) ≤ sideConstant m * B / basisLength b i := by
  apply (side_upper b hB i).trans
  have hu : 1 ≤ B / basisLength b i := (one_le_div (basisLength_pos b i)).mpr hi
  unfold sideConstant
  rw [add_mul,one_mul,add_div]
  exact add_le_add hu le_rfl

theorem radii_product {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b) (hB : 0 ≤ B)
    (hshort : ∀ i, basisLength b i ≤ B) :
    (∏ i, ((2*radii b B i + 1:ℕ):ℝ)) ≤
      sideConstant m^m * (B^m / kernelCovolume U b) := by
  have hc := sideConstant_pos m
  calc
    _ ≤ ∏ i, (sideConstant m * B / basisLength b i) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => radius_upper b hB i (hshort i))
    _ = (sideConstant m * B)^m / ∏ i, basisLength b i := by
      rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin]
    _ ≤ (sideConstant m * B)^m / kernelCovolume U b :=
      div_le_div_of_nonneg_left (by positivity) (covolume_pos hb) (covolume_le_product b)
    _ = _ := by rw [mul_pow,mul_div_assoc]

theorem pair_box_card {b : Basis (Fin m) ℤ U.mulVecLin.ker} (hb : IsReduced b) (hB : 0 ≤ B)
    (hshort : ∀ i, basisLength b i ≤ B) :
    ((centered (pairRadii b B)).card:ℝ) ≤
      (sideConstant m^m)^2 * (B^m / kernelCovolume U b)^2 := by
  rw [centered_card,Nat.cast_prod,Fintype.prod_sum_type,←mul_pow]
  change (∏ i, ((2*radii b B i + 1:ℕ):ℝ)) * (∏ i, ((2*radii b B i + 1:ℕ):ℝ)) ≤ _
  rw [←pow_two]
  exact pow_le_pow_left₀ (prod_nonneg fun _ _ => Nat.cast_nonneg _) (radii_product hb hB hshort) 2


theorem pair_box_conditions (b : Basis (Fin m) ℤ U.mulVecLin.ker)
    (ha : 0 < a) (hX : reductionConstant m ≤ X) (hB : 0 ≤ B) (hBX : B ≤ X^d)
    (hshort : ∀ i, basisLength b i * X^a ≤ B) :
    (∀ i, basisLength b i ≤ B) ∧
    (∀ i j, |(b i).val j| ≤ (⌊X^(d+1)⌋₊:ℤ)) ∧
    (∀ i, pairRadii b B i ≤ ⌊X^(d+1)⌋₊) ∧
      ∀ i, X^a ≤ ((2*pairRadii b B i+1:ℕ):ℝ) := by
  have hX₁ := (reductionConstant_ge_one m).trans hX
  have hX₀ := zero_lt_one.trans_le hX₁
  have hC := zero_le_one.trans (reductionConstant_ge_one m)
  have hsmall (i : Fin m) : basisLength b i ≤ B :=
    (le_mul_of_one_le_right (basisLength_pos b i).le (Real.one_le_rpow hX₁ ha.le)).trans (hshort i)
  have hlarge : reductionConstant m * B ≤ X^(d+1) := by
    rw [Real.rpow_add_one hX₀.ne',mul_comm]
    exact mul_le_mul hBX hX hC (by positivity)
  have hup (i) : radii b B i ≤ ⌊X^(d+1)⌋₊ :=
    Nat.floor_mono ((div_le_self (by positivity) (basisLength_ge_one b i)).trans hlarge)
  have hlo (i) : X^a ≤ ((2*radii b B i+1:ℕ):ℝ) := by
    have h₁ : X^a ≤ reductionConstant m * B / basisLength b i := by
      rw [le_div_iff₀ (basisLength_pos b i),mul_comm]
      exact (hshort i).trans (le_mul_of_one_le_left hB (reductionConstant_ge_one m))
    have h₂ := h₁.trans_lt (Nat.lt_floor_add_one _)
    unfold radii
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) ⌊reductionConstant m * B / basisLength b i⌋₊]
  refine ⟨hsmall,fun i j => ?_,fun i => ?_,fun i => ?_⟩
  · have hv : |((b i).val j:ℝ)| ≤ X^(d+1) := (coeff_le (b i).val j).trans
      ((hsmall i).trans ((le_mul_of_one_le_left hB (reductionConstant_ge_one m)).trans hlarge))
    have hh := Nat.le_floor (show (((b i).val j).natAbs:ℝ) ≤ X^(d+1) by
      rwa [Nat.cast_natAbs,Int.cast_abs])
    exact (Int.natCast_natAbs _).symm.le.trans (Int.ofNat_le.mpr hh)
  · cases i <;> exact hup _
  · cases i <;> exact hlo _

theorem kernel_pair_saving (hk : 1 ≤ k) (hn : 3*k < n) (hθ : 2 ≤ θ)
    (ha : 0 < a) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, reductionConstant (n-k) ≤ X →
      ∀ (U : Matrix (Fin k) (Fin n) ℤ) (b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker), IsReduced b →
      ∀ B : ℝ, 0 ≤ B → B ≤ X^d → (∀ i, basisLength b i * X^a ≤ B) →
      ∀ T : ℝ, 1 ≤ T → T ≤ X^(a/2) →
      ((badPairs U (by omega : k ≤ n) θ B T).card:ℝ) ≤
        C * T^(-delta (2*k)) * (B^(n-k) / kernelCovolume U b)^2 := by
  obtain ⟨C,hC,h⟩ := kernel_gcd_saving_real hk hn hθ ha (show 0 < d+1 by positivity)
  have hc := sideConstant_pos (n-k)
  refine ⟨C * (sideConstant (n-k)^(n-k))^2,by positivity,?_⟩
  intro X hX U b hb B hB hBX hshort T hT hTX
  have hx := (reductionConstant_ge_one _).trans hX
  obtain ⟨hsmall,hv,hhi,hlo⟩ := pair_box_conditions b ha hX hB hBX hshort
  have hw := Nat.floor_le (show 0 ≤ X^(d+1) by positivity)
  have hs := h X hx U b _ _ hw hw hv (pairRadii b B) hhi hlo T hT hTX
  apply (Nat.cast_le.mpr (badPairs_card hb (by omega : k ≤ n) θ B T)).trans
  apply hs.trans
  exact (mul_le_mul_of_nonneg_left (pair_box_card hb hB hsmall)
    (by positivity : 0 ≤ C*T^(-delta (2*k)))).trans_eq (by ring)

theorem exists_tail_basis (hkn : k ≤ n) (hn : 0 < n)
    (hθ : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) {v : Fin n → ℤ} (hv : v ≠ 0) :
    ∃ b : Basis (Fin (n-k)) ℤ (tailRows hkn (θ:ℤ) v).mulVecLin.ker, IsReduced b := by
  apply exists_reduced_kernel
  rw [tailRows_linear]
  exact (rank_integer_and_rational hn hkn hθ hv).1

theorem tail_pair_saving (hk : 1 ≤ k) (hn : 3*k < n) (hθ : 2 ≤ θ)
    (hirr : ∃ p : ℕ, p.Prime ∧ p ∣ θ ∧ ¬p^2 ∣ θ) (ha : 0 < a) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : Fin n → ℤ, v ≠ 0 →
      let U := tailRows (by omega : k ≤ n) (θ:ℤ) v
      ∃ b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker, IsReduced b ∧
        ∀ X : ℝ, reductionConstant (n-k) ≤ X →
        ∀ B : ℝ, 0 ≤ B → B ≤ X^d → (∀ i, basisLength b i * X^a ≤ B) →
        ∀ T : ℝ, 1 ≤ T → T ≤ X^(a/2) →
          ((badPairs U (by omega : k ≤ n) θ B T).card:ℝ) ≤
            C * T^(-delta (2*k)) * (B^(n-k) / kernelCovolume U b)^2 := by
  obtain ⟨C,hC,h⟩ := kernel_pair_saving hk hn hθ ha hd
  refine ⟨C,hC,fun v hv => ?_⟩
  obtain ⟨b,hb⟩ := exists_tail_basis (by omega : k ≤ n) (by omega) hirr hv
  exact ⟨b,hb,fun X hX => h X hX _ b hb⟩


theorem kernel_pair_saving_epsilon (hk : 1 ≤ k) (hn : 3*k < n) (hθ : 2 ≤ θ)
    (ha : 0 < a) (hd : 0 < d) {D : ℝ} (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop,
      ∀ (U : Matrix (Fin k) (Fin n) ℤ) (b : Basis (Fin (n-k)) ℤ U.mulVecLin.ker), IsReduced b →
      ∀ B : ℝ, 0 ≤ B → B ≤ X^d → (∀ i, basisLength b i * X^a ≤ B) →
      ∀ ε : ℝ, Real.exp (-(Real.log X)^((1:ℝ)/3)) ≤ ε → ε ≤ 1 →
      ((badPairs U (by omega : k ≤ n) θ B (ε^(-D))).card:ℝ) ≤
        C * ε^(D/(16*(k:ℝ))) * (B^(n-k) / kernelCovolume U b)^2 := by
  obtain ⟨C,hC,h⟩ := kernel_gcd_saving_epsilon hk hn hθ ha (show 0 < d+1 by positivity) hD
  have hc := sideConstant_pos (n-k)
  refine ⟨C * (sideConstant (n-k)^(n-k))^2,by positivity,?_⟩
  filter_upwards [h,eventually_ge_atTop (reductionConstant (n-k))] with X hX hX₀
  intro U b hb B hB hBX hshort ε he he'
  have hx := (reductionConstant_ge_one _).trans hX₀
  obtain ⟨hsmall,hv,hhi,hlo⟩ := pair_box_conditions b ha hX₀ hB hBX hshort
  have hw := Nat.floor_le (show 0 ≤ X^(d+1) by positivity)
  have hs := hX U b _ _ hw hw hv (pairRadii b B) hhi hlo ε he he'
  have he0 := (Real.exp_pos _).trans_le he
  apply (Nat.cast_le.mpr (badPairs_card hb (by omega : k ≤ n) θ B (ε^(-D)))).trans
  apply hs.trans
  exact (mul_le_mul_of_nonneg_left (pair_box_card hb hB hsmall)
    (by positivity : 0 ≤ C*ε^(D/(16*(k:ℝ))))).trans_eq (by ring)

end
end MaynardReducedKernel
