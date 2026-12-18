import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.GaussianCount
import Conjectures.MathEncyclopedia.LeinsterUnboundedOrder.DyadicLattice

namespace LeinsterLattice

noncomputable section

def sparseIndex (i : ℕ) : ℕ := if i=0 then 0 else 1+(i-1)*30

def sparseVector (i : ℕ) : Plane := evalVector (sparseIndex i)

@[simp] theorem sparseIndex_zero : sparseIndex 0=0 := by simp [sparseIndex]
@[simp] theorem sparseIndex_succ (n : ℕ) : sparseIndex (n+1)=1+n*30 := by simp [sparseIndex]
@[simp] theorem sparseVector_zero : sparseVector 0=base0 := by simp [sparseVector,evalVector_zero,base0]
@[simp] theorem sparseVector_one : sparseVector 1=base1 := by simp [sparseVector,evalVector_one,base1]

theorem sparseIndex_step (i : ℕ) (hi : 1 ≤ i) : sparseIndex (i+1)=sparseIndex i+30 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hi
  simp only [Nat.add_comm 1 n,sparseIndex_succ]
  ring

theorem sparseIndex_mono : Monotone sparseIndex := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases hi : i=0
  · simp [hi]
  · rw [sparseIndex_step i (by omega)]
    omega

theorem degreeX_mono : Monotone degreeX := by
  intro i j hij
  dsimp [degreeX]
  gcongr

theorem degreeY_mono : Monotone degreeY := by
  intro i j hij
  dsimp [degreeY]
  gcongr

def sparseDet (i : ℕ) : ℚ :=
  (sparseVector i).1*(sparseVector (i+1)).2-
  (sparseVector (i+1)).1*(sparseVector i).2

theorem sparseDet_cast (i : ℕ) : (sparseDet i : ℝ)=
    Xcoord (sparseIndex i)*Ycoord (sparseIndex (i+1))-
    Xcoord (sparseIndex (i+1))*Ycoord (sparseIndex i) := by
  dsimp [sparseDet,sparseVector,Xcoord,Ycoord]
  push_cast
  rfl

theorem sparseDet_lower (i : ℕ) :
    (1/32 : ℝ)*2^(2*degreeX (sparseIndex i)) ≤ (sparseDet i : ℝ) := by
  by_cases hi : i=0
  · subst i
    norm_num [sparseDet,base0,base1,degreeX]
  · have hi1 : 1 ≤ i := by omega
    let j := sparseIndex i
    let k := sparseIndex (i+1)
    have hjk : j ≤ k := sparseIndex_mono (by omega)
    have hk : k=j+30 := sparseIndex_step i hi1
    have hr := coordinate_ratio_halves j
    rw [← hk] at hr
    have hYj := Ycoord_pos j
    have hYk := Ycoord_pos k
    have hd : Xcoord j*Ycoord k/2 ≤ Xcoord j*Ycoord k-Xcoord k*Ycoord j := by
      have h := (div_le_div_iff₀ hYk (show (0 : ℝ)<2*Ycoord j by positivity)).mp hr
      nlinarith only [h]
    have hX := (Xcoord_bounds j).1
    have hY := (Ycoord_bounds k).1
    have hdeg : degreeX j ≤ degreeY k := by
      rw [degreeY_eq]
      exact le_trans (degreeX_mono hjk) (by omega)
    have hp : (2 : ℝ)^(degreeX j) ≤ 2^(degreeY k) := by gcongr; norm_num
    have hY' : (1/4 : ℝ)*2^(degreeX j) ≤ Ycoord k := le_trans (by nlinarith only [hp]) hY
    have hm := mul_le_mul hX hY' (by positivity) (le_of_lt (Xcoord_pos j))
    rw [sparseDet_cast]
    change (1/32 : ℝ)*2^(2*degreeX j) ≤ Xcoord j*Ycoord k-Xcoord k*Ycoord j
    have hs : (2 : ℝ)^(2*degreeX j)=((2 : ℝ)^degreeX j)^2 := by rw [Nat.mul_comm,pow_mul]
    rw [hs]
    nlinarith only [hd,hm]

theorem sparseDet_pos (i : ℕ) : (0 : ℚ)<sparseDet i := by
  have h : (0 : ℝ)<(sparseDet i : ℝ) := lt_of_lt_of_le (by positivity) (sparseDet_lower i)
  exact_mod_cast h


end
end LeinsterLattice

namespace LeinsterLattice
noncomputable section

theorem degree_window_bound (j J : ℕ) (hj : j ≤ J) (hJ : 60 ≤ J) :
    2*degreeY (j+60)+16 ≤ 2*degreeX j+1000*J := by
  have hX : j^2 < 4*(degreeX j+1) := by dsimp [degreeX]; omega
  have hY : 4*degreeY (j+60) ≤ (j+61)^2 := by
    rw [show j+61=j+60+1 by omega]
    dsimp [degreeY]
    omega
  have hs : (j+61)^2=j^2+122*j+3721 := by ring
  omega

theorem sparseIndex_two_step (i : ℕ) : sparseIndex (i+2) ≤ sparseIndex i+60 := by
  by_cases hi : i=0
  · subst i
    norm_num [sparseIndex]
  · rw [show i+2=(i+1)+1 by omega,sparseIndex_step (i+1) (by omega),sparseIndex_step i (by omega)]

theorem rational_basis_coordinates (u v t : Plane)
    (hd : u.1*v.2-v.1*u.2 ≠ 0) :
    ∃ A B : ℚ, t=A • v+B • u ∧
      A=(u.1*t.2-t.1*u.2)/(u.1*v.2-v.1*u.2) ∧
      B=(t.1*v.2-v.1*t.2)/(u.1*v.2-v.1*u.2) := by
  let D := u.1*v.2-v.1*u.2
  have hD : D ≠ 0 := hd
  refine ⟨(u.1*t.2-t.1*u.2)/D,(t.1*v.2-v.1*t.2)/D,?_,rfl,rfl⟩
  apply Prod.ext
  · change t.1=(u.1*t.2-t.1*u.2)/D*v.1+(t.1*v.2-v.1*t.2)/D*u.1
    field_simp [hD]
    dsimp [D]
    ring
  · change t.2=(u.1*t.2-t.1*u.2)/D*v.2+(t.1*v.2-v.1*t.2)/D*u.2
    field_simp [hD]
    dsimp [D]
    ring

theorem cramer_coefficients_bound (u v t : Plane) (U D : ℚ)
    (hU : 0 ≤ U) (hD : 0 < D) (hdet : D ≤ u.1*v.2-v.1*u.2)
    (hu : |u.1| ≤ U ∧ |u.2| ≤ U) (hv : |v.1| ≤ U ∧ |v.2| ≤ U)
    (ht : |t.1| ≤ U ∧ |t.2| ≤ U) :
    ∃ A B : ℚ, t=A • v+B • u ∧ |A| ≤ 2*U^2/D ∧ |B| ≤ 2*U^2/D := by
  have hdet0 : 0 < u.1*v.2-v.1*u.2 := lt_of_lt_of_le hD hdet
  obtain ⟨A,B,hAB,hA,hB⟩ := rational_basis_coordinates u v t (ne_of_gt hdet0)
  refine ⟨A,B,hAB,?_,?_⟩
  · rw [hA,abs_div,abs_of_pos hdet0]
    apply (div_le_iff₀ hdet0).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hD).mpr
    have hp1 := mul_le_mul hu.1 ht.2 (abs_nonneg _) hU
    have hp2 := mul_le_mul ht.1 hu.2 (abs_nonneg _) hU
    have hn := abs_sub (u.1*t.2) (t.1*u.2)
    rw [abs_mul,abs_mul] at hn
    have hnum : |u.1*t.2-t.1*u.2| ≤ 2*U^2 := by nlinarith only [hp1,hp2,hn]
    calc
      |u.1*t.2-t.1*u.2| * D ≤ (2*U^2)* D := mul_le_mul_of_nonneg_right hnum (le_of_lt hD)
      _ ≤ (2*U^2)*(u.1*v.2-v.1*u.2) := mul_le_mul_of_nonneg_left hdet (by positivity)
      _ = _ := by ring
  · rw [hB,abs_div,abs_of_pos hdet0]
    apply (div_le_iff₀ hdet0).mpr
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hD).mpr
    have hp1 := mul_le_mul ht.1 hv.2 (abs_nonneg _) hU
    have hp2 := mul_le_mul hv.1 ht.2 (abs_nonneg _) hU
    have hn := abs_sub (t.1*v.2) (v.1*t.2)
    rw [abs_mul,abs_mul] at hn
    have hnum : |t.1*v.2-v.1*t.2| ≤ 2*U^2 := by nlinarith only [hp1,hp2,hn]
    calc
      |t.1*v.2-v.1*t.2| * D ≤ (2*U^2)* D := mul_le_mul_of_nonneg_right hnum (le_of_lt hD)
      _ ≤ (2*U^2)*(u.1*v.2-v.1*u.2) := mul_le_mul_of_nonneg_left hdet (by positivity)
      _ = _ := by ring

end
end LeinsterLattice

namespace LeinsterLattice
noncomputable section

def windowSize (j : ℕ) : ℚ := 32*2^(degreeY (j+60))
def detSize (j : ℕ) : ℚ := (1/32)*2^(2*degreeX j)
def transitionBound (J : ℕ) : ℚ := 2^(1000*J)
def roundingBound (J : ℕ) : ℚ := 2^(1031*J)

theorem windowSize_nonneg (j : ℕ) : 0 ≤ windowSize j := by dsimp [windowSize]; positivity

theorem detSize_pos (j : ℕ) : 0 < detSize j := by dsimp [detSize]; positivity

theorem vector_window_bounds (r j : ℕ) (hr : r ≤ j+60) :
    |(evalVector r).1| ≤ windowSize j ∧ |(evalVector r).2| ≤ windowSize j := by
  have hX := (Xcoord_bounds r).2
  have hY := (Ycoord_bounds r).2
  have hdx : degreeX r ≤ degreeY (j+60) := by
    rw [degreeY_eq]
    exact le_trans (degreeX_mono hr) (by omega)
  have hdy := degreeY_mono hr
  have hpx : (2 : ℝ)^degreeX r ≤ 2^degreeY (j+60) := by gcongr; norm_num
  have hpy : (2 : ℝ)^degreeY r ≤ 2^degreeY (j+60) := by gcongr; norm_num
  have hx0 : (0 : ℚ) ≤ (evalVector r).1 := by
    have h := le_of_lt (Xcoord_pos r)
    dsimp [Xcoord] at h
    exact_mod_cast h
  have hy0 : (0 : ℚ) ≤ (evalVector r).2 := by
    have h := le_of_lt (Ycoord_pos r)
    dsimp [Ycoord] at h
    exact_mod_cast h
  rw [abs_of_nonneg hx0,abs_of_nonneg hy0]
  dsimp [windowSize]
  constructor
  · have h : Xcoord r ≤ 32*(2 : ℝ)^degreeY (j+60) := le_trans hX (by nlinarith only [hpx])
    dsimp [Xcoord] at h
    exact_mod_cast h
  · have h : Ycoord r ≤ 32*(2 : ℝ)^degreeY (j+60) := le_trans hY (by nlinarith only [hpy])
    dsimp [Ycoord] at h
    exact_mod_cast h

theorem cramer_window_bound (j J : ℕ) (hj : j ≤ J) (hJ : 60 ≤ J) :
    2*(windowSize j)^2/detSize j ≤ transitionBound J := by
  have hd := degree_window_bound j J hj hJ
  have hp : (2 : ℚ)^(2*degreeY (j+60)+16) ≤
      (2 : ℚ)^(2*degreeX j+1000*J) := by gcongr; norm_num
  dsimp [windowSize,detSize,transitionBound]
  apply (div_le_iff₀ (show (0 : ℚ)<(1/32)*2^(2*degreeX j) by positivity)).mpr
  rw [pow_add,pow_add] at hp
  rw [mul_pow,← pow_mul,show degreeY (j+60)*2=2*degreeY (j+60) by omega]
  norm_num at hp
  nlinarith only [hp]

theorem sparse_pair_coordinates (i J : ℕ) (hi : sparseIndex i ≤ J) (hJ : 60 ≤ J)
    (t : Plane) (ht : |t.1| ≤ windowSize (sparseIndex i) ∧ |t.2| ≤ windowSize (sparseIndex i)) :
    ∃ A B : ℚ, t=A • sparseVector (i+1)+B • sparseVector i ∧
      |A| ≤ transitionBound J ∧ |B| ≤ transitionBound J := by
  have hu := vector_window_bounds (sparseIndex i) (sparseIndex i) (by omega)
  have hv := vector_window_bounds (sparseIndex (i+1)) (sparseIndex i)
    (le_trans (sparseIndex_mono (show i+1 ≤ i+2 by omega)) (sparseIndex_two_step i))
  have hdet : detSize (sparseIndex i) ≤ (sparseVector i).1*(sparseVector (i+1)).2-
      (sparseVector (i+1)).1*(sparseVector i).2 := by
    change detSize (sparseIndex i) ≤ sparseDet i
    dsimp [detSize]
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact sparseDet_lower i
  obtain ⟨A,B,hAB,hA,hB⟩ := cramer_coefficients_bound (sparseVector i) (sparseVector (i+1)) t
    (windowSize (sparseIndex i)) (detSize (sparseIndex i))
    (windowSize_nonneg _) (detSize_pos _) hdet hu hv ht
  exact ⟨A,B,hAB,le_trans hA (cramer_window_bound _ _ hi hJ),le_trans hB (cramer_window_bound _ _ hi hJ)⟩

end
end LeinsterLattice

namespace LeinsterLattice
noncomputable section

theorem sparseVector_odd (n : ℕ) : ∃ N W : ℤ, Odd N ∧
    (sparseVector (n+2)).1=(N : ℚ)/2^(level 30 (n+2)) ∧
    (sparseVector (n+2)).2=(W : ℚ) := by
  let j := sparseIndex (n+2)
  refine ⟨(phi j 4 : ℤ),(phi j 2 : ℤ),?_,?_,?_⟩
  · exact_mod_cast phi_odd j 4 (by decide)
  · have hj : j+1=level 30 (n+2) := by
      change sparseIndex (n+2)+1=2+((n+2)-1)*30
      rw [show n+2=(n+1)+1 by omega,sparseIndex_succ]
      omega
    change (phi j 4 : ℚ)/2^(j+1)=((phi j 4 : ℤ) : ℚ)/2^(level 30 (n+2))
    rw [hj]
    simp
  · simp [sparseVector,evalVector,j]

theorem integral_dyadic (e : ℕ) (x y : ℤ) : Dyadic e ((x : ℚ),(y : ℚ)) := by
  refine ⟨⟨x*(2 : ℤ)^e,?_⟩,⟨y,rfl⟩⟩
  push_cast
  field_simp

def lastSparse (J : ℕ) : ℕ := 1+(J-1)/30

theorem lastSparse_bounds (J : ℕ) (hJ : 60 ≤ J) :
    2 ≤ lastSparse J ∧ sparseIndex (lastSparse J) ≤ J ∧
      J < sparseIndex (lastSparse J)+30 := by
  dsimp [lastSparse]
  rw [Nat.add_comm 1 _,sparseIndex_succ]
  omega

theorem roundingBound_large (J : ℕ) (hJ : 1 ≤ J) :
    (2 : ℚ)^30*transitionBound J ≤ roundingBound J ∧
      transitionBound J ≤ roundingBound J ∧ (2 : ℚ)^30 ≤ roundingBound J := by
  dsimp [transitionBound,roundingBound]
  rw [← pow_add]
  constructor
  · gcongr
    norm_num
    omega
  constructor <;> gcongr <;> norm_num <;> omega

theorem final_rounding_bound (J : ℕ) (hJ : 1 ≤ J) :
    roundingBound J+2^30*transitionBound J+(2 : ℚ)^30 ≤ (2 : ℚ)^(2000*J) := by
  have hb := roundingBound_large J hJ
  calc
    _ ≤ 4*roundingBound J := by
      have h0 : 0 ≤ roundingBound J := by dsimp [roundingBound]; positivity
      nlinarith only [hb.1,hb.2.2,h0]
    _ = (2 : ℚ)^(1031*J+2) := by rw [pow_add]; norm_num; dsimp [roundingBound]; ring
    _ ≤ _ := by gcongr; norm_num; omega

end
end LeinsterLattice

namespace LeinsterLattice
noncomputable section

theorem sparse_transitions (J N : ℕ) (hJ : 60 ≤ J) (hN : sparseIndex (N+1) ≤ J) :
    ∃ α β : ℕ → ℚ, (∀ i, i < N → sparseVector (i+2)=α i • sparseVector (i+1)+β i • sparseVector i) ∧
      (∀ i, i < N → |α i| ≤ transitionBound J) ∧
      (∀ i, i < N → |β i| ≤ transitionBound J) := by
  classical
  have hc : ∀ i : Fin N, ∃ A B : ℚ,
      sparseVector (i+2)=A • sparseVector (i+1)+B • sparseVector i ∧
      |A| ≤ transitionBound J ∧ |B| ≤ transitionBound J := by
    intro i
    have hiJ : sparseIndex i ≤ J := le_trans (sparseIndex_mono (by omega)) hN
    have ht := vector_window_bounds (sparseIndex (i+2)) (sparseIndex i) (sparseIndex_two_step i)
    exact sparse_pair_coordinates i J hiJ hJ (sparseVector (i+2)) ht
  choose a b hab ha hb using hc
  let α : ℕ → ℚ := fun i => if hi : i < N then a ⟨i,hi⟩ else 0
  let β : ℕ → ℚ := fun i => if hi : i < N then b ⟨i,hi⟩ else 0
  refine ⟨α,β,?_,?_,?_⟩
  · intro i hi
    simpa only [α,β,dite_eq_left hi] using hab ⟨i,hi⟩
  · intro i hi
    simpa only [α,dite_eq_left hi] using ha ⟨i,hi⟩
  · intro i hi
    simpa only [β,dite_eq_left hi] using hb ⟨i,hi⟩

theorem initial_window_bounds (J : ℕ) (hJ : 60 ≤ J) (x y : ℤ)
    (hx : |(x : ℚ)| ≤ (2 : ℚ)^(degreeX J+1))
    (hy : |(y : ℚ)| ≤ (2 : ℚ)^(degreeX J+1)) :
    |(x : ℚ)| ≤ windowSize (sparseIndex (lastSparse J-1)) ∧
      |(y : ℚ)| ≤ windowSize (sparseIndex (lastSparse J-1)) := by
  have hs := lastSparse_bounds J hJ
  have hstep := sparseIndex_step (lastSparse J-1) (by omega)
  rw [show lastSparse J-1+1=lastSparse J by omega] at hstep
  have hj : J ≤ sparseIndex (lastSparse J-1)+60 := by omega
  have hd : degreeX J ≤ degreeY (sparseIndex (lastSparse J-1)+60) := by
    rw [degreeY_eq]
    exact le_trans (degreeX_mono hj) (by omega)
  have hp : (2 : ℚ)^degreeX J ≤ 2^degreeY (sparseIndex (lastSparse J-1)+60) := by gcongr; norm_num
  have hw : (2 : ℚ)^(degreeX J+1) ≤ windowSize (sparseIndex (lastSparse J-1)) := by
    dsimp [windowSize]
    rw [pow_succ]
    have hp0 : (0 : ℚ) ≤ 2^degreeY (sparseIndex (lastSparse J-1)+60) := by positivity
    nlinarith only [hp,hp0]
  exact ⟨le_trans hx hw,le_trans hy hw⟩

theorem bounded_sparse_expansion (J : ℕ) (hJ : 60 ≤ J) (x y : ℤ)
    (hx : |(x : ℚ)| ≤ (2 : ℚ)^(degreeX J+1))
    (hy : |(y : ℚ)| ≤ (2 : ℚ)^(degreeX J+1)) :
    ∃ a : Fin (lastSparse J+1) → ℤ,
      ((x : ℚ),(y : ℚ))=∑ i, (a i : ℚ) • sparseVector i ∧
      ∀ i, |(a i : ℚ)| ≤ (2 : ℚ)^(2000*J) := by
  let s := lastSparse J
  let N := s-1
  have hs := lastSparse_bounds J hJ
  have hN : N+1=s := by dsimp [N,s]; omega
  have hsJ : sparseIndex s ≤ J := hs.2.1
  obtain ⟨α,β,hrec,hα,hβ⟩ := sparse_transitions J N hJ (by rw [hN]; exact hsJ)
  have ht := initial_window_bounds J hJ x y hx hy
  obtain ⟨A,B,hAB,hA,hB⟩ := sparse_pair_coordinates N J
    (le_trans (sparseIndex_mono (show N ≤ s by dsimp [N]; omega)) hsJ) hJ ((x : ℚ),(y : ℚ)) ht
  have hrb := roundingBound_large J (by omega)
  have hL0 : 0 ≤ (2 : ℚ)^30*transitionBound J := by dsimp [transitionBound]; positivity
  have hA' : |A| ≤ roundingBound J+(2 : ℚ)^30*transitionBound J := by linarith only [hA,hrb.2.1,hL0]
  have hB' : |B| ≤ roundingBound J := le_trans hB hrb.2.1
  have hdy : Dyadic (level 30 (N+1)) ((x : ℚ),(y : ℚ)) := integral_dyadic _ x y
  obtain ⟨a,ha,hbound⟩ := bounded_rounding_expansion_finite 30 N sparseVector
    sparseVector_zero sparseVector_one α β (fun n _ => sparseVector_odd n) hrec
    (transitionBound J) (roundingBound J) (by dsimp [transitionBound]; positivity)
    hrb.1 hα hβ N (le_refl _) ((x : ℚ),(y : ℚ)) A B hdy hAB hA' hB'
  have hex : ∃ a : Fin (N+2) → ℤ,
      ((x : ℚ),(y : ℚ))=∑ i, (a i : ℚ) • sparseVector i ∧
      ∀ i, |(a i : ℚ)| ≤ (2 : ℚ)^(2000*J) := by
    refine ⟨a,ha,?_⟩
    intro i
    exact le_trans (hbound i) (final_rounding_bound J (by omega))
  have hsize : N+2=lastSparse J+1 := by dsimp [N,s]; omega
  exact Eq.mp (congrArg (fun k : ℕ => ∃ a : Fin k → ℤ,
    ((x : ℚ),(y : ℚ))=∑ i, (a i : ℚ) • sparseVector i ∧
    ∀ i, |(a i : ℚ)| ≤ (2 : ℚ)^(2000*J)) hsize) hex

end
end LeinsterLattice

namespace LeinsterLattice
noncomputable section

theorem sparseIndex_strictMono : StrictMono sparseIndex := by
  apply strictMono_nat_of_lt_succ
  intro i
  by_cases hi : i=0
  · subst i
    norm_num [sparseIndex]
  · rw [sparseIndex_step i (by omega)]
    omega

theorem extend_sparse_expansion (J s : ℕ) (hs : sparseIndex s ≤ J)
    (a : Fin (s+1) → ℤ) (R : ℚ) (hR : 0 ≤ R) (ha : ∀ i, |(a i : ℚ)| ≤ R) :
    ∃ b : Fin (J+1) → ℤ,
      (∑ i, (a i : ℚ) • sparseVector i)=(∑ j, (b j : ℚ) • evalVector j) ∧
      ∀ j, |(b j : ℚ)| ≤ R := by
  classical
  let b : Fin (J+1) → ℤ := fun j => ∑ i : Fin (s+1), if sparseIndex i=j then a i else 0
  have hb : ∀ j : Fin (J+1), b j=0 ∨ ∃ i, b j=a i := by
    intro j
    by_cases he : ∃ i : Fin (s+1), sparseIndex i=j
    · obtain ⟨i,hi⟩ := he
      right
      refine ⟨i,?_⟩
      dsimp [b]
      rw [Finset.sum_eq_single i]
      · simp [hi]
      · intro k hk hki
        have hneq : sparseIndex k ≠ j := by
          intro hk'
          have hki' : k=i := Fin.ext (sparseIndex_strictMono.injective (hk'.trans hi.symm))
          exact hki hki'
        simp [hneq]
      · simp
    · left
      dsimp [b]
      apply Finset.sum_eq_zero
      intro i hi
      have hneq : sparseIndex i ≠ j := by intro h; exact he ⟨i,h⟩
      simp [hneq]
  refine ⟨b,?_,?_⟩
  · symm
    calc
      (∑ j : Fin (J+1), (b j : ℚ) • evalVector j) =
          ∑ j : Fin (J+1), ∑ i : Fin (s+1),
            if sparseIndex i=j then (a i : ℚ) • evalVector j else 0 := by
        apply Finset.sum_congr rfl
        intro j hj
        dsimp [b]
        push_cast
        rw [Finset.sum_smul]
        apply Finset.sum_congr rfl
        intro i hi
        split <;> simp_all
      _ = ∑ i : Fin (s+1), ∑ j : Fin (J+1),
            if sparseIndex i=j then (a i : ℚ) • evalVector j else 0 := Finset.sum_comm
      _ = ∑ i : Fin (s+1), (a i : ℚ) • sparseVector i := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiJ : sparseIndex i ≤ J := le_trans (sparseIndex_mono (by omega)) hs
        let ji : Fin (J+1) := ⟨sparseIndex i,by omega⟩
        rw [Finset.sum_eq_single ji]
        · simp [ji,sparseVector]
        · intro k hk hki
          have hneq : sparseIndex i ≠ k := by
            intro heq
            have hki' : k=ji := Fin.ext heq.symm
            exact hki hki'
          simp [hneq]
        · simp
  · intro j
    rcases hb j with h0|⟨i,hi⟩
    · simpa only [h0,Int.cast_zero,abs_zero] using hR
    · rw [hi]
      exact ha i

theorem lattice_lemma_5_1 (J : ℕ) (hJ : 60 ≤ J) (x y : ℤ)
    (hx : |(x : ℚ)| ≤ (2 : ℚ)^(J^2/4+1))
    (hy : |(y : ℚ)| ≤ (2 : ℚ)^(J^2/4+1)) :
    ∃ a : Fin (J+1) → ℤ,
      ((x : ℚ),(y : ℚ))=∑ j, (a j : ℚ) • evalVector j ∧
      ∀ j, |(a j : ℚ)| ≤ (2 : ℚ)^(2000*J) := by
  obtain ⟨a,ha,hbound⟩ := bounded_sparse_expansion J hJ x y hx hy
  obtain ⟨b,hb,hbb⟩ := extend_sparse_expansion J (lastSparse J) (lastSparse_bounds J hJ).2.1
    a ((2 : ℚ)^(2000*J)) (by positivity) hbound
  exact ⟨b,ha.trans hb,hbb⟩

end
end LeinsterLattice

namespace LeinsterLattice
noncomputable section

def realEvalVector (j : ℕ) : ℝ × ℝ := ((evalVector j).1,(evalVector j).2)

theorem square_rpow_bound (J : ℕ) :
    (2 : ℝ)^((J : ℝ)^2/4) ≤ (2 : ℝ)^(J^2/4+1) := by
  have hd : J^2 < 4*(J^2/4+1) := by omega
  have hdR : (J : ℝ)^2 < 4*((J^2/4+1 : ℕ) : ℝ) := by exact_mod_cast hd
  have he : (J : ℝ)^2/4 ≤ ((J^2/4+1 : ℕ) : ℝ) := by linarith only [hdR]
  have hp := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num) he
  simpa only [Real.rpow_natCast] using hp

theorem lattice_lemma_5_1_real (J : ℕ) (hJ : 60 ≤ J) (x y : ℤ)
    (hx : |(x : ℝ)| ≤ (2 : ℝ)^((J : ℝ)^2/4))
    (hy : |(y : ℝ)| ≤ (2 : ℝ)^((J : ℝ)^2/4)) :
    ∃ a : Fin (J+1) → ℤ,
      ((x : ℝ),(y : ℝ))=∑ j, (a j : ℝ) • realEvalVector j ∧
      ∀ j, |(a j : ℝ)| ≤ (2 : ℝ)^(2000*J) := by
  have hxQ : |(x : ℚ)| ≤ (2 : ℚ)^(J^2/4+1) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact le_trans hx (square_rpow_bound J)
  have hyQ : |(y : ℚ)| ≤ (2 : ℚ)^(J^2/4+1) := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    exact le_trans hy (square_rpow_bound J)
  obtain ⟨a,ha,hbound⟩ := lattice_lemma_5_1 J hJ x y hxQ hyQ
  let f : Plane →+ ℝ × ℝ :=
    { toFun := fun z => ((z.1 : ℝ),(z.2 : ℝ))
      map_zero' := by simp
      map_add' := by intro z w; ext <;> simp }
  refine ⟨a,?_,?_⟩
  · have hf := congrArg f ha
    rw [map_sum] at hf
    simpa [f,realEvalVector,smul_eq_mul] using hf
  · intro j
    exact_mod_cast hbound j

end
end LeinsterLattice
