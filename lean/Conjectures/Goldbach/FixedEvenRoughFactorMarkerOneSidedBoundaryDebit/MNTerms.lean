import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNBound
open Set MeasureTheory
noncomputable section
namespace MarkerConst.Numeric

def Cert (k : ℕ) (z : ℝ) (p : List ℤ) (w d : ℕ) (l h : ℤ) :=
  Bound k z (d * (area p l h : ℝ) / (den p*w:ℕ))

lemma term0 (k : ℕ) (hk : ((k+1:ℕ):ℝ)*ν ≤ 1-ν) :
    Cert (k+1) (term (k+2) 0 β) (P (k+1)) (W (k+1)) 1 (((k+1:ℕ):ℤ)*16630) 83370 := by
  have hs : Icc (((k+1:ℕ):ℝ)*ν) (1-ν) ⊆ Icc (((k+1:ℕ):ℝ)*ν) 1 :=
    Icc_subset_Icc_right (by linarith [νpos])
  have hi := Bound.integral ((F_cont k).mono hs)
    (show ContinuousOn (G (k+1)) _ from (model_cont _ _).continuousOn)
    (fun s hh => F_bound k s (hs hh))
  have hl : 100000 * (((k+1:ℕ):ℝ)*ν) = ((((k+1:ℕ):ℤ)*16630:ℤ):ℝ) := by
    unfold ν
    push_cast
    ring
  rw [G,model_integral _ _ _ _ hk,span_int _ _ _ _ _ 83370 hl (by norm_num [ν])] at hi
  rw [Cert,term,ite_eq_left rfl,C,Nat.cast_one,one_mul]
  exact hi

lemma terms (k j : ℕ) (b : ℝ) (hj : 1 ≤ j) (hk : j < k)
    (h : ℤ) (hh : 100000 * min b (1-((k-j:ℕ):ℝ)*ν) = h)
    (hl : (j:ℝ)*ν ≤ min b (1-((k-j:ℕ):ℝ)*ν)) :
    Cert k (term k j b) (mixed j (k-j)) (W j*W (k-j)) 100000 (j*16630) h := by
  let Z := Icc ((j:ℝ)*ν) (min b (1-((k-j:ℕ):ℝ)*ν))
  have hk' : 1 ≤ k-j := by omega
  have hs : Z ⊆ Icc ((j:ℝ)*ν) 1 := by
    apply Icc_subset_Icc_right
    exact min_le_of_right_le (sub_le_self _ (νpos.le.trans (low hk')))
  have ht : MapsTo (fun s : ℝ => 1-s) Z (Icc (((k-j:ℕ):ℝ)*ν) 1) := by
    intro s h
    have hu := (le_min_iff.mp h.2).2
    exact ⟨by linarith,sub_le_self _ ((νpos.le.trans (low hj)).trans h.1)⟩
  have hf := ((F_cont' hj).mono hs).mul
    ((F_cont' hk').comp (continuousOn_const.sub continuousOn_id) ht)
  have hg : ContinuousOn (fun s : ℝ => G j s * G (k-j) (1-s)) Z := by
    unfold G
    have h₁ := model_cont (P j) (W j)
    have h₂ := model_cont (P (k-j)) (W (k-j))
    fun_prop
  have hi := Bound.integral hf hg (fun s h =>
    (F_bound' hj (hs h)).mul (F_bound' hk' (ht h)))
  change Bound (j+(k-j)) (∫ s in Z, F j s * F (k-j) (1-s))
    (∫ s in Z, G j s * G (k-j) (1-s)) at hi
  have he : 100000*((j:ℝ)*ν) = ((j*16630:ℤ):ℝ) := by unfold ν;push_cast;ring
  unfold Z at hi
  simp_rw [mixed_eq] at hi
  rw [Nat.add_sub_of_le hk.le,integral_const_mul,model_integral _ _ _ _ hl,
    span_int _ _ _ _ _ _ he hh,← mul_div_assoc] at hi
  rw [Cert,term,ite_eq_right (by omega : j≠0),ite_eq_right (not_le.mpr hk)]
  norm_num only [Nat.cast_ofNat]
  exact hi
end MarkerConst.Numeric
