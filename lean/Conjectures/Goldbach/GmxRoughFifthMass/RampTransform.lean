import Conjectures.Goldbach.GmxRoughFifthMass.Ramp

/-! Exact transform of the log-linear cutoff. -/
noncomputable section
namespace Conjectures.Goldbach.GmxRoughFifthMass.Ramp
open MeasureTheory

def atom (s : ℂ) (r L x : ℝ) := Complex.exp ((s+(r:ℂ))*(x:ℂ) - (r:ℂ)*L)

def err (s : ℂ) (r L : ℝ) :=
  (atom s r L (1/2) - atom s r L (1/3)) / (s+(r:ℂ))^2

lemma atom_deriv (s : ℂ) (r L x : ℝ) :
    HasDerivAt (atom s r L) (atom s r L x * (s+(r:ℂ))) x := by
  have h : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
  have h2 : HasDerivAt (fun u : ℝ => (s+(r:ℂ))*(u:ℂ)-(r:ℂ)*L) (s+(r:ℂ)) x := by
    simpa using (h.const_mul (s+(r:ℂ))).sub_const ((r:ℂ)*L)
  exact h2.cexp

lemma line_int (s : ℂ) (r L : ℝ) (hw : s+(r:ℂ) ≠ 0) :
    (∫ x in (1/3:ℝ)..1/2, (6*(x:ℂ)-2)*atom s r L x) =
      atom s r L (1/2)/(s+(r:ℂ)) - 6*err s r L := by
  let w := s+(r:ℂ)
  have hw' : w ≠ 0 := hw
  let P := fun x : ℝ => (((6*(x:ℂ)-2)/w - 6/w^2) * atom s r L x)
  have hd : ∀ x ∈ Set.uIcc (1/3:ℝ) (1/2), HasDerivAt P ((6*(x:ℂ)-2)*atom s r L x) x := by
    intro x _
    have hc : HasDerivAt (fun u : ℝ => (u:ℂ)) 1 x := Complex.ofRealCLM.hasDerivAt
    have hp : HasDerivAt (fun u : ℝ => (6*(u:ℂ)-2)/w - 6/w^2) (6/w) x := by
      simpa using ((((hc.const_mul 6).sub_const 2).div_const w).sub_const (6/w^2))
    have ha : HasDerivAt (atom s r L) (atom s r L x * w) x := atom_deriv s r L x
    convert hp.mul ha using 1
    field_simp
    ring
  have hint : Continuous (fun x : ℝ => (6*(x:ℂ)-2)*atom s r L x) := by
    unfold atom
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hint.intervalIntegrable _ _)]
  dsimp only [P,err,w]
  push_cast
  ring

lemma full_int (s : ℂ) (r L : ℝ) (hw : s+(r:ℂ) ≠ 0) :
    (∫ x in (1/2:ℝ)..L, atom s r L x) =
      Complex.exp (s*L)/(s+(r:ℂ)) - atom s r L (1/2)/(s+(r:ℂ)) := by
  have hd : ∀ x ∈ Set.uIcc (1/2:ℝ) L,
      HasDerivAt (fun x => atom s r L x / (s+(r:ℂ))) (atom s r L x) x := by
    intro x _
    simpa only [mul_div_cancel_right₀ _ hw] using (atom_deriv s r L x).div_const (s+(r:ℂ))
  have hc : Continuous (atom s r L) := by unfold atom; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable _ _)]
  have he : atom s r L L = Complex.exp (s*L) := by unfold atom; congr 1; ring
  rw [he]

lemma cut_cont (s : ℂ) (r L : ℝ) :
    Continuous (fun x : ℝ => (cut x : ℂ)*atom s r L x) := by
  unfold cut atom
  fun_prop

lemma cut_int (s : ℂ) (r L : ℝ) (hw : s+(r:ℂ) ≠ 0) (hl : 1/2 ≤ L) :
    (∫ x in (1/3:ℝ)..L, (cut x:ℂ)*atom s r L x) =
      Complex.exp (s*L)/(s+(r:ℂ)) - 6*err s r L := by
  have hc := cut_cont s r L
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (1/3) (1/2)) (hc.intervalIntegrable (1/2) L)]
  have h1 : (∫ x in (1/3:ℝ)..1/2, (cut x:ℂ)*atom s r L x) =
      ∫ x in (1/3:ℝ)..1/2, (6*(x:ℂ)-2)*atom s r L x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (1:ℝ)/3 ≤ 1/2)] at hx
    dsimp only
    rw [cut,min_eq_left (by linarith [hx.2])]
    push_cast
    rfl
  have h2 : (∫ x in (1/2:ℝ)..L, (cut x:ℂ)*atom s r L x) =
      ∫ x in (1/2:ℝ)..L, atom s r L x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le hl] at hx
    dsimp only
    rw [cut,min_eq_right (by linarith [hx.1]),Complex.ofReal_one,one_mul]
  rw [h1,h2,line_int _ _ _ hw,full_int _ _ _ hw]
  ring

lemma atom_eq (s : ℂ) (r L x : ℝ) :
    ((Real.exp (r*(x-L)) : ℝ):ℂ) * Complex.exp (s*x) = atom s r L x := by
  rw [Complex.ofReal_exp,← Complex.exp_add,atom]
  push_cast
  congr 1
  ring

theorem lap_eq (s : ℂ) {L : ℝ} (hs : 1/2 ≤ s.re) (hl : 1/2 ≤ L) :
    Box.lap (raw L) s = Complex.exp (s*L) * mellin s -
      (198/25:ℂ)*(err s (1/5) L - err s (61/5) L) := by
  have ha : s+((1/5:ℝ):ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have hb : s+((61/5:ℝ):ℂ) ≠ 0 := by
    intro h
    have hh := congrArg Complex.re h
    simp at hh
    linarith
  have heq : Box.lap (raw L) s =
      ∫ x in (1/3:ℝ)..L, ((raw L x:ℝ):ℂ)*Complex.exp (s*(x:ℂ)) := by
    unfold Box.lap
    rw [intervalIntegral.integral_of_le (by linarith : (1:ℝ)/3 ≤ L),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
      rw [(good L).supp u hu,Complex.ofReal_zero,zero_mul]
  rw [heq]
  calc
    _ = ∫ x in (1/3:ℝ)..L, (33/25:ℂ)*((cut x:ℂ)*atom s (1/5) L x -
        (cut x:ℂ)*atom s (61/5) L x) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by linarith : (1:ℝ)/3 ≤ L)] at hx
      dsimp only
      rw [raw,ite_eq_left hx,body,← atom_eq,← atom_eq]
      push_cast
      ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
        ((cut_cont s (1/5) L).intervalIntegrable _ _) ((cut_cont s (61/5) L).intervalIntegrable _ _),
        cut_int _ _ _ ha hl,cut_int _ _ _ hb hl]
      push_cast at ha hb ⊢
      rw [← mellin_sub ha hb]
      ring

end Conjectures.Goldbach.GmxRoughFifthMass.Ramp
