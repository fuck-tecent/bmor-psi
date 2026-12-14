import Conjectures.Goldbach.FixedEvenRoughFactorMarkerOneSidedBoundaryDebit.MNPrimitive
open Set MeasureTheory
noncomputable section
namespace MarkerConst.Numeric

structure Bound (k : ℕ) (f g : ℝ) : Prop where
  nn : 0 ≤ g
  le : g ≤ f
  up : f ≤ R^k * g

variable {k j : ℕ} {u v s t : ℝ}

lemma Bound.mul (h : Bound k u v) (h' : Bound j s t) :
    Bound (k+j) (u*s) (v*t) := by
  have hr := Rpos
  have hn := h.nn
  exact ⟨mul_nonneg h.nn h'.nn, mul_le_mul h.le h'.le h'.nn (h.nn.trans h.le),
    (mul_le_mul h.up h'.up (h'.nn.trans h'.le) (by positivity)).trans_eq
      (by rw [pow_add];ring)⟩

lemma Bound.integral {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc u v))
    (hg : ContinuousOn g (Icc u v)) (hh : ∀ x ∈ Icc u v, Bound k (f x) (g x)) :
    Bound k (∫ s in Icc u v, f s) (∫ s in Icc u v, g s) := by
  have ha : IntegrableOn f (Icc u v) volume := hf.integrableOn_Icc
  have hb : IntegrableOn g (Icc u v) volume := hg.integrableOn_Icc
  refine ⟨setIntegral_nonneg measurableSet_Icc (fun s hs => (hh s hs).nn),
    setIntegral_mono_on hb ha measurableSet_Icc (fun s hs => (hh s hs).le),?_⟩
  rw [←integral_const_mul]
  exact setIntegral_mono_on ha (hb.const_mul _) measurableSet_Icc (fun s hs => (hh s hs).up)

lemma low (hk : 1 ≤ k) : ν ≤ (k:ℝ)*ν :=
  le_mul_of_one_le_left νpos.le (by exact_mod_cast hk)

lemma F_cont (k : ℕ) : ContinuousOn (F (k+1)) (Icc (((k+1:ℕ):ℝ)*ν) 1) := by
  induction k with
  | zero =>
    apply (continuousOn_const (c:=(1:ℝ)) |>.div continuousOn_id ?_).congr
    · intro t ht
      have h := (low (k:=1) le_rfl).trans ht.1
      simp [F,C,h]
    intro t ht
    exact (νpos.trans_le ((low (k:=1) le_rfl).trans ht.1)).ne'
  | succ k ih =>
    have hi : IntegrableOn (F (k+1)) (Icc (((k+1:ℕ):ℝ)*ν) 1) volume :=
      ih.integrableOn_Icc
    have hc := intervalIntegral.continuousOn_primitive_Icc hi
    have hd : MapsTo (fun t : ℝ => t-ν) (Icc (((k+2:ℕ):ℝ)*ν) 1)
        (Icc (((k+1:ℕ):ℝ)*ν) 1) := by
      intro t ht
      obtain ⟨ha,hb⟩ := ht
      constructor <;> push_cast at * <;> linarith [νpos]
    apply (hc.comp (continuousOn_id.sub continuousOn_const) hd).div continuousOn_id
    intro t ht
    exact (νpos.trans_le ((low (k:=k+2) (by omega)).trans ht.1)).ne'

lemma F_bound (k : ℕ) (t : ℝ) (ht : t ∈ Icc (((k+1:ℕ):ℝ)*ν) 1) :
    Bound (k+1) (F (k+1) t) (G (k+1) t) := by
  induction k generalizing t with
  | zero =>
    have h := (low (k:=1) le_rfl).trans ht.1
    rw [F,C,ite_eq_left h,G_one]
    obtain ⟨ha,hb,hc⟩ := reciprocal h ht.2
    exact ⟨ha,hb,by simpa using hc⟩
  | succ k ih =>
    have h := (low (k:=k+2) (by omega)).trans ht.1
    obtain ⟨ha,hb,hc⟩ := reciprocal h ht.2
    have hq : Bound 1 (1/t) (q t) := ⟨ha,hb,by simpa using hc⟩
    have hl : ((k+1:ℕ):ℝ)*ν ≤ t-ν := by
      have := ht.1
      push_cast at *
      linarith
    have hs : Icc (((k+1:ℕ):ℝ)*ν) (t-ν) ⊆ Icc (((k+1:ℕ):ℝ)*ν) 1 :=
      Icc_subset_Icc_right (by linarith [ht.2,νpos])
    have hi := Bound.integral ((F_cont k).mono hs)
      (show ContinuousOn (G (k+1)) _ from (model_cont _ _).continuousOn)
      (fun s hh => ih s (hs hh))
    rw [G_succ k t hl,F,C,mul_comm (q t)]
    simpa only [F,mul_one_div] using hi.mul hq

lemma F_cont' (hk : 1 ≤ k) : ContinuousOn (F k) (Icc ((k:ℝ)*ν) 1) := by
  cases k with
  | zero => omega
  | succ k => exact F_cont k
lemma F_bound' (hk : 1 ≤ k) (ht : t ∈ Icc ((k:ℝ)*ν) 1) : Bound k (F k t) (G k t) := by
  cases k with
  | zero => omega
  | succ k => exact F_bound k t ht

end MarkerConst.Numeric
