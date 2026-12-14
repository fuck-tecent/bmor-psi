import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomProfileScale

/-! Converting the four uniform estimates to logarithmic inequalities.
Taking the logarithm of the maximum with one also covers zero energy. -/

noncomputable section
namespace Dwork.Tau.Mean.Geom.Profile
open Real

def logE (E : ℝ → ℝ → ℝ → ℝ) (m r t : ℝ) : ℝ :=
  log (max 1 (E (exp m) (exp r) (exp t)))

lemma sqrt_exp (t : ℝ) : √(exp t) = exp (t/2) := by
  have hx : exp t = exp (t/2)^2 := by rw [sq, ← exp_add]; congr 1; ring
  exact (congrArg Real.sqrt hx).trans (Real.sqrt_sq (exp_pos _).le)

lemma exp_logE (E : ℝ → ℝ → ℝ → ℝ) (m r t : ℝ) :
    E (exp m) (exp r) (exp t) ≤ exp (logE E m r t) := by
  unfold logE
  rw [exp_log (one_pos.trans_le (le_max_left _ _))]
  exact le_max_right _ _

variable {m r t η A C : ℝ} {E : ℝ → ℝ → ℝ → ℝ}

lemma scale_exp (m r t η : ℝ) : exp (η*(m+r+t)) = (exp m*exp r*exp t)^η := by
  rw [mul_comm, exp_mul, exp_add, exp_add]

private lemma log_bound {u v : ℝ} (hA : 1 < A) (hc : 0 < C) (hC : 3*C ≤ A)
    (hs : 0 ≤ η*(m+r+t)) (hu : 0 ≤ u)
    (he : E (exp m) (exp r) (exp t) ≤ C*(exp m*exp r*exp t)^η*v)
    (hv : v ≤ 3*exp u) :
    logE E m r t ≤ u + (log A + η*(m+r+t)) := by
  have hA' := one_pos.trans hA
  apply (log_le_iff_le_exp (one_pos.trans_le (le_max_left _ _))).mpr
  refine max_le (one_le_exp_iff.mpr (add_nonneg hu (add_nonneg (log_pos hA).le hs))) ?_
  rw [exp_add, exp_add, exp_log hA', scale_exp]
  calc
    _ ≤ C*(exp m*exp r*exp t)^η*(3*exp u) :=
      he.trans (mul_le_mul_of_nonneg_left hv (by positivity))
    _ = exp u * (3*C * (exp m*exp r*exp t)^η) := by ring
    _ ≤ _ := by gcongr

private lemma three_le {u a b c : ℝ} (ha : a ≤ exp u) (hb : b ≤ exp u) (hc : c ≤ exp u) :
    a + b + c ≤ 3*exp u := by linarith only [ha,hb,hc]

private lemma thin_log (hA : 1 < A) (hc : 0 < C) (hC : 3*C ≤ A)
    (hs : 0 ≤ η*(m+r+t)) (hr : 0 ≤ r)
    (he : E (exp m) (exp r) (exp t) ≤
      C*(exp m*exp r*exp t)^η*(exp r+exp m+exp t/exp m)) :
    logE E m r t ≤ max (max r m) (t-m) + (log A+η*(m+r+t)) := by
  have h₁ := le_max_left (max r m) (t-m)
  have h₂ := (le_max_left r m).trans h₁
  apply log_bound hA hc hC hs (hr.trans h₂) he
  rw [← exp_sub]
  exact three_le (exp_monotone h₂) (exp_monotone ((le_max_right r m).trans h₁))
    (exp_monotone (le_max_right _ _))

private lemma weil_log (hA : 1 < A) (hc : 0 < C) (hC : 3*C ≤ A)
    (hs : 0 ≤ η*(m+r+t)) (hr : 0 ≤ r)
    (he : E (exp m) (exp r) (exp t) ≤
      C*(exp m*exp r*exp t)^η*(exp r+exp m*√(exp t))) :
    logE E m r t ≤ max r (m+t/2) + (log A+η*(m+r+t)) := by
  apply log_bound hA hc hC hs (hr.trans (le_max_left _ _)) he
  rw [sqrt_exp, ← exp_add]
  exact (add_zero _).symm.le.trans
    (three_le (exp_monotone (le_max_left _ _)) (exp_monotone (le_max_right _ _)) (exp_pos _).le)

private lemma sqrt_pair {x y : ℝ}
    (hx : 0 ≤ E (exp m) (exp r) (exp x)) (hy : 0 ≤ E (exp m) (exp r) (exp y)) :
    √(E (exp m) (exp r) (exp x) * E (exp m) (exp r) (exp y)) ≤
      exp ((logE E m r x + logE E m r y)/2) := by
  rw [← sqrt_exp, exp_add]
  exact Real.sqrt_le_sqrt (mul_le_mul (exp_logE E m r x) (exp_logE E m r y) hy
    (hx.trans (exp_logE E m r x)))

private lemma height_log (hA : 1 < A) (hc : 0 < C) (hC : 3*C ≤ A)
    (hs : 0 ≤ η*(m+r+t)) (hr : 0 ≤ r) {b : ℝ}
    (he : E (exp m) (exp r) (exp t) ≤ C*(exp m*exp r*exp t)^η*
      (exp r+exp m*exp b+
        √(E (exp m) (exp r) (exp t/exp b)*E (exp m) (exp r) (exp t*exp b))))
    (hx : 0 ≤ E (exp m) (exp r) (exp (t-b))) (hy : 0 ≤ E (exp m) (exp r) (exp (t+b))) :
    logE E m r t ≤ max r (m+b) + (log A+η*(m+r+t)) ∨
    logE E m r t ≤ (logE E m r (t-b)+logE E m r (t+b))/2 + (log A+η*(m+r+t)) := by
  let u := (logE E m r (t-b)+logE E m r (t+b))/2
  have h₁ := le_max_left (max r (m+b)) u
  have h₂ := (le_max_left r (m+b)).trans h₁
  have hv : exp r + exp m*exp b +
      √(E (exp m) (exp r) (exp t/exp b)*E (exp m) (exp r) (exp t*exp b)) ≤
      3*exp (max (max r (m+b)) u) := by
    rw [← exp_sub, ← exp_add, ← exp_add]
    exact three_le (exp_monotone h₂) (exp_monotone ((le_max_right r (m+b)).trans h₁))
      ((sqrt_pair hx hy).trans (exp_monotone (le_max_right _ _)))
  have hl := log_bound hA hc hC hs (hr.trans h₂) he hv
  rw [← max_add_add_right] at hl
  exact le_max_iff.mp hl

private lemma level_log (hA : 1 < A) (hc : 0 < C) (hC : 3*C ≤ A)
    (hs : 0 ≤ η*(m+r+t)) (hr : 0 ≤ r) {K : ℝ} (hK : K ≤ A)
    (hx : E (exp m) (exp r) (exp t) ≤ C*(exp m*exp r*exp t)^η * (exp r + exp m) ∨
      ∃ S, 1 ≤ S ∧ S ≤ K*exp t / exp r ∧
        E (exp m) (exp r) (exp t) ≤ C*(exp m*exp r*exp t)^η *
          (exp r + exp m + E (exp m) S (min (exp t) (exp r * S)))) :
    logE E m r t ≤ max r m + (log A + η*(m+r+t)) ∨
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ t-r+(log A+η*(m+r+t)) ∧
        logE E m r t ≤ logE E m s (min t (r+s)) + (log A + η*(m+r+t)) := by
  rcases hx with he | ⟨S,hS,hu,he⟩
  · left
    exact log_bound hA hc hC hs (hr.trans (le_max_left _ _)) he
      ((add_zero _).symm.le.trans
        (three_le (exp_monotone (le_max_left _ _)) (exp_monotone (le_max_right _ _)) (exp_pos _).le))
  let s := log S
  have hes : exp s = S := exp_log (one_pos.trans_le hS)
  have hsl : s ≤ t-r+(log A+η*(m+r+t)) := by
    have hsl' : s ≤ log A+t-r := by
      apply exp_le_exp.mp
      rw [hes, exp_sub, exp_add, exp_log (one_pos.trans hA)]
      exact hu.trans (by gcongr)
    linarith only [hsl',hs]
  let f := logE E m s (min t (r+s))
  have hv : E (exp m) S (min (exp t) (exp r*S)) ≤ exp f := by
    have h := exp_logE E m s (min t (r+s))
    rw [exp_monotone.map_min, exp_add, hes] at h
    exact h
  have h₁ := le_max_left (max r m) f
  have h₂ := (le_max_left r m).trans h₁
  have hl := log_bound hA hc hC hs (hr.trans h₂) he
    (three_le (exp_monotone h₂) (exp_monotone ((le_max_right r m).trans h₁))
      (hv.trans (exp_monotone (le_max_right _ _))))
  rw [← max_add_add_right] at hl
  exact (le_max_iff.mp hl).imp_right (fun h => ⟨s, log_nonneg hS, hsl, h⟩)

theorem controlled (hne : ∀ M R T : ℝ, 32 ≤ M → 1 ≤ R → 1 ≤ T → 0 ≤ E M R T)
    (ht : ThinBound E) (hw : WeilBound E) (hh : HeightStep E) (hl : LevelStep E) :
    Controlled (logE E) := by
  intro η hη
  obtain ⟨C₁,h₁,ht'⟩ := ht η hη
  obtain ⟨C₂,h₂,hw'⟩ := hw η hη
  obtain ⟨C₃,h₃,hh'⟩ := hh η hη
  obtain ⟨C₄,K,h₄,hK,hl'⟩ := hl η hη
  let A := 1 + 3*(C₁+C₂+C₃+C₄) + K
  have hA : 1 < A := by unfold A; linarith
  refine ⟨log A, log_pos hA, ?_⟩
  intro m r t he hm hr ht₀
  have hR := one_le_exp_iff.mpr hr
  have hT := one_le_exp_iff.mpr ht₀
  have hs : 0 ≤ η*(m+r+t) := by positivity
  refine ⟨thin_log hA h₁ (by unfold A; linarith) hs hr (ht' _ _ _ he hR hT),
    weil_log hA h₂ (by unfold A; linarith) hs hr (hw' _ _ _ he hR hT), ?_,
    level_log hA h₄ (by unfold A; linarith) hs hr (show K ≤ A by unfold A; linarith)
      (hl' _ _ _ he hR hT)⟩
  intro b hb hb'
  exact height_log hA h₃ (by unfold A; linarith) hs hr
    (hh' _ _ _ he hR hT _ (one_le_exp_iff.mpr hb) (exp_monotone hb'))
    (hne _ _ _ he hR (one_le_exp_iff.mpr (sub_nonneg.mpr hb')))
    (hne _ _ _ he hR (one_le_exp_iff.mpr (add_nonneg ht₀ hb)))

end Dwork.Tau.Mean.Geom.Profile
