import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.TaylorPieces

/-! The semantic spline is a formal list of translated divided powers.
Only its multiplicative images will be evaluated by reflection. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace Disc35.Spline
open Model Grid Integrals
noncomputable section

set_option maxHeartbeats 2000000 in
theorem Encl.mul {a b c d : ℕ} {x y z w : ℝ} (e : Encl a b x y) (f : Encl c d z w) :
    Encl (a*c) (b*d) (x*z) (y*w) := by
  refine ⟨Nat.mul_pos e.ap f.ap, Nat.mul_pos e.bp f.bp,mul_nonneg e.nn f.nn,?_,?_⟩
  · rw [Nat.cast_mul,mul_mul_mul_comm]
    exact mul_le_mul e.lo f.lo f.pos (mul_nonneg (Nat.cast_nonneg _) e.nn)
  rw [Nat.cast_mul,mul_mul_mul_comm]
  exact mul_le_mul e.hi f.hi (mul_nonneg (Nat.cast_nonneg _) f.nn) e.pos

set_option maxHeartbeats 2000000 in
theorem Encl.integrate {a b : ℕ} {f g : ℝ → ℝ} {s : Set ℝ}
    (e : ∀ x, Encl a b (f x) (g x)) (hg : IntegrableOn g s) :
    Encl a b (posInt s f) (∫ x in s, g x) := by
  have ea := (e 0).ap
  have eb := (e 0).bp
  have eq : ENNReal.ofReal (∫ x in s, g x) =
      ∫⁻ x in s, ENNReal.ofReal (g x) :=
    ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall fun x => (e x).pos)
  have ng : 0 ≤ ∫ x in s, g x := integral_nonneg fun x => (e x).pos
  have h1 : ENNReal.ofReal (∫ x in s, g x) ≤
      ENNReal.ofReal a * ∫⁻ x in s, ENNReal.ofReal (f x) := by
    rw [eq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => by
      simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg a)] using ENNReal.ofReal_le_ofReal (e x).lo
  have h2 : ENNReal.ofReal b * (∫⁻ x in s, ENNReal.ofReal (f x)) ≤
      ENNReal.ofReal (∫ x in s, g x) := by
    rw [eq,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun x => by
      simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg b)] using ENNReal.ofReal_le_ofReal (e x).hi
  have hf : (∫⁻ x in s, ENNReal.ofReal (f x)) ≠ ⊤ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (le_trans ?_ h2) ENNReal.ofReal_lt_top
    apply le_mul_of_one_le_left' 
    simpa using ENNReal.ofReal_le_ofReal (show (1:ℝ) ≤ b by exact_mod_cast eb)
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) h1
  have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal ng,
    ENNReal.toReal_ofReal (Nat.cast_nonneg _)] at hu hl
  exact ⟨ea, eb, ENNReal.toReal_nonneg, hu, hl⟩

set_option maxHeartbeats 2000000 in
def merge (a b : Jet) : Jet :=
  ⟨a.z+b.z, a.k+b.k+1, a.c*b.c⟩
set_option maxHeartbeats 2000000 in
def tensor (p q : List Jet) := p.flatMap fun a => q.map (merge a)

set_option maxHeartbeats 2000000 in
theorem pulse_conv (a b : Jet) (t : ℝ) :
    Integrable (fun x => value a x * value b (t-x)) ∧
    (∫ x, value a x * value b (t-x)) = value (merge a b) t := by
  let l : ℝ := 2*a.z
  let h : ℝ := t-2*b.z
  let f : ℝ → ℝ := fun x => dp a.k (x-l) * dp b.k (h-x)
  have hf : Continuous f := by unfold f dp; fun_prop
  have ee : (fun x => value a x * value b (t-x)) =
      fun x => (a.c:ℝ) * b.c * (Ioo l h).indicator f x := by
    funext x
    unfold value pulse
    change (a.c:ℝ) * (if l < x then dp a.k (x-l) else 0) * _ = _
    simp only [show t-x-2*(b.z:ℝ) = h-x by unfold h; ring,
        show 2*(b.z:ℝ) < t-x ↔ x < h by unfold h; constructor <;> intro <;> linarith]
    simp only [Set.indicator,mem_Ioo,f]
    split_ifs <;> first | tauto | ring
  rw [ee]
  refine ⟨((hf.integrableOn_Icc.mono_set Ioo_subset_Icc_self).integrable_indicator
    measurableSet_Ioo).const_mul _,?_⟩
  rw [integral_const_mul,integral_indicator measurableSet_Ioo]
  unfold value pulse merge
  dsimp only
  rw [Int.cast_mul, Nat.cast_add]
  by_cases hh : l < h
  · rw [ite_eq_left (by unfold l h at hh; linarith),
      ← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le hh.le]
    have et : (∫ x in l..h, f x) = dp (a.k+b.k+1) (h-l) := by
      have eq : f = fun x => dp a.k (x-l) * dp b.k (h-l-(x-l)) := by
        funext x
        simp only [f,show h-l-(x-l) = h-x by ring]
      rw [eq, intervalIntegral.integral_comp_sub_right
        (fun x => dp a.k x * dp b.k (h-l-x)) l,sub_self,dp_convolution]
    rw [et,show h-l = t-2*((a.z:ℝ)+b.z) by unfold l h; ring]
  · rw [ite_eq_right (by unfold l h at hh; linarith),Ioo_eq_empty_of_le (le_of_not_gt hh)]
    simp

set_option maxHeartbeats 2000000 in
theorem eval_cons (a : Jet) (p : List Jet) (x : ℝ) :
    eval (a::p) x = value a x + eval p x := rfl
set_option maxHeartbeats 2000000 in
theorem eval_nil (x : ℝ) : eval [] x = 0 := rfl

set_option maxHeartbeats 2000000 in
theorem conv_row (a : Jet) (q : List Jet) (t : ℝ) :
    Integrable (fun x => value a x * eval q (t-x)) ∧
    (∫ x, value a x * eval q (t-x)) = eval (q.map (merge a)) t := by
  induction q with
  | nil => simp [eval_nil]
  | cons b q ih =>
    have h := pulse_conv a b t
    simp only [eval_cons,List.map_cons,mul_add]
    exact ⟨h.1.add ih.1, by rw [integral_add h.1 ih.1,h.2,ih.2]⟩

set_option maxHeartbeats 2000000 in
theorem spline_mul_correct (p q : List Jet) (t : ℝ) :
    Integrable (fun x => eval p x * eval q (t-x)) ∧
    (∫ x, eval p x * eval q (t-x)) = eval (tensor p q) t := by
  induction p with
  | nil => simp [tensor,eval_nil]
  | cons a p ih =>
    have h := conv_row a q t
    rw [show tensor (a::p) q = q.map (merge a) ++ tensor p q from rfl,eval_append]
    simp only [eval_cons,add_mul]
    exact ⟨h.1.add ih.1, by rw [integral_add h.1 ih.1,h.2,ih.2]⟩

set_option maxHeartbeats 2000000 in
def product : List ℕ → List Jet
  | [] => []
  | [i] => table i
  | i::j::p => tensor (table i) (product (j::p))
end

def across (f : ℕ → ℕ) (p : List ℕ) := p.foldr (fun i x => Nat.mul (f i) x) 1
def Valid (p : List ℕ) : Prop := ∀ i ∈ p, i < 14

theorem density_bound (p : List ℕ) (hp : Valid p) (t : ℝ) :
    Encl (across big p) (across small p) (dens p t) (eval (product p) t) := by
  induction p generalizing t with
  | nil =>
    rw [dens,product,eval_nil]
    exact ⟨by decide,by decide,le_rfl,by simp,by simp⟩
  | cons i r ih =>
    have hi := hp i (by simp)
    cases r with
    | nil =>
      simpa [across,dens,product] using band_bound i hi t
    | cons j p =>
      have h := spline_mul_correct (table i) (product (j::p)) t
      have g := fun x => (band_bound i hi x).mul
        (ih (fun a ha => hp a (List.mem_cons_of_mem i ha)) (t-x))
      have h' := Encl.integrate (s:=univ) g (by rw [integrableOn_univ]; exact h.1)
      rw [setIntegral_univ,h.2] at h'
      rw [dens,product]
      exact h'

end Disc35.Spline
