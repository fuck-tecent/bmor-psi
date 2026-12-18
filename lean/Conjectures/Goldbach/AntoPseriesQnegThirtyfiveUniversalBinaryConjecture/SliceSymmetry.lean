import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Parity
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.CellsCover
/-! Dividing by the stabilizer of each unordered cell, label parity
denominator and weight unit. The singleton is added separately. -/
namespace Disc35.Source
open Grid Label Pack Model Spline Cover

set_option maxHeartbeats 3000000 in
def divisor (p : Word) := Nat.mul (stab p) (Nat.mul Cert.unit (parityDen p))
set_option maxHeartbeats 3000000 in
def positive (p : Word) := bif Nat.beq p.length 2 then score p true else 0
set_option maxHeartbeats 3000000 in
def floorF (p : Word) :=
  Nat.div (Nat.mul (Nat.mul (Nat.mul 64 (sliceInt p)) (positive p)) precision)
    (Nat.mul (divLo p) (divisor p))
set_option maxHeartbeats 3000000 in
def ceilB (p : Word) := Nat.add 1
  (Nat.div (Nat.mul (Nat.mul 64 (sliceInt p)) (Nat.mul (score p false) precision))
    (Nat.mul (divHi p) (divisor p)))
set_option maxHeartbeats 3000000 in
def ceilJ (p : Word) := Nat.add 1
  (Nat.div (Nat.mul (Nat.mul 64 (sliceInt p)) (taxTotal p))
    (Nat.mul (divHi p) (divisor p)))

set_option maxHeartbeats 3000000 in
structure Totals where
  count : ℕ
  f : ℕ
  b : ℕ
  j : ℕ
  deriving DecidableEq

set_option maxHeartbeats 3000000 in
def tally (ps : Block) : Totals :=
  ⟨ps.length,accum floorF ps,accum ceilB ps,accum ceilJ ps⟩

set_option maxHeartbeats 3000000 in
/-- Total conditional multiplicity, in half-units. For good assignments
we also check that taking the positive part left the weight unchanged. -/
def accounted (p : Word) :=
  Nat.beq (Nat.add (pairs p (ways p true)) (pairs p (ways p false))) (parityDen p) &&
  (bif Nat.beq p.length 2 then
    (lowerMarks p).all (fun a => (higherMarks p).all (fun b =>
      Nat.beq (ways p true a b) 0 || Nat.beq (wn a b) 0))
   else true)

set_option maxHeartbeats 3000000 in
def clean (p : Word) :=
  !p.isEmpty && p.all (fun i => Nat.blt i 14) && sliceOK p && accounted p
set_option maxHeartbeats 3000000 in
def check (s : Block) (v : Totals) : Prop :=
  (enumerate s).all clean = true ∧ tally (enumerate s) = v

set_option maxHeartbeats 3000000 in
instance (s : Block) (v : Totals) : Decidable (check s v) := by unfold check; infer_instance


noncomputable section
set_option maxHeartbeats 3000000 in
def avgF (p : Word) : ℝ := (positive p:ℝ) / parityDen p
set_option maxHeartbeats 3000000 in
def avgB (p : Word) : ℝ := (score p false:ℝ) / parityDen p
set_option maxHeartbeats 3000000 in
def avgJ (p : Word) : ℝ := jTotal p / parityDen p

set_option maxHeartbeats 3000000 in
def F := mass 1 avgF cells
set_option maxHeartbeats 3000000 in
def B := mass 0 avgB cells
set_option maxHeartbeats 3000000 in
def J := mass 0 avgJ cells

set_option maxHeartbeats 3000000 in
theorem stab_pos (p : Word) : 0 < stab p := by
  induction p with
  | nil => decide
  | cons a l ih => rw [stab]; positivity

set_option maxHeartbeats 3000000 in
theorem divisor_pos (p : Word) : 0 < divisor p :=
  Nat.mul_pos (stab_pos p) (Nat.mul_pos (by decide : 0 < Cert.unit) (parityDen_pos p))

set_option maxHeartbeats 3000000 in
theorem unordered_slice (p : Word) (g : Word → ℝ) :
    cell (fun a => g a / parityDen a) p =
      64 * slice p * g p / divisor p := by
  change 64 * slice p * (g p / parityDen p) / ((stab p:ℝ)*Cert.unit) =
    64 * slice p * g p / (↑(stab p * (Cert.unit * parityDen p):ℕ):ℝ)
  rw [Nat.cast_mul,Nat.cast_mul,←mul_div_assoc,div_div]
  ring

set_option maxHeartbeats 3000000 in
theorem round_down {x : ℝ} {a b y : ℕ} (e : Encl a b x y)
    (s d : ℕ) (hd : 0 < d) :
    (↑(64*y*s*precision/(a*d) : ℕ):ℝ) ≤ 64*x*s/d*precision := by
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < a by exact_mod_cast e.ap)
  have h : (↑(64*y*s*precision/(a*d) : ℕ):ℝ) * ((a:ℝ)*d) ≤ 64*y*s*precision :=
    by exact_mod_cast Nat.div_mul_le_self (64*y*s*precision) (a*d)
  have h' := mul_le_mul_of_nonneg_right e.lo (show (0:ℝ) ≤ 64*s*precision by positivity)
  linarith only [h,h']

set_option maxHeartbeats 3000000 in
theorem round_up {x z : ℝ} {a b y : ℕ} (e : Encl a b x y)
    (s d : ℕ) (hd : 0 < d) (hz : z*precision ≤ s) :
    64*x*z/d*precision ≤ (↑(1+64*y*s/(b*d):ℕ):ℝ) := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < b by exact_mod_cast e.bp)
  have h := ceil_ok (64*y*s) (b*d) (Nat.mul_pos e.bp hd)
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
  have h' := mul_le_mul_of_nonneg_right e.hi (show (0:ℝ) ≤ 64*s by positivity)
  have h'' := mul_le_mul_of_nonneg_left hz
    (show (0:ℝ) ≤ 64*b*x from mul_nonneg (by positivity) e.nn)
  linarith only [h,h',h'']

set_option maxHeartbeats 3000000 in
theorem clean_bound {p : Word} (h : clean p = true) :
    Encl (divLo p) (divHi p) (slice p) (sliceInt p) := by
  simp only [clean,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,Nat.blt_eq] at h
  exact slice_interval p h.1.1.2 (by intro he; simp [he] at h) h.1.2

set_option maxHeartbeats 3000000 in
theorem accounting {p : Word} (h : clean p = true) :
    pairs p (ways p true) + pairs p (ways p false) = parityDen p ∧
      ∀ a ∈ lowerMarks p, ∀ b ∈ higherMarks p, ways p true a b ≠ 0 → minus a b = 0 := by
  rw [clean,Bool.and_eq_true] at h
  have ha := h.2
  unfold accounted at ha
  rw [Bool.and_eq_true,Nat.beq_eq] at ha
  refine ⟨ha.1,?_⟩
  intro a h1 b h2 he
  cases hn : Nat.beq p.length 2 with
  | true =>
    have hx := ha.2
    rw [hn,Bool.cond_true] at hx
    have hz := List.all_eq_true.mp (List.all_eq_true.mp hx a h1) b h2
    rw [Bool.or_eq_true,Nat.beq_eq,Nat.beq_eq,wn_eq] at hz
    exact hz.resolve_left he
  | false =>
    exfalso
    apply he
    simp only [ways,goodShare,hn,Bool.cond_true,Bool.cond_false]
    cases Nat.blt (marked p) p.length || Nat.beq (Nat.mod (Nat.add a.odd b.odd) 2) 0
    · rfl
    exact Nat.zero_mul _

set_option maxHeartbeats 3000000 in
structure Totals.Encloses (r : Totals) (ps : Block) : Prop where
  count_eq : ps.length = r.count
  source : (r.f:ℝ) ≤ listSum (cell avgF) ps * precision
  err_nn : 0 ≤ listSum (cell avgB) ps
  err : listSum (cell avgB) ps * precision ≤ r.b
  sq_nn : 0 ≤ listSum (cell avgJ) ps
  sq : listSum (cell avgJ) ps * precision ≤ r.j

set_option maxHeartbeats 3000000 in
theorem cell_enclosure (p : Word) (h : clean p = true) :
    (floorF p:ℝ) ≤ cell avgF p * precision ∧
    0 ≤ cell avgB p ∧ cell avgB p * precision ≤ ceilB p ∧
    0 ≤ cell avgJ p ∧ cell avgJ p * precision ≤ ceilJ p := by
  have e := clean_bound h
  have hd := divisor_pos p
  have hn := e.nn
  have hj := conditional_label_sum p
  have h0 := hj.1
  have ef : cell avgF p = 64 * slice p * positive p / divisor p :=
    unordered_slice p (fun a => (positive a:ℝ))
  have eb : cell avgB p = 64 * slice p * score p false / divisor p :=
    unordered_slice p (fun a => (score a false:ℝ))
  have ej : cell avgJ p = 64 * slice p * jTotal p / divisor p :=
    unordered_slice p jTotal
  rw [ef,eb,ej]
  refine ⟨round_down e (positive p) _ hd,?_,?_,?_,?_⟩
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · exact round_up (z:=(score p false:ℝ)) e (score p false * precision) _ hd
      (le_of_eq (Nat.cast_mul _ _).symm)
  · exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hn) h0) (Nat.cast_nonneg _)
  exact round_up (z:=jTotal p) e (taxTotal p) _ hd hj.2

set_option maxHeartbeats 3000000 in
theorem tally_sound (ps : Block) (h : ps.all clean = true) :
    (tally ps).Encloses ps := by
  induction ps with
  | nil =>
    constructor <;> simp [tally,accum]
  | cons p ps ih =>
    rw [List.all_cons,Bool.and_eq_true] at h
    obtain ⟨a,b,c,d,e⟩ := cell_enclosure p h.1
    obtain ⟨_,u,v,w,x,y⟩ := ih h.2
    have step (f : Word → ℕ) : accum f (p::ps) = f p + accum f ps := rfl
    simp only [tally] at u w y
    constructor
    · rfl
    · simp only [tally,step,Nat.cast_add,listSum_cons,add_mul]
      exact add_le_add a u
    · exact add_nonneg b v
    · simp only [tally,step,Nat.cast_add,listSum_cons,add_mul]
      exact add_le_add c w
    · exact add_nonneg d x
    · simp only [tally,step,Nat.cast_add,listSum_cons,add_mul]
      exact add_le_add e y

set_option maxHeartbeats 3000000 in
theorem block_sound {s : Block} {r : Totals} (h : check s r) : r.Encloses (enumerate s) :=
  h.2 ▸ tally_sound _ h.1
end
end Disc35.Source

namespace Disc35.Source
open Grid Label Model Cover

set_option maxRecDepth 8000 in
theorem real_good : F = goodMass := by
  apply congrArg (fun f => mass 1 f cells)
  funext p
  unfold avgF goodAvg positive score
  rw [wp_eq,wn_eq]
  by_cases h : p.length = 2
  · rw [ite_eq_left h,Nat.beq_eq.mpr h,Bool.cond_true]
  have hn : Nat.beq p.length 2 = false := Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)
  rw [ite_eq_right h,hn,Bool.cond_false]

set_option maxRecDepth 8000 in
theorem real_bad : B = badMass := by
  apply congrArg (fun f => mass 0 f cells)
  funext p
  unfold avgB badAvg score
  rw [wp_eq,wn_eq]

set_option maxRecDepth 8000 in
theorem real_squared : J = squareMass := by
  apply congrArg (fun f => mass 0 f cells)
  funext p
  unfold avgJ squareAvg jTotal
  rw [wn_eq]

end Disc35.Source

/-! Symmetry of the continuous slice. Tonelli exchanges two successive
integration variables. The terminal swap uses reflection x ↦ t - x.
The spline majorant justifies the intermediate conversion to real mass. -/
namespace Disc35.Source
open Grid Model Cover Spline MeasureTheory Set
open scoped ENNReal

set_option maxHeartbeats 2000000 in
theorem stab_factorials (p : Word) : stab p = ∏ i ∈ p.toFinset, (p.count i).factorial := by
  induction p with
  | nil => simp [stab]
  | cons a p ih =>
    rw [stab,ih,List.toFinset_cons,← Finset.mul_prod_erase _ _ (Finset.mem_insert_self a _),
      List.count_cons_self,Nat.factorial_succ, mul_assoc, Finset.erase_insert_eq_erase]
    congr 1
    have he : ∏ i ∈ p.toFinset.erase a, ((a::p).count i).factorial =
        ∏ i ∈ p.toFinset.erase a, (p.count i).factorial := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [(Finset.mem_erase.mp hi).1.symm]
    rw [he]
    by_cases ha : a ∈ p.toFinset
    · exact (Finset.mul_prod_erase _ _ ha).symm
    have h : p.count a = 0 := List.count_eq_zero_of_not_mem (by simpa using ha)
    rw [Finset.erase_eq_of_notMem ha,h,Nat.factorial_zero,one_mul]

set_option maxHeartbeats 2000000 in
theorem band_meas (i : ℕ) : Measurable (band i) := by
  unfold band
  apply Measurable.ite
  · exact measurableSet_Ioc
  · fun_prop
  exact measurable_const

set_option maxHeartbeats 2000000 in
theorem dens_meas (p : Word) : Measurable (dens p) := by
  induction p with
  | nil => rw [dens]; exact measurable_const
  | cons i r ih =>
    cases r with
    | nil => rw [dens]; exact band_meas i
    | cons j l =>
      rw [dens]
      unfold conv posInt
      apply Measurable.ennreal_toReal
      apply Measurable.lintegral_prod_right
      change Measurable (fun z : ℝ × ℝ =>
        ENNReal.ofReal (band i z.2 * dens (j::l) (z.1-z.2)))
      exact ((band_meas i).comp measurable_snd |>.mul
        (ih.comp (measurable_fst.sub measurable_snd))).ennreal_ofReal

set_option maxHeartbeats 2000000 in
theorem conv_real (i : ℕ) (p : Word) (hi : i < 14) (hp : Valid p) (t : ℝ) :
    ENNReal.ofReal (conv (band i) (dens p) t) =
      ∫⁻ x, ENNReal.ofReal (band i x * dens p (t-x)) := by
  unfold conv posInt
  rw [Measure.restrict_univ, ENNReal.ofReal_toReal]
  let g (x : ℝ) := eval (table i) x * eval (product p) (t-x)
  have h := fun (x : ℝ) => (band_bound i hi x).mul (density_bound p hp (t-x))
  have hm : (∫⁻ x, ENNReal.ofReal (band i x * dens p (t-x))) ≤ ∫⁻ x, ENNReal.ofReal (g x) := by
    apply lintegral_mono
    intro x
    apply ENNReal.ofReal_le_ofReal
    have he : (1:ℝ) ≤ (↑(small i * across small p : ℕ):ℝ) := by exact_mod_cast (h x).bp
    exact le_trans (le_mul_of_one_le_left (h x).nn he) (h x).hi
  have hi' : Integrable g := (spline_mul_correct (table i) (product p) t).1
  rw [← ofReal_integral_eq_lintegral_ofReal hi'
    (Filter.Eventually.of_forall (fun x => (h x).pos))] at hm
  exact ne_of_lt (hm.trans_lt ENNReal.ofReal_lt_top)

set_option maxHeartbeats 2000000 in
theorem conv_swap (i j : ℕ) (p : Word) (hi : i < 14) (hj : j < 14) (hp : Valid p) (t : ℝ) :
    conv (band i) (conv (band j) (dens p)) t = conv (band j) (conv (band i) (dens p)) t := by
  have aux (a b : ℕ) (ha : a < 14) (hb : b < 14) :
      conv (band a) (conv (band b) (dens p)) t =
        (∫⁻ x, ∫⁻ y, ENNReal.ofReal (band a x) *
          ENNReal.ofReal (band b y) * ENNReal.ofReal (dens p (t-x-y))).toReal := by
    rw [conv,posInt,Measure.restrict_univ]
    congr 1
    apply lintegral_congr
    intro x
    rw [ENNReal.ofReal_mul (band_bound a ha x).nn,conv_real b p hb hp,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro y
    rw [ENNReal.ofReal_mul (band_bound b hb y).nn,mul_assoc]
  rw [aux i j hi hj,aux j i hj hi]
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (band i z.1) *
      ENNReal.ofReal (band j z.2) * ENNReal.ofReal (dens p (t-z.1-z.2))) := by
    have h1 := band_meas i
    have h2 := band_meas j
    have h3 := dens_meas p
    fun_prop
  rw [lintegral_lintegral_swap (f:=fun x y => ENNReal.ofReal (band i x) *
    ENNReal.ofReal (band j y) * ENNReal.ofReal (dens p (t-x-y))) hm.aemeasurable]
  congr 1
  apply lintegral_congr
  intro y
  apply lintegral_congr
  intro x
  rw [sub_right_comm t x y,mul_comm (ENNReal.ofReal (band i x))]

set_option maxHeartbeats 2000000 in
theorem dens_perm {p q : Word} (h : p.Perm q) (hp : Valid p) : dens p = dens q := by
  induction h with
  | nil => rfl
  | @cons a p q h ih =>
    have he := ih (fun i hi => hp i (List.mem_cons_of_mem _ hi))
    have hl := h.length_eq
    cases p <;> cases q <;> simp only [List.length_cons,List.length_nil] at hl
    · rfl
    · omega
    · omega
    · rw [dens,dens,he]
  | swap i j l =>
    have hi := hp i (by simp)
    have hj := hp j (by simp)
    funext t
    cases l with
    | nil =>
      rw [dens,dens,dens,dens,conv,conv,posInt,posInt,Measure.restrict_univ]
      rw [← lintegral_sub_left_eq_self (μ:=volume) (fun x => ENNReal.ofReal (band j x*band i (t-x))) t]
      simp only [sub_sub_cancel,mul_comm (band j _)]
    | cons a p =>
      rw [dens,dens,dens,dens]
      exact conv_swap j i _ hj hi (fun k hk => hp k (by simp [hk])) t
  | trans h _ ih ik => exact (ih hp).trans (ik (fun i hi => hp i (h.mem_iff.mpr hi)))

set_option maxHeartbeats 2000000 in
theorem slice_perm {p q : Word} (h : p.Perm q) (hp : Valid p) : slice p = slice q := by
  unfold slice bottom
  rw [dens_perm h hp,(h.map left).sum_eq]

end Disc35.Source
