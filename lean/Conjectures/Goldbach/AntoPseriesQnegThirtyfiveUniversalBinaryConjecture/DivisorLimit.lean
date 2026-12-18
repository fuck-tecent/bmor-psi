import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.PrimeBands
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.Models
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.DivisorTransfer
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceLimit
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.SliceSymmetry
import Conjectures.Goldbach.AntoPseriesQnegThirtyfiveUniversalBinaryConjecture.RayIndex

/-! Product measure on the sifted side, with no total-class restriction.
The local mass is exactly 1/(Np-1). Diagonals disappear in this measure.
The mesh is applied to the actual norm of each squarefree product. -/
open Finset Filter Topology MeasureTheory Real
open scoped Classical ENNReal
noncomputable section
namespace Disc35
open Grid Slice
namespace Divisor

theorem band_small (i : ℕ) (x : ℝ) : 0 ≤ Model.band i x ∧ Model.band i x ≤ 1 := by
  rw [Model.band]
  split
  · rename_i h
    have hb : (1:ℝ) ≤ left i := by exact_mod_cast (show 1 ≤ left i from left_pos i)
    have hl : 1 ≤ (left i:ℝ)+x := by linarith [h.1]
    exact ⟨one_div_nonneg.mpr (zero_le_one.trans hl),(div_le_one (zero_lt_one.trans_le hl)).mpr hl⟩
  exact ⟨le_rfl,zero_le_one⟩

theorem conv_integral_bound (i : ℕ) (g : ℝ → ℝ) {B : ℝ} (hg : ∀ x, g x ≤ B) (t : ℝ) :
    (∫⁻ x, ENNReal.ofReal (Model.band i x * g (t-x))) ≤
      ENNReal.ofReal B * ENNReal.ofReal (spanLen i) := by
  have h : (∫⁻ x, (Set.Ioc 0 (spanLen i)).indicator (fun _ => ENNReal.ofReal B) x) =
      ENNReal.ofReal B * ENNReal.ofReal (spanLen i) := by
    rw [lintegral_indicator_const measurableSet_Ioc,Real.volume_Ioc,sub_zero]
  rw [← h]
  apply lintegral_mono
  intro x
  dsimp only
  by_cases hx : x ∈ Set.Ioc 0 (spanLen i)
  · rw [Set.indicator_of_mem hx]
    rcases le_total 0 (g (t-x)) with h'|h'
    · exact ENNReal.ofReal_le_ofReal ((mul_le_of_le_one_left h' (band_small i x).2).trans (hg _))
    rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (band_small i x).1 h')]
    exact bot_le
  rw [Set.indicator_of_notMem hx]
  have he : Model.band i x = 0 := ite_eq_right hx
  rw [he,zero_mul,ENNReal.ofReal_zero]

theorem dens_bounded (p : List ℕ) : ∃ B : ℝ, ∀ x, Model.dens p x ≤ B := by
  induction p with
  | nil => exact ⟨0,fun _ => le_rfl⟩
  | cons i p ih =>
    cases p with
    | nil => exact ⟨1,fun x => (band_small i x).2⟩
    | cons j p =>
      obtain ⟨B,hB⟩ := ih
      refine ⟨(ENNReal.ofReal B * ENNReal.ofReal (spanLen i)).toReal,fun t => ?_⟩
      rw [Model.dens,Model.conv,Model.posInt,Measure.restrict_univ]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
        (conv_integral_bound _ _ hB _)

theorem conv_real (i : ℕ) (p : List ℕ) (t : ℝ) :
    ENNReal.ofReal (Model.conv (Model.band i) (Model.dens p) t) =
      ∫⁻ x, ENNReal.ofReal (Model.band i x * Model.dens p (t-x)) := by
  obtain ⟨B,hB⟩ := dens_bounded p
  rw [Model.conv,Model.posInt,Measure.restrict_univ,ENNReal.ofReal_toReal]
  exact ne_of_lt ((conv_integral_bound _ _ hB _).trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)))

theorem strip_real (p : List ℕ) (u v : ℝ) :
    ENNReal.ofReal (Model.posInt (Set.Ioc u v) (Model.dens p)) =
      ∫⁻ t in Set.Ioc u v, ENNReal.ofReal (Model.dens p t) := by
  obtain ⟨B,hB⟩ := dens_bounded p
  rw [Model.posInt,ENNReal.ofReal_toReal]
  have h : (∫⁻ t in Set.Ioc u v, ENNReal.ofReal (Model.dens p t)) ≤
      ∫⁻ _t in Set.Ioc u v, ENNReal.ofReal B :=
    lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hB t)
  rw [setLIntegral_const,Real.volume_Ioc] at h
  exact ne_of_lt (h.trans_lt
    (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)))

theorem translate_integral (u v x : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ t in Set.Ioc (u-x) (v-x), f t) = ∫⁻ t in Set.Ioc u v, f (t-x) := by
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc,
    ← lintegral_sub_right_eq_self (μ:=volume) ((Set.Ioc (u-x) (v-x)).indicator f) x]
  apply lintegral_congr
  intro t
  rw [← Set.indicator_comp_right (fun t : ℝ => t-x),Set.preimage_sub_const_Ioc,
    sub_add_cancel,sub_add_cancel]
  rfl

theorem conv_strip (i : ℕ) (p : List ℕ) (u v : ℝ) :
    Model.posInt Set.univ (fun x => Model.band i x *
      Model.posInt (Set.Ioc (u-x) (v-x)) (Model.dens p)) =
      Model.posInt (Set.Ioc u v) (Model.conv (Model.band i) (Model.dens p)) := by
  have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal
      (Model.band i z.1 * Model.dens p (z.2-z.1))) :=
    ((Source.band_meas i).comp measurable_fst |>.mul
      ((Source.dens_meas p).comp (measurable_snd.sub measurable_fst))).ennreal_ofReal
  rw [Model.posInt,Measure.restrict_univ]
  have he (x : ℝ) : ENNReal.ofReal (Model.band i x *
      Model.posInt (Set.Ioc (u-x) (v-x)) (Model.dens p)) =
      ∫⁻ t in Set.Ioc u v, ENNReal.ofReal (Model.band i x * Model.dens p (t-x)) := by
    rw [ENNReal.ofReal_mul (band_small i x).1,strip_real,translate_integral,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr fun _ => (ENNReal.ofReal_mul (band_small i x).1).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap (f:=fun x t => ENNReal.ofReal
    (Model.band i x * Model.dens p (t-x))) hm.aemeasurable,Model.posInt]
  simp_rw [conv_real]

def weight (l : List Idl) : ℝ := (l.map freq).prod
def excess (X : ℕ) (a : List ℕ) (l : List Idl) := coord X l.prod - bottom (a.map forget)

@[simp] theorem weight_nil : weight [] = 1 := rfl
@[simp] theorem weight_cons (p : Idl) (l : List Idl) :
    weight (p::l) = freq p * weight l := rfl

theorem weight_pos {X : ℕ} {a : List ℕ} {l : List Idl} (hl : l ∈ packet X a) :
    0 < weight l := by
  have h := packet_primes hl
  clear hl
  induction l with
  | nil => exact zero_lt_one
  | cons p l ih =>
    rw [List.forall_mem_cons] at h
    exact mul_pos (freq_pos h.1) (ih h.2)

theorem excess_cons {X : ℕ} (hx : 1 < X) {j : ℕ} {p : Idl} (hp : p ∈ slot X j)
    {a : List ℕ} {l : List Idl} (hl : l ∈ packet X a) :
    excess X (j::a) (p::l) = offset X j p + excess X a l := by
  rw [excess,excess,List.prod_cons,coord_mul X (mem_band.mp hp).1.ne_zero (packet_rough hx hl).1]
  simp only [bottom,List.map_cons,List.sum_cons,Nat.cast_add,offset]
  ring

def total (X : ℕ) (a : List ℕ) := ∑ l ∈ packet X a, weight l

theorem total_cons (X j : ℕ) (a : List ℕ) :
    total X (j::a) = (∑ p ∈ slot X j, freq p) * total X a := by
  rw [total,packet,sum_rows_cons,total,packet,sum_mul]
  simp only [weight_cons,mul_sum]

theorem total_limit (a : List ℕ) : ∃ c : ℝ, Tendsto (fun X => total X a) atTop (𝓝 c) := by
  induction a with
  | nil =>
    exact ⟨1,by simp [total,packet,rows]⟩
  | cons j a ih =>
    obtain ⟨c,h⟩ := ih
    simp only [total_cons]
    exact ⟨_,(freq_weight.slot_total j).mul h⟩

def hit (u v t : ℝ) : ℝ := if u < t ∧ t ≤ v then 1 else 0

def interval (u v : ℝ) (a : List ℕ) (X : ℕ) (t : ℝ) :=
  ∑ l ∈ packet X a, weight l * hit u v (t + excess X a l)

theorem interval_cons {X : ℕ} (hx : 1 < X) (j : ℕ) (a : List ℕ) (u v t : ℝ) :
    interval u v (j::a) X t =
      ∑ p ∈ slot X j, freq p * interval u v a X (t + offset X j p) := by
  rw [interval,packet,sum_rows_cons]
  apply sum_congr rfl
  intro p hp
  rw [interval,mul_sum]
  refine sum_congr rfl fun l hl => ?_
  rw [weight_cons,mul_assoc,excess_cons hx hp hl,add_assoc]

theorem interval_nil (X : ℕ) (t u v : ℝ) : interval u v [] X t = hit u v t := by
  simp only [interval,packet,rows,sum_singleton,weight_nil,one_mul,excess,List.prod_nil,
    List.map_nil,bottom,List.sum_nil,Nat.cast_zero,coord,ell,massN_one,log_one,zero_div,
    sub_zero,add_zero]

theorem interval_bound (a : List ℕ) (u v : ℝ) : Bounded (interval u v a) := by
  obtain ⟨c,hc⟩ := total_limit a
  refine ⟨|c|+1,by positivity,?_⟩
  filter_upwards [hc.eventually_lt_const (show c < |c|+1 by linarith [le_abs_self c])]
    with X h
  intro t
  refine ⟨sum_nonneg fun l hl => mul_nonneg (weight_pos hl).le (by unfold hit;split <;> simp),
    le_trans (sum_le_sum fun l hl => ?_) h.le⟩
  apply mul_le_of_le_one_right (weight_pos hl).le
  unfold hit; split <;> simp

theorem hit_limit (u v : ℝ) {y : ℕ → ℝ} {t : ℝ} (hy : Tendsto y atTop (𝓝 t))
    (hu : t ≠ u) (hv : t ≠ v) :
    Tendsto (fun X => hit u v (y X)) atTop (𝓝 (hit u v t)) := by
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hu with h|h
  · filter_upwards [hy.eventually_lt_const h] with X hx
    simp [hit,h.not_gt,hx.not_gt]
  rcases lt_or_gt_of_ne hv with h'|h'
  · filter_upwards [hy.eventually_const_lt h,hy.eventually_lt_const h'] with X hx hx'
    simp [hit,h,h'.le,hx,hx'.le]
  filter_upwards [hy.eventually_const_lt h'] with X hx
  simp [hit,h'.not_ge,hx.not_ge]

theorem hit_integral (i : ℕ) (u v t : ℝ) :
    Model.posInt Set.univ (fun x => Model.band i x * hit u v (t+x)) =
      Model.posInt (Set.Ioc (u-t) (v-t)) (Model.band i) := by
  rw [Model.posInt,Measure.restrict_univ,Model.posInt,← lintegral_indicator measurableSet_Ioc]
  congr 1
  apply lintegral_congr
  intro x
  have he : u < t+x ∧ t+x ≤ v ↔ x ∈ Set.Ioc (u-t) (v-t) := by
    rw [Set.mem_Ioc,sub_lt_iff_lt_add,le_sub_iff_add_le,add_comm x]
  by_cases h : x ∈ Set.Ioc (u-t) (v-t)
  · simp [hit,he,h]
  simp [hit,he,h]

theorem interval_limit (j : ℕ) (a : List ℕ) (u v : ℝ) {y : ℕ → ℝ} {t : ℝ}
    (hy : Tendsto y atTop (𝓝 t)) :
    Tendsto (fun X => interval u v (j::a) X (y X)) atTop
      (𝓝 ((1/2:ℝ)^(j::a).length *
        Model.posInt (Set.Ioc (u-t) (v-t)) (Model.dens ((j::a).map forget)))) := by
  induction a generalizing j t y with
  | nil =>
    let F (X : ℕ) (x : ℝ) := hit u v (y X+x)
    have hb : Bounded F := by
      refine ⟨1,zero_le_one,Eventually.of_forall fun X x => ?_⟩
      unfold F hit; split <;> simp
    have hm : Moving F (fun x => hit u v (t+x)) := by
      filter_upwards [ae_distinct (u-t),ae_distinct (v-t)] with x h₁ h₂
      intro z hz
      exact hit_limit _ _ (hy.add hz) (fun h => h₁ (by linarith)) (fun h => h₂ (by linarith))
    have h := weighted_step freq_weight j hb hm
    rw [hit_integral] at h
    rw [List.length_cons,List.length_nil,pow_one,List.map_cons,List.map_nil,Model.dens]
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with X hx
    rw [interval_cons hx]
    simp only [F,interval_nil]
  | cons k a ih =>
    let c := (1/2:ℝ)^(k::a).length
    let F (X : ℕ) (x : ℝ) := interval u v (k::a) X (y X + x)
    let g (x : ℝ) := c * Model.posInt (Set.Ioc (u-(t+x)) (v-(t+x)))
      (Model.dens ((k::a).map forget))
    have hb : Bounded F := by
      obtain ⟨B,hB,h⟩ := interval_bound (k::a) u v
      exact ⟨B,hB,h.mono fun X hX x => hX (y X+x)⟩
    have hm : Moving F g := Eventually.of_forall fun _ _ hz => ih k (hy.add hz)
    have h := weighted_step freq_weight j hb hm
    have hc : 0 ≤ c := by unfold c; positivity
    have he : Model.posInt Set.univ (fun x => Model.band (forget j) x * g x) =
        c * Model.posInt (Set.Ioc (u-t) (v-t)) (Model.dens ((j::k::a).map forget)) := by
      rw [List.map_cons,List.map_cons,Model.dens,← conv_strip,← posInt_mul hc]
      exact congrArg (Model.posInt Set.univ) (funext fun x => by
        simp only [g,sub_add_eq_sub_sub,List.map_cons]; rw [mul_left_comm])
    rw [he,← mul_assoc] at h
    rw [List.length_cons,pow_succ',show (1/2:ℝ)^(k::a).length = c from rfl]
    apply h.congr'
    filter_upwards [eventually_gt_atTop 1] with X hx
    exact (interval_cons hx _ _ _ _ _).symm

def cap (X : ℕ) := 1/(exp (3 * logScale X) - 1)

theorem cap_limit : Tendsto cap atTop (𝓝 0) := by
  have ht : Tendsto (fun X => exp (3 * logScale X) - 1) atTop atTop :=
    (tendsto_exp_atTop.comp (logScale_top.const_mul_atTop (by norm_num : (0:ℝ)<3))).atTop_add
      (tendsto_const_nhds (x:=-1))
  exact ht.const_div_atTop 1

theorem cap_pos {X : ℕ} (hx : 1 < X) : 0 < cap X :=
  one_div_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos (by norm_num) (logScale_pos hx))))

theorem freq_le_cap {X j : ℕ} (hx : 1 < X) {p : Idl} (hp : p ∈ slot X j) : freq p ≤ cap X := by
  obtain ⟨h,_,hl,_⟩ := (mem_slot hx).mp hp
  have he := (coord_gt_iff hx h.ne_zero 3).mp (lt_of_le_of_lt
    (by exact_mod_cast (bin_bounds (forget j)).1) hl)
  exact one_div_le_one_div_of_le (one_div_pos.mp (cap_pos hx)) (by linarith)

def bad (X : ℕ) (a : List ℕ) := ∑ l ∈ packet X a with ¬l.Nodup, weight l

theorem bad_nn (X : ℕ) (a : List ℕ) : 0 ≤ bad X a :=
  sum_nonneg fun _ h => (weight_pos (mem_filter.mp h).1).le

theorem conflict_bound {X : ℕ} (hx : 1 < X) (j : ℕ) (l : List Idl) :
    (∑ p ∈ slot X j with p ∈ l, freq p) ≤ l.length * cap X := by
  have hc : ((slot X j).filter (· ∈ l)).card ≤ l.length :=
    le_trans (card_le_card (show (slot X j).filter (· ∈ l) ⊆ l.toFinset from
      fun _ h => List.mem_toFinset.mpr (mem_filter.mp h).2)) l.toFinset_card_le
  apply (sum_le_sum fun _ hp => freq_le_cap hx (mem_filter.mp hp).1).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (cap_pos hx).le

theorem bad_cons {X : ℕ} (hx : 1 < X) (j : ℕ) (a : List ℕ) :
    bad X (j::a) ≤ (∑ p ∈ slot X j, freq p) * bad X a +
      a.length * cap X * total X a := by
  rw [bad,sum_filter,packet,sum_rows_cons,sum_comm,bad,sum_filter,total,mul_sum,mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro l hl
  have hw := (weight_pos hl).le
  by_cases hn : l.Nodup
  · simp only [List.nodup_cons,hn,and_true,not_not,not_true_eq_false,ite_false,mul_zero,
      zero_add,weight_cons,← sum_filter,← sum_mul]
    rw [← rows_length hl]
    exact mul_le_mul_of_nonneg_right (conflict_bound hx j l) hw
  simp only [List.nodup_cons,hn,and_false,not_false_eq_true,ite_true,weight_cons,← sum_mul]
  exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (cap_pos hx).le) hw)

theorem bad_limit (a : List ℕ) : Tendsto (fun X => bad X a) atTop (𝓝 0) := by
  induction a with
  | nil => simp [bad,packet,rows,sum_filter]
  | cons j a ih =>
    obtain ⟨c,hc⟩ := total_limit a
    have h := ((freq_weight.slot_total j).mul ih).add ((cap_limit.const_mul (a.length:ℝ)).mul hc)
    rw [mul_zero,mul_zero,zero_mul,zero_add] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · exact Eventually.of_forall fun X => bad_nn X _
    exact (eventually_gt_atTop 1).mono fun X hx => bad_cons hx _ _

def stripSum (X : ℕ) (a : List ℕ) (u v : ℝ) :=
  ∑ l ∈ distinct X a, weight l * hit u v (excess X a l)

theorem strip_bound (X : ℕ) (a : List ℕ) (u v : ℝ) :
    interval u v a X 0 - bad X a ≤ stripSum X a u v ∧
      stripSum X a u v ≤ interval u v a X 0 := by
  let f (l : List Idl) := weight l * hit u v (excess X a l)
  have h₁ : 0 ≤ ∑ l ∈ packet X a with ¬l.Nodup, f l :=
    sum_nonneg fun _ hl => mul_nonneg (weight_pos (mem_filter.mp hl).1).le
      (by unfold hit; split <;> simp)
  have h₂ : (∑ l ∈ packet X a with ¬l.Nodup, f l) ≤ bad X a :=
    sum_le_sum fun _ hl => mul_le_of_le_one_right (weight_pos (mem_filter.mp hl).1).le
      (by unfold hit;split <;> simp)
  have he : stripSum X a u v + (∑ l ∈ packet X a with ¬l.Nodup, f l) =
      interval u v a X 0 := by
    simp only [interval,zero_add]
    exact sum_filter_add_sum_filter_not (packet X a) List.Nodup f
  constructor <;> linarith

theorem strip_limit {a : List ℕ} (ha : a ≠ []) (u v : ℝ) :
    Tendsto (fun X => stripSum X a u v) atTop
      (𝓝 ((1/2:ℝ)^a.length * Model.posInt (Set.Ioc u v) (Model.dens (a.map forget)))) := by
  obtain ⟨j,a,rfl⟩ := List.exists_cons_of_ne_nil ha
  have h := interval_limit j a u v (tendsto_const_nhds (x:=0))
  rw [sub_zero,sub_zero] at h
  have hl := h.sub (bad_limit (j::a))
  rw [sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl h
    (fun X => (strip_bound X _ _ _).1) (fun X => (strip_bound X _ _ _).2)

theorem packet_location {X : ℕ} (hx : 1 < X) {a : List ℕ} {l : List Idl}
    (hl : l ∈ packet X a) :
    (bottom (a.map forget):ℝ) ≤ coord X l.prod ∧ coord X l.prod ≤ top (a.map forget) ∧
      (a ≠ [] → (bottom (a.map forget):ℝ) < coord X l.prod) := by
  induction a generalizing l with
  | nil =>
    have he : l = [] := by simpa [packet,rows] using hl
    simp only [he,List.prod_nil,coord,ell,massN_one,log_one,zero_div,bottom,top,
      List.map_nil,List.sum_nil,Nat.cast_zero,le_refl,ne_eq,not_true_eq_false,
      false_implies,and_self]
  | cons j a ih =>
    obtain _|⟨p,l⟩ := l
    · exact False.elim (nil_notMem_rows hl)
    obtain ⟨hp,hl⟩ := mem_rows_cons.mp hl
    obtain ⟨h₁,h₂,_⟩ := ih hl
    obtain ⟨h,_,hu,hv⟩ := (mem_slot hx).mp hp
    rw [List.prod_cons,coord_mul X h.ne_zero (packet_rough hx hl).1]
    have he : bottom ((j::a).map forget) = left (forget j) + bottom (a.map forget) := rfl
    have he' : top ((j::a).map forget) = right (forget j) + top (a.map forget) := rfl
    rw [he,he',Nat.cast_add,Nat.cast_add]
    exact ⟨add_le_add hu.le h₁,add_le_add hv h₂,fun _ => add_lt_add_of_lt_of_le hu h₁⟩

/-- Index of the last price level available after paying for a divisor. -/
def meshIndex (X : ℕ) (I : Idl) := ⌊(289936 - 10000 * coord X I) / 300⌋₊

theorem mesh_room {X : ℕ} (hx : 1 < X) {a : List ℕ} (ha : Supported a)
    {l : List Idl} (hl : l ∈ packet X a) :
    0 ≤ (289936 - 10000 * coord X l.prod) / 300 ∧ meshIndex X l.prod < 967 := by
  obtain ⟨hb,ht,_⟩ := packet_location hx hl
  have h₁ : 0 ≤ coord X l.prod := (Nat.cast_nonneg _).trans hb
  have h₂ : ((top (a.map forget):ℝ)+3)*10000 ≤ 4999*64 := by exact_mod_cast ha.2
  have h : 0 ≤ (289936 - 10000 * coord X l.prod) / 300 := by linarith
  rw [meshIndex,Nat.floor_lt h]
  norm_num
  constructor <;> linarith

theorem mesh_exponent {X : ℕ} (hx : 1 < X) {a : List ℕ} (ha : Supported a)
    {l : List Idl} (hl : l ∈ packet X a) :
    coord X l.prod + 3 * (1 + meshIndex X l.prod / (100:ℝ)) ≤ 64 * (4999/10000:ℝ) := by
  unfold meshIndex
  linarith [Nat.floor_le (mesh_room hx ha hl).1]

theorem mesh_level {X : ℕ} (hx : 1 < X) {a : List ℕ} (ha : Supported a)
    {l : List Idl} (hl : l ∈ packet X a) :
    massN l.prod * ((X:ℝ)^(3/64:ℝ))^(1 + meshIndex X l.prod / (100:ℝ)) ≤
      (X:ℝ)^(4999/10000:ℝ) := by
  have hn := (packet_rough hx hl).1
  have hp : 0 < (X:ℝ) := by exact_mod_cast (show 0 < X by omega)
  have ht := mul_le_mul_of_nonneg_right (mesh_exponent hx ha hl) (logScale_pos hx).le
  rw [add_mul,coord,ell,div_mul_cancel₀ _ (logScale_pos hx).ne',logScale] at ht
  rw [← cutoff_eq X hx,Real.rpow_def_of_pos (exp_pos _),log_exp,
    Real.rpow_def_of_pos hp,← Real.exp_log (massN_pos hn),← Real.exp_add,Real.exp_le_exp,logScale]
  linarith

theorem mesh_one (X : ℕ) : meshIndex X 1 = 966 := by
  simp only [meshIndex,coord,ell,massN_one,log_one,zero_div,mul_zero,sub_zero]
  rw [Nat.floor_eq_iff (by norm_num)]
  norm_num

theorem tick_max (p : List ℕ) (i : ℕ) : (Model.tick p i:ℝ) =
    max (289936 - 300 * i - 10000 * (bottom p:ℝ)) 0 := by
  change (((289936 - 300*i - 10000*bottom p:ℕ):ℝ)) = _
  rw [Nat.sub_sub]
  by_cases h : 300*i + 10000*bottom p ≤ 289936
  · rw [Nat.cast_sub h]
    have h' : 300*(i:ℝ) + 10000*(bottom p:ℝ) ≤ 289936 := by exact_mod_cast h
    push_cast
    rw [max_eq_left (by linarith)]
    ring
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]
  have h' : 289936 ≤ 300*(i:ℝ) + 10000*(bottom p:ℝ) := by exact_mod_cast le_of_not_ge h
  exact (max_eq_right (by linarith)).symm

theorem mesh_iff {X : ℕ} (hx : 1 < X) {a : List ℕ} (ha : Supported a) (hn : a ≠ [])
    {l : List Idl} (hl : l ∈ packet X a) (i : ℕ) :
    meshIndex X l.prod = i ↔
      (Model.tick (a.map forget) (i+1):ℝ)/10000 < excess X a l ∧
        excess X a l ≤ (Model.tick (a.map forget) i:ℝ)/10000 := by
  have hb := (packet_location hx hl).2.2 hn
  rw [meshIndex,Nat.floor_eq_iff (mesh_room hx ha hl).1,tick_max,tick_max,Nat.cast_add,
    Nat.cast_one,excess,div_lt_iff₀ (by norm_num : (0:ℝ)<10000),
    le_div_iff₀ (by norm_num : (0:ℝ)<10000),max_lt_iff,
    le_max_iff,or_iff_left (by linarith)]
  constructor
  · rintro ⟨h₁,h₂⟩
    exact ⟨⟨by linarith,by linarith⟩,by linarith⟩
  rintro ⟨⟨h₁,_⟩,h₂⟩
  exact ⟨by linarith,by linarith⟩

theorem weight_eq_phi {X : ℕ} {a : List ℕ} {l : List Idl} (hl : l ∈ distinct X a) :
    weight l = 1 / phi l.prod := by
  obtain ⟨hp,hn⟩ := mem_distinct hl
  have he : modulus l.toFinset = l.prod := by
    exact (List.prod_toFinset id hn).trans (congrArg List.prod (List.map_id _))
  have ht : ∀ p ∈ l.toFinset, Prime p := fun p h => packet_primes hp p (List.mem_toFinset.mp h)
  rw [← he,phi_modulus ht,weight,← List.prod_toFinset _ hn,one_div,← prod_inv_distrib]
  apply prod_congr rfl
  intro p _
  exact one_div _

def rawCost (X : ℕ) (up : Bool) (a : List ℕ) :=
  ∑ l ∈ distinct X a, (Model.rate up (meshIndex X l.prod):ℝ) * weight l

def priceAt (X : ℕ) (up : Bool) (I : Idl) := (Model.rate up (meshIndex X I):ℝ) / 10000000000

def priced (X : ℕ) (up : Bool) (a : List ℕ) :=
  (∑ l ∈ distinct X a, priceAt X up l.prod / phi l.prod) / (stab a:ℝ)

theorem priced_eq (X : ℕ) (up : Bool) (a : List ℕ) :
    priced X up a = rawCost X up a / (10000000000 * (stab a:ℝ)) := by
  rw [priced,rawCost,← div_div]
  conv_rhs => rw [Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro l hl
  rw [priceAt,weight_eq_phi hl]
  ring

theorem rawCost_nil (X : ℕ) (up : Bool) : rawCost X up [] = Model.rate up 966 := by
  simp only [rawCost,distinct,packet,rows,sum_filter,sum_singleton,List.nodup_nil,ite_true,
    weight_nil,List.prod_nil,mesh_one,mul_one]

theorem rawCost_eq {X : ℕ} (hx : 1 < X) (up : Bool) {a : List ℕ} (ha : Supported a) (hn : a ≠ []) :
    rawCost X up a = ∑ i ∈ range 967, (Model.rate up i:ℝ) *
      stripSum X a ((Model.tick (a.map forget) (i+1):ℝ)/10000)
        ((Model.tick (a.map forget) i:ℝ)/10000) := by
  simp only [rawCost,stripSum,mul_sum]
  rw [sum_comm (s:=range 967)]
  apply sum_congr rfl
  intro l hl
  have hp := (mem_distinct hl).1
  rw [sum_eq_single_of_mem (meshIndex X l.prod) (mem_range.mpr (mesh_room hx ha hp).2)]
  · rw [hit,ite_eq_left ((mesh_iff hx ha hn hp _).mp rfl),mul_one]
  intro i _ hi
  rw [hit,ite_eq_right (mt (mesh_iff hx ha hn hp i).mpr (Ne.symm hi)),mul_zero,mul_zero]

theorem rawCost_limit (up : Bool) {a : List ℕ} (ha : Supported a) :
    Tendsto (fun X => rawCost X up a) atTop
      (𝓝 ((1/2:ℝ)^a.length * Model.rawPrice up (a.map forget))) := by
  by_cases hn : a = []
  · subst a
    simp [rawCost_nil,Model.rawPrice]
  rw [Model.mass_and_price_model _ _ (by simpa using hn),mul_sum]
  let s (i X : ℕ) := (Model.rate up i:ℝ) *
    stripSum X a ((Model.tick (a.map forget) (i+1):ℝ)/10000)
      ((Model.tick (a.map forget) i:ℝ)/10000)
  apply (tendsto_finsetSum (f:=s) (range 967) ?_).congr'
  · filter_upwards [eventually_gt_atTop 1] with X hx
    exact (rawCost_eq hx up ha hn).symm
  intro i _
  rw [mul_left_comm]
  exact (strip_limit hn _ _).const_mul _

theorem denominator (a : List ℕ) :
    denom a = 2^a.length * ∏ i ∈ a.toFinset, (a.count i).factorial := by
  rw [denom,Source.stab_factorials]

def signedCost (X : ℕ) (up : Bool) (r : Cert.Term) :=
  signedCoeff r * priced X (if r.pos then up else !up) (decode r.code)

def priceW (X : ℕ) (up : Bool) := Model.listSum (signedCost X up) Cert.terms / Cert.unit
def priceV (X : ℕ) := expandV (priced X true)

theorem listSum_limit {α : Type} (l : List α) {f : ℕ → α → ℝ} {g : α → ℝ}
    (h : ∀ a ∈ l, Tendsto (fun X => f X a) atTop (𝓝 (g a))) :
    Tendsto (fun X => Model.listSum (f X) l) atTop (𝓝 (Model.listSum g l)) := by
  induction l with
  | nil => exact tendsto_const_nhds
  | cons a l ih =>
    exact (h a List.mem_cons_self).add (ih fun b hb => h b (List.mem_cons_of_mem _ hb))

theorem listSum_sum {α β : Type} [AddMonoid β] (l : List α) (f : α → β) :
    Model.listSum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [Model.listSum_cons,List.map_cons,List.sum_cons,ih]

end Divisor
open Divisor

/-- Each distinct ordered prime tuple is priced at its own residual level.
The quotient by the digit stabilizer leaves one copy per marked subset. -/
theorem priced_divisor_limit (up : Bool) {a : List ℕ} (ha : Supported a) :
    Tendsto (fun X => priced X up a) atTop (𝓝 (Model.quote up a)) := by
  have h := (rawCost_limit up ha).div_const (10000000000 * (stab a:ℝ))
  have he : (1/2:ℝ)^a.length * Model.rawPrice up (a.map forget) /
      (10000000000 * (stab a:ℝ)) = Model.quote up a := by
    rw [Model.quote,denom,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,one_div,inv_pow]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he] at h
  exact h.congr fun X => (priced_eq X up a).symm

/-- Lower and upper signed prices, reversing the orientation on negative terms. -/
theorem signed_price_limit (up : Bool) :
    Tendsto (fun X => priceW X up) atTop (𝓝 (Model.price up)) := by
  refine (listSum_limit Cert.terms (f:=fun X => signedCost X up) (g:=Model.signedTerm up) ?_).div_const _
  intro r hr
  have h := signed_support hr
  unfold signedCost signedCoeff Model.signedTerm
  by_cases hp : r.pos = true
  · simp only [ite_eq_left hp]
    exact (priced_divisor_limit up h).const_mul _
  simp only [ite_eq_right hp,neg_mul]
  exact ((priced_divisor_limit (!up) h).const_mul _).neg

theorem aux_price_limit : Tendsto priceV atTop (𝓝 Model.auxPrice) := by
  let f (X : ℕ) (r : (ℕ × ℕ) × ℕ) := (r.1.1:ℝ) * priced X true (decode r.2)
  have h := listSum_limit Cert.auxiliary.zipIdx (f:=f) (g:=Model.auxTerm)
    (fun r hr => (priced_divisor_limit true (aux_support hr)).const_mul (r.1.1:ℝ))
  apply (h.div_const (Cert.unit:ℝ)).congr
  intro X
  rw [listSum_sum]
  rfl

end Disc35
end
