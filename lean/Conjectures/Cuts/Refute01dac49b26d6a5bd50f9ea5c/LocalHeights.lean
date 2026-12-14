import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Geometry
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Arith01
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior106
import Conjectures.Cuts.Refute01dac49b26d6a5bd50f9ea5c.Prior101

-- Section ArithmeticHeight
section
noncomputable section
namespace RationalDistance
open Module Filter Real NumberField OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.ABC

lemma archLogPos : 0 ≤ log 2 := log_nonneg (by norm_num)
lemma ratDen (q : ℚ) : log q.den ≤ height q := by
  rw [height_eq,Module.finrank_self,Nat.cast_one,div_one,Rat.logHeight₁_eq_log_max]
  exact log_le_log (by exact_mod_cast q.den_pos) (by exact_mod_cast le_max_right _ _)

lemma fieldHeightRules {B : Type} {F : B → Type} [∀ i, Field (F i)] [∀ i, NumberField (F i)] :
    HeightRules (fun i (x : F i) => height x) (log 2) := by
  refine ⟨fun _ x y => ?_,fun _ x y => height_mul_le x y,fun _ x y => height_div_le x y,?_⟩
  · rw [add_comm _ (log _)]
    exact height_add_le _ _
  · intro r
    exact ⟨height r,fun i => (height_map (algebraMap ℚ (F i)) r).le⟩

lemma ratCut {B : Type} (F : B → Type) [∀ i, Field (F i)] [∀ i, NumberField (F i)] (M : ℝ) :
    ∃ S : Finset ℚ, ∀ i r, height ((r:ℚ) : F i) ≤ M → r ∈ S := by
  refine ⟨(NumberField.finite_setOfPred_logHeight₁_le ℚ M).toFinset,?_⟩
  intro i r hr
  change height ((algebraMap ℚ (F i)) r) ≤ M at hr
  rw [height_map,height_eq,Module.finrank_self,Nat.cast_one,div_one] at hr
  rw [Set.Finite.mem_toFinset,Set.mem_ofPred_eq]
  exact hr

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

lemma QuadraticPair.discrBound {x y : K} (g : QuadraticPair x y)
    (hdim : finrank ℚ K = 2) :
    logRootDiscriminant K ≤ 4*log 2+8*(height x+height y) := by
  obtain ⟨s,t,hs,ht⟩ := g.coeff
  let d : ℕ := s.den*t.den
  have dn : d ≠ 0 := mul_ne_zero s.den_ne_zero t.den_ne_zero
  have ln : log d ≤ log 2 + 2*(height x+height y) := by
    rw [show (d:ℝ)=s.den*t.den by exact_mod_cast rfl,
      log_mul (by exact_mod_cast s.den_ne_zero) (by exact_mod_cast t.den_ne_zero)]
    have a := height_add_le x y
    have b := height_mul_le x y
    rw [hs,show (s:K) = algebraMap ℚ K s by rfl,height_map] at a
    rw [ht,show (t:K) = algebraMap ℚ K t by rfl,height_map] at b
    linarith only [a,b,ratDen s,ratDen t]
  let D := log 2 + 4*(height x+height y)
  obtain ⟨basis,hb⟩ := basisTwo g.irrational dn hdim
  have hi (i) : IsIntegral ℤ (basis i) := by
    rcases hb i with e|e
    · rw [e]; exact clearDen hs ht
    · rw [e]; exact isIntegral_one
  have ht' (i) (v : InfinitePlace K) : v (basis i) ≤ exp D := by
    rcases hb i with e|e
    · rw [e,map_mul,v.map_natCast]
      have a : v x ≤ exp ((finrank ℚ K:ℝ)*height x) := abv_le_height (.inf v) x
      rw [hdim,Nat.cast_ofNat] at a
      calc
        (d:ℝ)*v x ≤ d*exp (2*height x) := mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _)
        _ = exp (log d + 2*height x) := by rw [exp_add,exp_log (by exact_mod_cast Nat.pos_of_ne_zero dn)]
        _ ≤ exp D := exp_le_exp.mpr (by unfold D; linarith only [ln,height_nonneg y])
    · rw [e,map_one]
      exact one_le_exp_iff.mpr (by unfold D; linarith only [archLogPos,height_nonneg x,height_nonneg y])
  have t' := logRootDiscriminant_le_of_basis basis hi ht'
  rw [hdim,Nat.cast_ofNat] at t'
  unfold D at t'
  linarith only [t']

def increments (x : Fin n → K) (p : Label n × Label n) :=
  diff (full x) p.1 p.2

def radiusLog (x : Fin n → K) (v : Place K) := log (v.abvMax (increments x))
def diameter (x : Fin n → K) := projectiveHeight (increments x)
def localLog (v : Place K) (x : K) := log (v.abv x)

lemma unit_inc (x : Fin n → K) :
    increments x (Fin.succ (0 : Fin (n+1)),0) = 1 := by
  unfold increments diff; rw [full_one,full_zero,sub_zero]

lemma abv_le_radius (x : Fin n → K) (v : Place K) :
    1 ≤ v.abvMax (increments x) := by
  have h := v.le_abvMax (Set.finite_range (increments x)) (Fin.succ (0 : Fin (n+1)),0)
  rw [unit_inc,map_one] at h
  exact h

lemma radiusSpec {x : Fin n → K} (hx : Function.Injective (full x)) (v : Place K) :
    Radius (localLog v) (full x) (radiusLog x v) := by
  constructor
  · intro i j hij
    exact log_le_log (v.abv.pos (diff_ne hx hij)) (v.le_abvMax (Set.finite_range (increments x)) (i,j))
  · obtain ⟨⟨i,j⟩,e⟩ := v.exists_eq_abvMax (Set.finite_range (increments x))
    refine ⟨i,j,?_,congrArg log e⟩
    intro eq
    subst j
    have t := (abv_le_radius x v).trans_eq e.symm
    simp [increments,diff] at t
    exact (not_le_of_gt zero_lt_one) t

lemma diameterMean (x : Fin n → K) :
    Gauge.HasMean (radiusLog x) (diameter x) := hasMean_projectiveHeight (Set.finite_range _)

lemma height_coord (x : Fin n → K) (j : Fin n) : height (x j) ≤ diameter x := by
  have e : x j = increments x (j.succ.succ,0) := by simp [increments,diff]
  have b := hasMean_height_div (x j) 1
  rw [div_one] at b
  apply b.le (diameterMean x)
  intro v
  apply log_le_log (lt_max_of_lt_right (v.abv.pos one_ne_zero))
  rw [e,map_one]
  exact max_le (v.le_abvMax (Set.finite_range (increments x)) _) (abv_le_radius _ _)

lemma ratioMean {x : Fin n → K} (hx : Function.Injective (full x))
    (i j k : Label n) (h : Dist3 i j k) :
    Gauge.HasMean (fun v : Place K =>
      tri (loss (localLog v) (full x) (radiusLog x v)) i j k) (height (ratio (full x) i j k)) := by
  let p := diff (full x) i k
  let q := diff (full x) i j
  have a := hasMean_height_div p q
  have b : Gauge.HasMean (fun v : Place K => log (v.abv q)) 0 := Gauge.hasMean_log q
  have av := a.sub b
  rw [sub_zero] at av
  have eq (v : Place K) :
      tri (loss (localLog v) (full x) (radiusLog x v)) i j k =
        log (max (v.abv p) (v.abv q)) - log (v.abv q) := by
    rw [tri,if_pos h,loss_of_ne _ _ _ h.1,loss_of_ne _ _ _ h.2.1]
    change max ((radiusLog x v - log (v.abv q)) - (radiusLog x v - log (v.abv p))) 0 = _
    rcases le_total (v.abv p) (v.abv q) with e|e
    · rw [max_eq_right e,sub_self,max_eq_right]
      linarith only [log_le_log (v.abv.pos (show p ≠ 0 from diff_ne hx h.2.1)) e]
    · rw [max_eq_left e,max_eq_left]
      · ring
      · linarith only [log_le_log (v.abv.pos (show q ≠ 0 from diff_ne hx h.1)) e]
  simp_rw [eq]
  exact av

end RationalDistance
end
end

-- Section ArithmeticPlaces
section
/- The finite local cost is at most one value-group step per projection.
   Infinite places pay only with the triangle-inequality allowance. -/
noncomputable section
namespace RationalDistance
open Module Filter Real OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open OAI.NumberTheory.ABC
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def toll (v : Place K) := Gauge.arch v (log 2)

lemma actualLog (v : Place K) : LogPlace (localLog v) (toll v) := by
  refine ⟨fun x => ?_,?_,?_⟩
  · simp [localLog]
  · intro x y hx hy
    rw [localLog,map_mul,log_mul (v.abv.pos hx).ne' (v.abv.pos hy).ne']
    rfl
  · intro x y hx hy hxy
    let t := max (localLog v x) (localLog v y)
    have a : v.abv x ≤ exp t := (log_le_iff_le_exp (v.abv.pos hx)).mp (le_max_left _ _)
    have b : v.abv (-y) ≤ exp t := by
      rw [v.abv.map_neg]
      exact (log_le_iff_le_exp (v.abv.pos hy)).mp (le_max_right _ _)
    apply (log_le_iff_le_exp (v.abv.pos hxy)).mpr
    change v.abv (x-y) ≤ exp (t+Gauge.arch v (log 2))
    rw [sub_eq_add_neg]
    by_cases arch : Gauge.IsArch v
    · rw [Gauge.arch_eq arch,exp_add,exp_log (by norm_num),mul_two]
      exact (v.abv.add_le ..).trans (add_le_add a b)
    · rw [Gauge.arch_eq_zero arch,add_zero]
      exact (Gauge.GaugeCollection.nonarch v arch x (-y)).trans (max_le a b)

lemma discreteFin (v : FinPlace K) : DiscreteLog (localLog v.place) (step v.place) := by
  have g := actualLog v.place
  rw [toll,Gauge.arch_eq_zero (v:=Place.fin v) (Place.not_isInf_fin v)] at g
  refine ⟨g,step_fin_pos v,?_⟩
  intro x hx
  rw [localLog,step_eq_log]
  change ∃ m : ℤ, log (v.abv x) = (m:ℝ)*log v.step
  rw [v.abv_eq_step hx,log_zpow]
  exact ⟨_,rfl⟩

lemma radical_cap (v : Place K) {I : Type} (f : I → K) : penalty v f ≤ step v := by
  unfold penalty
  split
  · exact step_nonneg _
  · exact le_rfl

lemma radical_off (v : Place K) {x : Fin n → K} (hx : Function.Injective (full x))
    (p : Frame n) (h : ∀ j, localLog v (frameEntry x p j) = 0) :
    penalty v (frameEntry x p) = 0 := by
  unfold penalty
  apply if_pos
  intro j
  have he := h j
  unfold localLog at he
  exact (exp_log (v.abv.pos (frame_ne hx p j))).symm.trans ((congrArg exp he).trans exp_zero)

def edgeCost (z : Fin n → K) (v : Place K) :=
  loss (localLog v) (full z) (radiusLog z v)

lemma paidHere {z w : Fin n → K} (hn : n+2=10000) (g : Twins (full z) (full w))
    (v : Place K) {p q : Frame n}
    (hp : Chooses p.val (edgeCost z v)) (hq : Chooses q.val (edgeCost w v)) :
    Pays (edgeCost z v) (edgeCost w v)
      (loss3 (localLog v) (full z) (full w) (radiusLog z v) (radiusLog w v))
      (loss4 (localLog v) (full z) (full w) (radiusLog z v) (radiusLog w v))
      p.val q.val (penalty v (frameEntry z p)) (penalty v (frameEntry w q)) (toll v) := by
  refine (actualLog v).pay hn (Gauge.arch_nonneg _ archLogPos) g.toRegular (radiusSpec g.left v)
    (radiusSpec g.right v) hp hq ?_
  cases v with
  | inf v =>
    left
    constructor <;> unfold penalty <;> split <;> rfl
  | fin v =>
    right
    exact ⟨Gauge.arch_eq_zero (v:=Place.fin v) (Place.not_isInf_fin v) _,
      step v.place,discreteFin v,radical_cap _ _,radical_cap _ _,
      radical_off _ g.left _,radical_off _ g.right _⟩

def chartCharge (z : Fin n → K) (P : Place K → Frame n) (v : Place K) : ℝ :=
  localLog v (jac z (P v)) - penalty v (frameEntry z (P v))

def chartTotal (z : Fin n → K) (P : Place K → Frame n) : ℝ :=
  ∑ᶠ v : Place K, v.weight * chartCharge z P v

lemma chartMean {z : Fin n → K} (hz : Function.Injective (full z)) (hn : n+2=10000)
    (P : Place K → Frame n) :
    Gauge.HasMean (fun v => excess (edgeCost z v) (P v).val (radiusLog z v)
      (penalty v (frameEntry z (P v)))) (chartTotal z P) := by
  have eq (v : Place K) : excess (edgeCost z v) (P v).val (radiusLog z v)
      (penalty v (frameEntry z (P v))) = chartCharge z P v :=
    (actualLog v).excess_jac hn hz _ _ _
  simp_rw [eq]
  refine ⟨Gauge.light_iff_eventually.mpr ?_,rfl⟩
  have ej : ∀ᶠ v : Place K in cofinite, ∀ p, v.abv (jac z p) = 1 :=
    eventually_all.mpr fun p => Place.eventually_one (jac_ne hz p)
  have ef : ∀ᶠ v : Place K in cofinite, ∀ p i, v.abv (frameEntry z p i) = 1 :=
    eventually_all.mpr fun p => eventually_all.mpr fun i => Place.eventually_one (frame_ne hz p i)
  filter_upwards [ej,ef] with v a b
  rw [chartCharge,localLog,a,log_one,penalty,if_pos (b (P v)),sub_zero]

lemma actualSummation : Summation (Gauge.HasMean (P:=Place K)) :=
  ⟨Gauge.hasMean_zero,fun h g => h.add g,fun h g => h.sub g,
    fun c {f x} h => h.const_mul c,fun h g => h.le g⟩

def Appropriate (E : ℝ) (z : Fin n → K) :=
  ∀ p : Place K → Frame n, chartTotal z p ≤ logRootDiscriminant K + E

lemma heightCollapse {z w : Fin n → K} (hn : n+2=10000) (hdim : finrank ℚ K = 2)
    (g : Twins (full z) (full w))
    (up : Appropriate ((diameter z+diameter w)/1000000) z)
    (vp : Appropriate ((diameter z+diameter w)/1000000) w) :
    diameter z + diameter w ≤ 1000000000000000000*log 2 := by
  choose p hp using fun v : Place K =>
    frame_selection ((radiusSpec g.left v).profile (actualLog v) (Gauge.arch_nonneg _ archLogPos) g.left)
  choose q hq using fun v : Place K =>
    frame_selection ((radiusSpec g.right v).profile (actualLog v) (Gauge.arch_nonneg _ archLogPos) g.right)
  have hlog (x : K) : Gauge.HasMean (fun v : Place K => localLog v x) 0 := Gauge.hasMean_log x
  refine heightBudget (ι:=Label n) (K:=K) (L:=localLog) (z:=full z) (w:=full w)
    (D:=logRootDiscriminant K) (p:=fun v => (p v).val) (q:=fun v => (q v).val)
    (r:=fun v => penalty v (frameEntry z (p v))) (s:=fun v => penalty v (frameEntry w (q v)))
    actualSummation ((Fintype.card_fin _).trans hn) hlog (diameterMean z) (diameterMean w)
    (Gauge.hasMean_arch (log 2)) archLogPos (chartMean g.left hn p) (chartMean g.right hn q)
    (by linarith only [up p,vp q]) ?_ (fun v => paidHere hn g v (hp v) (hq v))
  intro i j k d
  exact ⟨_,(ratioMean g.left i j k d).add (ratioMean g.right i j k d),
    (g.trianglePair i j k d).discrBound hdim⟩

end RationalDistance
end
end
