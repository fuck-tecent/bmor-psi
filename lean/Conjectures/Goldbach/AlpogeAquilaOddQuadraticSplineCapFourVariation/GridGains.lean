import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.VetoData
import Conjectures.Goldbach.AlpogeAquilaOddQuadraticSplineCapFourVariation.MediumTail

noncomputable section

open Set

namespace AquilaSpline
namespace HardFloor

def scaledInt (n : ℕ) := (n : ℝ)/(fixedScale:ℝ)

def gridPt (n : ℕ) := (n : ℝ)/10000

theorem realNatDiv (n : ℕ) {d : ℕ} (hd : 0 < d) : ((n/d : ℕ) : ℝ) ≤ (n:ℝ)/d := by
  apply (le_div_iff₀ (show (0:ℝ) < d by exact_mod_cast hd)).mpr
  exact_mod_cast Nat.div_mul_le_self n d

theorem shortLogRatio {a b : ℝ} (hb : 0 < b) (hab : b ≤ a) :
    2*((a-b)/(a+b)) ≤ Real.log (a/b) := by
  let t := (a-b)/(a+b)
  have had : 0 < a+b := by linarith
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hab) had.le
  have ht' : t < 1 := (div_lt_one had).mpr (by linarith)
  have he : (1+t)/(1-t) = a/b := by
    apply (div_eq_iff (sub_pos.mpr ht').ne').mpr
    dsimp [t]
    field_simp
    ring
  have h := Real.sum_range_le_log_div ht ht' 1
  rw [he] at h
  simp only [Finset.sum_range_one, mul_zero,zero_add,pow_one,Nat.cast_zero,div_one] at h
  dsimp [t] at h
  linarith

theorem sparseLog_lower {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) : scaledInt (sparseLog n d) ≤ Real.log ((n:ℝ)/d) := by
  let k := Nat.log2 (n/d)
  let b := d*2^k
  have hb : 0 < b := Nat.mul_pos hd (by positivity)
  have hbn : b ≤ n := by
    simpa only [b,k,mul_comm d] using (Nat.mul_le_of_le_div _ _ _
      (Nat.log2_self_le (Nat.ne_of_gt (Nat.div_pos hn hd))))
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  have hnr : 0 < (n:ℝ) := by exact_mod_cast (hd.trans_le hn)
  have hr := shortLogRatio hbr (show (b:ℝ) ≤ n by exact_mod_cast hbn)
  have he : Real.log ((n:ℝ)/d) = (k:ℝ)*Real.log 2 + Real.log ((n:ℝ)/b) := by
    rw [Real.log_div hnr.ne' hdr.ne',Real.log_div hnr.ne' hbr.ne']
    have hlog : Real.log (b:ℝ) = Real.log (d:ℝ)+(k:ℝ)*Real.log 2 := by
      rw [show (b:ℝ) = (d:ℝ)*(2:ℝ)^k by dsimp [b]; push_cast; rfl,
        Real.log_mul hdr.ne' (by positivity),Real.log_pow]
    linarith
  rw [he]
  have hratio := realNatDiv (fixedScale*(n-b)) (show 0<n+b by omega)
  push_cast [Nat.cast_sub hbn, fixedScale] at hratio
  change ((k*69314718+2*(fixedScale*(n-b)/(n+b)) : ℕ):ℝ)/(fixedScale:ℝ) ≤ _
  push_cast [fixedScale]
  have h2 := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α := ℝ) k)
  rw [div_eq_mul_inv (a := 100000000*((n:ℝ)-b))] at hratio
  rw [div_eq_mul_inv (a := (n:ℝ)-b)] at hr
  nlinarith

def delayedNat (q pre : DustLine) :=
  let h := if q.x < 30000 then 0 else pre.lower
  4*sparseLog q.y q.x*(3*h+4*sparseLog (q.x-10000) 10000)/(9*fixedScale)

theorem high_valid_at (i : ℕ) (hi : i < highTable.length) : gridCheck false highTable i = true :=
  List.all_eq_true.mp high_grid_valid i (List.mem_range.mpr hi)

theorem pair_valid_at (i : ℕ) (hi : i < pairTable.length) : gridCheck true pairTable i = true :=
  List.all_eq_true.mp pair_grid_valid i (List.mem_range.mpr hi)

theorem high_fields {i : ℕ} (hi : i < highTable.length) :
    let q := highTable[i]!
    let p := highTable[q.previous]!
    let t := highTable[i-1]!
    20000 ≤ q.x ∧ q.x < q.y ∧ q.x = (if i=0 then 20000 else t.y) ∧
    q.lower = (if i=0 then 0 else t.lower+t.gain) ∧
    (q.x < 30000 ∨ (q.previous < i ∧ p.x+10000 ≤ q.x)) ∧ q.gain ≤ delayedNat q p := by
  have h := high_valid_at i hi
  unfold gridCheck at h
  simp only [Bool.false_eq_true,ite_false,false_or,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1.1,h.2.2.2.1.2,h.2.2.2.2.1⟩

theorem pair_fields {i : ℕ} (hi : i < pairTable.length) :
    let q := pairTable[i]!
    let t := pairTable[i-1]!
    10000 ≤ q.x ∧ q.x < q.y ∧ q.x = (if i=0 then 10000 else t.y) ∧ q.gain ≤ sparseLog q.y q.x := by
  have h := pair_valid_at i hi
  unfold gridCheck at h
  simp only [ite_true,true_or,true_and,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem mediumTail_mono {s t : ℝ} (hs : 1 ≤ s) (hst : s ≤ t) :
    mediumTail (4/3) s ≤ mediumTail (4/3) t := by
  rcases hs.eq_or_lt with he | he
  · subst s
    rw [mediumTail_initial (4/3) (show (1:ℝ) ∈ Set.Icc 1 2 by constructor <;> norm_num)]
    exact mediumTail_nonneg (by norm_num) hst
  have hl := mediumTail_step (a := (4/3:ℝ)) (by norm_num) he hst
  have hlog := Real.log_nonneg ((one_le_div (zero_lt_one.trans he)).mpr hst)
  have hp := cumulative_ge_one (a := (4/3:ℝ)) (by norm_num) (s-1)
  nlinarith [mul_nonneg (sub_nonneg.mpr hp) hlog]

theorem scaledInt_nonneg (n : ℕ) : 0 ≤ scaledInt n := by dsimp [scaledInt,fixedScale]; positivity

theorem scaledInt_mono {a b : ℕ} (h : a ≤ b) : scaledInt a ≤ scaledInt b := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

theorem scaledInt_add (a b : ℕ) : scaledInt (a+b) = scaledInt a+scaledInt b := by
  simp [scaledInt,add_div]

theorem gridPt_mono {a b : ℕ} (h : a ≤ b) : gridPt a ≤ gridPt b := by
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by norm_num)

theorem grid_log_at (i j : ℕ) (hi : 0 < i) (hij : i ≤ j) :
    scaledInt (sparseLog j i) ≤ Real.log (gridPt j / gridPt i) := by
  have hj : gridPt j / gridPt i = (j:ℝ)/i := by dsimp [gridPt]; ring
  rw [hj]
  exact sparseLog_lower hi hij

theorem grid_log_delay (i : ℕ) (hi : 20000 ≤ i) :
    scaledInt (sparseLog (i-10000) 10000) ≤ Real.log (gridPt i-1) := by
  have h := sparseLog_lower (n := i-10000) (d := 10000) (by decide) (by omega)
  push_cast [Nat.cast_sub (by omega : 10000 ≤ i)] at h
  have he : (i-10000:ℝ)/10000 = gridPt i-1 := by dsimp [gridPt]; ring
  rwa [he] at h

theorem delayedNat_bound (q p : DustLine) :
    scaledInt (delayedNat q p) ≤
      (4/3)*(scaledInt (if q.x < 30000 then 0 else p.lower)+(4/3)*scaledInt (sparseLog (q.x-10000) 10000))*
        scaledInt (sparseLog q.y q.x) := by
  let h := if q.x < 30000 then 0 else p.lower
  let l := sparseLog q.y q.x
  let v := sparseLog (q.x-10000) 10000
  have he := realNatDiv (4*l*(3*h+4*v)) (d := 9*fixedScale) (by decide)
  change (((4*l*(3*h+4*v)/(9*fixedScale) : ℕ):ℝ)/(fixedScale:ℝ)) ≤
    (4/3)*(scaledInt h+(4/3)*scaledInt v)*scaledInt l
  calc
    _ ≤ ((4*l*(3*h+4*v) : ℕ):ℝ)/(9*fixedScale : ℕ)/(fixedScale:ℝ) := div_le_div_of_nonneg_right he (Nat.cast_nonneg _)
    _ = _ := by dsimp only [scaledInt,fixedScale]; push_cast; ring

theorem high_analytic (i : ℕ) (hi : i < highTable.length) :
    let q := highTable[i]!
    scaledInt q.lower ≤ mediumTail (4/3) (gridPt q.x) ∧
    scaledInt (q.lower+q.gain) ≤ mediumTail (4/3) (gridPt q.y) ∧
    scaledInt q.gain ≤ mediumTail (4/3) (gridPt q.y)-mediumTail (4/3) (gridPt q.x) := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    let q := highTable[i]!
    let p := highTable[q.previous]!
    let last := highTable[i-1]!
    obtain ⟨hx,hxy,hchain,hbase,hprevious,hgain⟩ := high_fields hi
    change 20000 ≤ q.x at hx
    change q.x < q.y at hxy
    change q.x = (if i=0 then 20000 else last.y) at hchain
    change q.lower = (if i=0 then 0 else last.lower+last.gain) at hbase
    change q.x < 30000 ∨ (q.previous < i ∧ p.x+10000 ≤ q.x) at hprevious
    change q.gain ≤ delayedNat q p at hgain
    have hs : 2 ≤ gridPt q.x := by dsimp [gridPt]; apply (le_div_iff₀ (by norm_num)).mpr; norm_num; exact_mod_cast hx
    have ht := gridPt_mono hxy.le
    have hb : scaledInt q.lower ≤ mediumTail (4/3) (gridPt q.x) := by
      by_cases hzero : i=0
      · rw [hbase,ite_eq_left hzero]
        exact (by simp [scaledInt] : scaledInt 0 = 0).le.trans (mediumTail_nonneg (by norm_num) (by linarith))
      · rw [hbase,hchain,ite_eq_right hzero,ite_eq_right hzero]
        exact (ih (i-1) (by omega) (by omega)).2.1
    have hprev : scaledInt (if q.x < 30000 then 0 else p.lower) ≤ mediumTail (4/3) (gridPt q.x-1) := by
      rcases hprevious with hprev | hprev
      · rw [ite_eq_left hprev]
        exact (by simp [scaledInt] : scaledInt 0 = 0).le.trans (mediumTail_nonneg (by norm_num) (by linarith))
      · by_cases hh : q.x < 30000
        · rw [ite_eq_left hh]
          exact (by simp [scaledInt] : scaledInt 0 = 0).le.trans (mediumTail_nonneg (by norm_num) (by linarith))
        rw [ite_eq_right hh]
        have hpl := (ih q.previous hprev.1 (hprev.1.trans hi)).1
        have hpx := (high_fields (hprev.1.trans hi)).1
        change 20000 ≤ p.x at hpx
        have hp1 : 1 ≤ gridPt p.x := by dsimp [gridPt]; apply (le_div_iff₀ (by norm_num)).mpr; norm_num; exact_mod_cast (by omega : 10000 ≤ p.x)
        have hple : gridPt p.x ≤ gridPt q.x-1 := by
          have hcast : (p.x:ℝ)+10000 ≤ q.x := by exact_mod_cast hprev.2
          dsimp [gridPt]
          linarith
        exact hpl.trans (mediumTail_mono hp1 hple)
    have h1 := grid_log_delay q.x hx
    have h0 := grid_log_at q.x q.y (by omega) hxy.le
    have hsum := add_le_add hprev (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 4/3))
    have hns : 0 ≤ scaledInt (if q.x < 30000 then 0 else p.lower)+(4/3)*scaledInt (sparseLog (q.x-10000) 10000) := by
      have hn := scaledInt_nonneg (if q.x < 30000 then 0 else p.lower)
      have hn' := scaledInt_nonneg (sparseLog (q.x-10000) 10000)
      linarith
    have hpos : 0 ≤ (4/3)*(mediumTail (4/3) (gridPt q.x-1)+(4/3)*Real.log (gridPt q.x-1)) :=
      mul_nonneg (by norm_num) (hns.trans hsum)
    have hfinal := ((scaledInt_mono hgain).trans (delayedNat_bound q p)).trans
       ((mul_le_mul (mul_le_mul_of_nonneg_left hsum (by norm_num : (0:ℝ) ≤ 4/3)) h0 (scaledInt_nonneg _) hpos).trans
         (mediumTail_step_delayed (a := (4/3:ℝ)) (by norm_num) hs ht))
    exact ⟨hb, by rw [scaledInt_add]; linarith, hfinal⟩

theorem pair_analytic (i : ℕ) (hi : i < pairTable.length) :
    let q := pairTable[i]!
    scaledInt q.gain ≤ Real.log (gridPt q.y) - Real.log (gridPt q.x) := by
  let q := pairTable[i]!
  obtain ⟨hx,hxy,_,hg⟩ := pair_fields hi
  change 10000 ≤ q.x at hx
  change q.x < q.y at hxy
  have hp : 0 < gridPt q.x := by dsimp [gridPt]; exact div_pos (by exact_mod_cast (by omega : 0 < q.x)) (by norm_num)
  have he := (scaledInt_mono hg).trans (grid_log_at q.x q.y (by omega) hxy.le)
  rwa [Real.log_div (hp.trans_le (gridPt_mono hxy.le)).ne' hp.ne'] at he

def gridEdge (ls : List DustLine) (base i : ℕ) : ℝ :=
  gridPt (if i=0 then base else ls[i-1]!.y)

theorem gridEdge_succ (ls : List DustLine) (base i : ℕ) :
    gridEdge ls base (i+1) = gridPt ls[i]!.y := by simp [gridEdge]

theorem telescoped_gain {f : ℝ → ℝ} (hf : Monotone f) (b w : ℕ → ℝ) (t : ℝ) (N : ℕ)
    (h : ∀ i < N, b i ≤ b (i+1) ∧ w i ≤ f (b (i+1))-f (b i)) :
    (∑ i ∈ Finset.range N, if b (i+1) ≤ t then w i else 0) ≤
      f (min t (b N))-f (min t (b 0)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    have hprev := ih (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))
    obtain ⟨hab,hw⟩ := h n (Nat.lt_succ_self _)
    rw [Finset.sum_range_succ]
    by_cases he : b (n+1) ≤ t
    · rw [ite_eq_left he,min_eq_right he]
      rw [min_eq_right (hab.trans he)] at hprev
      linarith
    · rw [ite_eq_right he,add_zero]
      exact hprev.trans (sub_le_sub_right (hf (min_le_min_left _ hab)) _)

theorem grid_gain_bound (ls : List DustLine) (base : ℕ) {f : ℝ → ℝ}
    (hf : Monotone f) (hn : ∀ z, 0 ≤ f z) (t : ℝ)
    (hp : ∀ i < ls.length, let q := ls[i]!
      gridPt q.x = gridEdge ls base i ∧ q.x ≤ q.y ∧ scaledInt q.gain ≤ f (gridPt q.y)-f (gridPt q.x)) :
    (∑ i ∈ Finset.range ls.length, if gridPt ls[i]!.y ≤ t then scaledInt ls[i]!.gain else 0) ≤ f t := by
  have h := telescoped_gain hf (gridEdge ls base) (fun i ↦ scaledInt ls[i]!.gain) t ls.length (by
    intro i hi
    obtain ⟨ha,hb,hc⟩ := hp i hi
    rw [gridEdge_succ,← ha]
    exact ⟨gridPt_mono hb,hc⟩)
  simp only [gridEdge_succ] at h
  exact h.trans ((sub_le_self _ (hn _)).trans (hf (min_le_left _ _)))

theorem high_envelope (t : ℝ) (ht : 1 ≤ t) :
    (∑ i ∈ Finset.range highTable.length,
      if gridPt highTable[i]!.y ≤ t then scaledInt highTable[i]!.gain else 0) ≤ mediumTail (4/3) t := by
  let f := fun z ↦ mediumTail (4/3) (max 2 z)
  have hf : Monotone f := fun x y h ↦ mediumTail_mono (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _)) (max_le_max_left _ h)
  have hn (z : ℝ) : 0 ≤ f z := mediumTail_nonneg (by norm_num) (le_trans (by norm_num : (1:ℝ) ≤ 2) (le_max_left _ _))
  have he := grid_gain_bound highTable 20000 hf hn t (by
    intro i hi
    let q := highTable[i]!
    obtain ⟨hx,hxy,hbase,_,_,_⟩ := high_fields hi
    change 20000 ≤ q.x at hx
    change q.x < q.y at hxy
    have hx' : 2 ≤ gridPt q.x := by dsimp [gridPt]; apply (le_div_iff₀ (by norm_num)).mpr; norm_num; exact_mod_cast hx
    have hg := (high_analytic i hi).2.2
    refine ⟨congrArg gridPt hbase,hxy.le,?_⟩
    change scaledInt q.gain ≤ f (gridPt q.y)-f (gridPt q.x)
    simpa only [f,max_eq_right hx',max_eq_right (hx'.trans (gridPt_mono hxy.le))] using hg)
  by_cases hh : 2 ≤ t
  · simpa only [f,max_eq_right hh] using he
  · change _ ≤ mediumTail (4/3) (max 2 t) at he
    rw [max_eq_left (le_of_not_ge hh), mediumTail_initial (4/3) (show (2:ℝ) ∈ Icc 1 2 by constructor <;> norm_num)] at he
    exact he.trans (mediumTail_nonneg (by norm_num) ht)

theorem pair_envelope (t : ℝ) :
    (∑ i ∈ Finset.range pairTable.length,
      if gridPt pairTable[i]!.y ≤ t then scaledInt pairTable[i]!.gain else 0) ≤ Real.log (max 1 t) := by
  let f := fun z ↦ Real.log (max 1 z)
  have hp (z : ℝ) : 0 < max 1 z := zero_lt_one.trans_le (le_max_left _ _)
  have hf : Monotone f := fun x y h ↦ Real.log_le_log (hp x) (max_le_max_left _ h)
  exact grid_gain_bound pairTable 10000 hf (fun z ↦ Real.log_nonneg (le_max_left _ _)) t (by
    intro i hi
    let q := pairTable[i]!
    obtain ⟨hx,hxy,hbase,_⟩ := pair_fields hi
    change 10000 ≤ q.x at hx
    change q.x < q.y at hxy
    have hx' : 1 ≤ gridPt q.x := by dsimp [gridPt]; apply (le_div_iff₀ (by norm_num)).mpr; norm_num; exact_mod_cast hx
    have hg := pair_analytic i hi
    refine ⟨congrArg gridPt hbase,hxy.le,?_⟩
    change scaledInt q.gain ≤ f (gridPt q.y)-f (gridPt q.x)
    simpa only [f,max_eq_right hx',max_eq_right (hx'.trans (gridPt_mono hxy.le))] using hg)

end HardFloor
end AquilaSpline
