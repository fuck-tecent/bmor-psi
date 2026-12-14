import Mathlib
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Selberg

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

def avg (g : ι → ℝ) (s : Finset ι) (f : Finset ι → ℝ) :=
  ∑ d ∈ s.powerset, prob g s d * f d

theorem avg_add (g : ι → ℝ) (s : Finset ι) (f k : Finset ι → ℝ) :
    avg g s (fun d => f d + k d) = avg g s f + avg g s k := by
  simp only [avg,mul_add,sum_add_distrib]
theorem avg_mul (g : ι → ℝ) (s : Finset ι) (c : ℝ) (f : Finset ι → ℝ) :
    avg g s (fun d => c * f d) = c * avg g s f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun d _ => mul_left_comm _ _ _
theorem avg_sum {κ : Type*} (g : ι → ℝ) (s : Finset ι) (t : Finset κ)
    (f : κ → Finset ι → ℝ) :
    avg g s (fun d => ∑ j ∈ t, f j d) = ∑ j ∈ t, avg g s (f j) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
theorem avg_mono (hg : Regular g s) {f k : Finset ι → ℝ}
    (h : ∀ d ⊆ s, f d ≤ k d) : avg g s f ≤ avg g s k :=
  sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (h d (mem_powerset.mp hd))
    (hg.prob_nonneg (mem_powerset.mp hd))

theorem avg_nonneg (hg : Regular g s) {f : Finset ι → ℝ}
    (h : ∀ d ⊆ s, 0 ≤ f d) : 0 ≤ avg g s f :=
  sum_nonneg fun d hd => mul_nonneg (hg.prob_nonneg (mem_powerset.mp hd)) (h d (mem_powerset.mp hd))

variable [DecidableEq ι]

theorem avg_insert (hi : i ∉ s) (hg : Regular g (insert i s)) (f : Finset ι → ℝ) :
    avg g (insert i s) f = (1-g i)*avg g s f + g i*avg g s (fun d => f (insert i d)) := by
  unfold avg
  rw [sum_powerset_insert hi,mul_sum,mul_sum]
  congr 1
  · refine sum_congr rfl fun d hd => ?_
    simp only [prob,V_insert g hi,mul_assoc]
  refine sum_congr rfl fun d hd => ?_
  have hn : i ∉ d := fun h => hi (mem_powerset.mp hd h)
  rw [prob,prob,V_insert g hi,coeff_insert _ hn]
  have he := hg.odds_eq (mem_insert_self _ _)
  linear_combination V g s * coeff (odds g) d * f (insert i d) * he

end Mine41
end

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

theorem avg_const (hg : Regular g s) (c : ℝ) : avg g s (fun _ => c) = c := by
  induction s using Finset.induction_on with
  | empty => simp [avg,prob,V,coeff]
  | @insert i s hi ih =>
    rw [avg_insert hi hg,ih (hg.sub (subset_insert _ _))]
    ring

theorem avg_le (hg : Regular g s) {f : Finset ι → ℝ} {c : ℝ}
    (h : ∀ d ⊆ s, f d ≤ c) : avg g s f ≤ c :=
  (avg_mono hg (k := fun _ => c) h).trans_eq (avg_const hg c)

def bit (p : Prop) : ℝ := if p then 1 else 0

theorem bit_yes {p : Prop} (hp : p) : bit p = 1 := by simp [bit,hp]
theorem bit_no {p : Prop} (hp : ¬p) : bit p = 0 := by simp [bit,hp]
theorem bit_nonneg (p : Prop) : 0 ≤ bit p := by unfold bit;split <;> norm_num
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit;split <;> norm_num
theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases hp : p
  · rw [bit_yes hp,bit_yes (h hp)]
  rw [bit_no hp]
  exact bit_nonneg _
theorem bit_add_compl (p : Prop) : bit p + bit (¬p) = 1 := by
  by_cases hp : p <;> simp [bit,hp]

theorem cdf_avg (g w : ι → ℝ) (s : Finset ι) (u : ℝ) :
    cdf g w s u = avg g s (fun d => bit (wt w d ≤ u)) := by
  rw [cdf,cut,sum_filter,avg]
  exact sum_congr rfl fun d hd => by
    by_cases h : wt w d ≤ u <;> simp [bit,h]

theorem cdf_nonneg (hg : Regular g s) (w : ι → ℝ) (u : ℝ) : 0 ≤ cdf g w s u := by
  rw [cdf_avg]
  exact avg_nonneg hg fun _ _ => bit_nonneg _

theorem cdf_le_one (hg : Regular g s) (w : ι → ℝ) (u : ℝ) : cdf g w s u ≤ 1 := by
  rw [cdf_avg]
  exact avg_le hg fun _ _ => bit_le _

theorem cdf_mono (hg : Regular g s) (w : ι → ℝ) {u v : ℝ} (hu : u ≤ v) :
    cdf g w s u ≤ cdf g w s v := by
  rw [cdf_avg,cdf_avg]
  exact avg_mono hg fun _ _ => bit_mono fun h => h.trans hu

end Mine41
end

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

theorem grow {P : Finset ι → Prop} [DecidableEq ι] (hd : d ⊆ s) (h : P d)
    (step : ∀ i ∈ s, ∀ a ⊆ s, i ∉ a → P a → P (insert i a)) : P s := by
  have key : ∀ t ⊆ s, Disjoint t d → P (t ∪ d) := by
    intro t
    induction t using Finset.induction_on with
    | empty => simp [h]
    | @insert i t hi ih =>
      rw [disjoint_insert_left,insert_subset_iff,insert_union]
      rintro ⟨ha,hb⟩ ⟨hc,he⟩
      exact step i ha _ (union_subset hb hd)
        (fun hm => (mem_union.mp hm).elim hi hc) (ih hb he)
  simpa only [sdiff_union_of_subset hd] using key (s \ d) sdiff_subset sdiff_disjoint

theorem cdf_sub (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hd : d ⊆ s) (u : ℝ) : cdf g w s u ≤ cdf g w d u := by
  refine grow (P := fun a => a ⊆ s → cdf g w a u ≤ cdf g w d u) hd
    (fun _ => le_rfl) ?_ (Subset.refl _)
  intro i hi a ha hn ih his
  apply le_trans _ (ih ha)
  rw [cdf_avg,cdf_avg,avg_insert hn (hg.sub his)]
  have hb : avg g a (fun b => bit (wt w (insert i b) ≤ u)) ≤
      avg g a (fun b => bit (wt w b ≤ u)) := by
    refine avg_mono (hg.sub ha) fun b hb => bit_mono fun he => ?_
    rw [wt,sum_insert (fun h => hn (hb h))] at he
    unfold wt
    linarith [hw i hi]
  linarith [mul_le_mul_of_nonneg_left hb (hg i hi).1]

theorem avg_hit [DecidableEq ι] (hg : Regular g s) (hi : i ∈ s)
    (f : Finset ι → ℝ) :
    avg g s (fun b => bit (i ∈ b) * f b) =
      g i * avg g (s.erase i) (fun b => f (insert i b)) := by
  have hs : Regular g (insert i (s.erase i)) := by rwa [insert_erase hi]
  have he : avg g (s.erase i) (fun b => bit (i ∈ b) * f b) = 0 := by
    unfold avg
    refine sum_eq_zero fun b hb => ?_
    dsimp only
    rw [bit_no (fun h => notMem_erase _ _ (mem_powerset.mp hb h)),zero_mul,mul_zero]
  nth_rw 1 [← insert_erase hi]
  rw [avg_insert (notMem_erase _ _) hs,he,mul_zero,zero_add]
  simp only [mem_insert_self,bit_yes,one_mul]

end Mine41
end

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

variable [DecidableEq ι]

theorem size_bias (hg : Regular g s) (w : ι → ℝ) (f : Finset ι → ℝ) :
    avg g s (fun d => wt w d * f d) =
      ∑ i ∈ s, w i * (g i * avg g (s.erase i) (fun d => f (insert i d))) := by
  have he (d : Finset ι) (hd : d ⊆ s) :
      wt w d * f d = ∑ i ∈ s, w i * (bit (i ∈ d) * f d) := by
    rw [wt,← inter_eq_right.mpr hd,← filter_mem_eq_inter,sum_filter,sum_mul]
    refine sum_congr rfl fun i hi => ?_
    by_cases h : i ∈ d <;> simp [h,hi,bit]
  calc
    _ = avg g s (fun d => ∑ i ∈ s, w i * (bit (i ∈ d) * f d)) := by
      unfold avg
      exact sum_congr rfl fun d hd => congrArg (_ * ·) (he d (mem_powerset.mp hd))
    _ = _ := by
      rw [avg_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [avg_mul,avg_hit hg hi]

omit [DecidableEq ι] in
theorem tail_avg (g w : ι → ℝ) (s : Finset ι) (hg : Regular g s) (u : ℝ) :
    avg g s (fun d => bit (u < wt w d)) = 1 - cdf g w s u := by
  rw [eq_sub_iff_add_eq,cdf_avg,← avg_add]
  have he (d : Finset ι) : bit (u < wt w d) + bit (wt w d ≤ u) = 1 := by
    rw [← not_lt]
    exact bit_add_compl _
  simp_rw [he,avg_const hg]

end Mine41
end

open Finset
noncomputable section
namespace Mine41

open scoped Classical
variable {ι : Type*} {g w : ι → ℝ} {s d : Finset ι} {i : ι}

theorem tail_recur (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i)
    (M u : ℝ) (hm : ∀ i ∈ s, w i ≤ M) :
    (u+M)*(1-cdf g w s (u+M)) ≤ (∑ i ∈ s, w i * g i) * (1-cdf g w s u) := by
  rw [← tail_avg g w s hg,← avg_mul,sum_mul]
  let f (d : Finset ι) := bit (u+M < wt w d)
  have he : avg g s (fun d => (u+M)*f d) ≤ avg g s (fun d => wt w d*f d) := by
    refine avg_mono hg fun d hd => ?_
    unfold f
    by_cases h : u+M < wt w d
    · exact mul_le_mul_of_nonneg_right h.le (bit_nonneg _)
    rw [bit_no h,mul_zero,mul_zero]
  apply he.trans
  rw [size_bias hg]
  refine sum_le_sum fun i hi => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (hw i hi)
  apply mul_le_mul_of_nonneg_left _ (hg i hi).1
  have hs := hg.sub (erase_subset i s)
  refine le_trans ?_ (sub_le_sub_left (cdf_sub hg hw (erase_subset i s) u) 1)
  rw [← tail_avg _ _ _ hs]
  apply avg_mono hs
  intro d hd
  refine bit_mono fun h => ?_
  rw [wt,sum_insert (fun h => notMem_erase _ _ (hd h))] at h
  unfold wt
  linarith [hm i hi]

end Mine41
end

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*} [DecidableEq ι]

variable {s d : Finset ι} {g w : ι → ℝ} {m : ι → α → Prop}
    {x : Finset α} {y ε t u : ℝ} {i : ι}

theorem Level.hit (h : Level x m w g s y ε t)
    (hd : d ⊆ s) (hi : i ∈ s) (hn : i ∉ d) :
    Level (x.filter (m i)) m w g d (y*g i) ε (t-w i) := by
  intro a ha hw
  have hn' : i ∉ a := fun h => hn (ha h)
  have ht : wt w (insert i a) ≤ t := by
    rw [wt,sum_insert hn']
    unfold wt at hw
    linarith
  have hh := h _ (insert_subset_iff.mpr ⟨hi,ha.trans hd⟩) ht
  have he : tally (x.filter (m i)) m a = tally x m (insert i a) := by
    unfold tally
    congr 2
    ext b
    simp [allHit, and_assoc]
  rw [he,mul_assoc y,← coeff_insert _ hn',mul_assoc ε,mul_assoc y,← coeff_insert _ hn']
  rw [mul_assoc ε] at hh
  exact hh

theorem Level.slice (h : Level x m w g s y ε t)
    (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i) (hy : 0 ≤ y) (hr : 0 ≤ ε)
    (hu : 0 ≤ u) (hut : ∀ i ∈ s, 2*u + w i ≤ t)
    {b : Finset ι} (hb : b ⊆ s) (hd : d ⊆ b) :
    survivors x m d ≤ survivors x m b +
       y*(V g d - V g b)*((cdf g w b u)⁻¹ + ε*(V g b)⁻¹^10) := by
  let K := (cdf g w b u)⁻¹ + ε*(V g b)⁻¹^10
  refine grow (P := fun a => survivors x m d ≤ survivors x m a + y*(V g d - V g a)*K)
    hd (by simp) ?_
  intro i hi a ha hn ih
  have hs := ha.trans hb
  have hgi := hg i (hb hi)
  have hga := hg.sub hs
  have hgb := hg.sub hb
  have h' := (h.hit hs (hb hi) hn).selberg hga (fun i hm => hw i (hs hm))
    (mul_nonneg hy hgi.1) hr hu (by linarith [hut i (hb hi)])
  have h₁ := one_div_le_one_div_of_le (cdf_pos hgb w hu)
    (cdf_sub hgb (fun i h => hw i (hb h)) ha u)
  have h₂ := one_div_le_one_div_of_le hgb.V_pos (hgb.V_le ha)
  simp only [one_div] at h₁ h₂
  have hk : survivors (x.filter (m i)) m a ≤ y*g i * V g a * K := by
    apply h'.trans
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (mul_nonneg hy hgi.1) hga.V_pos.le)
    exact add_le_add h₁ (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr hga.V_pos.le) h₂ 10) hr)
  rw [V_insert g hn]
  have hx : survivors x m (insert i a) + survivors (x.filter (m i)) m a = survivors x m a := by
    convert survivors_insert x m i a using 3
    congr 2
    exact Subsingleton.elim _ _
  linarith only [ih,hk,hx]

end Mine41
end
