import Mathlib
import Conjectures.Goldbach.AgocImagZnegFortyoneAllplaneIrreducibleConjecture.Distribution

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*} [DecidableEq ι]

theorem expansion (x : Finset α) (m : ι → α → Prop) (s : Finset ι)
    (u v : ι → ℝ) :
    (∑ a ∈ x, ∏ i ∈ s, (if m i a then u i else v i)) =
      ∑ d ∈ s.powerset, tally x m d * coeff (u-v) d * coeff v (s \ d) := by
  have he (a : α) : (∏ i ∈ s, (if m i a then u i else v i)) =
      ∑ d ∈ s.powerset,
        (if allHit m d a then (1:ℝ) else 0) * coeff (u-v) d * coeff v (s \ d) := by
    have h (i : ι) : (if m i a then u i else v i) =
        (if m i a then (u-v) i else 0) + v i := by
      simp only [Pi.sub_apply]
      split <;> ring
    simp_rw [h]
    rw [prod_add]
    refine sum_congr rfl fun d _ => ?_
    rw [prod_ite_zero]
    unfold allHit coeff
    split_ifs <;> simp
  simp_rw [he]
  rw [sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_mul,← sum_mul,sum_boole]
  rfl

theorem model_expansion (s : Finset ι) (u v g : ι → ℝ) (y : ℝ) :
    y * (∏ i ∈ s, (g i * u i + (1-g i) * v i)) =
    ∑ d ∈ s.powerset, y * coeff g d * coeff (u-v) d * coeff v (s \ d) := by
  have he (i : ι) : g i * u i + (1-g i) * v i = g i * (u-v) i + v i := by
    simp only [Pi.sub_apply]
    ring
  simp_rw [he]
  rw [prod_add,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [prod_mul_distrib]
  simp only [coeff,mul_assoc]

theorem error_expansion (s : Finset ι) (u v g : ι → ℝ) (ε y : ℝ) :
    ε*y * (∏ i ∈ s, (g i * |u i-v i| + |v i|)) =
    ∑ d ∈ s.powerset, ε*y * coeff g d * |coeff (u-v) d| * |coeff v (s \ d)| := by
  rw [prod_add,mul_sum]
  apply sum_congr rfl
  intro d _
  rw [prod_mul_distrib]
  simp only [coeff,mul_assoc,Pi.sub_apply,Finset.abs_prod]

end Mine41
end

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*} [DecidableEq ι]

variable {x : Finset α} {m : ι → α → Prop} {w g : ι → ℝ}
    {s a b : Finset ι} {y ε t : ℝ}

omit [DecidableEq ι] in
theorem wt_mono (hw : ∀ i ∈ s, 0 ≤ w i) (ha : a ⊆ s) : wt w a ≤ wt w s :=
  sum_le_sum_of_subset_of_nonneg ha (fun i h _ => hw i h)

theorem wt_union (hw : ∀ i ∈ a ∪ b, 0 ≤ w i) : wt w (a ∪ b) ≤ wt w a + wt w b := by
  have h : wt w (a ∪ b) + wt w (a ∩ b) = wt w a + wt w b := sum_union_inter
  have h' : 0 ≤ ∑ i ∈ a ∩ b, w i :=
    sum_nonneg fun i hi => hw i (mem_union_left _ (mem_inter.mp hi).1)
  unfold wt at h ⊢
  linarith

theorem Level.compare (h : Level x m w g s y ε t) (hw : ∀ i ∈ s, 0 ≤ w i)
    (ha : a ⊆ s) (ht : wt w a ≤ t) (u v : ι → ℝ) :
    |(∑ z ∈ x, ∏ i ∈ a, (if m i z then u i else v i)) -
        y * (∏ i ∈ a, (g i * u i + (1-g i) * v i))| ≤
      ε * y * (∏ i ∈ a, (g i * |u i-v i| + |v i|)) := by
  rw [expansion,model_expansion,error_expansion,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hd => ?_)
  have hda := mem_powerset.mp hd
  have hb := h d (hda.trans ha) ((wt_mono (fun i hi => hw i (ha hi)) hda).trans ht)
  rw [← sub_mul,← sub_mul,abs_mul,abs_mul]
  gcongr

end Mine41
end

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*} [DecidableEq ι]

def odds (g : ι → ℝ) (i : ι) := g i / (1-g i)
def V (g : ι → ℝ) (s : Finset ι) := ∏ i ∈ s, (1-g i)

def Regular (g : ι → ℝ) (s : Finset ι) : Prop :=
  ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ 1/2

variable {s d : Finset ι} {g : ι → ℝ} {i : ι}

omit [DecidableEq ι] in
theorem Regular.sub (h : Regular g s) (hd : d ⊆ s) : Regular g d :=
  fun i hi => h i (hd hi)

omit [DecidableEq ι] in
theorem Regular.pos (h : Regular g s) (hi : i ∈ s) : 0 < 1-g i := by
  linarith [(h i hi).2]

omit [DecidableEq ι] in
theorem Regular.odds_nonneg (h : Regular g s) (hi : i ∈ s) : 0 ≤ odds g i :=
  div_nonneg (h i hi).1 (h.pos hi).le

omit [DecidableEq ι] in
theorem Regular.odds_le (h : Regular g s) (hi : i ∈ s) : odds g i ≤ 1 := by
  rw [odds,div_le_iff₀ (h.pos hi)]
  linarith [(h i hi).2]

omit [DecidableEq ι] in
theorem Regular.odds_eq (h : Regular g s) (hi : i ∈ s) :
    (1-g i) * odds g i = g i := by
  rw [odds,mul_div_cancel₀ _ (h.pos hi).ne']

omit [DecidableEq ι] in
theorem Regular.g_le_odds (h : Regular g s) (hi : i ∈ s) : g i ≤ odds g i := by
  linarith [h.odds_eq hi,mul_nonneg (h i hi).1 (h.odds_nonneg hi)]

omit [DecidableEq ι] in
theorem Regular.V_pos (h : Regular g s) : 0 < V g s := prod_pos fun _ hi => h.pos hi

theorem Regular.V_le (h : Regular g s) (hd : d ⊆ s) : V g s ≤ V g d := by
  have he : V g (s \ d) * V g d = V g s := prod_sdiff hd
  rw [← he]
  apply mul_le_of_le_one_left (h.sub hd).V_pos.le
  exact Finset.prod_le_one₀ (fun i hi => (h.pos (Finset.mem_sdiff.mp hi).1).le)
      (fun i hi => sub_le_self _ (h i (Finset.mem_sdiff.mp hi).1).1)

theorem Regular.V_le_one (h : Regular g s) : V g s ≤ 1 :=
  (h.V_le (empty_subset _)).trans_eq (by simp [V])

omit [DecidableEq ι] in
theorem Regular.coeff_nonneg (h : Regular g s) (hd : d ⊆ s) :
    0 ≤ coeff (odds g) d := prod_nonneg fun _ hi => h.odds_nonneg (hd hi)

theorem V_insert (g : ι → ℝ) (hi : i ∉ s) :
    V g (insert i s) = (1-g i) * V g s := prod_insert hi

theorem coeff_insert (g : ι → ℝ) (hi : i ∉ s) :
    coeff g (insert i s) = g i * coeff g s := prod_insert hi

end Mine41
end

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*} [DecidableEq ι]

def score (g : ι → ℝ) (m : ι → α → Prop) (d : Finset ι) (a : α) : ℝ :=
  ∏ i ∈ d, if m i a then -1 else odds g i

def both (d e : Finset ι) (i : ι) (r : ℝ) :=
  (if i ∈ d then r else 1) * (if i ∈ e then r else 1)

theorem cross (g : ι → ℝ) (m : ι → α → Prop) (d e : Finset ι) (a : α) :
    score g m d a * score g m e a =
    ∏ i ∈ d ∪ e, (if m i a then both d e i (-1) else both d e i (odds g i)) := by
  have he (i : ι) : (if m i a then both d e i (-1) else both d e i (odds g i)) =
      both d e i (if m i a then -1 else odds g i) := by split <;> rfl
  simp_rw [he,both]
  rw [prod_mul_distrib,prod_ite_mem,prod_ite_mem,
    inter_eq_right.mpr subset_union_left,inter_eq_right.mpr subset_union_right]
  rfl

variable {s d e : Finset ι} {g : ι → ℝ}

theorem orthogonal (hg : Regular g s) (hd : d ⊆ s) (e : Finset ι) (he : e ⊆ s) :
    (∏ i ∈ d ∪ e,
      (g i * both d e i (-1) + (1-g i) * both d e i (odds g i))) =
        if d = e then coeff (odds g) d else 0 := by
  split_ifs with h
  · subst e
    rw [union_idempotent]
    refine prod_congr rfl fun i hi => ?_
    simp only [both,ite_eq_left hi,← mul_assoc]
    have hu := hg.odds_eq (hd hi)
    linarith [congrArg (· * odds g i) hu]
  obtain ⟨i,hi⟩ : ∃ i, ¬(i ∈ d ↔ i ∈ e) := not_forall.mp (mt Finset.ext h)
  have hu : i ∈ d ∪ e := mem_union.mpr (by tauto)
  apply prod_eq_zero hu
  have hx := hg.odds_eq (union_subset hd he hu)
  unfold both
  split_ifs <;> first | solve_by_elim | linarith | tauto

end Mine41
end

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*} [DecidableEq ι]

variable {s d e : Finset ι} {g w : ι → ℝ} {m : ι → α → Prop} {x : Finset α}
    {ε y t : ℝ}

def cost (g : ι → ℝ) (i : ι) := 3 * odds g i

theorem cross_cost (hg : Regular g s) (hd : d ⊆ s) (he : e ⊆ s) (i : ι) (hi : i ∈ d ∪ e) :
    g i * |both d e i (-1) - both d e i (odds g i)| + |both d e i (odds g i)| ≤ cost g i := by
  have hs := union_subset hd he hi
  have hn := hg.odds_nonneg hs
  have ho := hg.odds_le hs
  have ha : |both d e i (-1)| = 1 := by unfold both; split_ifs <;> norm_num
  have hb : |both d e i (odds g i)| ≤ odds g i := by
    unfold both
    rw [abs_mul]
    rw [mem_union] at hi
    split_ifs <;> simp only [abs_of_nonneg hn,abs_one,one_mul,mul_one] <;>
      first | exact le_rfl | exact mul_le_of_le_one_right hn ho | tauto
  have hc := abs_sub _ _ |>.trans (add_le_add ha.le hb)
  have hu := mul_le_mul_of_nonneg_left (hc.trans (show 1+odds g i ≤ 2 by linarith))
    (hg i hs).1
  unfold cost
  linarith [hg.g_le_odds hs]

theorem Level.cross_upper (h : Level x m w g s y ε t)
    (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i) (hy : 0 ≤ y) (hr : 0 ≤ ε)
    (hd : d ⊆ s) (he : e ⊆ s) (ht : wt w d + wt w e ≤ t) :
    (∑ a ∈ x, score g m d a * score g m e a) ≤
      y * (if d = e then coeff (odds g) d else 0) + ε*y * coeff (cost g) (d ∪ e) := by
  have hu := union_subset hd he
  have ha := h.compare hw hu ((wt_union (fun i hi => hw i (hu hi))).trans ht)
    (fun i => both d e i (-1)) (fun i => both d e i (odds g i))
  rw [orthogonal hg hd e he] at ha
  simp_rw [cross]
  rw [add_comm, ← sub_le_iff_le_add]
  apply (le_abs_self _).trans (ha.trans _)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hr hy)
  exact Finset.prod_le_prod₀ (fun i hi => add_nonneg
    (mul_nonneg (hg i (hu hi)).1 (abs_nonneg _)) (abs_nonneg _)) (cross_cost hg hd he)

end Mine41
end

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*} [DecidableEq ι]

theorem pair_mass (s : Finset ι) (f : ι → ℝ) :
    (∑ d ∈ s.powerset, ∑ e ∈ s.powerset, coeff f (d ∪ e)) =
      ∏ i ∈ s, (1+3*f i) := by
  induction s using Finset.induction_on with
  | empty => simp [coeff]
  | @insert i s hi ih =>
    rw [prod_insert hi,← ih,sum_powerset_insert hi,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_powerset_insert hi,sum_powerset_insert hi,
      ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib,mul_sum]
    refine sum_congr rfl fun e he => ?_
    have hn : i ∉ d ∪ e :=
      fun h => hi (union_subset (mem_powerset.mp hd) (mem_powerset.mp he) h)
    simp only [insert_union,union_insert,insert_idem,coeff_insert f hn]
    ring

variable {g : ι → ℝ} {s : Finset ι}

theorem pair_cost (hg : Regular g s) (U : Finset (Finset ι)) (hU : U ⊆ s.powerset) :
    (∑ d ∈ U, ∑ e ∈ U, coeff (cost g) (d ∪ e)) ≤ (V g s)⁻¹ ^ 9 := by
  have hpos (d : Finset ι) (hd : d ∈ s.powerset) (e : Finset ι) (he : e ∈ s.powerset) :
      0 ≤ coeff (cost g) (d ∪ e) := by
    have hu := union_subset (mem_powerset.mp hd) (mem_powerset.mp he)
    exact prod_nonneg fun i hi => mul_nonneg (by norm_num) (hg.odds_nonneg (hu hi))
  calc
    _ ≤ ∑ d ∈ s.powerset, ∑ e ∈ s.powerset, coeff (cost g) (d ∪ e) := by
      refine le_trans (sum_le_sum (g := fun d => ∑ e ∈ s.powerset, coeff (cost g) (d ∪ e))
        fun d hd => sum_le_sum_of_subset_of_nonneg hU (fun e he _ => hpos d (hU hd) e he)) ?_
      exact sum_le_sum_of_subset_of_nonneg hU fun d hd _ => sum_nonneg (hpos d hd)
    _ = ∏ i ∈ s, (1+3*cost g i) := pair_mass _ _
    _ ≤ ∏ i ∈ s, ((1-g i)⁻¹ ^ 9) := by
      apply Finset.prod_le_prod₀
      · intro i hi
        have h := hg.odds_nonneg hi
        unfold cost
        positivity
      intro i hi
      have eq : (1-g i)⁻¹ = 1 + odds g i := by
        apply (mul_right_cancel₀ (hg.pos hi).ne')
        rw [inv_mul_cancel₀ (hg.pos hi).ne',add_mul,one_mul,mul_comm (odds g i),hg.odds_eq hi]
        ring
      rw [eq,cost]
      have h := one_add_mul_le_pow (by linarith [hg.odds_nonneg hi] : -2 ≤ odds g i) 9
      norm_num at h
      linarith
    _ = _ := by rw [prod_pow,prod_inv_distrib,V]

end Mine41
end

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*} [DecidableEq ι]

def cut (w : ι → ℝ) (s : Finset ι) (u : ℝ) :=
  s.powerset.filter (fun d => wt w d ≤ u)
def H (g w : ι → ℝ) (s : Finset ι) (u : ℝ) :=
  ∑ d ∈ cut w s u, coeff (odds g) d
def prob (g : ι → ℝ) (s d : Finset ι) := V g s * coeff (odds g) d
def cdf (g w : ι → ℝ) (s : Finset ι) (u : ℝ) :=
  ∑ d ∈ cut w s u, prob g s d

variable {s d : Finset ι} {g w : ι → ℝ} {u : ℝ}

omit [DecidableEq ι] in
theorem mem_cut : d ∈ cut w s u ↔ d ⊆ s ∧ wt w d ≤ u := by simp [cut]

omit [DecidableEq ι] in
theorem cdf_eq (g w : ι → ℝ) (s : Finset ι) (u : ℝ) :
    cdf g w s u = V g s * H g w s u := by
  simp only [cdf,prob,H,mul_sum]

omit [DecidableEq ι] in
theorem H_ge (hg : Regular g s) (w : ι → ℝ) (hu : 0 ≤ u) : 1 ≤ H g w s u := by
  have h : (∅:Finset ι) ∈ cut w s u := by rw [mem_cut]; simp [wt,hu]
  calc
    1 = coeff (odds g) ∅ := by simp [coeff]
    _ ≤ H g w s u := single_le_sum (fun d hd => hg.coeff_nonneg (mem_cut.mp hd).1) h

omit [DecidableEq ι] in
theorem Regular.prob_nonneg (hg : Regular g s) (hd : d ⊆ s) : 0 ≤ prob g s d :=
  mul_nonneg hg.V_pos.le (hg.coeff_nonneg hd)

omit [DecidableEq ι] in
theorem cdf_pos (hg : Regular g s) (w : ι → ℝ) (hu : 0 ≤ u) :
    0 < cdf g w s u := by
  rw [cdf_eq]
  exact mul_pos hg.V_pos (lt_of_lt_of_le zero_lt_one (H_ge hg w hu))

def test (m : ι → α → Prop) (g w : ι → ℝ) (s : Finset ι) (u : ℝ) (a : α) :=
  ∑ d ∈ cut w s u, score g m d a

omit [DecidableEq ι] in
theorem test_lower (x : Finset α) (m : ι → α → Prop) (g w : ι → ℝ) (s : Finset ι) (u : ℝ) :
    survivors x m s * (H g w s u)^2 ≤ ∑ a ∈ x, (test m g w s u a)^2 := by
  have he (a : α) (ha : a ∈ x.filter (safe m s)) : test m g w s u a = H g w s u := by
    have h := (mem_filter.mp ha).2
    exact sum_congr rfl fun d hd =>
      prod_congr rfl fun i hi => ite_eq_right (h i ((mem_cut.mp hd).1 hi))
  calc
    _ = ∑ a ∈ x.filter (safe m s), (H g w s u)^2 := by simp [survivors]
    _ = ∑ a ∈ x.filter (safe m s), (test m g w s u a)^2 :=
      sum_congr rfl fun a ha => by rw [he a ha]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _

end Mine41
end

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*} [DecidableEq ι]

variable {s : Finset ι} {g w : ι → ℝ} {m : ι → α → Prop}
    {x : Finset α} {y ε t u : ℝ}

theorem sum_diagonal (U : Finset (Finset ι)) (f : Finset ι → ℝ) :
    (∑ d ∈ U, ∑ e ∈ U, if d = e then f d else 0) = ∑ d ∈ U, f d := by
  exact sum_congr rfl fun d hd => by simp [hd]

omit [DecidableEq ι] in
theorem sum_square (x : Finset α) (U : Finset (Finset ι)) (f : Finset ι → α → ℝ) :
    (∑ a ∈ x, (∑ d ∈ U, f d a)^2) =
    ∑ d ∈ U, ∑ e ∈ U, ∑ a ∈ x, f d a * f e a := by
  simp_rw [sq,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem Level.test_upper (h : Level x m w g s y ε t)
    (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i) (hy : 0 ≤ y) (hr : 0 ≤ ε)
    (hu : 2*u ≤ t) :
    (∑ a ∈ x, (test m g w s u a)^2) ≤ y * H g w s u + ε*y * (V g s)⁻¹ ^ 9 := by
  unfold test
  rw [sum_square]
  have hx (d : Finset ι) (hd : d ∈ cut w s u) (e : Finset ι) (he : e ∈ cut w s u) :=
    h.cross_upper hg hw hy hr (mem_cut.mp hd).1 (mem_cut.mp he).1
      (by linarith [(mem_cut.mp hd).2,(mem_cut.mp he).2])
  apply (sum_le_sum fun d hd => sum_le_sum (hx d hd)).trans
  simp only [sum_add_distrib,← mul_sum]
  rw [sum_diagonal]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (pair_cost hg _ (filter_subset _ _)) (mul_nonneg hr hy))

end Mine41
end

open Finset Filter Topology
noncomputable section
namespace Mine41

open scoped Classical
variable {ι α : Type*} [DecidableEq ι]

theorem selberg_ineq {A h v y ε : ℝ} (hv : 0 < v) (hh : 1 ≤ h) (hy : 0 ≤ y)
    (he : 0 ≤ ε) (ha : A*h^2 ≤ y*h + ε*y*v⁻¹^9) :
    A ≤ y*v*((v*h)⁻¹ + ε*v⁻¹^10) := by
  have hp : 0 < h := zero_lt_one.trans_le hh
  apply (mul_le_mul_iff_left₀ (pow_pos hp 2)).mp
  apply ha.trans
  have hi : y*v*((v*h)⁻¹ + ε*v⁻¹^10)*h^2 = y*h + ε*y*v⁻¹^9*h^2 := by
    field_simp
  rw [hi]
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hh))

theorem Level.selberg {s : Finset ι} {g w : ι → ℝ} {m : ι → α → Prop}
    {x : Finset α} {y ε t u : ℝ} (h : Level x m w g s y ε t)
    (hg : Regular g s) (hw : ∀ i ∈ s, 0 ≤ w i) (hy : 0 ≤ y) (hr : 0 ≤ ε)
    (hu : 0 ≤ u) (hut : 2*u ≤ t) :
    survivors x m s ≤ y * V g s * ((cdf g w s u)⁻¹ + ε*(V g s)⁻¹ ^ 10) := by
  rw [cdf_eq]
  exact selberg_ineq hg.V_pos (H_ge hg w hu) hy hr
    ((test_lower x m g w s u).trans (h.test_upper hg hw hy hr hut))

end Mine41
end
