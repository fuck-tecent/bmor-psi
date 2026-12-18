import Mathlib

-- A fourth moment variant of Spencer's signing argument.
section
open Finset Real
noncomputable section
namespace LagSum

def bit (t : Finset ℕ) (i : ℕ) : ℝ := if i ∈ t then 1 else -1

def form (s t : Finset ℕ) (a : ℕ → ℝ) := ∑ i ∈ s, bit t i * a i

def diff (s u t : Finset ℕ) := s.filter fun i => bit u i ≠ bit t i

lemma bit_eq {i j : ℕ} (h : j ≠ i) (t : Finset ℕ) : bit (insert i t) j = bit t j := by
  simp [bit, h]

set_option maxHeartbeats 800000 in
lemma fourth (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, |a i| ≤ 1) (x : ℝ) :
    ∑ t ∈ s.powerset, (x + form s t a)^4 ≤
      2^s.card * (x^4 + 6*s.card*x^2 + 3*(s.card:ℝ)^2) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp [form]
  | @insert i s hi ih =>
    have h := ha i (mem_insert_self ..)
    have h1 : (a i)^2 ≤ 1 := by nlinarith [sq_abs (a i),abs_nonneg (a i)]
    have h2 : (a i)^4 ≤ 1 := by nlinarith [sq_nonneg (a i)]
    specialize ih (fun j hj => ha j (mem_insert_of_mem hj))
    rw [sum_powerset_insert hi,card_insert_of_notMem hi,pow_succ]
    push_cast
    have e : ∀ t ∈ s.powerset, form (insert i s) t a = -a i + form s t a := by
      intro t ht
      have hni : i ∉ t := fun h' => hi (mem_powerset.mp ht h')
      simp [form,sum_insert hi,bit,hni]
    have f : ∀ t : Finset ℕ, form (insert i s) (insert i t) a = a i + form s t a := by
      intro t
      unfold form
      rw [sum_insert hi,show bit (insert i t) i = 1 by simp [bit],one_mul]
      congr 1
      exact sum_congr rfl fun j hj => by rw [bit_eq (ne_of_mem_of_not_mem hj hi)]
    simp_rw [f]
    refine le_trans ?_ (le_trans (add_le_add (ih (x - a i)) (ih (x + a i))) ?_)
    · apply add_le_add
      · apply le_of_eq
        apply sum_congr rfl
        intro t ht
        rw [e t ht]
        ring
      · simp only [add_assoc, le_refl]
    · rw [← mul_add]
      have hx : 0 ≤ x^2 := sq_nonneg _
      have hn : 0 ≤ (s.card:ℝ) := by positivity
      rw [mul_assoc ((2:ℝ)^s.card)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith only [h2,mul_le_mul_of_nonneg_right h1 hx,mul_le_mul_of_nonneg_right h1 hn]

lemma hamming (s u : Finset ℕ) :
    ∑ t ∈ s.powerset, exp (-2 * (diff s u t).card) = (1 + exp (-2))^s.card := by
  induction s using Finset.induction_on with
  | empty => simp [diff]
  | @insert i s hi ih =>
    rw [sum_powerset_insert hi,card_insert_of_notMem hi,pow_succ,← ih,
      sum_mul,← sum_add_distrib]
    apply sum_congr rfl
    intro t ht
    have hni : i ∉ t := fun h' => hi (mem_powerset.mp ht h')
    have h : diff s u (insert i t) = diff s u t := by
      apply filter_congr
      intro j hj
      rw [bit_eq (ne_of_mem_of_not_mem hj hi)]
    have hn : i ∉ diff s u t := fun hx => hi (mem_filter.mp hx).1
    have f (v : Finset ℕ) : diff (insert i s) u v =
        if bit u i ≠ bit v i then insert i (diff s u v) else diff s u v := filter_insert ..
    rw [f,f,h]
    by_cases hmem : i ∈ u <;>
      simp only [bit, hmem, hni, mem_insert_self, ite_true, ite_false, ne_eq,
        not_true_eq_false] <;>
      norm_num [hn, mul_add,exp_add]
    ring

def bucket (x : ℝ) : ℕ :=
  if 0 ≤ x then 2 * ⌊x⌋₊ else 2 * ⌊-x⌋₊ - 1

lemma bucket_cost (x : ℝ) : (bucket x : ℝ) ≤ 2*x^4 := by
  have h (y : ℝ) (hy : 0 ≤ y) : (⌊y⌋₊:ℝ) ≤ y^4 := by
    by_cases hl : y < 1
    · rw [Nat.floor_eq_zero.mpr hl,Nat.cast_zero]
      positivity
    · exact (Nat.floor_le hy).trans (le_self_pow₀ (not_lt.mp hl) (by decide))
  unfold bucket
  split
  · rename_i hx
    push_cast
    linarith [h x hx]
  · rename_i hx
    refine le_trans (Nat.cast_le.mpr (Nat.sub_le _ 1)) ?_
    push_cast
    linarith [h (-x) (by linarith)]

lemma bucket_close {x y : ℝ} (h : bucket x = bucket y) : |x-y| ≤ 2 := by
  have f (z : ℝ) (hz : 0 ≤ z) := And.intro (Nat.floor_le hz) (Nat.lt_floor_add_one z)
  unfold bucket at h
  split at h <;> split at h
  · have he : ⌊x⌋₊ = ⌊y⌋₊ := by omega
    have e := f x (by assumption)
    rw [he] at e
    rw [abs_le]
    constructor <;> linarith [f y (by assumption)]
  · have e : ⌊x⌋₊ = 0 ∧ ⌊-y⌋₊ = 0 := by omega
    have a := Nat.lt_floor_add_one x
    have b := Nat.lt_floor_add_one (-y)
    rw [e.1,Nat.cast_zero] at a
    rw [e.2,Nat.cast_zero] at b
    rw [abs_le]
    constructor <;> linarith
  · have e : ⌊-x⌋₊ = 0 ∧ ⌊y⌋₊ = 0 := by omega
    have a := Nat.lt_floor_add_one (-x)
    have b := Nat.lt_floor_add_one y
    rw [e.1,Nat.cast_zero] at a
    rw [e.2,Nat.cast_zero] at b
    rw [abs_le]
    constructor <;> linarith
  · have he : ⌊-x⌋₊ = ⌊-y⌋₊ := by omega
    have e := f (-x) (by linarith)
    rw [he] at e
    rw [abs_le]
    constructor <;> linarith [f (-y) (by linarith)]

end LagSum
end
end

section
open Finset Real
noncomputable section
namespace LagSum

lemma series_cost {q : ℝ} (hq : 1 ≤ q) (s : Finset ℕ) :
    ∑ i ∈ s, exp (-(10*q) * i) ≤ exp (1 / (100*q^2)) := by
  have hq0 : 0 < q := by linarith
  have ht : 2*q ≤ exp q := by
    have hh : q ≤ exp (q-1) := by linarith [add_one_le_exp (q-1)]
    calc
      _ ≤ exp 1 * exp (q-1) := mul_le_mul (by linarith [exp_one_gt_d9]) hh hq0.le (exp_pos _).le
      _ = _ := by rw [← exp_add]; ring_nf
  have ht' : 1+100*q^2 ≤ exp (10*q) := by
    have h10 := pow_le_pow_left₀ (by positivity) ht 10
    have h2 := pow_le_pow_right₀ hq (by decide : 2 ≤ 10)
    have hs := one_le_pow₀ hq (n := 2)
    rw [← exp_nat_mul] at h10
    push_cast at h10
    linarith
  let r := exp (-(10*q))
  have hr : 0 < r := exp_pos _
  have hr1 : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hre : r*(1+100*q^2) ≤ 1 := by
    dsimp [r]
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _),mul_one]
    exact ht'
  let N := s.sup id + 1
  have hin : s ⊆ range N := fun i hi => mem_range.mpr
    (Nat.lt_succ_of_le (le_sup (f := id) hi))
  calc
    _ = ∑ i ∈ s, r^i := by
      apply sum_congr rfl
      intro i _
      rw [mul_comm,exp_nat_mul]
    _ ≤ ∑ i ∈ range N, r^i := sum_le_sum_of_subset_of_nonneg hin (by intros; positivity)
    _ ≤ 1/(1-r) := by
      rw [le_div_iff₀ (by linarith : 0 < 1-r),← neg_sub r 1,mul_neg,geom_sum_mul]
      linarith [pow_pos hr N]
    _ ≤ 1 / (100*q^2) + 1 := by
      rw [div_le_iff₀ (by linarith : 0 < 1-r)]
      field_simp
      linarith
    _ ≤ _ := add_one_le_exp _

lemma code_cost {ι : Type} [Fintype ι] {q : ℝ} (hq : 1 ≤ q) (s : Finset (ι → ℕ)) :
    ∑ z ∈ s, exp (-(10*q) * ∑ j, (z j:ℝ)) ≤
      exp ((Fintype.card ι:ℝ) / (100*q^2)) := by
  classical
  let t (i : ι) := s.image fun z => z i
  have hs : s ⊆ Fintype.piFinset t := by
    intro z hz
    exact Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hz
  calc
    _ ≤ ∑ z ∈ Fintype.piFinset t, exp (-(10*q) * ∑ j, (z j:ℝ)) :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = ∏ i, ∑ k ∈ t i, exp (-(10*q) * k) := by
      simp_rw [mul_sum,exp_sum]
      exact (prod_univ_sum t (fun _ k => exp (-(10*q) * k))).symm
    _ ≤ ∏ _i : ι, exp (1/(100*q^2)) :=
      prod_le_prod₀ (by intros; positivity) fun i _ => series_cost hq _
    _ = _ := by rw [prod_const,card_univ,← exp_nat_mul]; ring_nf

lemma mean_cost {α : Type} (s : Finset α) (f : α → ℝ) (r : ℝ)
    (h : ∑ t ∈ s, f t ≤ s.card*r) :
    (s.card:ℝ) * exp (-r) ≤ ∑ t ∈ s, exp (-f t) := by
  have e : ∑ t ∈ s, (r-f t + 1) ≤ ∑ t ∈ s, exp (r-f t) :=
    sum_le_sum fun _ _ => add_one_le_exp _
  simp only [sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one] at e
  simp only [sub_eq_add_neg,exp_add,← mul_sum] at e
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith

end LagSum
end
end

section
open Finset Real
noncomputable section
namespace LagSum

variable {ι : Type} [Fintype ι]

lemma volume_gap (k : ℕ) (hk : 0 < k) :
    exp ((k:ℝ)/4) * (1 + exp (-2))^k * exp ((k:ℝ)/100) <
    (2:ℝ)^k * exp (-((k:ℝ)/100)) := by
  have e : exp (-2) ≤ 1/4 := by
    rw [exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    rw [show (2:ℝ) = 1+1 by norm_num, exp_add]
    nlinarith [exp_one_gt_d9]
  have e' : exp ((1:ℝ)/4 + 1/100) ≤ 1/(1-(1/4+1/100)) :=
    exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
  have e'' := add_one_le_exp (-(1/100))
  have h : (1 + exp (-2)) * exp (1/4 + 1/100) < 2 * exp (-(1/100)) := by
    linarith [mul_le_mul_of_nonneg_right e (exp_pos (1/4+1/100)).le]
  have hp := pow_lt_pow_left₀ h (by positivity) hk.ne'
  rw [mul_pow,mul_pow,← exp_nat_mul,← exp_nat_mul] at hp
  convert hp using 1
  · rw [mul_comm (exp _),mul_assoc,← exp_add]
    ring_nf
  · ring_nf

lemma fiber_bound (s : Finset ℕ) (d : Finset (Finset ℕ)) (hd : d ⊆ s.powerset)
    (hs : ∀ u ∈ d, ∀ t ∈ d, 8*(diff s u t).card ≤ s.card) :
    (d.card:ℝ) ≤ exp ((s.card:ℝ)/4) * (1 + exp (-2))^s.card := by
  rcases d.eq_empty_or_nonempty with rfl | ⟨u,hu⟩
  · simp only [card_empty,Nat.cast_zero]
    positivity
  rw [← hamming s u,mul_sum]
  calc
    _ = ∑ _t ∈ d, (1:ℝ) := by simp
    _ ≤ ∑ t ∈ d, exp ((s.card:ℝ)/4) * exp (-2*(diff s u t).card) := by
      apply sum_le_sum
      intro t ht
      have h : (8:ℝ)*(diff s u t).card ≤ s.card := by exact_mod_cast hs u hu t ht
      rw [← exp_add,one_le_exp_iff]
      linarith
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hd (by intros; positivity)

set_option maxHeartbeats 600000 in
lemma collide (s : Finset ℕ) (hs : 0 < s.card) (z : Finset ℕ → ι → ℕ)
    (q : ℝ) (hq : 1 ≤ q) (hm : (Fintype.card ι:ℝ) ≤ s.card*q^2)
    (hz : ∑ t ∈ s.powerset, 10*q*(∑ j, (z t j:ℝ)) ≤
      (s.powerset.card:ℝ) * ((s.card:ℝ)/100)) :
    ∃ u ∈ s.powerset, ∃ t ∈ s.powerset, z u = z t ∧ s.card < 8*(diff s u t).card := by
  classical
  by_contra! h
  let w (v : ι → ℕ) := exp (-(10*q) * (∑ j, (v j:ℝ)))
  let K := exp ((s.card:ℝ)/4) * (1 + exp (-2))^s.card
  have hb := mean_cost s.powerset (fun t => 10*q*(∑ j, (z t j:ℝ))) _ hz
  rw [card_powerset,Nat.cast_pow,Nat.cast_ofNat] at hb
  simp only [← neg_mul (10*q)] at hb
  change (2:ℝ)^s.card * exp (-((s.card:ℝ)/100)) ≤ ∑ t ∈ s.powerset, w (z t) at hb
  let d := s.powerset.image z
  have hq' : 0 < q := by linarith
  apply (volume_gap s.card hs).not_ge
  refine le_trans hb ?_
  rw [← sum_fiberwise_of_maps_to (t := d) (g := z)
    (fun _ ht => mem_image_of_mem z ht) (fun t => w (z t))]
  calc
    _ ≤ ∑ v ∈ d, K * w v := by
      apply sum_le_sum
      intro v _
      let E := s.powerset.filter fun t => z t = v
      have hf : (E.card:ℝ) ≤ K := by
        apply fiber_bound _ _ (filter_subset ..)
        intro u hu t ht
        obtain ⟨hu,he⟩ := mem_filter.mp hu
        obtain ⟨ht,he'⟩ := mem_filter.mp ht
        exact h u hu t ht (he.trans he'.symm)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hf (show 0 ≤ w v from (exp_pos _).le))
      rw [← nsmul_eq_mul,← sum_const]
      exact sum_congr rfl fun _ ht => congrArg w (mem_filter.mp ht).2
    _ ≤ K * exp ((s.card:ℝ)/100) := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by unfold K; positivity)
      refine le_trans (code_cost hq d) (exp_le_exp.mpr ?_)
      rw [div_le_iff₀ (by positivity : 0 < 100*q^2)]
      linarith

end LagSum
end
end

section
open Finset Real
noncomputable section
namespace LagSum

variable {ι : Type} [Fintype ι]

def width (m k : ℝ) := 10 * √(√(√(k*m^3)))

lemma width_pos {m k : ℝ} (hm : 0 < m) (hk : 0 < k) : 0 < width m k := by
  unfold width
  positivity

lemma width_four {m k q : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hq : 0 ≤ q)
    (he : m = k*q^2) : width m k ^ 4 = 10000*k^2*q^3 := by
  have e : √(k*m^3) = k^2*q^3 := by
    refine (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_
    rw [he]
    ring
  unfold width
  rw [mul_pow,show 4 = 2*2 by rfl,pow_mul (√_),sq_sqrt (by positivity),sq_sqrt (by positivity),e]
  ring

lemma width_shrink {m k r : ℝ} (hm : 0 ≤ m) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (h : 8*r ≤ 7*k) : width m k + 128*width m r ≤ 128*width m k := by
  have h8 (x : ℝ) (hx : 0 ≤ x) : width m x ^ 8 = 10^8*(x*m^3) := by
    unfold width
    rw [mul_pow,pow_mul (√_) 2 4,sq_sqrt (by positivity),
      pow_mul (√_) 2 2,sq_sqrt (by positivity),sq_sqrt (by positivity)]
  have hle : (128*width m r)^8 ≤ (127*width m k)^8 := by
    rw [mul_pow,mul_pow,h8 _ hr,h8 _ hk]
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ m^3 by positivity), mul_nonneg hk (pow_nonneg hm 3)]
  have hp : 0 ≤ 127*width m k := by unfold width; positivity
  linarith [le_of_pow_le_pow_left₀ (by decide : (8:ℕ) ≠ 0) hp hle]

set_option maxHeartbeats 600000 in
lemma single_cost (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, |a i| ≤ 1)
    {b q : ℝ} (hb : 0 < b) (hq : 0 < q)
    (he : b^4 = 10000*(s.card:ℝ)^2*q^3) :
    ∑ t ∈ s.powerset, 10*q*(bucket (form s t a/b) : ℝ) ≤
      2^s.card / (100*q^2) := by
  have h := fourth s a ha 0
  norm_num at h
  calc
    _ ≤ ∑ t ∈ s.powerset, 10*q*(2*(form s t a/b)^4) :=
      sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (bucket_cost _) (by positivity)
    _ = 10*q*(2*(∑ t ∈ s.powerset, (form s t a)^4)/b^4) := by
      simp_rw [div_pow,← mul_sum,← sum_div,mul_div_assoc]
    _ ≤ 10*q*(2*(2^s.card*(3*(s.card:ℝ)^2))/b^4) := by gcongr
    _ ≤ _ := by
      field_simp
      rw [he]
      linarith [show 0 ≤ (s.card:ℝ)^2*q^3 by positivity]

end LagSum
end
end

section
open Finset Real
noncomputable section
namespace LagSum

variable {ι : Type} [Fintype ι]

lemma cost_total {u k c q : ℝ} (hu : 0 ≤ u) (hq : 0 < q) (hc : c ≤ k*q^2) :
    c * (u / (100*q^2)) ≤ u * (k/100) := by
  rw [← mul_div_assoc,div_le_iff₀ (by positivity : 0 < 100*q^2)]
  linarith only [mul_le_mul_of_nonneg_right hc hu]

set_option maxHeartbeats 600000 in
lemma step (s : Finset ℕ) (hs : 0 < s.card) (A : ι → ℕ → ℝ)
    (ha : ∀ j, ∀ i ∈ s, |A j i| ≤ 1)
    (m : ℝ) (hm : (s.card:ℝ) ≤ m) (hi : (Fintype.card ι:ℝ) ≤ m) :
    ∃ d : Finset ℕ, d ⊆ s ∧ s.card < 8*d.card ∧
      ∃ u : Finset ℕ, ∀ j, |form d u (A j)| ≤ width m s.card := by
  classical
  have hk : 0 < (s.card:ℝ) := by exact_mod_cast hs
  have hm' := lt_of_lt_of_le hk hm
  let q := √(m/s.card)
  let b := width m s.card
  have hb : 0 < b := width_pos hm' hk
  have hq : 1 ≤ q := Real.one_le_sqrt.mpr (by rwa [le_div_iff₀ hk,one_mul])
  have hq' : 0 < q := by linarith
  have he : m = s.card*q^2 := by
    unfold q
    rw [sq_sqrt (by positivity)]
    field_simp
  let z (t : Finset ℕ) (j : ι) := bucket (form s t (A j)/b)
  have hz : ∑ t ∈ s.powerset, 10*q*(∑ j, (z t j:ℝ)) ≤
      (s.powerset.card:ℝ) * ((s.card:ℝ)/100) := by
    simp only [mul_sum]
    rw [sum_comm]
    calc
      _ ≤ ∑ _j : ι, (2:ℝ)^s.card / (100*q^2) := by
        apply sum_le_sum
        intro j _
        exact single_cost s _ (ha j) hb hq' (width_four hm'.le hk.le hq'.le he)
      _ ≤ _ := by
        rw [sum_const,card_univ,nsmul_eq_mul,card_powerset,Nat.cast_pow,Nat.cast_ofNat]
        exact cost_total (pow_nonneg (by norm_num) _) hq' (hi.trans he.le)
  obtain ⟨u,_,t,_,hut,hd⟩ := collide s hs z q hq (hi.trans he.le) hz
  refine ⟨diff s u t,filter_subset ..,hd,u,?_⟩
  intro j
  have h : 2*form (diff s u t) u (A j) = form s u (A j) - form s t (A j) := by
    unfold form diff
    rw [sum_filter,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h₁ : i ∈ u <;> by_cases h₂ : i ∈ t <;> norm_num [bit,h₁,h₂] <;> ring
  have hc : |form s u (A j)/b - form s t (A j)/b| ≤ 2 := bucket_close (congrFun hut j)
  rw [← sub_div,← h,abs_div,abs_mul,abs_of_pos hb,abs_of_pos (by norm_num : (0:ℝ)<2),
    div_le_iff₀ hb] at hc
  exact le_of_mul_le_mul_left hc (by norm_num : (0:ℝ)<2)

set_option maxHeartbeats 700000 in
lemma signing (s : Finset ℕ) (A : ι → ℕ → ℝ) (ha : ∀ j, ∀ i ∈ s, |A j i| ≤ 1)
    (m : ℝ) (hm : (s.card:ℝ) ≤ m) (hi : (Fintype.card ι:ℝ) ≤ m) :
    ∃ u : Finset ℕ, ∀ j, |form s u (A j)| ≤ 128*width m s.card := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · refine ⟨∅,fun j => ?_⟩
      simp [form,width]
    obtain ⟨d,hds,hd,u,hu⟩ := step s (card_pos.mpr hs) A ha m hm hi
    let r := s \ d
    have he : r.card = s.card - d.card := card_sdiff_of_subset hds
    have hcard := card_le_card hds
    have hlt : r.card < s.card := by omega
    have hin : r ⊆ s := sdiff_subset
    obtain ⟨t,ht⟩ := ih r (Finset.ssubset_iff_subset_ne.mpr ⟨hin,fun e => hlt.ne (congrArg card e)⟩)
      (fun j i h => ha j i (hin h)) ((Nat.cast_le.mpr hlt.le).trans hm)
    let v := (u ∩ d) ∪ (t \ d)
    refine ⟨v,fun j => ?_⟩
    have hv : form s v (A j) = form d u (A j) + form r t (A j) := by
      unfold form
      rw [← sum_sdiff hds,add_comm]
      congr 1
      · apply sum_congr rfl
        intro i hi'
        simp [bit,v,hi']
      · apply sum_congr rfl
        intro i hi'
        simp [bit,v,(mem_sdiff.mp hi').2]
    rw [hv]
    have h8 : 8*r.card ≤ 7*s.card := by omega
    exact (abs_add_le ..).trans ((add_le_add (hu j) (ht j)).trans
      (width_shrink ((Nat.cast_nonneg _).trans hm) (by positivity)
        (by positivity) (by exact_mod_cast h8)))

lemma matrix_sign (n : ℕ) (A : ι → ℕ → ℝ) (ha : ∀ j, ∀ i < n, |A j i| ≤ 1)
    (hi : Fintype.card ι ≤ 32*n) :
    ∃ u : Finset ℕ, ∀ j, |form (range n) u (A j)| ≤ 40960*√n := by
  have h : (n:ℝ) ≤ 32*n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨u,hu⟩ := signing (range n) A (fun j i h => ha j i (mem_range.mp h))
    (32*n) (by rwa [card_range]) (by exact_mod_cast hi)
  refine ⟨u,fun j => (hu j).trans ?_⟩
  rw [card_range,width]
  have he : √(√(√((32*(n:ℝ))^4))) = √(32*n) := by
    rw [show 4 = 2*2 by rfl,pow_mul,Real.sqrt_sq (by positivity),Real.sqrt_sq (by positivity)]
  have hh : √(√(√((n:ℝ)*(32*n)^3))) ≤ √(32*n) := by
    rw [← he,pow_succ' _ 3]
    gcongr
  have hc : √(32*(n:ℝ)) ≤ 32*√n := by
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 32)]
    exact mul_le_mul_of_nonneg_right (by rw [Real.sqrt_le_iff]; norm_num) (by positivity)
  linarith

end LagSum
end
end

section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace LagSum

def poly (n : ℕ) (a : ℕ → ℂ) (z : ℂ) := ∑ i ∈ range n, a i * z^i

lemma unit_conj {z : ℂ} (h : ‖z‖ = 1) : z * conj z = 1 := by
  rw [Complex.mul_conj',h]
  norm_num

lemma unit_pow {z : ℂ} (h : ‖z‖ = 1) (k : ℕ) : ‖z^k‖ = 1 := by
  rw [norm_pow,h,one_pow]

variable {L : ℕ} {w : ℂ}

lemma ortho (hw : IsPrimitiveRoot w L) {i k : ℕ} (hi : i < L) (hk : k < L) :
    ∑ j ∈ range L, (w^j)^i * conj ((w^j)^k) = if k = i then (L:ℂ) else 0 := by
  have hu := hw.norm'_eq_one (by omega)
  split
  · rename_i he
    subst k
    simp only [unit_conj (unit_pow (unit_pow hu _) _)]
    simp
  · rename_i he
    let v := w^i * conj (w^k)
    have hv : v ≠ 1 := by
      intro h
      apply he
      apply hw.pow_inj hk hi
      calc
        _ = w^k * v := by rw [h,mul_one]
        _ = _ := by
          unfold v
          rw [mul_left_comm,unit_conj (unit_pow hu k),mul_one]
    have hl : v^L = 1 := by
      unfold v
      rw [mul_pow,← map_pow,← pow_mul,← pow_mul,mul_comm i,mul_comm k,
        pow_mul,pow_mul,hw.pow_eq_one,one_pow,one_pow,map_one,one_mul]
    have hzero := geom_sum_mul v L
    rw [hl,sub_self] at hzero
    refine Eq.trans ?_ ((mul_eq_zero.mp hzero).resolve_right (sub_ne_zero.mpr hv))
    apply sum_congr rfl
    intro j _
    unfold v
    rw [mul_pow,← map_pow,← pow_mul,← pow_mul,← pow_mul,← pow_mul,mul_comm j i,mul_comm j k]

lemma coeff (hw : IsPrimitiveRoot w L) (n : ℕ) (hn : n ≤ L)
    (a : ℕ → ℂ) {i : ℕ} (hi : i < n) :
    ∑ j ∈ range L, (w^j)^i * conj (poly n a (w^j)) = L * conj (a i) := by
  simp only [poly,map_sum,map_mul,mul_sum]
  rw [sum_comm]
  have h (k : ℕ) (hk : k ∈ range n) :
      ∑ j ∈ range L, (w^j)^i * (conj (a k) * conj ((w^j)^k)) =
        if k = i then (L:ℂ) * conj (a k) else 0 := by
    simp only [mul_left_comm _ (conj (a k)),← mul_sum]
    rw [ortho hw (hi.trans_le hn) ((mem_range.mp hk).trans_le hn)]
    split <;> ring
  rw [sum_congr rfl h,sum_ite_eq',ite_eq_left (mem_range.mpr hi)]

lemma energy (hw : IsPrimitiveRoot w L) (n : ℕ) (hn : n ≤ L) (a : ℕ → ℂ) :
    ∑ j ∈ range L, ‖poly n a (w^j)‖^2 = L * ∑ i ∈ range n, ‖a i‖^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,Complex.ofReal_pow,Complex.ofReal_mul,
    Complex.ofReal_natCast,← Complex.mul_conj']
  conv_lhs =>
    arg 2
    ext j
    lhs
    unfold poly
  simp only [sum_mul,mul_assoc]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum,coeff hw n hn a (mem_range.mp hi)]
  ring

def dir (z : ℂ) (i : ℕ) := conj (z^i)

lemma energy_dir (hw : IsPrimitiveRoot w L) (n : ℕ) (hn : n ≤ L) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ j ∈ range L, ‖poly n (dir z) (w^j)‖^2 = (L:ℝ)*n := by
  rw [energy hw n hn]
  simp [dir,hz]

set_option maxHeartbeats 600000 in
lemma reproduce (hw : IsPrimitiveRoot w L) (n : ℕ) (hn : 2*n ≤ L)
    (a : ℕ → ℂ) {z : ℂ} (hz : ‖z‖ = 1) :
    ∑ j ∈ range L, poly n a (w^j) * poly n (dir z) (w^j) *
      conj (poly (2*n) (dir z) (w^j)) = (L:ℂ) * n * poly n a z := by
  have aux (i k : ℕ) (hi : i < n) (hk : k < n) :
      ∑ j ∈ range L, a i * (w^j)^i * (dir z k * (w^j)^k) *
        conj (poly (2*n) (dir z) (w^j)) = (L:ℂ) * (a i * z^i) := by
    calc
      _ = (a i * dir z k) * ∑ j ∈ range L, (w^j)^(i+k) *
          conj (poly (2*n) (dir z) (w^j)) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro j _
        rw [pow_add]
        ring
      _ = _ := by
        rw [coeff hw _ hn _ (by omega : i+k < 2*n)]
        simp only [dir,starRingEnd_self_apply,pow_add]
        linear_combination (L:ℂ) * a i * z^i * unit_conj (unit_pow hz k)
  conv_lhs =>
    arg 2
    ext j
    lhs
    unfold poly
    rw [sum_mul]
    simp only [mul_sum]
  simp only [sum_mul]
  rw [sum_comm,poly,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [sum_comm]
  rw [sum_congr rfl (fun k hk => aux i k (mem_range.mp hi) (mem_range.mp hk)),
    sum_const,card_range,nsmul_eq_mul]
  ring


set_option maxHeartbeats 500000 in
lemma grid_bound (hw : IsPrimitiveRoot w L) {n : ℕ} (hn : 0 < n) (hl : 2*n ≤ L)
    {a : ℕ → ℂ} {B : ℝ} (hb : 0 ≤ B)
    (ha : ∀ j < L, ‖poly n a (w^j)‖ ≤ B) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖poly n a z‖ ≤ 3*B := by
  let d (k j : ℕ) := poly k (dir z) (w^j)
  have hL : 0 < L := by omega
  have hp : 0 < (L:ℝ) * n := by positivity
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ‖(L:ℂ) * n * poly n a z‖ := by simp
    _ = ‖∑ j ∈ range L, poly n a (w^j)*d n j * conj (d (2*n) j)‖ := by
      exact congrArg norm (reproduce hw n hl a hz).symm
    _ ≤ ∑ j ∈ range L, ‖poly n a (w^j)*d n j * conj (d (2*n) j)‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ range L, B*(‖d n j‖^2 + ‖d (2*n) j‖^2) := by
      apply sum_le_sum
      intro j hj
      rw [norm_mul,norm_mul,RCLike.norm_conj,mul_assoc]
      refine mul_le_mul (ha j (mem_range.mp hj)) ?_ (by positivity) hb
      nlinarith [sq_nonneg (‖d n j‖-‖d (2*n) j‖)]
    _ = _ := by
      unfold d
      rw [← mul_sum,sum_add_distrib,energy_dir hw n (by omega) hz,energy_dir hw _ hl hz]
      push_cast
      ring

end LagSum
end
end

section
open Finset
open scoped ComplexConjugate
noncomputable section
namespace LagSum

def evalR (n : ℕ) (a : ℕ → ℝ) (z : ℂ) := poly n (fun i => (a i:ℂ)) z

def joinR (n : ℕ) (a b : ℕ → ℝ) (i : ℕ) := if i < n then a i else b (i-n)

def signs (n : ℕ) (a : ℕ → ℝ) := ∀ i < n, |a i| = 1

variable {n : ℕ} {a b : ℕ → ℝ}

lemma join_left {i : ℕ} (h : i < n) : joinR n a b i = a i := by simp [joinR,h]

lemma join_right (i : ℕ) : joinR n a b (n+i) = b i := by simp [joinR]

lemma sign_join (ha : signs n a) (hb : signs n b) : signs (n+n) (joinR n a b) := by
  intro i hi
  unfold joinR
  split
  · exact ha i (by assumption)
  · exact hb _ (by omega)

lemma eval_join (n : ℕ) (a b : ℕ → ℝ) (z : ℂ) :
    evalR (n+n) (joinR n a b) z = evalR n a z + z^n * evalR n b z := by
  unfold evalR poly
  rw [sum_range_add,mul_sum]
  dsimp only
  congr 1
  · exact sum_congr rfl fun _ hi => by rw [join_left (mem_range.mp hi)]
  · exact sum_congr rfl fun _ _ => by rw [join_right,pow_add]; ring

lemma eval_neg (n : ℕ) (b : ℕ → ℝ) (z : ℂ) :
    evalR n (fun i => -b i) z = -evalR n b z := by
  simp [evalR,poly,sum_neg_distrib]

def golay (n : ℕ) (a b : ℕ → ℝ) : Prop :=
  signs n a ∧ signs n b ∧
    ∀ z : ℂ, ‖z‖ = 1 → ‖evalR n a z‖^2 + ‖evalR n b z‖^2 = 2*n

lemma complementary (k : ℕ) : ∃ a b, golay (2^k) a b := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1,fun _ => 1,?_⟩
    norm_num [golay,signs,evalR,poly]
  | succ k ih =>
    obtain ⟨a,b,ha,hb,h⟩ := ih
    rw [pow_succ,mul_two]
    refine ⟨joinR (2^k) a b,joinR (2^k) a (fun i => -b i),sign_join ha hb,
      sign_join ha (fun i hi => by rw [abs_neg,hb i hi]),?_⟩
    intro z hz
    rw [eval_join,eval_join,eval_neg,mul_neg,← sub_eq_add_neg,
      parallelogram_law_with_norm ℂ,norm_mul,unit_pow hz,one_mul,h z hz]
    push_cast
    ring

lemma golay_bound (h : golay n a b) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖evalR n a z‖ ≤ 2 * Real.sqrt n ∧ ‖evalR n b z‖ ≤ 2 * Real.sqrt n := by
  have e := h.2.2 z hz
  have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
  have hp : 0 ≤ 2 * Real.sqrt n := by positivity
  constructor <;> apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hp <;>
    nlinarith [sq_nonneg ‖evalR n a z‖, sq_nonneg ‖evalR n b z‖]

def rev (n : ℕ) (a : ℕ → ℝ) (i : ℕ) := a (n-1-i)

lemma sign_rev (ha : signs n a) : signs n (rev n a) :=
  fun i hi => ha (n-1-i) (by omega)

lemma eval_rev (a : ℕ → ℝ) (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖evalR n (rev n a) z‖ = ‖evalR n a z‖ := by
  have he : evalR n (rev n a) z = z^(n-1) * conj (evalR n a z) := by
    unfold evalR poly
    rw [← sum_range_reflect (fun i => (rev n a i:ℂ) * z^i) n,map_sum,mul_sum]
    apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    unfold rev
    rw [show n-1-(n-1-i) = i by omega,map_mul,Complex.conj_ofReal]
    symm
    calc
      _ = z^(n-1-i)*(a i:ℂ)*(z^i*conj (z^i)) := by
        rw [← mul_assoc (_ * _) (z^i),mul_right_comm (z^_) (a i:ℂ),← pow_add,
          show n-1-i+i = n-1 by omega,mul_assoc]
      _ = _ := by rw [unit_conj (unit_pow hz i),mul_one,mul_comm]
  rw [he,norm_mul,unit_pow hz,one_mul]
  simp

end LagSum
end
end

section
open Finset
noncomputable section
namespace LagSum

def row (n : ℕ) (a : ℕ → ℝ) (r i : ℕ) := if i ≤ r ∧ r-i < n then a (r-i) else 0

def convSeq (n : ℕ) (a b : ℕ → ℝ) (r : ℕ) := ∑ i ∈ range n, b i * row n a r i

variable {n : ℕ} {a b c : ℕ → ℝ} {w : ℂ}

lemma row_small (ha : signs n a) (r i : ℕ) : |row n a r i| ≤ 1 := by
  unfold row
  split
  · rename_i h
    exact (ha _ h.2).le
  · simp

lemma eval_conv (n : ℕ) (a b : ℕ → ℝ) (z : ℂ) :
    evalR (2*n) (convSeq n a b) z = evalR n b z * evalR n a z := by
  unfold evalR poly convSeq
  simp only [Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [mul_sum]
  let S := (range (2*n)).filter fun r => i ≤ r ∧ r-i < n
  calc
    _ = ∑ r ∈ S, (b i:ℂ) * a (r-i) * z^r := by
      rw [sum_filter]
      apply sum_congr rfl
      intro r _
      unfold row
      split <;> simp
    _ = _ := by
      symm
      apply sum_bij (fun j _ => i+j)
      · intro j hj
        have := mem_range.mp hj
        simp only [S,mem_filter,mem_range]
        omega
      · intros
        omega
      · intro r hr
        simp only [S,mem_filter,mem_range] at hr
        exact ⟨r-i,mem_range.mpr hr.2.2,by omega⟩
      · intro j _
        rw [Nat.add_sub_cancel_left,pow_add]
        ring

def sqMass (m : ℕ) (a : ℕ → ℝ) := ∑ i ∈ range m, (a i)^2

lemma eval_energy {L m : ℕ} (hw : IsPrimitiveRoot w L) (hm : m ≤ L) (a : ℕ → ℝ) :
    ∑ j ∈ range L, ‖evalR m a (w^j)‖^2 = L * sqMass m a := by
  unfold evalR sqMass
  rw [energy hw m hm]
  simp

lemma energy_conv (hn : 0 < n) (hf : golay n a b) (hc : signs n c)
    (hw : IsPrimitiveRoot w (2*n)) :
    sqMass (2*n) (convSeq n a c) + sqMass (2*n) (convSeq n b c) = 2*(n:ℝ)^2 := by
  have hp : 0 < ((2*n:ℕ):ℝ) := by positivity
  have ec : sqMass n c = n := by
    unfold sqMass
    calc
      _ = ∑ _i ∈ range n, (1:ℝ) := sum_congr rfl fun i hi => by
        rw [← sq_abs,hc i (mem_range.mp hi),one_pow]
      _ = _ := by simp
  apply mul_left_cancel₀ hp.ne'
  rw [mul_add,← eval_energy hw le_rfl,← eval_energy hw le_rfl,← sum_add_distrib]
  calc
    _ = (2*(n:ℝ)) * ∑ j ∈ range (2*n), ‖evalR n c (w^j)‖^2 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [eval_conv,eval_conv,norm_mul,norm_mul,mul_pow,mul_pow,← mul_add,
        hf.2.2 _ (unit_pow (hw.norm'_eq_one (by omega)) j),mul_comm]
    _ = _ := by
      rw [eval_energy hw (by omega : n ≤ 2*n),ec]
      ring

end LagSum
end
end

section
open Finset Real
noncomputable section
namespace LagSum

variable {n : ℕ} {a b : ℕ → ℝ} {w : ℂ}

set_option maxHeartbeats 800000 in
lemma joint (hn : 0 < n) (ha : signs n a) (hb : signs n b) (hw : IsPrimitiveRoot w (2*n)) :
    ∃ c : ℕ → ℝ, signs n c ∧ (∀ z : ℂ, ‖z‖ = 1 → ‖evalR n c z‖ ≤ 245760*√n) ∧
      (∀ r < 2*n, |convSeq n a c r| ≤ 40960*√n) ∧
      (∀ r < 2*n, |convSeq n b c r| ≤ 40960*√n) := by
  let M (p : Fin 4 × Fin (2*n)) (i : ℕ) : ℝ :=
    match p.1 with
    | 0 => ((w^p.2.val)^i).re
    | 1 => ((w^p.2.val)^i).im
    | 2 => row n a p.2.val i
    | 3 => row n b p.2.val i
  have hM : ∀ p, ∀ i < n, |M p i| ≤ 1 := by
    rintro ⟨k,j⟩ i _
    have h := unit_pow (unit_pow (hw.norm'_eq_one (by omega)) j.val) i
    fin_cases k
    · exact (Complex.abs_re_le_norm _).trans h.le
    · exact (Complex.abs_im_le_norm _).trans h.le
    · exact row_small ha j.val i
    · exact row_small hb j.val i
  obtain ⟨u,hu⟩ := matrix_sign n M hM (by simp; omega)
  refine ⟨bit u,?_,?_,fun r hr => hu (2,⟨r,hr⟩),fun r hr => hu (3,⟨r,hr⟩)⟩
  · intro i _
    unfold bit
    split <;> norm_num
  · intro z hz
    have hgrid : ∀ j < 2*n, ‖evalR n (bit u) (w^j)‖ ≤ 81920*√n := by
      intro j hj
      refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
      rw [show 81920*√(n:ℝ) = 40960*√n + 40960*√n by ring]
      simp only [evalR,poly,Complex.re_sum,Complex.im_sum,Complex.re_ofReal_mul,Complex.im_ofReal_mul]
      exact add_le_add (hu (0,⟨j,hj⟩)) (hu (1,⟨j,hj⟩))
    have hh := grid_bound hw hn le_rfl (by positivity : 0 ≤ 81920*√(n:ℝ))
      (a := fun i => (bit u i:ℂ)) hgrid hz
    rw [show (245760:ℝ)*√n = 3*(81920*√n) by ring]
    exact hh

lemma large_mass (hn : 0 < n) {f : ℕ → ℝ} (h : (n:ℝ)^2 ≤ sqMass (2*n) f)
    (hf : ∀ r < 2*n, |f r| ≤ 40960*√n) :
    n * √(n:ℝ) ≤ 40960 * ∑ r ∈ range (2*n), |f r| := by
  have h' : sqMass (2*n) f ≤ (40960*√n) * ∑ r ∈ range (2*n), |f r| := by
    unfold sqMass
    rw [mul_sum]
    apply sum_le_sum
    intro r hr
    rw [← sq_abs,sq]
    exact mul_le_mul_of_nonneg_right (hf r (mem_range.mp hr)) (abs_nonneg _)
  apply le_of_mul_le_mul_right _ (show 0 < √(n:ℝ) by positivity)
  rw [mul_assoc,← sq,Real.sq_sqrt (by positivity)]
  linarith only [h,h']

lemma blocks (k : ℕ) :
    let n := 2^k
    ∃ a c, signs n a ∧ signs n c ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖evalR n a z‖ ≤ 2*√n) ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖evalR n c z‖ ≤ 245760*√n) ∧
      n * √(n:ℝ) ≤ 40960 * ∑ r ∈ range (2*n), |convSeq n a c r| := by
  let n : ℕ := 2^k
  have hn : 0 < n := by unfold n; positivity
  obtain ⟨a,b,hab⟩ := complementary k
  have hw := Complex.isPrimitiveRoot_exp (2*n) (by omega)
  obtain ⟨c,hc,hf,ha,hb⟩ := joint hn hab.1 hab.2.1 hw
  have e := energy_conv hn hab hc hw
  by_cases h : (n:ℝ)^2 ≤ sqMass (2*n) (convSeq n a c)
  · exact ⟨a,c,hab.1,hc,fun _ hz => (golay_bound hab hz).1,hf,large_mass hn h ha⟩
  · exact ⟨b,c,hab.2.1,hc,fun _ hz => (golay_bound hab hz).2,hf,large_mass hn (by linarith) hb⟩

end LagSum
end
end

section
open Finset
noncomputable section
namespace LagSum

def lag (m : ℕ) (a : ℕ → ℝ) (r : ℕ) := ∑ i ∈ range (m-r), a i * a (i+r)
def budget (m : ℕ) (a : ℕ → ℝ) := ∑ r ∈ range m, |lag m a r|

def splice (n : ℕ) (a b : ℕ → ℝ) := joinR n (rev n a) b

set_option maxHeartbeats 700000 in
lemma gap (n : ℕ) (a b : ℕ → ℝ) (r : ℕ) :
    lag (n+n) (splice n a b) (r+1) - lag (n+n) (splice n a (fun i => -b i)) (r+1) =
      2 * convSeq n a b r := by
  let s := (range (n+n-(r+1))).filter fun i => i < n ∧ n ≤ i+(r+1)
  let t := (range n).filter fun j => j ≤ r ∧ r-j < n
  calc
    _ = 2 * ∑ i ∈ s, a (n-1-i) * b (i+(r+1)-n) := by
      unfold lag splice s
      rw [← sum_sub_distrib,sum_filter,mul_sum]
      apply sum_congr rfl
      intro i hi
      unfold joinR rev
      by_cases h : i < n
      · by_cases h' : i+(r+1) < n
        · simp [h,h',not_le.mpr h']
        · simp [h,h',not_lt.mp h']
          ring
      · have h' : ¬i+(r+1) < n := by omega
        simp [h,h']
    _ = 2 * ∑ j ∈ t, b j * a (r-j) := by
      congr 1
      apply sum_bij (fun i _ => i+(r+1)-n)
      · intro i hi
        simp only [s,t,mem_filter,mem_range] at hi ⊢
        omega
      · intro i hi j hj
        simp only [s,mem_filter,mem_range] at hi hj
        omega
      · intro j hj
        simp only [t,mem_filter,mem_range] at hj
        refine ⟨n-1-(r-j),?_,by omega⟩
        simp only [s,mem_filter,mem_range]
        omega
      · intro i hi
        simp only [s,mem_filter,mem_range] at hi
        rw [show r-(i+(r+1)-n) = n-1-i by omega,mul_comm]
    _ = _ := by
      unfold t convSeq
      rw [sum_filter]
      congr 1
      apply sum_congr rfl
      intro j _
      unfold row
      split <;> simp

lemma shift_budget (m : ℕ) (a : ℕ → ℝ) :
    ∑ r ∈ range m, |lag m a (r+1)| ≤ budget m a := by
  have h := (sum_range_succ (fun i => |lag m a i|) m).symm.trans
    (sum_range_succ' (fun i => |lag m a i|) m)
  have he : lag m a m = 0 := by simp [lag]
  rw [he,abs_zero,add_zero] at h
  unfold budget
  linarith [abs_nonneg (lag m a 0)]

lemma gap_budget (n : ℕ) (a b : ℕ → ℝ) :
    2 * ∑ r ∈ range (2*n), |convSeq n a b r| ≤
      budget (n+n) (splice n a b) + budget (n+n) (splice n a (fun i => -b i)) := by
  refine le_trans ?_ (add_le_add (shift_budget _ _) (shift_budget _ _))
  rw [two_mul n,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro r _
  rw [← abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),← abs_mul,← gap]
  exact abs_sub _ _

end LagSum
end
end

section
open Finset Real
noncomputable section
namespace LagSum

def paired (a : ℕ → ℝ) (j : ℕ) := if j % 2 = 0 then a (j/2) else -a (j/2)

lemma even_pair (a : ℕ → ℝ) (i : ℕ) : paired a (2*i) = a i := by simp [paired]

lemma odd_pair (a : ℕ → ℝ) (i : ℕ) : paired a (2*i+1) = -a i := by
  unfold paired
  rw [ite_eq_right (by omega : ¬(2*i+1) % 2 = 0),show (2*i+1)/2 = i by omega]

lemma sum_pairs {R : Type} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    ∑ j ∈ range (2*m), f j = ∑ i ∈ range m, (f (2*i) + f (2*i+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ,show 2*m+2 = 2*m+1+1 by omega,sum_range_succ,sum_range_succ,
      ih,sum_range_succ,add_assoc]

lemma pair_budget (a : ℕ → ℝ) (m : ℕ) :
    2 * budget m a ≤ budget (2*m) (paired a) := by
  unfold budget
  rw [mul_sum,sum_pairs]
  apply sum_le_sum
  intro r _
  have h : lag (2*m) (paired a) (2*r) = 2 * lag m a r := by
    unfold lag
    rw [← Nat.mul_sub_left_distrib,sum_pairs,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [show 2*i+2*r = 2*(i+r) by omega,show 2*i+1+2*r = 2*(i+r)+1 by omega,
      even_pair,even_pair,odd_pair,odd_pair]
    ring
  rw [h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact le_add_of_nonneg_right (abs_nonneg _)

lemma pair_eval (a : ℕ → ℝ) (m : ℕ) (z : ℂ) :
    evalR (2*m) (paired a) z = (1-z) * evalR m a (z^2) := by
  unfold evalR poly
  rw [sum_pairs,mul_sum]
  apply sum_congr rfl
  intro i _
  dsimp only
  rw [even_pair,odd_pair,Complex.ofReal_neg,pow_succ,← pow_mul]
  ring

lemma exp_eval (a : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    ∑ j ∈ range m, (a j:ℂ)*Complex.exp (Complex.I*t*j) =
      evalR m a (Complex.exp (Complex.I*t)) := by
  unfold evalR poly
  apply sum_congr rfl
  intro j _
  rw [mul_comm _ (j:ℂ),Complex.exp_nat_mul]

end LagSum
end
end

section
open Finset Real
noncomputable section
namespace LagSum

lemma chooseSplice (k : ℕ) :
    let n : ℕ := 2^k
    ∃ d : ℕ → ℝ, signs (n+n) d ∧
      (∀ z : ℂ, ‖z‖ = 1 → ‖evalR (n+n) d z‖ ≤ 245762*√n) ∧
      n * √(n:ℝ) ≤ 40960 * budget (n+n) d := by
  let n : ℕ := 2^k
  obtain ⟨a,c,ha,hc,hfa,hfc,hq⟩ := blocks k
  have choose (b : ℕ → ℝ) (hb : signs n b)
      (hfb : ∀ z : ℂ, ‖z‖ = 1 → ‖evalR n b z‖ ≤ 245760*√n) :
      signs (n+n) (splice n a b) ∧
      ∀ z : ℂ, ‖z‖ = 1 → ‖evalR (n+n) (splice n a b) z‖ ≤ 245762*√n := by
    refine ⟨sign_join (sign_rev ha) hb,?_⟩
    intro z hz
    unfold splice
    rw [eval_join]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_mul,unit_pow hz,one_mul,eval_rev _ _ hz]
    linarith only [hfa z hz,hfb z hz]
  have e := gap_budget n a c
  by_cases h : n * √(n:ℝ) ≤ 40960 * budget (n+n) (splice n a c)
  · exact ⟨splice n a c,(choose c hc hfc).1,(choose c hc hfc).2,h⟩
  · have H := choose (fun i => -c i) (fun i hi => by rw [abs_neg,hc i hi])
      (fun z hz => by rw [eval_neg,norm_neg]; exact hfc z hz)
    refine ⟨_,H.1,H.2,?_⟩
    change n * √(n:ℝ) ≤ 40960 * budget (n+n) (splice n a (fun i => -c i))
    change n * √(n:ℝ) ≤ 40960 * ∑ r ∈ range (2*n), |convSeq n a c r| at hq
    linarith only [h,hq,e]

lemma assemble {n : ℕ} {d : ℕ → ℝ}
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖evalR (n+n) d z‖ ≤ 245762*√n)
    (hq : n * √(n:ℝ) ≤ 40960 * budget (n+n) d) :
    (∀ t : ℝ, ‖∑ j ∈ range (2*(n+n)), (paired d j:ℂ)*Complex.exp (Complex.I*t*j)‖ ≤
      491524*√((n+n:ℕ):ℝ)) ∧
    (1/81920:ℝ) * (n+n:ℕ) * √((n+n:ℕ):ℝ) ≤ budget (2*(n+n)) (paired d) := by
  have hn := Nat.cast_nonneg (α := ℝ) n
  have h₁ : √(n:ℝ) ≤ √((n+n:ℕ):ℝ) := Real.sqrt_le_sqrt (by push_cast; linarith)
  have h₂ : √((n+n:ℕ):ℝ) ≤ 2*√(n:ℝ) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity,?_⟩
    push_cast
    rw [mul_pow,Real.sq_sqrt hn]
    linarith
  constructor
  · intro t
    let z := Complex.exp (Complex.I*t)
    have hz : ‖z‖ = 1 := by simp [z,Complex.norm_exp]
    rw [exp_eval,pair_eval,norm_mul]
    have h : ‖1-z‖ ≤ 2 := by
      refine le_trans (norm_sub_le _ _) ?_
      rw [hz,norm_one]
      norm_num
    refine le_trans (mul_le_mul h (hf _ (unit_pow hz 2)) (norm_nonneg _) (by norm_num)) ?_
    linarith only [h₁]
  · have hp := pair_budget d (n+n)
    have he := mul_le_mul_of_nonneg_left h₂ hn
    rw [Nat.cast_add] at he ⊢
    linarith only [hp,he,hq]

end LagSum
end
end

theorem Conjectures.TriangleLogSaving.Mbt2 : (
open scoped Classical in
let Q := fun (m : ℕ) (w : ℕ → ℝ) =>
  ∑ r ∈ Finset.range m, |∑ i ∈ Finset.range (m-r), w i*w (i+r)|
∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ X : ℕ, ∃ m ≥ max X 1, ∃ w : ℕ → ℝ,
 (∀ j < m, |w (2*j)| = 1 ∧ w (2*j+1) = -w (2*j)) ∧
 (∀ t : ℝ, ‖∑ j ∈ Finset.range (2*m), (w j:ℂ)*Complex.exp (Complex.I*t*j)‖ ≤ C*Real.sqrt m) ∧
 c*m*Real.sqrt m ≤ Q (2*m) w) := by
  refine ⟨491524,1/81920,by norm_num,by norm_num,?_⟩
  intro X
  obtain ⟨d,hd,hf,hq⟩ := LagSum.chooseSplice X
  have h : X < 2^X := Nat.lt_two_pow_self
  refine ⟨2^X + 2^X,by omega,LagSum.paired d,?_,LagSum.assemble hf hq⟩
  intro j hj
  rw [LagSum.even_pair,LagSum.odd_pair]
  exact ⟨hd j hj,rfl⟩
