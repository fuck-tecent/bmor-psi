import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.GridCert

/- GridCell -/
section

/-!
# Exact cell bound for the stopped four-coordinate sum

The ordered-pair argument and its triangular first moment are adapted
from PortWangSieveS2SecondCutoffBaseLower.TailMoment (Wang2.Tail,
Goldbach-Proofs). The common denominator is 288 million. One unit added
to each interval length covers the atom error in Distribution.moment.
-/

open Finset
noncomputable section
namespace BB.Fee

variable {P S : Finset ℕ} {X w : ℕ → ℝ}

private theorem ordered_pairs (S : Finset ℕ) (X m : ℕ → ℝ) (hp : ∀ p ∈ S, 0 ≤ m p) :
    (∑ p ∈ S, m p)^2 ≤ 2 * ∑ p ∈ S, m p * ∑ q ∈ S with X q ≤ X p, m q := by
  simp_rw [sum_filter]
  conv_rhs => enter [2]; arg 2; ext; rw [mul_sum]
  rw [sq, sum_mul, two_mul]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_le_sum fun p hp' => ?_
  rw [mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  have hpq := mul_nonneg (hp p hp') (hp q hq)
  rcases le_total (X q) (X p) with h | h
  · rw [ite_eq_left h]
    split <;> nlinarith
  · rw [ite_eq_left h]
    split <;> nlinarith

private theorem submoment (hm : Distribution P X w) (hS : S ⊆ P) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ 1)
    (h : ∀ p ∈ S, 0.01 ≤ X p ∧ a ≤ X p ∧ X p ≤ b) :
    (∑ p ∈ S, w p * X p) ≤ b - a + 1/10^10 := by
  rcases S.eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he, sum_empty]; linarith
  let a' := max 0.01 a
  have ha' : 0.01 ≤ a' := le_max_left _ _
  have h' := hm.moment a' b ha' (max_le ((h p hp).1.trans (h p hp).2.2)
    ((h p hp).2.1.trans (h p hp).2.2)) hb
  refine le_trans ?_ (h'.trans (by dsimp [a']; linarith [le_max_right (0.01:ℝ) a]))
  refine sum_le_sum_of_subset_of_nonneg ?_ ?_
  · exact fun i hi => mem_filter.mpr
      ⟨hS hi, max_le (h i hi).1 (h i hi).2.1, (h i hi).2.2⟩
  · intro i hi _
    obtain ⟨hP, hax,_⟩ := mem_filter.mp hi
    exact mul_nonneg (hm.nn i hP) (by linarith)

private theorem triangle (hm : Distribution P X w) (hS : S ⊆ P) {a b : ℝ}
    (hb : b ≤ 1)
    (h : ∀ p ∈ S, 0.01 ≤ X p ∧ a ≤ X p ∧ X p ≤ b) :
    (∑ p ∈ S, w p * X p * (b - X p)) ≤ (b - a + 1/10^10)^2 / 2 := by
  let m p := w p * X p
  have hp : ∀ p ∈ S, 0 ≤ m p := fun p hs =>
    mul_nonneg (hm.nn p (hS hs)) (le_trans (by norm_num) (h p hs).1)
  have h1 := ordered_pairs S X m hp
  have h2 : (∑ p ∈ S, m p * (b - X p)) +
      (∑ p ∈ S, m p * ∑ q ∈ S with X q ≤ X p, m q) ≤
      (∑ p ∈ S, m p) * (b - a + 1/10^10) := by
    rw [← sum_add_distrib, sum_mul]
    refine sum_le_sum fun p hs => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hp p hs)
    have hc : (∑ q ∈ S with X q ≤ X p, m q) ≤ X p - a + 1/10^10 := by
      apply submoment hm ((filter_subset _ S).trans hS) (h p hs).2.1 ((h p hs).2.2.trans hb)
      intro q hq
      obtain ⟨hq',hqp⟩ := mem_filter.mp hq
      exact ⟨(h q hq').1, (h q hq').2.1, hqp⟩
    linarith
  change (∑ p ∈ S, m p * (b - X p)) ≤ _
  linarith only [h1, h2, sq_nonneg ((∑ p ∈ S, m p) - (b-a+1/10^10))]

private theorem marginal (hm : Distribution P X w) {a b C : ℝ}
    (ha : 0.01 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hl : b - a + 1/10^10 ≤ C*a)
    (h : ∀ p ∈ S, p ∈ P ∧ a ≤ X p ∧ X p ≤ b) :
    (∑ p ∈ S, w p) ≤ C := by
  apply le_of_mul_le_mul_right _ (by linarith only [ha] : 0 < a)
  rw [sum_mul]
  refine le_trans ?_ ((submoment hm (show S ⊆ P from fun p hp => (h p hp).1) hab hb
    (fun p hp => ⟨ha.trans (h p hp).2.1,(h p hp).2⟩)).trans hl)
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (h p hp).2.1 (hm.nn p (h p hp).1)

private theorem price_sum (hm : Distribution P X w) {t v z d D : ℝ}
    (ht : 0 < t) (hv : 0 < v) (hd : 0 ≤ d) (hD : d + 1/10^10 ≤ D)
    (h : ∀ p ∈ S, p ∈ P ∧ z ≤ 1 ∧ 0.01 ≤ X p ∧ v ≤ X p ∧
      0 ≤ z - X p ∧ z - X p ≤ d) :
    (∑ p ∈ S, w p * price t (z - X p)) ≤
      (4.01 / (2*t^2) * (D^2/2) + 0.009 / (2*t) * D) / v := by
  have hD' : 0 ≤ D := by linarith
  rcases S.eq_empty_or_nonempty with hS | ⟨p,hp⟩
  · rw [hS,sum_empty]
    positivity
  have hs : S ⊆ P := fun i hi => (h i hi).1
  have hz := (h p hp).2.1
  have hw : ∀ i ∈ S, 0.01 ≤ X i ∧ z-d ≤ X i ∧ X i ≤ z := by
    intro i hi
    obtain ⟨_,_,hl,_,h₁,h₂⟩ := h i hi
    exact ⟨hl,by linarith,by linarith⟩
  have hlen : z - (z-d) + 1/10^10 ≤ D := by linarith
  apply (le_div_iff₀ hv).mpr
  calc
    _ ≤ ∑ i ∈ S, w i * X i * price t (z-X i) := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      obtain ⟨hi',_,_,hv',h₁,_⟩ := h i hi
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv' (hm.nn i hi'))
        (by unfold price; positivity)
    _ = 4.01 / (2*t^2) * (∑ i ∈ S, w i * X i * (z-X i)) +
        0.009 / (2*t) * (∑ i ∈ S, w i * X i) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold price
      ring
    _ ≤ _ := by
      have hs1 := submoment hm hs (by linarith : z-d ≤ z) hz hw
      have hs2 := triangle hm hs hz hw
      exact add_le_add (mul_le_mul_of_nonneg_left (hs2.trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by linarith) hlen 2)
          (by positivity))) (by positivity))
        (mul_le_mul_of_nonneg_left (hs1.trans hlen) (by positivity))

private theorem s_bounds {i : ℕ} (hi : i < 39) : (155000:ℝ) ≤ s i ∧ (s i:ℝ) ≤ 189200 := by
  exact_mod_cast (by unfold s; omega : 155000 ≤ s i ∧ s i ≤ 189200)

private theorem y_bounds {i j r : ℕ} (hi : i < 39) (hr : r < 24) :
    (2880000:ℝ) ≤ y i j r ∧ (y i j r:ℝ) + dy i j ≤ 288000000 := by
  have hdy : dy i j ≤ 1784865 := by unfold dy T; omega
  have hc : 2880000 ≤ c i ∧ c i ≤ 48000000 := by unfold c s; omega
  have he : r * dy i j ≤ 23 * dy i j := Nat.mul_le_mul_right _ (by omega)
  exact_mod_cast (by unfold y; omega : 2880000 ≤ y i j r ∧ y i j r + dy i j ≤ 288000000)

private theorem mark_mass (hm : Distribution P X w) {i : ℕ} (hi : i < 39)
    (h : ∀ p ∈ S, p ∈ P ∧ markMem i (X p)) :
    (∑ p ∈ S, w p) ≤ 259201 / (288*(s i:ℝ)) := by
  obtain ⟨hl,hu⟩ := s_bounds hi
  have hs : 0 < (s i:ℝ) := by linarith
  refine marginal hm (a := (s i:ℝ)/10^6) (b := ((s i:ℝ)+900)/10^6)
    (by linarith) (by linarith) (by linarith) ?_ h
  field_simp
  linarith

private theorem y_mass (hm : Distribution P X w) {i j r : ℕ} (hi : i < 39) (hr : r < 24)
    (h : ∀ p ∈ S, p ∈ P ∧ yMem i j r (X p)) :
    (∑ p ∈ S, w p) ≤ ((dy i j:ℝ)+1)/y i j r := by
  obtain ⟨hl,hu⟩ := y_bounds (j := j) hi hr
  have hy : 0 < (y i j r:ℝ) := by linarith
  refine marginal hm (a := (y i j r:ℝ)/288000000) (b := ((y i j r:ℝ)+dy i j)/288000000)
    (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) (dy i j)]) (by linarith) ?_ h
  field_simp
  linarith

private theorem sum_bound {f : ℕ → ℝ} {a b : ℝ} (hp : ∀ p ∈ S, 0 ≤ w p)
    (hs : (∑ p ∈ S, w p) ≤ a) (hb : 0 ≤ b) (hc : ∀ p ∈ S, f p ≤ b) :
    (∑ p ∈ S, w p * f p) ≤ a*b := by
  refine (sum_le_sum (fun p h => mul_le_mul_of_nonneg_left (hc p h) (hp p h))).trans ?_
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right hs hb

theorem grid_cell {M P : Finset ℕ} {X w : ℕ → ℝ} (hm : Distribution M X w)
    (hp : Distribution P X w)
    {i j r : ℕ} (hi : i < 39) (hj : j < 39) (hr : r < 24) (hd : 0 < dy i j)
    (A : Finset ℕ) (B : ℕ → Finset ℕ) (C : ℕ → ℕ → Finset ℕ)
    (V : ℕ → ℕ → ℕ → Finset ℕ) (z : ℕ → ℕ → ℕ → ℝ)
    (hA : ∀ p ∈ A, p ∈ M ∧ markMem i (X p))
    (hB : ∀ p ∈ A, ∀ q ∈ B p, q ∈ M ∧ markMem j (X q))
    (hC : ∀ p ∈ A, ∀ q ∈ B p, ∀ u ∈ C p q, u ∈ P ∧ yMem i j r (X u))
    (hV : ∀ p ∈ A, ∀ q ∈ B p, ∀ u ∈ C p q, ∀ v ∈ V p q u, v ∈ P ∧
      z p q u ≤ 1 ∧ 0.01 ≤ X v ∧ (low i j r : ℝ) / 288000000 ≤ X v ∧
      0 ≤ z p q u - X v ∧ z p q u - X v ≤ ((F i j r : ℝ)-1) / 288000000) :
    (∑ p ∈ A, ∑ q ∈ B p, ∑ u ∈ C p q, ∑ v ∈ V p q u,
      w p * w q * (w v * w u * price (X u) (z p q u - X v))) ≤ cell i j r := by
  have hy : 0 < (y i j r:ℝ) := lt_of_lt_of_le (by norm_num) (y_bounds (j := j) hi hr).1
  have hl : 0 < (low i j r:ℝ) :=
    hy.trans_le (by exact_mod_cast (le_max_left (y i j r) _ : y i j r ≤ low i j r))
  have hf : 1 ≤ (F i j r:ℝ) := by exact_mod_cast (by unfold F; omega : 1 ≤ F i j r)
  calc
    _ = ∑ p ∈ A, w p * ∑ q ∈ B p, w q * ∑ u ∈ C p q, w u * ∑ v ∈ V p q u,
        w v * price (X u) (z p q u - X v) := by
      simp only [mul_sum, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ 259201 / (288*(s i:ℝ)) * (259201 / (288*(s j:ℝ)) *
        (((dy i j:ℝ)+1)/y i j r *
          ((4.01/(2*((y i j r:ℝ)/288000000)^2)*(((F i j r:ℝ)/288000000)^2/2) +
            0.009/(2*((y i j r:ℝ)/288000000))*((F i j r:ℝ)/288000000)) /
              ((low i j r:ℝ)/288000000)))) := by
      refine sum_bound (fun p h => hm.nn p (hA p h).1) (mark_mass hm hi hA)
        (by positivity) fun p h₁ => ?_
      refine sum_bound (fun q h => hm.nn q (hB p h₁ q h).1) (mark_mass hm hj (hB p h₁))
        (by positivity) fun q h₂ => ?_
      refine sum_bound (fun u h => hp.nn u (hC p h₁ q h₂ u h).1) (y_mass hp hi hr (hC p h₁ q h₂))
        (by positivity) fun u h₃ => ?_
      have ht := (hC p h₁ q h₂ u h₃).2.1
      have ht' : 0 < X u := lt_of_lt_of_le (by positivity) ht
      refine (price_sum hp ht' (by positivity : 0 < (low i j r:ℝ)/288000000)
        (d := ((F i j r:ℝ)-1)/288000000) (D := (F i j r:ℝ)/288000000)
        (by linarith) (by linarith) (hV p h₁ q h₂ u h₃)).trans ?_
      gcongr
    _ = cell i j r := by
      have hi' : 0 < (s i:ℝ) := lt_of_lt_of_le (by norm_num) (s_bounds hi).1
      have hj' : 0 < (s j:ℝ) := lt_of_lt_of_le (by norm_num) (s_bounds hj).1
      rw [cell, ite_eq_right hd.ne']
      unfold nu de
      push_cast
      field_simp
      ring

end BB.Fee
end

end

/- GridSum -/
section

/-! Assign every triple of outer indices to one admissible grid cell.
Closed intervals may overlap, but the chosen indices partition the sum
exactly. The innermost variable stays in its original finite set. -/

open Finset
open scoped Classical
noncomputable section
namespace BB.Fee

private theorem move_grid (A : Finset ℕ) (Q : ℕ → Finset ℕ) (D : Finset ℕ)
    (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ A, ∑ q ∈ Q p, ∑ i ∈ D, f p q i) =
      ∑ i ∈ D, ∑ p ∈ A, ∑ q ∈ Q p, f p q i := by
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private def part (U : ℕ → ℕ → Finset ℕ) (I J R : ℕ → ℕ → ℕ → ℕ) (i j r p q : ℕ) :=
  (((U p q).filter (fun u => I p q u = i)).filter (fun u => J p q u = j)).filter
    (fun u => R p q u = r)

private theorem part_mem {U : ℕ → ℕ → Finset ℕ} {I J R : ℕ → ℕ → ℕ → ℕ}
    {i j r p q u : ℕ} (hu : u ∈ part U I J R i j r p q) :
    u ∈ U p q ∧ I p q u = i ∧ J p q u = j ∧ R p q u = r := by
  simpa only [part,mem_filter,and_assoc] using hu

private theorem part_sum (A : Finset ℕ) (Q : ℕ → Finset ℕ) (U : ℕ → ℕ → Finset ℕ)
    (I J R : ℕ → ℕ → ℕ → ℕ)
    (h : ∀ p ∈ A, ∀ q ∈ Q p, ∀ u ∈ U p q,
      I p q u < 39 ∧ J p q u ∈ Ico (I p q u) 39 ∧ R p q u < 24)
    (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ A, ∑ q ∈ Q p, ∑ u ∈ U p q, f p q u) =
      ∑ i ∈ range 39, ∑ j ∈ Ico i 39, ∑ r ∈ range 24,
        ∑ p ∈ A, ∑ q ∈ Q p, ∑ u ∈ part U I J R i j r p q, f p q u := by
  calc
    _ = ∑ p ∈ A, ∑ q ∈ Q p, ∑ i ∈ range 39, ∑ j ∈ Ico i 39, ∑ r ∈ range 24,
          ∑ u ∈ part U I J R i j r p q, f p q u := by
      refine sum_congr rfl fun p hp => sum_congr rfl fun q hq => ?_
      have hi : ∀ u ∈ U p q, I p q u ∈ range 39 :=
        fun u hu => mem_range.mpr (h p hp q hq u hu).1
      rw [← sum_fiberwise_of_maps_to hi]
      refine sum_congr rfl fun i _ => ?_
      have hj : ∀ u ∈ (U p q).filter (fun u => I p q u = i), J p q u ∈ Ico i 39 := by
        intro u hu
        obtain ⟨hu',rfl⟩ := mem_filter.mp hu
        exact (h p hp q hq u hu').2.1
      rw [← sum_fiberwise_of_maps_to hj]
      refine sum_congr rfl fun j _ => ?_
      unfold part
      symm
      apply sum_fiberwise_of_maps_to
      intro u hu
      exact mem_range.mpr (h p hp q hq u (mem_filter.mp (mem_filter.mp hu).1).1).2.2
    _ = _ := by
      rw [move_grid]
      refine sum_congr rfl fun i _ => ?_
      rw [move_grid]
      exact sum_congr rfl fun j _ => move_grid _ _ _ _

private theorem filter_marks (A : Finset ℕ) (Q : ℕ → Finset ℕ) (U : ℕ → ℕ → Finset ℕ)
    (X : ℕ → ℝ) (i j : ℕ)
    (h : ∀ p ∈ A, ∀ q ∈ Q p, ∀ u ∈ U p q, markMem i (X p) ∧ markMem j (X q))
    (f : ℕ → ℕ → ℕ → ℝ) :
    (∑ p ∈ A, ∑ q ∈ Q p, ∑ u ∈ U p q, f p q u) =
      ∑ p ∈ A with markMem i (X p), ∑ q ∈ Q p with markMem j (X q), ∑ u ∈ U p q, f p q u := by
  symm
  calc
    _ = ∑ p ∈ A with markMem i (X p), ∑ q ∈ Q p, ∑ u ∈ U p q, f p q u := by
      refine sum_congr rfl fun p hp => sum_subset (filter_subset _ _) fun q hq hn =>
        sum_eq_zero fun u hu => ?_
      exact (hn (mem_filter.mpr ⟨hq,(h p (mem_filter.mp hp).1 q hq u hu).2⟩)).elim
    _ = _ := by
      refine sum_subset (filter_subset _ _) fun p hp hn =>
        sum_eq_zero fun q hq => sum_eq_zero fun u hu => ?_
      exact (hn (mem_filter.mpr ⟨hp,(h p hp q hq u hu).1⟩)).elim

theorem grid_sum {M P A : Finset ℕ} {Q : ℕ → Finset ℕ}
    {U : ℕ → ℕ → Finset ℕ} {V : ℕ → ℕ → ℕ → Finset ℕ}
    {X w : ℕ → ℝ} {z : ℕ → ℕ → ℕ → ℝ}
    (hM : Distribution M X w) (hP : Distribution P X w)
    (hA : A ⊆ M) (hQ : ∀ p ∈ A, Q p ⊆ M)
    (hU : ∀ p ∈ A, ∀ q ∈ Q p, U p q ⊆ P)
    (hV : ∀ p ∈ A, ∀ q ∈ Q p, ∀ u ∈ U p q, V p q u ⊆ P)
    (hbox : ∀ p ∈ A, ∀ q ∈ Q p, ∀ u ∈ U p q, ∃ i j r : ℕ,
      i < 39 ∧ j ∈ Ico i 39 ∧ r < 24 ∧ 0 < dy i j ∧
      markMem i (X p) ∧ markMem j (X q) ∧ yMem i j r (X u) ∧
      ∀ v ∈ V p q u, z p q u ≤ 1 ∧ 0.01 ≤ X v ∧ (low i j r:ℝ)/288000000 ≤ X v ∧
        0 ≤ z p q u - X v ∧ z p q u - X v ≤ ((F i j r:ℝ)-1)/288000000) :
    (∑ p ∈ A, ∑ q ∈ Q p, ∑ u ∈ U p q, ∑ v ∈ V p q u,
      w p * w q * (w v * w u * price (X u) (z p q u - X v))) ≤
      (∑ i ∈ range 39, ∑ j ∈ Ico i 39, ∑ r ∈ range 24, cell i j r) := by
  choose! I J R hh using hbox
  have hgrid : ∀ p ∈ A, ∀ q ∈ Q p, ∀ u ∈ U p q,
      I p q u < 39 ∧ J p q u ∈ Ico (I p q u) 39 ∧ R p q u < 24 := by
    intro p hp q hq u hu
    obtain ⟨hi,hj,hr,_⟩ := hh p hp q hq u hu
    exact ⟨hi,hj,hr⟩
  rw [part_sum A Q U I J R hgrid]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun r hr => ?_
  let C := part U I J R i j r
  have hc : ∀ p ∈ A, ∀ q ∈ Q p, ∀ u ∈ C p q,
      0 < dy i j ∧ markMem i (X p) ∧ markMem j (X q) ∧
      u ∈ P ∧ yMem i j r (X u) ∧
      ∀ v ∈ V p q u, v ∈ P ∧ z p q u ≤ 1 ∧ 0.01 ≤ X v ∧ (low i j r:ℝ)/288000000 ≤ X v ∧
        0 ≤ z p q u - X v ∧ z p q u - X v ≤ ((F i j r:ℝ)-1)/288000000 := by
    intro p hp q hq u hu
    obtain ⟨hu',ei,ej,er⟩ := part_mem hu
    obtain ⟨_,_,_,h⟩ := hh p hp q hq u hu'
    rw [ei,ej,er] at h
    obtain ⟨hd,hp',hq',hu'',hv⟩ := h
    exact ⟨hd,hp',hq',hU p hp q hq hu',hu'',fun v hv' => ⟨hV p hp q hq u hu' hv',hv v hv'⟩⟩
  by_cases hd : 0 < dy i j
  · have hmarks : ∀ p ∈ A, ∀ q ∈ Q p, ∀ u ∈ C p q, markMem i (X p) ∧ markMem j (X q) := by
      intro p hp q hq u hu
      obtain ⟨_,h₁,h₂,_⟩ := hc p hp q hq u hu
      exact ⟨h₁,h₂⟩
    rw [filter_marks A Q C X i j hmarks]
    refine grid_cell hM hP (mem_range.mp hi) (mem_Ico.mp hj).2 (mem_range.mp hr) hd
      _ _ C V z ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp',h⟩ := mem_filter.mp hp
      exact ⟨hA hp',h⟩
    · intro p hp q hq
      obtain ⟨hq',h⟩ := mem_filter.mp hq
      exact ⟨hQ p (mem_filter.mp hp).1 hq',h⟩
    · intro p hp q hq u hu
      obtain ⟨_,_,_,hu',hy,_⟩ := hc p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 u hu
      exact ⟨hu',hy⟩
    · intro p hp q hq u hu
      exact (hc p (mem_filter.mp hp).1 q (mem_filter.mp hq).1 u hu).2.2.2.2.2
  · rw [cell,ite_eq_left (Nat.eq_zero_of_not_pos hd)]
    refine le_of_eq (sum_eq_zero fun p hp => sum_eq_zero fun q hq => sum_eq_zero fun u hu => ?_)
    exact (hd (hc p hp q hq u hu).1).elim

end BB.Fee
end

end

/- GridFeeRange -/
section

/-! Locate an ordered mark pair and the smaller of the two
sieve coordinates. No coordinate is rounded in the measure. -/
open Finset
noncomputable section
namespace BB.Fee

def admissible (a b d x z : ℝ) : Prop :=
  0.155 ≤ a ∧ a ≤ b ∧ b ≤ 0.1901 ∧ d ≤ 0.594955-a-b ∧
  0.01 ≤ z ∧ z ≤ x ∧ 0.246895 < a + 1.5*z ∧ 0.404845-b-3*z ≤ x ∧
  0 ≤ d-x-3*z ∧ d-x-3*z ≤ 0.190105-a

private def place (n : ℕ) (a : ℝ) : ℕ := min (n-1) ⌊a⌋₊

private theorem place_mem {n : ℕ} {a : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hb : a ≤ n) :
    place n a < n ∧ (place n a : ℝ) ≤ a ∧ a ≤ (place n a : ℝ) + 1 := by
  have hl : place n a ≤ n-1 := min_le_left _ _
  refine ⟨by omega, le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le ha), ?_⟩
  rw [place, Nat.cast_min, Nat.cast_sub hn, Nat.cast_one, ← min_add_add_right]
  exact le_min (by linarith) (Nat.lt_floor_add_one a).le

private def markIdx (a : ℝ) : ℕ := place 39 ((10^6*a-155000)/900)

private theorem markIdx_mono : Monotone markIdx := by
  intro a b h
  exact min_le_min le_rfl (Nat.floor_mono (by linarith))

private theorem markIdx_mem {a : ℝ} (ha : 0.155 ≤ a) (hb : a ≤ 0.1901) :
    markIdx a < 39 ∧ markMem (markIdx a) a := by
  have h : markIdx a < 39 ∧ (markIdx a:ℝ) ≤ (10^6*a-155000)/900 ∧
      (10^6*a-155000)/900 ≤ (markIdx a:ℝ)+1 :=
    place_mem (by decide : 0 < 39) (by linarith) (by push_cast; linarith)
  refine ⟨h.1, ?_⟩
  unfold markMem s
  push_cast
  constructor <;> linarith only [h.2.1, h.2.2]

private theorem s_le {i : ℕ} (hi : i < 39) : s i ≤ 189200 := by
  unfold s
  omega

private theorem T_eq {i j : ℕ} (hi : i < 39) (hj : j < 39) :
    (T i j:ℝ) = 288 * (594955 - (s i:ℝ) - s j) := by
  have := s_le hi
  have := s_le hj
  rw [T, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  norm_num

private theorem c_eq {i : ℕ} (hi : i < 39) :
    (c i:ℝ) = 192 * (245995 - (s i:ℝ)) := by
  rw [c, Nat.cast_mul, Nat.cast_sub (by have := s_le hi; omega)]
  norm_num

private theorem grid_dy (i j : ℕ) (h : 4*c i < T i j) :
    0 < dy i j ∧ 4*(c i+24*dy i j) = T i j := by
  unfold dy
  unfold c T at *
  omega

private theorem choose_y {a b d x z : ℝ} {i j : ℕ}
    (hi : i < 39) (hj : j < 39) (ha : markMem i a) (hb : markMem j b)
    (h : admissible a b d x z) :
    ∃ r : ℕ, r < 24 ∧ 0 < dy i j ∧ yMem i j r z := by
  obtain ⟨_, _, _, hd, _, hzx, hl, _, he, _⟩ := h
  have hc : (c i:ℝ) < 288000000*z := by
    linarith only [c_eq hi, ha.2, hl]
  have ht : 4*(288000000*z) ≤ (T i j:ℝ) := by
    linarith only [T_eq hi hj, ha.1, hb.1, hd, hzx, he]
  have ht' : 4*c i < T i j := by
    exact_mod_cast (show 4*(c i:ℝ) < T i j by linarith)
  obtain ⟨hd', htop⟩ := grid_dy i j ht'
  have htop' : 4*((c i:ℝ)+24*dy i j) = T i j := by exact_mod_cast htop
  have dp : 0 < (dy i j:ℝ) := by exact_mod_cast hd'
  let r := place 24 ((288000000*z-c i)/dy i j)
  obtain ⟨hr, hu, hv⟩ : r < 24 ∧ (r:ℝ) ≤ (288000000*z-c i)/dy i j ∧
      (288000000*z-c i)/dy i j ≤ (r:ℝ)+1 :=
    place_mem (by decide : 0 < 24) (div_nonneg (sub_nonneg.mpr hc.le) dp.le)
      ((div_le_iff₀ dp).mpr (by push_cast; linarith only [ht, htop']))
  refine ⟨r, hr, hd', ?_⟩
  unfold yMem y
  push_cast
  constructor
  · linarith only [(le_div_iff₀ dp).mp hu]
  · linarith only [(div_le_iff₀ dp).mp hv]

private theorem lower_x {a b d x z : ℝ} {i j r : ℕ}
    (hj : j < 39) (hb : markMem j b) (hz : yMem i j r z)
    (h : admissible a b d x z) :
    (low i j r:ℝ)/288000000 ≤ x := by
  obtain ⟨_, _, _, _, hz0, hzx, _, hl, _⟩ := h
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 288000000)).mpr
  rw [low, Nat.cast_max]
  refine max_le (by linarith only [hz.1, hzx]) ?_
  by_cases e : 3 * (y i j r + dy i j) ≤ 288 * (403945 - s j)
  · rw [Nat.cast_sub e, Nat.cast_mul, Nat.cast_sub (by have := s_le hj; omega)]
    push_cast
    linarith only [hl, hb.2, hz.2]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge e), Nat.cast_zero]
    linarith only [hz0, hzx]

private theorem upper_gap {a b d x z : ℝ} {i j r : ℕ}
    (hi : i < 39) (hj : j < 39) (ha : markMem i a) (hb : markMem j b)
    (hz : yMem i j r z) (h : admissible a b d x z) :
    d-3*z-x ≤ ((F i j r:ℝ)-1)/288000000 := by
  obtain ⟨_, _, _, hd, _, hzx, _, _, he, hmax⟩ := h
  have hel : 4*y i j r ≤ T i j := by
    exact_mod_cast (show 4*(y i j r:ℝ) ≤ T i j by
      linarith only [T_eq hi hj, ha.1, hb.1, hd, hzx, he, hz.1])
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 288000000)).mpr
  rw [F, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Nat.cast_min]
  refine le_min ?_ ?_
  · rw [Nat.cast_mul, Nat.cast_sub (by have := s_le hi; omega)]
    push_cast
    linarith only [ha.1, hmax]
  · rw [Nat.cast_sub hel, T_eq hi hj]
    push_cast
    linarith only [ha.1, hb.1, hd, hzx, hz.1]

theorem grid_location {a b d x z : ℝ} (h : admissible a b d x z) :
    ∃ i j r : ℕ, i < 39 ∧ j ∈ Ico i 39 ∧ r < 24 ∧ 0 < dy i j ∧
      markMem i a ∧ markMem j b ∧ yMem i j r z ∧
      ∀ u : ℝ, admissible a b d u z → d-3*z ≤ 1 ∧ 0.01 ≤ u ∧
        (low i j r:ℝ)/288000000 ≤ u ∧ 0 ≤ d-3*z-u ∧
          d-3*z-u ≤ ((F i j r:ℝ)-1)/288000000 := by
  obtain ⟨hi, ha⟩ := markIdx_mem h.1 (h.2.1.trans h.2.2.1)
  obtain ⟨hj, hb⟩ := markIdx_mem (h.1.trans h.2.1) h.2.2.1
  obtain ⟨r, hr, hd, hz⟩ := choose_y hi hj ha hb h
  refine ⟨_, _, r, hi, mem_Ico.mpr ⟨markIdx_mono h.2.1, hj⟩, hr, hd, ha, hb, hz, ?_⟩
  intro u hu
  have hu' := hu
  obtain ⟨ha0, hab, _, hd0, hz0, hzu, _, _, he, _⟩ := hu'
  exact ⟨by linarith only [ha0, hab, hd0, hz0], hz0.trans hzu, lower_x hj hb hz hu,
    by linarith only [he], upper_gap hi hj ha hb hz hu⟩

end BB.Fee
end

end

/- GridFee -/
section

/-! The injection follows the pattern of the Apache-2.0 module
Conjectures.Goldbach.WeakChenLi2026S2SieveLower.QuadSum.
Charge the unordered two-element sieve sets by a pair of labels.
The smaller label fixes the vertical cell. The sieve level and both
marks are fixed throughout each such inner sum. -/
open Finset
open scoped Classical
noncomputable section
namespace BB.Fee

private def big (P : Finset ℕ) (X : ℕ → ℝ) (a b d : ℝ) (u : ℕ) :=
  P.filter fun v => admissible a b d (X v) (X u)

private def small (P : Finset ℕ) (X : ℕ → ℝ) (a b d : ℝ) :=
  P.filter fun u => (big P X a b d u).Nonempty

private lemma inject {P : Finset ℕ} {X w : ℕ → ℝ} {a b d : ℝ}
    {f : Finset ℕ → ℝ} {Fs : Finset (Finset ℕ)}
    (hm : Distribution P X w)
    (h : ∀ z ∈ Fs, Bad a b d P X w f z) :
    (∑ z ∈ Fs, f z) ≤ ∑ u ∈ small P X a b d, ∑ v ∈ big P X a b d u,
      w v * w u * price (X u) (d-3*X u-X v) := by
  have pick : ∀ z ∈ Fs, ∃ v u, z = {v,u} ∧ v ∈ P ∧ u ∈ P ∧
      admissible a b d (X v) (X u) ∧ f z ≤ w v * w u * price (X u) (d-3*X u-X v) := by
    intro z hz
    obtain ⟨hP, _, ha, hab, hb, hd, v, u, he, ht, htu, hl, hr, h0, h1, hf⟩ := h z hz
    refine ⟨v, u, he, hP (by rw [he]; simp), hP (by rw [he]; simp),
      ⟨ha, hab, hb, hd, ht, htu, hl, hr, h0, h1⟩, ?_⟩
    rwa [show d-3*X u-X v = d-X v-3*X u by ring]
  choose! v u hvu using pick
  let S := ((small P X a b d) ×ˢ P).filter fun e => admissible a b d (X e.2) (X e.1)
  let g (e : ℕ × ℕ) := w e.2 * w e.1 * price (X e.1) (d-3*X e.1-X e.2)
  calc
    _ ≤ ∑ e ∈ S, g e := by
      refine sum_le_sum_of_injOn (fun z => (u z, v z)) ?_ (image_subset_iff.mpr ?_) ?_ ?_
      · intro z hz z' hz' he
        obtain ⟨hu, hv⟩ := Prod.mk.inj he
        rw [(hvu z hz).1, (hvu z' hz').1, hu, hv]
      · intro z hz
        obtain ⟨_, hv, hu, hreg, _⟩ := hvu z hz
        have hv' : v z ∈ big P X a b d (u z) := mem_filter.mpr ⟨hv,hreg⟩
        exact mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_filter.mpr ⟨hu, v z, hv'⟩,hv⟩,hreg⟩
      · exact fun z hz => (hvu z hz).2.2.2.2
      · rintro ⟨i,j⟩ hij _
        obtain ⟨hp, ht⟩ := mem_filter.mp hij
        obtain ⟨hi, hj⟩ := mem_product.mp hp
        have hwi := hm.nn i (mem_filter.mp hi).1
        have hwj := hm.nn j hj
        obtain ⟨_, _, _, _, hi', _, _, _, hd, _⟩ := ht
        have hxi : 0 ≤ X i := by change 0.01 ≤ X i at hi'; linarith
        have hxj : 0 ≤ d-3*X i-X j := by change 0 ≤ d-X j-3*X i at hd; linarith
        dsimp only [g, price]
        positivity
    _ = _ := by simp only [S, g, sum_filter, sum_product, big]

theorem total {M P : Finset ℕ} {X w : ℕ → ℝ} {Q : ℕ → Finset ℕ}
    {d : ℕ → ℕ → ℝ} {Fs : ℕ → ℕ → Finset (Finset ℕ)}
    {f : ℕ → ℕ → Finset ℕ → ℝ}
    (hm : Distribution M X w) (hp : Distribution P X w)
    (hQ : ∀ p ∈ M, Q p ⊆ M)
    (hbad : ∀ p ∈ M, ∀ q ∈ Q p, ∀ u ∈ Fs p q, Bad (X p) (X q) (d p q) P X w (f p q) u) :
    (∑ p ∈ M, ∑ q ∈ Q p, w p * w q * ∑ u ∈ Fs p q, f p q u) ≤ 0.00505 := by
  let U p q := small P X (X p) (X q) (d p q)
  let V p q := big P X (X p) (X q) (d p q)
  let z p q u := d p q - 3*X u
  have hu : ∀ p ∈ M, ∀ q ∈ Q p, U p q ⊆ P :=
    fun _ _ _ _ => filter_subset _ _
  have hv : ∀ p ∈ M, ∀ q ∈ Q p, ∀ u ∈ U p q, V p q u ⊆ P :=
    fun _ _ _ _ _ _ => filter_subset _ _
  refine le_trans ?_ ((grid_sum (z := z) hm hp (Subset.refl M) hQ hu hv ?_).trans grid_cert)
  · refine sum_le_sum fun p hp' => sum_le_sum fun q hq => ?_
    have h := mul_le_mul_of_nonneg_left (inject hp (hbad p hp' q hq))
      (mul_nonneg (hm.nn p hp') (hm.nn q (hQ p hp' hq)))
    simp_rw [mul_sum] at h
    simpa only [U, V, z, mul_sum] using h
  · intro p _ q _ u h
    obtain ⟨v, hv⟩ := (mem_filter.mp h).2
    obtain ⟨i, j, r, hi, hj, hr, hd, ha, hb, hy, hbox⟩ := grid_location (mem_filter.mp hv).2
    exact ⟨i,j,r,hi,hj,hr,hd,ha,hb,hy,fun v hv => hbox (X v) (mem_filter.mp hv).2⟩

end BB.Fee
end

end
