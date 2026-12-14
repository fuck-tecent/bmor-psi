import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuTreeCore
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPeel

/-!
SPDX-License-Identifier: Apache-2.0

Finite passage from the original signed expression to all leaves.
For fixed m every selected prime exceeds N to the power h. The number
of such distinct divisors is bounded before choosing the mesh. Thus a
single error for close pairs controls the full iteration.
-/

noncomputable section
namespace WuChen.Tree
open Finset Mesh Pack Peel WangSieve Dyadic2k.RI
open scoped Classical

def read (N m : ℕ) : Read :=
  fun _ pos _ z => if pos then I N m z else -I N m z

def initial (N m : ℕ) : ℝ :=
  I N m b * (1 - hits (band b a N) m / 2)

def stateValue (n N m : ℕ) (xs : List ℕ) : ℝ :=
  if xs = [] then initial N m
  else if Even xs.length then I N m (cut n xs) else -I N m (cut n xs)

variable {n N m i j : ℕ} {xs : List ℕ}

theorem max_hits (hN : 1 < N) (hm : 0 < m) (hmN : m < N) (n : ℕ) :
    ∑ i ∈ cells n h a, X n N m i ≤ 1250 := by
  rw [sum_X (by omega) (edge_h n) (edge_a n) h_pos.le (hb.trans ba).le a_one.le]
  let S := (band h a N).filter fun q => q ∣ m
  change (S.card:ℝ) ≤ 1250
  have hsub : S ⊆ m.primeFactors := by
    intro q hq
    obtain ⟨ha,hd⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(band_mem.mp ha).1,hd,hm.ne'⟩
  by_contra! hbad
  have hN1 : (1:ℝ) < N := by exact_mod_cast hN
  have hh : (1:ℝ) ≤ h * S.card := by unfold h;linarith
  have hmn : (N:ℝ) ≤ m := by
    calc
      (N:ℝ) = (N:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (N:ℝ)^(h*S.card) := Real.rpow_le_rpow_of_exponent_le hN1.le hh
      _ = ∏ _q ∈ S, (N:ℝ)^h := by
        rw [prod_const,Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      _ ≤ ∏ q ∈ S, (q:ℝ) := by
        apply prod_le_prod₀ (fun _ _ => by positivity)
        exact fun _ hq => (band_mem.mp (mem_filter.mp hq).1).2.2.2.1.le
      _ ≤ (m:ℝ) := by
        rw [← Nat.cast_prod]
        exact Nat.cast_le.mpr (Nat.le_of_dvd hm
          ((prod_dvd_prod_of_subset _ _ _ hsub).trans (Nat.prod_primeFactors_dvd m)))
  exact hmN.not_ge (Nat.cast_le.mp hmn)

theorem cells_split (n : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ cells n h a, f i = (∑ i ∈ cells n h b, f i) + ∑ i ∈ cells n b a, f i := by
  have hd : Disjoint (cells n h b) (cells n b a) := by
    exact disjoint_left.mpr fun _ hi hj =>
      (mem_cells.mp hj).2.2.1.not_ge (mem_cells.mp hi).2.2.2
  have he : cells n h a = cells n h b ∪ cells n b a := by
    ext i
    rw [mem_union,mem_cells,mem_cells,mem_cells]
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      rcases le_or_gt (top n i) b with hg|hg
      · exact Or.inl ⟨h1,h2,h3,hg⟩
      exact Or.inr ⟨h1,h2,hg,h4⟩
    rintro (⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩)
    · exact ⟨h1,h2,h3,h4.trans ba.le⟩
    exact ⟨h1,h2,hb.trans h3,h4⟩
  rw [he,sum_union hd]

theorem state_snoc (n N m i : ℕ) (xs : List ℕ) :
    stateValue n N m (xs ++ [i]) =
      if Even xs.length then -I N m (cut n (xs ++ [i])) else I N m (cut n (xs ++ [i])) := by
  by_cases he : Even xs.length
  · simp [stateValue,Nat.even_add_one,he]
  simp [stateValue,he,Nat.not_even_iff_odd.mp he]

theorem root_expand (hN : 1 ≤ N) (n m : ℕ) :
    initial N m ≤ I N m h +
      (∑ i ∈ next n [], (X n N m i * rate n [] i) * stateValue n N m ([] ++ [i])) +
      penalty n N m := by
  let f (i : ℕ) := (X n N m i * rate n [] i) * stateValue n N m ([] ++ [i])
  have lo : ∑ i ∈ cells n h b, f i =
      ∑ i ∈ cells n h b, X n N m i * (-I N m (bot n i)) := by
    refine sum_congr rfl fun i hi => ?_
    have hu := (mem_cells.mp hi).2.2.2
    have he : min b (bot n i) = bot n i := min_eq_right ((bot_lt _ _).le.trans hu)
    unfold f
    rw [state_snoc,cut_snoc,he]
    simp [rate,Pack.Grid.firstWeight,hu]
  have high : ∑ i ∈ cells n b a, f i = -(hits (band b a N) m * I N m b / 2) := by
    rw [← sum_X hN (edge_b n) (edge_a n) (h_pos.trans hb).le ba.le a_one.le m, sum_mul,
      Finset.sum_div,← sum_neg_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hu := (mem_cells.mp hi).2.2.1
    have he : min b (bot n i) = b := min_eq_left (bot_ge (edge_b n) hi)
    unfold f
    rw [state_snoc,cut_snoc,he]
    simp [rate,Pack.Grid.firstWeight,hu.not_ge]
    ring
  rw [next_nil,cells_split n f,lo,high]
  unfold initial
  linarith only [Peel.positive hN n m ba.le le_rfl hb.le]

theorem ordinary_expand (hN : 1 ≤ N) (s : Active n xs) (m : ℕ) :
    stateValue n N m xs ≤ normal n (read N m) xs +
      (∑ i ∈ next n xs, (X n N m i * rate n xs i) * stateValue n N m (xs ++ [i])) +
      penalty n N m := by
  by_cases hx : xs = []
  · subst xs
    have he : min h (D/3) = h := min_eq_left (by norm_num [h,D])
    simpa [normal,stateValue,read,left_nil,he] using root_expand hN n m
  have he : ∑ i ∈ next n xs, (X n N m i * rate n xs i) * stateValue n N m (xs ++ [i]) =
      ∑ i ∈ next n xs, X n N m i *
        (if Even xs.length then -I N m (bot n i) else I N m (bot n i)) := by
    refine sum_congr rfl fun i hi => ?_
    rw [state_snoc,on_snoc hi hx,rate,ite_eq_right hx,mul_one]
  rw [he,stateValue,ite_eq_right hx,normal]
  have hcut := cut_le n xs
  by_cases hp : Even xs.length
  · simp only [ite_eq_left hp,read,ite_true]
    refine (Peel.positive hN n m (bound_le n xs) ?_ s.floor).trans ?_
    · unfold bound;rw [ite_eq_right hx,ite_eq_left hp];exact min_le_left _ _
    exact add_le_add (add_le_add (I_mono hN (min_le_left _ _) m) le_rfl) le_rfl
  simp only [ite_eq_right hp,read,Bool.false_eq_true,ite_false]
  have hn : next n xs = cells n h (cut n xs) := by
    rw [next,bound,ite_eq_right hx,ite_eq_right hp]
  rw [hn]
  exact (Peel.negative hN s.toState.cut_edge s.floor
    (hcut.trans (ba.le.trans a_one.le)) m).trans (le_add_of_nonneg_right (penalty_nn ..))

end WuChen.Tree
end

/-!
SPDX-License-Identifier: Apache-2.0

At a stopped odd child we use nonpositivity. At a stopped even child
we decrease the cut. The resulting finite inequalities telescope in
the level variable, before invoking a single asymptotic estimate.
-/
noncomputable section
namespace WuChen.Tree
open Finset Mesh Pack Peel
open scoped Classical

variable {n N m i j : ℕ} {xs : List ℕ}

theorem charge_le_cut (s : Active n xs) (hi : i ∈ next n xs)
    (hp : Charge (top n) xs i) :
    budget n xs i / 3 ≤ cut n (xs ++ [i]) := by
  have hx : xs ≠ [] := by
    have ho := hp.odd
    exact fun he => by simp [he] at ho
  rw [on_snoc hi hx]
  have hhard : Hard (mass (top n) (xs ++ [i])) (top n i) := hp.elim And.left And.left
  have h₁ : budget n xs i ≤ left n (xs ++ [i]) := level_le _ _ _ _
  have ht := (s.toState.range_top hi).1
  have he := step_le n
  unfold h at ht
  unfold left D at h₁
  unfold Hard at hhard
  unfold bot
  linarith only [ht,he,h₁,hhard]

theorem branch_le (hN : 1 ≤ N) (s : Active n xs) (hi : i ∈ next n xs) (m : ℕ) :
    stateValue n N m (xs ++ [i]) ≤
      (if Charge (top n) xs i then shifted n (read N m) xs i else 0) +
      (if openStep n xs i then stateValue n N m (xs ++ [i]) else 0) := by
  by_cases hc : Charge (top n) xs i
  · have hn : ¬ openStep n xs i := fun h => h.2 hc
    rw [ite_eq_left hc,ite_eq_right hn,add_zero,state_snoc,
      ite_eq_right (Nat.not_even_iff_odd.mpr hc.odd)]
    exact I_mono hN (charge_le_cut s hi hc) m
  rw [ite_eq_right hc,zero_add]
  by_cases hd : Drop (top n) D xs i
  · have hn : ¬ openStep n xs i := fun h => h.1 hd
    rw [ite_eq_right hn,state_snoc,ite_eq_left hd.even]
    exact neg_nonpos.mpr (I_nn ..)
  rw [ite_eq_left (show openStep n xs i from ⟨hd,hc⟩)]

theorem children_le (hN : 1 ≤ N) (s : Active n xs) (m : ℕ) :
    stateValue n N m xs ≤ outgoing n (X n N m) (read N m) xs +
      (∑ i ∈ live n xs, (X n N m i * rate n xs i) * stateValue n N m (xs ++ [i])) +
      penalty n N m := by
  have hh := sum_le_sum (s := next n xs) fun i hi =>
    mul_le_mul_of_nonneg_left (branch_le hN s hi m)
      (mul_nonneg (X_nn n N m i) (rate_pos n i xs).le)
  simp only [mul_add,sum_add_distrib] at hh
  have hx := ordinary_expand hN s m
  unfold outgoing live
  rw [sum_filter]
  simp only [mul_ite,mul_zero] at hh ⊢
  linarith only [hx,hh]

theorem next_sum_le (hN : 1 < N) (hm : 0 < m) (hmN : m < N) (n j : ℕ) :
    layer n (X n N m) j (stateValue n N m) ≤
      layer n (X n N m) j (outgoing n (X n N m) (read N m)) +
      layer n (X n N m) (j+1) (stateValue n N m) +
      penalty n N m * 1250^j := by
  have hw : ∀ i ∈ cells n h a, 0 ≤ X n N m i := fun _ _ => X_nn ..
  let A := stateValue n N m
  let T := outgoing n (X n N m) (read N m)
  let R (xs : List ℕ) := ∑ i ∈ live n xs, (X n N m i * rate n xs i) * A (xs ++ [i])
  have hs : layer n (X n N m) j A ≤
      layer n (X n N m) j (fun xs => (T xs + R xs) + penalty n N m * 1) := by
    apply layer_mono hw
    intro xs _ hc
    rw [mul_one]
    exact children_le (by omega) hc m
  rw [layer_add,layer_add,layer_mul] at hs
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (layer_bound hw (max_hits hN hm hmN n) j) (penalty_nn n N m)))

def collisionFactor : ℝ := ∑ j ∈ range 729, (1250:ℝ)^j

theorem collision_pos : 0 < collisionFactor := by
  have ht (k : ℕ) (hk : 0 < k) : 0 < ∑ j ∈ range k, (1250:ℝ)^j := by
    refine Finset.sum_pos ?_ ⟨0,mem_range.mpr hk⟩
    intro i _; positivity
  unfold collisionFactor
  have hpos : 0 < (729:ℕ) := by decide
  generalize (729:ℕ) = k at *
  exact ht k hpos

theorem finite_sieve (hN : 1 < N) (hm : 0 < m) (hmN : m < N) (n : ℕ) :
    initial N m ≤ account n (X n N m) (read N m) + penalty n N m * collisionFactor := by
  let V (j : ℕ) := layer n (X n N m) j (stateValue n N m)
  let T (j : ℕ) := layer n (X n N m) j (outgoing n (X n N m) (read N m))
  have hh : ∑ j ∈ range 729, (V j - V (j+1)) ≤
      ∑ j ∈ range 729, (T j + penalty n N m * 1250^j) := by
    refine sum_le_sum fun j _ => ?_
    have hs : V j ≤ T j + V (j+1) + penalty n N m * 1250^j := next_sum_le hN hm hmN n j
    linarith only [hs]
  have ht (k : ℕ) : (∑ j ∈ range k, (V j - V (j+1))) = V 0 - V k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,ih];ring
  have hv : V 729 = 0 := layer_end _ _ _
  have hv0 : V 0 = initial N m := by simp [V,layer,stateValue]
  rw [ht,hv,hv0,sub_zero,sum_add_distrib,← mul_sum] at hh
  exact hh

end WuChen.Tree
end
