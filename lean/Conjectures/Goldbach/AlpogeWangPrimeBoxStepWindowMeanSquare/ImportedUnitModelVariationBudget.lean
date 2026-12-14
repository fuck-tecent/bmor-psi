import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Upstream source: AlpogeWangPrimeBoxUnitModelVariationBudget
-- Goldbach-Proofs main commit 4d16a2379cfbcce4a71be0071ba7a247cc413189; author shengtongz.
-- Original source SHA256 99c184383a9bd04e9eb664de859f708275963d0f34cf96acf3bbeb4b06f3e90e.
-- Adapted with task-local names.

private noncomputable def totalVar (ρ : ℤ →₀ ℝ) : ℝ :=
  ∑' n : ℤ, |ρ (n + 1) - ρ n|

private def varSupport (ρ : ℤ →₀ ℝ) : Finset ℤ :=
  ρ.support ∪ ρ.support.image (fun n => n - 1)

private lemma mem_varSupport_of_ne (ρ : ℤ →₀ ℝ) (n : ℤ)
    (h : |ρ (n + 1) - ρ n| ≠ 0) : n ∈ varSupport ρ := by
  by_cases hn : ρ n = 0
  · have h1 : ρ (n + 1) ≠ 0 := by
      intro h1
      apply h
      simp [hn, h1]
    have hs : n + 1 ∈ ρ.support := Finsupp.mem_support_iff.mpr h1
    refine Finset.mem_union_right _ ?_
    exact Finset.mem_image.mpr ⟨n + 1, hs, by ring⟩
  · exact Finset.mem_union_left _ (Finsupp.mem_support_iff.mpr hn)

private lemma variation_eq_zero_of_not_mem (ρ : ℤ →₀ ℝ) (n : ℤ)
    (h : n ∉ varSupport ρ) : |ρ (n + 1) - ρ n| = 0 := by
  by_contra hne
  exact h (mem_varSupport_of_ne ρ n hne)

private lemma summable_variation (ρ : ℤ →₀ ℝ) :
    Summable (fun n : ℤ => |ρ (n + 1) - ρ n|) :=
  summable_of_ne_finset_zero (s := varSupport ρ) fun n hn =>
    variation_eq_zero_of_not_mem ρ n hn

private lemma totalVar_nonneg (ρ : ℤ →₀ ℝ) : 0 ≤ totalVar ρ :=
  tsum_nonneg fun _ => abs_nonneg _

private lemma tsum_variation_shift (ρ : ℤ →₀ ℝ) (c : ℤ) :
    ∑' s : ℤ, |ρ (s + c + 1) - ρ (s + c)| = totalVar ρ :=
  (Equiv.addRight c).tsum_eq (fun n => |ρ (n + 1) - ρ n|)

private def edgeTerm (d : ℕ) (ρ : ℤ →₀ ℝ) (base : ℤ) (t : ℕ) : ℝ :=
  if t + 1 < d then |ρ (base + (t : ℤ) + 1) - ρ (base + (t : ℤ))| else 0

private def blockVar (d : ℕ) (ρ : ℤ →₀ ℝ) (base : ℤ) : ℝ :=
  ∑ t ∈ Finset.range d, edgeTerm d ρ base t

private def windowVar (d H : ℕ) (ρ : ℤ →₀ ℝ) (s : ℤ) : ℝ :=
  ∑ k ∈ Finset.range H, blockVar d ρ (s + (k : ℤ) * (d : ℤ))

private lemma edgeTerm_nonneg (d : ℕ) (ρ : ℤ →₀ ℝ) (base : ℤ) (t : ℕ) :
    0 ≤ edgeTerm d ρ base t := by
  unfold edgeTerm
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

private lemma blockVar_nonneg (d : ℕ) (ρ : ℤ →₀ ℝ) (base : ℤ) : 0 ≤ blockVar d ρ base :=
  Finset.sum_nonneg fun t _ => edgeTerm_nonneg d ρ base t

private lemma windowVar_nonneg (d H : ℕ) (ρ : ℤ →₀ ℝ) (s : ℤ) : 0 ≤ windowVar d H ρ s :=
  Finset.sum_nonneg fun _ _ => blockVar_nonneg d ρ _

private lemma edgeTerm_le_abs (d : ℕ) (ρ : ℤ →₀ ℝ) (base : ℤ) (t : ℕ) :
    edgeTerm d ρ base t ≤ |ρ (base + (t : ℤ) + 1) - ρ (base + (t : ℤ))| := by
  unfold edgeTerm
  split_ifs
  · exact le_rfl
  · exact abs_nonneg _

private lemma abs_sub_le_range (ρ : ℤ →₀ ℝ) (a : ℤ) (m : ℕ) :
    |ρ (a + m) - ρ a| ≤ ∑ i ∈ Finset.range m, |ρ (a + i + 1) - ρ (a + i)| := by
  have htelescope : ρ (a + m) - ρ a =
      ∑ i ∈ Finset.range m, (ρ (a + (i : ℤ) + 1) - ρ (a + (i : ℤ))) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← ih]
      push_cast
      ring
  rw [htelescope]
  exact Finset.abs_sum_le_sum_abs _ _

private lemma path_le_blockVar (d : ℕ) (ρ : ℤ →₀ ℝ) (base : ℤ) (u v : ℕ)
    (hu : u < d) (hv : v < d) :
    |ρ (base + (u : ℤ)) - ρ (base + (v : ℤ))| ≤ blockVar d ρ base := by
  have hpath_le : ∀ a b : ℕ, a ≤ b → b < d →
      |ρ (base + (a : ℤ)) - ρ (base + (b : ℤ))| ≤ blockVar d ρ base := by
    intro a b hab hb
    have hcast : base + (b : ℤ) = base + (a : ℤ) + ((b - a : ℕ) : ℤ) := by
      rw [Nat.cast_sub hab]
      ring
    have hle : |ρ (base + (b : ℤ)) - ρ (base + (a : ℤ))| ≤
        ∑ i ∈ Finset.range (b - a),
          |ρ (base + (a : ℤ) + (i : ℤ) + 1) - ρ (base + (a : ℤ) + (i : ℤ))| := by
      rw [hcast]
      exact abs_sub_le_range ρ (base + (a : ℤ)) (b - a)
    have hinj : Set.InjOn (fun i : ℕ => a + i) (Finset.range (b - a)) := by
      intro x _ y _ hxy
      exact Nat.add_left_cancel hxy
    have himg :
        ∑ i ∈ Finset.range (b - a),
            |ρ (base + (a : ℤ) + (i : ℤ) + 1) - ρ (base + (a : ℤ) + (i : ℤ))| =
          ∑ t ∈ (Finset.range (b - a)).image (fun i => a + i), edgeTerm d ρ base t := by
      rw [Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' : i < b - a := Finset.mem_range.mp hi
      have htlt : a + i + 1 < d := by
        have hle' : a + i + 1 ≤ b := by
          have := Nat.add_sub_of_le hab
          omega
        exact lt_of_le_of_lt hle' hb
      simp only [edgeTerm, htlt, ↓reduceIte]
      congr 2 <;> push_cast <;> ring
    have hsub : (Finset.range (b - a)).image (fun i => a + i) ⊆ Finset.range d := by
      intro t ht
      rcases Finset.mem_image.mp ht with ⟨i, hi, rfl⟩
      have hi' : i < b - a := Finset.mem_range.mp hi
      rw [Finset.mem_range]
      have : a + i < b := by
        have := Nat.add_sub_of_le hab
        omega
      exact lt_trans this hb
    have hsum :
        ∑ t ∈ (Finset.range (b - a)).image (fun i => a + i), edgeTerm d ρ base t ≤
          blockVar d ρ base := by
      refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
      intro t _ _
      exact edgeTerm_nonneg d ρ base t
    calc
      |ρ (base + (a : ℤ)) - ρ (base + (b : ℤ))|
          = |ρ (base + (b : ℤ)) - ρ (base + (a : ℤ))| := abs_sub_comm _ _
      _ ≤ ∑ i ∈ Finset.range (b - a),
            |ρ (base + (a : ℤ) + (i : ℤ) + 1) - ρ (base + (a : ℤ) + (i : ℤ))| := hle
      _ = ∑ t ∈ (Finset.range (b - a)).image (fun i => a + i), edgeTerm d ρ base t := himg
      _ ≤ blockVar d ρ base := hsum
  rcases le_total u v with huv | hvu
  · exact hpath_le u v huv hv
  · have := hpath_le v u hvu hu
    rwa [abs_sub_comm] at this

private lemma sum_range_mul {M : Type*} [AddCommMonoid M] (d H : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range (d * H), f j =
      ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d, f (k * d + t) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro t _ht
    congr 1
    rw [Nat.mul_comm]

private def classOffset (d : ℕ) [NeZero d] (s : ℤ) (r : ZMod d) : ℕ :=
  (r - (s : ZMod d)).val

private lemma classOffset_lt (d : ℕ) [NeZero d] (s : ℤ) (r : ZMod d) :
    classOffset d s r < d :=
  ZMod.val_lt _

private lemma residue_add_block (d : ℕ) (s : ℤ) (k t : ℕ) :
    ((s + ((k * d + t : ℕ) : ℤ) : ℤ) : ZMod d) =
      ((s + (t : ℤ) : ℤ) : ZMod d) := by
  have h1 : ((s + ((k * d + t : ℕ) : ℤ) : ℤ) : ZMod d) =
      (s : ZMod d) + ((k * d + t : ℕ) : ZMod d) := by
    push_cast
    rfl
  have h2 : ((s + (t : ℤ) : ℤ) : ZMod d) = (s : ZMod d) + (t : ZMod d) := by
    push_cast
    rfl
  rw [h1, h2]
  congr 1
  push_cast
  simp

private lemma residue_eq_iff (d : ℕ) [NeZero d] (s : ℤ) (r : ZMod d) (t : ℕ) (ht : t < d) :
    ((s + (t : ℤ) : ℤ) : ZMod d) = r ↔ t = classOffset d s r := by
  constructor
  · intro h
    have hcast : ((s + (t : ℤ) : ℤ) : ZMod d) = (s : ZMod d) + (t : ZMod d) := by
      push_cast
      rfl
    have htZ : (t : ZMod d) = r - (s : ZMod d) := by
      rw [hcast] at h
      calc
        (t : ZMod d) = ((s : ZMod d) + t) - s := by ring
        _ = r - (s : ZMod d) := by rw [h]
    have hval := congrArg ZMod.val htZ
    rw [ZMod.val_natCast_of_lt ht] at hval
    exact hval
  · intro ht0
    have hcast : ((s + (t : ℤ) : ℤ) : ZMod d) = (s : ZMod d) + (t : ZMod d) := by
      push_cast
      rfl
    rw [hcast, ht0, classOffset, ZMod.natCast_zmod_val]
    ring

private def classSum (d H : ℕ) (ρ : ℤ →₀ ℝ) (s : ℤ) (r : ZMod d) : ℝ :=
  ∑ j ∈ Finset.range (d * H),
    if ((s + (j : ℤ) : ℤ) : ZMod d) = r then ρ (s + (j : ℤ)) else 0

private def totalSum (d H : ℕ) (ρ : ℤ →₀ ℝ) (s : ℤ) : ℝ :=
  ∑ j ∈ Finset.range (d * H), ρ (s + (j : ℤ))

private lemma classSum_eq (d H : ℕ) [NeZero d] (ρ : ℤ →₀ ℝ) (s : ℤ) (r : ZMod d) :
    classSum d H ρ s r =
      ∑ k ∈ Finset.range H, ρ (s + ((k * d + classOffset d s r : ℕ) : ℤ)) := by
  unfold classSum
  rw [sum_range_mul]
  apply Finset.sum_congr rfl
  intro k _hk
  have ht0 : classOffset d s r ∈ Finset.range d :=
    Finset.mem_range.mpr (classOffset_lt d s r)
  rw [Finset.sum_eq_single (classOffset d s r)]
  · have hcond : ((s + ((k * d + classOffset d s r : ℕ) : ℤ) : ℤ) : ZMod d) = r := by
      rw [residue_add_block]
      exact (residue_eq_iff d s r _ (classOffset_lt d s r)).mpr rfl
    rw [ite_eq_left hcond]
  · intro t ht hne
    have htlt : t < d := Finset.mem_range.mp ht
    have hne' : ((s + ((k * d + t : ℕ) : ℤ) : ℤ) : ZMod d) ≠ r := by
      intro heq
      apply hne
      have : ((s + (t : ℤ) : ℤ) : ZMod d) = r := by
        rw [← residue_add_block d s k t]
        exact heq
      exact (residue_eq_iff d s r t htlt).mp this
    rw [ite_eq_right hne']
  · intro hnot
    exact (hnot ht0).elim

private lemma totalSum_eq (d H : ℕ) (ρ : ℤ →₀ ℝ) (s : ℤ) :
    totalSum d H ρ s =
      ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
        ρ (s + ((k * d + t : ℕ) : ℤ)) := by
  unfold totalSum
  exact sum_range_mul d H fun j => ρ (s + (j : ℤ))

private lemma diff_eq (d H : ℕ) [NeZero d] (ρ : ℤ →₀ ℝ) (s : ℤ) (r : ZMod d) :
    (d : ℝ) * classSum d H ρ s r - totalSum d H ρ s =
      ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
        (ρ (s + ((k * d + classOffset d s r : ℕ) : ℤ)) -
          ρ (s + ((k * d + t : ℕ) : ℤ))) := by
  rw [classSum_eq, totalSum_eq]
  have hmul :
      (d : ℝ) * ∑ k ∈ Finset.range H, ρ (s + ((k * d + classOffset d s r : ℕ) : ℤ)) =
        ∑ k ∈ Finset.range H, (d : ℝ) * ρ (s + ((k * d + classOffset d s r : ℕ) : ℤ)) := by
    rw [Finset.mul_sum]
  rw [hmul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _hk
  have hconst :
      ∑ t ∈ Finset.range d, ρ (s + ((k * d + classOffset d s r : ℕ) : ℤ)) =
        (d : ℝ) * ρ (s + ((k * d + classOffset d s r : ℕ) : ℤ)) := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← hconst, ← Finset.sum_sub_distrib]

private lemma abs_diff_le (d H : ℕ) [NeZero d] (ρ : ℤ →₀ ℝ) (s : ℤ) (r : ZMod d) :
    |(d : ℝ) * classSum d H ρ s r - totalSum d H ρ s| ≤
      (d : ℝ) * windowVar d H ρ s := by
  rw [diff_eq]
  have h1 :
      |∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
          (ρ (s + ((k * d + classOffset d s r : ℕ) : ℤ)) -
            ρ (s + ((k * d + t : ℕ) : ℤ)))| ≤
        ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
          |ρ (s + ((k * d + classOffset d s r : ℕ) : ℤ)) -
            ρ (s + ((k * d + t : ℕ) : ℤ))| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    exact Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _
  have h2 :
      ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
          |ρ (s + ((k * d + classOffset d s r : ℕ) : ℤ)) -
            ρ (s + ((k * d + t : ℕ) : ℤ))| ≤
        ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
          blockVar d ρ (s + (k : ℤ) * (d : ℤ)) := by
    apply Finset.sum_le_sum
    intro k _hk
    apply Finset.sum_le_sum
    intro t ht
    have htlt : t < d := Finset.mem_range.mp ht
    have ht0 : classOffset d s r < d := classOffset_lt d s r
    have hbase :
        s + ((k * d + classOffset d s r : ℕ) : ℤ) =
          (s + (k : ℤ) * (d : ℤ)) + (classOffset d s r : ℤ) := by
      push_cast
      ring
    have hbase' :
        s + ((k * d + t : ℕ) : ℤ) =
          (s + (k : ℤ) * (d : ℤ)) + (t : ℤ) := by
      push_cast
      ring
    rw [hbase, hbase']
    exact path_le_blockVar d ρ (s + (k : ℤ) * (d : ℤ)) (classOffset d s r) t ht0 htlt
  have h3 :
      ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
          blockVar d ρ (s + (k : ℤ) * (d : ℤ)) =
        (d : ℝ) * windowVar d H ρ s := by
    unfold windowVar
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _hk
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact h1.trans (h2.trans_eq h3)

private lemma block_index_inj (d H : ℕ) (hd : 0 < d) (s : ℤ) :
    Set.InjOn (fun p : ℕ × ℕ => s + (p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ))
      (↑(Finset.range H ×ˢ Finset.range d)) := by
  intro p hp q hq heq
  have hp' : p ∈ Finset.range H ×ˢ Finset.range d := hp
  have hq' : q ∈ Finset.range H ×ˢ Finset.range d := hq
  have hp2 : p.2 < d := Finset.mem_range.mp (Finset.mem_product.mp hp').2
  have hq2 : q.2 < d := Finset.mem_range.mp (Finset.mem_product.mp hq').2
  have hdiff : (p.2 : ℤ) - (q.2 : ℤ) = ((q.1 : ℤ) - (p.1 : ℤ)) * (d : ℤ) := by
    have heq' : (p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ) = (q.1 : ℤ) * (d : ℤ) + (q.2 : ℤ) := by
      linarith
    linarith
  by_cases hk : q.1 = p.1
  · have hpq : (p.2 : ℤ) = q.2 := by
      rw [hk] at hdiff
      linarith
    have hpq' : p.2 = q.2 := by exact_mod_cast hpq
    exact Prod.ext hk.symm hpq'
  · have hne : ((q.1 : ℤ) - (p.1 : ℤ)) ≠ 0 := by
      intro h
      apply hk
      have : (q.1 : ℤ) = p.1 := sub_eq_zero.mp h
      exact_mod_cast this
    have habs : (d : ℤ) ≤ |((q.1 : ℤ) - (p.1 : ℤ)) * (d : ℤ)| := by
      rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (d : ℤ) from Nat.cast_nonneg d)]
      have h1 : (1 : ℤ) ≤ |((q.1 : ℤ) - (p.1 : ℤ))| := Int.one_le_abs hne
      have hd0 : (0 : ℤ) ≤ d := Nat.cast_nonneg d
      nlinarith
    have hsmall : |(p.2 : ℤ) - (q.2 : ℤ)| < d := by
      have hp2' : (p.2 : ℤ) < d := by exact_mod_cast hp2
      have hq2' : (q.2 : ℤ) < d := by exact_mod_cast hq2
      have hp0 : (0 : ℤ) ≤ p.2 := Nat.cast_nonneg _
      have hq0 : (0 : ℤ) ≤ q.2 := Nat.cast_nonneg _
      rw [abs_lt]
      constructor <;> linarith
    have heqabs : |(p.2 : ℤ) - (q.2 : ℤ)| = |((q.1 : ℤ) - (p.1 : ℤ)) * (d : ℤ)| := by
      rw [hdiff]
    linarith

private lemma windowVar_le_totalVar (d H : ℕ) [NeZero d] (ρ : ℤ →₀ ℝ) (s : ℤ) :
    windowVar d H ρ s ≤ totalVar ρ := by
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let φ : ℕ × ℕ → ℤ := fun p => s + (p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ)
  have hinj : Set.InjOn φ (↑(Finset.range H ×ˢ Finset.range d)) :=
    block_index_inj d H hd s
  calc
    windowVar d H ρ s
        = ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
            edgeTerm d ρ (s + (k : ℤ) * (d : ℤ)) t := rfl
    _ = ∑ p ∈ Finset.range H ×ˢ Finset.range d,
          edgeTerm d ρ (s + (p.1 : ℤ) * (d : ℤ)) p.2 := by
          rw [← Finset.sum_product']
    _ ≤ ∑ p ∈ Finset.range H ×ˢ Finset.range d, |ρ (φ p + 1) - ρ (φ p)| := by
          apply Finset.sum_le_sum
          intro p _hp
          have hle := edgeTerm_le_abs d ρ (s + (p.1 : ℤ) * (d : ℤ)) p.2
          have hpos : φ p = s + (p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ) := rfl
          have h1 : φ p + 1 = s + (p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ) + 1 := by
            rw [hpos]
          rw [h1, hpos]
          simpa [add_assoc] using hle
    _ = ∑ n ∈ (Finset.range H ×ˢ Finset.range d).image φ, |ρ (n + 1) - ρ n| := by
          rw [Finset.sum_image hinj]
    _ ≤ ∑' n : ℤ, |ρ (n + 1) - ρ n| :=
          Summable.sum_le_tsum _ (fun _ _ => abs_nonneg _) (summable_variation ρ)
    _ = totalVar ρ := rfl

private def windowSupport (d H : ℕ) (ρ : ℤ →₀ ℝ) : Finset ℤ :=
  (Finset.range H).biUnion fun k =>
    (Finset.range d).biUnion fun t =>
      (varSupport ρ).image fun m => m - (k : ℤ) * (d : ℤ) - (t : ℤ)

private lemma windowVar_eq_zero_of_not_mem (d H : ℕ) (ρ : ℤ →₀ ℝ) (s : ℤ)
    (hs : s ∉ windowSupport d H ρ) : windowVar d H ρ s = 0 := by
  unfold windowVar blockVar
  apply Finset.sum_eq_zero
  intro k hk
  apply Finset.sum_eq_zero
  intro t ht
  by_contra hne
  apply hs
  unfold edgeTerm at hne
  split_ifs at hne with _ht1
  · have hm : s + (k : ℤ) * (d : ℤ) + (t : ℤ) ∈ varSupport ρ :=
      mem_varSupport_of_ne ρ _ hne
    refine Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨t, ht, ?_⟩
    refine Finset.mem_image.mpr ⟨s + (k : ℤ) * (d : ℤ) + (t : ℤ), hm, ?_⟩
    ring
  · exact (hne rfl).elim

private lemma summable_windowVar (d H : ℕ) (ρ : ℤ →₀ ℝ) :
    Summable (windowVar d H ρ) :=
  summable_of_ne_finset_zero (s := windowSupport d H ρ) fun s hs =>
    windowVar_eq_zero_of_not_mem d H ρ s hs

private lemma summable_windowVar_sq (d H : ℕ) (ρ : ℤ →₀ ℝ) :
    Summable (fun s => windowVar d H ρ s ^ 2) :=
  summable_of_ne_finset_zero (s := windowSupport d H ρ) fun s hs => by
    simp [windowVar_eq_zero_of_not_mem d H ρ s hs]

private lemma summable_edge (d : ℕ) (ρ : ℤ →₀ ℝ) (c : ℤ) (t : ℕ) :
    Summable (fun s : ℤ => edgeTerm d ρ (s + c) t) := by
  apply summable_of_ne_finset_zero
    (s := (varSupport ρ).image (fun m => m - c - (t : ℤ)))
  intro s hs
  by_contra hne
  unfold edgeTerm at hne
  split_ifs at hne with _ht
  · have hm : s + c + (t : ℤ) ∈ varSupport ρ := mem_varSupport_of_ne ρ _ hne
    apply hs
    refine Finset.mem_image.mpr ⟨s + c + (t : ℤ), hm, ?_⟩
    ring
  · exact (hne rfl).elim

private lemma tsum_edge_le (d : ℕ) (ρ : ℤ →₀ ℝ) (c : ℤ) (t : ℕ) :
    ∑' s : ℤ, edgeTerm d ρ (s + c) t ≤ totalVar ρ := by
  by_cases ht : t + 1 < d
  · have hfun : (fun s : ℤ => edgeTerm d ρ (s + c) t) =
        fun s : ℤ => |ρ (s + (c + (t : ℤ)) + 1) - ρ (s + (c + (t : ℤ)))| := by
      funext s
      simp only [edgeTerm, ht, ↓reduceIte]
      congr 2 <;> ring
    rw [hfun, tsum_variation_shift]
  · have hfun : (fun s : ℤ => edgeTerm d ρ (s + c) t) = fun _ : ℤ => (0 : ℝ) := by
      funext s
      simp [edgeTerm, ht]
    rw [hfun, tsum_zero]
    exact totalVar_nonneg ρ

private lemma tsum_windowVar_eq (d H : ℕ) (ρ : ℤ →₀ ℝ) :
    ∑' s : ℤ, windowVar d H ρ s =
      ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
        ∑' s : ℤ, edgeTerm d ρ (s + (k : ℤ) * (d : ℤ)) t := by
  have hfun : (fun s : ℤ => windowVar d H ρ s) =
      fun s : ℤ =>
        ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
          edgeTerm d ρ (s + (k : ℤ) * (d : ℤ)) t := rfl
  rw [hfun, Summable.tsum_finsetSum]
  · apply Finset.sum_congr rfl
    intro k _hk
    rw [Summable.tsum_finsetSum]
    intro t _ht
    exact summable_edge d ρ ((k : ℤ) * (d : ℤ)) t
  · intro k _hk
    exact summable_sum fun t _ht => summable_edge d ρ ((k : ℤ) * (d : ℤ)) t

private lemma tsum_windowVar_le (d H : ℕ) (ρ : ℤ →₀ ℝ) :
    ∑' s : ℤ, windowVar d H ρ s ≤ ((d * H : ℕ) : ℝ) * totalVar ρ := by
  rw [tsum_windowVar_eq]
  have hle :
      ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d,
          ∑' s : ℤ, edgeTerm d ρ (s + (k : ℤ) * (d : ℤ)) t ≤
        ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d, totalVar ρ := by
    apply Finset.sum_le_sum
    intro k _hk
    apply Finset.sum_le_sum
    intro t _ht
    exact tsum_edge_le d ρ _ t
  have heq :
      ∑ k ∈ Finset.range H, ∑ t ∈ Finset.range d, totalVar ρ =
        ((d * H : ℕ) : ℝ) * totalVar ρ := by
    simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    ring
  exact hle.trans_eq heq

theorem Conjectures.Goldbach.StepWindowOwnedUnitModelVariationBudget : (by
  classical
  exact
    ∀ (d H : ℕ) [NeZero d] (U : Finset (ZMod d)) (ρ : ℤ →₀ ℝ),
      U.Nonempty →
      let V := ∑' n : ℤ, |ρ (n+1)-ρ n|
      let discrepancy := fun (s : ℤ) (r : ZMod d) =>
        ((d : ℝ) *
          (∑ j ∈ Finset.range (d*H), if ((s+(j : ℤ) : ℤ) : ZMod d) = r then ρ (s+(j : ℤ)) else 0) -
          (∑ j ∈ Finset.range (d*H), ρ (s+(j : ℤ))))/(U.card : ℝ)
      (∑' s : ℤ, ∑ r ∈ U, (discrepancy s r)^2) ≤
        (d : ℝ)^2 * ((d*H : ℕ) : ℝ) * V^2 / (U.card : ℝ)) := by
  classical
  intro d H _ U ρ hU
  dsimp only
  let disc : ℤ → ZMod d → ℝ := fun s r =>
    ((d : ℝ) * classSum d H ρ s r - totalSum d H ρ s) / (U.card : ℝ)
  change (∑' s : ℤ, ∑ r ∈ U, (disc s r) ^ 2) ≤
    (d : ℝ) ^ 2 * ((d * H : ℕ) : ℝ) * totalVar ρ ^ 2 / (U.card : ℝ)
  have hcard : 0 < (U.card : ℝ) := by
    exact_mod_cast (Finset.card_pos.mpr hU)
  have habsBound : ∀ s r, |disc s r| ≤
      (d : ℝ) * windowVar d H ρ s / (U.card : ℝ) := by
    intro s r
    dsimp [disc]
    rw [abs_div, abs_of_pos hcard]
    exact div_le_div_of_nonneg_right (abs_diff_le d H ρ s r) (le_of_lt hcard)
  have hpt : ∀ s r, disc s r ^ 2 ≤
      ((d : ℝ) * windowVar d H ρ s / (U.card : ℝ)) ^ 2 := by
    intro s r
    have hA : 0 ≤ (d : ℝ) * windowVar d H ρ s / (U.card : ℝ) :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (windowVar_nonneg d H ρ s)) (le_of_lt hcard)
    rw [← sq_abs (disc s r)]
    exact pow_le_pow_left₀ (abs_nonneg _) (habsBound s r) 2
  have hsumr : ∀ s, ∑ r ∈ U, disc s r ^ 2 ≤
      (d : ℝ) ^ 2 * windowVar d H ρ s ^ 2 / (U.card : ℝ) := by
    intro s
    have hcard0 : (U.card : ℝ) ≠ 0 := ne_of_gt hcard
    calc
      ∑ r ∈ U, disc s r ^ 2
          ≤ ∑ r ∈ U, ((d : ℝ) * windowVar d H ρ s / (U.card : ℝ)) ^ 2 :=
            Finset.sum_le_sum fun r _hr => hpt s r
      _ = (U.card : ℝ) * (((d : ℝ) * windowVar d H ρ s / (U.card : ℝ)) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ = (d : ℝ) ^ 2 * windowVar d H ρ s ^ 2 / (U.card : ℝ) := by
            field_simp [hcard0]
  have hleft0 : ∀ s, s ∉ windowSupport d H ρ → ∑ r ∈ U, disc s r ^ 2 = 0 := by
    intro s hs
    have hw := windowVar_eq_zero_of_not_mem d H ρ s hs
    apply Finset.sum_eq_zero
    intro r _hr
    have hb := habsBound s r
    rw [hw, mul_zero, zero_div] at hb
    have hz : |disc s r| = 0 := le_antisymm hb (abs_nonneg _)
    have : disc s r = 0 := abs_eq_zero.mp hz
    simp [this]
  have hsumLeft : Summable (fun s => ∑ r ∈ U, disc s r ^ 2) :=
    summable_of_ne_finset_zero hleft0
  have hsumRight : Summable (fun s =>
      (d : ℝ) ^ 2 * windowVar d H ρ s ^ 2 / (U.card : ℝ)) := by
    have h := (summable_windowVar_sq d H ρ).mul_left ((d : ℝ) ^ 2)
    have h' := h.mul_right ((U.card : ℝ)⁻¹)
    refine h'.congr ?_
    intro s
    ring
  have hsqle : ∀ s, windowVar d H ρ s ^ 2 ≤ totalVar ρ * windowVar d H ρ s := by
    intro s
    have hw0 := windowVar_nonneg d H ρ s
    have hle := windowVar_le_totalVar d H ρ s
    have := mul_le_mul_of_nonneg_right hle hw0
    simpa [pow_two, mul_comm] using this
  calc
    ∑' s : ℤ, ∑ r ∈ U, disc s r ^ 2
        ≤ ∑' s : ℤ, (d : ℝ) ^ 2 * windowVar d H ρ s ^ 2 / (U.card : ℝ) :=
          Summable.tsum_le_tsum (fun s => hsumr s) hsumLeft hsumRight
    _ = ((d : ℝ) ^ 2 / (U.card : ℝ)) * ∑' s : ℤ, windowVar d H ρ s ^ 2 := by
          rw [← tsum_mul_left]
          apply tsum_congr
          intro s
          ring
    _ ≤ ((d : ℝ) ^ 2 / (U.card : ℝ)) *
          ∑' s : ℤ, totalVar ρ * windowVar d H ρ s := by
          apply mul_le_mul_of_nonneg_left
          · exact Summable.tsum_le_tsum hsqle (summable_windowVar_sq d H ρ)
              ((summable_windowVar d H ρ).mul_left (totalVar ρ))
          · exact div_nonneg (sq_nonneg _) (le_of_lt hcard)
    _ = ((d : ℝ) ^ 2 / (U.card : ℝ)) *
          (totalVar ρ * ∑' s : ℤ, windowVar d H ρ s) := by
          rw [tsum_mul_left]
    _ ≤ ((d : ℝ) ^ 2 / (U.card : ℝ)) *
          (totalVar ρ * (((d * H : ℕ) : ℝ) * totalVar ρ)) := by
          apply mul_le_mul_of_nonneg_left
          · apply mul_le_mul_of_nonneg_left (tsum_windowVar_le d H ρ) (totalVar_nonneg ρ)
          · exact div_nonneg (sq_nonneg _) (le_of_lt hcard)
    _ = (d : ℝ) ^ 2 * ((d * H : ℕ) : ℝ) * totalVar ρ ^ 2 / (U.card : ℝ) := by
          ring
    _ = (d : ℝ) ^ 2 * ((d * H : ℕ) : ℝ) *
          (∑' n : ℤ, |ρ (n + 1) - ρ n|) ^ 2 / (U.card : ℝ) := rfl
