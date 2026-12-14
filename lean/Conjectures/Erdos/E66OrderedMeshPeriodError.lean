import Mathlib

private theorem residueBound {q : ℕ} (S : Finset ℤ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ S)
    (A : Finset (ZMod (q + 1))) :
    let Q : ℤ := (q : ℤ) + 1
    |Q * ((S.filter (fun x : ℤ => (x : ZMod (q + 1)) ∈ A)).card : ℤ) -
      (S.card : ℤ) * (A.card : ℤ)| ≤ (A.card : ℤ) * Q := by
  classical
  intro Q
  let F (u : ZMod (q + 1)) := S.filter fun x : ℤ => (x : ZMod (q + 1)) = u
  have hcmp (u v : ZMod (q + 1)) : (F u).card ≤ (F v).card + 1 := by
    by_cases h : (F u).Nonempty
    · let y := (F u).max' h
      have hy : y ∈ F u := Finset.max'_mem _ _
      let d : ℤ := (v - u).val
      have hd : d < (q : ℤ) + 1 := by unfold d; exact_mod_cast (v - u).val_lt
      rw [← Finset.card_erase_add_one hy]
      refine Nat.add_le_add_right (Finset.card_le_card_of_injOn (fun x => x + d) ?_ ?_) _
      · intro x hx
        obtain ⟨hne, hxu⟩ := Finset.mem_erase.mp hx
        have hlt : x < y := lt_of_le_of_ne (Finset.le_max' _ _ hxu) hne
        obtain ⟨hxS, hx'⟩ := Finset.mem_filter.mp hxu
        obtain ⟨hyS, hy'⟩ := Finset.mem_filter.mp hy
        have hdiv : ((q + 1 : ℕ) : ℤ) ∣ y - x := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hy', hx', sub_self]
        have hdist := Int.le_of_dvd (sub_pos.mpr hlt) hdiv
        refine Finset.mem_filter.mpr ⟨hS _ hxS _ hyS (x + d) (by unfold d; omega) (by omega), ?_⟩
        unfold d
        rw [Int.cast_add, hx', Int.cast_natCast, ZMod.natCast_zmod_val]
        abel
      · intro x _ z _ hxz
        exact add_right_cancel hxz
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp
  have hf (u : ZMod (q + 1)) : |Q * ((F u).card : ℤ) - S.card| ≤ Q := by
    have hg : (∑ v : ZMod (q + 1), ((F v).card : ℤ)) = S.card := by
      unfold F
      rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter S _ (fun x : ℤ => (x : ZMod (q + 1)))]
      simp
    calc
      _ = |∑ v : ZMod (q + 1), (((F u).card : ℤ) - (F v).card)| := by
        rw [Finset.sum_sub_distrib, hg, Finset.sum_const]
        simp [ZMod.card, Q]
      _ ≤ ∑ _v : ZMod (q + 1), (1 : ℤ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro v _
        have := hcmp u v
        have := hcmp v u
        rw [abs_sub_le_iff]
        omega
      _ = Q := by simp [ZMod.card, Q]
  calc
    _ = |∑ u ∈ A, (Q * ((F u).card : ℤ) - S.card)| := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, Finset.sum_const]
      unfold F
      rw [Finset.sum_card_fiberwise_eq_card_filter S A (fun x : ℤ => (x : ZMod (q + 1)))]
      simp [mul_comm]
    _ ≤ ∑ _u ∈ A, Q := (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun u _ => hf u)
    _ = _ := by simp

private theorem meshBlock {q : ℕ} (S : Finset ℤ)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ S)
    (A : Finset (ZMod (q + 1))) (M R E : ℤ)
    (hR : (A.card : ℤ) ≤ R)
    (hE : |((q : ℤ) + 1) * A.card - M| ≤ E) :
    let Q : ℤ := (q : ℤ) + 1
    |∑ x ∈ S, ((if (x : ZMod (q + 1)) ∈ A then Q ^ 2 else 0) - M)| ≤
      R * Q ^ 2 + S.card * E := by
  classical
  intro Q
  let H := S.filter fun x : ℤ => (x : ZMod (q + 1)) ∈ A
  have hQ : 0 ≤ Q := by unfold Q; omega
  rw [Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
    nsmul_eq_mul, nsmul_eq_mul]
  calc
    _ = |Q * (Q * H.card - (S.card : ℤ) * A.card) +
        (S.card : ℤ) * (Q * A.card - M)| := by
          unfold H
          congr 1
          ring
    _ ≤ |Q * (Q * H.card - (S.card : ℤ) * A.card)| +
        |(S.card : ℤ) * (Q * A.card - M)| := abs_add_le _ _
    _ ≤ Q * ((A.card : ℤ) * Q) + (S.card : ℤ) * E := by
      rw [abs_mul, abs_mul, abs_of_nonneg hQ, abs_of_nonneg (Int.natCast_nonneg S.card)]
      exact add_le_add (mul_le_mul_of_nonneg_left (residueBound S hS A) hQ)
        (mul_le_mul_of_nonneg_left hE (by positivity))
    _ ≤ _ := by
      rw [show Q * (A.card * Q) = (A.card : ℤ) * Q ^ 2 by ring]
      exact add_le_add_left (mul_le_mul_of_nonneg_right hR (sq_nonneg Q)) _


theorem Conjectures.Erdos.E66OrderedMeshPeriodError : (by
  classical
  exact ∀ (q m l : ℕ) (a b n R E : ℤ)
    (i : ℤ → Fin (m + 1)) (j : ℤ → Fin (l + 1))
    (C : Fin (m + 1) → Finset (ZMod (q + 1)))
    (D : Fin (l + 1) → Finset (ZMod (q + 1))),
    let Q : ℤ := (q : ℤ) + 1
    let mass := fun s t => ((C s).card : ℤ) * ((D t).card : ℤ)
    let cyc := fun s t (z : ZMod (q + 1)) =>
      (((C s).filter (fun x => z - x ∈ D t)).card : ℤ)
    let hit := fun (x : ℤ) =>
      if (x : ZMod (q + 1)) ∈ C (i x) ∧ ((n - x : ℤ) : ZMod (q + 1)) ∈ D (j x)
      then Q ^ 2 else 0
    Monotone i → Antitone j → 0 ≤ R → 0 ≤ E →
    (∀ s t z, cyc s t z ≤ R ∧ |Q * cyc s t z - mass s t| ≤ E) →
    ((Finset.Ico a b).image (fun x => (i x, j x))).card ≤ m + l + 1 ∧
    |∑ x ∈ Finset.Ico a b, (hit x - mass (i x) (j x))| ≤
      ((m : ℤ) + (l : ℤ) + 1) * R * Q ^ 2 + ((Finset.Ico a b).card : ℤ) * E) := by
  classical
  intro q m l a b n R E i j C D Q mass cyc hit hi hj hR _ hcyc
  let S := Finset.Ico a b
  let f (x : ℤ) := (i x, j x)
  let U := S.image f
  let rank (p : Fin (m + 1) × Fin (l + 1)) := p.1.val + (l - p.2.val)
  have hrank {x y : ℤ} (hxy : x ≤ y) (he : rank (f x) = rank (f y)) : f x = f y := by
    have h1 : (i x).val ≤ (i y).val := hi hxy
    have h2 : (j y).val ≤ (j x).val := hj hxy
    change (i x).val + (l - (j x).val) = (i y).val + (l - (j y).val) at he
    exact Prod.ext (Fin.ext (by change (i x).val = (i y).val; omega))
      (Fin.ext (by change (j x).val = (j y).val; omega))
  have hcard : U.card ≤ m + l + 1 := by
    rw [← Finset.card_range (m + l + 1)]
    refine Finset.card_le_card_of_injOn rank ?_ ?_
    · intro p _
      exact Finset.mem_range.mpr (by unfold rank; omega)
    · intro p hp t ht h
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
      rcases le_total x y with hxy | hyx
      · exact hrank hxy h
      · exact (hrank hyx h.symm).symm
  refine ⟨hcard, ?_⟩
  let block (p : Fin (m + 1) × Fin (l + 1)) := S.filter fun x => f x = p
  let err (x : ℤ) := hit x - mass (i x) (j x)
  have hblock (p : Fin (m + 1) × Fin (l + 1)) :
      |∑ x ∈ block p, err x| ≤ R * Q ^ 2 + ((block p).card : ℤ) * E := by
    have hc : ∀ x ∈ block p, ∀ y ∈ block p, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ block p := by
      intro x hx y hy z hxz hzy
      obtain ⟨hxS, hxp⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyS, hyp⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
        ⟨(Finset.mem_Ico.mp hxS).1.trans hxz, hzy.trans_lt (Finset.mem_Ico.mp hyS).2⟩, ?_⟩
      subst p
      have h1 : i y = i x := congrArg Prod.fst hyp
      have h2 : j y = j x := congrArg Prod.snd hyp
      exact Prod.ext (le_antisymm ((hi hzy).trans_eq h1) (hi hxz))
        (le_antisymm (hj hxz) (h2.symm.trans_le (hj hzy)))
    let A := (C p.1).filter (fun u => (n : ZMod (q + 1)) - u ∈ D p.2)
    obtain ⟨h1, h2⟩ := hcyc p.1 p.2 n
    refine le_trans (le_of_eq ?_) (meshBlock (block p) hc A (mass p.1 p.2) R E h1 h2)
    congr 1
    refine Finset.sum_congr rfl ?_
    intro x hx
    have hfx := (Finset.mem_filter.mp hx).2
    have hix : i x = p.1 := congrArg Prod.fst hfx
    have hjx : j x = p.2 := congrArg Prod.snd hfx
    simp [A, err, hit, hix, hjx, Int.cast_sub, Q]
  have hm : ∀ x ∈ S, f x ∈ U := fun x hx => Finset.mem_image_of_mem _ hx
  have hsum : ∑ p ∈ U, ((block p).card : ℤ) = S.card := by
    unfold block
    rw [← Nat.cast_sum, Finset.sum_card_fiberwise_eq_card_filter S U f,
        Finset.filter_true_of_mem hm]
  change |∑ x ∈ S, err x| ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to hm err]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun p _ => hblock p).trans ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, hsum]
  have hcard' : (U.card : ℤ) ≤ (m : ℤ) + l + 1 := by exact_mod_cast hcard
  rw [mul_assoc ((m : ℤ) + l + 1)]
  exact add_le_add_left (mul_le_mul_of_nonneg_right hcard' (by positivity)) _
