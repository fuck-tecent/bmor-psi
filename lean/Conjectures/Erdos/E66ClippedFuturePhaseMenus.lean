import Mathlib

private theorem clippedCost (b w x : ℕ) (hb : 0 < b) :
    (2 : ℝ) ^ (w * min x b) - 1 ≤ ((2 : ℝ) ^ (w * b) - 1) * x / b := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  let t : ℝ := (min x b : ℕ) / (b : ℝ)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ hb', one_mul]
    exact_mod_cast min_le_right x b
  have hc := convexOn_exp.2 (Set.mem_univ (((w * b : ℕ) : ℝ) * Real.log 2))
    (Set.mem_univ 0) ht (sub_nonneg.mpr ht') (by ring)
  simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
  have he : t * (((w * b : ℕ) : ℝ) * Real.log 2) =
      ((w * min x b : ℕ) : ℝ) * Real.log 2 := by
    unfold t
    rw [Nat.cast_mul, Nat.cast_mul]
    field_simp
  rw [he, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hc
  have hpow : 0 ≤ (2 : ℝ) ^ (w * b) - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  calc
    _ ≤ ((2 : ℝ) ^ (w * b) - 1) * t := by linarith only [hc]
    _ ≤ ((2 : ℝ) ^ (w * b) - 1) * ((x : ℝ) / b) := by
      refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hb'.le) hpow
      exact_mod_cast min_le_left x b
    _ = _ := (mul_div_assoc ..).symm

private theorem badCard {q d : ℕ} (K : ZMod (q + 1) → Fin (d + 1) → ℕ)
    (p : Fin (d + 1) → ℝ) (b w : ℕ) (μ δ : ℝ)
    (hb : 0 < b) (hδ : 0 < δ) (hp : ∀ z, 0 < p z)
    (hK : ∀ z, (∑ u, (K u z : ℝ)) ≤ ((q : ℝ) + 1) * μ) :
    let cost (u : ZMod (q + 1)) := ∑ z, p z * ((2 : ℝ) ^ (w * min (K u z) b) - 1)
    (((Finset.univ.filter fun u => δ * (∑ z, p z) < cost u).card : ℕ) : ℝ) ≤
      ((q : ℝ) + 1) * (((2 : ℝ) ^ (w * b) - 1) * μ / b / δ) := by
  classical
  intro cost
  let B := Finset.univ.filter fun u => δ * (∑ z, p z) < cost u
  have hs : 0 < ∑ z, p z :=
    Finset.sum_pos (fun z _ => hp z) Finset.univ_nonempty
  have hpow (n : ℕ) : 0 ≤ (2 : ℝ) ^ n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  apply le_of_mul_le_mul_right _ (mul_pos hδ hs)
  calc
    _ = ∑ _u ∈ B, δ * (∑ z, p z) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ B, cost u :=
      Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2.le
    _ ≤ ∑ u, cost u := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ B)
      exact fun u _ _ => Finset.sum_nonneg fun z _ => mul_nonneg (hp z).le (hpow _)
    _ ≤ ∑ z, p z * (((2 : ℝ) ^ (w * b) - 1) * (((q : ℝ) + 1) * μ) / b) := by
      unfold cost
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hp z).le
      refine (Finset.sum_le_sum fun u _ => clippedCost b w (K u z) hb).trans ?_
      rw [← Finset.sum_div, ← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hK z) (hpow _)) (by positivity)
    _ = _ := by
      rw [← Finset.sum_mul]
      field_simp

private theorem coherentChoice {m : ℕ} {q : Fin m → ℕ}
    (menu : (i : Fin m) → ((j : Fin m) → ZMod (q j + 1)) → Finset (ZMod (q i + 1)))
    (hmenu : ∀ i t u, (∀ j, j < i → t j = u j) → menu i t = menu i u)
    (hne : ∀ i t, (menu i t).Nonempty) :
    ∃ t : (j : Fin m) → ZMod (q j + 1), ∀ i, t i ∈ menu i t := by
  classical
  have aux (k : ℕ) (hk : k ≤ m) :
      ∃ t : (j : Fin m) → ZMod (q j + 1), ∀ i : Fin m, i.val < k → t i ∈ menu i t := by
    induction k with
    | zero => exact ⟨fun _ => 0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ k ih =>
      obtain ⟨t, ht⟩ := ih (by omega)
      let a : Fin m := ⟨k, hk⟩
      obtain ⟨x, hx⟩ := hne a t
      refine ⟨Function.update t a x, ?_⟩
      intro i hi
      have hia : i ≤ a := Nat.le_of_lt_succ hi
      rw [hmenu i _ t (fun j hj => Function.update_of_ne (lt_of_lt_of_le hj hia).ne _ _)]
      rcases hia.eq_or_lt with h | h
      · subst i
        rw [Function.update_self]
        exact hx
      · rw [Function.update_of_ne h.ne]
        exact ht i h
  obtain ⟨t, ht⟩ := aux m le_rfl
  exact ⟨t, fun i => ht i i.isLt⟩

private theorem phaseGrowth {m d : ℕ} (s : Fin m → Fin (d + 1) → ℕ)
    (δ : Fin m → ℝ) (hδ : ∀ i, 0 < δ i)
    (h : ∀ i : Fin m,
      let p := fun z => (2 : ℝ) ^ (∑ k ∈ Finset.Iio i, s k z)
      (∑ z, p z * ((2 : ℝ) ^ s i z - 1)) ≤ δ i * ∑ z, p z)
    (z : Fin (d + 1)) :
    (2 : ℝ) ^ (∑ i, s i z) ≤ ((d : ℝ) + 1) * ∏ i, (1 + δ i) := by
  classical
  let S (k : ℕ) := Finset.univ.filter (fun i : Fin m => i.val < k)
  have aux (k : ℕ) (hk : k ≤ m) :
      (∑ u, (2 : ℝ) ^ (∑ i ∈ S k, s i u)) ≤ ((d : ℝ) + 1) * ∏ i ∈ S k, (1 + δ i) := by
    induction k with
    | zero => simp [S]
    | succ k ih =>
      let i : Fin m := ⟨k, hk⟩
      have he : S k = Finset.Iio i := by
        ext j
        simp [S, i, Fin.lt_def]
      have he' : S (k + 1) = insert i (S k) := by
        ext j
        simp [S, i, Fin.ext_iff]
        omega
      have hni : i ∉ S k := by simp [S, i]
      specialize ih (by omega)
      have hh := h i
      dsimp only at hh
      rw [← he, show (∑ u, (2 : ℝ) ^ (∑ j ∈ S k, s j u) * ((2 : ℝ) ^ s i u - 1)) =
          (∑ u, (2 : ℝ) ^ (∑ j ∈ S k, s j u) * (2 : ℝ) ^ s i u) -
          (∑ u, (2 : ℝ) ^ (∑ j ∈ S k, s j u)) by
            simp only [mul_sub, mul_one, Finset.sum_sub_distrib]] at hh
      rw [he', Finset.prod_insert hni]
      simp only [Finset.sum_insert hni, pow_add]
      have hm := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 + δ i by linarith [hδ i])
      simp_rw [mul_comm ((2 : ℝ) ^ s i _)]
      linarith only [hh, hm]
  have hu : S m = Finset.univ := Finset.filter_true_of_mem fun i _ => i.isLt
  have hfinal := aux m le_rfl
  rw [hu] at hfinal
  exact (Finset.single_le_sum (f := fun u => (2 : ℝ) ^ (∑ i, s i u))
    (fun _ _ => by positivity) (Finset.mem_univ z)).trans hfinal

theorem Conjectures.Erdos.E66ClippedFuturePhaseMenus : (by
  classical
  exact ∀ (m r : ℕ) (q : Fin m → ℕ) (R : Fin r → ℕ)
    (K : (i : Fin m) → ZMod (q i + 1) → (j : Fin r) → Fin (R j + 1) → ℕ)
    (b w : Fin m → Fin r → ℕ) (μ δ : Fin m → Fin r → ℝ),
    let Phase := (i : Fin m) → ZMod (q i + 1)
    let score := fun (i : Fin m) (t : ZMod (q i + 1)) (j : Fin r) (z : Fin (R j + 1)) =>
      w i j * min (K i t j z) (b i j)
    let loss := fun i =>
      ∑ j : Fin r, ((2 : ℝ) ^ (w i j * b i j) - 1) * μ i j / (b i j : ℝ) / δ i j
    (∀ i j, 0 < b i j ∧ 0 ≤ μ i j ∧ 0 < δ i j) →
    (∀ i j z, (∑ u : ZMod (q i + 1), (K i u j z : ℝ)) ≤ ((q i : ℝ) + 1) * μ i j) →
    (∀ i, loss i < 1) →
    ∃ menu : (i : Fin m) → Phase → Finset (ZMod (q i + 1)),
      (∀ i (t u : Phase), (∀ j, j < i → t j = u j) → menu i t = menu i u) ∧
      (∀ i t, ((menu i t).card : ℝ) ≥ ((q i : ℝ) + 1) * (1 - loss i)) ∧
      (∃ t : Phase, ∀ i, t i ∈ menu i t) ∧
      (∀ t : Phase, (∀ i, t i ∈ menu i t) → ∀ j (z : Fin (R j + 1)),
        (2 : ℝ) ^ (∑ i : Fin m, score i (t i) j z) ≤
          ((R j : ℝ) + 1) * ∏ i : Fin m, (1 + δ i j))) := by
  classical
  intro m r q R K b w μ δ Phase score loss hdata hK hsmall
  let p (i : Fin m) (t : Phase) (j : Fin r) (z : Fin (R j + 1)) :=
    (2 : ℝ) ^ (∑ k ∈ Finset.Iio i, score k (t k) j z)
  let bad (i : Fin m) (t : Phase) (j : Fin r) :=
    Finset.univ.filter fun u : ZMod (q i + 1) =>
      δ i j * (∑ z, p i t j z) < ∑ z, p i t j z * ((2 : ℝ) ^ score i u j z - 1)
  let menu (i : Fin m) (t : Phase) := Finset.univ \ Finset.univ.biUnion (bad i t)
  have hmenu (i : Fin m) (t u : Phase) (htu : ∀ j, j < i → t j = u j) :
      menu i t = menu i u := by
    have hp : p i t = p i u := by
      funext j z
      unfold p
      congr 1
      exact Finset.sum_congr rfl fun k hk => by rw [htu k (Finset.mem_Iio.mp hk)]
    unfold menu bad
    rw [hp]
  have hcard (i : Fin m) (t : Phase) :
      ((menu i t).card : ℝ) ≥ ((q i : ℝ) + 1) * (1 - loss i) := by
    have hsum : ((Finset.univ.biUnion (bad i t)).card : ℝ) ≤ ((q i : ℝ) + 1) * loss i := by
      calc
        _ ≤ ((∑ j, (bad i t j).card : ℕ) : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ _ := by
          unfold loss
          rw [Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          exact badCard (fun v z => K i v j z) (p i t j) (b i j) (w i j) (μ i j) (δ i j)
            (hdata i j).1 (hdata i j).2.2 (fun z => by unfold p; positivity) (hK i j)
    have hall : ((menu i t).card : ℝ) + ((Finset.univ.biUnion (bad i t)).card : ℝ) =
        (q i : ℝ) + 1 := by
      unfold menu
      rw [← Nat.cast_add, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),
        Finset.card_univ, ZMod.card, Nat.cast_add, Nat.cast_one]
    linarith only [hall, hsum]
  refine ⟨menu, hmenu, hcard, coherentChoice menu hmenu ?_, ?_⟩
  · intro i t
    apply Finset.card_pos.mp
    have hpos : (0 : ℝ) < (menu i t).card :=
      lt_of_lt_of_le (mul_pos (by positivity) (sub_pos.mpr (hsmall i))) (hcard i t)
    exact_mod_cast hpos
  · intro t ht j z
    refine phaseGrowth (fun i z => score i (t i) j z) (fun i => δ i j)
      (fun i => (hdata i j).2.2) ?_ z
    intro i
    have hn : t i ∉ bad i t j := by
      intro hm
      exact (Finset.mem_sdiff.mp (ht i)).2 (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hm⟩)
    exact le_of_not_gt fun h => hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
