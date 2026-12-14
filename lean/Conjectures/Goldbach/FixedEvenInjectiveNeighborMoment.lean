import Mathlib

set_option maxHeartbeats 800000 in
theorem Conjectures.Goldbach.FixedEvenInjectiveNeighborMoment : (by
  classical
  exact ∀ (h m r : ℕ) (p : ℝ) (E : Fin h → Fin m → Prop),
    2 ≤ r → r ≤ h → 0 < m → 0 < p → p ≤ 1 →
    let I := Finset.univ.filter (fun k : Fin r → Fin h => Function.Injective k)
    let T := (∑ i, (((Finset.univ.filter (fun j => E i j)).card : ℝ))) /
      ((h : ℝ) * m * p)
    let A := fun k : Fin r → Fin h =>
      ((Finset.univ.filter (fun j => ∀ i, E (k i) j)).card : ℝ) / ((m : ℝ) * p ^ r)
    I.Nonempty ∧
      T ^ r - (Nat.choose r 2 : ℝ) / ((h : ℝ) * p ^ r) ≤
        (∑ k ∈ I, A k) / (I.card : ℝ)) := by
  classical
  intro h m r p E hr hrh hm hp _ I T A
  have hh : 0 < h := by omega
  have hi : I.Nonempty := by
    refine ⟨Fin.castLE hrh, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    intro a b hab
    exact Fin.ext (congrArg (@Fin.val h) hab)
  refine ⟨hi, ?_⟩
  have aux (d : ℕ) (hd : d ≤ h) (k : ℕ) :
      h * d^k ≤ h * d.descFactorial k + k.choose 2 * h^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.choose_succ_succ k 1, Nat.choose_one_right,
        pow_succ, pow_succ]
      have hf : d.descFactorial k ≤ h^k :=
        (Nat.descFactorial_le_pow d k).trans (Nat.pow_le_pow_left hd k)
      calc
        _ = (h * d^k) * d := by ring
        _ ≤ (h * d.descFactorial k + k.choose 2 * h^k) * d := Nat.mul_le_mul_right _ ih
        _ = h * (d * d.descFactorial k) + k.choose 2 * h^k * d := by ring
        _ ≤ h * (((d - k) + k) * d.descFactorial k) + k.choose 2 * h^k * h := by
          gcongr <;> omega
        _ = h * ((d-k) * d.descFactorial k) + k * d.descFactorial k * h +
            k.choose 2 * h^k * h := by ring
        _ ≤ h * ((d-k) * d.descFactorial k) + k * h^k * h +
            k.choose 2 * h^k * h := by gcongr
        _ = _ := by ring
  let S := fun j => Finset.univ.filter (fun i => E i j)
  let d := fun j => ((S j).card : ℝ)
  let N := fun k : Fin r → Fin h =>
    ((Finset.univ.filter (fun j => ∀ i, E (k i) j)).card : ℝ)
  let J := fun j => I.filter (fun k => ∀ i, E (k i) j)
  have col (j : Fin m) : (h : ℝ) * d j ^ r ≤
      h * ((J j).card : ℝ) + (r.choose 2 : ℝ) * (h : ℝ)^r := by
    have hc : (S j).card.descFactorial r ≤ (J j).card := by
      let f : (Fin r ↪ ↥(S j)) → ↥(J j) := fun k =>
        ⟨fun i => (k i).val, Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun _ _ e => k.injective (Subtype.ext e)⟩,
           fun i => (Finset.mem_filter.mp (k i).property).2⟩⟩
      have hinj : Function.Injective f := by
        intro a b e
        apply Function.Embedding.ext
        intro i
        apply Subtype.ext
        exact congrFun (congrArg Subtype.val e) i
      simpa only [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin] using
        Fintype.card_le_of_injective f hinj
    have hl : (S j).card ≤ h := by simpa using Finset.card_le_univ (S j)
    unfold d
    exact_mod_cast (aux _ hl r).trans (Nat.add_le_add_right (Nat.mul_le_mul_left h hc) _)
  have edge : (∑ i, ((Finset.univ.filter (fun j => E i j)).card : ℝ)) = ∑ j, d j := by
    unfold d S
    simp only [← Finset.sum_boole]
    rw [Finset.sum_comm]
  have count : (∑ j, ((J j).card : ℝ)) = ∑ k ∈ I, N k := by
    unfold J N
    simp only [← Finset.sum_boole]
    rw [Finset.sum_comm]
  have hcol := Finset.sum_le_sum (s := Finset.univ) (fun j _ => col j)
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, count,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hcol
  have mp : (0 : ℝ) < m := by exact_mod_cast hm
  have jensen : ((∑ j, d j) / m) ^ r ≤ (∑ j, d j ^ r) / m := by
    have hj := (convexOn_pow (𝕜 := ℝ) r).map_sum_le (t := Finset.univ)
      (w := fun _ : Fin m => (m : ℝ)⁻¹) (p := d) (fun _ _ => by positivity)
      (by simp [mp.ne']) (fun j _ => by change 0 ≤ d j; unfold d; positivity)
    simpa only [smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul] using hj
  have hi' : (0 : ℝ) < I.card := by exact_mod_cast hi.card_pos
  have hu : (I.card : ℝ) ≤ (h : ℝ)^r := by
    exact_mod_cast (show I.card ≤ h^r by simpa [Fintype.card_fun] using Finset.card_le_univ I)
  have ht : T = ((∑ j, d j) / m) / ((h : ℝ) * p) := by
    unfold T
    rw [edge]
    field_simp
  have hA : (∑ k ∈ I, A k) = (∑ k ∈ I, N k) / ((m : ℝ) * p^r) := by
    rw [Finset.sum_div]
  rw [ht, div_pow, mul_pow, hA]
  have hn : 0 ≤ (∑ k ∈ I, N k) / ((m : ℝ) * p^r) := by
    apply div_nonneg _ (by positivity)
    exact Finset.sum_nonneg fun k _ => Nat.cast_nonneg _
  refine le_trans ?_ (div_le_div_of_nonneg_left hn hi' hu)
  refine le_trans (sub_le_sub (div_le_div_of_nonneg_right jensen (by positivity)) le_rfl) ?_
  field_simp
  linarith only [hcol]
