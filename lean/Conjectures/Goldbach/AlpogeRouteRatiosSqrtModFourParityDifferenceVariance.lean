import Conjectures.Goldbach.AlpogeRouteRatiosSqrtEvenResidueVarianceProjection

open Finset

private theorem sym_sq (z w c : ℂ) :
    ‖(z+w)/2-c‖^2 ≤ (‖z-c‖^2+‖w-c‖^2)/2 := by
  rw [show (z+w)/2-c = ((z-c)+(w-c))/2 by ring,norm_div]
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (z-c) (w-c)) 2
  norm_num
  nlinarith [sq_nonneg (‖z-c‖-‖w-c‖)]

theorem Conjectures.Goldbach.AlpogeRouteRatiosSqrtModFourParityDifferenceVariance : (by
  classical
  exact
    ∀ (q : ℕ) [NeZero q], 8 ∣ q → ∀ ε : DirichletCharacter ℂ q,
      (∀ n : ℕ, q.Coprime n → ε (n : ZMod q) = if Nat.mod n 4 = 3 then -1 else 1) →
      ∀ a : ℕ → ℂ, Summable (fun n => ‖a n‖) →
        let S := fun χ : DirichletCharacter ℂ q => ∑' n : ℕ, a n*χ (n : ZMod q)
        let A := fun r : (ZMod q)ˣ =>
          ∑' n : ℕ, if (n : ZMod q) = (r : ZMod q) ∧ Nat.mod n 4 = 3 then a n else 0
        let mean := (∑ r : (ZMod q)ˣ, A r)/(q.totient : ℂ)
        let evens := Finset.univ.filter (fun χ : DirichletCharacter ℂ q =>
          χ.IsPrimitive ∧ χ (-1 : ZMod q) = 1)
        (∀ χ : DirichletCharacter ℂ q,
          S χ-S (χ * ε) = 2*∑ r : (ZMod q)ˣ, A r*χ (r : ZMod q)) ∧
        (∑ χ ∈ evens, ‖S χ-S (χ * ε)‖^2) ≤
          4*(q.totient : ℝ)*(∑ r : (ZMod q)ˣ, ‖A r-mean‖^2)) := by
  classical
  intro q _ hq ε he a ha S A mean evens
  let part (r : (ZMod q)ˣ) (n : ℕ) :=
    if (n : ZMod q) = (r : ZMod q) ∧ Nat.mod n 4=3 then a n else 0
  have hs (χ : DirichletCharacter ℂ q) : Summable (fun n : ℕ => a n*χ (n:ZMod q)) := by
    apply ha.of_norm_bounded
    intro n
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
  have hp (r : (ZMod q)ˣ) : Summable (part r) := by
    apply ha.of_norm_bounded
    intro n
    unfold part
    split <;> simp
  have diff (χ : DirichletCharacter ℂ q) : S χ-S (χ*ε) =
      2*∑ r : (ZMod q)ˣ, A r*χ (r:ZMod q) := by
    have mass (n : ℕ) :
        a n*χ (n:ZMod q)-a n*(χ*ε) (n:ZMod q) =
          2*∑ r : (ZMod q)ˣ, part r n*χ (r:ZMod q) := by
      rw [MulChar.mul_apply]
      by_cases hu : IsUnit (n:ZMod q)
      · have hh := he n ((ZMod.isUnit_iff_coprime n q).mp hu).symm
        obtain ⟨v,hv⟩ := hu
        rw [hh,← hv]
        by_cases hn : Nat.mod n 4=3
        · simp only [hn,ite_true]
          have hsum : (∑ r : (ZMod q)ˣ, part r n*χ (r:ZMod q)) = a n*χ (v:ZMod q) := by
            simp [part,← hv,hn,Units.val_inj,ite_mul]
          rw [hsum];ring
        · simp [hn,part]
      · have hne (r : (ZMod q)ˣ) : (n:ZMod q) ≠ (r:ZMod q) := fun h => hu (h ▸ r.isUnit)
        simp [χ.map_nonunit hu,part,hne]
    change (∑' n : ℕ, a n*χ (n:ZMod q)) - (∑' n : ℕ, a n*(χ*ε) (n:ZMod q)) = _
    rw [← (hs χ).tsum_sub (hs (χ*ε))]
    simp_rw [mass]
    rw [tsum_mul_left,Summable.tsum_finsetSum (fun r _ => (hp r).mul_right (χ (r:ZMod q)))]
    simp_rw [tsum_mul_right]
    rfl
  refine ⟨diff,?_⟩
  have hq8 : 8≤q := Nat.le_of_dvd (NeZero.pos q) hq
  let E := Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ ≠ 1 ∧ χ (-1:ZMod q)=1)
  have hsub : evens ⊆ E := by
    intro χ hc
    obtain ⟨hpχ,hχ⟩ := (Finset.mem_filter.mp hc).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,hχ⟩
    intro e
    rw [e,DirichletCharacter.isPrimitive_def,DirichletCharacter.conductor_one] at hpχ
    omega
  let F := fun χ : DirichletCharacter ℂ q => ∑ r : (ZMod q)ˣ, A r*χ (r:ZMod q)
  let sym := fun r : (ZMod q)ˣ => (A r+A ((-1:(ZMod q)ˣ)*r))/2
  have proj : (∑ χ ∈ E, ‖F χ‖^2) = (q.totient:ℝ)*∑ r : (ZMod q)ˣ, ‖sym r-mean‖^2 :=
    Conjectures.Goldbach.AlpogeRouteRatiosSqrtEvenResidueVarianceProjection q (by omega) A
  have flip := Equiv.sum_comp (Equiv.mulLeft (-1:(ZMod q)ˣ)) (fun r => ‖A r-mean‖^2)
  change (∑ r : (ZMod q)ˣ, ‖A ((-1:(ZMod q)ˣ)*r)-mean‖^2) = _ at flip
  have contract : (∑ r : (ZMod q)ˣ, ‖sym r-mean‖^2) ≤ ∑ r : (ZMod q)ˣ, ‖A r-mean‖^2 := calc
    _ ≤ ∑ r : (ZMod q)ˣ, (‖A r-mean‖^2+‖A ((-1:(ZMod q)ˣ)*r)-mean‖^2)/2 :=
      Finset.sum_le_sum (fun r _ => sym_sq ..)
    _ = _ := by rw [← Finset.sum_div,Finset.sum_add_distrib,flip]; ring
  have mult (χ : DirichletCharacter ℂ q) : ‖S χ-S (χ*ε)‖^2 = 4*‖F χ‖^2 := by
    rw [diff,norm_mul,mul_pow]
    norm_num [F]
  simp_rw [mult]
  rw [← Finset.mul_sum,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun χ _ _ => sq_nonneg ‖F χ‖)).trans
    (proj.le.trans (mul_le_mul_of_nonneg_left contract (by positivity)))
