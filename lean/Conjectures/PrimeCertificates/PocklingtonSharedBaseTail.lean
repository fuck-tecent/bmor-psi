import Mathlib

open Finset

private lemma pc_roots {p : ℕ} (hp : p.Prime) {d : ℕ} (hd : 0 < d) :
    (univ.filter (fun a : Fin (p-1) => a.val.succ ^ d % p = 1)).card ≤ d := by
  let : Fact p.Prime := ⟨hp⟩
  let R := Polynomial.nthRoots d (1 : ZMod p)
  refine le_trans ?_ (le_trans (Multiset.toFinset_card_le R) (Polynomial.card_nthRoots d _))
  apply card_le_card_of_injOn (fun a => (a.val.succ : ZMod p))
  · intro a ha
    change _ ∈ R.toFinset
    rw [Multiset.mem_toFinset, Polynomial.mem_nthRoots hd, ← Nat.cast_pow,
      ← ZMod.natCast_mod, (mem_filter.mp ha).2, Nat.cast_one]
  · intro a _ b _ hab
    have e := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (show a.val.succ < p by omega),
        ZMod.val_natCast_of_lt (show b.val.succ < p by omega)] at e
    exact Fin.ext (Nat.succ.inj e)

-- The union bound needs independence between draws only.
private lemma pc_union {p F : ℕ} (hp : p.Prime) (hF : F ∣ p-1) (t : ℕ) :
    let B := (univ : Finset (Fin t → Fin (p-1))).filter fun a =>
      ∃ q ∈ F.primeFactors, ∀ i, (a i |>.val.succ)^((p-1)/q) % p = 1
    (B.card : ℝ) / ((p-1 : ℕ) : ℝ)^t ≤ ∑ q ∈ F.primeFactors, (1/(q : ℝ))^t := by
  intro B
  let R := fun q : ℕ => univ.filter (fun a : Fin (p-1) =>
    a.val.succ ^ ((p-1)/q) % p = 1)
  let S := fun q : ℕ => Fintype.piFinset (fun _ : Fin t => R q)
  have hsub : B ⊆ F.primeFactors.biUnion S := by
    intro a ha
    obtain ⟨q,hq,h⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨q,hq,Fintype.mem_piFinset.mpr (fun i =>
      mem_filter.mpr ⟨mem_univ _,h i⟩)⟩
  have h := (card_le_card hsub).trans card_biUnion_le
  have pp : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
  refine le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)) ?_
  rw [Nat.cast_sum, sum_div]
  refine sum_le_sum fun q hq => ?_
  have hqp := Nat.prime_of_mem_primeFactors hq
  have hqd := dvd_trans (Nat.dvd_of_mem_primeFactors hq) hF
  have hq0 := hqp.pos
  have hr : (R q).card ≤ (p-1)/q :=
    pc_roots hp (Nat.div_pos (Nat.le_of_dvd pp hqd) hq0)
  have hmul : (R q).card * q ≤ p-1 := (Nat.le_div_iff_mul_le hq0).mp hr
  simp only [S,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,
    ← div_pow]
  apply pow_le_pow_left₀ (by positivity) _ t
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact_mod_cast hmul

-- Sum in time first, then telescope over all possible integers q from two onwards.
private lemma pc_geom (x : ℝ) (hx : 1 < x) (T : ℕ) :
    ∑ t ∈ range T, (1/x)^(2+t) ≤ 1/(x-1) - 1/x := by
  have hx' : 0 < x := by linarith
  have hh : 0 < x-1 := by linarith
  let f := fun t : ℕ => (1/x)^t / (x * (x-1))
  have e (t : ℕ) : (1/x)^(2+t) = f t - f (t+1) := by
    dsimp [f]
    rw [pow_add, pow_succ _ t]
    generalize (1/x)^t = a
    field_simp
  simp_rw [e]
  rw [sum_range_sub']
  have h : 0 ≤ f T := by unfold f; positivity
  apply (sub_le_self _ h).trans
  dsimp [f]
  rw [pow_zero]
  apply le_of_eq
  field_simp
  ring

private lemma pc_tail (F T : ℕ) :
    ∑ t ∈ range T, ∑ q ∈ F.primeFactors, (1/(q : ℝ))^(2+t) ≤ 1 := by
  let f := fun q : ℕ => 1 / ((q : ℝ) - 1)
  rw [sum_comm]
  have he (q : ℕ) : f (q+1) = 1/(q : ℝ) := by simp [f]
  have hs : F.primeFactors ⊆ Ico 2 (F+2) := by
    intro q hq
    exact mem_Ico.mpr ⟨(Nat.prime_of_mem_primeFactors hq).two_le,
      (Nat.le_of_mem_primeFactors hq).trans_lt (by omega)⟩
  calc
    _ ≤ ∑ q ∈ F.primeFactors, (f q - f (q+1)) := by
      refine sum_le_sum fun q hq => ?_
      rw [he]
      exact pc_geom q (by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_lt) T
    _ ≤ ∑ q ∈ Ico 2 (F+2), (f q - f (q+1)) := by
      refine sum_le_sum_of_subset_of_nonneg hs fun q hq _ => ?_
      rw [he]
      have h : (2 : ℝ) ≤ q := by exact_mod_cast (mem_Ico.mp hq).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith : (0:ℝ) < q - 1)
        (by linarith))
    _ = f 2 - f (F+2) := by
      rw [sum_sub_distrib, ← neg_sub, ← sum_sub_distrib, sum_Ico_sub f (by omega), neg_sub]
    _ ≤ 1 := by
      have h : 0 ≤ f (F+2) := by
        simp only [f,Nat.cast_add,Nat.cast_ofNat]
        apply one_div_nonneg.mpr
        linarith [Nat.cast_nonneg (α := ℝ) F]
      exact (sub_le_self _ h).trans (by norm_num [f])

theorem Conjectures.PrimeCertificates.PocklingtonSharedBaseTail : (by
  classical
  exact
    ∀ p F : ℕ, Nat.Prime p → Odd p → F ∣ (p-1) → p < F^2 →
      let fail := fun t : ℕ =>
        let B := (Finset.univ : Finset (Fin t → Fin (p-1))).filter fun a =>
          ∃ q ∈ F.primeFactors, ∀ i, (a i |>.val.succ)^((p-1)/q) % p = 1
        (B.card : ℝ) / ((p-1 : ℕ) : ℝ)^t
      (∀ t, fail t ≤ ∑ q ∈ F.primeFactors, (1/(q : ℝ))^t) ∧
        ∀ T : ℕ, (∑ t ∈ Finset.range T, fail t) ≤ 3) := by
  intro p F hp _ hF _ fail
  have hle : ∀ t, fail t ≤ ∑ q ∈ F.primeFactors, (1/(q : ℝ))^t :=
    pc_union hp hF
  refine ⟨hle, fun T => ?_⟩
  have hn (t : ℕ) : 0 ≤ fail t := by unfold fail; dsimp only; positivity
  have h1 (t : ℕ) : fail t ≤ 1 := by
    have h : 0 < p-1 := Nat.sub_pos_of_lt hp.one_lt
    unfold fail
    dsimp only
    rw [div_le_iff₀ (by positivity), one_mul]
    have e := @Finset.card_le_univ (Fin t → Fin (p-1)) _ ((univ : Finset (Fin t → Fin (p-1))).filter
      (fun a => ∃ q ∈ F.primeFactors, ∀ i, (a i |>.val.succ)^((p-1)/q) % p = 1))
    simp only [Fintype.card_fun,Fintype.card_fin] at e
    exact_mod_cast e
  have hsub : range T ⊆ range (2+T) := range_mono (by omega)
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun t _ _ => hn t)).trans ?_
  rw [sum_range_add]
  have ha : ∑ t ∈ range 2, fail t ≤ 2 := by
    rw [sum_range_succ, sum_range_one]
    linarith [h1 0, h1 1]
  have hb : ∑ t ∈ range T, fail (2+t) ≤ 1 :=
    (sum_le_sum (fun t _ => hle (2+t))).trans (pc_tail F T)
  linarith
