import Mathlib

theorem Conjectures.PrimeCertificateComplexity.FixedCurveFamily : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    let S := (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)
    let order := fun a : ZMod p × ZMod p =>
      1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a.1 * xy.1 + a.2)).card

    p % 4 = 3 → ∀ A : ZMod p, A ≠ 0 →
      (A,0) ∈ S ∧ order (A,0) = p+1 ∧ ¬ ((order (A,0))/2).Prime) := by
  classical
  intro p hp hp_large
  dsimp only
  intro hp_mod A hA
  have hp_gt_four : 4 < p := by omega
  have hchar : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have hfour : (4 : ZMod p) ≠ 0 := by
    intro h
    have hdiv : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp h
    exact (not_le_of_gt hp_gt_four) (Nat.le_of_dvd (by decide) hdiv)
  let f : ZMod p → ZMod p := fun x => x ^ 3 + A * x
  have hf_neg (x : ZMod p) : f (-x) = -f x := by
    dsimp only [f]
    ring
  let χ := quadraticChar (ZMod p)
  have hχ_neg_one : χ (-1) = -1 := by
    apply quadraticChar_neg_one_iff_not_isSquare.mpr
    rw [FiniteField.isSquare_neg_one_iff, ZMod.card]
    exact not_not_intro hp_mod
  have hχ_neg (x : ZMod p) : χ (f (-x)) = -χ (f x) := by
    rw [hf_neg, ← neg_one_mul (f x)]
    change quadraticChar (ZMod p) ((-1) * f x) = -χ (f x)
    rw [map_mul]
    change χ (-1) * χ (f x) = -χ (f x)
    rw [hχ_neg_one, neg_one_mul]
  let U : Finset (ZMod p) := Finset.univ
  let points : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun xy => xy.2 ^ 2 = f xy.1)
  let roots (x : ZMod p) : Finset (ZMod p) :=
    U.filter (fun y => y ^ 2 = f x)
  have hfiber (x : ZMod p) :
      (points.filter (fun xy => xy.1 = x)).card = (roots x).card := by
    apply Finset.card_bij (fun xy _ => xy.2)
    · intro xy hxy
      have h := (Finset.mem_filter.mp hxy)
      have he := (Finset.mem_filter.mp h.1).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa only [h.2] using he⟩
    · intro xy hxy uv huv he
      exact Prod.ext ((Finset.mem_filter.mp hxy).2.trans (Finset.mem_filter.mp huv).2.symm) he
    · intro y hy
      exact ⟨(x,y), Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩, rfl⟩
  have hcard_fibers : points.card = ∑ x ∈ U, (roots x).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := U)
      (fun (xy : ZMod p × ZMod p) (_ : xy ∈ (points : Set (ZMod p × ZMod p))) => Finset.mem_univ xy.1)]
    exact Finset.sum_congr rfl fun x _ => hfiber x
  have hroots (x : ZMod p) : ((roots x).card : ℤ) = χ (f x) + 1 := by
    simpa only [roots, U, Set.toFinset_ofPred] using quadraticChar_card_sqrts hchar (f x)
  have hsum_zero : (∑ x ∈ U, χ (f x)) = 0 := by
    have hreindex : (∑ x ∈ U, χ (f (-x))) = ∑ x ∈ U, χ (f x) :=
      Equiv.sum_comp (Equiv.neg (ZMod p)) (fun x => χ (f x))
    simp only [hχ_neg, Finset.sum_neg_distrib] at hreindex
    omega
  have hcard : points.card = p := by
    have hint : (points.card : ℤ) = (p : ℤ) := by
      rw [hcard_fibers, Nat.cast_sum]
      simp only [hroots, Finset.sum_add_distrib, hsum_zero, zero_add, Finset.sum_const,
        nsmul_eq_mul, mul_one, U, Finset.card_univ, ZMod.card]
    exact_mod_cast hint
  have horder :
      1 + (Finset.univ.filter (fun xy : ZMod p × ZMod p =>
        xy.2 ^ 2 = xy.1 ^ 3 + A * xy.1 + 0)).card = p + 1 := by
    simpa only [add_zero, points, f] using
      (congrArg (fun n => 1 + n) hcard).trans (Nat.add_comm 1 p)
  refine ⟨?_, horder, ?_⟩
  · apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, by simpa using mul_ne_zero hfour (pow_ne_zero 3 hA)⟩
  · rw [horder]
    apply Nat.not_prime_of_dvd_of_lt (m := 2)
    · exact ⟨(p + 1) / 4, by omega⟩
    · exact le_rfl
    · omega
