import Mathlib
import Main
import Conjectures.Goldbach.MultiplicativeLargeSieve
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.SmoothGrh
import Conjectures.Goldbach.Maynard2025UniformApAndPascadiSmooth5over8.Part3Aux

namespace MaynardPascadi

open Complex Finset ArithmeticFunction
open scoped BigOperators Classical

/-! ### 1. Full interval `Icc 1 N` AP discrepancy -/

private lemma zmod_injOn_short_Icc (q a b : ℕ) (hq : 1 ≤ q) (hlen : b < a + q) :
    Set.InjOn (fun n : ℕ => (n : ZMod q)) (Finset.Icc a b : Set ℕ) := by
  intro x hx y hy hEq
  have hx' := Finset.mem_Icc.mp hx
  have hy' := Finset.mem_Icc.mp hy
  have hdvd : (q : ℤ) ∣ ((x : ℤ) - (y : ℤ)) := by
    have h1 := (ZMod.intCast_eq_intCast_iff_dvd_sub (y : ℤ) (x : ℤ) q).mp
      (by simpa using hEq.symm)
    exact h1
  have habs : ((x : ℤ) - (y : ℤ)).natAbs < q := by omega
  have hzero : (x : ℤ) - (y : ℤ) = 0 := by
    by_contra hne
    have hpos : 0 < ((x : ℤ) - (y : ℤ)).natAbs := Int.natAbs_pos.mpr hne
    have hle : q ≤ ((x : ℤ) - (y : ℤ)).natAbs := Nat.le_of_dvd hpos (Int.natCast_dvd.mp hdvd)
    omega
  omega

private lemma block_ap_and_coprime_counts (q t : ℕ) (a : ℤ) (hq : 1 ≤ q)
    (ha : Nat.Coprime q (Int.natAbs a)) :
    ((Finset.Icc (q * t + 1) (q * (t + 1))).filter
      (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card = 1 ∧
    ((Finset.Icc (q * t + 1) (q * (t + 1))).filter
      (fun n : ℕ => Nat.Coprime n q)).card = Nat.totient q := by
  have : NeZero q := ⟨by omega⟩
  set B := Finset.Icc (q * t + 1) (q * (t + 1))
  have hinj : Set.InjOn (fun n : ℕ => (n : ZMod q)) (B : Set ℕ) :=
    zmod_injOn_short_Icc q (q * t + 1) (q * (t + 1)) hq (by nlinarith)
  have hBcard : B.card = q := by
    simp only [B, Nat.card_Icc]
    have hmul : q * (t + 1) = q * t + q := by ring
    omega
  have himg_eq : B.image (fun n : ℕ => (n : ZMod q)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_image_of_injOn hinj, hBcard, ZMod.card]
  constructor
  · have hmem : (a : ZMod q) ∈ B.image (fun n : ℕ => (n : ZMod q)) := by
      rw [himg_eq]; exact Finset.mem_univ _
    obtain ⟨n₀, hn₀B, hn₀Eq⟩ := Finset.mem_image.mp hmem
    have hfilt : B.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)) = {n₀} := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_singleton, int_dvd_sub_iff_zmod_eq]
      constructor
      · rintro ⟨hnB, hnz⟩
        exact hinj hnB hn₀B (hnz.trans hn₀Eq.symm)
      · rintro rfl
        exact ⟨hn₀B, hn₀Eq⟩
    rw [hfilt, Finset.card_singleton]
  · have himg_units : (B.filter (fun n : ℕ => Nat.Coprime n q)).image (fun n : ℕ => (n : ZMod q)) =
        (Finset.univ : Finset (ZMod q)).filter IsUnit := by
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨n, ⟨_, hcop⟩, rfl⟩
        exact (ZMod.isUnit_iff_coprime n q).mpr hcop
      · intro hu
        have hxmem : x ∈ B.image (fun n : ℕ => (n : ZMod q)) := by
          rw [himg_eq]; exact Finset.mem_univ _
        obtain ⟨n, hnB, rfl⟩ := Finset.mem_image.mp hxmem
        exact ⟨n, ⟨hnB, (ZMod.isUnit_iff_coprime n q).mp hu⟩, rfl⟩
    have hinj' : Set.InjOn (fun n : ℕ => (n : ZMod q))
        ((B.filter (fun n : ℕ => Nat.Coprime n q)) : Set ℕ) :=
      hinj.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1)
    rw [← Finset.card_image_of_injOn hinj', himg_units]
    have hcard_u : ((Finset.univ : Finset (ZMod q)).filter IsUnit).card =
        Fintype.card (ZMod q)ˣ := by
      symm
      refine Finset.card_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
        (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
        (fun _ _ _ _ h => Units.ext h)
        (fun x hx => ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _,
          (Finset.mem_filter.mp hx).2.unit_spec⟩)
    rw [hcard_u, ZMod.card_units_eq_totient]

/-- AP discrepancy of `Finset.Icc 1 N` summed over `q ≤ Q` is at most `Q`. -/
theorem ap_discrepancy_Icc_bound (N Q : ℕ) (a : ℤ) :
    ∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
      |(((Finset.Icc 1 N).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        (((Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
          (Nat.totient q : ℝ)| ≤ (Q : ℝ) := by
  have hterm : ∀ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
      |(((Finset.Icc 1 N).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        (((Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) /
          (Nat.totient q : ℝ)| ≤ 1 := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqcop : Nat.Coprime q (Int.natAbs a) := (Finset.mem_filter.mp hq).2
    have : NeZero q := ⟨by omega⟩
    have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    set K := N / q
    have hpref : ∀ k : ℕ,
        ((Finset.Icc 1 (q * k)).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card = k ∧
        ((Finset.Icc 1 (q * k)).filter (fun n : ℕ => Nat.Coprime n q)).card = k * Nat.totient q := by
      intro k
      induction k with
      | zero => simp
      | succ m ih =>
        have hdisj : Disjoint (Finset.Icc 1 (q * m)) (Finset.Icc (q * m + 1) (q * (m + 1))) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have := (Finset.mem_Icc.mp hx1).2
          have := (Finset.mem_Icc.mp hx2).1
          omega
        have hunion : Finset.Icc 1 (q * (m + 1)) =
            Finset.Icc 1 (q * m) ∪ Finset.Icc (q * m + 1) (q * (m + 1)) := by
          ext x
          simp only [Finset.mem_union, Finset.mem_Icc]
          have hmul : q * (m + 1) = q * m + q := by ring
          omega
        have hblk := block_ap_and_coprime_counts q m a hq1 hqcop
        constructor
        · rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
            (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih.1, hblk.1]
        · rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
            (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), ih.2, hblk.2]
          ring
    set T := Finset.Icc (q * K + 1) N
    have hqK_le : q * K ≤ N := Nat.mul_div_le N q
    have hN_lt : N < q * K + q := by
      have h1 : N < q * (K + 1) := Nat.lt_mul_div_succ N (by omega : 0 < q)
      have h2 : q * (K + 1) = q * K + q := by ring
      omega
    have hdisjT : Disjoint (Finset.Icc 1 (q * K)) T := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have := (Finset.mem_Icc.mp hx1).2
      have := (Finset.mem_Icc.mp hx2).1
      omega
    have hunionT : Finset.Icc 1 N = Finset.Icc 1 (q * K) ∪ T := by
      ext x
      simp only [T, Finset.mem_union, Finset.mem_Icc]
      omega
    have hsplit1 : ((Finset.Icc 1 N).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card =
        K + (T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card := by
      rw [hunionT, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisjT.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), (hpref K).1]
    have hsplit2 : ((Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q)).card =
        K * Nat.totient q + (T.filter (fun n : ℕ => Nat.Coprime n q)).card := by
      rw [hunionT, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisjT.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), (hpref K).2]
    have hdiff_eq : (((Finset.Icc 1 N).filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        (((Finset.Icc 1 N).filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) =
        ((T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((T.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) := by
      rw [hsplit1, hsplit2]
      push_cast
      field_simp [hphi_pos.ne']
      ring
    rw [hdiff_eq]
    have hinjT : Set.InjOn (fun n : ℕ => (n : ZMod q)) (T : Set ℕ) :=
      zmod_injOn_short_Icc q (q * K + 1) N hq1 (by omega)
    have hT1 : (T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun x hx y hy => ?_
      have hx' := Finset.mem_filter.mp hx
      have hy' := Finset.mem_filter.mp hy
      have hxz : (x : ZMod q) = (a : ZMod q) := (int_dvd_sub_iff_zmod_eq q x a).mp hx'.2
      have hyz : (y : ZMod q) = (a : ZMod q) := (int_dvd_sub_iff_zmod_eq q y a).mp hy'.2
      exact hinjT hx'.1 hy'.1 (hxz.trans hyz.symm)
    have hT2 : (T.filter (fun n : ℕ => Nat.Coprime n q)).card ≤ Nat.totient q := by
      have hinjT' : Set.InjOn (fun n : ℕ => (n : ZMod q))
          ((T.filter (fun n : ℕ => Nat.Coprime n q)) : Set ℕ) :=
        hinjT.mono (fun x hx => (Finset.mem_filter.mp hx).1)
      have hsub : (T.filter (fun n : ℕ => Nat.Coprime n q)).image (fun n : ℕ => (n : ZMod q)) ⊆
          (Finset.univ : Finset (ZMod q)).filter IsUnit := by
        intro x hx
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (ZMod.isUnit_iff_coprime n q).mpr (Finset.mem_filter.mp hn).2⟩
      have hcard_u : ((Finset.univ : Finset (ZMod q)).filter IsUnit).card = Nat.totient q := by
        rw [← ZMod.card_units_eq_totient]
        symm
        refine Finset.card_bij (fun (u : (ZMod q)ˣ) _ => (u : ZMod q))
          (fun u _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩)
          (fun _ _ _ _ h => Units.ext h)
          (fun x hx => ⟨(Finset.mem_filter.mp hx).2.unit, Finset.mem_univ _,
            (Finset.mem_filter.mp hx).2.unit_spec⟩)
      rw [← hcard_u, ← Finset.card_image_of_injOn hinjT']
      exact Finset.card_le_card hsub
    have hu1 : ((T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) ≤ 1 := by
      exact_mod_cast hT1
    have hu2 : ((T.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) ≤ 1 :=
      (div_le_one hphi_pos).mpr (by exact_mod_cast hT2)
    rw [abs_le]
    constructor <;> linarith [show (0 : ℝ) ≤ ((T.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) by positivity,
      show (0 : ℝ) ≤ ((T.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ) by positivity]
  calc _ ≤ ∑ _q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)), (1 : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (((Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ) := by simp
    _ ≤ (Q : ℝ) := by
        have h1 : ((Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card ≤ Q := by
          simpa using Finset.card_filter_le (Finset.Icc 1 Q) _
        exact_mod_cast h1

/-! ### 2. Product injectivity and Case A (small `M` via GRH prime AP bound) -/

/-- `(p, m) ↦ p * m` is injective on `P_set × M_set` when primes in `P_set` exceed all prime
    factors of elements of `M_set`. -/
theorem prod_injOn_of_smooth {L U M_len : ℕ} {P_set M_set : Finset ℕ}
    (hP : P_set ⊆ (Finset.Icc (L + 1) U).filter Nat.Prime)
    (hM : M_set ⊆ (Finset.Icc 1 M_len).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ≤ L)) :
    Set.InjOn (fun pm : ℕ × ℕ => pm.1 * pm.2) ((P_set ×ˢ M_set : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) := by
  intro x hx y hy hEq
  dsimp only at hEq
  obtain ⟨hp1, hm1⟩ := Finset.mem_product.mp hx
  obtain ⟨hp2, hm2⟩ := Finset.mem_product.mp hy
  have hp1' := Finset.mem_filter.mp (hP hp1)
  have hp2' := Finset.mem_filter.mp (hP hp2)
  have hm2' := Finset.mem_filter.mp (hM hm2)
  have hdvd : x.1 ∣ y.1 * y.2 := hEq ▸ dvd_mul_right x.1 x.2
  have hp1_eq : x.1 = y.1 := by
    rcases hp1'.2.dvd_mul.mp hdvd with h1 | h2
    · exact ((Nat.prime_dvd_prime_iff_eq hp1'.2 hp2'.2).mp h1)
    · exfalso
      have hm2_pos : 1 ≤ y.2 := (Finset.mem_Icc.mp hm2'.1).1
      have hmem : x.1 ∈ y.2.primeFactors := Nat.mem_primeFactors.mpr ⟨hp1'.2, h2, by omega⟩
      have hle : x.1 ≤ L := hm2'.2 x.1 hmem
      have hgt : L + 1 ≤ x.1 := (Finset.mem_Icc.mp hp1'.1).1
      omega
  have hm1_eq : x.2 = y.2 := Nat.eq_of_mul_eq_mul_left hp1'.2.pos (hp1_eq ▸ hEq)
  exact Prod.ext hp1_eq hm1_eq

private lemma card_primeFactors_le_log2 (q : ℕ) (hq : 1 ≤ q) :
    (q.primeFactors.card : ℝ) ≤ 2 * Real.log (q : ℝ) + 1 := by
  have h2pow : 2 ^ q.primeFactors.card ≤ q := by
    have hprod : ∀ s : Finset ℕ, s ⊆ q.primeFactors → ∏ _p ∈ s, 2 ≤ ∏ p ∈ s, p := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert p s hp ih =>
        intro hsub
        rw [Finset.prod_insert hp, Finset.prod_insert hp]
        exact Nat.mul_le_mul
          (Nat.prime_of_mem_primeFactors (hsub (Finset.mem_insert_self p s))).two_le
          (ih (fun x hx => hsub (Finset.mem_insert_of_mem hx)))
    calc 2 ^ q.primeFactors.card = ∏ _p ∈ q.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ q.primeFactors, p := hprod q.primeFactors subset_rfl
      _ ≤ q := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd q)
  have hlog : (q.primeFactors.card : ℝ) * Real.log 2 ≤ Real.log (q : ℝ) := by
    have hcast : ((2 : ℝ) ^ q.primeFactors.card) ≤ (q : ℝ) := by exact_mod_cast h2pow
    have h1 := Real.log_le_log (by positivity) hcast
    rwa [Real.log_pow] at h1
  have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  nlinarith

/-- Case A: Box AP discrepancy bound via `grh_prime_Icc_ap_error` (used when `M_len` is polylog). -/
theorem box_discrepancy_caseA (C_p : ℝ) (hC_p : 0 < C_p)
    (hAP : ∀ (q b L U : ℕ), 1 ≤ q → Nat.Coprime b q → 2 ≤ L → L ≤ U →
      |(((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ) -
        (((Finset.Icc (L + 1) U).filter Nat.Prime).card : ℝ) / (Nat.totient q : ℝ)| ≤
      C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2)
    (L U M_len Q : ℕ) (a : ℤ) (hL : 2 ≤ L) (hLU : L ≤ U) (hQ : 1 ≤ Q)
    (M_set : Finset ℕ)
    (hM : M_set ⊆ (Finset.Icc 1 M_len).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ≤ L)) :
    let P_set := (Finset.Icc (L + 1) U).filter Nat.Prime
    let B_img := (P_set ×ˢ M_set).image (fun pm => pm.1 * pm.2)
    ∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
      |((B_img.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((B_img.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
    (Q : ℝ) * (M_set.card : ℝ) *
      (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 +
        (2 * Real.log (Q : ℝ) + 1)) := by
  intro P_set B_img
  have hinj : Set.InjOn (fun pm : ℕ × ℕ => pm.1 * pm.2)
      ((P_set ×ˢ M_set : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
    prod_injOn_of_smooth (subset_rfl) hM
  have hcard_filter : ∀ (Pred : ℕ → Prop) [DecidablePred Pred],
      ((B_img.filter Pred).card : ℝ) =
        ∑ m ∈ M_set, ((P_set.filter (fun p : ℕ => Pred (p * m))).card : ℝ) := by
    intro Pred _
    have hbij : (B_img.filter Pred).card =
        ((P_set ×ˢ M_set).filter (fun pm : ℕ × ℕ => Pred (pm.1 * pm.2))).card := by
      have hEq : B_img.filter Pred =
          ((P_set ×ˢ M_set).filter (fun pm : ℕ × ℕ => Pred (pm.1 * pm.2))).image
            (fun pm => pm.1 * pm.2) := by
        ext n
        simp only [B_img, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨pm, hpm, rfl⟩, hP⟩
          exact ⟨pm, ⟨hpm, hP⟩, rfl⟩
        · rintro ⟨pm, ⟨hpm, hP⟩, rfl⟩
          exact ⟨⟨pm, hpm, rfl⟩, hP⟩
      rw [hEq, Finset.card_image_of_injOn (hinj.mono (fun x hx => (Finset.mem_filter.mp hx).1))]
    rw [hbij, Finset.card_filter, Finset.sum_product_right]
    push_cast
    refine Finset.sum_congr rfl fun m _ => by rw [Finset.card_filter]; push_cast; rfl
  have hq_bound : ∀ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
      |((B_img.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((B_img.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
      (M_set.card : ℝ) *
        (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 +
          (2 * Real.log (Q : ℝ) + 1)) := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
    have hqQ : q ≤ Q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).2
    have hqcop : Nat.Coprime q (Int.natAbs a) := (Finset.mem_filter.mp hq).2
    have : NeZero q := ⟨by omega⟩
    have hphi1 : (1 : ℝ) ≤ (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega)
    rw [hcard_filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a)),
      hcard_filter (fun n : ℕ => Nat.Coprime n q), Finset.sum_div, ← Finset.sum_sub_distrib]
    calc |∑ m ∈ M_set, (((P_set.filter (fun p : ℕ => (q : ℤ) ∣ ((p * m : ℕ) : ℤ) - a)).card : ℝ) -
            ((P_set.filter (fun p : ℕ => Nat.Coprime (p * m) q)).card : ℝ) / (Nat.totient q : ℝ))|
        ≤ ∑ m ∈ M_set, |(((P_set.filter (fun p : ℕ => (q : ℤ) ∣ ((p * m : ℕ) : ℤ) - a)).card : ℝ) -
            ((P_set.filter (fun p : ℕ => Nat.Coprime (p * m) q)).card : ℝ) / (Nat.totient q : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _m ∈ M_set, (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 +
            (2 * Real.log (Q : ℝ) + 1)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          by_cases hmq : Nat.Coprime m q
          · have haU : IsUnit (a : ZMod q) := isUnit_intCast_zmod_of_coprime hqcop
            have hmU : IsUnit (m : ZMod q) := (ZMod.isUnit_iff_coprime m q).mpr hmq
            have hmInvU : IsUnit ((m : ZMod q)⁻¹) :=
              isUnit_of_dvd_one ⟨(m : ZMod q), (ZMod.inv_mul_of_unit _ hmU).symm⟩
            set b : ℕ := ((a : ZMod q) * (m : ZMod q)⁻¹).val
            have hb_cast : (b : ZMod q) = (a : ZMod q) * (m : ZMod q)⁻¹ := ZMod.natCast_zmod_val _
            have hbcop : Nat.Coprime b q := (ZMod.isUnit_iff_coprime b q).mp (hb_cast ▸ haU.mul hmInvU)
            have hfilt_ap : P_set.filter (fun p : ℕ => (q : ℤ) ∣ ((p * m : ℕ) : ℤ) - a) =
                (Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q) := by
              ext p
              simp only [P_set, Finset.mem_filter]
              constructor
              · rintro ⟨⟨hpI, hpr⟩, hpm⟩
                have hpmz : ((p * m : ℕ) : ZMod q) = (a : ZMod q) :=
                  (int_dvd_sub_iff_zmod_eq q (p * m) a).mp hpm
                rw [Nat.cast_mul] at hpmz
                refine ⟨hpI, hpr, (ZMod.natCast_eq_natCast_iff' p b q).mp ?_⟩
                rw [hb_cast]
                calc (p : ZMod q) = (p : ZMod q) * ((m : ZMod q) * (m : ZMod q)⁻¹) := by
                      rw [ZMod.mul_inv_of_unit _ hmU, mul_one]
                  _ = ((p : ZMod q) * (m : ZMod q)) * (m : ZMod q)⁻¹ := (mul_assoc _ _ _).symm
                  _ = (a : ZMod q) * (m : ZMod q)⁻¹ := by rw [hpmz]
              · rintro ⟨hpI, hpr, hmod⟩
                refine ⟨⟨hpI, hpr⟩, (int_dvd_sub_iff_zmod_eq q (p * m) a).mpr ?_⟩
                have hpz : (p : ZMod q) = (b : ZMod q) := (ZMod.natCast_eq_natCast_iff' p b q).mpr hmod
                rw [Nat.cast_mul, hpz, hb_cast, mul_assoc, ZMod.inv_mul_of_unit _ hmU, mul_one]
            have hfilt_cop : P_set.filter (fun p : ℕ => Nat.Coprime (p * m) q) =
                P_set.filter (fun p : ℕ => Nat.Coprime p q) := by
              ext p; simp only [Finset.mem_filter]; constructor
              · rintro ⟨hp, hcop⟩; exact ⟨hp, hcop.coprime_mul_right⟩
              · rintro ⟨hp, hcop⟩; exact ⟨hp, hcop.mul_left hmq⟩
            have hcop_diff : (P_set.card : ℝ) -
                ((P_set.filter (fun p : ℕ => Nat.Coprime p q)).card : ℝ) ≤
                2 * Real.log (q : ℝ) + 1 := by
              have hpart : P_set.card = (P_set.filter (fun p : ℕ => Nat.Coprime p q)).card +
                  (P_set.filter (fun p : ℕ => ¬ Nat.Coprime p q)).card := by
                have hdisj : Disjoint (P_set.filter (fun p : ℕ => Nat.Coprime p q))
                    (P_set.filter (fun p : ℕ => ¬ Nat.Coprime p q)) :=
                  Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
                have hunion : P_set.filter (fun p : ℕ => Nat.Coprime p q) ∪
                    P_set.filter (fun p : ℕ => ¬ Nat.Coprime p q) = P_set := by
                  ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
                rw [← Finset.card_union_of_disjoint hdisj, hunion]
              have hsub_pf : P_set.filter (fun p : ℕ => ¬ Nat.Coprime p q) ⊆ q.primeFactors := by
                intro p hp
                obtain ⟨hpP, hnc⟩ := Finset.mem_filter.mp hp
                have hpr : p.Prime := (Finset.mem_filter.mp hpP).2
                have hdvd : p ∣ q := (hpr.coprime_iff_not_dvd.not.mp hnc) |> not_not.mp
                exact Nat.mem_primeFactors.mpr ⟨hpr, hdvd, by omega⟩
              have hcard_le : ((P_set.filter (fun p : ℕ => ¬ Nat.Coprime p q)).card : ℝ) ≤
                  (q.primeFactors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub_pf
              have hcast : (P_set.card : ℝ) =
                  ((P_set.filter (fun p : ℕ => Nat.Coprime p q)).card : ℝ) +
                  ((P_set.filter (fun p : ℕ => ¬ Nat.Coprime p q)).card : ℝ) := by
                exact_mod_cast hpart
              linarith [card_primeFactors_le_log2 q hq1]
            have hcop_nn : 0 ≤ (P_set.card : ℝ) -
                ((P_set.filter (fun p : ℕ => Nat.Coprime p q)).card : ℝ) := by
              have : (P_set.filter (fun p : ℕ => Nat.Coprime p q)).card ≤ P_set.card :=
                Finset.card_filter_le _ _
              have : ((P_set.filter (fun p : ℕ => Nat.Coprime p q)).card : ℝ) ≤ (P_set.card : ℝ) := by
                exact_mod_cast this
              linarith
            have hdiv_diff : |(P_set.card : ℝ) / (Nat.totient q : ℝ) -
                ((P_set.filter (fun p : ℕ => Nat.Coprime p q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
                2 * Real.log (Q : ℝ) + 1 := by
              rw [← sub_div, abs_of_nonneg (div_nonneg hcop_nn (by linarith))]
              have h1 := (div_le_self hcop_nn hphi1).trans hcop_diff
              have hlogq : Real.log (q : ℝ) ≤ Real.log (Q : ℝ) :=
                Real.log_le_log (by exact_mod_cast (show 0 < q by omega)) (by exact_mod_cast hqQ)
              linarith
            have hap := hAP q b L U hq1 hbcop hL hLU
            have hap_Q : C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2 ≤
                C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 := by
              have harg : 2 * (q : ℝ) * (U : ℝ) ≤ 2 * (Q : ℝ) * (U : ℝ) := by
                have : (q : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hqQ
                gcongr
              have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) * (U : ℝ)) :=
                Real.log_nonneg (by
                  have : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
                  have : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 2 ≤ U by omega)
                  nlinarith)
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
              have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
              have hlog_le : Real.log (2 * (q : ℝ) * (U : ℝ)) ≤ Real.log (2 * (Q : ℝ) * (U : ℝ)) :=
                Real.log_le_log (by positivity) harg
              gcongr
            rw [hfilt_ap, hfilt_cop]
            have htri := abs_sub_le
              (((Finset.Icc (L + 1) U).filter (fun p : ℕ => p.Prime ∧ p % q = b % q)).card : ℝ)
              ((P_set.card : ℝ) / (Nat.totient q : ℝ))
              (((P_set.filter (fun p : ℕ => Nat.Coprime p q)).card : ℝ) / (Nat.totient q : ℝ))
            linarith
          · have he1 : P_set.filter (fun p : ℕ => (q : ℤ) ∣ ((p * m : ℕ) : ℤ) - a) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro p _ hdvd
              have hzeq : ((p * m : ℕ) : ZMod q) = (a : ZMod q) :=
                (int_dvd_sub_iff_zmod_eq q (p * m) a).mp hdvd
              have hunit : IsUnit ((p : ZMod q) * (m : ZMod q)) := by
                rw [← Nat.cast_mul, hzeq]; exact isUnit_intCast_zmod_of_coprime hqcop
              exact hmq ((ZMod.isUnit_iff_coprime m q).mp (isUnit_of_mul_isUnit_right hunit))
            have he2 : P_set.filter (fun p : ℕ => Nat.Coprime (p * m) q) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro p _ hcop
              exact hmq hcop.coprime_mul_left
            rw [he1, he2]
            simp only [Finset.card_empty, Nat.cast_zero, zero_div, sub_zero, abs_zero]
            have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
            positivity
      _ = (M_set.card : ℝ) *
            (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 +
              (2 * Real.log (Q : ℝ) + 1)) := by simp; ring
  calc _ ≤ ∑ _q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
          ((M_set.card : ℝ) *
            (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 +
              (2 * Real.log (Q : ℝ) + 1))) := Finset.sum_le_sum hq_bound
    _ = (((Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ) *
          ((M_set.card : ℝ) *
            (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 +
              (2 * Real.log (Q : ℝ) + 1))) := by simp
    _ ≤ (Q : ℝ) * ((M_set.card : ℝ) *
          (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 +
            (2 * Real.log (Q : ℝ) + 1))) := by
        have h1 : (((Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card : ℝ) ≤ (Q : ℝ) := by
          have : ((Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a))).card ≤ Q := by
            simpa using Finset.card_filter_le (Finset.Icc 1 Q) _
          exact_mod_cast this
        have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = _ := by ring

/-! ### 3. Multiplicative large sieve wrappers -/

/-- `Icc 1 Q` reindexing of `Conjectures.Goldbach.MultiplicativeLargeSieve`. -/
theorem multiplicative_large_sieve_Icc (M N Q : ℕ) (c : ℕ → ℂ) :
    (∑ r ∈ Finset.Icc 1 Q, ((r : ℝ) / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
        ‖∑ k ∈ Finset.Ico M (M + N), c k * ψ (k : ZMod r)‖ ^ 2) ≤
    (Real.pi * (N : ℝ) + (Q : ℝ) ^ 2) * ∑ k ∈ Finset.Ico M (M + N), ‖c k‖ ^ 2 := by
  have hreindex : ∀ (Q' : ℕ) (G : ℕ → ℝ),
      ∑ q ∈ Finset.range Q', G (q + 1) = ∑ r ∈ Finset.Icc 1 Q', G r := by
    intro Q' G
    induction Q' with
    | zero => simp
    | succ q ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]
  have hls := Conjectures.Goldbach.MultiplicativeLargeSieve M N Q c
  refine le_trans (le_of_eq ?_) hls
  symm
  rw [← hreindex Q (fun r => ((r : ℝ) / (Nat.totient r : ℝ)) *
    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
      ‖∑ k ∈ Finset.Ico M (M + N), c k * ψ (k : ZMod r)‖ ^ 2)]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Nat.cast_add, Nat.cast_one, Finset.sum_filter]

private lemma sqrt_large_sieve_factor (N R : ℕ) :
    Real.sqrt ((Real.pi * (N : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (N : ℝ)) ≤
      (2 * Real.sqrt (N : ℝ) + 2 * (R : ℝ)) * Real.sqrt (N : ℝ) := by
  have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
  have h1 : Real.pi * (N : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2 ≤
      (2 * Real.sqrt (N : ℝ) + 2 * (R : ℝ)) ^ 2 := by
    have hsq : (2 * Real.sqrt (N : ℝ) + 2 * (R : ℝ)) ^ 2 =
        4 * (N : ℝ) + 8 * Real.sqrt (N : ℝ) * (R : ℝ) + 4 * (R : ℝ) ^ 2 := by
      rw [add_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)]; ring
    rw [hsq, Nat.cast_mul, Nat.cast_ofNat]
    have hnn : 0 ≤ 8 * Real.sqrt (N : ℝ) * (R : ℝ) := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  rw [Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))

/-- Dyadic bilinear large sieve bound for `1`-bounded sequences on intervals of length `P_len, M_len`. -/
theorem large_sieve_bilinear_dyadic (R P0 P_len M0 M_len : ℕ) (hR : 1 ≤ R)
    (cP cM : ℕ → ℂ) (hcP : ∀ k, ‖cP k‖ ≤ 1) (hcM : ∀ k, ‖cM k‖ ≤ 1) :
    ∑ r ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
        ‖∑ p ∈ Finset.Ico P0 (P0 + P_len), cP p * ψ (p : ZMod r)‖ *
        ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ≤
    4 * ((P_len : ℝ) * (M_len : ℝ) / (R : ℝ) +
      (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
      Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
      (R : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ))) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hstep1 : ∑ r ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
        ‖∑ p ∈ Finset.Ico P0 (P0 + P_len), cP p * ψ (p : ZMod r)‖ *
        ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ≤
      (1 / (R : ℝ)) *
        ∑ r ∈ Finset.Icc 1 (2 * R), ((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ‖∑ p ∈ Finset.Ico P0 (P0 + P_len), cP p * ψ (p : ZMod r)‖ *
            ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun r hr => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_left (by omega))
        (fun _ _ _ => mul_nonneg (by positivity)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))))
    have hrR : (R : ℝ) ≤ (r : ℝ) := by
      have := (Finset.mem_Icc.mp hr).1; exact_mod_cast (show R ≤ r by omega)
    have hcoeff : 1 / (Nat.totient r : ℝ) ≤ (1 / (R : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) := by
      have : (1 / (R : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) =
          ((r : ℝ) / (R : ℝ)) * (1 / (Nat.totient r : ℝ)) := by ring
      rw [this]
      exact le_mul_of_one_le_left (by positivity) ((one_le_div hR_pos).mpr hrR)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hcoeff (Finset.sum_nonneg fun _ _ => by positivity)
  -- Cauchy-Schwarz over r and ψ
  set A : ℕ → ℝ := fun r =>
    ((r : ℝ) / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
        ‖∑ p ∈ Finset.Ico P0 (P0 + P_len), cP p * ψ (p : ZMod r)‖ ^ 2
  set B : ℕ → ℝ := fun r =>
    ((r : ℝ) / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
        ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ^ 2
  have hinner_cs : ∀ r ∈ Finset.Icc 1 (2 * R),
      ((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
          ‖∑ p ∈ Finset.Ico P0 (P0 + P_len), cP p * ψ (p : ZMod r)‖ *
          ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ≤
      Real.sqrt (A r) * Real.sqrt (B r) := by
    intro r _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      ((Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive)
      (fun ψ => ‖∑ p ∈ Finset.Ico P0 (P0 + P_len), cP p * ψ (p : ZMod r)‖)
      (fun ψ => ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖)
    have hA_nn : 0 ≤ A r := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hB_nn : 0 ≤ B r := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq : (((r : ℝ) / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
          ‖∑ p ∈ Finset.Ico P0 (P0 + P_len), cP p * ψ (p : ZMod r)‖ *
          ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖) ^ 2 ≤
        (Real.sqrt (A r) * Real.sqrt (B r)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]
      dsimp only [A, B]
      have hre : ((r : ℝ) / (Nat.totient r : ℝ)) ^ 2 *
          ((∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
              ‖∑ p ∈ Finset.Ico P0 (P0 + P_len), cP p * ψ (p : ZMod r)‖ ^ 2) *
           (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
              ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ^ 2)) =
          ((r : ℝ) / (Nat.totient r : ℝ)) *
            (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
              ‖∑ p ∈ Finset.Ico P0 (P0 + P_len), cP p * ψ (p : ZMod r)‖ ^ 2) *
          (((r : ℝ) / (Nat.totient r : ℝ)) *
            (∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
              ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ^ 2)) := by ring
      rw [← hre]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    exact le_of_sq_le_sq hsq (by positivity)
  have houter_cs : ∑ r ∈ Finset.Icc 1 (2 * R), Real.sqrt (A r) * Real.sqrt (B r) ≤
      Real.sqrt (∑ r ∈ Finset.Icc 1 (2 * R), A r) *
        Real.sqrt (∑ r ∈ Finset.Icc 1 (2 * R), B r) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 (2 * R))
      (fun r => Real.sqrt (A r)) (fun r => Real.sqrt (B r))
    have hAsq : ∑ r ∈ Finset.Icc 1 (2 * R), Real.sqrt (A r) ^ 2 = ∑ r ∈ Finset.Icc 1 (2 * R), A r :=
      Finset.sum_congr rfl fun r _ =>
        Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hBsq : ∑ r ∈ Finset.Icc 1 (2 * R), Real.sqrt (B r) ^ 2 = ∑ r ∈ Finset.Icc 1 (2 * R), B r :=
      Finset.sum_congr rfl fun r _ =>
        Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [hAsq, hBsq] at hcs
    have hA_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (2 * R), A r :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hB_nn : 0 ≤ ∑ r ∈ Finset.Icc 1 (2 * R), B r :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt hA_nn, Real.sq_sqrt hB_nn]) (by positivity)
  have hA_ls : ∑ r ∈ Finset.Icc 1 (2 * R), A r ≤
      (Real.pi * (P_len : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (P_len : ℝ) := by
    refine (multiplicative_large_sieve_Icc P0 P_len (2 * R) cP).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ k ∈ Finset.Ico P0 (P0 + P_len), ‖cP k‖ ^ 2
        ≤ ∑ _k ∈ Finset.Ico P0 (P0 + P_len), (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          have := hcP k; nlinarith [norm_nonneg (cP k)]
      _ = (P_len : ℝ) := by simp
  have hB_ls : ∑ r ∈ Finset.Icc 1 (2 * R), B r ≤
      (Real.pi * (M_len : ℝ) + ((2 * R : ℕ) : ℝ) ^ 2) * (M_len : ℝ) := by
    refine (multiplicative_large_sieve_Icc M0 M_len (2 * R) cM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ k ∈ Finset.Ico M0 (M0 + M_len), ‖cM k‖ ^ 2
        ≤ ∑ _k ∈ Finset.Ico M0 (M0 + M_len), (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          have := hcM k; nlinarith [norm_nonneg (cM k)]
      _ = (M_len : ℝ) := by simp
  have hsqrtA := (Real.sqrt_le_sqrt hA_ls).trans (sqrt_large_sieve_factor P_len R)
  have hsqrtB := (Real.sqrt_le_sqrt hB_ls).trans (sqrt_large_sieve_factor M_len R)
  calc _ ≤ (1 / (R : ℝ)) *
          (Real.sqrt (∑ r ∈ Finset.Icc 1 (2 * R), A r) *
            Real.sqrt (∑ r ∈ Finset.Icc 1 (2 * R), B r)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left
          ((Finset.sum_le_sum hinner_cs).trans houter_cs) (by positivity))
    _ ≤ (1 / (R : ℝ)) *
          (((2 * Real.sqrt (P_len : ℝ) + 2 * (R : ℝ)) * Real.sqrt (P_len : ℝ)) *
            ((2 * Real.sqrt (M_len : ℝ) + 2 * (R : ℝ)) * Real.sqrt (M_len : ℝ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hsqrtA hsqrtB (Real.sqrt_nonneg _) (by positivity)) (by positivity)
    _ = 4 * ((P_len : ℝ) * (M_len : ℝ) / (R : ℝ) +
          (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
          Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
          (R : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ))) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg P_len)]
        field_simp [hR_pos.ne']
        ring_nf
        rw [Real.sq_sqrt (Nat.cast_nonneg P_len), Real.sq_sqrt (Nat.cast_nonneg M_len)]
        ring

/-- Linear large sieve bound `∑_{r ≤ R_max} (1/φ(r)) ∑_{ψ prim} ‖B(ψ)‖`. -/
theorem large_sieve_linear_bound (R_max M0 M_len : ℕ) (hR : 1 ≤ R_max)
    (cM : ℕ → ℂ) (hcM : ∀ k, ‖cM k‖ ≤ 1) :
    ∑ r ∈ Finset.Icc 1 R_max, (1 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
        ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ≤
    Real.sqrt (Real.log (R_max : ℝ) + 1) *
      (2 * (M_len : ℝ) + (R_max : ℝ) * Real.sqrt (M_len : ℝ)) := by
  set B : ℕ → ℝ := fun r =>
    ((r : ℝ) / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
        ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ^ 2
  have hinner : ∀ r ∈ Finset.Icc 1 R_max,
      (1 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
          ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ≤
      Real.sqrt ((1 : ℝ) / (r : ℝ)) * Real.sqrt (B r) := by
    intro r hr
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have : NeZero r := ⟨by omega⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    have hphi_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      ((Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive)
      (fun _ => (1 : ℝ))
      (fun ψ => ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hcard_le : (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
        DirichletCharacter.IsPrimitive).card : ℝ) ≤ (Nat.totient r : ℝ) := by
      have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
          DirichletCharacter.IsPrimitive).card ≤ Fintype.card (DirichletCharacter ℂ r) :=
        Finset.card_filter_le _ _
      have h2 : Fintype.card (DirichletCharacter ℂ r) = Nat.totient r := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
      rw [h2] at h1
      exact_mod_cast h1
    have hB_nn : 0 ≤ B r := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hsq : ((1 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
          ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖) ^ 2 ≤
        (Real.sqrt ((1 : ℝ) / (r : ℝ)) * Real.sqrt (B r)) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hB_nn]
      dsimp only [B]
      have hsimp : (1 / (r : ℝ)) * (((r : ℝ) / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ^ 2) =
          (1 / (Nat.totient r : ℝ)) ^ 2 * ((Nat.totient r : ℝ) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ‖∑ m ∈ Finset.Ico M0 (M0 + M_len), cM m * ψ (m : ZMod r)‖ ^ 2) := by
        field_simp [hr_pos.ne', hphi_pos.ne']
      rw [hsimp]
      refine mul_le_mul_of_nonneg_left (hcs.trans ?_) (sq_nonneg _)
      exact mul_le_mul_of_nonneg_right hcard_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact le_of_sq_le_sq hsq (by positivity)
  have houter : ∑ r ∈ Finset.Icc 1 R_max, Real.sqrt ((1 : ℝ) / (r : ℝ)) * Real.sqrt (B r) ≤
      Real.sqrt (∑ r ∈ Finset.Icc 1 R_max, (1 : ℝ) / (r : ℝ)) *
        Real.sqrt (∑ r ∈ Finset.Icc 1 R_max, B r) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 R_max)
      (fun r => Real.sqrt ((1 : ℝ) / (r : ℝ))) (fun r => Real.sqrt (B r))
    have h1 : ∑ r ∈ Finset.Icc 1 R_max, Real.sqrt ((1 : ℝ) / (r : ℝ)) ^ 2 =
        ∑ r ∈ Finset.Icc 1 R_max, (1 : ℝ) / (r : ℝ) :=
      Finset.sum_congr rfl fun _ _ => Real.sq_sqrt (by positivity)
    have h2 : ∑ r ∈ Finset.Icc 1 R_max, Real.sqrt (B r) ^ 2 = ∑ r ∈ Finset.Icc 1 R_max, B r :=
      Finset.sum_congr rfl fun _ _ =>
        Real.sq_sqrt (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    rw [h1, h2] at hcs
    have hnn1 : 0 ≤ ∑ r ∈ Finset.Icc 1 R_max, (1 : ℝ) / (r : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ ∑ r ∈ Finset.Icc 1 R_max, B r :=
      Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    exact le_of_sq_le_sq (by rwa [mul_pow, Real.sq_sqrt hnn1, Real.sq_sqrt hnn2]) (by positivity)
  have hB_ls : ∑ r ∈ Finset.Icc 1 R_max, B r ≤
      (Real.pi * (M_len : ℝ) + (R_max : ℝ) ^ 2) * (M_len : ℝ) := by
    refine (multiplicative_large_sieve_Icc M0 M_len R_max cM).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ∑ k ∈ Finset.Ico M0 (M0 + M_len), ‖cM k‖ ^ 2
        ≤ ∑ _k ∈ Finset.Ico M0 (M0 + M_len), (1 : ℝ) := Finset.sum_le_sum fun k _ => by
          have := hcM k; nlinarith [norm_nonneg (cM k)]
      _ = (M_len : ℝ) := by simp
  have hsqrtB : Real.sqrt (∑ r ∈ Finset.Icc 1 R_max, B r) ≤
      2 * (M_len : ℝ) + (R_max : ℝ) * Real.sqrt (M_len : ℝ) := by
    have hpi : Real.pi ≤ 4 := Real.pi_lt_four.le
    have hle : (Real.pi * (M_len : ℝ) + (R_max : ℝ) ^ 2) * (M_len : ℝ) ≤
        (2 * (M_len : ℝ) + (R_max : ℝ) * Real.sqrt (M_len : ℝ)) ^ 2 := by
      have hsq : (2 * (M_len : ℝ) + (R_max : ℝ) * Real.sqrt (M_len : ℝ)) ^ 2 =
          4 * (M_len : ℝ) ^ 2 + 4 * (M_len : ℝ) * (R_max : ℝ) * Real.sqrt (M_len : ℝ) +
            (R_max : ℝ) ^ 2 * (M_len : ℝ) := by
        rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg M_len)]; ring
      rw [hsq]
      have hnn : 0 ≤ 4 * (M_len : ℝ) * (R_max : ℝ) * Real.sqrt (M_len : ℝ) := by positivity
      nlinarith [Nat.cast_nonneg (α := ℝ) M_len]
    exact (Real.sqrt_le_sqrt (hB_ls.trans hle)).trans_eq (Real.sqrt_sq (by positivity))
  have hharm := Real.sqrt_le_sqrt (sum_inv_Icc_le R_max hR)
  exact ((Finset.sum_le_sum hinner).trans houter).trans
    (mul_le_mul hharm hsqrtB (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-! ### 4. Case B: Large `M` box discrepancy via primitive characters + GRH + Large Sieve -/

private lemma sum_biUnion_le_sum {s : Finset ℕ} {g : ℕ → Finset ℕ} {f : ℕ → ℝ}
    (hf : ∀ x, 0 ≤ f x) :
    ∑ r ∈ s.biUnion g, f r ≤ ∑ t ∈ s, ∑ r ∈ g t, f r := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := f)
    have hi : 0 ≤ ∑ r ∈ g a ∩ s.biUnion g, f r := Finset.sum_nonneg fun r _ => hf r
    linarith

set_option maxHeartbeats 2400000 in
/-- Case B: Box AP discrepancy bound via primitive characters, GRH for `r ≤ R₀`, and
    `MultiplicativeLargeSieve` for `r > R₀` and the `p ∣ (q/r)` tail. -/
theorem box_discrepancy_caseB (C_p : ℝ) (hC_p : 0 < C_p)
    (hChar : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (L U : ℕ),
      χ ≠ 1 → 2 ≤ L → L ≤ U →
      ‖∑ p ∈ (Finset.Icc (L + 1) U).filter Nat.Prime, χ (p : ZMod q)‖ ≤
        C_p * (Nat.totient q : ℝ) * Real.sqrt (U : ℝ) * (Real.log (2 * (q : ℝ) * (U : ℝ))) ^ 2)
    (L U M_len Q R₀ : ℕ) (a : ℤ)
    (hL : 2 ≤ L) (hLU : L ≤ U) (hM1 : 1 ≤ M_len) (hQ : 2 ≤ Q) (hR₀ : 2 ≤ R₀)
    (M_set : Finset ℕ)
    (hM : M_set ⊆ (Finset.Icc 1 M_len).filter (fun m : ℕ => ∀ p ∈ m.primeFactors, p ≤ L)) :
    let P_set := (Finset.Icc (L + 1) U).filter Nat.Prime
    let B_img := (P_set ×ˢ M_set).image (fun pm => pm.1 * pm.2)
    let P_len := U - L
    ∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
      |((B_img.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((B_img.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
    16 * (Real.log (Q : ℝ) + 1) ^ 2 *
      (C_p * ((R₀ : ℝ) ^ 2) * (M_len : ℝ) * Real.sqrt (U : ℝ) *
          (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 +
        4 * (2 * Real.log (Q : ℝ) + 2) *
          ((P_len : ℝ) * (M_len : ℝ) / (R₀ : ℝ) +
            (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
            Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
            (Q : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ)))) +
    64 * ((P_len : ℝ) / (L : ℝ)) * (Real.log (Q : ℝ) + 1) ^ 2 *
      Real.sqrt (Real.log (Q : ℝ) + 1) *
      (2 * (M_len : ℝ) + ((Q : ℝ) / (L : ℝ)) * Real.sqrt (M_len : ℝ)) := by
  intro P_set B_img P_len
  have hQ1 : 1 ≤ Q := by omega
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by exact_mod_cast hQ1)
  have hinj : Set.InjOn (fun pm : ℕ × ℕ => pm.1 * pm.2)
      ((P_set ×ˢ M_set : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)) :=
    prod_injOn_of_smooth subset_rfl hM
  -- Step 1: Expand AP discrepancy into non-principal characters and pass to primitive characters
  have hstep1 : ∑ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
      |((B_img.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
        ((B_img.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
      ∑ r ∈ Finset.Icc 2 Q, ∑ k ∈ Finset.Icc 1 (Q / r),
        ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ‖∑ pm ∈ P_set ×ˢ M_set,
              (if Nat.Coprime pm.1 k then ψ (pm.1 : ZMod r) else 0) *
              (if Nat.Coprime pm.2 k then ψ (pm.2 : ZMod r) else 0)‖ := by
    have hper_q : ∀ q ∈ (Finset.Icc 1 Q).filter (fun q : ℕ => Nat.Coprime q (Int.natAbs a)),
        |((B_img.filter (fun n : ℕ => (q : ℤ) ∣ ((n : ℤ) - a))).card : ℝ) -
          ((B_img.filter (fun n : ℕ => Nat.Coprime n q)).card : ℝ) / (Nat.totient q : ℝ)| ≤
        ∑ r ∈ q.divisors.filter (2 ≤ ·),
          if hrdvd : r ∣ q then
            (1 / (Nat.totient q : ℝ)) *
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                ‖∑ pm ∈ P_set ×ˢ M_set,
                  (if Nat.Coprime pm.1 (q / r) then ψ (pm.1 : ZMod r) else 0) *
                  (if Nat.Coprime pm.2 (q / r) then ψ (pm.2 : ZMod r) else 0)‖
          else 0 := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq).1).1
      have hqcop : Nat.Coprime q (Int.natAbs a) := (Finset.mem_filter.mp hq).2
      have : NeZero q := ⟨by omega⟩
      have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [← Real.norm_eq_abs, ← Complex.norm_real, ap_discrepancy_eq_char_sum B_img q a hqcop,
        norm_mul, norm_inv, Complex.norm_natCast, ← one_div]
      calc (1 / (Nat.totient q : ℝ)) *
            ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
              χ ((a : ZMod q)⁻¹) * ∑ n ∈ B_img, χ (n : ZMod q)‖
          ≤ (1 / (Nat.totient q : ℝ)) *
              ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).filter (· ≠ 1),
                ‖∑ n ∈ B_img, χ (n : ZMod q)‖ := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun χ _ => ?_)
            rw [norm_mul]
            exact (mul_le_mul_of_nonneg_right (χ.norm_le_one _) (norm_nonneg _)).trans_eq (one_mul _)
        _ ≤ (1 / (Nat.totient q : ℝ)) *
              ∑ r ∈ q.divisors.filter (2 ≤ ·),
                if hrdvd : r ∣ q then
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                    ‖∑ n ∈ B_img, DirichletCharacter.changeLevel hrdvd ψ (n : ZMod q)‖
                else 0 :=
            mul_le_mul_of_nonneg_left
              (sum_nonprincipal_le_sum_primitive (fun χ => ‖∑ n ∈ B_img, χ (n : ZMod q)‖)
                (fun _ => norm_nonneg _)) (by positivity)
        _ = ∑ r ∈ q.divisors.filter (2 ≤ ·),
              if hrdvd : r ∣ q then
                (1 / (Nat.totient q : ℝ)) *
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                    ‖∑ pm ∈ P_set ×ˢ M_set,
                      (if Nat.Coprime pm.1 (q / r) then ψ (pm.1 : ZMod r) else 0) *
                      (if Nat.Coprime pm.2 (q / r) then ψ (pm.2 : ZMod r) else 0)‖
              else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r hr => ?_
            have hrdvd : r ∣ q := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hr).1
            simp only [hrdvd, dite_true]
            congr 1
            refine Finset.sum_congr rfl fun ψ _ => ?_
            congr 1
            rw [Finset.sum_image hinj]
            refine Finset.sum_congr rfl fun pm _ => ?_
            rw [Nat.cast_mul, map_mul, changeLevel_apply_nat hq1 hrdvd ψ pm.1,
              changeLevel_apply_nat hq1 hrdvd ψ pm.2]
    calc _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ q.divisors.filter (2 ≤ ·),
            if hrdvd : r ∣ q then
              (1 / (Nat.totient q : ℝ)) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ‖∑ pm ∈ P_set ×ˢ M_set,
                    (if Nat.Coprime pm.1 (q / r) then ψ (pm.1 : ZMod r) else 0) *
                    (if Nat.Coprime pm.2 (q / r) then ψ (pm.2 : ZMod r) else 0)‖
            else 0 :=
          (Finset.sum_le_sum hper_q).trans
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
              Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
      _ ≤ ∑ q ∈ Finset.Icc 1 Q, ∑ r ∈ q.divisors,
            if 2 ≤ r then
              ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient (q / r) : ℝ))) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ‖∑ pm ∈ P_set ×ˢ M_set,
                    (if Nat.Coprime pm.1 (q / r) then ψ (pm.1 : ZMod r) else 0) *
                    (if Nat.Coprime pm.2 (q / r) then ψ (pm.2 : ZMod r) else 0)‖
            else 0 := by
          refine Finset.sum_le_sum fun q hq => ?_
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun r hr => ?_
          have hrdvd : r ∣ q := Nat.dvd_of_mem_divisors hr
          have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
          by_cases hr2 : 2 ≤ r
          · simp only [hr2, hrdvd, ite_true, dite_true]
            refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ => norm_nonneg _)
            have hmul : r * (q / r) = q := Nat.mul_div_cancel' hrdvd
            have hkr_pos : 1 ≤ q / r := by
              have := Nat.div_pos (Nat.le_of_dvd (by omega) hrdvd) (by omega : 0 < r); omega
            have hsup : Nat.totient r * Nat.totient (q / r) ≤ Nat.totient q := by
              have h0 := Nat.totient_super_multiplicative r (q / r)
              rwa [hmul] at h0
            have hsupR : (Nat.totient r : ℝ) * (Nat.totient (q / r) : ℝ) ≤ (Nat.totient q : ℝ) := by
              exact_mod_cast hsup
            have hphi_prod_pos : 0 < (Nat.totient r : ℝ) * (Nat.totient (q / r) : ℝ) :=
              mul_pos (by exact_mod_cast Nat.totient_pos.mpr (by omega))
                (by exact_mod_cast Nat.totient_pos.mpr (by omega))
            rw [one_div_mul_one_div]
            exact one_div_le_one_div_of_le hphi_prod_pos hsupR
          · simp [hr2]
      _ = ∑ r ∈ Finset.Icc 1 Q, ∑ k ∈ Finset.Icc 1 (Q / r),
            if 2 ≤ r then
              ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ‖∑ pm ∈ P_set ×ˢ M_set,
                    (if Nat.Coprime pm.1 k then ψ (pm.1 : ZMod r) else 0) *
                    (if Nat.Coprime pm.2 k then ψ (pm.2 : ZMod r) else 0)‖
            else 0 :=
          sum_Icc_divisors_eq Q (fun r k =>
            if 2 ≤ r then
              ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ‖∑ pm ∈ P_set ×ˢ M_set,
                    (if Nat.Coprime pm.1 k then ψ (pm.1 : ZMod r) else 0) *
                    (if Nat.Coprime pm.2 k then ψ (pm.2 : ZMod r) else 0)‖
            else 0)
      _ = ∑ r ∈ Finset.Icc 2 Q, ∑ k ∈ Finset.Icc 1 (Q / r),
            ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                ‖∑ pm ∈ P_set ×ˢ M_set,
                  (if Nat.Coprime pm.1 k then ψ (pm.1 : ZMod r) else 0) *
                  (if Nat.Coprime pm.2 k then ψ (pm.2 : ZMod r) else 0)‖ := by
          have hsub : Finset.Icc 1 Q = insert 1 (Finset.Icc 2 Q) := by
            ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, Finset.sum_insert (by simp)]
          simp only [show ¬ (2 ≤ 1) by omega, ite_false, Finset.sum_const_zero, zero_add]
          refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun k _ => ?_
          have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
          simp [hr2]
  -- Step 2: Split each character sum via 1_{(p,k)=1} = 1 - 1_{p|k} and Mobius on (m, k)=1
  let A_sum : ∀ {r : ℕ}, DirichletCharacter ℂ r → ℂ := fun ψ =>
    ∑ p ∈ P_set, ψ (p : ZMod _)
  let B_sum : ∀ {r : ℕ}, ℕ → DirichletCharacter ℂ r → ℂ := fun d ψ =>
    ∑ m ∈ M_set.filter (fun m : ℕ => d ∣ m), ψ (m : ZMod _)
  have hsplit_pm : ∀ (r k : ℕ) (ψ : DirichletCharacter ℂ r), 1 ≤ k →
      ‖∑ pm ∈ P_set ×ˢ M_set,
          (if Nat.Coprime pm.1 k then ψ (pm.1 : ZMod r) else 0) *
          (if Nat.Coprime pm.2 k then ψ (pm.2 : ZMod r) else 0)‖ ≤
      (∑ d ∈ k.divisors, ‖A_sum ψ‖ * ‖B_sum d ψ‖) +
      (∑ p ∈ P_set.filter (fun p : ℕ => p ∣ k), ∑ d ∈ k.divisors, ‖B_sum d ψ‖) := by
    intro r k ψ hk
    have hfact : ∑ pm ∈ P_set ×ˢ M_set,
          (if Nat.Coprime pm.1 k then ψ (pm.1 : ZMod r) else 0) *
          (if Nat.Coprime pm.2 k then ψ (pm.2 : ZMod r) else 0) =
        (∑ p ∈ P_set, if Nat.Coprime p k then ψ (p : ZMod r) else 0) *
        (∑ m ∈ M_set, if Nat.Coprime m k then ψ (m : ZMod r) else 0) := by
      rw [Finset.sum_product]
      dsimp only
      trans ∑ x ∈ P_set, (if Nat.Coprime x k then ψ (x : ZMod r) else 0) *
          ∑ y ∈ M_set, if Nat.Coprime y k then ψ (y : ZMod r) else 0
      · exact Finset.sum_congr rfl fun x _ => by rw [Finset.mul_sum]
      · rw [Finset.sum_mul]
    rw [hfact]
    have hP_split : (∑ p ∈ P_set, if Nat.Coprime p k then ψ (p : ZMod r) else 0) =
        A_sum ψ - ∑ p ∈ P_set.filter (fun p : ℕ => p ∣ k), ψ (p : ZMod r) := by
      dsimp only [A_sum]
      have hpart : ∑ p ∈ P_set, ψ (p : ZMod r) =
          (∑ p ∈ P_set.filter (fun p : ℕ => p ∣ k), ψ (p : ZMod r)) +
          ∑ p ∈ P_set.filter (fun p : ℕ => ¬ p ∣ k), ψ (p : ZMod r) :=
        (Finset.sum_filter_add_sum_filter_not P_set (fun p : ℕ => p ∣ k) _).symm
      have hcop_eq : (∑ p ∈ P_set, if Nat.Coprime p k then ψ (p : ZMod r) else 0) =
          ∑ p ∈ P_set.filter (fun p : ℕ => ¬ p ∣ k), ψ (p : ZMod r) := by
        symm
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p hp => ?_
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        simp only [hpr.coprime_iff_not_dvd]
      rw [hcop_eq, hpart]; ring
    have hM_split : (∑ m ∈ M_set, if Nat.Coprime m k then ψ (m : ZMod r) else 0) =
        ∑ d ∈ k.divisors, ((moebius d : ℤ) : ℂ) * B_sum d ψ := by
      have h1 : (∑ m ∈ M_set, if Nat.Coprime m k then ψ (m : ZMod r) else 0) =
          ∑ m ∈ M_set, ∑ d ∈ k.divisors, (if d ∣ m then ((moebius d : ℤ) : ℂ) else 0) * ψ (m : ZMod r) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp (hM hm)).1).1
        rw [← Finset.sum_mul, ← coprime_indicator_eq_sum_moebius m k hm1 hk]
        split_ifs <;> simp
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp only [B_sum]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => by split_ifs <;> simp
    have hmu_le : ∀ d : ℕ, ‖((moebius d : ℤ) : ℂ)‖ ≤ 1 := fun d => by
      rw [Complex.norm_intCast]
      have h1 := abs_moebius_le_one (n := d)
      exact_mod_cast h1
    rw [hP_split, hM_split, sub_mul]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [← mul_assoc, norm_mul, norm_mul]
      calc ‖A_sum ψ‖ * ‖((moebius d : ℤ) : ℂ)‖ * ‖B_sum d ψ‖
          ≤ ‖A_sum ψ‖ * 1 * ‖B_sum d ψ‖ := by gcongr; exact hmu_le d
        _ = ‖A_sum ψ‖ * ‖B_sum d ψ‖ := by ring
    · rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
      rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
      rw [← mul_assoc, norm_mul, norm_mul]
      calc ‖ψ (p : ZMod r)‖ * ‖((moebius d : ℤ) : ℂ)‖ * ‖B_sum d ψ‖
          ≤ 1 * 1 * ‖B_sum d ψ‖ := by
            have h1 := ψ.norm_le_one (p : ZMod r)
            have h2 := hmu_le d
            have h3 : ‖ψ (p : ZMod r)‖ * ‖((moebius d : ℤ) : ℂ)‖ ≤ 1 * 1 :=
              mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            exact mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
        _ = ‖B_sum d ψ‖ := by ring
  -- Step 3: Bound the main sum S_main (fixed d, summed over r ∈ [2, Q])
  have hB_bound_fixed_d : ∀ d : ℕ,
      ∑ r ∈ Finset.Icc 2 Q, (1 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
          ‖A_sum ψ‖ * ‖B_sum d ψ‖ ≤
      C_p * ((R₀ : ℝ) ^ 2) * (M_len : ℝ) * Real.sqrt (U : ℝ) *
          (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 +
        4 * (2 * Real.log (Q : ℝ) + 2) *
          ((P_len : ℝ) * (M_len : ℝ) / (R₀ : ℝ) +
            (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
            Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
            (Q : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ))) := by
    intro d
    set F_r : ℕ → ℝ := fun r => (1 / (Nat.totient r : ℝ)) *
      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
        ‖A_sum ψ‖ * ‖B_sum d ψ‖
    have hF_nn : ∀ r, 0 ≤ F_r r := fun r =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    -- Split Icc 2 Q into r ≤ min Q R₀ and R₀ < r ≤ Q
    have hsplit_r : ∑ r ∈ Finset.Icc 2 Q, F_r r =
        (∑ r ∈ Finset.Icc 2 (min Q R₀), F_r r) +
        (∑ r ∈ Finset.Icc (R₀ + 1) Q, F_r r) := by
      have hdisj : Disjoint (Finset.Icc 2 (min Q R₀)) (Finset.Icc (R₀ + 1) Q) := by
        rw [Finset.disjoint_left]; intro r hr1 hr2
        have := (Finset.mem_Icc.mp hr1).2
        have := (Finset.mem_Icc.mp hr2).1
        omega
      have hunion : Finset.Icc 2 Q = Finset.Icc 2 (min Q R₀) ∪ Finset.Icc (R₀ + 1) Q := by
        ext r; simp only [Finset.mem_union, Finset.mem_Icc]; omega
      rw [hunion, Finset.sum_union hdisj]
    rw [hsplit_r]
    refine add_le_add ?_ ?_
    · -- Small r ≤ R₀: GRH character sum bound on A_sum, trivial M_len bound on B_sum
      have hsmall_term : ∀ r ∈ Finset.Icc 2 (min Q R₀),
          F_r r ≤ C_p * (R₀ : ℝ) * (M_len : ℝ) * Real.sqrt (U : ℝ) *
            (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 := by
        intro r hr
        have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrQ : r ≤ Q := le_trans (Finset.mem_Icc.mp hr).2 (min_le_left _ _)
        have hrR₀ : r ≤ R₀ := le_trans (Finset.mem_Icc.mp hr).2 (min_le_right _ _)
        have : NeZero r := ⟨by omega⟩
        have hphi_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (by omega)
        have hphi_le : (Nat.totient r : ℝ) ≤ (R₀ : ℝ) := by
          exact_mod_cast (Nat.totient_le r).trans hrR₀
        have hB_triv : ∀ ψ : DirichletCharacter ℂ r, ‖B_sum d ψ‖ ≤ (M_len : ℝ) := fun ψ => by
          calc ‖B_sum d ψ‖ ≤ ∑ m ∈ M_set.filter (fun m : ℕ => d ∣ m), ‖ψ (m : ZMod r)‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _m ∈ M_set.filter (fun m : ℕ => d ∣ m), (1 : ℝ) :=
                Finset.sum_le_sum fun m _ => ψ.norm_le_one _
            _ = ((M_set.filter (fun m : ℕ => d ∣ m)).card : ℝ) := by simp
            _ ≤ (M_len : ℝ) := by
                have hsub : M_set.filter (fun m : ℕ => d ∣ m) ⊆ Finset.Icc 1 M_len :=
                  (Finset.filter_subset _ _).trans (hM.trans (Finset.filter_subset _ _))
                have hcard := Finset.card_le_card hsub
                simp only [Nat.card_Icc, Nat.add_sub_cancel] at hcard
                exact_mod_cast hcard
        have hA_grh : ∀ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            DirichletCharacter.IsPrimitive,
            ‖A_sum ψ‖ ≤ C_p * (Nat.totient r : ℝ) * Real.sqrt (U : ℝ) *
              (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 := by
          intro ψ hψ
          have hprim : ψ.IsPrimitive := (Finset.mem_filter.mp hψ).2
          have hne1 : ψ ≠ 1 := by
            intro h1; subst h1
            have hc : (1 : DirichletCharacter ℂ r).conductor = 1 :=
              DirichletCharacter.conductor_one
            have hp : (1 : DirichletCharacter ℂ r).conductor = r :=
              (DirichletCharacter.isPrimitive_def _).mp hprim
            omega
          have h0 := hChar r ψ L U hne1 hL hLU
          have hlog_le : Real.log (2 * (r : ℝ) * (U : ℝ)) ≤ Real.log (2 * (Q : ℝ) * (U : ℝ)) := by
            have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
            have hU_pos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
            have hrQ' : (r : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hrQ
            exact Real.log_le_log (by positivity) (by nlinarith)
          have hlog_nn : 0 ≤ Real.log (2 * (r : ℝ) * (U : ℝ)) :=
            Real.log_nonneg (by
              have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr2
              have : (2 : ℝ) ≤ (U : ℝ) := by exact_mod_cast (show 2 ≤ U by omega)
              nlinarith)
          exact h0.trans (by gcongr)
        have hcard_prim : (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
            DirichletCharacter.IsPrimitive).card : ℝ) ≤ (Nat.totient r : ℝ) := by
          have h1 := Finset.card_filter_le (Finset.univ : Finset (DirichletCharacter ℂ r))
            DirichletCharacter.IsPrimitive
          have h2 : Fintype.card (DirichletCharacter ℂ r) = Nat.totient r := by
            simpa only [Nat.card_eq_fintype_card] using
              DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ r
          rw [Finset.card_univ, h2] at h1; exact_mod_cast h1
        dsimp only [F_r]
        calc (1 / (Nat.totient r : ℝ)) *
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                ‖A_sum ψ‖ * ‖B_sum d ψ‖
            ≤ (1 / (Nat.totient r : ℝ)) *
                ∑ _ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  (C_p * (Nat.totient r : ℝ) * Real.sqrt (U : ℝ) *
                    (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 * (M_len : ℝ)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ψ hψ => ?_) (by positivity)
              exact mul_le_mul (hA_grh ψ hψ) (hB_triv ψ) (norm_nonneg _) (by positivity)
          _ = (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                DirichletCharacter.IsPrimitive).card : ℝ) *
                (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 * (M_len : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              field_simp [hphi_pos.ne']
          _ ≤ (R₀ : ℝ) *
                (C_p * Real.sqrt (U : ℝ) * (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 * (M_len : ℝ)) := by
              have hle : (((Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                  DirichletCharacter.IsPrimitive).card : ℝ) ≤ (R₀ : ℝ) := hcard_prim.trans hphi_le
              exact mul_le_mul_of_nonneg_right hle (by positivity)
          _ = C_p * (R₀ : ℝ) * (M_len : ℝ) * Real.sqrt (U : ℝ) *
                (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 := by ring
      calc ∑ r ∈ Finset.Icc 2 (min Q R₀), F_r r
          ≤ ∑ _r ∈ Finset.Icc 2 (min Q R₀),
              (C_p * (R₀ : ℝ) * (M_len : ℝ) * Real.sqrt (U : ℝ) *
                (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2) := Finset.sum_le_sum hsmall_term
        _ = ((Finset.Icc 2 (min Q R₀)).card : ℝ) *
              (C_p * (R₀ : ℝ) * (M_len : ℝ) * Real.sqrt (U : ℝ) *
                (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2) := by simp
        _ ≤ (R₀ : ℝ) *
              (C_p * (R₀ : ℝ) * (M_len : ℝ) * Real.sqrt (U : ℝ) *
                (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2) := by
            have hc : ((Finset.Icc 2 (min Q R₀)).card : ℝ) ≤ (R₀ : ℝ) := by
              have : (Finset.Icc 2 (min Q R₀)).card ≤ R₀ := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
            exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = C_p * ((R₀ : ℝ) ^ 2) * (M_len : ℝ) * Real.sqrt (U : ℝ) *
              (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 := by ring
    · -- Large r ∈ (R₀, Q]: dyadic decomposition + large_sieve_bilinear_dyadic
      set T_dyad := Nat.log 2 Q + 1
      have hcover : Finset.Icc (R₀ + 1) Q ⊆
          (Finset.range T_dyad).biUnion (fun t =>
            Finset.Icc (min Q (R₀ * 2 ^ t) + 1) (min Q (2 * (min Q (R₀ * 2 ^ t))))) := by
        intro r hr
        have hr1 : R₀ + 1 ≤ r := (Finset.mem_Icc.mp hr).1
        have hrQ : r ≤ Q := (Finset.mem_Icc.mp hr).2
        let t := Nat.log 2 ((r - 1) / R₀)
        have hpos_div : 1 ≤ (r - 1) / R₀ := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have h2t_le : 2 ^ t ≤ (r - 1) / R₀ := Nat.pow_log_le_self 2 (by omega)
        have hlt_2t1 : (r - 1) / R₀ < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have hR2t_lt : R₀ * 2 ^ t < r := by
          have h1 := (Nat.le_div_iff_mul_le (by omega : 0 < R₀)).mp h2t_le
          rw [mul_comm] at h1
          omega
        have hr_le_2 : r ≤ 2 * (R₀ * 2 ^ t) := by
          have h2 : r - 1 < 2 ^ (t + 1) * R₀ :=
            (Nat.div_lt_iff_lt_mul (by omega : 0 < R₀)).mp hlt_2t1
          have h3 : 2 ^ (t + 1) * R₀ = 2 * (R₀ * 2 ^ t) := by rw [pow_succ]; ring
          omega
        have ht_lt : t < T_dyad := by
          have hleQ : (r - 1) / R₀ ≤ Q := (Nat.div_le_self _ _).trans (by omega)
          have hlogle : t ≤ Nat.log 2 Q := Nat.log_mono_right hleQ
          omega
        refine Finset.mem_biUnion.mpr ⟨t, Finset.mem_range.mpr ht_lt, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
        · have hmin : min Q (R₀ * 2 ^ t) = R₀ * 2 ^ t := min_eq_right (by omega)
          rw [hmin]; omega
        · have hmin : min Q (R₀ * 2 ^ t) = R₀ * 2 ^ t := min_eq_right (by omega)
          rw [hmin]; exact le_min hrQ hr_le_2
      let cP : ℕ → ℂ := fun p => if p ∈ P_set then 1 else 0
      let cM : ℕ → ℂ := fun m => if m ∈ M_set.filter (fun m : ℕ => d ∣ m) then 1 else 0
      have hcP : ∀ k, ‖cP k‖ ≤ 1 := fun k => by dsimp only [cP]; split_ifs <;> simp
      have hcM : ∀ k, ‖cM k‖ ≤ 1 := fun k => by dsimp only [cM]; split_ifs <;> simp
      have hA_eq : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r),
          A_sum ψ = ∑ p ∈ Finset.Ico (L + 1) ((L + 1) + P_len), cP p * ψ (p : ZMod r) := by
        intro r ψ
        have hIco : Finset.Ico (L + 1) ((L + 1) + P_len) = Finset.Icc (L + 1) U := by
          ext p; simp only [P_len, Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIco]
        dsimp only [A_sum, cP]
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p; simp only [P_set, Finset.mem_filter]; tauto
      have hB_eq : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r),
          B_sum d ψ = ∑ m ∈ Finset.Ico 1 (1 + M_len), cM m * ψ (m : ZMod r) := by
        intro r ψ
        have hIco : Finset.Ico 1 (1 + M_len) = Finset.Icc 1 M_len := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIco]
        dsimp only [B_sum, cM]
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        have hsub : M_set.filter (fun m : ℕ => d ∣ m) ⊆ Finset.Icc 1 M_len :=
          (Finset.filter_subset _ _).trans (hM.trans (Finset.filter_subset _ _))
        ext m; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hsub (Finset.mem_filter.mpr h), h⟩, fun h => h.2⟩
      have hblock : ∀ t ∈ Finset.range T_dyad,
          ∑ r ∈ Finset.Icc (min Q (R₀ * 2 ^ t) + 1) (min Q (2 * min Q (R₀ * 2 ^ t))), F_r r ≤
          4 * ((P_len : ℝ) * (M_len : ℝ) / (R₀ : ℝ) +
            (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
            Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
            (Q : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ))) := by
        intro t _
        set R := min Q (R₀ * 2 ^ t)
        by_cases hRQ : Q ≤ R₀ * 2 ^ t
        · have hR_eq : R = Q := min_eq_left hRQ
          have hemp : Finset.Icc (R + 1) (min Q (2 * R)) = ∅ := by
            rw [hR_eq, Finset.Icc_eq_empty]; omega
          rw [hemp, Finset.sum_empty]
          positivity
        · have hR_eq : R = R₀ * 2 ^ t := min_eq_right (le_of_not_ge hRQ)
          have hR_le_Q : R ≤ Q := min_le_left _ _
          have hR_ge_R₀ : R₀ ≤ R := by
            rw [hR_eq]
            exact Nat.le_mul_of_pos_right R₀ (pow_pos (by norm_num) t)
          have hR1 : 1 ≤ R := by omega
          have hsub_R : Finset.Icc (R + 1) (min Q (2 * R)) ⊆ Finset.Icc (R + 1) (2 * R) :=
            Finset.Icc_subset_Icc_right (min_le_right _ _)
          have hls := large_sieve_bilinear_dyadic R (L + 1) P_len 1 M_len hR1 cP cM hcP hcM
          have hEqF : ∑ r ∈ Finset.Icc (R + 1) (2 * R), F_r r =
              ∑ r ∈ Finset.Icc (R + 1) (2 * R), (1 / (Nat.totient r : ℝ)) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ‖∑ p ∈ Finset.Ico (L + 1) ((L + 1) + P_len), cP p * ψ (p : ZMod r)‖ *
                  ‖∑ m ∈ Finset.Ico 1 (1 + M_len), cM m * ψ (m : ZMod r)‖ := by
            refine Finset.sum_congr rfl fun r _ => ?_
            dsimp only [F_r]
            congr 1
            refine Finset.sum_congr rfl fun ψ _ => by rw [hA_eq r ψ, hB_eq r ψ]
          have hmono : 4 * ((P_len : ℝ) * (M_len : ℝ) / (R : ℝ) +
                (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
                Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
                (R : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ))) ≤
              4 * ((P_len : ℝ) * (M_len : ℝ) / (R₀ : ℝ) +
                (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
                Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
                (Q : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ))) := by
            have h1 : (P_len : ℝ) * (M_len : ℝ) / (R : ℝ) ≤ (P_len : ℝ) * (M_len : ℝ) / (R₀ : ℝ) :=
              div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (show 0 < R₀ by omega))
                (by exact_mod_cast hR_ge_R₀)
            have h2 : (R : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ)) ≤
                (Q : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hR_le_Q) (Real.sqrt_nonneg _)
            linarith
          calc ∑ r ∈ Finset.Icc (R + 1) (min Q (2 * R)), F_r r
              ≤ ∑ r ∈ Finset.Icc (R + 1) (2 * R), F_r r :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_R (fun r _ _ => hF_nn r)
            _ ≤ _ := (le_of_eq hEqF).trans (hls.trans hmono)
      have hT_le : (T_dyad : ℝ) ≤ 2 * Real.log (Q : ℝ) + 2 := by
        have hpow : (2 : ℝ) ^ (Nat.log 2 Q) ≤ (Q : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (by omega : Q ≠ 0)
        have hlog := Real.log_le_log (by positivity) hpow
        rw [Real.log_pow] at hlog
        have hl2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        have hnat : (T_dyad : ℝ) = (Nat.log 2 Q : ℝ) + 1 := by simp [T_dyad]
        nlinarith
      calc ∑ r ∈ Finset.Icc (R₀ + 1) Q, F_r r
          ≤ ∑ r ∈ (Finset.range T_dyad).biUnion (fun t =>
              Finset.Icc (min Q (R₀ * 2 ^ t) + 1) (min Q (2 * (min Q (R₀ * 2 ^ t))))), F_r r :=
            Finset.sum_le_sum_of_subset_of_nonneg hcover (fun r _ _ => hF_nn r)
        _ ≤ ∑ t ∈ Finset.range T_dyad,
              ∑ r ∈ Finset.Icc (min Q (R₀ * 2 ^ t) + 1) (min Q (2 * (min Q (R₀ * 2 ^ t)))), F_r r :=
            sum_biUnion_le_sum hF_nn
        _ ≤ ∑ _t ∈ Finset.range T_dyad,
              (4 * ((P_len : ℝ) * (M_len : ℝ) / (R₀ : ℝ) +
                (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
                Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
                (Q : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ)))) :=
            Finset.sum_le_sum hblock
        _ = (T_dyad : ℝ) *
              (4 * ((P_len : ℝ) * (M_len : ℝ) / (R₀ : ℝ) +
                (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
                Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
                (Q : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ)))) := by simp
        _ ≤ 4 * (2 * Real.log (Q : ℝ) + 2) *
              ((P_len : ℝ) * (M_len : ℝ) / (R₀ : ℝ) +
                (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
                Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
                (Q : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ))) := by
            have hnn : 0 ≤ (P_len : ℝ) * (M_len : ℝ) / (R₀ : ℝ) +
                (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
                Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
                (Q : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ)) := by positivity
            nlinarith
  -- Step 4: Bound the divisible-p sum S_div (fixed d, summed over r ≤ Q / L)
  have hB_lin_fixed_d : ∀ d : ℕ,
      ∑ r ∈ Finset.Icc 2 (Q / L), (1 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
          ‖B_sum d ψ‖ ≤
      Real.sqrt (Real.log (Q : ℝ) + 1) *
        (2 * (M_len : ℝ) + ((Q : ℝ) / (L : ℝ)) * Real.sqrt (M_len : ℝ)) := by
    intro d
    by_cases hQL : Q / L < 2
    · have hemp : Finset.Icc 2 (Q / L) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.sum_empty]; positivity
    · have hQL1 : 1 ≤ Q / L := by omega
      let cM : ℕ → ℂ := fun m => if m ∈ M_set.filter (fun m : ℕ => d ∣ m) then 1 else 0
      have hcM : ∀ k, ‖cM k‖ ≤ 1 := fun k => by dsimp only [cM]; split_ifs <;> simp
      have hB_eq : ∀ (r : ℕ) (ψ : DirichletCharacter ℂ r),
          B_sum d ψ = ∑ m ∈ Finset.Ico 1 (1 + M_len), cM m * ψ (m : ZMod r) := by
        intro r ψ
        have hIco : Finset.Ico 1 (1 + M_len) = Finset.Icc 1 M_len := by
          ext m; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
        rw [hIco]
        dsimp only [B_sum, cM]
        simp only [ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        have hsub : M_set.filter (fun m : ℕ => d ∣ m) ⊆ Finset.Icc 1 M_len :=
          (Finset.filter_subset _ _).trans (hM.trans (Finset.filter_subset _ _))
        ext m; simp only [Finset.mem_filter]
        exact ⟨fun h => ⟨hsub (Finset.mem_filter.mpr h), h⟩, fun h => h.2⟩
      have hlin := large_sieve_linear_bound (Q / L) 1 M_len hQL1 cM hcM
      have hsub : Finset.Icc 2 (Q / L) ⊆ Finset.Icc 1 (Q / L) :=
        Finset.Icc_subset_Icc_left (by omega)
      have hstep : ∑ r ∈ Finset.Icc 2 (Q / L), (1 / (Nat.totient r : ℝ)) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ‖B_sum d ψ‖ ≤
          Real.sqrt (Real.log ((Q / L : ℕ) : ℝ) + 1) *
            (2 * (M_len : ℝ) + ((Q / L : ℕ) : ℝ) * Real.sqrt (M_len : ℝ)) := by
        calc _ ≤ ∑ r ∈ Finset.Icc 1 (Q / L), (1 / (Nat.totient r : ℝ)) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ‖B_sum d ψ‖ :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
          _ = ∑ r ∈ Finset.Icc 1 (Q / L), (1 / (Nat.totient r : ℝ)) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ‖∑ m ∈ Finset.Ico 1 (1 + M_len), cM m * ψ (m : ZMod r)‖ := by
              refine Finset.sum_congr rfl fun r _ => by
                congr 1; refine Finset.sum_congr rfl fun ψ _ => by rw [hB_eq r ψ]
          _ ≤ _ := hlin
      have hlog_le : Real.log ((Q / L : ℕ) : ℝ) ≤ Real.log (Q : ℝ) :=
        Real.log_le_log (by exact_mod_cast (show 0 < Q / L by omega))
          (by exact_mod_cast Nat.div_le_self Q L)
      have hdiv_le : ((Q / L : ℕ) : ℝ) ≤ (Q : ℝ) / (L : ℝ) := Nat.cast_div_le
      exact hstep.trans (mul_le_mul (Real.sqrt_le_sqrt (by linarith))
        (by gcongr) (by positivity) (Real.sqrt_nonneg _))
  -- Step 5: Assemble main sum + div sum by swapping k, d, p
  set M_bd := C_p * ((R₀ : ℝ) ^ 2) * (M_len : ℝ) * Real.sqrt (U : ℝ) *
        (Real.log (2 * (Q : ℝ) * (U : ℝ))) ^ 2 +
      4 * (2 * Real.log (Q : ℝ) + 2) *
        ((P_len : ℝ) * (M_len : ℝ) / (R₀ : ℝ) +
          (P_len : ℝ) * Real.sqrt (M_len : ℝ) +
          Real.sqrt (P_len : ℝ) * (M_len : ℝ) +
          (Q : ℝ) * Real.sqrt ((P_len : ℝ) * (M_len : ℝ)))
  set D_bd := Real.sqrt (Real.log (Q : ℝ) + 1) *
      (2 * (M_len : ℝ) + ((Q : ℝ) / (L : ℝ)) * Real.sqrt (M_len : ℝ))
  have hM_bd_nn : 0 ≤ M_bd := by positivity
  have hD_bd_nn : 0 ≤ D_bd := by positivity
  have hinv_phi := sum_inv_totient_Icc_le Q hQ1
  -- Main part after applying hsplit_pm
  have hmain_part :
      ∑ r ∈ Finset.Icc 2 Q, ∑ k ∈ Finset.Icc 1 (Q / r),
        ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ∑ d ∈ k.divisors, ‖A_sum ψ‖ * ‖B_sum d ψ‖ ≤
      16 * (Real.log (Q : ℝ) + 1) ^ 2 * M_bd := by
    have h1 : ∀ r ∈ Finset.Icc 2 Q,
        ∑ k ∈ Finset.Icc 1 (Q / r),
          ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
              ∑ d ∈ k.divisors, ‖A_sum ψ‖ * ‖B_sum d ψ‖ ≤
        ∑ d ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 Q,
          ((1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient s : ℝ))) *
            ((1 / (Nat.totient r : ℝ)) *
              ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                ‖A_sum ψ‖ * ‖B_sum d ψ‖) := by
      intro r hr
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      set G : ℕ → ℝ := fun d => (1 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
          ‖A_sum ψ‖ * ‖B_sum d ψ‖
      have hG_nn : ∀ d, 0 ≤ G d := fun d =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
      calc ∑ k ∈ Finset.Icc 1 (Q / r),
              ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ∑ d ∈ k.divisors, ‖A_sum ψ‖ * ‖B_sum d ψ‖
          = ∑ k ∈ Finset.Icc 1 (Q / r), ∑ d ∈ k.divisors, (1 / (Nat.totient k : ℝ)) * G d := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => by dsimp only [G]; ring
        _ ≤ ∑ k ∈ Finset.Icc 1 Q, ∑ d ∈ k.divisors,
              ((1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient (k / d) : ℝ))) * G d := by
            refine (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self Q r))
              (fun _ _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (hG_nn _))).trans
              (Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun d hd => ?_)
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            have hdvd : d ∣ k := Nat.dvd_of_mem_divisors hd
            have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by omega)
            have hkd1 : 1 ≤ k / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
            have hsup : (Nat.totient d : ℝ) * (Nat.totient (k / d) : ℝ) ≤ (Nat.totient k : ℝ) := by
              have h0 := Nat.totient_super_multiplicative d (k / d)
              rw [Nat.mul_div_cancel' hdvd] at h0
              exact_mod_cast h0
            have hpos : 0 < (Nat.totient d : ℝ) * (Nat.totient (k / d) : ℝ) :=
              mul_pos (by exact_mod_cast Nat.totient_pos.mpr (by omega))
                (by exact_mod_cast Nat.totient_pos.mpr (by omega))
            rw [one_div_mul_one_div]
            exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hpos hsup) (hG_nn d)
        _ = ∑ d ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 (Q / d),
              ((1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient s : ℝ))) * G d :=
            sum_Icc_divisors_eq Q (fun d s =>
              ((1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient s : ℝ))) * G d)
        _ ≤ ∑ d ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 Q,
              ((1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient s : ℝ))) * G d :=
            Finset.sum_le_sum fun d _ => Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.Icc_subset_Icc_right (Nat.div_le_self Q d))
              (fun _ _ _ => mul_nonneg (by positivity) (hG_nn d))
    calc _ ≤ ∑ r ∈ Finset.Icc 2 Q, ∑ d ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 Q,
            ((1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient s : ℝ))) *
              ((1 / (Nat.totient r : ℝ)) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ‖A_sum ψ‖ * ‖B_sum d ψ‖) := Finset.sum_le_sum h1
      _ = ∑ d ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 Q,
            ((1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient s : ℝ))) *
              ∑ r ∈ Finset.Icc 2 Q, (1 / (Nat.totient r : ℝ)) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ‖A_sum ψ‖ * ‖B_sum d ψ‖ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
      _ ≤ ∑ d ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 Q,
            ((1 / (Nat.totient d : ℝ)) * (1 / (Nat.totient s : ℝ))) * M_bd :=
          Finset.sum_le_sum fun d _ => Finset.sum_le_sum fun s _ =>
            mul_le_mul_of_nonneg_left (hB_bound_fixed_d d) (by positivity)
      _ = (∑ d ∈ Finset.Icc 1 Q, (1 / (Nat.totient d : ℝ))) *
            (∑ s ∈ Finset.Icc 1 Q, (1 / (Nat.totient s : ℝ))) * M_bd := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (4 * (Real.log (Q : ℝ) + 1)) * (4 * (Real.log (Q : ℝ) + 1)) * M_bd := by
          have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 Q, (1 / (Nat.totient d : ℝ)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hsq := mul_le_mul hinv_phi hinv_phi hnn (by positivity)
          exact mul_le_mul_of_nonneg_right hsq hM_bd_nn
      _ = 16 * (Real.log (Q : ℝ) + 1) ^ 2 * M_bd := by ring
  -- Divisible-p part after applying hsplit_pm
  have hdiv_part :
      ∑ r ∈ Finset.Icc 2 Q, ∑ k ∈ Finset.Icc 1 (Q / r),
        ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ∑ p ∈ P_set.filter (fun p : ℕ => p ∣ k), ∑ d ∈ k.divisors, ‖B_sum d ψ‖ ≤
      64 * ((P_len : ℝ) / (L : ℝ)) * (Real.log (Q : ℝ) + 1) ^ 2 * D_bd := by
    have hdiv_pk : ∀ (p k' : ℕ), p.Prime → 1 ≤ k' →
        (p * k').divisors ⊆ k'.divisors ∪ k'.divisors.image (fun d => p * d) := by
      intro p k' hp hk' d hd
      have hdk : d ∣ p * k' := Nat.dvd_of_mem_divisors hd
      by_cases hpd : p ∣ d
      · obtain ⟨d₁, rfl⟩ := hpd
        have hd₁k : d₁ ∣ k' := (mul_dvd_mul_iff_left hp.ne_zero).mp hdk
        exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨d₁, Nat.mem_divisors.mpr ⟨hd₁k, by omega⟩, rfl⟩)
      · have hcop : Nat.Coprime d p := (hp.coprime_iff_not_dvd.mpr hpd).symm
        have hdk' : d ∣ k' := hcop.dvd_of_dvd_mul_left hdk
        exact Finset.mem_union_left _ (Nat.mem_divisors.mpr ⟨hdk', by omega⟩)
    -- Bound for each r ∈ Icc 2 Q: if k has a prime divisor p ∈ P_set, then p > L so r ≤ Q / L
    have h1 : ∀ r ∈ Finset.Icc 2 Q,
        ∑ k ∈ Finset.Icc 1 (Q / r),
          ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
            ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
              ∑ p ∈ P_set.filter (fun p : ℕ => p ∣ k), ∑ d ∈ k.divisors, ‖B_sum d ψ‖ ≤
        if r ≤ Q / L then
          ∑ p ∈ P_set, (1 / ((p - 1 : ℕ) : ℝ)) *
            ∑ d₁ ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 Q,
              ((1 / (Nat.totient d₁ : ℝ)) * (1 / (Nat.totient s : ℝ))) *
                ((1 / (Nat.totient r : ℝ)) *
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                    (‖B_sum d₁ ψ‖ + ‖B_sum (p * d₁) ψ‖))
        else 0 := by
      intro r hr
      have hr2 : 2 ≤ r := (Finset.mem_Icc.mp hr).1
      set H : ℕ → ℝ := fun d => (1 / (Nat.totient r : ℝ)) *
        ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
          ‖B_sum d ψ‖
      have hH_nn : ∀ d, 0 ≤ H d := fun d =>
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
      by_cases hrQL : r ≤ Q / L
      · simp only [hrQL, ite_true]
        have hswap_kp :
            ∑ k ∈ Finset.Icc 1 (Q / r),
              ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
                ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
                  ∑ p ∈ P_set.filter (fun p : ℕ => p ∣ k), ∑ d ∈ k.divisors, ‖B_sum d ψ‖ =
            ∑ p ∈ P_set, ∑ k ∈ (Finset.Icc 1 (Q / r)).filter (fun k => p ∣ k),
              (1 / (Nat.totient k : ℝ)) * ∑ d ∈ k.divisors, H d := by
          trans ∑ k ∈ Finset.Icc 1 (Q / r), ∑ p ∈ P_set,
              (if p ∣ k then (1 / (Nat.totient k : ℝ)) * ∑ d ∈ k.divisors, H d else 0)
          · refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_comm, Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            by_cases hpk : p ∣ k
            · simp only [hpk, ite_true]
              rw [Finset.sum_comm]
              simp_rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ => ?_
              dsimp only [H]
              rw [← Finset.mul_sum]
              ring
            · simp [hpk]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun p _ => (Finset.sum_filter _ _).symm
        rw [hswap_kp]
        refine Finset.sum_le_sum fun p hp => ?_
        have hpr : p.Prime := (Finset.mem_filter.mp hp).2
        have hp1 : 1 ≤ p := hpr.one_le
        rw [filter_dvd_Icc_eq_image (Q / r) p hp1,
          Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hpr.pos h)]
        calc ∑ k' ∈ Finset.Icc 1 ((Q / r) / p),
                (1 / (Nat.totient (p * k') : ℝ)) * ∑ d ∈ (p * k').divisors, H d
            ≤ ∑ k' ∈ Finset.Icc 1 Q,
                ((1 / ((p - 1 : ℕ) : ℝ)) * (1 / (Nat.totient k' : ℝ))) *
                  ∑ d₁ ∈ k'.divisors, (H d₁ + H (p * d₁)) := by
              have hsub : Finset.Icc 1 ((Q / r) / p) ⊆ Finset.Icc 1 Q :=
                Finset.Icc_subset_Icc_right ((Nat.div_le_self _ _).trans (Nat.div_le_self _ _))
              refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hH_nn _)).trans
                (Finset.sum_le_sum fun k' hk' => ?_)
              have hk'1 : 1 ≤ k' := (Finset.mem_Icc.mp hk').1
              have hphi_sup : ((p - 1 : ℕ) : ℝ) * (Nat.totient k' : ℝ) ≤
                  (Nat.totient (p * k') : ℝ) := by
                have h0 := Nat.totient_super_multiplicative p k'
                rw [Nat.totient_prime hpr] at h0
                exact_mod_cast h0
              have hphi_pos : 0 < ((p - 1 : ℕ) : ℝ) * (Nat.totient k' : ℝ) :=
                mul_pos (by exact_mod_cast (show 0 < p - 1 by have := hpr.two_le; omega))
                  (by exact_mod_cast Nat.totient_pos.mpr (by omega))
              have h1phi : 1 / (Nat.totient (p * k') : ℝ) ≤
                  (1 / ((p - 1 : ℕ) : ℝ)) * (1 / (Nat.totient k' : ℝ)) := by
                rw [one_div_mul_one_div]
                exact one_div_le_one_div_of_le hphi_pos hphi_sup
              have hsum_d : ∑ d ∈ (p * k').divisors, H d ≤
                  ∑ d₁ ∈ k'.divisors, (H d₁ + H (p * d₁)) := by
                have hu := Finset.sum_union_inter (s₁ := k'.divisors)
                  (s₂ := k'.divisors.image (fun d => p * d)) (f := H)
                have hi : 0 ≤ ∑ d ∈ k'.divisors ∩ k'.divisors.image (fun d => p * d), H d :=
                  Finset.sum_nonneg fun d _ => hH_nn d
                calc ∑ d ∈ (p * k').divisors, H d
                    ≤ ∑ d ∈ k'.divisors ∪ k'.divisors.image (fun d => p * d), H d :=
                      Finset.sum_le_sum_of_subset_of_nonneg (hdiv_pk p k' hpr hk'1)
                        (fun _ _ _ => hH_nn _)
                  _ ≤ (∑ d ∈ k'.divisors, H d) +
                      (∑ d ∈ k'.divisors.image (fun d => p * d), H d) := by linarith
                  _ = (∑ d ∈ k'.divisors, H d) + (∑ d₁ ∈ k'.divisors, H (p * d₁)) := by
                      rw [Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hpr.pos h)]
                  _ = ∑ d₁ ∈ k'.divisors, (H d₁ + H (p * d₁)) := Finset.sum_add_distrib.symm
              exact mul_le_mul h1phi hsum_d (Finset.sum_nonneg fun _ _ => hH_nn _) (by positivity)
          _ ≤ (1 / ((p - 1 : ℕ) : ℝ)) *
                ∑ k' ∈ Finset.Icc 1 Q, ∑ d₁ ∈ k'.divisors,
                  ((1 / (Nat.totient d₁ : ℝ)) * (1 / (Nat.totient (k' / d₁) : ℝ))) *
                    (H d₁ + H (p * d₁)) := by
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun k' hk' => ?_
              rw [mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              rw [Finset.mul_sum]
              refine Finset.sum_le_sum fun d₁ hd₁ => ?_
              have hk'1 : 1 ≤ k' := (Finset.mem_Icc.mp hk').1
              have hdvd : d₁ ∣ k' := Nat.dvd_of_mem_divisors hd₁
              have hd1 : 1 ≤ d₁ := Nat.pos_of_dvd_of_pos hdvd (by omega)
              have hkd1 : 1 ≤ k' / d₁ := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega)
              have hsup : (Nat.totient d₁ : ℝ) * (Nat.totient (k' / d₁) : ℝ) ≤
                  (Nat.totient k' : ℝ) := by
                have h0 := Nat.totient_super_multiplicative d₁ (k' / d₁)
                rw [Nat.mul_div_cancel' hdvd] at h0
                exact_mod_cast h0
              have hpos : 0 < (Nat.totient d₁ : ℝ) * (Nat.totient (k' / d₁) : ℝ) :=
                mul_pos (by exact_mod_cast Nat.totient_pos.mpr (by omega))
                  (by exact_mod_cast Nat.totient_pos.mpr (by omega))
              rw [one_div_mul_one_div]
              exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hpos hsup)
                (add_nonneg (hH_nn _) (hH_nn _))
          _ = (1 / ((p - 1 : ℕ) : ℝ)) *
                ∑ d₁ ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 (Q / d₁),
                  ((1 / (Nat.totient d₁ : ℝ)) * (1 / (Nat.totient s : ℝ))) * (H d₁ + H (p * d₁)) := by
              congr 1
              exact sum_Icc_divisors_eq Q (fun d₁ s =>
                ((1 / (Nat.totient d₁ : ℝ)) * (1 / (Nat.totient s : ℝ))) * (H d₁ + H (p * d₁)))
          _ ≤ (1 / ((p - 1 : ℕ) : ℝ)) *
                ∑ d₁ ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 Q,
                  ((1 / (Nat.totient d₁ : ℝ)) * (1 / (Nat.totient s : ℝ))) *
                    ((1 / (Nat.totient r : ℝ)) *
                      ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                        DirichletCharacter.IsPrimitive, (‖B_sum d₁ ψ‖ + ‖B_sum (p * d₁) ψ‖)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d₁ _ => ?_) (by positivity)
              have hHeq : H d₁ + H (p * d₁) = (1 / (Nat.totient r : ℝ)) *
                  ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                    DirichletCharacter.IsPrimitive, (‖B_sum d₁ ψ‖ + ‖B_sum (p * d₁) ψ‖) := by
                dsimp only [H]; rw [Finset.sum_add_distrib, mul_add]
              simp_rw [hHeq]
              exact Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.Icc_subset_Icc_right (Nat.div_le_self Q d₁))
                (fun _ _ _ => mul_nonneg (by positivity)
                  (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)))
      · simp only [hrQL, ite_false]
        have hzero : ∀ k ∈ Finset.Icc 1 (Q / r),
            P_set.filter (fun p : ℕ => p ∣ k) = ∅ := by
          intro k hk
          rw [Finset.filter_eq_empty_iff]
          intro p hp hpk
          have hpL : L + 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkQr : k ≤ Q / r := (Finset.mem_Icc.mp hk).2
          have hpk_le : p ≤ k := Nat.le_of_dvd (by omega) hpk
          have hprod : r * L ≤ r * k := Nat.mul_le_mul_left r (by omega)
          have hrk_le : r * k ≤ Q := by
            have h := (Nat.le_div_iff_mul_le (by omega : 0 < r)).mp hkQr
            rw [mul_comm] at h
            exact h
          have hr_le : r ≤ Q / L :=
            (Nat.le_div_iff_mul_le (by omega : 0 < L)).mpr (by linarith)
          exact hrQL hr_le
        refine le_of_eq (Finset.sum_eq_zero fun k hk => ?_)
        rw [hzero k hk]
        simp
    have hsum_p_inv : ∑ p ∈ P_set, (1 / ((p - 1 : ℕ) : ℝ)) ≤ 2 * ((P_len : ℝ) / (L : ℝ)) := by
      have hterm : ∀ p ∈ P_set, (1 / ((p - 1 : ℕ) : ℝ)) ≤ 2 / (L : ℝ) := by
        intro p hp
        have hpL : L + 1 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
        have hp1_ge : (L : ℝ) / 2 ≤ ((p - 1 : ℕ) : ℝ) := by
          have : (L : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (show L ≤ p - 1 by omega)
          linarith
        have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
        calc (1 : ℝ) / ((p - 1 : ℕ) : ℝ) ≤ 1 / ((L : ℝ) / 2) :=
              one_div_le_one_div_of_le (by positivity) hp1_ge
          _ = 2 / (L : ℝ) := by ring
      have hPcard : (P_set.card : ℝ) ≤ (P_len : ℝ) := by
        have h1 : P_set.card ≤ (Finset.Icc (L + 1) U).card := Finset.card_filter_le _ _
        have h2 : (Finset.Icc (L + 1) U).card = P_len := by
          simp only [P_len, Nat.card_Icc]; omega
        rw [h2] at h1; exact_mod_cast h1
      calc ∑ p ∈ P_set, (1 / ((p - 1 : ℕ) : ℝ))
          ≤ ∑ _p ∈ P_set, (2 / (L : ℝ)) := Finset.sum_le_sum hterm
        _ = (P_set.card : ℝ) * (2 / (L : ℝ)) := by simp
        _ ≤ (P_len : ℝ) * (2 / (L : ℝ)) := mul_le_mul_of_nonneg_right hPcard (by positivity)
        _ = 2 * ((P_len : ℝ) / (L : ℝ)) := by ring
    calc _ ≤ ∑ r ∈ Finset.Icc 2 (Q / L),
            ∑ p ∈ P_set, (1 / ((p - 1 : ℕ) : ℝ)) *
              ∑ d₁ ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 Q,
                ((1 / (Nat.totient d₁ : ℝ)) * (1 / (Nat.totient s : ℝ))) *
                  ((1 / (Nat.totient r : ℝ)) *
                    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                      DirichletCharacter.IsPrimitive, (‖B_sum d₁ ψ‖ + ‖B_sum (p * d₁) ψ‖)) := by
          refine (Finset.sum_le_sum h1).trans ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity)
              (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
                mul_nonneg (by positivity) (mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ => by positivity))))
          intro r hr
          simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
          exact ⟨hr.1.1, hr.2⟩
      _ = ∑ p ∈ P_set, (1 / ((p - 1 : ℕ) : ℝ)) *
            ∑ d₁ ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 Q,
              ((1 / (Nat.totient d₁ : ℝ)) * (1 / (Nat.totient s : ℝ))) *
                ((∑ r ∈ Finset.Icc 2 (Q / L), (1 / (Nat.totient r : ℝ)) *
                    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                      DirichletCharacter.IsPrimitive, ‖B_sum d₁ ψ‖) +
                 (∑ r ∈ Finset.Icc 2 (Q / L), (1 / (Nat.totient r : ℝ)) *
                    ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter
                      DirichletCharacter.IsPrimitive, ‖B_sum (p * d₁) ψ‖)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum]; congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← Finset.mul_sum]; congr 1
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun r _ => by rw [← mul_add, ← Finset.sum_add_distrib]
      _ ≤ ∑ p ∈ P_set, (1 / ((p - 1 : ℕ) : ℝ)) *
            ∑ d₁ ∈ Finset.Icc 1 Q, ∑ s ∈ Finset.Icc 1 Q,
              ((1 / (Nat.totient d₁ : ℝ)) * (1 / (Nat.totient s : ℝ))) * (2 * D_bd) := by
          refine Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun s _ =>
              mul_le_mul_of_nonneg_left (by linarith [hB_lin_fixed_d d₁, hB_lin_fixed_d (p * d₁)])
                (by positivity)) (by positivity)
      _ = (∑ p ∈ P_set, (1 / ((p - 1 : ℕ) : ℝ))) *
            (∑ d₁ ∈ Finset.Icc 1 Q, (1 / (Nat.totient d₁ : ℝ))) *
            (∑ s ∈ Finset.Icc 1 Q, (1 / (Nat.totient s : ℝ))) * (2 * D_bd) := by
          simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ (2 * ((P_len : ℝ) / (L : ℝ))) * (4 * (Real.log (Q : ℝ) + 1)) *
            (4 * (Real.log (Q : ℝ) + 1)) * (2 * D_bd) := by
          have hnn1 : 0 ≤ ∑ d₁ ∈ Finset.Icc 1 Q, (1 / (Nat.totient d₁ : ℝ)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hnn0 : 0 ≤ ∑ p ∈ P_set, (1 / ((p - 1 : ℕ) : ℝ)) :=
            Finset.sum_nonneg fun _ _ => by positivity
          have hp12 := mul_le_mul hsum_p_inv hinv_phi hnn1 (by positivity)
          have hp123 := mul_le_mul hp12 hinv_phi hnn1 (by positivity)
          exact mul_le_mul_of_nonneg_right hp123 (by positivity)
      _ = 64 * ((P_len : ℝ) / (L : ℝ)) * (Real.log (Q : ℝ) + 1) ^ 2 * D_bd := by ring
  -- Combine hstep1, hsplit_pm, hmain_part, hdiv_part
  have hcombine :
      ∑ r ∈ Finset.Icc 2 Q, ∑ k ∈ Finset.Icc 1 (Q / r),
        ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ‖∑ pm ∈ P_set ×ˢ M_set,
              (if Nat.Coprime pm.1 k then ψ (pm.1 : ZMod r) else 0) *
              (if Nat.Coprime pm.2 k then ψ (pm.2 : ZMod r) else 0)‖ ≤
      (∑ r ∈ Finset.Icc 2 Q, ∑ k ∈ Finset.Icc 1 (Q / r),
        ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ∑ d ∈ k.divisors, ‖A_sum ψ‖ * ‖B_sum d ψ‖) +
      (∑ r ∈ Finset.Icc 2 Q, ∑ k ∈ Finset.Icc 1 (Q / r),
        ((1 / (Nat.totient r : ℝ)) * (1 / (Nat.totient k : ℝ))) *
          ∑ ψ ∈ (Finset.univ : Finset (DirichletCharacter ℂ r)).filter DirichletCharacter.IsPrimitive,
            ∑ p ∈ P_set.filter (fun p : ℕ => p ∣ k), ∑ d ∈ k.divisors, ‖B_sum d ψ‖) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun ψ _ => hsplit_pm r k ψ hk1) (by positivity)
  exact (hstep1.trans (hcombine.trans (add_le_add hmain_part hdiv_part))).trans_eq
    (by dsimp only [M_bd, D_bd]; ring)

end MaynardPascadi
