import Mathlib
import Conjectures.Goldbach.Weyl1916PolynomialExponentialSumInequality
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.PolynomialSmallWindow

namespace MaynardGridZeros

open Finset MvPolynomial
open scoped NNRat Classical

private theorem fin_grid {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (hF : F ≠ 0)
    (A : Fin n → Finset ℤ) {L : ℕ} (hL : 0 < L) (hA : ∀ i, L ≤ (A i).card) :
    ((Fintype.piFinset A).filter (fun x => eval x F = 0)).card * L ≤
      F.totalDegree * ∏ i, (A i).card := by
  classical
  have hl : (0:ℚ≥0) < L := by exact_mod_cast hL
  have hpos : (0:ℚ≥0) < ∏ i, ((A i).card:ℚ≥0) := by
    apply prod_pos
    intro i _
    exact_mod_cast hL.trans_le (hA i)
  have hsup : F.support.sup (fun s => ∑ i, (s i : ℚ≥0) / (A i).card) ≤
      (F.totalDegree : ℚ≥0) / L := by
    apply Finset.sup_le
    intro s hs
    calc
      _ ≤ ∑ i, (s i : ℚ≥0) / L := by
        apply sum_le_sum
        intro i _
        exact div_le_div_of_nonneg_left (by positivity) hl (by exact_mod_cast hA i)
      _ = ((∑ i, s i : ℕ) : ℚ≥0) / L := by rw [←sum_div, Nat.cast_sum]
      _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hl.le
        apply Nat.cast_le.mpr
        simpa [MvPolynomial.totalDegree, Finsupp.sum_fintype] using
          (Finset.le_sup (f := fun s : Fin n →₀ ℕ => s.sum fun _ e => e) hs)
  have h := (schwartz_zippel_sup_sum hF A).trans hsup
  have hh := (div_le_div_iff₀ hpos hl).mp h
  exact_mod_cast hh

variable {σ : Type*} [Fintype σ]

theorem grid_zero_count (F : MvPolynomial σ ℤ) (hF : F ≠ 0)
    (A : σ → Finset ℤ) {L : ℕ} (hL : 0 < L) (hA : ∀ i, L ≤ (A i).card) :
    ((Fintype.piFinset A).filter (fun x => eval x F = 0)).card * L ≤
      F.totalDegree * ∏ i, (A i).card := by
  classical
  let e := Fintype.equivFin σ
  let E := Equiv.arrowCongr e (Equiv.refl ℤ)
  let B := fun i => A (e.symm i)
  let P := MvPolynomial.rename e F
  have hP : P ≠ 0 := by
    intro he
    apply hF
    apply MvPolynomial.rename_injective e e.injective
    rwa [map_zero]
  have hc : ((Fintype.piFinset A).filter (fun x => eval x F = 0)).card =
      ((Fintype.piFinset B).filter (fun x => eval x P = 0)).card := by
    apply card_equiv E
    intro x
    have hE : E x ∘ e = x := by funext i; simp [E]
    have hmem : x ∈ Fintype.piFinset A ↔ E x ∈ Fintype.piFinset B := by
      rw [Fintype.mem_piFinset, Fintype.mem_piFinset]
      constructor
      · exact fun h i => h (e.symm i)
      · intro h i
        simpa [E,B] using h (e i)
    rw [mem_filter, mem_filter, hmem, show P = MvPolynomial.rename e F from rfl, eval_rename, hE]
  have hprod : ∏ i, (B i).card = ∏ i, (A i).card := Equiv.prod_comp e.symm (fun i => (A i).card)
  rw [hc, ←hprod]
  exact (fin_grid P hP B hL (fun i => hA (e.symm i))).trans
    (Nat.mul_le_mul_right _ (totalDegree_rename_le e F))

theorem grid_zero_bound (F : MvPolynomial σ ℤ) (hF : F ≠ 0)
    (A : σ → Finset ℤ) {L : ℕ} (hL : 0 < L) (hA : ∀ i, L ≤ (A i).card) :
    (((Fintype.piFinset A).filter (fun x => eval x F = 0)).card : ℝ) ≤
      (F.totalDegree : ℝ) / L * ∏ i, ((A i).card:ℝ) := by
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by exact_mod_cast hL : (0:ℝ)<L)).mpr
  exact_mod_cast grid_zero_count F hF A hL hA

theorem mem_value_divisors {z : ℤ} (hz : z ≠ 0) (D : ℕ) :
    D ∈ z.natAbs.divisors ↔ (D:ℤ) ∣ z := by
  rw [Nat.mem_divisors, Int.natCast_dvd]
  exact and_iff_left (Int.natAbs_pos.mpr hz).ne'

theorem divisor_count {z : ℤ} (hz : z ≠ 0) (S : Finset ℕ) :
    (S.filter (fun D : ℕ => (D:ℤ) ∣ z)).card ≤ z.natAbs.divisors.card := by
  exact card_le_card fun D hD => (mem_value_divisors hz D).mpr (mem_filter.mp hD).2

theorem divisor_subpower {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : ℤ), z ≠ 0 → ∀ S : Finset ℕ,
      ((S.filter (fun D : ℕ => (D:ℤ) ∣ z)).card:ℝ) ≤ C * (z.natAbs:ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := AnalyticNumberTheory.ExponentialSums.card_divisors_le_rpow hε
  exact ⟨C,hC,fun z hz S => (Nat.cast_le.mpr (divisor_count hz S)).trans
    (hτ z.natAbs (Int.natAbs_pos.mpr hz))⟩

theorem exceptional_slice_bound {τ ι : Type*} {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : MvPolynomial σ ℤ), F ≠ 0 → ∀ (A : σ → Finset ℤ)
      (L : ℕ), 0 < L → (∀ i, L ≤ (A i).card) → ∀ (T : Finset τ) (S : Finset ℕ)
      (v : (σ → ℤ) → τ → ι → ℤ) (H : ℝ), 0 ≤ H →
      (∀ x ∈ Fintype.piFinset A, ∀ t ∈ T, ∀ i, ((v x t i).natAbs:ℝ) ≤ H) →
        (∑ x ∈ (Fintype.piFinset A).filter (fun x => eval x F = 0), ∑ t ∈ T,
          ((S.filter (fun D : ℕ => (∃ i, v x t i ≠ 0) ∧ ∀ i, (D:ℤ) ∣ v x t i)).card:ℝ)) ≤
        (F.totalDegree:ℝ) / L * (∏ i, ((A i).card:ℝ)) * T.card * (C * H^ε) := by
  classical
  obtain ⟨C,hC,hτ⟩ := divisor_subpower hε
  refine ⟨C,hC,fun F hF A L hL hA T S v H hH hv => ?_⟩
  let Z := (Fintype.piFinset A).filter (fun x => eval x F = 0)
  let U (x : σ → ℤ) (t : τ) :=
    S.filter (fun D : ℕ => (∃ i, v x t i ≠ 0) ∧ ∀ i, (D:ℤ) ∣ v x t i)
  have hu (x : σ → ℤ) (hx : x ∈ Z) (t : τ) (ht : t ∈ T) :
      ((U x t).card:ℝ) ≤ C * H^ε := by
    by_cases hn : ∃ i, v x t i ≠ 0
    · obtain ⟨i,hi⟩ := hn
      have hsub : U x t ⊆ S.filter (fun D : ℕ => (D:ℤ) ∣ v x t i) := by
        intro D hD
        obtain ⟨hs,_,hd⟩ := mem_filter.mp hD
        exact mem_filter.mpr ⟨hs,hd i⟩
      apply (Nat.cast_le.mpr (card_le_card hsub)).trans
      exact (hτ _ hi S).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) (hv x (mem_filter.mp hx).1 t ht i) hε.le) hC.le)
    · have he : U x t = ∅ := by
        ext d
        simp only [U,mem_filter,hn,false_and,and_false,notMem_empty]
      rw [he,card_empty,Nat.cast_zero]
      positivity
  calc
    _ ≤ ∑ _x ∈ Z, ∑ _t ∈ T, C * H^ε :=
      sum_le_sum fun x hx => sum_le_sum fun t ht => hu x hx t ht
    _ = (Z.card:ℝ) * T.card * (C * H^ε) := by simp [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (grid_zero_bound F hF A hL hA) (Nat.cast_nonneg _)) (by positivity)

end MaynardGridZeros

namespace MaynardLargePrimeSlice

open Finset Polynomial MaynardPrimePowerWindow MaynardPolynomialWindow
open scoped Classical

theorem prime_count_le_log {H n : ℕ} (hn : 0 < n) (h : n ≤ H) :
    n.primeFactors.card ≤ Nat.log 2 H := by
  apply Nat.le_log_of_pow_le (by decide : 1 < 2)
  calc
    _ = ∏ _p ∈ n.primeFactors, 2 := by rw [prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod (fun _ hp => (Nat.mem_primeFactors.mp hp).1.two_le)
    _ ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
    _ ≤ _ := h

theorem prime_window (f : ℤ[X]) (b : ℤ) (Y : ℕ) (hd : 0 < f.natDegree)
    {p : ℕ} (hp : p.Prime) (hc : ¬(p:ℤ) ∣ f.leadingCoeff) :
    (solutions f p b Y).card ≤ f.natDegree * (Y/p + 1) := by
  have hg : p.gcd f.leadingCoeff.natAbs = 1 :=
    (hp.coprime_iff_not_dvd.mpr (mt Int.natCast_dvd.mpr hc)).gcd_eq_one
  have hw : windowExponent f.natDegree p p = 1 := by
    rw [windowExponent, hp.factorization_self, Nat.add_comm 1, Nat.add_sub_cancel, Nat.div_self hd]
  have hm : windowModulus f.natDegree p = p := by
    rw [windowModulus,hp.primeFactors,prod_singleton,hw,pow_one]
  simpa only [reduced,hg,Nat.div_one,hm,hp.primeFactors,card_singleton,pow_one] using
    window_count f hd hp.pos b Y

theorem prime_window_scaled (f : ℤ[X]) (b : ℤ) (Y : ℕ) (hd : 0 < f.natDegree)
    {L p : ℕ} {T : ℝ} (hL : 0 < L) (hp : p.Prime) (hsize : (L:ℝ)<T*p)
    (hc : ¬(p:ℤ) ∣ f.leadingCoeff) :
    ((solutions f p b Y).card:ℝ) ≤ f.natDegree * (1+(Y:ℝ)*T/L) := by
  have hl : (0:ℝ)<L := by exact_mod_cast hL
  have hpp : (0:ℝ)<p := by exact_mod_cast hp.pos
  have hratio : ((Y/p:ℕ):ℝ) ≤ (Y:ℝ)*T/L := by
    apply Nat.cast_div_le.trans
    apply (div_le_div_iff₀ hpp hl).mpr
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hsize.le (Nat.cast_nonneg _)
  have h : ((solutions f p b Y).card:ℝ) ≤ (f.natDegree:ℝ) * (((Y/p:ℕ):ℝ)+1) := by
    exact_mod_cast prime_window f b Y hd hp hc
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [hratio]) (Nat.cast_nonneg _))

def badAt (g : ℤ) (f : ℤ[X]) (L : ℕ) (T : ℝ) (t : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ (L:ℝ)<T*p ∧ (p:ℤ) ∣ g ∧ (p:ℤ) ∣ f.eval t ∧ ¬(p:ℤ) ∣ f.leadingCoeff

theorem nonzero_slice_bound (g : ℤ) (f : ℤ[X]) (b : ℤ) (Y : ℕ) {L H : ℕ} {T : ℝ}
    (hg : g ≠ 0) (hL : 0 < L) (hd : 0 < f.natDegree) (hH : g.natAbs ≤ H) (hT : 0 ≤ T) :
    (((Ico b (b+(Y:ℤ))).filter (badAt g f L T)).card:ℝ) ≤
      (Nat.log 2 H:ℝ)*f.natDegree*(1+(Y:ℝ)*T/L) := by
  classical
  let P := g.natAbs.primeFactors.filter (fun p : ℕ => (L:ℝ)<T*p ∧ ¬(p:ℤ) ∣ f.leadingCoeff)
  let S (p : ℕ) := solutions f p b Y
  have hc : P.card ≤ Nat.log 2 H :=
    (card_le_card (filter_subset ..)).trans (prime_count_le_log (Int.natAbs_pos.mpr hg) hH)
  have hsub : (Ico b (b+(Y:ℤ))).filter (badAt g f L T) ⊆ P.biUnion S := by
    intro t ht
    obtain ⟨hI,p,hp,hsize,hpg,hpf,hc⟩ := mem_filter.mp ht
    have hmem := Nat.mem_primeFactors.mpr ⟨hp,Int.natCast_dvd.mp hpg,(Int.natAbs_pos.mpr hg).ne'⟩
    exact mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨hmem,hsize,hc⟩,mem_filter.mpr ⟨hI,hpf⟩⟩
  calc
    _ ≤ ((∑ p ∈ P, (S p).card : ℕ):ℝ) := Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ = ∑ p ∈ P, ((S p).card:ℝ) := Nat.cast_sum ..
    _ ≤ ∑ _p ∈ P, (f.natDegree:ℝ)*(1+(Y:ℝ)*T/L) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hmem,hsize,hc⟩ := mem_filter.mp hp
      exact prime_window_scaled f b Y hd hL (Nat.mem_primeFactors.mp hmem).1 hsize hc
    _ = (P.card:ℝ)*((f.natDegree:ℝ)*(1+(Y:ℝ)*T/L)) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (Nat.cast_nonneg _)) (by positivity)

variable {σ : Type*} [Fintype σ]

noncomputable def badPoints (A : σ → Finset ℤ) (b : ℤ) (Y : ℕ) (G : MvPolynomial σ ℤ)
    (f : (σ → ℤ) → ℤ[X]) (L : ℕ) (T : ℝ) : Finset ((σ → ℤ) × ℤ) :=
  ((Fintype.piFinset A) ×ˢ Ico b (b+(Y:ℤ))).filter
    (fun z => badAt (MvPolynomial.eval z.1 G) (f z.1) L T z.2)

theorem mem_badPoints (A : σ → Finset ℤ) (b : ℤ) (Y : ℕ) (G : MvPolynomial σ ℤ)
    (f : (σ → ℤ) → ℤ[X]) (L : ℕ) (T : ℝ) (y : σ → ℤ) (t : ℤ) :
    (y,t) ∈ badPoints A b Y G f L T ↔
      (∀ i, y i ∈ A i) ∧ t ∈ Ico b (b+(Y:ℤ)) ∧
      ∃ p : ℕ, p.Prime ∧ (L:ℝ)<T*p ∧ (p:ℤ) ∣ MvPolynomial.eval y G ∧
          (p:ℤ) ∣ (f y).eval t ∧ ¬(p:ℤ) ∣ (f y).leadingCoeff := by
  rw [badPoints,mem_filter,mem_product,Fintype.mem_piFinset,and_assoc]
  rfl

theorem badPoints_count (A : σ → Finset ℤ) (b : ℤ) (Y : ℕ) (G : MvPolynomial σ ℤ)
    (f : (σ → ℤ) → ℤ[X]) {d L H : ℕ} {T : ℝ}
    (hG : G ≠ 0) (hL : 0 < L) (hA : ∀ i, L ≤ (A i).card) (hd : 0 < d)
    (hf : ∀ y, (∀ i, y i ∈ A i) → (f y).natDegree = d)
    (hH : ∀ y, (∀ i, y i ∈ A i) → (MvPolynomial.eval y G).natAbs ≤ H) (hT : 0 ≤ T) :
    ((badPoints A b Y G f L T).card:ℝ) ≤
      (∏ i, ((A i).card:ℝ)) * ((Y:ℝ)*G.totalDegree/L + (Nat.log 2 H:ℝ)*d*(1+(Y:ℝ)*T/L)) := by
  classical
  let B := Fintype.piFinset A
  let I := Ico b (b+(Y:ℤ))
  let Z := B.filter (fun y => MvPolynomial.eval y G = 0)
  let R := (Nat.log 2 H:ℝ)*d*(1+(Y:ℝ)*T/L)
  let E (y : σ → ℤ) := if MvPolynomial.eval y G = 0 then (1:ℝ) else 0
  let P (y : σ → ℤ) := badAt (MvPolynomial.eval y G) (f y) L T
  have hslice (y : σ → ℤ) (hy : y ∈ B) : ((I.filter (P y)).card:ℝ) ≤ E y * Y + R := by
    by_cases hzero : MvPolynomial.eval y G = 0
    · have hi : I.card = Y := by rw [show I = Ico b (b+(Y:ℤ)) from rfl,Int.card_Ico]; omega
      have hR : 0 ≤ R := by unfold R; positivity
      have hcard : (I.filter (P y)).card ≤ Y := (card_le_card (filter_subset ..)).trans_eq hi
      simp only [E,hzero,↓reduceIte,one_mul]
      exact (Nat.cast_le.mpr hcard).trans (le_add_of_nonneg_right hR)
    · have hy' := Fintype.mem_piFinset.mp hy
      have hdeg : 0 < (f y).natDegree := (hf y hy').symm ▸ hd
      have hh := nonzero_slice_bound _ (f y) b Y hzero hL hdeg (hH y hy') hT
      rw [hf y hy'] at hh
      simp only [E,hzero,↓reduceIte,zero_mul,zero_add]
      exact hh
  have hsize : (B.card:ℝ) = ∏ i, ((A i).card:ℝ) := by
    rw [show B = Fintype.piFinset A from rfl,Fintype.card_piFinset,Nat.cast_prod]
  have hZ : (Z.card:ℝ) ≤ (G.totalDegree:ℝ)/L * ∏ i, ((A i).card:ℝ) :=
    MaynardGridZeros.grid_zero_bound G hG A hL hA
  calc
    _ = ∑ y ∈ B, ((I.filter (P y)).card:ℝ) := by
      rw [badPoints, natCast_card_filter, sum_product]
      exact sum_congr rfl fun y _ => sum_boole (P y) I
    _ ≤ ∑ y ∈ B, (E y * Y + R) := sum_le_sum hslice
    _ = (Z.card:ℝ) * Y + B.card * R := by
      rw [sum_add_distrib, ←sum_mul, sum_const, nsmul_eq_mul]
      simp only [E, sum_boole, Z]
    _ ≤ ((G.totalDegree:ℝ)/L * ∏ i, ((A i).card:ℝ))*Y + B.card * R :=
      by exact add_le_add_left (mul_le_mul_of_nonneg_right hZ (Nat.cast_nonneg _)) _
    _ = _ := by rw [hsize]; unfold R; ring

end MaynardLargePrimeSlice
