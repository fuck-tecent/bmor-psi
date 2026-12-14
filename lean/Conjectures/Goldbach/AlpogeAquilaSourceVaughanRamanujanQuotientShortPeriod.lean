import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Helpers
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanLeftGap.Helpers
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanCutoffGap.Inner

open Finset
namespace GoldbachShortPeriodResearch

private theorem quotient_mod_iff (g d r b : ℕ) :
    Nat.ModEq (g*d) r b ↔
      Nat.ModEq g r b ∧ d ∣ ((r-b)+(b-r))/g := by
  have ordered (x y : ℕ) (h : x ≤ y) :
      Nat.ModEq (g*d) x y ↔
        Nat.ModEq g x y ∧ d ∣ (y-x)/g := by
    rw [Nat.modEq_iff_dvd' h, Nat.modEq_iff_dvd' h]
    constructor
    · intro hh
      have hg : g ∣ y-x := (dvd_mul_right g d).trans hh
      exact ⟨hg, (Nat.dvd_div_iff_mul_dvd hg).2 hh⟩
    · rintro ⟨hg, hd⟩
      exact (Nat.dvd_div_iff_mul_dvd hg).1 hd
  obtain h | h := le_total r b
  · simpa [Nat.sub_eq_zero_of_le h] using ordered r b h
  · rw [show (r-b)+(b-r)=r-b by simp [Nat.sub_eq_zero_of_le h]]
    constructor
    · intro hh
      obtain ⟨h₁,h₂⟩ := (ordered b r h).1 hh.symm
      exact ⟨h₁.symm,h₂⟩
    · rintro ⟨h₁,h₂⟩
      exact ((ordered b r h).2 ⟨h₁.symm,h₂⟩).symm

private theorem endpoint (L U D g m b : ℕ)
    (hD : 1 ≤ D) (hg : 1 ≤ g) (hm : 2 ≤ m)
    (hgD : g.Coprime D) (hmD : m.Coprime D) :
    |∑ r ∈ (Ico L U).filter (fun r => r.Coprime D ∧ Nat.ModEq g r b),
        ∑ d ∈ m.divisors.filter (fun d => d ∣ ((r-b)+(b-r))/g),
          (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ)| ≤
      (D.divisors.card : ℝ) * ∑ d ∈ m.divisors, (d : ℝ) := by
  classical
  let I := Ico L U
  let μ := fun d : ℕ => (ArithmeticFunction.moebius (m/d) : ℝ)
  let C := fun d : ℕ => (((I.filter fun r => r.Coprime D ∧ Nat.ModEq (g*d) r b).card : ℕ) : ℝ)
  let c := fun d : ℕ => (I.card : ℝ) * (D.totient : ℝ) / ((D : ℝ) * ((g*d : ℕ) : ℝ))
  have hcast (d : ℕ) (hd : d ∈ m.divisors) : 1 ≤ d := by
    have hz : d ≠ 0 := by
      intro h
      subst d
      have h0 := Nat.dvd_of_mem_divisors hd
      simp at h0
      omega
    omega
  have hre :
      (∑ r ∈ I.filter (fun r => r.Coprime D ∧ Nat.ModEq g r b),
        ∑ d ∈ m.divisors.filter (fun d => d ∣ ((r-b)+(b-r))/g), (d : ℝ)*μ d)
        = ∑ d ∈ m.divisors, (d : ℝ)*μ d*C d := by
    calc
      _ = ∑ r ∈ I, ∑ d ∈ m.divisors,
          if r.Coprime D ∧ Nat.ModEq g r b ∧ d ∣ ((r-b)+(b-r))/g
          then (d : ℝ)*μ d else 0 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro r hr
        by_cases h : r.Coprime D ∧ Nat.ModEq g r b
        · rw [ite_eq_left h, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d hd
          apply ite_congr
          · exact propext ⟨fun he => ⟨h.1,h.2,he⟩, fun he => he.2.2⟩
          · intro _
            rfl
          · intro _
            rfl
        · have hn (d : ℕ) : ¬(r.Coprime D ∧ Nat.ModEq g r b ∧ d ∣ ((r-b)+(b-r))/g) :=
            fun hd => h ⟨hd.1,hd.2.1⟩
          simp only [h, ite_false, hn, Finset.sum_const_zero]
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d hd
        rw [← Finset.sum_filter]
        have hfilter :
            I.filter (fun r => r.Coprime D ∧ Nat.ModEq g r b ∧ d ∣ ((r-b)+(b-r))/g) =
              I.filter (fun r => r.Coprime D ∧ Nat.ModEq (g*d) r b) := by
          ext r
          simp only [Finset.mem_filter, quotient_mod_iff]
        rw [hfilter]
        simp [C, mul_comm]
  have hcenter : (∑ d ∈ m.divisors, (d : ℝ)*μ d*c d) = 0 := by
    let K : ℝ := (I.card : ℝ) * (D.totient : ℝ) / ((D : ℝ)*(g : ℝ))
    calc
      _ = ∑ d ∈ m.divisors, μ d*K := by
        apply Finset.sum_congr rfl
        intro d hd
        have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp (hcast d hd))
        have hg0 : (g : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hg)
        have hD0 : (D : ℝ) ≠ 0 := by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hD)
        dsimp [c, K]
        push_cast
        field_simp
      _ = 0 := by
        rw [← Finset.sum_mul]
        change (∑ d ∈ m.divisors, (ArithmeticFunction.moebius (m/d) : ℝ))*K = 0
        rw [AlpogeAquilaLeftGap.sum_moebius_div_divisors_eq_zero hm, zero_mul]
  have hdiff (d : ℕ) (hd : d ∈ m.divisors) : |C d-c d| ≤ (D.divisors.card : ℝ) := by
    have hcd := hmD.of_dvd_left (Nat.dvd_of_mem_divisors hd)
    exact AlpogeAquilaCutoffGap.abs_coprime_mod_discrepancy_Ico_le L U D (g*d) b
      hD (Nat.mul_pos hg (hcast d hd)) (hgD.mul_left hcd)
  change |∑ r ∈ I.filter (fun r => r.Coprime D ∧ Nat.ModEq g r b),
    ∑ d ∈ m.divisors.filter (fun d => d ∣ ((r-b)+(b-r))/g), (d : ℝ)*μ d| ≤ _
  rw [hre]
  have heq :
      (∑ d ∈ m.divisors, (d : ℝ)*μ d*C d) =
        ∑ d ∈ m.divisors, (d : ℝ)*μ d*(C d-c d) := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, hcenter, sub_zero]
  rw [heq]
  calc
    _ ≤ ∑ d ∈ m.divisors, |(d : ℝ)*μ d*(C d-c d)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ m.divisors, (D.divisors.card : ℝ)*(d : ℝ) := by
      apply Finset.sum_le_sum
      intro d hd
      have hμ : |μ d| ≤ 1 := by
        dsimp [μ]
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n:=m/d))
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg d), mul_comm (D.divisors.card : ℝ)]
      calc
        _ ≤ (d : ℝ)*1*(D.divisors.card : ℝ) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hμ (Nat.cast_nonneg d))
            (hdiff d hd) (abs_nonneg _) (by positivity)
        _ = _ := by ring
    _ = _ := (Finset.mul_sum _ _ _).symm

private theorem short_period_exponent_budget {N R : ℝ} (hN : 1 ≤ N)
    (hR : N^(2/6250 : ℝ) ≤ R) :
    N^(1/20000 : ℝ) * R^(1/2 : ℝ) ≤ R * N^(-(11/100000 : ℝ)) := by
  have hn : 0 < N := by linarith
  have hr : 0 < R := (Real.rpow_pos_of_pos hn _).trans_le hR
  have hs : N^(1/6250 : ℝ) ≤ R^(1/2 : ℝ) := by
    rw [show (1/6250 : ℝ) = (2/6250 : ℝ)*(1/2 : ℝ) by norm_num,
      Real.rpow_mul hn.le]
    exact Real.rpow_le_rpow (by positivity) hR (by norm_num)
  calc
    _ = (N^(1/6250 : ℝ) * N^(-(11/100000 : ℝ))) * R^(1/2 : ℝ) := by
      rw [← Real.rpow_add hn]
      norm_num
    _ ≤ (R^(1/2 : ℝ) * N^(-(11/100000 : ℝ))) * R^(1/2 : ℝ) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hs (by positivity)) (by positivity)
    _ = _ := by
      rw [mul_right_comm, ← Real.rpow_add hr, show (1/2 : ℝ) + 1/2 = 1 by norm_num,
        Real.rpow_one]

private def exclusive (n k : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors.filter (fun p => ¬ p^n.factorization p ∣ k),
    p^n.factorization p

private theorem exclusive_pair_dvd {n k l : ℕ} (hn : n ≠ 0) (hk : k ≠ 0)
    (hl : l ≠ 0) (hd : n ∣ k.lcm l) :
    exclusive n l * exclusive n k ∣ n := by
  classical
  let S := n.primeFactors.filter (fun p => ¬ p^n.factorization p ∣ l)
  let T := n.primeFactors.filter (fun p => ¬ p^n.factorization p ∣ k)
  let f := fun p : ℕ => p^n.factorization p
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro p hpS hpT
    obtain ⟨hp,hnl⟩ := Finset.mem_filter.mp hpS
    have hnk := (Finset.mem_filter.mp hpT).2
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hfac := (Nat.factorization_le_iff_dvd hn (Nat.lcm_ne_zero hk hl)).2 hd p
    rw [Nat.factorization_lcm hk hl, Finsupp.sup_apply] at hfac
    change n.factorization p ≤ max (k.factorization p) (l.factorization p) at hfac
    rcases le_max_iff.mp hfac with h | h
    · exact hnk ((hp'.pow_dvd_iff_le_factorization hk).2 h)
    · exact hnl ((hp'.pow_dvd_iff_le_factorization hl).2 h)
  have hsub : S ∪ T ⊆ n.primeFactors :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  change (∏ p ∈ S, f p) * (∏ p ∈ T, f p) ∣ n
  rw [← Finset.prod_union hdis]
  exact (Finset.prod_dvd_prod_of_subset _ _ f hsub).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization hn).symm)

private theorem short_support_bound (N g m k l : ℕ) (hN : 1 ≤ N)
    (hg : 1 ≤ g) (hm : 1 ≤ m) (hk : k ≠ 0) (hl : l ≠ 0)
    (hglcm : g*m ∣ k.lcm l)
    (hgMax : g ≤ ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊)
    (hL : ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ < exclusive (g*m) l)
    (hR : ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ < exclusive (g*m) k) :
    (N : ℝ)^(1/6250 : ℝ) < (m : ℝ) := by
  let x := (N : ℝ)
  have hx : 0 < x := by
    dsimp [x]
    exact_mod_cast (show 0 < N by omega)
  let A := x^(21/200000 : ℝ)
  let B := x^(1/20000 : ℝ)
  have hA : 0 < A := by positivity
  have hB : 0 < B := by positivity
  have hL' : A < (exclusive (g*m) l : ℝ) := (Nat.floor_lt (by positivity)).mp hL
  have hR' : A < (exclusive (g*m) k : ℝ) := (Nat.floor_lt (by positivity)).mp hR
  have hg' : (g : ℝ) ≤ B :=
    (show (g : ℝ) ≤ (⌊B⌋₊ : ℕ) by exact_mod_cast hgMax).trans (Nat.floor_le hB.le)
  have hmul : (exclusive (g*m) l : ℝ)*(exclusive (g*m) k : ℝ) ≤ (g : ℝ)*(m : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hg hm)
      (exclusive_pair_dvd (Nat.mul_pos hg hm).ne' hk hl hglcm)
  have hs : x^(1/6250 : ℝ)*B = A*A := by
    dsimp [A,B]
    rw [← Real.rpow_add hx, ← Real.rpow_add hx]
    norm_num
  have hc : x^(1/6250 : ℝ)*B < (m : ℝ)*B := by
    rw [hs]
    calc
      _ < (exclusive (g*m) l : ℝ)*(exclusive (g*m) k : ℝ) :=
        mul_lt_mul_of_pos hL' hR' hA (hA.trans hR')
      _ ≤ (g : ℝ)*(m : ℝ) := hmul
      _ ≤ _ := by rw [mul_comm (m : ℝ)]; exact mul_le_mul_of_nonneg_right hg' (by positivity)
  by_contra hnot
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_right (le_of_not_gt hnot) hB.le)) hc

private theorem row_kernel (L U D g R b : ℕ) (M : Finset ℕ) (B : ℝ)
    (hD : 1 ≤ D) (hg : 1 ≤ g) (hgD : g.Coprime D)
    (hB : 0 ≤ B) (hDcard : (D.divisors.card : ℝ) ≤ B)
    (hMcard : (M.card : ℝ) ≤ B)
    (hM : ∀ m ∈ M, 2 ≤ m ∧ m.Coprime D ∧ m^2 ≤ R ∧ (m.divisors.card : ℝ) ≤ B) :
    |∑ m ∈ M, ∑ r ∈ (Ico L U).filter (fun r => r.Coprime D ∧ Nat.ModEq g r b),
        ∑ d ∈ m.divisors.filter (fun d => d ∣ ((r-b)+(b-r))/g),
          (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ)| ≤
      B^3 * Real.sqrt (R : ℝ) := by
  classical
  let f : ℕ → ℝ := fun m =>
    ∑ r ∈ (Ico L U).filter (fun r => r.Coprime D ∧ Nat.ModEq g r b),
      ∑ d ∈ m.divisors.filter (fun d => d ∣ ((r-b)+(b-r))/g),
        (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ)
  have hf (m : ℕ) (hm : m ∈ M) : |f m| ≤ B^2 * Real.sqrt (R : ℝ) := by
    obtain ⟨hm₂,hmD,hmR,hmcard⟩ := hM m hm
    have hm0 : 0 < m := by omega
    have hmRs : (m : ℝ) ≤ Real.sqrt (R : ℝ) := by
      apply (Real.le_sqrt (by positivity) (by positivity)).2
      exact_mod_cast hmR
    have hsum : (∑ d ∈ m.divisors, (d : ℝ)) ≤ B*Real.sqrt (R : ℝ) := by
      calc
        _ ≤ ∑ _d ∈ m.divisors, Real.sqrt (R : ℝ) := by
          apply sum_le_sum
          intro d hd
          have hd' : (d : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast Nat.le_of_dvd hm0 (Nat.dvd_of_mem_divisors hd)
          exact hd'.trans hmRs
        _ = (m.divisors.card : ℝ)*Real.sqrt (R : ℝ) := by simp [nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hmcard (by positivity)
    calc
      _ ≤ (D.divisors.card : ℝ) * ∑ d ∈ m.divisors, (d : ℝ) :=
        endpoint L U D g m b hD hg hm₂ hgD hmD
      _ ≤ B*(B*Real.sqrt (R : ℝ)) :=
        mul_le_mul hDcard hsum (by positivity) hB
      _ = _ := by ring
  calc
    _ ≤ ∑ m ∈ M, |f m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _m ∈ M, B^2 * Real.sqrt (R : ℝ) := sum_le_sum hf
    _ = (M.card : ℝ) * (B^2 * Real.sqrt (R : ℝ)) := by simp [nsmul_eq_mul]
    _ ≤ B*(B^2*Real.sqrt (R : ℝ)) := mul_le_mul_of_nonneg_right hMcard (by positivity)
    _ = _ := by ring

private theorem weighted_pairs (N G : ℕ) (hN : 3 ≤ N) (Z : ℝ) (hZ : 0 ≤ Z)
    (X : Finset (ℕ × ℕ)) (Y : ℕ × ℕ → Finset (ℕ × ℕ))
    (F : ℕ × ℕ → ℕ × ℕ → ℝ)
    (hX : X ⊆ ((Icc 1 N ×ˢ Icc 1 N).filter fun x : ℕ × ℕ => x.1*x.2 ≤ N))
    (hY : ∀ x ∈ X, Y x ⊆ ((Icc 1 N ×ˢ Icc 1 N).filter fun y : ℕ × ℕ => y.1*y.2 ≤ N))
    (hF : ∀ x ∈ X, ∀ y ∈ Y x,
      let k := x.1*x.2
      let l := y.1*y.2
      let g := k.gcd l
      g ∈ Icc 1 G ∧ |F x y| ≤ Z * ((g : ℝ) / (k : ℝ)) * ((g : ℝ) / (l : ℝ))) :
    let w : ℕ × ℕ → ℝ := fun x =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    |∑ x ∈ X, ∑ y ∈ Y x, w x*w y*F x y| ≤
      Z * (G : ℝ) * (2*(Real.log (N : ℝ))^2)^2 := by
  classical
  intro w
  let T := (Icc 1 N ×ˢ Icc 1 N).filter fun x : ℕ × ℕ => x.1*x.2 ≤ N
  let f : ℕ → ℕ × ℕ → ℝ := fun g x =>
    if g ∣ x.1*x.2 then (g : ℝ)*(|w x| / ((x.1*x.2 : ℕ) : ℝ)) else 0
  let H : ℝ := 2*(Real.log (N : ℝ))^2
  have hf (g : ℕ) (x : ℕ × ℕ) : 0 ≤ f g x := by
    dsimp [f]
    split <;> positivity
  have hsum (g : ℕ) (hg : g ∈ Icc 1 G) : (∑ x ∈ T, f g x) ≤ H := by
    have hg₁ : 1 ≤ g := (mem_Icc.mp hg).1
    have hg₀ : 0 < (g : ℝ) := by exact_mod_cast hg₁
    calc
      _ = (g : ℝ) * ∑ x ∈ T.filter (fun x => g ∣ x.1*x.2),
          |w x| / ((x.1*x.2 : ℕ) : ℝ) := by
        conv_rhs => rw [mul_sum, sum_filter]
      _ ≤ (g : ℝ) * (H / (g : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hg₀.le
        simpa only [T, H, w, filter_filter] using
          (AlpogeAquilaCutoffGap.sum_y_dvd_w_le g N hg₁ hN)
      _ = H := by field_simp
  have hterm (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ Y x) :
      |w x*w y*F x y| ≤ ∑ g ∈ Icc 1 G, Z*f g x*f g y := by
    let k := x.1*x.2
    let l := y.1*y.2
    let g := k.gcd l
    obtain ⟨hg,hb⟩ := hF x hx y hy
    calc
      _ = |w x| * |w y| * |F x y| := by simp only [abs_mul]
      _ ≤ |w x| * |w y| * (Z*((g : ℝ)/(k : ℝ))*((g : ℝ)/(l : ℝ))) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
      _ = Z*f g x*f g y := by
        dsimp [f]
        rw [ite_eq_left (Nat.gcd_dvd_left k l), ite_eq_left (Nat.gcd_dvd_right k l)]
        ring
      _ ≤ _ := Finset.single_le_sum (fun j hj => mul_nonneg (mul_nonneg hZ (hf j x)) (hf j y)) hg
  calc
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y x, |w x*w y*F x y| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      exact sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y x, ∑ g ∈ Icc 1 G, Z*f g x*f g y :=
      sum_le_sum fun x hx => sum_le_sum fun y hy => hterm x hx y hy
    _ ≤ ∑ x ∈ T, ∑ y ∈ T, ∑ g ∈ Icc 1 G, Z*f g x*f g y := by
      calc
        _ ≤ ∑ x ∈ X, ∑ y ∈ T, ∑ g ∈ Icc 1 G, Z*f g x*f g y := by
          apply sum_le_sum
          intro x hx
          exact sum_le_sum_of_subset_of_nonneg (hY x hx) fun y _ _ =>
            sum_nonneg fun g _ => mul_nonneg (mul_nonneg hZ (hf g x)) (hf g y)
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg hX fun x _ _ =>
          sum_nonneg fun y _ => sum_nonneg fun g _ => mul_nonneg (mul_nonneg hZ (hf g x)) (hf g y)
    _ = ∑ g ∈ Icc 1 G, Z*(∑ x ∈ T, f g x)^2 := by
      simp_rw [Finset.sum_comm (s:=T) (t:=Icc 1 G)]
      apply sum_congr rfl
      intro g hg
      simp_rw [← mul_sum, ← sum_mul, ← mul_sum, pow_two, mul_assoc]
    _ ≤ ∑ _g ∈ Icc 1 G, Z*H^2 := by
      apply sum_le_sum
      intro g hg
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (sum_nonneg fun x _ => hf g x) (hsum g hg) 2) hZ
    _ = _ := by
      simp [Nat.card_Icc, H]; ring


private noncomputable def periods (N k l R : ℕ) : Finset ℕ :=
  let g := k.gcd l
  ((k.lcm l)/g).divisors.filter (fun m =>
    g*m^2 ≤ R ∧
    ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ < exclusive (g*m) l ∧
    ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊ < exclusive (g*m) k)

private def roots (N a q t k l : ℕ) : Finset ℕ :=
  (Finset.range (k.lcm l)).filter fun b : ℕ =>
    Nat.ModEq k (a*q*b) N ∧ Nat.ModEq l (a*t*b) N

private noncomputable def shortKernel (N a q t D k l R : ℕ) (I : Finset ℕ) : ℝ :=
  let g := k.gcd l
  (∑ b ∈ roots N a q t k l,
    ∑ m ∈ periods N k l R,
      ∑ r ∈ I.filter (fun r => r.Coprime D ∧ Nat.ModEq g r b),
        ∑ d ∈ m.divisors.filter (fun d => d ∣ ((r-b)+(b-r))/g),
          (d : ℝ)*(ArithmeticFunction.moebius (m/d) : ℝ)) / (((k.lcm l)/g : ℕ) : ℝ)

private theorem kernel_majorant (N a q t D k l R L U : ℕ) (B : ℝ)
    (hN : 1 ≤ N) (hk : 1 ≤ k) (hl : 1 ≤ l) (hD : 1 ≤ D)
    (hklD : (k.lcm l).Coprime D) (hkq : k.Coprime (a*q)) (hlt : l.Coprime (a*t))
    (hgap : k.gcd l ∣ max q t-min q t)
    (hgMax : k.gcd l ≤ ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊)
    (hB : 0 ≤ B) (hDcard : (D.divisors.card : ℝ) ≤ B)
    (hτ : ∀ n : ℕ, 1 ≤ n → n ≤ k.lcm l → (n.divisors.card : ℝ) ≤ B) :
    |shortKernel N a q t D k l R (Ico L U)| ≤
      B^3 * Real.sqrt (R : ℝ) *
        (((k.gcd l : ℕ) : ℝ)/(k : ℝ)) *
        (((k.gcd l : ℕ) : ℝ)/(l : ℝ)) := by
  classical
  let g := k.gcd l
  let s := k.lcm l
  let M := periods N k l R
  have hg : 1 ≤ g := Nat.gcd_pos_of_pos_left l hk
  have hs : 1 ≤ s := Nat.lcm_pos hk hl
  have hgs : g ∣ s := (Nat.gcd_dvd_left k l).trans (Nat.dvd_lcm_left k l)
  have hsdiv : 1 ≤ s/g := Nat.div_pos (Nat.le_of_dvd hs hgs) hg
  have hgD : g.Coprime D := hklD.of_dvd_left hgs
  have hMcard : (M.card : ℝ) ≤ B :=
    (show (M.card : ℝ) ≤ ((s/g).divisors.card : ℝ) by
      exact_mod_cast Finset.card_filter_le _ _).trans (hτ _ hsdiv (Nat.div_le_self s g))
  have hM (m : ℕ) (hm : m ∈ M) :
      2 ≤ m ∧ m.Coprime D ∧ m^2 ≤ R ∧ (m.divisors.card : ℝ) ≤ B := by
    have hh := Finset.mem_filter.mp hm
    have hm₁ : 1 ≤ m := Nat.pos_of_mem_divisors hh.1
    have hms : m ∣ s/g := Nat.dvd_of_mem_divisors hh.1
    have hgms : g*m ∣ s := (Nat.dvd_div_iff_mul_dvd hgs).mp hms
    have hms' : m ∣ s := (dvd_mul_left m g).trans hgms
    have hmPow : (N : ℝ)^(1/6250 : ℝ) < (m : ℝ) :=
      short_support_bound N g m k l hN hg hm₁ (by omega) (by omega) hgms hgMax hh.2.2.1 hh.2.2.2
    have h1 : (1 : ℝ) ≤ (N : ℝ)^(1/6250 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast hN) (by norm_num)
    have hm₂ : 2 ≤ m := by exact_mod_cast (h1.trans_lt hmPow)
    refine ⟨hm₂,hklD.of_dvd_left hms',?_,hτ _ hm₁ (Nat.le_of_dvd hs hms')⟩
    exact (by simpa using Nat.mul_le_mul_right (m^2) hg : m^2 ≤ g*m^2).trans hh.2.1
  obtain ⟨b,hb,hunique⟩ :=
    AlpogeAquilaCutoffGap.crt_system_unique_and_exists N a q t k l hk hl hkq hlt hgap
  have he : roots N a q t k l = {b} := by
    ext x
    simp only [Finset.mem_singleton]
    constructor
    · intro hx
      exact hunique x hx
    · rintro rfl
      exact hb
  have hnorm : ((s/g : ℕ) : ℝ) * (g : ℝ)^2 = (k : ℝ)*(l : ℝ) := by
    have hh : (s/g)*g^2 = k*l := calc
      _ = ((s/g)*g)*g := by ring
      _ = s*g := by rw [Nat.div_mul_cancel hgs]
      _ = k*l := by rw [mul_comm]; exact Nat.gcd_mul_lcm k l
    exact_mod_cast hh
  have hratio : ((s/g : ℕ) : ℝ)⁻¹ = ((g : ℝ)/(k : ℝ))*((g : ℝ)/(l : ℝ)) := by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    have hl' : (l : ℝ) ≠ 0 := by exact_mod_cast (show l ≠ 0 by omega)
    have hs' : ((s/g : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show s/g ≠ 0 by omega)
    field_simp
    nlinarith only [hnorm]
  dsimp only [shortKernel]
  have haabs : |(((k.lcm l)/(k.gcd l) : ℕ) : ℝ)| =
      (((k.lcm l)/(k.gcd l) : ℕ) : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
  rw [he, Finset.sum_singleton, abs_div, haabs, div_eq_mul_inv]
  rw [show (((k.lcm l)/(k.gcd l) : ℕ) : ℝ)⁻¹ = _ from hratio]
  calc
    _ ≤ (B^3 * Real.sqrt (R : ℝ)) * (((g : ℝ)/(k : ℝ))*((g : ℝ)/(l : ℝ))) :=
      mul_le_mul_of_nonneg_right (row_kernel L U D g R b M B hD hg hgD hB hDcard hMcard hM)
        (by positivity)
    _ = _ := by ring

private theorem periods_empty (N k l R : ℕ) (hN : 1 ≤ N)
    (hk : k ≠ 0) (hl : l ≠ 0) (hgMax : k.gcd l ≤ ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊)
    (hR : ¬ (N : ℝ)^(2/6250 : ℝ) ≤ (R : ℝ)) :
    periods N k l R = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro m hm
  obtain ⟨hmd,hgr,hlm,hkm⟩ := Finset.mem_filter.mp hm
  have hg : 1 ≤ k.gcd l := Nat.gcd_pos_of_pos_left l (Nat.pos_of_ne_zero hk)
  have hgds : k.gcd l ∣ k.lcm l :=
    (Nat.gcd_dvd_left k l).trans (Nat.dvd_lcm_left k l)
  have hd : k.gcd l*m ∣ k.lcm l :=
    (Nat.dvd_div_iff_mul_dvd hgds).1 (Nat.dvd_of_mem_divisors hmd)
  have h := short_support_bound N (k.gcd l) m k l hN hg (Nat.pos_of_mem_divisors hmd)
    hk hl hd hgMax hlm hkm
  have hN' : (0 : ℝ) ≤ N := by positivity
  have hpow : (N : ℝ)^(2/6250 : ℝ) = ((N : ℝ)^(1/6250 : ℝ))^2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN']
    norm_num
  apply hR
  rw [hpow]
  have hmR : m^2 ≤ R :=
    (show m^2 ≤ k.gcd l*m^2 by simpa using Nat.mul_le_mul_right (m^2) hg).trans hgr
  exact (pow_le_pow_left₀ (by positivity) h.le 2).trans (by exact_mod_cast hmR)

private theorem uniform_budget :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 4 ≤ N →
      ∃ B : ℝ, 1 ≤ B ∧
        (∀ n : ℕ, 1 ≤ n → n ≤ N^16 → (n.divisors.card : ℝ) ≤ B) ∧
        2*(Real.log (N : ℝ))^2 ≤ B ∧
        B^9*(N : ℝ)^(-(11/100000 : ℝ)) ≤ C*(N : ℝ)^(-(1/10000 : ℝ)) := by
  let δ : ℝ := 1/50000000
  have hd : 0 < δ := by norm_num [δ]
  obtain ⟨K,hK,hdiv⟩ := AlpogeAquilaCutoffGap.card_divisors_le_const_rpow δ hd
  let A := K + 2*(1/δ)^2 + 1
  have hA : 1 ≤ A := by dsimp [A]; nlinarith [sq_nonneg (1/δ)]
  refine ⟨A^9,by positivity,?_⟩
  intro N hN
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ : (0 : ℝ) < N := by linarith
  let X := (N : ℝ)^δ
  have hX : 1 ≤ X := Real.one_le_rpow hN₁ hd.le
  refine ⟨A*X^16,one_le_mul_of_one_le_of_one_le hA (one_le_pow₀ hX),?_,?_,?_⟩
  · intro n hn hlim
    calc
      _ ≤ K*(n : ℝ)^δ := hdiv n hn
      _ ≤ K*((N : ℝ)^16)^δ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hlim) hd.le) hK.le
      _ = K*X^16 := by
        dsimp [X]
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN₀.le,
          ← Real.rpow_mul hN₀.le, mul_comm _ δ]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [A]; nlinarith [sq_nonneg (1/δ)]) (by positivity)
  · have hlog := AlpogeAquilaCutoffGap.log_le_inv_mul_rpow δ hd hN₁
    calc
      _ ≤ 2*((1/δ)*X)^2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.log_nonneg hN₁) hlog _) (by norm_num)
      _ = (2*(1/δ)^2)*X^2 := by ring
      _ ≤ A*X^16 := mul_le_mul (by dsimp [A]; linarith)
        (pow_le_pow_right₀ hX (by norm_num)) (by positivity) (by positivity)
  · rw [mul_pow, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hpow : (X^16)^9 = (N : ℝ)^(δ*144) := by
      dsimp [X]
      rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hN₀.le]
      norm_num
    rw [hpow, ← Real.rpow_add hN₀]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by norm_num [δ])

private theorem row_card (I : Finset ℕ) (R : ℕ) (hI : I ⊆ Finset.Ico R (2*R)) :
    I.card ≤ R := by
  have hc := Finset.card_le_card hI
  rw [Nat.card_Ico] at hc
  omega

private theorem sum_le_card_mul (S : Finset ℕ) (f : ℕ → ℝ) (W : ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ W) : |∑ i ∈ S, f i| ≤ (S.card : ℝ) * W := by
  calc
    _ ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, W := Finset.sum_le_sum hf
    _ = _ := by simp

private theorem outer_budget (N R : ℕ) (hR : 0 < R)
    (Q : Finset ℕ) (T V : ℕ → Finset ℕ)
    (I : ℕ → ℕ → ℕ → ℕ → Finset ℕ) (A : ℕ → ℕ → ℝ)
    (F : ℕ → ℕ → ℕ → ℕ → ℝ) (J Z : ℝ)
    (hJ : 0 ≤ J) (hZ : 0 ≤ Z) (hQ : Q.card * R ≤ N)
    (hqn : ∀ q ∈ Q, q ≤ N) (hT : ∀ q ∈ Q, T q ⊆ Q)
    (hV : ∀ q ∈ Q, V q ⊆ q.divisors)
    (hτ : ∀ n ≤ N, (n.divisors.card : ℝ) ≤ J)
    (hA : ∀ q ∈ Q, ∀ v ∈ V q, |A q v| ≤ ((q/v).divisors.card : ℝ))
    (hI : ∀ q ∈ Q, ∀ t ∈ T q, ∀ v ∈ V q, ∀ z ∈ V t,
      I q t v z ⊆ Finset.Ico R (2*R))
    (hF : ∀ q ∈ Q, ∀ t ∈ T q, ∀ v ∈ V q, ∀ z ∈ V t,
      |F q t v z| ≤ Z * ((I q t v z).card : ℝ)) :
    |∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ V q, ∑ z ∈ V t,
      A q v * A t z * F q t v z| ≤ (N:ℝ)^2 / (R:ℝ) * J^4 * Z := by
  have hv (q : ℕ) (hq : q ∈ Q) : ((V q).card : ℝ) ≤ J :=
    (by exact_mod_cast Finset.card_le_card (hV q hq) :
      ((V q).card : ℝ) ≤ (q.divisors.card : ℝ)) |>.trans (hτ q (hqn q hq))
  have ha (q : ℕ) (hq : q ∈ Q) (v : ℕ) (hv' : v ∈ V q) : |A q v| ≤ J :=
    (hA q hq v hv').trans (hτ _ ((Nat.div_le_self _ _).trans (hqn q hq)))
  let W : ℝ := J * J * (Z * R)
  have hw : 0 ≤ W := by dsimp [W]; positivity
  have hterm (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q)
      (v : ℕ) (hv' : v ∈ V q) (z : ℕ) (hz : z ∈ V t) :
      |A q v * A t z * F q t v z| ≤ W := by
    have htz := hT q hq ht
    have hi : ((I q t v z).card : ℝ) ≤ R := by
      exact_mod_cast row_card _ _ (hI q hq t ht v hv' z hz)
    have hf := (hF q hq t ht v hv' z hz).trans (mul_le_mul_of_nonneg_left hi hZ)
    rw [abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul (ha q hq v hv') (ha t htz z hz) (abs_nonneg _) hJ)
      hf (abs_nonneg _) (mul_nonneg hJ hJ)
  have hzsum (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q)
      (v : ℕ) (hv' : v ∈ V q) :
      |∑ z ∈ V t, A q v * A t z * F q t v z| ≤ J * W :=
    (sum_le_card_mul _ _ _ (hterm q hq t ht v hv')).trans
      (mul_le_mul_of_nonneg_right (hv t (hT q hq ht)) hw)
  have hvsum (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q) :
      |∑ v ∈ V q, ∑ z ∈ V t, A q v * A t z * F q t v z| ≤ J * (J * W) :=
    (sum_le_card_mul _ _ _ (hzsum q hq t ht)).trans
      (mul_le_mul_of_nonneg_right (hv q hq) (mul_nonneg hJ hw))
  have htsum (q : ℕ) (hq : q ∈ Q) :
      |∑ t ∈ T q, ∑ v ∈ V q, ∑ z ∈ V t, A q v * A t z * F q t v z| ≤
      (Q.card : ℝ) * (J * (J * W)) := by
    apply (sum_le_card_mul _ _ _ (hvsum q hq)).trans
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hJ (mul_nonneg hJ hw))
    exact_mod_cast Finset.card_le_card (hT q hq)
  have hc : (Q.card : ℝ) * R ≤ N := by exact_mod_cast hQ
  have hr : (0 : ℝ) < R := by exact_mod_cast hR
  have hqr : (Q.card : ℝ)^2 * R ≤ (N:ℝ)^2 / R := by
    apply (le_div_iff₀ hr).mpr
    calc
      _ = ((Q.card : ℝ) * R)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hc 2
  calc
    _ ≤ (Q.card : ℝ) * ((Q.card : ℝ) * (J * (J * W))) :=
      sum_le_card_mul _ _ _ htsum
    _ = (Q.card : ℝ)^2 * R * (J^4 * Z) := by dsimp [W]; ring
    _ ≤ (N:ℝ)^2 / R * (J^4 * Z) :=
      mul_le_mul_of_nonneg_right hqr (mul_nonneg (pow_nonneg hJ 4) hZ)
    _ = _ := by ring

private noncomputable def weight (N h U q v : ℕ) : ℝ :=
  ∑ d ∈ (q/v).divisors.filter (fun d => U < d ∧ U < (q/v)/d ∧
    d.Coprime h ∧ ((q/v)/d).Coprime h ∧ (N:ℝ)^(47/100:ℝ) < ((v*d:ℕ):ℝ)),
    (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)

private theorem weight_le (N h U q v : ℕ) : |weight N h U q v| ≤ ((q/v).divisors.card : ℝ) := by
  unfold weight
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ d ∈ (q/v).divisors.filter _, (1:ℝ) := by
      apply sum_le_sum
      intro d _
      rw [abs_mul]
      have ha : |(ArithmeticFunction.moebius d:ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hb : |(ArithmeticFunction.moebius ((q/v)/d):ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      simpa using mul_le_mul ha hb (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    _ ≤ _ := by simpa using (show (((q/v).divisors.filter _).card:ℝ) ≤ ((q/v).divisors.card:ℝ) by exact_mod_cast Finset.card_filter_le _ _)

end GoldbachShortPeriodResearch
open Finset

theorem Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientShortPeriod : (by
  classical
  exact
    let A := fun (N h U q v : ℕ) =>
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)
    let S := fun (N a q J : ℕ) =>
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))
    let w := fun x : ℕ × ℕ =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    let F := fun (N a q t D k l R : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      let g := k.gcd l
      let Bₛ := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
      let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
        (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ (s/g).divisors.filter (fun m =>
          g*m^2 ≤ R ∧ Bₛ < E (g*m) l ∧ Bₛ < E (g*m) k),
          ∑ r ∈ I.filter (fun r => r.Coprime D ∧ r % g = b % g),
            let u := ((r-b)+(b-r))/g
            ∑ d ∈ m.divisors.filter (fun d => d ∣ u),
              (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ)) / ((s/g : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let G₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2*R)).filter (fun r : ℕ =>
              M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
            ∑ x ∈ (S N a q J).filter (fun x : ℕ × ℕ => K < x.1*x.2), ∑ y ∈ (S N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
                (x.1*x.2).gcd (y.1*y.2) ≤ G₀ ∧
                (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
                A N h U q v * A N h U t z * w x * w y *
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) R I| ≤ C * ((N : ℝ)^2 / (R : ℝ)) * (N : ℝ)^(-(1/10000 : ℝ))) := by
  classical
  intro A S w F
  obtain ⟨C,hC,hbudget⟩ := GoldbachShortPeriodResearch.uniform_budget
  refine ⟨C,hC,4,le_rfl,?_⟩
  intro N hN hEven L U M J K G G₀ H a h V W R ha hh hha hco haL hhL hV hVW hW hR hRN
  intro Q VQ
  obtain ⟨B,hB,hτ,hlog,hsmall⟩ := hbudget N hN
  have hB0 : 0 ≤ B := by linarith
  have hN1 : 1 ≤ N := by omega
  have hN3 : 3 ≤ N := by omega
  have hτN (n : ℕ) (hn : 1 ≤ n) (hnN : n ≤ N) : (n.divisors.card : ℝ) ≤ B :=
    hτ n hn (hnN.trans (Nat.le_self_pow (by decide) N))
  let T (q : ℕ) := Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q))
  let I (q t v z : ℕ) := (Finset.Ico R (2*R)).filter fun r =>
    M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N
  let X (q : ℕ) := (S N a q J).filter fun x => K < x.1*x.2
  let Y (q t : ℕ) (x : ℕ × ℕ) := (S N a t J).filter fun y =>
    K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
    (x.1*x.2).gcd (y.1*y.2) ≤ G₀ ∧ (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t
  let D := h*N
  let Wt (q t v z : ℕ) (x y : ℕ × ℕ) :=
    GoldbachShortPeriodResearch.shortKernel N a q t D (x.1*x.2) (y.1*y.2) R (I q t v z)
  let FF (q t v z : ℕ) :=
    ∑ x ∈ X q, ∑ y ∈ Y q t x, w x*w y*Wt q t v z x y
  have hQg : Q ⊆ Finset.Icc 1 ((N-1)/(a*R)) := filter_subset _ _
  have hqR : Q.card * R ≤ N := by
    have hc : Q.card ≤ (N-1)/(a*R) := by
      simpa [Nat.card_Icc] using Finset.card_le_card hQg
    calc
      _ ≤ ((N-1)/(a*R))*R := Nat.mul_le_mul_right _ hc
      _ ≤ ((N-1)/(a*R))*(a*R) := Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul_right R ha)
      _ ≤ N-1 := Nat.div_mul_le_self _ _
      _ ≤ N := Nat.sub_le _ _
  have hqN (q : ℕ) (hq : q ∈ Q) : q ≤ N :=
    (Finset.mem_Icc.mp (hQg hq)).2.trans ((Nat.div_le_self _ _).trans (Nat.sub_le _ _))
  have hq1 (q : ℕ) (hq : q ∈ Q) : 1 ≤ q := (Finset.mem_Icc.mp (hQg hq)).1
  have hD : 1 ≤ D := Nat.mul_pos hh hN1
  have hDN : D ≤ N^16 := by
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hLn : L ≤ (N : ℝ) := by
      have hx : (0 : ℝ) < N := by linarith
      change Real.log (N : ℝ) ≤ _
      linarith [Real.log_le_sub_one_of_pos hx]
    have hp : (h : ℝ) ≤ (N : ℝ)^15 :=
      hhL.trans (pow_le_pow_left₀ (Real.log_nonneg hNr) hLn _)
    have hp' : h ≤ N^15 := by exact_mod_cast hp
    exact (Nat.mul_le_mul_right N hp').trans_eq (by ring)
  have hDτ := hτ D hD hDN
  let XY := ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter fun x : ℕ × ℕ => x.1*x.2 ≤ N)
  have hSX (q : ℕ) (x : ℕ × ℕ) (hx : x ∈ S N a q J) :
      x ∈ XY ∧ 1 ≤ x.1*x.2 ∧ x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N) := by
    obtain ⟨hh,hxN,hc⟩ := Finset.mem_filter.mp hx
    obtain ⟨hf,hs⟩ := Finset.mem_product.mp hh
    obtain ⟨hf₁,hf₂⟩ := Finset.mem_Icc.mp hf
    obtain ⟨hs₁,hs₂⟩ := Finset.mem_Icc.mp hs
    have hf₀ : 1 ≤ x.1 := by omega
    have hs₀ : 1 ≤ x.2 := by omega
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hf₀,hf₂⟩,Finset.mem_Icc.mpr ⟨hs₀,hs₂⟩⟩,hxN⟩,
      Nat.mul_pos hf₀ hs₀,hxN,hc⟩
  have hXV (q : ℕ) : X q ⊆ XY := fun x hx => (hSX q x (Finset.mem_filter.mp hx).1).1
  have hYV (q t : ℕ) (x : ℕ × ℕ) : Y q t x ⊆ XY :=
    fun y hy => (hSX t y (Finset.mem_filter.mp hy).1).1
  have hVQ (q : ℕ) : VQ q ⊆ q.divisors := filter_subset _ _
  have hA (q : ℕ) (_ : q ∈ Q) (v : ℕ) (_ : v ∈ VQ q) :
      |A N h U q v| ≤ ((q/v).divisors.card : ℝ) := GoldbachShortPeriodResearch.weight_le N h U q v
  let Z := B^5*(N : ℝ)^(-(11/100000 : ℝ))
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hf (q : ℕ) (hq : q ∈ Q) (t : ℕ) (ht : t ∈ T q)
      (v : ℕ) (hv : v ∈ VQ q) (z : ℕ) (hz : z ∈ VQ t) :
      |FF q t v z| ≤ Z * (((Finset.Ico R (2*R)).card : ℕ) : ℝ) := by
    have htQ : t ∈ Q := (Finset.mem_filter.mp ht).1
    have hCardR : (Finset.Ico R (2*R)).card = R := by rw [Nat.card_Ico]; omega
    rw [hCardR]
    by_cases hRbig : (N : ℝ)^(2/6250 : ℝ) ≤ (R : ℝ)
    · obtain ⟨Lᵢ,Uᵢ,hI⟩ :=
        AlpogeAquilaCutoffGap.interval_I_is_Ico R M q v t z a N hN1 ha (hq1 q hq) (hq1 t htQ)
      have hp (x : ℕ × ℕ) (hx : x ∈ X q) (y : ℕ × ℕ) (hy : y ∈ Y q t x) :
          let k := x.1*x.2
          let l := y.1*y.2
          let g := k.gcd l
          g ∈ Finset.Icc 1 G₀ ∧ |Wt q t v z x y| ≤
            (B^3*Real.sqrt (R : ℝ))*((g : ℝ)/(k : ℝ))*((g : ℝ)/(l : ℝ)) := by
        obtain ⟨_,hk,hkN,hkco⟩ := hSX q x (Finset.mem_filter.mp hx).1
        obtain ⟨_,hl,hlN,hlco⟩ := hSX t y (Finset.mem_filter.mp hy).1
        obtain ⟨_,_,_,hgMax,hgap⟩ := Finset.mem_filter.mp hy
        let k := x.1*x.2
        let l := y.1*y.2
        change k.gcd l ∈ Finset.Icc 1 G₀ ∧ _
        refine ⟨Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left l hk,hgMax⟩,?_⟩
        have hkq : k.Coprime (a*q) := hkco.of_dvd_right (dvd_mul_right _ _)
        have hlt : l.Coprime (a*t) := hlco.of_dvd_right (dvd_mul_right _ _)
        have hkD : k.Coprime D :=
          hkco.of_dvd_right (Nat.mul_dvd_mul_right (hha.trans (dvd_mul_right _ _)) N)
        have hlD : l.Coprime D :=
          hlco.of_dvd_right (Nat.mul_dvd_mul_right (hha.trans (dvd_mul_right _ _)) N)
        have hkl : k.lcm l ≤ k*l :=
          Nat.le_of_dvd (Nat.mul_pos hk hl) (Nat.lcm_dvd_mul k l)
        have hklD := (hkD.mul_left hlD).of_dvd_left (Nat.lcm_dvd_mul k l)
        have hklN : k.lcm l ≤ N^16 :=
          hkl.trans ((Nat.mul_le_mul hkN hlN).trans (by
            simpa [pow_two] using Nat.pow_le_pow_right hN1 (by decide : 2 ≤ 16)))
        change |GoldbachShortPeriodResearch.shortKernel N a q t D k l R (I q t v z)| ≤ _
        change I q t v z = Finset.Ico Lᵢ Uᵢ at hI
        rw [hI]
        exact GoldbachShortPeriodResearch.kernel_majorant N a q t D k l R Lᵢ Uᵢ B hN1
          hk hl hD hklD hkq hlt hgap hgMax hB0 hDτ
          (fun n hn hnkl => hτ n hn (hnkl.trans hklN))
      have houter :=
        GoldbachShortPeriodResearch.weighted_pairs N G₀ hN3 (B^3*Real.sqrt (R : ℝ))
          (by positivity) (X q) (Y (q:=q) t) (Wt q t v z) (hXV q) (fun x _ => hYV q t x) hp
      have hGfloor : (G₀ : ℝ) ≤ (N : ℝ)^(1/20000 : ℝ) := Nat.floor_le (by positivity)
      have hSc : (G₀ : ℝ)*Real.sqrt (R : ℝ) ≤ (R : ℝ)*(N : ℝ)^(-(11/100000 : ℝ)) := by
        apply (mul_le_mul_of_nonneg_right hGfloor (Real.sqrt_nonneg _)).trans
        rw [Real.sqrt_eq_rpow]
        exact GoldbachShortPeriodResearch.short_period_exponent_budget
          (by exact_mod_cast hN1) hRbig
      calc
        |FF q t v z| ≤ (B^3*Real.sqrt (R : ℝ))*(G₀ : ℝ)*(2*(Real.log (N : ℝ))^2)^2 := houter
        _ = (B^3*((G₀ : ℝ)*Real.sqrt (R : ℝ)))*(2*(Real.log (N : ℝ))^2)^2 := by ring
        _ ≤ (B^3*((R : ℝ)*(N : ℝ)^(-(11/100000 : ℝ))))*B^2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hSc (by positivity))
            (pow_le_pow_left₀ (by positivity) hlog 2) (by positivity) (by positivity)
        _ = _ := by dsimp [Z]; ring
    · have hzF : FF q t v z = 0 := by
        unfold FF
        apply sum_eq_zero
        intro x hx
        apply sum_eq_zero
        intro y hy
        obtain ⟨_,hk,_,_⟩ := hSX q x (Finset.mem_filter.mp hx).1
        obtain ⟨_,hl,_,_⟩ := hSX t y (Finset.mem_filter.mp hy).1
        have hgMax := (Finset.mem_filter.mp hy).2.2.2.1
        have he := GoldbachShortPeriodResearch.periods_empty N (x.1*x.2) (y.1*y.2) R
          hN1 (by omega) (by omega) hgMax hRbig
        simp [Wt, GoldbachShortPeriodResearch.shortKernel, he]
      rw [hzF, abs_zero]
      positivity
  have hmain := GoldbachShortPeriodResearch.outer_budget N R hR Q T VQ (fun _ _ _ _ => Finset.Ico R (2*R))
    (A N h U) FF B Z hB0 hZ hqR hqN (fun _ _ => filter_subset _ _)
    (fun q _ => hVQ q) (fun n hn => by
      by_cases hz : n = 0
      · subst n
        simpa using hB0
      · exact hτN n (Nat.pos_of_ne_zero hz) hn)
    hA (fun _ _ _ _ _ _ _ _ => Subset.rfl) hf
  have heq :
      (∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ VQ q, ∑ z ∈ VQ t,
        ∑ x ∈ X q, ∑ y ∈ Y q t x, A N h U q v * A N h U t z * w x * w y * Wt q t v z x y)
      = ∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ VQ q, ∑ z ∈ VQ t, A N h U q v * A N h U t z * FF q t v z := by
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro t ht
    apply sum_congr rfl
    intro v hv
    apply sum_congr rfl
    intro z hz
    dsimp only [FF]
    simp_rw [mul_sum]
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    ring
  change |∑ q ∈ Q, ∑ t ∈ T q, ∑ v ∈ VQ q, ∑ z ∈ VQ t,
        ∑ x ∈ X q, ∑ y ∈ Y q t x, A N h U q v * A N h U t z * w x * w y * Wt q t v z x y| ≤ _
  rw [heq]
  apply hmain.trans
  calc
    _ = ((N : ℝ)^2/(R : ℝ))*(B^9*(N : ℝ)^(-(11/100000 : ℝ))) := by dsimp [Z]; ring
    _ ≤ ((N : ℝ)^2/(R : ℝ))*(C*(N : ℝ)^(-(1/10000 : ℝ))) :=
      mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by ring
