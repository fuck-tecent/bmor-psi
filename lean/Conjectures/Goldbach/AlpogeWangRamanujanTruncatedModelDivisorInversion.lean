import Mathlib

open Finset

private lemma totient_cast_ne_zero {k : ℕ} (hk : 0 < k) : (k.totient : ℂ) ≠ 0 := by
  rw [Ne, Nat.cast_eq_zero, Nat.totient_eq_zero]
  exact hk.ne'

private lemma gcd_ne_zero_of_pos {r n : ℕ} (hr : 0 < r) : r.gcd n ≠ 0 := by
  intro h
  have hdvd : r.gcd n ∣ r := Nat.gcd_dvd_left r n
  rw [h] at hdvd
  exact hr.ne' (Nat.eq_zero_of_zero_dvd hdvd)

private lemma term_eq_weight {r d n : ℕ} (hr : 0 < r)
    (hd : d ∈ (r.gcd n).divisors) :
    (ArithmeticFunction.moebius r : ℂ) *
        ((d : ℂ) * (ArithmeticFunction.moebius (r / d) : ℂ)) /
      (r.totient : ℂ) =
      if Nat.Coprime (r / d) d then
        ((d : ℂ) * (ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
          ((ArithmeticFunction.moebius (r / d) : ℂ) ^ 2 / ((r / d).totient : ℂ))
      else 0 := by
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdr : d ∣ r :=
    (Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1).1
  have hmul : d * (r / d) = r := Nat.mul_div_cancel' hdr
  have hmpos : 0 < r / d := Nat.div_pos (Nat.le_of_dvd hr hdr) hdpos
  set m := r / d
  by_cases hcop : Nat.Coprime m d
  · rw [ite_eq_left hcop]
    by_cases hsf : Squarefree r
    · have hsfmul : Squarefree (d * m) := by rwa [hmul]
      have hμ : ArithmeticFunction.moebius r =
          ArithmeticFunction.moebius d * ArithmeticFunction.moebius m := by
        rw [← hmul]
        exact ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop.symm.gcd_eq_one
      have hφ : r.totient = d.totient * m.totient := by
        rw [← hmul]
        exact Nat.totient_mul hcop.symm
      have hdφ := totient_cast_ne_zero hdpos
      have hmφ := totient_cast_ne_zero hmpos
      have hrφ := totient_cast_ne_zero hr
      rw [hμ, hφ]
      push_cast
      field_simp [hdφ, hmφ]
    · have hμr : ArithmeticFunction.moebius r = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf
      rw [hμr]
      simp only [Int.cast_zero, zero_mul, zero_div]
      have hns : ¬ (Squarefree d ∧ Squarefree m) := by
        intro h
        apply hsf
        rw [← hmul]
        exact (Nat.squarefree_mul hcop.symm).mpr h
      by_cases hsd : Squarefree d
      · have hsm : ¬ Squarefree m := fun hm => hns ⟨hsd, hm⟩
        have hμm : ArithmeticFunction.moebius m = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsm
        rw [hμm]
        simp
      · have hμd : ArithmeticFunction.moebius d = 0 :=
          ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsd
        rw [hμd]
        simp
  · rw [ite_eq_right hcop]
    by_cases hsf : Squarefree r
    · have hsfmul : Squarefree (d * m) := by rwa [hmul]
      exact (hcop (Nat.coprime_of_squarefree_mul hsfmul).symm).elim
    · have hμr : ArithmeticFunction.moebius r = 0 :=
        ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf
      rw [hμr]
      simp

private def pairs (R n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Icc 1 R).sigma fun r => (r.gcd n).divisors

private def pairs' (R n : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  ((Icc 1 R).filter fun d => d ∣ n).sigma fun d => Icc 1 (R / d)

private lemma mem_pairs_map {R n : ℕ} {x : Σ _ : ℕ, ℕ} (hx : x ∈ pairs R n) :
    (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ) ∈ pairs' R n := by
  rcases x with ⟨r, d⟩
  simp only [pairs, pairs', mem_sigma, mem_filter, mem_Icc] at hx ⊢
  obtain ⟨⟨hr1, hrR⟩, hd⟩ := hx
  have hrpos : 0 < r := hr1
  have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
  have hdg : d ∣ r.gcd n := (Nat.mem_divisors.mp hd).1
  have hdr : d ∣ r := hdg.trans (Nat.gcd_dvd_left r n)
  have hdn : d ∣ n := hdg.trans (Nat.gcd_dvd_right r n)
  have hdle : d ≤ r := Nat.le_of_dvd hrpos hdr
  have hmpos : 0 < r / d := Nat.div_pos hdle hdpos
  have hmle : r / d ≤ R / d := by
    refine (Nat.le_div_iff_mul_le hdpos).2 ?_
    simpa [mul_comm] using (Nat.div_mul_le_self r d).trans hrR
  exact ⟨⟨⟨hdpos, hdle.trans hrR⟩, hdn⟩, ⟨hmpos, hmle⟩⟩

private lemma mem_pairs_inv {R n : ℕ} {y : Σ _ : ℕ, ℕ} (hy : y ∈ pairs' R n) :
    (⟨y.1 * y.2, y.1⟩ : Σ _ : ℕ, ℕ) ∈ pairs R n := by
  rcases y with ⟨d, m⟩
  simp only [pairs, pairs', mem_sigma, mem_filter, mem_Icc] at hy ⊢
  obtain ⟨⟨⟨hd1, hdR⟩, hdn⟩, ⟨hm1, hmR⟩⟩ := hy
  have hdpos : 0 < d := hd1
  have hmpos : 0 < m := hm1
  have hprod1 : 1 ≤ d * m := Nat.mul_le_mul hd1 hm1
  have hprodR : d * m ≤ R := by
    have hle : d * m ≤ d * (R / d) := Nat.mul_le_mul_left d hmR
    exact hle.trans (Nat.mul_div_le R d)
  have hrpos : 0 < d * m := hprod1
  have hgcd : (d * m).gcd n ≠ 0 := gcd_ne_zero_of_pos hrpos
  have hdvd : d ∣ (d * m).gcd n := Nat.dvd_gcd (Nat.dvd_mul_right d m) hdn
  exact ⟨⟨hprod1, hprodR⟩, Nat.mem_divisors.mpr ⟨hdvd, hgcd⟩⟩

private lemma pairs_left_inv {R n : ℕ} {x : Σ _ : ℕ, ℕ} (hx : x ∈ pairs R n) :
    (⟨x.2 * (x.1 / x.2), x.2⟩ : Σ _ : ℕ, ℕ) = x := by
  rcases x with ⟨r, d⟩
  simp only [pairs, mem_sigma, mem_Icc] at hx
  obtain ⟨⟨hr1, _⟩, hd⟩ := hx
  have hrpos : 0 < r := hr1
  have hdr : d ∣ r :=
    ((Nat.dvd_gcd_iff.mp (Nat.mem_divisors.mp hd).1).1)
  refine Sigma.ext (Nat.mul_div_cancel' hdr) ?_
  rfl

private lemma pairs_right_inv {R n : ℕ} {y : Σ _ : ℕ, ℕ} (hy : y ∈ pairs' R n) :
    (⟨y.1, y.1 * y.2 / y.1⟩ : Σ _ : ℕ, ℕ) = y := by
  rcases y with ⟨d, m⟩
  simp only [pairs', mem_sigma, mem_filter, mem_Icc] at hy
  obtain ⟨⟨⟨hd1, _⟩, _⟩, _⟩ := hy
  have hdpos : 0 < d := hd1
  refine Sigma.ext rfl ?_
  exact heq_of_eq (Nat.mul_div_cancel_left m hdpos)

private lemma model_eq (R n : ℕ) :
    (∑ r ∈ Icc 1 R,
        (ArithmeticFunction.moebius r : ℂ) *
          (∑ d ∈ (r.gcd n).divisors,
            (d : ℂ) * (ArithmeticFunction.moebius (r / d) : ℂ)) /
          (r.totient : ℂ)) =
      ∑ d ∈ (Icc 1 R).filter (fun d => d ∣ n),
        (d : ℂ) * (ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ) *
          ∑ m ∈ (Icc 1 (R / d)).filter (Nat.Coprime · d),
            (ArithmeticFunction.moebius m : ℂ) ^ 2 / (m.totient : ℂ) := by
  have hexpand :
      (∑ r ∈ Icc 1 R,
          (ArithmeticFunction.moebius r : ℂ) *
            (∑ d ∈ (r.gcd n).divisors,
              (d : ℂ) * (ArithmeticFunction.moebius (r / d) : ℂ)) /
            (r.totient : ℂ)) =
        ∑ r ∈ Icc 1 R, ∑ d ∈ (r.gcd n).divisors,
          (ArithmeticFunction.moebius r : ℂ) *
              ((d : ℂ) * (ArithmeticFunction.moebius (r / d) : ℂ)) /
            (r.totient : ℂ) := by
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum, sum_div]
  rw [hexpand]
  have hsigma :
      (∑ r ∈ Icc 1 R, ∑ d ∈ (r.gcd n).divisors,
          (ArithmeticFunction.moebius r : ℂ) *
              ((d : ℂ) * (ArithmeticFunction.moebius (r / d) : ℂ)) /
            (r.totient : ℂ)) =
        ∑ x ∈ pairs R n,
          (ArithmeticFunction.moebius x.1 : ℂ) *
              ((x.2 : ℂ) * (ArithmeticFunction.moebius (x.1 / x.2) : ℂ)) /
            (x.1.totient : ℂ) := by
    rw [pairs, sum_sigma]
  rw [hsigma]
  have hbij :
      (∑ x ∈ pairs R n,
          (ArithmeticFunction.moebius x.1 : ℂ) *
              ((x.2 : ℂ) * (ArithmeticFunction.moebius (x.1 / x.2) : ℂ)) /
            (x.1.totient : ℂ)) =
        ∑ y ∈ pairs' R n,
          (ArithmeticFunction.moebius (y.1 * y.2) : ℂ) *
              ((y.1 : ℂ) * (ArithmeticFunction.moebius (y.1 * y.2 / y.1) : ℂ)) /
            ((y.1 * y.2).totient : ℂ) := by
    refine sum_nbij'
      (fun x : Σ _ : ℕ, ℕ => (⟨x.2, x.1 / x.2⟩ : Σ _ : ℕ, ℕ))
      (fun y : Σ _ : ℕ, ℕ => (⟨y.1 * y.2, y.1⟩ : Σ _ : ℕ, ℕ))
      (fun x hx => mem_pairs_map hx)
      (fun y hy => mem_pairs_inv hy)
      (fun x hx => pairs_left_inv hx)
      (fun y hy => pairs_right_inv hy)
      ?_
    intro x hx
    rcases x with ⟨r, d⟩
    have hdpos : 0 < d := by
      simp only [pairs, mem_sigma] at hx
      exact Nat.pos_of_mem_divisors hx.2
    have hmul : d * (r / d) = r := by
      have := pairs_left_inv (R := R) (n := n) (x := ⟨r, d⟩) hx
      exact congrArg Sigma.fst this
    change
      (ArithmeticFunction.moebius r : ℂ) *
          ((d : ℂ) * (ArithmeticFunction.moebius (r / d) : ℂ)) /
        (r.totient : ℂ) =
      (ArithmeticFunction.moebius (d * (r / d)) : ℂ) *
          ((d : ℂ) * (ArithmeticFunction.moebius (d * (r / d) / d) : ℂ)) /
        ((d * (r / d)).totient : ℂ)
    rw [Nat.mul_div_cancel_left (r / d) hdpos, hmul]
  rw [hbij]
  have hrewrite :
      (∑ y ∈ pairs' R n,
          (ArithmeticFunction.moebius (y.1 * y.2) : ℂ) *
              ((y.1 : ℂ) * (ArithmeticFunction.moebius (y.1 * y.2 / y.1) : ℂ)) /
            ((y.1 * y.2).totient : ℂ)) =
        ∑ y ∈ pairs' R n,
          if Nat.Coprime y.2 y.1 then
            ((y.1 : ℂ) * (ArithmeticFunction.moebius y.1 : ℂ) / (y.1.totient : ℂ)) *
              ((ArithmeticFunction.moebius y.2 : ℂ) ^ 2 / (y.2.totient : ℂ))
          else 0 := by
    refine sum_congr rfl fun y hy => ?_
    have hy' := mem_pairs_inv (R := R) (n := n) hy
    rcases y with ⟨d, m⟩
    simp only [pairs, mem_sigma, mem_Icc] at hy'
    obtain ⟨⟨hr1, _⟩, hdmem⟩ := hy'
    have hrpos : 0 < d * m := hr1
    have hterm := term_eq_weight (r := d * m) (d := d) (n := n) hrpos hdmem
    have hdpos : 0 < d := by
      simp only [pairs', mem_sigma, mem_filter, mem_Icc] at hy
      exact hy.1.1.1
    have hdiv : d * m / d = m := Nat.mul_div_cancel_left m hdpos
    simpa [hdiv] using hterm
  rw [hrewrite]
  have hsigma' :
      (∑ y ∈ pairs' R n,
          if Nat.Coprime y.2 y.1 then
            ((y.1 : ℂ) * (ArithmeticFunction.moebius y.1 : ℂ) / (y.1.totient : ℂ)) *
              ((ArithmeticFunction.moebius y.2 : ℂ) ^ 2 / (y.2.totient : ℂ))
          else 0) =
        ∑ d ∈ (Icc 1 R).filter (fun d => d ∣ n),
          ∑ m ∈ Icc 1 (R / d),
            if Nat.Coprime m d then
              ((d : ℂ) * (ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
                ((ArithmeticFunction.moebius m : ℂ) ^ 2 / (m.totient : ℂ))
            else 0 := by
    rw [pairs', sum_sigma]
  rw [hsigma']
  refine sum_congr rfl fun d _ => ?_
  have hfactor :
      (∑ m ∈ Icc 1 (R / d),
          if Nat.Coprime m d then
            ((d : ℂ) * (ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
              ((ArithmeticFunction.moebius m : ℂ) ^ 2 / (m.totient : ℂ))
          else 0) =
        ((d : ℂ) * (ArithmeticFunction.moebius d : ℂ) / (d.totient : ℂ)) *
          ∑ m ∈ Icc 1 (R / d),
            if Nat.Coprime m d then
              (ArithmeticFunction.moebius m : ℂ) ^ 2 / (m.totient : ℂ)
            else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun m _ => ?_
    split_ifs <;> ring
  rw [hfactor, sum_filter]

theorem Conjectures.Goldbach.AlpogeWangRamanujanTruncatedModelDivisorInversion : (by
  classical
  exact
    let e := fun t : ℝ => Complex.exp (((2*Real.pi*t : ℝ) : ℂ)*Complex.I)
    let c := fun (q : ℕ) (n : ℤ) =>
      ∑ d ∈ (q.gcd n.natAbs).divisors, (d : ℂ) * (ArithmeticFunction.moebius (q/d) : ℂ)
    let g := fun (R n : ℕ) =>
      ∑ r ∈ Finset.Icc 1 R, (ArithmeticFunction.moebius r : ℂ) * c r (n : ℤ)/(r.totient : ℂ)
    let u := fun (q n : ℕ) =>
      if n.Coprime q then (q : ℂ)/(q.totient : ℂ) else 0
    let weight := fun (R d : ℕ) =>
      (d : ℂ)*(ArithmeticFunction.moebius d : ℂ)/(d.totient : ℂ) *
        ∑ m ∈ (Finset.Icc 1 (R/d)).filter (Nat.Coprime · d),
          (ArithmeticFunction.moebius m : ℂ)^2/(m.totient : ℂ)
    ∀ (R n : ℕ),
      g R n = ∑ d ∈ (Finset.Icc 1 R).filter (fun d => d ∣ n), weight R d) := by
  classical
  dsimp only
  intro R n
  simpa [Int.natAbs_natCast] using model_eq R n
