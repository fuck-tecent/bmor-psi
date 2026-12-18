import Conjectures.BenGreen.ParityPredecessor.Base53

noncomputable section
open Finset ArithmeticFunction
open scoped Classical ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace BG53

private def short (W : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ≤ W then f n else 0, by simp⟩

private def long (W : ℕ) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  f - short W f

private def cut (R : ℕ → Prop) (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if R n then f n else 0, by simp⟩

private theorem short_apply (W : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    short W f n = if n ≤ W then f n else 0 := rfl

private theorem long_apply (W : ℕ) (f : ArithmeticFunction ℝ) (n : ℕ) :
    long W f n = if W < n then f n else 0 := by
  by_cases h : n ≤ W
  · simp [long, short_apply, h, Nat.not_lt.mpr h]
  · simp [long, short_apply, h, Nat.lt_of_not_ge h]

private theorem cut_apply (R : ℕ → Prop) (f : ArithmeticFunction ℝ) (n : ℕ) :
    cut R f n = if R n then f n else 0 := rfl

private theorem cut_add (R : ℕ → Prop) (f g : ArithmeticFunction ℝ) :
    cut R (f+g) = cut R f + cut R g := by
  ext n
  by_cases h : R n <;> simp [cut_apply, h]

private theorem cut_sub (R : ℕ → Prop) (f g : ArithmeticFunction ℝ) :
    cut R (f-g) = cut R f - cut R g := by
  ext n
  by_cases h : R n <;> simp [cut_apply, h]

private theorem cut_mul (R : ℕ → Prop) (hR : ∀ a b : ℕ, R (a*b) ↔ R a ∧ R b)
    (f g : ArithmeticFunction ℝ) :
    cut R (f*g) = cut R f * cut R g := by
  ext n
  simp only [cut_apply, ArithmeticFunction.mul_apply]
  rw [show (if R n then ∑ x ∈ n.divisorsAntidiagonal, f x.1 * g x.2 else 0) =
      ∑ x ∈ n.divisorsAntidiagonal, if R n then f x.1 * g x.2 else 0 by
    by_cases hn : R n <;> simp [hn]]
  refine Finset.sum_congr rfl ?_
  intro p hp
  have hn := (Nat.mem_divisorsAntidiagonal.mp hp).1
  rw [← hn, hR]
  by_cases h₁ : R p.1 <;> by_cases h₂ : R p.2 <;> simp [h₁, h₂]

private theorem vaughan (W : ℕ) :
    Λ = short W Λ + short W (μ : ArithmeticFunction ℝ) * log
      - short W (μ : ArithmeticFunction ℝ) * (short W Λ * ζ)
      + long W (μ : ArithmeticFunction ℝ) * (long W Λ * ζ) := by
  let M := (μ : ArithmeticFunction ℝ)
  let Z := (ζ : ArithmeticFunction ℝ)
  have h₁ : M * (long W Λ * Z) = long W Λ := by
    rw [← mul_assoc, mul_right_comm M, ArithmeticFunction.coe_moebius_mul_coe_zeta, one_mul]
  have h₂ : short W M + long W M = M := by simp [long]
  have h₃ : long W Λ * Z = log - short W Λ * Z := by
    rw [long, sub_mul]
    exact congrArg (· - short W Λ * Z) vonMangoldt_mul_zeta
  change Λ = short W Λ + short W M * log - short W M * (short W Λ * Z) +
    long W M * (long W Λ * Z)
  calc
    Λ = short W Λ + long W Λ := by simp [long]
    _ = short W Λ + M * (long W Λ * Z) := by rw [h₁]
    _ = short W Λ + short W M * (long W Λ * Z) +
          long W M * (long W Λ * Z) := by rw [add_assoc, ← add_mul, h₂]
    _ = _ := by nth_rewrite 1 [h₃]; rw [mul_sub]; abel

private theorem beta_eq (R : ℕ → Prop) (W n : ℕ) :
    cut R (long W Λ * (ζ : ArithmeticFunction ℝ)) n = beta R W n := by
  rw [cut_apply, coe_mul_zeta_apply, beta]
  simp [long_apply, Finset.sum_filter]

theorem beta_le (R : ℕ → Prop) (W n : ℕ) (hn : 1 ≤ n) :
    |beta R W n| ≤ Real.log (n:ℝ) := by
  rw [beta]
  split_ifs
  · rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => vonMangoldt_nonneg)),
      ← vonMangoldt_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun _ _ _ => vonMangoldt_nonneg)
  · rw [abs_zero]
    exact Real.log_nonneg (by exact_mod_cast hn)


private def lin (N : ℕ) (g : ℕ → ℝ) (f : ArithmeticFunction ℝ) : ℝ :=
  ∑ n ∈ Ioc 0 N, f n * g n

private theorem lin_add (N : ℕ) (g : ℕ → ℝ) (f h : ArithmeticFunction ℝ) :
    lin N g (f+h) = lin N g f + lin N g h := by
  simp only [lin, add_apply, add_mul, Finset.sum_add_distrib]

private theorem lin_sub (N : ℕ) (g : ℕ → ℝ) (f h : ArithmeticFunction ℝ) :
    lin N g (f-h) = lin N g f - lin N g h := by
  simp only [lin, sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem prefix_conv (N : ℕ) (g : ℕ → ℝ) (f h : ArithmeticFunction ℝ) :
    lin N g (f*h) =
    ∑ d ∈ Ioc 0 N, ∑ m ∈ Ioc 0 (N/d), f d * h m * g (d*m) := by
  simp only [lin, ArithmeticFunction.mul_apply, Finset.sum_mul]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2.1, p.2.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hn, hp⟩ := Finset.mem_sigma.mp hp
    have hd := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hm := Nat.pos_of_ne_zero (Nat.right_ne_zero_of_mem_divisorsAntidiagonal hp)
    have hmN := (Nat.mem_divisorsAntidiagonal.mp hp).1.trans_le (Finset.mem_Ioc.mp hn).2
    refine Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hd, ?_⟩, Finset.mem_Ioc.mpr ⟨hm, ?_⟩⟩
    · exact (Nat.le_mul_of_pos_right _ hm).trans hmN
    · exact (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.mul_comm])
  · rintro ⟨n, d, m⟩ hp ⟨n', d', m'⟩ hq he
    have he' := congrArg (fun q : Σ _ : ℕ, ℕ => (q.1, q.2)) he
    change (d,m) = (d',m') at he'
    have hd := congrArg Prod.fst he'
    have hm := congrArg Prod.snd he'
    dsimp at hd hm
    subst d'
    subst m'
    have hp' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hp).2).1
    have hq' := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hq).2).1
    have hn : n = n' := hp'.symm.trans hq'
    subst n'
    rfl
  · rintro ⟨d,m⟩ hp
    obtain ⟨hd, hm⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hd, hdN⟩ := Finset.mem_Ioc.mp hd
    obtain ⟨hm, hmN⟩ := Finset.mem_Ioc.mp hm
    have hdm : 0 < d*m := Nat.mul_pos hd hm
    have hdmN := (Nat.le_div_iff_mul_le hd).mp hmN
    refine ⟨⟨d*m, d, m⟩, Finset.mem_sigma.mpr ⟨Finset.mem_Ioc.mpr ⟨hdm, ?_⟩,
      Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hdm.ne'⟩⟩, rfl⟩
    simpa only [Nat.mul_comm] using hdmN
  · intro p hp
    have he := (Nat.mem_divisorsAntidiagonal.mp (Finset.mem_sigma.mp hp).2).1
    dsimp
    rw [he]

private theorem cutoff (N W : ℕ) (F : ℕ → ℝ) (hF : ∀ n, N < n → F n = 0) :
    (∑ n ∈ Ioc 0 N, if n ≤ W then F n else 0) = ∑ n ∈ Icc 1 W, F n := by
  rw [← Finset.sum_filter]
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    exact Finset.mem_Icc.mpr ⟨hn.1.1, hn.2⟩
  · intro n hn hns
    obtain ⟨hn, hnW⟩ := Finset.mem_Icc.mp hn
    apply hF
    by_contra! hle
    exact hns (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hn, hle⟩, hnW⟩)

private theorem pref_short (N W : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ)
    (f h : ArithmeticFunction ℝ) :
    lin N g (cut R (short W f) * h) =
      ∑ d ∈ Icc 1 W, (if R d then f d else 0) *
        ∑ m ∈ Ioc 0 (N/d), h m * g (d*m) := by
  rw [prefix_conv, ← cutoff N W (fun d => (if R d then f d else 0) *
      ∑ m ∈ Ioc 0 (N/d), h m * g (d*m)) (fun d hd => by simp [Nat.div_eq_of_lt hd])]
  refine Finset.sum_congr rfl ?_
  intro d _
  by_cases hd : d ≤ W
  · simp only [cut_apply, short_apply, hd, ite_true]
    rw [Finset.mul_sum]
    simp only [mul_assoc]
  · by_cases hR : R d <;> simp [cut_apply, short_apply, hd, hR]


private theorem small_eval (H W : ℕ) (hH : 1 ≤ H) (R : ℕ → Prop) (g : ℕ → ℝ) :
    lin (H-1) g (cut R (short W Λ)) = small H W R g := by
  unfold lin small
  rw [← cutoff (H-1) W (fun n => if n < H ∧ R n then Λ n * g n else 0)
    (fun n hn => by
      have hn' : ¬ n < H := by omega
      simp [hn'])]
  refine Finset.sum_congr rfl ?_
  intro n hn
  have hn' := (Finset.mem_Ioc.mp hn).2
  have hlt : n < H := by omega
  by_cases hnW : n ≤ W <;> by_cases hr : R n <;>
    simp [cut_apply, short_apply, hnW, hr, hlt]

private theorem one_eval (H W : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ) :
    lin (H-1) g (cut R (short W (μ : ArithmeticFunction ℝ)) * cut R log) =
      one H W R g := by
  rw [pref_short, one]
  refine Finset.sum_congr rfl ?_
  intro d _
  change alpha R d * _ = alpha R d * _
  congr 1
  refine Finset.sum_congr rfl ?_
  intro m _
  by_cases hm : R m <;> simp [cut_apply, hm]

private theorem two_eval (H W : ℕ) (R : ℕ → Prop) (g : ℕ → ℝ) :
    lin (H-1) g (cut R (short W (μ : ArithmeticFunction ℝ)) *
      (cut R (short W Λ) * cut R (ζ : ArithmeticFunction ℝ))) =
      two H W R g := by
  rw [pref_short, two]
  refine Finset.sum_congr rfl ?_
  intro d _
  change alpha R d * lin ((H-1)/d) (fun n => g (d*n))
    (cut R (short W Λ) * cut R (ζ : ArithmeticFunction ℝ)) = _
  rw [pref_short, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro e _
  rw [Nat.div_div_eq_div_mul, mul_assoc]
  congr 1
  congr 1
  refine Finset.sum_congr rfl ?_
  intro m hm
  have hm0 := (Finset.mem_Ioc.mp hm).1.ne'
  by_cases hr : R m <;>
      simp [cut_apply, hr, ArithmeticFunction.zeta_apply_ne hm0, mul_assoc]

private theorem beta_zero (R : ℕ → Prop) (W n : ℕ) (hn : n ≤ W) :
    beta R W n = 0 := by
  unfold beta
  have h : n.divisors.filter (fun e => W < e) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨he₀, heW⟩ := Finset.mem_filter.mp he
    obtain ⟨hed, hn0⟩ := Nat.mem_divisors.mp he₀
    exact (not_le_of_gt heW) ((Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hed).trans hn)
  simp [h]

private theorem long_moebius_eval (R : ℕ → Prop) (W d : ℕ) :
    cut R (long W (μ : ArithmeticFunction ℝ)) d =
      if W < d then alpha R d else 0 := by
  by_cases hd : W < d <;> by_cases hR : R d <;> simp [cut_apply, long_apply, alpha, hd, hR]

private theorem bil_inner (H W d : ℕ) (hH : 1 ≤ H) (hd : 0 < d)
    (R : ℕ → Prop) (g : ℕ → ℝ) :
    (∑ m ∈ Ioc 0 ((H-1)/d), alpha R d * beta R W m * g (d*m)) =
    ∑ m ∈ Ioc W H, if d*m < H then alpha R d * beta R W m * g (d*m) else 0 := by
  let f := fun m => alpha R d * beta R W m * g (d*m)
  change (∑ m ∈ Ioc 0 ((H-1)/d), f m) = ∑ m ∈ Ioc W H, if d*m < H then f m else 0
  rw [← Finset.sum_filter]
  refine Finset.sum_subset ?_ ?_ |>.symm
  · intro m hm
    obtain ⟨hm, hmul⟩ := Finset.mem_filter.mp hm
    obtain ⟨hmW, _⟩ := Finset.mem_Ioc.mp hm
    refine Finset.mem_Ioc.mpr ⟨by omega, (Nat.le_div_iff_mul_le hd).mpr ?_⟩
    rw [Nat.mul_comm]
    omega
  · intro m hm hnot
    have hmp := Finset.mem_Ioc.mp hm
    have hmul := (Nat.le_div_iff_mul_le hd).mp hmp.2
    rw [Nat.mul_comm] at hmul
    have hmh : m ≤ H := (Nat.le_mul_of_pos_left m hd).trans (by omega)
    have hmW : m ≤ W := by
      by_contra! hh
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hh, hmh⟩, by omega⟩)
    simp [f, beta_zero R W m hmW]

private theorem bil_eval (H W : ℕ) (hH : 1 ≤ H) (R : ℕ → Prop) (g : ℕ → ℝ) :
    lin (H-1) g (cut R (long W (μ : ArithmeticFunction ℝ)) *
      cut R (long W Λ * (ζ : ArithmeticFunction ℝ))) =
      bil H W (alpha R) (beta R W) g := by
  rw [prefix_conv, bil]
  simp only [long_moebius_eval, beta_eq, ite_mul, zero_mul]
  have hcut :
      (∑ d ∈ Ioc 0 (H-1), ∑ m ∈ Ioc 0 ((H-1)/d),
        if W < d then alpha R d * beta R W m * g (d*m) else 0) =
      ∑ d ∈ Ioc W (H-1), ∑ m ∈ Ioc 0 ((H-1)/d),
        alpha R d * beta R W m * g (d*m) := by
    calc
      _ = ∑ d ∈ Ioc 0 (H-1), if W < d then
            (∑ m ∈ Ioc 0 ((H-1)/d), alpha R d * beta R W m * g (d*m)) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro d _
        by_cases h : W < d <;> simp [h]
      _ = _ := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (by intros; rfl)
        ext d
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        omega
  rw [hcut]
  refine Eq.trans (b := ∑ d ∈ Ioc W (H-1), ∑ m ∈ Ioc W H,
      if d*m < H then alpha R d * beta R W m * g (d*m) else 0)
        (Finset.sum_congr rfl ?_) ?_
  · intro d hd
    exact bil_inner H W d hH (by have hd' := Finset.mem_Ioc.mp hd; omega) R g
  · refine Finset.sum_subset (fun d hd => ?_) ?_
    · obtain ⟨hdW, hdH⟩ := Finset.mem_Ioc.mp hd
      exact Finset.mem_Ioc.mpr ⟨hdW, by omega⟩
    · intro d hd hd'
      obtain ⟨hdW, hdH⟩ := Finset.mem_Ioc.mp hd
      have hd'' : d = H := by
        by_contra! h
        exact hd' (Finset.mem_Ioc.mpr ⟨hdW, by omega⟩)
      refine Finset.sum_eq_zero ?_
      intro m hm
      have hm0 : 0 < m := by have hh := (Finset.mem_Ioc.mp hm).1; omega
      have hh : ¬ d*m < H := by rw [← hd'']; exact not_lt.mpr (Nat.le_mul_of_pos_right d hm0)
      simp [hh]

theorem split53 (H W : ℕ) (hH : 1 ≤ H) (_hW : 1 ≤ W)
    (R : ℕ → Prop) (hR : ∀ a b : ℕ, R (a*b) ↔ R a ∧ R b) (g : ℕ → ℝ) :
    weighted H R g = small H W R g + one H W R g - two H W R g +
      bil H W (alpha R) (beta R W) g := by
  have he := congrArg (fun f => lin (H-1) g (cut R f)) (vaughan W)
  simp only [cut_add, cut_sub, cut_mul R hR, lin_add, lin_sub] at he
  rw [small_eval H W hH R g, one_eval, two_eval] at he
  have hright :
      cut R (long W Λ) * cut R (ζ : ArithmeticFunction ℝ) =
        cut R (long W Λ * (ζ : ArithmeticFunction ℝ)) := (cut_mul R hR _ _).symm
  rw [hright, bil_eval H W hH R g] at he
  have hset : Ioc 0 (H-1) = Ioo 0 H := by ext n; simp; omega
  simpa [lin, weighted, cut_apply, hset, ite_mul] using he

end BG53
