import Mathlib

theorem Conjectures.Goldbach.Ms07PolynomialRootCovarianceAndGaussianStep : (letI := Classical.propDecidable;
(∀ (p : ℕ) [NeZero p] (Pi Pj : Polynomial ℤ),
  p.Prime →
  let Pi_p : Polynomial (ZMod p) := Pi.map (Int.castRingHom (ZMod p))
  let Pj_p : Polynomial (ZMod p) := Pj.map (Int.castRingHom (ZMod p))
  let Di : ZMod p × ZMod p → ℝ := fun z => if z.1 + Pi_p.eval z.2 = 0 then 1 else 0
  let Dj : ZMod p × ZMod p → ℝ := fun z => if z.1 + Pj_p.eval z.2 = 0 then 1 else 0
  let rho_ij : ℕ :=
    ((Finset.univ : Finset (ZMod p)).filter (fun b => Pi_p.eval b = Pj_p.eval b)).card
  ((1 / ((p : ℝ) ^ 2)) * ((Finset.univ : Finset (ZMod p × ZMod p)).sum Di) = 1 / (p : ℝ)) ∧
  ((1 / ((p : ℝ) ^ 2)) *
    ((Finset.univ : Finset (ZMod p × ZMod p)).sum (fun z => Di z * Dj z)) =
    (rho_ij : ℝ) / ((p : ℝ) ^ 2)) ∧
  ((1 / ((p : ℝ) ^ 2)) *
    ((Finset.univ : Finset (ZMod p × ZMod p)).sum
      (fun z => (Di z - 1 / (p : ℝ)) * (Dj z - 1 / (p : ℝ)))) =
    ((rho_ij : ℝ) - 1) / ((p : ℝ) ^ 2)) ∧
  ((Pi - Pj).map (Int.castRingHom (ZMod p)) ≠ 0 →
    rho_ij ≤ (Pi - Pj).natDegree ∧
    |((rho_ij : ℝ) - 1) / ((p : ℝ) ^ 2)| ≤
      ((max 1 (Pi - Pj).natDegree : ℕ) : ℝ) / ((p : ℝ) ^ 2))) ∧
(∀ (m : ℕ) (u w : Fin m → ℂ),
  (∀ i : Fin m, ‖u i‖ ≤ 1 ∧ ‖w i‖ ≤ 1) →
  ‖(Finset.univ : Finset (Fin m)).prod u - (Finset.univ : Finset (Fin m)).prod w‖ ≤
    (Finset.univ : Finset (Fin m)).sum (fun i => ‖u i - w i‖)) ∧
(∀ (n : ℕ) (prob Z : Fin n → ℝ),
  (∀ i : Fin n, 0 ≤ prob i) →
  (Finset.univ : Finset (Fin n)).sum prob = 1 →
  (Finset.univ : Finset (Fin n)).sum (fun i => prob i * Z i) = 0 →
  let v : ℝ := (Finset.univ : Finset (Fin n)).sum (fun i => prob i * ((Z i) ^ 2))
  ‖((Finset.univ : Finset (Fin n)).sum
      (fun i => ((prob i : ℝ) : ℂ) * Complex.exp ((Z i : ℂ) * Complex.I))) -
    ((Real.exp (- v / 2) : ℝ) : ℂ)‖ ≤
    (1 / 6 : ℝ) * ((Finset.univ : Finset (Fin n)).sum (fun i => prob i * (|Z i| ^ 3))) +
      (1 / 8 : ℝ) * (v ^ 2))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _ Pi Pj hp Pi_p Pj_p Di Dj rho_ij
    have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    haveI := Fact.mk hp
    have hgen1 : ∀ c : ZMod p → ZMod p,
        (Finset.univ : Finset (ZMod p × ZMod p)).sum
          (fun z => if z.1 + c z.2 = 0 then (1:ℝ) else 0) = p := by
      intro c
      rw [Fintype.sum_prod_type_right]
      trans (Finset.univ : Finset (ZMod p)).sum (fun _ => (1:ℝ))
      · refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [Finset.sum_eq_single (-c b)]
        · rw [if_pos (by ring)]
        · intro a _ ha; rw [if_neg]; intro h; apply ha; linear_combination h
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp [ZMod.card]
    have hgen2 : ∀ c d : ZMod p → ZMod p,
        (Finset.univ : Finset (ZMod p × ZMod p)).sum
          (fun z => (if z.1 + c z.2 = 0 then (1:ℝ) else 0) * (if z.1 + d z.2 = 0 then (1:ℝ) else 0)) =
        (Finset.univ : Finset (ZMod p)).sum (fun b => if c b = d b then (1:ℝ) else 0) := by
      intro c d
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_eq_single (-c b)]
      · rw [if_pos (by ring)]
        by_cases h : c b = d b
        · rw [if_pos (by rw [h]; ring), if_pos h]; norm_num
        · rw [if_neg (by intro h'; apply h; linear_combination -h'), if_neg h]; norm_num
      · intro a _ ha; rw [if_neg, zero_mul]; intro h; apply ha; linear_combination h
      · intro h; exact absurd (Finset.mem_univ _) h
    have hA1 : (Finset.univ : Finset (ZMod p × ZMod p)).sum Di = p := by
      simp only [Di]; convert hgen1 (fun b => Pi_p.eval b)
    have hA1' : (Finset.univ : Finset (ZMod p × ZMod p)).sum Dj = p := by
      simp only [Dj]; convert hgen1 (fun b => Pj_p.eval b)
    have hrho : (rho_ij : ℝ) =
        (Finset.univ : Finset (ZMod p)).sum (fun b => if Pi_p.eval b = Pj_p.eval b then (1:ℝ) else 0) := by
      simp only [rho_ij]; rw [Finset.natCast_card_filter]
      exact Finset.sum_congr rfl (fun b _ => by congr)
    have hA2 : (Finset.univ : Finset (ZMod p × ZMod p)).sum (fun z => Di z * Dj z) = rho_ij := by
      rw [hrho]; simp only [Di, Dj]; convert hgen2 (fun b => Pi_p.eval b) (fun b => Pj_p.eval b)
    have hcard2 : ((Finset.univ : Finset (ZMod p × ZMod p)).card : ℝ) = (p:ℝ) ^ 2 := by
      rw [Finset.card_univ, Fintype.card_prod, ZMod.card]; push_cast; ring
    have hA3 : (Finset.univ : Finset (ZMod p × ZMod p)).sum
        (fun z => (Di z - 1 / (p : ℝ)) * (Dj z - 1 / (p : ℝ))) = (rho_ij : ℝ) - 1 := by
      have e : ∀ z, (Di z - 1 / (p : ℝ)) * (Dj z - 1 / (p : ℝ)) =
          Di z * Dj z - (1 / (p:ℝ)) * Di z - (1 / (p:ℝ)) * Dj z + (1 / (p:ℝ)) ^ 2 := fun z => by ring
      rw [Finset.sum_congr rfl (fun z _ => e z), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hA1, hA1', hA2,
        Finset.sum_const, nsmul_eq_mul, hcard2]
      field_simp
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hA1]; field_simp
    · rw [hA2]; ring
    · rw [hA3]; ring
    · intro hne
      set Q := (Pi - Pj).map (Int.castRingHom (ZMod p)) with hQ
      have hrle : rho_ij ≤ (Pi - Pj).natDegree := by
        have hsub : (Finset.univ : Finset (ZMod p)).filter (fun b => Pi_p.eval b = Pj_p.eval b) ⊆
            Q.roots.toFinset := by
          intro b hb
          rw [Finset.mem_filter] at hb
          rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot, hQ,
            Polynomial.map_sub, Polynomial.eval_sub]
          change Pi_p.eval b - Pj_p.eval b = 0
          rw [hb.2, sub_self]
        calc rho_ij ≤ Q.roots.toFinset.card := Finset.card_le_card (by convert hsub)
          _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
          _ ≤ Q.natDegree := Polynomial.card_roots' _
          _ ≤ (Pi - Pj).natDegree := Polynomial.natDegree_map_le
      refine ⟨hrle, ?_⟩
      have hp2 : (0:ℝ) < (p:ℝ) ^ 2 := by positivity
      rw [abs_div, abs_of_pos hp2]
      apply div_le_div_of_nonneg_right _ hp2.le
      rw [abs_le]
      have h1 : (rho_ij : ℝ) ≤ ((Pi - Pj).natDegree : ℝ) := by exact_mod_cast hrle
      have h2 : (0:ℝ) ≤ rho_ij := Nat.cast_nonneg _
      have h3 : (1:ℝ) ≤ ((max 1 (Pi - Pj).natDegree : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _
      have h4 : ((Pi - Pj).natDegree : ℝ) ≤ ((max 1 (Pi - Pj).natDegree : ℕ) : ℝ) := by
        exact_mod_cast le_max_right _ _
      constructor <;> linarith
  · intro m
    induction m with
    | zero => intro u w _; simp
    | succ n ih =>
      intro u w h
      rw [Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.sum_univ_succ]
      have hih := ih (fun i => u i.succ) (fun i => w i.succ) (fun i => h i.succ)
      set U := (Finset.univ : Finset (Fin n)).prod (fun i => u i.succ)
      set W := (Finset.univ : Finset (Fin n)).prod (fun i => w i.succ)
      have hW : ‖W‖ ≤ 1 := by
        rw [norm_prod]
        exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => (h i.succ).2)
      have hu0 := (h 0).1
      calc ‖u 0 * U - w 0 * W‖ = ‖u 0 * (U - W) + (u 0 - w 0) * W‖ := by congr 1; ring
        _ ≤ ‖u 0‖ * ‖U - W‖ + ‖u 0 - w 0‖ * ‖W‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
        _ ≤ ‖U - W‖ + ‖u 0 - w 0‖ := by
          have := norm_nonneg (U - W)
          have := norm_nonneg (u 0 - w 0)
          nlinarith
        _ ≤ ‖u 0 - w 0‖ + (Finset.univ : Finset (Fin n)).sum (fun i => ‖u i.succ - w i.succ‖) := by
          linarith
  · intro n prob Z hprob hsum hmean v
    have hd1 : ∀ t : ℝ, HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
      intro t; simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
    have hde : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
        (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := fun t => (hd1 t).cexp
    have hsq : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
      intro t; convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
    have hcu : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 3 / 6) (t ^ 2 / 2) t := by
      intro t; convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
    have hT2 : ∀ x : ℝ, 0 ≤ x →
        ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I‖ ≤ x ^ 2 / 2 := by
      intro x hx
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I)
          (Complex.exp ((t : ℂ) * Complex.I) * Complex.I - Complex.I) t :=
        fun t => ((hde t).sub_const 1).sub (hd1 t)
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I)
        (a := 0) (b := x) (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).hasDerivWithinAt) (B := fun s => s ^ 2 / 2) (by simp) hsq ?_
        (Set.right_mem_Icc.2 hx)
      intro t ht
      have h1 : Complex.exp ((t : ℂ) * Complex.I) * Complex.I - Complex.I =
          (Complex.exp (Complex.I * (t : ℂ)) - 1) * Complex.I := by rw [mul_comm Complex.I]; ring
      rw [h1, norm_mul, Complex.norm_I, mul_one]
      refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hT3p : ∀ x : ℝ, 0 ≤ x →
        ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I + (((x ^ 2 / 2 : ℝ)) : ℂ)‖ ≤ x ^ 3 / 6 := by
      intro x hx
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I
            + (((s ^ 2 / 2 : ℝ)) : ℂ))
          (Complex.exp ((t : ℂ) * Complex.I) * Complex.I - Complex.I + (t : ℂ)) t :=
        fun t => (((hde t).sub_const 1).sub (hd1 t)).add (hsq t).ofReal_comp
      refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I) - 1 - (s : ℂ) * Complex.I
            + (((s ^ 2 / 2 : ℝ)) : ℂ))
        (a := 0) (b := x) (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).hasDerivWithinAt) (B := fun s => s ^ 3 / 6) (by simp) hcu ?_
        (Set.right_mem_Icc.2 hx)
      intro t ht
      have h1 : Complex.exp ((t : ℂ) * Complex.I) * Complex.I - Complex.I + (t : ℂ) =
          (Complex.exp ((t : ℂ) * Complex.I) - 1 - (t : ℂ) * Complex.I) * Complex.I := by
        ring_nf; rw [Complex.I_sq]; ring
      rw [h1, norm_mul, Complex.norm_I, mul_one]
      exact hT2 t ht.1
    have hT3 : ∀ x : ℝ,
        ‖Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I + (((x ^ 2 / 2 : ℝ)) : ℂ)‖ ≤ |x| ^ 3 / 6 := by
      intro x
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]; exact hT3p x hx
      · have h := hT3p (-x) (by linarith)
        rw [abs_of_neg hx]
        have e : Complex.exp ((x : ℂ) * Complex.I) - 1 - (x : ℂ) * Complex.I + (((x ^ 2 / 2 : ℝ)) : ℂ) =
            (starRingEnd ℂ) (Complex.exp (((-x : ℝ) : ℂ) * Complex.I) - 1 - ((-x : ℝ) : ℂ) * Complex.I
              + ((((-x) ^ 2 / 2 : ℝ)) : ℂ)) := by
          rw [map_add, map_sub, map_sub, map_mul, map_one, ← Complex.exp_conj, map_mul,
            Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]
          push_cast; ring_nf
        rw [e, Complex.norm_conj]; exact h
    have hE : ∀ y : ℝ, 0 ≤ y → |Real.exp (-y) - 1 + y| ≤ y ^ 2 / 2 := by
      intro y hy
      have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => Real.exp (-s) - 1 + s) (-Real.exp (-t) + 1) t := by
        intro t
        have := ((hasDerivAt_neg t).exp.sub_const 1).add (hasDerivAt_id t)
        convert this using 1
        · funext s; simp only [Pi.add_apply, id]
        · ring
      have := image_norm_le_of_norm_deriv_right_le_deriv_boundary
        (f := fun s : ℝ => Real.exp (-s) - 1 + s)
        (a := 0) (b := y) (fun t _ => (hd t).continuousAt.continuousWithinAt)
        (fun t _ => (hd t).hasDerivWithinAt) (B := fun s => s ^ 2 / 2) (by simp) hsq ?_
        (Set.right_mem_Icc.2 hy)
      · simpa using this
      intro t ht
      rw [Real.norm_eq_abs, abs_le]
      have h1 := Real.add_one_le_exp (-t)
      have h2 : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [ht.1])
      constructor <;> linarith [ht.1]
    have hv : 0 ≤ v := Finset.sum_nonneg (fun i _ => mul_nonneg (hprob i) (sq_nonneg _))
    let E : Fin n → ℂ := fun i => Complex.exp ((Z i : ℂ) * Complex.I) - 1 - (Z i : ℂ) * Complex.I
      + (((Z i ^ 2 / 2 : ℝ)) : ℂ)
    have h1 : (Finset.univ : Finset (Fin n)).sum (fun i => ((prob i : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_sum, hsum, Complex.ofReal_one]
    have h2 : (Finset.univ : Finset (Fin n)).sum (fun i => ((prob i : ℝ) : ℂ) * (Z i : ℂ)) = 0 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hmean
      push_cast at this; exact this
    have h3 : (Finset.univ : Finset (Fin n)).sum (fun i => ((prob i : ℝ) : ℂ) * (((Z i ^ 2 / 2 : ℝ)) : ℂ))
        = ((v / 2 : ℝ) : ℂ) := by
      have : ((v / 2 : ℝ) : ℂ) = (((Finset.univ : Finset (Fin n)).sum
          (fun i => prob i * (Z i ^ 2 / 2)) : ℝ) : ℂ) := by
        congr 1
        simp only [v]
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]; push_cast; rfl
    have key : (Finset.univ : Finset (Fin n)).sum
          (fun i => ((prob i : ℝ) : ℂ) * Complex.exp ((Z i : ℂ) * Complex.I)) -
        ((Real.exp (- v / 2) : ℝ) : ℂ) =
        (Finset.univ : Finset (Fin n)).sum (fun i => ((prob i : ℝ) : ℂ) * E i) +
        (((1 - v / 2 - Real.exp (- v / 2)) : ℝ) : ℂ) := by
      have e : ∀ i, ((prob i : ℝ) : ℂ) * E i =
          ((prob i : ℝ) : ℂ) * Complex.exp ((Z i : ℂ) * Complex.I) - ((prob i : ℝ) : ℂ)
          - (((prob i : ℝ) : ℂ) * (Z i : ℂ)) * Complex.I
          + ((prob i : ℝ) : ℂ) * (((Z i ^ 2 / 2 : ℝ)) : ℂ) := fun i => by simp only [E]; ring
      rw [Finset.sum_congr rfl (fun i _ => e i), Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, h1, h2, h3]
      push_cast; ring
    rw [key]
    refine (norm_add_le _ _).trans ?_
    have hS : ‖(Finset.univ : Finset (Fin n)).sum (fun i => ((prob i : ℝ) : ℂ) * E i)‖ ≤
        (1 / 6 : ℝ) * ((Finset.univ : Finset (Fin n)).sum (fun i => prob i * (|Z i| ^ 3))) := by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum (fun i _ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hprob i)]
      have := hT3 (Z i)
      have hp := hprob i
      calc prob i * ‖E i‖ ≤ prob i * (|Z i| ^ 3 / 6) := mul_le_mul_of_nonneg_left this hp
        _ = 1 / 6 * (prob i * |Z i| ^ 3) := by ring
    have hC : ‖((((1 - v / 2 - Real.exp (- v / 2)) : ℝ)) : ℂ)‖ ≤ (1 / 8 : ℝ) * v ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := hE (v / 2) (by linarith)
      rw [neg_div]
      calc |1 - v / 2 - Real.exp (-(v / 2))| = |Real.exp (-(v / 2)) - 1 + v / 2| := by
            rw [← abs_neg]; congr 1; ring
        _ ≤ (v / 2) ^ 2 / 2 := this
        _ = 1 / 8 * v ^ 2 := by ring
    linarith
