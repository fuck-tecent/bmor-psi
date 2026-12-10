import Conjectures.Goldbach.RedBGouRatiosTruePrimePairFloor.InterpAux2

/-!
Helpers for the interpolation family, part 3: holomorphy of the Euler product `Aq`, of `rawH` and
of the continued main term `Mcont` in each numerator variable; symmetry of `rawH`.
-/

namespace GouB2

open Complex.HadamardThreeLines

theorem interp_comp_diff {g f : ℂ → ℂ} {a : ℂ} (hg : DifferentiableAt ℂ g (f a))
    (hf : DifferentiableAt ℂ f a) : DifferentiableAt ℂ (fun z => g (f z)) a :=
  DifferentiableAt.comp a hg hf

/-! ### The Euler product -/

theorem interp_aqTerm_differentiableAt (q n : ℕ) {A B : ℂ → ℂ} {c d z : ℂ}
    (hA : DifferentiableAt ℂ A z) (hB : DifferentiableAt ℂ B z) (hX : 3 / 4 ≤ (A z + d).re)
    (hY : 3 / 4 ≤ (B z + c).re) :
    DifferentiableAt ℂ (fun v => aqTerm q (A v) (B v) c d n) z := by
  unfold aqTerm
  by_cases h : Nat.Prime n ∧ ¬ n ∣ q
  · simp only [ite_eq_left h]
    have hn : (n : ℂ) ≠ 0 := by exact_mod_cast h.1.ne_zero
    have dx : DifferentiableAt ℂ (fun v => (n : ℂ) ^ (-A v - d)) z :=
      (hA.neg.sub_const d).const_cpow (.inl hn)
    have dy : DifferentiableAt ℂ (fun v => (n : ℂ) ^ (-B v - c)) z :=
      (hB.neg.sub_const c).const_cpow (.inl hn)
    have hx0 : 1 - (n : ℂ) ^ (-A z - d) ≠ 0 := by
      have e : -A z - d = -(A z + d) := by ring
      rw [e]
      exact interp_one_sub_cpow_ne h.1 hX
    have hy0 : 1 - (n : ℂ) ^ (-B z - c) ≠ 0 := by
      have e : -B z - c = -(B z + c) := by ring
      rw [e]
      exact interp_one_sub_cpow_ne h.1 hY
    exact (((differentiableAt_const (1 - (n : ℂ) ^ (-c - d))).mul
      ((((differentiableAt_const (1 : ℂ)).sub dx).sub dy).add_const ((n : ℂ) ^ (-c - d)))).div
        (((differentiableAt_const (1 : ℂ)).sub dx).mul ((differentiableAt_const (1 : ℂ)).sub dy))
        (mul_ne_zero hx0 hy0)).sub_const 1
  · simp only [ite_eq_right h]
    exact differentiableAt_const _

/-- Holomorphy of the Euler product `Aq` along a holomorphic curve in the numerator variables. -/
theorem interp_Aq_differentiableAt (q : ℕ) {A B : ℂ → ℂ} (hA : Differentiable ℂ A)
    (hB : Differentiable ℂ B) {c d z : ℂ} (hX : 3 / 4 < (A z + d).re)
    (hY : 3 / 4 < (B z + c).re) (hC : 3 / 4 ≤ (c + d).re) :
    DifferentiableAt ℂ (fun v => Aq q (A v) (B v) c d) z := by
  let U : Set ℂ := {v | 3 / 4 < (A v + d).re} ∩ {v | 3 / 4 < (B v + c).re}
  have hU : IsOpen U :=
    (isOpen_lt continuous_const
      (Complex.continuous_re.comp (hA.continuous.add continuous_const))).inter
      (isOpen_lt continuous_const
        (Complex.continuous_re.comp (hB.continuous.add continuous_const)))
  have hz : z ∈ U := ⟨hX, hY⟩
  have hd : ∀ p : ℕ, DifferentiableOn ℂ (fun v => aqTerm q (A v) (B v) c d p) U := fun p v hv =>
    (interp_aqTerm_differentiableAt q p (hA v) (hB v) hv.1.le hv.2.le).differentiableWithinAt
  have hprod : HasProdLocallyUniformlyOn (fun (p : ℕ) v => 1 + aqTerm q (A v) (B v) c d p)
      (fun v => ∏' p : ℕ, (1 + aqTerm q (A v) (B v) c d p)) U :=
    summable_aq_majorant.hasProdLocallyUniformlyOn_nat_one_add hU
      (.of_forall fun p v hv => norm_aqTerm_le q (A v) (B v) c d hC hv.1.le hv.2.le p)
      (fun p => (hd p).continuousOn)
  have hhol : DifferentiableOn ℂ (fun v => ∏' p : ℕ, (1 + aqTerm q (A v) (B v) c d p)) U :=
    (hasProdLocallyUniformlyOn_iff_tendstoLocallyUniformlyOn.mp hprod).differentiableOn
      (.of_forall fun S => DifferentiableOn.fun_finsetProd
        (fun p _ => (differentiableOn_const (1 : ℂ)).add (hd p))) hU
  have he : (fun v => ∏' p : ℕ, (1 + aqTerm q (A v) (B v) c d p)) =
      fun v => Aq q (A v) (B v) c d := by
    funext v
    exact (Aq_eq_tprod q (A v) (B v) c d).symm
  rw [← he]
  exact (hhol z hz).differentiableAt (hU.mem_nhds hz)

/-! ### Zeta factors and the archimedean factor -/

theorem interp_eFac_differentiable (q : ℕ) :
    Differentiable ℂ (fun w : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))) := by
  intro z
  apply DifferentiableAt.fun_finsetProd
  intro p hp
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact (differentiableAt_const (1 : ℂ)).sub (differentiableAt_id.neg.const_cpow (.inl hp0))

theorem interp_zetaQ_differentiableAt (q : ℕ) {w : ℂ} (hw : w ≠ 1) :
    DifferentiableAt ℂ (zetaQ q) w :=
  (differentiableAt_riemannZeta hw).mul (interp_eFac_differentiable q w)

theorem interp_invZetaQ_differentiableAt (hGRH : GRH) (q : ℕ) {w : ℂ} (hw : 3 / 4 < w.re) :
    DifferentiableAt ℂ (invZetaQ q) w := by
  have h1 : DifferentiableAt ℂ
      (fun w : ℂ => ∏ p ∈ q.primeFactors, (1 - (p : ℂ) ^ (-w))⁻¹) w := by
    apply DifferentiableAt.fun_finsetProd
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    exact ((differentiableAt_const (1 : ℂ)).sub
      (differentiableAt_id.neg.const_cpow (.inl hp0))).inv (interp_one_sub_cpow_ne hpp hw.le)
  exact (interp_invZeta_differentiableAt hGRH (by linarith)).mul h1

theorem interp_Xqe_differentiableAt (q : ℕ) (hq : 1 ≤ q) (e : ℕ) {a : ℂ} (h0 : 0 < a.re)
    (h1 : a.re < 1) : DifferentiableAt ℂ (Xqe q e) a := by
  have he : 0 ≤ (e : ℝ) := Nat.cast_nonneg e
  have hqpi : (q : ℂ) / (Real.pi : ℂ) ≠ 0 :=
    div_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) (by exact_mod_cast Real.pi_ne_zero)
  have hr1 : 0 < ((1 - a + (e : ℂ)) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.sub_re, Complex.one_re,
      Complex.natCast_re]
    linarith
  have hr2 : 0 < ((a + (e : ℂ)) / 2).re := by
    simp only [Complex.div_ofNat_re, Complex.add_re, Complex.natCast_re]
    linarith
  have hA : DifferentiableAt ℂ (fun w : ℂ => (1 - w + (e : ℂ)) / 2) a := by fun_prop
  have hB : DifferentiableAt ℂ (fun w : ℂ => (w + (e : ℂ)) / 2) a := by fun_prop
  have hpow : DifferentiableAt ℂ (fun w : ℂ => ((q : ℂ) / (Real.pi : ℂ)) ^ (1 / 2 - w)) a :=
    ((differentiableAt_const (1 / 2 : ℂ)).sub differentiableAt_id).const_cpow (.inl hqpi)
  have hdA := (Complex.hasDerivAt_Gamma_of_re_pos hr1).differentiableAt.comp a hA
  have hdB := (Complex.hasDerivAt_Gamma_of_re_pos hr2).differentiableAt.comp a hB
  exact (hpow.mul hdA).div hdB (Complex.Gamma_ne_zero_of_re_pos hr2)

theorem interp_Hq_differentiableAt (q : ℕ) [NeZero q] {a : ℂ} (b : ℂ) (h0 : 0 < a.re)
    (h1 : a.re < 1) : DifferentiableAt ℂ (fun z => Hq q z b) a := by
  have hq : 1 ≤ q := NeZero.pos q
  exact ((((differentiableAt_const (Me q 0 : ℂ)).mul
      (interp_Xqe_differentiableAt q hq 0 h0 h1)).mul (differentiableAt_const (Xqe q 0 b))).add
    (((differentiableAt_const (Me q 1 : ℂ)).mul
      (interp_Xqe_differentiableAt q hq 1 h0 h1)).mul (differentiableAt_const (Xqe q 1 b))))

/-! ### The main term in the first numerator variable -/

theorem interp_rawH_differentiableAt (hGRH : GRH) (q : ℕ) [NeZero q] {a b s t : ℂ}
    (hab : a + b ≠ 1) (ha0 : 0 < a.re) (ha1 : a.re < 1) (h1 : 3 / 4 < (a + t).re)
    (h2 : 3 / 4 < (b + s).re) (h3 : 3 / 4 < (1 - b + t).re) (h4 : 3 / 4 < (1 - a + s).re)
    (h5 : 3 / 4 ≤ (s + t).re) : DifferentiableAt ℂ (fun z => rawH q z b s t) a := by
  have d1 : DifferentiableAt ℂ (fun z : ℂ => zetaQ q (z + b)) a :=
    interp_comp_diff (g := zetaQ q) (f := fun z => z + b)
      (interp_zetaQ_differentiableAt q hab) (by fun_prop)
  have d2 : DifferentiableAt ℂ (fun z : ℂ => invZetaQ q (z + t)) a :=
    interp_comp_diff (g := invZetaQ q) (f := fun z => z + t)
      (interp_invZetaQ_differentiableAt hGRH q h1) (by fun_prop)
  have d3 : DifferentiableAt ℂ (fun z : ℂ => Aq q z b s t) a :=
    interp_Aq_differentiableAt q (A := fun v => v) (B := fun _ => b) differentiable_id
      (differentiable_const b) h1 h2 h5
  have hab' : 1 - b + (1 - a) ≠ 1 := by
    intro h
    apply hab
    linear_combination -h
  have d4 : DifferentiableAt ℂ (fun z : ℂ => zetaQ q (1 - b + (1 - z))) a :=
    interp_comp_diff (g := zetaQ q) (f := fun z => 1 - b + (1 - z))
      (interp_zetaQ_differentiableAt q hab') (by fun_prop)
  have d5 : DifferentiableAt ℂ (fun z : ℂ => invZetaQ q (1 - z + s)) a :=
    interp_comp_diff (g := invZetaQ q) (f := fun z => 1 - z + s)
      (interp_invZetaQ_differentiableAt hGRH q h4) (by fun_prop)
  have d6 : DifferentiableAt ℂ (fun z : ℂ => Aq q (1 - b) (1 - z) s t) a :=
    interp_Aq_differentiableAt q (A := fun _ => 1 - b) (B := fun v => 1 - v)
      (differentiable_const _) ((differentiable_const (1 : ℂ)).sub differentiable_id) h3 h4 h5
  have d7 := interp_Hq_differentiableAt q b ha0 ha1
  unfold rawH ZqH
  exact ((differentiableAt_const _).mul ((((d1.mul_const _).mul d2).mul_const _).mul d3)).add
    (d7.mul ((((d4.mul_const _).mul_const _).mul d5).mul d6))

/-! ### Symmetry -/

theorem interp_Aq_symm (q : ℕ) (a b c d : ℂ) : Aq q a b c d = Aq q b a d c := by
  unfold Aq
  refine tprod_congr (fun p => ?_)
  have e : -d - c = -c - d := by ring
  rw [e]
  split_ifs
  · ring
  · rfl

theorem interp_ZqH_symm (q : ℕ) (a b c d : ℂ) : ZqH q a b c d = ZqH q b a d c := by
  unfold ZqH
  have e1 : a + b = b + a := add_comm a b
  have e2 : c + d = d + c := add_comm c d
  rw [interp_Aq_symm q a b c d, e1, e2]
  ring

theorem interp_Hq_symm (q : ℕ) [NeZero q] (a b : ℂ) : Hq q a b = Hq q b a := by
  unfold Hq
  ring

theorem interp_rawH_symm (q : ℕ) [NeZero q] (a b s t : ℂ) :
    rawH q a b s t = rawH q b a t s := by
  unfold rawH
  rw [interp_Hq_symm q a b, interp_ZqH_symm q a b s t, interp_ZqH_symm q (1 - b) (1 - a) s t]

/-! ### The continued main term and the ratio sum -/

theorem interp_Mcont_differentiableAt_a (hGRH : GRH) (q : ℕ) [NeZero q] {a b s t : ℂ}
    (hab : a + b ≠ 1) (ha1 : 1 / 4 < a.re) (ha2 : a.re < 3 / 4) (hb1 : 1 / 4 < b.re)
    (hb2 : b.re < 3 / 4) (hs : 1 / 2 < s.re) (ht : 1 / 2 < t.re) :
    DifferentiableAt ℂ (fun z => Mcont q z b s t) a := by
  have hraw : DifferentiableAt ℂ (fun z => rawH q z b s t) a :=
    interp_rawH_differentiableAt hGRH q hab (by linarith) (by linarith)
      (by rw [Complex.add_re]; linarith) (by rw [Complex.add_re]; linarith)
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith)
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith)
      (by rw [Complex.add_re]; linarith)
  have ho : IsOpen {z : ℂ | z + b ≠ 1} :=
    isOpen_ne_fun (continuous_id.add continuous_const) continuous_const
  have hev : (fun z => Mcont q z b s t) =ᶠ[nhds a] fun z => rawH q z b s t := by
    filter_upwards [ho.mem_nhds hab] with z hz
    exact interp_Mcont_of_ne q hz
  exact hraw.congr_of_eventuallyEq hev

theorem interp_Mcont_differentiableAt_b (hGRH : GRH) (q : ℕ) [NeZero q] {a b s t : ℂ}
    (hab : a + b ≠ 1) (ha1 : 1 / 4 < a.re) (ha2 : a.re < 3 / 4) (hb1 : 1 / 4 < b.re)
    (hb2 : b.re < 3 / 4) (hs : 1 / 2 < s.re) (ht : 1 / 2 < t.re) :
    DifferentiableAt ℂ (fun z => Mcont q a z s t) b := by
  have hba : b + a ≠ 1 := by rwa [add_comm]
  have hraw : DifferentiableAt ℂ (fun z => rawH q z a t s) b :=
    interp_rawH_differentiableAt hGRH q hba (by linarith) (by linarith)
      (by rw [Complex.add_re]; linarith) (by rw [Complex.add_re]; linarith)
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith)
      (by simp only [Complex.add_re, Complex.sub_re, Complex.one_re]; linarith)
      (by rw [Complex.add_re]; linarith)
  have ho : IsOpen {z : ℂ | a + z ≠ 1} :=
    isOpen_ne_fun (continuous_const.add continuous_id) continuous_const
  have hev : (fun z => Mcont q a z s t) =ᶠ[nhds b] fun z => rawH q z a t s := by
    filter_upwards [ho.mem_nhds hab] with z hz
    show Mcont q a z s t = rawH q z a t s
    rw [interp_Mcont_of_ne q hz]
    exact interp_rawH_symm q a z s t
  exact hraw.congr_of_eventuallyEq hev

theorem interp_Rsum_differentiable_a (q : ℕ) [NeZero q] (hq : 1 < q) (b s t : ℂ) :
    Differentiable ℂ (fun z => Rsum q z b s t) := by
  unfold Rsum
  apply Differentiable.fun_sum
  intro χ hχ
  have hχ1 : χ ≠ 1 := primitive_ne_one χ (interp_mem_prim hχ) (by omega)
  exact ((DirichletCharacter.differentiable_LFunction hχ1).mul_const _).div_const _

theorem interp_Rsum_differentiable_b (q : ℕ) [NeZero q] (hq : 1 < q) (a s t : ℂ) :
    Differentiable ℂ (fun z => Rsum q a z s t) := by
  unfold Rsum
  apply Differentiable.fun_sum
  intro χ hχ
  have hprim := interp_isPrimitive_star χ (interp_mem_prim hχ)
  have hχ1 : star χ ≠ 1 := primitive_ne_one (star χ) hprim (by omega)
  exact ((DirichletCharacter.differentiable_LFunction hχ1).const_mul _).div_const _

/-- With `b` on the critical line (inside the box of the hypothesis), the continued main term is
holomorphic in `a` across the critical line, including the diagonal point `a = 1 - b`. -/
theorem interp_Mcont_differentiableOn (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η ≤ 1 / 16)
    (q : ℕ) [NeZero q] (hq : 1 < q) {b s t : ℂ} (hb : b.re = 1 / 2) (hs : s.re = 1 / 2 + η)
    (ht : t.re = 1 / 2 + η)
    (hh : max |b.im| (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ))) :
    DifferentiableOn ℂ (fun a => Mcont q a b s t) {a : ℂ | 1 / 4 < a.re ∧ a.re < 3 / 4} := by
  have hS : IsOpen {a : ℂ | 1 / 4 < a.re ∧ a.re < 3 / 4} :=
    (isOpen_lt continuous_const Complex.continuous_re).and
      (isOpen_lt Complex.continuous_re continuous_const)
  have h0re : (1 - b).re = 1 / 2 := by rw [Complex.sub_re, Complex.one_re, hb]; norm_num
  have h0S : (1 - b) ∈ {a : ℂ | 1 / 4 < a.re ∧ a.re < 3 / 4} := by
    show 1 / 4 < (1 - b).re ∧ (1 - b).re < 3 / 4
    rw [h0re]
    constructor <;> norm_num
  have hab0 : (1 - b) + b = 1 := by ring
  have hbox : box q η (1 - b) b s t := by
    refine ⟨h0re, hb, hs, ht, ?_⟩
    have him : (1 - b).im = -b.im := by simp
    rw [him, abs_neg, max_self]
    exact hh
  have hT := interp_Mcont_tendsto q hq η hη hη' hbox hab0
  have hcont : ContinuousAt (fun a => Mcont q a b s t) (1 - b) := by
    apply continuousWithinAt_compl_self.mp
    refine Filter.Tendsto.congr' ?_ hT
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hz' : z + b ≠ 1 := by
      intro h
      apply hz
      show z = 1 - b
      linear_combination h
    exact (interp_Mcont_of_ne q hz').symm
  have hoff : DifferentiableOn ℂ (fun a => Mcont q a b s t)
      ({a : ℂ | 1 / 4 < a.re ∧ a.re < 3 / 4} \ {1 - b}) := by
    intro a ha
    have hab : a + b ≠ 1 := by
      intro h
      apply ha.2
      show a = 1 - b
      linear_combination h
    exact (interp_Mcont_differentiableAt_a hGRH q hab ha.1.1 ha.1.2 (by rw [hb]; norm_num)
      (by rw [hb]; norm_num) (by rw [hs]; linarith) (by rw [ht]; linarith)).differentiableWithinAt
  exact (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (hS.mem_nhds h0S)).mp ⟨hoff, hcont⟩

theorem interp_closure_strip {l u : ℝ} (hlu : l < u) {z : ℂ}
    (hz : z ∈ closure (verticalStrip l u)) : l ≤ z.re ∧ z.re ≤ u := by
  have h := Complex.continuous_re.closure_preimage_subset (Set.Ioo l u) hz
  rw [closure_Ioo hlu.ne] at h
  exact h

/-- Near the diagonal `a + b = 1` (with `b` on the critical line) the continued main term is
bounded by its maximum on the circle `|a - (1 - b)| = η/2` (maximum principle). -/
theorem interp_Mcont_near_bound (hGRH : GRH) (η : ℝ) (hη : 0 < η) (hη' : η < 1 / 16)
    (C0 K0 D0 : ℝ) (hC0 : 0 < C0) (hD0 : 0 ≤ D0) (q : ℕ) [NeZero q] (hq : 1 < q) {a b s t : ℂ}
    (hs : s.re = 1 / 2 + η) (ht : t.re = 1 / 2 + η) (hb : b.re = 1 / 2)
    (hh : max |b.im| (max |s.im| |t.im|) ≤ 100 * Real.log (2 * (q : ℝ)))
    (hnear : ‖a + b - 1‖ < η / 2)
    (hrawb : ∀ z : ℂ, η / 2 ≤ ‖z + b - 1‖ → 5 / 16 ≤ z.re → z.re ≤ 11 / 16 →
      ‖rawH q z b s t‖ ≤ C0 * (q : ℝ) ^ K0 * (1 + |z.im| + |b.im| + |s.im| + |t.im|) ^ D0) :
    ‖Mcont q a b s t‖ ≤
      C0 * (q : ℝ) ^ K0 * (2 * (1 + |a.im| + |b.im| + |s.im| + |t.im|)) ^ D0 := by
  have hM := interp_Mcont_differentiableOn hGRH η hη hη'.le q hq hb hs ht hh
  have hr0 : η / 2 ≠ 0 := by linarith
  have hsub : closure (Metric.ball (1 - b) (η / 2)) ⊆
      {a : ℂ | 1 / 4 < a.re ∧ a.re < 3 / 4} := by
    rw [closure_ball _ hr0]
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have h1 := Complex.abs_re_le_norm (z - (1 - b))
    simp only [Complex.sub_re, Complex.one_re] at h1
    rw [hb] at h1
    have h2 := abs_le.mp (h1.trans hz)
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  have hd : DiffContOnCl ℂ (fun a => Mcont q a b s t) (Metric.ball (1 - b) (η / 2)) :=
    (hM.mono hsub).diffContOnCl
  have hmem : a ∈ closure (Metric.ball (1 - b) (η / 2)) := by
    apply subset_closure
    rw [Metric.mem_ball, dist_eq_norm]
    have e : a - (1 - b) = a + b - 1 := by ring
    rw [e]
    exact hnear
  refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hd ?_ hmem
  intro z hz
  rw [frontier_ball _ hr0, mem_sphere_iff_norm] at hz
  have e : z - (1 - b) = z + b - 1 := by ring
  rw [e] at hz
  have hzb : z + b ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at hz
    linarith
  have h1 := Complex.abs_re_le_norm (z + b - 1)
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re] at h1
  rw [hb, hz] at h1
  have h2 := abs_le.mp h1
  show ‖Mcont q z b s t‖ ≤ _
  rw [interp_Mcont_of_ne q hzb]
  refine (hrawb z hz.ge (by linarith [h2.1]) (by linarith [h2.2])).trans ?_
  have hza : ‖z - a‖ ≤ 1 := by
    have h3 : z - a = (z + b - 1) - (a + b - 1) := by ring
    rw [h3]
    exact (norm_sub_le _ _).trans (by linarith)
  have h4 := Complex.abs_im_le_norm (z - a)
  rw [Complex.sub_im] at h4
  have h5 := abs_sub_abs_le_abs_sub z.im a.im
  have hq0 : (0 : ℝ) ≤ (q : ℝ) ^ K0 := Real.rpow_nonneg (Nat.cast_nonneg q) _
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ?_ ?_ hD0) (mul_nonneg hC0.le hq0)
  · positivity
  · linarith [abs_nonneg b.im, abs_nonneg s.im, abs_nonneg t.im, abs_nonneg a.im]

end GouB2
