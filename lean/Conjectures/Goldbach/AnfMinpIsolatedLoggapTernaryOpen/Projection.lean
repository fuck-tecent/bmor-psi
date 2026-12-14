import Conjectures.Goldbach.AnfMinpIsolatedLoggapTernaryOpen.AlpogeRouteRatiosSqrtWeightedMajorArcProgression

open Finset
open scoped BigOperators ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace IsolatedGoldbachFourier

noncomputable section

def phase (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

lemma phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma norm_phase (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_zmod (W : ℕ) [NeZero W] (k : ℤ) :
    phase ((k : ℝ) / W) = ZMod.stdAddChar (k : ZMod W) := by
  rw [ZMod.stdAddChar_coe]
  unfold phase
  congr 1
  push_cast
  ring

lemma phase_zmod_nat (W : ℕ) [NeZero W] (n : ℕ) :
    phase ((n : ℝ) / W) = ZMod.stdAddChar (n : ZMod W) := by
  simpa only [Int.cast_natCast] using phase_zmod W (n : ℤ)

lemma sum_char {W : ℕ} [NeZero W] (t : ZMod W) :
    (∑ j : ZMod W, ZMod.stdAddChar (t * j)) = if t = 0 then (W : ℂ) else 0 := by
  split_ifs with h
  · simp [h, ZMod.card, nsmul_eq_mul]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar W h)

def projector (W : ℕ) [NeZero W] (b : ZMod W) (F : ℝ → ℂ) (α : ℝ) : ℂ :=
  (W : ℂ)⁻¹ * ∑ j : ZMod W,
    ZMod.stdAddChar (-(j * b)) * F (α + (j.val : ℝ) / W)

lemma char_mul (W : ℕ) [NeZero W] (b : ZMod W) (n : ℕ) (j : ZMod W) :
    ZMod.stdAddChar (-(j * b)) * phase ((j.val : ℝ) / W * n) =
      ZMod.stdAddChar (((n : ZMod W) - b) * j) := by
  rw [show (j.val : ℝ) / W * n = ((j.val * n : ℕ) : ℝ) / W by
    push_cast
    ring]
  rw [phase_zmod_nat, Nat.cast_mul, ZMod.natCast_zmod_val, ← AddChar.map_add_eq_mul]
  congr 1
  ring

theorem projector_sum {W : ℕ} [NeZero W] (b : ZMod W)
    (A : Finset ℕ) (c : ℕ → ℂ) (α : ℝ) :
    projector W b (fun t => ∑ n ∈ A, c n * phase (t * n)) α =
      ∑ n ∈ A, if (n : ZMod W) = b then c n * phase (α * n) else 0 := by
  classical
  unfold projector
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [← Finset.mul_sum]
  simp_rw [add_mul, phase_add]
  have hterm (j : ZMod W) :
      ZMod.stdAddChar (-(j * b)) * (c n * (phase (α * n) * phase ((j.val : ℝ) / W * n))) =
        (c n * phase (α * n)) * ZMod.stdAddChar (((n : ZMod W) - b) * j) := by
    rw [← char_mul W b n j]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_char]
  by_cases hn : (n : ZMod W) = b
  · have hW : (W : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
    simp only [hn, sub_self, ite_true]
    field_simp
  · simp [hn, sub_eq_zero]

def apPrefix (q a : ℕ) (t : ℝ) : ℝ :=
  ∑ n ∈ (Finset.range (⌊t⌋₊ + 1)).filter (fun n => n % q = a % q), Λ n

def APBound (C : ℝ) : Prop :=
  ∀ (q a : ℕ), 0 < q → a.Coprime q → ∀ t : ℝ, 0 ≤ t →
    |apPrefix q a t - t / (q.totient : ℝ)| ≤
      C * Real.sqrt (t + 1) * (Real.log (2 * (q : ℝ) * (t + 1))) ^ 2

def weightedSum (X : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (2 * X),
    (Real.sqrt ((n : ℝ) / (X : ℝ)) : ℂ) * (Λ n : ℂ) * phase (α * n)

def kernel (X : ℕ) (β : ℝ) : ℂ :=
  (X : ℂ) * ∫ u : ℝ in (0 : ℝ)..2, (Real.sqrt u : ℂ) * phase (((X : ℝ) * β) * u)

def reducedCoeff (L k : ℕ) : ℂ :=
  let d := L / Nat.gcd k L
  (μ d : ℂ) / (d.totient : ℂ)

def errorBound (C : ℝ) (X L : ℕ) (β : ℝ) : ℝ :=
  100 * C * (L : ℝ) * (1 + (X : ℝ) * |β|) * Real.sqrt ((X : ℝ) + 1) *
    (Real.log (8 * (L : ℝ) * ((X : ℝ) + 1))) ^ 2

theorem lifted_bound (C : ℝ) (hC : 1 ≤ C) (hAP : APBound C)
    (X L k : ℕ) (hX : 1 ≤ X) (hL : 0 < L) (β : ℝ) :
    ‖weightedSum X ((k : ℝ) / L + β) - reducedCoeff L k * kernel X β‖ ≤
      errorBound C X L β := by
  let g := Nat.gcd k L
  let a := k / g
  let d := L / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right k hL
  have ha : a * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k L)
  have hd : d * g = L := Nat.div_mul_cancel (Nat.gcd_dvd_right k L)
  have hdpos : 0 < d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hd
    exact hL.ne' hd.symm
  have hac : a.Coprime d := Nat.coprime_div_gcd_div_gcd hg
  have hv : (k : ℝ) / L = (a : ℝ) / d := by
    rw [← ha, ← hd]
    push_cast
    field_simp
  rw [hv]
  have hmajor := Conjectures.Goldbach.AlpogeRouteRatiosSqrtWeightedMajorArcProgression
    C hC hAP X d a hX hdpos hac β
  have hmain :
      ‖weightedSum X ((a : ℝ) / d + β) - reducedCoeff L k * kernel X β‖ ≤
        errorBound C X d β := by
    simpa only [weightedSum, reducedCoeff, kernel, phase, errorBound, ← mul_assoc] using hmajor
  refine hmain.trans ?_
  have hdL : (d : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.div_le_self L g
  have hC0 : 0 ≤ C := by linarith
  have hlog : 0 ≤ Real.log (8 * (d : ℝ) * ((X : ℝ) + 1)) := by
    apply Real.log_nonneg
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hdpos
    nlinarith
  unfold errorBound
  gcongr

def projectedCoeff (q W : ℕ) [NeZero W] (a : ℕ) (b : ZMod W) : ℂ :=
  (W : ℂ)⁻¹ * ∑ j : ZMod W, ZMod.stdAddChar (-(j * b)) *
    reducedCoeff (q * W) (a + q * j.val)

theorem projected_bound (C : ℝ) (hC : 1 ≤ C) (hAP : APBound C)
    (X q W a : ℕ) [NeZero W] (hX : 1 ≤ X) (hq : 0 < q) (b : ZMod W) (β : ℝ) :
    ‖projector W b (weightedSum X) ((a : ℝ) / (q * W : ℕ) + β) -
      projectedCoeff q W a b * kernel X β‖ ≤ errorBound C X (q * W) β := by
  have hW : 0 < W := Nat.pos_of_ne_zero (NeZero.ne W)
  have hWreal : (0 : ℝ) < W := by exact_mod_cast hW
  have hqreal : (0 : ℝ) < q := by exact_mod_cast hq
  have harg (j : ZMod W) :
      (a : ℝ) / (q * W : ℕ) + β + (j.val : ℝ) / W =
        ((a + q * j.val : ℕ) : ℝ) / (q * W : ℕ) + β := by
    push_cast
    field_simp
    ring
  unfold projector projectedCoeff
  rw [mul_assoc, ← mul_sub, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp_rw [harg, mul_assoc, ← mul_sub]
  rw [norm_mul, norm_inv, Complex.norm_natCast]
  have hnorm (j : ZMod W) : ‖ZMod.stdAddChar (-(j * b))‖ = 1 := by
    rw [← ZMod.natCast_zmod_val (-(j * b)), ← phase_zmod_nat, norm_phase]
  calc
    _ ≤ (W : ℝ)⁻¹ * ∑ j : ZMod W, errorBound C X (q * W) β := by
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum ?_))
        (inv_nonneg.mpr hWreal.le)
      intro j _
      rw [norm_mul, hnorm, one_mul]
      exact lifted_bound C hC hAP X (q * W) (a + q * j.val) hX (Nat.mul_pos hq hW) β
    _ = _ := by simp [ZMod.card, nsmul_eq_mul, hWreal.ne']


private lemma sum_primitiveRoots (n : ℕ) :
    (∑ z ∈ primitiveRoots n ℂ, z) = (ArithmeticFunction.moebius n : ℂ) := by
  classical
  let F : ArithmeticFunction ℂ := ⟨fun k => ∑ z ∈ primitiveRoots k ℂ, z, by simp⟩
  have hF : F * (ζ : ArithmeticFunction ℂ) = 1 := by
    ext k
    by_cases hk : k = 0
    · subst k
      simp
    have : NeZero k := ⟨hk⟩
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    let z := Complex.exp (2 * Real.pi * Complex.I / (k : ℂ))
    have hz : IsPrimitiveRoot z k := Complex.isPrimitiveRoot_exp k hk
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    change (∑ i ∈ k.divisors, ∑ t ∈ primitiveRoots i ℂ, t) = _
    rw [← Finset.sum_biUnion (fun i _ j _ hij => IsPrimitiveRoot.disjoint hij),
      ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    have hall : (∑ j ∈ Finset.range k, z ^ j) = ∑ t ∈ Polynomial.nthRootsFinset k (1 : ℂ), t := by
      apply Finset.sum_bij (fun j _ => z ^ j)
      · intro j _
        apply (Polynomial.mem_nthRootsFinset hk' _).mpr
        rw [← pow_mul, Nat.mul_comm, pow_mul, hz.pow_eq_one, one_pow]
      · intro i hi j hj eq
        exact hz.pow_inj (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) eq
      · intro x hx
        obtain ⟨j, hj, he⟩ := hz.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset hk' _).mp hx)
        exact ⟨j, Finset.mem_range.mpr hj, he⟩
      · intros
        rfl
    rw [← hall]
    by_cases h1 : k = 1
    · subst k
      simp
    · rw [hz.geom_sum_eq_zero (by omega)]
      simp [h1]
  have hμ : F = (μ : ArithmeticFunction ℂ) := by
    calc
      F = (F * (ζ : ArithmeticFunction ℂ)) * (μ : ArithmeticFunction ℂ) := by
        rw [mul_assoc, ArithmeticFunction.coe_zeta_mul_coe_moebius, mul_one]
      _ = (μ : ArithmeticFunction ℂ) := by rw [hF, one_mul]
  exact congrArg (fun f : ArithmeticFunction ℂ => f n) hμ

private lemma ramanujan_coprime (q a : ℕ) (hq : 0 < q) (ha : a.Coprime q) :
    (∑ r ∈ (Finset.range q).filter (fun r => r.Coprime q),
      phase ((a : ℝ) * (r : ℝ) / (q : ℝ))) = (ArithmeticFunction.moebius q : ℂ) := by
  classical
  have : NeZero q := ⟨hq.ne'⟩
  let θ : ℂ := 2 * Real.pi * Complex.I * ((a : ℂ) / (q : ℂ))
  have hz : IsPrimitiveRoot (Complex.exp θ) q :=
    Complex.isPrimitiveRoot_exp_of_coprime a q hq.ne' ha
  rw [← sum_primitiveRoots q]
  apply Finset.sum_bij (fun r _ => Complex.exp θ ^ r)
  · intro r hr
    exact (mem_primitiveRoots hq).mpr (hz.pow_of_coprime r (Finset.mem_filter.mp hr).2)
  · intro r₁ hr₁ r₂ hr₂
    exact hz.pow_inj
      (Finset.mem_range.mp (Finset.mem_filter.mp hr₁).1)
      (Finset.mem_range.mp (Finset.mem_filter.mp hr₂).1)
  · intro x hx
    obtain ⟨r, hr, hc, he⟩ := hz.isPrimitiveRoot_iff.mp ((mem_primitiveRoots hq).mp hx)
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hc⟩, he⟩
  · intro r _
    unfold phase
    rw [← Complex.exp_nat_mul]
    congr 1
    dsimp [θ]
    push_cast
    ring


lemma coprime_sum_eq_moebius (d a : ℕ) [NeZero d] (ha : a.Coprime d) :
    (∑ u : (ZMod d)ˣ, ZMod.stdAddChar ((a : ZMod d) * (u : ZMod d))) =
      (μ d : ℂ) := by
  classical
  rw [← ramanujan_coprime d a (NeZero.pos d) ha]
  symm
  apply Finset.sum_bij (fun r hr => ZMod.unitOfCoprime r (Finset.mem_filter.mp hr).2)
  · simp
  · intro r hr s hs h
    have he := congrArg (fun u : (ZMod d)ˣ => (u : ZMod d).val) h
    simpa only [ZMod.coe_unitOfCoprime,
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hr).1),
      ZMod.val_natCast_of_lt (Finset.mem_range.mp (Finset.mem_filter.mp hs).1)] using he
  · intro u _
    refine ⟨(u : ZMod d).val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
      ZMod.val_coe_unit_coprime u⟩, ?_⟩
    apply Units.ext
    simp [ZMod.coe_unitOfCoprime]
  · intro r hr
    rw [ZMod.coe_unitOfCoprime]
    simpa only [Nat.cast_mul] using phase_zmod_nat d (a * r)

lemma expect_units_map {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (f : G →* H) (hf : Function.Surjective f) (F : H → ℂ) :
    (𝔼 x : G, F (f x)) = 𝔼 y : H, F y := by
  classical
  let e : G ≃ H × f.ker := (Equiv.sigmaFiberEquiv f).symm.trans
    (Equiv.sigmaEquivProdOfEquiv (MonoidHom.fiberEquivKerOfSurjective hf))
  calc
    _ = 𝔼 t : H × f.ker, F t.1 := Fintype.expect_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      rw [← Finset.univ_product_univ, Finset.expect_product]
      simp

def unitMean (L : ℕ) [NeZero L] (k : ℕ) : ℂ :=
  𝔼 u : (ZMod L)ˣ, ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L))

lemma reducedCoeff_eq_unitMean (L : ℕ) [NeZero L] (k : ℕ) :
    reducedCoeff L k = unitMean L k := by
  let g := Nat.gcd k L
  let a := k / g
  let d := L / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_right k (NeZero.pos L)
  have ha : a * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k L)
  have hd : d * g = L := Nat.div_mul_cancel (Nat.gcd_dvd_right k L)
  have hdpos : 0 < d := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hd
    exact NeZero.ne L hd.symm
  let : NeZero d := ⟨hdpos.ne'⟩
  let hdvd : d ∣ L := ⟨g, hd.symm⟩
  let F (u : (ZMod d)ˣ) : ℂ := ZMod.stdAddChar ((a : ZMod d) * (u : ZMod d))
  have hac : a.Coprime d := Nat.coprime_div_gcd_div_gcd hg
  have hfreq (u : (ZMod L)ˣ) :
      ZMod.stdAddChar ((k : ZMod L) * (u : ZMod L)) = F (ZMod.unitsMap hdvd u) := by
    let r := (u : ZMod L).val
    have hcastL : (r : ZMod L) = (u : ZMod L) := ZMod.natCast_zmod_val _
    have hcastD : (r : ZMod d) = (ZMod.unitsMap hdvd u : ZMod d) := by
      rw [ZMod.unitsMap_val, ZMod.natCast_val]
    unfold F
    rw [← hcastL, ← hcastD, ← Nat.cast_mul, ← Nat.cast_mul, ← phase_zmod_nat, ← phase_zmod_nat]
    congr 1
    rw [← ha, ← hd]
    have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    have hdr : (d : ℝ) ≠ 0 := by exact_mod_cast hdpos.ne'
    push_cast
    field_simp
  unfold unitMean
  simp_rw [hfreq, expect_units_map _ (ZMod.unitsMap_surjective hdvd) F]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card_units_eq_totient]
  unfold F reducedCoeff
  rw [coprime_sum_eq_moebius d a hac]

theorem projectedCoeff_eq_unit_fiber (q W a : ℕ) [NeZero W] [NeZero (q * W)]
    (b : ZMod W) :
    projectedCoeff q W a b =
      𝔼 u : (ZMod (q * W))ˣ,
        if (((u : ZMod (q * W)).val : ℕ) : ZMod W) = b then
          ZMod.stdAddChar ((a : ZMod (q * W)) * (u : ZMod (q * W)))
        else 0 := by
  classical
  unfold projectedCoeff
  have havg (f : ZMod W → ℂ) : (W : ℂ)⁻¹ * ∑ j, f j = 𝔼 j, f j := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_mul_inv, mul_comm]
  rw [havg]
  simp_rw [reducedCoeff_eq_unitMean, unitMean, Finset.mul_expect]
  rw [Finset.expect_comm]
  apply Finset.expect_congr rfl
  intro u _
  let r := (u : ZMod (q * W)).val
  let L := q * W
  have hfreq (j : ZMod W) :
       ZMod.stdAddChar (((a + q * j.val : ℕ) : ZMod L) * (u : ZMod L)) =
        phase (((a : ℝ) / L + (j.val : ℝ) / W) * r) := by
    rw [← ZMod.natCast_zmod_val (u : ZMod L), ← Nat.cast_mul, ← phase_zmod_nat]
    have hW : (W : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne W)
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (fun h => NeZero.ne (q * W) (by simp [h]))
    unfold r L
    congr 1
    push_cast
    field_simp
  simp_rw [hfreq]
  have h := projector_sum b ({r} : Finset ℕ) (fun _ => (1 : ℂ)) ((a : ℝ) / L)
  simp only [Finset.sum_singleton, one_mul, projector, havg] at h
  have hcenter : phase ((a : ℝ) / L * r) =
      ZMod.stdAddChar ((a : ZMod L) * (u : ZMod L)) := by
    rw [← ZMod.natCast_zmod_val (u : ZMod L)]
    simpa only [Nat.cast_mul, div_mul_eq_mul_div] using phase_zmod_nat L (a * r)
  exact h.trans (by rw [hcenter])

theorem projectedCoeff_zero_of_common_prime (q W a p : ℕ) [NeZero W]
    (b : ZMod W) (ha : a.Coprime q) (hp : p.Prime) (hpq : p ∣ q) (hpW : p ∣ W) :
    projectedCoeff q W a b = 0 := by
  unfold projectedCoeff
  suffices h : ∀ j : ZMod W, reducedCoeff (q * W) (a + q * j.val) = 0 by simp [h]
  intro j
  let k := a + q * j.val
  let L := q * W
  have hpk : p.Coprime k := by
    rw [Nat.Prime.coprime_iff_not_dvd hp]
    intro h
    have hd : p ∣ q * j.val := dvd_mul_of_dvd_left hpq _
    have hpa : p ∣ a := by
      have hsub : k - q * j.val = a := by dsimp [k]; omega
      exact hsub ▸ Nat.dvd_sub h hd
    have hpg := Nat.dvd_gcd hpa hpq
    rw [ha.gcd_eq_one] at hpg
    exact hp.not_dvd_one hpg
  let g := Nat.gcd k L
  have hpg : (p * p).Coprime g := by
    simpa only [pow_two] using (hpk.pow_left 2).coprime_dvd_right (Nat.gcd_dvd_left k L)
  have hdvd : p * p ∣ L := Nat.mul_dvd_mul hpq hpW
  have hfactor : L / g * g = L := Nat.div_mul_cancel (Nat.gcd_dvd_right k L)
  have hsq : p * p ∣ L / g := hpg.dvd_of_dvd_mul_right (by rwa [hfactor])
  have hns : ¬ Squarefree (L / g) := fun hh =>
    Nat.squarefree_iff_prime_squarefree.mp hh p hp hsq
  change (μ (L / g) : ℂ) / ((L / g).totient : ℂ) = 0
  simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]

lemma reducedCoeff_mul_of_coprime (q W k : ℕ) (hqW : q.Coprime W) (hkq : k.Coprime q) :
    reducedCoeff (q * W) k =
      ((μ q : ℂ) / (q.totient : ℂ)) * reducedCoeff W k := by
  unfold reducedCoeff
  rw [mul_comm q W, hkq.symm.gcd_mul_right_cancel_right W]
  let g := Nat.gcd k W
  have hg : g ∣ W := Nat.gcd_dvd_right k W
  have hfactor : W * q / g = q * (W / g) := by
    rw [mul_comm W q, Nat.mul_div_assoc q hg]
  change (μ (W * q / g) : ℂ) / ((W * q / g).totient : ℂ) =
    (μ q : ℂ) / (q.totient : ℂ) * ((μ (W / g) : ℂ) / ((W / g).totient : ℂ))
  have hc : q.Coprime (W / g) := hqW.coprime_div_right hg
  rw [hfactor, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hc,
    Nat.totient_mul hc, Nat.cast_mul, Int.cast_mul, div_mul_div_comm]

theorem projectedCoeff_of_coprime (q W a : ℕ) [NeZero W] (b : (ZMod W)ˣ)
    (ha : a.Coprime q) (hqW : q.Coprime W) :
    projectedCoeff q W a (b : ZMod W) =
      ((μ q : ℂ) / (q.totient : ℂ)) *
        ZMod.stdAddChar ((a : ZMod W) *
          (↑((ZMod.unitOfCoprime q hqW)⁻¹ * b) : ZMod W)) / (W.totient : ℂ) := by
  classical
  let B := (μ q : ℂ) / (q.totient : ℂ)
  let v := ZMod.unitOfCoprime q hqW
  have hqcast : (v : ZMod W) = (q : ZMod W) := ZMod.coe_unitOfCoprime q hqW
  have hconst (j : ZMod W) :
      reducedCoeff (q * W) (a + q * j.val) = B * unitMean W (a + q * j.val) := by
    rw [reducedCoeff_mul_of_coprime q W _ hqW ((Nat.coprime_add_mul_left_left a q j.val).mpr ha),
      reducedCoeff_eq_unitMean]
  have havg (f : ZMod W → ℂ) : (W : ℂ)⁻¹ * ∑ j, f j = 𝔼 j, f j := by
    rw [Fintype.expect_eq_sum_div_card, ZMod.card, div_eq_mul_inv, mul_comm]
  have hchar (u : (ZMod W)ˣ) (j : ZMod W) :
      ZMod.stdAddChar (-(j * (b : ZMod W))) *
        ZMod.stdAddChar (((a + q * j.val : ℕ) : ZMod W) * (u : ZMod W)) =
      ZMod.stdAddChar ((a : ZMod W) * (u : ZMod W)) *
        ZMod.stdAddChar (((q : ZMod W) * (u : ZMod W) - (b : ZMod W)) * j) := by
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    push_cast
    rw [ZMod.natCast_zmod_val]
    congr 1
    ring
  have hortho (t : ZMod W) :
      (𝔼 j : ZMod W, ZMod.stdAddChar (t * j)) = if t = 0 then (1 : ℂ) else 0 := by
    rw [Fintype.expect_eq_sum_div_card, sum_char, ZMod.card]
    split_ifs
    · exact div_self (Nat.cast_ne_zero.mpr (NeZero.ne W))
    · exact zero_div _
  have hroot (u : (ZMod W)ˣ) :
      (q : ZMod W) * (u : ZMod W) - (b : ZMod W) = 0 ↔ u = v⁻¹ * b := by
    rw [sub_eq_zero, ← hqcast, ← Units.val_mul, Units.val_inj, eq_inv_mul_iff_mul_eq]
  unfold projectedCoeff
  rw [havg]
  simp_rw [hconst, show ∀ v w : ℂ, v * (B * w) = B * (v * w) by intros; ring]
  rw [← Finset.mul_expect]
  simp_rw [unitMean, Finset.mul_expect, hchar]
  rw [Finset.expect_comm]
  simp_rw [← Finset.mul_expect, hortho, hroot, mul_ite, mul_one, mul_zero]
  rw [Fintype.expect_eq_sum_div_card, ZMod.card_units_eq_totient]
  simp [B, v, mul_div_assoc]

def restrictedSum (W : ℕ) (b : ZMod W) (X : ℕ) (α : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 (2 * X), if (n : ZMod W) = b then
    (Real.sqrt ((n : ℝ) / (X : ℝ)) : ℂ) * (Λ n : ℂ) * phase (α * n) else 0

theorem projected_major_arc (C : ℝ) (hC : 1 ≤ C) (hAP : APBound C)
    (X q W a : ℕ) [NeZero W] (hX : 1 ≤ X) (hq : 0 < q)
    (b : ZMod W) (β : ℝ) :
    ‖restrictedSum W b X ((a : ℝ) / (q * W : ℕ) + β) -
      projectedCoeff q W a b * kernel X β‖ ≤ errorBound C X (q * W) β := by
  unfold restrictedSum
  rw [← projector_sum b (Finset.Icc 1 (2 * X))
    (fun n => (Real.sqrt ((n : ℝ) / (X : ℝ)) : ℂ) * (Λ n : ℂ))]
  exact projected_bound C hC hAP X q W a hX hq b β

end

end IsolatedGoldbachFourier
