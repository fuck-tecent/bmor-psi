import Conjectures.Erdos.P269.Part01
noncomputable section
/- Inlined local module GeneratedBasisGrowth. -/
section


/-! A polynomial bound uniform over every generating family of a fixed size. -/

namespace Erdos269Proof

theorem generatedLatticeBasisBound_polynomial (n count : ℕ) :
    ∃ C : ℤ, 0 < C ∧ ∀ B : ℤ, 1 ≤ B →
      generatedLatticeBasisBound n count B ≤ C * B ^ (3 ^ n) := by
  induction n with
  | zero =>
      refine ⟨1, by norm_num, ?_⟩
      intro B hB
      simpa [generatedLatticeBasisBound] using (le_trans (by norm_num : (0 : ℤ) ≤ 1) hB)
  | succ n ih =>
      obtain ⟨C, hC, hbound⟩ := ih
      let a : ℤ := count * (count + 1)
      have ha : 0 ≤ a := by dsimp [a]; positivity
      refine ⟨a + C * (a + 1) ^ (3 ^ n), by positivity, ?_⟩
      intro B hB
      have hB0 : 0 ≤ B := le_trans (by norm_num) hB
      let next := B + B * (a * B ^ 2)
      have hnext : 1 ≤ next := by
        exact hB.trans (le_add_of_nonneg_right (mul_nonneg hB0 (mul_nonneg ha (sq_nonneg B))))
      have hBcube : B ≤ B ^ 3 := by
        simpa only [pow_one] using (pow_le_pow_right₀ hB (by decide : (1 : ℕ) ≤ 3))
      have hnextUpper : next ≤ (a + 1) * B ^ 3 := by
        calc
          next = B + a * B ^ 3 := by dsimp [next]; ring
          _ ≤ B ^ 3 + a * B ^ 3 := add_le_add hBcube le_rfl
          _ = _ := by ring
      have hpower : next ^ (3 ^ n) ≤ ((a + 1) * B ^ 3) ^ (3 ^ n) :=
        pow_le_pow_left₀ (le_trans (by norm_num) hnext) hnextUpper _
      have hexponent : 2 ≤ 3 ^ (n + 1) := by
        have hp : 0 < (3 : ℕ) ^ n := pow_pos (by decide) _
        rw [pow_succ]
        omega
      have hhead : a * B ^ 2 ≤ a * B ^ (3 ^ (n + 1)) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB hexponent) ha
      have hpowerEq : ((a + 1) * B ^ 3) ^ (3 ^ n) =
          (a + 1) ^ (3 ^ n) * B ^ (3 ^ (n + 1)) := by
        rw [mul_pow, ← pow_mul]
        congr 2
        simp only [pow_succ, Nat.mul_comm]
      change a * B ^ 2 + generatedLatticeBasisBound n count next ≤ _
      calc
        _ ≤ a * B ^ (3 ^ (n + 1)) + C * ((a + 1) * B ^ 3) ^ (3 ^ n) :=
          (add_le_add) hhead ((hbound next hnext).trans (mul_le_mul_of_nonneg_left hpower hC.le))
        _ = _ := by rw [hpowerEq]; ring

end Erdos269Proof

end

/- Inlined local module PolynomialHeightBounds. -/
section




/-! Polynomial upper bounds with constants independent of a source matrix or witness set. -/

namespace Erdos269Proof

def PolynomialUpperBound (f : ℝ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ B : ℝ, 0 ≤ B →
    0 ≤ f B ∧ f B ≤ C * (B + 1) ^ d

theorem polynomialUpperBound_const (c : ℝ) (hc : 0 ≤ c) :
    PolynomialUpperBound (fun _ => c) := by
  exact ⟨c + 1, by positivity, 0, fun _ _ => ⟨hc, by simp⟩⟩

theorem polynomialUpperBound_id : PolynomialUpperBound (fun B => B) := by
  exact ⟨1, by norm_num, 1, fun B hB => ⟨hB, by simp⟩⟩

theorem PolynomialUpperBound.add {f g : ℝ → ℝ}
    (hf : PolynomialUpperBound f) (hg : PolynomialUpperBound g) :
    PolynomialUpperBound (fun B => f B + g B) := by
  obtain ⟨C, hC, d, hf⟩ := hf
  obtain ⟨D, hD, e, hg⟩ := hg
  refine ⟨C + D, by positivity, d + e, ?_⟩
  intro B hB
  obtain ⟨hf0, hfB⟩ := hf B hB
  obtain ⟨hg0, hgB⟩ := hg B hB
  have hbase : 1 ≤ B + 1 := by linarith
  refine ⟨add_nonneg hf0 hg0, ?_⟩
  calc
    f B + g B ≤ C * (B + 1) ^ d + D * (B + 1) ^ e := add_le_add hfB hgB
    _ ≤ C * (B + 1) ^ (d + e) + D * (B + 1) ^ (d + e) := add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (by omega)) hC.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hbase (by omega)) hD.le)
    _ = _ := by ring

theorem PolynomialUpperBound.mul {f g : ℝ → ℝ}
    (hf : PolynomialUpperBound f) (hg : PolynomialUpperBound g) :
    PolynomialUpperBound (fun B => f B * g B) := by
  obtain ⟨C, hC, d, hf⟩ := hf
  obtain ⟨D, hD, e, hg⟩ := hg
  refine ⟨C * D, mul_pos hC hD, d + e, ?_⟩
  intro B hB
  obtain ⟨hf0, hfB⟩ := hf B hB
  obtain ⟨hg0, hgB⟩ := hg B hB
  refine ⟨mul_nonneg hf0 hg0, ?_⟩
  calc
    f B * g B ≤ (C * (B + 1) ^ d) * (D * (B + 1) ^ e) :=
      mul_le_mul hfB hgB hg0 (by positivity)
    _ = _ := by rw [pow_add]; ring

theorem PolynomialUpperBound.pow {f : ℝ → ℝ}
    (hf : PolynomialUpperBound f) (k : ℕ) :
    PolynomialUpperBound (fun B => f B ^ k) := by
  obtain ⟨C, hC, d, hf⟩ := hf
  refine ⟨C ^ k, pow_pos hC _, d * k, ?_⟩
  intro B hB
  obtain ⟨hf0, hfB⟩ := hf B hB
  refine ⟨pow_nonneg hf0 _, ?_⟩
  calc
    f B ^ k ≤ (C * (B + 1) ^ d) ^ k := pow_le_pow_left₀ hf0 hfB _
    _ = _ := by rw [mul_pow, pow_mul]

theorem PolynomialUpperBound.ceil {f : ℝ → ℝ}
    (hf : PolynomialUpperBound f) :
    PolynomialUpperBound (fun B => (Int.ceil (f B) : ℝ)) := by
  obtain ⟨C, hC, d, hf⟩ := hf
  refine ⟨C + 1, by positivity, d, ?_⟩
  intro B hB
  obtain ⟨hf0, hfB⟩ := hf B hB
  have hceil0 : (0 : ℝ) ≤ (Int.ceil (f B) : ℝ) := by
    exact_mod_cast Int.ceil_nonneg hf0
  refine ⟨hceil0, ?_⟩
  calc
    (Int.ceil (f B) : ℝ) ≤ f B + 1 := (Int.ceil_lt_add_one _).le
    _ ≤ C * (B + 1) ^ d + (B + 1) ^ d :=
      (add_le_add) hfB (one_le_pow₀ (by linarith : 1 ≤ B + 1))
    _ = _ := by ring

theorem PolynomialUpperBound.comp {f g : ℝ → ℝ}
    (hf : PolynomialUpperBound f) (hg : PolynomialUpperBound g) :
    PolynomialUpperBound (fun B => f (g B)) := by
  obtain ⟨C, hC, d, hf⟩ := hf
  obtain ⟨D, hD, e, hg⟩ := hg
  refine ⟨C * (D + 1) ^ d, by positivity, e * d, ?_⟩
  intro B hB
  obtain ⟨hg0, hgB⟩ := hg B hB
  obtain ⟨hf0, hfB⟩ := hf (g B) hg0
  have hinput : g B + 1 ≤ (D + 1) * (B + 1) ^ e := by
    calc
      g B + 1 ≤ D * (B + 1) ^ e + (B + 1) ^ e :=
        (add_le_add) hgB (one_le_pow₀ (by linarith : 1 ≤ B + 1))
      _ = _ := by ring
  refine ⟨hf0, ?_⟩
  calc
    f (g B) ≤ C * (g B + 1) ^ d := hfB
    _ ≤ C * ((D + 1) * (B + 1) ^ e) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinput _) hC.le
    _ = _ := by rw [mul_pow, pow_mul]; ring

theorem generatedLatticeBasisBound_zero (n count : ℕ) :
    generatedLatticeBasisBound n count 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [generatedLatticeBasisBound] using ih

theorem PolynomialUpperBound.generated {f : ℝ → ℝ}
    (hf : PolynomialUpperBound f) (n count : ℕ) :
    PolynomialUpperBound (fun B =>
      (generatedLatticeBasisBound n count (Int.ceil (f B)) : ℝ)) := by
  obtain ⟨C, hC, d, hceil⟩ := hf.ceil
  obtain ⟨K, hK, hgenerated⟩ := generatedLatticeBasisBound_polynomial n count
  refine ⟨(K : ℝ) * C ^ (3 ^ n), mul_pos (by exact_mod_cast hK) (pow_pos hC _),
    d * (3 ^ n), ?_⟩
  intro B hB
  have hinput : (0 : ℤ) ≤ Int.ceil (f B) := by
    have h := (hceil B hB).1
    change (0 : ℝ) ≤ (Int.ceil (f B) : ℝ) at h
    exact_mod_cast h
  have hgenerated0 := generatedLatticeBasisBound_nonnegative n count hinput
  refine ⟨?_, ?_⟩
  · change (0 : ℝ) ≤ (generatedLatticeBasisBound n count (Int.ceil (f B)) : ℝ)
    exact_mod_cast hgenerated0
  have hstep : (generatedLatticeBasisBound n count (Int.ceil (f B)) : ℝ) ≤
      (K : ℝ) * (Int.ceil (f B) : ℝ) ^ (3 ^ n) := by
    by_cases hz : Int.ceil (f B) = 0
    · simp only [hz, generatedLatticeBasisBound_zero, Int.cast_zero]
      positivity
    · exact_mod_cast hgenerated _ (show 1 ≤ Int.ceil (f B) by omega)
  calc
    _ ≤ (K : ℝ) * (Int.ceil (f B) : ℝ) ^ (3 ^ n) := hstep
    _ ≤ (K : ℝ) * (C * (B + 1) ^ d) ^ (3 ^ n) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (hceil B hB).1 (hceil B hB).2 _) (by exact_mod_cast hK.le)
    _ = _ := by rw [mul_pow, pow_mul]; ring

theorem polynomialUpperBound_finite_sup {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, PolynomialUpperBound (f i)) :
    PolynomialUpperBound (fun B =>
      (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun i => f i B)) := by
  classical
  choose C hC d hbound using hf
  let totalC : ℝ := ∑ i, C i
  let totalD : ℕ := ∑ i, d i
  have htotalC : 0 < totalC := Finset.sum_pos (fun i _ => hC i) Finset.univ_nonempty
  refine ⟨totalC, htotalC, totalD, ?_⟩
  intro B hB
  have hiC (i : ι) : C i ≤ totalC :=
    Finset.single_le_sum (fun j _ => (hC j).le) (Finset.mem_univ i)
  have hid (i : ι) : d i ≤ totalD :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (d j)) (Finset.mem_univ i)
  constructor
  · let i : ι := Classical.choice inferInstance
    exact (hbound i B hB).1.trans (Finset.le_sup' (fun i => f i B) (Finset.mem_univ i))
  · apply Finset.sup'_le
    intro i _
    calc
      f i B ≤ C i * (B + 1) ^ d i := (hbound i B hB).2
      _ ≤ totalC * (B + 1) ^ totalD :=
        mul_le_mul (hiC i) (pow_le_pow_right₀ (by linarith : 1 ≤ B + 1) (hid i))
          (by positivity) htotalC.le

theorem PolynomialUpperBound.eventually_uniform_power {f : ℝ → ℝ}
    (hf : PolynomialUpperBound f) :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in Filter.atTop,
      ∀ H : ℝ, 0 ≤ H → f (Y ^ H) ≤ Y ^ (H * d + ε) := by
  obtain ⟨C, hCpos, d, hf⟩ := hf
  refine ⟨d, ?_⟩
  intro ε hε
  have hC : ∀ᶠ Y : ℝ in Filter.atTop, C * 2 ^ d ≤ Y ^ ε :=
    (tendsto_rpow_atTop hε).eventually (Filter.eventually_ge_atTop (C * 2 ^ d))
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ), hC] with Y hY hCY
  intro H hH
  have hY0 : 0 ≤ Y := by linarith
  have hinput : 1 ≤ Y ^ H := Real.one_le_rpow hY.le hH
  have hsum : Y ^ H + 1 ≤ 2 * Y ^ H := by linarith
  calc
    f (Y ^ H) ≤ C * (Y ^ H + 1) ^ d := (hf _ (by linarith)).2
    _ ≤ C * (2 * Y ^ H) ^ d :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hsum _) hCpos.le
    _ = (C * 2 ^ d) * (Y ^ H) ^ d := by rw [mul_pow]; ring
    _ ≤ Y ^ ε * (Y ^ H) ^ d :=
      mul_le_mul_of_nonneg_right hCY (pow_nonneg (Real.rpow_nonneg hY0 _) _)
    _ = Y ^ (H * d + ε) := by
      rw [← Real.rpow_mul_natCast hY0, ← Real.rpow_add (by linarith : 0 < Y)]
      congr 1
      ring

end Erdos269Proof

end

/- Inlined local module WitnessBasisGrowth. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A single polynomial height bound for all bounded witness families in a fixed dimension. -/

namespace Erdos269Proof

theorem integerMatrixRepresentativeBound_polynomial (n m : ℕ) :
    PolynomialUpperBound (fun B => integerMatrixRepresentativeBound n m B 1) := by
  have hgram : PolynomialUpperBound (fun B => (n : ℝ) * B ^ 2) :=
    (polynomialUpperBound_const n (by positivity)).mul (polynomialUpperBound_id.pow 2)
  have hdet := (polynomialUpperBound_const (Nat.factorial m) (by positivity)).mul (hgram.pow m)
  have hrhs := (hgram.add (polynomialUpperBound_const 1 (by positivity))).add
    (((polynomialUpperBound_const n (by positivity)).mul polynomialUpperBound_id).mul hdet)
  have hsolution := (polynomialUpperBound_const (Nat.factorial m) (by positivity)).mul (hrhs.pow m)
  exact hdet.add
    (((polynomialUpperBound_const m (by positivity)).mul polynomialUpperBound_id).mul hsolution)

theorem integerImageBasisBound_polynomial (m n : ℕ) :
    PolynomialUpperBound (fun B => (integerImageBasisBound m n B : ℝ)) :=
  polynomialUpperBound_id.generated m n

theorem integerKernelBasisBound_polynomial (n m : ℕ) :
    PolynomialUpperBound (fun B => (integerKernelBasisBound n m B : ℝ)) := by
  have hinput := (polynomialUpperBound_const 1 (by positivity)).add
    (((polynomialUpperBound_const m (by positivity)).mul polynomialUpperBound_id).mul
      (integerMatrixRepresentativeBound_polynomial n m))
  exact hinput.generated n n

theorem integerImageMatrixBound_polynomial (m n r : ℕ) :
    PolynomialUpperBound (integerImageMatrixBound m n r) := by
  have hK := integerImageBasisBound_polynomial m n
  have hsum := ((polynomialUpperBound_const m (by positivity)).mul (hK.pow 2)).add
    (((polynomialUpperBound_const m (by positivity)).mul hK).mul polynomialUpperBound_id)
  exact (polynomialUpperBound_const (Nat.factorial r) (by positivity)).mul (hsum.pow r)

theorem integerSaturationEquationBound_polynomial (m r : ℕ) :
    PolynomialUpperBound (integerSaturationEquationBound m r) := by
  have hgram := (polynomialUpperBound_const m (by positivity)).mul
    (polynomialUpperBound_id.pow 2)
  have hdet := (polynomialUpperBound_const (Nat.factorial r) (by positivity)).mul (hgram.pow r)
  have hadjugate := (polynomialUpperBound_const (Nat.factorial r) (by positivity)).mul
    ((hgram.add hdet).pow r)
  exact hdet.add
    (((polynomialUpperBound_const r (by positivity)).mul polynomialUpperBound_id).mul
      (((polynomialUpperBound_const r (by positivity)).mul hadjugate).mul polynomialUpperBound_id))

theorem saturatedColumnBasisBound_polynomial (m n r q : ℕ) :
    PolynomialUpperBound (fun B => (saturatedColumnBasisBound m n r q B : ℝ)) :=
  (integerKernelBasisBound_polynomial m q).comp
    ((integerImageMatrixBound_polynomial m m q).comp
      ((integerSaturationEquationBound_polynomial m r).comp
        (integerImageBasisBound_polynomial m n)))

theorem witnessLatticeBasisBound_polynomial (m : ℕ) :
    PolynomialUpperBound (fun B => (witnessLatticeBasisBound m B : ℝ)) := by
  have h := polynomialUpperBound_finite_sup
    (fun t : Fin (m + 1) × Fin (m + 1) × Fin (m + 1) =>
      fun B => (saturatedColumnBasisBound m t.1 t.2.1 t.2.2 B : ℝ))
    (fun t => saturatedColumnBasisBound_polynomial m t.1 t.2.1 t.2.2)
  convert h using 1
  funext B
  exact Finset.apply_sup'_eq_sup'_comp Finset.univ_nonempty
    (fun z : ℤ => (z : ℝ)) (fun _ _ => Int.cast_max)

theorem eventually_uniform_witness_lattice_basis (m : ℕ) :
    ∃ d : ℕ, ∀ ε : ℝ, 0 < ε → ∀ᶠ Y : ℝ in Filter.atTop,
      ∀ H : ℝ, 0 ≤ H → ∀ witnesses : Set (Fin m → ℤ),
      (∀ z ∈ witnesses, ∀ i, |(z i : ℝ)| ≤ Y ^ H) →
      ∃ k ≤ m, ∃ basis : Module.Basis (Fin k) ℤ
        (witnessIntegerLattice (integerWitnessSpace witnesses)),
        Module.finrank ℝ (integerWitnessSpace witnesses) = k ∧
        ∀ i j, |(((basis i : integerWitnessSpace witnesses) :
          EuclideanSpace ℝ (Fin m)) j)| ≤ Y ^ (H * d + ε) := by
  obtain ⟨d, hheight⟩ := (witnessLatticeBasisBound_polynomial m).eventually_uniform_power
  refine ⟨d, ?_⟩
  intro ε hε
  filter_upwards [hheight ε hε, Filter.eventually_gt_atTop (0 : ℝ)] with Y hY hpositive
  intro H hH witnesses hbound
  obtain ⟨k, hk, basis, hdimension, hbasis⟩ := bounded_integer_witness_lattice_basis
    witnesses (Real.rpow_nonneg hpositive.le H) hbound
  exact ⟨k, hk, basis, hdimension, fun i j => (hbasis i j).trans (hY H hH)⟩

end Erdos269Proof

end

/- Inlined local module SpectralMeshKernel. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! Integral spanning vectors for the real kernel of short integer modes. -/

namespace Erdos269Proof

open Matrix

noncomputable def meshModeKernel {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin r)) :=
  (A.map (Int.castRingHom ℝ)).mulVecLin.ker.map
    (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm.toLinearMap

theorem mem_meshModeKernel {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    (x : EuclideanSpace ℝ (Fin r)) :
    x ∈ meshModeKernel A ↔ ∀ j, ∑ i, (A j i : ℝ) * x i = 0 := by
  have heq :
      x ∈ meshModeKernel A ↔ (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)) x ∈
        (A.map (Int.castRingHom ℝ)).mulVecLin.ker := by
    constructor
    · rintro ⟨z, hz, hzx⟩
      rw [← hzx]
      change (WithLp.linearEquiv 2 ℝ (Fin r → ℝ))
        ((WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm z) ∈ _
      rw [LinearEquiv.apply_symm_apply]
      exact hz
    · intro hx
      exact ⟨_, hx, LinearEquiv.symm_apply_apply _ _⟩
  rw [heq]
  change (A.map (Int.castRingHom ℝ)) *ᵥ (fun i => x i) = 0 ↔ _
  simp only [funext_iff, Pi.zero_apply, Matrix.mulVec, dotProduct, Matrix.map_apply]
  rfl

noncomputable def meshKernelHeight (m r q : ℕ) (B : ℝ) : ℝ :=
  integerKernelBasisBound r q (integerImageMatrixBound m r q B)

theorem meshKernelHeight_polynomial (m r q : ℕ) :
    PolynomialUpperBound (meshKernelHeight m r q) :=
  (integerKernelBasisBound_polynomial r q).comp (integerImageMatrixBound_polynomial m r q)

theorem mesh_mode_kernel_integer_columns {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℤ)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B) :
    ∃ q ≤ m, ∃ s : ℕ, ∃ C : Matrix (Fin r) (Fin s) ℤ,
      Function.Injective C.mulVec ∧ integerColumnSpace C = meshModeKernel A ∧
      s + q = r ∧ ∀ i j, |(C i j : ℝ)| ≤ meshKernelHeight m r q B := by
  obtain ⟨q, hq, s, basis, hrank, hdim, hbound⟩ :=
    arbitrary_integer_matrix_kernel_basis A hB hA
  let C := integerBasisMatrix basis
  have hC := integerBasisMatrix_injective basis
  have hsub : integerColumnSpace C ≤ meshModeKernel A := by
    rw [integerColumnSpace_eq_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    apply (mem_meshModeKernel _ _).mpr
    have hzero : A *ᵥ (C.col j) = 0 := (basis j).property
    have hrzero := (integer_matrix_kernel_cast A (C.col j)).mp hzero
    intro i
    exact congrFun hrzero i
  have hrealRank : Module.finrank ℝ (A.map (Int.castRingHom ℝ)).mulVecLin.range = q := by
    let b : Module.Basis (Fin q) ℤ A.mulVecLin.range :=
      Module.finBasisOfFinrankEq ℤ A.mulVecLin.range hrank
    rw [← integerImageBasis_real_range A b]
    rw [LinearMap.finrank_range_of_inj (integer_matrix_real_injective
      (integerBasisMatrix b) (integerBasisMatrix_injective b))]
    simp
  have hdimW : Module.finrank ℝ (meshModeKernel A) = s := by
    unfold meshModeKernel
    rw [LinearEquiv.finrank_map_eq]
    have h := (A.map (Int.castRingHom ℝ)).mulVecLin.finrank_range_add_finrank_ker
    rw [hrealRank, Module.finrank_pi, Fintype.card_fin] at h
    omega
  have hEq := Submodule.eq_of_le_of_finrank_le hsub
    (by rw [hdimW, integerColumnSpace_finrank C hC])
  refine ⟨q, hq, s, C, hC, hEq, hdim, ?_⟩
  intro i j
  change |(((basis j : Fin r → ℤ) i) : ℝ)| ≤
    (integerKernelBasisBound r q (integerImageMatrixBound m r q B) : ℝ)
  exact_mod_cast (hbound j i)

theorem integer_column_real_basis {r s : ℕ}
    (C : Matrix (Fin r) (Fin s) ℤ) (hC : Function.Injective C.mulVec) :
    ∃ b : Module.Basis (Fin s) ℝ (integerColumnSpace C),
      ∀ j, (b j : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (C.col j) := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin r → ℝ)).symm
  let M := (C.map (Int.castRingHom ℝ)).mulVecLin
  let f := e.toLinearMap.comp M
  have hfi : Function.Injective f :=
    e.injective.comp (integer_matrix_real_injective C hC)
  have hfr : f.range = integerColumnSpace C := LinearMap.range_comp _ _
  let b := ((Pi.basisFun ℝ (Fin s)).map (LinearEquiv.ofInjective f hfi)).map
      (LinearEquiv.ofEq _ _ hfr)
  refine ⟨b, ?_⟩
  intro j
  simp only [b, Module.Basis.map_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofInjective_apply,
    Pi.basisFun_apply]
  change e ((C.map (Int.castRingHom ℝ)) *ᵥ Pi.single j 1) =
    integerEuclideanCast r (C.col j)
  rw [Matrix.mulVec_single_one]
  rfl

end Erdos269Proof

end

/- Inlined local module SpectralMeshExtension. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Clearing denominators of an integral functional on a rational subspace. -/

namespace Erdos269Proof

open Matrix
open scoped RealInnerProductSpace

noncomputable def meshGramDetBound (r s : ℕ) (B : ℝ) : ℝ :=
  (Nat.factorial s : ℝ) * ((r : ℝ) * B ^ 2) ^ s

noncomputable def meshExtensionBound (r s : ℕ) (B : ℝ) : ℝ :=
  (s : ℝ) * B * ((s : ℝ) * ((Nat.factorial s : ℝ) *
    ((r : ℝ) * B ^ 2 + meshGramDetBound r s B) ^ s) * ((r : ℝ) * B))

theorem meshIntegerBasis_norm_le {r : ℕ} (x : EuclideanSpace ℝ (Fin r))
    {B : ℝ} (hB : 0 ≤ B) (hx : ∀ i, |x i| ≤ B) : ‖x‖ ≤ (r : ℝ) * B := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ _ : Fin r, B ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hx i) 2
    _ = (r : ℝ) * B ^ 2 := by simp
    _ ≤ ((r : ℝ) * B) ^ 2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      exact_mod_cast (show r ≤ r ^ 2 by simpa only [pow_two] using Nat.le_mul_self r)

theorem integer_functional_ambient_extension {r s : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (basis : Module.Basis (Fin s) ℝ W)
    (A : Matrix (Fin r) (Fin s) ℤ) (hinjective : Function.Injective A.mulVec)
    (hbasis : ∀ j, ((basis j : W) : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r (A.col j))
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, |(A i j : ℝ)| ≤ B)
    (f : W →L[ℝ] ℝ)
    (hf : ∀ x ∈ witnessIntegerLattice W, ∃ n : ℤ, (n : ℝ) = f x) :
    ∃ d : ℤ, ∃ m : Fin r → ℤ, d ≠ 0 ∧ |(d : ℝ)| ≤ meshGramDetBound r s B ∧
      (∀ i, |(m i : ℝ)| ≤ meshExtensionBound r s B * ‖f‖) ∧
      (∀ x : W, ∑ i, (m i : ℝ) * (x : EuclideanSpace ℝ (Fin r)) i = (d : ℝ) * f x) := by
  have hbasis_mem (j : Fin s) : basis j ∈ witnessIntegerLattice W := by
    change ((basis j : W) : EuclideanSpace ℝ (Fin r)) ∈ integerEuclideanLattice (Fin r)
    rw [hbasis]
    exact (mem_integerEuclideanLattice _).mpr ⟨A.col j, rfl⟩
  choose q hq using fun j => hf (basis j) (hbasis_mem j)
  let G := Aᵀ * A
  let d := G.det
  let F := G.adjugate *ᵥ q
  let m := A *ᵥ F
  let H : ℝ := (r : ℝ) * B ^ 2
  let D := meshGramDetBound r s B
  let C : ℝ := (Nat.factorial s : ℝ) * (H + D) ^ s
  have hd : d ≠ 0 := integer_injection_gram_det_ne_zero A hinjective
  have hG (i j : Fin s) : |(G i j : ℝ)| ≤ H := by
    simpa only [G, H, Matrix.transpose_transpose, Fintype.card_fin] using
      integer_gram_entry_bound Aᵀ (fun a b => hA b a) i j
  have hdet : |(d : ℝ)| ≤ D := by
    simpa only [d, D, meshGramDetBound, H, Fintype.card_fin] using integer_matrix_det_abs_upper G hG
  have hadj (i j : Fin s) : |(G.adjugate i j : ℝ)| ≤ C := by
    simpa only [C, D, meshGramDetBound, H, Fintype.card_fin] using
      integer_adjugate_entry_bound G hd (by dsimp [H]; positivity) hG i j
  have hqBound (j : Fin s) : |(q j : ℝ)| ≤ ((r : ℝ) * B) * ‖f‖ := by
    rw [hq j, ← Real.norm_eq_abs, mul_comm]
    refine (f.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg f))
    change ‖((basis j : W) : EuclideanSpace ℝ (Fin r))‖ ≤ _
    exact meshIntegerBasis_norm_le _ hB (by intro i; rw [hbasis]; exact hA i j)
  have hF (i : Fin s) : |(F i : ℝ)| ≤ (s : ℝ) * C * (((r : ℝ) * B) * ‖f‖) := by
    simpa only [F, Matrix.mulVec, dotProduct, Fintype.card_fin] using
      integer_log_coefficients_pullback_bound G.adjugate (fun _ : Unit => q)
        hadj (fun _ j => hqBound j) i ()
  have hm (i : Fin r) : |(m i : ℝ)| ≤ meshExtensionBound r s B * ‖f‖ := by
    calc
      _ ≤ (s : ℝ) * B * ((s : ℝ) * C * (((r : ℝ) * B) * ‖f‖)) := by
        simpa only [m, Matrix.mulVec, dotProduct, Fintype.card_fin] using
          integer_log_coefficients_pullback_bound A (fun _ : Unit => F)
            hA (fun _ j => hF j) i ()
      _ = _ := by unfold meshExtensionBound; dsimp [C, H, D]; ring
  have hsolve : Aᵀ *ᵥ m = d • q := by
    change Aᵀ *ᵥ (A *ᵥ (G.adjugate *ᵥ q)) = G.det • q
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
    change (G * G.adjugate) *ᵥ q = G.det • q
    rw [Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  let M : W →ₗ[ℝ] ℝ := ((innerₗ (EuclideanSpace ℝ (Fin r))) (integerEuclideanCast r m)).comp W.subtype
  let rhs : W →ₗ[ℝ] ℝ := (d : ℝ) • f.toLinearMap
  have heval (x : W) : M x = ∑ i, (m i : ℝ) * (x : EuclideanSpace ℝ (Fin r)) i := by
    change ⟪integerEuclideanCast r m, (x : EuclideanSpace ℝ (Fin r))⟫ = _
    rw [PiLp.inner_apply]
    simp only [Real.inner_apply, integerEuclideanCast_apply, PiLp.toLp_apply]
  have hM : M = rhs := by
    apply basis.ext
    intro j
    rw [heval]
    change (∑ i, (m i : ℝ) * ((basis j : W) : EuclideanSpace ℝ (Fin r)) i) = (d : ℝ) * f (basis j)
    rw [hbasis, ← hq j]
    have hj : (∑ i, A i j * m i) = d * q j := by
      simpa [Matrix.mulVec, dotProduct, zsmul_eq_mul] using congrFun hsolve j
    have hjR : (∑ i, (A i j : ℝ) * (m i : ℝ)) = (d : ℝ) * (q j : ℝ) := by
      exact_mod_cast hj
    simpa only [integerEuclideanCast_apply, PiLp.toLp_apply, Matrix.col_apply, mul_comm] using hjR
  refine ⟨d, m, hd, hdet, hm, ?_⟩
  intro x
  rw [← heval, hM]
  rfl

end Erdos269Proof

end

/- Inlined local module ShortestLatticeVector. -/
section





/-! Shortest lattice vectors outside a prescribed proper real subspace. -/

namespace Erdos269Proof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_shortest_lattice_outside (L : Submodule ℤ E) [DiscreteTopology L]
    [hfull : IsZLattice ℝ L] (U : Submodule ℝ E) (hU : U ≠ ⊤) :
    ∃ x : E, x ∈ L ∧ x ∉ U ∧ ∀ z : E, z ∈ L → z ∉ U → ‖x‖ ≤ ‖z‖ := by
  classical
  obtain ⟨x₀, hx₀L, hx₀U⟩ : ∃ x : E, x ∈ L ∧ x ∉ U := by
    by_contra h
    have hle : Submodule.span ℝ (L : Set E) ≤ U := Submodule.span_le.mpr (by
      intro x hx
      by_contra hxU
      exact h ⟨x, hx, hxU⟩)
    rw [hfull.span_top] at hle
    exact hU (top_le_iff.mp hle)
  let S : Set E := {x | x ∈ L ∧ x ∉ U ∧ ‖x‖ ≤ ‖x₀‖}
  have hfinite : (Metric.closedBall (0 : E) ‖x₀‖ ∩ (L : Set E)).Finite := by
    change (Metric.closedBall (0 : E) ‖x₀‖ ∩ L.toAddSubgroup).Finite
    let : DiscreteTopology L.toAddSubgroup := inferInstanceAs (DiscreteTopology L)
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
      Metric.isBounded_closedBall inferInstance
  have hS : S.Finite := hfinite.subset (by
    intro x hx
    exact ⟨mem_closedBall_zero_iff.mpr hx.2.2, hx.1⟩)
  obtain ⟨x, hx, hminimum⟩ := Set.exists_min_image S (fun z => ‖z‖) hS
    ⟨x₀, hx₀L, hx₀U, le_rfl⟩
  refine ⟨x, hx.1, hx.2.1, ?_⟩
  intro z hzL hzU
  by_cases hz : ‖z‖ ≤ ‖x₀‖
  · exact hminimum z ⟨hzL, hzU, hz⟩
  · exact hx.2.2.trans (le_of_lt (lt_of_not_ge hz))

noncomputable def shortestLatticeOutside (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (U : Submodule ℝ E) : E :=
  if h : U = ⊤ then 0 else (exists_shortest_lattice_outside L U h).choose

theorem shortestLatticeOutside_spec (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (U : Submodule ℝ E) (hU : U ≠ ⊤) :
    shortestLatticeOutside L U ∈ L ∧ shortestLatticeOutside L U ∉ U ∧
      ∀ z : E, z ∈ L → z ∉ U → ‖shortestLatticeOutside L U‖ ≤ ‖z‖ := by
  simpa only [shortestLatticeOutside, dite_eq_right hU] using
    (exists_shortest_lattice_outside L U hU).choose_spec

theorem shortestLatticeOutside_mem (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (U : Submodule ℝ E) : shortestLatticeOutside L U ∈ L := by
  by_cases hU : U = ⊤
  · simp [shortestLatticeOutside, hU]
  · exact (shortestLatticeOutside_spec L U hU).1

end Erdos269Proof

end

/- Inlined local module GreedyLatticeBasis. -/
section



/-! A real basis chosen successively from shortest available lattice vectors. -/

namespace Erdos269Proof

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def greedyLatticeVector (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (n : ℕ) : E :=
  shortestLatticeOutside L (Submodule.span ℝ
    (Set.range (fun i : Fin n => greedyLatticeVector L i)))
termination_by n
decreasing_by exact Fin.is_lt _

noncomputable def greedyLatticeSpan (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (n : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range (fun i : Fin n => greedyLatticeVector L i))

theorem greedyLatticeVector_eq (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (n : ℕ) :
    greedyLatticeVector L n = shortestLatticeOutside L (greedyLatticeSpan L n) := by
  rw [greedyLatticeVector]
  rfl

theorem greedyLatticeSpan_ne_top (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {n : ℕ} (hn : n < Module.finrank ℝ E) :
    greedyLatticeSpan L n ≠ ⊤ := by
  have hbound := finrank_range_le_card (R := ℝ) (fun i : Fin n => greedyLatticeVector L i)
  intro htop
  change Module.finrank ℝ (greedyLatticeSpan L n) ≤ Fintype.card (Fin n) at hbound
  rw [htop] at hbound
  simp only [finrank_top, Fintype.card_fin] at hbound
  omega

theorem greedyLatticeVector_mem (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (n : ℕ) : greedyLatticeVector L n ∈ L := by
  rw [greedyLatticeVector_eq]
  exact shortestLatticeOutside_mem L _

theorem greedyLatticeVector_not_mem (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {n : ℕ} (hn : n < Module.finrank ℝ E) :
    greedyLatticeVector L n ∉ greedyLatticeSpan L n := by
  rw [greedyLatticeVector_eq]
  exact (shortestLatticeOutside_spec L _ (greedyLatticeSpan_ne_top L hn)).2.1

theorem greedyLatticeVector_minimal (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {n : ℕ} (hn : n < Module.finrank ℝ E) (z : E)
    (hz : z ∈ L) (hzspan : z ∉ greedyLatticeSpan L n) :
    ‖greedyLatticeVector L n‖ ≤ ‖z‖ := by
  rw [greedyLatticeVector_eq]
  exact (shortestLatticeOutside_spec L _ (greedyLatticeSpan_ne_top L hn)).2.2 z hz hzspan

theorem greedyLatticeVector_norm_pos (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {n : ℕ} (hn : n < Module.finrank ℝ E) :
    0 < ‖greedyLatticeVector L n‖ := by
  apply norm_pos_iff.mpr
  intro hzero
  apply greedyLatticeVector_not_mem L hn
  rw [hzero]
  exact Submodule.zero_mem _

theorem short_lattice_vectors_mem_greedy_span (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {n : ℕ} (hn : n < Module.finrank ℝ E) (z : E)
    (hz : z ∈ L) (hshort : ‖z‖ < ‖greedyLatticeVector L n‖) :
    z ∈ greedyLatticeSpan L n := by
  by_contra houtside
  exact (not_lt_of_ge (greedyLatticeVector_minimal L hn z hz houtside)) hshort

theorem greedyLatticeSpan_mono (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {a b : ℕ} (hab : a ≤ b) :
    greedyLatticeSpan L a ≤ greedyLatticeSpan L b := by
  apply Submodule.span_le.mpr
  rintro x ⟨i, rfl⟩
  exact Submodule.subset_span ⟨⟨i, lt_of_lt_of_le i.isLt hab⟩, rfl⟩

theorem greedyLatticeVector_norm_mono (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {a b : ℕ} (hab : a ≤ b) (hb : b < Module.finrank ℝ E) :
    ‖greedyLatticeVector L a‖ ≤ ‖greedyLatticeVector L b‖ := by
  apply greedyLatticeVector_minimal L (lt_of_le_of_lt hab hb) _ (greedyLatticeVector_mem L b)
  intro hmem
  exact greedyLatticeVector_not_mem L hb (greedyLatticeSpan_mono L hab hmem)

theorem greedyLatticeVectors_independent (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (n : ℕ) (hn : n ≤ Module.finrank ℝ E) :
    LinearIndependent ℝ (fun i : Fin n => greedyLatticeVector L i) := by
  induction n with
  | zero => exact linearIndependent_empty_type
  | succ n ih =>
      apply linearIndependent_finSucc'.mpr
      constructor
      · change LinearIndependent ℝ (fun i : Fin n => greedyLatticeVector L i)
        exact ih (by omega)
      · change greedyLatticeVector L n ∉ greedyLatticeSpan L n
        exact greedyLatticeVector_not_mem L (by omega)

noncomputable def greedyLatticeBasis (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun i => greedyLatticeVector L i)
    (greedyLatticeVectors_independent L _ le_rfl) (by simp)

theorem greedyLatticeBasis_apply (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (i : Fin (Module.finrank ℝ E)) :
    greedyLatticeBasis L i = greedyLatticeVector L i := by
  simp only [greedyLatticeBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

theorem greedyLatticeBasis_mem (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (i : Fin (Module.finrank ℝ E)) : greedyLatticeBasis L i ∈ L := by
  rw [greedyLatticeBasis_apply]
  exact greedyLatticeVector_mem L i

theorem greedyLatticeBasis_norm_mono (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] : Monotone (fun i => ‖greedyLatticeBasis L i‖) := by
  intro i j hij
  simp only [greedyLatticeBasis_apply]
  exact greedyLatticeVector_norm_mono L hij j.isLt

end Erdos269Proof

end

/- Inlined local module QuotientSeparation. -/
section




/-! Lower bounds for nonzero quotient vectors obtained by reducing a lattice lift. -/

namespace Erdos269Proof

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem orthogonal_quotient_separation_of_reduction
    (L : Submodule ℤ E) (U : Submodule ℝ E) {R C : ℝ}
    (houtside : ∀ x : E, x ∈ L → x ∉ U → R ≤ ‖x‖)
    (z : E) (hz : z ∈ L) (hne : Uᗮ.starProjection z ≠ 0)
    (v : U) (hvL : (v : E) ∈ L)
    (herror : ‖U.orthogonalProjectionOnto z - v‖ ≤ C) :
    R - C ≤ ‖Uᗮ.starProjection z‖ := by
  let u : U := U.orthogonalProjectionOnto z
  let r : E := z - v
  have hrL : r ∈ L := L.sub_mem hz hvL
  have hvU : (v : E) ∈ U := v.property
  have hrprojection : Uᗮ.starProjection r = Uᗮ.starProjection z := by
    change Uᗮ.starProjection (z - v) = _
    rw [map_sub, U.starProjection_orthogonal_apply_eq_zero hvU, sub_zero]
  have hrU : r ∉ U := by
    intro hr
    apply hne
    rw [← hrprojection]
    exact U.starProjection_orthogonal_apply_eq_zero hr
  have hdecompose : r = ((u - v : U) : E) + Uᗮ.starProjection z := by
    change z - (v : E) = ((u : E) - (v : E)) + Uᗮ.starProjection z
    have hs : (u : E) + Uᗮ.starProjection z = z :=
      U.starProjection_add_starProjection_orthogonal z
    calc
      z - (v : E) = ((u : E) + Uᗮ.starProjection z) - v :=
        congrArg (fun x : E => x - v) hs.symm
      _ = _ := by abel
  have hnorm : ‖r‖ ≤ C + ‖Uᗮ.starProjection z‖ := by
    rw [hdecompose]
    exact (norm_add_le _ _).trans (add_le_add herror le_rfl)
  linarith [houtside r hrL hrU]

theorem orthogonal_quotient_separation {ι : Type*} [Fintype ι]
    (L : Submodule ℤ E) (U : Submodule ℝ E) (basis : Module.Basis ι ℝ U)
    (hbasis : ∀ i, ((basis i : U) : E) ∈ L) {R : ℝ}
    (houtside : ∀ x : E, x ∈ L → x ∉ U → R ≤ ‖x‖)
    (z : E) (hz : z ∈ L) (hne : Uᗮ.starProjection z ≠ 0) :
    R - ∑ i, ‖basis i‖ ≤ ‖Uᗮ.starProjection z‖ := by
  let u : U := U.orthogonalProjectionOnto z
  let v : U := ZSpan.floor basis u
  have hspan : Submodule.span ℤ (Set.range basis) ≤
      L.comap (U.subtype.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact hbasis i
  have hvL : (v : E) ∈ L := hspan (ZSpan.floor basis u).property
  exact orthogonal_quotient_separation_of_reduction L U houtside z hz hne v hvL
    (ZSpan.norm_fract_le basis u)

theorem centered_orthogonal_quotient_separation {ι : Type*} [Fintype ι]
    (L : Submodule ℤ E) (U : Submodule ℝ E) (basis : Module.Basis ι ℝ U)
    (hbasis : ∀ i, ((basis i : U) : E) ∈ L) {R : ℝ}
    (houtside : ∀ x : E, x ∈ L → x ∉ U → R ≤ ‖x‖)
    (z : E) (hz : z ∈ L) (hne : Uᗮ.starProjection z ≠ 0) :
    R - (1 / 2 : ℝ) * ∑ i, ‖basis i‖ ≤ ‖Uᗮ.starProjection z‖ := by
  let u : U := U.orthogonalProjectionOnto z
  let v : U := nearestLatticePoint basis u
  have hvL : (v : E) ∈ L := nearestLatticePoint_mem_of_basis_mem basis
    (L.comap (U.subtype.restrictScalars ℤ)) hbasis u
  exact orthogonal_quotient_separation_of_reduction L U houtside z hz hne v hvL
    (nearestLatticePoint_error_bound basis u)

theorem orthogonal_quotient_separation_of_basis_bound {ι : Type*} [Fintype ι]
    (L : Submodule ℤ E) (U : Submodule ℝ E) (basis : Module.Basis ι ℝ U)
    (hbasis : ∀ i, ((basis i : U) : E) ∈ L) {R S : ℝ}
    (hheight : ∀ i, ‖basis i‖ ≤ S)
    (houtside : ∀ x : E, x ∈ L → x ∉ U → R ≤ ‖x‖)
    (z : E) (hz : z ∈ L) (hne : Uᗮ.starProjection z ≠ 0) :
    R - Fintype.card ι * S ≤ ‖Uᗮ.starProjection z‖ := by
  have hsum : (∑ i, ‖basis i‖) ≤ Fintype.card ι * S := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hheight i)
  have h := orthogonal_quotient_separation L U basis hbasis houtside z hz hne
  linarith

end Erdos269Proof

end

/- Inlined local module GreedyQuotientSeparation. -/
section



/-! The first quotient minimum from an actual gap in the greedy lattice basis. -/

namespace Erdos269Proof

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def greedyLatticePrefixBasis (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (n : ℕ) (hn : n ≤ Module.finrank ℝ E) :
    Module.Basis (Fin n) ℝ (greedyLatticeSpan L n) :=
  Module.Basis.span (greedyLatticeVectors_independent L n hn)

theorem greedyLatticePrefixBasis_apply (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (n : ℕ) (hn : n ≤ Module.finrank ℝ E) (i : Fin n) :
    (greedyLatticePrefixBasis L n hn i : E) = greedyLatticeVector L i := by
  exact Module.Basis.coe_span_apply _ i

theorem greedy_quotient_separation (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {n : ℕ} (hn : n < Module.finrank ℝ E)
    (z : E) (hz : z ∈ L) (hne : (greedyLatticeSpan L n)ᗮ.starProjection z ≠ 0) :
    ‖greedyLatticeVector L n‖ - (∑ i : Fin n, ‖greedyLatticeVector L i‖) ≤
      ‖(greedyLatticeSpan L n)ᗮ.starProjection z‖ := by
  let b := greedyLatticePrefixBasis L n hn.le
  have hb : ∀ i, ((b i : greedyLatticeSpan L n) : E) ∈ L := by
    intro i
    rw [greedyLatticePrefixBasis_apply]
    exact greedyLatticeVector_mem L i
  have hnorm (i : Fin n) : ‖b i‖ = ‖greedyLatticeVector L i‖ := by
    change ‖((b i : greedyLatticeSpan L n) : E)‖ = _
    rw [greedyLatticePrefixBasis_apply]
  have h := orthogonal_quotient_separation L (greedyLatticeSpan L n) b hb
    (fun x hx hxU => greedyLatticeVector_minimal L hn x hx hxU) z hz hne
  simpa only [hnorm] using h

theorem greedy_quotient_separation_of_gap (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {n : ℕ} (hn : n < Module.finrank ℝ E)
    (hgap : (∑ i : Fin n, ‖greedyLatticeVector L i‖) ≤ ‖greedyLatticeVector L n‖ / 2)
    (z : E) (hz : z ∈ L) (hne : (greedyLatticeSpan L n)ᗮ.starProjection z ≠ 0) :
    ‖greedyLatticeVector L n‖ / 2 ≤ ‖(greedyLatticeSpan L n)ᗮ.starProjection z‖ := by
  have h := greedy_quotient_separation L hn z hz hne
  linarith

end Erdos269Proof

end

/- Inlined local module ShortestLineQuotient. -/
section


/-! A shortest lattice vector generates the complete lattice in its real line. -/

namespace Erdos269Proof

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
theorem shortest_line_lattice (L : Submodule ℤ E) (U : Submodule ℝ E)
    (basis : Module.Basis (Fin 1) ℝ U) (hbasis : ∀ i, ((basis i : U) : E) ∈ L)
    (hshortest : ∀ x : E, x ∈ L → x ≠ 0 → ‖basis 0‖ ≤ ‖x‖) :
    L.comap (U.subtype.restrictScalars ℤ) = Submodule.span ℤ (Set.range basis) := by
  let K := L.comap (U.subtype.restrictScalars ℤ)
  have hbK : ∀ i, basis i ∈ K := hbasis
  have hpositive : 0 < ‖basis 0‖ := norm_pos_iff.mpr (basis.ne_zero 0)
  apply le_antisymm
  · intro x hx
    let v : U := nearestLatticePoint basis x
    have hvK : v ∈ K := nearestLatticePoint_mem_of_basis_mem basis K hbK x
    have hrK : x - v ∈ K := K.sub_mem hx hvK
    have hbound : ‖x - v‖ ≤ (1 / 2 : ℝ) * ‖basis 0‖ := by
      simpa only [Fin.sum_univ_one] using nearestLatticePoint_error_bound basis x
    have hzero : x - v = 0 := by
      by_contra hne
      have hneE : ((x - v : U) : E) ≠ 0 := by
        intro hzero
        exact hne (Subtype.ext hzero)
      have hlower := hshortest (x - v : U) hrK hneE
      change ‖basis 0‖ ≤ ‖x - v‖ at hlower
      linarith
    have hxv : x = (nearestLatticePoint basis x : U) := sub_eq_zero.mp hzero
    rw [hxv]
    exact (nearestLatticePoint basis x).property
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    exact hbK i

theorem shortest_line_quotient_separation (L : Submodule ℤ E) (U : Submodule ℝ E)
    (basis : Module.Basis (Fin 1) ℝ U) (hbasis : ∀ i, ((basis i : U) : E) ∈ L)
    (hshortest : ∀ x : E, x ∈ L → x ≠ 0 → ‖basis 0‖ ≤ ‖x‖)
    (z : E) (hz : z ∈ L) (hne : Uᗮ.starProjection z ≠ 0) :
    ‖basis 0‖ / 2 ≤ ‖Uᗮ.starProjection z‖ := by
  have houtside : ∀ x : E, x ∈ L → x ∉ U → ‖basis 0‖ ≤ ‖x‖ := by
    intro x hx hxU
    apply hshortest x hx
    intro hx0
    exact hxU (hx0 ▸ U.zero_mem)
  have h := centered_orthogonal_quotient_separation L U basis hbasis houtside z hz hne
  simp only [Fin.sum_univ_one] at h
  linarith

theorem exists_shortest_line_quotient (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (hpositive : 0 < Module.finrank ℝ E) :
    ∃ U : Submodule ℝ E, ∃ basis : Module.Basis (Fin 1) ℝ U,
      (∀ i, ((basis i : U) : E) ∈ L) ∧
      (∀ x : E, x ∈ L → x ≠ 0 → ‖basis 0‖ ≤ ‖x‖) ∧
      L.comap (U.subtype.restrictScalars ℤ) = Submodule.span ℤ (Set.range basis) ∧
      ∀ z : E, z ∈ L → Uᗮ.starProjection z ≠ 0 → ‖basis 0‖ / 2 ≤ ‖Uᗮ.starProjection z‖ := by
  let U := greedyLatticeSpan L 1
  let basis := greedyLatticePrefixBasis L 1 hpositive
  have hbasis : ∀ i, ((basis i : U) : E) ∈ L := by
    intro i
    rw [greedyLatticePrefixBasis_apply]
    exact greedyLatticeVector_mem L i
  have hshortest : ∀ x : E, x ∈ L → x ≠ 0 → ‖basis 0‖ ≤ ‖x‖ := by
    intro x hx hx0
    have houtside : x ∉ greedyLatticeSpan L 0 := by
      simpa only [greedyLatticeSpan, Set.range_eq_empty, Submodule.span_empty,
        Submodule.mem_bot] using hx0
    change ‖((basis 0 : U) : E)‖ ≤ _
    rw [greedyLatticePrefixBasis_apply]
    exact greedyLatticeVector_minimal L hpositive x hx houtside
  exact ⟨U, basis, hbasis, hshortest, shortest_line_lattice L U basis hbasis hshortest,
    fun z hz hne => shortest_line_quotient_separation L U basis hbasis hshortest z hz hne⟩

end Erdos269Proof

end

/- Inlined local module LineCoordinates. -/
section



/-! The coordinate along a line and lattice lifts centered in that coordinate. -/

namespace Erdos269Proof

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def lineCoordinate (U : Submodule ℝ E) (basis : Module.Basis (Fin 1) ℝ U) :
    E →ₗ[ℝ] ℝ := (basis.coord 0).comp U.orthogonalProjectionOnto.toLinearMap

theorem lineCoordinate_apply (U : Submodule ℝ E) (basis : Module.Basis (Fin 1) ℝ U) (x : E) :
    lineCoordinate U basis x = basis.repr (U.orthogonalProjectionOnto x) 0 := rfl

theorem lineCoordinate_subtype (U : Submodule ℝ E) (basis : Module.Basis (Fin 1) ℝ U) (u : U) :
    lineCoordinate U basis (u : E) = basis.repr u 0 := by
  rw [lineCoordinate_apply, U.orthogonalProjectionOnto_mem_subspace_eq_self]

theorem lineCoordinate_norm_identity (U : Submodule ℝ E)
    (basis : Module.Basis (Fin 1) ℝ U) (x : E) :
    |lineCoordinate U basis x| * ‖basis 0‖ = ‖U.orthogonalProjectionOnto x‖ := by
  have hsum := basis.sum_repr (U.orthogonalProjectionOnto x)
  simp only [Fin.sum_univ_one] at hsum
  have hnorm := congrArg norm hsum
  simpa only [norm_smul, Real.norm_eq_abs, lineCoordinate_apply] using hnorm

theorem lineCoordinate_bound (U : Submodule ℝ E) (basis : Module.Basis (Fin 1) ℝ U) (x : E) :
    |lineCoordinate U basis x| ≤ ‖x‖ / ‖basis 0‖ := by
  apply (le_div_iff₀ (norm_pos_iff.mpr (basis.ne_zero 0))).mpr
  rw [lineCoordinate_norm_identity]
  exact U.norm_orthogonalProjectionOnto_apply_le x

theorem lineCoordinate_orthogonal (U : Submodule ℝ E)
    (basis : Module.Basis (Fin 1) ℝ U) (x : Uᗮ) : lineCoordinate U basis (x : E) = 0 := by
  rw [lineCoordinate_apply, U.orthogonalProjectionOnto_apply_of_mem_orthogonal x.property]
  simp

theorem exists_centered_line_lift (L : Submodule ℤ E) (U : Submodule ℝ E)
    (basis : Module.Basis (Fin 1) ℝ U) (hbasis : ∀ i, ((basis i : U) : E) ∈ L)
    (z : E) (hz : z ∈ L) :
    ∃ w : E, w ∈ L ∧ Uᗮ.orthogonalProjectionOnto w = Uᗮ.orthogonalProjectionOnto z ∧
      |lineCoordinate U basis w| ≤ 1 / 2 := by
  let u := U.orthogonalProjectionOnto z
  let v : U := nearestLatticePoint basis u
  have hvL : (v : E) ∈ L := nearestLatticePoint_mem_of_basis_mem basis
    (L.comap (U.subtype.restrictScalars ℤ)) hbasis u
  refine ⟨z - v, L.sub_mem hz hvL, ?_, ?_⟩
  · rw [map_sub, U.orthogonalProjectionOnto_orthogonal_apply_eq_zero v.property, sub_zero]
  · have hcoordinate : lineCoordinate U basis (z - v) =
        basis.repr u 0 - (round (basis.repr u 0) : ℝ) := by
      rw [map_sub, lineCoordinate_subtype]
      change basis.repr u 0 - basis.repr (nearestLatticePoint basis u : U) 0 = _
      rw [nearestLatticePoint_repr]
    rw [hcoordinate]
    exact abs_sub_round _

end Erdos269Proof

end

/- Inlined local module LiftedLineBasis. -/
section



/-! Lift a basis of an orthogonal quotient and adjoin a basis of its one-dimensional kernel. -/

namespace Erdos269Proof

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def liftedLineVectors {n : ℕ} {U : Submodule ℝ E}
    (lineBasis : Module.Basis (Fin 1) ℝ U) (lifts : Fin n → E) : Fin (n + 1) → E :=
  Fin.cons (lineBasis 0 : E) lifts

theorem liftedLineVectors_independent {n : ℕ} {U : Submodule ℝ E}
    (lineBasis : Module.Basis (Fin 1) ℝ U) (quotientBasis : Module.Basis (Fin n) ℝ Uᗮ)
    (lifts : Fin n → E)
    (hproject : ∀ j, Uᗮ.orthogonalProjectionOnto (lifts j) = quotientBasis j) :
    LinearIndependent ℝ (liftedLineVectors lineBasis lifts) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  have hzero : Uᗮ.orthogonalProjectionOnto (lineBasis 0 : E) = 0 :=
    U.orthogonalProjectionOnto_orthogonal_apply_eq_zero (lineBasis 0).property
  have hp := congrArg Uᗮ.orthogonalProjectionOnto hc
  simp only [map_sum, map_add, map_smul, map_zero, Fin.sum_univ_succ, liftedLineVectors,
    Fin.cons_zero, Fin.cons_succ, hzero, smul_zero, zero_add, hproject] at hp
  have htail : ∀ j : Fin n, c j.succ = 0 :=
    Fintype.linearIndependent_iff.mp quotientBasis.linearIndependent (fun j => c j.succ) hp
  have hhead : c 0 = 0 := by
    have hz : c 0 • (lineBasis 0 : E) = 0 := by
      simpa only [Fin.sum_univ_succ, liftedLineVectors, Fin.cons_zero, Fin.cons_succ,
        htail, zero_smul, Finset.sum_const_zero, add_zero] using hc
    have hv : (lineBasis 0 : E) ≠ 0 := by
      intro hzero
      exact lineBasis.ne_zero 0 (Subtype.ext hzero)
    exact (smul_eq_zero.mp hz).resolve_right hv
  exact Fin.cases hhead htail i

noncomputable def liftedLineBasis {n : ℕ} {U : Submodule ℝ E}
    (lineBasis : Module.Basis (Fin 1) ℝ U) (quotientBasis : Module.Basis (Fin n) ℝ Uᗮ)
    (lifts : Fin n → E)
    (hproject : ∀ j, Uᗮ.orthogonalProjectionOnto (lifts j) = quotientBasis j) :
    Module.Basis (Fin (n + 1)) ℝ E := by
  have hline : Module.finrank ℝ U = 1 := by
    simpa using Module.finrank_eq_card_basis lineBasis
  have hquotient : Module.finrank ℝ Uᗮ = n := by
    simpa using Module.finrank_eq_card_basis quotientBasis
  have hdimension := U.finrank_add_finrank_orthogonal
  rw [hline, hquotient] at hdimension
  exact basisOfLinearIndependentOfCardEqFinrank' (liftedLineVectors lineBasis lifts)
    (liftedLineVectors_independent lineBasis quotientBasis lifts hproject)
    (by simpa only [Fintype.card_fin, Nat.add_comm] using hdimension)

theorem liftedLineBasis_apply {n : ℕ} {U : Submodule ℝ E}
    (lineBasis : Module.Basis (Fin 1) ℝ U) (quotientBasis : Module.Basis (Fin n) ℝ Uᗮ)
    (lifts : Fin n → E)
    (hproject : ∀ j, Uᗮ.orthogonalProjectionOnto (lifts j) = quotientBasis j)
    (i : Fin (n + 1)) :
    liftedLineBasis lineBasis quotientBasis lifts hproject i = liftedLineVectors lineBasis lifts i := by
  simp only [liftedLineBasis, coe_basisOfLinearIndependentOfCardEqFinrank']

theorem liftedLineBasis_tail_coordinate {n : ℕ} {U : Submodule ℝ E}
    (lineBasis : Module.Basis (Fin 1) ℝ U) (quotientBasis : Module.Basis (Fin n) ℝ Uᗮ)
    (lifts : Fin n → E)
    (hproject : ∀ j, Uᗮ.orthogonalProjectionOnto (lifts j) = quotientBasis j)
    (x : E) (i : Fin n) :
    (liftedLineBasis lineBasis quotientBasis lifts hproject).repr x i.succ =
      quotientBasis.repr (Uᗮ.orthogonalProjectionOnto x) i := by
  classical
  let b := liftedLineBasis lineBasis quotientBasis lifts hproject
  have hzero : Uᗮ.orthogonalProjectionOnto (lineBasis 0 : E) = 0 :=
    U.orthogonalProjectionOnto_orthogonal_apply_eq_zero (lineBasis 0).property
  have hp := congrArg Uᗮ.orthogonalProjectionOnto (b.sum_repr x)
  simp only [map_sum, map_add, map_smul, Fin.sum_univ_succ, b, liftedLineBasis_apply,
    liftedLineVectors, Fin.cons_zero, Fin.cons_succ, hzero, smul_zero, zero_add, hproject] at hp
  have h := congrArg (fun y => quotientBasis.repr y i) hp
  simpa [Finsupp.single_apply, eq_comm] using h

theorem liftedLineBasis_head_coordinate {n : ℕ} {U : Submodule ℝ E}
    (lineBasis : Module.Basis (Fin 1) ℝ U) (quotientBasis : Module.Basis (Fin n) ℝ Uᗮ)
    (lifts : Fin n → E)
    (hproject : ∀ j, Uᗮ.orthogonalProjectionOnto (lifts j) = quotientBasis j) (x : E) :
    (liftedLineBasis lineBasis quotientBasis lifts hproject).repr x 0 =
      lineCoordinate U lineBasis x - ∑ j,
        quotientBasis.repr (Uᗮ.orthogonalProjectionOnto x) j * lineCoordinate U lineBasis (lifts j) := by
  classical
  let b := liftedLineBasis lineBasis quotientBasis lifts hproject
  have h := congrArg (lineCoordinate U lineBasis) (b.sum_repr x)
  simp only [map_sum, map_add, map_smul, Fin.sum_univ_succ, b, liftedLineBasis_apply,
    liftedLineVectors, Fin.cons_zero, Fin.cons_succ, lineCoordinate_subtype,
    Module.Basis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one,
    liftedLineBasis_tail_coordinate] at h
  linarith

end Erdos269Proof

end

/- Inlined local module UniformGuards. -/
section




/-! Finite simultaneous choices for the uniform chamber guard construction. -/

namespace Erdos269Proof

theorem finite_guard_avoidance {ι α : Type*} [DecidableEq α]
    (guards : Finset ι) (candidates : Finset α) (bad : ι → α → Prop)
    [∀ i, DecidablePred (bad i)]
    (hsize : guards.card < candidates.card)
    (hone : ∀ i ∈ guards, ∀ a ∈ candidates, ∀ b ∈ candidates,
      bad i a → bad i b → a = b) :
    ∃ a ∈ candidates, ∀ i ∈ guards, ¬ bad i a := by
  classical
  let excluded := guards.biUnion (fun i => candidates.filter (bad i))
  have hcard : excluded.card ≤ guards.card := by
    have hbound : excluded.card ≤ guards.card * 1 := by
      apply Finset.card_biUnion_le_card_mul guards _ 1
      intro i hi
      apply Finset.card_le_one.mpr
      intro a ha b hb
      exact hone i hi a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1
        (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    simpa using hbound
  have hnot : ¬ candidates ⊆ excluded := by
    intro h
    exact (Nat.not_lt_of_ge ((Finset.card_le_card h).trans hcard)) hsize
  obtain ⟨a, ha, hgood⟩ := Finset.not_subset.mp hnot
  refine ⟨a, ha, ?_⟩
  intro i hi hbad
  apply hgood
  exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨ha, hbad⟩⟩

theorem one_forbidden_geometric_level {ι : Type*} [LinearOrder ι]
    (level : ι → ℝ) {low high scale : ℝ} (hlow : 0 < low) (hscale : 0 < scale)
    (hstep : ∀ i j, i < j → high / low * level i ≤ level j)
    {i j : ι} (hi : low < scale * level i ∧ scale * level i < high)
    (hj : low < scale * level j ∧ scale * level j < high) : i = j := by
  have hhigh : 0 < high := lt_trans hlow (hi.1.trans hi.2)
  suffices horder : ∀ i j, low < scale * level i → scale * level j < high → ¬ i < j by
    exact le_antisymm (le_of_not_gt (horder j i hj.1 hi.2))
      (le_of_not_gt (horder i j hi.1 hj.2))
  intro i j hli hlj hij
  have hgap := mul_le_mul_of_nonneg_left (hstep i j hij) hscale.le
  have hmul : high < scale * (high / low * level i) := by
    calc
      high = (high / low) * low := by field_simp
      _ < (high / low) * (scale * level i) :=
        mul_lt_mul_of_pos_left hli (div_pos hhigh hlow)
      _ = scale * (high / low * level i) := by ring
  linarith

theorem simultaneous_geometric_choice {ι κ : Type*} [DecidableEq κ] [LinearOrder κ]
    (guards : Finset ι) (candidates : Finset κ) (level : κ → ℝ)
    (low high scale : ι → ℝ)
    (hlow : ∀ i ∈ guards, 0 < low i) (hscale : ∀ i ∈ guards, 0 < scale i)
    (hstep : ∀ i ∈ guards, ∀ a b, a < b → high i / low i * level a ≤ level b)
    (hsize : guards.card < candidates.card) :
    ∃ a ∈ candidates, ∀ i ∈ guards,
      scale i * level a ≤ low i ∨ high i ≤ scale i * level a := by
  classical
  obtain ⟨a, ha, hgood⟩ := finite_guard_avoidance guards candidates
    (fun i a => low i < scale i * level a ∧ scale i * level a < high i) hsize
    (fun i hi a _ b _ ha hb =>
      one_forbidden_geometric_level level (hlow i hi) (hscale i hi) (hstep i hi) ha hb)
  refine ⟨a, ha, ?_⟩
  intro i hi
  have hg := hgood i hi
  by_cases hlo : scale i * level a ≤ low i
  · exact Or.inl hlo
  · exact Or.inr (le_of_not_gt (fun h => hg ⟨lt_of_not_ge hlo, h⟩))

end Erdos269Proof

end

/- Inlined local module LatticeGapSelection. -/
section



/-! Select a gap in actual lattice-vector lengths and bound the projected first minimum. -/

namespace Erdos269Proof

open Submodule

theorem exists_empty_geometric_band {n : ℕ} (values : Fin n → ℝ)
    {A θ : ℝ} (hA : 0 < A) (hθ : 1 ≤ θ) :
    ∃ t : Fin (n + 1), ∀ i,
      values i ≤ A * θ ^ (t : ℕ) ∨ A * θ ^ ((t : ℕ) + 1) ≤ values i := by
  classical
  have hordered (a b : Fin (n + 1)) (hab : a < b) :
      A * θ ^ ((a : ℕ) + 1) ≤ A * θ ^ (b : ℕ) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hθ (by exact hab)) hA.le
  obtain ⟨t, _, havoid⟩ := finite_guard_avoidance
    (Finset.univ : Finset (Fin n)) (Finset.univ : Finset (Fin (n + 1)))
    (fun i t => A * θ ^ (t : ℕ) < values i ∧ values i < A * θ ^ ((t : ℕ) + 1))
    (by simp) (by
      intro i _ a _ b _ ha hb
      rcases lt_trichotomy a b with hab | hab | hab
      · have h := hordered a b hab
        linarith [ha.2, hb.1]
      · exact hab
      · have h := hordered b a hab
        linarith [hb.2, ha.1])
  refine ⟨t, ?_⟩
  intro i
  by_cases hi : values i ≤ A * θ ^ (t : ℕ)
  · exact Or.inl hi
  · exact Or.inr (le_of_not_gt (fun h => havoid i (Finset.mem_univ i) ⟨lt_of_not_ge hi, h⟩))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem exists_greedy_lattice_cut (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {a b : ℝ}
    (hband : ∀ i : Fin (Module.finrank ℝ E),
      ‖greedyLatticeVector L i‖ ≤ a ∨ b ≤ ‖greedyLatticeVector L i‖)
    (hlarge : ∃ i : Fin (Module.finrank ℝ E), b ≤ ‖greedyLatticeVector L i‖) :
    ∃ n < Module.finrank ℝ E,
      b ≤ ‖greedyLatticeVector L n‖ ∧ ∀ i : Fin n, ‖greedyLatticeVector L i‖ ≤ a := by
  classical
  let S : Finset (Fin (Module.finrank ℝ E)) :=
    Finset.univ.filter (fun i => b ≤ ‖greedyLatticeVector L i‖)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hlarge
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  let j := S.min' hS
  have hj : j ∈ S := Finset.min'_mem S hS
  refine ⟨j, j.isLt, (Finset.mem_filter.mp hj).2, ?_⟩
  intro i
  let i' : Fin (Module.finrank ℝ E) := ⟨i, lt_trans i.isLt j.isLt⟩
  rcases hband i' with hi | hi
  · exact hi
  · have himem : i' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i', hi⟩
    have hji : j ≤ i' := Finset.min'_le S i' himem
    have hij : i' < j := i.isLt
    exact (not_le_of_gt hij hji).elim

theorem exists_separated_lattice_quotient (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] {A θ : ℝ} (hA : 0 < A) (hθ : 1 ≤ θ)
    (hgap : 2 * (Module.finrank ℝ E : ℝ) ≤ θ)
    (hlarge : ∃ i : Fin (Module.finrank ℝ E),
      A * θ ^ (Module.finrank ℝ E + 1) ≤ ‖greedyLatticeVector L i‖) :
    ∃ n < Module.finrank ℝ E, ∀ z : E, z ∈ L →
      (greedyLatticeSpan L n)ᗮ.starProjection z ≠ 0 →
      A / 2 ≤ ‖(greedyLatticeSpan L n)ᗮ.starProjection z‖ := by
  obtain ⟨t, ht⟩ := exists_empty_geometric_band
    (fun i : Fin (Module.finrank ℝ E) => ‖greedyLatticeVector L i‖) hA hθ
  have hupper : A * θ ^ ((t : ℕ) + 1) ≤ A * θ ^ (Module.finrank ℝ E + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hθ (by omega)) hA.le
  have hlarge' : ∃ i : Fin (Module.finrank ℝ E),
      A * θ ^ ((t : ℕ) + 1) ≤ ‖greedyLatticeVector L i‖ := by
    obtain ⟨i, hi⟩ := hlarge
    exact ⟨i, hupper.trans hi⟩
  obtain ⟨n, hn, hnlarge, hnsmall⟩ := exists_greedy_lattice_cut L ht hlarge'
  have hlower : 0 ≤ A * θ ^ (t : ℕ) := by positivity
  have hsum : (∑ i : Fin n, ‖greedyLatticeVector L i‖) ≤
      (Module.finrank ℝ E : ℝ) * (A * θ ^ (t : ℕ)) := by
    calc
      _ ≤ (n : ℝ) * (A * θ ^ (t : ℕ)) := by
        simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hnsmall i)
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) hlower
  have hgap' : (Module.finrank ℝ E : ℝ) * (A * θ ^ (t : ℕ)) ≤
      (A * θ ^ ((t : ℕ) + 1)) / 2 := by
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right hgap hlower]
  have hsumGap : (∑ i : Fin n, ‖greedyLatticeVector L i‖) ≤
      ‖greedyLatticeVector L n‖ / 2 := by
    linarith
  have hAupper : A ≤ ‖greedyLatticeVector L n‖ :=
    (le_mul_of_one_le_right hA.le (one_le_pow₀ hθ)).trans hnlarge
  refine ⟨n, hn, ?_⟩
  intro z hz hne
  have h := greedy_quotient_separation_of_gap L hn hsumGap z hz hne
  linarith

end Erdos269Proof

end

/- Inlined local module UniformLatticeGap. -/
section



/-! A common observation threshold for the large-first-minimum quotient choiceCase. -/

namespace Erdos269Proof

open Submodule Filter

theorem eventually_uniform_separated_lattice_quotient
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in atTop, ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
      (∃ i : Fin (Module.finrank ℝ E), Y ^ η < ‖greedyLatticeVector L i‖) →
      ∃ n < Module.finrank ℝ E, ∀ z : E, z ∈ L →
        (greedyLatticeSpan L n)ᗮ.starProjection z ≠ 0 →
        Y ^ (η / 2) / 2 ≤ ‖(greedyLatticeSpan L n)ᗮ.starProjection z‖ := by
  let c : ℝ := η / (2 * (Module.finrank ℝ E + 1))
  have hc : 0 < c := by dsimp [c]; positivity
  have hsize : ∀ᶠ Y : ℝ in atTop,
      max 1 (2 * (Module.finrank ℝ E : ℝ)) ≤ Y ^ c :=
    (tendsto_rpow_atTop hc).eventually (eventually_ge_atTop _)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hsize] with Y hY hsizeY
  intro L _ _ hlarge
  have hY0 : 0 < Y := by linarith
  have hθ : 1 ≤ Y ^ c := (le_max_left _ _).trans hsizeY
  have hgap : 2 * (Module.finrank ℝ E : ℝ) ≤ Y ^ c := (le_max_right _ _).trans hsizeY
  have hidentity : Y ^ (η / 2) * (Y ^ c) ^ (Module.finrank ℝ E + 1) = Y ^ η := by
    rw [← Real.rpow_mul_natCast hY0.le, ← Real.rpow_add hY0]
    congr 1
    dsimp [c]
    push_cast
    field_simp; ring
  have hlarge' : ∃ i : Fin (Module.finrank ℝ E),
      Y ^ (η / 2) * (Y ^ c) ^ (Module.finrank ℝ E + 1) ≤ ‖greedyLatticeVector L i‖ := by
    obtain ⟨i, hi⟩ := hlarge
    exact ⟨i, hidentity ▸ hi.le⟩
  exact exists_separated_lattice_quotient L (Real.rpow_pos_of_pos hY0 _) hθ hgap hlarge'

end Erdos269Proof

end

/- Inlined local module SeparatedQuotientLattice. -/
section



/-! Discreteness and full span of an orthogonal quotient with a positive norm gap. -/

namespace Erdos269Proof

open Submodule

theorem discreteTopology_of_positive_norm_gap {G : Type*} [NormedAddCommGroup G]
    {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ x : G, x ≠ 0 → δ ≤ ‖x‖) : DiscreteTopology G := by
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  have hball : Metric.ball (0 : G) δ = {0} := by
    ext x
    simp only [mem_ball_zero_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      by_contra hx0
      exact (not_lt_of_ge (hgap x hx0)) hx
    · rintro rfl
      simpa only [norm_zero] using hδ
  rw [← hball]
  exact Metric.isOpen_ball

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

noncomputable def orthogonalQuotientLattice (L : Submodule ℤ E) (U : Submodule ℝ E) :
    Submodule ℤ Uᗮ := L.map (Uᗮ.orthogonalProjectionOnto.toLinearMap.restrictScalars ℤ)

theorem orthogonalQuotientLattice_discrete (L : Submodule ℤ E) (U : Submodule ℝ E)
    {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ z : E, z ∈ L → Uᗮ.starProjection z ≠ 0 → δ ≤ ‖Uᗮ.starProjection z‖) :
    DiscreteTopology (orthogonalQuotientLattice L U) := by
  apply discreteTopology_of_positive_norm_gap hδ
  intro w hw
  obtain ⟨z, hz, heq⟩ := w.property
  have hne : Uᗮ.starProjection z ≠ 0 := by
    intro hzero
    apply hw
    apply Subtype.ext
    rw [← heq]
    apply Subtype.ext
    exact hzero
  have h := hgap z hz hne
  change δ ≤ ‖(w : Uᗮ)‖
  rw [← heq]
  exact h

theorem orthogonalQuotientLattice_full (L : Submodule ℤ E) [DiscreteTopology L]
    [IsZLattice ℝ L] (U : Submodule ℝ E)
    [DiscreteTopology (orthogonalQuotientLattice L U)] :
    IsZLattice ℝ (orthogonalQuotientLattice L U) := by
  constructor
  apply projected_lattice_spans L Uᗮ.orthogonalProjectionOnto.toLinearMap
  intro w
  exact ⟨w, Uᗮ.orthogonalProjectionOnto_mem_subspace_eq_self w⟩

theorem eventually_uniform_lattice_dichotomy {η : ℝ} (hη : 0 < η) :
    ∀ᶠ Y : ℝ in Filter.atTop,
      ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
      (∀ i : Fin (Module.finrank ℝ E), ‖greedyLatticeBasis L i‖ ≤ Y ^ η) ∨
      ∃ n < Module.finrank ℝ E, ∀ z : E, z ∈ L →
        (greedyLatticeSpan L n)ᗮ.starProjection z ≠ 0 →
        Y ^ (η / 2) / 2 ≤ ‖(greedyLatticeSpan L n)ᗮ.starProjection z‖ := by
  classical
  filter_upwards [eventually_uniform_separated_lattice_quotient E hη] with Y hY
  intro L _ _
  by_cases hshort : ∀ i : Fin (Module.finrank ℝ E), ‖greedyLatticeBasis L i‖ ≤ Y ^ η
  · exact Or.inl hshort
  · right
    apply hY L
    obtain ⟨i, hi⟩ := not_forall.mp hshort
    refine ⟨i, ?_⟩
    simpa only [greedyLatticeBasis_apply] using lt_of_not_ge hi

end Erdos269Proof

end

/- Inlined local module LiftedLatticeSpan. -/
section



/-! The lifted line-and-quotient basis generates the entire original integer lattice. -/

namespace Erdos269Proof

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem liftedLineBasis_integer_span {n : ℕ} (L : Submodule ℤ E) (U : Submodule ℝ E)
    (lineBasis : Module.Basis (Fin 1) ℝ U) (quotientBasis : Module.Basis (Fin n) ℝ Uᗮ)
    (lifts : Fin n → E)
    (hproject : ∀ j, Uᗮ.orthogonalProjectionOnto (lifts j) = quotientBasis j)
    (hline : ∀ i, ((lineBasis i : U) : E) ∈ L) (hlifts : ∀ j, lifts j ∈ L)
    (hkernel : L.comap (U.subtype.restrictScalars ℤ) = Submodule.span ℤ (Set.range lineBasis))
    (hquotient : Submodule.span ℤ (Set.range quotientBasis) = orthogonalQuotientLattice L U) :
    Submodule.span ℤ (Set.range (liftedLineBasis lineBasis quotientBasis lifts hproject)) = L := by
  classical
  let b := liftedLineBasis lineBasis quotientBasis lifts hproject
  let S := Submodule.span ℤ (Set.range b)
  have hhead : (lineBasis 0 : E) ∈ S := by
    have h : b 0 ∈ S := Submodule.subset_span (Set.mem_range_self 0)
    simpa only [b, liftedLineBasis_apply, liftedLineVectors, Fin.cons_zero] using h
  have htail (j : Fin n) : lifts j ∈ S := by
    have h : b j.succ ∈ S := Submodule.subset_span (Set.mem_range_self j.succ)
    simpa only [b, liftedLineBasis_apply, liftedLineVectors, Fin.cons_succ] using h
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i, rfl⟩
    rw [liftedLineBasis_apply]
    exact Fin.cases (hline 0) hlifts i
  · intro x hx
    let q := Uᗮ.orthogonalProjectionOnto
    have hqx : q x ∈ Submodule.span ℤ (Set.range quotientBasis) := by
      rw [hquotient]
      exact ⟨x, hx, rfl⟩
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hqx
    let z := x - ∑ j, c j • lifts j
    have hzL : z ∈ L := L.sub_mem hx (L.sum_mem (fun j _ => L.smul_mem (c j) (hlifts j)))
    have hzq : q z = 0 := by
      dsimp [z]
      rw [map_sub, map_sum]
      simp only [map_zsmul, q, hproject]
      exact sub_eq_zero.mpr hc.symm
    have hzU : z ∈ U := by
      have hzero : Uᗮ.starProjection z = 0 := by
        change ((q z : Uᗮ) : E) = 0
        rw [hzq]
        rfl
      have hdecompose := U.starProjection_add_starProjection_orthogonal z
      rw [hzero, add_zero] at hdecompose
      rw [← hdecompose]
      exact (U.orthogonalProjectionOnto z).property
    have hzin : (⟨z, hzU⟩ : U) ∈ Submodule.span ℤ (Set.range lineBasis) := by
      rw [← hkernel]
      exact hzL
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hzin
    have hz : z = a 0 • (lineBasis 0 : E) := by
      have h := congrArg (fun u : U => (u : E)) ha
      simpa only [Fin.sum_univ_one, Submodule.coe_smul_of_tower] using h.symm
    have hzS : z ∈ S := by
      rw [hz]
      exact S.smul_mem (a 0) hhead
    have hsumS : (∑ j, c j • lifts j) ∈ S := S.sum_mem (fun j _ => S.smul_mem (c j) (htail j))
    have h := S.add_mem hzS hsumS
    simpa only [z, sub_add_cancel] using h

end Erdos269Proof

end

/- Inlined local module LiftedCoordinateBounds. -/
section


/-! Coordinate bounds for a basis lifted through a shortest one-dimensional kernel. -/

namespace Erdos269Proof

open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem liftedLineBasis_coordinate_bound {n : ℕ} {U : Submodule ℝ E}
    (lineBasis : Module.Basis (Fin 1) ℝ U) (quotientBasis : Module.Basis (Fin n) ℝ Uᗮ)
    (lifts : Fin n → E)
    (hproject : ∀ j, Uᗮ.orthogonalProjectionOnto (lifts j) = quotientBasis j)
    {C : ℝ} (hC : 0 ≤ C)
    (hquotient : ∀ y : Uᗮ, ∀ j,
      |quotientBasis.repr y j| ≤ (2 * C / ‖lineBasis 0‖) * ‖y‖)
    (hcenter : ∀ j, |lineCoordinate U lineBasis (lifts j)| ≤ 1 / 2)
    (x : E) (i : Fin (n + 1)) :
    |(liftedLineBasis lineBasis quotientBasis lifts hproject).repr x i| ≤
      ((1 + ((n : ℝ) + 2) * C) / ‖lineBasis 0‖) * ‖x‖ := by
  classical
  let R := ‖lineBasis 0‖
  let M := (2 * C / R) * ‖x‖
  have hR : 0 < R := norm_pos_iff.mpr (lineBasis.ne_zero 0)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have htail (j : Fin n) : |quotientBasis.repr (Uᗮ.orthogonalProjectionOnto x) j| ≤ M := by
    exact (hquotient _ j).trans (mul_le_mul_of_nonneg_left
      (Uᗮ.norm_orthogonalProjectionOnto_apply_le x) (by positivity))
  have hsum : |∑ j, quotientBasis.repr (Uᗮ.orthogonalProjectionOnto x) j *
      lineCoordinate U lineBasis (lifts j)| ≤ (n : ℝ) * (M * (1 / 2)) := by
    calc
      _ ≤ ∑ j, |quotientBasis.repr (Uᗮ.orthogonalProjectionOnto x) j *
          lineCoordinate U lineBasis (lifts j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : Fin n, M * (1 / 2) := Finset.sum_le_sum (fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (htail j) (hcenter j) (abs_nonneg _) hM)
      _ = _ := by simp
  have hidentity : ‖x‖ / R + (n : ℝ) * (M * (1 / 2)) + M =
      ((1 + ((n : ℝ) + 2) * C) / R) * ‖x‖ := by dsimp [M]; ring
  refine Fin.cases ?_ ?_ i
  · rw [liftedLineBasis_head_coordinate]
    calc
      _ ≤ |lineCoordinate U lineBasis x| +
          |∑ j, quotientBasis.repr (Uᗮ.orthogonalProjectionOnto x) j *
            lineCoordinate U lineBasis (lifts j)| := abs_sub _ _
      _ ≤ ‖x‖ / R + (n : ℝ) * (M * (1 / 2)) :=
        (add_le_add) (lineCoordinate_bound U lineBasis x) hsum
      _ ≤ ‖x‖ / R + (n : ℝ) * (M * (1 / 2)) + M := le_add_of_nonneg_right hM
      _ = _ := hidentity
  · intro j
    rw [liftedLineBasis_tail_coordinate]
    calc
      _ ≤ M := htail j
      _ ≤ ‖x‖ / R + (n : ℝ) * (M * (1 / 2)) + M :=
        le_add_of_nonneg_left (by positivity)
      _ = _ := hidentity

end Erdos269Proof

end

/- Inlined local module BoundedLatticeCoordinates. -/
section




/-! Uniformly bounded integer coordinates from a lower bound on nonzero lattice lengths. -/

namespace Erdos269Proof

open Submodule

def latticeCoordinateConstant : ℕ → ℝ
  | 0 => 1
  | n + 1 => 1 + ((n : ℝ) + 2) * latticeCoordinateConstant n

theorem latticeCoordinateConstant_pos (n : ℕ) : 0 < latticeCoordinateConstant n := by
  induction n with
  | zero => norm_num [latticeCoordinateConstant]
  | succ n ih => simp only [latticeCoordinateConstant]; positivity

theorem bounded_lattice_coordinates_in_dimension (n : ℕ) :
    ∀ (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = n →
      ∀ (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L],
      ∀ R : ℝ, 0 < R → (∀ x : E, x ∈ L → x ≠ 0 → R ≤ ‖x‖) →
      ∃ basis : Module.Basis (Fin n) ℝ E,
        Submodule.span ℤ (Set.range basis) = L ∧
        ∀ x : E, ∀ i, |basis.repr x i| ≤ (latticeCoordinateConstant n / R) * ‖x‖ := by
  induction n with
  | zero =>
      intro E _ _ _ hdimension L _ _ R hR hgap
      let : Subsingleton E := Module.finrank_zero_iff.mp hdimension
      let basis : Module.Basis (Fin 0) ℝ E := basisOfLinearIndependentOfCardEqFinrank'
        (fun i => Fin.elim0 i) linearIndependent_empty_type (by simpa using hdimension.symm)
      refine ⟨basis, Subsingleton.elim _ _, ?_⟩
      intro x i
      exact Fin.elim0 i
  | succ n ih =>
      intro E _ _ _ hdimension L _ _ R hR hgap
      obtain ⟨U, lineBasis, hline, hshortest, hkernel, hseparation⟩ :=
        exists_shortest_line_quotient L (by omega)
      let r := ‖lineBasis 0‖
      have hr : 0 < r := norm_pos_iff.mpr (lineBasis.ne_zero 0)
      have hrR : R ≤ r := hgap (lineBasis 0 : E) (hline 0) (by
        intro hzero
        exact lineBasis.ne_zero 0 (Subtype.ext hzero))
      let Q := orthogonalQuotientLattice L U
      let : DiscreteTopology Q := orthogonalQuotientLattice_discrete L U (half_pos hr)
        (fun z hz hnz => hseparation z hz hnz)
      let : IsZLattice ℝ Q := orthogonalQuotientLattice_full L U
      have hU : Module.finrank ℝ U = 1 := by
        simpa using Module.finrank_eq_card_basis lineBasis
      have hQdim : Module.finrank ℝ Uᗮ = n := by
        have h := U.finrank_add_finrank_orthogonal
        rw [hU, hdimension] at h
        omega
      have hQgap : ∀ x : Uᗮ, x ∈ Q → x ≠ 0 → r / 2 ≤ ‖x‖ := by
        intro x hx hx0
        obtain ⟨z, hz, heq⟩ := hx
        change Uᗮ.orthogonalProjectionOnto z = x at heq
        have hnz : Uᗮ.starProjection z ≠ 0 := by
          intro hzero
          apply hx0
          rw [← heq]
          exact Subtype.ext hzero
        have h := hseparation z hz hnz
        change r / 2 ≤ ‖Uᗮ.orthogonalProjectionOnto z‖ at h
        rw [heq] at h
        exact h
      obtain ⟨quotientBasis, hquotientSpan, hquotientBound⟩ :=
        ih Uᗮ hQdim Q (r / 2) (half_pos hr) hQgap
      have hlift (j : Fin n) : ∃ z : E, z ∈ L ∧
          Uᗮ.orthogonalProjectionOnto z = quotientBasis j ∧
          |lineCoordinate U lineBasis z| ≤ 1 / 2 := by
        have hj : quotientBasis j ∈ Q := by
          rw [← hquotientSpan]
          exact Submodule.subset_span (Set.mem_range_self j)
        obtain ⟨z, hz, heq⟩ := hj
        obtain ⟨w, hw, hproj, hcenter⟩ := exists_centered_line_lift L U lineBasis hline z hz
        exact ⟨w, hw, hproj.trans heq, hcenter⟩
      choose lifts hlifts hproject hcenter using hlift
      let basis := liftedLineBasis lineBasis quotientBasis lifts hproject
      have hspan : Submodule.span ℤ (Set.range basis) = L :=
        liftedLineBasis_integer_span L U lineBasis quotientBasis lifts hproject
          hline hlifts hkernel hquotientSpan
      have hquotientBound' : ∀ y : Uᗮ, ∀ j,
          |quotientBasis.repr y j| ≤ (2 * latticeCoordinateConstant n / ‖lineBasis 0‖) * ‖y‖ := by
        intro y j
        have h := hquotientBound y j
        have hscale : latticeCoordinateConstant n / (r / 2) =
            2 * latticeCoordinateConstant n / r := by ring
        simpa only [hscale] using h
      refine ⟨basis, hspan, ?_⟩
      intro x i
      have hb := liftedLineBasis_coordinate_bound lineBasis quotientBasis lifts hproject
        (latticeCoordinateConstant_pos n).le hquotientBound' hcenter x i
      change |basis.repr x i| ≤ _ at hb
      change |basis.repr x i| ≤ (latticeCoordinateConstant (n + 1) / R) * ‖x‖
      calc
        _ ≤ (latticeCoordinateConstant (n + 1) / r) * ‖x‖ := hb
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left (latticeCoordinateConstant_pos (n + 1)).le hR hrR)
          (norm_nonneg x)

theorem bounded_lattice_coordinates (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {R : ℝ} (hR : 0 < R) (hgap : ∀ x : E, x ∈ L → x ≠ 0 → R ≤ ‖x‖) :
    ∃ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Submodule.span ℤ (Set.range basis) = L ∧
      ∀ x : E, ∀ i, |basis.repr x i| ≤
        (latticeCoordinateConstant (Module.finrank ℝ E) / R) * ‖x‖ :=
  bounded_lattice_coordinates_in_dimension _ E rfl L R hR hgap

end Erdos269Proof

end

/- Inlined local module DualMesh. -/
section



/-! Euclidean lattice duality and a quantitative short primal basis. -/

namespace Erdos269Proof

open scoped RealInnerProductSpace
open Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The real vectors whose inner products with the lattice are integers. -/
def euclideanDualLattice (L : Submodule ℤ E) : Submodule ℤ E := {
  carrier := {x | ∀ y ∈ L, ∃ m : ℤ, (m : ℝ) = ⟪x, y⟫}
  zero_mem' y _ := ⟨0, by simp⟩, add_mem' := by

    intro x z hx hz y hy
    obtain ⟨m, hm⟩ := hx y hy
    obtain ⟨n, hn⟩ := hz y hy
    exact ⟨m + n, by rw [Int.cast_add, hm, hn, inner_add_left]⟩
  smul_mem' := by
    intro a x hx y hy
    obtain ⟨m, hm⟩ := hx y hy
    refine ⟨a * m, ?_⟩
    change (a * m : ℤ) = (innerₗ E) (a • x) y
    rw [Int.cast_mul, hm, map_zsmul]
    change (a : ℝ) * ⟪x, y⟫ = a • ⟪x, y⟫
    rw [zsmul_eq_mul] }

theorem mem_euclideanDualLattice (L : Submodule ℤ E) (x : E) :
    x ∈ euclideanDualLattice L ↔ ∀ y ∈ L, ∃ m : ℤ, (m : ℝ) = ⟪x, y⟫ := Iff.rfl

theorem innerBilin_nondegenerate : (innerₗ E).Nondegenerate := by
  constructor
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)
  · intro x hx
    exact inner_self_eq_zero.mp (hx x)

/-- The basis dual with respect to the real inner product. -/
noncomputable def innerDualBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) : Module.Basis ι ℝ E :=
  LinearMap.BilinForm.dualBasis (innerₗ E) innerBilin_nondegenerate b

theorem innerDualBasis_repr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x : E) (i : ι) :
    (innerDualBasis b).repr x i = ⟪x, b i⟫ :=
  LinearMap.BilinForm.dualBasis_repr_apply innerBilin_nondegenerate b x i

theorem innerDualBasis_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) (x : E) (i : ι) :
    ⟪innerDualBasis b i, x⟫ = b.repr x i := by
  have h := innerDualBasis_repr (innerDualBasis b) x i
  have hdual : innerDualBasis (innerDualBasis b) = b :=
    LinearMap.BilinForm.dualBasis_dualBasis innerBilin_nondegenerate
      ⟨fun x y => real_inner_comm y x⟩ b
  rw [hdual, real_inner_comm] at h
  exact h.symm

theorem euclideanDualLattice_span {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι ℝ E) :
    euclideanDualLattice (span ℤ (Set.range b)) = span ℤ (Set.range (innerDualBasis b)) := by
  ext x
  rw [mem_euclideanDualLattice, (innerDualBasis b).mem_span_iff_repr_mem ℤ x]
  simp only [innerDualBasis_repr]
  constructor
  · intro h i
    exact h _ (subset_span (Set.mem_range_self i))
  · intro h y hy
    refine Submodule.span_induction (p := fun z _ => ∃ m : ℤ, (m : ℝ) = ⟪x, z⟫)
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      exact h i
    · exact ⟨0, by simp⟩
    · rintro u v _ _ ⟨m, hm⟩ ⟨n, hn⟩
      exact ⟨m + n, by rw [Int.cast_add, hm, hn, inner_add_right]⟩
    · rintro a z _ ⟨m, hm⟩
      refine ⟨a * m, ?_⟩
      change (a * m : ℤ) = (innerₗ E) x (a • z)
      rw [Int.cast_mul, hm, map_zsmul, zsmul_eq_mul]
      rfl

variable [FiniteDimensional ℝ E]

theorem euclideanDualLattice_discrete (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    DiscreteTopology (euclideanDualLattice L) := by
  classical
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  rw [← (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ, euclideanDualLattice_span b]
  infer_instance

theorem euclideanDualLattice_isZLattice (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    @IsZLattice ℝ _ E _ _ (euclideanDualLattice L) (euclideanDualLattice_discrete L) := by
  classical
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  letI : DiscreteTopology (euclideanDualLattice L) := euclideanDualLattice_discrete L
  refine IsZLattice.mk ?_
  rw [← (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ, euclideanDualLattice_span b]
  exact ZSpan.span_top (innerDualBasis b)

theorem euclideanDualLattice_dual (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] :
    euclideanDualLattice (euclideanDualLattice L) = L := by
  classical
  let b := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis ℝ
  have hb : span ℤ (Set.range b) = L := (Module.Free.chooseBasis ℤ L).ofZLatticeBasis_span ℝ
  have hd : innerDualBasis (innerDualBasis b) = b :=
    LinearMap.BilinForm.dualBasis_dualBasis innerBilin_nondegenerate
      ⟨fun x y => real_inner_comm y x⟩ b
  rw [← hb, euclideanDualLattice_span, euclideanDualLattice_span, hd]

theorem short_lattice_basis_of_dual_gap (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] {R : ℝ} (hR : 0 < R)
    (hgap : ∀ x ∈ euclideanDualLattice L, x ≠ 0 → R ≤ ‖x‖) :
    ∃ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      span ℤ (Set.range basis) = L ∧
      ∀ i, ‖basis i‖ ≤ latticeCoordinateConstant (Module.finrank ℝ E) / R := by
  letI : DiscreteTopology (euclideanDualLattice L) := euclideanDualLattice_discrete L
  letI : IsZLattice ℝ (euclideanDualLattice L) := euclideanDualLattice_isZLattice L
  obtain ⟨b, hb, hcoord⟩ := bounded_lattice_coordinates E (euclideanDualLattice L) hR hgap
  refine ⟨innerDualBasis b, ?_, ?_⟩
  · rw [← euclideanDualLattice_span, hb, euclideanDualLattice_dual]
  · intro i
    have h := hcoord (innerDualBasis b i) i
    rw [← innerDualBasis_inner, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
    have hn : 0 < ‖innerDualBasis b i‖ :=
      norm_pos_iff.mpr ((innerDualBasis b).ne_zero i)
    exact (le_of_mul_le_mul_right (by simpa only [pow_two] using h) hn)

end Erdos269Proof

end

/- Inlined local module SpectralMeshGap. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! A normalized dual gap from exclusion of small ambient integer modes. -/

namespace Erdos269Proof

open scoped RealInnerProductSpace

theorem normalized_lattice_dual_gap_of_mode_exclusion {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r)))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (e : W ≃L[ℝ] E) (u : W) (v : EuclideanSpace ℝ (Fin r))
    {A D b T ε H Q R : ℝ}
    (hA : 0 ≤ A) (hD : 0 ≤ D) (hb : 0 ≤ b) (hε : 0 ≤ ε)
    (he : ‖e.toContinuousLinearMap‖ ≤ b) (heu : ‖e u‖ ≤ T)
    (herr : ∀ i, |v i - (u : EuclideanSpace ℝ (Fin r)) i| ≤ ε)
    (hextend : ∀ f : W →L[ℝ] ℝ,
      (∀ x ∈ witnessIntegerLattice W, ∃ n : ℤ, (n : ℝ) = f x) →
      ∃ d : ℤ, ∃ m : Fin r → ℤ, d ≠ 0 ∧ |(d : ℝ)| ≤ D ∧
        (∀ i, |(m i : ℝ)| ≤ A * ‖f‖) ∧
        (∀ x : W, ∑ i, (m i : ℝ) * (x : EuclideanSpace ℝ (Fin r)) i = (d : ℝ) * f x))
    (hexclude : ∀ m : Fin r → ℤ, (∀ i, |(m i : ℝ)| ≤ H) →
      |∑ i, (m i : ℝ) * v i| ≤ Q →
      ∀ x : W, ∑ i, (m i : ℝ) * (x : EuclideanSpace ℝ (Fin r)) i = 0)
    (hheight : A * (R * b) ≤ H)
    (heval : D * (R * T) + (r : ℝ) * (A * (R * b)) * ε ≤ Q) :
    ∀ z ∈ euclideanDualLattice
      (ZLattice.comap ℝ (witnessIntegerLattice W) e.symm.toLinearMap), z ≠ 0 → R < ‖z‖ := by
  intro z hz hz0
  by_contra! hzR
  let f : W →L[ℝ] ℝ :=
    (innerSL ℝ z).comp e.toContinuousLinearMap
  have hf (x : W) : f x = ⟪z, e x⟫ := rfl
  have hbound : ‖f‖ ≤ R * b := by
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ((norm_nonneg z).trans hzR) hb) ?_
    intro x
    change |f x| ≤ _
    rw [hf]
    calc
      _ ≤ ‖z‖ * ‖e x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖z‖ * (b * ‖x‖) := mul_le_mul_of_nonneg_left
        ((e.toContinuousLinearMap.le_opNorm x).trans
          (mul_le_mul_of_nonneg_right he (norm_nonneg x))) (norm_nonneg z)
      _ ≤ R * b * ‖x‖ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hzR (mul_nonneg hb (norm_nonneg x))
  obtain ⟨d, m, hd0, hd, hm, hmW⟩ := hextend f (by
    intro x hx
    have hxL : e x ∈ ZLattice.comap ℝ (witnessIntegerLattice W) e.symm.toLinearMap := by
      change e.symm (e x) ∈ witnessIntegerLattice W
      simpa only [e.symm_apply_apply] using hx
    exact (mem_euclideanDualLattice _ z).mp hz (e x) hxL)
  have hmc (i : Fin r) : |(m i : ℝ)| ≤ A * (R * b) :=
    (hm i).trans (mul_le_mul_of_nonneg_left hbound hA)
  have hfu : |f u| ≤ R * T := by
    rw [hf]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hzR heu (norm_nonneg _) ((norm_nonneg _).trans hzR))
  have hT : 0 ≤ R * T :=
    mul_nonneg ((norm_nonneg _).trans hzR) ((norm_nonneg _).trans heu)
  have herror :
      |∑ i, (m i : ℝ) * (v i - (u : EuclideanSpace ℝ (Fin r)) i)| ≤
        (r : ℝ) * (A * (R * b)) * ε := by
    calc
      _ ≤ ∑ i, |(m i : ℝ) * (v i - (u : EuclideanSpace ℝ (Fin r)) i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin r, A * (R * b) * ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul (hmc i) (herr i) (abs_nonneg _)
          ((abs_nonneg _).trans (hmc i))
      _ = _ := by simp [mul_assoc]
  have hmEval : |∑ i, (m i : ℝ) * v i| ≤ Q := by
    have heq : (∑ i, (m i : ℝ) * v i) = (d : ℝ) * f u +
        ∑ i, (m i : ℝ) * (v i - (u : EuclideanSpace ℝ (Fin r)) i) := by
      rw [← hmW u]
      simp only [mul_sub, Finset.sum_sub_distrib]
      ring
    rw [heq]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ herror) heval)
    rw [abs_mul]
    exact mul_le_mul hd hfu (abs_nonneg _) hD
  have hzero := hexclude m (fun i => (hmc i).trans hheight) hmEval (e.symm z)
  rw [hmW, hf, e.apply_symm_apply] at hzero
  exact hz0 (inner_self_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (by exact_mod_cast hd0)))

end Erdos269Proof

end

/- Inlined local module SpectralPlateau. -/
section


/-! Rational spans of short integer modes and evaluation on a real vector. -/

namespace Erdos269Proof

def spectralIntCast {r : ℕ} (a : Fin r → ℤ) : Fin r → ℚ :=
  fun i => a i

def spectralEval {r : ℕ} (v : Fin r → ℝ) : (Fin r → ℚ) →ₗ[ℚ] ℝ where
  toFun a := ∑ i, (a i : ℝ) * v i
  map_add' a b := by
    simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, Rat.smul_def, RingHom.id_apply,
      mul_assoc, Finset.mul_sum]

theorem spectralEval_intCast {r : ℕ} (v : Fin r → ℝ) (a : Fin r → ℤ) :
    spectralEval v (spectralIntCast a) = ∑ i, (a i : ℝ) * v i := by
  simp [spectralEval, spectralIntCast]

theorem spectralEval_single {r : ℕ} (v : Fin r → ℝ) (i : Fin r) :
    spectralEval v (Pi.single i (1 : ℚ)) = v i := by
  classical
  simp [spectralEval, Pi.single_apply, apply_ite, ite_mul]

def spectralMode {r : ℕ} (v : Fin r → ℝ) (R E : ℝ) (a : Fin r → ℤ) : Prop :=
  (∀ i, |(a i : ℝ)| ≤ R) ∧ |spectralEval v (spectralIntCast a)| ≤ E

def spectralSpan {r : ℕ} (v : Fin r → ℝ) (R E : ℝ) : Submodule ℚ (Fin r → ℚ) :=
  Submodule.span ℚ (spectralIntCast '' {a | spectralMode v R E a})

theorem spectralMode_mem_span {r : ℕ} {v : Fin r → ℝ} {R E : ℝ} {a : Fin r → ℤ}
    (ha : spectralMode v R E a) : spectralIntCast a ∈ spectralSpan v R E :=
  Submodule.subset_span ⟨a, ha, rfl⟩

theorem spectralSpan_mono {r : ℕ} (v : Fin r → ℝ) {R R' E E' : ℝ}
    (hR : R ≤ R') (hE : E ≤ E') : spectralSpan v R E ≤ spectralSpan v R' E' := by
  apply Submodule.span_mono
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨a, ⟨fun i => (ha.1 i).trans hR, ha.2.trans hE⟩, rfl⟩

theorem spectralSpan_integer_basis {r : ℕ} (v : Fin r → ℝ) (R E : ℝ) :
    ∃ a : Fin (Module.finrank ℚ (spectralSpan v R E)) → Fin r → ℤ,
      (∀ i, spectralMode v R E (a i)) ∧
      LinearIndependent ℚ (spectralIntCast ∘ a) ∧
      Submodule.span ℚ (Set.range (spectralIntCast ∘ a)) = spectralSpan v R E := by
  obtain ⟨f, hf, hspan, hind⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℚ (spectralIntCast '' {a | spectralMode v R E a})
  choose a ha hcast using hf
  have hEq : spectralIntCast ∘ a = f := funext hcast
  exact ⟨a, ha, hEq ▸ hind, hEq ▸ hspan⟩

def TwoCoordinateSeparation {r : ℕ} (v : Fin r → ℝ) (c κ : ℝ) : Prop :=
  ∀ i j, i ≠ j → ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
    c * (1 + |(a : ℝ)| + |(b : ℝ)|) ^ (-κ) ≤ |(a : ℝ) * v i + (b : ℝ) * v j|

noncomputable def spectralReciprocals {r : ℕ} (p : Fin r → ℕ) : Fin r → ℝ :=
  fun i => (Real.log (p i))⁻¹

end Erdos269Proof


end

/- Inlined local module SpectralMeshConnection. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Use the spectral plateau to produce a short basis for a normalized lattice. -/

namespace Erdos269Proof

open Matrix

theorem spectral_mode_annihilates_meshModeKernel {r m : ℕ}
    (v : Fin r → ℝ) (A : Matrix (Fin m) (Fin r) ℤ) {H Q : ℝ}
    (hspan : spectralSpan v H Q = Submodule.span ℚ
      (Set.range (fun j => spectralIntCast (fun i => A j i))))
    {a : Fin r → ℤ} (ha : spectralMode v H Q a)
    (x : meshModeKernel A) :
    ∑ i, (a i : ℝ) * (x : EuclideanSpace ℝ (Fin r)) i = 0 := by
  let eval := spectralEval (fun i => (x : EuclideanSpace ℝ (Fin r)) i)
  have hann : spectralSpan v H Q ≤ eval.ker := by
    rw [hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change spectralEval (fun i => (x : EuclideanSpace ℝ (Fin r)) i)
      (spectralIntCast (fun i => A j i)) = 0
    rw [spectralEval_intCast]
    exact (mem_meshModeKernel A x).mp x.property j
  have hzero : eval (spectralIntCast a) = 0 := hann (spectralMode_mem_span ha)
  exact (spectralEval_intCast _ _).symm.trans hzero

theorem short_normalized_basis_of_spectral_modes {r m s : ℕ}
    (A : Matrix (Fin m) (Fin r) ℤ) (C : Matrix (Fin r) (Fin s) ℤ)
    (hC : Function.Injective C.mulVec) (hW : integerColumnSpace C = meshModeKernel A)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (e : integerColumnSpace C ≃L[ℝ] E) (u : integerColumnSpace C)
    (v : EuclideanSpace ℝ (Fin r)) {B b T ε H Q R : ℝ}
    (hB : 0 ≤ B) (hCbound : ∀ i j, |(C i j : ℝ)| ≤ B)
    (hb : 0 ≤ b) (hε : 0 ≤ ε) (hR : 0 < R)
    (he : ‖e.toContinuousLinearMap‖ ≤ b) (heu : ‖e u‖ ≤ T)
    (herr : ∀ i, |v i - (u : EuclideanSpace ℝ (Fin r)) i| ≤ ε)
    (hspan : spectralSpan (fun i => v i) H Q = Submodule.span ℚ
      (Set.range (fun j => spectralIntCast (fun i => A j i))))
    (hheight : meshExtensionBound r s B * (R * b) ≤ H)
    (heval : meshGramDetBound r s B * (R * T) +
      (r : ℝ) * (meshExtensionBound r s B * (R * b)) * ε ≤ Q) :
    ∃ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      Submodule.span ℤ (Set.range basis) =
        ZLattice.comap ℝ (witnessIntegerLattice (integerColumnSpace C)) e.symm.toLinearMap ∧
      ∀ i, ‖basis i‖ ≤ latticeCoordinateConstant (Module.finrank ℝ E) / R := by
  obtain ⟨c, hc⟩ := integer_column_real_basis C hC
  have hA : 0 ≤ meshExtensionBound r s B := by unfold meshExtensionBound meshGramDetBound; positivity
  have hD : 0 ≤ meshGramDetBound r s B := by unfold meshGramDetBound; positivity
  have hgap := normalized_lattice_dual_gap_of_mode_exclusion
    (integerColumnSpace C) e u v hA hD hb hε he heu herr
    (integer_functional_ambient_extension _ c C hC hc hB hCbound)
    (by
      intro a ha hc x
      have hx : (x : EuclideanSpace ℝ (Fin r)) ∈ meshModeKernel A := hW ▸ x.property
      have haMode : spectralMode (fun i => v i) H Q a :=
        ⟨ha, by simpa only [spectralEval_intCast] using hc⟩
      exact spectral_mode_annihilates_meshModeKernel (fun i => v i) A hspan haMode ⟨x, hx⟩)
    hheight heval
  exact short_lattice_basis_of_dual_gap _ hR (fun z hz hnz => (hgap z hz hnz).le)

end Erdos269Proof

end

/- Inlined local module SpectralMesh. -/
section



/-! Uniform translated lattice counts in normalized coordinates. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise ENNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem mesh_norm_mem_dilate {B : Set E} (hB : Metric.closedBall 0 1 ⊆ B)
    {z : E} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ r) : z ∈ r • B := by
  refine ⟨r⁻¹ • z, hB (mem_closedBall_zero_iff.mpr ?_), ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    calc
      _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  · change r • (r⁻¹ • z) = z
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

theorem mesh_fundamentalDomain_norm_le {ι : Type*} [Fintype ι]
    (basis : Module.Basis ι ℝ E) {δ : ℝ} (hshort : ∀ i, ‖basis i‖ ≤ δ)
    {z : E} (hz : z ∈ ZSpan.fundamentalDomain basis) : ‖z‖ ≤ (Fintype.card ι : ℝ) * δ := by
  calc
    ‖z‖ = ‖ZSpan.fract basis z‖ := congrArg norm ((ZSpan.fract_eq_self.mpr hz).symm)
    _ ≤ ∑ i, ‖basis i‖ := ZSpan.norm_fract_le basis z
    _ ≤ ∑ _ : ι, δ := Finset.sum_le_sum (fun i _ => hshort i)
    _ = _ := by simp

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
variable [Measure.IsAddHaarMeasure (volume : Measure E)]

theorem translated_basis_lattice_count_upper {ι : Type*} [Fintype ι]
    (basis : Module.Basis ι ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (hshort : ∀ i, ‖basis i‖ ≤ δ) {B : Set E} (hconv : Convex ℝ B)
    (hB : Metric.closedBall 0 1 ⊆ B) (hbounded : Bornology.IsBounded B)
    (c : E) {r : ℝ} (hr : 0 ≤ r)
    (points : Finset (Submodule.span ℤ (Set.range basis)))
    (hpoints : ∀ x ∈ points, (x : E) ∈ c +ᵥ (r • B)) :
    (points.card : ℝ) * ZLattice.covolume (Submodule.span ℤ (Set.range basis)) ≤
      (r + (Fintype.card ι : ℝ) * δ) ^ Module.finrank ℝ E * volume.real B := by
  classical
  let L := Submodule.span ℤ (Set.range basis)
  let D := ZSpan.fundamentalDomain basis
  let η := (Fintype.card ι : ℝ) * δ
  have hη : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) hδ.le
  let : VAddInvariantMeasure L E volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)
  have hF : IsAddFundamentalDomain L D volume := ZSpan.isAddFundamentalDomain basis volume
  have hdom (z : E) (hz : z ∈ D) : z ∈ η • B := by
    have hnorm := mesh_fundamentalDomain_norm_le basis hshort hz
    rcases hη.eq_or_lt with hzero | hpos
    · have hz0 : z = 0 := norm_le_zero_iff.mp (hnorm.trans_eq hzero.symm)
      exact ⟨0, hB (by simp), by simp [hz0]⟩
    · exact mesh_norm_mem_dilate hB hpos hnorm
  have hpack :
      (points.card : ℝ≥0∞) * volume D ≤ volume (c +ᵥ ((r + η) • B)) := by
    apply finite_fundamental_packing volume hF points
    intro x hx z hz
    obtain ⟨f, hf, rfl⟩ := hz
    obtain ⟨w, hw, hx⟩ := hpoints x hx
    refine ⟨w + f, ?_, ?_⟩
    · rcases (add_nonneg hr hη).eq_or_lt with hzero | hpos
      · have hr0 : r = 0 := by linarith
        have hη0 : η = 0 := by linarith
        obtain ⟨u, hu, rfl⟩ := hw
        obtain ⟨v, hv, rfl⟩ := hdom f hf
        exact ⟨0, hB (by simp), by simp [hr0, hη0]⟩
      · exact convex_dilate_add hconv hr hη hpos hw (hdom f hf)
    · change c + w = (x : E) at hx
      change c + (w + f) = (x : E) + f
      rw [← add_assoc, hx]
  have hvolume : volume (c +ᵥ ((r + η) • B)) =
      ENNReal.ofReal ((r + η) ^ Module.finrank ℝ E) * volume B := by
    rw [measure_vadd, Measure.addHaar_smul_of_nonneg volume (add_nonneg hr hη)]
  rw [hvolume] at hpack
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hbounded.measure_lt_top.ne) hpack
  have hcov : (volume D).toReal = ZLattice.covolume L :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L volume hF).symm
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    hcov, ENNReal.toReal_ofReal (pow_nonneg (add_nonneg hr hη) _)] using hreal

theorem translated_basis_lattice_count_lower {ι : Type*} [Fintype ι]
    (basis : Module.Basis ι ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (hshort : ∀ i, ‖basis i‖ ≤ δ) {B : Set E} (hconv : Convex ℝ B)
    (hB : Metric.closedBall 0 1 ⊆ B)
    (c : E) {r : ℝ} (hr : (Fintype.card ι : ℝ) * δ ≤ r) (hrpos : 0 < r)
    (points : Finset (Submodule.span ℤ (Set.range basis)))
    (hpoints : ∀ x : Submodule.span ℤ (Set.range basis),
      (x : E) ∈ c +ᵥ (r • B) → x ∈ points) :
    (r - (Fintype.card ι : ℝ) * δ) ^ Module.finrank ℝ E * volume.real B ≤
      (points.card : ℝ) * ZLattice.covolume (Submodule.span ℤ (Set.range basis)) := by
  classical
  let L := Submodule.span ℤ (Set.range basis)
  let D := ZSpan.fundamentalDomain basis
  let η := (Fintype.card ι : ℝ) * δ
  have hη : 0 ≤ η := mul_nonneg (Nat.cast_nonneg _) hδ.le
  let : VAddInvariantMeasure L E volume :=
    (inferInstance : VAddInvariantMeasure L.toAddSubgroup E volume)
  have hF : IsAddFundamentalDomain L D volume := ZSpan.isAddFundamentalDomain basis volume
  have hcontain : c +ᵥ ((r - η) • B) ⊆ ⋃ x ∈ points, x +ᵥ D := by
    intro z hz
    let x : L := ZSpan.floor basis z
    let f := ZSpan.fract basis z
    have hf : f ∈ D := ZSpan.fract_mem_fundamentalDomain basis z
    have hxf : (x : E) + f = z := by simp [x, f, ZSpan.fract_apply, add_sub_cancel]
    obtain ⟨u, hu, hzu⟩ := hz
    have hneg : -f ∈ η • B := by
      have hnorm : ‖-f‖ ≤ η := by
        rw [norm_neg]
        exact mesh_fundamentalDomain_norm_le basis hshort hf
      rcases hη.eq_or_lt with hzero | hpos
      · have hf0 : -f = 0 := norm_le_zero_iff.mp (hnorm.trans_eq hzero.symm)
        exact ⟨0, hB (by simp), by simp [hf0]⟩
      · exact mesh_norm_mem_dilate hB hpos hnorm
    have hadd : r - η + η = r := sub_add_cancel r η
    have haddpos : 0 < r - η + η := hadd.symm ▸ hrpos
    have hw := convex_dilate_add hconv (sub_nonneg.mpr hr) hη haddpos hu hneg
    rw [hadd] at hw
    have hxm : x ∈ points := by
      apply hpoints
      refine ⟨u + -f, hw, ?_⟩
      change c + (u + -f) = (x : E)
      change c + u = z at hzu
      rw [← add_assoc, hzu, ← hxf, add_assoc, add_neg_cancel, add_zero]
    exact Set.mem_iUnion₂.mpr ⟨x, hxm, f, hf, hxf⟩
  have hunion :
      volume (⋃ x ∈ points, x +ᵥ D) = (points.card : ℝ≥0∞) * volume D := by
    rw [measure_biUnion_finset₀ (fun _ _ _ _ h => hF.aedisjoint h)
      (fun x _ => hF.nullMeasurableSet_vadd x)]
    simp only [measure_vadd, Finset.sum_const, nsmul_eq_mul]
  have hle : volume (c +ᵥ ((r - η) • B)) ≤ volume (⋃ x ∈ points, x +ᵥ D) :=
    measure_mono hcontain
  rw [hunion, measure_vadd, Measure.addHaar_smul_of_nonneg volume (sub_nonneg.mpr hr)] at hle
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp : (points.card : ℝ≥0∞) ≠ ∞)
      (ZSpan.fundamentalDomain_isBounded basis).measure_lt_top.ne) hle
  have hcov : (volume D).toReal = ZLattice.covolume L :=
    (ZLattice.covolume_eq_measure_fundamentalDomain L volume hF).symm
  have hreal' : (r - η) ^ Module.finrank ℝ E * volume.real B ≤
      (points.card : ℝ) * (volume D).toReal := by
    simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_ofReal (pow_nonneg (sub_nonneg.mpr hr) _)] using hreal
  rw [hcov] at hreal'
  exact hreal'

theorem lattice_translated_mesh {ι : Type*} [Fintype ι]
    (basis : Module.Basis ι ℝ E) {δ : ℝ} (hδ : 0 < δ)
    (hshort : ∀ i, ‖basis i‖ ≤ δ) {B : Set E} (hconv : Convex ℝ B)
    (hB : Metric.closedBall 0 1 ⊆ B) (hbounded : Bornology.IsBounded B)
    (c : E) (hsmall : (Fintype.card ι : ℝ) * δ ≤ 1) :
    ∃ points : Finset (Submodule.span ℤ (Set.range basis)),
      (∀ x, x ∈ points ↔ (x : E) ∈ c +ᵥ B) ∧
      (1 - (Fintype.card ι : ℝ) * δ) ^ Module.finrank ℝ E *
          (volume.real B / ZLattice.covolume (Submodule.span ℤ (Set.range basis))) ≤
        (points.card : ℝ) ∧
      (points.card : ℝ) ≤ (1 + (Fintype.card ι : ℝ) * δ) ^ Module.finrank ℝ E *
          (volume.real B / ZLattice.covolume (Submodule.span ℤ (Set.range basis))) := by
  classical
  let L := Submodule.span ℤ (Set.range basis)
  let A : Set L := {x | (x : E) ∈ c +ᵥ B}
  have hfinite := ZSpan.setFinite_inter basis (hbounded.vadd c)
  have hA : A.Finite := hfinite.of_injOn (f := fun x : L => (x : E))
    (fun x hx => show (x : E) ∈ (c +ᵥ B) ∩ (L : Set E) from ⟨hx, x.property⟩)
    Subtype.coe_injective.injOn
  let points := hA.toFinset
  have hp (x : L) : x ∈ points ↔ (x : E) ∈ c +ᵥ B := hA.mem_toFinset
  have hlower := translated_basis_lattice_count_lower basis hδ hshort hconv hB c
    hsmall (by norm_num) points (by simpa only [one_smul] using fun x => (hp x).mpr)
  have hupper := translated_basis_lattice_count_upper basis hδ hshort hconv hB hbounded c
    (by norm_num : 0 ≤ (1 : ℝ)) points (by simpa only [one_smul] using fun x => (hp x).mp)
  refine ⟨points, hp, ?_, ?_⟩
  · rw [← mul_div_assoc]
    exact (div_le_iff₀ (ZLattice.covolume_pos L)).mpr hlower
  · rw [← mul_div_assoc]
    exact (le_div_iff₀ (ZLattice.covolume_pos L)).mpr hupper

end Erdos269Proof

end

/- Inlined local module SpectralMeshCoordinates. -/
section




/-! Normalize a time interval and phase body using a linear reference coordinate. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F]

def meshTimeSection (u : E) : ℝ →ₗ[ℝ] E :=
  (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight u

theorem meshTimeSection_right_inverse (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) :
    t.toLinearMap.comp (meshTimeSection u) = LinearMap.id := by
  ext
  simp [meshTimeSection, hu]

variable [FiniteDimensional ℝ E]

noncomputable def meshNormalizedCoordinates (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    {T P : ℝ} (hT : T ≠ 0) (hP : P ≠ 0) :
    E ≃L[ℝ] WithLp 2 (ℝ × t.toLinearMap.ker) :=
  let e := linearSplitEquiv t.toLinearMap (meshTimeSection u)
    (meshTimeSection_right_inverse t u hu)
  let scale := (LinearEquiv.smulOfNeZero ℝ ℝ T⁻¹ (inv_ne_zero hT)).prodCongr
    (LinearEquiv.smulOfNeZero ℝ t.toLinearMap.ker P⁻¹ (inv_ne_zero hP))
  ((e.trans scale).trans (WithLp.linearEquiv 2 ℝ (ℝ × t.toLinearMap.ker)).symm).toContinuousLinearEquiv

theorem meshNormalizedCoordinates_fst (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    {T P : ℝ} (hT : T ≠ 0) (hP : P ≠ 0) (x : E) :
    (meshNormalizedCoordinates t u hu hT hP x).fst = T⁻¹ * t x := rfl

theorem meshNormalizedCoordinates_snd (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    {T P : ℝ} (hT : T ≠ 0) (hP : P ≠ 0) (x : E) :
    ((meshNormalizedCoordinates t u hu hT hP x).snd : E) = P⁻¹ • (x - t x • u) := rfl

theorem meshNormalizedCoordinates_time_norm (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    {T P : ℝ} (hT : 0 < T) (hP : 0 < P) :
    ‖meshNormalizedCoordinates t u hu hT.ne' hP.ne' u‖ = T⁻¹ := by
  let z := meshNormalizedCoordinates t u hu hT.ne' hP.ne' u
  have hf : z.fst = T⁻¹ := by
    dsimp only [z]
    rw [meshNormalizedCoordinates_fst, hu, mul_one]
  have hs : z.snd = 0 := by
    apply Subtype.ext
    dsimp only [z]
    rw [meshNormalizedCoordinates_snd, hu, one_smul, sub_self, smul_zero]
    rfl
  apply (sq_eq_sq₀ (norm_nonneg z) (inv_nonneg.mpr hT.le)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, hf, hs, norm_zero, zero_pow (by decide),
    (add_zero), Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hT)]

theorem meshNormalizedCoordinates_opNorm_le
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1)
    {T P : ℝ} (hT : 0 < T) (hP : 0 < P) (hPT : P ≤ T) :
    ‖(meshNormalizedCoordinates t u hu hT.ne' hP.ne').toContinuousLinearMap‖ ≤
      (‖t‖ + 1 + ‖t‖ * ‖u‖) / P := by
  have hK : 0 ≤ (‖t‖ + 1 + ‖t‖ * ‖u‖) / P := by positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro x
  let z := meshNormalizedCoordinates t u hu hT.ne' hP.ne' x
  change ‖z‖ ≤ _
  have hf : ‖z.fst‖ ≤ P⁻¹ * (‖t‖ * ‖x‖) := by
    dsimp only [z]
    rw [meshNormalizedCoordinates_fst, norm_mul, Real.norm_eq_abs T⁻¹, abs_of_pos (inv_pos.mpr hT)]
    exact mul_le_mul (inv_anti₀ hP hPT) (t.le_opNorm x) (norm_nonneg _) (by positivity)
  have hs : ‖z.snd‖ ≤ P⁻¹ * (‖x‖ + (‖t‖ * ‖x‖) * ‖u‖) := by
    change ‖(z.snd : E)‖ ≤ _
    dsimp only [z]
    rw [meshNormalizedCoordinates_snd, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hP)]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hP.le)
    refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (t.le_opNorm x) (norm_nonneg _)
  have htri : ‖z‖ ≤ ‖z.fst‖ + ‖z.snd‖ := by
    apply (sq_le_sq₀ (norm_nonneg z) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
    rw [WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [mul_nonneg (norm_nonneg z.fst) (norm_nonneg z.snd)]
  exact htri.trans ((add_le_add hf hs).trans_eq (by ring))

def meshTimePhaseBody (B : Set F) : Set (WithLp 2 (ℝ × F)) :=
  (WithLp.ofLp : WithLp 2 (ℝ × F) → ℝ × F) ⁻¹'
    (Metric.closedBall (0 : ℝ) 1 ×ˢ B)

theorem meshTimePhaseBody_convex {B : Set F} (hB : Convex ℝ B) :
    Convex ℝ (meshTimePhaseBody B) :=
  ((convex_closedBall _ _).prod hB).linear_preimage
    (WithLp.linearEquiv 2 ℝ (ℝ × F)).toLinearMap

theorem closedBall_subset_meshTimePhaseBody {B : Set F} (hB : Metric.closedBall 0 1 ⊆ B) :
    Metric.closedBall (0 : WithLp 2 (ℝ × F)) 1 ⊆ meshTimePhaseBody B := by
  intro z hz
  have hnorm := mem_closedBall_zero_iff.mp hz
  exact ⟨mem_closedBall_zero_iff.mpr ((WithLp.norm_fst_le ℝ z).trans hnorm),
    hB (mem_closedBall_zero_iff.mpr ((WithLp.norm_snd_le ℝ z).trans hnorm))⟩

omit [NormedSpace ℝ F] in
theorem meshTimePhaseBody_bounded {B : Set F} (hB : Bornology.IsBounded B) :
    Bornology.IsBounded (meshTimePhaseBody B) := by
  rw [show meshTimePhaseBody B = (WithLp.toLp 2) '' (Metric.closedBall (0 : ℝ) 1 ×ˢ B) by
    ext z
    constructor
    · intro hz
      exact ⟨WithLp.ofLp z, hz, WithLp.toLp_ofLp _ z⟩
    · rintro ⟨p, hp, rfl⟩
      exact hp]
  exact (WithLp.prod_lipschitzWith_toLp 2 ℝ F).isBounded_image
    (Metric.isBounded_closedBall.prod hB)

theorem mesh_time_phase_volume {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    (c : WithLp 2 (ℝ × G)) {B : Set G} (hB : MeasurableSet B)
    {T P : ℝ} (hT : 0 ≤ T) (hP : 0 < P) :
    volume.real (c +ᵥ ((WithLp.ofLp : WithLp 2 (ℝ × G) → ℝ × G) ⁻¹'
      (Metric.closedBall (0 : ℝ) T ×ˢ (P • B)))) =
      (2 * T) * P ^ Module.finrank ℝ G * volume.real B := by
  let J := (WithLp.ofLp : WithLp 2 (ℝ × G) → ℝ × G) ⁻¹'
    (Metric.closedBall (0 : ℝ) T ×ˢ (P • B))
  have htranslate : volume.real (c +ᵥ J) = volume.real J := by
    simp only [measureReal_def, measure_vadd]
  change volume.real (c +ᵥ J) = _
  rw [htranslate]
  have htime : MeasurableSet (Metric.closedBall (0 : ℝ) T) :=
    Metric.isClosed_closedBall.measurableSet
  have hmeas := htime.prod (hB.const_smul_of_ne_zero hP.ne')
  have hpres := (WithLp.volume_preserving_ofLp ℝ G).measureReal_preimage hmeas.nullMeasurableSet
  have hJ : volume.real J = volume.real (Metric.closedBall (0 : ℝ) T ×ˢ (P • B)) := hpres
  rw [hJ, Measure.volume_eq_prod, measureReal_prod_prod]
  simp only [measureReal_def, Real.volume_closedBall, ENNReal.toReal_ofReal
    (mul_nonneg (by norm_num : 0 ≤ (2 : ℝ)) hT)]
  rw [Measure.addHaar_smul_of_nonneg volume hP.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hP.le _)]
  ring

end Erdos269Proof

end

/- Inlined local module SpectralMeshVolume. -/
section



/-! Count physical lattice points with volumes measured in physical coordinates. -/

namespace Erdos269Proof

open MeasureTheory
open scoped Pointwise

theorem physical_lattice_translated_mesh {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    (e : F ≃L[ℝ] E)
    (b : Module.Basis (Fin (Module.finrank ℝ F)) ℝ F)
    (hb : Submodule.span ℤ (Set.range b) = ZLattice.comap ℝ L e.toLinearMap)
    {δ : ℝ} (hδ : 0 < δ) (hshort : ∀ i, ‖b i‖ ≤ δ)
    {B : Set F} (hconv : Convex ℝ B) (hball : Metric.closedBall 0 1 ⊆ B)
    (hbounded : Bornology.IsBounded B) (hmeasure : MeasurableSet B)
    (c : F) (hsmall : (Module.finrank ℝ F : ℝ) * δ ≤ 1) :
    ∃ points : Finset L,
      (∀ x, x ∈ points ↔ (x : E) ∈ e '' (c +ᵥ B)) ∧
      (1 - (Module.finrank ℝ F : ℝ) * δ) ^ Module.finrank ℝ F *
        (volume.real (e '' B) / ZLattice.covolume L) ≤ (points.card : ℝ) ∧
      (points.card : ℝ) ≤ (1 + (Module.finrank ℝ F : ℝ) * δ) ^ Module.finrank ℝ F *
        (volume.real (e '' B) / ZLattice.covolume L) := by
  classical
  let K := Submodule.span ℤ (Set.range b)
  let f : K ↪ L :=
    ⟨fun z => ⟨e z, (show (z : F) ∈ ZLattice.comap ℝ L e.toLinearMap from
      hb ▸ z.property)⟩, fun z w heq => Subtype.ext (e.injective
        (congrArg (fun x : L => (x : E)) heq))⟩
  have hsmall' : (Fintype.card (Fin (Module.finrank ℝ F)) : ℝ) * δ ≤ 1 := by simpa using hsmall
  obtain ⟨P, hP, hlow, hupp⟩ := lattice_translated_mesh b hδ hshort hconv hball hbounded c hsmall'
  have hvol :=
    normalized_volume_linear_coordinates L (Module.Free.chooseBasis ℤ L) e hmeasure
  rw [← hb] at hvol
  refine ⟨P.map f, ?_, ?_, ?_⟩
  · intro x
    constructor
    · intro hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hx
      exact ⟨z, (hP z).mp hz, rfl⟩
    · rintro ⟨z, hz, hzx⟩
      have hmem : z ∈ K := by
        change z ∈ Submodule.span ℤ (Set.range b)
        rw [hb]
        change e z ∈ L
        rw [hzx]
        exact x.property
      exact Finset.mem_map.mpr
        ⟨⟨z, hmem⟩, (hP _).mpr hz, Subtype.ext hzx⟩
  · rw [Finset.card_map, hvol]
    simpa only [Fintype.card_fin] using hlow
  · rw [Finset.card_map, hvol]
    simpa only [Fintype.card_fin] using hupp

end Erdos269Proof

end

/- Inlined local module SpectralMeshPhysical. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]




/-! The translated time-phase mesh for the lattice on a spectral plateau. -/

namespace Erdos269Proof

open MeasureTheory Matrix
open scoped Pointwise

noncomputable def meshReferenceTime {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W) (ref : Fin r) : W →L[ℝ] ℝ :=
  ((u : EuclideanSpace ℝ (Fin r)) ref)⁻¹ • (EuclideanSpace.proj ref).comp W.subtypeL

theorem meshReferenceTime_apply {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u x : W) (ref : Fin r) :
    meshReferenceTime W u ref x = ((x : EuclideanSpace ℝ (Fin r)) ref) /
      ((u : EuclideanSpace ℝ (Fin r)) ref) := by
  change ((u : EuclideanSpace ℝ (Fin r)) ref)⁻¹ * ((x : EuclideanSpace ℝ (Fin r)) ref) = _
  ring

theorem meshReferenceTime_on_direction {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W) (ref : Fin r)
    (hu : ((u : EuclideanSpace ℝ (Fin r)) ref) ≠ 0) : meshReferenceTime W u ref u = 1 := by
  rw [meshReferenceTime_apply, div_self hu]

theorem meshReferenceTime_opNorm_le {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W) (ref : Fin r) :
    ‖meshReferenceTime W u ref‖ ≤ |((u : EuclideanSpace ℝ (Fin r)) ref)|⁻¹ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr (abs_nonneg _))
  intro x
  rw [Real.norm_eq_abs, meshReferenceTime_apply, abs_div, div_eq_mul_inv, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg _))
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (x : EuclideanSpace ℝ (Fin r)) ref

theorem meshReferenceTime_condition_bound {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W)
    (v : EuclideanSpace ℝ (Fin r)) (ref : Fin r) {c ε : ℝ}
    (hc : 0 < c) (hε : 0 ≤ ε) (hεc : ε ≤ c) (hv : 2 * c ≤ v ref)
    (herr : ∀ i, |v i - (u : EuclideanSpace ℝ (Fin r)) i| ≤ ε) :
    c ≤ (u : EuclideanSpace ℝ (Fin r)) ref ∧
      ‖meshReferenceTime W u ref‖ + 1 + ‖meshReferenceTime W u ref‖ * ‖u‖ ≤
        c⁻¹ + 1 + c⁻¹ * (‖v‖ + (r : ℝ) * ε) := by
  have hu : c ≤ (u : EuclideanSpace ℝ (Fin r)) ref := by
    have h := (abs_le.mp (herr ref)).2
    linarith
  have ht := meshReferenceTime_opNorm_le W u ref
  rw [abs_of_pos (hc.trans_le hu)] at ht
  have ht' := ht.trans (inv_anti₀ hc hu)
  have hnorm : ‖u‖ ≤ ‖v‖ + (r : ℝ) * ε := by
    have herror := meshIntegerBasis_norm_le (v - (u : EuclideanSpace ℝ (Fin r))) hε herr
    change ‖(u : EuclideanSpace ℝ (Fin r))‖ ≤ _
    calc
      _ = ‖v - (v - (u : EuclideanSpace ℝ (Fin r)))‖ := by rw [sub_sub_cancel]
      _ ≤ ‖v‖ + ‖v - (u : EuclideanSpace ℝ (Fin r))‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add le_rfl herror
  exact ⟨hu, add_le_add (add_le_add ht' le_rfl)
    (mul_le_mul ht' hnorm (norm_nonneg u) (inv_nonneg.mpr hc.le))⟩

theorem physical_clock_time_eq_model_multiple {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u x : W)
    (v : EuclideanSpace ℝ (Fin r)) (ref : Fin r)
    (hu : ((u : EuclideanSpace ℝ (Fin r)) ref) ≠ 0) (hv : v ref ≠ 0) :
    ((x : EuclideanSpace ℝ (Fin r)) ref) / v ref =
      (((u : EuclideanSpace ℝ (Fin r)) ref) / v ref) * meshReferenceTime W u ref x := by
  rw [meshReferenceTime_apply]
  field_simp

theorem meshNormalizedCoordinates_body_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (t : E →L[ℝ] ℝ) (u : E) (hu : t u = 1) {T P : ℝ}
    (hT : 0 < T) (hP : 0 < P) (x : E) (Phase : Set t.toLinearMap.ker) :
    meshNormalizedCoordinates t u hu hT.ne' hP.ne' x ∈ meshTimePhaseBody Phase ↔
      |t x| ≤ T ∧ P⁻¹ • kernelProjection t.toLinearMap (meshTimeSection u)
        (meshTimeSection_right_inverse t u hu) x ∈ Phase := by
  let e := meshNormalizedCoordinates t u hu hT.ne' hP.ne'
  change (e x).fst ∈ Metric.closedBall (0 : ℝ) 1 ∧ (e x).snd ∈ Phase ↔ _
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs, meshNormalizedCoordinates_fst]
  have hphase : (e x).snd = P⁻¹ • kernelProjection t.toLinearMap (meshTimeSection u)
      (meshTimeSection_right_inverse t u hu) x := by
    apply Subtype.ext
    rw [show ((e x).snd : E) = P⁻¹ • (x - t x • u) from
      meshNormalizedCoordinates_snd t u hu hT.ne' hP.ne' x]
    rfl
  rw [hphase, abs_mul, abs_of_pos (inv_pos.mpr hT), mul_comm, ← div_eq_mul_inv,
    div_le_one₀ hT]

end Erdos269Proof

end

/- Inlined local module SpectralMeshClock. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]



/-! Exact membership and phase error for genuine integer clock tuples. -/

namespace Erdos269Proof

open Matrix

theorem small_integer_clock_modes_vanish {r m : ℕ}
    (a : Fin m → Fin r → ℤ) (v : Fin r → ℝ) (x : Fin r → ℤ) (t : ℝ)
    {B E ε : ℝ} (hB : 0 ≤ B)
    (hmodes : ∀ j, spectralMode v B E (a j))
    (hclose : ∀ i, |(x i : ℝ) - t * v i| ≤ ε)
    (hsmall : |t| * E + (r : ℝ) * (B * ε) < 1) :
    ∀ j, ∑ i, a j i * x i = 0 := by
  intro j
  let n : ℤ := ∑ i, a j i * x i
  have hmodel :
      (n : ℝ) = t * spectralEval v (spectralIntCast (a j)) +
        ∑ i, (a j i : ℝ) * ((x i : ℝ) - t * v i) := by
    simp only [n, Int.cast_sum, Int.cast_mul, spectralEval_intCast, Finset.mul_sum,
      mul_sub, Finset.sum_sub_distrib]
    have hcomm : (∑ i, t * ((a j i : ℝ) * v i)) =
        ∑ i, (a j i : ℝ) * (t * v i) := Finset.sum_congr rfl (fun i _ => by ring)
    rw [hcomm]
    ring
  have herror :
      |∑ i, (a j i : ℝ) * ((x i : ℝ) - t * v i)| ≤ (r : ℝ) * (B * ε) := by
    calc
      _ ≤ ∑ i, |(a j i : ℝ) * ((x i : ℝ) - t * v i)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin r, B * ε := by
        apply Finset.sum_le_sum
        intro i _
        rw [abs_mul]
        exact mul_le_mul ((hmodes j).1 i) (hclose i) (abs_nonneg _) hB
      _ = _ := by simp
  have hlt : |(n : ℝ)| < 1 := by
    rw [hmodel]
    apply (abs_add_le _ _).trans_lt ((add_le_add ?_ herror).trans_lt hsmall)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hmodes j).2 (abs_nonneg t)
  have hInt : |n| < 1 := by
    exact_mod_cast hlt
  exact Int.abs_lt_one_iff.mp hInt

theorem clock_phase_error_of_model_close {r : ℕ}
    (u v x : Fin r → ℝ) (ref i : Fin r)
    {c ε M : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hu : ∀ j, c ≤ u j) (hv : ∀ j, c ≤ v j)
    (hdiff : ∀ j, |v j - u j| ≤ ε) (hx : ∀ j, |x j| ≤ M) :
    |(x i / u i - x ref / u ref) - (x i / v i - x ref / v ref)| ≤
      2 * (M * ε / c ^ 2) := by
  have hsingle (j : Fin r) : |x j / u j - x j / v j| ≤ M * ε / c ^ 2 := by
    have hposU := hc.trans_le (hu j)
    have hposV := hc.trans_le (hv j)
    rw [show x j / u j - x j / v j = x j * (v j - u j) / (u j * v j) by
      field_simp]
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hposU hposV)]
    exact div_le_div₀ (mul_nonneg hM hε)
      (mul_le_mul (hx j) (hdiff j) (abs_nonneg _) hM) (by positivity)
      (by simpa only [pow_two] using mul_le_mul (hu j) (hv j) hc.le hposU.le)
  have heq : (x i / u i - x ref / u ref) - (x i / v i - x ref / v ref) =
      (x i / u i - x i / v i) - (x ref / u ref - x ref / v ref) := by ring
  rw [heq]
  exact (abs_sub _ _).trans ((add_le_add (hsingle i) (hsingle ref)).trans_eq (by ring))

theorem small_integer_clock_tuple_mem_meshKernel {r m : ℕ}
    (A : Matrix (Fin m) (Fin r) ℤ) (v : Fin r → ℝ) (x : Fin r → ℤ) (t : ℝ)
    {B E ε : ℝ} (hB : 0 ≤ B)
    (hmodes : ∀ j, spectralMode v B E (A.row j))
    (hclose : ∀ i, |(x i : ℝ) - t * v i| ≤ ε)
    (hsmall : |t| * E + (r : ℝ) * (B * ε) < 1) :
    integerEuclideanCast r x ∈ meshModeKernel A := by
  have hzero := small_integer_clock_modes_vanish A.row v x t hB hmodes hclose hsmall
  have hA : A *ᵥ x = 0 := by
    funext j
    exact hzero j
  have hreal := (integer_matrix_kernel_cast A x).mp hA
  apply (mem_meshModeKernel A _).mpr
  intro j
  exact congrFun hreal j

end Erdos269Proof

end

/- Inlined local module MainFilterPhysical. -/
section
variable [witnessLatticeDiscrete : ∀ {ι : Type} [Fintype ι] (W : Submodule ℝ (EuclideanSpace ℝ ι)),
    DiscreteTopology (Erdos269Proof.witnessIntegerLattice W)]
variable [columnSpaceLatticeFull : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ),
    IsZLattice ℝ (Erdos269Proof.witnessIntegerLattice (Erdos269Proof.integerColumnSpace A))]





/-! Relative physical phases and their coordinates on the spectral model. -/
namespace Erdos269Proof

open Matrix

noncomputable def mainModelPhase {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W) (ref i : Fin r) :
    W →L[ℝ] ℝ :=
  ((u : EuclideanSpace ℝ (Fin r)) i)⁻¹ • (EuclideanSpace.proj i).comp W.subtypeL -
    meshReferenceTime W u ref

theorem mainModelPhase_apply {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u x : W) (ref i : Fin r) :
    mainModelPhase W u ref i x = ((x : EuclideanSpace ℝ (Fin r)) i) /
      ((u : EuclideanSpace ℝ (Fin r)) i) - meshReferenceTime W u ref x := by
  change ((u : EuclideanSpace ℝ (Fin r)) i)⁻¹ * ((x : EuclideanSpace ℝ (Fin r)) i) - _ = _
  rw [div_eq_mul_inv, mul_comm]
  rfl

theorem mainModelPhase_residual {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u x : W) (ref i : Fin r)
    (hui : ((u : EuclideanSpace ℝ (Fin r)) i) ≠ 0) :
    ((u : EuclideanSpace ℝ (Fin r)) i) * mainModelPhase W u ref i x =
      ((x - (meshReferenceTime W u ref x) • u : W) : EuclideanSpace ℝ (Fin r)) i := by
  rw [mainModelPhase_apply]
  change ((u : EuclideanSpace ℝ (Fin r)) i) *
      (((x : EuclideanSpace ℝ (Fin r)) i) / ((u : EuclideanSpace ℝ (Fin r)) i) -
        meshReferenceTime W u ref x) =
    ((x : EuclideanSpace ℝ (Fin r)) i) -
      meshReferenceTime W u ref x * ((u : EuclideanSpace ℝ (Fin r)) i)
  field_simp

theorem mainModelPhase_on_direction {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u : W) (ref i : Fin r)
    (hui : ((u : EuclideanSpace ℝ (Fin r)) i) ≠ 0)
    (hut : meshReferenceTime W u ref u = 1) : mainModelPhase W u ref i u = 0 := by
  rw [mainModelPhase_apply, div_self hui, hut, sub_self]

theorem mainModelPhase_separates {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u x : W) (ref : Fin r)
    (hui : ∀ i, ((u : EuclideanSpace ℝ (Fin r)) i) ≠ 0)
    (ht : meshReferenceTime W u ref x = 0)
    (hx : ∀ i, mainModelPhase W u ref i x = 0) : x = 0 := by
  apply Subtype.ext
  ext i
  have h := mainModelPhase_residual W u x ref i (hui i)
  rw [hx, mul_zero, ht, zero_smul, sub_zero] at h
  exact h.symm

theorem main_spectral_basis_time_phase_bound {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u x : W) (ref : Fin r)
    (hut : meshReferenceTime W u ref u = 1) {T P c δ : ℝ}
    (hT : 0 < T) (hP : 0 < P) (hc : 0 < c)
    (hu : ∀ i, c ≤ ((u : EuclideanSpace ℝ (Fin r)) i))
    (hx : ‖meshNormalizedCoordinates (meshReferenceTime W u ref) u hut hT.ne' hP.ne' x‖ ≤ δ) :
    |meshReferenceTime W u ref x| ≤ T * δ ∧
      ∀ i, |mainModelPhase W u ref i x| ≤ P * δ / c := by
  let t := meshReferenceTime W u ref
  let z := meshNormalizedCoordinates t u hut hT.ne' hP.ne' x
  have hzn : ‖z‖ ≤ δ := hx
  have hzfst := (WithLp.norm_fst_le ℝ z).trans hzn
  have hzsnd := (WithLp.norm_snd_le ℝ z).trans hzn
  have hf : ‖z.fst‖ = |t x| / T := by
    rw [show z.fst = T⁻¹ * t x from meshNormalizedCoordinates_fst t u hut hT.ne' hP.ne' x,
      Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hT), div_eq_mul_inv, mul_comm]
  have hs : ‖z.snd‖ = ‖x - t x • u‖ / P := by
    change ‖(z.snd : W)‖ = _
    rw [show (z.snd : W) = P⁻¹ • (x - t x • u) from
      meshNormalizedCoordinates_snd t u hut hT.ne' hP.ne' x, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP), div_eq_mul_inv, mul_comm]
  rw [hf, div_le_iff₀ hT, mul_comm δ T] at hzfst
  rw [hs, div_le_iff₀ hP, mul_comm δ P] at hzsnd
  refine ⟨hzfst, ?_⟩
  intro i
  have hupos := hc.trans_le (hu i)
  have hcoord := PiLp.norm_apply_le
    ((x - t x • u : W) : EuclideanSpace ℝ (Fin r)) i
  rw [Real.norm_eq_abs, ← mainModelPhase_residual W u x ref i hupos.ne',
    abs_mul, abs_of_pos hupos] at hcoord
  exact (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans
    ((mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)).trans (hcoord.trans hzsnd)))

theorem main_physical_model_phase_bound {r : ℕ}
    (W : Submodule ℝ (EuclideanSpace ℝ (Fin r))) (u x : W)
    (v : Fin r → ℝ) (z : Fin r → ℤ) (ref : Fin r)
    (hx : (x : EuclideanSpace ℝ (Fin r)) = integerEuclideanCast r z)
    {c ε M : ℝ} (hc : 0 < c) (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hu : ∀ j, c ≤ ((u : EuclideanSpace ℝ (Fin r)) j)) (hv : ∀ j, c ≤ v j)
    (hdiff : ∀ j, |v j - ((u : EuclideanSpace ℝ (Fin r)) j)| ≤ ε)
    (hheight : ∀ j, |(z j : ℝ)| ≤ M) :
    ∀ i, |mainModelPhase W u ref i x - mainClockPhase (fun j => (v j)⁻¹) ref z i| ≤
      2 * (M * ε / c ^ 2) := by
  intro i
  have h := clock_phase_error_of_model_close
    (fun j => ((u : EuclideanSpace ℝ (Fin r)) j)) v (fun j => (z j : ℝ)) ref i
    hc hε hM hu hv hdiff hheight
  rw [mainModelPhase_apply, meshReferenceTime_apply, hx, integerEuclideanCast_apply]
  simpa only [mainClockPhase, div_eq_mul_inv, mul_comm] using h

end Erdos269Proof



end
