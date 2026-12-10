import Mathlib

/-!
# Kloosterman sums: bookkeeping

`DISoft.kl` is literally the Kloosterman sum of the frozen target statement.
We prove: `Nat.gcdA x c` is an inverse of `x` mod `c`; independence of the choice of
inverse and of the set of representatives; the form indexed by `(ZMod c)ˣ`;
symmetry, the value at `c = 1`, the trivial bound, periodicity; the opening as a
bilinear expression in additive characters with the large sieve entry inequality;
and the coset parametrization `(c, d) ↦ (c, d mod c, d div c)`.
-/

namespace DISoft

open Finset

/-- The Kloosterman sum, with literally the body of the target statement. -/
noncomputable def kl : ℕ → ℕ → ℕ → ℂ := fun m n c =>
  ∑ x ∈ (Finset.range c).filter (fun x => Nat.Coprime x c),
    Complex.exp (2 * Real.pi * Complex.I * ((((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ)))

/-- The reduced residues `0 ≤ x < c`, `gcd(x, c) = 1`. -/
def klRes (c : ℕ) : Finset ℕ := (Finset.range c).filter (fun x => Nat.Coprime x c)

/-- `klPsi c a = e(a / c)` for an integer `a`. -/
noncomputable def klPsi (c : ℕ) (a : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) / (c : ℂ)))

/-- The additive character `e(t) = exp(2 π i t)`. -/
noncomputable def klE (t : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * t)

/-- `e(z / c)` for a residue `z : ZMod c`, via its canonical representative. -/
noncomputable def klPsiZ (c : ℕ) (z : ZMod c) : ℂ := klPsi c (z.val : ℤ)

theorem mem_klS {c x : ℕ} : x ∈ klRes c ↔ x < c ∧ Nat.Coprime x c := by
  simp [klRes]

theorem kl_eq_psi (m n c : ℕ) :
    kl m n c = ∑ x ∈ klRes c, klPsi c ((m : ℤ) * (x : ℤ) + (n : ℤ) * Nat.gcdA x c) := rfl

/-! ## 1. `Nat.gcdA x c` is an inverse of `x` modulo `c` -/

theorem gcdA_mul_modEq_one {x c : ℕ} (h : Nat.Coprime x c) :
    ((x : ℤ) * Nat.gcdA x c) ≡ 1 [ZMOD c] := by
  have hb := Nat.gcd_eq_gcd_ab x c
  rw [Nat.Coprime.gcd_eq_one h, Nat.cast_one] at hb
  rw [Int.modEq_iff_dvd]
  exact ⟨Nat.gcdB x c, by linarith⟩

theorem gcdA_zmod_inv {x c : ℕ} (h : Nat.Coprime x c) :
    ((x : ZMod c) * ((Nat.gcdA x c : ℤ) : ZMod c)) = 1 := by
  have := (ZMod.intCast_eq_intCast_iff _ _ c).mpr (gcdA_mul_modEq_one h)
  push_cast at this
  exact this

/-! ## Basic facts on `klPsi` -/

theorem klPsi_congr {c : ℕ} {a b : ℤ} (h : a ≡ b [ZMOD c]) : klPsi c a = klPsi c b := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc
    have : a = b := by simpa [Int.ModEq] using h
    rw [this]
  obtain ⟨k, hk⟩ := Int.modEq_iff_dvd.mp h
  have hb : b = a + (c : ℤ) * k := by linarith
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc
  have key : 2 * Real.pi * Complex.I * ((b : ℂ) / (c : ℂ)) =
      2 * Real.pi * Complex.I * ((a : ℂ) / (c : ℂ)) + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hb]; push_cast; field_simp
  unfold klPsi
  rw [key, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

theorem klPsi_congr_zmod {c : ℕ} {a b : ℤ} (h : (a : ZMod c) = (b : ZMod c)) :
    klPsi c a = klPsi c b :=
  klPsi_congr ((ZMod.intCast_eq_intCast_iff a b c).mp h)

theorem klPsi_eq_psiZ {c : ℕ} (hc : c ≠ 0) (a : ℤ) : klPsi c a = klPsiZ c (a : ZMod c) := by
  have : NeZero c := ⟨hc⟩
  unfold klPsiZ
  apply klPsi_congr_zmod
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem norm_klPsi (c : ℕ) (a : ℤ) : ‖klPsi c a‖ = 1 := by
  unfold klPsi
  have : 2 * Real.pi * Complex.I * ((a : ℂ) / (c : ℂ)) =
      (((2 * Real.pi * ((a : ℝ) / (c : ℝ)) : ℝ)) : ℂ) * Complex.I := by
    push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

/-! ## 3. Symmetry, `c = 1`, trivial bound, periodicity -/

theorem kl_one (m n : ℕ) : kl m n 1 = 1 := by
  rw [kl_eq_psi]
  have hS : klRes 1 = {0} := by decide
  rw [hS, Finset.sum_singleton]
  rw [klPsi_congr (b := 0) (by rw [Nat.cast_one]; exact Int.modEq_one)]
  simp [klPsi]

theorem norm_kl_le (m n c : ℕ) : ‖kl m n c‖ ≤ c := by
  rw [kl_eq_psi]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_klPsi, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range c).le

theorem kl_congr_left {m m' : ℕ} (n c : ℕ) (h : m ≡ m' [MOD c]) : kl m n c = kl m' n c := by
  rw [kl_eq_psi, kl_eq_psi]
  refine Finset.sum_congr rfl fun x _ => klPsi_congr ?_
  have h' : (m : ℤ) ≡ m' [ZMOD c] := Int.natCast_modEq_iff.mpr h
  exact (h'.mul_right _).add_right _

theorem kl_congr_right (m : ℕ) {n n' : ℕ} (c : ℕ) (h : n ≡ n' [MOD c]) : kl m n c = kl m n' c := by
  rw [kl_eq_psi, kl_eq_psi]
  refine Finset.sum_congr rfl fun x _ => klPsi_congr ?_
  have h' : (n : ℤ) ≡ n' [ZMOD c] := Int.natCast_modEq_iff.mpr h
  exact (h'.mul_right _).add_left _

theorem kl_add_left (m n c : ℕ) : kl (m + c) n c = kl m n c :=
  kl_congr_left n c (by simp [Nat.ModEq])

theorem kl_add_right (m n c : ℕ) : kl m (n + c) c = kl m n c :=
  kl_congr_right m c (by simp [Nat.ModEq])

/-! ## 2. Standard forms -/

/-- Any inverse may replace `Nat.gcdA · c`. -/
theorem kl_eq_sum_inv (m n c : ℕ) (inv : ℕ → ℤ)
    (hinv : ∀ x, Nat.Coprime x c → ((x : ℤ) * inv x) ≡ 1 [ZMOD c]) :
    kl m n c = ∑ x ∈ klRes c, klPsi c ((m : ℤ) * (x : ℤ) + (n : ℤ) * inv x) := by
  rw [kl_eq_psi]
  refine Finset.sum_congr rfl fun x hx => klPsi_congr_zmod ?_
  have hx' := (mem_klS.mp hx).2
  have hA := gcdA_zmod_inv hx'
  have hI : ((x : ZMod c) * ((inv x : ℤ) : ZMod c)) = 1 := by
    have := (ZMod.intCast_eq_intCast_iff _ _ c).mpr (hinv x hx')
    push_cast at this
    exact this
  have hAI : ((Nat.gcdA x c : ℤ) : ZMod c) = ((inv x : ℤ) : ZMod c) := by
    calc ((Nat.gcdA x c : ℤ) : ZMod c)
        = ((Nat.gcdA x c : ℤ) : ZMod c) * ((x : ZMod c) * ((inv x : ℤ) : ZMod c)) := by
          rw [hI, mul_one]
      _ = ((x : ZMod c) * ((Nat.gcdA x c : ℤ) : ZMod c)) * ((inv x : ℤ) : ZMod c) := by ring
      _ = ((inv x : ℤ) : ZMod c) := by rw [hA, one_mul]
  push_cast
  rw [hAI]

/-- The form indexed by the units of `ZMod c`. -/
theorem kl_eq_sum_units (m n c : ℕ) [NeZero c] :
    kl m n c = ∑ u : (ZMod c)ˣ,
      klPsiZ c ((m : ZMod c) * (u : ZMod c) + (n : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) := by
  have hc : c ≠ 0 := NeZero.ne c
  rw [kl_eq_psi]
  refine Finset.sum_bij' (fun x hx => ZMod.unitOfCoprime x (mem_klS.mp hx).2)
    (fun u _ => (u : ZMod c).val) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro u _
    exact mem_klS.mpr ⟨ZMod.val_lt _, ZMod.val_coe_unit_coprime u⟩
  · intro x hx
    rw [ZMod.coe_unitOfCoprime, ZMod.val_natCast, Nat.mod_eq_of_lt (mem_klS.mp hx).1]
  · intro u _
    ext
    rw [ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]
  · intro x hx
    rw [klPsi_eq_psiZ hc]
    congr 1
    have hA := gcdA_zmod_inv (mem_klS.mp hx).2
    have hU : ((Nat.gcdA x c : ℤ) : ZMod c) =
        (((ZMod.unitOfCoprime x (mem_klS.mp hx).2)⁻¹ : (ZMod c)ˣ) : ZMod c) := by
      apply Units.eq_inv_of_mul_eq_one_left
      rw [ZMod.coe_unitOfCoprime]
      exact hA
    push_cast
    rw [hU, ZMod.coe_unitOfCoprime]

/-- Any complete set `T` of representatives of the reduced residues, with any inverses. -/
theorem kl_eq_sum_reps (m n c : ℕ) [NeZero c] (T : Finset ℤ)
    (hT : Set.BijOn (fun d : ℤ => (d : ZMod c)) (T : Set ℤ) {z | IsUnit z})
    (inv : ℤ → ℤ) (hinv : ∀ d ∈ T, (d * inv d) ≡ 1 [ZMOD c]) :
    kl m n c = ∑ d ∈ T, klPsi c ((m : ℤ) * d + (n : ℤ) * inv d) := by
  have hc : c ≠ 0 := NeZero.ne c
  rw [kl_eq_sum_units m n c]
  symm
  refine Finset.sum_bij (fun d hd => (hT.mapsTo (Finset.mem_coe.mpr hd)).unit)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · intro d₁ h₁ d₂ h₂ h
    have h' := congrArg (fun u : (ZMod c)ˣ => (u : ZMod c)) h
    simp only [IsUnit.unit_spec] at h'
    exact hT.injOn (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) h'
  · intro u _
    obtain ⟨d, hd, hdu⟩ := hT.surjOn (show (u : ZMod c) ∈ {z : ZMod c | IsUnit z} from u.isUnit)
    refine ⟨d, Finset.mem_coe.mp hd, ?_⟩
    ext
    simp only [IsUnit.unit_spec]
    exact hdu
  · intro d hd
    rw [klPsi_eq_psiZ hc]
    congr 1
    have hI : ((d : ZMod c) * ((inv d : ℤ) : ZMod c)) = 1 := by
      have := (ZMod.intCast_eq_intCast_iff _ _ c).mpr (hinv d hd)
      push_cast at this
      exact this
    have hU : ((inv d : ℤ) : ZMod c) =
        (((hT.mapsTo (Finset.mem_coe.mpr hd)).unit⁻¹ : (ZMod c)ˣ) : ZMod c) := by
      apply Units.eq_inv_of_mul_eq_one_left
      simp only [IsUnit.unit_spec]
      exact hI
    push_cast
    rw [hU]
    simp only [IsUnit.unit_spec]

/-- Symmetry. -/
theorem kl_comm (m n c : ℕ) : kl m n c = kl n m c := by
  rcases eq_or_ne c 0 with hc | hc
  · subst hc; simp [kl]
  have : NeZero c := ⟨hc⟩
  rw [kl_eq_sum_units m n c, kl_eq_sum_units n m c]
  refine Fintype.sum_equiv (MulEquiv.inv (ZMod c)ˣ).toEquiv _ _ fun u => ?_
  simp only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, MulEquiv.inv_apply, inv_inv]
  congr 1
  ring

/-! ## 4. Opening as a bilinear expression in additive characters -/

theorem kl_open_sum (m n c : ℕ) :
    kl m n c = ∑ x ∈ klRes c, klE ((m : ℂ) * (x : ℂ) / (c : ℂ)) *
      klE ((n : ℂ) * ((Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ)) := by
  rw [kl_eq_psi]
  refine Finset.sum_congr rfl fun x _ => ?_
  unfold klPsi klE
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Entry point for the large sieve. -/
theorem norm_bilinear_kl_le (s t : Finset ℕ) (a b : ℕ → ℂ) (c : ℕ) :
    ‖∑ m ∈ s, ∑ n ∈ t, a m * b n * kl m n c‖ ≤
      ∑ x ∈ klRes c, ‖∑ m ∈ s, a m * klE ((m : ℂ) * (x : ℂ) / (c : ℂ))‖ *
        ‖∑ n ∈ t, b n * klE ((n : ℂ) * ((Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ))‖ := by
  set F : ℕ → ℕ → ℂ := fun m x => klE ((m : ℂ) * (x : ℂ) / (c : ℂ)) with hF
  set G : ℕ → ℕ → ℂ := fun n x => klE ((n : ℂ) * ((Nat.gcdA x c : ℤ) : ℂ) / (c : ℂ)) with hG
  have key : ∑ m ∈ s, ∑ n ∈ t, a m * b n * kl m n c =
      ∑ x ∈ klRes c, (∑ m ∈ s, a m * F m x) * (∑ n ∈ t, b n * G n x) := by
    calc ∑ m ∈ s, ∑ n ∈ t, a m * b n * kl m n c
        = ∑ m ∈ s, ∑ n ∈ t, ∑ x ∈ klRes c, (a m * F m x) * (b n * G n x) := by
          refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
          rw [kl_open_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun x _ => by simp only [hF, hG]; ring
      _ = ∑ m ∈ s, ∑ x ∈ klRes c, ∑ n ∈ t, (a m * F m x) * (b n * G n x) :=
          Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ x ∈ klRes c, ∑ m ∈ s, ∑ n ∈ t, (a m * F m x) * (b n * G n x) := Finset.sum_comm
      _ = ∑ x ∈ klRes c, (∑ m ∈ s, a m * F m x) * (∑ n ∈ t, b n * G n x) :=
          Finset.sum_congr rfl fun x _ => (Finset.sum_mul_sum _ _ _ _).symm
  rw [key]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun x _ => norm_mul _ _))

/-! ## 5. Coset parametrization -/

/-- Pairs `(c, d)` with `c ≥ 1` and `gcd(c, d) = 1`. -/
abbrev CopPairs : Type := {p : ℕ × ℤ // 1 ≤ p.1 ∧ Int.gcd (p.1 : ℤ) p.2 = 1}

/-- Fibre over `c`: reduced residues `x < c` (empty for `c = 0`; `x = 0` for `c = 1`). -/
abbrev RedRes (c : ℕ) : Type := {x : ℕ // x < c ∧ Nat.Coprime x c}

theorem toNat_emod_cast (d : ℤ) {c : ℕ} (hc : 1 ≤ c) :
    ((Int.toNat (Int.emod d c) : ℕ) : ℤ) = Int.emod d c :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

theorem redRes_of (c : ℕ) (d : ℤ) (hc : 1 ≤ c) (hg : Int.gcd (c : ℤ) d = 1) :
    Int.toNat (Int.emod d c) < c ∧ Nat.Coprime (Int.toNat (Int.emod d c)) c := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have h1 := toNat_emod_cast d hc
  have h2 : Int.emod d c < c := Int.emod_lt_of_pos d hc'
  refine ⟨by omega, ?_⟩
  have : Int.gcd ((Int.toNat (Int.emod d c) : ℕ) : ℤ) (c : ℤ) = 1 := by
    rw [h1]
    change Int.gcd (Int.emod d (c : ℤ)) c = 1
    rw [show Int.emod d (c : ℤ) = HMod.hMod d (c : ℤ) from rfl, Int.gcd_emod, Int.gcd_comm]
    exact hg
  rwa [Int.gcd_natCast_natCast] at this

theorem redRes_back (c x : ℕ) (k : ℤ) (hx : x < c) (hcop : Nat.Coprime x c) :
    1 ≤ c ∧ Int.gcd (c : ℤ) ((x : ℤ) + k * c) = 1 := by
  refine ⟨by omega, ?_⟩
  rw [Int.gcd_add_mul_right_right, Int.gcd_natCast_natCast, Nat.gcd_comm]
  exact hcop

/-- `(c, d) ↦ (c, d mod c, d div c)`, with inverse `(c, x, k) ↦ (c, x + k c)`. -/
def copEquiv : CopPairs ≃ (Σ c : ℕ, RedRes c × ℤ) where
  toFun p := ⟨p.1.1, ⟨Int.toNat (Int.emod p.1.2 p.1.1), redRes_of _ _ p.2.1 p.2.2⟩,
    Int.ediv p.1.2 p.1.1⟩
  invFun q := ⟨(q.1, (q.2.1.1 : ℤ) + q.2.2 * q.1),
    redRes_back q.1 q.2.1.1 q.2.2 q.2.1.2.1 q.2.1.2.2⟩
  left_inv p := by
    obtain ⟨⟨c, d⟩, hc, hg⟩ := p
    apply Subtype.ext
    change (c, ((Int.toNat (Int.emod d c) : ℕ) : ℤ) + Int.ediv d c * c) = (c, d)
    rw [toNat_emod_cast d hc]
    refine Prod.ext rfl ?_
    exact Int.emod_add_ediv_mul d c
  right_inv q := by
    obtain ⟨c, ⟨x, hx, hcop⟩, k⟩ := q
    have hc0 : (c : ℤ) ≠ 0 := by omega
    have e1 : Int.emod ((x : ℤ) + k * c) c = x := by
      change HMod.hMod ((x : ℤ) + k * c) (c : ℤ) = x
      rw [Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (by omega) (by omega)
    have e2 : Int.ediv ((x : ℤ) + k * c) c = k := by
      change HDiv.hDiv ((x : ℤ) + k * c) (c : ℤ) = k
      rw [Int.add_mul_ediv_right _ _ hc0, Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add]
    refine Sigma.ext rfl (heq_of_eq ?_)
    refine Prod.ext (Subtype.ext ?_) e2
    change Int.toNat (Int.emod ((x : ℤ) + k * c) c) = x
    rw [e1]
    rfl

@[simp] theorem copEquiv_symm_apply (q : Σ c : ℕ, RedRes c × ℤ) :
    (copEquiv.symm q).1 = (q.1, (q.2.1.1 : ℤ) + q.2.2 * q.1) := rfl

/-- Reindexing over the coset parametrization (no summability needed). -/
theorem tsum_copPairs_eq {E : Type*} [AddCommMonoid E] [TopologicalSpace E] (F : ℕ → ℤ → E) :
    ∑' p : CopPairs, F p.1.1 p.1.2 =
      ∑' q : (Σ c : ℕ, RedRes c × ℤ), F q.1 ((q.2.1.1 : ℤ) + q.2.2 * q.1) := by
  rw [← copEquiv.symm.tsum_eq]
  rfl

/-- `∑_{(c,d)=1, c ≥ 1} F(c, d) = ∑_c ∑_{x < c coprime, k ∈ ℤ} F(c, x + k c)` for summable `F`. -/
theorem tsum_copPairs_eq_nested (F : ℕ → ℤ → ℂ)
    (hF : Summable (fun p : CopPairs => F p.1.1 p.1.2)) :
    ∑' p : CopPairs, F p.1.1 p.1.2 =
      ∑' c : ℕ, ∑' y : RedRes c × ℤ, F c ((y.1.1 : ℤ) + y.2 * c) := by
  rw [tsum_copPairs_eq]
  have hs : Summable (fun q : (Σ c : ℕ, RedRes c × ℤ) => F q.1 ((q.2.1.1 : ℤ) + q.2.2 * q.1)) := by
    exact (copEquiv.symm.summable_iff (f := fun p : CopPairs => F p.1.1 p.1.2)).mpr hF
  exact hs.tsum_sigma

end DISoft
