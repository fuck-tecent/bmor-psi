import Mathlib
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersionCleanDiagFI
import Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4.TypeIIDispersion2DPoissonCoreFI

/-!
# Type II Dispersion S0/S1 Core: CRT Local Densities, Smooth Polar Sandwich, and Lipschitz Bounds

Provides the self-contained local CRT arithmetic and continuous polar sandwich machinery used by
`TypeIIDispersionS01FI` to prove `bonf_offdiag_S0_S1_main_error_bound`:

1. **CRT Local Densities (`validWModQ`, `card_validWModQ_eq`, `sum_countB1ModQ_odd_eq`)**:
   For `Q = (8 * 4^k) * ∏_{p ∈ relPrimesS0 P₀ S z₁ z₂} p`, characterizes the valid residue classes
   `w mod Q` for `subPairS0` and `subPairS1`, proves `|validWModQ| / Q^2 = (|validWMod2 k 3 z₁ z₂| / (8 * 4^k)^2) * oddLocalDensityS0 P₀ S z₁ z₂`,
   and proves the exact `S₁` quadratic-residue average identity
   `(∑_{b₀ < Q, Odd b₀} countB1ModQ P₀ k S z₁ z₂ b₀) / Q^2 = (4 * 4^k) * (|validWMod2 k 3 z₁ z₂| / (8 * 4^k)^2) * oddLocalDensityS0 P₀ S z₁ z₂`.
2. **Smooth Polar Sandwich Kernel (`smoothKernel`)**:
   Global continuous, compactly supported, globally Lipschitz upper and lower smooth approximations
   to the sharp angular weight in `subPairS0` and `subPairS1`, with explicit Lipschitz bound
   `L_K = C / (η * δ_ang^2 * M₀ * √D₀)`, exact polar evaluation `integral_smoothKernel_eq_polar`,
   and angular sandwich gap `≤ 64 * (η / δ_ang) * √(M₁ / D₀)`.
-/

namespace Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4

open scoped BigOperators Classical

/-! ### Section 1: CRT Residue Classes and Exact Local Density Identities -/

/-- Set of odd primes relevant to the `S₀` / `S₁` local density for subset `S` and pair `(z₁, z₂)`. -/
def relPrimesS0 (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : Finset ℕ :=
  S ∪ ((z₁.norm.natAbs * z₂.norm.natAbs).primeFactors.filter (fun p => Odd p ∧ p ≤ P₀))

/-- Product of all odd primes in `relPrimesS0 P₀ S z₁ z₂`. -/
def oddModS0 (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : ℕ :=
  ∏ p ∈ relPrimesS0 P₀ S z₁ z₂, p

/-- Full CRT modulus `Q = (8 * 4^k) * oddModS0 P₀ S z₁ z₂`. -/
def fullModS0 (P₀ k : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : ℕ :=
  (8 * 4 ^ k) * oddModS0 P₀ S z₁ z₂

/-- Local validity predicate at a single odd prime `p` for `(u, v) : ℤ × ℤ`. -/
def validAtPrimeS0 (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) (u v : ℤ) : Prop :=
  (p ∈ S → (p : ℤ) ∣ u ∧ (p : ℤ) ∣ v) ∧
  (p ≤ P₀ →
    (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ (p : ℤ) ∣ (u * z₁.im + v * z₁.re)) ∧
    (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ (p : ℤ) ∣ (u * z₂.im + v * z₂.re)))

/-- Valid residue classes `(u, v) ∈ [0, Q) × [0, Q)` for `subPairS0` and `subPairS1`. -/
noncomputable def validWModQ (P₀ k : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) : Finset (ℕ × ℕ) :=
  let Q := fullModS0 P₀ k S z₁ z₂
  let Q₂ : ℤ := 8 * (4 ^ k : ℤ)
  (Finset.range Q ×ˢ Finset.range Q).filter (fun uv =>
    ((uv.1 % 4 = 1 ∧ uv.2 % 4 = 0) ∨ (uv.1 % 4 = 3 ∧ uv.2 % 4 = 2)) ∧
    (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % Q₂ = (4 ^ k : ℤ)) ∧
    (((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) % Q₂ = (4 ^ k : ℤ)) ∧
    ∀ p ∈ relPrimesS0 P₀ S z₁ z₂, validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ))

/-- For a residue `b₀ : ℕ`, count of `(u, v) ∈ validWModQ` with `4^k * b₀^2 ≡ u z₁.im + v z₁.re (mod Q)`. -/
noncomputable def countB1ModQ (P₀ k : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) (b₀ : ℕ) : ℕ :=
  let Q := fullModS0 P₀ k S z₁ z₂
  ((validWModQ P₀ k S z₁ z₂).filter (fun uv =>
    ((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) % (Q : ℤ) =
    ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ))).card

lemma relPrimesS0_spec {P₀ r : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {z₁ z₂ : GaussianInt} {p : ℕ} (hp : p ∈ relPrimesS0 P₀ S z₁ z₂) :
    p.Prime ∧ Odd p ∧ p ≤ P₀ := by
  unfold relPrimesS0 at hp
  rcases Finset.mem_union.mp hp with hpS | hpZ
  · rcases Finset.mem_biUnion.mp hS with ⟨_, _, hSp⟩
    have hpP := (Finset.mem_powersetCard.mp hSp).1 hpS
    rcases Finset.mem_filter.mp hpP with ⟨hIcc, hpr⟩
    rcases Finset.mem_Icc.mp hIcc with ⟨h3, hle⟩
    exact ⟨hpr, hpr.odd_of_ne_two (by omega), hle⟩
  · rcases Finset.mem_filter.mp hpZ with ⟨hpf, hodd, hle⟩
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hodd, hle⟩

lemma oddModS0_odd_pos {P₀ r : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    (z₁ z₂ : GaussianInt) :
    Odd (oddModS0 P₀ S z₁ z₂) ∧ 1 ≤ oddModS0 P₀ S z₁ z₂ := by
  unfold oddModS0
  have hodd : Odd (∏ p ∈ relPrimesS0 P₀ S z₁ z₂, p) := by
    refine Finset.prod_induction (p := Odd) _ (fun a b ha hb => ha.mul hb) odd_one ?_
    intro p hp
    exact (relPrimesS0_spec hS hp).2.1
  exact ⟨hodd, hodd.pos⟩

lemma coprime_pow2_oddModS0 {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    (z₁ z₂ : GaussianInt) :
    Nat.Coprime (8 * 4 ^ k) (oddModS0 P₀ S z₁ z₂) := by
  have h2 : 8 * 4 ^ k = 2 ^ (2 * k + 3) := by
    rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, pow_add, show 2 ^ 3 = 8 by norm_num]; ring
  rw [h2]
  exact Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr
    (by
      intro hd
      have hodd := (oddModS0_odd_pos hS z₁ z₂).1
      rcases hodd with ⟨m, hm⟩
      rcases hd with ⟨t, ht⟩
      omega))

lemma fullModS0_pos {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    (z₁ z₂ : GaussianInt) :
    1 ≤ fullModS0 P₀ k S z₁ z₂ := by
  unfold fullModS0
  have h1 : 1 ≤ 8 * 4 ^ k := Nat.mul_pos (by norm_num) (pow_pos (by norm_num) k)
  have h2 := (oddModS0_odd_pos hS z₁ z₂).2
  exact Nat.mul_le_mul h1 h2

lemma isPrimary_iff_mod4 (w : GaussianInt) :
    IsPrimary w ↔
      ((w.re % 4 = 1 ∧ w.im % 4 = 0) ∨ (w.re % 4 = 3 ∧ w.im % 4 = 2)) := by
  unfold IsPrimary
  omega

/-- Exact arithmetic equivalence between `w` satisfying the congruence conditions of `subPairS0`
and `((w.re % Q).toNat, (w.im % Q).toNat) ∈ validWModQ P₀ k S z₁ z₂`. -/
lemma mem_validWModQ_iff {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {z₁ z₂ : GaussianInt} (hz₁_ne : z₁.norm ≠ 0) (hz₂_ne : z₂.norm ≠ 0) (w : GaussianInt) :
    (IsPrimary w ∧ bonfDvd S w ∧
      (w * z₁).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) ∧
      (w * z₂).im % (8 * (4 ^ k : ℤ)) = (4 ^ k : ℤ) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ P₀ → ¬ ((p : ℤ) ∣ z₁.norm ∧ (p : ℤ) ∣ (w * z₁).im)) ∧
      (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ P₀ → ¬ ((p : ℤ) ∣ z₂.norm ∧ (p : ℤ) ∣ (w * z₂).im))) ↔
    ((w.re % (fullModS0 P₀ k S z₁ z₂ : ℤ)).toNat,
     (w.im % (fullModS0 P₀ k S z₁ z₂ : ℤ)).toNat) ∈ validWModQ P₀ k S z₁ z₂ := by
  set Q := fullModS0 P₀ k S z₁ z₂
  have hQ_pos : 0 < Q := fullModS0_pos hS z₁ z₂
  have hQZ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
  set u : ℕ := (w.re % (Q : ℤ)).toNat
  set v : ℕ := (w.im % (Q : ℤ)).toNat
  have hu_eq : (u : ℤ) = w.re % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ_pos.ne')
  have hv_eq : (v : ℤ) = w.im % (Q : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ hQZ_pos.ne')
  have hu_lt : u < Q := by
    have : (u : ℤ) < (Q : ℤ) := by rw [hu_eq]; exact Int.emod_lt_of_pos _ hQZ_pos
    exact_mod_cast this
  have hv_lt : v < Q := by
    have : (v : ℤ) < (Q : ℤ) := by rw [hv_eq]; exact Int.emod_lt_of_pos _ hQZ_pos
    exact_mod_cast this
  have hQ2_dvd : (8 * (4 ^ k : ℤ)) ∣ (Q : ℤ) := by
    dsimp only [Q, fullModS0]; push_cast; exact dvd_mul_right _ _
  have h4_dvd : (4 : ℤ) ∣ (Q : ℤ) := dvd_trans ⟨2 * (4 ^ k : ℤ), by ring⟩ hQ2_dvd
  have hmod4_u : ((u % 4 : ℕ) : ℤ) = w.re % 4 := by
    rw [Int.natCast_emod, hu_eq]; exact Int.emod_emod_of_dvd _ h4_dvd
  have hmod4_v : ((v % 4 : ℕ) : ℤ) = w.im % 4 := by
    rw [Int.natCast_emod, hv_eq]; exact Int.emod_emod_of_dvd _ h4_dvd
  have hprim_iff : IsPrimary w ↔ ((u % 4 = 1 ∧ v % 4 = 0) ∨ (u % 4 = 3 ∧ v % 4 = 2)) := by
    rw [isPrimary_iff_mod4, ← hmod4_u, ← hmod4_v]
    omega
  have him_mod_Q2 : ∀ z : GaussianInt,
      ((u : ℤ) * z.im + (v : ℤ) * z.re) % (8 * (4 ^ k : ℤ)) = (w * z).im % (8 * (4 ^ k : ℤ)) := by
    intro z
    rw [gmul_im, hu_eq, hv_eq]
    have h1 : w.re % (Q : ℤ) ≡ w.re [ZMOD (8 * (4 ^ k : ℤ))] := by
      change (w.re % (Q : ℤ)) % (8 * (4 ^ k : ℤ)) = w.re % (8 * (4 ^ k : ℤ))
      exact Int.emod_emod_of_dvd _ hQ2_dvd
    have h2 : w.im % (Q : ℤ) ≡ w.im [ZMOD (8 * (4 ^ k : ℤ))] := by
      change (w.im % (Q : ℤ)) % (8 * (4 ^ k : ℤ)) = w.im % (8 * (4 ^ k : ℤ))
      exact Int.emod_emod_of_dvd _ hQ2_dvd
    exact (h1.mul_right z.im).add (h2.mul_right z.re)
  have hp_dvd_Q : ∀ p ∈ relPrimesS0 P₀ S z₁ z₂, (p : ℤ) ∣ (Q : ℤ) := by
    intro p hp
    have hd : p ∣ oddModS0 P₀ S z₁ z₂ := Finset.dvd_prod_of_mem _ hp
    have hd2 : p ∣ Q := dvd_mul_of_dvd_right hd _
    exact_mod_cast hd2
  have hdvd_u_iff : ∀ p ∈ relPrimesS0 P₀ S z₁ z₂, (p : ℤ) ∣ (u : ℤ) ↔ (p : ℤ) ∣ w.re := by
    intro p hp
    rw [hu_eq, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ (hp_dvd_Q p hp)]
  have hdvd_v_iff : ∀ p ∈ relPrimesS0 P₀ S z₁ z₂, (p : ℤ) ∣ (v : ℤ) ↔ (p : ℤ) ∣ w.im := by
    intro p hp
    rw [hv_eq, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ (hp_dvd_Q p hp)]
  have hdvd_im_iff : ∀ p ∈ relPrimesS0 P₀ S z₁ z₂, ∀ z : GaussianInt,
      (p : ℤ) ∣ ((u : ℤ) * z.im + (v : ℤ) * z.re) ↔ (p : ℤ) ∣ (w * z).im := by
    intro p hp z
    rw [gmul_im, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
    have h1 : (u : ℤ) ≡ w.re [ZMOD (p : ℤ)] := by
      change (u : ℤ) % (p : ℤ) = w.re % (p : ℤ)
      rw [hu_eq, Int.emod_emod_of_dvd _ (hp_dvd_Q p hp)]
    have h2 : (v : ℤ) ≡ w.im [ZMOD (p : ℤ)] := by
      change (v : ℤ) % (p : ℤ) = w.im % (p : ℤ)
      rw [hv_eq, Int.emod_emod_of_dvd _ (hp_dvd_Q p hp)]
    have hcon := (h1.mul_right z.im).add (h2.mul_right z.re)
    change ((u : ℤ) * z.im + (v : ℤ) * z.re) % (p : ℤ) = (w.re * z.im + w.im * z.re) % (p : ℤ) at hcon
    rw [hcon]
  unfold validWModQ
  rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  constructor
  · rintro ⟨hprim, hbonf, him1, him2, hcl1, hcl2⟩
    refine ⟨⟨hu_lt, hv_lt⟩, hprim_iff.mp hprim, by rw [him_mod_Q2]; exact him1,
      by rw [him_mod_Q2]; exact him2, fun p hp => ?_⟩
    have hps := relPrimesS0_spec hS hp
    refine ⟨fun hpS => ⟨(hdvd_u_iff p hp).mpr (hbonf p hpS).1, (hdvd_v_iff p hp).mpr (hbonf p hpS).2⟩,
      fun hle => ⟨?_, ?_⟩⟩
    · by_cases hdn : (p : ℤ) ∣ z₁.norm
      · right; rw [hdvd_im_iff p hp z₁]
        exact fun him => hcl1 p hps.1 (by rcases hps.2.1 with ⟨m, hm⟩; omega) hle ⟨hdn, him⟩
      · exact Or.inl hdn
    · by_cases hdn : (p : ℤ) ∣ z₂.norm
      · right; rw [hdvd_im_iff p hp z₂]
        exact fun him => hcl2 p hps.1 (by rcases hps.2.1 with ⟨m, hm⟩; omega) hle ⟨hdn, him⟩
      · exact Or.inl hdn
  · rintro ⟨_, hprim, him1, him2, hall⟩
    refine ⟨hprim_iff.mpr hprim, ?_, by rw [← him_mod_Q2]; exact him1, by rw [← him_mod_Q2]; exact him2, ?_, ?_⟩
    · intro p hpS
      have hp : p ∈ relPrimesS0 P₀ S z₁ z₂ := Finset.mem_union_left _ hpS
      have h1 := (hall p hp).1 hpS
      exact ⟨(hdvd_u_iff p hp).mp h1.1, (hdvd_v_iff p hp).mp h1.2⟩
    · intro p hpr hp2 hle ⟨hdn, hdim⟩
      have hp_odd : Odd p := hpr.odd_of_ne_two hp2
      have hp_mem : p ∈ relPrimesS0 P₀ S z₁ z₂ := by
        apply Finset.mem_union_right
        rw [Finset.mem_filter]
        refine ⟨Nat.mem_primeFactors.mpr ⟨hpr, ?_, by positivity⟩, hp_odd, hle⟩
        have h1 : p ∣ z₁.norm.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdn)
        exact dvd_mul_of_dvd_left h1 _
      rcases (hall p hp_mem).2 hle |>.1 with hndn | hndim
      · exact hndn hdn
      · exact hndim ((hdvd_im_iff p hp_mem z₁).mpr hdim)
    · intro p hpr hp2 hle ⟨hdn, hdim⟩
      have hp_odd : Odd p := hpr.odd_of_ne_two hp2
      have hp_mem : p ∈ relPrimesS0 P₀ S z₁ z₂ := by
        apply Finset.mem_union_right
        rw [Finset.mem_filter]
        refine ⟨Nat.mem_primeFactors.mpr ⟨hpr, ?_, by positivity⟩, hp_odd, hle⟩
        have h1 : p ∣ z₂.norm.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdn)
        exact dvd_mul_of_dvd_right h1 _
      rcases (hall p hp_mem).2 hle |>.2 with hndn | hndim
      · exact hndn hdn
      · exact hndim ((hdvd_im_iff p hp_mem z₂).mpr hdim)

/-- Single-prime valid residue set in `range p × range p` for `localS0Factor`. -/
noncomputable def validModPrimeS0 (P₀ : ℕ) (S : Finset ℕ) (z₁ z₂ : GaussianInt) (p : ℕ) :
    Finset (ℕ × ℕ) :=
  (Finset.range p ×ˢ Finset.range p).filter (fun uv => validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ))

private lemma card_validModPrimeS0_eq {P₀ r : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {z₁ z₂ : GaussianInt} {p : ℕ} (hp : p ∈ relPrimesS0 P₀ S z₁ z₂) :
    ((validModPrimeS0 P₀ S z₁ z₂ p).card : ℝ) = (p : ℝ) ^ 2 * localS0Factor P₀ S z₁ z₂ p := by
  have hps := relPrimesS0_spec hS hp
  have hp_pos : 0 < p := hps.1.pos
  have hp_posR : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  unfold validModPrimeS0 localS0Factor
  by_cases hpS : p ∈ S
  · rw [ite_eq_left_iff.mpr (fun h => absurd hpS h)]
    by_cases hdn : (p : ℤ) ∣ z₁.norm ∨ (p : ℤ) ∣ z₂.norm
    · rw [ite_eq_left_iff.mpr (fun h => absurd hdn h), mul_zero]
      have hemp : ((Finset.range p ×ˢ Finset.range p).filter
          (fun uv => validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ))) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro uv _ hv
        rcases hv.1 hpS with ⟨hdu, hdv⟩
        have him1 : (p : ℤ) ∣ ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) :=
          dvd_add (dvd_mul_of_dvd_left hdu _) (dvd_mul_of_dvd_left hdv _)
        have him2 : (p : ℤ) ∣ ((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) :=
          dvd_add (dvd_mul_of_dvd_left hdu _) (dvd_mul_of_dvd_left hdv _)
        rcases hdn with h1 | h2
        · rcases (hv.2 hps.2.2).1 with hnd | hni
          · exact hnd h1
          · exact hni him1
        · rcases (hv.2 hps.2.2).2 with hnd | hni
          · exact hnd h2
          · exact hni him2
      rw [hemp, Finset.card_empty, Nat.cast_zero]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hdn)]
      push Not at hdn
      have hsing : ((Finset.range p ×ˢ Finset.range p).filter
          (fun uv => validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ))) = {(0, 0)} := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, hv⟩, hval⟩
          rcases hval.1 hpS with ⟨hdu, hdv⟩
          have hu' : p ∣ u := by exact_mod_cast hdu
          have hv' : p ∣ v := by exact_mod_cast hdv
          exact ⟨Nat.eq_zero_of_dvd_of_lt hu' hu, Nat.eq_zero_of_dvd_of_lt hv' hv⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨hp_pos, hp_pos⟩, ⟨fun _ => ⟨dvd_zero _, dvd_zero _⟩, fun _ => ⟨Or.inl hdn.1, Or.inl hdn.2⟩⟩⟩
      rw [hsing, Finset.card_singleton, Nat.cast_one]
      field_simp [hp_posR.ne']
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hpS), ite_eq_left_iff.mpr (fun h => absurd hps.2.2 h)]
    simp only [hp_pos, ↓reduceDIte]
    let _ : NeZero (p ^ 1) := ⟨by positivity⟩
    have hcard_eq : ((Finset.range p ×ˢ Finset.range p).filter
        (fun uv => validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ))).card =
        (Finset.univ.filter (fun w : ZMod (p ^ 1) × ZMod (p ^ 1) =>
          (¬ (p : ℤ) ∣ z₁.norm ∨ ¬ p ∣ (gMulModP p 1 w z₁).2.val) ∧
          (¬ (p : ℤ) ∣ z₂.norm ∨ ¬ p ∣ (gMulModP p 1 w z₂).2.val))).card := by
      refine Finset.card_bij (fun uv _ => ((uv.1 : ZMod (p ^ 1)), (uv.2 : ZMod (p ^ 1)))) ?_ ?_ ?_
      · intro uv huv
        rcases Finset.mem_filter.mp huv with ⟨_, hval⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hiff : ∀ z : GaussianInt,
            p ∣ (gMulModP p 1 ((uv.1 : ZMod (p ^ 1)), (uv.2 : ZMod (p ^ 1))) z).2.val ↔
            (p : ℤ) ∣ ((uv.1 : ℤ) * z.im + (uv.2 : ℤ) * z.re) := by
          intro z
          rw [p_dvd_zmod_val_iff (e := 1) le_rfl]
          unfold gMulModP
          simp only [map_add, map_mul, map_natCast, map_intCast]
          have hcast : ((uv.1 : ZMod p) * (z.im : ZMod p) + (uv.2 : ZMod p) * (z.re : ZMod p)) =
              (((uv.1 : ℤ) * z.im + (uv.2 : ℤ) * z.re : ℤ) : ZMod p) := by push_cast; rfl
          rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        rcases hval.2 hps.2.2 with ⟨h1, h2⟩
        exact ⟨h1.imp id (fun h => by rwa [hiff z₁]), h2.imp id (fun h => by rwa [hiff z₂])⟩
      · intro uv₁ huv₁ uv₂ huv₂ heq
        rcases Finset.mem_product.mp (Finset.mem_filter.mp huv₁).1 with ⟨hu1, hv1⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp huv₂).1 with ⟨hu2, hv2⟩
        have h1 : ((uv₁.1 : ZMod (p ^ 1))).val = ((uv₂.1 : ZMod (p ^ 1))).val :=
          congrArg ZMod.val (congrArg Prod.fst heq)
        have h2 : ((uv₁.2 : ZMod (p ^ 1))).val = ((uv₂.2 : ZMod (p ^ 1))).val :=
          congrArg ZMod.val (congrArg Prod.snd heq)
        rw [ZMod.val_natCast, ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt (Finset.mem_range.mp hu1),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hu2)] at h1
        rw [ZMod.val_natCast, ZMod.val_natCast, pow_one, Nat.mod_eq_of_lt (Finset.mem_range.mp hv1),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hv2)] at h2
        exact Prod.ext h1 h2
      · intro w hw
        have hfilt := (Finset.mem_filter.mp hw).2
        have hlt1 : w.1.val < p := by simpa [pow_one] using w.1.val_lt
        have hlt2 : w.2.val < p := by simpa [pow_one] using w.2.val_lt
        refine ⟨(w.1.val, w.2.val), ?_, Prod.ext (ZMod.natCast_zmod_val w.1) (ZMod.natCast_zmod_val w.2)⟩
        rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
        refine ⟨⟨hlt1, hlt2⟩, fun h => absurd h hpS, fun _ => ?_⟩
        have hiff : ∀ z : GaussianInt,
            p ∣ (gMulModP p 1 w z).2.val ↔
            (p : ℤ) ∣ ((w.1.val : ℤ) * z.im + (w.2.val : ℤ) * z.re) := by
          intro z
          rw [p_dvd_zmod_val_iff (e := 1) le_rfl]
          unfold gMulModP
          have hw1 : (w.1.val : ZMod (p ^ 1)) = w.1 := ZMod.natCast_zmod_val w.1
          have hw2 : (w.2.val : ZMod (p ^ 1)) = w.2 := ZMod.natCast_zmod_val w.2
          conv_lhs => rw [← hw1, ← hw2]
          simp only [map_add, map_mul, map_natCast, map_intCast]
          have hcast : ((w.1.val : ZMod p) * (z.im : ZMod p) + (w.2.val : ZMod p) * (z.re : ZMod p)) =
              (((w.1.val : ℤ) * z.im + (w.2.val : ℤ) * z.re : ℤ) : ZMod p) := by push_cast; rfl
          rw [hcast, ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨hfilt.1.imp id (fun h => by rwa [← hiff z₁]), hfilt.2.imp id (fun h => by rwa [← hiff z₂])⟩
    rw [hcard_eq]
    field_simp [hp_posR.ne']

/-- Exact single-prime `S₁` quadratic-residue count identity:
for every odd prime `p ∈ relPrimesS0 P₀ S z₁ z₂` and primitive `z₁, z₂`,
`∑ b ∈ range p, #{uv ∈ validModPrimeS0 P₀ S z₁ z₂ p : 4^k * b^2 ≡ u z₁.im + v z₁.re (mod p)} = (validModPrimeS0 P₀ S z₁ z₂ p).card`. -/
private lemma sum_countB1_prime_eq {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {z₁ z₂ : GaussianInt} (hprim1 : IsPrimitive z₁) (hprim2 : IsPrimitive z₂)
    {p : ℕ} (hp : p ∈ relPrimesS0 P₀ S z₁ z₂) :
    (∑ b ∈ Finset.range p,
      ((validModPrimeS0 P₀ S z₁ z₂ p).filter (fun uv =>
        ((4 ^ k : ℤ) * (b : ℤ) ^ 2) % (p : ℤ) =
        ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (p : ℤ))).card) =
    (validModPrimeS0 P₀ S z₁ z₂ p).card := by
  have hps := relPrimesS0_spec hS hp
  have hp_pr : p.Prime := hps.1
  have : Fact p.Prime := ⟨hp_pr⟩
  have hp_pos : 0 < p := hp_pr.pos
  have hp2 : p ≠ 2 := by rcases hps.2.1 with ⟨m, hm⟩; omega
  have h4k_ne : ((4 ^ k : ℤ) : ZMod p) ≠ 0 := by
    rw [Int.cast_pow, Int.cast_ofNat]
    refine pow_ne_zero k ?_
    intro h0
    have hd : p ∣ 4 := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
    have : p ∣ 2 := hp_pr.dvd_of_dvd_pow (n := 2) (by simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hd)
    have hle := Nat.le_of_dvd (by norm_num) this
    have hge := hp_pr.two_le
    omega
  -- Rewrite LHS as sum over `b : ZMod p` of count in `(ZMod p) × (ZMod p)`
  -- Use Bezout basis `(c, t)` mod `p`: `u = c * r₁ + t * z₁.re`, `v = c * s₁ - t * z₁.im`
  rcases Int.isCoprime_iff_gcd_eq_one.mpr hprim1 with ⟨s₁, r₁, hrs₁⟩
  -- `s₁ * z₁.re + r₁ * z₁.im = 1`
  have hdet : r₁ * z₁.im + s₁ * z₁.re = 1 := by linarith
  by_cases hpS : p ∈ S
  · by_cases hdn : (p : ℤ) ∣ z₁.norm ∨ (p : ℤ) ∣ z₂.norm
    · have hemp : validModPrimeS0 P₀ S z₁ z₂ p = ∅ := by
        unfold validModPrimeS0
        rw [Finset.filter_eq_empty_iff]
        intro uv _ hv
        rcases hv.1 hpS with ⟨hdu, hdv⟩
        have him1 : (p : ℤ) ∣ ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) :=
          dvd_add (dvd_mul_of_dvd_left hdu _) (dvd_mul_of_dvd_left hdv _)
        have him2 : (p : ℤ) ∣ ((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) :=
          dvd_add (dvd_mul_of_dvd_left hdu _) (dvd_mul_of_dvd_left hdv _)
        rcases hdn with h1 | h2
        · rcases (hv.2 hps.2.2).1 with hnd | hni
          · exact hnd h1
          · exact hni him1
        · rcases (hv.2 hps.2.2).2 with hnd | hni
          · exact hnd h2
          · exact hni him2
      rw [hemp]; simp
    · push Not at hdn
      have hsing : validModPrimeS0 P₀ S z₁ z₂ p = {(0, 0)} := by
        unfold validModPrimeS0
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨hu, hv⟩, hval⟩
          rcases hval.1 hpS with ⟨hdu, hdv⟩
          exact ⟨Nat.eq_zero_of_dvd_of_lt (by exact_mod_cast hdu) hu,
                 Nat.eq_zero_of_dvd_of_lt (by exact_mod_cast hdv) hv⟩
        · rintro ⟨rfl, rfl⟩
          exact ⟨⟨hp_pos, hp_pos⟩, ⟨fun _ => ⟨dvd_zero _, dvd_zero _⟩, fun _ => ⟨Or.inl hdn.1, Or.inl hdn.2⟩⟩⟩
      rw [hsing, Finset.card_singleton]
      rw [Finset.sum_eq_single 0]
      · rw [Finset.filter_true_of_mem (fun x hx => by
          rw [Finset.mem_singleton.mp hx]; simp), Finset.card_singleton]
      · intro b hb hb0
        have hb_lt : b < p := Finset.mem_range.mp hb
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro uv huv
        rw [Finset.mem_singleton.mp huv]
        simp only [Nat.cast_zero, zero_mul, add_zero, Int.zero_emod]
        intro h0
        have hd : (p : ℤ) ∣ (4 ^ k : ℤ) * (b : ℤ) ^ 2 := Int.dvd_of_emod_eq_zero h0
        have hzm : ((4 ^ k : ℤ) : ZMod p) * ((b : ZMod p) ^ 2) = 0 := by
          have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd
          simpa using this
        have hb0' : (b : ZMod p) = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hzm).resolve_left h4k_ne)
        have hpb : p ∣ b := (ZMod.natCast_eq_zero_iff b p).mp hb0'
        exact hb0 (Nat.eq_zero_of_dvd_of_lt hpb hb_lt)
      · intro h0; exact absurd (Finset.mem_range.mpr hp_pos) h0
  · -- `p ∉ S`: move to `ZMod p × ZMod p` via the unimodular `(c, t)` bijection!
    let toCT : ZMod p × ZMod p → ZMod p × ZMod p := fun w =>
      (w.1 * (z₁.im : ZMod p) + w.2 * (z₁.re : ZMod p),
       w.1 * (s₁ : ZMod p) - w.2 * (r₁ : ZMod p))
    let fromCT : ZMod p × ZMod p → ZMod p × ZMod p := fun ct =>
      (ct.1 * (r₁ : ZMod p) + ct.2 * (z₁.re : ZMod p),
       ct.1 * (s₁ : ZMod p) - ct.2 * (z₁.im : ZMod p))
    have hdetZ : (r₁ : ZMod p) * (z₁.im : ZMod p) + (s₁ : ZMod p) * (z₁.re : ZMod p) = 1 := by
      have : ((r₁ * z₁.im + s₁ * z₁.re : ℤ) : ZMod p) = (1 : ZMod p) := by rw [hdet]; simp
      simpa using this
    have hlin_lr : ∀ w : ZMod p × ZMod p, fromCT (toCT w) = w := fun ⟨u, v⟩ => by
      dsimp only [toCT, fromCT]; ext
      · linear_combination u * hdetZ
      · linear_combination v * hdetZ
    have hlin_rl : ∀ ct : ZMod p × ZMod p, toCT (fromCT ct) = ct := fun ⟨c, t⟩ => by
      dsimp only [toCT, fromCT]; ext
      · linear_combination c * hdetZ
      · linear_combination t * hdetZ
    -- Define the `ZMod p`-validity predicate `VP (u, v)`
    let VP : ZMod p × ZMod p → Prop := fun w =>
      (¬ (p : ℤ) ∣ z₁.norm ∨ w.1 * (z₁.im : ZMod p) + w.2 * (z₁.re : ZMod p) ≠ 0) ∧
      (¬ (p : ℤ) ∣ z₂.norm ∨ w.1 * (z₂.im : ZMod p) + w.2 * (z₂.re : ZMod p) ≠ 0)
    -- Express `validModPrimeS0` card and each `b`-fiber card in `(c, t) : ZMod p × ZMod p`
    have hfib_card : ∀ c : ZMod p,
        ((validModPrimeS0 P₀ S z₁ z₂ p).filter (fun uv =>
          ((uv.1 : ZMod p) * (z₁.im : ZMod p) + (uv.2 : ZMod p) * (z₁.re : ZMod p)) = c)).card =
        (Finset.univ.filter (fun t : ZMod p => VP (fromCT (c, t)))).card := by
      intro c
      refine Finset.card_bij (fun uv _ => (toCT ((uv.1 : ZMod p), (uv.2 : ZMod p))).2) ?_ ?_ ?_
      · intro uv huv
        rcases Finset.mem_filter.mp huv with ⟨hval, hceq⟩
        rcases Finset.mem_filter.mp hval with ⟨_, hvS⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hback : fromCT (c, (toCT ((uv.1 : ZMod p), (uv.2 : ZMod p))).2) = ((uv.1 : ZMod p), (uv.2 : ZMod p)) := by
          have hc1 : (toCT ((uv.1 : ZMod p), (uv.2 : ZMod p))).1 = c := hceq
          rw [← hc1, Prod.mk.eta, hlin_lr]
        rw [hback]
        rcases hvS.2 hps.2.2 with ⟨h1, h2⟩
        have hne_iff : ∀ z : GaussianInt,
            ((uv.1 : ZMod p) * (z.im : ZMod p) + (uv.2 : ZMod p) * (z.re : ZMod p) ≠ 0) ↔
            ¬ (p : ℤ) ∣ ((uv.1 : ℤ) * z.im + (uv.2 : ℤ) * z.re) := fun z => by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
        exact ⟨h1.imp id (fun h => (hne_iff z₁).mpr h), h2.imp id (fun h => (hne_iff z₂).mpr h)⟩
      · intro uv₁ huv₁ uv₂ huv₂ hteq
        rcases Finset.mem_filter.mp huv₁ with ⟨hv1, hc1⟩
        rcases Finset.mem_filter.mp huv₂ with ⟨hv2, hc2⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hv1).1 with ⟨hu1, hw1⟩
        rcases Finset.mem_product.mp (Finset.mem_filter.mp hv2).1 with ⟨hu2, hw2⟩
        have hct_eq : toCT ((uv₁.1 : ZMod p), (uv₁.2 : ZMod p)) = toCT ((uv₂.1 : ZMod p), (uv₂.2 : ZMod p)) :=
          Prod.ext (hc1.trans hc2.symm) hteq
        have hw_eq := congrArg fromCT hct_eq
        rw [hlin_lr, hlin_lr] at hw_eq
        have h1 : ((uv₁.1 : ZMod p)).val = ((uv₂.1 : ZMod p)).val := congrArg ZMod.val (congrArg Prod.fst hw_eq)
        have h2 : ((uv₁.2 : ZMod p)).val = ((uv₂.2 : ZMod p)).val := congrArg ZMod.val (congrArg Prod.snd hw_eq)
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hu1),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hu2)] at h1
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hw1),
          Nat.mod_eq_of_lt (Finset.mem_range.mp hw2)] at h2
        exact Prod.ext h1 h2
      · intro t ht
        have hvp : VP (fromCT (c, t)) := (Finset.mem_filter.mp ht).2
        set w := fromCT (c, t)
        refine ⟨(w.1.val, w.2.val), ?_, ?_⟩
        · rw [Finset.mem_filter]
          have hw1 : (w.1.val : ZMod p) = w.1 := ZMod.natCast_zmod_val w.1
          have hw2 : (w.2.val : ZMod p) = w.2 := ZMod.natCast_zmod_val w.2
          refine ⟨?_, ?_⟩
          · unfold validModPrimeS0
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
            refine ⟨⟨w.1.val_lt, w.2.val_lt⟩, fun h => absurd h hpS, fun _ => ?_⟩
            have hne_iff : ∀ z : GaussianInt,
                ((w.1.val : ZMod p) * (z.im : ZMod p) + (w.2.val : ZMod p) * (z.re : ZMod p) ≠ 0) ↔
                ¬ (p : ℤ) ∣ ((w.1.val : ℤ) * z.im + (w.2.val : ℤ) * z.re) := fun z => by
              rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl
            rw [hw1, hw2] at hne_iff
            exact ⟨hvp.1.imp id (fun h => (hne_iff z₁).mp h), hvp.2.imp id (fun h => (hne_iff z₂).mp h)⟩
          · rw [hw1, hw2]
            exact congrArg Prod.fst (hlin_rl (c, t))
        · have hw1 : (w.1.val : ZMod p) = w.1 := ZMod.natCast_zmod_val w.1
          have hw2 : (w.2.val : ZMod p) = w.2 := ZMod.natCast_zmod_val w.2
          rw [hw1, hw2]
          exact congrArg Prod.snd (hlin_rl (c, t))
    -- Key miracle: for fixed `c : ZMod p`, `tCount c := #{t : ZMod p | VP (fromCT (c, t))}` is
    -- CONSTANT on `c ≠ 0`, and if `¬ p ∣ z₁.norm` it is CONSTANT on ALL `c : ZMod p`!
    let tCount : ZMod p → ℕ := fun c => (Finset.univ.filter (fun t : ZMod p => VP (fromCT (c, t)))).card
    -- Compute `(fromCT (c, t) * z₂).im = c * A + t * (gCross z₁ z₂)`!
    have him2_ct : ∀ c t : ZMod p,
        (fromCT (c, t)).1 * (z₂.im : ZMod p) + (fromCT (c, t)).2 * (z₂.re : ZMod p) =
        c * ((r₁ : ZMod p) * (z₂.im : ZMod p) + (s₁ : ZMod p) * (z₂.re : ZMod p)) +
        t * ((gCross z₁ z₂ : ℤ) : ZMod p) := fun c t => by
      dsimp only [fromCT, gCross]; push_cast; ring
    have him1_ct : ∀ c t : ZMod p,
        (fromCT (c, t)).1 * (z₁.im : ZMod p) + (fromCT (c, t)).2 * (z₁.re : ZMod p) = c := fun c t =>
      congrArg Prod.fst (hlin_rl (c, t))
    -- Show `∀ c₁ c₂ : ZMod p, (c₁ = 0 ↔ c₂ = 0) → tCount c₁ = tCount c₂`, AND
    -- if `¬ (p : ℤ) ∣ z₁.norm`, `∀ c : ZMod p, tCount c = tCount 0`!
    have htCount_nz : ∀ c : ZMod p, c ≠ 0 → tCount c = tCount 1 := by
      intro c hc
      by_cases hcr : (p : ℤ) ∣ gCross z₁ z₂
      · -- `p ∣ gCross z₁ z₂`: `z₂ ≡ lam * z₁ (mod p)` for a unit `lam`, so `(w * z₂).im = lam * c`!
        obtain ⟨lam, hlam_re, hlam_im⟩ := exists_ratio_mod_p_of_dvd_gCross hp_pr
          (fun h => hp_pr.not_dvd_one (by rw [← hprim1]; exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h.1)) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h.2))))
          (fun h => hp_pr.not_dvd_one (by rw [← hprim2]; exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h.1)) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h.2))))
          hcr
        have him2_eq : ∀ c' t : ZMod p,
            (fromCT (c', t)).1 * (z₂.im : ZMod p) + (fromCT (c', t)).2 * (z₂.re : ZMod p) =
            (lam : ZMod p) * c' := fun c' t => by
          rw [hlam_im, hlam_re]
          have := him1_ct c' t
          linear_combination (lam : ZMod p) * this
        have hlam_ne : (lam : ZMod p) ≠ 0 := lam.ne_zero
        have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
        have hvp_eq : ∀ t : ZMod p, VP (fromCT (c, t)) ↔ VP (fromCT (1, t)) := fun t => by
          dsimp only [VP]
          rw [him1_ct, him1_ct, him2_eq, him2_eq]
          simp [hc, h1ne, mul_ne_zero hlam_ne hc]
        dsimp only [tCount]
        congr 1; ext t; simp [hvp_eq t]
      · -- `p ∤ gCross z₁ z₂`: linear map `t ↦ c * A + t * Δ` is bijective on `ZMod p`!
        have hΔ_ne : ((gCross z₁ z₂ : ℤ) : ZMod p) ≠ 0 := fun h0 =>
          hcr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
        set A : ZMod p := (r₁ : ZMod p) * (z₂.im : ZMod p) + (s₁ : ZMod p) * (z₂.re : ZMod p)
        set Δ : ZMod p := ((gCross z₁ z₂ : ℤ) : ZMod p)
        -- Shift `t ↦ t + (c - 1) * A * Δ⁻¹` maps `VP (fromCT (c, t))` bijectively to `VP (fromCT (1, t'))`!
        dsimp only [tCount]
        refine Finset.card_bij (fun t _ => t + (c - 1) * A * Δ⁻¹) ?_ ?_ ?_
        · intro t ht
          have hvp := (Finset.mem_filter.mp ht).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [VP] at hvp ⊢
          rw [him1_ct, him2_ct] at hvp ⊢
          have h1ne : (1 : ZMod p) ≠ 0 := one_ne_zero
          refine ⟨Or.inr h1ne, ?_⟩
          have hlin : 1 * A + (t + (c - 1) * A * Δ⁻¹) * Δ = c * A + t * Δ := by
            rw [add_mul, mul_assoc, inv_mul_cancel₀ hΔ_ne, mul_one]; ring
          rw [hlin]; exact hvp.2
        · intro t₁ _ t₂ _ heq; exact add_right_cancel heq
        · intro t' ht'
          have hvp := (Finset.mem_filter.mp ht').2
          refine ⟨t' - (c - 1) * A * Δ⁻¹, ?_, sub_add_cancel _ _⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [VP] at hvp ⊢
          rw [him1_ct, him2_ct] at hvp ⊢
          refine ⟨Or.inr hc, ?_⟩
          have hlin : c * A + (t' - (c - 1) * A * Δ⁻¹) * Δ = 1 * A + t' * Δ := by
            rw [sub_mul, mul_assoc, inv_mul_cancel₀ hΔ_ne, mul_one]; ring
          rw [hlin]; exact hvp.2
    -- Also show: if `¬ (p : ℤ) ∣ z₁.norm`, then `tCount 0 = tCount 1`!
    have htCount_zero_of_ndvd : ¬ (p : ℤ) ∣ z₁.norm → tCount 0 = tCount 1 := by
      intro hnd1
      by_cases hcr : (p : ℤ) ∣ gCross z₁ z₂
      · -- `z₂ ≡ lam * z₁ (mod p)` implies `z₂.norm ≡ lam^2 * z₁.norm (mod p)`, so `¬ p ∣ z₂.norm` too!
        obtain ⟨lam, hlam_re, hlam_im⟩ := exists_ratio_mod_p_of_dvd_gCross hp_pr
          (fun h => hp_pr.not_dvd_one (by rw [← hprim1]; exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h.1)) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h.2))))
          (fun h => hp_pr.not_dvd_one (by rw [← hprim2]; exact Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h.1)) (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h.2))))
          hcr
        have hnd2 : ¬ (p : ℤ) ∣ z₂.norm := by
          intro hd2
          apply hnd1
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd2 ⊢
          have hnorm_eq : ((z₂.norm : ℤ) : ZMod p) = (lam : ZMod p) ^ 2 * ((z₁.norm : ℤ) : ZMod p) := by
            rw [gnorm_eq, gnorm_eq]; push_cast; rw [hlam_re, hlam_im]; ring
          rw [hnorm_eq] at hd2
          exact (mul_eq_zero.mp hd2).resolve_left (pow_ne_zero 2 lam.ne_zero)
        dsimp only [tCount]
        congr 1; ext t; simp [VP, hnd1, hnd2]
      · have hΔ_ne : ((gCross z₁ z₂ : ℤ) : ZMod p) ≠ 0 := fun h0 =>
          hcr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp h0)
        set A : ZMod p := (r₁ : ZMod p) * (z₂.im : ZMod p) + (s₁ : ZMod p) * (z₂.re : ZMod p)
        set Δ : ZMod p := ((gCross z₁ z₂ : ℤ) : ZMod p)
        dsimp only [tCount]
        refine Finset.card_bij (fun t _ => t - A * Δ⁻¹) ?_ ?_ ?_
        · intro t ht
          have hvp := (Finset.mem_filter.mp ht).2
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [VP] at hvp ⊢
          rw [him1_ct, him2_ct] at hvp ⊢
          refine ⟨Or.inl hnd1, ?_⟩
          have hlin : 1 * A + (t - A * Δ⁻¹) * Δ = 0 * A + t * Δ := by
            rw [sub_mul, mul_assoc, inv_mul_cancel₀ hΔ_ne, mul_one]; ring
          rw [hlin]; exact hvp.2
        · intro t₁ _ t₂ _ heq; exact sub_left_inj.mp heq
        · intro t' ht'
          have hvp := (Finset.mem_filter.mp ht').2
          refine ⟨t' + A * Δ⁻¹, ?_, add_sub_cancel_right _ _⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [VP] at hvp ⊢
          rw [him1_ct, him2_ct] at hvp ⊢
          refine ⟨Or.inl hnd1, ?_⟩
          have hlin : 0 * A + (t' + A * Δ⁻¹) * Δ = 1 * A + t' * Δ := by
            rw [add_mul, mul_assoc, inv_mul_cancel₀ hΔ_ne, mul_one]; ring
          rw [hlin]; exact hvp.2
    -- Also if `(p : ℤ) ∣ z₁.norm`, then `tCount 0 = 0`!
    have htCount_zero_of_dvd : (p : ℤ) ∣ z₁.norm → tCount 0 = 0 := by
      intro hd1
      dsimp only [tCount]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro t _ hvp
      dsimp only [VP] at hvp
      rw [him1_ct] at hvp
      rcases hvp.1 with hnd | hne
      · exact hnd hd1
      · exact hne rfl
    -- Rewrite LHS sum over `b ∈ range p` and RHS total card in terms of `tCount`!
    have hlhs_eq : (∑ b ∈ Finset.range p,
        ((validModPrimeS0 P₀ S z₁ z₂ p).filter (fun uv =>
          ((4 ^ k : ℤ) * (b : ℤ) ^ 2) % (p : ℤ) =
          ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (p : ℤ))).card) =
        ∑ b : ZMod p, tCount (((4 ^ k : ℤ) : ZMod p) * b ^ 2) := by
      refine Finset.sum_bij (fun b _ => (b : ZMod p)) (fun _ _ => Finset.mem_univ _)
        (fun b₁ hb₁ b₂ hb₂ heq => by
          have h := congrArg ZMod.val heq
          rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb₁),
            Nat.mod_eq_of_lt (Finset.mem_range.mp hb₂)] at h)
        (fun b _ => ⟨b.val, Finset.mem_range.mpr b.val_lt, ZMod.natCast_zmod_val b⟩)
        (fun b _ => by
          dsimp only [tCount]
          rw [← hfib_card (((4 ^ k : ℤ) : ZMod p) * (b : ZMod p) ^ 2)]
          congr 1; ext uv
          simp only [Finset.mem_filter, and_congr_right_iff]
          intro _
          constructor
          · intro h
            have h1 : (((4 ^ k : ℤ) * (b : ℤ) ^ 2 : ℤ) : ZMod p) =
                (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re : ℤ) : ZMod p) :=
              (ZMod.intCast_eq_intCast_iff _ _ p).mpr h
            simpa using h1.symm
          · intro h
            have h1 : (((4 ^ k : ℤ) * (b : ℤ) ^ 2 : ℤ) : ZMod p) =
                (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re : ℤ) : ZMod p) := by
              simpa using h.symm
            exact (ZMod.intCast_eq_intCast_iff _ _ p).mp h1)
    have hrhs_eq : (validModPrimeS0 P₀ S z₁ z₂ p).card = ∑ c : ZMod p, tCount c := by
      have hpart := Finset.card_eq_sum_card_fiberwise
        (s := validModPrimeS0 P₀ S z₁ z₂ p) (t := (Finset.univ : Finset (ZMod p)))
        (f := fun uv => (uv.1 : ZMod p) * (z₁.im : ZMod p) + (uv.2 : ZMod p) * (z₁.re : ZMod p))
        (fun _ _ => Finset.mem_univ _)
      rw [hpart]
      exact Finset.sum_congr rfl (fun c _ => hfib_card c)
    rw [hlhs_eq, hrhs_eq]
    by_cases hd1 : (p : ℤ) ∣ z₁.norm
    · -- Both sums equal `(p - 1) * tCount 1`!
      have hl : (∑ b : ZMod p, tCount (((4 ^ k : ℤ) : ZMod p) * b ^ 2)) =
          ∑ b : ZMod p, if b = 0 then 0 else tCount 1 := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        by_cases hb0 : b = 0
        · rw [hb0, ite_eq_left_iff.mpr (fun h => absurd rfl h), zero_pow (by norm_num), mul_zero, htCount_zero_of_dvd hd1]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hb0), htCount_nz _ (mul_ne_zero h4k_ne (pow_ne_zero 2 hb0))]
      have hr : (∑ c : ZMod p, tCount c) = ∑ c : ZMod p, if c = 0 then 0 else tCount 1 := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        by_cases hc0 : c = 0
        · rw [hc0, ite_eq_left_iff.mpr (fun h => absurd rfl h), htCount_zero_of_dvd hd1]
        · rw [ite_eq_right_iff.mpr (fun h => absurd h hc0), htCount_nz _ hc0]
      rw [hl, hr]
    · -- Both sums equal `p * tCount 1`!
      have hall : ∀ c : ZMod p, tCount c = tCount 1 := fun c => by
        by_cases hc0 : c = 0
        · rw [hc0]; exact htCount_zero_of_ndvd hd1
        · exact htCount_nz c hc0
      simp_rw [hall]

/-- Exact CRT cardinality identity for `validWModQ`:
`|validWModQ| / Q^2 = (|validWMod2 k 3 z₁ z₂| / (8 * 4^k)^2) * oddLocalDensityS0 P₀ S z₁ z₂`. -/
theorem card_validWModQ_eq {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    (z₁ z₂ : GaussianInt) :
    ((validWModQ P₀ k S z₁ z₂).card : ℝ) / ((fullModS0 P₀ k S z₁ z₂ : ℝ) ^ 2) =
      (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) *
      oddLocalDensityS0 P₀ S z₁ z₂ := by
  set Q₂ : ℕ := 8 * 4 ^ k
  set P := relPrimesS0 P₀ S z₁ z₂
  -- Prove the exact integer product formula `(validWModQ).card = (validWMod2 k 3 z₁ z₂).card * ∏ p ∈ P, (validModPrimeS0 ... p).card`
  -- by induction on any subset `T ⊆ P` using `ZMod.chineseRemainder`!
  have hQ2_eq : 4 ^ k * 2 ^ 3 = Q₂ := by dsimp only [Q₂]; ring
  have hcrt : ∀ T : Finset ℕ, T ⊆ P →
      let M := Q₂ * ∏ p ∈ T, p
      ((Finset.range M ×ˢ Finset.range M).filter (fun uv =>
        ((uv.1 % 4 = 1 ∧ uv.2 % 4 = 0) ∨ (uv.1 % 4 = 3 ∧ uv.2 % 4 = 2)) ∧
        (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
        (((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
        ∀ p ∈ T, validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ))).card =
      (validWMod2 k 3 z₁ z₂).card * ∏ p ∈ T, (validModPrimeS0 P₀ S z₁ z₂ p).card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, mul_one, Finset.notMem_empty, false_implies, implies_true, and_true]
      unfold validWMod2
      rw [hQ2_eq]
      dsimp only [Q₂]; push_cast; rfl
    | insert q T hqT ih =>
      intro hsub
      have hqP : q ∈ P := hsub (Finset.mem_insert_self q T)
      have hTP : T ⊆ P := (Finset.subset_insert q T).trans hsub
      have hqs := relPrimesS0_spec hS hqP
      set M := Q₂ * ∏ p ∈ T, p
      have hM_pos : 0 < M := by
        have h1 : 0 < Q₂ := by dsimp only [Q₂]; positivity
        have h2 : 0 < ∏ p ∈ T, p := Finset.prod_pos (fun p hp => (relPrimesS0_spec hS (hTP hp)).1.pos)
        exact Nat.mul_pos h1 h2
      have hq_pos : 0 < q := hqs.1.pos
      have hcop : Nat.Coprime M q := by
        refine Nat.Coprime.mul_left ?_ ?_
        · have h2 : Q₂ = 2 ^ (2 * k + 3) := by
            dsimp only [Q₂]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, pow_add, show 2 ^ 3 = 8 by norm_num]; ring
          rw [h2]
          exact Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr
            (by rcases hqs.2.1 with ⟨m, hm⟩; intro ⟨t, ht⟩; omega))
        · refine Nat.Coprime.prod_left (fun p hp => ?_)
          have hps := relPrimesS0_spec hS (hTP hp)
          have hne : p ≠ q := fun heq => hqT (heq ▸ hp)
          exact (Nat.coprime_primes hps.1 hqs.1).mpr hne
      have hM'_eq : Q₂ * ∏ p ∈ insert q T, p = M * q := by
        rw [Finset.prod_insert hqT]; dsimp only [M]; ring
      let _ : NeZero M := ⟨hM_pos.ne'⟩
      let _ : NeZero q := ⟨hq_pos.ne'⟩
      let _ : NeZero (M * q) := ⟨(Nat.mul_pos hM_pos hq_pos).ne'⟩
      let e := ZMod.chineseRemainder hcop
      have hbij :
          ((Finset.range (M * q) ×ˢ Finset.range (M * q)).filter (fun uv =>
            ((uv.1 % 4 = 1 ∧ uv.2 % 4 = 0) ∨ (uv.1 % 4 = 3 ∧ uv.2 % 4 = 2)) ∧
            (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
            (((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
            ∀ p ∈ insert q T, validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ))).card =
          (((Finset.range M ×ˢ Finset.range M).filter (fun uv =>
            ((uv.1 % 4 = 1 ∧ uv.2 % 4 = 0) ∨ (uv.1 % 4 = 3 ∧ uv.2 % 4 = 2)) ∧
            (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
            (((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
            ∀ p ∈ T, validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ))) ×ˢ
            validModPrimeS0 P₀ S z₁ z₂ q).card := by
        refine Finset.card_bij (fun uv _ => ((uv.1 % M, uv.2 % M), (uv.1 % q, uv.2 % q))) ?_ ?_ ?_
        · intro uv huv
          rcases Finset.mem_filter.mp huv with ⟨_, hpr, him1, him2, hall⟩
          have h4M : 4 ∣ M := dvd_mul_of_dvd_left ⟨2 * 4 ^ k, by dsimp only [Q₂]; ring⟩ _
          have hQ2M : (Q₂ : ℤ) ∣ (M : ℤ) := by dsimp only [M]; push_cast; exact dvd_mul_right _ _
          have hpM : ∀ p ∈ T, (p : ℤ) ∣ (M : ℤ) := fun p hp => by
            have hd : p ∣ ∏ x ∈ T, x := Finset.dvd_prod_of_mem _ hp
            exact_mod_cast dvd_mul_of_dvd_right hd Q₂
          rw [Finset.mem_product, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          refine ⟨⟨⟨Nat.mod_lt _ hM_pos, Nat.mod_lt _ hM_pos⟩, ?_, ?_, ?_, fun p hp => ?_⟩, ?_⟩
          · rw [Nat.mod_mod_of_dvd _ h4M, Nat.mod_mod_of_dvd _ h4M]; exact hpr
          · have h1 : ((uv.1 % M : ℕ) : ℤ) ≡ (uv.1 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change ((uv.1 % M : ℕ) : ℤ) % (Q₂ : ℤ) = (uv.1 : ℤ) % (Q₂ : ℤ)
              rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have h2 : ((uv.2 % M : ℕ) : ℤ) ≡ (uv.2 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change ((uv.2 % M : ℕ) : ℤ) % (Q₂ : ℤ) = (uv.2 : ℤ) % (Q₂ : ℤ)
              rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have hc := (h1.mul_right z₁.im).add (h2.mul_right z₁.re)
            change _ % (Q₂ : ℤ) = _ % (Q₂ : ℤ) at hc; rw [hc, him1]
          · have h1 : ((uv.1 % M : ℕ) : ℤ) ≡ (uv.1 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change ((uv.1 % M : ℕ) : ℤ) % (Q₂ : ℤ) = (uv.1 : ℤ) % (Q₂ : ℤ)
              rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have h2 : ((uv.2 % M : ℕ) : ℤ) ≡ (uv.2 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change ((uv.2 % M : ℕ) : ℤ) % (Q₂ : ℤ) = (uv.2 : ℤ) % (Q₂ : ℤ)
              rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have hc := (h1.mul_right z₂.im).add (h2.mul_right z₂.re)
            change _ % (Q₂ : ℤ) = _ % (Q₂ : ℤ) at hc; rw [hc, him2]
          · have hpv := hall p (Finset.mem_insert_of_mem hp)
            have hdM := hpM p hp
            have hdu : (p : ℤ) ∣ ((uv.1 % M : ℕ) : ℤ) ↔ (p : ℤ) ∣ (uv.1 : ℤ) := by
              rw [Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ hdM]
            have hdv : (p : ℤ) ∣ ((uv.2 % M : ℕ) : ℤ) ↔ (p : ℤ) ∣ (uv.2 : ℤ) := by
              rw [Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ hdM]
            have hdim : ∀ z : GaussianInt,
                (p : ℤ) ∣ (((uv.1 % M : ℕ) : ℤ) * z.im + ((uv.2 % M : ℕ) : ℤ) * z.re) ↔
                (p : ℤ) ∣ ((uv.1 : ℤ) * z.im + (uv.2 : ℤ) * z.re) := fun z => by
              rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
              have h1 : ((uv.1 % M : ℕ) : ℤ) ≡ (uv.1 : ℤ) [ZMOD (p : ℤ)] := by
                change ((uv.1 % M : ℕ) : ℤ) % (p : ℤ) = (uv.1 : ℤ) % (p : ℤ)
                rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hdM]
              have h2 : ((uv.2 % M : ℕ) : ℤ) ≡ (uv.2 : ℤ) [ZMOD (p : ℤ)] := by
                change ((uv.2 % M : ℕ) : ℤ) % (p : ℤ) = (uv.2 : ℤ) % (p : ℤ)
                rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hdM]
              have hc := (h1.mul_right z.im).add (h2.mul_right z.re)
              change _ % (p : ℤ) = _ % (p : ℤ) at hc; rw [hc]
            exact ⟨fun h => ⟨hdu.mpr (hpv.1 h).1, hdv.mpr (hpv.1 h).2⟩,
              fun h => ⟨(hpv.2 h).1.imp id (fun hn => by rwa [hdim z₁]),
                        (hpv.2 h).2.imp id (fun hn => by rwa [hdim z₂])⟩⟩
          · unfold validModPrimeS0
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
            refine ⟨⟨Nat.mod_lt _ hq_pos, Nat.mod_lt _ hq_pos⟩, ?_⟩
            have hqv := hall q (Finset.mem_insert_self q T)
            have hdu : (q : ℤ) ∣ ((uv.1 % q : ℕ) : ℤ) ↔ (q : ℤ) ∣ (uv.1 : ℤ) := by
              rw [Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod]
            have hdv : (q : ℤ) ∣ ((uv.2 % q : ℕ) : ℤ) ↔ (q : ℤ) ∣ (uv.2 : ℤ) := by
              rw [Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod]
            have hdim : ∀ z : GaussianInt,
                (q : ℤ) ∣ (((uv.1 % q : ℕ) : ℤ) * z.im + ((uv.2 % q : ℕ) : ℤ) * z.re) ↔
                (q : ℤ) ∣ ((uv.1 : ℤ) * z.im + (uv.2 : ℤ) * z.re) := fun z => by
              rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
              have h1 : ((uv.1 % q : ℕ) : ℤ) ≡ (uv.1 : ℤ) [ZMOD (q : ℤ)] := by
                change ((uv.1 % q : ℕ) : ℤ) % (q : ℤ) = (uv.1 : ℤ) % (q : ℤ)
                rw [Int.natCast_emod, Int.emod_emod]
              have h2 : ((uv.2 % q : ℕ) : ℤ) ≡ (uv.2 : ℤ) [ZMOD (q : ℤ)] := by
                change ((uv.2 % q : ℕ) : ℤ) % (q : ℤ) = (uv.2 : ℤ) % (q : ℤ)
                rw [Int.natCast_emod, Int.emod_emod]
              have hc := (h1.mul_right z.im).add (h2.mul_right z.re)
              change _ % (q : ℤ) = _ % (q : ℤ) at hc; rw [hc]
            exact ⟨fun h => ⟨hdu.mpr (hqv.1 h).1, hdv.mpr (hqv.1 h).2⟩,
              fun h => ⟨(hqv.2 h).1.imp id (fun hn => by rwa [hdim z₁]),
                        (hqv.2 h).2.imp id (fun hn => by rwa [hdim z₂])⟩⟩
        · intro uv₁ huv₁ uv₂ huv₂ heq
          rcases Finset.mem_product.mp (Finset.mem_filter.mp huv₁).1 with ⟨hu1, hv1⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp huv₂).1 with ⟨hu2, hv2⟩
          have hm1 : uv₁.1 % M = uv₂.1 % M := congrArg (fun x => x.1.1) heq
          have hm2 : uv₁.2 % M = uv₂.2 % M := congrArg (fun x => x.1.2) heq
          have hq1 : uv₁.1 % q = uv₂.1 % q := congrArg (fun x => x.2.1) heq
          have hq2 : uv₁.2 % q = uv₂.2 % q := congrArg (fun x => x.2.2) heq
          have hc1 : uv₁.1 ≡ uv₂.1 [MOD M * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hq1⟩
          have hc2 : uv₁.2 ≡ uv₂.2 [MOD M * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm2, hq2⟩
          change uv₁.1 % (M * q) = uv₂.1 % (M * q) at hc1
          change uv₁.2 % (M * q) = uv₂.2 % (M * q) at hc2
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hu1), Nat.mod_eq_of_lt (Finset.mem_range.mp hu2)] at hc1
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hv1), Nat.mod_eq_of_lt (Finset.mem_range.mp hv2)] at hc2
          exact Prod.ext hc1 hc2
        · intro ab hab
          rcases Finset.mem_product.mp hab with ⟨ha, hb⟩
          rcases Finset.mem_filter.mp ha with ⟨ha_rng, hpr, him1, him2, hallT⟩
          rcases Finset.mem_product.mp ha_rng with ⟨ha1, ha2⟩
          rcases Finset.mem_filter.mp hb with ⟨hb_rng, hvalq⟩
          rcases Finset.mem_product.mp hb_rng with ⟨hb1, hb2⟩
          set u0 : ℕ := (e.symm ((ab.1.1 : ZMod M), (ab.2.1 : ZMod q))).val
          set v0 : ℕ := (e.symm ((ab.1.2 : ZMod M), (ab.2.2 : ZMod q))).val
          have hu_modM : u0 % M = ab.1.1 := by
            have h1 : (u0 : ZMod M) = (ab.1.1 : ZMod M) := by
              have he := congrArg Prod.fst (e.apply_symm_apply ((ab.1.1 : ZMod M), (ab.2.1 : ZMod q)))
              have hcast : (e (u0 : ZMod (M * q))).1 = (u0 : ZMod M) := by simp [e]
              rw [← hcast]
              have hval : (u0 : ZMod (M * q)) = e.symm ((ab.1.1 : ZMod M), (ab.2.1 : ZMod q)) :=
                ZMod.natCast_zmod_val _
              rw [hval]; exact he
            have hv := congrArg ZMod.val h1
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha1)] at hv
          have hv_modM : v0 % M = ab.1.2 := by
            have h1 : (v0 : ZMod M) = (ab.1.2 : ZMod M) := by
              have he := congrArg Prod.fst (e.apply_symm_apply ((ab.1.2 : ZMod M), (ab.2.2 : ZMod q)))
              have hcast : (e (v0 : ZMod (M * q))).1 = (v0 : ZMod M) := by simp [e]
              rw [← hcast]
              have hval : (v0 : ZMod (M * q)) = e.symm ((ab.1.2 : ZMod M), (ab.2.2 : ZMod q)) :=
                ZMod.natCast_zmod_val _
              rw [hval]; exact he
            have hv := congrArg ZMod.val h1
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp ha2)] at hv
          have hu_modq : u0 % q = ab.2.1 := by
            have h1 : (u0 : ZMod q) = (ab.2.1 : ZMod q) := by
              have he := congrArg Prod.snd (e.apply_symm_apply ((ab.1.1 : ZMod M), (ab.2.1 : ZMod q)))
              have hcast : (e (u0 : ZMod (M * q))).2 = (u0 : ZMod q) := by simp [e]
              rw [← hcast]
              have hval : (u0 : ZMod (M * q)) = e.symm ((ab.1.1 : ZMod M), (ab.2.1 : ZMod q)) :=
                ZMod.natCast_zmod_val _
              rw [hval]; exact he
            have hv := congrArg ZMod.val h1
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb1)] at hv
          have hv_modq : v0 % q = ab.2.2 := by
            have h1 : (v0 : ZMod q) = (ab.2.2 : ZMod q) := by
              have he := congrArg Prod.snd (e.apply_symm_apply ((ab.1.2 : ZMod M), (ab.2.2 : ZMod q)))
              have hcast : (e (v0 : ZMod (M * q))).2 = (v0 : ZMod q) := by simp [e]
              rw [← hcast]
              have hval : (v0 : ZMod (M * q)) = e.symm ((ab.1.2 : ZMod M), (ab.2.2 : ZMod q)) :=
                ZMod.natCast_zmod_val _
              rw [hval]; exact he
            have hv := congrArg ZMod.val h1
            rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hb2)] at hv
          refine ⟨(u0, v0), ?_, Prod.ext (Prod.ext hu_modM hv_modM) (Prod.ext hu_modq hv_modq)⟩
          have h4M : 4 ∣ M := dvd_mul_of_dvd_left ⟨2 * 4 ^ k, by dsimp only [Q₂]; ring⟩ _
          have hQ2M : (Q₂ : ℤ) ∣ (M : ℤ) := by dsimp only [M]; push_cast; exact dvd_mul_right _ _
          have hpM : ∀ p ∈ T, (p : ℤ) ∣ (M : ℤ) := fun p hp => by
            have hd : p ∣ ∏ x ∈ T, x := Finset.dvd_prod_of_mem _ hp
            exact_mod_cast dvd_mul_of_dvd_right hd Q₂
          rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
          refine ⟨⟨ZMod.val_lt _, ZMod.val_lt _⟩, ?_, ?_, ?_, fun p hp => ?_⟩
          · rw [← Nat.mod_mod_of_dvd u0 h4M, ← Nat.mod_mod_of_dvd v0 h4M, hu_modM, hv_modM]; exact hpr
          · have h1 : (u0 : ℤ) ≡ (ab.1.1 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change (u0 : ℤ) % (Q₂ : ℤ) = (ab.1.1 : ℤ) % (Q₂ : ℤ)
              rw [← hu_modM, Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have h2 : (v0 : ℤ) ≡ (ab.1.2 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change (v0 : ℤ) % (Q₂ : ℤ) = (ab.1.2 : ℤ) % (Q₂ : ℤ)
              rw [← hv_modM, Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have hc := (h1.mul_right z₁.im).add (h2.mul_right z₁.re)
            change _ % (Q₂ : ℤ) = _ % (Q₂ : ℤ) at hc; rw [hc, him1]
          · have h1 : (u0 : ℤ) ≡ (ab.1.1 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change (u0 : ℤ) % (Q₂ : ℤ) = (ab.1.1 : ℤ) % (Q₂ : ℤ)
              rw [← hu_modM, Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have h2 : (v0 : ℤ) ≡ (ab.1.2 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change (v0 : ℤ) % (Q₂ : ℤ) = (ab.1.2 : ℤ) % (Q₂ : ℤ)
              rw [← hv_modM, Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have hc := (h1.mul_right z₂.im).add (h2.mul_right z₂.re)
            change _ % (Q₂ : ℤ) = _ % (Q₂ : ℤ) at hc; rw [hc, him2]
          · rcases Finset.mem_insert.mp hp with hpq | hpT
            · rw [hpq]
              have hdu : (q : ℤ) ∣ (u0 : ℤ) ↔ (q : ℤ) ∣ (ab.2.1 : ℤ) := by
                rw [← hu_modq, Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod]
              have hdv : (q : ℤ) ∣ (v0 : ℤ) ↔ (q : ℤ) ∣ (ab.2.2 : ℤ) := by
                rw [← hv_modq, Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod]
              have hdim : ∀ z : GaussianInt,
                  (q : ℤ) ∣ ((u0 : ℤ) * z.im + (v0 : ℤ) * z.re) ↔
                  (q : ℤ) ∣ ((ab.2.1 : ℤ) * z.im + (ab.2.2 : ℤ) * z.re) := fun z => by
                rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
                have h1 : (u0 : ℤ) ≡ (ab.2.1 : ℤ) [ZMOD (q : ℤ)] := by
                  change (u0 : ℤ) % (q : ℤ) = (ab.2.1 : ℤ) % (q : ℤ)
                  rw [← hu_modq, Int.natCast_emod, Int.emod_emod]
                have h2 : (v0 : ℤ) ≡ (ab.2.2 : ℤ) [ZMOD (q : ℤ)] := by
                  change (v0 : ℤ) % (q : ℤ) = (ab.2.2 : ℤ) % (q : ℤ)
                  rw [← hv_modq, Int.natCast_emod, Int.emod_emod]
                have hc := (h1.mul_right z.im).add (h2.mul_right z.re)
                change _ % (q : ℤ) = _ % (q : ℤ) at hc; rw [hc]
              exact ⟨fun h => ⟨hdu.mpr (hvalq.1 h).1, hdv.mpr (hvalq.1 h).2⟩,
                fun h => ⟨(hvalq.2 h).1.imp id (fun hn => by rwa [hdim z₁]),
                          (hvalq.2 h).2.imp id (fun hn => by rwa [hdim z₂])⟩⟩
            · have hpv := hallT p hpT
              have hdM := hpM p hpT
              have hdu : (p : ℤ) ∣ (u0 : ℤ) ↔ (p : ℤ) ∣ (ab.1.1 : ℤ) := by
                rw [← hu_modM, Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ hdM]
              have hdv : (p : ℤ) ∣ (v0 : ℤ) ↔ (p : ℤ) ∣ (ab.1.2 : ℤ) := by
                rw [← hv_modM, Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ hdM]
              have hdim : ∀ z : GaussianInt,
                  (p : ℤ) ∣ ((u0 : ℤ) * z.im + (v0 : ℤ) * z.re) ↔
                  (p : ℤ) ∣ ((ab.1.1 : ℤ) * z.im + (ab.1.2 : ℤ) * z.re) := fun z => by
                rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
                have h1 : (u0 : ℤ) ≡ (ab.1.1 : ℤ) [ZMOD (p : ℤ)] := by
                  change (u0 : ℤ) % (p : ℤ) = (ab.1.1 : ℤ) % (p : ℤ)
                  rw [← hu_modM, Int.natCast_emod, Int.emod_emod_of_dvd _ hdM]
                have h2 : (v0 : ℤ) ≡ (ab.1.2 : ℤ) [ZMOD (p : ℤ)] := by
                  change (v0 : ℤ) % (p : ℤ) = (ab.1.2 : ℤ) % (p : ℤ)
                  rw [← hv_modM, Int.natCast_emod, Int.emod_emod_of_dvd _ hdM]
                have hc := (h1.mul_right z.im).add (h2.mul_right z.re)
                change _ % (p : ℤ) = _ % (p : ℤ) at hc; rw [hc]
              exact ⟨fun h => ⟨hdu.mpr (hpv.1 h).1, hdv.mpr (hpv.1 h).2⟩,
                fun h => ⟨(hpv.2 h).1.imp id (fun hn => by rwa [hdim z₁]),
                          (hpv.2 h).2.imp id (fun hn => by rwa [hdim z₂])⟩⟩
      dsimp only
      rw [hM'_eq, hbij, Finset.card_product, ih hTP, Finset.prod_insert hqT]
      ring
  have hcardN : (validWModQ P₀ k S z₁ z₂).card =
      (validWMod2 k 3 z₁ z₂).card * ∏ p ∈ P, (validModPrimeS0 P₀ S z₁ z₂ p).card := by
    have h1 := hcrt P (Finset.Subset.refl P)
    simpa [validWModQ, fullModS0, oddModS0, Q₂, P] using h1
  have hcardR : ((validWModQ P₀ k S z₁ z₂).card : ℝ) =
      ((validWMod2 k 3 z₁ z₂).card : ℝ) *
      ((oddModS0 P₀ S z₁ z₂ : ℝ) ^ 2 * oddLocalDensityS0 P₀ S z₁ z₂) := by
    rw [hcardN, Nat.cast_mul, Nat.cast_prod]
    congr 1
    have hprod : (∏ p ∈ P, ((validModPrimeS0 P₀ S z₁ z₂ p).card : ℝ)) =
        ∏ p ∈ P, ((p : ℝ) ^ 2 * localS0Factor P₀ S z₁ z₂ p) :=
      Finset.prod_congr rfl (fun p hp => card_validModPrimeS0_eq hS hp)
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow]
    unfold oddModS0 oddLocalDensityS0
    push_cast; rfl
  have hQodd_ne : (oddModS0 P₀ S z₁ z₂ : ℝ) ≠ 0 := by
    have h1 := (oddModS0_odd_pos hS z₁ z₂).2
    exact_mod_cast (by omega : oddModS0 P₀ S z₁ z₂ ≠ 0)
  have hQ2_ne : (8 * (4 ^ k : ℝ)) ≠ 0 := by positivity
  rw [hcardR]
  unfold fullModS0
  push_cast
  field_simp [hQodd_ne, hQ2_ne]

/-- Upper bound `countB1ModQ P₀ k S z₁ z₂ b₀ ≤ Q` for primitive `z₁` (since fixing `c = (u z₁.im + v z₁.re) mod Q`
leaves at most `Q` residue classes `(u, v) mod Q`). -/
lemma countB1ModQ_le {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {z₁ z₂ : GaussianInt} (hprim1 : IsPrimitive z₁) (b₀ : ℕ) :
    countB1ModQ P₀ k S z₁ z₂ b₀ ≤ fullModS0 P₀ k S z₁ z₂ := by
  set Q := fullModS0 P₀ k S z₁ z₂
  have hQ_pos : 0 < Q := fullModS0_pos hS z₁ z₂
  have hQZ_pos : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ_pos
  rcases Int.isCoprime_iff_gcd_eq_one.mpr hprim1 with ⟨s₁, r₁, hrs₁⟩
  have hdet : r₁ * z₁.im + s₁ * z₁.re = 1 := by linarith
  unfold countB1ModQ
  have hle : ((validWModQ P₀ k S z₁ z₂).filter (fun uv =>
      ((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) % (Q : ℤ) =
      ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q : ℤ))).card ≤ (Finset.range Q).card := by
    refine Finset.card_le_card_of_injOn
      (fun uv => (((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁) % (Q : ℤ)).toNat) ?_ ?_
    · intro uv _
      rw [Finset.mem_coe, Finset.mem_range]
      have h1 : (((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁) % (Q : ℤ)).toNat < Q := by
        have hlt : ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁) % (Q : ℤ) < (Q : ℤ) := Int.emod_lt_of_pos _ hQZ_pos
        have hnn : 0 ≤ ((uv.1 : ℤ) * s₁ - (uv.2 : ℤ) * r₁) % (Q : ℤ) := Int.emod_nonneg _ hQZ_pos.ne'
        omega
      exact h1
    · intro uv₁ huv₁ uv₂ huv₂ heq
      rcases Finset.mem_filter.mp huv₁ with ⟨hv1, hc1⟩
      rcases Finset.mem_filter.mp huv₂ with ⟨hv2, hc2⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hv1).1 with ⟨hu1, hw1⟩
      rcases Finset.mem_product.mp (Finset.mem_filter.mp hv2).1 with ⟨hu2, hw2⟩
      have hnn1 : 0 ≤ ((uv₁.1 : ℤ) * s₁ - (uv₁.2 : ℤ) * r₁) % (Q : ℤ) := Int.emod_nonneg _ hQZ_pos.ne'
      have hnn2 : 0 ≤ ((uv₂.1 : ℤ) * s₁ - (uv₂.2 : ℤ) * r₁) % (Q : ℤ) := Int.emod_nonneg _ hQZ_pos.ne'
      have ht_mod : ((uv₁.1 : ℤ) * s₁ - (uv₁.2 : ℤ) * r₁) % (Q : ℤ) =
          ((uv₂.1 : ℤ) * s₁ - (uv₂.2 : ℤ) * r₁) % (Q : ℤ) := by
        have h1 : (((((uv₁.1 : ℤ) * s₁ - (uv₁.2 : ℤ) * r₁) % (Q : ℤ)).toNat : ℤ)) =
            (((((uv₂.1 : ℤ) * s₁ - (uv₂.2 : ℤ) * r₁) % (Q : ℤ)).toNat : ℤ)) := by exact_mod_cast heq
        rwa [Int.toNat_of_nonneg hnn1, Int.toNat_of_nonneg hnn2] at h1
      have hc_mod : ((uv₁.1 : ℤ) * z₁.im + (uv₁.2 : ℤ) * z₁.re) % (Q : ℤ) =
          ((uv₂.1 : ℤ) * z₁.im + (uv₂.2 : ℤ) * z₁.re) % (Q : ℤ) := hc1.symm.trans hc2
      have hcdvd : (Q : ℤ) ∣ (((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) * z₁.im + ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) * z₁.re) := by
        have : (((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) * z₁.im + ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) * z₁.re) =
            ((uv₁.1 : ℤ) * z₁.im + (uv₁.2 : ℤ) * z₁.re) - ((uv₂.1 : ℤ) * z₁.im + (uv₂.2 : ℤ) * z₁.re) := by ring
        rw [this]; exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hc_mod)
      have htdvd : (Q : ℤ) ∣ (((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) * s₁ - ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) * r₁) := by
        have : (((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) * s₁ - ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) * r₁) =
            ((uv₁.1 : ℤ) * s₁ - (uv₁.2 : ℤ) * r₁) - ((uv₂.1 : ℤ) * s₁ - (uv₂.2 : ℤ) * r₁) := by ring
        rw [this]; exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp ht_mod)
      have hdu : (Q : ℤ) ∣ ((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) := by
        have hid : ((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) =
            r₁ * (((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) * z₁.im + ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) * z₁.re) +
            z₁.re * (((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) * s₁ - ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) * r₁) := by
          linear_combination ((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) * hdet.symm
        rw [hid]; exact dvd_add (dvd_mul_of_dvd_right hcdvd _) (dvd_mul_of_dvd_right htdvd _)
      have hdv : (Q : ℤ) ∣ ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) := by
        have hid : ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) =
            s₁ * (((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) * z₁.im + ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) * z₁.re) -
            z₁.im * (((uv₁.1 : ℤ) - (uv₂.1 : ℤ)) * s₁ - ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) * r₁) := by
          linear_combination ((uv₁.2 : ℤ) - (uv₂.2 : ℤ)) * hdet.symm
        rw [hid]; exact dvd_sub (dvd_mul_of_dvd_right hcdvd _) (dvd_mul_of_dvd_right htdvd _)
      have hu_lt1 : uv₁.1 < Q := Finset.mem_range.mp hu1
      have hu_lt2 : uv₂.1 < Q := Finset.mem_range.mp hu2
      have hv_lt1 : uv₁.2 < Q := Finset.mem_range.mp hw1
      have hv_lt2 : uv₂.2 < Q := Finset.mem_range.mp hw2
      rcases hdu with ⟨ku, hku⟩
      rcases hdv with ⟨kv, hkv⟩
      have hku0 : ku = 0 := by nlinarith
      have hkv0 : kv = 0 := by nlinarith
      have hu_eq : (uv₁.1 : ℤ) = (uv₂.1 : ℤ) := by linarith [show (uv₁.1 : ℤ) - (uv₂.1 : ℤ) = 0 by rw [hku, hku0, mul_zero]]
      have hv_eq : (uv₁.2 : ℤ) = (uv₂.2 : ℤ) := by linarith [show (uv₁.2 : ℤ) - (uv₂.2 : ℤ) = 0 by rw [hkv, hkv0, mul_zero]]
      exact Prod.ext (by exact_mod_cast hu_eq) (by exact_mod_cast hv_eq)
  rwa [Finset.card_range] at hle

/-- Exact `S₁` average over odd residues `b₀ ∈ range Q`:
`(∑ b₀ ∈ (range Q).filter Odd, countB1ModQ P₀ k S z₁ z₂ b₀) / Q^2 =
 (4 * 4^k) * (|validWMod2 k 3 z₁ z₂| / (8 * 4^k)^2) * oddLocalDensityS0 P₀ S z₁ z₂`. -/
theorem sum_countB1ModQ_odd_eq {P₀ r k : ℕ} {S : Finset ℕ} (hS : S ∈ bonfSubsets P₀ r)
    {z₁ z₂ : GaussianInt} (hprim1 : IsPrimitive z₁) (hprim2 : IsPrimitive z₂) :
    (((∑ b₀ ∈ (Finset.range (fullModS0 P₀ k S z₁ z₂)).filter Odd,
        countB1ModQ P₀ k S z₁ z₂ b₀ : ℕ) : ℝ)) / ((fullModS0 P₀ k S z₁ z₂ : ℝ) ^ 2) =
      (4 * (4 ^ k : ℝ)) * (((validWMod2 k 3 z₁ z₂).card : ℝ) / ((8 * (4 ^ k : ℝ)) ^ 2)) *
      oddLocalDensityS0 P₀ S z₁ z₂ := by
  set Q₂ : ℕ := 8 * 4 ^ k
  set P := relPrimesS0 P₀ S z₁ z₂
  have hQ2_eq : 4 ^ k * 2 ^ 3 = Q₂ := by dsimp only [Q₂]; ring
  -- Prove exact natural product formula by induction on `T ⊆ P`:
  -- `∑ b₀ ∈ (range M).filter Odd, #{uv ∈ Valid_T : 4^k * b₀^2 ≡ u z₁.im + v z₁.re (mod M)}
  --   = (4 * 4^k) * (validWMod2 k 3 z₁ z₂).card * ∏ p ∈ T, (validModPrimeS0 P₀ S z₁ z₂ p).card`
  have hcrt_b : ∀ T : Finset ℕ, T ⊆ P →
      let M := Q₂ * ∏ p ∈ T, p
      (∑ b₀ ∈ (Finset.range M).filter Odd,
        ((Finset.range M ×ˢ Finset.range M).filter (fun uv =>
          (((uv.1 % 4 = 1 ∧ uv.2 % 4 = 0) ∨ (uv.1 % 4 = 3 ∧ uv.2 % 4 = 2)) ∧
           (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
           (((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
           ∀ p ∈ T, validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ)) ∧
          ((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) % (M : ℤ) =
            ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (M : ℤ))).card) =
      (4 * 4 ^ k) * (validWMod2 k 3 z₁ z₂).card * ∏ p ∈ T, (validModPrimeS0 P₀ S z₁ z₂ p).card := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.prod_empty, mul_one]
      have hterm : ∀ b₀ ∈ (Finset.range Q₂).filter Odd,
          ((Finset.range Q₂ ×ˢ Finset.range Q₂).filter (fun uv =>
            (((uv.1 % 4 = 1 ∧ uv.2 % 4 = 0) ∨ (uv.1 % 4 = 3 ∧ uv.2 % 4 = 2)) ∧
             (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
             (((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
             ∀ p ∈ (∅ : Finset ℕ), validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ)) ∧
            ((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) % (Q₂ : ℤ) =
              ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q₂ : ℤ))).card =
          (validWMod2 k 3 z₁ z₂).card := by
        intro b₀ hb₀
        have hodd : Odd b₀ := (Finset.mem_filter.mp hb₀).2
        have hb2_mod : ((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) % (Q₂ : ℤ) = (4 ^ k : ℤ) := by
          rcases hodd with ⟨m, rfl⟩
          have hsq : ((2 * m + 1 : ℕ) : ℤ) ^ 2 = 1 + 8 * ((m : ℤ) * ((m : ℤ) + 1) / 2) := by
            have hev : (2 : ℤ) ∣ (m : ℤ) * ((m : ℤ) + 1) := by
              rcases Int.even_or_odd (m : ℤ) with ⟨t, ht⟩ | ⟨t, ht⟩
              · exact ⟨t * ((m : ℤ) + 1), by rw [ht]; ring⟩
              · exact ⟨(m : ℤ) * (t + 1), by rw [ht]; ring⟩
            have hmul := Int.mul_ediv_cancel' hev
            push_cast; linarith [show (2 * (m : ℤ) + 1) ^ 2 = 1 + 4 * ((m : ℤ) * ((m : ℤ) + 1)) by ring]
          rw [hsq]
          have hrew : (4 ^ k : ℤ) * (1 + 8 * ((m : ℤ) * ((m : ℤ) + 1) / 2)) =
              (4 ^ k : ℤ) + (Q₂ : ℤ) * ((m : ℤ) * ((m : ℤ) + 1) / 2) := by
            dsimp only [Q₂]; push_cast; ring
          rw [hrew, Int.add_mul_emod_self_left]
          exact Int.emod_eq_of_lt (by positivity) (by dsimp only [Q₂]; push_cast; linarith [show (0 : ℤ) < 4 ^ k by positivity])
        unfold validWMod2
        rw [hQ2_eq]
        congr 1; ext uv
        simp only [Finset.mem_filter, Finset.notMem_empty, false_implies, implies_true, and_true, Q₂]
        constructor
        · rintro ⟨hr, ⟨hp, h1, h2⟩, _⟩; exact ⟨hr, hp, h1, h2⟩
        · rintro ⟨hr, hp, h1, h2⟩
          refine ⟨hr, ⟨hp, h1, h2⟩, ?_⟩
          have hQ2Z : (8 * (4 ^ k : ℤ)) = ((8 * 4 ^ k : ℕ) : ℤ) := by push_cast; rfl
          rw [← hQ2Z] at hb2_mod ⊢
          rw [hb2_mod, h1]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hodd_card : ((Finset.range Q₂).filter Odd).card = 4 * 4 ^ k := by
        have hbij : ((Finset.range Q₂).filter Odd).card = (Finset.range (4 * 4 ^ k)).card := by
          refine Finset.card_bij (fun b _ => b / 2) ?_ ?_ ?_
          · intro b hb
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
            exact Finset.mem_range.mpr (by dsimp only [Q₂] at hlt; omega)
          · intro b₁ hb₁ b₂ hb₂ heq
            rcases (Finset.mem_filter.mp hb₁).2 with ⟨m₁, hm₁⟩
            rcases (Finset.mem_filter.mp hb₂).2 with ⟨m₂, hm₂⟩
            omega
          · intro j hj
            have hlt := Finset.mem_range.mp hj
            refine ⟨2 * j + 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp only [Q₂]; omega), ⟨j, rfl⟩⟩, by omega⟩
        rw [hbij, Finset.card_range]
      rw [hodd_card]
    | insert q T hqT ih =>
      intro hsub
      have hqP : q ∈ P := hsub (Finset.mem_insert_self q T)
      have hTP : T ⊆ P := (Finset.subset_insert q T).trans hsub
      have hqs := relPrimesS0_spec hS hqP
      set M := Q₂ * ∏ p ∈ T, p
      have hM_pos : 0 < M := Nat.mul_pos (by dsimp only [Q₂]; positivity)
        (Finset.prod_pos (fun p hp => (relPrimesS0_spec hS (hTP hp)).1.pos))
      have hq_pos : 0 < q := hqs.1.pos
      have hcop : Nat.Coprime M q := by
        refine Nat.Coprime.mul_left ?_ ?_
        · have h2 : Q₂ = 2 ^ (2 * k + 3) := by
            dsimp only [Q₂]; rw [show 4 = 2 ^ 2 by norm_num, ← pow_mul, pow_add, show 2 ^ 3 = 8 by norm_num]; ring
          rw [h2]
          exact Nat.Coprime.pow_left _ (Nat.prime_two.coprime_iff_not_dvd.mpr
            (by rcases hqs.2.1 with ⟨m, hm⟩; intro ⟨t, ht⟩; omega))
        · refine Nat.Coprime.prod_left (fun p hp => ?_)
          exact (Nat.coprime_primes (relPrimesS0_spec hS (hTP hp)).1 hqs.1).mpr (fun heq => hqT (heq ▸ hp))
      have hM'_eq : Q₂ * ∏ p ∈ insert q T, p = M * q := by
        rw [Finset.prod_insert hqT]; dsimp only [M]; ring
      let _ : NeZero M := ⟨hM_pos.ne'⟩
      let _ : NeZero q := ⟨hq_pos.ne'⟩
      let _ : NeZero (M * q) := ⟨(Nat.mul_pos hM_pos hq_pos).ne'⟩
      let e := ZMod.chineseRemainder hcop
      -- CRT bijection on `(b₀, (u, v))` modulo `M * q` <-> `((b_M, uv_M), (b_q, uv_q))`
      have h2M : 2 ∣ M := dvd_mul_of_dvd_left ⟨4 * 4 ^ k, by dsimp only [Q₂]; ring⟩ _
      have h4M : 4 ∣ M := dvd_mul_of_dvd_left ⟨2 * 4 ^ k, by dsimp only [Q₂]; ring⟩ _
      have hQ2M : (Q₂ : ℤ) ∣ (M : ℤ) := by dsimp only [M]; push_cast; exact dvd_mul_right _ _
      have hpM : ∀ p ∈ T, (p : ℤ) ∣ (M : ℤ) := fun p hp => by
        exact_mod_cast dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hp) Q₂
      set S_all := ((Finset.range (M * q)).filter Odd).sigma (fun b₀ =>
        (Finset.range (M * q) ×ˢ Finset.range (M * q)).filter (fun uv =>
          (((uv.1 % 4 = 1 ∧ uv.2 % 4 = 0) ∨ (uv.1 % 4 = 3 ∧ uv.2 % 4 = 2)) ∧
           (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
           (((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
           ∀ p ∈ insert q T, validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ)) ∧
          ((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) % ((M * q : ℕ) : ℤ) =
            ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % ((M * q : ℕ) : ℤ)))
      set S_M := ((Finset.range M).filter Odd).sigma (fun b₀ =>
        (Finset.range M ×ˢ Finset.range M).filter (fun uv =>
          (((uv.1 % 4 = 1 ∧ uv.2 % 4 = 0) ∨ (uv.1 % 4 = 3 ∧ uv.2 % 4 = 2)) ∧
           (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
           (((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
           ∀ p ∈ T, validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ)) ∧
          ((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) % (M : ℤ) =
            ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (M : ℤ)))
      set S_q := (Finset.range q).sigma (fun b₀ =>
        (validModPrimeS0 P₀ S z₁ z₂ q).filter (fun uv =>
          ((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) % (q : ℤ) =
            ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (q : ℤ)))
      have hcard_all : S_all.card = (S_M ×ˢ S_q).card := by
        refine Finset.card_bij
          (fun x _ => (⟨x.1 % M, (x.2.1 % M, x.2.2 % M)⟩, ⟨x.1 % q, (x.2.1 % q, x.2.2 % q)⟩)) ?_ ?_ ?_
        · intro x hx
          rcases Finset.mem_sigma.mp hx with ⟨hb, huv⟩
          rcases Finset.mem_filter.mp hb with ⟨_, hodd⟩
          rcases Finset.mem_filter.mp huv with ⟨_, ⟨hpr, him1, him2, hall⟩, hbeq⟩
          have hoddM : Odd (x.1 % M) := by
            rw [Nat.odd_iff] at hodd ⊢; rwa [Nat.mod_mod_of_dvd _ h2M]
          have hbeq_M : ((4 ^ k : ℤ) * ((x.1 % M : ℕ) : ℤ) ^ 2) % (M : ℤ) =
              (((x.2.1 % M : ℕ) : ℤ) * z₁.im + ((x.2.2 % M : ℕ) : ℤ) * z₁.re) % (M : ℤ) := by
            have hdM : (M : ℤ) ∣ ((M * q : ℕ) : ℤ) := by push_cast; exact dvd_mul_right _ _
            have h0 : ((4 ^ k : ℤ) * (x.1 : ℤ) ^ 2) % (M : ℤ) =
                ((x.2.1 : ℤ) * z₁.im + (x.2.2 : ℤ) * z₁.re) % (M : ℤ) := by
              rw [← Int.emod_emod_of_dvd _ hdM, hbeq, Int.emod_emod_of_dvd _ hdM]
            have h1 : ((x.1 % M : ℕ) : ℤ) ≡ (x.1 : ℤ) [ZMOD (M : ℤ)] := by
              change ((x.1 % M : ℕ) : ℤ) % (M : ℤ) = (x.1 : ℤ) % (M : ℤ); rw [Int.natCast_emod, Int.emod_emod]
            have h2 : ((x.2.1 % M : ℕ) : ℤ) ≡ (x.2.1 : ℤ) [ZMOD (M : ℤ)] := by
              change ((x.2.1 % M : ℕ) : ℤ) % (M : ℤ) = (x.2.1 : ℤ) % (M : ℤ); rw [Int.natCast_emod, Int.emod_emod]
            have h3 : ((x.2.2 % M : ℕ) : ℤ) ≡ (x.2.2 : ℤ) [ZMOD (M : ℤ)] := by
              change ((x.2.2 % M : ℕ) : ℤ) % (M : ℤ) = (x.2.2 : ℤ) % (M : ℤ); rw [Int.natCast_emod, Int.emod_emod]
            have hl := (h1.pow 2).mul_left (4 ^ k : ℤ)
            have hr := (h2.mul_right z₁.im).add (h3.mul_right z₁.re)
            exact (hl.trans h0).trans hr.symm
          have hbeq_q : ((4 ^ k : ℤ) * ((x.1 % q : ℕ) : ℤ) ^ 2) % (q : ℤ) =
              (((x.2.1 % q : ℕ) : ℤ) * z₁.im + ((x.2.2 % q : ℕ) : ℤ) * z₁.re) % (q : ℤ) := by
            have hdq : (q : ℤ) ∣ ((M * q : ℕ) : ℤ) := by push_cast; exact dvd_mul_left _ _
            have h0 : ((4 ^ k : ℤ) * (x.1 : ℤ) ^ 2) % (q : ℤ) =
                ((x.2.1 : ℤ) * z₁.im + (x.2.2 : ℤ) * z₁.re) % (q : ℤ) := by
              rw [← Int.emod_emod_of_dvd _ hdq, hbeq, Int.emod_emod_of_dvd _ hdq]
            have h1 : ((x.1 % q : ℕ) : ℤ) ≡ (x.1 : ℤ) [ZMOD (q : ℤ)] := by
              change ((x.1 % q : ℕ) : ℤ) % (q : ℤ) = (x.1 : ℤ) % (q : ℤ); rw [Int.natCast_emod, Int.emod_emod]
            have h2 : ((x.2.1 % q : ℕ) : ℤ) ≡ (x.2.1 : ℤ) [ZMOD (q : ℤ)] := by
              change ((x.2.1 % q : ℕ) : ℤ) % (q : ℤ) = (x.2.1 : ℤ) % (q : ℤ); rw [Int.natCast_emod, Int.emod_emod]
            have h3 : ((x.2.2 % q : ℕ) : ℤ) ≡ (x.2.2 : ℤ) [ZMOD (q : ℤ)] := by
              change ((x.2.2 % q : ℕ) : ℤ) % (q : ℤ) = (x.2.2 : ℤ) % (q : ℤ); rw [Int.natCast_emod, Int.emod_emod]
            have hl := (h1.pow 2).mul_left (4 ^ k : ℤ)
            have hr := (h2.mul_right z₁.im).add (h3.mul_right z₁.re)
            exact (hl.trans h0).trans hr.symm
          refine Finset.mem_product.mpr ⟨Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM_pos), hoddM⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM_pos), Finset.mem_range.mpr (Nat.mod_lt _ hM_pos)⟩,
              ⟨?_, ?_, ?_, fun p hp => ?_⟩, hbeq_M⟩⟩,
            Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hq_pos),
              Finset.mem_filter.mpr ⟨?_, hbeq_q⟩⟩⟩
          · rw [Nat.mod_mod_of_dvd _ h4M, Nat.mod_mod_of_dvd _ h4M]; exact hpr
          · have h1 : ((x.2.1 % M : ℕ) : ℤ) ≡ (x.2.1 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change ((x.2.1 % M : ℕ) : ℤ) % (Q₂ : ℤ) = (x.2.1 : ℤ) % (Q₂ : ℤ)
              rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have h2 : ((x.2.2 % M : ℕ) : ℤ) ≡ (x.2.2 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change ((x.2.2 % M : ℕ) : ℤ) % (Q₂ : ℤ) = (x.2.2 : ℤ) % (Q₂ : ℤ)
              rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have hc := (h1.mul_right z₁.im).add (h2.mul_right z₁.re)
            change _ % (Q₂ : ℤ) = _ % (Q₂ : ℤ) at hc; rw [hc, him1]
          · have h1 : ((x.2.1 % M : ℕ) : ℤ) ≡ (x.2.1 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change ((x.2.1 % M : ℕ) : ℤ) % (Q₂ : ℤ) = (x.2.1 : ℤ) % (Q₂ : ℤ)
              rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have h2 : ((x.2.2 % M : ℕ) : ℤ) ≡ (x.2.2 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change ((x.2.2 % M : ℕ) : ℤ) % (Q₂ : ℤ) = (x.2.2 : ℤ) % (Q₂ : ℤ)
              rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have hc := (h1.mul_right z₂.im).add (h2.mul_right z₂.re)
            change _ % (Q₂ : ℤ) = _ % (Q₂ : ℤ) at hc; rw [hc, him2]
          · have hpv := hall p (Finset.mem_insert_of_mem hp)
            have hdM := hpM p hp
            have hdu : (p : ℤ) ∣ ((x.2.1 % M : ℕ) : ℤ) ↔ (p : ℤ) ∣ (x.2.1 : ℤ) := by
              rw [Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ hdM]
            have hdv : (p : ℤ) ∣ ((x.2.2 % M : ℕ) : ℤ) ↔ (p : ℤ) ∣ (x.2.2 : ℤ) := by
              rw [Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ hdM]
            have hdim : ∀ z : GaussianInt,
                (p : ℤ) ∣ (((x.2.1 % M : ℕ) : ℤ) * z.im + ((x.2.2 % M : ℕ) : ℤ) * z.re) ↔
                (p : ℤ) ∣ ((x.2.1 : ℤ) * z.im + (x.2.2 : ℤ) * z.re) := fun z => by
              rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
              have h1 : ((x.2.1 % M : ℕ) : ℤ) ≡ (x.2.1 : ℤ) [ZMOD (p : ℤ)] := by
                change ((x.2.1 % M : ℕ) : ℤ) % (p : ℤ) = (x.2.1 : ℤ) % (p : ℤ)
                rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hdM]
              have h2 : ((x.2.2 % M : ℕ) : ℤ) ≡ (x.2.2 : ℤ) [ZMOD (p : ℤ)] := by
                change ((x.2.2 % M : ℕ) : ℤ) % (p : ℤ) = (x.2.2 : ℤ) % (p : ℤ)
                rw [Int.natCast_emod, Int.emod_emod_of_dvd _ hdM]
              have hc := (h1.mul_right z.im).add (h2.mul_right z.re)
              change _ % (p : ℤ) = _ % (p : ℤ) at hc; rw [hc]
            exact ⟨fun h => ⟨hdu.mpr (hpv.1 h).1, hdv.mpr (hpv.1 h).2⟩,
              fun h => ⟨(hpv.2 h).1.imp id (fun hn => by rwa [hdim z₁]),
                        (hpv.2 h).2.imp id (fun hn => by rwa [hdim z₂])⟩⟩
          · unfold validModPrimeS0
            rw [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range]
            refine ⟨⟨Nat.mod_lt _ hq_pos, Nat.mod_lt _ hq_pos⟩, ?_⟩
            have hqv := hall q (Finset.mem_insert_self q T)
            have hdu : (q : ℤ) ∣ ((x.2.1 % q : ℕ) : ℤ) ↔ (q : ℤ) ∣ (x.2.1 : ℤ) := by
              rw [Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod]
            have hdv : (q : ℤ) ∣ ((x.2.2 % q : ℕ) : ℤ) ↔ (q : ℤ) ∣ (x.2.2 : ℤ) := by
              rw [Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod]
            have hdim : ∀ z : GaussianInt,
                (q : ℤ) ∣ (((x.2.1 % q : ℕ) : ℤ) * z.im + ((x.2.2 % q : ℕ) : ℤ) * z.re) ↔
                (q : ℤ) ∣ ((x.2.1 : ℤ) * z.im + (x.2.2 : ℤ) * z.re) := fun z => by
              rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
              have h1 : ((x.2.1 % q : ℕ) : ℤ) ≡ (x.2.1 : ℤ) [ZMOD (q : ℤ)] := by
                change ((x.2.1 % q : ℕ) : ℤ) % (q : ℤ) = (x.2.1 : ℤ) % (q : ℤ); rw [Int.natCast_emod, Int.emod_emod]
              have h2 : ((x.2.2 % q : ℕ) : ℤ) ≡ (x.2.2 : ℤ) [ZMOD (q : ℤ)] := by
                change ((x.2.2 % q : ℕ) : ℤ) % (q : ℤ) = (x.2.2 : ℤ) % (q : ℤ); rw [Int.natCast_emod, Int.emod_emod]
              have hc := (h1.mul_right z.im).add (h2.mul_right z.re)
              change _ % (q : ℤ) = _ % (q : ℤ) at hc; rw [hc]
            exact ⟨fun h => ⟨hdu.mpr (hqv.1 h).1, hdv.mpr (hqv.1 h).2⟩,
              fun h => ⟨(hqv.2 h).1.imp id (fun hn => by rwa [hdim z₁]),
                        (hqv.2 h).2.imp id (fun hn => by rwa [hdim z₂])⟩⟩
        · intro x₁ hx₁ x₂ hx₂ heq
          rcases Finset.mem_sigma.mp hx₁ with ⟨hb1, huv1⟩
          rcases Finset.mem_sigma.mp hx₂ with ⟨hb2, huv2⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp huv1).1 with ⟨hu1, hv1⟩
          rcases Finset.mem_product.mp (Finset.mem_filter.mp huv2).1 with ⟨hu2, hv2⟩
          have hb_lt1 := Finset.mem_range.mp (Finset.mem_filter.mp hb1).1
          have hb_lt2 := Finset.mem_range.mp (Finset.mem_filter.mp hb2).1
          have hbm : x₁.1 % M = x₂.1 % M := congrArg (fun y => y.1.1) heq
          have hbq : x₁.1 % q = x₂.1 % q := congrArg (fun y => y.2.1) heq
          have hcm_b : x₁.1 ≡ x₂.1 [MOD M * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hbm, hbq⟩
          change x₁.1 % (M * q) = x₂.1 % (M * q) at hcm_b
          rw [Nat.mod_eq_of_lt hb_lt1, Nat.mod_eq_of_lt hb_lt2] at hcm_b
          have h1s := congrArg (fun y => y.1) heq
          have h2s := congrArg (fun y => y.2) heq
          have hum : x₁.2.1 % M = x₂.2.1 % M := congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp h1s).2)
          have hvm : x₁.2.2 % M = x₂.2.2 % M := congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp h1s).2)
          have huq : x₁.2.1 % q = x₂.2.1 % q := congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp h2s).2)
          have hvq : x₁.2.2 % q = x₂.2.2 % q := congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp h2s).2)
          have hcm_u : x₁.2.1 ≡ x₂.2.1 [MOD M * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hum, huq⟩
          have hcm_v : x₁.2.2 ≡ x₂.2.2 [MOD M * q] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hvm, hvq⟩
          change x₁.2.1 % (M * q) = x₂.2.1 % (M * q) at hcm_u
          change x₁.2.2 % (M * q) = x₂.2.2 % (M * q) at hcm_v
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hu1), Nat.mod_eq_of_lt (Finset.mem_range.mp hu2)] at hcm_u
          rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hv1), Nat.mod_eq_of_lt (Finset.mem_range.mp hv2)] at hcm_v
          exact Sigma.ext hcm_b (heq_of_eq (Prod.ext hcm_u hcm_v))
        · intro y hy
          rcases Finset.mem_product.mp hy with ⟨hyM, hyq⟩
          rcases Finset.mem_sigma.mp hyM with ⟨hbM, huvM⟩
          rcases Finset.mem_sigma.mp hyq with ⟨hbq, huvq⟩
          rcases Finset.mem_filter.mp hbM with ⟨hbM_lt, hoddM⟩
          rcases Finset.mem_filter.mp huvM with ⟨huvM_rng, ⟨hpr, him1, him2, hallT⟩, hbeqM⟩
          rcases Finset.mem_product.mp huvM_rng with ⟨huM_lt, hvM_lt⟩
          rcases Finset.mem_filter.mp huvq with ⟨hvalq_mem, hbeqq⟩
          rcases Finset.mem_filter.mp hvalq_mem with ⟨huvq_rng, hvalq⟩
          rcases Finset.mem_product.mp huvq_rng with ⟨huq_lt, hvq_lt⟩
          let lift : ℕ → ℕ → ℕ := fun a b => (e.symm ((a : ZMod M), (b : ZMod q))).val
          have hlift : ∀ a b, a < M → b < q → lift a b < M * q ∧ lift a b % M = a ∧ lift a b % q = b := by
            intro a b ha hb
            refine ⟨ZMod.val_lt _, ?_, ?_⟩
            · have h1 : (lift a b : ZMod M) = (a : ZMod M) := by
                have he := congrArg Prod.fst (e.apply_symm_apply ((a : ZMod M), (b : ZMod q)))
                have hcast : (e (lift a b : ZMod (M * q))).1 = (lift a b : ZMod M) := by simp [e]
                rw [← hcast, show (lift a b : ZMod (M * q)) = e.symm ((a : ZMod M), (b : ZMod q)) from
                  ZMod.natCast_zmod_val _]; exact he
              have hv := congrArg ZMod.val h1
              rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ha] at hv
            · have h1 : (lift a b : ZMod q) = (b : ZMod q) := by
                have he := congrArg Prod.snd (e.apply_symm_apply ((a : ZMod M), (b : ZMod q)))
                have hcast : (e (lift a b : ZMod (M * q))).2 = (lift a b : ZMod q) := by simp [e]
                rw [← hcast, show (lift a b : ZMod (M * q)) = e.symm ((a : ZMod M), (b : ZMod q)) from
                  ZMod.natCast_zmod_val _]; exact he
              have hv := congrArg ZMod.val h1
              rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hb] at hv
          obtain ⟨hb_lt, hb_m, hb_q⟩ := hlift y.1.1 y.2.1 (Finset.mem_range.mp hbM_lt) (Finset.mem_range.mp hbq)
          obtain ⟨hu_lt, hu_m, hu_q⟩ := hlift y.1.2.1 y.2.2.1 (Finset.mem_range.mp huM_lt) (Finset.mem_range.mp huq_lt)
          obtain ⟨hv_lt, hv_m, hv_q⟩ := hlift y.1.2.2 y.2.2.2 (Finset.mem_range.mp hvM_lt) (Finset.mem_range.mp hvq_lt)
          set b0 := lift y.1.1 y.2.1
          set u0 := lift y.1.2.1 y.2.2.1
          set v0 := lift y.1.2.2 y.2.2.2
          refine ⟨⟨b0, (u0, v0)⟩, ?_, Prod.ext (Sigma.ext hb_m (heq_of_eq (Prod.ext hu_m hv_m)))
            (Sigma.ext hb_q (heq_of_eq (Prod.ext hu_q hv_q)))⟩
          have hodd0 : Odd b0 := by rw [Nat.odd_iff] at hoddM ⊢; rwa [← Nat.mod_mod_of_dvd b0 h2M, hb_m]
          have hbeq0 : ((4 ^ k : ℤ) * (b0 : ℤ) ^ 2) % ((M * q : ℕ) : ℤ) =
              ((u0 : ℤ) * z₁.im + (v0 : ℤ) * z₁.re) % ((M * q : ℕ) : ℤ) := by
            have hM_con : ((4 ^ k : ℤ) * (b0 : ℤ) ^ 2) ≡ ((u0 : ℤ) * z₁.im + (v0 : ℤ) * z₁.re) [ZMOD (M : ℤ)] := by
              have h1 : (b0 : ℤ) ≡ (y.1.1 : ℤ) [ZMOD (M : ℤ)] := by
                change (b0 : ℤ) % (M : ℤ) = (y.1.1 : ℤ) % (M : ℤ); rw [← hb_m, Int.natCast_emod, Int.emod_emod]
              have h2 : (u0 : ℤ) ≡ (y.1.2.1 : ℤ) [ZMOD (M : ℤ)] := by
                change (u0 : ℤ) % (M : ℤ) = (y.1.2.1 : ℤ) % (M : ℤ); rw [← hu_m, Int.natCast_emod, Int.emod_emod]
              have h3 : (v0 : ℤ) ≡ (y.1.2.2 : ℤ) [ZMOD (M : ℤ)] := by
                change (v0 : ℤ) % (M : ℤ) = (y.1.2.2 : ℤ) % (M : ℤ); rw [← hv_m, Int.natCast_emod, Int.emod_emod]
              exact (((h1.pow 2).mul_left (4 ^ k : ℤ)).trans hbeqM).trans ((h2.mul_right z₁.im).add (h3.mul_right z₁.re)).symm
            have hq_con : ((4 ^ k : ℤ) * (b0 : ℤ) ^ 2) ≡ ((u0 : ℤ) * z₁.im + (v0 : ℤ) * z₁.re) [ZMOD (q : ℤ)] := by
              have h1 : (b0 : ℤ) ≡ (y.2.1 : ℤ) [ZMOD (q : ℤ)] := by
                change (b0 : ℤ) % (q : ℤ) = (y.2.1 : ℤ) % (q : ℤ); rw [← hb_q, Int.natCast_emod, Int.emod_emod]
              have h2 : (u0 : ℤ) ≡ (y.2.2.1 : ℤ) [ZMOD (q : ℤ)] := by
                change (u0 : ℤ) % (q : ℤ) = (y.2.2.1 : ℤ) % (q : ℤ); rw [← hu_q, Int.natCast_emod, Int.emod_emod]
              have h3 : (v0 : ℤ) ≡ (y.2.2.2 : ℤ) [ZMOD (q : ℤ)] := by
                change (v0 : ℤ) % (q : ℤ) = (y.2.2.2 : ℤ) % (q : ℤ); rw [← hv_q, Int.natCast_emod, Int.emod_emod]
              exact (((h1.pow 2).mul_left (4 ^ k : ℤ)).trans hbeqq).trans ((h2.mul_right z₁.im).add (h3.mul_right z₁.re)).symm
            have hcopZ : IsCoprime (M : ℤ) (q : ℤ) := Int.isCoprime_iff_gcd_eq_one.mpr (by rw [Int.gcd_natCast_natCast]; exact hcop)
            have hd1 : (M : ℤ) ∣ ((4 ^ k : ℤ) * (b0 : ℤ) ^ 2 - ((u0 : ℤ) * z₁.im + (v0 : ℤ) * z₁.re)) :=
              Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hM_con)
            have hd2 : (q : ℤ) ∣ ((4 ^ k : ℤ) * (b0 : ℤ) ^ 2 - ((u0 : ℤ) * z₁.im + (v0 : ℤ) * z₁.re)) :=
              Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hq_con)
            have hdm : ((M * q : ℕ) : ℤ) ∣ ((4 ^ k : ℤ) * (b0 : ℤ) ^ 2 - ((u0 : ℤ) * z₁.im + (v0 : ℤ) * z₁.re)) := by
              push_cast; exact hcopZ.mul_dvd hd1 hd2
            exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdm)
          refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hodd0⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hu_lt, Finset.mem_range.mpr hv_lt⟩,
              ⟨?_, ?_, ?_, fun p hp => ?_⟩, hbeq0⟩⟩
          · rw [← Nat.mod_mod_of_dvd u0 h4M, ← Nat.mod_mod_of_dvd v0 h4M, hu_m, hv_m]; exact hpr
          · have h1 : (u0 : ℤ) ≡ (y.1.2.1 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change (u0 : ℤ) % (Q₂ : ℤ) = (y.1.2.1 : ℤ) % (Q₂ : ℤ)
              rw [← hu_m, Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have h2 : (v0 : ℤ) ≡ (y.1.2.2 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change (v0 : ℤ) % (Q₂ : ℤ) = (y.1.2.2 : ℤ) % (Q₂ : ℤ)
              rw [← hv_m, Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have hc := (h1.mul_right z₁.im).add (h2.mul_right z₁.re)
            change _ % (Q₂ : ℤ) = _ % (Q₂ : ℤ) at hc; rw [hc, him1]
          · have h1 : (u0 : ℤ) ≡ (y.1.2.1 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change (u0 : ℤ) % (Q₂ : ℤ) = (y.1.2.1 : ℤ) % (Q₂ : ℤ)
              rw [← hu_m, Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have h2 : (v0 : ℤ) ≡ (y.1.2.2 : ℤ) [ZMOD (Q₂ : ℤ)] := by
              change (v0 : ℤ) % (Q₂ : ℤ) = (y.1.2.2 : ℤ) % (Q₂ : ℤ)
              rw [← hv_m, Int.natCast_emod, Int.emod_emod_of_dvd _ hQ2M]
            have hc := (h1.mul_right z₂.im).add (h2.mul_right z₂.re)
            change _ % (Q₂ : ℤ) = _ % (Q₂ : ℤ) at hc; rw [hc, him2]
          · rcases Finset.mem_insert.mp hp with hpq | hpT
            · rw [hpq]
              have hdu : (q : ℤ) ∣ (u0 : ℤ) ↔ (q : ℤ) ∣ (y.2.2.1 : ℤ) := by
                rw [← hu_q, Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod]
              have hdv : (q : ℤ) ∣ (v0 : ℤ) ↔ (q : ℤ) ∣ (y.2.2.2 : ℤ) := by
                rw [← hv_q, Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod]
              have hdim : ∀ z : GaussianInt,
                  (q : ℤ) ∣ ((u0 : ℤ) * z.im + (v0 : ℤ) * z.re) ↔
                  (q : ℤ) ∣ ((y.2.2.1 : ℤ) * z.im + (y.2.2.2 : ℤ) * z.re) := fun z => by
                rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
                have h1 : (u0 : ℤ) ≡ (y.2.2.1 : ℤ) [ZMOD (q : ℤ)] := by
                  change (u0 : ℤ) % (q : ℤ) = (y.2.2.1 : ℤ) % (q : ℤ); rw [← hu_q, Int.natCast_emod, Int.emod_emod]
                have h2 : (v0 : ℤ) ≡ (y.2.2.2 : ℤ) [ZMOD (q : ℤ)] := by
                  change (v0 : ℤ) % (q : ℤ) = (y.2.2.2 : ℤ) % (q : ℤ); rw [← hv_q, Int.natCast_emod, Int.emod_emod]
                have hc := (h1.mul_right z.im).add (h2.mul_right z.re)
                change _ % (q : ℤ) = _ % (q : ℤ) at hc; rw [hc]
              exact ⟨fun h => ⟨hdu.mpr (hvalq.1 h).1, hdv.mpr (hvalq.1 h).2⟩,
                fun h => ⟨(hvalq.2 h).1.imp id (fun hn => by rwa [hdim z₁]),
                          (hvalq.2 h).2.imp id (fun hn => by rwa [hdim z₂])⟩⟩
            · have hpv := hallT p hpT
              have hdM := hpM p hpT
              have hdu : (p : ℤ) ∣ (u0 : ℤ) ↔ (p : ℤ) ∣ (y.1.2.1 : ℤ) := by
                rw [← hu_m, Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ hdM]
              have hdv : (p : ℤ) ∣ (v0 : ℤ) ↔ (p : ℤ) ∣ (y.1.2.2 : ℤ) := by
                rw [← hv_m, Int.natCast_emod, Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero, Int.emod_emod_of_dvd _ hdM]
              have hdim : ∀ z : GaussianInt,
                  (p : ℤ) ∣ ((u0 : ℤ) * z.im + (v0 : ℤ) * z.re) ↔
                  (p : ℤ) ∣ ((y.1.2.1 : ℤ) * z.im + (y.1.2.2 : ℤ) * z.re) := fun z => by
                rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
                have h1 : (u0 : ℤ) ≡ (y.1.2.1 : ℤ) [ZMOD (p : ℤ)] := by
                  change (u0 : ℤ) % (p : ℤ) = (y.1.2.1 : ℤ) % (p : ℤ)
                  rw [← hu_m, Int.natCast_emod, Int.emod_emod_of_dvd _ hdM]
                have h2 : (v0 : ℤ) ≡ (y.1.2.2 : ℤ) [ZMOD (p : ℤ)] := by
                  change (v0 : ℤ) % (p : ℤ) = (y.1.2.2 : ℤ) % (p : ℤ)
                  rw [← hv_m, Int.natCast_emod, Int.emod_emod_of_dvd _ hdM]
                have hc := (h1.mul_right z.im).add (h2.mul_right z.re)
                change _ % (p : ℤ) = _ % (p : ℤ) at hc; rw [hc]
              exact ⟨fun h => ⟨hdu.mpr (hpv.1 h).1, hdv.mpr (hpv.1 h).2⟩,
                fun h => ⟨(hpv.2 h).1.imp id (fun hn => by rwa [hdim z₁]),
                          (hpv.2 h).2.imp id (fun hn => by rwa [hdim z₂])⟩⟩
      dsimp only
      rw [hM'_eq]
      have h1 : S_all.card = ∑ b₀ ∈ (Finset.range (M * q)).filter Odd,
          ((Finset.range (M * q) ×ˢ Finset.range (M * q)).filter (fun uv =>
            (((uv.1 % 4 = 1 ∧ uv.2 % 4 = 0) ∨ (uv.1 % 4 = 3 ∧ uv.2 % 4 = 2)) ∧
             (((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
             (((uv.1 : ℤ) * z₂.im + (uv.2 : ℤ) * z₂.re) % (Q₂ : ℤ) = (4 ^ k : ℤ)) ∧
             ∀ p ∈ insert q T, validAtPrimeS0 P₀ S z₁ z₂ p (uv.1 : ℤ) (uv.2 : ℤ)) ∧
            ((4 ^ k : ℤ) * (b₀ : ℤ) ^ 2) % ((M * q : ℕ) : ℤ) =
              ((uv.1 : ℤ) * z₁.im + (uv.2 : ℤ) * z₁.re) % ((M * q : ℕ) : ℤ))).card :=
        Finset.card_sigma _ _
      have h2 : S_M.card = (4 * 4 ^ k) * (validWMod2 k 3 z₁ z₂).card *
          ∏ p ∈ T, (validModPrimeS0 P₀ S z₁ z₂ p).card := by
        rw [Finset.card_sigma]; exact ih hTP
      have h3 : S_q.card = (validModPrimeS0 P₀ S z₁ z₂ q).card := by
        rw [Finset.card_sigma]; exact sum_countB1_prime_eq hS hprim1 hprim2 hqP
      rw [← h1, hcard_all, Finset.card_product, h2, h3, Finset.prod_insert hqT]
      ring
  have hsumN : (∑ b₀ ∈ (Finset.range (fullModS0 P₀ k S z₁ z₂)).filter Odd,
      countB1ModQ P₀ k S z₁ z₂ b₀) =
      (4 * 4 ^ k) * (validWMod2 k 3 z₁ z₂).card *
      ∏ p ∈ P, (validModPrimeS0 P₀ S z₁ z₂ p).card := by
    have h1 := hcrt_b P (Finset.Subset.refl P)
    refine Eq.trans ?_ h1
    refine Finset.sum_congr rfl (fun b₀ _ => ?_)
    unfold countB1ModQ validWModQ
    dsimp only
    rw [Finset.filter_filter]
    congr 1
  have hsumR : ((∑ b₀ ∈ (Finset.range (fullModS0 P₀ k S z₁ z₂)).filter Odd,
      countB1ModQ P₀ k S z₁ z₂ b₀ : ℕ) : ℝ) =
      (4 * (4 ^ k : ℝ)) * ((validWMod2 k 3 z₁ z₂).card : ℝ) *
      ((oddModS0 P₀ S z₁ z₂ : ℝ) ^ 2 * oddLocalDensityS0 P₀ S z₁ z₂) := by
    rw [hsumN]
    push_cast
    congr 1
    have hprod : (∏ p ∈ P, ((validModPrimeS0 P₀ S z₁ z₂ p).card : ℝ)) =
        ∏ p ∈ P, ((p : ℝ) ^ 2 * localS0Factor P₀ S z₁ z₂ p) :=
      Finset.prod_congr rfl (fun p hp => card_validModPrimeS0_eq hS hp)
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow]
    unfold oddModS0 oddLocalDensityS0
    push_cast; rfl
  have hQodd_ne : (oddModS0 P₀ S z₁ z₂ : ℝ) ≠ 0 := by
    have h1 := (oddModS0_odd_pos hS z₁ z₂).2
    exact_mod_cast (by omega : oddModS0 P₀ S z₁ z₂ ≠ 0)
  have hQ2_ne : (8 * (4 ^ k : ℝ)) ≠ 0 := by positivity
  rw [hsumR]
  unfold fullModS0
  push_cast
  field_simp [hQodd_ne, hQ2_ne]

/-! ### Section 2: Smooth Polar Sandwich Integrand, Lipschitz Bounds, and Exact Polar Evaluation -/

end Conjectures.Goldbach.FriedlanderIwaniec1998PrimesX2PlusY4
