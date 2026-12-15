import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProgress
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Field.ZMod
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportResidues
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportModes
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportJets
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportLines
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportLocal

/- BasisCube -/
namespace Chowla02
open Polynomial

/-- The contraction keeps the coefficients in degrees divisible by three.
These are all the possible nonzero coefficients when the derivative vanishes. -/
theorem basis_cube_of_derivative_zero {F : R3} (h : derivative F = 0) :
    ∃ c : R3, F = c^3 := by
  refine ⟨contract 3 F, ?_⟩
  have hf : frobenius (ZMod 3) 3 = RingHom.id _ := RingHom.ext_zmod _ _
  rw [← map_frobenius_expand 3, expand_contract' 3 h, hf, Polynomial.map_id]

end Chowla02

/- BasisDegree -/
namespace Chowla02
open Polynomial

private theorem coeff_mul_derivative_top (f g : Polynomial (ZMod 3)) :
    (f * derivative g).coeff (f.natDegree + g.natDegree - 1) =
      f.leadingCoeff * (g.leadingCoeff * g.natDegree) := by
  by_cases hg : g.natDegree = 0
  · simp [derivative_of_natDegree_zero hg, hg]
  rw [show f.natDegree + g.natDegree - 1 = f.natDegree + (g.natDegree - 1) by omega,
    coeff_mul_add_eq_of_natDegree_le le_rfl (natDegree_derivative_le g),
    coeff_derivative, ← Nat.cast_succ, Nat.sub_add_cancel (show 1 ≤ g.natDegree by omega),
    coeff_natDegree, coeff_natDegree, show (g.natDegree-1).succ = g.natDegree by omega]

variable {L K : Polynomial (ZMod 3)}

/-- The coefficient at the expected top degree of a Wronskian. -/
theorem W_top_coeff (L K : Polynomial (ZMod 3)) :
    (W L K).coeff (L.natDegree + K.natDegree - 1) =
      L.leadingCoeff * K.leadingCoeff * ((K.natDegree : ZMod 3) - L.natDegree) := by
  rw [W, hasseDeriv_one, coeff_sub, coeff_mul_derivative_top, mul_comm (derivative L) K,
    Nat.add_comm L.natDegree K.natDegree, coeff_mul_derivative_top]
  ring

theorem W_top_coeff_ne_zero (hL : L ≠ 0) (hK : K ≠ 0)
    (hd : L.natDegree % 3 ≠ K.natDegree % 3) :
    (W L K).coeff (L.natDegree + K.natDegree - 1) ≠ 0 := by
  rw [W_top_coeff]
  refine mul_ne_zero (mul_ne_zero (leadingCoeff_ne_zero.mpr hL) (leadingCoeff_ne_zero.mpr hK))
    (sub_ne_zero.mpr ?_)
  rw [Ne, ZMod.natCast_eq_natCast_iff']
  exact Ne.symm hd

theorem W_natDegree_add_one (hL : L ≠ 0) (hK : K ≠ 0)
    (hd : L.natDegree % 3 ≠ K.natDegree % 3) :
    (W L K).natDegree + 1 = L.natDegree + K.natDegree := by
  have hlo := le_natDegree_of_ne_zero (W_top_coeff_ne_zero hL hK hd)
  have hhi := W_natDegree_le L K
  omega

/-- Distinct degrees modulo three stay distinct after multiplication by cubes. -/
theorem cube_basis_natDegree (hL : L ≠ 0) (hK : K ≠ 0)
    (hd : L.natDegree % 3 ≠ K.natDegree % 3)
    {c d : Polynomial (ZMod 3)} (hc : c ≠ 0) (hd' : d ≠ 0) :
    (c^3 * L + d^3 * K).natDegree =
      max (3*c.natDegree + L.natDegree) (3*d.natDegree + K.natDegree) := by
  have hl : (c^3 * L).natDegree = 3*c.natDegree + L.natDegree := by
    rw [natDegree_mul (pow_ne_zero 3 hc) hL, natDegree_pow]
  have hk : (d^3 * K).natDegree = 3*d.natDegree + K.natDegree := by
    rw [natDegree_mul (pow_ne_zero 3 hd') hK, natDegree_pow]
  rcases lt_or_gt_of_ne (show (c^3 * L).natDegree ≠ (d^3 * K).natDegree by omega) with h | h
  · rw [natDegree_add_eq_right_of_natDegree_lt h]
    omega
  · rw [natDegree_add_eq_left_of_natDegree_lt h]
    omega

end Chowla02

/- BasisReduce -/
namespace Chowla02
open Polynomial

variable {Z L K : R3}

/-- A determinant-one exchange orders the two degrees without changing
the least possible degree sum. -/
theorem basis_minimal (hex : ∃ L K : R3, W L K = Z) :
    ∃ L K : R3, W L K = Z ∧ L.natDegree ≤ K.natDegree ∧
      ∀ U V : R3, W U V = Z → L.natDegree + K.natDegree ≤ U.natDegree + V.natDegree := by
  classical
  have hs : ∃ s : ℕ, ∃ L K : R3, W L K = Z ∧ L.natDegree + K.natDegree = s := by
    obtain ⟨L, K, h⟩ := hex
    exact ⟨_, L, K, h, rfl⟩
  obtain ⟨L, K, hw, hd⟩ := Nat.find_spec hs
  have hmin (U V : R3) (h : W U V = Z) :
      L.natDegree + K.natDegree ≤ U.natDegree + V.natDegree := by
    rw [hd]
    exact Nat.find_min' hs ⟨U, V, h, rfl⟩
  rcases le_total L.natDegree K.natDegree with h | h
  · exact ⟨L, K, hw, h, hmin⟩
  refine ⟨K, -L, ?_, by rw [natDegree_neg]; exact h, ?_⟩
  · rw [← hw]
    simp only [W, map_neg]
    ring
  · rw [natDegree_neg, Nat.add_comm K.natDegree]
    exact hmin

/-- Cancel the leading term of K using a multiple of L with zero
derivative. Nonvanishing of the Wronskian rules out a zero remainder. -/
theorem basis_reduce_step (hz : Z ≠ 0) (hw : W L K = Z)
    (hle : L.natDegree ≤ K.natDegree) (he : L.natDegree % 3 = K.natDegree % 3) :
    ∃ R : R3, W L R = Z ∧ R.natDegree < K.natDegree := by
  have hL : L ≠ 0 := by
    intro h
    apply hz
    rw [← hw, h]
    simp [W]
  have hK : K ≠ 0 := by
    intro h
    apply hz
    rw [← hw, h]
    simp [W]
  let i := (K.natDegree - L.natDegree) / 3
  have hi : i*3 + L.natDegree = K.natDegree := by unfold i; omega
  let c := K.leadingCoeff / L.leadingCoeff
  have hl : L.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hL
  have hc : c ≠ 0 := div_ne_zero (leadingCoeff_ne_zero.mpr hK) hl
  let T : R3 := C c * X^(i*3)
  have ht : T ≠ 0 := mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
  have hd : derivative T = 0 := by
    have hcube (u : R3) : derivative (u^3) = 0 := by
      rw [derivative_pow, CharP.cast_eq_zero (ZMod 3) 3, map_zero, zero_mul, zero_mul]
    rw [show T = C c * (X^i)^3 by unfold T; rw [pow_mul], derivative_mul,
      derivative_C, hcube, zero_mul, mul_zero, add_zero]
  have hw' : W L (K - T*L) = Z := by
    rw [← hw]
    simp only [W, hasseDeriv_one, map_sub, derivative_mul, hd]
    ring
  have hr : K - T*L ≠ 0 := by
    intro h
    apply hz
    rw [← hw', h]
    simp [W]
  have hdeg : K.degree = (T*L).degree := by
    rw [degree_eq_natDegree hK, degree_eq_natDegree (mul_ne_zero ht hL),
      natDegree_mul ht hL]
    unfold T
    rw [natDegree_C_mul hc, natDegree_X_pow, hi]
  have hlc : K.leadingCoeff = (T*L).leadingCoeff := by
    unfold T c
    rw [leadingCoeff_mul, leadingCoeff_mul, leadingCoeff_C, leadingCoeff_X_pow,
      mul_one, div_mul_cancel₀ _ hl]
  have hlt := degree_sub_lt_left hdeg hK hlc
  rw [degree_eq_natDegree hr, degree_eq_natDegree hK, Nat.cast_lt] at hlt
  exact ⟨_, hw', hlt⟩

theorem basisReduce (hz : Z ≠ 0) (hex : ∃ L K : R3, W L K = Z) :
    ∃ L K : R3, W L K = Z ∧ L.natDegree ≤ K.natDegree ∧
      L.natDegree % 3 ≠ K.natDegree % 3 := by
  obtain ⟨L, K, hw, hle, hmin⟩ := basis_minimal hex
  refine ⟨L, K, hw, hle, ?_⟩
  intro he
  obtain ⟨R, hr, hlt⟩ := basis_reduce_step hz hw hle he
  exact (not_le_of_gt (Nat.add_lt_add_left hlt _)) (hmin L R hr)

end Chowla02

/- BasisBounds -/
namespace Chowla02
open Polynomial

theorem basis_mul_size_iff {L c : R3} {m : ℕ} (hL : L ≠ 0) :
    (c^3*L).degree < ↑m ↔ c.degree < ↑((m+2-L.natDegree)/3) := by
  by_cases hc : c = 0
  · simp [hc]
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero (pow_ne_zero 3 hc) hL),
    natDegree_mul (pow_ne_zero 3 hc) hL, natDegree_pow, ← natDegree_lt_iff_degree_lt hc]
  omega

/-- A short combination is equivalent to two independent coefficient bounds.
Using degree rather than natDegree includes the zero vector in length zero. -/
theorem basis_size_iff {L K c d : R3} {m : ℕ} (hL : L ≠ 0) (hK : K ≠ 0)
    (hd : L.natDegree % 3 ≠ K.natDegree % 3) :
    (c^3*L+d^3*K).degree < ↑m ↔
      c.degree < ↑((m+2-L.natDegree)/3) ∧ d.degree < ↑((m+2-K.natDegree)/3) := by
  by_cases hc : c = 0
  · simpa [hc] using (basis_mul_size_iff (m := m) (c := d) hK)
  by_cases hd' : d = 0
  · simpa [hd'] using (basis_mul_size_iff (m := m) (c := c) hL)
  have he := cube_basis_natDegree hL hK hd hc hd'
  have hn : c^3*L+d^3*K ≠ 0 := by
    intro hz
    rw [hz, natDegree_zero] at he
    omega
  rw [← natDegree_lt_iff_degree_lt hn, he, ← natDegree_lt_iff_degree_lt hc,
    ← natDegree_lt_iff_degree_lt hd']
  omega

theorem basis_height_sum {a l k : ℕ} (hs : a+1 = l+k) (hd : l % 3 ≠ k % 3) :
    l/3 + k/3 = a/3 := by
  omega

end Chowla02

/- BasisKernel -/
namespace Chowla02
open Polynomial

variable {Z L K V F G : R3}

theorem basis_second {A : R3} (h : hasseDeriv 2 A = 0) :
    derivative (derivative A) = 0 := by
  rw [← hasseDeriv_one, ← LinearMap.comp_apply, hasseDeriv_comp,
    LinearMap.smul_apply, h, smul_zero]

theorem basis_W_constant (hf : hasseDeriv 2 (Z*F) = 0)
    (hg : hasseDeriv 2 (Z*G) = 0) : derivative (Z^2*W F G) = 0 := by
  rw [← W_mul_both, W, hasseDeriv_one, map_sub,
    derivative_mul (f := Z*F), derivative_mul (f := derivative (Z*F)),
    basis_second hf, basis_second hg]
  ring

theorem basis_divides (hz : Z ≠ 0) (hc : IsCoprime Z (derivative Z))
    (hf : hasseDeriv 2 (Z*F) = 0) (hg : hasseDeriv 2 (Z*G) = 0) :
    ∃ A : R3, W F G = Z*A ∧ derivative A = 0 := by
  have h := basis_W_constant hf hg
  have hd : Z ∣ W F G := by
    have hw : Z*(Z * derivative (W F G) - derivative Z * W F G) = 0 := by
      rw [derivative_mul, derivative_sq,
        show (2 : ZMod 3) = -1 by decide, map_neg, map_one] at h
      convert h using 1
      ring
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hw).resolve_left hz)
    apply hc.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_mul_right _ _
  obtain ⟨A,ha⟩ := hd
  rw [ha, ← mul_assoc, ← pow_succ, derivative_mul, jet_derivative_cube, zero_mul,
    zero_add] at h
  exact ⟨A,ha,(mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hz)⟩

theorem basis_kernel (he : W L K = Z) :
    hasseDeriv 2 (Z*L) = 0 ∧ hasseDeriv 2 (Z*K) = 0 := by
  constructor
  · rw [← he, mul_comm]
    exact res_W_kernel L K
  · rw [show Z*K = -(K * W K L) by rw [← he, W, W]; ring, map_neg, res_W_kernel, neg_zero]

theorem basis_coords (he : W L K = Z) (c d : R3) :
    W (c^3*L+d^3*K) K = Z*c^3 ∧ W L (c^3*L+d^3*K) = Z*d^3 := by
  rw [← he]
  simp only [W, hasseDeriv_one, map_add, derivative_mul, jet_derivative_cube]
  constructor <;> ring

theorem basis_unique (hz : Z ≠ 0) (he : W L K = Z) :
    Function.Injective (fun t : R3 × R3 => t.1^3*L + t.2^3*K) := by
  intro a b hab
  dsimp only at hab
  obtain ⟨ha,hb⟩ := basis_coords he a.1 a.2
  rw [hab, (basis_coords he b.1 b.2).1] at ha
  rw [hab, (basis_coords he b.1 b.2).2] at hb
  exact Prod.ext (frobenius_inj R3 3 (mul_left_cancel₀ hz ha.symm))
    (frobenius_inj R3 3 (mul_left_cancel₀ hz hb.symm))

/-- Every Wronskian representation of a squarefree Z gives coordinates
on the entire second Hasse kernel. -/
theorem basis_iff (hz : Z ≠ 0) (hc : IsCoprime Z (derivative Z)) (he : W L K = Z) :
    hasseDeriv 2 (Z*V) = 0 ↔ ∃! t : R3 × R3, V = t.1^3*L + t.2^3*K := by
  obtain ⟨hl,hk⟩ := basis_kernel he
  constructor
  · intro hv
    obtain ⟨A,hA,ha⟩ := basis_divides hz hc hv hk
    obtain ⟨B,hB,hb⟩ := basis_divides hz hc hl hv
    obtain ⟨c,rfl⟩ := basis_cube_of_derivative_zero ha
    obtain ⟨d,rfl⟩ := basis_cube_of_derivative_zero hb
    have hrepr : V = c^3*L+d^3*K := by
      apply mul_left_cancel₀ hz
      rw [mul_add, ← mul_assoc, ← mul_assoc Z, ← hA, ← hB, ← he, W, W, W]
      ring
    exact ⟨(c,d), hrepr, fun _ ht => basis_unique hz he (ht.symm.trans hrepr)⟩
  · rintro ⟨⟨c,d⟩,rfl,_⟩
    change hasseDeriv 2 (Z*(c^3*L + d^3*K)) = 0
    rw [mul_add, mul_left_comm Z, mul_left_comm Z (d^3), map_add,
      res_hasse_cube, res_hasse_cube, hl, hk, mul_zero, mul_zero, zero_add]

end Chowla02

/- BasisBand -/
namespace Chowla02
open Polynomial Finset

variable {a l : ℕ} {Z : R3} {S : Finset R3}

/-- All polynomials of degree strictly less than m, including zero. -/
noncomputable def basisBox (m : ℕ) : Finset R3 :=
  let _ := boxFintype m
  univ.image (fun v : V3 m => v.val)

theorem basisBox_mem (m : ℕ) (F : R3) :
    F ∈ basisBox m ↔ F.degree < ↑m := by
  let _ := boxFintype m
  rw [basisBox, mem_image]
  constructor
  · rintro ⟨v, _, rfl⟩
    exact mem_degreeLT.mp v.property
  · intro h
    exact ⟨⟨F, mem_degreeLT.mpr h⟩, mem_univ _, rfl⟩

theorem basisBox_card (m : ℕ) : (basisBox m).card = 3^m := by
  let _ := boxFintype m
  have h : Function.Injective (fun v : V3 m => v.val) := fun _ _ he => Subtype.ext he
  rw [basisBox, card_image_of_injective _ h, card_univ, degreeLT_card_three]

theorem basisBox_sum {E : Type*} [AddCommMonoid E] (m : ℕ) [Fintype (V3 m)] (f : R3 → E) :
    ∑ x ∈ basisBox m, f x = ∑ v : V3 m, f v.val := by
  have h : Function.Injective (fun v : V3 m => v.val) := fun _ _ he => Subtype.ext he
  unfold basisBox
  rw [sum_image h.injOn]
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

/-- Every height layer costs the same number of pairs. -/
theorem basisBox_pair_card (hl : l ≤ a+2) :
    ((basisBox (l+1)) ×ˢ (basisBox (a+2-l))).card = 3^(a+3) := by
  rw [card_product, basisBox_card, basisBox_card, ← pow_add, show l+1+(a+2-l) = a+3 by omega]

theorem basis_band_preimage (hz : Z ≠ 0) (ha : Z.natDegree = a)
    (hex : ∃ L K : R3, W L K = Z) :
    ∃ t : R3 × R3, W t.1 t.2 = Z ∧ 2*t.1.natDegree ≤ a+1 ∧
      t ∈ (basisBox (t.1.natDegree+1)) ×ˢ (basisBox (a+2-t.1.natDegree)) := by
  obtain ⟨L,K,hw,hle,hd⟩ := basisReduce hz hex
  have hL : L ≠ 0 := by
    intro h
    apply hz
    rw [← hw, h]
    simp [W]
  have hK : K ≠ 0 := by
    intro h
    apply hz
    rw [← hw, h]
    simp [W]
  have ht := W_natDegree_add_one hL hK hd
  rw [hw, ha] at ht
  refine ⟨(L,K), hw, by change 2*L.natDegree ≤ a+1; omega, ?_⟩
  rw [mem_product, basisBox_mem, basisBox_mem]
  exact ⟨(natDegree_lt_iff_degree_lt hL).mp (Nat.lt_succ_self _),
    (natDegree_lt_iff_degree_lt hK).mp (by change K.natDegree < a+2-L.natDegree; omega)⟩

/-- A single choice of a reduced pair for each Z is injective, since its
Wronskian recovers Z. Cauchy is applied before splitting into the layers. -/
theorem basis_band_cauchy_of_cover {J : Finset ℕ} (hJ : ∀ l : ℕ, 2*l ≤ a+1 → l ∈ J)
    (hS : ∀ Z ∈ S, Z ≠ 0 ∧ Z.natDegree = a ∧ ∃ L K : R3, W L K = Z)
    (f : R3 → ℂ) :
    ‖(S.card : ℂ)⁻¹ * ∑ Z ∈ S, f Z‖ ^ 2 ≤
      (S.card : ℝ)⁻¹ * ∑ l ∈ J, ∑ t ∈ (basisBox (l+1)) ×ˢ (basisBox (a+2-l)),
        ‖f (W t.1 t.2)‖^2 := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp
  let B (l : ℕ) := (basisBox (l+1)) ×ˢ (basisBox (a+2-l))
  have hr (Z : R3) : ∃ t : R3 × R3, Z ∈ S →
      W t.1 t.2 = Z ∧ 2*t.1.natDegree ≤ a+1 ∧ t ∈ B t.1.natDegree := by
    by_cases hz : Z ∈ S
    · obtain ⟨h₀, ha, he⟩ := hS Z hz
      obtain ⟨t, ht⟩ := basis_band_preimage h₀ ha he
      exact ⟨t, fun _ => ht⟩
    exact ⟨(0,0), fun h => (hz h).elim⟩
  let g (Z : R3) := Classical.choose (hr Z)
  let k (Z : R3) := (g Z).1.natDegree
  have hg (Z : R3) (hz : Z ∈ S) : W (g Z).1 (g Z).2 = Z ∧
      2*k Z ≤ a+1 ∧ g Z ∈ B (k Z) := Classical.choose_spec (hr Z) hz
  have hm (Z : R3) (hz : Z ∈ S) : k Z ∈ J ∧ g Z ∈ B (k Z) :=
    ⟨hJ _ (hg Z hz).2.1, (hg Z hz).2.2⟩
  have hi (i : ℕ) (_ : i ∈ J) : Set.InjOn g {Z | Z ∈ S ∧ k Z = i} := by
    intro Z hZ Y hY he
    exact (hg Z hZ.1).1.symm.trans (by rw [he, (hg Y hY.1).1])
  have he : ∑ Z ∈ S, f Z = ∑ Z ∈ S, f (W (g Z).1 (g Z).2) :=
    sum_congr rfl fun Z hZ => congrArg f (hg Z hZ).1.symm
  rw [he]
  exact band_global_cauchy hs B k g hm hi (fun _ t => f (W t.1 t.2))

theorem basis_band_cauchy (hS : ∀ Z ∈ S, Z ≠ 0 ∧ Z.natDegree = a ∧ ∃ L K : R3, W L K = Z)
    (f : R3 → ℂ) :
    ‖(S.card : ℂ)⁻¹ * ∑ Z ∈ S, f Z‖ ^ 2 ≤
      (S.card : ℝ)⁻¹ * ∑ l ∈ range ((a+1)/2+1),
        ∑ t ∈ (basisBox (l+1)) ×ˢ (basisBox (a+2-l)), ‖f (W t.1 t.2)‖^2 :=
  basis_band_cauchy_of_cover (fun _ _ => mem_range.mpr (by omega)) hS f

theorem basis_band_cauchy_full (hS : ∀ Z ∈ S, Z ≠ 0 ∧ Z.natDegree = a ∧ ∃ L K : R3, W L K = Z)
    (f : R3 → ℂ) :
    ‖(S.card : ℂ)⁻¹ * ∑ Z ∈ S, f Z‖ ^ 2 ≤
      (S.card : ℝ)⁻¹ * ∑ l ∈ range (a+2),
        ∑ t ∈ (basisBox (l+1)) ×ˢ (basisBox (a+2-l)), ‖f (W t.1 t.2)‖^2 :=
  basis_band_cauchy_of_cover (fun _ _ => mem_range.mpr (by omega)) hS f

end Chowla02

/- BasisSum -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Z Y p q L K : R3} {N j : ℕ}

noncomputable def basisValue (L K : R3) (t : R3 × R3) : R3 :=
  t.1^3*L + t.2^3*K

noncomputable def basisLength (Z Y p : R3) (j : ℕ) : ℕ :=
  (p*Y).natDegree + (2*(Z*Y).natDegree - j)

noncomputable def basisParams (L K : R3) (m : ℕ) : Finset (R3 × R3) :=
  (basisBox ((m+2-L.natDegree)/3)) ×ˢ (basisBox ((m+2-K.natDegree)/3))

theorem basis_ne (hz : Z ≠ 0) (he : W L K = Z) : L ≠ 0 ∧ K ≠ 0 := by
  constructor
  · rintro rfl
    exact hz (by rw [← he]; simp [W])
  · rintro rfl
    exact hz (by rw [← he]; simp [W])

theorem basisParams_mem (hz : Z ≠ 0) (he : W L K = Z)
    (hd : L.natDegree % 3 ≠ K.natDegree % 3) (m : ℕ) (t : R3 × R3) :
    t ∈ basisParams L K m ↔ (basisValue L K t).degree < ↑m := by
  obtain ⟨hL,hK⟩ := basis_ne hz he
  rw [basisParams, mem_product, basisBox_mem, basisBox_mem, basisValue,
    basis_size_iff hL hK hd]

noncomputable def basisSet (Z Y p q L K : R3) (j : ℕ) (χ : AddChar (V3 N) ℂ) :=
  (basisParams L K (basisLength Z Y p j)).filter fun t =>
    let V := basisValue L K t
    V ≠ 0 ∧ p*Y ∣ V ∧ resTest (Z*Y) q (V /ₘ (p*Y)) χ

theorem basisLength_lt (hp : p.Monic) (hy : Y.Monic) {B : R3} (hb : B ≠ 0) :
    (p*Y*B).degree < ↑(basisLength Z Y p j) ↔ B.natDegree + j < 2*(Z*Y).natDegree := by
  rw [degree_eq_natDegree (mul_ne_zero (hp.mul hy).ne_zero hb), Nat.cast_lt,
    natDegree_mul (hp.mul hy).ne_zero hb, basisLength]
  omega

theorem basisSet_iff (hz : Z ≠ 0) (hc : IsCoprime Z (derivative Z))
    (he : W L K = Z) (hd : L.natDegree % 3 ≠ K.natDegree % 3)
    (hp : p.Monic) (hy : Y.Monic) (χ : AddChar (V3 N) ℂ) (j : ℕ) (t : R3 × R3) :
    t ∈ basisSet Z Y p q L K j χ ↔
      ∃ B ∈ resBox Z Y p q j χ, basisValue L K t = p*Y*B := by
  simp only [basisSet, mem_filter, basisParams_mem hz he hd, resBox_mem]
  constructor
  · rintro ⟨hdeg, hv, ⟨B,hB⟩, ht⟩
    have hb : B ≠ 0 := fun hb => hv (by rw [hB,hb,mul_zero])
    rw [hB, mul_divByMonic_cancel_left B (hp.mul hy)] at ht
    rw [hB] at hdeg
    refine ⟨B, ⟨hb,(basisLength_lt hp hy hb).mp hdeg,?_,ht⟩, hB⟩
    rw [← hB, basis_iff hz hc he]
    exact ⟨t,rfl,fun _ ht' => basis_unique hz he ht'.symm⟩
  · rintro ⟨B,⟨hb,hdeg,_,ht⟩,hB⟩
    rw [hB, mul_divByMonic_cancel_left B (hp.mul hy)]
    exact ⟨(basisLength_lt hp hy hb).mpr hdeg, mul_ne_zero (hp.mul hy).ne_zero hb,
      dvd_mul_right _ _,ht⟩

theorem sum_resBox_basis (hz : Z ≠ 0) (hc : IsCoprime Z (derivative Z))
    (he : W L K = Z) (hd : L.natDegree % 3 ≠ K.natDegree % 3)
    (hp : p.Monic) (hy : Y.Monic) (χ : AddChar (V3 N) ℂ) (j : ℕ) (f : R3 → ℂ) :
    ∑ B ∈ resBox Z Y p q j χ, f B =
      ∑ t ∈ basisSet Z Y p q L K j χ, f (basisValue L K t /ₘ (p*Y)) := by
  symm
  apply sum_bij (fun t _ => basisValue L K t /ₘ (p*Y))
  · intro t ht
    obtain ⟨B,hb,he'⟩ := (basisSet_iff hz hc he hd hp hy χ j t).mp ht
    rwa [he',mul_divByMonic_cancel_left B (hp.mul hy)]
  · intro t ht u hu h
    obtain ⟨B,_,hb⟩ := (basisSet_iff hz hc he hd hp hy χ j t).mp ht
    obtain ⟨C,_,hc'⟩ := (basisSet_iff hz hc he hd hp hy χ j u).mp hu
    rw [hb,hc',mul_divByMonic_cancel_left B (hp.mul hy),
      mul_divByMonic_cancel_left C (hp.mul hy)] at h
    apply basis_unique hz he
    change basisValue L K t = basisValue L K u
    rw [hb,hc',h]
  · intro B hB
    obtain ⟨t,ht,_⟩ := (basis_iff hz hc he).mp ((resBox_mem _ _ _ _ _ _ _).mp hB).2.2.1
    have ht' : basisValue L K t = p*Y*B := ht.symm
    exact ⟨t,(basisSet_iff hz hc he hd hp hy χ j t).mpr ⟨B,hB,ht'⟩,
      by rw [ht', mul_divByMonic_cancel_left B (hp.mul hy)]⟩
  · exact fun _ _ => rfl

end Chowla02

/- BasisPack -/
namespace Chowla02
open Polynomial

/-- The second Hasse derivative tests the scalar product with reversed indices. -/
theorem pack3_kernel_iff (z₀ z₁ z₂ v₀ v₁ v₂ : R3) :
    hasseDeriv 2 (pack3 z₀ z₁ z₂ * pack3 v₀ v₁ v₂) = 0 ↔
      z₀ * v₂ + z₁ * v₁ + z₂ * v₀ = 0 := by
  have T := Conjectures.TwinPrimes.F3ChowlaWronskianFrobeniusBasisAndShortBoxDual
  rw [show z₀ * v₂ + z₁ * v₁ + z₂ * v₀ = z₂ * v₀ + z₁ * v₁ + z₀ * v₂ by ring]
  exact (T.1 z₀ z₁ z₂ v₀ v₁ v₂).1

/-- The signs correspond to W(B,C) = B C' - B' C. -/
theorem W_pack3 (b₀ b₁ b₂ c₀ c₁ c₂ : R3) :
    W (pack3 b₀ b₁ b₂) (pack3 c₀ c₁ c₂) =
      pack3 (b₀ * c₁ - b₁ * c₀) (b₂ * c₀ - b₀ * c₂) (b₁ * c₂ - b₂ * c₁) := by
  have T := Conjectures.TwinPrimes.F3ChowlaWronskianFrobeniusBasisAndShortBoxDual
  exact (T.1 b₀ b₁ b₂ c₀ c₁ c₂).2

/-- A box containing the polynomial supplies its three Frobenius coordinates. -/
theorem pack3_surj (Z : R3) : ∃ z₀ z₁ z₂ : R3, pack3 z₀ z₁ z₂ = Z := by
  have h : Z ∈ V3 (3 * (Z.natDegree + 1)) := by
    apply mem_degreeLT.mpr
    apply degree_le_natDegree.trans_lt
    rw [Nat.cast_lt]
    omega
  obtain ⟨b, hb⟩ := pack3_box_surj (Z.natDegree + 1) ⟨Z, h⟩
  exact ⟨(b 0).val, (b 1).val, (b 2).val, hb⟩

variable {z₀ z₁ z₂ : R3}

/-- A common divisor of the coordinates contributes its cube to the
polynomial and to its derivative, hence must be a unit. -/
theorem pack3_primitive (hc : IsCoprime (pack3 z₀ z₁ z₂) (derivative (pack3 z₀ z₁ z₂))) :
    ∀ d : R3, d ∣ z₀ → d ∣ z₁ → d ∣ z₂ → IsUnit d := by
  rintro d ⟨u, rfl⟩ ⟨v, rfl⟩ ⟨w, rfl⟩
  have h : pack3 (d * u) (d * v) (d * w) = d ^ 3 * pack3 u v w := by
    unfold pack3
    ring
  have hd : derivative (d ^ 3) = 0 := by
    rw [derivative_pow, CharP.cast_eq_zero (ZMod 3) 3, map_zero, zero_mul, zero_mul]
  rw [h, derivative_mul, hd, zero_mul, zero_add] at hc
  have hdiv : d ∣ d ^ 3 := dvd_pow_self _ (by decide)
  exact hc.isUnit_of_dvd' (dvd_mul_of_dvd_left hdiv _) (dvd_mul_of_dvd_left hdiv _)

/-- The first column of the unimodular completion gives an explicit
linear functional complementary to the two kernel columns. -/
theorem pack3_bezout (hc : IsCoprime (pack3 z₀ z₁ z₂) (derivative (pack3 z₀ z₁ z₂))) :
    ∃ u₀ u₁ u₂ : R3, z₂ * u₀ + z₁ * u₁ + z₀ * u₂ = 1 := by
  have T := Conjectures.TwinPrimes.F3ChowlaWronskianFrobeniusBasisAndShortBoxDual
  obtain ⟨B, hB, he₀, he₁, he₂, _, _⟩ := T.2.2.2 R3 z₀ z₁ z₂ (pack3_primitive hc)
  refine ⟨B 0 0, B 1 0, B 2 0, ?_⟩
  rw [← he₀, ← he₁, ← he₂]
  rw [Matrix.det_fin_three] at hB
  exact Eq.trans (by ring) hB

/-- Every polynomial coprime to its derivative is a Wronskian. -/
theorem squarefree_W_exists (Z : R3) (hc : IsCoprime Z (derivative Z)) :
    ∃ L K : R3, W L K = Z := by
  obtain ⟨z₀, z₁, z₂, rfl⟩ := pack3_surj Z
  exact primitive_pack_exists z₀ z₁ z₂ (pack3_primitive hc)

end Chowla02

/- BasisApply -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Z Y p q M L E F : R3} {N j : ℕ}

/-- The two Wronskian columns E,F are independent of the affine multipliers M,L. -/
noncomputable def basisPhase (Z Y M L a b p I U E F : R3) (t : R3 × R3) : ℂ :=
  let V := basisValue E F t
  ZMod.stdAddChar (-res3 ((Z*Y)^2) ((V /ₘ (p*Y))*U) -
    res3 Y (I * (t.1^3 * derivative E + t.2^3 * derivative F) * W (M*L*p) (M*b-L*a)))

theorem basisValue_deriv (E F : R3) (t : R3 × R3) :
    derivative (basisValue E F t) =
      t.1^3 * derivative E + t.2^3 * derivative F := by
  simp only [basisValue, map_add, derivative_mul, jet_derivative_cube, zero_mul, zero_add]

theorem basisPhase_eq (hp : p.Monic) (hy : Y.Monic)
    (Z M L a b I U E F : R3) (t : R3 × R3) (ht : p*Y ∣ basisValue E F t) :
    resPhase Z Y M L a b p I U (basisValue E F t /ₘ (p*Y)) =
      basisPhase Z Y M L a b p I U E F t := by
  have he : p*Y*(basisValue E F t /ₘ (p*Y)) = basisValue E F t := by
    obtain ⟨B,hB⟩ := ht
    rw [hB, mul_divByMonic_cancel_left B (hp.mul hy)]
  rw [resPhase, he, basisValue_deriv]
  rfl

theorem basis_coprime_left (hQ : IsCoprime (Z*Y) (derivative (Z*Y))) :
    IsCoprime Z (derivative Z) := by
  rw [mul_comm Z Y, derivative_mul] at hQ
  have hd : IsCoprime Z (Y * derivative Z) :=
    hQ.of_mul_left_right.of_mul_add_right_right
  exact hd.of_mul_right_right

theorem dualRemainder_basis (hZ : Z.Monic) (hY : Y.Monic) (hpm : p.Monic)
    (hQ : IsCoprime (Z*Y) (derivative (Z*Y))) (hM : IsCoprime (Z*Y) M)
    (hL : IsCoprime Y L) (hu : IsCoprime (Z*Y) (p*q))
    (he : W E F = Z) (hd : E.natDegree % 3 ≠ F.natDegree % 3)
    (a b : R3) (χ : AddChar (V3 N) ℂ)
    (hp : p.natDegree ≤ j) (hj : j + 3*q.natDegree ≤ N)
    (hχ : ∀ x : V3 N, (∃ v : R3, v.degree < ↑j ∧ x.val = q^3*v) → χ x = 1) :
    ∃ I U : R3, Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1 ∧
      (Z*Y)^2 ∣ M*q^3*U - (M*X^N+a) ∧
      dualRemainder p M L a b (⟨Z,hZ⟩, ⟨Y,hY⟩) χ =
        ∑ t ∈ basisSet Z Y p q E F j χ, basisPhase Z Y M L a b p I U E F t := by
  obtain ⟨I,U,hI,hU,hs⟩ := dualRemainder_short hZ hY hQ hM hL hu a b χ hp hj hχ
  refine ⟨I,U,hI,hU,?_⟩
  rw [hs, sum_resBox_basis hZ.ne_zero (basis_coprime_left hQ) he hd hpm hY]
  refine sum_congr rfl fun t ht => ?_
  exact basisPhase_eq hpm hY Z M L a b I U E F t (mem_filter.mp ht).2.2.1

end Chowla02

/- BasisLocal -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Z Y p q M L E F I : R3} {N : ℕ} {K : Type} [Field K]

noncomputable def slopeDen (Y p q M L : R3) : R3 :=
  q^3*(p*derivative Y)^2*L^2*M^2

theorem basisValue_zero (φ : R3 →+* K) (hy : φ Y = 0)
    (χ : AddChar (V3 N) ℂ) (j : ℕ) (t : R3 × R3)
    (ht : t ∈ basisSet Z Y p q E F j χ) :
    (φ t.1)^3*φ E + (φ t.2)^3*φ F = 0 := by
  have hd : p*Y ∣ basisValue E F t := (mem_filter.mp ht).2.2.1
  obtain ⟨B,hb⟩ := hd
  have h := congrArg φ hb
  simpa only [basisValue, map_add, map_pow, map_mul, hy, mul_zero, zero_mul] using h

theorem basis_det (φ : R3 →+* K) (he : W E F = Z) :
    φ E * φ (derivative F) - φ (derivative E) * φ F = φ Z := by
  rw [← he, W, hasseDeriv_one, map_sub, map_mul, map_mul]

theorem slopeDen_inv (φ : R3 →+* K) (hy : φ Y = 0)
    (hi : Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1) :
    φ I * φ (slopeDen Y p q M L) * (φ Z)^2 = 1 := by
  obtain ⟨B,hb⟩ := hi
  have h := congrArg φ hb
  rw [show I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) =
      I*slopeDen Y p q M L*Z^2 by unfold slopeDen; ring, map_sub, map_one,
    map_mul, map_mul, map_pow, map_mul, hy, zero_mul] at h
  exact sub_eq_zero.mp h

/-- Evaluate the numerator of the second residue at a factor of Y. -/
theorem basis_local_slope (φ : R3 →+* K) (hy : φ Y = 0)
    (hi : Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1)
    (he : W E F = Z) (H : R3) (t : R3 × R3) :
    φ (-(I * derivative (basisValue E F t) * H)) =
    (-(φ H) / φ (slopeDen Y p q M L)) *
      ((φ t.1)^3*φ (derivative E) + (φ t.2)^3*φ (derivative F)) /
      (φ E * φ (derivative F) - φ (derivative E) * φ F)^2 := by
  have h := slopeDen_inv φ hy hi
  have hn : φ Z ≠ 0 := by
    intro hz
    simp [hz] at h
  have hd : φ (slopeDen Y p q M L) ≠ 0 := by
    intro hz
    simp [hz] at h
  rw [basis_det φ he, basisValue_deriv, map_neg, map_mul, map_mul, map_add,
    map_mul, map_mul, map_pow, map_pow]
  field_simp
  linear_combination -(φ H * ((φ t.1)^3 * φ (derivative E) + (φ t.2)^3 * φ (derivative F))) * h

end Chowla02

/- LinePure -/
namespace Chowla02
open Finset CubicJet

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem lineMode_pure_torus (ψ : AddChar K ℂ) (z α : K) :
    lineMode ψ z 0 α 0 = (Fintype.card K : ℂ) *
      ∑ b ∈ nz K, ∑ c ∈ nz K, ψ (z/(b^2*c) + α*c) := by
  rw [lineMode, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c hc => ?_
  have hb' : b ≠ 0 := (mem_filter.mp hb).2
  have hc' : c ≠ 0 := (mem_filter.mp hc).2
  have he : z*c/(-(c*b))^2 = z/(b^2*c) := by field_simp
  simp only [he, zero_mul, add_zero, sum_const, card_univ, nsmul_eq_mul]

theorem lineMode_pure_exact (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (z α : K) :
    lineMode ψ z 0 α 0 = (Fintype.card K : ℂ) *
      (1 + (Fintype.card K : ℂ) * (((nz K).filter fun v => α*v^2 = -z).card - (1:ℂ))) := by
  rw [lineMode_pure_torus, second_linear_exact ψ hp z α]

theorem lineMode_pure_bound (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (z α : K) (ha : α ≠ 0) :
    ‖lineMode ψ z 0 α 0‖ ≤ (Fintype.card K : ℝ) * (Fintype.card K + 1) := by
  rw [lineMode_pure_torus, norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (second_linear_bound ψ hp z α ha) (Nat.cast_nonneg _)

/-- The sign and value differ from the unrestricted value-numerator model. -/
theorem lineMode_three (ψ : AddChar (ZMod 3) ℂ) (hp : ψ ≠ 1) :
    lineMode ψ 1 0 (-1) 0 = 12 ∧ jetMode ψ 1 0 0 0 (-1) 0 = -6 := by
  have he : ((nz (ZMod 3)).filter fun v => -1*v^2 = -1).card = 2 := by decide
  rw [lineMode_pure_exact ψ hp, he, jetMode_pure ψ hp 1 0 (-1) (by decide), ZMod.card]
  norm_num

end Chowla02

/- SlopeMode -/
namespace Chowla02
open Finset CubicJet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- A linear relation between values, with the corresponding derivative in the phase. -/
noncomputable def slopeMode (ψ : AddChar K ℂ) (z u v l k α β : K) : ℂ :=
  ∑ a : K, ∑ b : K, ∑ c : K, ∑ d : K,
    if a*d-c*b ≠ 0 ∧ u*a+v*b = 0 then
      ψ (z*(u*c+v*d)/(a*d-c*b)^2 + l*a + k*b + α*c + β*d) else 0

theorem slopeMode_shear (ψ : AddChar K ℂ) (z u v l k α β t : K) :
    slopeMode ψ z u v l k α β = slopeMode ψ z u (v-u*t) l (k-l*t) α (β-α*t) := by
  let e : (K × K × K × K) ≃ (K × K × K × K) :=
    { toFun := fun x => (x.1 - t*x.2.1, x.2.1, x.2.2.1 - t*x.2.2.2, x.2.2.2)
      invFun := fun x => (x.1 + t*x.2.1, x.2.1, x.2.2.1 + t*x.2.2.2, x.2.2.2)
      left_inv := by rintro ⟨a,b,c,d⟩; simp
      right_inv := by rintro ⟨a,b,c,d⟩; simp }
  let f (x : K × K × K × K) :=
    let a := x.1
    let b := x.2.1
    let c := x.2.2.1
    let d := x.2.2.2
    if a*d-c*b ≠ 0 ∧ u*a+v*b = 0 then
      ψ (z*(u*c+v*d)/(a*d-c*b)^2 + l*a+k*b+α*c+β*d) else 0
  have he : slopeMode ψ z u v l k α β = ∑ x, f (e x) := by
    rw [Equiv.sum_comp]
    simp only [Fintype.sum_prod_type, f, slopeMode]
  rw [he]
  simp only [Fintype.sum_prod_type, f, e, Equiv.coe_fn_mk, slopeMode]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [show (a-t*b)*d-(c-t*d)*b = a*d-c*b by ring,
    show u*(a-t*b)+v*b = u*a+(v-u*t)*b by ring]
  split
  · congr 1
    ring
  · rfl

theorem slopeMode_swap (ψ : AddChar K ℂ) (z u v l k α β : K) :
    slopeMode ψ z u v l k α β = slopeMode ψ z v u k l β α := by
  unfold slopeMode
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun d _ => sum_congr rfl fun c _ => ?_
  rw [show a*d-c*b = -(b*c-d*a) by ring, neg_sq, add_comm (u*a) (v*b)]
  simp only [ne_eq, neg_eq_zero]
  split
  · congr 1
    ring
  · rfl

theorem slopeMode_axis (ψ : AddChar K ℂ) (z u l k α β : K) (hu : u ≠ 0) :
    slopeMode ψ z u 0 l k α β = lineMode ψ (z*u) k α β := by
  unfold slopeMode
  rw [sum_eq_single (0:K) _ (by simp)]
  · rw [lineMode, nz, sum_filter]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : b = 0
    · simp [hb]
    rw [ite_eq_left hb, sum_filter]
    refine sum_congr rfl fun c _ => ?_
    by_cases hc : c = 0
    · simp [hc]
    rw [ite_eq_left hc]
    simp [hc, hb, mul_assoc]
  · intro a _ ha
    simp [mul_ne_zero hu ha]

theorem slopeMode_bound [CharP K 3] (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (z u v l k α β : K) (hz : z ≠ 0) (hne : u ≠ 0 ∨ v ≠ 0) :
    ‖slopeMode ψ z u v l k α β‖ ≤ 4 * (Fintype.card K : ℝ)^2 := by
  by_cases hu : u = 0
  · have hv := hne.resolve_left (not_not.mpr hu)
    rw [slopeMode_swap, hu, slopeMode_axis ψ z v k l β α hv]
    exact lineMode_bound ψ hp _ _ _ _ (mul_ne_zero hz hv)
  rw [slopeMode_shear ψ z u v l k α β (v/u), mul_div_cancel₀ _ hu, sub_self,
    slopeMode_axis ψ z u l _ α _ hu]
  exact lineMode_bound ψ hp _ _ _ _ (mul_ne_zero hz hu)

end Chowla02

/- BasisBridge -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {Z Y Y' p q M L E F I P : R3} {N j : ℕ} {K : Type} [Field K]

/-- The restricted local sum has four-dimensional normalization.
No condition on the direction of the Fourier twist is needed. -/
theorem basis_slope_bound [Fintype K] [DecidableEq K] [CharP K 3]
    (φ : R3 →+* K) (hy : φ Y = 0)
    (hi : Y ∣ I*(q^3*(p*derivative Y)^2*Z^2*L^2*M^2) - 1)
    (H : R3) (hH : φ H ≠ 0) (t : R3 × R3) (ht : φ t.1 ≠ 0 ∨ φ t.2 ≠ 0)
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1) (l k α β : K) :
    ‖slopeMode ψ (-(φ H) / φ (slopeDen Y p q M L)) ((φ t.1)^3) ((φ t.2)^3) l k α β‖ ≤
      4 * (Fintype.card K : ℝ)^2 := by
  have hd : φ (slopeDen Y p q M L) ≠ 0 := by
    have h := slopeDen_inv φ hy hi
    intro hz
    simp [hz] at h
  exact slopeMode_bound ψ hψ _ _ _ _ _ _ _ (div_ne_zero (neg_ne_zero.mpr hH) hd)
    (ht.imp (pow_ne_zero 3) (pow_ne_zero 3))

theorem basis_shared_dvd (he : W E F = Z) (hi : Irreducible P)
    (hP : P ∣ Y) (hP' : P ∣ Y') (hz : ¬ P ∣ Z) (χ : AddChar (V3 N) ℂ)
    (t t' : R3 × R3) (ht : t ∈ basisSet Z Y p q E F j χ)
    (ht' : t' ∈ basisSet Z Y' p q E F j χ) :
    P ∣ t.1*t'.2 - t'.1*t.2 := by
  have h₁ : p*Y ∣ basisValue E F t := (mem_filter.mp ht).2.2.1
  have h₂ : p*Y' ∣ basisValue E F t' := (mem_filter.mp ht').2.2.1
  apply shared_prime_dvd hi t.1 t.2 t'.1 t'.2 E F
    ((dvd_mul_of_dvd_right hP p).trans h₁) ((dvd_mul_of_dvd_right hP' p).trans h₂)
  by_cases ha : P ∣ E
  · right
    intro hb
    apply hz
    rw [← he,W]
    exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_right hb _)
  exact Or.inl ha

end Chowla02

/- Local source credit: Chowla02, Task02Basis.lean. The proof text is included here. -/
