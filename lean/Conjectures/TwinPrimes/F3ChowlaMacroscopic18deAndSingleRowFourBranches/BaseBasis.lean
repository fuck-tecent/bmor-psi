import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseProgress
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Field.ZMod
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseResidues
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseJets
import Conjectures.TwinPrimes.F3ChowlaMacroscopic18deAndSingleRowFourBranches.BaseWeights
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/- Task02Basis -/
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

/- Task02Boundary -/
/- BoundTop -/
namespace Chowla02
open Polynomial

variable {Q Q' V V' F : R3} {n m f : ℕ}

/-- The cross difference has no term of degree deg(Q Q') - 1 or higher. -/
theorem res3_eq_of_cross_degree (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hd : (V*Q' - V'*Q).natDegree + 1 < (Q*Q').natDegree) :
    res3 Q V = res3 Q' V' := by
  rw [← res3_scale hQ hQ' V, ← res3_scale hQ' hQ V', mul_comm Q' Q,
    ← sub_eq_zero, ← res3_sub, mul_comm Q' V, mul_comm Q V']
  exact res3_zero_of_degree hd

/-- Agreement of the top coefficients of the numerator and denominator
suffices to identify the residue. The moduli need not be coprime. -/
theorem res3_eq_of_top (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hn : Q.natDegree = n) (hn' : Q'.natDegree = n)
    (hv : V.natDegree ≤ m) (hv' : V'.natDegree ≤ m)
    (hV : (V - V').natDegree + 1 < n)
    (hD : (Q - Q').natDegree + m + 1 < 2*n) :
    res3 Q V = res3 Q' V' := by
  apply res3_eq_of_cross_degree hQ hQ'
  rw [natDegree_mul hQ.ne_zero hQ'.ne_zero, hn, hn',
    show V*Q' - V'*Q = (V - V')*Q' - V'*(Q - Q') by ring]
  have hmax := max_le hv hv'
  have hu := natDegree_sub_le_of_le
    (natDegree_mul_le_of_le (le_refl (V - V').natDegree) hn'.le)
    (natDegree_mul_le_of_le ((le_max_right _ _).trans hmax) (le_refl (Q - Q').natDegree))
  omega

/-- Allow a common multiplier of degree at most f in both numerators. -/
theorem res3_mul_eq_of_top (hQ : Q.Monic) (hQ' : Q'.Monic)
    (hn : Q.natDegree = n) (hn' : Q'.natDegree = n)
    (hv : V.natDegree ≤ m) (hv' : V'.natDegree ≤ m) (hf : F.natDegree ≤ f)
    (hV : (V - V').natDegree + f + 1 < n)
    (hD : (Q - Q').natDegree + m + f + 1 < 2*n) :
    res3 Q (V*F) = res3 Q' (V'*F) := by
  apply res3_eq_of_top hQ hQ' hn hn' (natDegree_mul_le_of_le hv hf)
    (natDegree_mul_le_of_le hv' hf)
  · rw [← sub_mul]
    exact (Nat.add_le_add_right (natDegree_mul_le_of_le le_rfl hf) 1).trans_lt hV
  · omega

end Chowla02

/- BoundRecip -/
namespace Chowla02
open Polynomial

variable {Q H R Q' R' U F T T' V V' : R3}

/-- With V = R B the lift R T at the second modulus absorbs the factor R. -/
theorem boundRecip_mul (hQ : Q.Monic) (hH : H.Monic) (hR : R.Monic)
    (hc : IsCoprime Q H) (hU : Q ∣ H*U-F) (hT : H ∣ Q*R*T-F) (B : R3) :
    res3 Q (B*U) = res3 (Q*H*R) ((R*B)*F) - res3 H ((R*B)*T) := by
  rw [mul_assoc Q R T] at hT
  rw [res3_reciprocity hQ hH B U F (R*T) hU hT hc, res3_extend hQ hH hR,
    mul_left_comm B R T, ← mul_assoc R B T]

theorem boundRecip (hQ : Q.Monic) (hH : H.Monic) (hR : R.Monic)
    (hc : IsCoprime Q H) (hU : Q ∣ H*U-F) (hT : H ∣ Q*R*T-F) (hV : R ∣ V) :
    res3 Q ((V /ₘ R)*U) = res3 (Q*H*R) (V*F) - res3 H (V*T) := by
  obtain ⟨B, rfl⟩ := hV
  rw [mul_divByMonic_cancel_left B hR]
  exact boundRecip_mul hQ hH hR hc hU hT B

/-- The lift depends on Q R modulo H and on F, independently of V. -/
theorem boundRecip_exists (hc : IsCoprime H (Q*R)) (F : R3) :
    ∃ T : R3, H ∣ Q*R*T-F := by
  obtain ⟨u,v,h⟩ := hc
  refine ⟨v*F, -u*F, ?_⟩
  calc
    _ = Q*R*(v*F) - 1*F := by rw [one_mul]
    _ = _ := by rw [← h]; ring

theorem boundRecip_exists_short (hH : H.Monic) (hc : IsCoprime H (Q*R)) (F : R3) :
    ∃ T : R3, T.degree < H.degree ∧ H ∣ Q*R*T-F := by
  obtain ⟨T, ht⟩ := boundRecip_exists hc F
  refine ⟨T %ₘ H, degree_modByMonic_lt T hH, ?_⟩
  have hd := dvd_add (dvd_mul_of_dvd_right (dvd_modByMonic_sub T H) (Q*R)) ht
  rwa [mul_sub, sub_add_sub_cancel] at hd

/-- Congruent denominators give congruent lifted numerators. -/
theorem boundRecip_lift_congr (hc : IsCoprime H (Q*R))
    (hD : H ∣ Q*R-Q'*R') (hT : H ∣ Q*R*T-F) (hT' : H ∣ Q'*R'*T'-F) :
    H ∣ T-T' := by
  apply hc.dvd_of_dvd_mul_left
  have hd := dvd_sub (dvd_sub hT hT') (dvd_mul_of_dvd_left hD T')
  convert hd using 1
  ring

theorem boundRecip_congr (hH : H.Monic) (hc : IsCoprime H (Q*R)) (hV : H ∣ V-V')
    (hD : H ∣ Q*R-Q'*R') (hT : H ∣ Q*R*T-F) (hT' : H ∣ Q'*R'*T'-F) :
    res3 H (V*T) = res3 H (V'*T') := by
  apply res3_congr hH
  have ht := boundRecip_lift_congr hc hD hT hT'
  rw [show V*T - V'*T' = (V-V')*T + V'*(T-T') by ring]
  exact dvd_add (dvd_mul_of_dvd_left hV T) (dvd_mul_of_dvd_right ht V')

end Chowla02

/- BoundStable -/
namespace Chowla02
open Polynomial

variable {Q Q' H R R' V V' U U' F : R3} {n j N : ℕ}

structure BoundaryEq (H D D' V V' : R3) (n j N : ℕ) : Prop where
  size : D.natDegree = n
  size' : D'.natDegree = n
  low : H ∣ V - V'
  lowD : H ∣ D - D'
  high : (V-V').natDegree + N + 1 < n
  highD : (D-D').natDegree + N < n + j
  hv : V.natDegree + j < n
  hv' : V'.natDegree + j < n

theorem boundStable (hQ : Q.Monic) (hQ' : Q'.Monic) (hH : H.Monic)
    (hR : R.Monic) (hR' : R'.Monic)
    (hc : IsCoprime H (Q*R)) (hc' : IsCoprime H (Q'*R'))
    (hU : Q ∣ H*U-F) (hU' : Q' ∣ H*U'-F)
    (hV : R ∣ V) (hV' : R' ∣ V') (hf : F.natDegree ≤ N + H.natDegree)
    (h : BoundaryEq H (Q*R) (Q'*R') V V' n j N) :
    res3 Q ((V /ₘ R)*U) = res3 Q' ((V' /ₘ R')*U') := by
  obtain ⟨T,hT⟩ := boundRecip_exists hc F
  obtain ⟨T',hT'⟩ := boundRecip_exists hc' F
  rw [boundRecip hQ hH hR hc.of_mul_right_left.symm hU hT hV,
    boundRecip hQ' hH hR' hc'.of_mul_right_left.symm hU' hT' hV',
    boundRecip_congr hH hc h.low h.lowD hT hT', mul_right_comm Q H R, mul_right_comm Q' H R']
  congr 1
  have hn : (Q*R*H).natDegree = n+H.natDegree := by
    rw [natDegree_mul (hQ.mul hR).ne_zero hH.ne_zero, h.size]
  have hn' : (Q'*R'*H).natDegree = n+H.natDegree := by
    rw [natDegree_mul (hQ'.mul hR').ne_zero hH.ne_zero, h.size']
  have hv := h.hv
  have hv' := h.hv'
  refine res3_mul_eq_of_top ((hQ.mul hR).mul hH) ((hQ'.mul hR').mul hH) hn hn'
    (m := n-j-1) (by omega) (by omega) hf ?_ ?_
  · have := h.high
    omega
  · have := h.highD
    rw [← sub_mul]
    have hd : ((Q*R-Q'*R')*H).natDegree ≤
        (Q*R-Q'*R').natDegree + H.natDegree := natDegree_mul_le
    omega

theorem boundTest {q : R3} (hQ : Q.Monic) (hQ' : Q'.Monic) (hq : q.Monic)
    (hR : R.Monic) (hR' : R'.Monic)
    (hc : IsCoprime (q^3) (Q^2*R)) (hc' : IsCoprime (q^3) (Q'^2*R'))
    (hV : R ∣ V) (hV' : R' ∣ V')
    (h : BoundaryEq (q^3) (Q^2*R) (Q'^2*R') V V' n j N)
    (χ : AddChar (V3 N) ℂ) :
    resTest Q q (V /ₘ R) χ ↔ resTest Q' q (V' /ₘ R') χ := by
  have lift {P : R3} (hp : IsCoprime (q^3) (P^2)) (x : R3) :
      ∃ u : R3, P^2 ∣ q^3*u-x := by
    obtain ⟨a,b,he⟩ := hp
    refine ⟨a*x, -b*x, ?_⟩
    calc
      _ = q^3*(a*x) - 1*x := by rw [one_mul]
      _ = _ := by rw [← he]; ring
  have he (x : V3 N) {u v : R3} (hu : Q^2 ∣ q^3*u - x.val)
      (hv : Q'^2 ∣ q^3*v - x.val) :
      res3 (Q^2) ((V /ₘ R)*u) = res3 (Q'^2) ((V' /ₘ R')*v) := by
    refine boundStable (hQ.pow 2) (hQ'.pow 2) (hq.pow 3) hR hR' hc hc' hu hv hV hV' ?_ h
    by_cases hx : x.val = 0
    · simp [hx]
    have hs := (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.property)
    omega
  constructor
  · intro ht x v hv
    obtain ⟨u,hu⟩ := lift hc.of_mul_right_left x.val
    rw [← he x hu hv]
    exact ht x u hu
  · intro ht x u hu
    obtain ⟨v,hv⟩ := lift hc'.of_mul_right_left x.val
    rw [he x hu hv]
    exact ht x v hv

end Chowla02

/- BoundJoint -/
namespace Chowla02
open Polynomial

variable {Q Q' H R R' V V' U U' M q a : R3} {n j N : ℕ}

theorem BoundaryEq.of_dvd {D D' H' : R3} (h : BoundaryEq H D D' V V' n j N) (hd : H' ∣ H) :
    BoundaryEq H' D D' V V' n j N :=
  ⟨h.size,h.size',hd.trans h.low,hd.trans h.lowD,h.high,h.highD,h.hv,h.hv'⟩

theorem boundary_joint (hQ : Q.Monic) (hQ' : Q'.Monic) (hM : M.Monic) (hq : q.Monic)
    (hR : R.Monic) (hR' : R'.Monic)
    (hc : IsCoprime (M*q^3) (Q^2*R)) (hc' : IsCoprime (M*q^3) (Q'^2*R'))
    (hU : Q^2 ∣ M*q^3*U - (M*X^N+a)) (hU' : Q'^2 ∣ M*q^3*U' - (M*X^N+a))
    (hV : R ∣ V) (hV' : R' ∣ V') (ha : a.natDegree ≤ N + M.natDegree)
    (h : BoundaryEq (M*q^3) (Q^2*R) (Q'^2*R') V V' n j N)
    (χ : AddChar (V3 N) ℂ) :
    res3 (Q^2) ((V /ₘ R)*U) = res3 (Q'^2) ((V' /ₘ R')*U') ∧
    (resTest Q q (V /ₘ R) χ ↔ resTest Q' q (V' /ₘ R') χ) := by
  have hf : (M*X^N+a).natDegree ≤ N+(M*q^3).natDegree := by
    rw [natDegree_mul hM.ne_zero (hq.pow 3).ne_zero]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by omega))
    apply natDegree_mul_le.trans
    rw [natDegree_X_pow]
    omega
  exact ⟨boundStable (hQ.pow 2) (hQ'.pow 2) (hM.mul (hq.pow 3)) hR hR' hc hc'
      hU hU' hV hV' hf h,
    boundTest hQ hQ' hq hR hR' hc.of_mul_left_right hc'.of_mul_left_right hV hV'
      (h.of_dvd (dvd_mul_left _ _)) χ⟩

end Chowla02

/- BoundHeight -/
namespace Chowla02
open Polynomial

variable {E F E' F' c d : R3} {l k a δ j n : ℕ}

/-- The Wronskian retains the common precision of the two columns. -/
theorem boundHeight_W (hE : E.natDegree ≤ l) (hF : F.natDegree ≤ k)
    (hE' : E'.natDegree ≤ l) (hF' : F'.natDegree ≤ k)
    (hDE : E-E' = 0 ∨ (E-E').natDegree + δ ≤ l) (hDF : F-F' = 0 ∨ (F-F').natDegree + δ ≤ k)
    (ha : a+1 = l+k) (hδ : δ ≤ a) :
    (W E F - W E' F').natDegree + δ ≤ a := by
  have he : W E F - W E' F' = W (E-E') F + W E' (F-F') := by
    simp only [W, map_sub]
    ring
  rw [he]
  have hcols := And.intro (max_le hE hE') (max_le hF hF')
  have hw₁ : (W (E-E') F).natDegree + δ ≤ a := by
    rcases hDE with h | h
    · simpa [h,W] using hδ
    have := W_natDegree_le (E-E') F
    omega
  have hw₂ : (W E' (F-F')).natDegree + δ ≤ a := by
    rcases hDF with h | h
    · simpa [h,W] using hδ
    have := W_natDegree_le E' (F-F')
    omega
  have := natDegree_add_le (W (E-E') F) (W E' (F-F'))
  omega

private theorem boundHeight_term {P : R3} (hp : P = 0 ∨ P.natDegree + δ ≤ l)
    (hn : δ+j < n) (hc : c = 0 ∨ 3*c.natDegree+l+j < n) :
    (c^3 * P).natDegree + δ + j < n := by
  rcases hp with rfl | hp
  · simpa using hn
  rcases hc with rfl | hc
  · simpa using hn
  · have hpow : (c^3).natDegree ≤ 3*c.natDegree := natDegree_pow_le
    have hprod := natDegree_mul_le_of_le hpow (le_refl P.natDegree)
    omega

/-- The same pair of cubic coefficients gives two bounded polynomials,
and the difference gains δ degrees, even for zero coefficients. -/
theorem boundHeight_cube (hE : E.natDegree ≤ l) (hF : F.natDegree ≤ k)
    (hE' : E'.natDegree ≤ l) (hF' : F'.natDegree ≤ k)
    (hDE : E-E' = 0 ∨ (E-E').natDegree + δ ≤ l) (hDF : F-F' = 0 ∨ (F-F').natDegree + δ ≤ k)
    (hn : δ+j < n) (hc : c = 0 ∨ 3*c.natDegree+l+j < n)
    (hd : d = 0 ∨ 3*d.natDegree+k+j < n) :
    ((c^3*E+d^3*F)-(c^3*E'+d^3*F')).natDegree + δ + j < n ∧
      (c^3*E+d^3*F).natDegree + j < n ∧ (c^3*E'+d^3*F').natDegree + j < n := by
  have hsum {P R : R3} {t : ℕ} (hp : P = 0 ∨ P.natDegree + t ≤ l)
      (hr : R = 0 ∨ R.natDegree + t ≤ k) (ht : t+j < n) :
      (c^3*P + d^3*R).natDegree + t + j < n := by
    have hu := boundHeight_term hp ht hc
    have hv := boundHeight_term hr ht hd
    have hs := natDegree_add_le (c^3*P) (d^3*R)
    omega
  rw [show (c^3*E+d^3*F)-(c^3*E'+d^3*F') = c^3*(E-E')+d^3*(F-F') by ring]
  exact ⟨hsum hDE hDF hn, hsum (t := 0) (Or.inr hE) (Or.inr hF) (by omega),
    hsum (t := 0) (Or.inr hE') (Or.inr hF') (by omega)⟩

end Chowla02

/- BoundJet -/
namespace Chowla02
open Polynomial

variable {H E F E' F' : R3}

/-- Both entries of the Wronskian may be changed modulo H². -/
theorem boundJet_W (hE : H^2 ∣ E-E') (hF : H^2 ∣ F-F') :
    H ∣ W E F - W E' F' := by
  have hd := dvd_sub (W_congr_sq E hF) (W_congr_sq F' hE)
  convert hd using 1
  unfold W
  ring

/-- Only the values modulo H enter the cubic linear combination. -/
theorem boundJet_value (hE : H ∣ E-E') (hF : H ∣ F-F') (c d : R3) :
    H ∣ (c^3*E + d^3*F) - (c^3*E' + d^3*F') := by
  rw [show (c^3*E + d^3*F) - (c^3*E' + d^3*F') =
    c^3*(E-E') + d^3*(F-F') by ring]
  exact dvd_add (dvd_mul_of_dvd_right hE _) (dvd_mul_of_dvd_right hF _)

theorem boundJet_value_sq (hE : H^2 ∣ E-E') (hF : H^2 ∣ F-F') (c d : R3) :
    H ∣ (c^3*E + d^3*F) - (c^3*E' + d^3*F') := by
  have hh : H ∣ H^2 := by rw [sq]; exact dvd_mul_right _ _
  exact boundJet_value (hh.trans hE) (hh.trans hF) c d

theorem boundJet_denom (hE : H^2 ∣ E-E') (hF : H^2 ∣ F-F') (Y R : R3) :
    H ∣ (W E F*Y)^2*R - (W E' F'*Y)^2*R := by
  rw [← sub_mul, sq_sub_sq, ← sub_mul]
  exact dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (boundJet_W hE hF) Y) _) R

theorem boundJet_dvd_iff (hE : H ∣ E-E') (hF : H ∣ F-F') (c d : R3) :
    H ∣ c^3*E + d^3*F ↔ H ∣ c^3*E' + d^3*F' :=
  dvd_iff_dvd_of_dvd_sub (boundJet_value hE hF c d)

end Chowla02

/- BoundFiber -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {R F G : R3} {m δ : ℕ}

/-- Fixing the top coefficients is a strict bound on the difference. -/
theorem boundFiber_coeff (m δ : ℕ) (F G : R3) :
    (G-F).degree < ↑(m-δ) ↔ ∀ i : ℕ, m-δ ≤ i → G.coeff i = F.coeff i := by
  simp only [degree_lt_iff_coeff_zero, coeff_sub, sub_eq_zero]

theorem boundFiber_mul (hR : R ≠ 0) (m δ : ℕ) (t : V3 (m-δ-R.natDegree)) :
    (R*t.val).degree < ↑(m-δ) := by
  by_cases hz : t.val = 0
  · simp [hz]
  have ht : t.val.natDegree < m-δ-R.natDegree :=
    (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp t.property)
  rw [← natDegree_lt_iff_degree_lt (mul_ne_zero hR hz), natDegree_mul hR hz]
  omega

/-- The affine description holds even when the free length truncates to zero. -/
theorem boundFiber_iff (hR : R ≠ 0) (m δ : ℕ) (F G : R3) :
    (R ∣ G-F ∧ (G-F).degree < ↑(m-δ)) ↔
      ∃! t : V3 (m-δ-R.natDegree), G = F + R*t.val := by
  constructor
  · rintro ⟨⟨u, hu⟩, hd⟩
    have hm : u ∈ V3 (m-δ-R.natDegree) := by
      by_cases hz : u = 0
      · rw [hz]; exact Submodule.zero_mem _
      rw [hu, ← natDegree_lt_iff_degree_lt (mul_ne_zero hR hz), natDegree_mul hR hz] at hd
      rw [mem_degreeLT, ← natDegree_lt_iff_degree_lt hz]
      omega
    have he : G = F + R*u := by rw [← hu, add_sub_cancel]
    refine ⟨⟨u,hm⟩, he, ?_⟩
    intro t ht
    exact Subtype.ext (mul_left_cancel₀ hR (add_left_cancel (ht.symm.trans he)))
  · rintro ⟨t, rfl, _⟩
    rw [add_sub_cancel_left]
    exact ⟨dvd_mul_right _ _, boundFiber_mul hR m δ t⟩

theorem boundFiber_mem_box (hF : F ∈ V3 m) (hd : (G-F).degree < ↑(m-δ)) : G ∈ V3 m := by
  have hg : G-F ∈ V3 m :=
    mem_degreeLT.mpr (hd.trans_le (Nat.cast_le.mpr (Nat.sub_le m δ)))
  simpa only [sub_add_cancel] using (V3 m).add_mem hg hF

noncomputable def boundFiber (R : R3) (m δ : ℕ) (F : R3) : Finset R3 :=
  let _ := boxFintype (m-δ-R.natDegree)
  univ.image (fun t : V3 (m-δ-R.natDegree) => F + R*t.val)

theorem boundFiber_mem (hR : R ≠ 0) (m δ : ℕ) (F G : R3) :
    G ∈ boundFiber R m δ F ↔ R ∣ G-F ∧ (G-F).degree < ↑(m-δ) := by
  let _ := boxFintype (m-δ-R.natDegree)
  rw [boundFiber, mem_image]
  constructor
  · rintro ⟨t, _, rfl⟩
    rw [add_sub_cancel_left]
    exact ⟨dvd_mul_right _ _, boundFiber_mul hR m δ t⟩
  · intro h
    obtain ⟨t, ht, _⟩ := (boundFiber_iff hR m δ F G).mp h
    exact ⟨t, mem_univ _, ht.symm⟩

theorem boundFiber_inj (hR : R ≠ 0) (m δ : ℕ) (F : R3) :
    Function.Injective (fun t : V3 (m-δ-R.natDegree) => F + R*t.val) :=
  fun _ _ he => Subtype.ext (mul_left_cancel₀ hR (add_left_cancel he))

theorem boundFiber_card (hR : R ≠ 0) (m δ : ℕ) (F : R3) :
    (boundFiber R m δ F).card = 3^(m-δ-R.natDegree) := by
  let _ := boxFintype (m-δ-R.natDegree)
  rw [boundFiber, card_image_of_injective _ (boundFiber_inj hR m δ F), card_univ,
    degreeLT_card_three]

theorem boundFiber_sum {A : Type*} [AddCommMonoid A] (hR : R ≠ 0) (m δ : ℕ)
    [Fintype (V3 (m-δ-R.natDegree))] (F : R3) (f : R3 → A) :
    ∑ G ∈ boundFiber R m δ F, f G = ∑ t : V3 (m-δ-R.natDegree), f (F + R*t.val) := by
  rw [boundFiber, sum_image (boundFiber_inj hR m δ F).injOn]
  exact sum_congr (by ext; simp) fun _ _ => rfl

theorem boundFiber_filter_card [Fintype (V3 m)] (hR : R ≠ 0) (δ : ℕ) (F : V3 m) :
    (univ.filter fun G : V3 m => R ∣ G.val-F.val ∧
      (G.val-F.val).degree < ↑(m-δ)).card = 3^(m-δ-R.natDegree) := by
  let S := univ.filter fun G : V3 m => R ∣ G.val-F.val ∧ (G.val-F.val).degree < ↑(m-δ)
  have he : S.image (fun G => G.val) = boundFiber R m δ F.val := by
    ext G
    rw [boundFiber_mem hR, mem_image]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (mem_filter.mp ht).2
    · intro h
      exact ⟨⟨G, boundFiber_mem_box F.property h.2⟩, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  have hc := congrArg Finset.card he
  rw [card_image_of_injective _ Subtype.val_injective, boundFiber_card hR] at hc
  exact hc

end Chowla02

/- BoundWindow -/
namespace Chowla02

/-- A budget for two columns, allowing a common loss C in each column.
Truncated subtraction also permits a shorter first column. -/
theorem basis_column_budget {a v r C l k' : ℕ}
    (hb : 6*v + 2*C + 200*r ≤ a) (hs : l+k' = a+1) (hl : l ≤ k') :
    3*v + 100*r ≤ k'+1-C ∧ 6*v + 200*r ≤ (l+1-C)+(k'+1-C) := by
  omega

namespace Window

variable {n d e r k g l k' : ℕ}

def boundDelta (n d e r k : ℕ) : ℕ :=
  (n-d-e) - resLength r (m n d e r) k + 1

def boundCost (n d e r k g : ℕ) : ℕ :=
  boundDelta n d e r k + 2*(r+e+3*g)

theorem boundWindow_delta (H : Window n d e r) (hr : 100 ≤ r) (hk : k = r/1000) :
    boundDelta n d e r k ≤ 18*k+4 ∧ boundDelta n d e r k ≤ r := by
  have hm := H.rounding.2.2.1
  unfold boundDelta resLength
  omega

/-- The window allows even a loss of 30r top coefficients per column. -/
theorem boundWindow_thirty (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : g ≤ 6*k) :
    6*v d e r + 2*(30*r+2*(r+e+3*g)) + 200*r ≤ a n d e r := by
  have hb := H.budget
  rw [min_eq_right he] at hb
  unfold a s m v Δ
  omega

theorem boundWindow_budget (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : g ≤ 6*k) :
    6*v d e r + 2*boundCost n d e r k g + 200*r ≤ a n d e r := by
  have hδ := (H.boundWindow_delta hr hk).2
  have hb := H.boundWindow_thirty he hr hk hq
  unfold boundCost
  omega

theorem boundWindow_columns (H : Window n d e r) (he : e ≤ d) (hr : 100 ≤ r)
    (hk : k = r/1000) (hq : g ≤ 6*k) (hs : l+k' = a n d e r+1) (hl : l ≤ k') :
    3*v d e r+100*r ≤ k'+1-boundCost n d e r k g ∧
    6*v d e r+200*r ≤ (l+1-boundCost n d e r k g)+(k'+1-boundCost n d e r k g) :=
  basis_column_budget (H.boundWindow_budget he hr hk hq) hs hl

end Window
end Chowla02

/- BoundColumns -/
namespace Chowla02
open Polynomial

variable {E E' F F' c d Y R H Z Z' : R3} {l k a δ n j N : ℕ}

theorem boundHeight_denom (hZ : Z.natDegree = a) (hZ' : Z'.natDegree = a)
    (hd : (Z-Z').natDegree + δ ≤ a)
    (hn : n = 2*(a+Y.natDegree)+R.natDegree) :
    ((Z*Y)^2*R - (Z'*Y)^2*R).natDegree + δ ≤ n := by
  rw [← sub_mul, sq_sub_sq, ← sub_mul]
  have h₁ := natDegree_mul_le_of_le hZ.le (le_refl Y.natDegree)
  have h₂ := natDegree_mul_le_of_le hZ'.le (le_refl Y.natDegree)
  have h₃ := natDegree_mul_le_of_le (le_refl (Z-Z').natDegree) (le_refl Y.natDegree)
  have h₄ := natDegree_mul_le_of_le (natDegree_mul_le_of_le (natDegree_add_le_of_le h₁ h₂) h₃)
    (le_refl R.natDegree)
  omega

theorem boundHeight_part {G G' : R3} {m : ℕ}
    (h : (G-G').degree < ↑(m+1-δ)) :
    G-G' = 0 ∨ (G-G').natDegree + δ ≤ m := by
  by_cases he : G-G' = 0
  · exact Or.inl he
  have := (natDegree_lt_iff_degree_lt he).mpr h
  exact Or.inr (by omega)

theorem boundary_columns (hY : Y.Monic) (hR : R.Monic)
    (hz : (W E F).Monic) (hz' : (W E' F').Monic)
    (hl : (W E F).natDegree = a) (hl' : (W E' F').natDegree = a)
    (hE : E.natDegree ≤ l) (hF : F.natDegree ≤ k)
    (hE' : E'.natDegree ≤ l) (hF' : F'.natDegree ≤ k)
    (hDE : (E-E').degree < ↑(l+1-δ)) (hDF : (F-F').degree < ↑(k+1-δ))
    (hmE : H^2 ∣ E-E') (hmF : H^2 ∣ F-F')
    (ha : a+1 = l+k) (hδ : δ ≤ a) (hN : N < δ+j)
    (hn : n = 2*(a+Y.natDegree)+R.natDegree) (hs : δ+j < n)
    (hc : c = 0 ∨ 3*c.natDegree+l+j < n) (hd : d = 0 ∨ 3*d.natDegree+k+j < n) :
    BoundaryEq H ((W E F*Y)^2*R) ((W E' F'*Y)^2*R)
      (c^3*E+d^3*F) (c^3*E'+d^3*F') n j N := by
  have h₁ := boundHeight_part hDE
  have h₂ := boundHeight_part hDF
  have hw := boundHeight_W hE hF hE' hF' h₁ h₂ ha hδ
  have hD := boundHeight_denom hl hl' hw hn
  obtain ⟨hV,hv,hv'⟩ := boundHeight_cube hE hF hE' hF' h₁ h₂ hs hc hd
  refine ⟨?_,?_,boundJet_value_sq hmE hmF c d,boundJet_denom hmE hmF Y R,
    by omega,by omega,hv,hv'⟩
  · rw [natDegree_mul ((hz.mul hY).pow 2).ne_zero hR.ne_zero, natDegree_pow,
      natDegree_mul hz.ne_zero hY.ne_zero, hl, hn]
  · rw [natDegree_mul ((hz'.mul hY).pow 2).ne_zero hR.ne_zero, natDegree_pow,
      natDegree_mul hz'.ne_zero hY.ne_zero, hl', hn]

end Chowla02

/- BoundAverage -/
namespace Chowla02
open Finset Polynomial

theorem bound_average_shift {G T : Type*} [AddCommGroup G] [Fintype G]
    [Fintype T] [Nonempty T] (f : G → ℂ) (shift : T → G) (C : ℝ)
    (h : ∀ x : G, ‖∑ t : T, f (x + shift t)‖ ≤ Fintype.card T * C) :
    ‖∑ x : G, f x‖ ≤ Fintype.card G * C := by
  have hT : (0:ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos (α := T)
  have he : (∑ x : G, ∑ t : T, f (x + shift t)) =
      (Fintype.card T : ℂ) * ∑ x : G, f x := by
    rw [sum_comm]
    have htr (t : T) : (∑ x : G, f (x + shift t)) = ∑ x : G, f x :=
      Equiv.sum_comp (Equiv.addRight (shift t)) f
    simp only [htr, sum_const, card_univ, nsmul_eq_mul]
  have hu := (norm_sum_le univ (fun x : G => ∑ t : T, f (x + shift t))).trans
    (sum_le_sum (fun x _ => h x))
  rw [he, norm_mul, Complex.norm_natCast, sum_const, card_univ, nsmul_eq_mul,
    mul_left_comm (Fintype.card G : ℝ)] at hu
  exact le_of_mul_le_mul_left hu hT

noncomputable def boundShift {R : R3} (hr : R ≠ 0) (m δ : ℕ)
    (t : V3 (m-δ-R.natDegree)) : V3 m :=
  ⟨R*t.val, mem_degreeLT.mpr ((boundFiber_mul hr m δ t).trans_le
    (Nat.cast_le.mpr (Nat.sub_le m δ)))⟩

/-- Average over an affine box inside each original column. The outer
estimate pays only the bound on a normalized inner average. -/
theorem bound_average_columns {R : R3} (hr : R ≠ 0) (m k δ : ℕ)
    [Fintype (V3 m)] [Fintype (V3 k)]
    [Fintype (V3 (m-δ-R.natDegree))] [Fintype (V3 (k-δ-R.natDegree))]
    (f : R3 → R3 → ℂ) (C : ℝ)
    (h : ∀ (x : V3 m) (y : V3 k),
      ‖∑ a ∈ boundFiber R m δ x.val, ∑ b ∈ boundFiber R k δ y.val, f a b‖ ≤
        (3:ℝ)^((m-δ-R.natDegree)+(k-δ-R.natDegree))*C) :
    ‖∑ x : V3 m, ∑ y : V3 k, f x.val y.val‖ ≤ (3:ℝ)^(m+k)*C := by
  let T := V3 (m-δ-R.natDegree) × V3 (k-δ-R.natDegree)
  have hu := bound_average_shift
    (fun x : V3 m × V3 k => f x.1.val x.2.val)
    (fun t : T => (boundShift hr m δ t.1, boundShift hr k δ t.2)) C
  have hinner (x : V3 m × V3 k) := h x.1 x.2
  simp only [T, Fintype.sum_prod_type, Fintype.card_prod, degreeLT_card_three,
    Nat.cast_pow, Nat.cast_ofNat, ← pow_add] at hu
  apply hu
  intro x
  have hs := hinner x
  simp_rw [boundFiber_sum hr] at hs
  exact hs

end Chowla02

/- Task02Twist -/
/- JetUnit -/
namespace Chowla02
open Polynomial

noncomputable def jetUnit (B R ξ : R3) : R3 := (R*ξ) %ₘ (B^2)

variable {B R Y D : R3}

/-- Reduction modulo B² respects multiplication by the same unit in both
coordinates, for every divisor of B². -/
theorem jetUnit_dvd_of_dvd_sq (hc : IsCoprime B R) (hD : D ∣ B^2) (c d ξ ζ : R3) :
    D ∣ d^3*jetUnit B R ξ - c^3*jetUnit B R ζ ↔ D ∣ d^3*ξ - c^3*ζ := by
  have hR : IsCoprime D R :=
    (show IsCoprime (B^2) R from hc.pow_left).of_isCoprime_of_dvd_left hD
  have he (t : R3) : D ∣ jetUnit B R t - R*t := hD.trans (dvd_modByMonic_sub _ _)
  refine Iff.trans ?_ hR.dvd_mul_left_iff
  apply dvd_iff_dvd_of_dvd_sub
  convert dvd_sub (dvd_mul_of_dvd_right (he ξ) (d^3))
    (dvd_mul_of_dvd_right (he ζ) (c^3)) using 1
  ring

theorem jetUnit_dvd (hc : IsCoprime B R) (hY : Y ∣ B) (c d ξ ζ : R3) :
    Y ∣ d^3*jetUnit B R ξ - c^3*jetUnit B R ζ ↔ Y ∣ d^3*ξ - c^3*ζ :=
  jetUnit_dvd_of_dvd_sq hc (hY.trans (dvd_pow_self _ (by decide))) c d ξ ζ

theorem jetUnit_dvd_sq (hc : IsCoprime B R) (hY : Y ∣ B) (c d ξ ζ : R3) :
    Y^2 ∣ d^3*jetUnit B R ξ - c^3*jetUnit B R ζ ↔ Y^2 ∣ d^3*ξ - c^3*ζ :=
  jetUnit_dvd_of_dvd_sq hc (by rw [sq, sq]; exact mul_dvd_mul hY hY) c d ξ ζ

/-- Multiplication by R permutes canonical representatives modulo B². -/
theorem jetUnit_bijective (hB : B.Monic) (hc : IsCoprime B R) :
    Function.Bijective (fun ξ : V3 (B^2).natDegree => residue3 (hB.pow 2) (R*ξ.val)) := by
  let _ := boxFintype (B^2).natDegree
  apply Function.Injective.bijective_of_finite
  intro ξ ζ he
  have hd : B^2 ∣ R*ξ.val - R*ζ.val := by
    rw [← residue3_zero (hB.pow 2), map_sub, sub_eq_zero]
    exact he
  rw [← mul_sub] at hd
  have hR : IsCoprime (B^2) R := hc.pow_left
  apply Subtype.ext
  apply sub_eq_zero.mp
  by_contra hn
  have hlow := natDegree_le_of_dvd (hR.dvd_of_dvd_mul_left hd) hn
  have hhi : (ξ.val - ζ.val).natDegree < (B^2).natDegree :=
    (natDegree_lt_iff_degree_lt hn).mpr
      (mem_degreeLT.mp ((V3 _).sub_mem ξ.property ζ.property))
  exact hhi.not_ge hlow

end Chowla02

/- JetShear -/
namespace Chowla02
open Polynomial

variable {K : Type*} [Field K] {R : R3}

/-- Pull a linear phase on the value and derivative back along multiplication by R. -/
theorem jetShear_twist (φ : R3 →+* K) (R X : R3) (l α : K) :
    l*φ (R*X) + α*φ (derivative (R*X)) =
      (l*φ R + α*φ (derivative R))*φ X + (α*φ R)*φ (derivative X) := by
  rw [derivative_mul, map_add, map_mul, map_mul, map_mul]
  ring

theorem jetShear_affine (φ : R3 →+* K) (R A X : R3) (l α : K) :
    l*φ (A + R*X) + α*φ (derivative (A + R*X)) =
      (l*φ A + α*φ (derivative A)) +
      ((l*φ R + α*φ (derivative R))*φ X + (α*φ R)*φ (derivative X)) := by
  rw [← jetShear_twist, map_add, map_add, map_add]
  ring

/-- The derivative coordinates are scaled by the same nonzero factor. -/
theorem jetShear_deriv (φ : R3 →+* K) (hR : φ R ≠ 0) (u v α β : K) :
    v*(α*φ R) - u*(β*φ R) = 0 ↔ v*α - u*β = 0 := by
  rw [show v*(α*φ R) - u*(β*φ R) = (v*α - u*β)*φ R by ring,
    mul_eq_zero, or_iff_left hR]

/-- The two simultaneous linear relations are preserved in both directions.
The first relation alone acquires a multiple of the second. -/
theorem jetShear_rows (φ : R3 →+* K) (hR : φ R ≠ 0) (u v l α k β : K) :
    (v*(l*φ R + α*φ (derivative R)) - u*(k*φ R + β*φ (derivative R)) = 0 ∧
      v*(α*φ R) - u*(β*φ R) = 0) ↔ (v*l - u*k = 0 ∧ v*α - u*β = 0) := by
  rw [jetShear_deriv φ hR]
  apply and_congr_left
  intro h
  rw [show v*(l*φ R + α*φ (derivative R)) - u*(k*φ R + β*φ (derivative R)) =
    (v*l - u*k)*φ R + (v*α - u*β)*φ (derivative R) by ring,
    h, zero_mul, add_zero, mul_eq_zero, or_iff_left hR]

theorem jetShear_W (R E F : R3) : W (R*E) (R*F) = R^2 * W E F :=
  W_mul_both R E F

theorem jetShear_W_affine (R A B E F : R3) :
    W (A + R*E) (B + R*F) =
      W A B + W A (R*F) + W (R*E) B + R^2 * W E F := by
  rw [← jetShear_W]
  simp only [W, map_add]
  ring

end Chowla02

/- JetUnitShort -/
namespace Chowla02
open Polynomial
variable {B : R3}

theorem jetUnit_affine (hB : B.Monic) (R ξ A x : R3) :
    res3 (B^2) (ξ*(A+R*x)) =
      res3 (B^2) (ξ*A) + res3 (B^2) (jetUnit B R ξ * x) := by
  rw [mul_add, res3_add, mul_left_comm ξ R x, ← mul_assoc R]
  congr 1
  symm
  apply res3_congr (hB.pow 2)
  rw [← sub_mul]
  exact dvd_mul_of_dvd_left (dvd_modByMonic_sub _ _) x

theorem jetUnit_short (hB : B.Monic) (R ξ A : R3) (m : ℕ) :
    (∀ x : V3 m, res3 (B^2) (ξ*(A+R*x.val)) = res3 (B^2) (ξ*A)) ↔
    jetUnit B R ξ = 0 ∨ (jetUnit B R ξ).natDegree + m < 2*B.natDegree := by
  constructor
  · intro h
    rw [← hB.natDegree_pow]
    refine res3_short (hB.pow 2) (degree_modByMonic_lt _ (hB.pow 2)) ?_
    intro x hx
    have he := h ⟨x,mem_degreeLT.mpr hx⟩
    rw [jetUnit_affine hB, add_eq_left] at he
    exact he
  · intro hs x
    rw [jetUnit_affine hB, add_eq_left]
    rcases hs with hz | hs
    · rw [hz, zero_mul, res3_zero]
    by_cases hx : x.val = 0
    · rw [hx, mul_zero, res3_zero]
    have h := (natDegree_lt_iff_degree_lt hx).mpr (mem_degreeLT.mp x.property)
    apply res3_zero_of_degree
    rw [natDegree_pow]
    have : (jetUnit B R ξ * x.val).natDegree ≤ (jetUnit B R ξ).natDegree + x.val.natDegree :=
      natDegree_mul_le
    omega

end Chowla02

/- SlopeSupport -/
namespace Chowla02
open Finset CubicJet
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem lineMode_vanish (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (z k α β : K) (hb : β ≠ 0) :
    lineMode ψ z k α β = 0 := by
  have hv : ∑ d : K, ψ (β*d) = 0 := by
    have hψ : ψ ≠ 0 := hp
    exact (Equiv.sum_comp (Equiv.mulLeft₀ β hb) ψ).trans
      ((AddChar.sum_eq_ite ψ).trans (ite_eq_right hψ))
  unfold lineMode
  refine sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
  simp only [AddChar.map_add_eq_mul, ← mul_sum, hv, mul_zero]

theorem slopeMode_support (ψ : AddChar K ℂ) (hp : ψ ≠ 1) (z u v l k α β : K)
    (h : slopeMode ψ z u v l k α β ≠ 0) : v*α-u*β = 0 := by
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · simp [hu,hv]
    by_cases ha : α = 0
    · simp [ha,hu]
    rw [slopeMode_swap, hu, slopeMode_axis ψ z v k l β α hv,
      lineMode_vanish ψ hp _ _ _ _ ha] at h
    exact (h rfl).elim
  have hs : β-α*(v/u) = 0 := by
    by_contra hb
    rw [slopeMode_shear ψ z u v l k α β (v/u), mul_div_cancel₀ _ hu, sub_self,
      slopeMode_axis ψ z u l _ α _ hu, lineMode_vanish ψ hp _ _ _ _ hb] at h
    exact h rfl
  rw [sub_eq_zero.mp hs, sub_eq_zero, mul_left_comm u, mul_div_cancel₀ _ hu, mul_comm]


theorem slopeMode_support_affine (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (φ : R3 →+* K) (R : R3) (hR : φ R ≠ 0)
    (z u v l k α β : K)
    (h : slopeMode ψ z u v (l*φ R + α*φ (Polynomial.derivative R))
      (k*φ R + β*φ (Polynomial.derivative R)) (α*φ R) (β*φ R) ≠ 0) :
    v*α - u*β = 0 :=
  (jetShear_deriv φ hR u v α β).mp (slopeMode_support ψ hp _ _ _ _ _ _ _ h)

end Chowla02

/- JetSplit -/
namespace Chowla02
open Polynomial

variable {P T : R3}

/-- A single pair of Bézout coefficients splits every numerator. -/
theorem jetSplit (hP : P.Monic) (hT : T.Monic) (hc : IsCoprime P T) :
    ∃ J K : R3, P ∣ T*J-1 ∧ T ∣ P*K-1 ∧
      ∀ ξ X : R3, res3 (P*T) (ξ*X) =
        res3 P (J*ξ*X) + res3 T (K*ξ*X) := by
  obtain ⟨K, J, h⟩ := hc
  refine ⟨J, K, ⟨-K, ?_⟩, ⟨-J, ?_⟩, ?_⟩
  · rw [← h]
    ring
  · rw [← h]
    ring
  intro ξ X
  rw [← res3_split hP hT]
  apply congrArg (res3 (P*T))
  calc
    ξ*X = (K*P + J*T)*(ξ*X) := by rw [h, one_mul]
    _ = T*(J*ξ*X) + P*(K*ξ*X) := by ring

/-- The same decomposition for a phase on jets modulo the squared modulus. -/
theorem jetSplit_sq (hP : P.Monic) (hT : T.Monic) (hc : IsCoprime P T) :
    ∃ J K : R3, P^2 ∣ T^2*J-1 ∧ T^2 ∣ P^2*K-1 ∧
      ∀ ξ X : R3, res3 ((P*T)^2) (ξ*X) =
        res3 (P^2) (J*ξ*X) + res3 (T^2) (K*ξ*X) := by
  rw [mul_pow]
  exact jetSplit (hP.pow 2) (hT.pow 2) hc.pow_left.pow_right

end Chowla02

/- JetLocal -/
namespace Chowla02
open Polynomial

variable {P T ξ ζ J l k α β : R3}

/-- Convert a numerator modulo P² into a value and a derivative coefficient. -/
theorem jetLocal_expand (hP : P.Monic) (hd : P ∣ ξ-derivative P*α) :
    ∃ l : R3, ∀ x : R3,
      res3 (P^2) (ξ*x) = res3 P (l*x+α*derivative x) := by
  obtain ⟨C,hC⟩ := hd
  refine ⟨C+derivative α, fun x => ?_⟩
  have he : P*((C+derivative α)*x + α*derivative x) = ξ*x + W P (α*x) := by
    rw [W, hasseDeriv_one, derivative_mul, sub_eq_iff_eq_add.mp hC]
    ring
  rw [← res3_scale hP hP, ← sq, he, res3_add, res3_W_zero hP, add_zero]

/-- Both columns can use the same inverse of T² modulo P². -/
theorem jetLocal_choice (hP : P.Monic) (hd : IsCoprime P (derivative P))
    (hJ : P^2 ∣ T^2*J-1) (ξ : R3) :
    ∃ l α : R3, P ∣ ξ-T^2*derivative P*α ∧
      ∀ x : R3, res3 (P^2) (J*ξ*x) = res3 P (l*x+α*derivative x) := by
  obtain ⟨u,v,hu⟩ := hd
  let α := v*(J*ξ)
  have ha : P ∣ J*ξ - derivative P*α := by
    refine ⟨u*(J*ξ), ?_⟩
    have ht := congrArg (fun s : R3 => s*(J*ξ)) hu
    unfold α
    linear_combination -ht
  obtain ⟨l,hl⟩ := jetLocal_expand hP ha
  refine ⟨l,α,?_,hl⟩
  have hJ' : P ∣ T^2*J-1 := (dvd_pow_self P (by decide : 2 ≠ 0)).trans hJ
  convert dvd_sub (dvd_mul_of_dvd_right ha (T^2)) (dvd_mul_of_dvd_left hJ' ξ) using 1
  ring

theorem jetLocal_dvd (hξ : P ∣ ξ-T^2*derivative P*α)
    (hζ : P ∣ ζ-T^2*derivative P*β)
    {c d : R3} (hd : P ∣ d^3*α-c^3*β) :
    P ∣ d^3*ξ-c^3*ζ := by
  have ht := dvd_add (dvd_sub (dvd_mul_of_dvd_right hξ (d^3))
    (dvd_mul_of_dvd_right hζ (c^3))) (dvd_mul_of_dvd_right hd (T^2*derivative P))
  convert ht using 1
  ring

end Chowla02

/- JetResidueChar -/
namespace Chowla02
open Polynomial

variable {P : R3}

/-- Evaluate the top coefficient of the canonical remainder in the quotient. -/
noncomputable def jetResidueChar (hP : P.Monic) : AddChar (AdjoinRoot P) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom
    (((lcoeff (ZMod 3) (P.natDegree-1)).comp (AdjoinRoot.modByMonicHom hP)).toAddMonoidHom)

theorem jetResidueChar_mk (hP : P.Monic) (x : R3) :
    jetResidueChar hP (AdjoinRoot.mk P x) = ZMod.stdAddChar (res3 P x) := by
  change ZMod.stdAddChar ((AdjoinRoot.modByMonicHom hP (AdjoinRoot.mk P x)).coeff
    (P.natDegree-1)) = _
  rw [AdjoinRoot.modByMonicHom_mk]
  rfl

theorem jetResidueChar_ne_one (hP : P.Monic) (hd : 0 < P.natDegree) :
    jetResidueChar hP ≠ 1 := by
  have hlt : ((X : R3)^(P.natDegree-1)).degree < P.degree := by
    rw [degree_X_pow, degree_eq_natDegree hP.ne_zero, Nat.cast_lt]
    omega
  intro he
  have h := DFunLike.congr_fun he (AdjoinRoot.mk P (X^(P.natDegree-1)))
  rw [jetResidueChar_mk, res3, (modByMonic_eq_self_iff hP).mpr hlt, coeff_X_pow_self,
    one_apply, ← AddChar.map_zero_eq_one (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)] at h
  exact one_ne_zero (ZMod.injective_stdAddChar h)

theorem jetResidueChar_exists (hP : P.Monic) (hi : Irreducible P) :
    ∃ ψ : AddChar (AdjoinRoot P) ℂ, ψ ≠ 1 ∧
      ∀ x : R3, ψ (AdjoinRoot.mk P x) = ZMod.stdAddChar (res3 P x) :=
  ⟨jetResidueChar hP, jetResidueChar_ne_one hP hi.natDegree_pos, jetResidueChar_mk hP⟩

end Chowla02

/- JetSupportDivisor -/
namespace Chowla02
open Polynomial
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- A nonvanishing local transform forces the raw polynomial congruence,
also after a common affine change of the two columns. -/
theorem jetSupportDivisor {P T ξ ζ α β : R3}
    (ψ : AddChar K ℂ) (hp : ψ ≠ 1)
    (φ : R3 →+* K) (hφ : ∀ x : R3, φ x = 0 ↔ P ∣ x)
    (R c d : R3) (hR : φ R ≠ 0) (z l k : K)
    (hξ : P ∣ ξ-T^2*derivative P*α) (hζ : P ∣ ζ-T^2*derivative P*β)
    (h : slopeMode ψ z ((φ c)^3) ((φ d)^3) (l*φ R + φ α*φ (derivative R))
      (k*φ R + φ β*φ (derivative R)) (φ α*φ R) (φ β*φ R) ≠ 0) :
    P ∣ d^3*ξ-c^3*ζ := by
  apply jetLocal_dvd hξ hζ
  rw [← hφ, map_sub, map_mul, map_mul, map_pow, map_pow]
  exact slopeMode_support_affine ψ hp φ R hR _ _ _ _ _ _ _ h

/-- The value-derivative phase and the residual phase at T are obtained
from the very same modulus-square frequency. -/
theorem jetChar_split {P T : R3} (hP : P.Monic) (hT : T.Monic)
    (hc : IsCoprime P T) (hd : IsCoprime P (derivative P)) (ξ : R3) :
    ∃ l α s : R3, P ∣ ξ-T^2*derivative P*α ∧
      ∀ x : R3, ZMod.stdAddChar (res3 ((P*T)^2) (ξ*x)) =
        jetResidueChar hP (AdjoinRoot.mk P l * AdjoinRoot.mk P x +
          AdjoinRoot.mk P α * AdjoinRoot.mk P (derivative x)) *
        ZMod.stdAddChar (res3 (T^2) (s*x)) := by
  obtain ⟨J,K',hJ,_,hs⟩ := jetSplit_sq hP hT hc
  obtain ⟨l,α,hα,hl⟩ := jetLocal_choice hP hd hJ ξ
  refine ⟨l,α,K'*ξ,hα,fun x => ?_⟩
  rw [hs, hl, AddChar.map_add_eq_mul, ← map_mul (AdjoinRoot.mk P),
    ← map_mul (AdjoinRoot.mk P), ← map_add (AdjoinRoot.mk P), jetResidueChar_mk]

end Chowla02
