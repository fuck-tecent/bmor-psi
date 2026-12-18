import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part005
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part001
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part004
import Mathlib.NumberTheory.NumberField.Norm
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part002
import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Geometry
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part003

-- Dispersion
section
open scoped Classical ComplexConjugate
open Finset
namespace Seven
noncomputable section

variable {Γ P ι : Type*} [AddCommGroup Γ] [Fintype Γ]

def dualSum (g : AddChar Γ ℂ → ℝ) (x : Γ) : ℂ := ∑ β, (g β : ℂ) * β x

theorem dual_parseval (g : AddChar Γ ℂ → ℝ) :
    ∑ x, ‖dualSum g x‖^2 = (Fintype.card Γ : ℝ) * ∑ β, g β ^ 2 := by
  have h := fiber_fourier_parseval (fun β => (g β : ℂ))
  rw [Fintype.expect_eq_sum_div_card, AddChar.card_eq, AddChar.card_eq,
    div_eq_iff (by positivity),mul_comm] at h
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at h
  apply Eq.trans _ h
  exact Fintype.sum_equiv AddChar.doubleDualEquiv.toEquiv _ _ fun _ => rfl

lemma dual_shift (g : AddChar Γ ℂ → ℝ) (δ : AddChar Γ ℂ) (x : Γ) :
    dualSum (fun β => g (β + δ)) x = δ (-x) * dualSum g x := by
  rw [dualSum,dualSum,mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight δ) _ _ fun β => ?_
  rw [Equiv.coe_addRight, AddChar.add_apply]
  rw [← mul_assoc, mul_comm (δ _),mul_assoc,mul_left_comm (δ _),← AddChar.map_add_eq_mul,
    neg_add_cancel,AddChar.map_zero_eq_one,mul_one]

lemma dual_diff (g : AddChar Γ ℂ → ℝ) (δ : AddChar Γ ℂ) (x : Γ) :
    dualSum (fun β => g (β + δ) - g β) x = (δ (-x) - 1) * dualSum g x := by
  rw [sub_mul,one_mul,← dual_shift]
  simp [dualSum,sub_mul,sum_sub_distrib]

variable (F : P → Type*) [∀ p, AddCommGroup (F p)] (π : ∀ p, Γ →+ F p)
    [∀ p, Fintype (F p)]

lemma dual_average (p : P) (g : AddChar Γ ℂ → ℝ) (x : Γ) :
    dualSum (shiftSum F π p g) x = if π p x = 0 then dualSum g x else 0 := by
  calc
    _ = (Fintype.card (F p) : ℂ)⁻¹ * ∑ v : AddChar (F p) ℂ,
        dualSum (fun β => g (β + v.compAddMonoidHom (π p))) x := by
      simp only [dualSum,shiftSum,Complex.ofReal_mul,Complex.ofReal_sum,Complex.ofReal_inv,
        Complex.ofReal_natCast,mul_assoc,sum_mul,← mul_sum]
      rw [sum_comm]
    _ = _ := by
      simp_rw [dual_shift,← sum_mul]
      change (Fintype.card (F p) : ℂ)⁻¹ *
        ((∑ v : AddChar (F p) ℂ, v (π p (-x))) * _) = _
      rw [AddChar.sum_apply_eq_ite,map_neg,neg_eq_zero]
      split
      · exact inv_mul_cancel_left₀ (by exact_mod_cast Fintype.card_ne_zero (α := F p)) _
      simp


variable [Fintype ι] [Fintype P]

def dispersionWeight (a : P → ℝ) (x : Γ) := ∑ p, if π p x = 0 then a p else 0
def diffEnergy (δ : ι → AddChar Γ ℂ) (g : AddChar Γ ℂ → ℝ) :=
  ∑ i, ∑ β, (g (β + δ i) - g β)^2
def diffSize (δ : ι → AddChar Γ ℂ) (x : Γ) := ∑ i, ‖δ i (-x) - 1‖^2

lemma averaged_parseval (a : P → ℝ) (g : AddChar Γ ℂ → ℝ) :
    (Fintype.card Γ : ℝ) * (∑ p, a p * ∑ β, shiftSum F π p g β ^ 2) =
      ∑ x : Γ, dispersionWeight F π a x * ‖dualSum g x‖^2 := by
  rw [mul_sum]
  simp_rw [mul_left_comm (Fintype.card Γ:ℝ) (a _),← dual_parseval]
  simp only [dual_average, mul_sum,dispersionWeight,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun p _ => ?_
  split <;> simp

lemma diff_parseval (δ : ι → AddChar Γ ℂ) (g : AddChar Γ ℂ → ℝ) :
    (Fintype.card Γ : ℝ) * diffEnergy δ g =
      ∑ x : Γ, diffSize δ x * ‖dualSum g x‖^2 := by
  rw [diffEnergy,mul_sum]
  simp_rw [← dual_parseval (fun β => g (β + δ _) - g β),dual_diff,norm_mul,mul_pow]
  simp only [diffSize,sum_mul]
  rw [sum_comm]

lemma zero_cost (g : AddChar Γ ℂ → ℝ) (S : Finset (AddChar Γ ℂ))
    (hs : ∀ β ∉ S, g β = 0) :
    ‖dualSum g 0‖^2 ≤ S.card * ∑ β, g β^2 := by
  have he : (∑ β, g β) = ∑ β ∈ S, g β :=
    (sum_subset (subset_univ S) (fun i _ hi => hs _ hi)).symm
  have hx := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) g
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hx
  simp only [dualSum,AddChar.map_zero_eq_one,mul_one,← Complex.ofReal_sum,
    Complex.norm_real,Real.norm_eq_abs,sq_abs,he]
  exact hx.trans (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)) (by positivity))

set_option maxHeartbeats 500000 in
theorem dispersion (a : P → ℝ) (δ : ι → AddChar Γ ℂ)
    {A B C R : ℝ} (hc : 0 ≤ C) (h0 : dispersionWeight F π a 0 ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : ∀ x ≠ 0, dispersionWeight F π a x ≤ A + B * diffSize δ x)
    (g : AddChar Γ ℂ → ℝ) (S : Finset (AddChar Γ ℂ))
    (hs : ∀ β ∉ S, g β = 0) (hR : C * S.card ≤ R * Fintype.card Γ) :
    (∑ p, a p * ∑ β, shiftSum F π p g β ^ 2) ≤
      (A+R) * (∑ β, g β ^ 2) + B * diffEnergy δ g := by
  have hp (x : Γ) : dispersionWeight F π a x * ‖dualSum g x‖^2 ≤
      A * ‖dualSum g x‖^2 + B * (diffSize δ x * ‖dualSum g x‖^2) +
        (if x = 0 then C * ‖dualSum g 0‖^2 else 0) := by
    by_cases h : x = 0
    · subst x
      rw [ite_eq_left rfl]
      exact (mul_le_mul_of_nonneg_right h0 (sq_nonneg _)).trans
        (le_add_of_nonneg_left (by unfold diffSize; positivity))
    rw [ite_eq_right h,add_zero,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (hd _ h) (sq_nonneg _)
  have ht := sum_le_sum (s := univ) fun x _ => hp x
  rw [sum_add_distrib,sum_add_distrib, ← mul_sum,← mul_sum,dual_parseval,← diff_parseval,
    sum_ite_eq',ite_eq_left (mem_univ _)] at ht
  have hh := (mul_le_mul_of_nonneg_left (zero_cost g S hs) hc)
  rw [← mul_assoc] at hh
  have hk := hh.trans (mul_le_mul_of_nonneg_right hR (by positivity))
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < Fintype.card Γ)
  rw [averaged_parseval]
  exact ht.trans ((add_le_add le_rfl hk).trans_eq (by ring))


structure DispersionData (a : P → ℝ) (δ : ι → AddChar Γ ℂ)
    (h : AddChar Γ ℂ → ℝ) (A B C R t : ℝ) : Prop where
  nonneg : ∀ p, 0 ≤ a p
  low : 0 ≤ A
  high : 0 ≤ B
  zero : 0 ≤ C
  cap : ∑ p, a p ≤ C
  spread : ∀ x ≠ 0, dispersionWeight F π a x ≤ A + B * diffSize δ x
  rare : 0 ≤ R
  cover : ∃ S : Finset (AddChar Γ ℂ), (∀ β ∉ S, h β = 0) ∧ C * S.card ≤ R * Fintype.card Γ
  holes : 2*(A+R) + ∑ p, a p * (8 * (Fintype.card (F p):ℝ)⁻¹ ^ 2) ≤ t^3/4/2

variable {a : P → ℝ} {δ : ι → AddChar Γ ℂ} {A B C R t : ℝ} {h : AddChar Γ ℂ → ℝ}

theorem screened_budget (s : DispersionData F π a δ h A B C R t)
    (hh : ∀ ξ, |h ξ| ≤ 1) (y : SieveRow F) (g : AddChar Γ ℂ → ℝ) :
    (∑ p, a p * sourceBudget F π p g h y) ≤
      t^3/4/2 * (∑ β, g β^2) + 2*B * diffEnergy δ (screen F π h y g) := by
  obtain ⟨S,hs,hr⟩ := s.cover
  let e := Equiv.subRight (rowShift F π y)
  have hv (β) (hb : β ∉ S.map e.toEmbedding) : screen F π h y g β = 0 := by
    rw [screen, hs _ (fun hin => hb (mem_map.mpr ⟨_, hin, add_sub_cancel_right β _⟩)),zero_mul]
  have hz : dispersionWeight F π a 0 ≤ C := by
    simpa [dispersionWeight] using s.cap
  have hk := dispersion F π a δ s.zero hz s.low s.high s.spread _ _ hv (by rwa [card_map])
  have hm := hk.trans (add_le_add (mul_le_mul_of_nonneg_left (screen_bound F π hh y g)
    (add_nonneg s.low s.rare)) le_rfl)
  have ht := mul_le_mul_of_nonneg_right s.holes (show 0 ≤ ∑ β, g β ^ 2 by positivity)
  simp only [sourceBudget,mul_add, sum_add_distrib,
    mul_left_comm (a _) 2, ← mul_sum,← mul_assoc (a _) (8 * _), ← sum_mul]
  linarith only [hm,ht]

def screenEnergy (U : AddChar Γ ℂ → SieveRow F → ℝ) (r : P → ℝ) (I : Finset P)
    (δ : ι → AddChar Γ ℂ) (h : AddChar Γ ℂ → ℝ) :=
  ∑ y, ∑ z, rowWeight F r I y z *
    diffEnergy δ (screen F π h y (sectionGram F π U I y z))

theorem budget_from_dispersion (s : DispersionData F π a δ h A B C R t)
    (hh : ∀ ξ, |h ξ| ≤ 1) (U : AddChar Γ ℂ → SieveRow F → ℝ) (r : P → ℝ) (I : Finset P) :
    (∑ p, a p * budgetTotal F π U r I h p) ≤
      t^3/4/2 * sectionTotal F π U r I + 2*B * screenEnergy F π U r I δ h := by
  let g := sectionGram F π U I
  have hu (y z) := mul_le_mul_of_nonneg_left (screened_budget F π s hh y (g y z))
    (show 0 ≤ rowWeight F r I y z from sq_nonneg _)
  rw [sectionTotal,total_expand,screenEnergy]
  simp only [budgetTotal,mul_sum,sum_add_distrib.symm]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  have ht := hu y z
  rw [mul_sum,mul_add,mul_left_comm _ (t^3/4/2), mul_left_comm _ (2*B)] at ht
  simp only [mul_left_comm (a _) (rowWeight _ _ _ _ _),← mul_sum] 
  rw [← mul_sum] at ht
  exact ht

end
end Seven
end

-- RowVariation
section
open scoped Classical
open Finset
namespace Seven
noncomputable section

variable {P Γ Y : Type*} [Fintype Y]

lemma cross_variation (g u a : Y → ℝ) {M : ℝ} (hm : 0 ≤ M) (ha : ∀ y, |a y| ≤ M)
    (hu : ∑ y, u y ^ 2 ≤ 4) :
    ∑ y, g y * (a y * u y) ≤ 2*M*Real.sqrt (∑ y, g y ^ 2) := by
  have hs : (∑ y, (a y * u y)^2) ≤ M^2 * 4 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hu (sq_nonneg M))
    rw [mul_sum]
    refine sum_le_sum fun y _ => ?_
    rw [mul_pow,← sq_abs (a y)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (ha y) _) (sq_nonneg _)
  apply le_of_sq_le_sq _ (by positivity)
  apply (sum_mul_sq_le_sq_mul_sq _ g (fun y => a y * u y)).trans
  apply (mul_le_mul_of_nonneg_left hs (sum_nonneg fun _ _ => sq_nonneg _)).trans_eq
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  ring

variable (F : P → Type*) [∀ p, AddCommGroup (F p)] [Fintype P] [∀ p, Fintype (F p)]

lemma row_mean_shrink (p : P) (u : SieveRow F → ℝ) :
    (∑ y, rowAverage F p u y ^ 2) ≤ ∑ y, u y ^ 2 := by
  have hh : (∑ y, 2 * (u y * rowAverage F p u y)) ≤
      ∑ y, (u y ^ 2 + rowAverage F p u y ^ 2) :=
    sum_le_sum fun y _ => by nlinarith only [sq_nonneg (u y - rowAverage F p u y)]
  rw [← mul_sum,row_avg_inner,sum_add_distrib] at hh
  linarith

lemma op_cross (d d' : SieveRow F → ℝ) (c : ℝ) (b b' : P → SieveRow F → ℝ)
    (g u : SieveRow F → ℝ) :
    (∑ y, g y * (rowOp F d c b u y - rowOp F d' c b' u y)) =
      (∑ y, g y * ((d y - d' y) * u y)) +
        c * ∑ p, ∑ y, g y * ((b p y ^ 2 - b' p y ^ 2) * rowAverage F p u y) := by
  rw [sum_comm (s := (univ : Finset P)),mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  simp only [rowOp,sub_mul,← mul_sum,sum_sub_distrib]
  ring

set_option maxHeartbeats 500000 in
theorem inverse_stable {d d' : SieveRow F → ℝ} {c : ℝ} {b b' : P → SieveRow F → ℝ}
    {u v : SieveRow F → ℝ} {D M : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (hd' : ∀ y, |d y - d' y| ≤ D) (hm' : ∀ p y, |b p y ^ 2 - b' p y ^ 2| ≤ M)
    (hu : ∑ y, u y ^ 2 ≤ 4)
    (hl : (∑ y, (u y - v y)^2) / 2 ≤ rowQuad F d c b (u - v))
    (he : ∀ y, u y - v y ≠ 0 → rowOp F d c b v y = rowOp F d' c b' u y) :
    (∑ y, (u y - v y)^2) ≤ 16 * (D + c * Fintype.card P * M)^2 := by
  let g := u - v
  have eq : rowQuad F d c b g =
      (∑ y, g y * (rowOp F d c b u y - rowOp F d' c b' u y)) := by
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : u y - v y = 0
    · simp [g,hy]
    rw [← he _ hy]
    have e := congrFun (map_sub (solveRows F (fun _ => True) d c b) u v) y
    simp only [Pi.sub_apply,solveRows_apply,ite_true] at e
    exact congrArg (g y * ·) e
  rw [eq,op_cross] at hl
  let X := ∑ y, g y ^ 2
  have h1 := cross_variation g u (fun y => d y - d' y) hd hd' hu
  have h2 := sum_le_sum (s := univ) fun p _ => cross_variation g (rowAverage F p u)
    (fun y => b p y ^ 2 - b' p y ^ 2) hm (hm' p) ((row_mean_shrink F p u).trans hu)
  rw [sum_const,card_univ,nsmul_eq_mul] at h2
  have hh : X / 2 ≤ 2*(D+c*Fintype.card P*M)*Real.sqrt X :=
    (hl.trans (add_le_add h1 (mul_le_mul_of_nonneg_left h2 hc))).trans_eq (by dsimp [X]; ring)
  have hx : 0 ≤ X := by unfold X; positivity
  have h3 := Real.sq_sqrt hx
  have h4 := sq_nonneg (Real.sqrt X - 4*(D+c*Fintype.card P*M))
  change X ≤ _
  nlinarith only [h3,h4,hh,sq_nonneg (Real.sqrt X - 2*(D+c*Fintype.card P*M))]


variable [AddCommGroup Γ] (π : ∀ p, Γ →+ F p)
    {𝒟 : Finset (Finset P)} {d h : AddChar Γ ℂ → ℝ} {φ : P → AddChar Γ ℂ → ℝ}
    {r : P → ℝ} {H : ℕ} {c ε t D : ℝ} {U : AddChar Γ ℂ → SieveRow F → ℝ}

theorem vacuum_diff (s : RowSetup F π 𝒟 d c φ h r H ε t D)
    (u : VacuumSolution F π (· ∈ 𝒟) d c φ U)
    (δ β : AddChar Γ ℂ) {L M : ℝ} (hd : 0 ≤ L) (hm : 0 ≤ M)
    (hd' : ∀ ξ, |d ξ - d (ξ + δ)| ≤ L)
    (hm' : ∀ p ξ, |φ p ξ ^ 2 - φ p (ξ + δ) ^ 2| ≤ M) :
    (∑ y, (U (β+δ) y - U β y)^2) ≤ 16 * (L + c * Fintype.card P * M)^2 := by
  have hu := vacuum_energy F π u s.size (β+δ) (s.lower _)
  have hp (y) (hy : U (β+δ) y - U β y ≠ 0) : rowActive F y ∈ 𝒟 := by
    by_cases hv : U β y = 0
    · rw [hv, sub_zero] at hy
      exact u.support _ _ hy
    exact u.support _ _ hv
  refine inverse_stable F (d := profile F π d β) (d' := profile F π d (β+δ))
    (b := rowMask F π β φ) (b' := rowMask F π (β+δ) φ)
    s.penalty hd hm ?_ ?_ hu (s.lower β _ (fun y hy => s.size _ (hp y hy))) ?_
  · intro y
    rw [profile,profile,add_right_comm β δ]
    exact hd' _
  · intro p y
    rw [rowMask,rowMask,add_right_comm β δ]
    exact hm' _ _
  intro y hy
  exact (u.equation β y (hp _ hy)).trans (u.equation (β+δ) y (hp _ hy)).symm

omit [∀ p, Fintype (F p)] in
lemma matrix_sub (U : AddChar Γ ℂ → SieveRow F → ℝ) (I : Finset P)
    (β δ : AddChar Γ ℂ) (y x : SieveRow F) :
    sectionMatrix F π U I (β + δ) y x - sectionMatrix F π U I β y x =
      sectionMatrix F π (fun ξ v => U (ξ+δ) v - U ξ v) I β y x := by
  simp only [sectionMatrix,slice,shiftedColumn,add_right_comm β δ]
  split <;> simp

theorem section_norm {L : ℝ} (hu : ∀ β, ∑ y, U β y ^ 2 ≤ L)
    (I : Finset P) (β : AddChar Γ ℂ) :
    (∑ y, ∑ x, sectionMatrix F π U I β y x ^ 2) ≤ Fintype.card (SieveRow F) * L := by
  have ht (x : SieveRow F) : (∑ y, sectionMatrix F π U I β y x ^ 2) ≤ L := by
    let ξ := β + rowShift F π (anchor F I x)
    have he : (∑ y, shiftedColumn F π U I β x y ^ 2) = ∑ y, U ξ y ^ 2 :=
      Equiv.sum_comp (Equiv.subRight (anchor F I x)) (fun y => U ξ y ^ 2)
    apply le_trans _ (he.trans_le (hu _))
    refine sum_le_sum fun y _ => ?_
    rw [sectionMatrix,slice]
    split
    · exact le_rfl
    rw [zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  rw [sum_comm]
  exact (sum_le_sum fun x _ => ht x).trans_eq (by rw [sum_const,card_univ,nsmul_eq_mul])

variable {X : Type*} [Fintype X]

lemma rowGram_bound (G H : Y → X → ℝ) :
    (∑ y, ∑ z, rowGram G H y z ^ 2) ≤ (∑ y, ∑ x, G y x ^ 2) * (∑ z, ∑ x, H z x ^ 2) := by
  rw [sum_mul]
  refine sum_le_sum fun y _ => ?_
  rw [mul_sum]
  exact sum_le_sum fun z _ => sum_mul_sq_le_sq_mul_sq _ _ _

omit [Fintype Y] in
lemma rowGram_sub (G H : Y → X → ℝ) (y z : Y) :
    rowGram G G y z - rowGram H H y z =
      rowGram (G-H) G y z + rowGram H (G-H) y z := by
  simp only [rowGram,Pi.sub_apply,sub_mul,mul_sub,sum_sub_distrib]
  ring

lemma rowGram_sub_bound (G H : Y → X → ℝ) {V L : ℝ}
    (hg : ∑ y, ∑ x, G y x ^ 2 ≤ V) (hh : ∑ y, ∑ x, H y x ^ 2 ≤ V)
    (hd : ∑ y, ∑ x, (G-H) y x ^ 2 ≤ L) :
    (∑ y, ∑ z, (rowGram G G y z - rowGram H H y z)^2) ≤ 4 * V * L := by
  have hv := (show 0 ≤ ∑ y, ∑ x, G y x ^ 2 by positivity).trans hg
  have hl := (show 0 ≤ ∑ y, ∑ x, (G-H) y x ^ 2 by positivity).trans hd
  have h1 := (rowGram_bound (G-H) G).trans (mul_le_mul hd hg (by positivity) hl)
  have h2 := (rowGram_bound H (G-H)).trans (mul_le_mul hh hd (by positivity) hv)
  have hp (y z) : (rowGram G G y z - rowGram H H y z)^2 ≤
      2 * (rowGram (G-H) G y z ^ 2 + rowGram H (G-H) y z ^ 2) := by
    rw [rowGram_sub]
    nlinarith only [sq_nonneg (rowGram (G-H) G y z - rowGram H (G-H) y z)]
  apply (sum_le_sum fun y _ => sum_le_sum fun z _ => hp y z).trans
  simp only [← mul_sum,sum_add_distrib]
  linarith only [h1,h2]


omit [Fintype P] [∀ p, Fintype (F p)] in
lemma rowWeight_le (hr : ∀ p, 0 ≤ r p) (hr' : ∀ p, r p ≤ 1) (I : Finset P)
    (y z : SieveRow F) : rowWeight F r I y z ≤ 1 := by
  unfold rowWeight rowRoot
  simp_rw [← prod_pow]
  apply prod_le_one₀ (fun p _ => sq_nonneg _)
  intro p _
  unfold bias
  split
  · simp
  exact pow_le_one₀ (hr _) (hr' _)

lemma scalar_screen {x y u v K : ℝ} (hu : |u| ≤ 1) (hv : |v-u| ≤ K) :
    (u*x-v*y)^2 ≤ 2 * (x-y)^2 + 2*K^2*y^2 := by
  have h1 : (u * (x-y))^2 ≤ (x-y)^2 := by
    rw [mul_pow,← sq_abs u]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) hu)
  have h2 : ((v-u)*y)^2 ≤ K^2*y^2 := by
    rw [mul_pow,← sq_abs (v-u)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hv 2) (sq_nonneg _)
  nlinarith only [h1,h2,sq_nonneg (u*(x-y)+(v-u)*y)]

lemma screen_shift_bound (hh : ∀ ξ, |h ξ| ≤ 1)
    (hu : ∀ β, ∑ y, U β y ^ 2 ≤ 4)
    (δ : AddChar Γ ℂ) {L K : ℝ}
    (hm : ∀ ξ, |h ξ - h (ξ + δ)| ≤ K)
    (hδ : ∀ β, (∑ y, (U (β+δ) y - U β y)^2) ≤ L)
    (I : Finset P) (β : AddChar Γ ℂ) :
    (∑ y, ∑ z, (screen F π h y (sectionGram F π U I y z) (β+δ) -
      screen F π h y (sectionGram F π U I y z) β)^2) ≤
      (Fintype.card (SieveRow F):ℝ)^2 * (32*L + 32*K^2) := by
  let G := sectionMatrix F π U I (β + δ)
  let H := sectionMatrix F π U I β
  let n : ℝ := Fintype.card (SieveRow F)
  have hg : (∑ y, ∑ x, G y x ^ 2) ≤ n*4 := section_norm F π hu I _
  have hj : (∑ y, ∑ x, H y x ^ 2) ≤ n*4 := section_norm F π hu I _
  have he : (∑ y, ∑ x, (G-H) y x ^ 2) ≤ n * L := by
    simp only [Pi.sub_apply,G,H,matrix_sub]
    exact section_norm F π (U := fun ξ y => U (ξ+δ) y - U ξ y) hδ I β
  have hd := rowGram_sub_bound _ _ hg hj he
  have hv := (rowGram_bound H H).trans (mul_le_mul hj hj (by positivity)
    (by unfold n; positivity))
  have hb (y z : SieveRow F) :
      (screen F π h y (sectionGram F π U I y z) (β+δ) -
       screen F π h y (sectionGram F π U I y z) β)^2 ≤
        2 * (rowGram G G y z - rowGram H H y z)^2 + 2*K^2 * rowGram H H y z ^ 2 := by
    unfold screen
    refine scalar_screen (hh _) ?_
    rw [add_right_comm β δ]
    exact hm _
  apply (sum_le_sum fun y _ => sum_le_sum fun z _ => hb y z).trans
  simp only [sum_add_distrib, ← mul_sum]
  exact (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*K^2))).trans_eq (by unfold n; ring)


variable {ι : Type*} [Fintype ι] [Fintype Γ]

def gramScale : ℝ := (Fintype.card (SieveRow F):ℝ)^2 * Fintype.card Γ

def variationCost (P ι : Type*) [Fintype P] [Fintype ι] (c L M K : ℝ) :=
  (Fintype.card ι:ℝ) * (32 * (16 * (L + c * Fintype.card P * M)^2) + 32*K^2)

structure ShiftControl (d h : AddChar Γ ℂ → ℝ) (φ : P → AddChar Γ ℂ → ℝ)
    (δ : ι → AddChar Γ ℂ) (L M K : ℝ) : Prop where
  diag : 0 ≤ L
  cut : 0 ≤ M
  diag_step : ∀ i ξ, |d ξ - d (ξ + δ i)| ≤ L
  cut_step : ∀ i p ξ, |φ p ξ ^ 2 - φ p (ξ + δ i) ^ 2| ≤ M
  screen_step : ∀ i ξ, |h ξ - h (ξ + δ i)| ≤ K

lemma commute_four {Y Z V W : Type*} [Fintype Y] [Fintype Z] [Fintype V] [Fintype W]
    (a : Y → Z → V → W → ℝ) :
    (∑ y, ∑ z, ∑ v, ∑ w, a y z v w) = ∑ v, ∑ w, ∑ y, ∑ z, a y z v w := by
  simp only [← Fintype.sum_prod_type']
  let e : Y × Z × V × W ≃ V × W × Y × Z := {
    toFun := fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1)
    invFun := fun x => (x.2.2.1, x.2.2.2, x.1, x.2.1)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

set_option maxHeartbeats 550000 in
lemma screen_energy_bound (s : RowSetup F π 𝒟 d c φ h r H ε t D)
    (u : VacuumSolution F π (· ∈ 𝒟) d c φ U)
    {δ : ι → AddChar Γ ℂ} {L M K : ℝ} (hc : ShiftControl d h φ δ L M K) (I : Finset P) :
    screenEnergy F π U r I δ h ≤ gramScale (Γ := Γ) F * variationCost P ι c L M K := by
  let f (y z) := screen F π h y (sectionGram F π U I y z)
  have he : screenEnergy F π U r I δ h ≤ ∑ y, ∑ z, diffEnergy δ (f y z) :=
    sum_le_sum fun y _ => sum_le_sum fun z _ =>
      mul_le_of_le_one_left (by unfold diffEnergy; positivity) (rowWeight_le F s.nonneg s.unit _ _ _)
  apply he.trans
  unfold diffEnergy
  rw [commute_four]
  have hh (i : ι) (β) := screen_shift_bound F π s.mask
    (fun ξ => vacuum_energy F π u s.size ξ (s.lower ξ)) (δ i) (hc.screen_step i)
    (fun ξ => vacuum_diff F π s u (δ i) ξ hc.diag hc.cut (hc.diag_step i) (hc.cut_step i)) I β
  apply (sum_le_sum fun i _ => sum_le_sum fun β _ => hh i β).trans_eq
  simp only [sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,gramScale,variationCost]
  ring

theorem total_bound (s : RowSetup F π 𝒟 d c φ h r H ε t D)
    (u : VacuumSolution F π (· ∈ 𝒟) d c φ U) (I : Finset P) :
    sectionTotal F π U r I ≤ 16 * gramScale (Γ := Γ) F := by
  have ht (β) : gramEnergy (rowWeight F r I) (sectionMatrix F π U I β) ≤
      (Fintype.card (SieveRow F):ℝ)^2 * 16 := by
    let G := sectionMatrix F π U I β
    have he := section_norm F π (fun ξ => vacuum_energy F π u s.size ξ (s.lower ξ)) I β
    have h := (rowGram_bound G G).trans (mul_le_mul he he (by positivity) (by positivity))
    apply le_trans _ (h.trans_eq (by ring))
    exact sum_le_sum fun y _ => sum_le_sum fun z _ =>
      mul_le_of_le_one_left (sq_nonneg _) (rowWeight_le F s.nonneg s.unit _ _ _)
  apply (sum_le_sum fun β _ => ht β).trans_eq
  rw [sum_const,card_univ,AddChar.card_eq,nsmul_eq_mul,gramScale]
  ring


set_option maxHeartbeats 500000 in
theorem section_resolvent_bound (s : RowSetup F π 𝒟 d c φ h r H ε t D)
    (u : VacuumSolution F π (· ∈ 𝒟) d c φ U)
    {δ : ι → AddChar Γ ℂ} {L M K A B C R : ℝ} (hc : ShiftControl d h φ δ L M K)
    {w : P → ℝ} (hw : ∀ p, 0 ≤ w p)
    (hs : DispersionData F π (sourcePrice F r w c) δ h A B C R t)
    {V : ℝ} (hv : 2*B * variationCost P ι c L M K ≤ t^3/4/2 * V)
    (ht : (∑ I ∈ 𝒟, ∏ p ∈ I, w p) * V ≤ 1) :
    (∑ I ∈ 𝒟, (∏ p ∈ I, w p) * sectionTotal F π U r I) ≤
      33 * gramScale (Γ := Γ) F := by
  let N := gramScale (Γ := Γ) F
  have hn : 0 ≤ N := by unfold N gramScale; positivity
  apply le_trans (section_sum F π s u hw (V*N) ?_)
  · rw [← mul_assoc _ V]
    have ht' := mul_le_mul_of_nonneg_right ht hn
    have he : sectionTotal F π U r ∅ ≤ 16 * N := total_bound F π s u _
    change _ ≤ 33 * N
    linarith only [ht',he]
  intro I _
  apply (budget_from_dispersion F π hs s.mask U r I).trans
  apply add_le_add le_rfl
  have h1 := mul_le_mul_of_nonneg_left (screen_energy_bound F π s u hc I)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hs.high)
  apply h1.trans
  rw [mul_comm (gramScale _),← mul_assoc,← mul_assoc _ V]
  exact mul_le_mul_of_nonneg_right hv hn

end
end Seven
end

-- Boundary
section
open scoped Classical
open Finset
namespace Seven
noncomputable section

variable {P Γ : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    (π : ∀ p, Γ →+ F p) [Fintype P] [∀ p, Fintype (F p)]

def rowBox (I : Finset P) : Finset (SieveRow F) :=
  Fintype.piFinset (fun p => if p ∈ I then univ else {0})

def rowVolume (I : Finset P) : ℝ := ∏ p ∈ I, (Fintype.card (F p):ℝ)

lemma rowBox_card (I : Finset P) : ((rowBox F I).card:ℝ) = rowVolume F I := by
  have he (p : P) : (if p ∈ I then (univ : Finset (AddChar (F p) ℂ)) else {0}).card =
      if p ∈ I then Fintype.card (F p) else 1 := by
    split <;> simp [AddChar.card_eq]
  rw [rowBox,Fintype.card_piFinset]
  simp_rw [he]
  rw [prod_ite_mem_eq I (fun p => Fintype.card (F p)),Nat.cast_prod,rowVolume]

lemma mem_rowBox (I : Finset P) (y : SieveRow F) :
    y ∈ rowBox F I ↔ rowActive F y ⊆ I := by
  rw [rowBox,Fintype.mem_piFinset]
  constructor
  · intro h p hp
    by_contra hn
    exact (mem_active F y p).mp hp (by simpa [hn] using h p)
  intro h p
  by_cases hp : p ∈ I
  · simp [hp]
  simpa [hp] using (by_contra fun he => hp (h ((mem_active F y p).mpr he)) : y p = 0)

lemma exact_active (I : Finset P) (y x : SieveRow F) :
    rowActive F (y - anchor F I x) = I ↔ y ∈ rowBox F I ∧ apart F I y x := by
  rw [mem_rowBox]
  constructor
  · intro he
    have ha : apart F I y x := by
      intro p hp hh
      have ht := (mem_active F (y-anchor F I x) p).mp (he.symm ▸ hp)
      rw [Pi.sub_apply,anchor_mem F hp,hh,sub_self] at ht
      exact ht rfl
    rw [anchor_active F ha] at he
    exact ⟨union_eq_left.mp he,ha⟩
  rintro ⟨hy,ha⟩
  rw [anchor_active F ha,union_eq_left.mpr hy]

lemma exact_column (U : AddChar Γ ℂ → SieveRow F → ℝ) (I : Finset P)
    (β : AddChar Γ ℂ) (x : SieveRow F) :
    (∑ y ∈ rowBox F I, sectionMatrix F π U I β y x ^ 2) =
      ∑ y, if rowActive F y = I then U (β + rowShift F π (anchor F I x)) y ^ 2 else 0 := by
  conv_lhs =>
    rw [show rowBox F I = univ.filter (fun y => y ∈ rowBox F I) by ext; simp, sum_filter]
  refine Fintype.sum_equiv (Equiv.subRight (anchor F I x)) _ _ fun y => ?_
  simp only [show (Equiv.subRight (anchor F I x)) y = y - anchor F I x from rfl,exact_active]
  by_cases hy : y ∈ rowBox F I <;> by_cases ha : apart F I y x <;>
    simp [hy,ha,sectionMatrix,slice,shiftedColumn]

variable [Fintype Γ]

def layerMass (U : AddChar Γ ℂ → SieveRow F → ℝ) (I : Finset P) : ℝ :=
  ∑ β, ∑ y, if rowActive F y = I then U β y ^ 2 else 0

theorem trace_layer (U : AddChar Γ ℂ → SieveRow F → ℝ) (I : Finset P) :
    (∑ β, ∑ y ∈ rowBox F I, sectionGram F π U I y y β) =
      Fintype.card (SieveRow F) * layerMass F U I := by
  have he (β) (y : SieveRow F) : sectionGram F π U I y y β =
      ∑ x, sectionMatrix F π U I β y x ^ 2 := by simp [sectionGram,rowGram,sq]
  have ht (β) : (∑ y ∈ rowBox F I, sectionGram F π U I y y β) =
      ∑ x, ∑ y, if rowActive F y = I then U (β + rowShift F π (anchor F I x)) y ^ 2 else 0 := by
    simp_rw [he]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => exact_column F π U I β x
  simp_rw [ht]
  rw [sum_comm]
  have hh (x : SieveRow F) :
      (∑ β, ∑ y, if rowActive F y = I then U (β + rowShift F π (anchor F I x)) y ^ 2 else 0) =
        layerMass F U I :=
    Equiv.sum_comp (Equiv.addRight (rowShift F π (anchor F I x)))
      (fun β => ∑ y, if rowActive F y = I then U β y ^ 2 else 0)
  simp only [hh,sum_const,card_univ,nsmul_eq_mul]


lemma section_nonneg (U : AddChar Γ ℂ → SieveRow F → ℝ) (r : P → ℝ) (I : Finset P) :
    0 ≤ sectionTotal F π U r I := by
  unfold sectionTotal gramTotal gramEnergy gramMixed rowWeight
  positivity

omit [Fintype Γ] in
lemma rowTrace_le (U : AddChar Γ ℂ → SieveRow F → ℝ) (r : P → ℝ) (I : Finset P)
    (β : AddChar Γ ℂ) :
    (∑ y ∈ rowBox F I, sectionGram F π U I y y β)^2 ≤ rowVolume F I *
      gramEnergy (rowWeight F r I) (sectionMatrix F π U I β) := by
  have hx := sum_mul_sq_le_sq_mul_sq (rowBox F I) (fun _ => (1:ℝ))
    (fun y => sectionGram F π U I y y β)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,rowBox_card] at hx
  apply hx.trans
  apply mul_le_mul_of_nonneg_left _ (by unfold rowVolume; positivity)
  apply le_trans (sum_le_sum_of_subset_of_nonneg (subset_univ (rowBox F I))
    (fun _ _ _ => sq_nonneg _))
  let G := sectionMatrix F π U I β
  refine sum_le_sum fun y _ => ?_
  have he : rowWeight F r I y y = 1 := by simp [rowWeight,rowRoot,bias]
  apply le_trans _ (single_le_sum (f := fun z => rowWeight F r I y z * rowGram G G y z ^ 2)
    (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) (mem_univ y))
  rw [he,one_mul]
  exact le_rfl

lemma layer_bound (U : AddChar Γ ℂ → SieveRow F → ℝ) (r : P → ℝ) (I : Finset P) :
    ((Fintype.card (SieveRow F):ℝ) * layerMass F U I)^2 ≤
      sectionTotal F π U r I * ((Fintype.card Γ:ℝ) * rowVolume F I) := by
  rw [← trace_layer F π]
  have he := sum_mul_sq_le_sq_mul_sq univ (fun _ => (1:ℝ))
    (fun β => ∑ y ∈ rowBox F I, sectionGram F π U I y y β)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_univ,AddChar.card_eq] at he
  apply he.trans
  have hh := sum_le_sum (s := univ) fun β _ => rowTrace_le F π U r I β
  rw [← mul_sum] at hh
  apply (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (Fintype.card Γ))).trans_eq
  unfold sectionTotal gramTotal
  ring

theorem inner_boundary {U : AddChar Γ ℂ → SieveRow F → ℝ} {r w : P → ℝ}
    {𝒟 𝒦 : Finset (Finset P)} (hK : 𝒦 ⊆ 𝒟)
    (hw : ∀ p, 0 < w p)
    (hs : (∑ I ∈ 𝒟, (∏ p ∈ I, w p) * sectionTotal F π U r I) ≤
      33 * gramScale (Γ := Γ) F) :
    (∑ I ∈ 𝒦, layerMass F U I)^2 ≤ 33 * (Fintype.card Γ:ℝ)^2 *
      ∑ I ∈ 𝒦, rowVolume F I / (∏ p ∈ I, w p) := by
  let N : ℝ := Fintype.card (SieveRow F)
  let Q : ℝ := Fintype.card Γ
  let W (I : Finset P) := ∏ p ∈ I, w p
  have hn : 0 < N := by unfold N; positivity
  have hq : 0 < Q := by unfold Q; positivity
  have hp (I) : 0 < W I := prod_pos fun p _ => hw p
  have h1 (I) : 0 ≤ W I * sectionTotal F π U r I :=
    mul_nonneg (hp I).le (section_nonneg F π _ _ _)
  have h2 (I) : 0 ≤ Q * (rowVolume F I / W I) := by
    have := hp I
    unfold rowVolume
    positivity
  have h3 (I) : (N * layerMass F U I)^2 ≤
      (W I * sectionTotal F π U r I) * (Q * (rowVolume F I / W I)) := by
    apply (layer_bound F π U r I).trans_eq
    have := hp I
    unfold Q
    field_simp
  have h4 := sum_sq_le_sum_mul_sum_of_sq_le_mul 𝒦
    (fun I _ => h1 I) (fun I _ => h2 I) (fun I _ => h3 I)
  have h5 := (sum_le_sum_of_subset_of_nonneg hK (fun I _ _ => h1 I)).trans hs
  rw [← mul_sum,mul_pow] at h4
  apply le_of_mul_le_mul_left _ (pow_pos hn 2)
  apply h4.trans
  apply (mul_le_mul_of_nonneg_right h5 (sum_nonneg fun I _ => h2 I)).trans_eq
  rw [← mul_sum]
  unfold gramScale N Q W
  ring

end
end Seven
end

-- RowExit
section
open scoped Classical
open Finset
namespace Seven
noncomputable section

variable {P Γ : Type*} [AddCommGroup Γ] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    (π : ∀ p, Γ →+ F p) [Fintype P] [∀ p, Fintype (F p)]

structure Walls (𝒟 𝒦 𝒲 : Finset (Finset P)) : Prop where
  base : ∅ ∈ 𝒟
  inner : 𝒦 ⊆ 𝒟
  outer : 𝒟 ⊆ 𝒲
  step : ∀ J ∈ 𝒟, ∀ p : P, ∀ I ⊆ insert p J, I ∉ 𝒟 → J ∈ 𝒦 ∧ I ∈ 𝒲

def boundaryVec (𝒦 : Finset (Finset P)) (f : SieveRow F → ℝ) (y : SieveRow F) :=
  if rowActive F y ∈ 𝒦 then f y else 0

def exitVec (d : AddChar Γ ℂ → ℝ) (c : ℝ) (φ : P → AddChar Γ ℂ → ℝ)
    (U : AddChar Γ ℂ → SieveRow F → ℝ) (β : AddChar Γ ℂ) (y : SieveRow F) :=
  rowSystem F π d c φ β (U β) y - if y = 0 then 1 else 0

variable {𝒟 𝒦 𝒲 : Finset (Finset P)} {d : AddChar Γ ℂ → ℝ} {c : ℝ}
    {φ : P → AddChar Γ ℂ → ℝ} {U : AddChar Γ ℂ → SieveRow F → ℝ}

omit [∀ p, Fintype (F p)] in
lemma active_write (p : P) (y : SieveRow F) (v : AddChar (F p) ℂ) :
    rowActive F y ⊆ insert p (rowActive F (rowWrite F p y v)) := by
  intro q hq
  by_cases he : q = p
  · exact mem_insert.mpr (.inl he)
  refine mem_insert.mpr (.inr ?_)
  rw [mem_active,rowWrite,Function.update_of_ne he]
  exact (mem_active F _ _).mp hq

lemma exit_raw (w : Walls 𝒟 𝒦 𝒲) (u : VacuumSolution F π (· ∈ 𝒟) d c φ U)
    (β : AddChar Γ ℂ) (y : SieveRow F) (hy : rowActive F y ∉ 𝒟) :
    exitVec F π d c φ U β y =
      c * ∑ p, rowMask F π β φ p y ^ 2 * rowAverage F p (U β) y := by
  have he : y ≠ 0 := fun h => hy (by rw [h,row_zero_active]; exact w.base)
  have hz : U β y = 0 := by_contra fun hn => hy (u.support _ _ hn)
  rw [exitVec,ite_eq_right he,sub_zero,rowSystem,rowOp,hz,mul_zero,zero_add]

lemma exit_support (w : Walls 𝒟 𝒦 𝒲) (u : VacuumSolution F π (· ∈ 𝒟) d c φ U)
    (β : AddChar Γ ℂ) (y : SieveRow F) (hy : exitVec F π d c φ U β y ≠ 0) :
    rowActive F y ∈ 𝒲 := by
  by_contra hm
  have hd : rowActive F y ∉ 𝒟 := fun he => hm (w.outer he)
  have hz (p : P) (v : AddChar (F p) ℂ) : U β (rowWrite F p y v) = 0 := by
    by_contra hn
    exact hm (w.step _ (u.support _ _ hn) p _ (active_write F p y v) hd).2
  apply hy
  rw [exit_raw F π w u β y hd]
  simp [rowAverage,Coordinate.mean,hz]

lemma exit_boundary (w : Walls 𝒟 𝒦 𝒲) (u : VacuumSolution F π (· ∈ 𝒟) d c φ U)
    (β : AddChar Γ ℂ) (y : SieveRow F) (hy : rowActive F y ∉ 𝒟) :
    exitVec F π d c φ U β y =
      c * ∑ p, rowMask F π β φ p y ^ 2 * rowAverage F p (boundaryVec F 𝒦 (U β)) y := by
  rw [exit_raw F π w u β y hy]
  have he (p : P) (v : AddChar (F p) ℂ) :
      boundaryVec F 𝒦 (U β) (rowWrite F p y v) = U β (rowWrite F p y v) := by
    by_cases hz : U β (rowWrite F p y v) = 0
    · simp [boundaryVec,hz]
    exact ite_eq_left (w.step _ (u.support _ _ hz) p _ (active_write F p y v) hy).1
  simp only [rowAverage,Coordinate.mean,he]


theorem exit_bound (w : Walls 𝒟 𝒦 𝒲) (u : VacuumSolution F π (· ∈ 𝒟) d c φ U)
    (hφ : ∀ p ξ, |φ p ξ| ≤ 1) (β : AddChar Γ ℂ) :
    (∑ y, exitVec F π d c φ U β y ^ 2) ≤
      (c * (Fintype.card P:ℝ))^2 * ∑ y, boundaryVec F 𝒦 (U β) y ^ 2 := by
  let g := boundaryVec F 𝒦 (U β)
  let N : ℝ := Fintype.card P
  have hh (y : SieveRow F) :
      exitVec F π d c φ U β y ^ 2 ≤ c^2 * (N * ∑ p, rowAverage F p g y ^ 2) := by
    by_cases hy : rowActive F y ∈ 𝒟
    · rw [exitVec, u.equation _ _ hy,sub_self,zero_pow (by decide : 2 ≠ 0)]
      unfold N
      positivity
    rw [exit_boundary F π w u β y hy,mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have h1 : (∑ p, (rowMask F π β φ p y ^ 2)^2) ≤ N := by
      apply le_trans (b := ∑ _p : P, (1:ℝ))
      · refine sum_le_sum fun p _ => ?_
        rw [← sq_abs (rowMask F π β φ p y)]
        exact pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (abs_nonneg _) (hφ p _))
      simp [N]
    exact (sum_mul_sq_le_sq_mul_sq _ (fun p => rowMask F π β φ p y ^ 2)
      (fun p => rowAverage F p g y)).trans (mul_le_mul_of_nonneg_right h1 (by positivity))
  apply (sum_le_sum fun y _ => hh y).trans
  rw [← mul_sum,← mul_sum,sum_comm]
  have h2 := sum_le_sum (s := univ) fun p _ => row_mean_shrink F p g
  rw [sum_const,card_univ,nsmul_eq_mul] at h2
  have hn : 0 ≤ N := Nat.cast_nonneg _
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hn) (sq_nonneg c)).trans_eq
  unfold g N
  ring

variable [Fintype Γ]

lemma layer_sum (𝒦 : Finset (Finset P)) (U : AddChar Γ ℂ → SieveRow F → ℝ) :
    (∑ β, ∑ y, boundaryVec F 𝒦 (U β) y ^ 2) = ∑ I ∈ 𝒦, layerMass F U I := by
  unfold layerMass
  rw [sum_comm (s := 𝒦)]
  refine sum_congr rfl fun β _ => ?_
  rw [sum_comm (s := 𝒦)]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_ite_eq,boundaryVec]
  split <;> simp

theorem exit_total (w : Walls 𝒟 𝒦 𝒲) (u : VacuumSolution F π (· ∈ 𝒟) d c φ U)
    (hφ : ∀ p ξ, |φ p ξ| ≤ 1) :
    (∑ β, ∑ y, exitVec F π d c φ U β y ^ 2) ≤
      (c * (Fintype.card P:ℝ))^2 * ∑ I ∈ 𝒦, layerMass F U I := by
  rw [← layer_sum, mul_sum]
  exact sum_le_sum fun β _ => exit_bound F π w u hφ β


structure RowCertificate (𝒲 : Finset (Finset P)) (d : AddChar Γ ℂ → ℝ) (c : ℝ)
    (φ : P → AddChar Γ ℂ → ℝ) (Z : ℝ) (U : AddChar Γ ℂ → SieveRow F → ℝ) : Prop where
  support : ∀ β y, U β y ≠ 0 → rowActive F y ∈ 𝒲
  bounded : ∀ β, ∑ y, U β y ^ 2 ≤ 4
  residual : ∀ β y, exitVec F π d c φ U β y ≠ 0 → rowActive F y ∈ 𝒲
  energy : (∑ β, ∑ y, exitVec F π d c φ U β y ^ 2) ≤ Z * Fintype.card Γ

set_option maxHeartbeats 500000 in
theorem make_certificate {h : AddChar Γ ℂ → ℝ} {r w : P → ℝ} {H : ℕ} {ε t D : ℝ}
    (s : RowSetup F π 𝒟 d c φ h r H ε t D)
    (walls : Walls 𝒟 𝒦 𝒲) {ι : Type*} [Fintype ι]
    {δ : ι → AddChar Γ ℂ} {L M K A B C R : ℝ} (hc : ShiftControl d h φ δ L M K)
    (hw : ∀ p, 0 < w p)
    (hs : DispersionData F π (sourcePrice F r w c) δ h A B C R t)
    {V : ℝ} (hv : 2*B * variationCost P ι c L M K ≤ t^3/4/2 * V)
    (ht : (∑ I ∈ 𝒟, ∏ p ∈ I, w p) * V ≤ 1)
    {Z Y : ℝ} (hy : 0 ≤ Y) (hb : 33 * (∑ I ∈ 𝒦, rowVolume F I / (∏ p ∈ I, w p)) ≤ Y^2)
    (hz : (c * Fintype.card P)^2 * Y ≤ Z) :
    ∃ U, RowCertificate F π 𝒲 d c φ Z U := by
  obtain ⟨U,hu⟩ := solve_vacuum F π (ok := (· ∈ 𝒟)) s.size s.base s.lower
  have h1 := section_resolvent_bound F π s hu hc (fun p => (hw p).le) hs hv ht
  have h2 := inner_boundary F π walls.inner hw h1
  have h3 : (∑ I ∈ 𝒦, layerMass F U I) ≤ Y * Fintype.card Γ := by
    apply le_of_sq_le_sq _ (by positivity)
    apply h2.trans
    rw [mul_pow]
    apply le_trans _ (mul_le_mul_of_nonneg_right hb (sq_nonneg _))
    exact le_of_eq (by ring)
  refine ⟨U,fun β y hn => walls.outer (hu.support β y hn),
    fun β => vacuum_energy F π hu s.size β (s.lower β), exit_support F π walls hu, ?_⟩
  apply (exit_total F π walls hu s.cap).trans
  apply (mul_le_mul_of_nonneg_left h3 (sq_nonneg _)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hz (Nat.cast_nonneg _)

end
end Seven
end

-- RowCharge
section
open scoped Classical
open Finset
open Real (exp log exp_pos exp_add exp_neg exp_le_exp)
namespace Seven
noncomputable section

variable {P : Type*} (F : P → Type*) [∀ p, Fintype (F p)]

def charge (p : P) : ℝ := log (Fintype.card (F p))
def bill (I : Finset P) := ∑ p ∈ I, charge F p
def gramPrice (p : P) := exp (2.6 * charge F p)
def gramBias (p : P) := exp (-0.45 * charge F p)

lemma price_prod (I : Finset P) : ∏ p ∈ I, gramPrice F p = exp (2.6 * bill F I) := by
  rw [bill,mul_sum,Real.exp_sum]
  rfl

variable [∀ p, AddCommGroup (F p)]

lemma charge_eq (p : P) : exp (charge F p) = Fintype.card (F p) :=
  Real.exp_log (by positivity)

lemma charge_nonneg (p : P) : 0 ≤ charge F p :=
  Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := F p))

lemma bill_mono {I J : Finset P} (hi : I ⊆ J) : bill F I ≤ bill F J :=
  sum_le_sum_of_subset_of_nonneg hi (fun p _ _ => charge_nonneg F p)

lemma bill_insert (p : P) (J : Finset P) : bill F (insert p J) ≤ bill F J + charge F p := by
  by_cases hp : p ∈ J
  · rw [insert_eq_of_mem hp]
    exact le_add_of_nonneg_right (charge_nonneg F p)
  rw [bill,bill,sum_insert hp,add_comm]

lemma volume_bill (I : Finset P) : rowVolume F I = exp (bill F I) := by
  rw [bill,Real.exp_sum]
  simp only [charge_eq,rowVolume]

variable [Fintype P]

def chargeSet (A : ℝ) : Finset (Finset P) := univ.filter fun I => bill F I ≤ A
def chargeShell (A R : ℝ) := (chargeSet F A).filter fun I => A-R < bill F I

omit [∀ p, AddCommGroup (F p)] in
lemma mem_chargeSet (A : ℝ) (I : Finset P) : I ∈ chargeSet F A ↔ bill F I ≤ A := by
  simp [chargeSet]

lemma charge_walls {A R : ℝ} (ha : 0 ≤ A) (hr : 0 ≤ R)
    (hp : ∀ p, charge F p ≤ R) :
    Walls (chargeSet F A) (chargeShell F A R) (chargeSet F (A+R)) := by
  refine ⟨by simpa [mem_chargeSet,bill] using ha,filter_subset _ _,?_,?_⟩
  · intro I hi
    exact (mem_chargeSet F _ _).mpr (((mem_chargeSet F _ _).mp hi).trans
      (le_add_of_nonneg_right hr))
  intro J hj p I hi h
  have h1 := (bill_mono F hi).trans ((bill_insert F p J).trans (add_le_add le_rfl (hp p)))
  have h2 := lt_of_not_ge (mt (mem_chargeSet F A I).mpr h)
  exact ⟨mem_filter.mpr ⟨hj,sub_lt_iff_lt_add.mpr (h2.trans_le h1)⟩,
    (mem_chargeSet F _ _).mpr (h1.trans (add_le_add ((mem_chargeSet F _ _).mp hj) le_rfl))⟩

omit [∀ p, AddCommGroup (F p)] in
lemma charge_limit {A : ℝ} {H : ℕ} (ha : A ≤ H) (hp : ∀ p, 1 ≤ charge F p)
    (I : Finset P) (hi : I ∈ chargeSet F A) : I.card ≤ H := by
  have he : (I.card:ℝ) ≤ bill F I := by
    simpa [bill] using (sum_le_sum (s := I) fun p _ => hp p)
  exact_mod_cast he.trans (((mem_chargeSet F _ _).mp hi).trans ha)

variable [∀ p, Nontrivial (F p)]

omit [Fintype P] in
lemma charge_small (p : P) : exp (-charge F p) ≤ sieveW F p := by
  rw [exp_neg,charge_eq,sieveW]
  simpa only [one_div] using one_div_le_one_div_of_le (sieve_size_pos F p) (sub_le_self _ zero_le_one)

theorem charge_mass (𝒟 : Finset (Finset P)) :
    ∑ I ∈ 𝒟, exp (-bill F I) ≤ exp (sieveB F) := by
  have ht (I : Finset P) : exp (-bill F I) ≤ ∏ p ∈ I, sieveW F p := by
    rw [bill,← sum_neg_distrib,Real.exp_sum]
    exact prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun p _ => charge_small F p)
  have hs : 𝒟 ⊆ (univ : Finset P).powerset := fun I _ => mem_powerset.mpr (subset_univ I)
  apply (sum_le_sum fun I _ => ht I).trans
  apply (sum_le_sum_of_subset_of_nonneg hs
    (fun I _ _ => (exp_pos _).le.trans (ht I))).trans
  rw [← prod_add_one,sieveB,Real.exp_sum]
  exact prod_le_prod₀ (fun p _ => add_nonneg ((exp_pos _).le.trans (charge_small F p)) zero_le_one)
    (fun _ _ => Real.add_one_le_exp _)


lemma restricted_charge (𝒟 : Finset (Finset P)) (g : Finset P → ℝ) {A : ℝ}
    (h : ∀ I ∈ 𝒟, g I ≤ exp (A - bill F I)) :
    ∑ I ∈ 𝒟, g I ≤ exp (A + sieveB F) := by
  rw [Real.exp_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (charge_mass F 𝒟) (exp_pos A).le)
  rw [mul_sum]
  exact sum_le_sum fun I hi => (h I hi).trans_eq (by rw [sub_eq_add_neg,Real.exp_add])

lemma price_budget (A : ℝ) : (∑ I ∈ chargeSet F A, ∏ p ∈ I, gramPrice F p) *
    exp (-(3.6*A + sieveB F)) ≤ 1 := by
  rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
  refine restricted_charge F _ _ ?_
  intro I hi
  rw [price_prod,Real.exp_le_exp]
  linarith only [(mem_chargeSet F A I).mp hi]

theorem shell_charge (A R : ℝ) :
    (∑ I ∈ chargeShell F A R, rowVolume F I / (∏ p ∈ I, gramPrice F p)) ≤
      exp (-0.6*(A-R)+sieveB F) := by
  refine restricted_charge F _ _ ?_
  intro I hi
  rw [price_prod,volume_bill,← Real.exp_sub,Real.exp_le_exp]
  linarith only [(mem_filter.mp hi).2]

lemma row_label_count (A : ℝ) :
    ((univ.filter (fun y : SieveRow F => rowActive F y ∈ chargeSet F A)).card:ℝ) ≤
      exp (2*A + sieveB F) := by
  have hs : univ.filter (fun y : SieveRow F => rowActive F y ∈ chargeSet F A) ⊆
      (chargeSet F A).biUnion (rowBox F) := fun y hy =>
    mem_biUnion.mpr ⟨rowActive F y,(mem_filter.mp hy).2,(mem_rowBox F _ _).mpr Subset.rfl⟩
  apply le_trans (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le))
  rw [Nat.cast_sum]
  refine restricted_charge F _ _ ?_
  intro I hi
  rw [rowBox_card,volume_bill,Real.exp_le_exp]
  linarith only [(mem_chargeSet F A I).mp hi]

lemma moduli_count {R : ℝ} (hp : ∀ p, charge F p ≤ R) :
    (Fintype.card P:ℝ) ≤ exp R * sieveB F := by
  rw [sieveB,mul_sum]
  have hh (p : P) : 1 ≤ exp R * sieveW F p := by
    have hc := mul_le_mul (exp_le_exp.mpr (hp p)) (charge_small F p)
      (exp_pos _).le (exp_pos _).le
    rwa [← exp_add,add_neg_cancel,Real.exp_zero] at hc
  simpa using (sum_le_sum (s := univ) fun p _ => hh p)


theorem shell_decay {A R : ℝ} (ha : 800 ≤ A) (hr : R ≤ 0.01*A)
    (hb : sieveB F ≤ 0.005*A) :
    33 * (∑ I ∈ chargeShell F A R, rowVolume F I / (∏ p ∈ I, gramPrice F p)) ≤
      exp (-0.25*A)^2 := by
  have he : (33:ℝ) ≤ exp 32 := by linarith only [Real.add_one_le_exp 32]
  have hm := mul_le_mul he (shell_charge F A R)
    (by unfold rowVolume gramPrice; positivity) (exp_pos _).le
  apply hm.trans
  rw [← Real.exp_add,sq,← Real.exp_add,Real.exp_le_exp]
  linarith

theorem residual_decay {A R c : ℝ} (ha : 0 ≤ A) (hr : R ≤ 0.01*A)
    (hb : sieveB F ≤ 0.005*A) (hp : ∀ p, charge F p ≤ R)
    (hc : 0 ≤ c) (hc' : c ≤ exp (0.005*A)) :
    (c * Fintype.card P)^2 * exp (-0.25*A) ≤ exp (-0.2*A) := by
  have h1 : (Fintype.card P:ℝ) ≤ exp (R+0.005*A) := by
    rw [exp_add]
    exact (moduli_count F hp).trans (mul_le_mul_of_nonneg_left
      (hb.trans (by linarith only [Real.add_one_le_exp (0.005*A)])) (exp_pos _).le)
  have h2 := mul_le_mul hc' h1 (Nat.cast_nonneg _) (exp_pos _).le
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h2 2)
    (exp_pos (-0.25*A)).le).trans
  rw [← exp_add,sq,← exp_add,← exp_add,exp_le_exp]
  linarith

variable {Γ ι : Type*} [AddCommGroup Γ] [Fintype Γ] [Fintype ι] (π : ∀ p, Γ →+ F p)

set_option maxHeartbeats 450000 in
theorem charged_certificate {A R c : ℝ} (ha : 800 ≤ A) (hr : R ≤ 0.01*A) (hr' : 0 ≤ R)
    (hb : sieveB F ≤ 0.005*A) (hp : ∀ p, charge F p ≤ R)
    (hc : c ≤ exp (0.005*A))
    {d h : AddChar Γ ℂ → ℝ} {φ : P → AddChar Γ ℂ → ℝ} {H : ℕ} {ε t D : ℝ}
    (s : RowSetup F π (chargeSet F A) d c φ h (gramBias F) H ε t D)
    {δ : ι → AddChar Γ ℂ} {L M K a b C u : ℝ} (hs : ShiftControl d h φ δ L M K)
    (hd : DispersionData F π (sourcePrice F (gramBias F) (gramPrice F) c) δ h a b C u t)
    (hv : 2*b * variationCost P ι c L M K ≤ t^3/4/2 * exp (-(3.6*A + sieveB F))) :
    ∃ U, RowCertificate F π (chargeSet F (A+R)) d c φ (exp (-0.2*A)) U := by
  have hA : 0 ≤ A := by linarith
  exact make_certificate F π s (charge_walls F hA hr' hp) hs
    (fun p => exp_pos (2.6*charge F p)) hd hv (price_budget F A) (exp_pos _).le
    (shell_decay F ha hr hb) (residual_decay F hA hr hb hp s.penalty hc)

end
end Seven
end

-- PriceBounds
section
open scoped Classical
open Finset
open Real (exp exp_pos exp_add exp_le_exp exp_neg)
namespace Seven
noncomputable section

variable {P Γ ι : Type*} (F : P → Type*) [∀ p, AddCommGroup (F p)] [∀ p, Fintype (F p)]

lemma bias_mass (p : P) :
    (Fintype.card (F p):ℝ) * gramBias F p ^ 2 = exp (0.1*charge F p) := by
  rw [gramBias,sq,← charge_eq F p,← exp_add,← exp_add]
  congr 1
  ring

lemma linkMass_le (p : P) :
    linkMass (Fintype.card (F p)) (gramBias F p ^ 2) ≤ 2 * exp (1.1 * charge F p) := by
  have h1 := mul_le_mul_of_nonneg_right
    (sub_le_self (Fintype.card (F p):ℝ) zero_le_one) (sq_nonneg (gramBias F p))
  rw [bias_mass] at h1
  have h2 : 1 ≤ exp (0.1 * charge F p) :=
    Real.one_le_exp (mul_nonneg (by norm_num) (charge_nonneg F _))
  unfold linkMass
  apply (mul_le_mul_of_nonneg_left
    (add_le_add h2 h1) (Nat.cast_nonneg (Fintype.card (F p)))).trans_eq
  rw [← two_mul,mul_left_comm,← charge_eq F p,← exp_add]
  congr 2
  ring

abbrev priceAt (c : ℝ) := sourcePrice F (gramBias F) (gramPrice F) c

lemma priceAt_nonneg (c : ℝ) (p : P) : 0 ≤ priceAt F c p :=
  mul_nonneg (exp_pos _).le (sourceFactor_nonneg F _ _ _)

lemma priceAt_bound (c : ℝ) (p : P) :
    priceAt F c p ≤ 2*c^4 * exp (-0.3 * charge F p) := by
  unfold priceAt sourcePrice sourceFactor gramPrice
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (linkMass_le F p) (by positivity : 0 ≤ (c / Fintype.card (F p))^4))
    (exp_pos _).le).trans_eq
  let x := charge F p
  have he : exp (2.6*x) * exp (1.1*x) = exp (-0.3*x) * exp x ^ 4 := by
    rw [← exp_add,← Real.exp_nat_mul,← exp_add]
    congr 1
    push_cast
    ring
  rw [← charge_eq F p]
  change exp (2.6*x) * ((c / exp x)^4 * (2 * exp (1.1*x))) = 2*c^4*exp (-0.3*x)
  field_simp
  rw [mul_comm (1.1:ℝ),neg_mul,mul_comm (0.3:ℝ)] at he
  linear_combination c^4 * he

variable [Fintype P] [∀ p, Nontrivial (F p)]

def grossPrice (c R : ℝ) := 2*c^4 * exp (0.7*R) * sieveB F
def holePrice (c R : ℝ) := 16*c^4 * exp (-1.3*R) * sieveB F

lemma priceAt_total (c : ℝ) {R : ℝ} (hr : ∀ p, charge F p ≤ R) :
    ∑ p, priceAt F c p ≤ grossPrice F c R := by
  unfold grossPrice sieveB
  rw [mul_sum]
  refine sum_le_sum fun p _ => (priceAt_bound F c p).trans ?_
  rw [mul_assoc (2*c^4)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply le_trans _ (mul_le_mul_of_nonneg_left (charge_small F p) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [hr p]

lemma priceAt_holes (c : ℝ) {R : ℝ} (hr : ∀ p, R ≤ charge F p) :
    (∑ p, priceAt F c p * (8 * (Fintype.card (F p):ℝ)⁻¹ ^ 2)) ≤ holePrice F c R := by
  unfold holePrice sieveB
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  apply (mul_le_mul (priceAt_bound F c p) le_rfl (by positivity) (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (charge_small F p) (by positivity))
  rw [← charge_eq F p,← exp_neg,sq,← exp_add]
  rw [mul_mul_mul_comm (2*c^4),← exp_add, mul_assoc (16*c^4), ← exp_add]
  rw [show 2*c^4*8 = 16*c^4 by ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [exp_le_exp]
  linarith only [hr p]


def lowPrice (c R : ℝ) (N : ℕ) := N * (2*c^4 * exp (-0.3*R))

variable [AddCommGroup Γ] (π : ∀ p, Γ →+ F p) [Fintype Γ] [Fintype ι]

omit [Fintype Γ] [∀ p, Nontrivial (F p)] in
lemma price_low (c : ℝ) {R : ℝ} (hr : ∀ p, R ≤ charge F p)
    {x : Γ} {N : ℕ} (hx : (sieveBad F π x).card ≤ N) :
    dispersionWeight F π (priceAt F c) x ≤ lowPrice c R N := by
  rw [dispersionWeight,← sum_filter]
  have hm (p : P) : priceAt F c p ≤ 2*c^4*exp (-0.3*R) := by
    apply (priceAt_bound F c p).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    linarith only [hr p]
  apply (sum_le_sum fun p _ => hm p).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity)

omit [Fintype Γ] in
lemma price_high (c : ℝ) {R : ℝ} (hr : ∀ p, charge F p ≤ R) (x : Γ) :
    dispersionWeight F π (priceAt F c) x ≤ grossPrice F c R := by
  apply le_trans _ (priceAt_total F c hr)
  refine sum_le_sum fun p _ => ?_
  split
  · exact le_rfl
  exact priceAt_nonneg _ _ _

theorem dispersion_of_gap (c : ℝ) {R₀ R₁ : ℝ} (hr : ∀ p, R₀ ≤ charge F p)
    (hr' : ∀ p, charge F p ≤ R₁)
    {δ : ι → AddChar Γ ℂ} {E : ℝ} (he : 0 ≤ E) {N : ℕ}
    (hd : ∀ x ≠ 0, (sieveBad F π x).card ≤ N ∨ 1 ≤ E * diffSize δ x)
    {h : AddChar Γ ℂ → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : ∃ S : Finset (AddChar Γ ℂ), (∀ β ∉ S, h β = 0) ∧ (S.card:ℝ) ≤ μ * Fintype.card Γ)
    {t : ℝ} (ht : 2*(lowPrice c R₀ N + grossPrice F c R₁ * μ) + holePrice F c R₀ ≤ t^3/4/2) :
    DispersionData F π (priceAt F c) δ h (lowPrice c R₀ N)
      (grossPrice F c R₁ * E) (grossPrice F c R₁) (grossPrice F c R₁ * μ) t := by
  have hc : 0 ≤ grossPrice F c R₁ := (sum_nonneg (fun p _ => priceAt_nonneg F c p)).trans
    (priceAt_total F c hr')
  have ha : 0 ≤ lowPrice c R₀ N := by unfold lowPrice; positivity
  refine ⟨priceAt_nonneg F c,ha,mul_nonneg hc he,hc,priceAt_total F c hr',?_,
    mul_nonneg hc hμ,?_,(add_le_add le_rfl (priceAt_holes F c hr)).trans ht⟩
  · intro x hx
    rcases hd x hx with h|h
    · exact (price_low F π c hr h).trans (le_add_of_nonneg_right (by unfold diffSize; positivity))
    apply (price_high F π c hr' x).trans
    rw [mul_assoc]
    exact (le_mul_of_one_le_right hc h).trans (le_add_of_nonneg_left ha)
  obtain ⟨S,hs',hS⟩ := hs
  exact ⟨S,hs',(mul_le_mul_of_nonneg_left hS hc).trans_eq (mul_assoc _ _ _).symm⟩

end
end Seven
end

-- SieveBounds
section
open scoped Classical BigOperators
namespace Seven
noncomputable section

variable {ι Γ P : Type*} [AddCommGroup Γ] [DecidableEq Γ]

def maskDifferences (s : Finset ι) (x : ι → Γ) (j m : ℕ) : Finset Γ :=
  insert 0 (maskOff s x j ∪ (maskWords s m).image (maskDiff x))

lemma maskDifferences_low (s : Finset ι) (x : ι → Γ) (j m : ℕ) :
    insert 0 (maskOff s x j) ⊆ maskDifferences s x j m :=
  Finset.insert_subset_insert _ Finset.subset_union_left

lemma maskDifferences_high (s : Finset ι) (x : ι → Γ) (j m : ℕ) :
    (maskWords s m).image (maskDiff x) ⊆ maskDifferences s x j m :=
  Finset.subset_union_right.trans (Finset.subset_insert _ _)

lemma maskDifferences_card (s : Finset ι) (x : ι → Γ) (j m : ℕ) :
    (maskDifferences s x j m).card ≤ s.card^(2*j) + s.card^(2*m) + 1 := by
  exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (mask_off_card s x j) (mask_count_support s x m))) _)

omit [DecidableEq Γ] in
lemma mask_word_lift {s : Finset ι} {x : ι → O} {k : ℕ} {W : ℝ}
    (q : O →+ Γ) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (x i)‖ ≤ W)
    {w : MaskWord ι k} (hw : w ∈ maskWords s k) :
    ∃ y : O, q y = maskDiff (q ∘ x) w ∧ ∀ σ : K →+* ℂ, ‖σ y‖ ≤ 2 * k * W := by
  refine ⟨maskDiff x w, (mask_diff_map _ _ _).symm, ?_⟩
  intro σ
  let τ := σ.comp (algebraMap O K)
  have hsum (p : Fin k → ι) (hp : ∀ i, p i ∈ s) :
      ‖τ (∑ i, x (p i))‖ ≤ k * W := by
    rw [map_sum]
    refine (norm_sum_le_of_le _ (fun i _ => hb σ _ (hp i))).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  obtain ⟨hp, hn⟩ := mem_maskWords.mp hw
  change ‖τ (maskDiff x w)‖ ≤ _
  rw [maskDiff, map_sub]
  exact (norm_sub_le _ _).trans ((add_le_add (hsum _ hp) (hsum _ hn)).trans_eq (by ring))

lemma mask_difference_lift {s : Finset ι} {x : ι → O} {W : ℝ} (hW : 0 ≤ W)
    (q : O →+ Γ) (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (x i)‖ ≤ W)
    {j m : ℕ} {d : Γ} (hd : d ∈ maskDifferences s (q ∘ x) j m) :
    ∃ y : O, q y = d ∧ ∀ σ : K →+* ℂ, ‖σ y‖ ≤ 2 * (max j m : ℕ) * W := by
  rcases Finset.mem_insert.mp hd with rfl | h
  · refine ⟨0, map_zero q, ?_⟩
    intro σ
    simp
    positivity
  rcases Finset.mem_union.mp h with h | h
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
    obtain ⟨y,hy,hσ⟩ := mask_word_lift q hb hw
    exact ⟨y, hy, fun σ => (hσ σ).trans (by gcongr; exact le_max_left _ _)⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨y,hy,hσ⟩ := mask_word_lift q hb hw
    exact ⟨y, hy, fun σ => (hσ σ).trans (by gcongr; exact le_max_right _ _)⟩

lemma mask_lift_norm {y : O} (hy : y ≠ 0) {V : ℝ}
    (hv : ∀ σ : K →+* ℂ, ‖σ y‖ ≤ V) :
    ((Algebra.norm ℤ y).natAbs : ℝ) ≤ V^6 := by
  let : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hf : Module.finrank ℚ K = 6 := by rw [IsCyclotomicExtension.Rat.finrank 7 K]; decide
  obtain ⟨σ, -⟩ := NumberField.exists_conjugate_one_le_norm hy
  have hh : NumberField.house (y : K) ≤ V := by
    rw [NumberField.house_eq_sup']
    obtain ⟨τ, -, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun ψ : K →+* ℂ => ‖ψ (y : K)‖₊)
    rw [he]
    exact hv τ
  have h := NumberField.norm_norm_le_norm_mul_house_pow (y : K) σ
  rw [hf] at h
  rw [Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs, Algebra.coe_norm_int,
    Rat.cast_abs, ← Real.norm_eq_abs, Rat.norm_cast_real]
  refine h.trans ?_
  rw [pow_succ V 5, mul_comm _ V]
  exact mul_le_mul (hv σ) (pow_le_pow_left₀ (NumberField.house_nonneg _) hh _)
    (by exact pow_nonneg (NumberField.house_nonneg _) _) ((norm_nonneg _).trans (hv σ))

lemma mask_ideal_count (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm) {y : O} (hy : y ≠ 0)
    (S : Finset P) (hS : ∀ p ∈ S, y ∈ J p) :
    2 ^ S.card ≤ (Algebra.norm ℤ y).natAbs := by
  have hmem : y ∈ ∏ p ∈ S, J p := by
    rw [Ideal.prod_eq_iInf_of_pairwise_isCoprime (fun p _ r _ => hcop p r)]
    exact Ideal.mem_iInf.mpr fun p => Ideal.mem_iInf.mpr (hS p)
  have hd : Ideal.absNorm (∏ p ∈ S, J p) ∣ (Algebra.norm ℤ y).natAbs :=
    Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Ideal.absNorm_dvd_norm_of_mem hmem))
  have hp := Int.natAbs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hy)
  refine le_trans ?_ (Nat.le_of_dvd hp hd)
  rw [map_prod, ← Finset.prod_const]
  exact Finset.prod_le_prod fun p _ => hsize p


variable [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]

/-- The arithmetic bound needs only the implication from a vanishing residue
to membership of a lift in the ideal. Distinct ideals over one rational prime
can be counted independently. -/
theorem sieve_bad_count (π : ∀ p, Γ →+ F p) (q : O →+ Γ)
    (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (q y) = 0 → y ∈ J p)
    {s : Finset ι} {x : ι → O} {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (x i)‖ ≤ W)
    {j m N : ℕ} (hn : (4 * (max j m : ℕ) * W) ^ 6 ≤ 2 ^ N)
    {d e : Γ} (hd : d ∈ maskDifferences s (q ∘ x) j m)
    (he : e ∈ maskDifferences s (q ∘ x) j m) (hne : d ≠ e) :
    (sieveBad F π (e - d)).card ≤ N := by
  obtain ⟨y,hy,hy'⟩ := mask_difference_lift hW q hb hd
  obtain ⟨z,hz,hz'⟩ := mask_difference_lift hW q hb he
  have hq : q (z - y) = e - d := by rw [map_sub, hz, hy]
  have hzy : z - y ≠ 0 := sub_ne_zero.mpr fun h => hne (hy.symm.trans ((congrArg q h.symm).trans hz))
  have bound (σ : K →+* ℂ) : ‖σ (z - y : O)‖ ≤ 4 * (max j m : ℕ) * W := by
    let τ := σ.comp (algebraMap O K)
    change ‖τ (z - y)‖ ≤ _
    rw [map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add (hz' σ) (hy' σ)).trans_eq (by ring))
  have hbad (p) (hp : p ∈ sieveBad F π (e - d)) : z - y ∈ J p := by
    apply hπ
    rw [hq]
    exact (Finset.mem_filter.mp hp).2
  have hu := (mask_lift_norm hzy bound).trans hn
  have hc := mask_ideal_count J hcop hsize hzy _ hbad
  have hn' : (Algebra.norm ℤ (z - y)).natAbs ≤ 2 ^ N := by exact_mod_cast hu
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hc.trans hn')


variable [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)] [Fintype Γ]

theorem sieve_arith_coordinates (α : Type*) [Fintype α] [DecidableEq α]
    (π : ∀ p, Γ →+ F p) (q : O →+ Γ)
    (J : P → Ideal O) (hcop : ∀ p r, p ≠ r → IsCoprime (J p) (J r))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (q y) = 0 → y ∈ J p)
    {s : Finset ι} {x : ι → O} {W : ℝ} (hW : 0 ≤ W)
    (hb : ∀ σ : K →+* ℂ, ∀ i ∈ s, ‖σ (x i)‖ ≤ W)
    {j m N : ℕ} (hn : (4 * (max j m : ℕ) * W) ^ 6 ≤ 2 ^ N)
    (hB : 0 < sieveB F) {R δ : ℝ} (hR : 0 ≤ R) (hw : ∀ p, sieveW F p ≤ R)
    (hd : (N * R + R * sieveB F) / sieveB F ≤ δ) (κ : AddChar Γ ℂ) :
    MaskCoordinates (maskCoord (sieveAmplitude F) (sieveLift F π))
      (maskModulation α (sieveLift F π) κ) (maskDifferences s (q ∘ x) j m) δ := by
  refine mask_tensor_coordinates α (sieve_amplitude_norm F hB) _ _ ?_
  intro d hd' e he hne
  have hle := sieve_bad_count F π q J hcop hsize hπ hW hb hn hd' he hne
  refine (sieve_character_bound F π (e-d) hB hw).trans (le_trans ?_ hd)
  exact div_le_div_of_nonneg_right (add_le_add_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hR) _) hB.le

end
end Seven
end

-- GridSteps
section
open CMGold NumberField Finset
open scoped Classical
namespace Seven
noncomputable section

variable {n : ℕ}

lemma grid_coord_congr {x y : O} (h : gridMap n x = gridMap n y) (i : Idx K) :
    (coord x i : ZMod n) = coord y i := by
  obtain ⟨z,hz⟩ : (n:O) ∣ x-y := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h)
  have hh := congrArg (fun a : O => coord a i) hz
  rw [show (n:O)*z = (n:ℤ) • z by rw [zsmul_eq_mul,Int.cast_natCast],
    coord_sub,coord_zsmul] at hh
  rw [← sub_eq_zero,← Int.cast_sub,hh]
  simp

lemma grid_coord_eq {x y : O} (h : ∀ i, (coord x i : ZMod n) = coord y i) :
    gridMap n x = gridMap n y := by
  have hd (i) : (n:ℤ) ∣ coord (x-y) i := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,coord_sub,Int.cast_sub,h,sub_self]
  choose z hz using hd
  let b := (RingOfIntegers.basis K).equivFun.symm z
  have hb (i) : coord b i = z i := congrFun
    ((RingOfIntegers.basis K).equivFun.apply_symm_apply z) i
  apply Ideal.Quotient.eq.mpr
  apply Ideal.mem_span_singleton.mpr
  refine ⟨b,?_⟩
  apply (RingOfIntegers.basis K).equivFun.injective
  funext i
  change coord (x-y) i = coord ((n:O)*b) i
  rw [show (n:O)*b = (n:ℤ) • b by rw [zsmul_eq_mul,Int.cast_natCast],
    coord_zsmul,hb,hz]

abbrev GridGroup (n : ℕ) := O ⧸ principalGrid n

lemma grid_onto (n : ℕ) : Function.Surjective (gridMap n) := Ideal.Quotient.mk_surjective

def axisValue (n : ℕ) (i : Idx K) (x : GridGroup n) : ZMod n :=
  coord ((grid_onto n x).choose) i

lemma axis_value (i : Idx K) (x : O) :
    axisValue n i (gridMap n x) = (coord x i : ZMod n) :=
  grid_coord_congr ((grid_onto n (gridMap n x)).choose_spec) _

def axisMap (n : ℕ) (i : Idx K) : GridGroup n →+ ZMod n where
  toFun := axisValue n i
  map_zero' := by rw [← map_zero (gridMap n),axis_value]; simp [coord]
  map_add' x y := by
    obtain ⟨x,rfl⟩ := grid_onto n x
    obtain ⟨y,rfl⟩ := grid_onto n y
    rw [← map_add,axis_value,axis_value,axis_value,coord_add,Int.cast_add]

variable [NeZero n]

def gridStep (n : ℕ) [NeZero n] (i : Idx K) : AddChar (GridGroup n) ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (axisMap n i)

lemma grid_step_eq (i : Idx K) (x : O) :
    gridStep n i (gridMap n x) = Complex.exp (Complex.I *
      ((2*Real.pi*coord x i / n : ℝ):ℂ)) := by
  change ZMod.stdAddChar (axisValue n i (gridMap n x)) = _
  rw [axis_value,ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

lemma grid_step_small (i : Idx K) (x : O) :
    ‖gridStep n i (gridMap n x) - 1‖ ≤ 2 * Real.pi * ht x / n := by
  rw [grid_step_eq]
  apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi),
    show |(n:ℝ)| = n from abs_of_nonneg (Nat.cast_nonneg n)]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((ht_le_iff (ht_nonneg _)).mp le_rfl i) (by positivity)) (Nat.cast_nonneg _)


lemma balanced_lift (x : GridGroup n) :
    ∃ y : O, gridMap n y = x ∧ ∀ i, |(coord y i:ℝ)| ≤ (n:ℝ)/2 := by
  obtain ⟨z,rfl⟩ := grid_onto n x
  let f (i : Idx K) := (coord z i : ZMod n).valMinAbs
  let y := (RingOfIntegers.basis K).equivFun.symm f
  have he (i : Idx K) : coord y i = f i :=
    congrFun ((RingOfIntegers.basis K).equivFun.apply_symm_apply f) i
  refine ⟨y,grid_coord_eq (fun i => by rw [he]; exact ZMod.coe_valMinAbs _),?_⟩
  intro i
  rw [he,le_div_iff₀ (by norm_num : (0:ℝ) < 2),← Int.cast_abs,Int.abs_eq_natAbs]
  exact_mod_cast (Nat.le_div_iff_mul_le (by norm_num : 0 < 2)).mp
    (ZMod.natAbs_valMinAbs_le (coord z i : ZMod n))

lemma grid_step_large (i : Idx K) (x : O) (hx : |(coord x i:ℝ)| ≤ (n:ℝ)/2) :
    4 * |(coord x i:ℝ)| / n ≤ ‖gridStep n i (gridMap n x) - 1‖ := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hp := Real.pi_pos
  rw [grid_step_eq,Complex.norm_exp_I_mul_ofReal_sub_one,Real.norm_eq_abs,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have he : |2 * Real.pi * coord x i / n / 2| = Real.pi * |(coord x i:ℝ)| / n := by
    rw [abs_div,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi),
      abs_of_pos hn,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    ring
  have h : |2 * Real.pi * coord x i / n / 2| ≤ Real.pi / 2 := by
    rw [he, div_le_iff₀ hn]
    exact (mul_le_mul_of_nonneg_left hx hp.le).trans_eq (by ring)
  apply le_trans _ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin h)
    (by norm_num : (0:ℝ) ≤ 2))
  rw [he]
  exact le_of_eq (by field_simp; ring)

theorem grid_gap {R : ℝ} (hr : 0 < R) (x : GridGroup n) :
    (∃ y : O, gridMap n y = x ∧ ht y ≤ R) ∨
    1 ≤ ((n:ℝ)/R)^2 * diffSize (gridStep n) x := by
  obtain ⟨y,hy,hcoord⟩ := balanced_lift (-x)
  by_cases h : ht y ≤ R
  · left
    exact ⟨-y,by rw [map_neg,hy,neg_neg],by rwa [ht_neg]⟩
  right
  rw [ht_le_iff hr.le] at h
  push Not at h
  obtain ⟨i,hi⟩ := h
  have he := grid_step_large i y (hcoord i)
  rw [hy] at he
  have hn : 0 < (n:ℝ) := by exact_mod_cast NeZero.pos n
  have hh : 1 ≤ (n:ℝ)/R * ‖gridStep n i (-x) - 1‖ := by
    apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity))
    field_simp
    linarith
  have hk := pow_le_pow_left₀ zero_le_one hh 2
  rw [one_pow,mul_pow] at hk
  exact hk.trans (mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => ‖gridStep n j (-x) - 1‖^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)) (sq_nonneg _))


variable {P : Type*} [Fintype P] (F : P → Type*) [∀ p, AddCommGroup (F p)]
    (π : ∀ p, GridGroup n →+ F p)

theorem grid_divisor (J : P → Ideal O) (hcop : ∀ p q, p ≠ q → IsCoprime (J p) (J q))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {R : ℝ} (hr : 0 < R) {N : ℕ} (hn : (geoConst K * R)^6 ≤ (2:ℝ)^N)
    (x : GridGroup n) (hx : x ≠ 0) :
    (sieveBad F π x).card ≤ N ∨ 1 ≤ ((n:ℝ)/R)^2 * diffSize (gridStep n) x := by
  rcases grid_gap hr x with ⟨y,rfl,hy⟩|h
  · left
    have hy' : y ≠ 0 := fun h => hx (by rw [h,map_zero])
    have hd : deg K = 6 := by
      let : IsCyclotomicExtension {7} ℚ K := CyclotomicField.isCyclotomicExtension 7 ℚ
      let : Fact (Nat.Prime 7) := ⟨by decide⟩
      rw [deg_eq, IsCyclotomicExtension.Rat.finrank 7 K]
      decide
    have hh := nrm_le_ht y
    rw [hd] at hh
    have he := hh.trans ((pow_le_pow_left₀
      (mul_nonneg (geoConst_pos K).le (ht_nonneg y))
      (mul_le_mul_of_nonneg_left hy (geoConst_pos K).le) 6).trans hn)
    have hb : nrm y ≤ 2^N := by exact_mod_cast he
    have h1 := mask_ideal_count J hcop hsize hy' (sieveBad F π (gridMap n y))
      (fun p hp => hπ p y (mem_filter.mp hp).2)
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (h1.trans hb)
  exact .inr h

variable [∀ p, Fintype (F p)] [∀ p, Nontrivial (F p)] [Fintype (GridGroup n)]

theorem grid_dispersion (J : P → Ideal O) (hcop : ∀ p q, p ≠ q → IsCoprime (J p) (J q))
    (hsize : ∀ p, 2 ≤ (J p).absNorm)
    (hπ : ∀ p y, π p (gridMap n y) = 0 → y ∈ J p)
    {R : ℝ} (hr : 0 < R) {N : ℕ} (hn : (geoConst K * R)^6 ≤ (2:ℝ)^N)
    (c : ℝ) {R₀ R₁ : ℝ} (hl : ∀ p, R₀ ≤ charge F p) (hu : ∀ p, charge F p ≤ R₁)
    {h : AddChar (GridGroup n) ℂ → ℝ} {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : ∃ S : Finset (AddChar (GridGroup n) ℂ), (∀ β ∉ S, h β = 0) ∧
      (S.card:ℝ) ≤ μ * Fintype.card (GridGroup n))
    {t : ℝ} (ht : 2*(lowPrice c R₀ N + grossPrice F c R₁ * μ) + holePrice F c R₀ ≤ t^3/4/2) :
    DispersionData F π (priceAt F c) (gridStep n) h (lowPrice c R₀ N)
      (grossPrice F c R₁ * ((n:ℝ)/R)^2) (grossPrice F c R₁) (grossPrice F c R₁ * μ) t :=
  dispersion_of_gap F π c hl hu (sq_nonneg _)
    (grid_divisor F π J hcop hsize hπ hr hn) hμ hs ht

end
end Seven
end

-- MaskRamp
section
open scoped Classical BigOperators
open Finset
namespace Seven
noncomputable section

variable {α Γ P ι : Type*}

def upperValue (s : Finset α) (f : α → ℝ) :=
  (insert 0 (s.image f)).max' (insert_nonempty _ _)

lemma upper_nonneg (s : Finset α) (f : α → ℝ) : 0 ≤ upperValue s f :=
  le_max' _ _ (mem_insert_self _ _)

lemma upper_ge {s : Finset α} (f : α → ℝ) {x : α} (hx : x ∈ s) :
    f x ≤ upperValue s f := le_max' _ _ (mem_insert_of_mem (mem_image_of_mem f hx))

lemma upper_le {s : Finset α} {f : α → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ x ∈ s, f x ≤ b) : upperValue s f ≤ b := by
  unfold upperValue
  rw [max'_le_iff]
  intro u hu
  rcases mem_insert.mp hu with rfl|hu
  · exact hb
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  exact h x hx

lemma upper_some {s : Finset α} {f : α → ℝ} (h : 0 < upperValue s f) :
    ∃ i ∈ s, upperValue s f = f i := by
  have he : upperValue s f ∈ insert 0 (s.image f) := max'_mem _ _
  obtain ⟨x,hx,he⟩ := mem_image.mp ((mem_insert.mp he).resolve_left h.ne')
  exact ⟨x,hx,he.symm⟩

lemma upper_lip {s : Finset α} {f g : α → ℝ} {L : ℝ} (hl : 0 ≤ L)
    (h : ∀ i ∈ s, |f i - g i| ≤ L) : |upperValue s f - upperValue s g| ≤ L := by
  rw [abs_sub_le_iff]
  constructor
  · apply sub_le_iff_le_add.mpr
    apply upper_le (add_nonneg hl (upper_nonneg _ _))
    intro x hx
    exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h x hx)).1).trans
      (add_le_add le_rfl (upper_ge _ hx))
  apply sub_le_iff_le_add.mpr
  apply upper_le (add_nonneg hl (upper_nonneg _ _))
  intro x hx
  exact (sub_le_iff_le_add.mp (abs_sub_le_iff.mp (h x hx)).2).trans
    (add_le_add le_rfl (upper_ge _ hx))

def maskRamp (x : ℝ) := max 0 (min 1 (x-1))

lemma ramp_bound (x : ℝ) : |maskRamp x| ≤ 1 := by
  unfold maskRamp
  rw [abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

lemma ramp_eq_one {x : ℝ} (h : 2 ≤ x) : maskRamp x = 1 := by
  rw [maskRamp,min_eq_left (by linarith),max_eq_right zero_le_one]

lemma ramp_support {x : ℝ} (h : maskRamp x ≠ 0) : 1 < x := by
  by_contra! hn
  exact h (max_eq_left ((min_le_right _ _).trans (by linarith)))

lemma ramp_lip (x y : ℝ) : |maskRamp x - maskRamp y| ≤ |x - y| := by
  unfold maskRamp
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  refine max_le (by simp) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
  simp

lemma ramp_sq_lip (x y : ℝ) : |maskRamp x ^ 2 - maskRamp y ^ 2| ≤ 2 * |x - y| := by
  rw [sq_sub_sq,abs_mul]
  apply mul_le_mul _ (ramp_lip x y) (abs_nonneg _) (by norm_num)
  exact (abs_add_le _ _).trans ((add_le_add (ramp_bound x) (ramp_bound y)).trans_eq (by norm_num))

variable [AddCommGroup Γ]

def peakSignal (s : Finset Γ) (f : Γ → ℝ) (x : Γ) := upperValue s (fun d => f (x-d))

lemma peak_at {s : Finset Γ} (f : Γ → ℝ) (x : Γ) {d : Γ} (hd : d ∈ s) :
    f x ≤ peakSignal s f (x+d) := by
  simpa [peakSignal] using upper_ge (fun v => f (x+d-v)) hd

lemma peak_step (s : Finset Γ) (f : Γ → ℝ) (δ : Γ)
    {L : ℝ} (hl : 0 ≤ L) (h : ∀ x, |f x - f (x+δ)| ≤ L) (x : Γ) :
    |peakSignal s f x - peakSignal s f (x+δ)| ≤ L := by
  refine upper_lip hl fun v _ => ?_
  rw [add_sub_right_comm]
  exact h _


variable (F : P → Type*) [∀ p, AddCommGroup (F p)] (π : ∀ p, Γ →+ F p)
    [Fintype P] [∀ p, Fintype (F p)]

def shadow (k : ℕ) (p : P) :=
  (shiftBall F π k ×ˢ (univ : Finset (AddChar (F p) ℂ))).image
    (fun u => u.1 + u.2.compAddMonoidHom (π p))

lemma shadow_small (k : ℕ) (p : P) : shiftBall F π k ⊆ shadow F π k p := by
  intro x hx
  refine mem_image.mpr ⟨(x,0),mem_product.mpr ⟨hx,mem_univ _⟩,?_⟩
  change x + (0 : AddChar (F p) ℂ).compAddMonoidHom (π p) = x
  rw [show (0 : AddChar (F p) ℂ).compAddMonoidHom (π p) = 0 by ext; rfl,add_zero]

lemma shadow_large (k : ℕ) (p : P) : shadow F π k p ⊆ shiftBall F π (k+1) := by
  intro x hx
  obtain ⟨⟨d,v⟩,hd,rfl⟩ := mem_image.mp hx
  exact shiftBall_add F π (mem_product.mp hd).1 p v

lemma shadow_stable (k : ℕ) (p : P) (v : AddChar (F p) ℂ)
    {x : AddChar Γ ℂ} (hx : x ∈ shadow F π k p) :
    x + v.compAddMonoidHom (π p) ∈ shadow F π k p := by
  obtain ⟨⟨d,w⟩,hd,rfl⟩ := mem_image.mp hx
  refine mem_image.mpr ⟨(d,w+v),mem_product.mpr ⟨(mem_product.mp hd).1,mem_univ _⟩,?_⟩
  change d + (w+v).compAddMonoidHom (π p) =
    d + w.compAddMonoidHom (π p) + v.compAddMonoidHom (π p)
  rw [add_assoc]
  rfl

def rampMask (k : ℕ) (f : AddChar Γ ℂ → ℝ) (p : P) (x : AddChar Γ ℂ) :=
  maskRamp (2 * peakSignal (shadow F π k p) f x)

def rampScreen (k : ℕ) (f : AddChar Γ ℂ → ℝ) (x : AddChar Γ ℂ) :=
  maskRamp (4 * peakSignal (shiftBall F π (k+1)) f x)

lemma ramp_fixed (k : ℕ) (f : AddChar Γ ℂ → ℝ) :
    FibreConstant F π (rampMask F π k f) := by
  intro p x v
  unfold rampMask
  congr 2
  apply le_antisymm
  · refine upper_le (upper_nonneg _ _) fun d hd => ?_
    have hm := shadow_stable F π k p (-v) hd
    apply le_trans _ (upper_ge (fun z => f (x-z)) hm)
    rw [show (-v).compAddMonoidHom (π p) = -(v.compAddMonoidHom (π p)) by
      ext a
      simp only [AddChar.compAddMonoidHom_apply,AddChar.neg_apply,map_neg]]
    exact le_of_eq (congrArg f (by abel))
  refine upper_le (upper_nonneg _ _) fun d hd => ?_
  apply le_trans _ (upper_ge (fun z => f (x + v.compAddMonoidHom (π p) - z))
    (shadow_stable F π k p v hd))
  exact le_of_eq (congrArg f (by abel))

lemma ramp_covers (k : ℕ) (f : AddChar Γ ℂ → ℝ) :
    SieveWindow F π (fun x => 1 ≤ f x) (rampMask F π k f) k := by
  intro p x hx d hd
  exact ramp_eq_one (by linarith only [hx.trans (peak_at f x (shadow_small F π k p hd))])

set_option maxHeartbeats 800000 in
lemma ramp_agree (k : ℕ) (f : AddChar Γ ℂ → ℝ) (p : P) (x : AddChar Γ ℂ)
    (h : rampMask F π k f p x ≠ 0) : rampScreen F π k f x = 1 := by
  have he := ramp_support h
  have ht : peakSignal (shadow F π k p) f x ≤ peakSignal (shiftBall F π (k+1)) f x :=
    upper_le (upper_nonneg _ _) fun d hd => upper_ge _ (shadow_large F π k p hd)
  have hh (a b : ℝ) (h1 : 1 < 2*a) (h2 : a ≤ b) : 2 ≤ 4*b := by linarith
  exact ramp_eq_one (hh _ _ he ht)


def rampDiag (f : AddChar Γ ℂ → ℝ) (r : ℝ) (x : AddChar Γ ℂ) :=
  1 - r * maskRamp (f x)^2

lemma ramp_lower (f : AddChar Γ ℂ → ℝ) {r : ℝ} (hr : 0 ≤ r) (x : AddChar Γ ℂ) :
    -r ≤ rampDiag f r x := by
  have ht : maskRamp (f x)^2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (ramp_bound _)
  unfold rampDiag
  linarith only [mul_le_of_le_one_right hr ht]

lemma ramp_upper (f : AddChar Γ ℂ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    {E : Finset (AddChar Γ ℂ)} (he : ∀ x ∈ E, 2 ≤ f x) (x : AddChar Γ ℂ) :
    rampDiag f r x ≤ 1 - if x ∈ E then r else 0 := by
  unfold rampDiag
  split
  · rename_i hx
    simp [ramp_eq_one (he x hx)]
  exact sub_le_sub_left (mul_nonneg hr (sq_nonneg _)) _

theorem ramp_control (k : ℕ) (f : AddChar Γ ℂ → ℝ) {r : ℝ} (hr : 0 ≤ r)
    (l : ℝ) (δ : ι → AddChar Γ ℂ) {L : ℝ} (hl : 0 ≤ L)
    (hf : ∀ i x, |f x - f (x + δ i)| ≤ L) :
    ShiftControl (fun x => rampDiag f r x - l) (rampScreen F π k f) (rampMask F π k f)
      δ (2*r*L) (4*L) (4*L) := by
  refine ⟨by positivity,by positivity,?_,?_,?_⟩
  · intro i x
    rw [rampDiag,rampDiag,sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,
      ← mul_sub,abs_mul,abs_of_nonneg hr]
    apply (mul_le_mul_of_nonneg_left (ramp_sq_lip _ _) hr).trans
    rw [abs_sub_comm,mul_left_comm,← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf i x) (by positivity)
  · intro i p x
    apply (ramp_sq_lip _ _).trans
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_assoc]
    exact (mul_le_mul_of_nonneg_left (peak_step _ f _ hl (hf i) x) (by norm_num :
      (0:ℝ) ≤ 2*2)).trans_eq (by ring)
  intro i x
  apply (ramp_lip _ _).trans
  rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  exact mul_le_mul_of_nonneg_left (peak_step _ f _ hl (hf i) x) (by norm_num)


variable [Fintype Γ]

lemma chance_set (E : AddChar Γ ℂ → Prop) :
    ((univ.filter E).card:ℝ) = chance E * Fintype.card Γ := by
  rw [chance,Fintype.expect_eq_sum_div_card,AddChar.card_eq,
    div_mul_cancel₀ _ (by positivity), ← sum_filter]
  simp

lemma chance_shift (E : AddChar Γ ℂ → Prop) (d : AddChar Γ ℂ) :
    chance (fun x => E (x-d)) = chance E := by
  exact Fintype.expect_equiv (Equiv.subRight d) _ _ fun _ => rfl

theorem ramp_rare (k : ℕ) (f : AddChar Γ ℂ → ℝ) {u μ : ℝ}
    (hf : chance (fun x => 1/4 ≤ f x) ≤ u) (hu : 0 ≤ u)
    (hm : ((Fintype.card (SieveLabel F):ℝ)+1)^(k+1) * u ≤ μ) :
    ∃ S : Finset (AddChar Γ ℂ), (∀ x ∉ S, rampScreen F π k f x = 0) ∧
      (S.card:ℝ) ≤ μ * Fintype.card Γ := by
  let E (x) := rampScreen F π k f x ≠ 0
  let s := shiftBall F π (k+1)
  have hs : (s.card:ℝ) ≤ ((Fintype.card (SieveLabel F):ℝ)+1)^(k+1) := by
    exact_mod_cast shiftBall_size F π (k+1)
  have hh (x) (h : E x) : ∃ d ∈ s, 1/4 ≤ f (x-d) := by
    have he : 1 < 4 * peakSignal s f x := ramp_support h
    have hp : 0 < peakSignal s f x := by linarith
    obtain ⟨d,hd,heq⟩ := upper_some hp
    refine ⟨d,hd,?_⟩
    rw [← heq]
    unfold peakSignal at he
    linarith
  have hc := chance_cover E s (fun d x => 1/4 ≤ f (x-d)) hh
    (fun d _ => (chance_shift (fun x => 1/4 ≤ f x) d).trans_le hf)
  have hu' (A : AddChar Γ ℂ → Prop) (hv : chance A ≤ μ) :
      ∃ S : Finset (AddChar Γ ℂ), (∀ x ∉ S, ¬ A x) ∧ (S.card:ℝ) ≤ μ * Fintype.card Γ := by
    refine ⟨univ.filter A,fun x hx ha => hx (mem_filter.mpr ⟨mem_univ _,ha⟩),?_⟩
    rw [chance_set A]
    exact mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
  obtain ⟨S,hS,hS'⟩ := hu' E (hc.trans ((mul_le_mul_of_nonneg_right hs hu).trans hm))
  exact ⟨S,fun x hx => not_ne_iff.mp (hS _ hx),hS'⟩

end
end Seven
end

-- MaskDual
section
open scoped InnerProductSpace BigOperators
namespace Seven
noncomputable section

/-- Dualizing a restriction estimate costs no constants, including at zero
threshold or for the zero vector. -/
theorem mask_tail_dual {α : Type*} [Fintype α]
    (Ω : α → Prop) [DecidablePred Ω]
    {Q : EuclideanSpace ℂ α →ₗ[ℝ] EuclideanSpace ℂ α} (hq : MaskPlane Q)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (htail : ∀ g, Q g = g →
      A * (∑ i, if Ω i then ‖g i‖ ^ 2 else 0) ≤ B * ‖g‖ ^ 2)
    {f : EuclideanSpace ℂ α} (hf : ∀ i, ¬ Ω i → f i = 0) :
    A * ‖Q f‖ ^ 2 ≤ B * ‖f‖ ^ 2 := by
  let g := Q f
  let u : EuclideanSpace ℂ α := WithLp.toLp 2 fun i => if Ω i then g i else 0
  have hu : A * ‖u‖ ^ 2 ≤ B * ‖g‖ ^ 2 := by
    have he : ‖u‖ ^ 2 = ∑ i, if Ω i then ‖g i‖ ^ 2 else 0 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      change ‖if Ω i then g i else 0‖ ^ 2 = _
      split <;> simp
    rw [he]
    exact htail _ (hq.idem f)
  have hi : ⟪f, u⟫_ℝ = ‖g‖ ^ 2 := by
    rw [show ‖g‖ ^ 2 = _ from (hq.energy' f).symm, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪f i, if Ω i then g i else 0⟫_ℝ = ⟪f i, g i⟫_ℝ
    split
    · rfl
    · next h => rw [hf i h, inner_zero_left, inner_zero_left]
  have hcs : ‖g‖ ^ 2 ≤ ‖f‖ * ‖u‖ := hi.symm.trans_le (real_inner_le_norm f u)
  have hsq := pow_le_pow_left₀ (sq_nonneg _) hcs 2
  rw [mul_pow] at hsq
  by_cases hz : g = 0
  · change A * ‖g‖ ^ 2 ≤ _
    rw [hz, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg hb (sq_nonneg _)
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hz) 2)
  calc
    _ = A * (‖g‖ ^ 2) ^ 2 := by rw [mul_assoc, sq (‖g‖ ^ 2)]
    _ ≤ A * (‖f‖ ^ 2 * ‖u‖ ^ 2) := mul_le_mul_of_nonneg_left hsq ha
    _ = ‖f‖ ^ 2 * (A * ‖u‖ ^ 2) := mul_left_comm _ _ _
    _ ≤ ‖f‖ ^ 2 * (B * ‖g‖ ^ 2) := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    _ = _ := by ring


variable {ι Γ E α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [AddCommGroup Γ]

omit [DecidableEq ι] [Fintype ι] in
lemma MaskCoordinates.restrict {P : Γ → ι → E →ₗ[ℝ] E} {M : Γ → E →ₗ[ℝ] E}
    {D T : Finset Γ} {δ : ℝ} (h : MaskCoordinates P M D δ) (ht : T ⊆ D) :
    MaskCoordinates P M T δ :=
  ⟨h.plane, h.commute, fun d hd e he => h.pair d (ht hd) e (ht he), h.isometry, h.shift⟩

variable [Fintype Γ] [DecidableEq Γ]

/- Both tail bounds for an arbitrary vector supported on the large values
of the same Fourier sum. The two moment orders need not coincide. -/
set_option maxHeartbeats 700000 in
theorem mask_tensor_dual
    {a : β → ℂ} {χ : β → AddChar Γ ℂ} {κ : AddChar Γ ℂ}
    {s : Finset α} {x : α → Γ} {j m k n : ℕ}
    {δ r ρ C H τ : ℝ} {D : Finset Γ}
    (h : MaskCoordinates (maskCoord a χ) (maskModulation ι χ κ) D δ)
    (hδ : 0 < δ) (hd : δ ≤ 1) (hr : 0 < r) {l : List ι} (hl : l.Nodup)
    (hn : 0 < n)
    (hb : (D.card : ℝ)^n * (probeFactor δ r l.length k ^ n * δ⁻¹ ^ l.length) ≤ 1/2)
    (hlo : insert 0 (maskOff s x j) ⊆ D)
    (hhi : (maskWords s m).image (maskDiff x) ⊆ D)
    (hρ : 0 < ρ) (hC : maskCount s x j 0 ≤ C)
    (hoff : ∀ d ≠ 0, ρ * maskCount s x j d ≤ C)
    (hH : 0 ≤ H)
    (hM : (𝔼 ψ : AddChar Γ ℂ, ‖∑ i ∈ s, ψ (x i)‖ ^ (2*(2*m))) ≤ H^2)
    (hτ : 0 ≤ τ) {f : MaskSpace ι β}
    (hf : ∀ w, ‖∑ i ∈ s, maskFrequency χ κ w (x i)‖ < τ → f w = 0) :
    τ ^ (2*j) * ‖maskAny (maskCoord a χ 0) l f‖ ^ 2 ≤
      (C * (1 + l.length * (1 + (s.card : ℝ) ^ (2*j) * δ) / ρ)
         + 2 * l.length * δ * (s.card : ℝ) ^ (2*j)) * ‖f‖ ^ 2 ∧
    τ ^ (2*m) * ‖maskHigh (maskCoord a χ 0) l k f‖ ^ 2 ≤
      18 * (n : ℝ)^3 * H * ‖f‖^2 := by
  let Ω := fun w : ι → β => τ ≤ ‖∑ i ∈ s, maskFrequency χ κ w (x i)‖
  have hs : ∀ w, ¬ Ω w → f w = 0 := fun w hw => hf w (lt_of_not_ge hw)
  have hC' := (mask_count_nonneg _ _ _ _).trans hC
  constructor
  · refine mask_tail_dual Ω (h.plane_any l 0) (by positivity) (by positivity) ?_ hs
    intro g hg
    exact mask_low_tail (h.restrict hlo) hδ.le l hl hg (fun w => ‖g w‖^2)
      (fun _ => sq_nonneg _) (EuclideanSpace.norm_sq_eq g).symm (maskFrequency χ κ)
      (fun d _ => mask_modulation_inner χ κ d g) hρ hC hoff hτ
  · refine mask_tail_dual Ω (h.plane_high l k 0) (by positivity) (by positivity) ?_ hs
    intro g hg
    exact mask_high_tail h hδ hd hr hl hn hb hhi hg (fun w => ‖g w‖^2)
      (fun _ => sq_nonneg _) (maskFrequency χ κ)
      (fun d _ => mask_modulation_inner χ κ d g) hH hM hτ

end
end Seven
end

