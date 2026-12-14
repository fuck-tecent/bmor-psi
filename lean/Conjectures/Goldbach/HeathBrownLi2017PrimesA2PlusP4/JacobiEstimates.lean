import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.SieveConstruction
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIISeamFinal
import Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.RoughFISpinTypeIIDispL2

/-! Finite estimates for the dyadic Jacobi line sums in the Type II dispersion argument. -/

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
noncomputable section

/-- Sum of the squared line sums, with a freely chosen set of moduli. -/
def jacobiLineEnergy (A : Finset ℕ) (B : Finset (ℤ × ℤ)) (α : ℤ × ℤ → ℂ) : ℝ :=
  ∑ d ∈ A, ∑ t ∈ Finset.range d,
    ‖∑ z ∈ B, if (d : ℤ) ∣ (z.2 - (t : ℤ) * z.1) then α z * (jacobiSym z.1 d : ℂ) else 0‖ ^ 2

/-- The choices of parameters for applying the lattice estimate at scale D. -/
structure JacobiSeamData (L D p : ℕ) where
  K : ℕ
  E : ℕ
  G : ℕ
  B : ℕ
  U : ℕ
  Δ : ℕ
  lo : ℕ
  hi : ℕ
  J : ℕ
  d₀ : ℕ
  T : ℕ
  i : ℕ
  j : ℕ
  c : ℝ
  F : ℝ
  τ : ℝ
  hL : 1 ≤ L
  hD : 1 ≤ D
  hDL : D ≤ L ^ 2
  hp : p.Prime
  hodd : Odd p
  hpL : p ^ 2 ≤ L
  hK : 1 ≤ K
  hKp : K ≤ p
  hE : 1 ≤ E
  hG : 1 ≤ G
  hGL : G ≤ L
  hB : 1 ≤ B
  hU : 1 ≤ U
  hΔ : 2 ≤ Δ
  hJ : 1 ≤ J
  hd₀ : 1 ≤ d₀
  hhi : hi ≤ 2 * L ^ 2
  hGB : G * B * B ≤ 2 * L ^ 2
  hiLog : ∀ r : ℕ, lo ≤ (G * B * B) * U * r → i ≤ Nat.log 2 r
  hjLog : Nat.log 2 hi ≤ j
  hdi : d₀ ≤ 2 * 2 ^ i
  hj : 2 ^ j ≤ hi
  hc : 0 ≤ c
  hF : 1 ≤ F
  hτ : 1 ≤ τ
  hloExp : (lo : ℝ) * Real.exp c ≤ (Δ : ℝ) / ((E : ℝ) * G * (B : ℝ) ^ 2 * D)
  hhiExp : (2 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2) / D * Real.exp c ≤ hi
  hdiv : ∀ m : ℕ, 1 ≤ m → m ≤ 2 * L ^ 2 → (m.divisors.card : ℝ) ≤ τ ∧ m.divisors.card ≤ T
  hsmall : let M := 4 * (L * K / p + 1)
           8 * M * (2 * M / J + 1) < Δ

namespace JacobiSeamData

variable {L D p : ℕ} (a : JacobiSeamData L D p)

def moduli (D p T : ℕ) := (oddSqfDyadicDiv D T).filter (fun d => ¬ p ∣ d)

def lattice (L p t : ℕ) := (boxPrimOdd L).filter fun z =>
  ¬ (p : ℤ) ∣ z.1 ∧ InCongLattice (p ^ 2) t z

def slice (L p t : ℕ) (r : ℤ × Bool) := (lattice L p t).filter fun z =>
  z.1 % 4 = r.1 ∧ (0 < z.1 ↔ r.2 = true)

def good (x y : ℤ × ℤ) := IsGoodSeamPair p a.E a.G a.B a.Δ x y

def exceptions (S : Finset (ℤ × ℤ)) :=
  (S ×ˢ S).filter fun z => z2Det z.1 z.2 ≠ 0 ∧ ¬ a.good z.1 z.2

def badLattice (p K t : ℕ) : Prop :=
  ∃ v : ℤ × ℤ, v ≠ (0, 0) ∧ InCongLattice (p ^ 2) t v ∧ z2NormSq v < ((p / K : ℕ) : ℤ) ^ 2

def weight (D d : ℕ) := Real.exp (-(Real.log ((d : ℝ) / D)) ^ 2)

def kernel (L D p : ℕ) (α : ℤ × ℤ → ℂ) (x y : ℤ × ℤ) : ℂ :=
  α x * starRingEnd ℂ (α y) *
    ∑ d ∈ (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det x y),
      (weight D d : ℂ) * (jacobiSym (x.1 * y.1) d : ℂ)

def core (S : Finset (ℤ × ℤ)) (α : ℤ × ℤ → ℂ) : ℂ :=
  ∑ x ∈ S, ∑ y ∈ S, if a.good x y then kernel L D p α x y else 0

lemma tau_det {x y : ℤ × ℤ} (hx : x ∈ boxPrimOdd L) (hy : y ∈ boxPrimOdd L)
    (hne : z2Det x y ≠ 0) :
    ((z2Det x y).natAbs.divisors.card : ℝ) ≤ a.τ :=
  (a.hdiv _ (Int.natAbs_pos.mpr hne) (z2Det_natAbs_le_of_mem_boxPrimOdd hx hy)).1

lemma kernel_le {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1)
    {x y : ℤ × ℤ} (hx : x ∈ boxPrimOdd L) (hy : y ∈ boxPrimOdd L) :
    ‖kernel L D p α x y‖ ≤ if z2Det x y = 0 then 10 * (D : ℝ) else a.τ := by
  let A := (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d ∧ (d : ℤ) ∣ z2Det x y)
  have hw (d : ℕ) : 0 ≤ weight D d := (Real.exp_pos _).le
  have hm : ‖α x * starRingEnd ℂ (α y)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hα x)).trans (hα y)
  unfold kernel
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) hm).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ d ∈ A, weight D d := Finset.sum_le_sum fun d _ => by
      rw [norm_mul, Complex.norm_of_nonneg (hw d)]
      exact mul_le_of_le_one_right (hw d) (norm_jacobiSym_complex_le_one _ _)
    _ ≤ _ := by
      split_ifs with h
      · exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun d _ _ => hw d)).trans (sum_oddSqf_exp_neg_log_sq_le a.hD)
      · have hsub : A ⊆ (z2Det x y).natAbs.divisors := fun d hd =>
          Nat.mem_divisors.mpr ⟨Int.natCast_dvd.mp (Finset.mem_filter.mp hd).2.2,
            Int.natAbs_ne_zero.mpr h⟩
        calc
          _ ≤ ∑ _d ∈ A, (1 : ℝ) := Finset.sum_le_sum fun d _ =>
            Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
          _ = (A.card : ℝ) := by simp
          _ ≤ ((z2Det x y).natAbs.divisors.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ ≤ _ := a.tau_det hx hy h

lemma energy_le_kernel {S : Finset (ℤ × ℤ)} (hS : S ⊆ boxPrimOdd L) (α : ℤ × ℤ → ℂ) :
    jacobiLineEnergy (moduli D p a.T) S α ≤ 2 * ‖∑ x ∈ S, ∑ y ∈ S, kernel L D p α x y‖ := by
  let A := (oddSqf (2 * L ^ 2)).filter (fun d => ¬ p ∣ d)
  let e (d : ℕ) := ∑ t ∈ Finset.range d,
    ‖∑ z ∈ S, if (d : ℤ) ∣ (z.2 - (t : ℤ) * z.1) then α z * (jacobiSym z.1 d : ℂ) else 0‖ ^ 2
  have hnn : 0 ≤ ∑ d ∈ A, weight D d * e d :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Real.exp_pos _).le
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine (seam_good_t0_gaussian_upper (p := p) (T_τ := a.T) a.hD
    (Nat.mul_le_mul_left 2 a.hDL) hS α).trans_eq ?_
  change 2 * (∑ d ∈ A, weight D d * e d) = _
  rw [← Complex.norm_of_nonneg hnn, Complex.ofReal_sum]
  congr 2
  calc
    _ = ∑ d ∈ A, ∑ x ∈ S, ∑ y ∈ S, if (d : ℤ) ∣ z2Det x y then
          α x * starRingEnd ℂ (α y) * ((weight D d : ℂ) * (jacobiSym (x.1 * y.1) d : ℂ)) else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd1 := (mem_oddSqf_iff.mp (Finset.mem_filter.mp hd).1).1
      rw [Complex.ofReal_mul, show (e d : ℂ) = _ from jacobi_line_l2_eq_pair_sum hd1 S α]
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      split_ifs <;> ring
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      unfold kernel
      rw [← Finset.sum_filter, Finset.mul_sum]
      simp only [A, Finset.filter_filter]

lemma energy_le_core {S : Finset (ℤ × ℤ)} (hS : S ⊆ boxPrimOdd L)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    jacobiLineEnergy (moduli D p a.T) S α ≤
      2 * (‖a.core S α‖ + 20 * D * S.card + a.τ * (a.exceptions S).card) := by
  let P := S ×ˢ S
  let f (z : (ℤ × ℤ) × (ℤ × ℤ)) := kernel L D p α z.1 z.2
  have heq : (∑ x ∈ S, ∑ y ∈ S, kernel L D p α x y) =
      a.core S α + ∑ z ∈ P, (if z2Det z.1 z.2 = 0 then f z else 0) +
      ∑ z ∈ a.exceptions S, f z := by
    simp only [core, exceptions, Finset.sum_filter, P, Finset.sum_product,
      ← Finset.sum_add_distrib, f]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : a.good x y
    · simp [h, show z2Det x y ≠ 0 from h.1]
    · by_cases h0 : z2Det x y = 0 <;> simp [h, h0]
  have hd : ‖∑ z ∈ P, (if z2Det z.1 z.2 = 0 then f z else 0)‖ ≤ 20 * D * S.card := by
    rw [← Finset.sum_filter]
    let V := P.filter fun z => z2Det z.1 z.2 = 0
    have hc : (V.card : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast card_collinear_boxPrimOdd_le hS
    calc
      _ ≤ ∑ _z ∈ V, 10 * (D : ℝ) := (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => by
        obtain ⟨hm, hdet⟩ := Finset.mem_filter.mp hz
        obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hm
        exact (a.kernel_le hα (hS h₁) (hS h₂)).trans_eq (ite_eq_left hdet))
      _ = (V.card : ℝ) * (10 * D) := by simp
      _ ≤ 2 * (S.card : ℝ) * (10 * D) := by gcongr
      _ = _ := by ring
  have hb : ‖∑ z ∈ a.exceptions S, f z‖ ≤ a.τ * (a.exceptions S).card := by
    calc
      _ ≤ ∑ _z ∈ a.exceptions S, a.τ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun z hz => by
        obtain ⟨hm, hdet, _⟩ := Finset.mem_filter.mp hz
        obtain ⟨h₁, h₂⟩ := Finset.mem_product.mp hm
        exact (a.kernel_le hα (hS h₁) (hS h₂)).trans_eq (ite_eq_right hdet))
      _ = _ := by simp [mul_comm]
  refine (a.energy_le_kernel hS α).trans ?_
  rw [heq]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add le_rfl hd)) hb)) (by norm_num)

def Uniform (C ε : ℝ) : Prop :=
  ∀ N R : ℕ, 1 ≤ N → 1 ≤ R → ∀ g ≤ 2 * R, ∀ m ≤ N,
    QuadSieveBound m g (C * ((m : ℝ) + g) * (((N : ℝ) * (2 * R)) ^ ε))

def qlsCost (C ε : ℝ) : ℝ :=
  let M := 4 * (L * a.K / p + 1)
  let f := 2 * M + 2
  8 * (a.T : ℝ) * ((2 / (a.d₀ : ℝ)) * ((f : ℝ) + 12 * a.hi) ^ 2 +
    48 * (a.hi : ℝ) * ((f : ℝ) + 12 * a.hi)) +
  4 * ((f : ℝ) + (a.d₀ : ℝ) ^ 6 / (4 * f)) * ((a.T : ℝ) / (2 : ℝ) ^ a.i) *
    ((a.d₀ : ℝ) + 4 * C * (((M : ℝ) * (2 * a.hi)) ^ ε) *
      (4 * (a.d₀ : ℝ) * M + ((Nat.log 2 M + 1 : ℕ) : ℝ) * Real.sqrt M * (2 * a.hi)))

def badCost : ℝ := 2 * ((a.j + 1 : ℕ) : ℝ) * a.τ ^ 9

def mainCost (C ε n : ℝ) : ℝ :=
  let M := 4 * (L * a.K / p + 1)
  let s := 2 * M / a.J + 1
  4 * n * a.τ ^ 4 + Real.exp (-a.c ^ 2) * a.τ ^ 4 * n ^ 2 +
    162 * (M : ℝ) ^ 4 / a.U * a.τ ^ 4 +
    (2 * ((Nat.log 2 a.E + 1 : ℕ) : ℝ) * ((a.j + 1 : ℕ) : ℝ) *
      (a.G : ℝ) ^ 2 * (a.B : ℝ) ^ 2 * a.U * a.τ ^ 2) *
    ((2 * a.F) * a.qlsCost C ε * (a.J : ℝ) ^ 2 * n) +
    (4 * Real.exp (-(a.F ^ 2) / 4) + 8 * a.F ^ 2 * (M : ℝ) * s / ((a.Δ / 2 : ℕ) : ℝ)) *
      (a.badCost * n ^ 2)

def capacity (L p : ℕ) : ℝ := 50 * (L : ℝ) ^ 2 / (p : ℝ) ^ 2

def fixedCost (C ε : ℝ) : ℝ := 2 * (a.mainCost C ε (capacity L p) + 20 * D * capacity L p)

def exceptionCost : ℝ := 2 * (a.badCost + a.τ)

lemma badCost_nonneg : 0 ≤ a.badCost := by
  have := a.hτ
  unfold badCost
  positivity

lemma fixedCost_nonneg {C : ℝ} (hC : 0 < C) (ε : ℝ) : 0 ≤ a.fixedCost C ε := by
  have := a.hF
  have ht := a.hτ
  have hb := a.badCost_nonneg
  unfold fixedCost mainCost qlsCost capacity
  dsimp only
  positivity

lemma exceptionCost_nonneg : 0 ≤ a.exceptionCost := by
  have := a.hτ
  have hb := a.badCost_nonneg
  unfold exceptionCost
  positivity

lemma slice_sub (L p t : ℕ) (r : ℤ × Bool) : slice L p t r ⊆ boxPrimOdd L :=
  (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)

include a in
lemma slice_card (t : ℕ) (r : ℤ × Bool) : ((slice L p t r).card : ℝ) ≤ capacity L p := by
  have hsub : slice L p t r ⊆
      (Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)).filter
        (InCongLattice (p ^ 2) t) := by
    intro z hz
    have hz₀ := Finset.mem_filter.mp (Finset.mem_filter.mp hz).1
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz₀.1).1, hz₀.2.2⟩
  have h := card_congLattice_box_le (Nat.one_le_pow 2 p a.hp.pos) a.hpL t
  push_cast at h
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card hsub)) h

set_option maxHeartbeats 1000000 in
lemma slice_core_bound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hu : Uniform C ε)
    {t : ℕ} (ht : ¬ badLattice p a.K t) (r : ℤ × Bool)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    let S := slice L p t r
    ‖a.core S α‖ ≤ a.mainCost C ε S.card + a.badCost * (a.exceptions S).card := by
  have hh := seam_good_t0_slice_qls_bound hC hε
    (fun {N R T d} hN hR hd hdr β => primal_jacobi_line_l2_qls (T_τ := T)
      hR hd hdr hC.le (by positivity) (hu N R hN hR) β)
    a.hL a.hD a.hp a.hodd a.hK a.hKp a.hE a.hG a.hB a.hU a.hΔ a.hJ a.hd₀
    a.hhi a.hGB a.hiLog a.hjLog a.hdi a.hj a.hc a.hF a.hτ a.hloExp a.hhiExp a.hdiv
    (t₀ := t) (fun v hv hvL => le_of_not_gt fun h => ht ⟨v, hv, hvL, h⟩)
    a.hsmall r.1 r.2 α hα
  dsimp only at hh ⊢
  simp only [slice, lattice, Finset.filter_filter, and_assoc, core, good, kernel, weight, exceptions,
    mainCost, badCost, qlsCost] at hh ⊢
  exact hh.trans_eq (by ac_rfl)

lemma slice_energy_bound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hu : Uniform C ε)
    {t : ℕ} (ht : ¬ badLattice p a.K t) (r : ℤ × Bool)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    let S := slice L p t r
    jacobiLineEnergy (moduli D p a.T) S α ≤
      a.fixedCost C ε + a.exceptionCost * (a.exceptions S).card := by
  let S := slice L p t r
  have hcap := a.slice_card t r
  have hmc : a.mainCost C ε S.card ≤ a.mainCost C ε (capacity L p) := by
    have := a.hF
    have hτ := a.hτ
    have hb := a.badCost_nonneg
    have hq : 0 ≤ a.qlsCost C ε := by unfold qlsCost; dsimp only; positivity
    unfold mainCost
    dsimp only
    gcongr
  have hc := (a.slice_core_bound hC hε hu ht r hα).trans (add_le_add hmc le_rfl)
  refine (a.energy_le_core (slice_sub L p t r) hα).trans ?_
  have hd := mul_le_mul_of_nonneg_left hcap (show (0 : ℝ) ≤ 20 * D by positivity)
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hc hd)
    (le_refl (a.τ * (a.exceptions S).card))) (by norm_num : (0 : ℝ) ≤ 2)).trans_eq ?_
  unfold fixedCost exceptionCost
  dsimp only [S]
  ring

def allBadCost : ℝ :=
  240 * (L : ℝ) ^ 4 / (p : ℝ) ^ 3 +
  120 * (L : ℝ) ^ 2 * a.Δ +
  432 * (L : ℝ) ^ 4 / ((a.G : ℝ) * (p : ℝ) ^ 2) +
  240 * (L : ℝ) ^ 4 / ((a.E : ℝ) * (p : ℝ) ^ 2) +
  480 * (L : ℝ) ^ 4 / ((a.B : ℝ) * (p : ℝ) ^ 2)

lemma sum_exception_card {I : Finset ℕ} (hI : I ⊆ Finset.range (p ^ 2)) (r : ℤ × Bool) :
    (∑ t ∈ I, ((a.exceptions (slice L p t r)).card : ℝ)) ≤ a.allBadCost := by
  let V := fun t => a.exceptions (slice L p t r)
  have hm {t : ℕ} {x : ℤ × ℤ} (h : x ∈ slice L p t r) :
      x ∈ boxPrimOdd L ∧ ¬ (p : ℤ) ∣ x.1 ∧ InCongLattice (p ^ 2) t x :=
    Finset.mem_filter.mp (Finset.mem_filter.mp h).1
  have hdis : Set.PairwiseDisjoint (↑I : Set ℕ) V := by
    intro t ht u hu hne
    refine Finset.disjoint_left.mpr fun z hz hz' => hne ?_
    have h₁ := hm (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
    have h₂ := hm (Finset.mem_product.mp (Finset.mem_filter.mp hz').1).1
    exact (existsUnique_t0_mod_prime_sq (b := z.1.2) a.hp h₁.2.1).unique
      ⟨hI ht, h₁.2.2⟩ ⟨hI hu, h₂.2.2⟩
  rw [← Nat.cast_sum, ← Finset.card_biUnion hdis]
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card ?_)) (seam_bad_pairs_all_t0_bound
    a.hL a.hp a.hpL a.hE a.hG a.hGL a.hB (by have := a.hΔ; omega))
  intro z hz
  obtain ⟨t, _, h⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨hzS, hne, hbad⟩ := Finset.mem_filter.mp h
  obtain ⟨hx, h₁, hxL⟩ := hm (Finset.mem_product.mp hzS).1
  obtain ⟨hy, h₂, hyL⟩ := hm (Finset.mem_product.mp hzS).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, h₁, h₂, ?_, hne, hbad⟩
  unfold InCongLattice at hxL hyL
  rw [show z2Det z.1 z.2 = z.1.1 * (z.2.2 - (t : ℤ) * z.2.1) -
      z.2.1 * (z.1.2 - (t : ℤ) * z.1.1) by unfold z2Det; ring]
  exact dvd_sub (dvd_mul_of_dvd_right hyL _) (dvd_mul_of_dvd_right hxL _)

def classes : Finset (ℤ × Bool) := Finset.Ico 0 4 ×ˢ Finset.univ

lemma classes_card : classes.card = 8 := by
  simp [classes, Int.card_Ico]

lemma lines_le_slices (L p t : ℕ) (A : Finset ℕ) (α : ℤ × ℤ → ℂ) :
    jacobiLineEnergy A (lattice L p t) α ≤
      8 * ∑ r ∈ classes, jacobiLineEnergy A (slice L p t r) α := by
  have hsplit (f : ℤ × ℤ → ℂ) :
      ‖∑ z ∈ lattice L p t, f z‖ ^ 2 ≤ 8 * ∑ r ∈ classes, ‖∑ z ∈ slice L p t r, f z‖ ^ 2 := by
    let k (z : ℤ × ℤ) : ℤ × Bool := (z.1 % 4, decide (0 < z.1))
    have hk : ∀ z ∈ lattice L p t, k z ∈ classes := by
      intro z _
      exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by norm_num),
        Int.emod_lt_of_pos _ (by norm_num)⟩, Finset.mem_univ _⟩
    have hs (r : ℤ × Bool) : (lattice L p t).filter (fun z => k z = r) = slice L p t r := by
      ext z
      cases r with
      | mk c s => cases s <;> simp [k, slice]
    rw [← Finset.sum_fiberwise_of_maps_to hk f]
    simp_rw [hs]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa only [one_mul, one_pow, Finset.sum_const, classes_card, nsmul_eq_mul, mul_one,
        Nat.cast_ofNat] using Finset.sum_mul_sq_le_sq_mul_sq classes (fun _ => (1 : ℝ))
          (fun r => ‖∑ z ∈ slice L p t r, f z‖)
  unfold jacobiLineEnergy
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun d _ => ?_
  conv_rhs => rw [Finset.sum_comm, Finset.mul_sum]
  exact Finset.sum_le_sum fun u _ => hsplit (fun z =>
    if (d : ℤ) ∣ (z.2 - (u : ℤ) * z.1) then α z * (jacobiSym z.1 d : ℂ) else 0)

def goodLatticeCost (C ε : ℝ) : ℝ :=
  64 * ((p : ℝ) ^ 2 * a.fixedCost C ε + a.exceptionCost * a.allBadCost)

lemma good_lattices_bound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hu : Uniform C ε)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    (∑ t ∈ (Finset.range (p ^ 2)).filter (fun t => ¬ badLattice p a.K t),
      jacobiLineEnergy (moduli D p a.T) (lattice L p t) α) ≤ a.goodLatticeCost C ε := by
  let I := (Finset.range (p ^ 2)).filter (fun t => ¬ badLattice p a.K t)
  have hI : I ⊆ Finset.range (p ^ 2) := Finset.filter_subset _ _
  have hc : (I.card : ℝ) ≤ (p : ℝ) ^ 2 := by
    exact_mod_cast (Finset.card_le_card hI).trans_eq (Finset.card_range _)
  have he (r : ℤ × Bool) :
      (∑ t ∈ I, jacobiLineEnergy (moduli D p a.T) (slice L p t r) α) ≤
        (p : ℝ) ^ 2 * a.fixedCost C ε + a.exceptionCost * a.allBadCost := by
    refine (Finset.sum_le_sum fun t ht =>
      a.slice_energy_bound hC hε hu (Finset.mem_filter.mp ht).2 r hα).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_right hc (a.fixedCost_nonneg hC ε))
      (mul_le_mul_of_nonneg_left (a.sum_exception_card hI r) a.exceptionCost_nonneg)
  refine (Finset.sum_le_sum fun t _ => lines_le_slices L p t (moduli D p a.T) α).trans ?_
  rw [← Finset.mul_sum, Finset.sum_comm]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => he r) (by norm_num : (0 : ℝ) ≤ 8)).trans_eq ?_
  rw [Finset.sum_const, classes_card, nsmul_eq_mul]
  unfold goodLatticeCost
  push_cast
  ring

def badLatticeCost : ℝ :=
  1800 * (L : ℝ) ^ 2 * D * (p : ℝ) ^ 2 / (a.K : ℝ) ^ 2 +
  22500 * (L : ℝ) ^ 4 * a.τ / (a.K : ℝ) ^ 2

lemma lattices_bound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hu : Uniform C ε)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    (p : ℝ) ^ 2 * (∑ t ∈ Finset.range (p ^ 2),
      jacobiLineEnergy (moduli D p a.T) (lattice L p t) α) ≤
      a.badLatticeCost + (p : ℝ) ^ 2 * a.goodLatticeCost C ε := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (badLattice p a.K), mul_add]
  have hτ : 0 ≤ a.τ := le_trans zero_le_one a.hτ
  exact add_le_add (seam_bad_t0_total_bound (T_τ := a.T) a.hL a.hD a.hp a.hpL a.hK a.hKp hτ
    (fun _ hx _ hy h => a.tau_det hx hy h) α hα)
    (mul_le_mul_of_nonneg_left (a.good_lattices_bound hC hε hu hα) (sq_nonneg _))

def remainderCost : ℝ :=
  36 * (L : ℝ) ^ 2 * D + 240 * (L : ℝ) ^ 4 * a.τ / p

def totalCost (C ε : ℝ) : ℝ :=
  3 * a.remainderCost + 2 * (a.badLatticeCost + (p : ℝ) ^ 2 * a.goodLatticeCost C ε)

lemma remainder_bound {A : Finset ℕ} (hA : A ⊆ oddSqfDyadicDiv D a.T)
    {S : Finset (ℤ × ℤ)} (hS : S ⊆ boxPrimOdd L)
    (hdiv : ∀ d ∈ A, ∀ x ∈ S, ∀ y ∈ S, (d : ℤ) ∣ z2Det x y → (p : ℤ) ∣ z2Det x y)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    jacobiLineEnergy A S α ≤ a.remainderCost := by
  refine seam_l2_subset_dvd_bound a.hL a.hD a.hp.pos (le_trans zero_le_one a.hτ) ?_ hS
    hdiv (fun _ hx _ hy h => a.tau_det (hS hx) (hS hy) h) α hα
  intro d hd
  have hh := mem_oddSqf_iff.mp (Finset.mem_filter.mp (hA hd)).1
  exact ⟨hh.1, hh.2.1.trans (Nat.sub_le _ _)⟩

include a in
lemma enlarge (A : Finset ℕ) (α : ℤ × ℤ → ℂ) :
    jacobiLineEnergy A (boxPrimOdd L) α ≤
      2 * jacobiLineEnergy A ((boxPrimOdd L).filter fun z => (p : ℤ) ∣ z.1) α +
      2 * (p : ℝ) ^ 2 * ∑ t ∈ Finset.range (p ^ 2), jacobiLineEnergy A (lattice L p t) α := by
  unfold jacobiLineEnergy
  conv_rhs => rhs; rhs; rw [Finset.sum_comm]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun d _ => ?_
  simpa only [lattice, Finset.filter_filter, Nat.cast_pow] using
    enlarging_moduli_single_d_le (d := d) a.hp (boxPrimOdd L) α

lemma total_bound {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hu : Uniform C ε)
    {α : ℤ × ℤ → ℂ} (hα : ∀ z, ‖α z‖ ≤ 1) :
    jacobiLineEnergy (oddSqfDyadicDiv D a.T) (boxPrimOdd L) α ≤ a.totalCost C ε := by
  let A := oddSqfDyadicDiv D a.T
  let B := boxPrimOdd L
  have hd : jacobiLineEnergy (A.filter fun d => p ∣ d) B α ≤ a.remainderCost :=
    a.remainder_bound (Finset.filter_subset _ _) (Finset.Subset.refl B)
      (fun _ hd _ _ _ _ h => dvd_trans (Int.natCast_dvd_natCast.mpr (Finset.mem_filter.mp hd).2) h) hα
  have hx : jacobiLineEnergy (moduli D p a.T) (B.filter fun z => (p : ℤ) ∣ z.1) α ≤ a.remainderCost :=
    a.remainder_bound (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun _ _ _ hx _ hy _ => dvd_sub (dvd_mul_of_dvd_left (Finset.mem_filter.mp hx).2 _)
        (dvd_mul_of_dvd_right (Finset.mem_filter.mp hy).2 _)) hα
  have hen := a.enlarge (moduli D p a.T) α
  have hl := a.lattices_bound hC hε hu hα
  rw [mul_assoc 2 ((p : ℝ) ^ 2)] at hen
  have hres := hen.trans (add_le_add (mul_le_mul_of_nonneg_left hx (by norm_num))
    (mul_le_mul_of_nonneg_left hl (by norm_num)))
  unfold jacobiLineEnergy
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun d => p ∣ d)]
  refine (add_le_add hd hres).trans_eq ?_
  unfold totalCost
  ring

end JacobiSeamData

/-- Uniform dyadic estimate for arbitrary bounded coefficients on primitive odd points.
The constant is independent of the scale, auxiliary parameters and subset of moduli. -/
theorem primal_jacobi_line_l2_seam_HBLi {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {L D p : ℕ} (a : JacobiSeamData L D p)
      (A : Finset ℕ), A ⊆ oddSqfDyadicDiv D a.T → ∀ α : ℤ × ℤ → ℂ, (∀ z, ‖α z‖ ≤ 1) →
      jacobiLineEnergy A (boxPrimOdd L) α ≤ a.totalCost C ε := by
  obtain ⟨C, hC, hu⟩ := heath_brown_quad_large_sieve_uniform_box hε
  refine ⟨C, hC, fun {L D p} a _ hA _ hα => le_trans ?_ (a.total_bound hC hε hu hα)⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _

namespace WeightedJacobi

/-- Averaging over a sign change removes all interactions between a set and
its complement. Iterate this to impose any finite family of equivalences. -/
lemma restrict_pairs {ι κ : Type} (S : Finset ι) (P : κ → ι → Prop)
    (K : ι → ι → ℝ) {W : ℝ}
    (h : ∀ α : ι → ℝ, (∀ x, |α x| ≤ 1) →
      |∑ x ∈ S, ∑ y ∈ S, α x * α y * K x y| ≤ W)
    (T : Finset κ) (α : ι → ℝ) (hα : ∀ x, |α x| ≤ 1) :
    |∑ x ∈ S, ∑ y ∈ S, if ∀ k ∈ T, (P k x ↔ P k y) then α x * α y * K x y else 0| ≤ W := by
  induction T using Finset.induction_on generalizing α with
  | empty => simpa using h α hα
  | @insert k T _ ih =>
    let β := fun x => if P k x then α x else -α x
    have hβ (x) : |β x| ≤ 1 := by dsimp [β]; split <;> simpa using hα x
    let f (b : ι → ℝ) (x y : ι) := if ∀ j ∈ T, (P j x ↔ P j y) then b x * b y * K x y else 0
    have he (x y) :
        (if ∀ j ∈ insert k T, (P j x ↔ P j y) then α x * α y * K x y else 0) =
          (f α x y + f β x y) / 2 := by
      simp only [Finset.forall_mem_insert, f, β]
      by_cases hx : P k x <;> by_cases hy : P k y <;> simp [hx, hy] <;> split_ifs <;> ring
    simp_rw [he, ← Finset.sum_div, Finset.sum_add_distrib]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr ((abs_add_le _ _).trans ?_)
    exact (add_le_add (ih α hα) (ih β hβ)).trans_eq (by ring)

def lineKernel (A : Finset ℕ) (x y : ℤ × ℤ) : ℝ :=
  ∑ d ∈ A, if (d : ℤ) ∣ z2Det x y then (jacobiSym (x.1 * y.1) d : ℝ) else 0

lemma lineKernel_eq_energy {A : Finset ℕ} (hA : ∀ d ∈ A, 1 ≤ d)
    (S : Finset (ℤ × ℤ)) (α : ℤ × ℤ → ℝ) :
    (∑ x ∈ S, ∑ y ∈ S, α x * α y * lineKernel A x y) =
      jacobiLineEnergy A S (fun x => α x) := by
  apply Complex.ofReal_injective
  unfold jacobiLineEnergy lineKernel
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, apply_ite Complex.ofReal,
    Complex.ofReal_intCast, Complex.ofReal_zero, Finset.mul_sum]
  symm
  calc
    _ = ∑ d ∈ A, ∑ x ∈ S, ∑ y ∈ S, if (d : ℤ) ∣ z2Det x y then
        (α x : ℂ) * α y * (jacobiSym (x.1 * y.1) d : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun d hd => ?_
      simpa only [Complex.conj_ofReal, Complex.ofReal_sum] using
        jacobi_line_l2_eq_pair_sum (hA d hd) S (fun z => α z)
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun d _ => ?_
      split_ifs <;> simp

def detKernel (g : ℕ) (A : Finset ℕ) (x y : ℤ × ℤ) : ℝ :=
  if z2Det x y ≠ 0 ∧ (g : ℤ) ∣ z2Det x y then lineKernel A x y else 0

lemma restrict_det (S : Finset (ℤ × ℤ)) (hprim : ∀ x ∈ S, Int.gcd x.1 x.2 = 1)
    (K : (ℤ × ℤ) → (ℤ × ℤ) → ℝ) {W : ℝ}
    (hb : ∀ β : ℤ × ℤ → ℝ, (∀ x, |β x| ≤ 1) → |∑ x ∈ S, ∑ y ∈ S, β x * β y * K x y| ≤ W)
    (g : ℕ) (α : ℤ × ℤ → ℝ) (hα : ∀ x, |α x| ≤ 1) :
    |∑ x ∈ S, ∑ y ∈ S, if (g : ℤ) ∣ z2Det x y then α x * α y * K x y else 0| ≤ W := by
  let P := fun k x => (g : ℤ) ∣ z2Det k x
  have hP (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
      (∀ k ∈ S, P k x ↔ P k y) ↔ (g : ℤ) ∣ z2Det x y := by as_aux_lemma =>
    constructor
    · exact fun hh => (hh x hx).mp (by simp [P, z2Det, mul_comm])
    · intro hxy k _
      have hyx : (g : ℤ) ∣ z2Det y x := by
        rw [show z2Det y x = -z2Det x y by unfold z2Det; ring]
        exact dvd_neg.mpr hxy
      exact ⟨fun hk => z2Det_dvd_trans_of_prim (hprim x hx) hk hxy,
        fun hk => z2Det_dvd_trans_of_prim (hprim y hy) hk hyx⟩
  refine le_trans (le_of_eq ?_) (restrict_pairs S P K hb S α hα)
  congr 1
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  simp only [hP x hx y hy]

set_option maxHeartbeats 600000 in
lemma det_bound {L : ℕ} {A : Finset ℕ} {W : ℝ}
    (hA : ∀ d ∈ A, 1 ≤ d)
    (h : ∀ α : ℤ × ℤ → ℂ, (∀ x, ‖α x‖ ≤ 1) → jacobiLineEnergy A (boxPrimOdd L) α ≤ W)
    (g : ℕ) (α : ℤ × ℤ → ℝ) (hα : ∀ x, |α x| ≤ 1) :
    |∑ x ∈ boxPrimOdd L, ∑ y ∈ boxPrimOdd L, α x * α y * detKernel g A x y| ≤
      W + 2 * ((boxPrimOdd L).card : ℝ) * A.card := by
  let S := boxPrimOdd L
  have hb : ∀ β : ℤ × ℤ → ℝ, (∀ x, |β x| ≤ 1) →
      |∑ x ∈ S, ∑ y ∈ S, β x * β y * lineKernel A x y| ≤ W := by
    intro β hβ
    rw [lineKernel_eq_energy hA, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact h _ (fun x => by simpa using hβ x)
  let f := fun x y => α x * α y * lineKernel A x y
  let V := (S ×ˢ S).filter fun z => z2Det z.1 z.2 = 0
  have hc : |∑ z ∈ V, f z.1 z.2| ≤ 2 * (S.card : ℝ) * A.card := by
    have hvc : (V.card : ℝ) ≤ 2 * (S.card : ℝ) := by
      exact_mod_cast card_collinear_boxPrimOdd_le (L := L) (Finset.Subset.refl S)
    calc
      _ ≤ ∑ _z ∈ V, (A.card : ℝ) := (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun z _ => by
            dsimp only [f]
            rw [abs_mul, abs_mul]
            refine (mul_le_of_le_one_left (abs_nonneg _)
              ((mul_le_of_le_one_left (abs_nonneg _) (hα _)).trans (hα _))).trans ?_
            unfold lineKernel
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            calc
              _ ≤ ∑ _d ∈ A, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
                split
                · rcases jacobiSym.trichotomy (z.1.1 * z.2.1) d with h | h | h <;> rw [h] <;> norm_num
                · norm_num
              _ = _ := by simp)
      _ = (V.card : ℝ) * A.card := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hvc (Nat.cast_nonneg _)
  have heq : (∑ x ∈ S, ∑ y ∈ S, α x * α y * detKernel g A x y) =
      (∑ x ∈ S, ∑ y ∈ S, if (g : ℤ) ∣ z2Det x y then f x y else 0) -
      ∑ z ∈ V, f z.1 z.2 := by
    simp only [V, Finset.sum_filter, Finset.sum_product, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
    by_cases hd : z2Det x y = 0
    · simp [detKernel, hd]
    · simp [detKernel, hd, f, mul_ite]
  change |∑ x ∈ S, ∑ y ∈ S, α x * α y * detKernel g A x y| ≤ _
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add
    (restrict_det S (fun _ hx => (Finset.mem_filter.mp hx).2.1) _ hb g α hα) hc)

end WeightedJacobi

open WeightedJacobi in
/-- Imposing the common projective class modulo g incurs no factor depending on g. -/
theorem seam_dyadic_bilinear_offdiag_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {L D p : ℕ} (a : JacobiSeamData L D p)
      (A : Finset ℕ), A ⊆ oddSqfDyadicDiv D a.T →
      ∀ (g : ℕ) (α : ℤ × ℤ → ℝ), (∀ z, |α z| ≤ 1) →
      |∑ x ∈ boxPrimOdd L, ∑ y ∈ boxPrimOdd L, α x * α y * detKernel g A x y| ≤
        a.totalCost C ε + 2 * ((boxPrimOdd L).card : ℝ) * A.card := by
  obtain ⟨C, hC, h⟩ := primal_jacobi_line_l2_seam_HBLi hε
  exact ⟨C, hC, fun a A hA => det_bound (fun _ hd =>
    (mem_oddSqf_iff.mp (Finset.mem_filter.mp (hA hd)).1).1) (h a A hA)⟩

namespace WeightedJacobi

def point (w : GaussianInt) : ℤ × ℤ := (w.re, w.im)

lemma point_injective : Function.Injective point := by
  intro w v h
  exact Zsqrtd.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

lemma point_mem {L M : ℕ} (hL : Nat.sqrt (2 * M) ≤ L) {w : GaussianInt}
    (hw : w ∈ primaryPrimitiveSet M) : point w ∈ boxPrimOdd L := by
  obtain ⟨_, hn, hp, hpr⟩ := mem_primaryPrimitiveSet_iff.mp hw
  rw [gnorm_eq] at hn
  have h₁ : w.re.natAbs ≤ L := by
    refine le_trans (Nat.le_sqrt.mpr ?_) hL
    have hh : (w.re.natAbs : ℤ) * w.re.natAbs ≤ 2 * (M : ℤ) := by
      rw [← sq, Int.natAbs_sq]; nlinarith [sq_nonneg w.im]
    exact_mod_cast hh
  have h₂ : w.im.natAbs ≤ L := by
    refine le_trans (Nat.le_sqrt.mpr ?_) hL
    have hh : (w.im.natAbs : ℤ) * w.im.natAbs ≤ 2 * (M : ℤ) := by
      rw [← sq, Int.natAbs_sq]; nlinarith [sq_nonneg w.re]
    exact_mod_cast hh
  refine Finset.mem_filter.mpr ⟨?_, hpr, ?_⟩
  · simp only [point, Finset.mem_product, Finset.mem_Icc]
    omega
  · rw [Nat.odd_iff]
    have := hp.1
    dsimp only [point]
    omega

lemma primary_bound {L M g : ℕ} {A : Finset ℕ} {W : ℝ} (hL : Nat.sqrt (2 * M) ≤ L)
    (h : ∀ α : ℤ × ℤ → ℝ, (∀ x, |α x| ≤ 1) →
      |∑ x ∈ boxPrimOdd L, ∑ y ∈ boxPrimOdd L, α x * α y * detKernel g A x y| ≤ W)
    (β : GaussianInt → ℝ) (hβ : ∀ w, |β w| ≤ 1) :
    |∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ primaryPrimitiveSet M,
      β x * β y * detKernel g A (point x) (point y)| ≤ W := by
  let S := (primaryPrimitiveSet M).image point
  let b := fun x : ℤ × ℤ => if x ∈ S then β ⟨x.1, x.2⟩ else 0
  have hb (x) : |b x| ≤ 1 := by
    dsimp [b]
    split
    · exact hβ _
    · norm_num
  have hsub : S ⊆ boxPrimOdd L := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact point_mem hL hu
  have hb' (x) (hx : x ∈ primaryPrimitiveSet M) : b (point x) = β x :=
    ite_eq_left (Finset.mem_image_of_mem point hx)
  let f := fun x y => b x * b y * detKernel g A x y
  refine le_trans (le_of_eq ?_) (h b hb)
  congr 1
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, f x y := by
      unfold S
      rw [Finset.sum_image point_injective.injOn]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.sum_image point_injective.injOn]
      exact Finset.sum_congr rfl fun y hy => by simp only [f, hb' x hx, hb' y hy]
    _ = _ := by
      refine (Finset.sum_subset hsub ?_).trans ?_
      · intro x _ hx
        simp [f, b, hx]
      · exact Finset.sum_congr rfl fun x _ => Finset.sum_subset hsub fun y _ hy =>
          by simp [f, b, hy]

def factor (X z₀ H : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) (x : GaussianInt) : ℝ :=
  α x.norm.natAbs * boxDensityF X z₀ H x z

lemma factor_le {X z₀ H M : ℕ} (hX : 100000 ≤ X) {α : ℕ → ℝ}
    (hα : TypeIIAlphaSpec X M α) (z : ℝ × ℝ) (x : GaussianInt) :
    |(boxP1 X : ℝ) * factor X z₀ H α z x| ≤ 1 := by
  have hp : (0 : ℝ) < boxP1 X := by exact_mod_cast (show 0 < boxP1 X by have := (box_params_ge hX).1; omega)
  unfold factor
  rw [abs_mul, abs_mul, abs_of_pos hp, abs_of_nonneg (boxDensityF_nonneg _ _ _ _ _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (boxDensityF_nonneg _ _ _ _ _)
    (typeIIAlphaSpec_abs_le_one hα _)) hp.le).trans ?_
  rw [mul_comm]
  exact (le_div_iff₀ hp).mp (boxDensityF_le hX x z)

def weightedBlock (X z₀ H M g : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ)
    (b : GaussianInt → ℝ) (A : Finset ℕ) : ℝ :=
  ∑ x ∈ primaryPrimitiveSet M, ∑ y ∈ primaryPrimitiveSet M,
    factor X z₀ H α z x * factor X z₀ H α z y * dispC8 x y *
      (b x * b y * detKernel g A (point x) (point y))

lemma weighted_bound {X z₀ H M g L : ℕ} {α : ℕ → ℝ} {A : Finset ℕ} {W : ℝ}
    (hX : 100000 ≤ X) (hα : TypeIIAlphaSpec X M α) (hL : Nat.sqrt (2 * M) ≤ L)
    (h : ∀ α : ℤ × ℤ → ℝ, (∀ x, |α x| ≤ 1) →
      |∑ x ∈ boxPrimOdd L, ∑ y ∈ boxPrimOdd L, α x * α y * detKernel g A x y| ≤ W)
    (z : ℝ × ℝ) (b : GaussianInt → ℝ) (hb : ∀ w, |b w| ≤ 1) :
    |weightedBlock X z₀ H M g α z b A| ≤ z8EvenOdd.card * W / (boxP1 X : ℝ) ^ 2 := by
  let S := primaryPrimitiveSet M
  let β (u : ZMod 8 × ZMod 8) (x : GaussianInt) : ℝ :=
    if imMod8Pred x u then (boxP1 X : ℝ) * factor X z₀ H α z x * b x else 0
  have hβ (u x) : |β u x| ≤ 1 := by
    dsimp only [β]
    split
    · rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hb x)).trans (factor_le hX hα z x)
    · norm_num
  have hp : (0 : ℝ) < boxP1 X := by
    exact_mod_cast (show 0 < boxP1 X by have := (box_params_ge hX).1; omega)
  have heq : weightedBlock X z₀ H M g α z b A * (boxP1 X : ℝ) ^ 2 =
      ∑ u ∈ z8EvenOdd, ∑ x ∈ S, ∑ y ∈ S,
        β u x * β u y * detKernel g A (point x) (point y) := by
    unfold weightedBlock
    simp only [Finset.sum_mul]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [dispC8, Finset.mul_sum, Finset.sum_mul, β]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> ring
  rw [le_div_iff₀ (pow_pos hp 2), ← abs_of_nonneg (sq_nonneg (boxP1 X : ℝ)), ← abs_mul, heq]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun u _ => primary_bound hL h (β u) (hβ u)).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]

def twist (b : ℕ) (w : GaussianInt) : ℝ :=
  if b ∣ w.re.natAbs then (jacobiSym w.im b : ℝ) else 0

lemma twist_le (b : ℕ) (w : GaussianInt) : |twist b w| ≤ 1 := by
  unfold twist
  split
  · rcases jacobiSym.trichotomy w.im b with h | h | h <;> rw [h] <;> norm_num
  · norm_num

lemma point_det (x y : GaussianInt) : z2Det (point x) (point y) = -detIm x y := by
  unfold z2Det point detIm
  dsimp
  ring

def oddPart (x y : GaussianInt) : ℕ :=
  (detIm x y).natAbs / 2 ^ ((detIm x y).natAbs.factorization 2)

def admissible (x y : GaussianInt) : Finset ℕ :=
  (oddPart x y).divisors.filter fun d => Squarefree d ∧ 2 ≤ d

def part (x : GaussianInt) (d : ℕ) : ℕ := Nat.gcd d x.re.natAbs

def blockDivisors (x y : GaussianInt) (b : ℕ) (A : Finset ℕ) : Finset ℕ :=
  (admissible x y).filter fun d => part x d = b ∧ d / b ∈ A

lemma oddPart_dvd {x y : GaussianInt} {d : ℕ} (hd : Odd d)
    (hdv : (d : ℤ) ∣ detIm x y) : d ∣ oddPart x y := by
  have hcp := (Nat.coprime_two_right.mpr hd).pow_right ((detIm x y).natAbs.factorization 2)
  exact hcp.dvd_of_dvd_mul_left (by
    unfold oddPart
    rw [Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)]
    exact Int.natCast_dvd.mp hdv)

lemma block_pair {x y : GaussianInt} {M b : ℕ} {A : Finset ℕ}
    (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (hne : detIm x y ≠ 0) (hb : 1 ≤ b)
    (hA : ∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) :
    (∑ d ∈ blockDivisors x y b A, (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ)) =
      twist b x * twist b y * lineKernel A (point x) (point y) := by
  have hsub : blockDivisors x y b A ⊆ A.image (b * ·) := by
    intro d hd
    obtain ⟨_, he, hm⟩ := Finset.mem_filter.mp hd
    exact Finset.mem_image.mpr ⟨d / b, hm, Nat.mul_div_cancel' (he ▸ Nat.gcd_dvd_left d x.re.natAbs)⟩
  have him : (A.image (b * ·)).filter (· ∈ blockDivisors x y b A) = blockDivisors x y b A := by
    ext d
    simp only [Finset.mem_filter, and_iff_right_iff_imp]
    exact fun hd => hsub hd
  conv_lhs => rw [← him, Finset.sum_filter, Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hb h)]
  unfold lineKernel
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  obtain ⟨hodd, hsq, htwo⟩ := hA n hn
  have hdiv : b * n / b = n := Nat.mul_div_cancel_left _ hb
  have hdet : (n : ℤ) ∣ z2Det (point x) (point y) ↔ (n : ℤ) ∣ detIm x y := by
    rw [point_det, dvd_neg]
  simp only [hdet]
  by_cases hmem : b * n ∈ blockDivisors x y b A
  · obtain ⟨ha, hpart, _⟩ := Finset.mem_filter.mp hmem
    have hdv := (Nat.mem_divisors.mp (Finset.mem_filter.mp ha).1).1
    have hnq : (n : ℤ) ∣ detIm x y := Int.natCast_dvd.mpr
      (dvd_trans (dvd_mul_left n b) (dvd_trans hdv (Nat.ordCompl_dvd _ _)))
    have hsp := jacobiSym_canonicalLam2_dvd_split hx hy hne (by omega) hodd hsq hdv
    unfold part at hpart
    dsimp only at hsp
    rw [hpart, hdiv] at hsp
    simp only [hmem, hnq, ↓reduceIte, hsp.2.2.2.2.2, twist, hsp.2.1, hsp.2.2.1,
      point, jacobiSym.mul_left, Int.cast_mul]
    ring
  · rw [ite_eq_right hmem]
    by_cases hnd : (n : ℤ) ∣ detIm x y
    · rw [ite_eq_left hnd]
      by_contra hne'
      have hmul := (mul_ne_zero_iff.mp (Ne.symm hne'))
      have hb₁ : b ∣ x.re.natAbs := by
        by_contra hbad
        exact hmul.1 (by simp [twist, hbad])
      have hb₂ : b ∣ y.re.natAbs := by
        by_contra hbad
        exact hmul.1 (by simp [twist, hbad])
      have hnx : jacobiSym x.re n ≠ 0 := by
        intro hz
        exact hmul.2 (by simp [point, jacobiSym.mul_left, hz])
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (by rintro rfl; simp at htwo)
      have hcp := coprime_of_jacobiSym_ne_zero hn1 hnx
      have he : part x (b * n) = b := by
        refine Nat.dvd_antisymm ?_ (Nat.dvd_gcd (dvd_mul_right _ _) hb₁)
        have hc := hcp.symm.of_dvd_left (Nat.gcd_dvd_right (b * n) x.re.natAbs)
        exact hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_left _ _)
      have hbd : (b : ℤ) ∣ detIm x y := dvd_sub
        (dvd_mul_of_dvd_right (Int.natCast_dvd.mpr hb₂) _)
        (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr hb₁) _)
      have hcop : Nat.Coprime b n := Nat.coprime_of_squarefree_mul hsq
      have hd := oddPart_dvd hodd (x := x) (y := y)
        (Int.natCast_dvd.mpr (hcop.mul_dvd_of_dvd_of_dvd (Int.natCast_dvd.mp hbd)
          (Int.natCast_dvd.mp hnd)))
      have ho : oddPart x y ≠ 0 := by
        have hq := Int.natAbs_pos.mpr hne
        exact (Nat.div_pos (Nat.le_of_dvd hq (Nat.ordProj_dvd _ 2)) (by positivity)).ne'
      exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd, ho⟩,
        hsq, htwo⟩, he, by rw [hdiv]; exact hn⟩)
    · simp [hnd]

/-- The original fixed-z expression restricted to selected divisors of each pair. -/
def selectedSum (X z₀ H M g : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ)
    (s : GaussianInt → GaussianInt → Finset ℕ) : ℝ :=
  ∑ x ∈ primaryPrimitiveSet M,
    ∑ y ∈ (primaryPrimitiveSet M).filter (fun y => detIm x y ≠ 0 ∧ (g : ℤ) ∣ detIm x y),
      factor X z₀ H α z x * factor X z₀ H α z y * dispC8 x y *
        ∑ d ∈ s x y, (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ)

lemma selected_all (X z₀ H M g : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) :
    weightedFixedZJacobiSumG X z₀ H M g α z = selectedSum X z₀ H M g α z admissible := by
  unfold weightedFixedZJacobiSumG selectedSum
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  dsimp only [factor, admissible, oddPart]
  ring

def block (b : ℕ) (A : Finset ℕ) (x y : GaussianInt) := blockDivisors x y b A

lemma selected_block (X z₀ H M g : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ)
    {b : ℕ} {A : Finset ℕ} (hb : 1 ≤ b)
    (hA : ∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) :
    selectedSum X z₀ H M g α z (block b A) =
      weightedBlock X z₀ H M g α z (twist b) A := by
  unfold selectedSum weightedBlock
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun y hy => ?_
  simp only [detKernel, point_det, neg_ne_zero, dvd_neg]
  split_ifs with h
  · unfold block
    rw [block_pair hx hy h.1 hb hA]
  · simp

def directCost (L D T d : ℕ) (C ε : ℝ) : ℝ :=
  let f := 2 * L + 2
  let K : ℝ := ((L : ℝ) * (2 * D)) ^ ε
  let Q : ℝ := (d : ℝ) + 4 * C * K * (4 * (d : ℝ) * L +
    ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt L * (2 * D))
  8 * (T : ℝ) * ((2 / (d : ℝ)) * ((f : ℝ) + 12 * D) ^ 2 +
    48 * (D : ℝ) * ((f : ℝ) + 12 * D)) +
  4 * ((f : ℝ) + (d : ℝ) ^ 6 / (4 * f)) * ((T : ℝ) / D) * Q

lemma direct_energy {L D T d : ℕ} {C ε : ℝ} (hC : 0 < C) (hu : JacobiSeamData.Uniform C ε)
    (hL : 1 ≤ L) (hD : 1 ≤ D) (hd : 1 ≤ d) (hdD : d ≤ 2 * D)
    (α : ℤ × ℤ → ℂ) (hα : ∀ x, ‖α x‖ ≤ 1) :
    jacobiLineEnergy (oddSqfDyadicDiv D T) (boxPrimOdd L) α ≤
      directCost L D T d C ε * (boxPrimOdd L).card := by
  let S := boxPrimOdd L
  let R := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hsub : S ⊆ R := Finset.filter_subset _ _
  let β := fun x => if x ∈ S then α x else 0
  have heq (m t : ℕ) :
      (∑ x ∈ S, if (m : ℤ) ∣ (x.2 - (t : ℤ) * x.1) then α x * (jacobiSym x.1 m : ℂ) else 0) =
        ∑ x ∈ R, if (m : ℤ) ∣ (x.2 - (t : ℤ) * x.1) then β x * (jacobiSym x.1 m : ℂ) else 0 := by
    refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
    · exact Finset.sum_congr rfl fun x hx => by simp only [β, hx, ↓reduceIte]
    · intro x _ hx
      simp [β, hx]
  have hb : (∑ x ∈ R, ‖β x‖ ^ 2) ≤ S.card := by
    rw [← Finset.sum_subset hsub (fun x _ hx => by simp [β, hx] : ∀ x ∈ R, x ∉ S → ‖β x‖ ^ 2 = 0)]
    calc
      _ ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x hx => by
        simp only [β, hx, ↓reduceIte]
        exact pow_le_one₀ (norm_nonneg _) (hα _)
      _ = _ := by simp
  have hc : 0 ≤ directCost L D T d C ε := by unfold directCost; dsimp only; positivity
  have h := primal_jacobi_line_l2_qls (T_τ := T) hD hd hdD hC.le (by positivity) (hu L D hL hD) β
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left hb hc))
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ =>
    congrArg (fun a : ℂ => ‖a‖ ^ 2) (heq m t)

inductive LineMethod (L D : ℕ) where
  | direct (T d : ℕ) (hL : 1 ≤ L) (hD : 1 ≤ D) (hd : 1 ≤ d) (hdD : d ≤ 2 * D)
  | lattice {p : ℕ} (data : JacobiSeamData L D p)

def LineMethod.T {L D : ℕ} : LineMethod L D → ℕ
  | .direct T _ _ _ _ _ => T
  | .lattice data => data.T

def LineMethod.cost {L D : ℕ} (C ε : ℝ) : LineMethod L D → ℝ
  | .direct T d _ _ _ _ => directCost L D T d C ε * (boxPrimOdd L).card
  | .lattice data => data.totalCost C ε

lemma LineMethod.energy {L D : ℕ} (m : LineMethod L D)
    {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) (hu : JacobiSeamData.Uniform C ε)
    {A : Finset ℕ} (hA : A ⊆ oddSqfDyadicDiv D m.T)
    (α : ℤ × ℤ → ℂ) (hα : ∀ x, ‖α x‖ ≤ 1) :
    jacobiLineEnergy A (boxPrimOdd L) α ≤ m.cost C ε := by
  have hs : jacobiLineEnergy A (boxPrimOdd L) α ≤
      jacobiLineEnergy (oddSqfDyadicDiv D m.T) (boxPrimOdd L) α :=
    Finset.sum_le_sum_of_subset_of_nonneg hA fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine hs.trans ?_
  cases m with
  | direct T d hL hD hd hdD => exact direct_energy (T := T) hC hu hL hD hd hdD α hα
  | lattice a => exact a.total_bound hC hε hu hα

/-- A block is specified by the part b supported on the real coordinate and
a set A of complementary moduli. Its scale and estimate are chosen independently. -/
structure Block (L : ℕ) where
  b : ℕ
  A : Finset ℕ
  D : ℕ
  method : LineMethod L D
  hb : 1 ≤ b
  hA : ∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n
  hmod : A ⊆ oddSqfDyadicDiv D method.T

def Block.cost {L : ℕ} (v : Block L) (C ε : ℝ) : ℝ :=
  v.method.cost C ε + 2 * ((boxPrimOdd L).card : ℝ) * v.A.card

theorem selected_block_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {X z₀ H M g L : ℕ} {α : ℕ → ℝ}, 100000 ≤ X → TypeIIAlphaSpec X M α →
      Nat.sqrt (2 * M) ≤ L → ∀ (z : ℝ × ℝ) (v : Block L),
      |selectedSum X z₀ H M g α z (block v.b v.A)| ≤
        z8EvenOdd.card * v.cost C ε / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨C, hC, hu⟩ := heath_brown_quad_large_sieve_uniform_box hε
  refine ⟨C, hC, ?_⟩
  intro X z₀ H M g L α hX hα hL z v
  rw [selected_block X z₀ H M g α z v.hb v.hA]
  have h := v.method.energy hC hε hu v.hmod
  exact weighted_bound hX hα hL (det_bound (fun _ hd =>
    (mem_oddSqf_iff.mp (Finset.mem_filter.mp (v.hmod hd)).1).1) h g) z _ (twist_le v.b)

variable {L : ℕ}

def Separated (s : Finset (Block L)) : Prop :=
  ∀ v ∈ s, ∀ w ∈ s, v ≠ w → v.b = w.b → Disjoint v.A w.A

def remaining (s : Finset (Block L)) (x y : GaussianInt) : Finset ℕ :=
  admissible x y \ s.biUnion fun v => block v.b v.A x y

lemma split_blocks (X z₀ H M g : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ)
    {s : Finset (Block L)} (hs : Separated s) :
    weightedFixedZJacobiSumG X z₀ H M g α z =
      selectedSum X z₀ H M g α z (remaining s) +
        ∑ v ∈ s, selectedSum X z₀ H M g α z (block v.b v.A) := by
  rw [selected_all]
  unfold selectedSum
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rhs; rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  let V := fun v : Block L => block v.b v.A x y
  have hsub : s.biUnion V ⊆ admissible x y := by
    intro d hd
    obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp hd
    exact (Finset.mem_filter.mp hv).1
  have hdis : Set.PairwiseDisjoint (↑s : Set (Block L)) V := by
    intro v hv w hw hne
    refine Finset.disjoint_left.mpr fun d hd hd' => ?_
    obtain ⟨_, he, hm⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, he', hm'⟩ := Finset.mem_filter.mp hd'
    have hbw := he.symm.trans he'
    exact Finset.disjoint_left.mp (hs v hv w hw hne hbw) hm (by rw [hbw]; exact hm')
  rw [← Finset.mul_sum, ← mul_add]
  congr 1
  have h := Finset.sum_sdiff hsub (f := fun d => (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ))
  rw [Finset.sum_biUnion hdis] at h
  exact h.symm

/-- Explicit bound for the difference from the complementary sum. The same C works
for every finite disjoint collection, allowing different parameters at each scale. -/
theorem sum_sub_remaining_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ {X z₀ H M g L : ℕ} {α : ℕ → ℝ}, 100000 ≤ X → TypeIIAlphaSpec X M α →
      Nat.sqrt (2 * M) ≤ L → ∀ (z : ℝ × ℝ) (s : Finset (Block L)), Separated s →
      |weightedFixedZJacobiSumG X z₀ H M g α z - selectedSum X z₀ H M g α z (remaining s)| ≤
        z8EvenOdd.card * (∑ v ∈ s, v.cost C ε) / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨C, hC, h⟩ := selected_block_bound hε
  refine ⟨C, hC, ?_⟩
  intro X z₀ H M g L α hX hα hL z s hs
  rw [split_blocks X z₀ H M g α z hs, add_sub_cancel_left, Finset.mul_sum, Finset.sum_div]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => h hX hα hL z v)

end WeightedJacobi

namespace WeightedJacobi

def largePairs (M B : ℕ) :=
  (Finset.Ioc B (2 * M)).biUnion fun b =>
    let S := (primaryPrimitiveSet M).filter fun w => b ∣ w.re.natAbs
    S ×ˢ S

lemma largePairs_card {M B : ℕ} (hM : 1 ≤ M) (hB : 1 ≤ B) :
    ((largePairs M B).card : ℝ) ≤ (16 * (M : ℝ)) ^ 2 * (2 / B) := by
  refine le_trans (Nat.cast_le.mpr (Finset.card_biUnion_le (s := Finset.Ioc B (2 * M))
    (t := fun b =>
      let S := (primaryPrimitiveSet M).filter fun w => b ∣ w.re.natAbs
      S ×ˢ S))) ?_
  rw [Nat.cast_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (seam_harmonic_sq_tail (N := 2 * M) hB) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  have hb1 := hB.trans (Finset.mem_Ioc.mp hb).1.le
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb1
  let S := (primaryPrimitiveSet M).filter fun w => b ∣ w.re.natAbs
  have hc : (S.card : ℝ) ≤ 16 * (M : ℝ) / b := by
    rw [le_div_iff₀ hb']
    exact_mod_cast (Nat.le_div_iff_mul_le hb1).mp (card_primaryPrimitiveSet_re_dvd_le hM hb1)
  change ((S ×ˢ S).card : ℝ) ≤ _
  rw [Finset.card_product, Nat.cast_mul, ← sq]
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hc 2).trans_eq (by rw [div_pow, mul_one_div])

lemma mem_largePairs {M B d : ℕ} {x y : GaussianInt} (hx : x ∈ primaryPrimitiveSet M)
    (hy : y ∈ primaryPrimitiveSet M) (hne : detIm x y ≠ 0)
    (hd : d ∈ admissible x y) (hB : B < part x d) : (x,y) ∈ largePairs M B := by
  obtain ⟨hdiv, hs, hd2⟩ := Finset.mem_filter.mp hd
  have hodd : Odd d := by
    have hqo : Odd (oddPart x y) := by
      exact Nat.odd_iff.mpr (by
        have ht : ¬ 2 ∣ oddPart x y :=
          Nat.not_dvd_ordCompl Nat.prime_two (Int.natAbs_ne_zero.mpr hne)
        omega)
    exact hqo.of_dvd_nat (Nat.mem_divisors.mp hdiv).1
  have hsp := jacobiSym_canonicalLam2_dvd_split hx hy hne (by omega) hodd hs
    (Nat.mem_divisors.mp hdiv).1
  have hle : part x d ≤ 2 * M := by
    obtain ⟨_, hn, hp, _⟩ := mem_primaryPrimitiveSet_iff.mp hx
    rw [gnorm_eq] at hn
    have h1 := hp.1
    have h2 : x.re.natAbs ≤ 2 * M := by
      have hh : x.re.natAbs ^ 2 ≤ 2 * M := by
        have hh' : (x.re.natAbs : ℤ) ^ 2 ≤ 2 * (M : ℤ) := by
          rw [Int.natAbs_sq]; nlinarith [sq_nonneg x.im]
        exact_mod_cast hh'
      exact (Nat.le_self_pow (by norm_num : 2 ≠ 0) _).trans hh
    exact (Nat.le_of_dvd (by omega : 0 < x.re.natAbs) hsp.2.1).trans h2
  exact Finset.mem_biUnion.mpr ⟨_, Finset.mem_Ioc.mpr ⟨hB, hle⟩, Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨hx, hsp.2.1⟩, Finset.mem_filter.mpr ⟨hy, hsp.2.2.1⟩⟩⟩

def tailCost (M B : ℕ) (τ : ℝ) : ℝ := (16 * (M : ℝ)) ^ 2 * (2 / B) * (4 * τ)

lemma large_part_bound {X z₀ H M g B : ℕ} {α : ℕ → ℝ} {τ : ℝ}
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α) (hB : 1 ≤ B)
    (ht : 0 ≤ τ) (hτ : ∀ x ∈ primaryPrimitiveSet M, ∀ y ∈ primaryPrimitiveSet M,
      detIm x y ≠ 0 → ((oddPart x y).divisors.card : ℝ) ≤ τ)
    (z : ℝ × ℝ) (s : GaussianInt → GaussianInt → Finset ℕ)
    (hs : ∀ x y, s x y ⊆ admissible x y) (hb : ∀ x y, ∀ d ∈ s x y, B < part x d) :
    |selectedSum X z₀ H M g α z s| ≤ tailCost M B τ / (boxP1 X : ℝ) ^ 2 := by
  let R := primaryPrimitiveSet M
  let f (x y : GaussianInt) := factor X z₀ H α z x * factor X z₀ H α z y * dispC8 x y *
    ∑ d ∈ s x y, (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ)
  let U := ((R ×ˢ R).filter fun w => detIm w.1 w.2 ≠ 0 ∧ (g : ℤ) ∣ detIm w.1 w.2).filter
    fun w => (s w.1 w.2).Nonempty
  have he : selectedSum X z₀ H M g α z s = ∑ w ∈ U, f w.1 w.2 := by
    simp only [U, Finset.sum_filter, Finset.sum_product, selectedSum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases h : (s x y).Nonempty
    · simp [h, f]
    · simp [Finset.not_nonempty_iff_eq_empty.mp h, f]
  have hsub : U ⊆ largePairs M B := by
    intro w hw
    obtain ⟨hh, d, hd⟩ := Finset.mem_filter.mp hw
    obtain ⟨hm, hne, _⟩ := Finset.mem_filter.mp hh
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
    exact mem_largePairs hx hy hne (hs _ _ hd) (hb _ _ d hd)
  have hp : (0 : ℝ) < boxP1 X := by
    exact_mod_cast (show 0 < boxP1 X by have := (box_params_ge hX).1; omega)
  rw [he, le_div_iff₀ (pow_pos hp 2)]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ _w ∈ U, 4 * τ := Finset.sum_le_sum fun w hw => by
      obtain ⟨hm, hne, _⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hw).1
      obtain ⟨hx, hy⟩ := Finset.mem_product.mp hm
      have hsum : |∑ d ∈ s w.1 w.2, (jacobiSym (canonicalLam2 w.1 w.2 : ℤ) d : ℝ)| ≤ τ := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _d ∈ s w.1 w.2, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
            rcases jacobiSym.trichotomy (canonicalLam2 w.1 w.2 : ℤ) d with e | e | e <;> rw [e] <;> norm_num
          _ = ((s w.1 w.2).card : ℝ) := by simp
          _ ≤ ((oddPart w.1 w.2).divisors.card : ℝ) := Nat.cast_le.mpr
            (Finset.card_le_card ((hs _ _).trans (Finset.filter_subset _ _)))
          _ ≤ _ := hτ _ hx _ hy hne
      have hc := dispC8_le_four (mem_primaryPrimitiveSet_iff.mp hx).2.2.1
        (mem_primaryPrimitiveSet_iff.mp hy).2.2.1
      have hxy := mul_le_mul (factor_le (z₀ := z₀) (H := H) hX hα z w.1)
        (factor_le (z₀ := z₀) (H := H) hX hα z w.2) (abs_nonneg _) zero_le_one
      have hh := mul_le_mul hxy (mul_le_mul hc hsum (abs_nonneg _) (by norm_num))
        (mul_nonneg (dispC8_nonneg _ _) (abs_nonneg _)) (by norm_num)
      simp only [abs_mul, abs_of_pos hp, one_mul] at hh
      dsimp only [f]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (dispC8_nonneg _ _)]
      exact le_trans (le_of_eq (by ring)) hh
    _ = (U.card : ℝ) * (4 * τ) := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (largePairs_card hM hB)) (by positivity)

def residual {L : ℕ} (s : Finset (Block L)) (B : ℕ) (x y : GaussianInt) : Finset ℕ :=
  (remaining s x y).filter fun d => part x d ≤ B

def expenses {L : ℕ} (s : Finset (Block L)) (C Cτ ε η : ℝ) (M B : ℕ) : ℝ :=
  z8EvenOdd.card * (∑ v ∈ s, v.cost C ε) +
    tailCost M B (Cτ * (2 * (L : ℝ) ^ 2) ^ η)

/-- The only untreated sum now has gcd at most B and lies outside the chosen blocks. -/
theorem assembled_bound {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C > 0, ∃ Cτ > 0, ∀ {X z₀ H M g L B : ℕ} {α : ℕ → ℝ}, 100000 ≤ X → 1 ≤ M →
      TypeIIAlphaSpec X M α → Nat.sqrt (2 * M) ≤ L → 1 ≤ B →
      ∀ (z : ℝ × ℝ) (s : Finset (Block L)), Separated s →
      |weightedFixedZJacobiSumG X z₀ H M g α z| ≤
        |selectedSum X z₀ H M g α z (residual s B)| +
          expenses s C Cτ ε η M B / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨C, hC, hc⟩ := sum_sub_remaining_le hε
  obtain ⟨Cτ, hCτ, ht⟩ := divisors_card_le_rpow hη
  refine ⟨C, hC, Cτ, hCτ, ?_⟩
  intro X z₀ H M g L B α hX hM hα hL hB z s hs
  let τ := Cτ * (2 * (L : ℝ) ^ 2) ^ η
  have htau (x) (hx : x ∈ primaryPrimitiveSet M) (y) (hy : y ∈ primaryPrimitiveSet M)
      (hne : detIm x y ≠ 0) : ((oddPart x y).divisors.card : ℝ) ≤ τ := by
    have hq := Int.natAbs_pos.mpr hne
    have hpos : 1 ≤ oddPart x y := Nat.div_pos (Nat.le_of_dvd hq (Nat.ordProj_dvd _ 2)) (by positivity)
    have hmax := z2Det_natAbs_le_of_mem_boxPrimOdd (point_mem hL hx) (point_mem hL hy)
    rw [point_det, Int.natAbs_neg] at hmax
    have hle : oddPart x y ≤ 2 * L ^ 2 := (Nat.div_le_self _ _).trans hmax
    exact (ht _ hpos).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) hη.le) hCτ.le)
  let T (x y : GaussianInt) := (remaining s x y).filter fun d => ¬ part x d ≤ B
  have hl := large_part_bound (z₀ := z₀) (H := H) (g := g) hX hM hα hB
    (show 0 ≤ τ by dsimp [τ]; positivity) htau z T
    (fun _ _ _ hd => (Finset.mem_sdiff.mp (Finset.mem_filter.mp hd).1).1)
    (fun _ _ _ hd => lt_of_not_ge (Finset.mem_filter.mp hd).2)
  have he : selectedSum X z₀ H M g α z (remaining s) =
      selectedSum X z₀ H M g α z (residual s B) + selectedSum X z₀ H M g α z T := by
    unfold selectedSum
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← mul_add]
    congr 1
    exact (Finset.sum_filter_add_sum_filter_not _ (fun d => part x d ≤ B) _).symm
  have h := hc (z₀ := z₀) (H := H) (g := g) hX hα hL z s hs
  have htri : ∀ x y : ℝ, |x| ≤ |x - y| + |y| := fun x y =>
    calc
      _ = |x - y + y| := by rw [sub_add_cancel]
      _ ≤ _ := abs_add_le _ _
  refine (htri _ (selectedSum X z₀ H M g α z (remaining s))).trans ?_
  refine (add_le_add h (le_refl _)).trans ?_
  rw [he]
  refine (add_le_add le_rfl ((abs_add_le _ _).trans (add_le_add le_rfl hl))).trans_eq ?_
  unfold expenses
  rw [add_div]
  dsimp only [τ]
  ac_rfl

end WeightedJacobi

open WeightedJacobi in
/-- A criterion for the original dispersion interface. The allocation R to the
residual may depend on the parameters, and the choice of blocks is unrestricted. -/
theorem weightedFixedZJacobiProp_of_blocks
    (h : ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
      ∃ ε > 0, ∃ η > 0, ∀ C > 0, ∀ Cτ > 0,
        ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
          let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
          let H := Nat.floor ((X : ℝ) ^ (δ / 100))
          let G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
          ∀ (M : ℕ) (α : ℕ → ℝ),
            Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ)) ≤ M →
            M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
            TypeIIAlphaSpec X M α → ∀ g ∈ oddSqfUpTo G₀,
            ∀ z : ℝ × ℝ, 0 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ) →
            ∃ L B : ℕ, ∃ s : Finset (Block L), ∃ R : ℝ,
              Nat.sqrt (2 * M) ≤ L ∧ 1 ≤ B ∧ Separated s ∧
              |selectedSum X z₀ H M g α z (residual s B)| ≤ R / (boxP1 X : ℝ) ^ 2 ∧
              R + expenses s C Cτ ε η M B ≤ (M : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 16) :
    WeightedFixedZJacobiProp := by
  intro δ hδ hδ'
  obtain ⟨ε, hε, η, hη, hh⟩ := h δ hδ hδ'
  obtain ⟨C, hC, Cτ, hCτ, ha⟩ := assembled_bound hε hη
  obtain ⟨X₀, hX₀, hx⟩ := hh C hC Cτ hCτ
  refine ⟨X₀, hX₀, ?_⟩
  intro X hX
  dsimp only
  intro M α hlow hhigh hα g hg z hz hz'
  obtain ⟨L, B, s, R, hL, hB, hs, hr, he⟩ := hx X hX M α hlow hhigh hα g hg z hz hz'
  have hM : 1 ≤ M := by
    refine le_trans (Nat.le_floor ?_) hlow
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega)) (by positivity)
  refine (ha (hX₀.trans hX) hM hα hL hB z s hs).trans ?_
  refine (add_le_add hr le_rfl).trans ?_
  rw [← add_div]
  exact (div_le_div_of_nonneg_right he (sq_nonneg _)).trans_eq (by rw [div_div, mul_comm])

end

namespace WeightedJacobi

noncomputable def tailCutoff (X L : ℕ) (Cτ η : ℝ) : ℕ :=
  max 1 ⌈8192 * (Cτ * (2 * (L : ℝ) ^ 2) ^ η) * (Real.log (X : ℝ)) ^ 16⌉₊

lemma tail_quarter {X L M : ℕ} {Cτ η : ℝ} (hx : 100000 ≤ X) :
    tailCost M (tailCutoff X L Cτ η) (Cτ * (2 * (L : ℝ) ^ 2) ^ η) ≤
    1 / 4 * ((M : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 16) := by
  let τ := Cτ * (2 * (L : ℝ) ^ 2) ^ η
  let B := tailCutoff X L Cτ η
  have hB : (0 : ℝ) < B := by
    have hb : 0 < B := le_max_left 1 _
    exact_mod_cast hb
  have hlog : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hc : 8192 * τ * (Real.log (X : ℝ)) ^ 16 ≤ (B : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _))
  change (16 * (M : ℝ)) ^ 2 * (2 / (B : ℝ)) * (4 * τ) ≤ _
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg (M : ℝ))]

def SmallPartBudget : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ (1 : ℝ) / 1000 →
      ∃ ε > 0, ∃ η > 0, ∀ C > 0, ∀ Cτ > 0,
        ∃ X₀ : ℕ, 100000 ≤ X₀ ∧ ∀ X : ℕ, X₀ ≤ X →
          let z₀ := Nat.floor ((Real.log (X : ℝ)) ^ 30)
          let H := Nat.floor ((X : ℝ) ^ (δ / 100))
          let G₀ := Nat.floor ((Real.log (X : ℝ)) ^ 28)
          ∀ (M : ℕ) (α : ℕ → ℝ),
            Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 4 + δ)) ≤ M →
            M ≤ Nat.floor ((X : ℝ) ^ ((1 : ℝ) / 2 - δ)) →
            TypeIIAlphaSpec X M α → ∀ g ∈ oddSqfUpTo G₀,
            ∀ z : ℝ × ℝ, 0 < z.1 ^ 2 + z.2 ^ 2 → z.1 ^ 2 + z.2 ^ 2 ≤ (X : ℝ) / (M : ℝ) →
            ∃ L : ℕ, ∃ s : Finset (Block L), ∃ R : ℝ,
              Nat.sqrt (2 * M) ≤ L ∧ Separated s ∧
              |selectedSum X z₀ H M g α z (residual s (tailCutoff X L Cτ η))| ≤ R / (boxP1 X : ℝ) ^ 2 ∧
              R + z8EvenOdd.card * (∑ v ∈ s, v.cost C ε) ≤
                3 / 4 * ((M : ℝ) ^ 2 / (Real.log (X : ℝ)) ^ 16)

theorem weighted_jacobi_of_small_part (h : SmallPartBudget) : WeightedFixedZJacobiProp := by
  apply weightedFixedZJacobiProp_of_blocks
  intro δ hδ hδ'
  obtain ⟨ε, he, η, hn, h'⟩ := h δ hδ hδ'
  refine ⟨ε, he, η, hn, ?_⟩
  intro C hc Cτ hcτ
  obtain ⟨X₀, hx₀, hX⟩ := h' C hc Cτ hcτ
  refine ⟨X₀, hx₀, ?_⟩
  intro X hx
  dsimp only
  intro M α hlo hhi hα g hg z hz hz'
  obtain ⟨L, s, R, hL, hs, hr, hrest⟩ := hX X hx M α hlo hhi hα g hg z hz hz'
  refine ⟨L, tailCutoff X L Cτ η, s, R, hL, le_max_left _ _, hs, hr, ?_⟩
  unfold expenses
  rw [← add_assoc]
  exact (add_le_add hrest (tail_quarter (hx₀.trans hx))).trans (le_of_eq (by ring))

end WeightedJacobi

theorem heath_brown_li_of_small_part (h : WeightedJacobi.SmallPartBudget) :
    (letI := Classical.propDecidable;
∃ c : ℝ, c > 0 ∧ ∃ X₀ : ℕ, X₀ ≥ 3 ∧ ∀ X : ℕ, X ≥ X₀ →
  ((((Finset.Icc 2 X).filter (fun r : ℕ => Nat.Prime r ∧
    ∃ a p : ℕ, a ≥ 1 ∧ Nat.Prime p ∧ a ^ 2 + p ^ 4 = r)).card : ℝ)
    ≥ c * (X : ℝ) ^ ((3 : ℝ) / 4) / (Real.log (X : ℝ)) ^ 2)) :=
  heath_brown_li_of_fixed_jacobi (WeightedJacobi.weighted_jacobi_of_small_part h)

end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

open scoped BigOperators Classical
open Filter
noncomputable section

lemma admissible_odd {x y : GaussianInt} {d : ℕ} (hd : d ∈ admissible x y) : Odd d := by
  obtain ⟨hdv, hne⟩ := Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1
  have hn : (detIm x y).natAbs ≠ 0 := by
    intro he
    apply hne
    simp [oddPart, he]
  have hqo : Odd (oddPart x y) := Nat.odd_iff.mpr (by
    have ht : ¬ 2 ∣ oddPart x y := Nat.not_dvd_ordCompl Nat.prime_two hn
    omega)
  exact hqo.of_dvd_nat hdv

/-- The cost of removing large common real divisors uses the mean divisor estimate. -/
theorem mean_part_bound {X z₀ H M g B : ℕ} {α : ℕ → ℝ}
    (hX : 100000 ≤ X) (hM : 1 ≤ M) (hα : TypeIIAlphaSpec X M α) (hB : 1 ≤ B)
    (z : ℝ × ℝ) (s : GaussianInt → GaussianInt → Finset ℕ)
    (hs : ∀ x y, s x y ⊆ admissible x y) (hb : ∀ x y, ∀ d ∈ s x y, B < part x d) :
    |selectedSum X z₀ H M g α z s| ≤
      (4 * (2304 * (M : ℝ) ^ 2 * (Real.log (2 * (M : ℝ)) + 1) ^ 4 / (B : ℝ))) /
        (boxP1 X : ℝ) ^ 2 := by
  have hp : (0 : ℝ) < boxP1 X := by
    exact_mod_cast (show 0 < boxP1 X by have := (box_params_ge hX).1; omega)
  rw [le_div_iff₀ (pow_pos hp 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_pairs_re_dvd_tau_le hM hB) (by norm_num : (0:ℝ) ≤ 4))
  unfold selectedSum
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun x hx => ?_
  simp only [Finset.sum_filter]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  split_ifs with h1 h2 h3
  · have hsum : |∑ d ∈ s x y, (jacobiSym (canonicalLam2 x y : ℤ) d : ℝ)| ≤
        ((oddPart x y).divisors.card : ℝ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _d ∈ s x y, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
          rcases jacobiSym.trichotomy (canonicalLam2 x y : ℤ) d with e | e | e <;> rw [e] <;> norm_num
        _ = ((s x y).card : ℝ) := by simp
        _ ≤ _ := Nat.cast_le.mpr (Finset.card_le_card ((hs _ _).trans (Finset.filter_subset _ _)))
    have hc := dispC8_le_four (mem_primaryPrimitiveSet_iff.mp hx).2.2.1
      (mem_primaryPrimitiveSet_iff.mp hy).2.2.1
    have hxy := mul_le_mul (factor_le (z₀ := z₀) (H := H) hX hα z x)
      (factor_le (z₀ := z₀) (H := H) hX hα z y) (abs_nonneg _) zero_le_one
    have hh := mul_le_mul hxy (mul_le_mul hc hsum (abs_nonneg _) (by norm_num))
      (mul_nonneg (dispC8_nonneg _ _) (abs_nonneg _)) (by norm_num)
    simp only [abs_mul, abs_of_pos hp, one_mul] at hh
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (dispC8_nonneg _ _)]
    exact le_trans (le_of_eq (by ring)) hh
  · have he : s x y = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      rintro ⟨d, hd⟩
      have ha := hs x y hd
      obtain ⟨hdv, hsq, htwo⟩ := Finset.mem_filter.mp ha
      have hsp := jacobiSym_canonicalLam2_dvd_split hx hy h1.1 (by omega : 1 ≤ d)
        (admissible_odd ha) hsq (Nat.mem_divisors.mp hdv).1
      exact h2 ⟨h1.1, _, hb x y d hd, hsp.2.1, hsp.2.2.1⟩
    simp [he]
  · simp
  · simp

def slice (A U : ℕ) (x y : GaussianInt) :=
  (admissible x y).filter fun d => A < d ∧ d ≤ U

def middle (A U B : ℕ) (x y : GaussianInt) :=
  (slice A U x y).filter fun d => part x d ≤ B

def moduli (A U b D : ℕ) :=
  (Finset.Ico D (2 * D)).filter fun n =>
    A < b * n ∧ b * n ≤ U ∧ Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n

lemma mem_fiber_iff {A U B b j d : ℕ} (hb : b ≤ B) {x y : GaussianInt} :
    d ∈ block b (moduli A U b (2 ^ j)) x y ↔
    d ∈ middle A U B x y ∧ (part x d, Nat.log 2 (d / part x d)) = (b,j) := by
  simp only [block, blockDivisors, moduli, middle, slice, Finset.mem_filter, Finset.mem_Ico,
    Prod.mk.injEq]
  constructor
  · rintro ⟨hd, he, ⟨hl, hh⟩, ha, hu, _⟩
    have hdv : b ∣ d := he ▸ (show part x d ∣ d from Nat.gcd_dvd_left _ _)
    rw [Nat.mul_div_cancel' hdv] at ha hu
    exact ⟨⟨⟨hd, ha, hu⟩, he.le.trans hb⟩, he, by
      rw [he]; apply Nat.log_eq_of_pow_le_of_lt_pow hl; rwa [pow_succ, mul_comm]⟩
  · rintro ⟨⟨⟨hd, ha, hu⟩, _⟩, he, hj⟩
    have hdv : b ∣ d := he ▸ (show part x d ∣ d from Nat.gcd_dvd_left _ _)
    have hprod := Nat.mul_div_cancel' hdv
    have hd2 := (Finset.mem_filter.mp hd).2.2
    have hn : d / b ≠ 0 := by intro h; rw [h, mul_zero] at hprod; omega
    rw [he] at hj
    subst j
    refine ⟨hd, he, ⟨Nat.pow_log_le_self _ hn, ?_⟩, ?_⟩
    · rw [mul_comm, ← pow_succ]
      exact Nat.lt_pow_succ_log_self (by decide) _
    · rw [hprod]
      exact ⟨ha, hu, admissible_odd hd, (Finset.mem_filter.mp hd).2.1, hd2⟩

def indices (U B : ℕ) :=
  Finset.Icc 1 B ×ˢ Finset.range (Nat.log 2 U + 1)

lemma middle_sum (X z₀ H M g A U B : ℕ) (α : ℕ → ℝ) (z : ℝ × ℝ) :
    selectedSum X z₀ H M g α z (middle A U B) =
    ∑ i ∈ indices U B,
      selectedSum X z₀ H M g α z (block i.1 (moduli A U i.1 (2 ^ i.2))) := by
  unfold selectedSum
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  let f (d : ℕ) := (part x d, Nat.log 2 (d / part x d))
  have hf : ∀ d ∈ middle A U B x y, f d ∈ indices U B := by
    intro d hd
    obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hd
    obtain ⟨_, ha, hu⟩ := Finset.mem_filter.mp hs
    have hp : 0 < part x d := Nat.gcd_pos_of_pos_left _ (by omega)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp, hb⟩, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) ((Nat.div_le_self d (part x d)).trans hu)))⟩
  rw [← Finset.sum_fiberwise_of_maps_to hf]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  rw [Finset.mem_filter]
  exact (mem_fiber_iff (Finset.mem_Icc.mp (Finset.mem_product.mp hi).1).2).symm

lemma middle_bound {X z₀ H M g A U B : ℕ} {α : ℕ → ℝ} {z : ℝ × ℝ} {R : ℝ}
    (hR : 0 ≤ R)
    (h : ∀ b D : ℕ, 1 ≤ b → b ≤ B → 1 ≤ D → A < B * (2 * D) → D ≤ U →
      ∀ S : Finset ℕ, (∀ n ∈ S, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) →
        (∀ n ∈ S, D ≤ n ∧ n < 2 * D) →
        |selectedSum X z₀ H M g α z (block b S)| ≤ R) :
    |selectedSum X z₀ H M g α z (middle A U B)| ≤ (B : ℝ) * (Nat.log 2 U + 1 : ℕ) * R := by
  rw [middle_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have ht : ((indices U B).card : ℝ) = (B : ℝ) * (Nat.log 2 U + 1 : ℕ) := by
    simp [indices, Nat.card_Icc]
  rw [← ht, ← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun ⟨b, j⟩ hi => ?_
  obtain ⟨hb, hb'⟩ := Finset.mem_Icc.mp (Finset.mem_product.mp hi).1
  dsimp only
  by_cases hh : (moduli A U b (2 ^ j)).Nonempty
  · obtain ⟨n, hn⟩ := hh
    obtain ⟨hmem, ha, hu, _⟩ := Finset.mem_filter.mp hn
    have hdn := Finset.mem_Ico.mp hmem
    exact h b (2 ^ j) hb hb' (Nat.one_le_pow _ _ (by decide))
      (ha.trans_le (Nat.mul_le_mul hb' hdn.2.le))
      (hdn.1.trans ((Nat.le_mul_of_pos_left n hb).trans hu)) _
      (fun _ hm => (Finset.mem_filter.mp hm).2.2.2)
      (fun _ hm => Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hh]
    simpa [selectedSum, block, blockDivisors] using hR

end
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4.WeightedJacobi

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

open scoped BigOperators Classical
open Filter
noncomputable section
namespace WeightedJacobi

private def linePrice (L D T d : ℕ) (Q : ℝ) : ℝ :=
  let f := 2 * L + 2
  8 * (T : ℝ) * ((2 / (d : ℝ)) * ((f : ℝ) + 12 * D) ^ 2 +
    48 * (D : ℝ) * ((f : ℝ) + 12 * D)) +
  4 * ((f : ℝ) + (d : ℝ) ^ 6 / (4 * f)) * ((T : ℝ) / D) * Q

set_option maxHeartbeats 1200000 in
private lemma linePrice_le {L D T d : ℕ} {B Q : ℝ}
    (hB : 1000000 ≤ B) (hL : 1 ≤ (L : ℝ)) (hD : 1 ≤ (D : ℝ))
    (hDB : (D : ℝ) * B ^ 6 ≤ (L : ℝ)) (hT : (T : ℝ) ≤ B)
    (hd : B ^ 6 ≤ (d : ℝ)) (hd6 : (d : ℝ) ^ 6 ≤ (L : ℝ))
    (hQ : Q ≤ (D : ℝ) * (L : ℝ) / B ^ 6) :
    linePrice L D T d Q ≤ (L : ℝ) ^ 2 / B ^ 4 := by
  let F := ((2 * L + 2 : ℕ) : ℝ)
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hd0 : 0 < (d : ℝ) := lt_of_lt_of_le (by positivity) hd
  have hD0 : 0 < (D : ℝ) := by linarith
  have hl0 : 0 < (L : ℝ) := by linarith
  have hdl : (D : ℝ) ≤ (L : ℝ) :=
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hb)).trans hDB
  have hf : (L : ℝ) ≤ F := by unfold F; push_cast; linarith
  have hf' : F ≤ 4 * (L : ℝ) := by unfold F; push_cast; linarith
  have hf0 : 0 < F := hl0.trans_le hf
  have h2 : F + 12 * (D : ℝ) ≤ 16 * (L : ℝ) := by linarith
  have h3 : F + (d : ℝ) ^ 6 / (4 * F) ≤ 5 * (L : ℝ) := by
    have h : (d : ℝ) ^ 6 / (4 * F) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    linarith
  have h4 : (D : ℝ) ≤ (L : ℝ) / B ^ 6 := (le_div_iff₀ (by positivity)).mpr hDB
  have hx : (2 / (d : ℝ)) * (F + 12 * (D : ℝ)) ^ 2 +
       48 * (D : ℝ) * (F + 12 * (D : ℝ)) ≤
       1280 * (L : ℝ) ^ 2 / B ^ 6 := by
    calc
      _ ≤ (2 / B ^ 6) * (16 * (L : ℝ)) ^ 2 +
          48 * ((L : ℝ) / B ^ 6) * (16 * (L : ℝ)) := by gcongr
      _ = _ := by ring
  have hy : 4 * (F + (d : ℝ) ^ 6 / (4 * F)) * ((T : ℝ) / (D : ℝ)) * Q ≤
      20 * (L : ℝ) ^ 2 / B ^ 5 := by
    calc
      _ ≤ 4 * (F + (d : ℝ) ^ 6 / (4 * F)) * ((T : ℝ) / (D : ℝ)) *
          ((D : ℝ) * (L : ℝ) / B ^ 6) := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ ≤ 4 * (5 * (L : ℝ)) * (B / (D : ℝ)) *
          ((D : ℝ) * (L : ℝ) / B ^ 6) := by gcongr
      _ = _ := by field_simp; ring
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hT (by norm_num : (0 : ℝ) ≤ 8))
    hx (by positivity) (by positivity)) hy).trans ?_
  field_simp
  linarith only [hB]

private lemma scale_bounds {L D : ℕ} {B : ℝ}
    (hB : 1000000 ≤ B) (hL : B ^ 42 ≤ (L : ℝ)) (hD : B ^ 16 ≤ (D : ℝ)) :
    1 ≤ L ∧ 1 ≤ D ∧ 1 ≤ ⌈B ^ 6⌉₊ ∧ ⌈B ^ 6⌉₊ ≤ 2 * D ∧
    (⌈B ^ 6⌉₊ : ℝ) ≤ B ^ 7 ∧ (⌈B ^ 6⌉₊ : ℝ) ^ 6 ≤ (L : ℝ) := by
  have hb : 1 ≤ B := by linarith
  have hl : 1 ≤ (L : ℝ) := (one_le_pow₀ hb).trans hL
  have hd : 1 ≤ (D : ℝ) := (one_le_pow₀ hb).trans hD
  have h6 : 1 ≤ B ^ 6 := one_le_pow₀ hb
  have hlower := h6.trans (Nat.le_ceil (B ^ 6))
  have hu : (⌈B ^ 6⌉₊ : ℝ) ≤ B ^ 7 := by
    calc
      _ ≤ B ^ 6 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ B ^ 6 * 2 := by linarith
      _ ≤ B ^ 6 * B := by gcongr; linarith
      _ = _ := by ring
  have hupper : (⌈B ^ 6⌉₊ : ℝ) ≤ 2 * (D : ℝ) :=
    hu.trans ((pow_le_pow_right₀ hb (by decide : 7 ≤ 16)).trans (hD.trans (by linarith)))
  refine ⟨by exact_mod_cast hl, by exact_mod_cast hd, by exact_mod_cast hlower,
    by exact_mod_cast hupper, hu, ?_⟩
  calc
    _ ≤ (B ^ 7) ^ 6 := by gcongr
    _ = B ^ 42 := by ring
    _ ≤ _ := hL

set_option maxHeartbeats 1600000 in
theorem directCost_le {L D T : ℕ} {C ε B : ℝ}
    (hB : 1000000 ≤ B) (hL : B ^ 42 ≤ (L : ℝ)) (hD : B ^ 16 ≤ (D : ℝ))
    (hDB : (D : ℝ) * B ^ 6 ≤ (L : ℝ)) (hT : (T : ℝ) ≤ B)
    (_hC : 0 < C) (hCB : C ≤ B)
    (hlog : ((Nat.log 2 L + 1 : ℕ) : ℝ) ≤ B)
    (hε : ((L : ℝ) * (2 * D)) ^ ε ≤ B) :
    directCost L D T ⌈B ^ 6⌉₊ C ε ≤ (L : ℝ) ^ 2 / B ^ 4 := by
  obtain ⟨hl, hd, _, _, hu, h6⟩ := scale_bounds hB hL hD
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hL1 : 1 ≤ (L : ℝ) := by exact_mod_cast hl
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have hL0 : 0 < (L : ℝ) := by linarith
  have hD0 : 0 < (D : ℝ) := by linarith
  unfold directCost
  apply linePrice_le hB hL1 hD1 hDB hT (Nat.le_ceil _) h6
  have ha : 4 * (⌈B ^ 6⌉₊ : ℝ) * L ≤ 4 * (D : ℝ) * L / B ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ 4 * B ^ 7 * L * B ^ 9 := by gcongr
      _ = 4 * B ^ 16 * L := by ring
      _ ≤ _ := by gcongr
  have hs : B ^ 10 * Real.sqrt (L : ℝ) ≤ L := by
    have he : B ^ 10 ≤ Real.sqrt (L : ℝ) :=
      Real.le_sqrt_of_sq_le ((show (B ^ 10) ^ 2 = B ^ 20 by ring).le.trans
        ((pow_le_pow_right₀ hb (by decide : 20 ≤ 42)).trans hL))
    exact (mul_le_mul_of_nonneg_right he (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hL0.le)
  have hz : ((Nat.log 2 L + 1 : ℕ) : ℝ) * Real.sqrt (L : ℝ) * (2 * D) ≤
      2 * (D : ℝ) * L / B ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ B * Real.sqrt (L : ℝ) * (2 * D) * B ^ 9 := by gcongr
      _ = 2 * (D : ℝ) * (B ^ 10 * Real.sqrt (L : ℝ)) := by ring
      _ ≤ _ := by gcongr
  have hh : (⌈B ^ 6⌉₊ : ℝ) ≤ (D : ℝ) * L / B ^ 9 := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ ≤ B ^ 7 * B ^ 9 := by gcongr
      _ = B ^ 16 := by ring
      _ ≤ _ := hD.trans (le_mul_of_one_le_right (by positivity) hL1)
  calc
    _ ≤ (D : ℝ) * L / B ^ 9 + 4 * B * B *
        (4 * (D : ℝ) * L / B ^ 9 + 2 * (D : ℝ) * L / B ^ 9) :=
      (add_le_add hh (mul_le_mul (mul_le_mul
        (mul_le_mul_of_nonneg_left hCB (by norm_num)) hε (by positivity) (by positivity))
        (add_le_add ha hz) (by positivity) (by positivity)))
    _ ≤ _ := by
      field_simp
      have h : 1 ≤ B ^ 2 := one_le_pow₀ hb
      nlinarith only [h, mul_le_mul_of_nonneg_right hB (sq_nonneg B)]

private lemma card_dyadic_le {A : Finset ℕ} {D T : ℕ} (h : A ⊆ oddSqfDyadicDiv D T) :
    (A.card : ℝ) ≤ 2 * D := by
  have hs : A ⊆ Finset.Icc 1 (2 * D) := by
    intro n hn
    obtain ⟨hn1, hn2, _⟩ := mem_oddSqf_iff.mp (Finset.mem_filter.mp (h hn)).1
    exact Finset.mem_Icc.mpr ⟨hn1, hn2.trans (Nat.sub_le _ _)⟩
  have hc := Finset.card_le_card hs
  rw [Nat.card_Icc] at hc
  exact_mod_cast (show A.card ≤ 2 * D by omega)

private lemma cost_with_diagonal {A : Finset ℕ} {L D T : ℕ} {B P : ℝ}
    (hB : 1000000 ≤ B) (hL : 1 ≤ L) (hDB : (D : ℝ) * B ^ 6 ≤ (L : ℝ))
    (hA : A ⊆ oddSqfDyadicDiv D T) (hP : P ≤ (L : ℝ) ^ 2 / B ^ 4) :
    P * (boxPrimOdd L).card + 2 * ((boxPrimOdd L).card : ℝ) * A.card ≤ (L : ℝ) ^ 4 / B ^ 3 := by
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hl : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have hl0 : 0 < (L : ℝ) := by linarith
  have ha : (A.card : ℝ) ≤ 2 * (L : ℝ) ^ 2 / B ^ 4 := by
    refine (card_dyadic_le hA).trans ?_
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = 2 * ((D : ℝ) * B ^ 4) := by ring
      _ ≤ 2 * ((D : ℝ) * B ^ 6) := by gcongr; norm_num
      _ ≤ 2 * (L : ℝ) := by gcongr
      _ ≤ _ := by nlinarith
  have hc := card_boxPrimOdd_le hL
  calc
    _ ≤ (L : ℝ) ^ 2 / B ^ 4 * (9 * (L : ℝ) ^ 2) +
        2 * (9 * (L : ℝ) ^ 2) * (2 * (L : ℝ) ^ 2 / B ^ 4) :=
      (add_le_add (mul_le_mul hP hc (by positivity) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left hc (by norm_num)) ha (by positivity) (by positivity)))
    _ ≤ _ := by field_simp; linarith only [hB]

def pvPrice (L D T d : ℕ) : ℝ :=
  linePrice L D T d ((d : ℝ) * (2 * (L : ℝ) + 1) +
    16 * (T : ℝ) ^ 2 * (D : ℝ) ^ 2 * (Real.log ((2 * (D : ℝ)) ^ 2) + 2))

theorem pv_energy {L D T d : ℕ} (hD : 1 ≤ D) (hd : 1 ≤ d) (hdD : d ≤ 2 * D)
    (α : ℤ × ℤ → ℂ) (hα : ∀ x, ‖α x‖ ≤ 1) :
    jacobiLineEnergy (oddSqfDyadicDiv D T) (boxPrimOdd L) α ≤
      pvPrice L D T d * (boxPrimOdd L).card := by
  let S := boxPrimOdd L
  let R := Finset.Icc (-(L : ℤ)) (L : ℤ) ×ˢ Finset.Icc (-(L : ℤ)) (L : ℤ)
  have hsub : S ⊆ R := Finset.filter_subset _ _
  let β := fun x => if x ∈ S then α x else 0
  have heq (m t : ℕ) :
      (∑ x ∈ S, if (m : ℤ) ∣ (x.2 - (t : ℤ) * x.1) then α x * (jacobiSym x.1 m : ℂ) else 0) =
        ∑ x ∈ R, if (m : ℤ) ∣ (x.2 - (t : ℤ) * x.1) then β x * (jacobiSym x.1 m : ℂ) else 0 := by
    refine Eq.trans ?_ (Finset.sum_subset hsub ?_)
    · exact Finset.sum_congr rfl fun x hx => by simp only [β, hx, ↓reduceIte]
    · intro x _ hx
      simp [β, hx]
  have hb : (∑ x ∈ R, ‖β x‖ ^ 2) ≤ S.card := by
    rw [← Finset.sum_subset hsub (fun x _ hx => by simp [β, hx] : ∀ x ∈ R, x ∉ S → ‖β x‖ ^ 2 = 0)]
    calc
      _ ≤ ∑ _x ∈ S, (1 : ℝ) := Finset.sum_le_sum fun x hx => by
        simp only [β, hx, ↓reduceIte]
        exact pow_le_one₀ (norm_nonneg _) (hα _)
      _ = _ := by simp
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  have hlog : 0 ≤ Real.log ((2 * (D : ℝ)) ^ 2) := Real.log_nonneg (by nlinarith)
  have hc : 0 ≤ pvPrice L D T d := by unfold pvPrice linePrice; dsimp only; positivity
  have h := primal_jacobi_line_l2_pv (L := L) (T_τ := T) hD hd hdD β
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left hb hc))
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun t _ =>
    congrArg (fun a : ℂ => ‖a‖ ^ 2) (heq m t)

set_option maxHeartbeats 1200000 in
theorem pvPrice_le {L D T : ℕ} {B : ℝ}
    (hB : 1000000 ≤ B) (hDL : (D : ℝ) ^ 4 ≤ L)
    (hD : B ^ 16 ≤ (D : ℝ)) (hT : (T : ℝ) ≤ B) :
    pvPrice L D T ⌈B ^ 6⌉₊ ≤ (L : ℝ) ^ 2 / B ^ 4 := by
  have hb : 1 ≤ B := by linarith
  have hb0 : 0 < B := by linarith
  have hd : 1 ≤ (D : ℝ) := (one_le_pow₀ hb).trans hD
  have hl : 1 ≤ (L : ℝ) := (one_le_pow₀ hd).trans hDL
  have hL : B ^ 42 ≤ (L : ℝ) := by
    calc
      _ ≤ B ^ 64 := pow_le_pow_right₀ hb (by decide)
      _ = (B ^ 16) ^ 4 := by ring
      _ ≤ (D : ℝ) ^ 4 := by gcongr
      _ ≤ _ := hDL
  obtain ⟨_, _, _, _, hu, h6⟩ := scale_bounds hB hL hD
  have hdb : (D : ℝ) * B ^ 6 ≤ (L : ℝ) := by
    have h6d := (pow_le_pow_right₀ hb (by decide : 6 ≤ 16)).trans hD
    calc
      _ ≤ (D : ℝ) * D := by gcongr
      _ = (D : ℝ) ^ 2 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hd (by decide : 2 ≤ 4)).trans hDL
  unfold pvPrice
  apply linePrice_le hB hl hd hdb hT (Nat.le_ceil _) h6
  have hlog : Real.log ((2 * (D : ℝ)) ^ 2) + 2 ≤ 6 * (D : ℝ) := by
    rw [Real.log_pow]
    push_cast
    linarith only [hd, Real.log_le_sub_one_of_pos (show 0 < 2 * (D : ℝ) by positivity)]
  have hmain : (⌈B ^ 6⌉₊ : ℝ) * (2 * (L : ℝ) + 1) ≤
      (D : ℝ) * (L : ℝ) / B ^ 6 / 2 := by
    have h14 := (pow_le_pow_right₀ hb (by decide : 14 ≤ 16)).trans hD
    calc
      _ ≤ B ^ 7 * (3 * (L : ℝ)) := by gcongr; linarith
      _ ≤ B ^ 14 * (L : ℝ) / B ^ 6 / 2 := by
        have hl0 : 0 < (L : ℝ) := by linarith
        field_simp
        linarith
      _ ≤ _ := by gcongr
  have hsmall : 192 * B ^ 8 * (D : ℝ) ^ 2 ≤ (L : ℝ) := by
    have h9 := (pow_le_pow_right₀ hb (by decide : 9 ≤ 16)).trans hD
    calc
      _ ≤ B * B ^ 8 * (D : ℝ) ^ 2 := by gcongr; linarith
      _ = B ^ 9 * (D : ℝ) ^ 2 := by ring
      _ ≤ (D : ℝ) * (D : ℝ) ^ 2 := by gcongr
      _ = (D : ℝ) ^ 3 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hd (by decide : 3 ≤ 4)).trans hDL
  have htail : 16 * (T : ℝ) ^ 2 * (D : ℝ) ^ 2 *
      (Real.log ((2 * (D : ℝ)) ^ 2) + 2) ≤
      (D : ℝ) * (L : ℝ) / B ^ 6 / 2 := by
    calc
      _ ≤ 16 * (T : ℝ) ^ 2 * (D : ℝ) ^ 2 * (6 * (D : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog (by positivity)
      _ ≤ 16 * B ^ 2 * (D : ℝ) ^ 2 * (6 * (D : ℝ)) := by gcongr
      _ ≤ _ := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (by positivity)]
        convert mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (D : ℝ)) using 1
        ring
  exact (add_le_add hmain htail).trans (le_of_eq (add_halves _))

private lemma power_at_top {r : ℝ} (hr : 0 < r) (C : ℝ) :
    ∀ᶠ N : ℕ in atTop, C ≤ (N : ℝ) ^ r :=
  ((tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop C)

/-- The integer cutoff covers every modulus in the full doubled interval. -/
theorem eventually_divisor_cover {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ∀ (n : ℕ), 1 ≤ n → n ≤ 2 * N →
      n.divisors.card ≤ ⌊(N : ℝ) ^ r⌋₊ := by
  obtain ⟨C, hC, hdiv⟩ := divisors_card_le_rpow (show 0 < r / 2 by positivity)
  filter_upwards [power_at_top (show 0 < r / 2 by positivity) (C * 2 ^ (r / 2)),
    eventually_ge_atTop 1] with N hc hN
  intro n hn hmax
  apply Nat.le_floor
  have hn0 : 0 < (N : ℝ) := by exact_mod_cast hN
  calc
    _ ≤ C * (n : ℝ) ^ (r / 2) := hdiv n hn
    _ ≤ C * (2 * (N : ℝ)) ^ (r / 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast hmax) (by positivity)) hC.le
    _ = C * 2 ^ (r / 2) * (N : ℝ) ^ (r / 2) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hn0.le, mul_assoc]
    _ ≤ (N : ℝ) ^ (r / 2) * (N : ℝ) ^ (r / 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hn0, add_halves]

private lemma dyadic_cover {D N b T : ℕ} {A : Finset ℕ}
    (hD : 1 ≤ D) (hDN : D ≤ N)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ 2 * N → n.divisors.card ≤ T)
    (hA : ∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n)
    (hdy : ∀ n ∈ A, D ≤ n ∧ n < 2 * D) : A ⊆ oddSqfDyadicDiv D T := by
  intro n hn
  obtain ⟨ho, hs, _⟩ := hA n hn
  obtain ⟨hlo, hhi⟩ := hdy n hn
  exact Finset.mem_filter.mpr ⟨mem_oddSqf_iff.mpr ⟨hD.trans hlo, by omega,
    (Nat.odd_mul.mp ho).2, (Nat.squarefree_mul_iff.mp hs).2.2⟩, hlo,
      hdiv n (hD.trans hlo) (by omega)⟩

private lemma selected_energy_bound {X z₀ H M g L D T b : ℕ} {A : Finset ℕ}
    {α : ℕ → ℝ} {B P : ℝ} (hX : 100000 ≤ X) (hα : TypeIIAlphaSpec X M α)
    (hL : Nat.sqrt (2 * M) ≤ L) (z : ℝ × ℝ) (hb : 1 ≤ b)
    (hA : ∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n)
    (hm : A ⊆ oddSqfDyadicDiv D T)
    (hB : 1000000 ≤ B) (hl : 1 ≤ L) (hDB : (D : ℝ) * B ^ 6 ≤ (L : ℝ))
    (hP : P ≤ (L : ℝ) ^ 2 / B ^ 4)
    (he : ∀ β : ℤ × ℤ → ℂ, (∀ x, ‖β x‖ ≤ 1) →
      jacobiLineEnergy (oddSqfDyadicDiv D T) (boxPrimOdd L) β ≤ P * (boxPrimOdd L).card) :
    |selectedSum X z₀ H M g α z (block b A)| ≤
      z8EvenOdd.card * ((L : ℝ) ^ 4 / B ^ 3) / (boxP1 X : ℝ) ^ 2 := by
  rw [selected_block X z₀ H M g α z hb hA]
  have hh : ∀ β : ℤ × ℤ → ℂ, (∀ x, ‖β x‖ ≤ 1) →
      jacobiLineEnergy A (boxPrimOdd L) β ≤ P * (boxPrimOdd L).card := by
    intro β hβ
    refine le_trans ?_ (he β hβ)
    exact Finset.sum_le_sum_of_subset_of_nonneg hm fun _ _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine (weighted_bound hX hα hL (det_bound (fun _ h =>
    (mem_oddSqf_iff.mp (Finset.mem_filter.mp (hm h)).1).1) hh g) z _ (twist_le b)).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (cost_with_diagonal hB hl hDB hm hP) (by positivity)) (sq_nonneg _)

private lemma rpow_pow_eq {X : ℝ} (hX : 0 ≤ X) (r : ℝ) (k : ℕ) :
    (X ^ r) ^ k = X ^ (r * (k : ℝ)) := by
  rw [Real.rpow_mul hX, Real.rpow_natCast]

/-- No exceptional moduli are removed from the block, including at the lower end. -/
theorem eventually_selected_pv :
    ∀ᶠ D : ℕ in atTop, ∀ {X z₀ H M g L b : ℕ} {A : Finset ℕ} {α : ℕ → ℝ},
    (D : ℝ) ^ 4 ≤ L → 100000 ≤ X → TypeIIAlphaSpec X M α → Nat.sqrt (2 * M) ≤ L →
    ∀ z : ℝ × ℝ, 1 ≤ b → (∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) →
    (∀ n ∈ A, D ≤ n ∧ n < 2 * D) →
    |selectedSum X z₀ H M g α z (block b A)| ≤
      z8EvenOdd.card * ((L : ℝ) ^ 4 / (D : ℝ) ^ ((3 : ℝ) / 16)) / (boxP1 X : ℝ) ^ 2 := by
  filter_upwards [eventually_ge_atTop 1,
    power_at_top (by norm_num : (0 : ℝ) < 1 / 16) 1000000,
    eventually_divisor_cover (by norm_num : (0 : ℝ) < 1 / 16)] with D hd hB hdiv
  intro X z₀ H M g L b A α hDL hX hα hL z hb hA hdy
  let B := (D : ℝ) ^ ((1 : ℝ) / 16)
  have hb1 : 1 ≤ B := by change 1000000 ≤ B at hB; linarith
  have hd1 : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have h16 : B ^ 16 = (D : ℝ) := by
    unfold B
    rw [rpow_pow_eq (by positivity)]
    norm_num
  have h3 : B ^ 3 = (D : ℝ) ^ ((3 : ℝ) / 16) := by
    unfold B
    rw [rpow_pow_eq (by positivity)]
    norm_num
  have h42 : B ^ 42 ≤ (L : ℝ) := by
    refine (pow_le_pow_right₀ hb1 (by decide : 42 ≤ 64)).trans ?_
    rw [show B ^ 64 = (B ^ 16) ^ 4 by ring, h16]
    exact hDL
  obtain ⟨hl, _, hd₀, hd₀', _, _⟩ := scale_bounds hB h42 h16.le
  have hdb : (D : ℝ) * B ^ 6 ≤ (L : ℝ) := by
    have h6d := (pow_le_pow_right₀ hb1 (by decide : 6 ≤ 16)).trans h16.le
    calc
      _ ≤ (D : ℝ) * D := by gcongr
      _ = (D : ℝ) ^ 2 := by ring
      _ ≤ _ := (pow_le_pow_right₀ hd1 (by decide : 2 ≤ 4)).trans hDL
  rw [← h3]
  exact selected_energy_bound hX hα hL z hb hA (dyadic_cover hd le_rfl hdiv hA hdy)
    hB hl hdb (pvPrice_le hB hDL h16.le (Nat.floor_le (by positivity)))
      (pv_energy hd hd₀ hd₀')

private lemma eventually_log_bound {r : ℝ} (hr : 0 < r) :
    ∀ᶠ N : ℕ in atTop, ((Nat.log 2 N + 1 : ℕ) : ℝ) ≤ (N : ℝ) ^ r := by
  obtain ⟨C, _, hlog⟩ := nat_log2_add_one_le_rpow (show 0 < r / 2 by positivity)
  filter_upwards [power_at_top (by positivity : 0 < r / 2) C, eventually_ge_atTop 1] with N hc hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  push_cast
  calc
    _ ≤ C * (N : ℝ) ^ (r / 2) := hlog N hN
    _ ≤ (N : ℝ) ^ (r / 2) * (N : ℝ) ^ (r / 2) :=
      mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add hn, add_halves]

set_option maxHeartbeats 1400000 in
/-- The direct method admits an explicit choice on any power interval.
The upper endpoint is flexible and may approach the box side. -/
theorem eventually_direct_block {σ ε C : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 1000)
    (hC : 0 < C) (hε : 0 < ε) (hε' : ε ≤ σ / 3) :
    ∀ᶠ L : ℕ in atTop, ∀ {D b : ℕ} {A : Finset ℕ},
    (L : ℝ) ^ (16 * σ) ≤ D → (D : ℝ) ≤ (L : ℝ) ^ (1 - 6 * σ) →
    1 ≤ b → (∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) →
    (∀ n ∈ A, D ≤ n ∧ n < 2 * D) →
    ∃ v : Block L, v.b = b ∧ v.A = A ∧ v.D = D ∧
      v.cost C ε ≤ (L : ℝ) ^ 4 / (L : ℝ) ^ (3 * σ) := by
  filter_upwards [eventually_ge_atTop 2, power_at_top hσ 1000000, power_at_top hσ C,
    eventually_log_bound hσ, eventually_divisor_cover hσ] with L hL hB hc hlog hdiv
  intro D b A hlo hhi hb hA hdy
  let B := (L : ℝ) ^ σ
  have hL2 : 2 ≤ (L : ℝ) := by exact_mod_cast hL
  have hl : 1 ≤ (L : ℝ) := by linarith
  have hl0 : 0 < (L : ℝ) := by linarith
  have h42 : B ^ 42 ≤ (L : ℝ) := by
    rw [show B ^ 42 = (L : ℝ) ^ (σ * 42) by
      simpa using rpow_pow_eq hl0.le σ 42]
    exact (Real.rpow_le_rpow_of_exponent_le hl (by linarith : σ * 42 ≤ 1)).trans_eq
      (Real.rpow_one _)
  have h16 : B ^ 16 ≤ (D : ℝ) := by
    unfold B
    rw [rpow_pow_eq hl0.le]
    convert hlo using 2
    push_cast
    ring
  obtain ⟨hl', hd, hd₀, hd₀', _, _⟩ := scale_bounds hB h42 h16
  have hdl : (D : ℝ) ≤ L := hhi.trans
    ((Real.rpow_le_rpow_of_exponent_le hl (by linarith : 1 - 6 * σ ≤ 1)).trans_eq
      (Real.rpow_one _))
  have hDB : (D : ℝ) * B ^ 6 ≤ L := by
    unfold B
    rw [rpow_pow_eq hl0.le]
    calc
      _ ≤ (L : ℝ) ^ (1 - 6 * σ) * (L : ℝ) ^ (σ * (6 : ℕ)) :=
        mul_le_mul_of_nonneg_right hhi (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hl0]
        push_cast
        rw [show 1 - 6 * σ + σ * 6 = 1 by ring, Real.rpow_one]
  have hk : ((L : ℝ) * (2 * D)) ^ ε ≤ B := by
    calc
      _ ≤ ((L : ℝ) * (L * (L : ℝ))) ^ ε := by gcongr
      _ = ((L : ℝ) ^ 3) ^ ε := by ring_nf
      _ = (L : ℝ) ^ (3 * ε) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hl0.le]
        norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hl (by linarith)
  have hm := dyadic_cover hd (show D ≤ L by exact_mod_cast hdl) hdiv hA hdy
  let v : Block L := ⟨b, A, D, .direct ⌊B⌋₊ ⌈B ^ 6⌉₊ hl' hd hd₀ hd₀', hb, hA, hm⟩
  have h3 : B ^ 3 = (L : ℝ) ^ (3 * σ) := by
    unfold B
    rw [rpow_pow_eq hl0.le]
    push_cast
    rw [mul_comm σ]
  refine ⟨v, rfl, rfl, rfl, ?_⟩
  rw [← h3]
  exact cost_with_diagonal hB hl' hDB hm
    (directCost_le hB h42 h16 hDB (Nat.floor_le (by positivity)) hC hc hlog hk)

theorem eventually_selected_direct {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 1000) :
    ∀ᶠ L : ℕ in atTop, ∀ {X z₀ H M g D b : ℕ} {A : Finset ℕ} {α : ℕ → ℝ},
    (L : ℝ) ^ (16 * σ) ≤ D → (D : ℝ) ≤ (L : ℝ) ^ (1 - 6 * σ) →
    100000 ≤ X → TypeIIAlphaSpec X M α → Nat.sqrt (2 * M) ≤ L →
    ∀ z : ℝ × ℝ, 1 ≤ b → (∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) →
    (∀ n ∈ A, D ≤ n ∧ n < 2 * D) →
    |selectedSum X z₀ H M g α z (block b A)| ≤
      z8EvenOdd.card * ((L : ℝ) ^ 4 / (L : ℝ) ^ (3 * σ)) / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨C, hC, hsum⟩ := selected_block_bound (by positivity : 0 < σ / 3)
  filter_upwards [eventually_direct_block hσ hσ' hC (by positivity : 0 < σ / 3) le_rfl]
    with L h
  intro X z₀ H M g D b A α hlo hhi hX hα hL z hb hA hdy
  obtain ⟨v, hv, hA', _, hc⟩ := h hlo hhi hb hA hdy
  rw [← hv, ← hA']
  exact (hsum hX hα hL z v).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hc (by positivity)) (sq_nonneg _))

lemma eventually_side_lower :
    ∀ᶠ X : ℕ in atTop, ∀ {M L : ℕ} {δ : ℝ}, 0 ≤ δ →
      ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M → Nat.sqrt (2 * M) ≤ L →
      (X : ℝ) ^ ((1 : ℝ) / 10) ≤ L := by
  filter_upwards [eventually_ge_atTop 1, power_at_top (by norm_num : (0 : ℝ) < 1 / 20) 4]
    with X hX h4
  intro M L δ hδ hM hL
  have hx : 1 ≤ (X : ℝ) := by exact_mod_cast hX
  have hx0 : 0 < (X : ℝ) := by linarith
  have hm : 1 ≤ M := by
    refine le_trans (Nat.le_floor ?_) hM
    rw [Nat.cast_one]
    exact Real.one_le_rpow hx (by positivity)
  have hs : 2 * M < (L + 1) ^ 2 := by
    rw [sq]
    exact (Nat.lt_succ_sqrt (2 * M)).trans_le (Nat.mul_le_mul (by omega) (by omega))
  have hl : 1 ≤ L := by by_contra! hh; interval_cases L; norm_num at hs; omega
  have hm1 : 1 ≤ (M : ℝ) := by exact_mod_cast hm
  have hl1 : 1 ≤ (L : ℝ) := by exact_mod_cast hl
  have hs' : 2 * (M : ℝ) < ((L : ℝ) + 1) ^ 2 := by exact_mod_cast hs
  have h : 4 * ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by
    calc
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 20) * ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ 2 := by gcongr
      _ = (X : ℝ) ^ ((1 : ℝ) / 4) := by
        rw [rpow_pow_eq hx0.le, ← Real.rpow_add hx0]
        norm_num
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 4 + δ) :=
        Real.rpow_le_rpow_of_exponent_le hx (by linarith)
      _ ≤ (M : ℝ) + 1 := (Nat.lt_floor_add_one _).le.trans
        (add_le_add_left (by exact_mod_cast hM) _)
      _ ≤ _ := by nlinarith
  exact le_of_sq_le_sq (by linarith) (by positivity)

private lemma log_middle {X D : ℕ} (hlog : 2 ≤ Real.log X)
    (hD : (Real.log X) ^ 2000 ≤ 2 * (D : ℝ)) :
    Real.log X ≤ (D : ℝ) ∧ (Real.log X) ^ 300 ≤ (D : ℝ) ^ ((3 : ℝ) / 16) := by
  have h1 : 1 ≤ Real.log X := by linarith
  have hu : (Real.log X) ^ 1600 ≤ (D : ℝ) := by
    have hh : 2 * (Real.log X) ^ 1600 ≤ 2 * (D : ℝ) := by
      calc
        _ ≤ (Real.log X) ^ 400 * (Real.log X) ^ 1600 := by
          exact mul_le_mul_of_nonneg_right (hlog.trans (le_self_pow₀ h1 (by decide)))
            (by positivity)
        _ = (Real.log X) ^ 2000 := by rw [← pow_add]
        _ ≤ _ := hD
    linarith
  refine ⟨(le_self_pow₀ h1 (by decide)).trans hu, ?_⟩
  calc
    _ = ((Real.log X) ^ 1600) ^ ((3 : ℝ) / 16) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast_mul (by positivity : 0 ≤ Real.log X)]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hu (by norm_num)

set_option maxHeartbeats 1500000 in
/-- One uniform bound covers the entire middle range, including incomplete
dyadic blocks. The variable σ can be chosen after the endpoint is fixed. -/
theorem eventually_selected_middle {σ : ℝ} (hσ : 0 < σ) (hσ' : σ ≤ 1 / 1000) :
    ∀ᶠ X : ℕ in atTop, ∀ {z₀ H M g L D b : ℕ} {A : Finset ℕ} {α : ℕ → ℝ} {δ : ℝ},
      0 ≤ δ → ⌊(X : ℝ) ^ ((1 : ℝ) / 4 + δ)⌋₊ ≤ M →
      TypeIIAlphaSpec X M α → Nat.sqrt (2 * M) ≤ L →
      (Real.log X) ^ 2000 ≤ 2 * (D : ℝ) → (D : ℝ) ≤ (L : ℝ) ^ (1 - 6 * σ) →
      ∀ z : ℝ × ℝ, 1 ≤ b → (∀ n ∈ A, Odd (b * n) ∧ Squarefree (b * n) ∧ 2 ≤ b * n) →
      (∀ n ∈ A, D ≤ n ∧ n < 2 * D) →
      |selectedSum X z₀ H M g α z (block b A)| ≤
        z8EvenOdd.card * ((L : ℝ) ^ 4 / (Real.log X) ^ 300) / (boxP1 X : ℝ) ^ 2 := by
  obtain ⟨D₀, hpv⟩ := eventually_atTop.1 eventually_selected_pv
  obtain ⟨L₀, hdir⟩ := eventually_atTop.1 (eventually_selected_direct hσ hσ')
  obtain ⟨X₀, hX₀, hpow⟩ := eventually_mul_log_add_one_pow_le_rpow 1 300
    (by positivity : 0 < (1 : ℝ) / 10 * (3 * σ))
  have hloglim : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop X₀, eventually_side_lower,
    power_at_top (by norm_num : (0 : ℝ) < 1 / 10) (L₀ : ℝ),
    hloglim.eventually (eventually_ge_atTop (max 2 (D₀ : ℝ)))] with X hx hside hlow hlog
  intro z₀ H M g L D b A α δ hδ hM hα hL hlo hhi z hb hA hdy
  have hX := hX₀.trans hx
  have hlog2 := (le_max_left _ _).trans hlog
  have ht : 0 < Real.log X := by linarith
  have hl := hside hδ hM hL
  have hl₀ : L₀ ≤ L := by exact_mod_cast hlow.trans hl
  obtain ⟨hd, hpd⟩ := log_middle hlog2 hlo
  have hd₀ : D₀ ≤ D := by exact_mod_cast ((le_max_right _ _).trans hlog).trans hd
  by_cases hs : (D : ℝ) ^ 4 ≤ L
  · refine (hpv D hd₀ hs hX hα hL z hb hA hdy).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hpd) (by positivity))
      (sq_nonneg _)
  have hl1 : 1 ≤ (L : ℝ) := (Real.one_le_rpow (by exact_mod_cast (show 1 ≤ X by omega))
    (by norm_num : (0 : ℝ) ≤ 1 / 10)).trans hl
  have hld : (L : ℝ) ^ (16 * σ) ≤ D := by
    calc
      _ ≤ (L : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow_of_exponent_le hl1 (by linarith)
      _ ≤ ((D : ℝ) ^ 4) ^ ((1 : ℝ) / 4) :=
        Real.rpow_le_rpow (by positivity) (le_of_not_ge hs) (by norm_num)
      _ = _ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ (D : ℝ))]
        norm_num
  have hpl : (Real.log X) ^ 300 ≤ (L : ℝ) ^ (3 * σ) := by
    calc
      _ ≤ 1 * (Real.log X + 1) ^ 300 := by rw [one_mul]; gcongr; linarith
      _ ≤ (X : ℝ) ^ ((1 : ℝ) / 10 * (3 * σ)) := hpow X hx
      _ = ((X : ℝ) ^ ((1 : ℝ) / 10)) ^ (3 * σ) := Real.rpow_mul (by positivity) _ _
      _ ≤ _ := Real.rpow_le_rpow (by positivity) hl (by positivity)
  exact (hdir L hl₀ hld hhi hX hα hL z hb hA hdy).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hpl) (by positivity))
      (sq_nonneg _))

end WeightedJacobi
end
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4

namespace Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
namespace WeightedJacobi.DetMesh
open scoped Classical
noncomputable section

abbrev Point := (ℤ × ℤ) × (ℤ × ℤ)
abbrev Index := Point × Point
private def axis (T E : ℕ) := Finset.Icc (-(T : ℤ)) T ×ˢ Finset.Ico (0 : ℤ) (2 ^ E)
def cells (T E : ℕ) : Finset Index :=
  let A := axis T E ×ˢ axis T E
  A ×ˢ A

private def step (M T : ℕ) := Real.sqrt (2 * (M : ℝ)) / T
private def code (M T E : ℕ) (v : ℤ) := (⌊(v : ℝ) / step M T⌋, v % 2 ^ E)
private def point (M T E : ℕ) (z : GaussianInt) : Point :=
  (code M T E z.re, code M T E z.im)

def index (M T E : ℕ) (x y : GaussianInt) : Index := (point M T E x, point M T E y)
def left (M T E : ℕ) (i : Index) :=
  (primaryPrimitiveSet M).filter fun x => point M T E x = i.1
def right (M T E : ℕ) (i : Index) :=
  (primaryPrimitiveSet M).filter fun y => point M T E y = i.2

def mods (M T E R U : ℕ) (i : Index) : Finset ℕ :=
  (Finset.Icc 1 U).filter fun d =>
    ∃ x ∈ left M T E i, ∃ y ∈ right M T E i, oddPart x y < d * R

def keep (M T E R U : ℕ) (x y : GaussianInt) (d : ℕ) : Prop :=
  d ∈ mods M T E R U (index M T E x y)

variable {M T E R U d : ℕ} {x y a b : GaussianInt} {i : Index}

theorem card_le (hT : 1 ≤ T) (hE : 2 ^ E ≤ 2 * T) :
    (cells T E).card ≤ (100 * T) ^ 12 := by
  have hc : (axis T E).card = (2 * T + 1) * 2 ^ E := by
    unfold axis
    rw [Finset.card_product, Int.card_Icc, Int.card_Ico]
    rw [sub_zero, show (2 : ℤ) ^ E = ((2 ^ E : ℕ) : ℤ) by push_cast; rfl, Int.toNat_natCast]
    congr 1
    omega
  unfold cells
  simp only [Finset.card_product, hc]
  have ha : (2 * T + 1) * 2 ^ E ≤ (100 * T) ^ 3 := by
    refine le_trans (Nat.mul_le_mul (by omega : 2 * T + 1 ≤ 100 * T) (hE.trans
      (by omega : 2 * T ≤ 100 * T))) ?_
    rw [← sq]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul ha ha) (Nat.mul_le_mul ha ha)) ?_
  rw [← pow_add, ← pow_add]

private lemma coord (hx : x ∈ primaryPrimitiveSet M) :
    |(x.re : ℝ)| ≤ Real.sqrt (2 * M) ∧ |(x.im : ℝ)| ≤ Real.sqrt (2 * M) := by
  have h := (mem_primaryPrimitiveSet_iff.mp hx).2.1
  have hn : x.re ^ 2 + x.im ^ 2 ≤ 2 * (M : ℤ) := by
    simpa [Zsqrtd.norm, sq] using h
  have hu : (x.re : ℝ) ^ 2 + (x.im : ℝ) ^ 2 ≤ 2 * M := by exact_mod_cast hn
  constructor <;> rw [Real.le_sqrt (by positivity) (by positivity), sq_abs] <;> nlinarith

private lemma code_mem (hM : 1 ≤ M) (hT : 1 ≤ T) (E : ℕ) {v : ℤ}
    (hv : |(v : ℝ)| ≤ Real.sqrt (2 * M)) : code M T E v ∈ axis T E := by
  have hs : 0 < step M T := by unfold step; positivity
  have hu : |(v : ℝ) / step M T| ≤ T := by
    rw [abs_div, abs_of_pos hs, div_le_iff₀ hs]
    unfold step
    rwa [mul_div_cancel₀ _ (by positivity)]
  obtain ⟨hl, hr⟩ := abs_le.mp hu
  refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, ?_⟩,
    Finset.mem_Ico.mpr ⟨Int.emod_nonneg _ (by positivity), Int.emod_lt_of_pos _ (by positivity)⟩⟩
  · push_cast
    exact hl
  · exact_mod_cast (Int.floor_le _).trans hr

theorem index_mem (hM : 1 ≤ M) (hT : 1 ≤ T) (E : ℕ)
    (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M) :
    index M T E x y ∈ cells T E :=
  Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨code_mem hM hT E (coord hx).1,
    code_mem hM hT E (coord hx).2⟩, Finset.mem_product.mpr ⟨code_mem hM hT E (coord hy).1,
    code_mem hM hT E (coord hy).2⟩⟩

lemma mem_iff (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M) :
    x ∈ left M T E i ∧ y ∈ right M T E i ↔ index M T E x y = i := by
  rw [show index M T E x y = (point M T E x, point M T E y) from rfl, Prod.ext_iff]
  simp only [left, right, Finset.mem_filter, hx, hy, true_and]

lemma left_sub (M T E : ℕ) (i : Index) : left M T E i ⊆ primaryPrimitiveSet M :=
  Finset.filter_subset _ _

lemma right_sub (M T E : ℕ) (i : Index) : right M T E i ⊆ primaryPrimitiveSet M :=
  Finset.filter_subset _ _

lemma mods_sub (M T E R U : ℕ) (i : Index) : mods M T E R U i ⊆ Finset.Icc 1 U :=
  Finset.filter_subset _ _

theorem keep_of_lt (T E : ℕ) (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (hd : d ∈ Finset.Icc 1 U) (h : oddPart x y < d * R) : keep M T E R U x y d := by
  have hm := (mem_iff (T := T) (E := E) hx hy).mpr rfl
  exact Finset.mem_filter.mpr ⟨hd, x, hm.1, y, hm.2, h⟩

private lemma coord_close {v w : ℤ} (hM : 1 ≤ M) (hT : 1 ≤ T)
    (he : code M T E v = code M T E w) : |(v : ℝ) - w| ≤ step M T := by
  have hh : 0 < step M T := by unfold step; positivity
  have h : ⌊(v : ℝ) / step M T⌋ = ⌊(w : ℝ) / step M T⌋ := congrArg Prod.fst he
  have hv := Int.floor_le ((v : ℝ) / step M T)
  have hw := Int.floor_le ((w : ℝ) / step M T)
  have hv' := Int.lt_floor_add_one ((v : ℝ) / step M T)
  have hw' := Int.lt_floor_add_one ((w : ℝ) / step M T)
  rw [h] at hv hv'
  rw [← div_le_one hh, ← abs_of_pos hh, ← abs_div, sub_div, abs_le]
  constructor <;> linarith

private lemma prod_close {v w v' w' h B : ℝ} (hv : |v - v'| ≤ h) (hw : |w - w'| ≤ h)
    (hv' : |v'| ≤ B) (hw' : |w| ≤ B) :
    |v * w - v' * w'| ≤ 2 * h * B := by
  rw [show v * w - v' * w' = (v - v') * w + (w - w') * v' by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul, add_mul]
  exact add_le_add (mul_le_mul hv hw' (abs_nonneg _) ((abs_nonneg _).trans hv))
    (mul_le_mul hw hv' (abs_nonneg _) ((abs_nonneg _).trans hw))

private lemma det_close (hM : 1 ≤ M) (hT : 1 ≤ T)
    (ha : a ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M)
    (he : index M T E x y = index M T E a b) :
    |(detIm x y : ℝ) - detIm a b| ≤ 100 * (M : ℝ) / T := by
  have hxa := congrArg Prod.fst he
  have hyb := congrArg Prod.snd he
  have hx₁ := coord_close (v := x.re) (w := a.re) (E := E) hM hT (congrArg Prod.fst hxa)
  have hx₂ := coord_close (v := x.im) (w := a.im) (E := E) hM hT (congrArg Prod.snd hxa)
  have hy₁ := coord_close (v := y.re) (w := b.re) (E := E) hM hT (congrArg Prod.fst hyb)
  have hy₂ := coord_close (v := y.im) (w := b.im) (E := E) hM hT (congrArg Prod.snd hyb)
  have h₁ := prod_close hx₂ hy₁ (coord ha).2 (coord hy).1
  have h₂ := prod_close hx₁ hy₂ (coord ha).1 (coord hy).2
  unfold detIm
  push_cast
  rw [sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add h₁ h₂).trans ?_)
  unfold step
  calc
    _ = 4 * Real.sqrt (2 * M) ^ 2 / T := by ring
    _ ≤ _ := by
      rw [Real.sq_sqrt (by positivity)]
      exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) M]) (by positivity)

private lemma det_mod (he : index M T E x y = index M T E a b) :
    detIm x y ≡ detIm a b [ZMOD (2 : ℤ) ^ E] := by
  have hxa := congrArg Prod.fst he
  have hyb := congrArg Prod.snd he
  have hx₁ : x.re ≡ a.re [ZMOD (2 : ℤ) ^ E] := congrArg Prod.snd (congrArg Prod.fst hxa)
  have hx₂ : x.im ≡ a.im [ZMOD (2 : ℤ) ^ E] := congrArg Prod.snd (congrArg Prod.snd hxa)
  have hy₁ : y.re ≡ b.re [ZMOD (2 : ℤ) ^ E] := congrArg Prod.snd (congrArg Prod.fst hyb)
  have hy₂ : y.im ≡ b.im [ZMOD (2 : ℤ) ^ E] := congrArg Prod.snd (congrArg Prod.snd hyb)
  exact (hx₂.mul hy₁).sub (hx₁.mul hy₂)

private lemma ord_same {u v : ℤ} (hm : u ≡ v [ZMOD (2 : ℤ) ^ E])
    (hu : ¬ 2 ^ E ∣ u.natAbs) :
    u.natAbs.factorization 2 < E ∧ u.natAbs.factorization 2 = v.natAbs.factorization 2 := by
  have hd (k : ℕ) (hk : k ≤ E) : 2 ^ k ∣ u.natAbs ↔ 2 ^ k ∣ v.natAbs := by
    rw [← Int.natCast_dvd, ← Int.natCast_dvd, Nat.cast_pow, Nat.cast_ofNat]
    exact (hm.of_dvd (pow_dvd_pow (2 : ℤ) hk)).dvd_iff
  have hv : ¬ 2 ^ E ∣ v.natAbs := mt (hd E le_rfl).mpr hu
  have hu₀ : u.natAbs ≠ 0 := fun h => hu (h ▸ dvd_zero _)
  have hv₀ : v.natAbs ≠ 0 := fun h => hv (h ▸ dvd_zero _)
  have h₁ := lt_of_not_ge (mt (Nat.prime_two.pow_dvd_iff_le_factorization hu₀).mpr hu)
  have h₂ := lt_of_not_ge (mt (Nat.prime_two.pow_dvd_iff_le_factorization hv₀).mpr hv)
  refine ⟨h₁, le_antisymm ?_ ?_⟩
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization hv₀).mp
      ((hd _ h₁.le).mp (Nat.ordProj_dvd _ _))
  · exact (Nat.prime_two.pow_dvd_iff_le_factorization hu₀).mp
      ((hd _ h₂.le).mpr (Nat.ordProj_dvd _ _))
private lemma odd_eq (x y : GaussianInt) :
    2 ^ (detIm x y).natAbs.factorization 2 * oddPart x y = (detIm x y).natAbs :=
  Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)

private lemma cast_abs (u : ℤ) : (u.natAbs : ℝ) = |(u : ℝ)| := by
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]

/-- Every extra point selected by the rectangles either has high two-adic order
or lies in the stated boundary strip. -/
theorem boundary (hM : 1 ≤ M) (hT : 1 ≤ T) (_hx : x ∈ primaryPrimitiveSet M)
    (hy : y ∈ primaryPrimitiveSet M) (hk : keep M T E R U x y d) (hn : ¬ oddPart x y < d * R) :
    2 ^ E ∣ (detIm x y).natAbs ∨
      ∃ e : ℕ, e < E ∧ |((detIm x y).natAbs : ℝ) - ((2 ^ e * d * R : ℕ) : ℝ)| ≤
        100 * (M : ℝ) / T := by
  by_cases hh : 2 ^ E ∣ (detIm x y).natAbs
  · exact Or.inl hh
  obtain ⟨_, a, ha, b, hb, hab⟩ := Finset.mem_filter.mp hk
  have ha' := left_sub _ _ _ _ ha
  have hb' := right_sub _ _ _ _ hb
  have he := ((mem_iff ha' hb').mp ⟨ha, hb⟩).symm
  obtain ⟨hlt, heq⟩ := ord_same (det_mod he) hh
  let e := (detIm x y).natAbs.factorization 2
  refine Or.inr ⟨e, hlt, ?_⟩
  have h1 : 2 ^ e * d * R ≤ (detIm x y).natAbs := by
    rw [mul_assoc]
    exact (Nat.mul_le_mul_left _ (le_of_not_gt hn)).trans_eq (odd_eq x y)
  have h2 : (detIm a b).natAbs ≤ 2 ^ e * d * R := by
    rw [mul_assoc, show e = (detIm a b).natAbs.factorization 2 from heq]
    exact (odd_eq a b).ge.trans (Nat.mul_le_mul_left _ hab.le)
  rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h1))]
  refine (sub_le_sub le_rfl (Nat.cast_le.mpr h2)).trans ?_
  rw [cast_abs, cast_abs]
  exact (abs_sub_abs_le_abs_sub _ _).trans (det_close hM hT ha' hy he)

theorem keep_iff (hM : 1 ≤ M) (hT : 1 ≤ T) (hx : x ∈ primaryPrimitiveSet M)
    (hy : y ∈ primaryPrimitiveSet M) :
    keep M T E R U x y d ↔ ∃! i : Index,
      i ∈ cells T E ∧ x ∈ left M T E i ∧ y ∈ right M T E i ∧ d ∈ mods M T E R U i := by
  constructor
  · intro h
    have hm := (mem_iff (T := T) (E := E) hx hy).mpr rfl
    exact ⟨index M T E x y, ⟨index_mem hM hT E hx hy, hm.1, hm.2, h⟩,
      fun j hj => ((mem_iff hx hy).mp ⟨hj.2.1, hj.2.2.1⟩).symm⟩
  · rintro ⟨j, ⟨_, hj, hj', hd⟩, _⟩
    unfold keep
    rw [(mem_iff hx hy).mp ⟨hj, hj'⟩]
    exact hd

theorem sum_eq {A : Type*} [AddCommMonoid A] (hM : 1 ≤ M) (hT : 1 ≤ T)
    (hx : x ∈ primaryPrimitiveSet M) (hy : y ∈ primaryPrimitiveSet M) (E R U : ℕ)
    (S : Finset ℕ) (f : ℕ → A) :
    (∑ i ∈ cells T E, ∑ d ∈ S with x ∈ left M T E i ∧ y ∈ right M T E i ∧ d ∈ mods M T E R U i,
      f d) = ∑ d ∈ S with keep M T E R U x y d, f d := by
  rw [Finset.sum_eq_single_of_mem (index M T E x y) (index_mem hM hT E hx hy)]
  · have hm := (mem_iff (T := T) (E := E) hx hy).mpr rfl
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext d
    rw [Finset.mem_filter, Finset.mem_filter]
    simp only [hm.1, hm.2, true_and, keep]
  · intro j _ hj
    refine Finset.sum_eq_zero fun d hd => ?_
    obtain ⟨_, hxj, hyj, _⟩ := Finset.mem_filter.mp hd
    exact (hj ((mem_iff hx hy).mp ⟨hxj, hyj⟩).symm).elim

theorem card_log_le {X : ℕ} (hl : 100 ≤ Real.log X) (hT : 1 ≤ T) (hE : 2 ^ E ≤ 2 * T)
    (hTX : (T : ℝ) ≤ Real.log X ^ 60) :
    ((cells T E).card : ℝ) ≤ Real.log X ^ 1000 := by
  have h1 : 1 ≤ Real.log X := by linarith
  refine (Nat.cast_le.mpr (card_le hT hE)).trans ?_
  push_cast
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul hl hTX (Nat.cast_nonneg _) (by linarith)) 12).trans ?_
  rw [← pow_succ', ← pow_mul]
  exact pow_le_pow_right₀ h1 (by decide)



end
end WeightedJacobi.DetMesh
end Conjectures.Goldbach.HeathBrownLi2017PrimesA2PlusP4
