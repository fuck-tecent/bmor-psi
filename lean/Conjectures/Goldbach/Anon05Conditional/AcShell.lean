import Conjectures.Goldbach.Ogp05DiskAll.Data

open Finset GaussianChen GaussDisk
noncomputable section
namespace Ac05

def squarePoints (r : ℕ) : Finset G :=
  ((Icc (-(r:ℤ)) r) ×ˢ Icc (-(r:ℤ)) r).image (fun x => (⟨x.1,x.2⟩ : G))

theorem square_inj : Function.Injective (fun x : ℤ × ℤ => (⟨x.1, x.2⟩ : G)) := by
  intro x y h
  exact Prod.ext (congrArg (fun z : G => z.re) h) (congrArg (fun z : G => z.im) h)

theorem mem_square {r : ℕ} {z : G} :
    z ∈ squarePoints r ↔ z.re.natAbs ≤ r ∧ z.im.natAbs ≤ r := by
  simp only [squarePoints,mem_image,mem_product,mem_Icc,Prod.exists]
  constructor
  · rintro ⟨x,y,⟨hx,hy⟩,rfl⟩
    dsimp
    omega
  · intro h
    exact ⟨z.re,z.im,by omega,Zsqrtd.ext rfl rfl⟩

theorem square_card (r : ℕ) : (squarePoints r).card = (2*r+1)^2 := by
  rw [squarePoints,card_image_of_injective _ square_inj,card_product,Int.card_Icc]
  have he : ((r:ℤ)+1- -(r:ℤ)).toNat = 2*r+1 := by omega
  rw [he,sq]

theorem square_step (r : ℕ) : squarePoints r ⊆ squarePoints (r+1) := by
  intro z hz
  rw [mem_square] at hz ⊢
  omega

theorem sq_gnorm (z : G) : gnorm z = z.re.natAbs^2 + z.im.natAbs^2 := by
  have h := gnorm_eq_int z
  rw [←sq_abs z.re,←sq_abs z.im,←Int.natCast_natAbs,←Int.natCast_natAbs] at h
  exact_mod_cast h

theorem square_big (X : ℕ) : gPrimeBall X ⊆ squarePoints (X+3) := by
  intro z hz
  have h := (mem_gPrimeBall.mp hz).2
  rw [sq_gnorm] at h
  rw [mem_square]
  constructor <;> nlinarith

theorem prime_possible {p : G} (hp : Prime p) : 2 ≤ gnorm p ∧ (gnorm p=2 ∨ ¬2∣gnorm p) := by
  refine ⟨gnorm_prime_ge_two hp, or_iff_not_imp_right.mpr ?_⟩
  intro he
  obtain ⟨z,hz⟩ := (even_gnorm_iff_gOnePlusI_dvd p).mp (even_iff_two_dvd.mpr (not_not.mp he))
  have hu := (hp.irreducible.isUnit_or_isUnit hz).resolve_left isPrimaryPrime_gOnePlusI.2.not_isUnit
  rw [hz,gnorm_mul,gnorm_gOnePlusI,gnorm_unit hu,mul_one]



def cap (n:ℕ) : ℚ := if 2 ≤ n ∧ (n=2 ∨ ¬2∣n) then 1/(n:ℚ)^2 else 0
def weight (z : G) : ℝ := (cap (gnorm z) : ℝ)

lemma weight_nn (z : G) : 0 ≤ weight z := by
  unfold weight cap
  split <;> push_cast <;> positivity

lemma weight_le (z : G) : weight z ≤ 1/(N z)^2 := by
  unfold weight cap
  rw [N_nat]
  split <;> push_cast <;> first | exact le_rfl | positivity

lemma weight_prime {z : G} (hz : Prime z) : weight z = 1/(N z)^2 := by
  unfold weight cap
  rw [ite_eq_left (prime_possible hz),N_nat]
  push_cast
  rfl

lemma weight_box : (∑ z ∈ squarePoints 3, weight z) ≤ 143/100 := by
  rw [squarePoints,sum_image square_inj.injOn,sum_product]
  simp only [weight,sq_gnorm,Nat.cast_ofNat]
  have h : (∑ x ∈ Icc (-3:ℤ) 3, ∑ y ∈ Icc (-3:ℤ) 3, cap (x.natAbs^2 + y.natAbs^2)) ≤ 143/100 := by
    decide +kernel
  simpa only [Rat.cast_sum,Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr h

theorem weight_step (r : ℕ) :
    (∑ z ∈ squarePoints (r+1) \ squarePoints r, weight z) ≤ 8*((r:ℝ)+1) * (1/((r:ℝ)+1)^4) := by
  have hc : (squarePoints (r+1) \ squarePoints r).card = 8*(r+1) := by
    rw [card_sdiff_of_subset (square_step _),square_card,square_card]
    rw [Nat.sub_eq_iff_eq_add (Nat.pow_le_pow_left (by omega) _)]
    ring
  have hf (z : G) (hz : z ∈ squarePoints (r+1) \ squarePoints r) : weight z ≤ 1/((r:ℝ)+1)^4 := by
    have hg : (r+1)^2 ≤ gnorm z := by
      rw [sq_gnorm]
      have h := (mem_sdiff.mp hz).2
      rw [mem_square] at h
      by_cases h1 : r < z.re.natAbs
      · exact (Nat.pow_le_pow_left h1 2).trans (Nat.le_add_right _ _)
      have h2 : r < z.im.natAbs := by omega
      exact (Nat.pow_le_pow_left h2 2).trans (Nat.le_add_left _ _)
    apply (weight_le z).trans
    apply one_div_le_one_div_of_le (by positivity)
    rw [show ((r:ℝ)+1)^4=(((r:ℝ)+1)^2)^2 by ring,N_nat]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hg) _
  apply (sum_le_sum hf).trans_eq
  rw [sum_const,nsmul_eq_mul,hc]
  push_cast
  rfl

theorem weight_diff (x : ℝ) (hx : 0 < x) :
    8*(x+1) * (1/(x+1)^4) ≤ 4/x^2 - 4/(x+1)^2 := by
  field_simp
  nlinarith

theorem weight_bound (X : ℕ) :
    (∑ z ∈ squarePoints (X+3), weight z) ≤ 143/100 + 4/9 - 4/((X:ℝ)+3)^2 := by
  induction X with
  | zero =>
    norm_num
    linarith only [weight_box]
  | succ X ih =>
    rw [show X.succ + 3 = X+3 + 1 by omega,←sum_sdiff (square_step (X+3))]
    have hh := (weight_step (X+3)).trans (weight_diff _ (by positivity))
    push_cast at hh ⊢
    rw [show (X:ℝ)+1+3 = (X:ℝ)+3+1 by ring]
    linarith only [hh,ih]

theorem shell (X : ℕ) :
    (∑ p ∈ GaussianChen.gPrimaryPrimes X, 1 / (GaussDisk.N p)^2) ≤ (48/100:ℝ) := by
  have he : (∑ p ∈ gPrimeBall X, weight p) = 4 * ∑ p ∈ gPrimaryPrimes X, 1/(N p)^2 := by
    rw [sum_gPrimeBall_eq_sum_units_primary X weight]
    have hu (u : G) (hu : u ∈ gUnits) : (∑ a ∈ gPrimaryPrimes X, weight (u*a)) =
        ∑ p ∈ gPrimaryPrimes X, 1/(N p)^2 := by
      apply sum_congr rfl
      intro z hz
      rw [show weight (u*z) = weight z by
        simp only [weight,gnorm_mul,gnorm_unit ((mem_gUnits_iff _).mp hu),one_mul]]
      exact weight_prime (mem_gPrimaryPrimes.mp hz).1.2
    rw [sum_congr rfl hu,sum_const,nsmul_eq_mul,card_gUnits]
    norm_num
  have ht := (sum_le_sum_of_subset_of_nonneg (square_big X) (fun z _ _ => weight_nn z)).trans
    (weight_bound X)
  rw [he] at ht
  linarith only [ht,show (0:ℝ) ≤ 4/((X:ℝ)+3)^2 by positivity]

end Ac05
