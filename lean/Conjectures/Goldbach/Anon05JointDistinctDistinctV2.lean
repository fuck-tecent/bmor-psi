import Mathlib
import Conjectures.Goldbach.Anon05Sign
import Conjectures.Goldbach.Ogp05DiskAll

/- Parts of the common analytic argument are adapted from littlett0704,
   Anon05Joint (d9dbe967b) and Anon05Conditional.AcShell.
   The distinct statistic is handled below in AjDD. -/

section
open Finset GaussianChen GaussDisk
noncomputable section
namespace AddShell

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

end AddShell
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

def V (X : ℕ) : ℝ := log (log (X : ℝ))
def omega (z : G) : ℕ := (UniqueFactorizationMonoid.factors z).card
def phase (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))
def total (X : ℕ) (t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (t * ((omega (As05.Z w + 1) : ℝ) - (omega (As05.Z w) : ℝ)))) /
    ((As05.S X).card : ℂ)

def y (X : ℕ) : ℝ := (X : ℝ)^(1/(10000 * V X) : ℝ)
def P (X : ℕ) := gPrimaryPrimes ⌊y X⌋₊
def small (X : ℕ) (z : G) : ℕ := ((P X).filter fun p => p ∣ z).card
def trunc (X : ℕ) (t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (t * ((small X (As05.Z w + 1) : ℝ) - (small X (As05.Z w) : ℝ)))) /
    ((As05.S X).card : ℂ)
def model (X : ℕ) (t : ℝ) : ℂ :=
  ∏ p ∈ P X, ((1 : ℂ) + ((phase t - 1) + (phase (-t) - 1)) / (GaussDisk.N p : ℂ))

end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace AddJointAux

def F (u : ℝ) (z : G) : ℂ := if z = 0 then 0 else phase u ^ omega z

lemma F_prime (u : ℝ) {z : G} (hz : Prime z) : F u z = phase u := by
  rw [F, ite_eq_right hz.ne_zero, omega, card_factors_of_irreducible hz.irreducible, pow_one]

lemma F_unit (u : ℝ) {z : G} (hz : IsUnit z) : F u z = 1 := by
  rw [F, ite_eq_right hz.ne_zero, omega, (factors_eq_zero hz.ne_zero).mpr hz]
  simp

lemma F_B (u : ℝ) : B (F u) := by
  refine ⟨by simp [F], ?_, ?_⟩
  · intro z
    by_cases hz : z = 0 <;> simp [F, hz, phase, norm_pow, Complex.norm_exp]
  · intro x y hx hy _
    rw [F, ite_eq_right (mul_ne_zero hx hy), F, ite_eq_right hx, F, ite_eq_right hy,
      omega, omega, omega, Multiset.card_eq_card_of_rel (factors_mul hx hy),
      Multiset.card_add, pow_add]

lemma F_U (u : ℝ) : U (F u) 0 := by
  exact Or.inr ⟨by decide, fun z hz => by rw [F_unit u hz, pow_zero]⟩

end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk As05 As05.Radial
open scoped Classical ComplexConjugate
noncomputable section
namespace AddJointAux
namespace Repel

lemma phase_abs (u : ℝ) : ‖phase u‖ = 1 := by
  simp [phase,Complex.norm_exp]

def gap (u : ℝ) := ‖phase u - 1‖^2

lemma gap_upper (u : ℝ) : gap u ≤ 4 := by
  have h := norm_sub_le (phase u) 1
  rw [phase_abs,norm_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (by norm_num)

lemma sq_chord {z : ℂ} (hz : ‖z‖ = 1) : ‖z - 1‖ ^ 2 = 2*(1-z.re) := by
  have hh := Complex.sq_norm_sub_sq_re z
  rw [hz] at hh
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.one_re,Complex.sub_im,Complex.one_im]
  linarith

lemma pair_chord (u : ℝ) {z : ℂ} (hz : ‖z‖ = 1) :
    gap u / 40 ≤ 1 - (phase u * z).re - gap u / 1000 +
      (1 - (phase u * z^2).re - gap u / 1000) := by
  have h1 : ‖phase u * z‖ = 1 := by rw [norm_mul,phase_abs,hz,one_mul]
  have h2 : ‖phase u * z^2‖ = 1 := by rw [norm_mul,phase_abs,norm_pow,hz,one_pow,one_mul]
  have hh : ‖phase u - 1‖ ≤ ‖phase u * z^2 - 1‖ + 2 * ‖phase u * z - 1‖ := by
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((phase u*z)^2) _).trans (add_le_add ?_ ?_)
    · rw [norm_sub_rev, show (phase u*z)^2 - phase u = phase u*(phase u*z^2 - 1) by ring,
        norm_mul,phase_abs,one_mul]
    · rw [show (phase u*z)^2 - 1 = (phase u*z+1)*(phase u*z-1) by ring,norm_mul]
      exact mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans_eq (by rw [h1,norm_one];norm_num))
        (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hh 2
  have haux : gap u ≤ 10 * (‖phase u*z-1‖^2 + ‖phase u*z^2-1‖^2) := by
    unfold gap
    nlinarith [sq_nonneg (‖phase u*z^2-1‖ - 2 * ‖phase u*z-1‖)]
  rw [sq_chord h1,sq_chord h2] at haux
  linarith [show 0 ≤ gap u by unfold gap; positivity]

lemma gap_width {u L t : ℝ} (hl : 1000 ≤ L) (ht : |t| ≤ L^10)
    (hu : 1/L ≤ gap u) : |t| * width L ≤ gap u / 1000 := by
  have hL : 0 < L := by linarith
  refine le_trans ?_ (div_le_div_of_nonneg_right hu (by norm_num))
  calc
    _ ≤ L^10 * (L^12)⁻¹ := mul_le_mul_of_nonneg_right ht (by positivity)
    _ = 1/L/L := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hl

lemma ph_variation {d t y v : ℝ} (hv : y ≤ v) (hv' : v ≤ y+d) :
    ‖ph t y - ph t v‖ ≤ |t| * d := by
  have h' : ph t v = ph t y * ph t (v-y) := by
    rw [ph,ph,ph,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [norm_sub_rev, h', ← mul_sub_one, norm_mul, ph_norm, one_mul]
  rw [ph,neg_mul, ← mul_neg, ← Complex.ofReal_neg]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr hv)]
  exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

lemma phase_loss (u : ℝ) (χ : Fn) (m : ℤ) (t X : ℝ) (hx : 0 ≤ X) :
    B2.twistLoss X (F u) 0 χ m t =
    (∑ p ∈ gPrimeBall ⌊X⌋₊, (1 - (phase u * star (wave χ m t p)).re) / N p) / 4 := by
  have hi (p : G) : p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ B2.N p ≤ X := by
    change p ∈ gPrimeBall ⌊X⌋₊ ↔ Prime p ∧ N p ≤ X
    rw [mem_gPrimeBall, N_nat, Nat.le_floor_iff hx]
  unfold B2.twistLoss
  rw [tsum_eq_sum (s := gPrimeBall ⌊X⌋₊) (fun p h => ite_eq_right (mt (hi p).mpr h))]
  congr 1
  apply sum_congr rfl
  intro p hp
  have h := (hi p).mp hp
  rw [ite_eq_left h,F_prime u h.1,wave,ite_eq_right h.1.ne_zero,rot_eq]
  have ht : -Complex.I * (((↑((0:ℕ):ℝ) : ℂ) + ↑m) * ↑(Complex.arg (ι p)) +
      (t:ℂ) * ↑(log (B2.N p))) =
      star (Complex.I * (↑((m:ℝ)*(ι p).arg + 2*t*log ‖ι p‖) : ℂ)) := by
    rw [show B2.N p = ‖ι p‖^2 from N_sq p, Real.log_pow]
    simp
    ring
  rw [ht,mul_assoc, Complex.star_def,Complex.exp_conj, map_mul]
  rfl

end Repel
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk As05
open scoped Classical ComplexConjugate
noncomputable section
namespace AddJointAux
namespace Repel

lemma lift_twist {q : G} {χ : Fn} {m : ℤ} (h : Twist q χ m) {k : ℕ} (hk : 0 < k) :
    Twist q (fun z => χ z ^ k) (k*m) := by
  refine ⟨h.nz, fun a b hab => by rw [h.periodic _ _ hab],fun a b => by rw [h.mul,mul_pow],
    fun a ha => by simp [h.vanishes a ha, hk.ne'], fun u hu => ?_⟩
  rw [mul_comm (k:ℤ), zpow_mul, zpow_natCast, ← mul_pow,h.units u hu,one_pow]

lemma lift_wave (χ : Fn) (m : ℤ) (t : ℝ) (z : G) {k : ℕ} (hk : 0 < k) :
    wave (fun a => χ a ^ k) (k*m) (k*t) z = wave χ m t z ^ k := by
  by_cases hz : z = 0
  · simp [hz,hk.ne']
  simp only [wave,ite_eq_right hz,rot_eq,mul_pow,← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

lemma near (u : ℝ) : ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ 10^12 ∧
    ‖phase u ^ k - 1‖ ≤ 1 / 10^11 := by
  obtain ⟨k,hk,hb,hd⟩ := Real.exists_nat_abs_mul_sub_round_le (u / (2*π))
    (show 0 < (10:ℕ)^12 by norm_num)
  refine ⟨k,hk,by exact_mod_cast hb,?_⟩
  let n := round (↑k * (u / (2*π)))
  let a := (k : ℝ) * (u / (2*π)) - n
  have ha : |a| ≤ 1 / ((10:ℝ)^12 + 1) := by exact_mod_cast hd
  have ha' : a*(2*π) = (k:ℝ)*u - n*(2*π) := by
    dsimp only [a]
    field_simp
  have he : phase u ^ k = Complex.exp (Complex.I * (↑(a*(2*π)) : ℂ)) := by
    rw [phase, ←Complex.exp_nat_mul, ha']
    have hsub : Complex.I * (↑((k:ℝ)*u - n*(2*π)) : ℂ) =
        (k:ℂ)*(Complex.I * (u:ℂ)) - n*(2*(π:ℂ)*Complex.I) := by
      push_cast
      ring
    rw [hsub, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I,div_one]
  rw [he]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_mul,abs_of_pos (by positivity : 0 < 2*π)]
  refine (mul_le_mul ha (by linarith [Real.pi_le_four] : 2*π ≤ 8) (by positivity)
    (by positivity)).trans (by norm_num)

lemma pow_diff {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ ≤ 1) (k : ℕ) :
    ‖w^k - z^k‖ ≤ k * ‖w-z‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Nat.cast_succ, add_mul, one_mul,
      show w^k*w-z^k*z = (w^k-z^k)*w + z^k*(w-z) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, norm_pow, hz, one_pow, one_mul]
    exact add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hw).trans ih) le_rfl

lemma loss_nn {w : ℂ} (u : ℝ) (hw : ‖w‖ ≤ 1) : 0 ≤ 1 - (phase u * star w).re := by
  refine sub_nonneg.mpr ((Complex.re_le_norm _).trans ?_)
  rwa [norm_mul,phase_abs,norm_star,one_mul]

lemma loss_lift {u : ℝ} {w : ℂ} (hw : ‖w‖ ≤ 1)
    {k : ℕ} (hk : (k:ℝ) ≤ 10^12) (hz : ‖phase u ^ k - 1‖ ≤ 1/10^11) :
    1 - (w^k).re ≤ 2/10^11 + 10^38 * (1 - (phase u * star w).re) := by
  have hd : ‖w - phase u‖ ^ 2 ≤ 2 * (1 - (phase u * star w).re) := by
    have h' := pow_le_pow_left₀ (norm_nonneg _) hw 2
    have h1 := congrArg (fun a : ℝ => a ^ 2) (phase_abs u)
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply] at h' h1 ⊢
    simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.star_def,Complex.conj_re,
      Complex.conj_im]
    linarith
  have he : 1 - (w^k).re ≤ 10^12 * ‖w-phase u‖ + 1 / 10^11 := by
    rw [← Complex.one_re,← Complex.sub_re]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_sub_rev]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (phase u ^ k) _).trans (add_le_add ?_ hz)
    exact (pow_diff (phase_abs u) hw k).trans (mul_le_mul_of_nonneg_right hk (norm_nonneg _))
  linarith only [hd,he,sq_nonneg (10^12 * ‖w-phase u‖ - 1 / 10^11),sq_nonneg ‖w-phase u‖]

lemma lift_cost {X : ℝ} (hx : 0 ≤ X)
    (hs : (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) ≤ 2 * log (log X))
    {q : G} {χ : Fn} {m : ℤ} (h : Twist q χ m)
    {t u : ℝ} {k : ℕ} (hk : 0 < k) (hk' : (k:ℝ) ≤ 10^12)
    (hz : ‖phase u ^ k - 1‖ ≤ 1/10^11)
    (hcost : B2.twistLoss X (F u) 0 χ m t ≤ (1 / 10^50) * log (log X))
    (hl : 0 ≤ log (log X)) :
    (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (1 - (wave (fun z => χ z ^ k) (k*m) (k*t) p).re)/N p) ≤
      (0.001/100:ℝ)^2 * log (log X) := by
  have hsub : gPrimaryPrimes ⌊X⌋₊ ⊆ gPrimeBall ⌊X⌋₊ := by
    intro p hp
    obtain ⟨hp, he⟩ := mem_gPrimaryPrimes.mp hp
    exact mem_gPrimeBall.mpr ⟨hp.2,he⟩
  calc
    _ ≤ 2/10^11 * (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, 1/N p) + 10^38 *
        (∑ p ∈ gPrimaryPrimes ⌊X⌋₊, (1 - (phase u * star (wave χ m t p)).re)/N p) := by
      rw [mul_sum,mul_sum,←sum_add_distrib]
      refine sum_le_sum ?_
      intro p _
      rw [lift_wave χ m t p hk, ←mul_div_assoc,←mul_div_assoc,mul_one,←add_div]
      exact div_le_div_of_nonneg_right (loss_lift (wave_bound h t p) hk' hz) (N_nn p)
    _ ≤ 2/10^11 * (2 * log (log X)) + 10^38 *
        (∑ p ∈ gPrimeBall ⌊X⌋₊, (1 - (phase u * star (wave χ m t p)).re)/N p) := by
      refine add_le_add (mul_le_mul_of_nonneg_left hs (by norm_num))
        (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub ?_) (by positivity))
      intro p _ _
      exact div_nonneg (loss_nn u (wave_bound h t p)) (N_nn p)
    _ ≤ _ := by
      rw [phase_loss u χ m t X hx] at hcost
      linarith only [hcost,hl]

end Repel
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk As05
open scoped Classical ComplexConjugate
noncomputable section
namespace AddJointAux
namespace Repel

lemma lifted_freq {X Y : ℝ} (m : ℤ) (t : ℝ) (hm : (|m|:ℝ) ≤ X) (ht : |t| ≤ X)
    (hx : 3*10^12 ≤ X) (hl : 1 ≤ log X) (he : 2 ≤ log X ^ (0.003995:ℝ))
    (hy : exp (log X ^ (1-0.001:ℝ)) ≤ Y) {k : ℕ} (hk : (k:ℝ) ≤ 10^12) :
    ‖freq (k*m) (k*t)‖ ≤ exp ((log Y)^(1.005:ℝ)) := by
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < log X := by linarith
  have hl' := log_le_log (exp_pos _) hy
  rw [log_exp] at hl'
  have h₁ : 2 * log X ≤ (log Y)^(1.005:ℝ) := by
    refine (mul_le_mul_of_nonneg_right he hl0.le).trans ?_
    refine le_trans ?_ (Real.rpow_le_rpow (by positivity) hl' (by norm_num : (0:ℝ) ≤ 1.005))
    rw [← Real.rpow_mul hl0.le,show (1-0.001:ℝ)*1.005 = 0.003995+1 by norm_num,
      Real.rpow_add hl0,Real.rpow_one]
  refine le_trans ?_ (exp_le_exp.mpr h₁)
  rw [two_mul, exp_add, exp_log hx0]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real,Real.norm_eq_abs,
    Complex.norm_intCast, Complex.norm_I, mul_one,abs_mul,Int.cast_mul,Int.cast_natCast,
    abs_mul, Nat.abs_cast, Complex.norm_ofNat]
  have hm' : (k:ℝ)*(|m|:ℝ) ≤ 10^12 * X := mul_le_mul hk hm (abs_nonneg _) (by positivity)
  have ht' : (k:ℝ)*|t| ≤ 10^12 * X := mul_le_mul hk ht (abs_nonneg _) (by positivity)
  linarith only [hm',ht',mul_le_mul_of_nonneg_right hx hx0.le]

lemma skip_small {q : G} {χ : Fn} {m : ℤ} {t X Y : ℝ}
    (h : Twist q χ m) (hq : N q ≤ log X) (hm : (|m|:ℝ) ≤ X) (ht : |t| ≤ X)
    (ht' : ¬ (m = 0 ∧ |t| ≤ log X ^ 10))
    (hx : 3*10^12 ≤ X) (hl : 1 ≤ log X) (he : 2 ≤ log X ^ (0.003995:ℝ))
    (hy : exp (log X ^ (1-0.001:ℝ)) ≤ Y) (hy' : Y ≤ X)
    (hM : AsMiddleAt Y) (hH : AsHighAt Y) {k : ℕ} (hk : 0 < k) (hk' : (k:ℝ) ≤ 10^12) :
    ‖∑ z ∈ (disk Y).erase 0, wave (fun z => χ z ^ k) (k*m) (k*t) z‖ <
      Y / log X ^ 2 := by
  obtain ⟨ha,_,hc,hd⟩ := range_comp (by linarith : 6 ≤ X) hl he hy hy'
  refine lt_of_lt_of_le ?_ hd
  rcases le_total ‖freq (k*m) (k*t)‖ (Y^(1/4:ℝ)) with hm'|hm'
  · refine hM q _ _ _ (lift_twist h hk) (hq.trans ha) hm' ?_
    by_cases h0 : m = 0
    · right
      have hg : log X^10 < |t| := lt_of_not_ge (fun hle => ht' ⟨h0,hle⟩)
      rw [abs_mul,Nat.abs_cast]
      exact (hc.trans hg.le).trans (le_mul_of_one_le_left (abs_nonneg t)
        (by exact_mod_cast (show 1 ≤ k by omega)))
    · exact Or.inl (mul_ne_zero (by exact_mod_cast hk.ne') h0)
  · exact hH q _ _ _ (lift_twist h hk) (hq.trans ha) hm' (lifted_freq m t hm ht hx hl he hy hk')

theorem big :
    ∀ᶠ X : ℝ in atTop, ∀ (q : G) (χ : Fn) (m : ℤ) (t u : ℝ),
      Twist q χ m → N q ≤ log X → (|m|:ℝ) ≤ X → |t| ≤ X →
      ¬ (m = 0 ∧ |t| ≤ log X ^ 10) →
      (1/10^50) * log (log X) ≤ B2.twistLoss X (F u) 0 χ m t := by
  obtain ⟨T,hT⟩ := eventually_atTop.mp (As05.medium.and As05.high)
  have hh := asLarge (by norm_num : (0:ℝ) < 0.001) (by norm_num)
  have ht := tendsto_exp_atTop.comp
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1-0.001)).comp tendsto_log_atTop)
  have he := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.003995)).comp tendsto_log_atTop
  filter_upwards [p_mass,hh,ht.eventually (eventually_ge_atTop T),
    he.eventually (eventually_ge_atTop 2),eventually_ge_atTop (3*10^12:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with X hs hh' hT' he' hx hl
  intro q χ m t u h hq hm ht' hu
  obtain ⟨k,hk,hk',hz⟩ := near u
  by_contra! hbad
  have hc := lift_cost (by linarith : 0 ≤ X) hs h hk hk' hz hbad.le (log_nonneg hl)
  have hw := lift_twist h hk
  obtain ⟨Y,hy,hy',hY⟩ := hh' _ (wave_bound hw (k*t)) (wave_mul hw (k*t))
    (fun _ hu => wave_units hw (k*t) hu) hc
  obtain ⟨hM,hH⟩ := hT Y (le_trans hT' hy)
  exact hY.not_gt (skip_small h hq hm ht' hu hx hl he' hy hy' hM hH hk hk')

end Repel
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk As05 As05.Radial
open scoped Classical ComplexConjugate
noncomputable section
namespace AddJointAux
namespace Repel

def pval (u : ℝ) (χ : Fn) (t y : ℝ) (z : G) : ℝ :=
  1 - (phase u * star (χ z) * ph t y).re

def pcost (u : ℝ) (χ : Fn) (t : ℝ) (z : G) : ℝ :=
  pval u χ t (Real.log (N z)) z / N z

lemma cost_nn (u : ℝ) {q : G} {χ : Fn} (h : Twist q χ 0) (t : ℝ) (z : G) :
    0 ≤ pcost u χ t z := by
  have hn := Complex.re_le_norm (phase u * star (χ z) * ph t (Real.log (N z)))
  rw [norm_mul, norm_mul, phase_abs, norm_star, ph_norm, mul_one, one_mul] at hn
  exact div_nonneg (sub_nonneg.mpr (hn.trans (h.bound z))) (N_nn _)

lemma full (u : ℝ) (χ : Fn) (t X : ℝ) :
    (∑ z ∈ (disk X).filter Prime, pcost u χ t z) = 4 * B2.twistLoss X (F u) 0 χ 0 t := by
  let f : G → ℝ := fun z =>
    (1 - (F u z * star (χ z) * Complex.exp
      (-Complex.I * (((0 : ℝ) + (0:ℤ)) * Complex.arg (ι z) + t * Real.log (N z)))).re)/N z
  change _ = 4 * ((∑' z : G, if Prime z ∧ N z ≤ X then f z else 0) / 4)
  rw [tsum_eq_sum (s := (disk X).filter Prime), mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
  · refine sum_congr rfl ?_
    intro z hz
    obtain ⟨hd,hz⟩ := mem_filter.mp hz
    rw [ite_eq_left ⟨hz,mem_disk.mp hd⟩]
    simp [f, pcost, pval, ph, F_prime u hz]
  · intro z hz
    exact ite_eq_right fun h => hz (mem_filter.mpr ⟨mem_disk.mpr h.2,h.1⟩)

lemma eval_pair {q : G} [Fintype (GMod q)] [Fintype (GMod q)ˣ] {χ : Fn}
    (u : ℝ) (h : Twist q χ 0) (t y : ℝ) :
    (gPhi q : ℝ) * (gap u / 40) ≤
      (∑ a : (GMod q)ˣ, (pval u χ t y (reprU a) - gap u/1000)) +
      (∑ a : (GMod q)ˣ, (pval u χ t (2*y) (reprU a) - gap u/1000)) := by
  have hφ : (0:ℝ) ≤ gPhi q := by positivity
  have hsum (x : ℝ) : (∑ a : (GMod q)ˣ, (pval u χ t x (reprU a) - gap u/1000)) =
      (gPhi q : ℝ) * (1 - gap u/1000) -
      (phase u * (∑ a : (GMod q)ˣ, star (χ (reprU a))) * ph t x).re := by
    unfold pval
    rw [sum_sub_distrib, sum_sub_distrib, ← Complex.re_sum, ← sum_mul, ← mul_sum, sum_const,
      sum_const, card_univ, card_gMod_units h.nz, nsmul_eq_mul, nsmul_eq_mul]
    ring
  rw [hsum,hsum,ph_double]
  rcases class_sum h with h0|h0
  · rw [h0, mul_zero, zero_mul, zero_mul, Complex.zero_re]
    linarith [mul_le_mul_of_nonneg_left (gap_upper u) hφ]
  rw [h0,mul_comm (phase u),mul_assoc,mul_assoc]
  simp only [Complex.mul_re (gPhi q : ℂ), Complex.natCast_re, Complex.natCast_im,
    zero_mul, sub_zero]
  linarith [mul_le_mul_of_nonneg_left (pair_chord u (ph_norm t y)) hφ]

variable {u : ℝ} {q : G} {χ : Fn} {t X y d : ℝ}

lemma val_bound (h : Twist q χ 0) (ht : |t| * d ≤ gap u/1000) (hd : d ≤ 1) (hy : 1 ≤ y)
    {a z : G} (ha : gModMk q z = gModMk q a) (hz : z ∈ shell X y d) :
    (pval u χ t y a - gap u/1000) * log (N z) ≤ (6*y*exp y) * pcost u χ t z := by
  obtain ⟨hz', hv, hv'⟩ := mem_filter.mp hz
  have h0 := N_pos (mem_filter.mp hz').2.ne_zero
  have hχ := h.periodic _ _ (gModMk_eq_iff.mp ha)
  have hdiff : (phase u * star (χ z) * ph t (log (N z)) - phase u * star (χ z) * ph t y).re ≤ gap u/1000 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [← mul_sub,norm_mul,norm_mul,phase_abs,one_mul,norm_star,norm_sub_rev]
    simpa using mul_le_mul (h.bound z) ((ph_variation hv.le hv').trans ht) (norm_nonneg _) zero_le_one
  have ve : pval u χ t y a - gap u/1000 ≤ pval u χ t (log (N z)) z := by
    rw [pval, pval, ← hχ]
    rw [Complex.sub_re] at hdiff
    linarith
  have hv0 : 0 ≤ pval u χ t (log (N z)) z := by
    have hc := cost_nn u h t z
    rw [pcost,le_div_iff₀ h0, zero_mul] at hc
    exact hc
  have hn : N z ≤ exp y * 3 := by
    refine ((log_le_iff_le_exp h0).mp hv').trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr hd).trans exp_one_lt_three.le) (exp_pos y).le
  rw [pcost, ← mul_div_assoc, le_div_iff₀ h0]
  calc
    _ ≤ pval u χ t (log (N z)) z * (2*y) * (exp y * 3) :=
      mul_le_mul (mul_le_mul ve (by linarith) (by linarith) hv0) hn h0.le
        (mul_nonneg hv0 (by linarith))
    _ = _ := by ring

lemma class_bound (h : Twist q χ 0) (ht : |t| * d ≤ gap u/1000) (hd : d ≤ 1) (hy : 1 ≤ y)
    (hd' : 0 ≤ d) (a : G) (hw : d * exp y ≤ (gPhi q : ℝ) *
          (∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q a), log (N p))) :
    d * (pval u χ t y a - gap u/1000) ≤ (gPhi q : ℝ) * (6*y) *
      ∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q a), pcost u χ t p := by
  have hp : (0:ℝ) ≤ gPhi q := by positivity
  let U := (shell X y d).filter (fun z => gModMk q z = gModMk q a)
  by_cases he : pval u χ t y a - gap u/1000 ≤ 0
  · exact (mul_nonpos_of_nonneg_of_nonpos hd' he).trans
      (mul_nonneg (mul_nonneg hp (by linarith)) (sum_nonneg fun z _ => cost_nn u h t z))
  have hsum := sum_le_sum (s:=U) (fun p hp =>
    val_bound h ht hd hy (mem_filter.mp hp).2 (mem_filter.mp hp).1)
  rw [← mul_sum,← mul_sum] at hsum
  apply le_of_mul_le_mul_right _ (exp_pos y)
  calc
    _ = (pval u χ t y a - gap u/1000) * (d * exp y) := by ring
    _ ≤ (pval u χ t y a - gap u/1000) * ((gPhi q : ℝ) * (∑ p ∈ U, log (N p))) :=
      mul_le_mul_of_nonneg_left hw (le_of_not_ge he)
    _ = (gPhi q : ℝ) * ((pval u χ t y a - gap u/1000) * (∑ p ∈ U, log (N p))) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum hp).trans_eq (by unfold U; ring)

def pmass (u X : ℝ) (χ : Fn) (t y d : ℝ) : ℝ :=
  ∑ p ∈ shell X y d, pcost u χ t p

lemma units_bound (u : ℝ) [Fintype (GMod q)ˣ] (h : Twist q χ 0) (X t y d : ℝ) :
    (∑ a : (GMod q)ˣ,
      ∑ p ∈ (shell X y d).filter (fun z => gModMk q z = gModMk q (reprU a)), pcost u χ t p) ≤
        pmass u X χ t y d := by
  simp only [sum_filter, pmass]
  rw [sum_comm]
  apply sum_le_sum
  intro z _
  by_cases he : ∃ a : (GMod q)ˣ, gModMk q z = gModMk q (reprU a)
  · obtain ⟨a,ha⟩ := he
    rw [sum_eq_single_of_mem a (mem_univ _), ite_eq_left ha]
    intro b _ hb
    refine ite_eq_right ?_
    intro he
    rw [ha,reprU_eq,reprU_eq] at he
    exact hb (Units.ext he.symm)
  · simpa [not_exists.mp he] using cost_nn u h t z

lemma pmass_nn (u : ℝ) (h : Twist q χ 0) (X t y d : ℝ) : 0 ≤ pmass u X χ t y d :=
  sum_nonneg fun z _ => cost_nn u h t z

theorem node :
    ∀ᶠ L : ℝ in atTop, ∀ (q : G) (χ : Fn) (t u : ℝ), 1/L ≤ gap u → Twist q χ 0 →
      N q ≤ L → |t| ≤ L ^ 10 →
      ∀ y X : ℝ, √L ≤ y → exp (2*y+width L) ≤ X →
      gap u * width L ≤ 480*y * (pmass u X χ t y (width L) + pmass u X χ t (2*y) (width L)) := by
  filter_upwards [shell_weight, eventually_ge_atTop 1000] with L hL hl
  intro q χ t u hu h hp ht y X hy hx
  have hL' : 1 ≤ L := by linarith
  have hy' : 1 ≤ y := (show 1 ≤ √L by simpa using sqrt_le_sqrt hL').trans hy
  have hd := width_pos (by linarith : 0 < L)
  let _ := fintypeGMod h.nz
  have h1 (v : ℝ) (hv : y ≤ v) (hv' : v ≤ 2*y) :
      width L * (∑ a : (GMod q)ˣ, (pval u χ t v (reprU a) - gap u/1000)) ≤
       (gPhi q : ℝ) * (6*v) * pmass u X χ t v (width L) := by
    rw [mul_sum]
    have hx' : exp (v + width L) ≤ X :=
      (exp_le_exp.mpr (by linarith : v + width L ≤ 2*y + width L)).trans hx
    refine (sum_le_sum fun a _ => class_bound h (gap_width hl ht hu) (width_le hL')
      (hy'.trans hv) hd.le (reprU a)
        (hL q _ h.nz hp (reprU_cop a) v X (hy.trans hv) hx')).trans ?_
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (units_bound u h X t v (width L))
      (mul_nonneg (by positivity) (by linarith))
  have h2 := mul_le_mul_of_nonneg_left (eval_pair u h t y) hd.le
  rw [mul_add] at h2
  have h3 := h2.trans (add_le_add (h1 y le_rfl (by linarith)) (h1 (2*y) (by linarith) le_rfl))
  have hφ : (0:ℝ) < gPhi q := by exact_mod_cast gPhi_pos h.nz
  have hn := mul_nonneg (mul_nonneg hφ.le (by linarith : 0 ≤ y))
    (pmass_nn u h X t y (width L))
  apply le_of_mul_le_mul_left _ hφ
  linarith

lemma boxes (u : ℝ) {q : G} {χ : Fn} (h : Twist q χ 0) (t X : ℝ) {d v : ℝ}
    (hd : 0 < d) (hv : 1 ≤ v) (s : Finset ℕ) :
    (∑ k ∈ s, pmass u X χ t (v*(k*d)) d) ≤ 4 * B2.twistLoss X (F u) 0 χ 0 t := by
  let W (k : ℕ) := shell X (v*(k*d)) d
  have one {i j : ℕ} (hij : i < j) : Disjoint (W i) (W j) := by
    refine disjoint_left.mpr ?_
    intro z hzi hzj
    have hi := (mem_filter.mp hzi).2.2
    have hj := (mem_filter.mp hzj).2.1
    have hu : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
    have hh := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu hd.le)
      (by linarith : 0 ≤ v)
    linarith [mul_le_mul_of_nonneg_right hv hd.le]
  have hdis : (↑s : Set ℕ).PairwiseDisjoint W := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with he|he
    · exact one he
    · exact (one he).symm
  rw [← full u]
  change (∑ k ∈ s, ∑ p ∈ W k, pcost u χ t p) ≤ _
  rw [← sum_biUnion hdis]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => cost_nn u h t z)
  intro z hz
  obtain ⟨k,_,hk⟩ := mem_biUnion.mp hz
  exact (mem_filter.mp hk).1

theorem low :
    ∀ᶠ X : ℝ in atTop, ∀ (q : G) (χ : Fn) (t u : ℝ), 1/log X ≤ gap u →
      Twist q χ 0 → N q ≤ log X → |t| ≤ log X ^ 10 →
      gap u / 15360 * log (log X) ≤ B2.twistLoss X (F u) 0 χ 0 t := by
  filter_upwards [Real.tendsto_log_atTop.eventually node,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 4096),
    eventually_gt_atTop 0] with X hw hL hX
  intro q χ t u hu h hp ht
  let d := width (log X)
  have hd : 0 < d := width_pos (by linarith)
  obtain ⟨a,b,ha,hb,hlog,hr⟩ := log_range hL hd (width_le (by linarith))
  have hl : (∑ k ∈ Ico a b, gap u/k) ≤
      480 * (∑ k ∈ Ico a b, (pmass u X χ t (1*(k*d)) d + pmass u X χ t (2*(k*d)) d)) := by
    rw [mul_sum]
    refine sum_le_sum ?_
    intro k hk
    obtain ⟨h1,h2⟩ := hr k hk
    have hx' : exp (2*(k*d)+d) ≤ X := (exp_le_exp.mpr h2).trans_eq (exp_log hX)
    have h3 := hw q χ t u hu h hp ht (k*d) X h1 hx'
    have hk' : (0:ℝ) < k := by exact_mod_cast ha.trans_le (mem_Ico.mp hk).1
    rw [one_mul,div_le_iff₀ hk']
    apply le_of_mul_le_mul_right _ hd
    exact h3.trans_eq (by unfold d; ring)
  rw [sum_add_distrib] at hl
  have hA := boxes u h t X hd (le_refl (1:ℝ)) (Ico a b)
  have hB := boxes u h t X hd (by norm_num : (1:ℝ) ≤ 2) (Ico a b)
  have hh := mul_le_mul_of_nonneg_left (hlog.trans (harmonic ha hb))
    (show 0 ≤ gap u by unfold gap; positivity)
  simp only [mul_sum, ← mul_div_assoc, mul_one] at hh
  linarith only [hl,hh,hA,hB]

end Repel
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk As05
open scoped Classical
noncomputable section
namespace AddJointAux
namespace Repel

lemma chord_lower {u : ℝ} (hu : |u| ≤ π) :
    |u|/2 ≤ ‖phase u - 1‖ := by
  rw [phase, Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
  have hv : |u/2| ≤ π/2 := by rw [abs_div,Nat.abs_ofNat]; gcongr
  have he : (1:ℝ)/2 ≤ 2/π := by
    rw [le_div_iff₀ Real.pi_pos]
    linarith [Real.pi_le_four]
  have hi := (mul_le_mul_of_nonneg_right he (abs_nonneg (u/2))).trans (Real.mul_abs_le_abs_sin hv)
  rw [abs_div,Nat.abs_ofNat] at hi
  linarith

lemma gap_lower {L u : ℝ} (hl : 1 ≤ log L) (hl' : 4 * log L ≤ L)
    (hu : |u| ≤ π) (hs : (log L)^(-3/8:ℝ) ≤ |u|) :
    1/L ≤ gap u ∧ (log L)^(1/4:ℝ) ≤ 4*gap u * log L := by
  have hL : 0 < L := by linarith
  have hV : 0 < log L := by linarith
  have hv : (log L)^(1/4:ℝ) ≤ 4*gap u * log L := by
    have h := pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right hs
      (by norm_num : (0:ℝ) ≤ 2)).trans (chord_lower hu)) 2
    rw [div_pow,← Real.rpow_mul_natCast hV.le] at h
    have ht := mul_le_mul_of_nonneg_right h hV.le
    rw [div_mul_eq_mul_div,← Real.rpow_add_one hV.ne',
      show (-3/8:ℝ) * ↑(2:ℕ) + 1 = 1/4 by norm_num] at ht
    unfold gap
    linarith
  refine ⟨(div_le_iff₀ hL).mpr ?_,hv⟩
  have hq := (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/4)).trans hv
  linarith only [hq,mul_le_mul_of_nonneg_left hl' (show 0 ≤ gap u by unfold gap;positivity)]

lemma eventually_gap : ∀ᶠ X : ℝ in atTop, 4 * log (log X) ≤ log X := by
  have h := (isLittleO_log_rpow_rpow_atTop 1 (by norm_num : (0:ℝ)<1)).bound
    (by norm_num : (0:ℝ)<1/4)
  filter_upwards [tendsto_log_atTop.eventually h,tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with X hb hl
  simp only [Real.rpow_one,Real.norm_of_nonneg (log_nonneg hl),
    Real.norm_of_nonneg (zero_le_one.trans hl)] at hb
  linarith

end Repel
open Repel

end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

namespace Sieve

def coeff (u v : ℂ) (p z : G) : ℂ :=
  1 + (if p ∣ z + 1 then u else 0) + (if p ∣ z then v else 0)

def localMean (u v : ℂ) (p : G) : ℂ := 1 + (u + v) / (N p : ℂ)

def error (u v : ℂ) (X : ℝ) (s : Finset G) (q a : G) : ℂ :=
  (∑ z ∈ coset X q a, ∏ p ∈ s, coeff u v p z) -
    (↑(π * X / N q) : ℂ) * ∏ p ∈ s, localMean u v p

lemma common {q p : G} (h : IsCoprime q p) (X : ℝ) (a b : G) :
    ∃ c, ((coset X q a).filter fun z => p ∣ z - b) = coset X (q*p) c := by
  obtain ⟨u,v,hu⟩ := h
  let c := a + q * (u * (b-a))
  have hq : q ∣ c - a := ⟨u*(b-a), by unfold c; ring⟩
  have hp : p ∣ c - b := ⟨v*(a-b), by unfold c; linear_combination (b-a)*hu⟩
  refine ⟨c, ?_⟩
  ext z
  have aux {d e : G} (hd : d ∣ c - e) : d ∣ z - e ↔ d ∣ z - c := by
    simpa only [sub_sub_sub_cancel_right] using (dvd_sub_left (b := z-e) hd).symm
  simp only [mem_filter, mem_coset, aux hq, aux hp, and_assoc]
  exact and_congr_right fun _ => ⟨fun h' => IsCoprime.mul_dvd ⟨u,v,hu⟩ h'.1 h'.2,
    fun h' => ⟨dvd_of_mul_right_dvd h', dvd_of_mul_left_dvd h'⟩⟩

set_option maxHeartbeats 500000 in
lemma peel (u v : ℂ) (X : ℝ) (s : Finset G) {q p : G} (a : G)
    (hp : p ∉ s) (hc : IsCoprime q p) :
    ∃ b c, error u v X (insert p s) q a =
      error u v X s q a + u * error u v X s (q*p) b + v * error u v X s (q*p) c := by
  obtain ⟨b,hb⟩ := common hc X a (-1)
  obtain ⟨c,hc'⟩ := common hc X a 0
  simp only [sub_neg_eq_add] at hb
  simp only [sub_zero] at hc'
  refine ⟨b,c,?_⟩
  unfold error
  simp only [prod_insert hp, coeff, add_mul, one_mul, ite_mul, zero_mul,
    sum_add_distrib, ← sum_filter, hb, hc', ← mul_sum, localMean, N_mul,
    ← div_div, Complex.ofReal_div, Complex.ofReal_mul]
  ring
end Sieve
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

namespace Sieve

lemma n_two {p : G} (h : IsPrimaryPrime p) : 2 ≤ N p := by
  have ht : 1 < gnorm p := lt_of_le_of_ne ((gnorm_pos_iff p).mpr h.2.ne_zero)
    (fun he => h.2.not_isUnit ((isUnit_iff_gnorm_eq_one p).mpr he.symm))
  rw [N_nat]
  exact_mod_cast (show 2 ≤ gnorm p from ht)

lemma disjoint_dvd {p z : G} (hp : IsPrimaryPrime p) (hz : p ∣ z) : ¬ p ∣ z + 1 := by
  intro h
  apply hp.2.not_isUnit
  exact isUnit_of_dvd_one (by simpa using dvd_sub h hz)

lemma coeff_le {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    {p : G} (hp : IsPrimaryPrime p) (z : G) : ‖coeff u v p z‖ ≤ 1 := by
  by_cases h : p ∣ z
  · simpa [coeff, h, disjoint_dvd hp h] using hv
  by_cases h' : p ∣ z + 1
  · simpa [coeff, h, h'] using hu
  simp [coeff, h, h']

lemma mean_le {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    {p : G} (hp : IsPrimaryPrime p) : ‖localMean u v p‖ ≤ 1 := by
  have hn := n_two hp
  have hpos : 0 < N p := by linarith
  have he : localMean u v p = (↑(N p - 2) + (1 + u) + (1 + v)) / (N p : ℂ) := by
    unfold localMean
    push_cast
    have hn' : (N p : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    field_simp
    ring
  rw [he, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    div_le_iff₀ hpos, one_mul]
  have h := norm_add_le_of_le (norm_add_le_of_le (le_refl ‖(↑(N p - 2) : ℂ)‖) hu) hv
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hn)] at h
  exact h.trans (by linarith)

def edge (X : ℝ) := 10 * √X + 33

lemma coset_edge {X : ℝ} (hx : 0 ≤ X) {q : G} (hq : q ≠ 0) (a : G) :
    |((coset X q a).card : ℝ) - π * X / N q| ≤ edge X := by
  refine (coset_count hx hq a).trans ?_
  unfold edge
  gcongr
  exact div_le_self hx (N_ge hq)

lemma start {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    {X : ℝ} (hx : 0 ≤ X) {s : Finset G} (hs : ∀ p ∈ s, IsPrimaryPrime p)
    {q : G} (hq : q ≠ 0) (a : G) :
    ‖error u v X s q a‖ ≤ edge X + 2 * (π * X / N q) := by
  have h1 : ‖∑ z ∈ coset X q a, ∏ p ∈ s, coeff u v p z‖ ≤ (coset X q a).card := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _z ∈ coset X q a, (1:ℝ) := sum_le_sum fun z _ => by
        rw [norm_prod]
        exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => coeff_le hu hv (hs p hp) z
      _ = _ := by simp
  have h2 : ‖∏ p ∈ s, localMean u v p‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => mean_le hu hv (hs p hp)
  have hc := (abs_le.mp (coset_edge hx hq a)).2
  have hn := N_pos hq
  unfold error
  refine (norm_sub_le_of_le h1 (norm_mul_le_of_le (le_refl ‖(↑(π * X / N q) : ℂ)‖) h2)).trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  linarith
end Sieve
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

namespace Sieve

lemma norm_phase (t : ℝ) : ‖phase t‖ = 1 := by simp [phase,Complex.norm_exp]

lemma shift_phase (t : ℝ) (ht : |t| ≤ 1/200) : ‖phase t - 1‖ ≤ 1/100 := by
  have h : ‖Complex.I * (t : ℂ)‖ = |t| := by simp
  have hm := Complex.norm_exp_sub_one_le (h.le.trans (ht.trans (by norm_num)))
  rw [h] at hm
  exact hm.trans (by linarith)

lemma phase_prod (X : ℕ) (s t : ℝ) (z : G) :
    (∏ p ∈ P X, coeff (phase t - 1) (phase s - 1) p z) =
      phase (t * small X (z+1) + s * small X z) := by
  have h (p : G) (hp : p ∈ P X) :
      coeff (phase t - 1) (phase s - 1) p z =
        (if p ∣ z + 1 then phase t else 1) * (if p ∣ z then phase s else 1) := by
    by_cases a : p ∣ z
    · simp [coeff, a, disjoint_dvd (mem_gPrimaryPrimes.mp hp).1 a]
    by_cases b : p ∣ z + 1 <;> simp [coeff, a, b]
  rw [prod_congr rfl h, prod_mul_distrib,
    ← prod_filter (fun p => p ∣ z+1) (fun _ => phase t),
    ← prod_filter (fun p => p ∣ z) (fun _ => phase s),
    prod_const,prod_const,phase,phase,phase,← Complex.exp_nat_mul,← Complex.exp_nat_mul,
    ← Complex.exp_add]
  apply congrArg Complex.exp
  unfold small
  push_cast
  ring

end Sieve
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

namespace Sieve

lemma endpoints {X : ℕ} (hx : 2 ≤ (X:ℝ)) (g : G → ℂ) :
    (∑ w ∈ As05.S X, g (As05.Z w)) =
    (∑ z ∈ disk X, g z) - g 0 - g (-1) := by
  let h (z : G) := g z - (if z = 0 then g z else 0) - (if z = -1 then g z else 0)
  have hh := As05.S_sum X h (by simp [h]) (by simp [h])
  have hz : (0:G) ∈ disk X := by simp
  have hm : (-1:G) ∈ disk X := by rw [mem_disk,N_neg,N_one];linarith
  calc
    _ = ∑ w ∈ As05.S X, h (As05.Z w) := by
      refine sum_congr rfl fun w hw => ?_
      have he := (As05.in_S.mp hw).2
      have hn : As05.Z w ≠ -1 := mt add_eq_zero_iff_eq_neg.mpr he.2
      simp [h,he.1,hn]
    _ = _ := by rw [← hh];simp only [h,sum_sub_distrib,sum_ite_eq',ite_eq_left hz,ite_eq_left hm]

lemma transfer {X : ℕ} (hx : 2 ≤ (X:ℝ)) (f : G → ℂ) (c : ℂ)
    (hf : ∀ z, ‖f z‖ ≤ 1) (hc : ‖c‖ ≤ 1) {E : ℝ}
    (he : ‖(∑ z ∈ disk X, f z) - (↑(π * X) : ℂ) * c‖ ≤ E) :
    ‖(∑ w ∈ As05.S X, f (As05.Z w)) - ((As05.S X).card:ℂ) * c‖ ≤
      E + edge X + 4 := by
  have h : ‖(↑(π * X) : ℂ) - ((disk X).card : ℂ)‖ ≤ edge X := by
    rw [norm_sub_rev, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs]
    exact disk_count (by positivity)
  have hd : ‖∑ z ∈ disk X, (f z - c)‖ ≤ E + edge X := by
    have a := norm_add_le_of_le he (norm_mul_le_of_le h hc)
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
    rw [mul_one] at a
    convert a using 2
    ring
  have hz (z) := norm_sub_le_of_le (hf z) hc
  have b := norm_sub_le_of_le (norm_sub_le_of_le hd (hz 0)) (hz (-1))
  rw [← endpoints hx (fun z => f z - c),sum_sub_distrib,sum_const,nsmul_eq_mul] at b
  exact b.trans (by linarith)

end Sieve
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

namespace Sieve

/-- The first term budgets the boundary errors over all congruences.
The second term pays for stopping the recursive expansion at depth k. -/
def major (X : ℝ) (s : Finset G) (q : G) (k : ℕ) :=
  edge X * ((s.card : ℝ) + 1)^k +
  2 * (π * X / N q) * exp ((∑ p ∈ s, 1 / N p)/25) / 2^k

lemma at_zero {X : ℝ} (hx : 0 ≤ X) (s : Finset G) (q : G) :
    edge X + 2 * (π * X / N q) ≤ major X s q 0 := by
  simp only [major, pow_zero, div_one, mul_one]
  have hh : 0 ≤ ∑ p ∈ s, 1 / N p :=
    sum_nonneg fun p _ => div_nonneg zero_le_one (N_nn p)
  have hn := N_nn q
  exact add_le_add le_rfl (le_mul_of_one_le_right (by positivity)
    (Real.one_le_exp_iff.mpr (by positivity)))

lemma at_empty {X : ℝ} (hx : 0 ≤ X) (q : G) (k : ℕ) : edge X ≤ major X ∅ q k := by
  have hn := N_nn q
  simp only [major, card_empty, Nat.cast_zero, zero_add, one_pow, mul_one]
  exact le_add_of_nonneg_right (by positivity)

lemma step_edge {E n : ℝ} (he : 0 ≤ E) (hn : 1 ≤ n) (k : ℕ) :
    E * n^(k+1) + 1/50 * (E * n^k) ≤ E * (n+1)^(k+1) := by
  have hn' : 0 ≤ n := by linarith
  rw [pow_succ, pow_succ]
  have hm := pow_le_pow_left₀ hn' (show n ≤ n+1 by linarith) k
  calc
    _ ≤ E * (n^k * (n+1)) := by nlinarith [mul_nonneg he (pow_nonneg hn' k)]
    _ ≤ _ := by gcongr

lemma step_tail {D L P : ℝ} (hd : 0 ≤ D) (_hp : 0 < P) (k : ℕ) :
    2 * D * exp (L / 25) / 2^(k+1) +
      1 / 50 * (2 * (D / P) * exp (L / 25) / 2^k) ≤
    2 * D * exp ((1 / P + L) / 25) / 2^(k+1) := by
  rw [add_div, exp_add, pow_succ]
  calc
    _ = 2 * D * (((1/P)/25+1) * exp (L / 25)) / (2^k * 2) := by ring
    _ ≤ _ := by
      have := add_one_le_exp (1/P/25)
      gcongr

set_option maxHeartbeats 500000 in
lemma step_major {X : ℝ} (hx : 0 ≤ X) {s : Finset G} {q p : G}
    (hp : p ∉ s) (hpr : IsPrimaryPrime p) (k : ℕ) :
    major X s q (k+1) + 1/100 * major X s (q*p) k + 1/100 * major X s (q*p) k
      ≤ major X (insert p s) q (k+1) := by
  have hn := N_nn q
  have ha := step_edge (show 0 ≤ edge X by unfold edge; positivity)
    (show 1 ≤ (s.card:ℝ) + 1 by simp) k
  have hb := step_tail (L := ∑ p ∈ s, 1 / N p)
    (show 0 ≤ π * X / N q by positivity) (N_pos hpr.2.ne_zero) k
  simp only [major, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one, sum_insert hp, N_mul,
    ← div_div]
  linarith only [ha,hb]

end Sieve
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

namespace Sieve

set_option maxHeartbeats 500000 in
theorem estimate {u v : ℂ} (hu : ‖1 + u‖ ≤ 1) (hv : ‖1 + v‖ ≤ 1)
    (hu' : ‖u‖ ≤ 1/100) (hv' : ‖v‖ ≤ 1/100)
    {X : ℝ} (hx : 0 ≤ X) {s : Finset G} (hs : ∀ p ∈ s, IsPrimaryPrime p)
    {q : G} (hq : q ≠ 0) (hc : ∀ p ∈ s, IsCoprime q p) (a : G) (k : ℕ) :
    ‖error u v X s q a‖ ≤ major X s q k := by
  induction s using Finset.induction_on generalizing q a k with
  | empty =>
    refine le_trans ?_ (at_empty hx q k)
    have he : error u v X ∅ q a =
        (↑(((coset X q a).card : ℝ) - π * X / N q) : ℂ) := by simp [error]
    rw [he, Complex.norm_real, Real.norm_eq_abs]
    exact coset_edge hx hq a
  | @insert p s hp ih =>
    cases k with
    | zero => exact (start hu hv hx hs hq a).trans (at_zero hx _ _)
    | succ k =>
      have hpr := hs p (mem_insert_self ..)
      have hs' (r) (hr : r ∈ s) := hs r (mem_insert_of_mem hr)
      have hc' (r) (hr : r ∈ s) := hc r (mem_insert_of_mem hr)
      have hc'' (r) (hr : r ∈ s) : IsCoprime (q*p) r :=
        (hc' r hr).mul_left (hpr.2.coprime_iff_not_dvd.mpr
          (primaryPrime_not_dvd_of_ne hpr (hs' r hr) (fun e => hp (e.symm ▸ hr))))
      obtain ⟨b,c,he⟩ := peel u v X s a hp (hc p (mem_insert_self ..))
      have ht := ih hs' (mul_ne_zero hq hpr.2.ne_zero) hc''
      rw [he]
      exact (norm_add_le_of_le (norm_add_le_of_le (ih hs' hq hc' a (k+1))
        (norm_mul_le_of_le hu' (ht b k))) (norm_mul_le_of_le hv' (ht c k))).trans
        (step_major hx hp hpr k)

end Sieve
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

namespace Sieve

lemma count_primes {X : ℕ} (hy : 2 ≤ y X) : ((P X).card:ℝ) + 1 ≤ y X ^ (7:ℕ) := by
  have hsub : P X ⊆ disk (y X) := by
    intro p hp
    rw [mem_disk,N_nat]
    exact (Nat.cast_le.mpr (mem_gPrimaryPrimes.mp hp).2).trans (Nat.floor_le (by linarith))
  have hb := (Nat.cast_le.mpr (card_le_card hsub)).trans
    (disk_le (show 1 ≤ y X by linarith))
  have hp := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hy 6)
    (show 0 ≤ y X by linarith)
  linarith

lemma steps {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X) :
    ((P X).card + 1 : ℝ)^⌈V X⌉₊ ≤ (X:ℝ)^(1/4:ℝ) := by
  have hv' : 0 < V X := by linarith
  have hx' : 0 ≤ (X:ℝ) := by positivity
  refine (pow_le_pow_left₀ (by positivity) (count_primes hy) _).trans ?_
  unfold y
  rw [← Real.rpow_mul_natCast hx', ← Real.rpow_mul_natCast hx']
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have h := Nat.ceil_lt_add_one hv'.le
  push_cast
  field_simp
  linarith

lemma edge_decay {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X) :
    edge X * ((P X).card + 1 : ℝ)^⌈V X⌉₊ * V X ≤ 172 * X := by
  have hx' : 1 ≤ (X:ℝ) := by linarith
  have hx0 : 0 < (X:ℝ) := by linarith
  have he : edge X ≤ 43 * (X:ℝ)^(1/2:ℝ) := by
    rw [edge,Real.sqrt_eq_rpow]
    linarith [Real.one_le_rpow hx' (show (0:ℝ) ≤ 1/2 by norm_num)]
  have hv' : V X ≤ 4 * (X:ℝ)^(1/4:ℝ) := by
    unfold V
    linarith [log_le_sub_one_of_pos (log_pos (by linarith : 1 < (X:ℝ))),
      log_le_rpow_div hx0.le (by norm_num : (0:ℝ) < 1/4)]
  calc
    _ ≤ (43 * (X:ℝ)^(1/2:ℝ)) * (X:ℝ)^(1/4:ℝ) * (4 * (X:ℝ)^(1/4:ℝ)) := by
      have hs := steps hx hv hy
      have : 0 ≤ V X := by linarith
      gcongr
    _ = 172 * X := by
      have h : (X:ℝ)^(1/2:ℝ) * (X:ℝ)^(1/4:ℝ) * (X:ℝ)^(1/4:ℝ) = X := by
        rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]
        norm_num
      linarith

lemma decay {v l : ℝ} (hv : 1 ≤ v) (hl : l ≤ 2 * v) :
    exp (l/25) * v ≤ 2 * 2^⌈v⌉₊ := by
  have h : v ≤ 2 * exp (v/2) := by linarith [add_one_le_exp (v/2)]
  calc
    _ ≤ exp (l/25) * (2 * exp (v/2)) := by gcongr
    _ = 2 * exp (l/25 + v/2) := by rw [exp_add]; ring
    _ ≤ 2 * exp ((⌈v⌉₊:ℝ) * log 2) := by
      have hb := mul_le_mul_of_nonneg_left log_two_gt_d9.le (by positivity : 0 ≤ (⌈v⌉₊:ℝ))
      gcongr
      linarith [Nat.le_ceil v]
    _ = _ := by rw [exp_nat_mul, exp_log (by norm_num)]

lemma major_decay {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X) :
    major X (P X) 1 ⌈V X⌉₊ * V X ≤ 188 * X := by
  have h : 2 * (π * X) * exp ((∑ p ∈ P X, 1 / N p)/25) / 2^⌈V X⌉₊ * V X ≤
      4 * (π * X) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (decay hv hm) (by positivity : 0 ≤ π * X)]
  rw [major,add_mul,N_one,div_one]
  linarith only [h,edge_decay hx hv hy,
    mul_le_mul_of_nonneg_right pi_lt_four.le (by positivity : (0:ℝ) ≤ X)]

end Sieve
end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

namespace Sieve

lemma major_ge {X : ℕ} (s : Finset G) (k : ℕ) :
    edge X ≤ major X s 1 k := by
  have hn : 0 ≤ edge X := by unfold edge; positivity
  rw [major, N_one]
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  exact le_mul_of_one_le_right hn (one_le_pow₀ (by simp))

set_option maxHeartbeats 600000 in
theorem compare_disk {X : ℕ} (hx : 2 ≤ (X:ℝ)) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X)
    {s t : ℝ} (hs : |s| ≤ 1/200) (ht : |t| ≤ 1/200) :
    ‖(∑ w ∈ As05.S X,
      phase (t * small X (As05.Z w+1) + s * small X (As05.Z w))) -
      ((As05.S X).card:ℂ) * ∏ p ∈ P X, localMean (phase t - 1) (phase s - 1) p‖
      * V X ≤ 564 * X := by
  let u := phase t - 1
  let v := phase s - 1
  have hu : ‖1 + u‖ ≤ 1 := by simp [u, norm_phase]
  have hw : ‖1 + v‖ ≤ 1 := by simp [v, norm_phase]
  have hpr (p) (hp : p ∈ P X) := (mem_gPrimaryPrimes.mp hp).1
  have he := estimate hu hw (shift_phase t ht) (shift_phase s hs) (Nat.cast_nonneg X)
    hpr one_ne_zero (fun _ _ => isCoprime_one_left) 0 ⌈V X⌉₊
  rw [error, show coset X 1 0 = disk X by simp [coset],N_one,div_one] at he
  dsimp [u,v] at he
  simp_rw [phase_prod] at he
  have hc : ‖∏ p ∈ P X, localMean u v p‖ ≤ 1 := by
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => mean_le hu hw (hpr p hp)
  have h := transfer hx (fun z => phase (t * small X (z+1) + s * small X z))
    _ (fun _ => (norm_phase _).le) hc he
  have hedge : 4 ≤ edge X := by unfold edge; linarith [sqrt_nonneg (X:ℝ)]
  have hm' := major_ge (X:=X) (P X) ⌈V X⌉₊
  refine (mul_le_mul_of_nonneg_right (h.trans (show _ ≤ 3 * major X (P X) 1 ⌈V X⌉₊ by
    linarith only [hedge,hm'])) (by linarith : 0 ≤ V X)).trans ?_
  linarith only [major_decay hx hv hy hm]

set_option maxHeartbeats 500000 in
theorem compare {X : ℕ} (hx' : 10000 ≤ X) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X)
    {t : ℝ} (ht : |t| ≤ 1/200) :
    ‖trunc X t - model X t‖ ≤ 564 / V X := by
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have h := compare_disk hx hv hy hm (s := -t) (by rwa [abs_neg]) ht
  have hb := As05.S_lower hx'
  have hc : 0 < ((As05.S X).card:ℝ) := by linarith
  have hc' : ((As05.S X).card:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [trunc, div_sub' hc', norm_div, Complex.norm_natCast, le_div_iff₀ (by linarith),
    div_mul_eq_mul_div, div_le_iff₀ hc]
  have e (a b : ℝ) : t * (a - b) = t * a + -t * b := by ring
  simp_rw [e]
  exact h.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 564))

end Sieve
end AddJointAux
end
end

section
open Finset GaussDisk GaussianChen Real Filter
open scoped Classical
noncomputable section
namespace AddJointAux

theorem p_mert : ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, 2 ≤ T →
    |(∑ p ∈ gPrimaryPrimes ⌊T⌋₊, 1/N p) - log (log T)| ≤ K := by
  obtain ⟨C,hC,h⟩ := gMertens_sum_inv_error
  have hl : 0 < log 2 := log_pos (by norm_num)
  refine ⟨C/log 2 + |log (log 2)| + log 2,by positivity,?_⟩
  intro T ht
  let n := ⌊T⌋₊ + 1
  have hn : T < (n:ℝ) := by dsimp [n]; push_cast; exact Nat.lt_floor_add_one _
  have hn' : 2 ≤ n := by exact_mod_cast (ht.trans hn.le)
  have hnt : (n:ℝ) ≤ T^2 := by
    dsimp [n]
    push_cast
    nlinarith [Nat.floor_le (by linarith : 0 ≤ T)]
  have ht' := log_pos (by linarith : 1 < T)
  have hn'' := log_pos (by linarith : 1 < (n:ℝ))
  have hlo := log_le_log ht' (log_le_log (by linarith : 0 < T) hn.le)
  have hhi := log_le_log hn'' (log_le_log (by linarith : 0 < (n:ℝ)) hnt)
  rw [log_pow,Nat.cast_ofNat,log_mul (by norm_num) ht'.ne'] at hhi
  have hm := h 2 n le_rfl hn'
  push_cast at hm
  rw [log_div hn''.ne' hl.ne'] at hm
  have he : gPrimaryPrimes ⌊T⌋₊ = gPrimeAnnulus 2 n := by
    ext p
    exact ⟨fun h => mem_filter.mpr ⟨h,gnorm_prime_ge_two (mem_gPrimaryPrimes.mp h).1.2⟩,
      fun h => (mem_filter.mp h).1⟩
  rw [he]
  simp only [N_nat]
  rw [abs_le] at hm ⊢
  constructor <;> linarith only [hm.1,hm.2,hlo,hhi,hl,le_abs_self (log (log 2)),
    neg_le_abs (log (log 2))]

theorem p_v_lim : Tendsto V atTop atTop :=
  (tendsto_log_atTop.comp tendsto_log_atTop).comp tendsto_natCast_atTop_atTop

theorem p_y_event : ∀ᶠ X : ℕ in atTop,
    2 ≤ (X:ℝ) ∧ 1 ≤ log (V X) ∧ 2 ≤ y X ∧ y X ≤ (X:ℝ) ∧
    log (log (y X)) = V X - (log 10000 + log (V X)) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1)).bound
    (by norm_num : (0:ℝ) < 1)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (2:ℝ)),
    p_v_lim.eventually (eventually_ge_atTop 10000),
    p_v_lim.eventually (tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually h] with X hx hv hl hh
  have hx' := log_pos (by linarith : 1 < (X:ℝ))
  have hX : 0 < (X:ℝ) := by linarith
  have hv' : 0 < V X := by linarith
  have hv2 : V X ^ 2 ≤ log X := by
    change ‖log (log X) ^ (2:ℝ)‖ ≤ 1 * ‖log X ^ (1:ℝ)‖ at hh
    rw [Real.rpow_two,Real.rpow_one,one_mul,Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg hx'.le] at hh
    exact hh
  have hlog : log (y X) = log X / (10000 * V X) := by
    rw [y,log_rpow hX,one_div,mul_comm,div_eq_mul_inv]
  refine ⟨hx,hl,?_,?_,?_⟩
  · have hL : 1 ≤ log (y X) := by
      rw [hlog,le_div_iff₀ (by positivity)]
      nlinarith
    exact (log_le_log_iff (by norm_num) (show 0 < y X by unfold y; positivity)).mp
      (by linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
  · exact Real.rpow_le_self_of_one_le (by linarith : 1 ≤ (X:ℝ))
      ((div_le_iff₀ (by positivity : 0 < 10000 * V X)).mpr (by linarith))
  · rw [hlog,log_div hx'.ne' (by positivity),log_mul (by norm_num) hv'.ne']
    rfl

theorem mertens : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    |(∑ p ∈ P X, 1/N p) - V X| ≤ C * log (V X) ∧
    (∑ p ∈ P X, 1/N p) ≤ 2 * V X := by
  obtain ⟨K,hk,h⟩ := p_mert
  have ht := log_pos (by norm_num : (1:ℝ) < 10000)
  refine ⟨K+log 10000+1,by positivity,?_⟩
  filter_upwards [p_y_event,p_v_lim.eventually (eventually_ge_atTop K)] with X hv hK
  obtain ⟨_,hl,hy,_,he⟩ := hv
  have hh := h _ hy
  rw [abs_le,he] at hh
  unfold P
  rw [abs_le]
  have hc := mul_le_mul_of_nonneg_left hl (show 0 ≤ K+log 10000 by positivity)
  constructor
  · constructor <;> linarith
  · linarith

theorem p_complement : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    P X ⊆ gPrimaryPrimes (4*X) ∧
    (∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p) ≤ C * log (V X) := by
  obtain ⟨K,hK,h⟩ := p_mert
  obtain ⟨C,hC,hm⟩ := mertens
  have hl := log_pos (by norm_num : (1:ℝ) < 3)
  refine ⟨K+log 3+C,by positivity,?_⟩
  filter_upwards [p_y_event,hm] with X hv hM
  obtain ⟨hx,hv',_,hy,_⟩ := hv
  have hs : P X ⊆ gPrimaryPrimes (4*X) := by
    have hxy : ⌊y X⌋₊ ≤ X := (Nat.floor_mono hy).trans_eq (Nat.floor_natCast X)
    intro p hp
    obtain ⟨hp,hp'⟩ := mem_gPrimaryPrimes.mp hp
    exact mem_gPrimaryPrimes.mpr ⟨hp,hp'.trans (hxy.trans (by omega))⟩
  refine ⟨hs,?_⟩
  rw [sum_sdiff_eq_sub hs]
  have h4 := (abs_le.mp (h ((4*X:ℕ):ℝ) (by push_cast; linarith))).2
  rw [Nat.floor_natCast] at h4
  push_cast at h4
  have hp := log_pos (by linarith : 1 < (X:ℝ))
  have hlog : log (4*(X:ℝ)) ≤ 3*log X := by
    have hu := log_le_log (by norm_num : (0:ℝ) < 2) hx
    rw [log_mul (by norm_num) (by linarith),
      show (4:ℝ) = 2^2 by norm_num,log_pow,Nat.cast_ofNat]
    linarith
  have hi := log_le_log (log_pos (by linarith : 1 < 4*(X:ℝ))) hlog
  rw [log_mul (by norm_num) hp.ne'] at hi
  change log (log (4*(X:ℝ))) ≤ log 3 + V X at hi
  linarith only [h4,hi,(abs_le.mp hM.1).1,
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ K+log 3 by positivity)]

end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk UniqueFactorizationMonoid
open scoped Classical
noncomputable section
namespace AddJointAux

theorem p_omega_mul {z w : G} (hz : z ≠ 0) (hw : w ≠ 0) :
    omega (z*w) = omega z + omega w := by
  unfold omega
  rw [Multiset.card_eq_card_of_rel (factors_mul hz hw),Multiset.card_add]

theorem p_omega_prod (z : G) (A : Finset G) (hA : ∀ p ∈ A, Prime p) :
    omega (∏ p ∈ A, p ^ gVal z p) = ∑ p ∈ A, gVal z p := by
  induction A using Finset.induction_on with
  | empty =>
    simp only [prod_empty,sum_empty,omega,(factors_eq_zero one_ne_zero).mpr isUnit_one,
      Multiset.card_zero]
  | @insert p A hp ih =>
    have hp' := hA p (mem_insert_self ..)
    have ht (r : G) (hr : r ∈ A) := hA r (mem_insert_of_mem hr)
    have ht' : (∏ r ∈ A, r ^ gVal z r) ≠ 0 :=
      prod_ne_zero_iff.mpr (fun r hr => pow_ne_zero _ (ht r hr).ne_zero)
    rw [prod_insert hp,sum_insert hp,p_omega_mul (pow_ne_zero _ hp'.ne_zero) ht',ih ht]
    unfold omega
    rw [Multiset.card_eq_card_of_rel (factors_pow _),Multiset.card_nsmul,
      card_factors_of_irreducible hp'.irreducible,mul_one]

theorem p_omega_eq {z : G} (hz : z ≠ 0) {M : ℕ} (hM : gnorm z ≤ M) :
    omega z = ∑ p ∈ gPrimaryPrimes M, gVal z p := by
  have hs : gPrimeFactors z ⊆ gPrimaryPrimes M := by
    intro p hp
    obtain ⟨_,hp,hd⟩ := mem_gPrimeFactors.mp hp
    exact mem_gPrimaryPrimes.mpr ⟨hp,(gnorm_le_of_dvd hz hd).trans hM⟩
  obtain ⟨u,hu⟩ := associated_prod_gPrimeFactors z hz
  have hu' : omega u = 0 := by
    rw [omega,(factors_eq_zero u.ne_zero).mpr u.isUnit,Multiset.card_zero]
  rw [← sum_subset hs (f:=gVal z) (fun p hp hnot =>
    gVal_eq_zero_of_not_mem hz (mem_gPrimaryPrimes.mp hp).1 hnot)]
  rw [← p_omega_prod z _ (fun p h => (mem_gPrimeFactors.mp h).2.1.2),
    ← hu,p_omega_mul hz u.ne_zero,hu',add_zero]

def p_hit (q z : G) : ℝ := if q ∣ z then 1 else 0

theorem p_val {p z : G} (hz : z ≠ 0) {M : ℕ} (hM : gnorm z ≤ M) (hp : Prime p) :
    (gVal z p:ℝ) = p_hit p z + ∑ k ∈ range M, p_hit (p^(k+2)) z := by
  have hb := gnorm_le_of_dvd hz (pow_gVal_dvd hz hp)
  rw [gnorm_pow] at hb
  have hk : gVal z p ≤ M := (Nat.lt_two_pow_self (n:=gVal z p)).le.trans
    ((Nat.pow_le_pow_left (gnorm_prime_ge_two hp) _).trans (hb.trans hM))
  have he : (range M).filter (fun k => p^(k+2) ∣ z) = range (gVal z p-1) := by
    ext k
    rw [mem_filter,mem_range,mem_range,pow_dvd_iff_le_gVal hz hp]
    omega
  have hs : (∑ k ∈ range M, p_hit (p^(k+2)) z) = ((gVal z p-1:ℕ):ℝ) := by
    simp only [p_hit,← sum_filter,he,sum_const,nsmul_eq_mul,mul_one,card_range]
  rw [hs,p_hit,← gVal_pos_iff hz hp]
  split
  · rw [Nat.cast_sub (by omega : 1 ≤ gVal z p),Nat.cast_one]
    ring
  · simp [show gVal z p = 0 by omega]

def p_rest (X : ℕ) (z : G) : ℝ := (omega z:ℝ) - small X z
def p_ball (M : ℕ) := (disk M).erase 0

theorem p_rest_eq (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X))
    {z : G} (hz : z ∈ p_ball (4*X)) :
    p_rest X z = (∑ p ∈ gPrimaryPrimes (4*X) \ P X, p_hit p z) +
      ∑ p ∈ gPrimaryPrimes (4*X), ∑ k ∈ range (4*X), p_hit (p^(k+2)) z := by
  obtain ⟨hz₀,hz'⟩ := mem_erase.mp hz
  rw [mem_disk,N_nat,Nat.cast_le] at hz'
  have hs : (small X z : ℝ) = ∑ p ∈ P X, p_hit p z := by
    simp only [small,p_hit,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [p_rest,hs,p_omega_eq hz₀ hz',Nat.cast_sum,
    sum_congr rfl (fun p hp => p_val hz₀ hz' (mem_gPrimaryPrimes.mp hp).1.2),
    sum_add_distrib,sum_sdiff_eq_sub hP]
  ring

theorem p_rest_nn (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X))
    {z : G} (hz : z ∈ p_ball (4*X)) : 0 ≤ p_rest X z := by
  have hp (q : G) : 0 ≤ p_hit q z := by unfold p_hit; split <;> simp
  rw [p_rest_eq _ hP hz]
  exact add_nonneg (sum_nonneg fun _ _ => hp _) (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => hp _)

theorem p_hit_sum (M : ℕ) {q : G} (hq : q ≠ 0) :
    (∑ z ∈ p_ball M, p_hit q z) ≤ 47 * M * (1 / N q) := by
  let S := (p_ball M).filter (fun z => q ∣ z)
  have he : (∑ z ∈ p_ball M, p_hit q z) = (S.card:ℝ) := by
    simp only [p_hit,S,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [he]
  have hp := N_pos hq
  by_cases hs : S.Nonempty
  · obtain ⟨z,hz⟩ := hs
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨hz₀,hz⟩ := mem_erase.mp hz
    have hM := (N_dvd hz₀ hd).trans (mem_disk.mp hz)
    have hsub : S ⊆ coset M q 0 := by
      intro w hw
      obtain ⟨hw,hw'⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨(mem_erase.mp hw).2,by simpa using hw'⟩
    have h₁ : 1 ≤ (M:ℝ) / N q := (le_div_iff₀ hp).mpr (by simpa)
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
    exact (coset_le (Nat.cast_nonneg M) hq 0 h₁ le_rfl).trans_eq (by ring)
  rw [not_nonempty_iff_eq_empty.mp hs,card_empty,Nat.cast_zero]
  positivity

theorem p_geo {r : ℝ} (hr : 2 ≤ r) (M : ℕ) :
    (∑ k ∈ range M, 1 / r^(k+2)) ≤ 2 * (1 / r^2) := by
  have hr' : 0 < r := by linarith
  induction M with
  | zero => rw [sum_range_zero]; positivity
  | succ M ih =>
    rw [sum_range_succ']
    have he : (∑ k ∈ range M, 1 / r^(k+1+2)) =
        (∑ k ∈ range M, 1 / r^(k+2)) / r := by
      rw [sum_div]
      refine sum_congr rfl fun k _ => ?_
      rw [show k+1+2 = (k+2)+1 by omega,pow_succ,div_div]
    rw [he]
    have hi : (∑ k ∈ range M, 1 / r^(k+2)) / r ≤ 1 / r^2 := by
      rw [div_le_iff₀ hr']
      exact ih.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hr (by positivity))
    linarith

theorem p_power_sum (M : ℕ) :
    (∑ p ∈ gPrimaryPrimes M, ∑ k ∈ range M, ∑ z ∈ p_ball M, p_hit (p^(k+2)) z) ≤
      47 * (M:ℝ) := by
  have h (p : G) (hp : p ∈ gPrimaryPrimes M) :
      (∑ k ∈ range M, ∑ z ∈ p_ball M, p_hit (p^(k+2)) z) ≤
        (47 * M) * (2 * (1 / (N p)^2)) := by
    have hp' := (mem_gPrimaryPrimes.mp hp).1.2
    have h₂ : 2 ≤ N p := by rw [N_nat]; exact_mod_cast gnorm_prime_ge_two hp'
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (p_geo h₂ M) (by positivity))
    rw [mul_sum]
    exact sum_le_sum fun k _ => (p_hit_sum M (pow_ne_zero (k+2) hp'.ne_zero)).trans_eq
      (by rw [N_pow])
  refine (sum_le_sum h).trans ?_
  rw [← mul_sum,← mul_sum]
  exact mul_le_of_le_one_right (by positivity) (by linarith [AddShell.shell M])

end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

theorem p_mean (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X)) :
    (∑ z ∈ p_ball (4*X), p_rest X z) ≤
      47 * (↑(4*X:ℕ):ℝ) * ((∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1 / N p) + 1) := by
  rw [sum_congr rfl (fun _ hz => p_rest_eq X hP hz),sum_add_distrib,mul_add,mul_one]
  apply add_le_add
  · rw [sum_comm,mul_sum]
    exact sum_le_sum fun p hp =>
      p_hit_sum _ (mem_gPrimaryPrimes.mp (mem_sdiff.mp hp).1).1.2.ne_zero
  rw [sum_comm]
  simp_rw [sum_comm (s:=p_ball (4*X))]
  exact p_power_sum _

theorem p_in (X : ℕ) (hx : 1 ≤ (X:ℝ)) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    As05.Z w ∈ p_ball (4*X) ∧ As05.Z w + 1 ∈ p_ball (4*X) := by
  obtain ⟨h,h₁,h₂⟩ := As05.in_S.mp hw
  rw [mem_disk] at h
  constructor
  · exact mem_erase.mpr ⟨h₁,mem_disk.mpr (by push_cast; linarith)⟩
  · refine mem_erase.mpr ⟨h₂,mem_disk.mpr ?_⟩
    push_cast
    have ht := N_add (As05.Z w) 1
    rw [N_one] at ht
    linarith

theorem p_pull (X : ℕ) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (f : ℤ × ℤ → G) (hf : Function.Injective f)
    (hg : ∀ w ∈ As05.S X, f w ∈ p_ball (4*X)) :
    (∑ w ∈ As05.S X, p_rest X (f w)) ≤ ∑ z ∈ p_ball (4*X), p_rest X z := by
  rw [← sum_image (f:=p_rest X) hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr hg)
    (fun _ hz _ => p_rest_nn X hP hz)

theorem p_phase (s t : ℝ) : ‖phase s - phase t‖ ≤ 2*|s-t| := by
  have he : phase s - phase t = (phase (s-t) - 1)*phase t := by
    unfold phase
    rw [sub_mul,← Complex.exp_add,one_mul,Complex.ofReal_sub]
    ring_nf
  rw [he,norm_mul,show ‖phase t‖ = 1 from Complex.norm_exp_I_mul_ofReal t,mul_one]
  by_cases h : |s-t| ≤ 1
  · have hh : ‖Complex.I * (↑(s-t):ℂ)‖ = |s-t| := by
      rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.norm_exp_sub_one_le (hh.trans_le h)).trans_eq (by rw [hh])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one,phase,Complex.norm_exp_I_mul_ofReal]
  linarith

theorem p_loc (X : ℕ) (hx : 1 ≤ (X:ℝ)) (hP : P X ⊆ gPrimaryPrimes (4*X))
    (t : ℝ) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    ‖phase (t * ((omega (As05.Z w + 1) : ℝ) - (omega (As05.Z w) : ℝ))) -
      phase (t * ((small X (As05.Z w + 1) : ℝ) - (small X (As05.Z w) : ℝ)))‖ ≤
      2*|t| *(p_rest X (As05.Z w + 1) + p_rest X (As05.Z w)) := by
  refine (p_phase _ _).trans ?_
  rw [← mul_sub,abs_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [sub_sub_sub_comm]
  exact le_trans (abs_sub _ _) (by
    change |p_rest X (As05.Z w+1)| + |p_rest X (As05.Z w)| ≤ _
    rw [abs_of_nonneg (p_rest_nn X hP (p_in X hx hw).2),
      abs_of_nonneg (p_rest_nn X hP (p_in X hx hw).1)])

theorem tail : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    ‖total X t - trunc X t‖ ≤ C * |t| * log (V X) := by
  obtain ⟨C,hc,h⟩ := p_complement
  refine ⟨752*(C+1),by positivity,?_⟩
  filter_upwards [h,p_y_event,eventually_ge_atTop 10000] with X hx hv hg
  intro t
  have hX : 1 ≤ (X:ℝ) := by linarith [hv.1]
  have hS := As05.S_lower hg
  have hs : 0 < ((As05.S X).card:ℝ) := by linarith
  have hm : (∑ z ∈ p_ball (4*X), p_rest X z) ≤
      188 * (As05.S X).card * ((C+1)*log (V X)) := by
    refine (p_mean X hx.1).trans ?_
    push_cast
    have hl := hv.2.1
    refine le_trans (mul_le_mul_of_nonneg_left
      (show (∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p)+1 ≤ (C+1)*log (V X)
        by linarith [hx.2]) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₁ := (p_pull X hx.1 As05.Z As05.Z_inj (fun _ hw => (p_in X hX hw).1)).trans hm
  have h₂ := (p_pull X hx.1 (fun w => As05.Z w + 1)
    (fun _ _ h => As05.Z_inj (add_right_cancel h)) (fun _ hw => (p_in X hX hw).2)).trans hm
  rw [total,trunc,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun _ hw => p_loc X hX hx.1 t hw)).trans ?_)
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₂ h₁) (by positivity : 0 ≤ 2*|t|)).trans_eq ?_
  ring

end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

def p_local (t : ℝ) (p : G) := 1 + 2 * (cos t - 1) / N p

theorem p_model (X : ℕ) (t : ℝ) :
    model X t = ((∏ p ∈ P X, p_local t p : ℝ):ℂ) := by
  rw [model,Complex.ofReal_prod]
  refine prod_congr rfl fun p _ => ?_
  unfold p_local phase
  push_cast
  rw [Complex.cos,mul_comm Complex.I (t:ℂ),mul_comm Complex.I (-(t:ℂ))]
  ring

theorem p_local_norm (t : ℝ) {p : G} (hp : 2 ≤ N p) :
    |p_local t p| ≤ 1 := by
  have hp' : 0 < N p := by linarith
  rw [p_local,abs_le]
  constructor
  · have hh : -2 ≤ 2*(cos t-1) / N p := by
      rw [le_div_iff₀ hp']
      linarith [neg_one_le_cos t]
    linarith
  have hh : 2*(cos t-1) / N p ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith [cos_le_one t]) hp'.le
  linarith

theorem p_local_error {t : ℝ} (ht : |t| ≤ 1) {p : G} (hp : 2 ≤ N p) :
    |p_local t p - exp (-t^2 * (1/N p))| ≤ 2*t^4 * (1/N p) := by
  have hp' : 0 < N p := by linarith
  let u := t^2 / N p
  have hu : 0 ≤ u := by unfold u; positivity
  have ht2 : t^2 ≤ 1 := by simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg t) ht 2
  have hu' : u ≤ 1 := (div_le_iff₀ hp').mpr (by linarith)
  have ha : |p_local t p - (1-u)| ≤ t^4 / N p := by
    rw [show p_local t p - (1-u) = 2*(cos t-(1-t^2/2))/N p by
      unfold p_local u
      ring,abs_div,abs_mul,abs_of_pos hp',abs_of_pos (by norm_num : (0:ℝ)<2)]
    apply div_le_div_of_nonneg_right _ hp'.le
    have h := Real.cos_bound ht
    rw [show |t|^4 = t^4 by rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ t^4)]] at h
    linarith [show 0 ≤ t^4 by positivity]
  have hb : |(1-u) - exp (-u)| ≤ t^4 / N p := by
    have he : ‖-u‖ ≤ 1 := by rw [norm_neg,Real.norm_of_nonneg hu]; exact hu'
    have hh := Real.norm_exp_sub_one_sub_id_le he
    rw [Real.norm_eq_abs,norm_neg,Real.norm_of_nonneg hu] at hh
    rw [abs_sub_comm,show exp (-u) - (1-u) = exp (-u) - 1 - -u by ring]
    refine hh.trans ?_
    unfold u
    rw [div_pow,← pow_mul,show (2:ℕ)*2=4 by rfl]
    exact div_le_div_of_nonneg_left (by positivity) hp' (by nlinarith)
  rw [show -t^2 * (1/N p) = -u by unfold u; ring]
  refine (abs_sub_le _ (1-u) _).trans ?_
  exact (add_le_add ha hb).trans_eq (by ring)

theorem p_approx_sum {t : ℝ} (ht : |t| ≤ 1) (A : Finset G)
    (hA : ∀ p ∈ A, 2 ≤ N p) :
    |(∏ p ∈ A, p_local t p) - exp (-t^2 * ∑ p ∈ A, 1/N p)| ≤
      2*t^4 * ∑ p ∈ A, 1/N p := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert p A hp ih =>
    have hp' := hA p (mem_insert_self ..)
    have hA' (q : G) (hq : q ∈ A) := hA q (mem_insert_of_mem hq)
    have hsum : 0 ≤ ∑ q ∈ A, 1/N q := sum_nonneg fun q _ => one_div_nonneg.mpr (N_nn q)
    have he : exp (-t^2 * ∑ q ∈ A, 1/N q) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by nlinarith) hsum)
    rw [prod_insert hp,sum_insert hp,mul_add,exp_add,mul_add,add_comm (2*t^4*(1/N p))]
    refine (abs_sub_le _ (p_local t p * exp (-t^2 * ∑ q ∈ A, 1/N q)) _).trans ?_
    rw [← mul_sub,← sub_mul,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
    exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (p_local_norm t hp')).trans
      (ih hA')) ((mul_le_of_le_one_right (abs_nonneg _) he).trans (p_local_error ht hp'))

theorem p_exp_gap {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x - exp y| ≤ |x-y| := by
  have haux (a b : ℝ) (ha : a ≤ 0) : exp a - exp b ≤ |a-b| := by
    have h := mul_le_mul_of_nonneg_right (add_one_le_exp (b-a)) (exp_pos a).le
    rw [← exp_add,sub_add_cancel] at h
    have ha' := Real.exp_le_one_iff.mpr ha
    have h₁ := mul_le_mul_of_nonneg_right (le_abs_self (a-b)) (exp_pos a).le
    have h₂ := mul_le_of_le_one_right (abs_nonneg (a-b)) ha'
    linarith
  exact abs_sub_le_iff.mpr ⟨haux _ _ hx,(haux _ _ hy).trans_eq (abs_sub_comm _ _)⟩

theorem p_transfer {X : ℕ} {C : ℝ}
    (hm : |(∑ p ∈ P X, 1/N p) - V X| ≤ C * log (V X))
    (hm' : (∑ p ∈ P X, 1/N p) ≤ 2 * V X)
    {t : ℝ} (ht : |t| ≤ 1) :
    ‖model X t - (exp (-(V X)*t^2):ℂ)‖ ≤
       4*t^4 * V X + t^2 * (C * log (V X)) := by
  let a := ∑ p ∈ P X, 1/N p
  have ha : 0 ≤ a := sum_nonneg fun q _ => one_div_nonneg.mpr (N_nn q)
  have hv : 0 ≤ V X := by unfold a at ha; linarith
  have hA (p : G) (hp : p ∈ P X) : 2 ≤ N p := by
    rw [N_nat]
    exact_mod_cast gnorm_prime_ge_two (mem_gPrimaryPrimes.mp hp).1.2
  rw [p_model,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  refine (abs_sub_le _ (exp (-t^2*a)) _).trans (add_le_add ?_ ?_)
  · refine (p_approx_sum ht (P X) hA).trans ?_
    exact (mul_le_mul_of_nonneg_left hm' (show 0 ≤ 2*t^4 by positivity)).trans_eq (by ring)
  · refine (p_exp_gap (by nlinarith [mul_nonneg (sq_nonneg t) ha])
      (by nlinarith [mul_nonneg hv (sq_nonneg t)])).trans ?_
    rw [show -t^2*a - -(V X)*t^2 = -t^2*(a-V X) by ring,abs_mul,abs_neg,
      abs_of_nonneg (sq_nonneg t)]
    exact mul_le_mul_of_nonneg_left hm (sq_nonneg t)

theorem p_radius {v C t : ℝ} (hv : 1 ≤ v) (hc : 0 < C)
    (ht : |t| ≤ v^(-3/8:ℝ)) :
    4*t^4*v + t^2*(C*log v) ≤ (4+2*C)*v^(-1/4:ℝ) := by
  have hv' : 0 < v := by linarith
  have hl : log v ≤ 2*v^(1/2:ℝ) := by
    rw [← sqrt_eq_rpow]
    linarith [log_le_self (sqrt_nonneg v),log_sqrt hv'.le]
  have h2 := pow_le_pow_left₀ (abs_nonneg t) ht 2
  have h4 := pow_le_pow_left₀ (abs_nonneg t) ht 4
  rw [sq_abs,← Real.rpow_mul_natCast hv'.le] at h2
  rw [show |t|^4 = t^4 by rw [← abs_pow,abs_of_nonneg (by positivity : 0 ≤ t^4)],
    ← Real.rpow_mul_natCast hv'.le] at h4
  rw [add_mul]
  apply add_le_add
  · rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    refine (mul_le_mul_of_nonneg_right h4 hv'.le).trans ?_
    rw [← Real.rpow_add_one hv'.ne']
    exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
  · refine (mul_le_mul h2 (mul_le_mul_of_nonneg_left hl hc.le)
      (mul_nonneg hc.le (log_nonneg hv)) (by positivity)).trans_eq ?_
    rw [show (-1/4:ℝ) = -3/8*(↑(2:ℕ):ℝ) + 1/2 by norm_num,Real.rpow_add hv']
    ring

theorem approx : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ,
    |t| ≤ (V X)^(-3/8:ℝ) → ‖model X t - (exp (-(V X)*t^2):ℂ)‖ ≤ C*(V X)^(-1/4:ℝ) := by
  obtain ⟨C,hC,h⟩ := mertens
  refine ⟨4+2*C,by positivity,?_⟩
  filter_upwards [h,p_v_lim.eventually (eventually_ge_atTop 1)] with X hm hv
  intro t ht
  have ht' := ht.trans (Real.rpow_le_one_of_one_le_of_nonpos hv (by norm_num))
  exact (p_transfer hm.1 hm.2 ht').trans (p_radius hv hC ht)

end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk
open scoped Classical
noncomputable section
namespace AddJointAux

lemma tiny_angle {v t A : ℝ} (hv : 1 ≤ v) (ha : 0 < A) (ht : |t| ≤ v^(-3/8:ℝ)) :
    A * |t| * log v + 564/v ≤ (8*A+564)*v^(-1/4:ℝ) := by
  have hv' : 0 < v := by linarith
  have hl : log v ≤ 8 * v^(1/8:ℝ) := by
    linarith [Real.log_le_rpow_div hv'.le (by norm_num : (0:ℝ)<1/8)]
  rw [add_mul]
  apply add_le_add
  · refine (mul_le_mul (mul_le_mul_of_nonneg_left ht ha.le) hl (log_nonneg hv)
      (by positivity)).trans_eq ?_
    rw [show (-1/4:ℝ) = -3/8 + 1/8 by norm_num,Real.rpow_add hv']
    ring
  · rw [div_eq_mul_inv, ← Real.rpow_neg_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
      (by norm_num)

theorem central :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ t : ℝ, |t| ≤ (V X)^(-3/8:ℝ) →
      ‖total X t - (Real.exp (-(V X)*t^2):ℂ)‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨A,ha,he⟩ := tail
  obtain ⟨B,hb,hf⟩ := approx
  obtain ⟨_,_,hm⟩ := mertens
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/8)).comp p_v_lim
  refine ⟨8*A+564+B,by positivity,?_⟩
  filter_upwards [he,hf,hm,p_y_event,eventually_ge_atTop 10000,
    p_v_lim.eventually (eventually_ge_atTop 1),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200))] with X h₁ h₂ h₃ hy hx hv hu
  intro t ht
  have hr' : V X ^ (-3/8:ℝ) ≤ 1/200 := by rw [neg_div];exact le_of_lt hu
  have h := Sieve.compare hx hv hy.2.2.1 h₃.2 (ht.trans hr')
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (model X t) _).trans
    (add_le_add ?_ (h₂ t ht))
  exact (norm_sub_le_norm_sub_add_norm_sub _ (trunc X t) _).trans
    ((add_le_add (h₁ t) h).trans (tiny_angle hv ha ht))

end AddJointAux
end
end

section
open Finset Real Filter GaussianChen GaussDisk AddJointAux
open scoped Classical
noncomputable section
namespace AddJoint

def cf (X : ℕ) (s t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (s * (omega (As05.Z w) : ℝ) + t * (omega (As05.Z w + 1) : ℝ))) /
    ((As05.S X).card : ℂ)
def cut (X : ℕ) (s t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (s * (small X (As05.Z w) : ℝ) + t * (small X (As05.Z w + 1) : ℝ))) /
    ((As05.S X).card : ℂ)
def law (X : ℕ) (s t : ℝ) : ℂ :=
  ∏ p ∈ P X, ((1 : ℂ) + ((phase t - 1) + (phase s - 1)) / (GaussDisk.N p : ℂ))
def bell (v s : ℝ) : ℂ := Complex.exp ((v:ℂ) * Complex.I * (s:ℂ) - (v:ℂ) * (s:ℂ)^2/2)

end AddJoint
end
end

section
open GaussDisk GaussianChen Real Finset Filter AddJointAux
open scoped Classical
noncomputable section
namespace AddJoint

def p_term (t : ℝ) : ℂ := Complex.I * t - (t:ℂ)^2 / 2

def p_dir (s t : ℝ) := p_term t + p_term s

def p_wave (v s t : ℝ) := Complex.exp ((v:ℂ) * p_dir s t)

theorem p_phase_err {r t : ℝ} (hr : r ≤ 1) (ht : |t| ≤ r) :
    ‖phase t - 1 - p_term t‖ ≤ r^3 * exp 1 := by
  have he : phase t - 1 - p_term t = Complex.exp (Complex.I*t) -
      ∑ m ∈ range 3, (Complex.I * (t:ℂ))^m / (m.factorial:ℂ) := by
    norm_num [sum_range_succ,Nat.factorial,p_term,phase,mul_pow,Complex.I_sq]
    ring
  rw [he]
  refine (Complex.norm_exp_sub_sum_le_norm_mul_exp _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) ht 3)
    (exp_le_exp.mpr (ht.trans hr)) (exp_pos _).le
    (pow_nonneg ((abs_nonneg t).trans ht) _)

theorem p_term_le {r t : ℝ} (hr : r ≤ 1) (ht : |t| ≤ r) :
    ‖p_term t‖ ≤ 2*r := by
  have hr' := (abs_nonneg t).trans ht
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
  norm_num
  have hs := pow_le_pow_left₀ (abs_nonneg t) ht 2
  rw [sq_abs] at hs
  nlinarith

theorem p_dir_le {r s t : ℝ} (hr : r ≤ 1) (hs : |s| ≤ r) (ht : |t| ≤ r) :
    ‖p_dir s t‖ ≤ 4*r :=
  (norm_add_le_of_le (p_term_le hr ht) (p_term_le hr hs)).trans_eq (by ring)

theorem p_wave_le {v : ℝ} (hv : 0 ≤ v) (s t : ℝ) : ‖p_wave v s t‖ ≤ 1 := by
  rw [p_wave,Complex.norm_exp,Real.exp_le_one_iff,Complex.re_ofReal_mul]
  apply mul_nonpos_of_nonneg_of_nonpos hv
  simp [p_dir,p_term,sq,Complex.mul_re]
  nlinarith [sq_nonneg s,sq_nonneg t]

theorem p_mean_le (s t : ℝ) {p : G} (hp : IsPrimaryPrime p) :
    ‖Sieve.localMean (phase t - 1) (phase s - 1) p‖ ≤ 1 := by
  apply Sieve.mean_le _ _ hp <;> rw [add_sub_cancel,phase,Complex.norm_exp_I_mul_ofReal]

theorem p_local {r s t : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    {p : G} (hp : IsPrimaryPrime p) :
    ‖Sieve.localMean (phase t - 1) (phase s - 1) p - p_wave (1/N p) s t‖ ≤
      2*exp 1*r^3 * (1/N p) + 16*r^2 * (1/(N p)^2) := by
  have hr' : 0 ≤ r := (abs_nonneg t).trans ht
  have hr1 : r ≤ 1 := by linarith
  have hp2 := Sieve.n_two hp
  have hp0 : 0 < N p := by linarith
  let u := p_dir s t / (N p:ℂ)
  have hu : ‖u‖ ≤ 4*r / N p := by
    rw [show u = _ from rfl,norm_div,Complex.norm_real,Real.norm_of_nonneg hp0.le]
    exact div_le_div_of_nonneg_right (p_dir_le hr1 hs ht) hp0.le
  have hu1 : ‖u‖ ≤ 1 := hu.trans ((div_le_iff₀ hp0).mpr (by linarith))
  have hw : p_wave (1/N p) s t = Complex.exp u := by
    rw [p_wave,Complex.ofReal_div,Complex.ofReal_one,one_div,inv_mul_eq_div]
  rw [hw]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1+u) _).trans (add_le_add ?_ ?_)
  · have he : Sieve.localMean (phase t - 1) (phase s - 1) p - (1+u) =
        ((phase t - 1 - p_term t) + (phase s - 1 - p_term s)) / (N p:ℂ) := by
      unfold Sieve.localMean u p_dir
      ring
    rw [he,norm_div,Complex.norm_real,Real.norm_of_nonneg hp0.le]
    exact (div_le_div_of_nonneg_right (norm_add_le_of_le
      (p_phase_err hr1 ht) (p_phase_err hr1 hs)) hp0.le).trans_eq (by ring)
  · rw [norm_sub_rev,← sub_sub]
    exact ((Complex.norm_exp_sub_one_sub_id_le hu1).trans
      (pow_le_pow_left₀ (norm_nonneg _) hu 2)).trans_eq (by ring)

end AddJoint

namespace AddJoint

theorem p_prod {r s t : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    (A : Finset G) (hA : ∀ p ∈ A, IsPrimaryPrime p) :
    ‖(∏ p ∈ A, Sieve.localMean (phase t - 1) (phase s - 1) p) -
      p_wave (∑ p ∈ A, 1/N p) s t‖ ≤
      2*exp 1*r^3 * (∑ p ∈ A, 1/N p) + 16*r^2 * (∑ p ∈ A, 1/(N p)^2) := by
  induction A using Finset.induction_on with
  | empty => simp [p_wave]
  | @insert p A hp ih =>
    have hp' := hA p (mem_insert_self ..)
    have hA' (q : G) (hq : q ∈ A) := hA q (mem_insert_of_mem hq)
    let a := ∑ p ∈ A, 1/N p
    let u := Sieve.localMean (phase t - 1) (phase s - 1) p
    have hw : p_wave (1/N p + a) s t = p_wave (1/N p) s t * p_wave a s t := by
      rw [p_wave,Complex.ofReal_add,add_mul,Complex.exp_add]
      rfl
    have ha : 0 ≤ a := sum_nonneg fun q _ => one_div_nonneg.mpr (N_nn q)
    rw [prod_insert hp,sum_insert hp,sum_insert hp,hw,mul_add,mul_add,add_add_add_comm,add_comm]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (u * p_wave a s t) _).trans ?_
    unfold u
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul]
    exact add_le_add
      ((mul_le_of_le_one_left (norm_nonneg _) (p_mean_le _ _ hp')).trans (ih hA'))
      ((mul_le_of_le_one_right (norm_nonneg _) (p_wave_le ha s t)).trans (p_local hr hs ht hp'))

theorem p_exp_dist {z w : ℂ} (hz : ‖Complex.exp z‖ ≤ 1) (hw : ‖Complex.exp w‖ ≤ 1) :
    ‖Complex.exp z - Complex.exp w‖ ≤ 2 * ‖z-w‖ := by
  by_cases h : ‖z-w‖ ≤ 1
  · have he : Complex.exp z - Complex.exp w = (Complex.exp (z-w)-1) * Complex.exp w := by
      rw [sub_mul,← Complex.exp_add,sub_add_cancel,one_mul]
    rw [he,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hw).trans (Complex.norm_exp_sub_one_le h)
  exact (norm_sub_le _ _).trans (by linarith)

theorem p_convert {r s t a v K : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    (ha : 0 ≤ a) (hv : 0 ≤ v) (hh : |a-v| ≤ K) :
    ‖p_wave a s t - bell v s * bell v t‖ ≤ 8*K*r := by
  have he : bell v s * bell v t = p_wave v s t := by
    unfold bell p_wave p_dir p_term
    rw [← Complex.exp_add]
    congr 1
    ring
  have hp := (abs_nonneg _).trans hh
  rw [he]
  refine (p_exp_dist (p_wave_le ha s t) (p_wave_le hv s t)).trans ?_
  rw [← sub_mul,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hh (p_dir_le (by linarith) hs ht)
    (norm_nonneg _) hp) (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by ring)

theorem p_global {X : ℕ} {C r s t : ℝ} (hr : r ≤ 1/2) (hs : |s| ≤ r) (ht : |t| ≤ r)
    (hv : 0 ≤ V X) (hm : |(∑ p ∈ P X, 1/N p) - V X| ≤ C * log (V X))
    (hm' : (∑ p ∈ P X, 1/N p) ≤ 2 * V X) :
    ‖law X s t - bell (V X) s * bell (V X) t‖ ≤
      4*exp 1*r^3*V X + 16*r^2 + 8*(C*log (V X))*r := by
  have hA (p : G) (h : p ∈ P X) := (mem_gPrimaryPrimes.mp h).1
  have ha : 0 ≤ ∑ p ∈ P X, 1/N p := sum_nonneg fun _ _ => one_div_nonneg.mpr (N_nn _)
  have hr' := (abs_nonneg s).trans hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ (p_wave (∑ p ∈ P X, 1/N p) s t) _).trans
    (add_le_add ?_ (p_convert hr hs ht ha hv hm))
  refine (p_prod hr hs ht (P X) hA).trans (add_le_add ?_ ?_)
  · exact (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 2*exp 1*r^3)).trans_eq (by ring)
  · exact mul_le_of_le_one_right (by positivity)
      ((AddShell.shell ⌊y X⌋₊).trans (by norm_num))

end AddJoint

namespace AddJoint

theorem p_small {v C : ℝ} (hv : 1 ≤ v) (hc : 0 < C) :
    let r := v ^ (-7/16:ℝ)
    4*exp 1*r^3*v + 16*r^2 + 8*(C*log v)*r ≤
      (4*exp 1+16+64*C) * v^(-1/4:ℝ) := by
  intro r
  have hv' : 0 < v := by linarith
  have hr : 0 ≤ r := by unfold r; positivity
  have h₁ : r^3 * v ≤ v^(-1/4:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast hv'.le,← Real.rpow_add_one hv'.ne']
    exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
  have h₂ : r^2 ≤ v^(-1/4:ℝ) := by
    unfold r
    rw [← Real.rpow_mul_natCast hv'.le]
    exact Real.rpow_le_rpow_of_exponent_le hv (by norm_num)
  have h₃ : log v * r ≤ 8 * v^(-1/4:ℝ) := by
    have hl := Real.log_le_self (show 0 ≤ v^(1/8:ℝ) by positivity)
    rw [Real.log_rpow hv'] at hl
    refine (mul_le_mul_of_nonneg_right
      (show log v ≤ 8*v^(1/8:ℝ) by linarith) hr).trans ?_
    unfold r
    rw [mul_assoc,← Real.rpow_add hv']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
      (by norm_num)
  rw [add_mul,add_mul]
  exact add_le_add (add_le_add
      (by rw [mul_assoc (4*exp 1)]; exact mul_le_mul_of_nonneg_left h₁ (by positivity))
      (mul_le_mul_of_nonneg_left h₂ (by norm_num)))
    (by linarith only [mul_le_mul_of_nonneg_left h₃ hc.le])

theorem approx : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
    |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
    ‖law X s t - bell (V X) s * bell (V X) t‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨C,hc,hm⟩ := AddJointAux.mertens
  refine ⟨4*exp 1+16+64*C,by positivity,?_⟩
  have hlim : Tendsto (fun X => (V X)^(-7/16:ℝ)) atTop (nhds 0) := by
    rw [show (-7/16:ℝ) = -(7/16) by ring]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 7/16)).comp p_v_lim
  filter_upwards [hm,p_v_lim.eventually (eventually_ge_atTop 1),
    hlim.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with X hm' hv hr
  intro s t hs ht
  have h : (V X)^(-7/16:ℝ) < 1/2 := hr
  exact (p_global h.le hs ht (by linarith) hm'.1 hm'.2).trans (p_small hv hc)

end AddJoint
end
end

section
open Finset Real Filter GaussianChen GaussDisk AddJointAux
open scoped Classical
noncomputable section
namespace AddJoint

set_option maxHeartbeats 500000 in
lemma compare {X : ℕ} (hx' : 10000 ≤ X) (hv : 1 ≤ V X) (hy : 2 ≤ y X)
    (hm : (∑ p ∈ P X, 1 / N p) ≤ 2 * V X)
    {s t : ℝ} (hs : |s| ≤ 1/200) (ht : |t| ≤ 1/200) :
    ‖cut X s t - law X s t‖ ≤ 564 / V X := by
  have hx : 2 ≤ (X:ℝ) := by exact_mod_cast (show 2 ≤ X by omega)
  have h := Sieve.compare_disk hx hv hy hm hs ht
  have hb := As05.S_lower hx'
  have hc : 0 < ((As05.S X).card:ℝ) := by linarith
  have hc' : ((As05.S X).card:ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  rw [cut, div_sub' hc', norm_div, Complex.norm_natCast, le_div_iff₀ (by linarith),
    div_mul_eq_mul_div, div_le_iff₀ hc]
  have e (a b : ℝ) : s * a + t * b = t * b + s * a := add_comm _ _
  simp_rw [e]
  exact h.trans (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 564))

end AddJoint
end
end

section
open Finset Real Filter GaussianChen GaussDisk AddJointAux
open scoped Classical
noncomputable section
namespace AddJoint
namespace Large

open As05 AddJointAux.Repel

lemma joint_gap {L u : ℝ} (hl : 1 ≤ log L) (hl' : 4 * log L ≤ L)
    (hu : |u| ≤ π) (hs : (log L)^(-7/16:ℝ) ≤ |u|) :
    1/L ≤ gap u ∧ (log L)^(1/8:ℝ) ≤ 4*gap u * log L := by
  have hL : 0 < L := by linarith
  have hV : 0 < log L := by linarith
  have hv : (log L)^(1/8:ℝ) ≤ 4*gap u * log L := by
    have h := pow_le_pow_left₀ (by positivity) ((div_le_div_of_nonneg_right hs
      (by norm_num : (0:ℝ) ≤ 2)).trans (chord_lower hu)) 2
    rw [div_pow,← Real.rpow_mul_natCast hV.le] at h
    have ht := mul_le_mul_of_nonneg_right h hV.le
    rw [div_mul_eq_mul_div,← Real.rpow_add_one hV.ne',
      show (-7/16:ℝ) * ↑(2:ℕ) + 1 = 1/8 by norm_num] at ht
    unfold gap
    linarith
  refine ⟨(div_le_iff₀ hL).mpr ?_,hv⟩
  have hq := (Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/8)).trans hv
  linarith only [hq,mul_le_mul_of_nonneg_left hl' (show 0 ≤ gap u by unfold gap;positivity)]

theorem lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℕ in atTop, ∀ u : ℝ, |u| ≤ π →
      (V X)^(-7/16:ℝ) ≤ |u| →
      c * V X ^ (1/8:ℝ) ≤ D X (log X) X X (F u) 0 := by
  refine ⟨1/10^50,by positivity,?_⟩
  have ht : Tendsto (fun X : ℕ => (X:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually Repel.big,ht.eventually Repel.low,
    ht.eventually eventually_gap, (tendsto_log_atTop.comp (tendsto_log_atTop.comp ht)).eventually
      (eventually_ge_atTop 1)] with X hbig hlow hl' hl u hu hs
  have hx0 : 0 ≤ (X:ℝ) := by positivity
  change 1 ≤ log (log X) at hl
  obtain ⟨hg,hg'⟩ := joint_gap hl hl' hu hs
  unfold V
  apply le_csInf
  · refine ⟨_,1,(fun _ => 1),0,0,by simp,by simpa using (show 1 ≤ log X by linarith),by simp [hx0],by simp [hx0],
      fun _ _ _ => rfl,fun _ _ => by simp,fun z hz => ?_,fun u _ => by simp,rfl⟩
    exact (hz isCoprime_one_right).elim
  rintro _ ⟨q,χ,m,t,hq₁,hq₂,hm,ht',hper,hmul,hvan,hunit,rfl⟩
  have h : Twist q χ m := ⟨fun h => by norm_num [h] at hq₁,hper,hmul,hvan,hunit⟩
  by_cases hf : m = 0 ∧ |t| ≤ log X ^ 10
  · obtain ⟨rfl,hf⟩ := hf
    have hn := Real.one_le_rpow hl (by norm_num : (0:ℝ) ≤ 1/8)
    linarith only [hlow q χ t u hg h hq₂ hf,hg',hn]
  · exact le_trans (mul_le_mul_of_nonneg_left (Real.rpow_le_self_of_one_le hl
      (by norm_num : (1:ℝ)/8 ≤ 1)) (by positivity)) (hbig q χ m t u h hq₂ hm ht' hf)

lemma large_scales {c v l d : ℝ} (_hc : 0 < c) (hv : 1 ≤ v) (hl : 1 ≤ l)
    (he : log l = v) (hd : c*v^(1/8:ℝ) ≤ d)
    (hlog : log v ≤ (min (1/200000:ℝ) (c/40)*b/2)*v^(1/8:ℝ)) :
    v ^ (2/b) ≤ min (l^(1/200000:ℝ)) (exp (d/40)) := by
  have hv0 : 0 < v := by linarith
  have hl0 : 0 < l := by linarith
  have hb := b_pos
  have hu : log v * (2/b) ≤ min (1/200000:ℝ) (c/40)*v^(1/8:ℝ) := by
    rw [←mul_div_assoc,div_le_iff₀ hb]
    linarith only [hlog]
  have hlow := hu.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
  have hhigh := hu.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
  rw [Real.rpow_def_of_pos hv0,Real.rpow_def_of_pos hl0,he]
  refine le_min (Real.exp_le_exp.mpr ?_) (Real.exp_le_exp.mpr ?_)
  · linarith only [hlow,Real.rpow_le_self_of_one_le hv (by norm_num : (1/8:ℝ)≤1)]
  · linarith only [hhigh,hd]

lemma large_log (c : ℝ) (hc : 0<c) :
    ∀ᶠ X : ℕ in atTop, log (V X) ≤ min (1/200000:ℝ) (c/40)*b/2*(V X)^(1/8:ℝ) := by
  have hV : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hb := b_pos
  have hpos : 0 < min (1/200000:ℝ) (c/40)*b/2 := by positivity
  filter_upwards [hV.eventually (eventually_ge_atTop 1),
    hV.eventually ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).bound hpos)]
    with X hX h
  have hv : 0 < V X := by linarith
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (V X)^(1/8:ℝ))] at h
  exact (le_norm_self _).trans h

end Large
end AddJoint
end
end

section
open Real MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace AddJointAux.Fourier

/- Character extraction and the Gaussian integral are adapted from
   Conjectures.Goldbach.Ogp04ShortDifference (OgpSd), including the
   phase and bell functions from Ogp04ShortDifference.Arithmetic. -/

def phase (k : ℤ) (t : ℝ) := Complex.exp ((k:ℂ) * Complex.I * (t:ℂ))
def bell (m V t : ℝ) := Complex.exp ((m:ℂ) * Complex.I * (t:ℂ) - (V:ℂ) * (t:ℂ)^2/2)

lemma phase_add (a b : ℤ) (t : ℝ) : phase (a+b) t = phase a t * phase b t := by
  simp [phase,add_mul,Complex.exp_add]

private lemma bell_factor (m V t : ℝ) (k : ℤ) :
    bell m V t * phase (-k) t =
      Complex.exp (Complex.I * ((m:ℂ) - k) * t) *
      Complex.exp (-((V:ℂ) / 2) * (t:ℂ)^2) := by
  rw [bell, phase, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma bell_prefix {V : ℝ} (hV : 0 < V) :
    √(π / (V / 2)) * √(2 * π * V) = 2 * π := by
  rw [← sqrt_mul (by positivity)]
  rw [show π / (V / 2) * (2 * π * V) = (2 * π)^2 by field_simp]
  exact sqrt_sq (by positivity)

theorem bell_exact (m V : ℝ) (hV : 0 < V) (k : ℤ) :
    (∫ t : ℝ, bell m V t * phase (-k) t) / (2 * (π : ℂ)) =
      ((exp (-((k:ℝ)-m)^2/(2*V)) / √(2*π*V) : ℝ) : ℂ) := by
  have h : 0 < ((V:ℂ)/2).re := by simp; positivity
  have hr : ((√(π / (V / 2)) : ℝ) : ℂ) =
      ((π:ℂ) / ((V:ℂ) / 2))^(1/2:ℂ) := by
    rw [sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  simp_rw [bell_factor]
  rw [fourierIntegral_gaussian h, ← hr]
  have he : -((m:ℂ)-k)^2 / (4*((V:ℂ)/2)) = ((-((k:ℝ)-m)^2 / (2*V) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he, ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_inj]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  rw [mul_right_comm, bell_prefix hV, mul_comm]

private lemma bell_osc_norm (m V t : ℝ) (k : ℤ) :
    ‖bell m V t * phase (-k) t‖ = exp (-(V/2)*t^2) := by
  rw [bell_factor, norm_mul, norm_cexp_neg_mul_sq, Complex.norm_exp]
  simp

private lemma bell_outside {V t : ℝ} (hV : 1 ≤ V)
    (ht : t ∈ (Set.Ioc (-π) π)ᶜ) :
    exp (-(V/2)*t^2) ≤ (4/V) * exp (-(1/4)*t^2) := by
  have ht' : 1 ≤ t^2 := by
    simp only [Set.mem_compl_iff, Set.mem_Ioc, not_and, not_le] at ht
    rcases le_or_gt t (-π) with h|h
    · nlinarith [pi_gt_three, sq_nonneg (t+1)]
    · nlinarith [pi_gt_three, ht h, sq_nonneg (t-1)]
  have hV' : 0 < V := by linarith
  have h1 : exp (-(V / 4)) ≤ 4 / V := by
    rw [le_div_iff₀ hV']
    nlinarith [mul_exp_neg_le_exp_neg_one (V / 4), exp_le_one_iff.mpr (show (-1:ℝ) ≤ 0 by norm_num)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 (exp_pos _).le)
  rw [← exp_add, exp_le_exp]
  nlinarith

theorem bell_bound : ∃ C : ℝ, 0 < C ∧ ∀ m V : ℝ, 1 ≤ V → ∀ k : ℤ,
    ‖(∫ t in -π..π, bell m V t * phase (-k) t) / (2 * (π : ℂ)) -
      ((exp (-((k:ℝ)-m)^2/(2*V)) / √(2*π*V) : ℝ) : ℂ)‖ ≤ C / V := by
  refine ⟨4 * √(π / (1/4)) / (2 * π), by positivity, ?_⟩
  intro m V hV k
  have hV' : 0 < V := by linarith
  let f := fun t : ℝ => bell m V t * phase (-k) t
  have hf : Integrable f := by
    refine ⟨by unfold f bell phase; fun_prop, ?_⟩
    rw [← hasFiniteIntegral_norm_iff]
    unfold f
    simp_rw [bell_osc_norm]
    exact (integrable_exp_neg_mul_sq (show 0 < V/2 by positivity)).hasFiniteIntegral
  have hi := (integrable_exp_neg_mul_sq (show (0:ℝ) < 1/4 by norm_num)).const_mul (4/V)
  rw [← bell_exact m V hV' k, ← sub_div, norm_div, ← Complex.ofReal_ofNat,
    ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos two_pi_pos,
    intervalIntegral.integral_of_le (show -π ≤ π by linarith [pi_pos]),
    ← integral_add_compl measurableSet_Ioc hf, sub_add_cancel_left, norm_neg]
  refine (div_le_div_of_nonneg_right ((norm_integral_le_integral_norm f).trans
    ((setIntegral_mono_on hf.norm.integrableOn hi.integrableOn
      measurableSet_Ioc.compl (fun t ht => (bell_osc_norm m V t k).trans_le
      (bell_outside hV ht))).trans
    (setIntegral_le_integral hi (Filter.Eventually.of_forall fun t => by dsimp; positivity))))
    two_pi_pos.le).trans_eq ?_
  rw [integral_const_mul, integral_gaussian]
  ring


lemma three_intervals {r h l : ℝ} (hr : 0 < r) (hrπ : r ≤ π)
    (hh0 : 0 ≤ h) {f : ℝ → ℂ} (hf : Continuous f)
    (hl : ∀ t, |t| ≤ r → ‖f t‖ ≤ l)
    (hh : ∀ t, |t| ≤ π → r ≤ |t| → ‖f t‖ ≤ h) :
    ‖∫ t in -π..π, f t‖ ≤ 2 * π * h + 2 * r * l := by
  have hleft : ‖∫ t in -π..-r, f t‖ ≤ h * (π-r) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=h) _).trans_eq
    · rw [abs_of_nonneg (by linarith : 0 ≤ -r - -π)]
      ring
    intro x hx
    rw [Set.uIoc_of_le (by linarith)] at hx
    rw [Set.mem_Ioc] at hx
    apply hh
    · rw [abs_of_nonpos (by linarith : x ≤ 0)]; linarith
    rw [abs_of_nonpos (by linarith : x ≤ 0)]; linarith
  have hright : ‖∫ t in r..π, f t‖ ≤ h * (π-r) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=h) _).trans_eq
    · rw [abs_of_nonneg (by linarith : 0 ≤ π-r)]
    intro x hx
    rw [Set.uIoc_of_le hrπ,Set.mem_Ioc] at hx
    apply hh
    · rw [abs_of_pos (by linarith : 0 < x)]; exact hx.2
    rw [abs_of_pos (by linarith : 0 < x)]; exact hx.1.le
  have hmid : ‖∫ t in -r..r, f t‖ ≤ l * (2*r) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=l) _).trans_eq
    · rw [abs_of_nonneg (by linarith : 0 ≤ r - -r)]
      ring
    intro x hx
    rw [Set.uIoc_of_le (by linarith),Set.mem_Ioc] at hx
    exact hl x (abs_le.mpr ⟨hx.1.le,hx.2⟩)
  rw [←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-π) r)
    (hf.intervalIntegrable r π),
    ←intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-π) (-r))
      (hf.intervalIntegrable (-r) r)]
  apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add hleft hmid)) hright).trans
  nlinarith only [mul_nonneg hr.le hh0]

lemma norm_phase (k : ℤ) (t : ℝ) : ‖phase k t‖ = 1 := by
  simp [phase,Complex.norm_exp]

end AddJointAux.Fourier
end
end

section
open Real MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace AddJoint.Inversion

/- Adapted from the character extraction and joint Gaussian estimates in
   Conjectures.Goldbach.Ogp04ShortDifference (OgpSd). -/
open AddJointAux.Fourier (phase phase_add bell_bound three_intervals norm_phase)
open AddJointAux (omega V)

private lemma gauss_peak {W : ℝ} (hW : 0 < W) (k : ℤ) :
    ‖((exp (-((k:ℝ)-W)^2/(2*W)) / √(2*π*W) : ℝ) : ℂ)‖ ≤ 1 / √W := by
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have he : exp (-((k:ℝ)-W)^2/(2*W)) ≤ 1 :=
    exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  exact (div_le_div_of_nonneg_right he (by positivity)).trans
    (div_le_div_of_nonneg_left zero_le_one (by positivity)
      (sqrt_le_sqrt (by nlinarith [pi_gt_three])))

private lemma gauss_mul_est {W C : ℝ} (hW : 1 ≤ W) (hC : 0 < C) {a b x y : ℂ}
    (ha : ‖a - x‖ ≤ C / W) (hb : ‖b - y‖ ≤ C / W)
    (hx : ‖x‖ ≤ 1 / √W) (hy : ‖y‖ ≤ 1 / √W) :
    ‖a*b - x*y‖ ≤ C * (2+C) / (W * √W) := by
  have hw : 0 < W := by linarith
  have h1 : ‖b‖ ≤ C/√W + 1/√W :=
    (norm_le_norm_sub_add b y).trans (add_le_add
      (hb.trans (div_le_div_of_nonneg_left hC.le (by positivity) (sqrt_le_iff.mpr ⟨hw.le, by nlinarith⟩))) hy)
  rw [show a*b - x*y = (a-x)*b + x*(b-y) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul ha h1 (norm_nonneg _) (by positivity))
    (mul_le_mul hx hb (norm_nonneg _) (by positivity))).trans_eq ?_
  ring

theorem bell_joint : ∃ C : ℝ, 0 < C ∧ ∀ W : ℝ, 1 ≤ W → ∀ i j : ℤ,
    ‖((∫ t in -π..π, bell W t * phase (-i) t) / (2 * (π : ℂ))) *
      ((∫ u in -π..π, bell W u * phase (-j) u) / (2 * (π : ℂ))) -
      ((exp (-(((i:ℝ)-W)^2+((j:ℝ)-W)^2)/(2*W))/(2*π*W) : ℝ) : ℂ)‖ ≤
    C / (W * √W) := by
  obtain ⟨C,hC,main⟩ := bell_bound
  refine ⟨C * (2+C),by positivity,?_⟩
  intro W hW i j
  have hw : 0 < W := by linarith
  have h := gauss_mul_est hW hC (main W W hW i) (main W W hW j)
    (gauss_peak hw i) (gauss_peak hw j)
  rw [← Complex.ofReal_mul,div_mul_div_comm (exp _), mul_self_sqrt (by positivity),
    ← exp_add, ← add_div, ← neg_add] at h
  exact h

lemma bell_norm (W t : ℝ) : ‖bell W t‖ = exp (-(W/2)*t^2) := by
  rw [bell,Complex.norm_exp]
  congr 1
  simp [←Complex.ofReal_pow]
  ring

lemma bell_tail {W t : ℝ} (hW : 1 ≤ W) (ht : W^(-7/16:ℝ) ≤ |t|) :
    ‖bell W t‖ ≤ ((16:ℕ).factorial:ℝ)*2^16 / W^2 := by
  have hw : 0 < W := by linarith
  have h : W^(1/8:ℝ)/2 ≤ W/2*t^2 := by
    have hh := pow_le_pow_left₀ (Real.rpow_nonneg hw.le _) ht 2
    rw [sq_abs,←Real.rpow_mul_natCast hw.le] at hh
    apply le_trans _ (mul_le_mul_of_nonneg_left hh (by positivity : 0≤W/2))
    rw [show (1/8:ℝ) = 1 + (-7/16:ℝ)*(↑(2:ℕ)) by norm_num,
      Real.rpow_add hw,Real.rpow_one]
    exact le_of_eq (by ring)
  have he := Real.pow_div_factorial_le_exp (W^(1/8:ℝ)/2) (by positivity) 16
  rw [div_pow,←Real.rpow_mul_natCast hw.le,show (1/8:ℝ)*↑(16:ℕ)=2 by norm_num,
    Real.rpow_two] at he
  rw [bell_norm,neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (by positivity)]
  have hh := he.trans (Real.exp_le_exp.mpr h)
  field_simp at hh ⊢
  linarith

def tr (f : ℝ → ℝ → ℂ) : ℂ :=
  ∫ s in -π..π, (∫ t in -π..π, f s t)

lemma tr_sub {f g : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hg : Continuous (Function.uncurry g)) :
    tr f - tr g = tr (fun s t => f s t - g s t) := by
  have hc {F : ℝ → ℝ → ℂ} (h : Continuous (Function.uncurry F)) :
      Continuous (fun s => ∫ t in -π..π, F s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h _ _
  have hsi {F : ℝ → ℝ → ℂ} (h : Continuous (Function.uncurry F)) (s : ℝ) :
      IntervalIntegrable (F s) volume (-π) π :=
    (show Continuous (F s) from h.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  unfold tr
  rw [← intervalIntegral.integral_sub ((hc hf).intervalIntegrable ..) ((hc hg).intervalIntegrable ..)]
  apply intervalIntegral.integral_congr
  intro s _
  exact (intervalIntegral.integral_sub (hsi hf s) (hsi hg s)).symm

lemma tr_bound {r h l : ℝ} (hr : 0 < r) (hrπ : r ≤ π) (hh0 : 0 ≤ h)
    {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    (hl : ∀ s t, |s| ≤ r → |t| ≤ r → ‖f s t‖ ≤ l)
    (hh : ∀ s t, |s| ≤ π → |t| ≤ π → r ≤ max |s| |t| → ‖f s t‖ ≤ h) :
    ‖tr f‖ ≤ 2*(2*π)^2*h + 4*r^2*l := by
  have hcont : Continuous (fun s => ∫ t in -π..π, f s t) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hf _ _
  have h1 (s : ℝ) (hs : |s| ≤ r) :
      ‖∫ t in -π..π, f s t‖ ≤ 2*π*h + 2*r*l := by
    refine three_intervals hr hrπ hh0 ?_ (fun t ht => hl s t hs ht) ?_
    · exact hf.comp (continuous_const.prodMk continuous_id)
    · intro t ht ht'
      exact hh s t (hs.trans hrπ) ht (ht'.trans (le_max_right ..))
  have h2 (s : ℝ) (hs : |s| ≤ π) (hs' : r ≤ |s|) :
      ‖∫ t in -π..π, f s t‖ ≤ 2*π*h := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=h) _).trans_eq
    · rw [abs_of_nonneg (by linarith only [pi_pos] : 0 ≤ π - -π)]
      ring
    intro t ht
    rw [Set.uIoc_of_le (by linarith only [pi_pos]),Set.mem_Ioc] at ht
    exact hh s t hs (abs_le.mpr ⟨ht.1.le,ht.2⟩) (hs'.trans (le_max_left ..))
  apply (three_intervals hr hrπ (by positivity : 0 ≤ 2*π*h) hcont h1 h2).trans
  linarith only [mul_le_mul_of_nonneg_right hrπ (by positivity : 0 ≤ π*h)]

lemma bell_le_one {W : ℝ} (hW : 1 ≤ W) (s : ℝ) : ‖bell W s‖ ≤ 1 := by
  rw [bell_norm]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (by linarith)) (sq_nonneg s))

def cost : ℝ := ((16:ℕ).factorial:ℝ)*2^16

lemma bell_joint_tail {W s t : ℝ} (hW : 1 ≤ W) (ht : W^(-7/16:ℝ) ≤ max |s| |t|) :
    ‖bell W s * bell W t‖ ≤ cost / W^2 := by
  rw [norm_mul]
  rcases le_max_iff.mp ht with hs|ht
  · exact (mul_le_of_le_one_right (norm_nonneg _) (bell_le_one hW _)).trans (bell_tail hW hs)
  · exact (mul_le_of_le_one_left (norm_nonneg _) (bell_le_one hW _)).trans (bell_tail hW ht)

def joint (W : ℝ) (i j : ℤ) : ℝ :=
  exp (-(((i:ℝ)-W)^2+((j:ℝ)-W)^2)/(2*W))/(2*π*W)
def factor (W : ℝ) (i : ℤ) : ℂ := (∫ t in -π..π, bell W t * phase (-i) t)/(2 * π : ℂ)
def osc (f : ℝ → ℝ → ℂ) (i j : ℤ) (s t : ℝ) := f s t * phase (-i) s * phase (-j) t
def product (W s t : ℝ) := bell W s * bell W t

lemma product_cont (W : ℝ) : Continuous (Function.uncurry (product W)) := by
  change Continuous (fun z : ℝ × ℝ => product W z.1 z.2)
  unfold product bell
  fun_prop

lemma osc_cont {f : ℝ → ℝ → ℂ} (hf : Continuous (Function.uncurry f)) (i j : ℤ) :
    Continuous (Function.uncurry (osc f i j)) := by
  have hf' : Continuous (fun z : ℝ × ℝ => f z.1 z.2) := hf
  change Continuous (fun z : ℝ × ℝ => f z.1 z.2 * phase (-i) z.1 * phase (-j) z.2)
  exact (hf'.mul (by unfold phase; fun_prop)).mul (by unfold phase; fun_prop)

lemma osc_norm (f g : ℝ → ℝ → ℂ) (i j : ℤ) (s t : ℝ) :
    ‖osc f i j s t - osc g i j s t‖ = ‖f s t - g s t‖ := by
  simp only [osc,←sub_mul,norm_mul,norm_phase,mul_one]

lemma tr_product (W : ℝ) (i j : ℤ) :
    tr (osc (product W) i j) / (2*π:ℂ)^2 = factor W i * factor W j := by
  have he (s t : ℝ) : osc (product W) i j s t =
      (bell W s * phase (-i) s) * (bell W t * phase (-j) t) := by
    unfold osc product
    ring
  unfold tr factor
  simp_rw [he,intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const,div_mul_div_comm,←sq]

lemma join_bounds {H L D A B W : ℝ} (hH : 0 < H) (hD : 0 < D) (hW : 1 ≤ W)
    (z : ℂ) (h1 : ‖(A:ℂ)-z‖ ≤ 2*(H+cost)/W^2 + (L/π^2)/W^(9/8:ℝ))
    (h2 : ‖z-(B:ℂ)‖ ≤ D/(W*√W)) :
    |A-B| ≤ (2*(H+cost)+L/π^2+D)/W^(9/8:ℝ) := by
  have hw : 0<W := by linarith
  have hsq : W^(9/8:ℝ) ≤ W^2 := by
    rw [←Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hW (by norm_num)
  have hs : W^(9/8:ℝ) ≤ W*√W := by
    apply (Real.rpow_le_rpow_of_exponent_le hW (by norm_num : (9/8:ℝ) ≤ 1+1/2)).trans_eq
    rw [Real.rpow_add hw,Real.rpow_one,Real.sqrt_eq_rpow]
  have hc : 0 ≤ cost := by unfold cost; positivity
  rw [←Real.norm_eq_abs, ←Complex.norm_real,Complex.ofReal_sub]
  apply (norm_sub_le_norm_sub_add_norm_sub _ z _).trans
  rw [add_div (2*(H+cost)+L/π^2),add_div (2*(H+cost))]
  exact add_le_add (h1.trans (add_le_add
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq) le_rfl))
    (h2.trans (div_le_div_of_nonneg_left hD.le (by positivity) hs))

end AddJoint.Inversion
end
end


/- Adapted from the verified Anon05Joint proof, especially AjCut, AjSieve,
   AjALarge and AjSFourier. The same truncated model counts distinct
   primary primes. Its error for the new statistic is bounded pointwise
   by the old remainder. The twist distance only uses values on primes. -/

section
open Finset Real Filter GaussianChen GaussDisk AddJointAux
open scoped Classical
noncomputable section
namespace AjDD

open UniqueFactorizationMonoid

def supportOf (z : G) : Finset (Associates G) :=
  ((factors z).map Associates.mk).toFinset

def distinct (z : G) := (supportOf z).card

lemma mem_support {z p : G} (hz : z ≠ 0) :
    Associates.mk p ∈ supportOf z ↔ Prime p ∧ p ∣ z := by
  rw [supportOf, Multiset.mem_toFinset, Multiset.mem_map]
  constructor
  · rintro ⟨q,hq,he⟩
    have h := Associates.mk_eq_mk_iff_associated.mp he
    exact ⟨h.prime_iff.mp (irreducible_iff_prime.mp (irreducible_of_factor q hq)),
      h.symm.dvd.trans (dvd_of_mem_factors hq)⟩
  · rintro ⟨hp,hd⟩
    obtain ⟨q,hq,ha⟩ := exists_mem_factors_of_dvd hz hp.irreducible hd
    exact ⟨q,hq,Associates.mk_eq_mk_iff_associated.mpr ha.symm⟩

lemma distinct_mul {x y : G} (hx : x ≠ 0) (hy : y ≠ 0) (hc : IsCoprime x y) :
    distinct (x*y) = distinct x + distinct y := by
  have he : supportOf (x*y) = supportOf x ∪ supportOf y := by
    ext a
    obtain ⟨p,rfl⟩ := Associates.exists_rep a
    rw [mem_support (mul_ne_zero hx hy),mem_union,mem_support hx,mem_support hy]
    by_cases hp : Prime p
    · simp only [hp, true_and, hp.dvd_mul]
    · simp [hp]
  have hd : Disjoint (supportOf x) (supportOf y) := by
    refine disjoint_left.mpr ?_
    intro a
    obtain ⟨p,rfl⟩ := Associates.exists_rep a
    rw [mem_support hx,mem_support hy]
    exact fun h k => h.1.not_isUnit (hc.isUnit_of_dvd' h.2 k.2)
  unfold distinct
  rw [he,card_union_of_disjoint hd]

lemma small_le (X : ℕ) {z : G} (hz : z ≠ 0) : small X z ≤ distinct z := by
  unfold small distinct
  apply card_le_card_of_injOn Associates.mk
  · intro p hp
    obtain ⟨h,hd⟩ := mem_filter.mp hp
    exact (mem_support hz).mpr ⟨(mem_gPrimaryPrimes.mp h).1.2,hd⟩
  · intro p hp q hq he
    have h := associated_iff_primary_eq.mp (Associates.mk_eq_mk_iff_associated.mp he)
    rwa [primary_eq_self (mem_gPrimaryPrimes.mp (mem_filter.mp hp).1).1.1,
         primary_eq_self (mem_gPrimaryPrimes.mp (mem_filter.mp hq).1).1.1] at h

lemma distinct_le (z : G) : distinct z ≤ AddJointAux.omega z := by
  unfold distinct supportOf AddJointAux.omega
  exact (Multiset.toFinset_card_le _).trans_eq (Multiset.card_map _ _)

lemma remainder (X : ℕ) {z : G} (hz : z ≠ 0) :
    |(distinct z : ℝ) - small X z| ≤ p_rest X z := by
  rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast small_le X hz)),p_rest]
  exact sub_le_sub (by exact_mod_cast distinct_le z) le_rfl

def weight (u : ℝ) (z : G) : ℂ := if z = 0 then 0 else phase u ^ distinct z

lemma weight_prime (u : ℝ) {z : G} (hz : Prime z) : weight u z = F u z := by
  obtain ⟨q,_,he⟩ := factors_eq_singleton_of_irreducible hz.irreducible
  simp [weight, F_prime u hz, hz.ne_zero,distinct,supportOf,he]

lemma weight_B (u : ℝ) : B (weight u) := by
  refine ⟨by simp [weight], ?_, ?_⟩
  · intro z
    by_cases hz : z = 0 <;> simp [weight, hz, phase, norm_pow, Complex.norm_exp]
  · intro x y hx hy hc
    rw [weight, ite_eq_right (mul_ne_zero hx hy), weight, ite_eq_right hx, weight, ite_eq_right hy,
      distinct_mul hx hy hc, pow_add]

lemma weight_U (u : ℝ) : U (weight u) 0 := by
  refine Or.inr ⟨by decide, fun z hz => ?_⟩
  simp [weight,hz.ne_zero,distinct,supportOf,factors_of_isUnit hz]

lemma distance_eq (X : ℕ) (u : ℝ) :
    D X (log X) X X (weight u) 0 = D X (log X) X X (F u) 0 := by
  have he (χ : Fn) (m : ℤ) (t : ℝ) :
      B2.twistLoss X (weight u) 0 χ m t = B2.twistLoss X (F u) 0 χ m t := by
    unfold B2.twistLoss
    congr 1
    apply tsum_congr
    intro z
    by_cases hz : Prime z
    · rw [weight_prime u hz]
    · simp [hz]
  unfold D losses
  simp_rw [he]

def cf (X : ℕ) (s t : ℝ) : ℂ :=
  (∑ w ∈ As05.S X, phase (s * (distinct (As05.Z w) : ℝ) + t * (distinct (As05.Z w + 1) : ℝ))) /
    ((As05.S X).card : ℂ)

open AddJoint (bell cut law)

lemma cut_point {X : ℕ}
    (s t : ℝ) {w : ℤ × ℤ} (hw : w ∈ As05.S X) :
    ‖phase (s * (distinct (As05.Z w) : ℝ) + t * (distinct (As05.Z w + 1) : ℝ)) -
      phase (s * (small X (As05.Z w) : ℝ) + t * (small X (As05.Z w + 1) : ℝ))‖ ≤
      2 * max |s| |t| * (p_rest X (As05.Z w) + p_rest X (As05.Z w + 1)) := by
  refine (p_phase _ _).trans ?_
  rw [add_sub_add_comm, ← mul_sub, ← mul_sub, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by norm_num)

  obtain ⟨_,h,h'⟩ := As05.in_S.mp hw
  rw [abs_mul,abs_mul,mul_add]
  exact add_le_add
    (mul_le_mul (le_max_left _ _) (remainder X h) (abs_nonneg _) (by positivity))
    (mul_le_mul (le_max_right _ _) (remainder X h') (abs_nonneg _) (by positivity))

theorem dropped : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
    ‖cf X s t - cut X s t‖ ≤ C * max |s| |t| * log (V X) := by
  obtain ⟨C,hc,h⟩ := p_complement
  refine ⟨752*(C+1),by positivity,?_⟩
  filter_upwards [h,p_y_event,eventually_ge_atTop 10000] with X hx hv hg
  intro s t
  have hX : 1 ≤ (X:ℝ) := by linarith [hv.1]
  have hS := As05.S_lower hg
  have hs : 0 < ((As05.S X).card:ℝ) := by linarith
  have hm : (∑ z ∈ p_ball (4*X), p_rest X z) ≤
      188 * (As05.S X).card * ((C+1)*log (V X)) := by
    refine (p_mean X hx.1).trans ?_
    push_cast
    have hl := hv.2.1
    refine le_trans (mul_le_mul_of_nonneg_left
      (show (∑ p ∈ gPrimaryPrimes (4*X) \ P X, 1/N p)+1 ≤ (C+1)*log (V X)
        by linarith [hx.2]) (by positivity)) ?_
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h₁ := (p_pull X hx.1 As05.Z As05.Z_inj (fun _ hw => (p_in X hX hw).1)).trans hm
  have h₂ := (p_pull X hx.1 (fun w => As05.Z w + 1)
    (fun _ _ h => As05.Z_inj (add_right_cancel h)) (fun _ hw => (p_in X hX hw).2)).trans hm
  rw [cf,cut,← sub_div,← sum_sub_distrib,norm_div,Complex.norm_natCast,div_le_iff₀ hs]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun _ hw => cut_point s t hw)).trans ?_)
  rw [← mul_sum,sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂)
    (by positivity : 0 ≤ 2 * max |s| |t|)).trans_eq ?_
  ring

theorem reduction :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
      |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - law X s t‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨A,ha,he⟩ := dropped
  obtain ⟨_,_,hm⟩ := mertens
  have hr := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<7/16)).comp p_v_lim
  refine ⟨8*A+564,by positivity,?_⟩
  filter_upwards [he,hm,p_y_event,eventually_ge_atTop 10000,
    p_v_lim.eventually (eventually_ge_atTop 1),
    hr.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/200))] with X h₁ h₃ hy hx hv hu
  intro s t hs ht
  have hr' : V X ^ (-7/16:ℝ) ≤ 1/200 := by rw [neg_div];exact le_of_lt hu
  have h := AddJoint.compare hx hv hy.2.2.1 h₃.2 (hs.trans hr') (ht.trans hr')
  have hmax : abs (max |s| |t|) ≤ V X ^ (-3/8:ℝ) := by
    rw [abs_of_nonneg (show 0 ≤ max |s| |t| by positivity)]
    exact (max_le hs ht).trans (Real.rpow_le_rpow_of_exponent_le hv (by norm_num))
  have hb := tiny_angle hv ha hmax
  rw [abs_of_nonneg (show 0 ≤ max |s| |t| by positivity)] at hb
  exact (norm_sub_le_norm_sub_add_norm_sub _ (cut X s t) _).trans
    ((add_le_add (h₁ s t) h).trans hb)

theorem central :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ,
      |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - bell (V X) s * bell (V X) t‖ ≤ C * (V X)^(-1/4:ℝ) := by
  obtain ⟨A,ha,hA⟩ := reduction
  obtain ⟨B,hb,hB⟩ := AddJoint.approx
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,hB] with X h₁ h₂ s t hs ht
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (law X s t) _).trans
    (add_le_add (h₁ s t hs ht) (h₂ s t hs ht))

namespace Large
open As05
open AddJoint.Large (large_scales large_log)
lemma phase_sum (s t : ℝ) {z : G} (h0 : z ≠ 0) (h1 : z+1 ≠ 0) :
    phase (s * (distinct z : ℝ) + t * (distinct (z+1) : ℝ)) = weight s z * weight t (z+1) := by
  rw [weight,ite_eq_right h0,weight,ite_eq_right h1,phase,phase,phase,←Complex.exp_nat_mul,
    ←Complex.exp_nat_mul,←Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast
  ring

lemma cf_corr (X : ℕ) (s t : ℝ) :
    cf X s t = corr X (weight s) (weight t) 1 1 0 / ((As05.S X).card : ℂ) := by
  unfold cf corr
  refine congrArg (fun c : ℂ => c / ((As05.S X).card : ℂ)) ?_
  rw [show coset (X : ℝ) 1 0 = disk X by simp [coset],
    As05.S_sum X (fun z => weight s z * weight t (z+1)) (by simp [weight]) (by simp [weight])]
  refine sum_congr rfl ?_
  intro w hw
  exact phase_sum s t (As05.in_S.mp hw).2.1 (As05.in_S.mp hw).2.2

lemma cf_swap {X : ℝ} (hx : 1 ≤ X) (s t : ℝ) :
    ‖corr X (weight s) (weight t) 1 1 0 - corr X (weight t) (weight s) (-1) 1 0‖ ≤ 200 * √X := by
  let f : G → ℂ := fun z => weight t z * weight s (z + -1)
  have hf : ∀ z, ‖f z‖ ≤ 1 := by
    intro z
    dsimp [f]
    rw [norm_mul]
    simpa using mul_le_mul ((weight_B t).2.1 z) ((weight_B s).2.1 (z + -1)) (norm_nonneg _) zero_le_one
  have h1 : 1 ≤ √X := by simpa using sqrt_le_sqrt hx
  have hh : ‖GaussDisk.ι 1‖ ≤ 1 := by simp
  have hs := disk_translate (zero_le_one.trans hx) le_rfl h1 hh zero_le_one hf
  have he : coset X 1 0 = disk X := by simp [coset]
  have hF (z : G) : f (1+z) = weight s z * weight t (z+1) := by
    simp [f,add_comm 1 z,mul_comm]
  simpa only [corr,he,hF,mul_one,f] using hs

lemma bound (hall : As05.AsDiskAll) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℕ in atTop, ∀ u v : ℝ, |u| ≤ π →
      (V X)^(-7/16:ℝ) ≤ |u| → ∀ η : G, N η = 1 →
        ‖corr X (weight u) (weight v) η 1 0‖ ≤ K * X / (V X)^2 := by
  obtain ⟨c,hc,hsep⟩ := AddJoint.Large.lower
  obtain ⟨K,hK,hdisk⟩ := hall
  have hV : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨K*π,by positivity,?_⟩
  filter_upwards [hsep,large_log c hc,hV.eventually (eventually_ge_atTop 1),
    eventually_ge_atTop 10000,As05.log_bound 2,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 24))] with X hsep' hlog hv hx hs hl u v hu hu' η hη
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hs
  have hx3 : 3 ≤ (X:ℝ) := by exact_mod_cast (show 3≤X by omega)
  have hl1 : 1 ≤ log (X:ℝ) := by linarith
  have hsep'' := hsep' u hu hu'
  rw [← distance_eq] at hsep''
  let L := min ((log X)^(1/200000:ℝ)) (exp (D X (log X) X X (weight u) 0 / 40))
  have hL : V X ^ (2/b) ≤ L := large_scales hc hv hl1 rfl hsep'' hlog
  have hb := b_pos
  have hL1 : 1 ≤ L^(1/100:ℝ) :=
    Real.one_le_rpow ((Real.one_le_rpow hv (by positivity)).trans hL) (by norm_num)
  have hq := Real.rpow_le_self_of_one_le hl1 (by norm_num : (4/200000:ℝ)≤1)
  have hs' := As05.shift_size hx3 hl hs
  have hbase := hdisk X (log X) X X (weight u) (weight v) 0 0 hx3 (weight_B _) (weight_B _)
    (weight_U _) hq hs' η 1 hη.ge (hη.le.trans hL1) one_ne_zero
  change ‖∑' z : G, if N z ≤ X ∧ 1 ∣ z-0 then weight u z*weight v (z+η) else 0‖/(π*X) ≤
    K*L^(-b) at hbase
  rw [corr_sum] at hbase
  have h := As05.shift_decay (by linarith : 0<(X:ℝ)) hK hv (by positivity) hL hbase
  rw [div_mul_cancel₀ _ hb.ne',Real.rpow_ofNat] at h
  exact h

end Large

theorem large (hall : As05.AsDiskAll) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop, ∀ s t : ℝ, |s| ≤ π → |t| ≤ π →
      (V X)^(-7/16:ℝ) ≤ max |s| |t| → ‖cf X s t‖ ≤ C / (V X)^2 := by
  obtain ⟨K,hK,hbound⟩ := Large.bound hall
  refine ⟨K+200, by positivity, ?_⟩
  filter_upwards [hbound, As05.log_bound 2, eventually_ge_atTop 10000,
    tendsto_natCast_atTop_atTop.eventually (Real.tendsto_log_atTop.eventually
      (eventually_ge_atTop 2))] with X hB hlog hx hl s t hs ht hu
  have hx' : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1≤X by omega)
  have hlog' : 0 < log X := by linarith
  have hv : 0 < V X := log_pos (by linarith)
  have hV : V X ≤ log X := by unfold V; linarith [Real.log_le_sub_one_of_pos hlog']
  rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hlog
  have hsize : (V X)^2 ≤ √(X:ℝ) := (pow_le_pow_left₀ hv.le hV 2).trans hlog
  have hb : ‖corr X (weight s) (weight t) 1 1 0‖ ≤ K * X / (V X)^2 + 200 * √(X:ℝ) := by
    rcases le_max_iff.mp hu with h|h
    · exact (hB s t hs h 1 N_one).trans (le_add_of_nonneg_right (by positivity))
    · rw [add_comm]
      exact (norm_le_norm_sub_add _ _).trans
        (add_le_add (Large.cf_swap hx' s t) (hB t s ht h (-1) (by simp)))
  have hlb := As05.S_lower hx
  have hpos : 0 < ((As05.S X).card:ℝ) := by linarith
  rw [Large.cf_corr,norm_div,Complex.norm_natCast,div_le_iff₀ hpos]
  refine hb.trans ?_
  have hne : V X ^ 2 ≠ 0 := by positivity
  apply le_of_mul_le_mul_right _ (show 0 < V X ^ 2 by positivity)
  rw [add_mul,div_mul_cancel₀ _ hne,div_mul_eq_mul_div,div_mul_cancel₀ _ hne]
  have he : √(X:ℝ) * V X ^ 2 ≤ X := by
    simpa only [Real.mul_self_sqrt (Nat.cast_nonneg X)] using
      mul_le_mul_of_nonneg_left hsize (sqrt_nonneg (X:ℝ))
  linarith only [he, hlb, mul_le_mul_of_nonneg_left hlb hK.le]

end AjDD
end
end

open Real MeasureTheory Filter Finset
open scoped Classical
noncomputable section
namespace AjDD
open AddJointAux (V)
open AddJoint (bell)
namespace Inversion
open AddJointAux.Fourier (phase phase_add)
open AddJoint.Inversion (factor osc product osc_cont product_cont osc_norm cost bell_joint_tail tr_bound tr_product tr tr_sub)

lemma phase_integral (j : ℤ) :
    (∫ t in -π..π, phase j t) = if j = 0 then (2 * π : ℂ) else 0 := by
  by_cases h : j = 0
  · simp [h,phase,two_mul,sub_neg_eq_add]
  rw [ite_eq_right h]
  unfold phase
  rw [integral_exp_mul_complex (by exact mul_ne_zero (Int.cast_ne_zero.mpr h) Complex.I_ne_zero)]
  have he : Complex.exp (↑j * Complex.I * ↑π) =
      Complex.exp (↑j * Complex.I * ↑(-π)) := by
    rw [show (↑j : ℂ) * Complex.I * ↑π =
        (↑j : ℂ) * Complex.I * ↑(-π) + (↑j : ℂ)*(2*↑π*Complex.I) by push_cast; ring,
        Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
  rw [he,sub_self,zero_div]

lemma extract {α : Type} (T : Finset α) (A : α → ℂ) (M : α → ℤ) (k : ℤ) :
    (∫ t in -π..π, (∑ x ∈ T, A x * phase (M x) t) * phase (-k) t) =
      (∑ x ∈ T.filter (fun x => M x = k), A x) * (2 * π : ℂ) := by
  simp_rw [sum_mul, mul_assoc, ← phase_add]
  rw [intervalIntegral.integral_finsetSum]
  · rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    rw [intervalIntegral.integral_const_mul,phase_integral]
    by_cases hx : M x = k
    · simp [hx]
    · simp [hx, show M x + -k ≠ 0 by omega]
  · intro i _
    apply Continuous.intervalIntegrable
    unfold phase
    fun_prop

def first (w : ℤ × ℤ) : ℤ := (distinct (As05.Z w) : ℤ)
def second (w : ℤ × ℤ) : ℤ := (distinct ⟨w.1+1,w.2⟩ : ℤ)
def prob (X : ℕ) (i j : ℤ) : ℝ :=
  (((As05.S X).filter (fun z => first z = i ∧ second z = j)).card : ℝ) / (As05.S X).card

lemma repr (X : ℕ) (s t : ℝ) :
    cf X s t = ∑ z ∈ As05.S X, 1/((As05.S X).card:ℂ) * phase (first z) s * phase (second z) t := by
  simp_rw [mul_assoc]
  rw [←mul_sum, one_div, inv_mul_eq_div]
  unfold cf
  refine congrArg (fun u : ℂ => u / ((As05.S X).card:ℂ)) ?_
  refine sum_congr rfl ?_
  intro z _
  have hz : As05.Z z + 1 = ⟨z.1+1,z.2⟩ := by
    apply Zsqrtd.ext <;> simp [As05.Z]
  rw [hz, first, second, AddJointAux.phase, phase, phase, ←Complex.exp_add]
  refine congrArg Complex.exp ?_
  push_cast
  ring

lemma cf_cont (X : ℕ) : Continuous (Function.uncurry (cf X)) := by
  change Continuous (fun p : ℝ × ℝ => cf X p.1 p.2)
  simp_rw [repr,phase]
  fun_prop

lemma inversion (X : ℕ) (i j : ℤ) :
    (∫ s in -π..π, (∫ t in -π..π, cf X s t * phase (-i) s * phase (-j) t)) /
      ((2 * π : ℂ)^2) = (prob X i j : ℂ) := by
  let T := (As05.S X).filter (fun z => second z = j)
  let A := 1/((As05.S X).card : ℂ)
  have he (s : ℝ) : (∫ t in -π..π, cf X s t * phase (-i) s * phase (-j) t) =
        ((∑ z ∈ T, A * phase (first z) s) * phase (-i) s) * (2 * π : ℂ) := by
    let H (z : ℤ × ℤ) := A * phase (first z) s * phase (-i) s
    have hf (t : ℝ) : cf X s t * phase (-i) s = ∑ z ∈ As05.S X, H z * phase (second z) t := by
      rw [repr,sum_mul]
      exact sum_congr rfl fun _ _ => by unfold H A; ring
    simp_rw [hf]
    rw [extract _ H second j, sum_mul]
    simp only [T,H,sum_mul]
  simp_rw [he]
  rw [intervalIntegral.integral_mul_const,extract T (fun _ => A) first i,
    mul_assoc,← sq,mul_div_cancel_right₀ _ (by
      exact pow_ne_zero 2 (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)))]
  rw [sum_const,nsmul_eq_mul,show T.filter (fun z => first z = i) =
    (As05.S X).filter (fun z => first z = i ∧ second z = j) by
      ext z; simp only [T,mem_filter]; tauto]
  unfold prob A
  push_cast
  ring

lemma local_bound {X : ℕ} {H L : ℝ} (hH : 0 < H) (hW : 1 ≤ V X)
    (hh : ∀ s t : ℝ, |s| ≤ π → |t| ≤ π →
      (V X)^(-7/16:ℝ) ≤ max |s| |t| → ‖cf X s t‖ ≤ H / (V X)^2)
    (hl : ∀ s t : ℝ, |s| ≤ (V X)^(-7/16:ℝ) → |t| ≤ (V X)^(-7/16:ℝ) →
      ‖cf X s t - bell (V X) s * bell (V X) t‖ ≤ L * (V X)^(-1/4:ℝ)) (i j : ℤ) :
    ‖(prob X i j : ℂ) - factor (V X) i * factor (V X) j‖ ≤
      2*(H+cost)/(V X)^2 + (L/π^2)/(V X)^(9/8:ℝ) := by
  have hw : 0 < V X := by linarith
  let r := (V X)^(-7/16:ℝ)
  let F := osc (cf X) i j
  let G := osc (product (V X)) i j
  have hf : Continuous (Function.uncurry F) := osc_cont (cf_cont X) i j
  have hg : Continuous (Function.uncurry G) := osc_cont (product_cont _) i j
  have h1 (s t : ℝ) (hs : |s|≤r) (ht : |t|≤r) :
      ‖F s t - G s t‖ ≤ L * (V X)^(-1/4:ℝ) := by
    unfold F G
    rw [osc_norm]
    exact hl s t hs ht
  have h2 (s t : ℝ) (hs : |s|≤π) (ht : |t|≤π) (hr : r ≤ max |s| |t|) :
      ‖F s t - G s t‖ ≤ (H + cost)/(V X)^2 := by
    unfold F G
    rw [osc_norm,add_div]
    exact (norm_sub_le ..).trans (add_le_add (hh s t hs ht hr) (bell_joint_tail hW hr))
  have hrπ : r ≤ π := (Real.rpow_le_one_of_one_le_of_nonpos hW
    (by norm_num : (-7/16:ℝ)≤0)).trans (by linarith only [Real.pi_gt_three])
  have hr : 0 < r := by unfold r; positivity
  have hcost : 0 ≤ cost := by unfold cost; positivity
  have hc : Continuous (Function.uncurry (fun s t => F s t - G s t)) := hf.sub hg
  have hu := tr_bound hr hrπ (by positivity : 0 ≤ (H+cost)/(V X)^2) hc h1 h2
  rw [←inversion,←tr_product,←sub_div,norm_div,norm_pow,
    ←Complex.ofReal_ofNat,←Complex.ofReal_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.two_pi_pos]
  change ‖tr F - tr G‖ / (2*π)^2 ≤ _
  rw [tr_sub hf hg]
  apply (div_le_div_of_nonneg_right hu (sq_nonneg _)).trans_eq
  have he : r^2 * (V X)^(-1/4:ℝ) = ((V X)^(9/8:ℝ))⁻¹ := by
    unfold r
    rw [←Real.rpow_mul_natCast hw.le,←Real.rpow_add hw,←Real.rpow_neg hw.le]
    norm_num
  rw [show 4*r^2*(L * (V X)^(-1/4:ℝ)) =
    4*L*(r^2*(V X)^(-1/4:ℝ)) by ring,he]
  field_simp
  ring

end Inversion
end AjDD
end

open Real Filter
open AddJointAux (V)

theorem Conjectures.Goldbach.Anon05JointDistinctDistinctV2 : (by
  classical
  exact
    let S := fun X : ℕ => ((Finset.Icc (-(X : ℤ)) (X : ℤ)) ×ˢ (Finset.Icc (-(X : ℤ)) (X : ℤ))).filter (fun z => z.1^2+z.2^2 ≤ (X : ℤ) ∧ z ≠ (0,0) ∧ z ≠ (-1,0))
    let U := fun X : ℕ => Real.log (Real.log X)
    let F := fun x y : ℤ => (((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).map Associates.mk).toFinset.card : ℤ)
    let G := fun x y : ℤ => (((UniqueFactorizationMonoid.factors (⟨x,y⟩ : GaussianInt)).map Associates.mk).toFinset.card : ℤ)
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ X : ℕ, N ≤ X → ∀ a b : ℤ, |((((S X).filter (fun z => F z.1 z.2 = a ∧ G (z.1+1) z.2 = b)).card : ℝ)/(S X).card) - Real.exp (-(((a : ℝ)-U X)^2+((b : ℝ)-U X)^2)/(2*U X))/(2*Real.pi*U X)| ≤ C / (U X)^(9/8 : ℝ)) := by
  classical
  obtain ⟨H,hH,hhigh⟩ := AjDD.large Conjectures.Goldbach.Ogp05DiskAll
  obtain ⟨L,hL,hlow⟩ := AjDD.central
  obtain ⟨D,hD,hgauss⟩ := AddJoint.Inversion.bell_joint
  have hv : Tendsto V atTop atTop := Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ha : ∀ᶠ X : ℕ in atTop, ∀ i j : ℤ,
      |AjDD.Inversion.prob X i j - AddJoint.Inversion.joint (V X) i j| ≤
        (2*(H+AddJoint.Inversion.cost)+L/π^2+D)/(V X)^(9/8:ℝ) := by
    filter_upwards [hhigh,hlow,hv.eventually (eventually_ge_atTop 1)] with X h1 h2 h3 i j
    exact AddJoint.Inversion.join_bounds hH hD h3 _ (AjDD.Inversion.local_bound hH h3 h1 h2 i j)
      (hgauss _ h3 i j)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ha
  have hc : 0 ≤ AddJoint.Inversion.cost := by unfold AddJoint.Inversion.cost; positivity
  exact ⟨2*(H+AddJoint.Inversion.cost)+L/π^2+D,by positivity,N,hN⟩
