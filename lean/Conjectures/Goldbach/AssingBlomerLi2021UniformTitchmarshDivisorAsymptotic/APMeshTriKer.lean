import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeshTriDefs
import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APMeanCRT

/-! Restriction to unit products and removal of the low projection.
The constant and norm estimates adapt this project's TDAP.Low.LowProjection. -/

noncomputable section
open Finset Filter
open scoped Classical
namespace TDAP.Mesh

section
open ArithmeticFunction
private theorem proj_const {z q : ℕ} (hq : 1 ≤ q) (hz : 1 ≤ z) (c : ℝ) :
    proj z q (fun _ => c) = c := by
  have h (d : ℕ) :
      (∑ v ∈ d.divisors, (moebius (d / v) : ℝ) * c) = if d = 1 then c else 0 := by
    rw [← sum_mul, ← Nat.sum_divisorsAntidiagonal' (fun u _ => (moebius u : ℝ)),
      Nat.sum_divisorsAntidiagonal (fun u _ => (moebius u : ℝ))]
    simp only [← intCoe_apply, ← coe_mul_zeta_apply, coe_moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
    split <;> simp
  unfold proj
  simp_rw [h]
  have hone : 1 ∈ q.divisors.filter (fun d => d ≤ z) := mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), hz⟩
  rw [sum_eq_single_of_mem 1 hone (fun d _ hd => ite_eq_right hd), ite_eq_left rfl]

private theorem proj_bound {q z : ℕ} {F : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ v ∈ q.divisors, v ≤ z → |F v| ≤ B) :
    |proj z q F| ≤ (q.divisors.card : ℝ)^2 * B := by
  let S := q.divisors.filter (fun d => d ≤ z)
  calc
    _ ≤ ∑ d ∈ S, (q.divisors.card : ℝ) * B := by
      refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun d hd => ?_)
      obtain ⟨hdq, hdz⟩ := mem_filter.mp hd
      have hs := Nat.divisors_subset_of_dvd (Nat.mem_divisors.mp hdq).2
        (Nat.dvd_of_mem_divisors hdq)
      refine (abs_sum_le_sum_abs ..).trans ?_
      calc
        _ ≤ ∑ _v ∈ d.divisors, B := by
          refine sum_le_sum fun v hv => ?_
          rw [abs_mul]
          have hm : |(moebius (d / v) : ℝ)| ≤ 1 := by
            exact_mod_cast (abs_moebius_le_one (n := d / v))
          exact (mul_le_of_le_one_left (abs_nonneg _) hm).trans
            (h v (hs hv) ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hdq)
              (Nat.dvd_of_mem_divisors hv)).trans hdz))
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hs) hB
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, ← mul_assoc, pow_two]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_filter_le q.divisors (fun d => d ≤ z))
        (Nat.cast_nonneg _)) hB

end

private theorem ker_vanish {q t : ℕ} {a : ℤ} (hq : 1 ≤ q) (ha : q.Coprime a.natAbs)
    (ht : ¬ t.Coprime q) (z : ℕ) : ker z a q t = 0 := by
  rw [ker, Mean.hit_eq_atom hq ha]
  simp [low, proj, atom, ht]

private theorem ker_center {q z t : ℕ} (hq : 1 ≤ q) (hz : 1 ≤ z)
    (ht : t.Coprime q) (a : ℤ) :
    ker z a q t = err a q t - proj z q (fun v =>
      (v.totient : ℝ) / q.totient * err a v t) := by
  have he : proj z q (fun v => (v.totient : ℝ) / q.totient * err a v t) =
      proj z q (fun v => atom a q v t - atom a q 1 t) := by
    unfold proj
    refine sum_congr rfl fun d hd => sum_congr rfl fun v hv => ?_
    have hvq := dvd_trans (Nat.dvd_of_mem_divisors hv)
      (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
    have hvt : (v.totient : ℝ) ≠ 0 :=
      by exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hv)).ne'
    have hqt : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
    congr 1
    dsimp only [err, atom]
    rw [ite_eq_left ht, ite_eq_left ht, ite_eq_left (ht.of_dvd_right hvq)]
    field_simp
  have hs : proj z q (fun v => atom a q v t - atom a q 1 t) =
      low z a q t - proj z q (fun _ => atom a q 1 t) := by
    simp only [low, proj, mul_sub, sum_sub_distrib]
  rw [he, hs, proj_const hq hz, ker, err]
  ring

private theorem ker_total {ι : Type} {q z : ℕ} (hq : 1 ≤ q) (hz : 1 ≤ z)
    (a : ℤ) (S : Finset ι) (t : ι → ℕ) (w : ι → ℝ)
    (ht : ∀ i ∈ S, (t i).Coprime q) :
    (∑ i ∈ S, w i * ker z a q (t i)) =
      (∑ i ∈ S, w i * err a q (t i)) - proj z q (fun v =>
        (v.totient : ℝ) / q.totient * ∑ i ∈ S, w i * err a v (t i)) := by
  rw [sum_congr rfl (fun i hi => congrArg (fun r => w i * r) (ker_center hq hz (ht i hi) a))]
  simp only [mul_sub, sum_sub_distrib, proj, mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun v _ => sum_congr rfl fun i _ => ?_
  ring

private theorem loss {R y : ℝ} (hR : 0 ≤ R) (hy : 2 ≤ y) :
    R / y ^ 12000 + y^2 * (y * (R / y^12000)) ≤ R / y^10000 := by
  have h1 : 1 ≤ y := by linarith
  have hp : 0 < y := by linarith
  have h : 1 + y^3 ≤ y^2000 := calc
    _ ≤ y^3 + y^3 := add_le_add_left (one_le_pow₀ h1) _
    _ = y^3 * 2 := by ring
    _ ≤ y^3 * y := mul_le_mul_of_nonneg_left hy (by positivity)
    _ = y^4 := (pow_succ y 3).symm
    _ ≤ _ := pow_le_pow_right₀ h1 (by decide)
  calc
    _ = R / y ^ 12000 * (1 + y^3) := by
      rw [mul_add, mul_one, ← mul_assoc (y^2), ← pow_succ, mul_comm (y^3)]
    _ ≤ R / y ^ 12000 * y ^ 2000 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by
      rw [show 12000 = 10000 + 2000 from rfl, pow_add,
        div_mul_eq_div_div, div_mul_cancel₀ _ (by positivity)]

private theorem scale_est {R y : ℝ} {v q : ℕ} (hR : 0 ≤ R) (hy : 0 < y)
    (hv : 1 ≤ v) (hq : 1 ≤ q) (hp : (q:ℝ) ≤ y * q.totient) :
    (v.totient : ℝ) / q.totient * (R / v / y^12000) ≤ y * (R / q / y^12000) := by
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hvpos : (0 : ℝ) < v := by exact_mod_cast hv
  have hqp : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.mpr hq
  have ht : (v.totient:ℝ) / q.totient ≤ y * v / q := by
    rw [div_le_div_iff₀ hqp hqpos]
    have hm : (v.totient:ℝ) ≤ v := by exact_mod_cast Nat.totient_le v
    exact (mul_le_mul hm hp hqpos.le hvpos.le).trans_eq (by ring)
  refine (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ R / v / y ^ 12000)).trans_eq ?_
  field_simp

private theorem terminal {ι : Type} {x F q : ℕ} {a : ℤ} (hr : TriRange x F q a)
    (hL : 2 ≤ L x) (htau : (q.divisors.card : ℝ) ≤ L x)
    (hphi : (q:ℝ) ≤ L x * q.totient) (S : Finset ι) (arg : ι → ℕ) (w : ι → ℝ)
    (ht : ∀ i ∈ S, (arg i).Coprime q)
    (he : ∀ v ∈ q.divisors,
      |∑ i ∈ S, w i * err a v (arg i)| ≤ (x:ℝ) / F / v / L x^12000) :
    |∑ i ∈ S, w i * ker (Z x) a q (arg i)| ≤ (x:ℝ) / F / q / L x ^ 10000 := by
  have h1 : 1 ≤ L x := by linarith
  have hpos : 0 < L x := by linarith
  have hz : 1 ≤ Z x := Nat.le_floor (by rw [Nat.cast_one]; exact one_le_pow₀ h1)
  have hq : 1 ≤ q := hr.hv
  have hqmem : q ∈ q.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  rw [ker_total hq hz a S arg w ht]
  refine (abs_sub _ _).trans (le_trans (add_le_add (he q hqmem) ?_)
    (loss (R := (x:ℝ) / F / q) (by positivity) hL))
  have hB : 0 ≤ L x * ((x:ℝ) / F / q / L x ^ 12000) := by positivity
  refine le_trans (proj_bound hB ?_)
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) htau 2) hB)
  intro v hv _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (v.totient:ℝ) / q.totient)]
  refine (mul_le_mul_of_nonneg_left (he v hv) (by positivity)).trans ?_
  exact scale_est (by positivity) hpos (Nat.pos_of_mem_divisors hv) hq hphi

private theorem of_divisor {x F q v : ℕ} {a : ℤ} (hr : TriRange x F q a)
    (hv : v ∈ q.divisors) : TriRange x F v a := by
  have hd := Nat.dvd_of_mem_divisors hv
  exact ⟨hr.hx, hr.hf, hr.small, Nat.pos_of_mem_divisors hv,
    (Nat.cast_le.mpr (Nat.le_of_dvd hr.hv hd)).trans hr.cap, hr.unit.of_dvd_left hd⟩

private def triple (D l₁ u₁ l₂ u₂ l₃ u₃ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  piece D l₁ u₁ ×ˢ (piece D l₂ u₂ ×ˢ piece D l₃ u₃)

private def prodArg (F : ℕ) (z : ℕ × ℕ × ℕ) : ℕ := F * z.1 * z.2.1 * z.2.2

private def tripleWeight (b₁ b₂ b₃ : Bool) (z : ℕ × ℕ × ℕ) : ℝ :=
  wt (some b₁) z.1 * wt (some b₂) z.2.1 * wt (some b₃) z.2.2

private theorem triple_mem {D F q l₁ u₁ l₂ u₂ l₃ u₃ : ℕ} (hF : F.Coprime q)
    (z : ℕ × ℕ × ℕ) :
    z ∈ triple (D*q) l₁ u₁ l₂ u₂ l₃ u₃ ↔
      z ∈ triple D l₁ u₁ l₂ u₂ l₃ u₃ ∧ (prodArg F z).Coprime q := by
  simp only [triple, piece, mem_product, mem_filter, prodArg, Nat.coprime_mul_iff_right,
    Nat.coprime_mul_iff_left]
  tauto

theorem tri_ker : TriPiece → TriKer := by
  intro hp
  unfold TriPiece at hp
  unfold TriKer
  filter_upwards [hp, tendsto_L.eventually (eventually_ge_atTop (2:ℝ)), tau_small, phi_small]
    with x hpiece hL htau hphi
  intro F q a hr D hD hDq l₁ u₁ l₂ u₂ l₃ u₃ hu b₁ b₂ b₃
  have hqx : q ≤ x^10 := (Nat.le_mul_of_pos_left q hD).trans hDq
  let S := triple D l₁ u₁ l₂ u₂ l₃ u₃
  let R := triple (D*q) l₁ u₁ l₂ u₂ l₃ u₃
  let w := tripleWeight b₁ b₂ b₃
  let G := fun z => w z * ker (Z x) a q (prodArg F z)
  suffices |∑ z ∈ S, G z| ≤ (x:ℝ) / F / q / L x^10000 by
    simpa only [S, triple, sum_product, G, w, prodArg, tripleWeight] using this
  have hL' : 2 ≤ L x := hL
  have hLpos : 0 < L x := by linarith
  have hzero : ∀ z, ¬ (prodArg F z).Coprime q → G z = 0 := by
    intro z hz
    exact (congrArg (w z * ·) (ker_vanish hr.hv hr.unit hz (Z x))).trans (mul_zero (w z))
  by_cases hF : F.Coprime q
  · have hR : ∀ z, z ∈ R ↔ z ∈ S ∧ (prodArg F z).Coprime q := triple_mem hF
    have hs : ∑ z ∈ R, G z = ∑ z ∈ S, G z := by
      refine sum_subset (fun z hz => ((hR z).mp hz).1) ?_
      exact fun z hz hzr => hzero z (fun hu' => hzr ((hR z).mpr ⟨hz, hu'⟩))
    rw [← hs]
    refine terminal hr hL' (htau q hqx) (hphi q hqx) R (prodArg F) w
      (fun z hz => ((hR z).mp hz).2) ?_
    intro v hv
    have hv' := hpiece (of_divisor hr hv) (D*q) (Nat.mul_pos hD hr.hv) hDq
      l₁ u₁ l₂ u₂ l₃ u₃ hu b₁ b₂ b₃
    simpa only [R, triple, sum_product, w, prodArg, tripleWeight] using hv'
  · have hz : ∀ z ∈ S, G z = 0 := by
      intro z _
      apply hzero
      simp only [prodArg, Nat.coprime_mul_iff_left, hF, false_and, not_false_eq_true]
    rw [sum_eq_zero hz, abs_zero]
    positivity

end TDAP.Mesh
end
