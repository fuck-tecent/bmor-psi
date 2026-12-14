import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.GridDefs
import Conjectures.Cuts.Refutef97a3e6379b46c08cb426bb7.LossMoments

/-!
A finite product estimate for the four excluded forms.  Primes dividing W
are absorbed into its relative totient, those dividing D into the loss.
The main prime product is bounded by comparison with the harmonic sum.
-/

noncomputable section
namespace PreGcd
open Finset

private def baseFactor (p : ℕ) : ℝ := 1 - (p:ℝ)⁻¹

private lemma base_pos {p : ℕ} (hp : p.Prime) : 0 < baseFactor p :=
  sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

private lemma base_le_one (p : ℕ) : baseFactor p ≤ 1 :=
  sub_le_self _ (by positivity)

private lemma above_prime {p z : ℕ} (hp : p ∈ primesTo z) : p.Prime ∧ 100 < p :=
  ⟨(mem_filter.mp hp).2, (mem_Icc.mp (mem_filter.mp hp).1).1⟩

theorem log_le_primesBelow (z : ℕ) (hz : 2 ≤ z) :
    Real.log z ≤ ∏ p ∈ Nat.primesBelow (z+1), (1 - (p:ℝ)⁻¹)⁻¹ := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => (n:ℝ)⁻¹
      map_one' := by simp
      map_mul' := by intros; simp [mul_comm] }
  have hp : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p h
    change ‖(p:ℝ)⁻¹‖ < 1
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast h.one_lt)
  have he := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) hp (z+1)).2
  let emb : (Icc 1 z) ↪ (z+1).smoothNumbers :=
    ⟨fun n => ⟨n.val, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp n.property).1
      (Nat.lt_succ_of_le (mem_Icc.mp n.property).2)⟩,
      fun i j h => Subtype.ext (congrArg (fun m : (z+1).smoothNumbers => m.val) h)⟩
  refine (Real.log_le_log (by positivity : 0 < (z:ℝ))
    (by exact_mod_cast Nat.le_succ z : (z:ℝ) ≤ ↑(z+1))).trans ?_
  refine (log_add_one_le_harmonic z).trans ?_
  rw [harmonic_eq_sum_Icc]
  push_cast
  have hsum := he.summable.sum_le_tsum ((Icc 1 z).attach.map emb)
    (fun n _ => show 0 ≤ (n.val:ℝ)⁻¹ by positivity)
  rw [sum_map] at hsum
  rw [← sum_attach]
  exact hsum.trans_eq he.tsum_eq

private def omitted : ℝ := ∏ p ∈ Nat.primesBelow 101, (baseFactor p)⁻¹

private lemma omitted_pos : 0 < omitted :=
  prod_pos fun _ hp => inv_pos.mpr (base_pos (Nat.prime_of_mem_primesBelow hp))

private lemma main_factors (z : ℕ) (hz : 2 ≤ z) :
    (∏ p ∈ primesTo z, baseFactor p) * Real.log z ≤ omitted := by
  have hs : Nat.primesBelow (z+1) ⊆ Nat.primesBelow 101 ∪ primesTo z := by
    intro p hp
    obtain ⟨hlt, hprime⟩ := Nat.mem_primesBelow.mp hp
    by_cases h : p < 101
    · exact mem_union.mpr (Or.inl (Nat.mem_primesBelow.mpr ⟨h,hprime⟩))
    exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_Icc.mpr (by omega),hprime⟩))
  have hd : Disjoint (Nat.primesBelow 101) (primesTo z) := by
    refine disjoint_left.mpr fun p h1 h2 => ?_
    have h := (Nat.mem_primesBelow.mp h1).1
    have h' := (above_prime h2).2
    omega
  have hprod : (∏ p ∈ Nat.primesBelow (z+1), (baseFactor p)⁻¹) ≤
      ∏ p ∈ Nat.primesBelow 101 ∪ primesTo z, (baseFactor p)⁻¹ := by
    refine prod_le_prod_of_subset_of_one_le₀ hs
      (fun _ hp => (inv_pos.mpr (base_pos (Nat.prime_of_mem_primesBelow hp))).le) ?_
    intro p hp _
    have hprime : p.Prime := (mem_union.mp hp).elim Nat.prime_of_mem_primesBelow
      (fun h => (above_prime h).1)
    exact (one_le_inv₀ (base_pos hprime)).mpr (base_le_one p)
  rw [prod_union hd, prod_inv_distrib (s := primesTo z), ← div_eq_mul_inv] at hprod
  rw [mul_comm]
  exact (le_div_iff₀ (prod_pos fun _ h => base_pos (above_prime h).1)).mp
    ((log_le_primesBelow z hz).trans hprod)

private lemma density_factors {W : ℕ} (hW : Suitable W) :
    density W = ∏ p ∈ W.primeFactors, baseFactor p := by
  have he := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors W)
  have hp : (W:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hW.1
  push_cast at he
  rw [density, he, mul_div_cancel_left₀ _ hp]
  rfl

private lemma density_part (z : ℕ) {W : ℕ} (hW : Suitable W) :
    density W ≤ ∏ p ∈ primesTo z, if p ∣ W then baseFactor p else 1 := by
  rw [density_factors hW, ← prod_filter]
  refine prod_le_prod_of_subset_of_le_one₀ ?_
    (fun _ h => (base_pos (Nat.prime_of_mem_primeFactors h)).le) (fun p _ _ => base_le_one p)
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(above_prime hm).1,hd,Nat.ne_of_gt hW.1⟩

private lemma loss_part (z : ℕ) {D : ℕ} (hD : 1 ≤ D) :
    (∏ p ∈ primesTo z, if p ∣ D then 1 + 16 / (p:ℝ) else 1) ≤ loss D := by
  rw [loss, ← prod_filter]
  refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun _ _ => by positivity)
    (fun _ _ _ => le_add_of_nonneg_right (by positivity))
  intro p hp
  obtain ⟨hm,hd⟩ := mem_filter.mp hp
  exact Nat.mem_primeFactors.mpr ⟨(above_prime hm).1,hd,Nat.ne_of_gt hD⟩

private lemma local_bound {p z W D : ℕ} {g : ℕ → ℝ}
    (hg : massCond W D g) (h : p ∈ primesTo z) :
    (1 - g p) * (if p ∣ W then baseFactor p else 1) ≤
      (baseFactor p ^ 4 * (1 + 50 / (p:ℝ)^2)) * (if p ∣ D then 1 + 16 / (p:ℝ) else 1) := by
  obtain ⟨hp,hp'⟩ := above_prime h
  obtain ⟨hg0,_,hg'⟩ := hg p hp hp'
  let t := (p:ℝ)⁻¹
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t ≤ 1/100 := by
    rw [show t = 1 / (p:ℝ) by rw [one_div]]
    exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hp'.le)
  have hb : 1 - 4*t ≤ (1-t)^4 := by
    simpa [sub_eq_add_neg] using (one_add_mul_le_pow (by linarith : -2 ≤ -t) 4)
  have hsmall : 1 - 4*t + 16*t^2 ≤ (1-t)^4 * (1 + 50*t^2) := by
    nlinarith only [hb,mul_le_mul_of_nonneg_right
      (by linarith : 1/2 ≤ (1-t)^4) (sq_nonneg t)]
  have hb' : 1 - 4*t ≤ (1-t)^4 * (1 + 50*t^2) :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 16*t^2)).trans hsmall
  simp only [baseFactor,div_eq_mul_inv, ← inv_pow]
  by_cases hd : p ∣ D
  · rw [ite_eq_left hd]
    have he : (1 - g p) * (if p ∣ W then 1-t else 1) ≤ 1 := by
      split
      · exact (mul_le_mul_of_nonneg_right (sub_le_self _ hg0)
          (by linarith : 0 ≤ 1-t)).trans (by linarith)
      · simpa using hg0
    refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_right hb' (by positivity : 0 ≤ 1+16*t)))
    nlinarith only [ht,mul_le_mul_of_nonneg_right ht' ht]
  rw [ite_eq_right hd, mul_one]
  specialize hg' hd
  simp only [div_eq_mul_inv, ← inv_pow, one_mul] at hg'
  refine le_trans ?_ hsmall
  by_cases hw : p ∣ W
  · rw [ite_eq_left hw] at hg' ⊢
    change (1 - g p) * (1 - t) ≤ _
    change 4*t - 12*t^2 - t ≤ g p at hg'
    nlinarith only [mul_le_mul_of_nonneg_right hg' (by linarith : 0 ≤ 1-t),
      show 0 ≤ t^3 by positivity]
  · rw [ite_eq_right hw] at hg' ⊢
    change 4*t - 12*t^2 - 0 ≤ g p at hg'
    nlinarith

private def errMass : ℝ := Real.exp (∑' n : ℕ, 50 / (n:ℝ)^2)

private lemma err_le (z : ℕ) : (∏ p ∈ primesTo z, (1 + 50 / (p:ℝ)^2)) ≤ errMass := by
  have hs : Summable fun n : ℕ => 50 / (n:ℝ)^2 := by
    simp only [div_eq_mul_inv]
    exact (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left _
  exact (Real.prod_one_add_le_exp_sum _ (fun _ => by positivity)).trans
    (Real.exp_le_exp.mpr (hs.sum_le_tsum _ (fun n _ => by positivity)))

private lemma product_bound (z : ℕ) {W D : ℕ} {g : ℕ → ℝ}
    (hW : Suitable W) (hD : 1 ≤ D) (hg : massCond W D g) :
    (∏ p ∈ primesTo z, (1 - g p)) * density W ≤
      ((∏ p ∈ primesTo z, baseFactor p) ^ 4 * errMass) * loss D := by
  have hg' (p : ℕ) (h : p ∈ primesTo z) : 0 ≤ 1 - g p := by
    obtain ⟨hp,hp'⟩ := above_prime h
    refine sub_nonneg.mpr ((hg p hp hp').2.1.trans ?_)
    rw [div_le_iff₀ (by positivity : 0 < (p:ℝ)), one_mul]
    exact_mod_cast (by omega : 4 ≤ p)
  have hw' (p : ℕ) (h : p ∈ primesTo z) :
      (0:ℝ) ≤ if p ∣ W then baseFactor p else 1 := by
    split
    · exact (base_pos (above_prime h).1).le
    · exact zero_le_one
  refine (mul_le_mul_of_nonneg_left (density_part z hW) (prod_nonneg hg')).trans ?_
  rw [← prod_mul_distrib]
  refine (prod_le_prod₀ (fun p h => mul_nonneg (hg' p h) (hw' p h)) (fun p h => local_bound hg h)).trans ?_
  rw [prod_mul_distrib, prod_mul_distrib, prod_pow]
  have hE : 0 < errMass := Real.exp_pos _
  refine mul_le_mul (mul_le_mul_of_nonneg_left (err_le z) (by positivity)) (loss_part z hD) ?_
    (by positivity)
  exact prod_nonneg fun p _ => by split <;> positivity

theorem full_product : ∃ C : ℝ, 0 < C ∧ ∀ z : ℕ, 2 ≤ z →
    ∀ (W D : ℕ) (g : ℕ → ℝ), Suitable W → 1 ≤ D → massCond W D g →
    (∏ p ∈ primesTo z, (1 - g p)) ≤ C * loss D / density W / (Real.log z)^4 := by
  have hA := omitted_pos
  have hE : 0 < errMass := Real.exp_pos _
  refine ⟨omitted ^ 4 * errMass, by positivity, fun z hz W D g hW hD hg => ?_⟩
  have hlog : 0 < Real.log z := Real.log_pos (by exact_mod_cast (by omega : 1 < z))
  have hw : 0 < density W := by
    rw [density_factors hW]
    exact prod_pos fun _ h => base_pos (Nat.prime_of_mem_primeFactors h)
  have hm : 0 < ∏ p ∈ primesTo z, baseFactor p := prod_pos fun _ h => base_pos (above_prime h).1
  have he := pow_le_pow_left₀ (mul_pos hm hlog).le (main_factors z hz) 4
  rw [le_div_iff₀ (by positivity), le_div_iff₀ hw, mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (product_bound z hW hD hg) (pow_nonneg hlog.le 4)).trans ?_
  rw [mul_pow] at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he hE.le) (loss_nonneg D))
  ring

end PreGcd
