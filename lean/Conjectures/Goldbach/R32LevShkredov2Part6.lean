import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.Energy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib
import Conjectures.Erdos.P345
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/- Based on Lev and Shkredov, Small doubling in prime-order groups, arXiv:1912.03483, Theorem 4.
   The integer rectification argument uses Kneser and counting in residue classes. -/

open scoped Pointwise

private def lsDiffFiber {G : Type*} [AddGroup G] [DecidableEq G]
    (A : Finset G) (x : G) : Finset G :=
  A.filter fun a => a - x ∈ A

private theorem lsDiffFiber_zero {G : Type*} [AddGroup G] [DecidableEq G]
    (A : Finset G) : lsDiffFiber A 0 = A := by
  ext a
  simp [lsDiffFiber]

private theorem lsKatzKoester {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A : Finset G) (x : G) : A + lsDiffFiber A x ⊆ lsDiffFiber (A+A) x := by
  intro z hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hz
  obtain ⟨hb, hb'⟩ := Finset.mem_filter.mp hb
  apply Finset.mem_filter.mpr
  exact ⟨Finset.add_mem_add ha hb, (add_sub_assoc a b x) ▸ Finset.add_mem_add ha hb'⟩

private theorem lsDiffFiber_sum {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A : Finset G) : ∑ x : G, (lsDiffFiber A x).card = A.card^2 := by
  have fiber (x : G) : (lsDiffFiber A x).card =
      ((A ×ˢ A).filter fun z => z.1 - z.2 = x).card := by
    apply Finset.card_nbij' (fun a : G => (a, a-x)) Prod.fst
    · intro a ha
      obtain ⟨ha, ha'⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, ha'⟩, sub_sub_cancel a x⟩
    · rintro ⟨a,b⟩ hz
      obtain ⟨hz, hx⟩ := Finset.mem_filter.mp hz
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp hz
      exact Finset.mem_filter.mpr ⟨ha, (show a-x = b by rw [← hx]; abel) ▸ hb⟩
    · exact fun _ _ => rfl
    · rintro ⟨a,b⟩ hz
      obtain ⟨_, hx⟩ := Finset.mem_filter.mp hz
      change (a, a-x) = (a,b)
      rw [← hx]
      congr 1
      abel
  simp_rw [fiber]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp [pow_two]

private theorem lsDiffFiber_mul_sum {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A B : Finset G) :
    ∑ x : G, (lsDiffFiber A x).card * (lsDiffFiber B x).card = Finset.addEnergy A B := by
  let U := ((A ×ˢ A) ×ˢ (B ×ˢ B)).filter fun z => z.1.1 + z.2.1 = z.1.2 + z.2.2
  have reconstruct {a b c d x : G} (he : a+c = b+d) (hx : a-b = x) :
      a-x = b ∧ d-x = c := by
    have he' : a-b = d-c := sub_eq_sub_iff_add_eq_add.mpr (by simpa only [add_comm d b] using he)
    constructor
    · rw [← hx]
      abel
    · rw [← hx, he']
      abel
  have fiber (x : G) : (lsDiffFiber A x).card * (lsDiffFiber B x).card =
      (U.filter fun z => z.1.1 - z.1.2 = x).card := by
    rw [← Finset.card_product]
    apply Finset.card_nbij' (fun z : G × G => ((z.1, z.1-x), (z.2-x, z.2)))
      (fun z => (z.1.1, z.2.2))
    · rintro ⟨a,d⟩ hz
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, lsDiffFiber, U] at hz ⊢
      exact ⟨⟨⟨⟨hz.1.1, hz.1.2⟩, hz.2.2, hz.2.1⟩, by abel⟩, by abel⟩
    · rintro ⟨⟨a,b⟩,c,d⟩ hz
      simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_filter, lsDiffFiber, U] at hz ⊢
      obtain ⟨⟨⟨⟨ha,hb⟩,hc,hd⟩, he⟩, hx⟩ := hz
      obtain ⟨hab,hdc⟩ := reconstruct he hx
      exact ⟨⟨ha, hab ▸ hb⟩, hd, hdc ▸ hc⟩
    · exact fun _ _ => rfl
    · rintro ⟨⟨a,b⟩,c,d⟩ hz
      simp only [Finset.mem_coe, Finset.mem_filter, U] at hz
      obtain ⟨hab,hdc⟩ := reconstruct hz.1.2 hz.2
      change ((a, a-x), (d-x,d)) = ((a,b), (c,d))
      rw [hab, hdc]
  simp_rw [fiber]
  rw [Finset.sum_card_fiberwise_eq_card_filter]
  simp only [Finset.mem_univ, Finset.filter_true]
  rfl

private theorem lsDiffFiber_sq_sum {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A : Finset G) : ∑ x : G, (lsDiffFiber A x).card^2 = Finset.addEnergy A A := by
  simpa only [pow_two] using lsDiffFiber_mul_sum A A

private theorem lsEnergyCount {p : ℕ} [NeZero p] (hp : p.Prime) (A : Finset (ZMod p))
    (hA : A.Nonempty) (hsmall : 2*A.card ≤ p) :
    A.card^3 + Finset.addEnergy A A + A.card*(A+A).card + A.card ≤
      (∑ x : ZMod p, (lsDiffFiber A x).card * (lsDiffFiber (A+A) x).card) + 3*A.card^2 := by
  have bound (x : ZMod p) :
      A.card * (lsDiffFiber A x).card + (lsDiffFiber A x).card^2 ≤
        (lsDiffFiber A x).card * (lsDiffFiber (A+A) x).card + (lsDiffFiber A x).card := by
    by_cases h : (lsDiffFiber A x).Nonempty
    · have hle : (lsDiffFiber A x).card ≤ A.card := Finset.card_filter_le _ _
      have hcd := ZMod.cauchy_davenport hp hA h
      rw [min_eq_right (show A.card + (lsDiffFiber A x).card - 1 ≤ p by omega)] at hcd
      have hs := hcd.trans (Finset.card_le_card (lsKatzKoester A x))
      have hs' : A.card + (lsDiffFiber A x).card ≤ (lsDiffFiber (A+A) x).card + 1 := by omega
      have hw := Nat.mul_le_mul_left (lsDiffFiber A x).card hs'
      simpa only [Nat.mul_add, Nat.mul_one, pow_two, mul_comm (lsDiffFiber A x).card A.card] using hw
    · simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have corrected (x : ZMod p) :
      A.card * (lsDiffFiber A x).card + (lsDiffFiber A x).card^2 +
          (if x = 0 then A.card * (A+A).card + A.card else 0) ≤
        (lsDiffFiber A x).card * (lsDiffFiber (A+A) x).card + (lsDiffFiber A x).card +
          (if x = 0 then 2*A.card^2 else 0) := by
    by_cases hx : x = 0
    · subst x
      simp only [lsDiffFiber_zero, ite_true]
      nlinarith only
    · simpa only [ite_eq_right hx, add_zero] using bound x
  have total := Finset.sum_le_sum (s := Finset.univ) (fun x _ => corrected x)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, lsDiffFiber_sum, lsDiffFiber_sq_sum] at total
  nlinarith only [total]

section

variable {p : ℕ} [NeZero p]

private noncomputable def lsFourierCoeff (A : Finset (ZMod p)) (r : ZMod p) : ℂ :=
  ∑ a ∈ A, ZMod.stdAddChar (-(a * r))

private def lsFourierCount (A : Finset (ZMod p)) (x : ZMod p) : ℕ :=
  (A.filter (fun a => a - x ∈ A)).card

private theorem lsFourierCoeff_zero (A : Finset (ZMod p)) :
    lsFourierCoeff A 0 = (A.card : ℂ) := by
  simp [lsFourierCoeff]

private theorem lsFourierCoeff_eq_dft (A : Finset (ZMod p)) (r : ZMod p) :
    lsFourierCoeff A r = ZMod.dft (fun x => if x ∈ A then (1 : ℂ) else 0) r := by
  rw [ZMod.dft_apply, lsFourierCoeff]
  simp only [smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter]

private theorem lsFourierCoeff_neg (A : Finset (ZMod p)) (r : ZMod p) :
    lsFourierCoeff A (-r) = (starRingEnd ℂ) (lsFourierCoeff A r) := by
  unfold lsFourierCoeff
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [← AddChar.map_neg_eq_conj, mul_neg]

private theorem lsFourierCountSum (A : Finset (ZMod p)) (w : ZMod p → ℂ) :
    ∑ x : ZMod p, (lsFourierCount A x : ℂ) * w x = ∑ a ∈ A, ∑ b ∈ A, w (a - b) := by
  classical
  calc
    _ = ∑ x : ZMod p, ∑ a ∈ A, if a - x ∈ A then w x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_filter]
      simp [lsFourierCount, nsmul_eq_mul]
    _ = ∑ a ∈ A, ∑ x : ZMod p, if a - x ∈ A then w x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      calc
        _ = ∑ b : ZMod p, if b ∈ A then w (a - b) else 0 :=
          Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun x => by simp)
        _ = _ := by rw [Finset.sum_ite_mem, Finset.univ_inter]

private theorem lsFourierCountDft (A : Finset (ZMod p)) (r : ZMod p) :
    ZMod.dft (fun x => (lsFourierCount A x : ℂ)) r = ((‖lsFourierCoeff A r‖ ^ 2 : ℝ) : ℂ) := by
  classical
  rw [ZMod.dft_apply]
  simp only [smul_eq_mul, mul_comm (ZMod.stdAddChar _) _, lsFourierCountSum]
  rw [Complex.ofReal_pow, ← Complex.mul_conj', lsFourierCoeff, map_sum, Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  ring

private theorem lsFourierDftPair (f g : ZMod p → ℂ) :
    ∑ r : ZMod p, ZMod.dft f (-r) * ZMod.dft g r = (p : ℂ) * ∑ x : ZMod p, f x * g x := by
  classical
  calc
    _ = ∑ x : ZMod p, f x * ZMod.dft (ZMod.dft g) (-x) := by
      simp only [ZMod.dft_apply f, ZMod.dft_apply (ZMod.dft g), smul_eq_mul,
        mul_neg, neg_neg, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro r _
      rw [mul_comm x r]
      ring
    _ = _ := by
      simp only [ZMod.dft_dft, neg_neg, smul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring

private theorem lsFourierMixedEnergy (A S : Finset (ZMod p)) :
    ∑ r : ZMod p, ‖lsFourierCoeff A r‖ ^ 2 * ‖lsFourierCoeff S r‖ ^ 2 =
      (p : ℝ) * ∑ x : ZMod p, (lsFourierCount A x : ℝ) * (lsFourierCount S x : ℝ) := by
  have h := lsFourierDftPair (fun x => (lsFourierCount A x : ℂ))
    (fun x => (lsFourierCount S x : ℂ))
  simp_rw [lsFourierCountDft] at h
  simp only [lsFourierCoeff_neg, Complex.norm_conj] at h
  exact_mod_cast h

private theorem lsFourierMass (S : Finset (ZMod p)) :
    ∑ r : ZMod p, ‖lsFourierCoeff S r‖ ^ 2 = (p : ℝ) * S.card := by
  have h := congrFun (ZMod.dft_dft (fun x => (lsFourierCount S x : ℂ))) 0
  rw [ZMod.dft_apply_zero] at h
  simp_rw [lsFourierCountDft] at h
  simp only [neg_zero, lsFourierCount, sub_zero, Finset.filter_mem_eq_inter, Finset.inter_self,
    smul_eq_mul] at h
  exact_mod_cast h

private theorem lsFourierMixedBound (A S : Finset (ZMod p)) {η : ℝ}
    (hη : ∀ r : ZMod p, r ≠ 0 → ‖lsFourierCoeff A r‖ ≤ η * (A.card : ℝ)) :
    (∑ x : ZMod p, ((A.filter (fun a => a - x ∈ A)).card : ℝ) *
      ((S.filter (fun s => s - x ∈ S)).card : ℝ)) ≤
      (A.card : ℝ) ^ 2 * (S.card : ℝ) ^ 2 / p +
        η ^ 2 * (A.card : ℝ) ^ 2 * ((p : ℝ) - S.card) * S.card / p := by
  classical
  let U := (Finset.univ : Finset (ZMod p)).erase 0
  have norm_zero (T : Finset (ZMod p)) : ‖lsFourierCoeff T 0‖ = (T.card : ℝ) := by
    simp [lsFourierCoeff_zero]
  have hS : ∑ r ∈ U, ‖lsFourierCoeff S r‖ ^ 2 = ((p : ℝ) - S.card) * S.card := by
    have h := (Finset.sum_erase_add Finset.univ (fun r => ‖lsFourierCoeff S r‖ ^ 2)
      (Finset.mem_univ (0 : ZMod p))).trans (lsFourierMass S)
    rw [norm_zero] at h
    dsimp only [U]
    linarith
  have htail : (∑ r ∈ U, ‖lsFourierCoeff A r‖ ^ 2 * ‖lsFourierCoeff S r‖ ^ 2) ≤
      (η * (A.card : ℝ)) ^ 2 * (((p : ℝ) - S.card) * S.card) := by
    rw [← hS, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r hr
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (hη r (Finset.ne_of_mem_erase hr)) 2)
      (sq_nonneg _)
  have h := (Finset.sum_erase_add Finset.univ
    (fun r => ‖lsFourierCoeff A r‖ ^ 2 * ‖lsFourierCoeff S r‖ ^ 2)
    (Finset.mem_univ (0 : ZMod p))).trans (lsFourierMixedEnergy A S)
  simp only [norm_zero] at h
  change _ + _ = (p : ℝ) * ∑ x : ZMod p, ((A.filter (fun a => a - x ∈ A)).card : ℝ) *
    ((S.filter (fun s => s - x ∈ S)).card : ℝ) at h
  rw [← add_div]
  apply (le_div_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne p)) : 0 < (p : ℝ))).mpr
  dsimp only [U] at htail
  linarith

end

theorem lsNormalizeEnergy (a s P E V η : ℝ)
    (ha : 0 < a) (hs : 0 < s) (hP : 0 < P)
    (henergy : a^4 ≤ s*E) (hcount : a^3 + E + a*s + a ≤ V + 3*a^2)
    (hfourier : V ≤ a^2*s^2/P + η^2*a^2*(P-s)*s/P) :
    1 + 1/(s/a) - (3-s/a)*(1/a) ≤
      (a/P)*(s/a)^2 + (s/a)*(1-(a/P)*(s/a))*η^2 := by
  have hE : a^4/s ≤ E := (div_le_iff₀ hs).mpr (by simpa only [mul_comm E s] using henergy)
  have hV : a^3 + a^4/s + a*s - 3*a^2 ≤ V := by linarith only [hE, hcount, ha]
  calc
    _ = (a^3 + a^4/s + a*s - 3*a^2)/a^3 := by
      field_simp [ha.ne', hs.ne']
      ring
    _ ≤ (a^2*s^2/P + η^2*a^2*(P-s)*s/P)/a^3 :=
      div_le_div_of_nonneg_right (hV.trans hfourier) (pow_nonneg ha.le _)
    _ = _ := by
      field_simp [ha.ne', hP.ne']

private theorem lsRationalGap :
    (9 / 2000 : ℝ) * (259 / 100)^2 * (1-(109/150)^2) +
      (109/150)^2 * (259/100) + (3-259/100) * (1/100) < 359/259 := by norm_num

set_option maxHeartbeats 750000 in
/-- The numerical step in Theorem 4 of Lev and Shkredov, with unrounded constants. -/
theorem lsBiasOfEnergy (K α η t : ℝ) (hK : 0 < K) (hK' : K ≤ 259 / 100)
    (hα' : α ≤ 9 / 2000) (hη : 0 ≤ η) (ht' : t ≤ 1 / 100)
    (he : 1 + 1 / K - (3 - K) * t ≤ α * K ^ 2 + K * (1 - α * K) * η ^ 2) :
    109 / 150 ≤ η := by
  by_contra! hh
  let L : ℝ := 259 / 100
  let e : ℝ := 109 / 150
  have hL : K ≤ L := hK'
  have hαK : α * K ≤ (9 / 2000) * L :=
    mul_le_mul hα' hL hK.le (by norm_num)
  have hp : 0 ≤ K * (1 - α * K) := by
    apply mul_nonneg hK.le
    dsimp [L] at hαK
    linarith only [hαK]
  have he2 : η ^ 2 ≤ e ^ 2 := pow_le_pow_left₀ hη hh.le 2
  have hpos : 0 ≤ e^2 - t := by dsimp [e]; linarith only [ht']
  have hcoeff : 0 ≤ 1 - e^2 := by norm_num [e]
  have hquad : α * K^2 * (1 - e^2) ≤ (9 / 2000) * L^2 * (1-e^2) := by
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hα' (pow_le_pow_left₀ hK.le hL 2) (sq_nonneg K) (by norm_num)) hcoeff
  have hlin := mul_le_mul_of_nonneg_left hL hpos
  have hlast : (3 - L) * t ≤ (3 - L) * (1 / 100) :=
    mul_le_mul_of_nonneg_left ht' (by norm_num [L])
  have h0 := mul_le_mul_of_nonneg_left he2 hp
  have hgap : (359 / 259 : ℝ) ≤ 1 + 1 / K := by
    have hinv : (100 / 259 : ℝ) ≤ 1 / K := (le_div_iff₀ hK).mpr (by linarith only [hK'])
    linarith only [hinv]
  have hbound : (359 / 259 : ℝ) ≤ (9 / 2000) * L^2 * (1-e^2) + e^2 * L +
      (3-L) * (1/100) := calc
    _ ≤ 1 + 1/K := hgap
    _ ≤ α * K^2 + K*(1-α*K)*η^2 + (3-K)*t := (sub_le_iff_le_add).mp he
    _ ≤ α * K^2 + K*(1-α*K)*e^2 + (3-K)*t := by
      exact add_le_add (add_le_add le_rfl h0) le_rfl
    _ = α * K^2 * (1-e^2) + (e^2-t)*K + 3*t := by ring
    _ ≤ (9/2000) * L^2 * (1-e^2) + (e^2-t)*L + 3*t := by
      exact add_le_add (add_le_add hquad hlin) le_rfl
    _ = (9/2000) * L^2 * (1-e^2) + e^2 * L + (3-L)*t := by ring
    _ ≤ _ := add_le_add le_rfl hlast
  exact (not_le_of_gt lsRationalGap) hbound

open scoped Pointwise

private theorem lsLargeFourier {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (hA : 100 < A.card) (hdensity : 10000 * A.card < 45 * p)
    (hdoubling : 100 * (A + A).card + 300 < 259 * A.card) :
    ∃ r : ZMod p, r ≠ 0 ∧ (109/150 : ℝ) * A.card ≤ ‖lsFourierCoeff A r‖ := by
  classical
  let S := A + A
  let R := (Finset.univ : Finset (ZMod p)).erase 0
  have hR : R.Nonempty := ⟨1, Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ _⟩⟩
  obtain ⟨r, hr, hm⟩ := R.exists_max_image (fun r => ‖lsFourierCoeff A r‖) hR
  have haN : 0 < A.card := by omega
  have hAne := Finset.card_pos.mp haN
  obtain ⟨b,hb⟩ := hAne
  have hsN : 0 < S.card := Finset.card_pos.mpr ⟨b+b, Finset.add_mem_add hb hb⟩
  have ha : 0 < (A.card : ℝ) := by exact_mod_cast haN
  have hs : 0 < (S.card : ℝ) := by exact_mod_cast hsN
  have hP : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let η := ‖lsFourierCoeff A r‖ / (A.card : ℝ)
  have hmul : η * (A.card : ℝ) = ‖lsFourierCoeff A r‖ := div_mul_cancel₀ _ ha.ne'
  have hupper (i : ZMod p) (hi : i ≠ 0) : ‖lsFourierCoeff A i‖ ≤ η * (A.card : ℝ) := by
    rw [hmul]
    exact hm i (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ _⟩)
  let V := ∑ x : ZMod p, (lsDiffFiber A x).card * (lsDiffFiber S x).card
  have heNat : A.card ^ 4 ≤ S.card * Finset.addEnergy A A := by
    simpa only [← pow_add] using Finset.le_card_add_mul_addEnergy A A
  have heReal : (A.card : ℝ)^4 ≤ (S.card : ℝ) * (Finset.addEnergy A A : ℝ) := by
    exact_mod_cast heNat
  have hcount := lsEnergyCount (Fact.out : p.Prime) A ⟨b,hb⟩ (by omega)
  have hcReal : (A.card : ℝ)^3 + (Finset.addEnergy A A : ℝ) +
      (A.card : ℝ) * (S.card : ℝ) + (A.card : ℝ) ≤ (V : ℝ) + 3 * (A.card : ℝ)^2 := by
    exact_mod_cast hcount
  have hfReal : (V : ℝ) ≤ (A.card : ℝ)^2 * (S.card : ℝ)^2 / p +
      η^2 * (A.card : ℝ)^2 * ((p : ℝ) - S.card) * S.card / p := by
    simpa only [V, Nat.cast_sum, Nat.cast_mul, lsDiffFiber] using lsFourierMixedBound A S hupper
  have hnorm := lsNormalizeEnergy A.card S.card p (Finset.addEnergy A A) V η ha hs hP
    heReal hcReal hfReal
  have hdR : (10000 : ℝ)*A.card < 45*p := by exact_mod_cast hdensity
  have hKR : (100 : ℝ)*S.card + 300 < 259*A.card := by exact_mod_cast hdoubling
  have haR : (100 : ℝ) < A.card := by exact_mod_cast hA
  have hlarge := lsBiasOfEnergy ((S.card : ℝ)/A.card) ((A.card : ℝ)/p) η (1/A.card)
    (div_pos hs ha) ((div_le_iff₀ ha).mpr (by linarith only [hKR]))
    ((div_le_iff₀ hP).mpr (by linarith only [hdR])) (div_nonneg (norm_nonneg _) ha.le)
    ((div_le_iff₀ ha).mpr (by linarith only [haR])) hnorm
  exact ⟨r, (Finset.mem_erase.mp hr).1, (mul_le_mul_of_nonneg_right hlarge ha.le).trans_eq hmul⟩

/-!
Integer reduction for the Lev–Shkredov progression bound.

Normalize the index set to `0,D ∈ A ⊆ [0,D]` with gcd one. Write `k = |A|`,
`R = A mod D`, `C = R+R`, and `H` for the stabilizer of `C`. Put `E = R+H`.
Removing `D+A` from the integer sumset preserves all residues modulo `D` and removes
exactly `k` elements. Hence `|2A| ≥ k+|C|`. If `C` is the full group, this gives the
desired diameter bound `D+k ≤ |2A|`.

For a proper `C`, gcd one implies `E` cannot be closed under addition, since it contains
`R` and lies in `C`. Thus two occupied cosets `U,V` have sum coset `W` disjoint from `E`.
Let `h=|H|` and `t=|E|-|R|`. Each of `U,V` contains at least `h-t` elements of `R`.
The corresponding two integer slices have a sumset `X` of size at least `2(h-t)-1`.
It is disjoint from `D+A` and occupies at most `h` residues. Counting these extra
representatives gives `|2A| ≥ k+|C|+|X|-h`. Kneser's inequality gives
`|C| ≥ 2|E|-h`, so `|2A| ≥ k+2|R|-1 = 3k-3`, contradicting the small-doubling
hypothesis. This counting argument also covers `U=V`.

Reference for the integer theorem: Freitas Ramos, Barros Hulak, and Guerra Barretto de
Queiroz, *Freiman's 3k - 4 Theorem*, https://isa-afp.org/entries/Freiman_3k_4.html .
-/

open scoped Pointwise

private def levResidues (D : ℕ) (A : Finset ℕ) : Finset (ZMod D) :=
  A.image (fun x : ℕ => (x : ZMod D))

private theorem levResidues_sum (D : ℕ) (A : Finset ℕ) :
    levResidues D (A + A) = levResidues D A + levResidues D A := by
  ext z
  constructor
  · intro hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    exact Finset.mem_add.mpr ⟨a, Finset.mem_image.mpr ⟨a, ha, rfl⟩, b,
      Finset.mem_image.mpr ⟨b, hb, rfl⟩, (Nat.cast_add _ _).symm⟩
  · intro hz
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨a + b, Finset.mem_add.mpr ⟨a, ha, b, hb, rfl⟩, Nat.cast_add _ _⟩

private theorem levResidues_card (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) : (levResidues D A).card = A.card - 1 := by
  have heq : levResidues D A = levResidues D (A.erase D) := by
    ext z
    constructor
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      by_cases hat : a = D
      · subst a
        exact Finset.mem_image.mpr ⟨0, Finset.mem_erase.mpr ⟨Nat.ne_of_lt hD, h₀⟩, by simp⟩
      · exact Finset.mem_image.mpr ⟨a, Finset.mem_erase.mpr ⟨hat, ha⟩, rfl⟩
    · intro hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_image.mpr ⟨a, (Finset.mem_erase.mp ha).2, rfl⟩
  rw [heq, levResidues, Finset.card_image_iff.mpr _, Finset.card_erase_of_mem ht]
  intro a ha b hb hab
  obtain ⟨ha', ha⟩ := Finset.mem_erase.mp ha
  obtain ⟨hb', hb⟩ := Finset.mem_erase.mp hb
  have h := (ZMod.natCast_eq_natCast_iff' a b D).mp hab
  simpa only [Nat.mod_eq_of_lt (lt_of_le_of_ne (hA a ha) ha'), Nat.mod_eq_of_lt (lt_of_le_of_ne (hA b hb) hb')] using h

private theorem levEraseLayer (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) :
    let S := A + A
    let T := A.image (fun a => D + a)
    T ⊆ S ∧ T.card = A.card ∧ levResidues D S ⊆ levResidues D (S \ T) := by
  intro S T
  have hT : T ⊆ S := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_add.mpr ⟨D, ht, a, ha, rfl⟩
  have hTc : T.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)
  have hkeep (a : ℕ) (ha : a ∈ A) (hlt : a < D) : a ∈ S \ T := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_add.mpr ⟨0, h₀, a, ha, zero_add a⟩, ?_⟩
    intro hx
    obtain ⟨t, _, h⟩ := Finset.mem_image.mp hx
    omega
  have hmod : levResidues D S ⊆ levResidues D (S \ T) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    by_cases hxT : x ∈ T
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hxT
      by_cases htop : a = D
      · subst a
        exact Finset.mem_image.mpr ⟨0, hkeep 0 h₀ hD, by simp⟩
      · exact Finset.mem_image.mpr ⟨a, hkeep a ha (lt_of_le_of_ne (hA a ha) htop), by simp⟩
    · exact Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxT⟩, rfl⟩
  exact ⟨hT, hTc, hmod⟩

private theorem levResidues_sum_lower (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) :
    (levResidues D A + levResidues D A).card + A.card ≤ (A + A).card := by
  let S := A + A
  let T := A.image (fun a => D + a)
  obtain ⟨hT, hTc, hmod⟩ := levEraseLayer D A hD h₀ ht hA
  rw [← levResidues_sum]
  calc
    _ ≤ (levResidues D (S \ T)).card + T.card := Nat.add_le_add (Finset.card_le_card hmod) hTc.ge
    _ ≤ (S \ T).card + T.card := Nat.add_le_add_right Finset.card_image_le _
    _ = _ := Finset.card_sdiff_add_card_eq_card hT

private theorem levDiameterDense (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) (hdense : D < 2 * (A.card - 1)) :
    D + A.card ≤ (A + A).card := by
  classical
  let _ : NeZero D := ⟨hD.ne'⟩
  let R := levResidues D A
  have hc : R.card = A.card - 1 := levResidues_card D A hD h₀ ht hA
  have hfull : R + R = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro z
    let V := R.image (fun x => z - x)
    have hV : V.card = R.card := Finset.card_image_of_injective _ (fun _ _ h => sub_right_injective h)
    have hi : ¬ Disjoint R V := by
      intro hi
      have h := Finset.card_le_univ (R ∪ V)
      rw [Finset.card_union_of_disjoint hi, hV, ZMod.card] at h
      omega
    obtain ⟨x, hx, hv⟩ := Finset.not_disjoint_iff.mp hi
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp hv
    exact Finset.mem_add.mpr ⟨x, hx, y, hy, by rw [← he, sub_add_cancel]⟩
  have h := levResidues_sum_lower D A hD h₀ ht hA
  change (R + R).card + A.card ≤ _ at h
  simpa only [hfull, Finset.card_univ, ZMod.card] using h

private theorem levDiameterPrime (D : ℕ) (A : Finset ℕ) (hD : D.Prime) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) (hk : 3 ≤ A.card)
    (hsmall : (A + A).card ≤ 3 * A.card - 4) : D + A.card ≤ (A + A).card := by
  let R := levResidues D A
  have hc : R.card = A.card - 1 := levResidues_card D A hD.pos h₀ ht hA
  have hne : R.Nonempty := Finset.card_pos.mp (by omega)
  have hcd := ZMod.cauchy_davenport hD hne hne
  have h := levResidues_sum_lower D A hD.pos h₀ ht hA
  change (R + R).card + A.card ≤ _ at h
  omega

private theorem levLiftCard {p : ℕ} [Fact p.Prime] (S : Finset ℕ) (a d : ZMod p)
    (hd : d ≠ 0) (hs : ∀ x ∈ S, x < p) :
    (S.image (fun x : ℕ => a + (x : ZMod p) * d)).card = S.card := by
  apply Finset.card_image_iff.mpr
  intro x hx y hy he
  have hc : (x : ZMod p) = y := mul_right_cancel₀ hd (add_left_cancel he)
  have h := (ZMod.natCast_eq_natCast_iff' x y p).mp hc
  simpa only [Nat.mod_eq_of_lt (hs x hx), Nat.mod_eq_of_lt (hs y hy)] using h

private theorem levReturnProgression {p : ℕ} [Fact p.Prime] (A : Finset ℕ) (D : ℕ)
    (hA : ∀ x ∈ A, x ≤ D) (hD : 2 * D < p) (a d : ZMod p) (hd : d ≠ 0)
    (hlen : D + A.card ≤ (A + A).card) :
    let T := A.image (fun x : ℕ => a + (x : ZMod p) * d)
    T ⊆ (Finset.range ((T + T).card - T.card + 1)).image (fun x : ℕ => a + (x : ZMod p) * d) := by
  intro T
  have hTc : T.card = A.card := levLiftCard A a d hd (fun x hx => by have := hA x hx; omega)
  have hS : T + T = (A + A).image (fun x : ℕ => (a + a) + (x : ZMod p) * d) := by
    ext z
    constructor
    · intro hz
      obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hv
      exact Finset.mem_image.mpr ⟨x + y, Finset.mem_add.mpr ⟨x, hx, y, hy, rfl⟩, by push_cast; ring⟩
    · intro hz
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hs
      exact Finset.mem_add.mpr ⟨_, Finset.mem_image.mpr ⟨x, hx, rfl⟩, _,
        Finset.mem_image.mpr ⟨y, hy, rfl⟩, by push_cast; ring⟩
  have hSc : (T + T).card = (A + A).card := by
    rw [hS]
    apply levLiftCard _ _ _ hd
    intro u hu
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.mp hu
    have := hA x hx
    have := hA y hy
    omega
  intro z hz
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (by have := hA x hx; omega), rfl⟩

private theorem levFiberExcess {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α → β)
    (S T X : Finset α) (W : Finset β) (hT : T ⊆ S) (hX : X ⊆ S \ T)
    (hmod : S.image f ⊆ (S \ T).image f) (hW : X.image f ⊆ W) :
    T.card + (S.image f).card + X.card ≤ S.card + W.card := by
  have hu : S.image f ⊆ W ∪ (((S \ T) \ X).image f) := by
    intro r hr
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp (hmod hr)
    by_cases hsX : s ∈ X
    · exact Finset.mem_union_left _ (hW (Finset.mem_image.mpr ⟨s, hsX, rfl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, Finset.mem_sdiff.mpr ⟨hs, hsX⟩, rfl⟩)
  have h := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  have hi : (((S \ T) \ X).image f).card ≤ ((S \ T) \ X).card := Finset.card_image_le
  have hXc := Finset.card_sdiff_add_card_eq_card hX
  have hTc := Finset.card_sdiff_add_card_eq_card hT
  omega

private theorem levSliceCount {α β : Type*} [DecidableEq β] (f : α → β)
    (A : Finset α) (E U : Finset β) (hu : U ⊆ E) (hr : A.image f ⊆ E) :
    U.card + (A.image f).card ≤ (A.filter (fun a => f a ∈ U)).card + E.card := by
  let R := A.image f
  have hsl : U ∩ R ⊆ (A.filter (fun a => f a ∈ U)).image f := by
    intro z hz
    obtain ⟨hzU, hzR⟩ := Finset.mem_inter.mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hzR
    exact Finset.mem_image.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, hzU⟩, rfl⟩
  have hls := (Finset.card_le_card hsl).trans Finset.card_image_le
  have low : U \ R ⊆ E \ R := fun z hz =>
    Finset.mem_sdiff.mpr ⟨hu (Finset.mem_sdiff.mp hz).1, (Finset.mem_sdiff.mp hz).2⟩
  have hl := Finset.card_le_card low
  have hc := Finset.card_inter_add_card_sdiff U R
  have he : (E \ R).card + R.card = E.card := Finset.card_sdiff_add_card_eq_card hr
  change U.card + R.card ≤ _
  omega

private theorem levSparseCompensation (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) (H : Finset (ZMod D)) (hH₀ : 0 ∈ H)
    (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H) (hneg : ∀ a ∈ H, -a ∈ H) :
    let R := levResidues D A
    let E := R + H
    ∀ u ∈ R, ∀ v ∈ R, u + v ∉ E →
      E.card + E.card ≤ (R + R).card + H.card → 3 * A.card - 3 ≤ (A + A).card := by
  intro R E u hu v hv hmiss hkn
  let S := A + A
  let T := A.image (fun a => D + a)
  let cos (b : ZMod D) := H.image (fun t => b + t)
  let slice (b : ZMod D) := A.filter (fun x : ℕ => (x : ZMod D) ∈ cos b)
  let X := slice u + slice v
  let W := cos (u + v)
  have hcos (b : ZMod D) : (cos b).card = H.card :=
    Finset.card_image_of_injective _ (fun _ _ h => add_left_cancel h)
  have hmain : R ⊆ E := fun r hr => Finset.mem_add.mpr ⟨r, hr, 0, hH₀, add_zero r⟩
  have hcl (e : ZMod D) (he : e ∈ E) (z : ZMod D) (hz : z ∈ H) : e + z ∈ E := by
    obtain ⟨r, hr, t, ht, rfl⟩ := Finset.mem_add.mp he
    exact Finset.mem_add.mpr ⟨r, hr, t + z, hadd _ ht _ hz, (add_assoc ..).symm⟩
  have hwdis : Disjoint W E := by
    apply Finset.disjoint_left.mpr
    intro w hw he
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hw
    exact hmiss (by simpa only [add_assoc, add_neg_cancel, add_zero] using hcl _ he _ (hneg _ ht))
  have hs (b : ZMod D) (hb : b ∈ R) : H.card + R.card ≤ (slice b).card + E.card := by
    have hsub : cos b ⊆ E := by
      intro z hz
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hz
      exact Finset.mem_add.mpr ⟨b, hb, t, ht, rfl⟩
    simpa only [R, levResidues, slice, hcos] using
      levSliceCount (fun x : ℕ => (x : ZMod D)) A E (cos b) hsub hmain
  have hnon (b : ZMod D) (hb : b ∈ R) : (slice b).Nonempty := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, Finset.mem_image.mpr ⟨0, hH₀, by simp⟩⟩⟩
  have hproj : levResidues D X ⊆ W := by
    intro z hz
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
    obtain ⟨t, ht, hta⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).2
    obtain ⟨w, hw, hwb⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).2
    exact Finset.mem_image.mpr ⟨t+w, hadd _ ht _ hw, by rw [Nat.cast_add, ← hta, ← hwb]; abel⟩
  have hremain : X ⊆ S \ T := by
    intro s hs
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hs
      exact Finset.mem_add.mpr ⟨a, (Finset.mem_filter.mp ha).1, b, (Finset.mem_filter.mp hb).1, rfl⟩
    · intro ht'
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ht'
      apply Finset.disjoint_left.mp hwdis (hproj (Finset.mem_image.mpr ⟨_, hs, rfl⟩))
      simpa only [Nat.cast_add, ZMod.natCast_self, zero_add] using hmain (Finset.mem_image.mpr ⟨a, ha, rfl⟩)
  obtain ⟨hT, hTc, hmod⟩ := levEraseLayer D A hD h₀ ht hA
  have hcount := levFiberExcess (fun a : ℕ => (a : ZMod D)) S T X W hT hremain hmod hproj
  change T.card + (levResidues D (A + A)).card + X.card ≤ S.card + W.card at hcount
  rw [levResidues_sum] at hcount
  change T.card = A.card at hTc
  change T.card + (R + R).card + X.card ≤ S.card + (cos (u + v)).card at hcount
  rw [hTc, hcos] at hcount
  have hsu := hs u hu
  have hsv := hs v hv
  have hx := cauchy_davenport_add_of_linearOrder_isCancelAdd (s := slice u) (t := slice v) (hnon u hu) (hnon v hv)
  change (slice u).card + (slice v).card - 1 ≤ X.card at hx
  have hr : R.card = A.card - 1 := levResidues_card D A hD h₀ ht hA
  change 3 * A.card - 3 ≤ S.card
  omega

private theorem levGcdMem (D : ℕ) (M : AddSubgroup (ZMod D)) (A : Finset ℕ)
    (hA : ∀ a ∈ A, (a : ZMod D) ∈ M) : ((A.gcd id : ℕ) : ZMod D) ∈ M := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a A ha ih =>
    let b := A.gcd id
    have haM : (a : ZMod D) ∈ M := hA a (Finset.mem_insert_self _ _)
    have hbM : (b : ZMod D) ∈ M := ih (fun z hz => hA z (Finset.mem_insert_of_mem hz))
    rw [Finset.gcd_insert]
    change ((a.gcd b : ℕ) : ZMod D) ∈ M
    have hz := congrArg (fun w : ℤ => (w : ZMod D)) (Nat.gcd_eq_gcd_ab a b)
    push_cast at hz
    rw [hz]
    have h := M.add_mem (M.zsmul_mem haM (Nat.gcdA a b)) (M.zsmul_mem hbM (Nat.gcdB a b))
    simpa only [zsmul_eq_mul, mul_comm (Nat.gcdA a b : ZMod D), mul_comm (Nat.gcdB a b : ZMod D)] using h

private theorem levClosedResidues (D : ℕ) [NeZero D] (A : Finset ℕ) (E : Finset (ZMod D))
    (hgen : A.gcd id = 1) (hr : levResidues D A ⊆ E) (he0 : 0 ∈ E)
    (hadd : ∀ a ∈ E, ∀ b ∈ E, a + b ∈ E) : E = Finset.univ := by
  have hsm (x : ZMod D) (hx : x ∈ E) (n : ℕ) : n • x ∈ E := by
    induction n with
    | zero => simpa using he0
    | succ n ih => simpa only [succ_nsmul] using hadd _ ih _ hx
  let M : AddSubgroup (ZMod D) :=
    { carrier := (E : Set (ZMod D)), zero_mem' := he0, add_mem' := fun hx hy => hadd _ hx _ hy,
      neg_mem' := fun {x} hx => by
        have he : (D - 1) • x = -x := by
          apply eq_neg_iff_add_eq_zero.mpr
          rw [← succ_nsmul, show D - 1 + 1 = D by have := NeZero.pos D; omega,
            nsmul_eq_mul, ZMod.natCast_self, zero_mul]
        exact he ▸ hsm x hx (D - 1) }
  have h1 : (1 : ZMod D) ∈ M := by
    have h := levGcdMem D M A (fun a ha => hr (Finset.mem_image.mpr ⟨a, ha, rfl⟩))
    simpa only [hgen, Nat.cast_one] using h
  apply Finset.eq_univ_of_forall
  intro z
  change z ∈ M
  simpa only [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val] using M.nsmul_mem h1 z.val

private theorem levNormalizedOfKneser (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) (hgen : A.gcd id = 1)
    (hk : 3 ≤ A.card) (hsmall : (A + A).card ≤ 3 * A.card - 4)
    (H : Finset (ZMod D)) (hH₀ : 0 ∈ H) (hadd : ∀ a ∈ H, ∀ b ∈ H, a + b ∈ H)
    (hneg : ∀ a ∈ H, -a ∈ H) :
    let R := levResidues D A
    let C := R + R
    let E := R + H
    C + H = C → E.card + E.card ≤ C.card + H.card → D + A.card ≤ (A + A).card := by
  let _ : NeZero D := ⟨hD.ne'⟩
  intro R C E hstab hkn
  have hr0 : 0 ∈ R := Finset.mem_image.mpr ⟨0, h₀, Nat.cast_zero⟩
  have hRE : R ⊆ E := fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, hH₀, add_zero x⟩
  have hRC : R ⊆ C := fun x hx => Finset.mem_add.mpr ⟨x, hx, 0, hr0, add_zero x⟩
  have hEC : E ⊆ C := by
    intro x hx
    obtain ⟨r, hR, t, ht, rfl⟩ := Finset.mem_add.mp hx
    exact hstab ▸ Finset.mem_add.mpr ⟨r, hRC hR, t, ht, rfl⟩
  have hCE : C ⊆ E := by
    intro x hx
    by_contra hxE
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    have h := levSparseCompensation D A hD h₀ ht hA H hH₀ hadd hneg u hu v hv hxE hkn
    omega
  have hclosed : ∀ x ∈ E, ∀ y ∈ E, x + y ∈ E := by
    intro x hx y hy
    obtain ⟨r, hr, t, ht', rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨s, hs, w, hw, rfl⟩ := Finset.mem_add.mp hy
    have he := hCE (Finset.mem_add.mpr ⟨r, hr, s, hs, rfl⟩)
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.mem_add.mp he
    refine Finset.mem_add.mpr ⟨u, hu, v + (t + w), hadd _ hv _ (hadd _ ht' _ hw), ?_⟩
    calc
      _ = (u + v) + (t + w) := (add_assoc ..).symm
      _ = _ := by rw [huv]; abel
  have hfull : E = Finset.univ := levClosedResidues D A E hgen hRE (hRE hr0) hclosed
  have hC : C = Finset.univ := Finset.eq_univ_of_forall (fun x => hEC (hfull ▸ Finset.mem_univ x))
  have h := levResidues_sum_lower D A hD h₀ ht hA
  change C.card + A.card ≤ _ at h
  simpa only [hC, Finset.card_univ, ZMod.card] using h

open scoped Pointwise

private theorem levNormalizedDiameter (D : ℕ) (A : Finset ℕ) (hD : 0 < D) (h₀ : 0 ∈ A)
    (ht : D ∈ A) (hA : ∀ a ∈ A, a ≤ D) (hgen : A.gcd id = 1)
    (hk : 3 ≤ A.card) (hsmall : (A + A).card ≤ 3 * A.card - 4) :
    D + A.card ≤ (A + A).card := by
  classical
  let R := levResidues D A
  let C := R + R
  have hr : 0 ∈ R := Finset.mem_image.mpr ⟨0, h₀, Nat.cast_zero⟩
  have hc : C.Nonempty := (show R.Nonempty from ⟨0, hr⟩).add ⟨0, hr⟩
  let H := C.addStab
  let M := AddAction.stabilizer (ZMod D) (C : Set (ZMod D))
  have mem_iff (x : ZMod D) : x ∈ H ↔ x ∈ M := by
    change x ∈ (C.addStab : Set (ZMod D)) ↔ x ∈ (M : Set (ZMod D))
    rw [Finset.coe_addStab hc]
  exact levNormalizedOfKneser D A hD h₀ ht hA hgen hk hsmall H
    ((mem_iff 0).2 M.zero_mem)
    (fun a ha b hb => (mem_iff _).2 (M.add_mem ((mem_iff a).1 ha) ((mem_iff b).1 hb)))
    (fun a ha => (mem_iff _).2 (M.neg_mem ((mem_iff a).1 ha)))
    (Finset.add_addStab C) (Finset.add_kneser R R)

open scoped Pointwise

private def lsAP {K : Type*} [CommSemiring K] [DecidableEq K] (a d : K) (length : ℕ) :=
  (Finset.range length).image (fun i : ℕ => a + (i : K)*d)

/-- An integer progression conclusion with the step bounded by the input interval. -/
private def lsIntegerInverse : Prop :=
  ∀ (T : Finset ℕ) (D : ℕ), (∀ x ∈ T, x ≤ D) → 2 ≤ T.card →
    (T+T).card + 4 ≤ 3*T.card →
      ∃ a d : ℕ, 0 < d ∧ d ≤ D ∧ T ⊆ lsAP a d ((T+T).card - T.card + 1)

private theorem lsWithinProgression {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p))
    (a d : ZMod p) (D : ℕ) (hd : d ≠ 0) (hD : 2*D < p)
    (hA : A ⊆ lsAP a d (D+1)) (hsize : 2 ≤ A.card)
    (hdbl : (A+A).card + 4 ≤ 3*A.card) (hInt : lsIntegerInverse) :
    ∃ u v : ZMod p, v ≠ 0 ∧ A ⊆ lsAP u v ((A+A).card - A.card + 1) := by
  let f := fun i : ℕ => a + (i : ZMod p)*d
  let T := (Finset.range (D+1)).filter (fun i => f i ∈ A)
  have hT (i : ℕ) (hi : i ∈ T) : i ≤ D := by
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    omega
  have hAT : T.image f = A := by
    ext y
    constructor
    · rintro hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact (Finset.mem_filter.mp hi).2
    · intro hy
      obtain ⟨i,hi,hiy⟩ := Finset.mem_image.mp (hA hy)
      have hmem : f i ∈ A := by change a + (i : ZMod p)*d ∈ A; rw [hiy]; exact hy
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, hmem⟩, hiy⟩
  have hTc : T.card = A.card := by
    rw [← hAT]
    exact (levLiftCard T a d hd (fun x hx => by have := hT x hx; omega)).symm
  have him : (T+T).image (fun i : ℕ => (a+a) + (i : ZMod p)*d) = A+A := by
    rw [← hAT]
    ext z
    constructor
    · intro hz
      obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hz
      obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp hs
      exact Finset.mem_add.mpr ⟨f i, Finset.mem_image.mpr ⟨i,hi,rfl⟩, f j,
        Finset.mem_image.mpr ⟨j,hj,rfl⟩, by dsimp [f]; push_cast; ring⟩
    · intro hz
      obtain ⟨v,hv,w,hw,rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hw
      exact Finset.mem_image.mpr ⟨i+j,Finset.mem_add.mpr ⟨i,hi,j,hj,rfl⟩,
        by dsimp [f]; push_cast; ring⟩
  have hSc : (T+T).card = (A+A).card := by
    rw [← him]
    apply Eq.symm
    apply levLiftCard _ _ _ hd
    intro x hx
    obtain ⟨i,hi,j,hj,rfl⟩ := Finset.mem_add.mp hx
    have := hT i hi
    have := hT j hj
    omega
  obtain ⟨u,v,hv,hvD,hcover⟩ := hInt T D hT (hTc ▸ hsize) (by rwa [hSc,hTc])
  have hv' : (v : ZMod p) ≠ 0 := fun hz =>
    Nat.not_dvd_of_pos_of_lt hv (by omega : v < p) ((ZMod.natCast_eq_zero_iff v p).mp hz)
  refine ⟨a + (u : ZMod p)*d, (v : ZMod p)*d, mul_ne_zero hv' hd, ?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hAT.symm ▸ hz)
  obtain ⟨j,hj,hji⟩ := Finset.mem_image.mp (hcover hi)
  refine Finset.mem_image.mpr ⟨j, by rwa [← hSc,← hTc], ?_⟩
  rw [← hji]
  dsimp [f]
  push_cast
  ring

open scoped Pointwise

private theorem lsNatAffineSum (U : Finset ℕ) (m g : ℕ) :
    U.image (fun i => m+i*g) + U.image (fun i => m+i*g) =
      (U+U).image (fun i => m+m+i*g) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.mp hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨i+j, Finset.mem_add.mpr ⟨i, hi, j, hj, rfl⟩, by ring⟩
  · intro hx
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨i, hi, j, hj, rfl⟩ := Finset.mem_add.mp hw
    exact Finset.mem_add.mpr ⟨m+i*g, Finset.mem_image.mpr ⟨i, hi, rfl⟩,
      m+j*g, Finset.mem_image.mpr ⟨j, hj, rfl⟩, by ring⟩

private theorem lsIntegerInverseOfNormalized
    (hnorm : ∀ (B : ℕ) (U : Finset ℕ), 0 < B → 0 ∈ U → B ∈ U →
      (∀ u ∈ U, u ≤ B) → U.gcd id = 1 → 3 ≤ U.card → (U+U).card ≤ 3*U.card - 4 →
      B + U.card ≤ (U+U).card) : lsIntegerInverse := by
  intro T D hTD hsize hsmall
  have hne : T.Nonempty := Finset.card_pos.mp (by omega)
  have hsize' : 3 ≤ T.card := by
    have := cauchy_davenport_add_of_linearOrder_isCancelAdd hne hne
    omega
  let m := T.min' hne
  let M := T.max' hne
  have hm : m ∈ T := T.min'_mem _
  have hM : M ∈ T := T.max'_mem _
  have hmM : m < M := T.min'_lt_max'_of_card (by omega)
  let g := T.gcd (fun t => t-m)
  have hdiv (t : ℕ) (ht : t ∈ T) : g ∣ t-m := Finset.gcd_dvd ht
  have hdiff : 0 < M-m := by omega
  have hg : 0 < g := Nat.pos_of_ne_zero (Finset.gcd_ne_zero_iff.mpr ⟨M, hM, hdiff.ne'⟩)
  have hgdiff : g ≤ M-m := Nat.le_of_dvd hdiff (hdiv M hM)
  let f := fun t : ℕ => (t-m)/g
  let U := T.image f
  let B := f M
  have repr (t : ℕ) (ht : t ∈ T) : m + f t * g = t := by
    have hmin : m ≤ t := T.min'_le t ht
    have hmul : f t*g = t-m := Nat.div_mul_cancel (hdiv t ht)
    omega
  have hback : U.image (fun i => m+i*g) = T := by
    ext t
    constructor
    · intro ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨t, ht', rfl⟩ := Finset.mem_image.mp hu
      rwa [repr t ht']
    · intro ht
      exact Finset.mem_image.mpr ⟨f t, Finset.mem_image.mpr ⟨t,ht,rfl⟩, repr t ht⟩
  have hinj (c : ℕ) : Function.Injective (fun i : ℕ => c+i*g) :=
    fun _ _ h => Nat.mul_right_cancel hg (Nat.add_left_cancel h)
  have hcard : U.card = T.card := by
    rw [← hback, Finset.card_image_of_injective _ (hinj m)]
  have hsum : (U+U).card = (T+T).card := by
    rw [← hback, lsNatAffineSum, Finset.card_image_of_injective _ (hinj (m+m))]
  have hB : 0 < B := Nat.div_pos hgdiff hg
  have h₀ : 0 ∈ U := Finset.mem_image.mpr ⟨m, hm, by simp [f]⟩
  have htop : B ∈ U := Finset.mem_image.mpr ⟨M, hM, rfl⟩
  have hub (u : ℕ) (hu : u ∈ U) : u ≤ B := by
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    exact Nat.div_le_div_right (Nat.sub_le_sub_right (T.le_max' t ht) m)
  have hgcd : U.gcd id = 1 := by
    calc
      _ = T.gcd f := (Finset.gcd_eq_gcd_image (s := T) (f := f)).symm
      _ = 1 := Finset.gcd_div_eq_one (f := fun t => t-m) hM hdiff.ne'
  have hbound := hnorm B U hB h₀ htop hub hgcd (hcard ▸ hsize') (by omega)
  refine ⟨m, g, hg, by have := hTD M hM; omega, ?_⟩
  intro t ht
  have hf : f t ∈ U := Finset.mem_image.mpr ⟨t, ht, rfl⟩
  have hft := hub (f t) hf
  exact Finset.mem_image.mpr ⟨f t, Finset.mem_range.mpr (by omega), repr t ht⟩

open scoped Pointwise

theorem lsCoverByTriple {p : ℕ} [NeZero p] (hp : p.Prime) (A B : Finset (ZMod p))
    (hB : B.Nonempty) (hBA : B ⊆ A) (hsmall : 2 * B.card ≤ p)
    (hcard : (A+A).card + 1 < 3 * B.card) : A ⊆ (B+B)-B := by
  intro x hx
  by_contra hnot
  have hd : Disjoint (B+B) ({x}+B) := by
    refine Finset.disjoint_left.mpr (fun y hy hy' => ?_)
    obtain ⟨z,hz,b,hb,he⟩ := Finset.mem_add.mp hy'
    have hzx : z = x := Finset.mem_singleton.mp hz
    subst z
    exact hnot (Finset.mem_sub.mpr ⟨y,hy,b,hb, by rw [← he, add_sub_cancel_right]⟩)
  have hinc : (B+B) ∪ ({x}+B) ⊆ A+A :=
    Finset.union_subset (Finset.add_subset_add hBA hBA)
      (Finset.add_subset_add (Finset.singleton_subset_iff.mpr hx) hBA)
  have hcount := Finset.card_le_card hinc
  rw [Finset.card_union_of_disjoint hd, Finset.card_singleton_add] at hcount
  have hcd := ZMod.cauchy_davenport hp hB hB
  rw [min_eq_right (show B.card + B.card - 1 ≤ p by omega)] at hcd
  omega

theorem lsTripleProgression {K : Type*} [CommRing K] [DecidableEq K]
    (B : Finset K) (a d : K) (w : ℕ)
    (hB : B ⊆ (Finset.range (w + 1)).image (fun i : ℕ => a + (i : K) * d)) :
    B+B-B ⊆ (Finset.range (3*w + 1)).image (fun i : ℕ => (a - (w : K)*d) + (i : K)*d) := by
  intro x hx
  obtain ⟨s,hs,b₃,h₃,rfl⟩ := Finset.mem_sub.mp hx
  obtain ⟨b₁,h₁,b₂,h₂,rfl⟩ := Finset.mem_add.mp hs
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp (hB h₁)
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp (hB h₂)
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp (hB h₃)
  simp only [Finset.mem_range] at hi hj hk
  refine Finset.mem_image.mpr ⟨i+j+(w-k), Finset.mem_range.mpr (by omega), ?_⟩
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : k ≤ w)]
  ring

section

open Real Set MeasureTheory

private theorem lsSemicircleWindow {θ φ : ℝ}
    (hθ : θ ∈ Icc (-π) π) (hφ : φ ∈ Ioo (-(π / 2)) (π / 2)) :
    φ ∈ Ioo (θ - π / 2) (θ + π / 2) ↔ 0 < cos (θ - φ) := by
  constructor
  · intro h
    apply cos_pos_of_mem_Ioo
    constructor <;> linarith [h.1, h.2]
  · intro hc
    constructor
    · by_contra! h
      have hn : cos (θ - φ) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le
        (by linarith) (by linarith [hθ.2, hφ.1])
      exact hc.not_ge hn
    · by_contra! h
      have hn : cos (φ - θ) ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le
        (by linarith) (by linarith [hθ.1, hφ.2])
      rw [show φ - θ = -(θ - φ) by ring, cos_neg] at hn
      exact hc.not_ge hn

private theorem lsSemicircleCosIntegral (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :
    (∫ φ in Ioo (-(π / 2)) (π / 2), if 0 < cos (θ - φ) then cos φ else 0) =
      1 + cos θ := by
  calc
    _ = ∫ φ in Ioo (-(π / 2)) (π / 2), (Ioo (θ - π / 2) (θ + π / 2)).indicator cos φ := by
      apply setIntegral_congr_fun measurableSet_Ioo
      intro φ hφ
      simp only [Set.indicator_apply, lsSemicircleWindow hθ hφ]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Ioo, Ioo_inter_Ioo, ← integral_Ioc_eq_integral_Ioo]
      by_cases h : 0 ≤ θ
      · rw [max_eq_right (by linarith), min_eq_left (by linarith),
          ← intervalIntegral.integral_of_le (by linarith [hθ.2] : θ - π / 2 ≤ π / 2),
          integral_cos, sin_pi_div_two, sin_sub_pi_div_two]
        ring
      · rw [max_eq_left (by linarith), min_eq_right (by linarith),
          ← intervalIntegral.integral_of_le (by linarith [hθ.1] : -(π / 2) ≤ θ + π / 2),
          integral_cos, sin_add_pi_div_two, sin_neg, sin_pi_div_two]
        ring

private theorem lsSemicircleSingle (θ : ℝ) (hθ : θ ∈ Icc (-π) π) :
    (∫ φ in -(π / 2)..π / 2, (if 0 < cos (θ - φ) then cos φ else 0) / 2) =
      (1 + cos θ) / 2 := by
  rw [intervalIntegral.integral_of_le (by linarith [pi_pos] : -(π / 2) ≤ π / 2),
    integral_Ioc_eq_integral_Ioo, integral_div, lsSemicircleCosIntegral θ hθ]

private theorem lsSemicircleAngles {ι : Type*} (T : Finset ι) (θ : ι → ℝ)
    (hθ : ∀ i ∈ T, θ i ∈ Icc (-π) π) :
    ∃ φ ∈ Ioo (-(π / 2)) (π / 2), (T.card : ℝ) + ∑ i ∈ T, cos (θ i) ≤
      2 * ((T.filter (fun i => 0 < cos (θ i - φ))).card : ℝ) := by
  classical
  let D := Ioo (-(π / 2)) (π / 2)
  let W (i : ι) := {φ : ℝ | 0 < cos (θ i - φ)}
  let weight (i : ι) := (W i).indicator cos
  let k (φ : ℝ) := (T.filter (fun i => 0 < cos (θ i - φ))).card
  let values := (Finset.range (T.card + 1)).filter (fun m => ∃ φ ∈ D, k φ = m)
  have mem_values (φ : ℝ) (hφ : φ ∈ D) : k φ ∈ values :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le ..)),
      φ, hφ, rfl⟩
  have h0 : 0 ∈ D := ⟨neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩
  have hne : values.Nonempty := ⟨_, mem_values 0 h0⟩
  obtain ⟨φ, hφ, heq⟩ := (Finset.mem_filter.mp (values.max'_mem hne)).2
  have hmax (t : ℝ) (ht : t ∈ D) : k t ≤ k φ :=
    (Finset.le_max' values (k t) (mem_values t ht)).trans_eq heq.symm
  have hcos : IntegrableOn cos D := continuous_cos.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hweight (i : ι) : Integrable (weight i) (volume.restrict D) :=
    hcos.indicator (isOpen_lt continuous_const (continuous_cos.comp (continuous_const.sub continuous_id))).measurableSet
  have mass (i : ι) (hi : i ∈ T) : ∫ t in D, weight i t = 1 + cos (θ i) := by
    simpa only [D, weight, W, Set.indicator_apply, mem_ofPred_eq] using
      lsSemicircleCosIntegral (θ i) (hθ i hi)
  have pointwise (t : ℝ) : ∑ i ∈ T, weight i t = (k t : ℝ) * cos t := by
    change (∑ i ∈ T, if 0 < cos (θ i - t) then cos t else 0) = _
    rw [← Finset.sum_filter]
    simp [k, nsmul_eq_mul]
  refine ⟨φ, hφ, ?_⟩
  calc
    _ = ∑ i ∈ T, (1 + cos (θ i)) := by simp [Finset.sum_add_distrib]
    _ = ∫ t in D, ∑ i ∈ T, weight i t := by
      rw [integral_finsetSum T (fun i _ => hweight i)]
      exact Finset.sum_congr rfl fun i hi => (mass i hi).symm
    _ ≤ ∫ t in D, (k φ : ℝ) * cos t := by
      apply setIntegral_mono_on (integrable_finsetSum T (fun i _ => hweight i))
        (hcos.const_mul _) measurableSet_Ioo
      intro t ht
      rw [pointwise]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hmax t ht)
        (cos_nonneg_of_mem_Icc (Ioo_subset_Icc_self ht))
    _ = _ := by
      rw [integral_const_mul, show (∫ t in D, cos t) = 2 by
        change (∫ t in Ioo (-(π / 2)) (π / 2), cos t) = 2
        rw [← integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [pi_pos] : -(π / 2) ≤ π / 2),
          integral_cos, sin_neg, sin_pi_div_two]
        norm_num]
      exact mul_comm _ _

private noncomputable def lsCircleRotation (φ : ℝ) : ℂ :=
  Complex.exp (-((φ : ℂ) * Complex.I))

private theorem lsCircleRotationNorm (φ : ℝ) : ‖lsCircleRotation φ‖ = 1 := by
  simp [lsCircleRotation, Complex.norm_exp, Complex.mul_re]

private theorem lsCircleRotationRe {z : ℂ} (hz : ‖z‖ = 1) (φ : ℝ) :
    (lsCircleRotation φ * z).re = cos (z.arg - φ) := by
  have hc := Complex.norm_mul_cos_arg z
  have hs := Complex.norm_mul_sin_arg z
  rw [hz, one_mul] at hc hs
  rw [cos_sub, hc, hs]
  simp [lsCircleRotation, Complex.mul_re, Complex.mul_im, Complex.exp_re, Complex.exp_im]
  ring

private theorem lsSemicircleUnits {ι : Type*} (T : Finset ι) (z : ι → ℂ)
    (hz : ∀ i ∈ T, ‖z i‖ = 1) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (T.card : ℝ) + ‖∑ i ∈ T, z i‖ ≤
      2 * ((T.filter (fun i => 0 < (u * z i).re)).card : ℝ) := by
  classical
  let s := ∑ i ∈ T, z i
  let v := lsCircleRotation s.arg
  have hv : ‖v‖ = 1 := lsCircleRotationNorm _
  have hvs : v * s = (‖s‖ : ℂ) := by
    calc
      _ = v * ((‖s‖ : ℂ) * Complex.exp ((s.arg : ℂ) * Complex.I)) := by
        rw [Complex.norm_mul_exp_arg_mul_I]
      _ = (‖s‖ : ℂ) * (Complex.exp (-((s.arg : ℂ) * Complex.I)) *
          Complex.exp ((s.arg : ℂ) * Complex.I)) := by dsimp [v, lsCircleRotation]; ring
      _ = _ := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  let θ (i : ι) := (v * z i).arg
  have hn (i : ι) (hi : i ∈ T) : ‖v * z i‖ = 1 := by rw [norm_mul, hv, hz i hi, one_mul]
  have hsum : ∑ i ∈ T, cos (θ i) = ‖s‖ := by
    calc
      _ = ∑ i ∈ T, (v * z i).re := Finset.sum_congr rfl fun i hi =>
        by simpa only [hn i hi, one_mul] using Complex.norm_mul_cos_arg (v * z i)
      _ = _ := by rw [← Complex.re_sum, ← Finset.mul_sum]; exact congrArg Complex.re hvs
  obtain ⟨φ, _, h⟩ := lsSemicircleAngles T θ
    (fun i _ => ⟨(Complex.neg_pi_lt_arg _).le, Complex.arg_le_pi _⟩)
  refine ⟨lsCircleRotation φ * v, by rw [norm_mul, lsCircleRotationNorm, hv, one_mul], ?_⟩
  rw [hsum] at h
  have hf : T.filter (fun i => 0 < cos (θ i - φ)) =
      T.filter (fun i => 0 < (lsCircleRotation φ * v * z i).re) := by
    apply Finset.filter_congr
    intro i hi
    rw [mul_assoc, lsCircleRotationRe (hn i hi)]
  rwa [← hf]

private theorem lsSemicircleZMod {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (r : ZMod p) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (A.card : ℝ) + ‖∑ a ∈ A, ZMod.stdAddChar (-(a * r))‖ ≤
      2 * ((A.filter (fun a => 0 < (u * ZMod.stdAddChar (-(a * r))).re)).card : ℝ) := by
  exact lsSemicircleUnits A _ (fun a _ => Circle.norm_coe (ZMod.toCircle (-(a * r))))

private theorem lsSemicircle259 {p : ℕ} [NeZero p] (A : Finset (ZMod p)) (r : ZMod p)
    (h : (109 / 150 : ℝ) * A.card ≤ ‖∑ a ∈ A, ZMod.stdAddChar (-(a * r))‖) :
    ∃ u : ℂ, ‖u‖ = 1 ∧
      259 * A.card ≤ 300 * (A.filter (fun a => 0 < (u * ZMod.stdAddChar (-(a * r))).re)).card := by
  obtain ⟨u, hu, hcount⟩ := lsSemicircleZMod A r
  refine ⟨u, hu, ?_⟩
  exact_mod_cast (show (259 : ℝ) * A.card ≤
    300 * ((A.filter (fun a => 0 < (u * ZMod.stdAddChar (-(a * r))).re)).card : ℝ) by linarith)

end

private theorem lsArcRe {p : ℕ} [NeZero p] (u : ℂ) (hu : ‖u‖ = 1) (y : ℤ) :
    (u * ZMod.stdAddChar (y : ZMod p)).re =
      Real.cos (u.arg + (2 * Real.pi / (p : ℝ)) * y) := by
  have hu' : Complex.exp ((u.arg : ℂ) * Complex.I) = u := by
    simpa only [hu, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I u
  calc
    _ = (Complex.exp ((u.arg : ℂ) * Complex.I) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * y / p)).re := by
      rw [hu', ZMod.stdAddChar_coe]
    _ = (Complex.exp (((u.arg + (2 * Real.pi / (p : ℝ)) * y : ℝ) : ℂ) * Complex.I)).re := by
      rw [← Complex.exp_add]
      congr 2
      push_cast
      ring
    _ = _ := by simp [Complex.exp_re]

private theorem lsPositiveCharArc {p : ℕ} [NeZero p] (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ b : ℤ, ∀ z : ZMod p, 0 < (u * ZMod.stdAddChar z).re →
      ∃ i : ℕ, i < (p+1)/2 ∧ z = (b : ZMod p) + (i : ZMod p) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  let β : ℝ := 2 * Real.pi / p
  have hβ : 0 < β := div_pos Real.two_pi_pos hp
  let L : ℝ := -(Real.pi / 2 + u.arg) / β
  let b : ℤ := ⌊L⌋ + 1
  have hstart : u.arg + β*L = -(Real.pi/2) := by
    dsimp only [L]
    field_simp [hβ.ne']
    ring
  have hperiod : β * p = 2 * Real.pi := div_mul_cancel₀ _ hp.ne'
  have hbl : L ≤ (b : ℝ) := by simpa only [b, Int.cast_add, Int.cast_one] using (Int.lt_floor_add_one L).le
  have hbu : (b : ℝ) ≤ L+1 := by
    simpa only [b, Int.cast_add, Int.cast_one] using add_le_add_left (Int.floor_le L) 1
  refine ⟨b, ?_⟩
  intro z hz
  let i : ℕ := (z - (b : ZMod p)).val
  have hi : i < p := ZMod.val_lt _
  have hrep : z = (b : ZMod p) + (i : ZMod p) := by
    simp only [i, ZMod.natCast_zmod_val]
    abel
  refine ⟨i, ?_, hrep⟩
  by_contra! hout
  have hhalf : (p : ℝ)/2 ≤ (i : ℝ) := by
    apply (div_le_iff₀ (by norm_num : 0 < (2 : ℝ))).mpr
    exact_mod_cast (show p ≤ i*2 by omega)
  have hend : (i : ℝ)+1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  let y : ℤ := b + i
  have hy : (y : ℝ) = (b : ℝ) + (i : ℝ) := by simp [y]
  have hyz : (y : ZMod p) = z := by simpa only [y, Int.cast_add, Int.cast_natCast] using hrep.symm
  have hlow : β * (L + (p : ℝ)/2) ≤ β * y :=
    mul_le_mul_of_nonneg_left (by rw [hy]; linarith only [hbl, hhalf]) hβ.le
  have hhigh : β * (y : ℝ) ≤ β * (L+p) :=
    mul_le_mul_of_nonneg_left (by rw [hy]; linarith only [hbu, hend]) hβ.le
  have hcos := Real.cos_nonpos_of_pi_div_two_le_of_le
    (x := u.arg + β*(y : ℝ)) (by linarith only [hlow, hperiod, hstart])
    (by linarith only [hhigh, hperiod, hstart])
  rw [← hyz, lsArcRe u hu] at hz
  exact hcos.not_gt hz

private theorem lsArcProgression {p : ℕ} [Fact p.Prime] (r : ZMod p) (hr : r ≠ 0)
    (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ a d : ZMod p, d ≠ 0 ∧ ∀ x : ZMod p, 0 < (u * ZMod.stdAddChar (-(x*r))).re →
      x ∈ (Finset.range ((p+1)/2)).image (fun i : ℕ => a + (i : ZMod p)*d) := by
  obtain ⟨b, hb⟩ := lsPositiveCharArc (p := p) u hu
  let d : ZMod p := (-r)⁻¹
  have hneg : -r ≠ 0 := neg_ne_zero.mpr hr
  refine ⟨(b : ZMod p)*d, d, inv_ne_zero hneg, ?_⟩
  intro x hx
  obtain ⟨i, hi, hz⟩ := hb (-(x*r)) hx
  refine Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, ?_⟩
  calc
    (b : ZMod p)*d + (i : ZMod p)*d = ((b : ZMod p) + i)*d := (add_mul _ _ _).symm
    _ = (x*(-r))*d := by rw [← hz, mul_neg]
    _ = x := by
      dsimp only [d]
      rw [mul_assoc, mul_inv_cancel₀ hneg, mul_one]

open scoped Pointwise

private theorem lsFinalOfInteger (hInt : lsIntegerInverse) {p : ℕ} [Fact p.Prime]
    (A : Finset (ZMod p)) (hA : 100 < A.card)
    (hdensity : 10000*A.card < 45*p) (hdoubling : 100*(A+A).card + 300 < 259*A.card) :
    ∃ d a : ZMod p, d ≠ 0 ∧ A ⊆ lsAP a d ((A+A).card - A.card + 1) := by
  classical
  obtain ⟨r,hr,hbig⟩ := lsLargeFourier A hA hdensity hdoubling
  obtain ⟨u,hu,hlarge⟩ := lsSemicircle259 A r hbig
  let B := A.filter (fun x => 0 < (u * ZMod.stdAddChar (-(x*r))).re)
  have hBcard : 259 * A.card ≤ 300 * B.card := hlarge
  have hBA : B ⊆ A := Finset.filter_subset _ _
  have hBAcard := Finset.card_le_card hBA
  have hcardBB : (B+B).card ≤ (A+A).card := Finset.card_le_card (Finset.add_subset_add hBA hBA)
  obtain ⟨a₀,d₀,hd₀,hArc⟩ := lsArcProgression r hr u hu
  let D := (p+1)/2 - 1
  have hlen : D + 1 = (p+1)/2 := by have := (Fact.out : p.Prime).two_le; dsimp [D]; omega
  have hB : B ⊆ lsAP a₀ d₀ (D+1) := by
    rw [hlen]
    exact fun x hx => hArc x (Finset.mem_filter.mp hx).2
  obtain ⟨a,d,hd,hshort⟩ := lsWithinProgression B a₀ d₀ D hd₀
    (by dsimp [D]; omega) hB (by omega) (by omega) hInt
  let w := (B+B).card - B.card
  have hcover := lsCoverByTriple (Fact.out : p.Prime) A B (Finset.card_pos.mp (by omega))
    hBA (by omega) (by omega)
  have hAprog : A ⊆ lsAP (a-(w : ZMod p)*d) d (3*w+1) :=
    hcover.trans (lsTripleProgression B a d w hshort)
  obtain ⟨a',d',hd',hfin⟩ := lsWithinProgression A (a-(w : ZMod p)*d) d (3*w) hd
    (by dsimp [w]; omega) hAprog (by omega) (by omega) hInt
  exact ⟨d',a',hd',hfin⟩

open scoped Pointwise

theorem Conjectures.Goldbach.R32LevShkredov2Part6 : (by
    classical
    exact ∀ (p : ℕ) [NeZero p], p.Prime → ∀ (A : Finset (ZMod p)), 100 < A.card →
      10000 * A.card < 45 * p →
      100 * ((A ×ˢ A).image (fun x : ZMod p × ZMod p => x.1 + x.2)).card + 300 <
        259 * A.card →
      ∃ (d a : ZMod p) (m : ℕ), d ≠ 0 ∧
        m = ((A ×ˢ A).image (fun x : ZMod p × ZMod p => x.1 + x.2)).card - A.card + 1 ∧
        A ⊆ (Finset.range m).image (fun i : ℕ => a + (i : ZMod p) * d)) := by
  classical
  intro p _ hp A ha hd hs
  letI : Fact p.Prime := ⟨hp⟩
  have he : A+A = (A ×ˢ A).image (fun x : ZMod p × ZMod p => x.1 + x.2) := rfl
  rw [← he] at hs ⊢
  obtain ⟨d,a,hne,hsub⟩ := lsFinalOfInteger (lsIntegerInverseOfNormalized levNormalizedDiameter)
    A ha hd hs
  exact ⟨d,a,(A+A).card-A.card+1,hne,rfl,hsub⟩
