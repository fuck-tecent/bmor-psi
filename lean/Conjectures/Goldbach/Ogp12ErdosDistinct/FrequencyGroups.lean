import Conjectures.Goldbach.Ogp12ErdosDistinct.CentreAverage

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

variable {X R Y T D U E F Z V ρ : ℝ} {t : ℝ × ℝ} {Q : Finset ℕ} {c : ℕ → ℕ}
  {W : Finset (ℤ × ℤ)} {f : ℤ × ℤ → ℂ} {q : ℕ} {S : Finset (ℕ × ℕ)}

def wings (q : ℕ) (W : Finset (ℤ × ℤ)) (D : ℝ) (t : ℝ × ℝ) :=
  W.filter fun w => NearInteger D (lineArg q w t)

def Grouping (Y U E Z V ρ : ℝ) (q : ℕ) (t : ℝ × ℝ) (B : Finset (ℤ × ℤ))
    (S : Finset (ℕ × ℕ)) := ∃ h : ℕ × ℕ → ℕ,
  (∀ j ∈ S, h j ∣ q) ∧ (∀ d ∈ q.divisors, Friends q d (S.filter fun j => h j = d)) ∧
    ∀ j ∈ S, Y / Z < B.card * (h j : ℝ) → h j ∈ exceptional U E Z V ρ (t + point q j) q

lemma grouping_small (hq : 0 < q) {B : Finset (ℤ × ℤ)} (hb : (B.card : ℝ) * q ≤ Y / Z) :
    Grouping Y U E Z V ρ q t B S := by
  refine ⟨fun _ => q, fun _ _ => dvd_refl _, ?_, fun _ _ h => (hb.not_gt h).elim⟩
  intro d _ i hi j _
  obtain rfl := (mem_filter.mp hi).2
  have h (a b : ℕ) : whole (q * (a / (q : ℝ) - b / (q : ℝ))) :=
    ⟨(a : ℤ) - b, by push_cast; field_simp⟩
  exact ⟨h _ _, h _ _⟩

lemma cost_split {a : ℕ} (hq : 0 < q) (B : Finset (ℤ × ℤ)) (S : Finset (ℕ × ℕ))
    (A : ℕ × ℕ → ℂ) {h : ℕ × ℕ → ℕ} (hd : ∀ j ∈ S, h j ∣ q) :
    groupCost q a B S A ≤ tau q * ∑ d ∈ q.divisors, groupCost q a B (S.filter fun j => h j = d) A := by
  let G := fun d => groupDFT q (S.filter fun j => h j = d) A
  have hm (j : ℕ × ℕ) (hj : j ∈ S) : h j ∈ q.divisors := Nat.mem_divisors.mpr ⟨hd j hj, hq.ne'⟩
  unfold groupCost
  rw [sum_comm (s := q.divisors), mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he : groupDFT q S A i = ∑ d ∈ q.divisors, G d i :=
    (sum_fiberwise_of_maps_to hm (fun j => A j * gridWave i (-point q j))).symm
  rw [he, ← mul_sum, mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := q.divisors) (f := fun d => ‖G d i‖))

def charge (Y T U E Z V ρ : ℝ) (q : ℕ) (t : ℝ × ℝ) := Y / Z + 4 * T * surcharge Y U E Z V ρ q t

lemma charge_nonneg (hy : 0 ≤ Y) (ht : 0 ≤ T) (hz : 0 < Z) : 0 ≤ charge Y T U E Z V ρ q t :=
  by exact add_nonneg (by positivity) (mul_nonneg (by positivity) (surcharge_nonneg hy q))

theorem grouped_charge (p : Packet X R Y T D Q c W f) (hz : 0 < Z) (hq : q ∈ Q)
    {B : Finset (ℤ × ℤ)} (hb : B ⊆ W) (hs : S ⊆ grid q) (hg : Grouping Y U E Z V ρ q t B S)
    (A : ℕ × ℕ → ℂ) : groupCost q (c q) B S A ≤
      T ^ 4 * q * ∑ j ∈ S, charge Y T U E Z V ρ q (t + point q j) * ‖A j‖ ^ 2 := by
  obtain ⟨h, hd, hfriends, hfit⟩ := hg
  have hq' := p.pos q hq
  have hy := p.norm
  have ht := p.cutoff
  obtain ⟨_, hc, hτ⟩ := p.moduli q hq
  have hτ' : 0 ≤ tau q := by unfold tau; positivity
  have hm (j : ℕ × ℕ) (hj : j ∈ S) : h j ∈ q.divisors := Nat.mem_divisors.mpr ⟨hd j hj, hq'.ne'⟩
  refine (cost_split hq' B S A hd).trans ?_
  rw [← sum_fiberwise_of_maps_to hm, mul_sum, mul_sum]
  refine sum_le_sum fun d hd' => ?_
  have hdq := (Nat.mem_divisors.mp hd').1
  have hdp := Nat.pos_of_mem_divisors hd'
  have hd₀ : 0 < (d : ℝ) := by positivity
  let L := min (B.card : ℝ) (4 * T * (Y / d + 1))
  have hl (i : ℕ × ℕ) (_ : i ∈ grid d) : ((B.filter fun w => admissible d (c q) w i).card : ℝ) ≤ L :=
    le_min (Nat.cast_le.mpr (card_le_card (filter_subset _ _)))
      (admissible_count hy ht (p.norms.mono hb) hdp (hc.of_dvd_right hdq) i)
  have hbound := group_weight hq' hdq hc ((filter_subset _ _).trans hs) (hfriends d hd') A hl
  refine (mul_le_mul_of_nonneg_left hbound hτ').trans ?_
  rw [mul_sum, mul_sum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  obtain ⟨hj, hej⟩ := mem_filter.mp hj
  have hl' : L * d ≤ charge Y T U E Z V ρ q (t + point q j) := by
    unfold charge
    rcases le_or_gt (B.card * (d : ℝ)) (Y / Z) with hu | hu
    · exact le_add_of_le_of_nonneg ((mul_le_mul_of_nonneg_right (min_le_left _ _) hd₀.le).trans hu)
        (mul_nonneg (by positivity) (surcharge_nonneg hy q))
    have hex : d ∈ exceptional U E Z V ρ (t + point q j) q := hej ▸ hfit j hj (by rw [hej]; exact hu)
    apply le_add_of_nonneg_of_le (by positivity)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hd₀.le).trans ?_
    rw [mul_assoc, add_mul, div_mul_cancel₀ _ hd₀.ne', one_mul]
    exact mul_le_mul_of_nonneg_left (surcharge_le hex) (by positivity)
  have hl₀ : 0 ≤ L := le_min (by positivity) (by positivity)
  calc
    _ = tau q ^ 4 * q * (L * d * ‖A j‖ ^ 2) := by ring
    _ ≤ _ := by gcongr

lemma sheet_wings (p : Packet X R Y T D Q c W f) (hq : q ∈ Q) (t : ℝ × ℝ) (i : ℕ × ℕ) :
    sheetWeight q (c q) W (bandKernel X D) t i ≤
      ((wings q W D t).filter fun w => admissible q (c q) w i).card + W.card * (1 / X ^ 16) ^ 2 := by
  refine (weight_near p.size p.width q (c q) (p.normal q hq) t i).trans_eq ?_
  simp only [resonant, wings, filter_filter, and_comm]

def freqWeight (X R Y T U E Z V ρ : ℝ) (W : Finset (ℤ × ℤ)) (q : ℕ) (t : ℝ × ℝ) :=
  2 * T ^ 4 / R * charge Y T U E Z V ρ q t + W.card * (1 / X ^ 16) ^ 2

lemma freqWeight_nonneg (p : Packet X R Y T D Q c W f) (hz : 0 < Z) :
    0 ≤ freqWeight X R Y T U E Z V ρ W q t := by
  have := p.radius
  exact add_nonneg (mul_nonneg (by positivity) (charge_nonneg p.norm p.cutoff hz)) (by positivity)

theorem sheet_charge (p : Packet X R Y T D Q c W f) (hz : 0 < Z) (hq : q ∈ Q)
    (hs : S ⊆ grid q) (hg : Grouping Y U E Z V ρ q t (wings q W D t) S) (A : ℕ × ℕ → ℂ)
    (ha : ∀ j ∈ grid q, j ∉ S → A j = 0) :
    ∑ i ∈ grid q, sheetWeight q (c q) W (bandKernel X D) t i * ‖sheetDFT q A i‖ ^ 2 ≤
      (q : ℝ) ^ 2 * ∑ j ∈ grid q, freqWeight X R Y T U E Z V ρ W q (t + point q j) * ‖A j‖ ^ 2 := by
  have hr := p.radius
  have hq' := p.pos q hq
  have he (i : ℕ × ℕ) : sheetDFT q A i = groupDFT q S A i :=
    (sum_subset hs (fun j hj hj' => by rw [ha j hj hj', zero_mul])).symm
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (sheet_wings p hq t i)
    (sq_nonneg (‖sheetDFT q A i‖))).trans ?_
  simp only [freqWeight, add_mul, sum_add_distrib, ← mul_sum, sheet_parseval hq']
  rw [mul_add, mul_left_comm ((q : ℝ) ^ 2) ((W.card : ℝ) * _)]
  apply add_le_add_left
  simp_rw [he]
  refine (grouped_charge p hz hq (filter_subset _ _) hs hg A).trans ?_
  conv_rhs => simp only [mul_assoc (2 * T ^ 4 / R), ← mul_sum]; rw [← mul_assoc]
  have hc (j : ℕ × ℕ) (_ : j ∈ grid q) (_ : j ∉ S) : charge Y T U E Z V ρ q (t + point q j) * ‖A j‖ ^ 2 ≥ 0 :=
    mul_nonneg (charge_nonneg p.norm p.cutoff hz) (sq_nonneg _)
  refine mul_le_mul ?_ (sum_le_sum_of_subset_of_nonneg hs hc) (sum_nonneg fun _ _ =>
    mul_nonneg (charge_nonneg p.norm p.cutoff hz) (sq_nonneg _)) (by positivity)
  rw [← mul_div_assoc, le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left (p.moduli q hq).1.1 (by positivity : 0 ≤ T ^ 4 * q)]

def freqMinor (X R Y T U E F Z : ℝ) (W : Finset (ℤ × ℤ)) :=
  2 * T ^ 4 * (Y / Z + 4 * T * crowdLoss X R Y U E F Z) + R * (W.card * (1 / X ^ 16) ^ 2)

lemma freq_sum (p : Packet X R Y T D Q c W f) (b : Crowd R U E F Z) (hR : R ≤ X) (t : ℝ × ℝ) :
    ∑ q ∈ Q, freqWeight X R Y T U E Z V ρ W q t ≤ freqMinor X R Y T U E F Z W +
      (if t ∈ diskCover V ρ then 8 * T ^ 5 * Y else 0) := by
  have hr := p.radius
  have hy := p.norm
  have ht := p.cutoff
  have hz := b.saving
  have hs := surcharge_sum (V := V) (ρ := ρ) b p.size hR hy
    (fun q hq => ⟨p.pos q hq, (p.moduli q hq).1.2⟩) p.card t
  simp only [freqWeight, charge, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [mul_left_comm (W.card : ℝ) (Q.card : ℝ)]
  have hc := mul_le_mul_of_nonneg_right p.card (by positivity : 0 ≤ Y / Z)
  have he := mul_le_mul_of_nonneg_right p.card (by positivity : 0 ≤ W.card * (1 / X ^ 16) ^ 2)
  refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hc
    (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 4 * T))) (by positivity : 0 ≤ 2 * T ^ 4 / R)) he).trans_eq ?_
  unfold freqMinor; split <;> field_simp <;> ring

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
