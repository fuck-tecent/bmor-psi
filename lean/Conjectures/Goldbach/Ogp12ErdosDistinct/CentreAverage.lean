import Conjectures.Goldbach.Ogp12ErdosDistinct.CentreCount

namespace Conjectures.Goldbach.Ogp12ErdosDistinct_fi

open Finset
open scoped Classical
noncomputable section

variable {X R Y U E F Z V ρ : ℝ} {t : ℝ × ℝ} {Q : Finset ℕ}

lemma divisor_average {h : ℕ → ℕ} {u : ℕ} (hr : 0 ≤ R) (hu : 0 < u)
    (hq : ∀ q ∈ Q, 0 < q ∧ (q : ℝ) ≤ R) (hd : ∀ q ∈ Q, h q ∣ u ∧ h q ∣ q) :
    ∑ q ∈ Q, (h q : ℝ) ≤ R * tau u := by
  have hm (q : ℕ) (hq' : q ∈ Q) : h q ∈ u.divisors := Nat.mem_divisors.mpr ⟨(hd q hq').1, hu.ne'⟩
  rw [← sum_fiberwise_of_maps_to hm, tau, mul_comm, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun d hd' => ?_
  let S := Q.filter fun q => h q = d
  have hp : 0 < d := Nat.pos_of_mem_divisors hd'
  have he (q : ℕ) (hs : q ∈ S) : q / d * d = q := by
    obtain ⟨hq', he⟩ := mem_filter.mp hs
    exact Nat.div_mul_cancel (he ▸ (hd q hq').2)
  have hc : S.card ≤ ⌊R⌋₊ / d := by
    rw [← Nat.add_sub_cancel (⌊R⌋₊ / d) 1, ← Nat.card_Icc]
    refine card_le_card_of_injOn (fun q => q / d) ?_ (fun a ha b hb hab => ?_)
    · intro q hs
      obtain ⟨ha, hb⟩ := hq q (mem_filter.mp hs).1
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd ha (by rw [← he q hs]; exact dvd_mul_left _ _)) hp,
        Nat.div_le_div_right (Nat.le_floor hb)⟩
    · rw [← he a ha, ← he b hb]; exact congrArg (· * d) hab
  calc
    _ = ∑ _q ∈ S, (d : ℝ) := sum_congr rfl fun q hs => by rw [(mem_filter.mp hs).2]
    _ ≤ R := by
      rw [sum_const, nsmul_eq_mul, ← Nat.cast_mul]
      exact (Nat.cast_le.mpr ((Nat.le_div_iff_mul_le hp).mp hc)).trans (Nat.floor_le hr)

def exceptional (U E Z V ρ : ℝ) (t : ℝ × ℝ) (q : ℕ) :=
  q.divisors.filter fun h : ℕ => ∃ a : ℝ × ℝ, NearCentre t U (E * h) a ∧ h ∣ orderPoint a ∧
    (t ∈ diskCover V ρ ∨ Z * tau (orderPoint a) ≤ h)

def surcharge (Y U E Z V ρ : ℝ) (q : ℕ) (t : ℝ × ℝ) :=
  let S := exceptional U E Z V ρ t q
  if S.Nonempty then Y + (S.sup id : ℕ) else (0 : ℝ)

lemma surcharge_nonneg (hy : 0 ≤ Y) (q : ℕ) : 0 ≤ surcharge Y U E Z V ρ q t := by
  unfold surcharge; dsimp only; split <;> positivity

lemma surcharge_le {q h : ℕ} (hh : h ∈ exceptional U E Z V ρ t q) :
    Y + (h : ℝ) ≤ surcharge Y U E Z V ρ q t := by
  simp only [surcharge, ite_eq_left (show (exceptional U E Z V ρ t q).Nonempty from ⟨h, hh⟩)]
  exact add_le_add_right (Nat.cast_le.mpr (le_sup (f := id) hh)) _

structure Crowd (R U E F Z : ℝ) : Prop where
  radius : 0 < R
  order : 0 ≤ U
  error : 0 ≤ E
  divisors : 0 ≤ F
  saving : 0 < Z
  plane : 6 * U * (E * R) ^ 2 < 1
  bound : ∀ u : ℕ, 0 < u → (u : ℝ) ≤ U → tau u ≤ F

def crowdRate (U E F Z : ℝ) := 1 / Z + 8 * U * E * F

def crowdLoss (X R Y U E F Z : ℝ) := Y * crowdRate U E F Z * (1 + Real.log X) + (4 * U * (E * R) + 1) * F

lemma Crowd.rate (b : Crowd R U E F Z) : 0 ≤ crowdRate U E F Z := by
  have := b.order; have := b.error; have := b.divisors; have := b.saving
  unfold crowdRate; positivity

lemma crowd_card (b : Crowd R U E F Z) (hx : 1 ≤ X) (hR : R ≤ X)
    (hq : ∀ q ∈ Q, 0 < q ∧ (q : ℝ) ≤ R) (hc : (Q.card : ℝ) ≤ R)
    {h : ℕ → ℕ} {a : ℕ → ℝ × ℝ} (hd : ∀ q ∈ Q, h q ∣ q ∧ h q ∣ orderPoint (a q))
    (hn : ∀ q ∈ Q, NearCentre t U (E * h q) (a q))
    (hs : ∀ q ∈ Q, Z * tau (orderPoint (a q)) ≤ h q) :
    (Q.card : ℝ) ≤ R * crowdRate U E F Z * (1 + Real.log X) := by
  have hr := b.radius
  have hu := b.order
  have he := b.error
  have hf := b.divisors
  have hz := b.saving
  have hp := b.rate
  let fiber := fun s => Q.filter fun q => a q = s
  let dist := fun s => (orderPoint s : ℝ) * displacement t s
  have haux (S : Finset (ℝ × ℝ)) (hsub : S ⊆ Q.image a) :
      ∑ s ∈ S, ((fiber s).card : ℝ) ≤ R * crowdRate U E F Z * ∑ n ∈ Icc 1 S.card, 1 / (n : ℝ) := by
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rcases S.eq_empty_or_nonempty with rfl | hne
      · simp
      obtain ⟨s, hmem, hmax⟩ := exists_max_image S dist hne
      have hnum := card_pos.mpr hne
      obtain ⟨q, hq', rfl⟩ := mem_image.mp (hsub hmem)
      have hn' := hn q hq'
      have hpos := hn'.1
      have hτ := b.bound _ hpos hn'.2.2.1
      have havg : ∑ r ∈ fiber (a q), (h r : ℝ) ≤ R * tau (orderPoint (a q)) := by
        apply divisor_average hr.le hpos (fun r hr' => hq r (mem_filter.mp hr').1)
        intro r hr'
        obtain ⟨hr', heq⟩ := mem_filter.mp hr'
        rw [← heq]; exact (hd r hr').symm
      have hlocal (r : ℕ) (hr' : r ∈ fiber (a q)) :
          tau (orderPoint (a q)) * S.card ≤ crowdRate U E F Z * h r := by
        obtain ⟨hr', heq⟩ := mem_filter.mp hr'
        have hτ₀ : 0 ≤ tau (orderPoint (a q)) := by unfold tau; positivity
        have hs' := hs r hr'
        rw [heq] at hs'
        unfold crowdRate; rw [add_mul]
        by_cases hsmall : S.card ≤ 1
        · rw [show S.card = 1 by omega, Nat.cast_one, mul_one]
          apply le_add_of_le_of_nonneg _ (by positivity)
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hz, mul_comm]; exact hs'
        have hd' : (h r : ℝ) ≤ R := (Nat.cast_le.mpr (Nat.le_of_dvd (hq r hr').1 (hd r hr').1)).trans (hq r hr').2
        have hcount : (S.card : ℝ) ≤ 4 * U * (E * h r) + 1 := by
          apply centre_count hu (by positivity) (lt_of_le_of_lt (by gcongr) b.plane)
          intro z hz'
          obtain ⟨p, hpm, rfl⟩ := mem_image.mp (hsub hz')
          have hm := hn p hpm
          refine ⟨hm.1, hm.2.1, hm.2.2.1, (hmax _ hz').trans ?_⟩
          rw [← heq]; exact (hn r hr').2.2.2
        have htwo : 2 ≤ (S.card : ℝ) := by exact_mod_cast (show 2 ≤ S.card by omega)
        apply le_add_of_nonneg_of_le (by positivity)
        calc
          _ ≤ F * (8 * U * (E * h r)) := mul_le_mul hτ (by linarith) (by positivity) hf
          _ = _ := by ring
      have hbound : ((fiber (a q)).card : ℝ) ≤ R * crowdRate U E F Z * (1 / (S.card : ℝ)) := by
        have ht : 0 < tau (orderPoint (a q)) := lt_of_lt_of_le zero_lt_one (one_le_tau hpos)
        have hsum := sum_le_sum hlocal
        rw [sum_const, nsmul_eq_mul, ← mul_sum] at hsum
        replace hsum := hsum.trans (mul_le_mul_of_nonneg_left havg hp)
        rw [← mul_div_assoc, mul_one, le_div_iff₀ (by positivity)]
        apply (mul_le_mul_iff_left₀ ht).mp; linarith only [hsum]
      have hi := ih _ (erase_ssubset hmem) ((erase_subset _ _).trans hsub)
      rw [← sum_erase_add _ _ hmem]
      have hcard : (S.erase (a q)).card + 1 = S.card := by rw [card_erase_of_mem hmem]; omega
      conv_rhs => rw [← hcard, sum_Icc_succ_top (by omega), hcard, mul_add]
      exact add_le_add hi hbound
  have hm : Set.MapsTo a Q (Q.image a) := fun q hq' => mem_image_of_mem _ hq'
  have hs' : ((Q.image a).card : ℝ) ≤ X := (Nat.cast_le.mpr card_image_le).trans (hc.trans hR)
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  refine (haux _ Subset.rfl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rcases (Q.image a).card.eq_zero_or_pos with hzero | hpos
  · simp [hzero]; linarith [Real.log_nonneg hx]
  refine le_trans ?_ (add_le_add_right (Real.log_le_log (by positivity) hs') 1)
  simpa using harmonic_majorant hpos 0

theorem surcharge_sum (b : Crowd R U E F Z) (hx : 1 ≤ X) (hR : R ≤ X) (hy : 0 ≤ Y)
    (hq : ∀ q ∈ Q, 0 < q ∧ (q : ℝ) ≤ R) (hc : (Q.card : ℝ) ≤ R) (t : ℝ × ℝ) :
    ∑ q ∈ Q, surcharge Y U E Z V ρ q t ≤
      R * (crowdLoss X R Y U E F Z + if t ∈ diskCover V ρ then Y else 0) := by
  let S := Q.filter fun q => (exceptional U E Z V ρ t q).Nonempty
  let h := fun q => (exceptional U E Z V ρ t q).sup id
  have hm (q : ℕ) (hs : q ∈ S) : h q ∈ exceptional U E Z V ρ t q := by
    obtain ⟨d, hd, he⟩ := exists_mem_eq_sup _ (mem_filter.mp hs).2 id
    exact (show h q = d from he).symm ▸ hd
  have hq' (q : ℕ) (hs : q ∈ S) := hq q (mem_filter.mp hs).1
  have hc' : (S.card : ℝ) ≤ R := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans hc
  choose! a hn hd hs using fun q hq'' => (mem_filter.mp (hm q hq'')).2
  have hd' (q : ℕ) (hs : q ∈ S) : h q ∣ q := (Nat.mem_divisors.mp (mem_filter.mp (hm q hs)).1).1
  have hr := b.radius
  have hu := b.order
  have he := b.error
  have hf := b.divisors
  have hp := b.rate
  have hl := Real.log_nonneg hx
  have hcs : (S.card : ℝ) ≤ R * crowdRate U E F Z * (1 + Real.log X) +
      (if t ∈ diskCover V ρ then R else 0) := by
    split
    · exact le_add_of_nonneg_of_le (by positivity) hc'
    next ht =>
      rw [add_zero]
      exact crowd_card b hx hR hq' hc' (fun q hq => ⟨hd' q hq, hd q hq⟩) hn
        (fun q hq => (hs q hq).resolve_left ht)
  have ha : ((S.image a).card : ℝ) ≤ 4 * U * (E * R) + 1 := by
    apply centre_count hu (by positivity) b.plane
    intro s hs'
    obtain ⟨q, hq'', rfl⟩ := mem_image.mp hs'
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hn q hq''
    exact ⟨h₁, h₂, h₃, h₄.trans (mul_le_mul_of_nonneg_left ((Nat.cast_le.mpr
      (Nat.le_of_dvd (hq' q hq'').1 (hd' q hq''))).trans (hq' q hq'').2) he)⟩
  have hh : ∑ q ∈ S, (h q : ℝ) ≤ (4 * U * (E * R) + 1) * (R * F) := by
    have hmap (q : ℕ) (hq : q ∈ S) : a q ∈ S.image a := mem_image_of_mem _ hq
    rw [← sum_fiberwise_of_maps_to hmap]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right ha (by positivity))
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun s hs' => ?_
    obtain ⟨q, hq'', rfl⟩ := mem_image.mp hs'
    have hn' := hn q hq''
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (b.bound _ hn'.1 hn'.2.2.1) hr.le)
    refine divisor_average hr.le hn'.1 (fun r hr' => hq' r (mem_filter.mp hr').1) ?_
    intro r hr'
    obtain ⟨hr', heq⟩ := mem_filter.mp hr'
    rw [← heq]; exact ⟨hd r hr', hd' r hr'⟩
  calc
    _ = ∑ q ∈ S, (Y + (h q : ℝ)) := by rw [show S = _ from rfl, sum_filter]; rfl
    _ = S.card * Y + ∑ q ∈ S, (h q : ℝ) := by rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      refine (add_le_add (mul_le_mul_of_nonneg_right hcs hy) hh).trans_eq ?_
      unfold crowdLoss; split <;> ring

end
end Conjectures.Goldbach.Ogp12ErdosDistinct_fi
