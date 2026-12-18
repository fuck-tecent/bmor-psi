import Conjectures.BenGreen.PyjamaDouble.Part002

open scoped Classical
open Green41 (pyjamaSet coveringCopies minCopies)
















namespace OMA.Port25

open Complex ComplexConjugate


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gP : GaussianInt := ⟨1, 2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gPb : GaussianInt := ⟨1, -2⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gQ : GaussianInt := ⟨2, 3⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gQb : GaussianInt := ⟨2, -3⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_gP : gP.norm = 5 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_gPb : gPb.norm = 5 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_gQ : gQ.norm = 13 := by decide
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_gQb : gQb.norm = 13 := by decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_toComplex (x : GaussianInt) : ‖(x : ℂ)‖ = Real.sqrt (x.norm : ℝ) := by
  rw [Complex.norm_def, GaussianInt.intCast_real_norm]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_dvd_norm {x y : GaussianInt} (h : x ∣ y) : x.norm ∣ y.norm := by
  obtain ⟨c, rfl⟩ := h
  rw [Zsqrtd.norm_mul]
  exact dvd_mul_right _ _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma irreducible_of_norm_prime {x : GaussianInt} (hx : (x.norm.natAbs).Prime) :
    Irreducible x := by
  constructor
  · intro hu
    rw [← Zsqrtd.norm_eq_one_iff] at hu
    rw [hu] at hx
    exact Nat.not_prime_one hx
  · intro a b hab
    have h := congrArg (fun z : GaussianInt => z.norm.natAbs) hab
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul] at h
    rw [h] at hx
    rcases Nat.prime_mul_iff.mp hx with ⟨_, hb1⟩ | ⟨_, ha1⟩
    · exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb1)
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma prime_gP : Prime gP :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_norm_prime (by rw [norm_gP]; norm_num))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma prime_gQ : Prime gQ :=
  UniqueFactorizationMonoid.irreducible_iff_prime.mp
    (irreducible_of_norm_prime (by rw [norm_gQ]; norm_num))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gP_not_dvd_gPb : ¬ gP ∣ gPb := by
  intro h
  have h2 : gP ∣ gP + gPb := dvd_add (dvd_refl _) h
  have hsum : gP + gPb = 2 := by decide
  rw [hsum] at h2
  have h3 := norm_dvd_norm h2
  have h4 : (2 : GaussianInt).norm = 4 := by decide
  rw [norm_gP, h4] at h3
  norm_num at h3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gP_not_dvd_gQ : ¬ gP ∣ gQ := by
  intro h
  have h3 := norm_dvd_norm h
  rw [norm_gP, norm_gQ] at h3
  norm_num at h3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gP_not_dvd_gQb : ¬ gP ∣ gQb := by
  intro h
  have h3 := norm_dvd_norm h
  rw [norm_gP, norm_gQb] at h3
  norm_num at h3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gQ_not_dvd_gQb : ¬ gQ ∣ gQb := by
  intro h
  have h2 : gQ ∣ gQ + gQb := dvd_add (dvd_refl _) h
  have hsum : gQ + gQb = 4 := by decide
  rw [hsum] at h2
  have h3 := norm_dvd_norm h2
  have h4 : (4 : GaussianInt).norm = 16 := by decide
  rw [norm_gQ, h4] at h3
  norm_num at h3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gQ_not_dvd_gP : ¬ gQ ∣ gP := by
  intro h
  have h3 := norm_dvd_norm h
  rw [norm_gQ, norm_gP] at h3
  norm_num at h3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gQ_not_dvd_gPb : ¬ gQ ∣ gPb := by
  intro h
  have h3 := norm_dvd_norm h
  rw [norm_gQ, norm_gPb] at h3
  norm_num at h3

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma toComplex_ne_zero_of_norm {x : GaussianInt} (hx : x.norm ≠ 0) : (x : ℂ) ≠ 0 := by
  intro h
  apply hx
  rw [GaussianInt.toComplex_eq_zero] at h
  rw [h]
  decide

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gPb_ne_zero : (gPb : ℂ) ≠ 0 := toComplex_ne_zero_of_norm (by rw [norm_gPb]; norm_num)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gQb_ne_zero : (gQb : ℂ) ≠ 0 := toComplex_ne_zero_of_norm (by rw [norm_gQb]; norm_num)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cnorm_gP : ‖(gP : ℂ)‖ = Real.sqrt 5 := by rw [norm_toComplex, norm_gP]; norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cnorm_gPb : ‖(gPb : ℂ)‖ = Real.sqrt 5 := by rw [norm_toComplex, norm_gPb]; norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cnorm_gQ : ‖(gQ : ℂ)‖ = Real.sqrt 13 := by rw [norm_toComplex, norm_gQ]; norm_num
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cnorm_gQb : ‖(gQb : ℂ)‖ = Real.sqrt 13 := by rw [norm_toComplex, norm_gQb]; norm_num


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def θ5 : ℂ := (gP : ℂ) / (gPb : ℂ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def θ13 : ℂ := (gQ : ℂ) / (gQb : ℂ)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
noncomputable def rot (s t : ℕ) : ℂ := θ5 ^ s * θ13 ^ t

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_θ5 : ‖θ5‖ = 1 := by
  rw [θ5, norm_div, cnorm_gP, cnorm_gPb, div_self (by positivity)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_θ13 : ‖θ13‖ = 1 := by
  rw [θ13, norm_div, cnorm_gQ, cnorm_gQb, div_self (by positivity)]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_rot (s t : ℕ) : ‖rot s t‖ = 1 := by
  rw [rot, norm_mul, norm_pow, norm_pow, norm_θ5, norm_θ13, one_pow, one_pow, one_mul]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def vv (K s t : ℕ) : GaussianInt := gP ^ s * gPb ^ (K - s) * gQ ^ t * gQb ^ (K - t)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def gΔ (K : ℕ) : GaussianInt := gPb ^ K * gQb ^ K

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma vv_eq {K s t : ℕ} (hs : s ≤ K) (ht : t ≤ K) :
    (vv K s t : ℂ) = (gΔ K : ℂ) * rot s t := by
  have hPb := gPb_ne_zero
  have hQb := gQb_ne_zero
  simp only [vv, gΔ, rot, θ5, θ13, map_mul, map_pow]
  change (gP : ℂ) ^ s * (gPb : ℂ) ^ (K - s) * (gQ : ℂ) ^ t * (gQb : ℂ) ^ (K - t) =
    (gPb : ℂ) ^ K * (gQb : ℂ) ^ K * (((gP : ℂ) / gPb) ^ s * ((gQ : ℂ) / gQb) ^ t)
  rw [pow_sub₀ _ hPb hs, pow_sub₀ _ hQb ht, div_pow, div_pow]
  field_simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cnorm_gΔ (K : ℕ) : ‖(gΔ K : ℂ)‖ = Real.sqrt 65 ^ K := by
  have h : (gΔ K : ℂ) = (gPb : ℂ) ^ K * (gQb : ℂ) ^ K := by
    simp only [gΔ, map_mul, map_pow]
  rw [h, norm_mul, norm_pow, norm_pow, cnorm_gPb, cnorm_gQb, ← mul_pow,
    ← Real.sqrt_mul (by norm_num)]
  norm_num

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma cnorm_vv {K s t : ℕ} (hs : s ≤ K) (ht : t ≤ K) : ‖(vv K s t : ℂ)‖ = Real.sqrt 65 ^ K := by
  rw [vv_eq hs ht, norm_mul, norm_rot, mul_one, cnorm_gΔ]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma pow_exp_eq {p x y : GaussianInt} (hp : Prime p) {m m' : ℕ} (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (h : p ^ m * x = p ^ m' * y) : m = m' := by
  have hp0 : p ≠ 0 := hp.ne_zero
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · exfalso
    have h' : p ^ m * x = p ^ m * (p ^ (m' - m) * y) := by
      rw [h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hlt.le]
    have hx' := mul_left_cancel₀ (pow_ne_zero m hp0) h'
    apply hx
    rw [hx']
    exact dvd_mul_of_dvd_left (dvd_pow_self p (Nat.sub_ne_zero_of_lt hlt)) y
  · exact heq
  · exfalso
    have h' : p ^ m' * y = p ^ m' * (p ^ (m - m') * x) := by
      rw [← h, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hgt.le]
    have hy' := mul_left_cancel₀ (pow_ne_zero m' hp0) h'
    apply hy
    rw [hy']
    exact dvd_mul_of_dvd_left (dvd_pow_self p (Nat.sub_ne_zero_of_lt hgt)) x

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gP_not_dvd_rest (K s t : ℕ) : ¬ gP ∣ gPb ^ (K - s) * gQ ^ t * gQb ^ (K - t) := by
  intro h
  rcases prime_gP.dvd_or_dvd h with h1 | h1
  · rcases prime_gP.dvd_or_dvd h1 with h2 | h2
    · exact gP_not_dvd_gPb (prime_gP.dvd_of_dvd_pow h2)
    · exact gP_not_dvd_gQ (prime_gP.dvd_of_dvd_pow h2)
  · exact gP_not_dvd_gQb (prime_gP.dvd_of_dvd_pow h1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma gQ_not_dvd_rest (K s t : ℕ) : ¬ gQ ∣ gP ^ s * gPb ^ (K - s) * gQb ^ (K - t) := by
  intro h
  rcases prime_gQ.dvd_or_dvd h with h1 | h1
  · rcases prime_gQ.dvd_or_dvd h1 with h2 | h2
    · exact gQ_not_dvd_gP (prime_gQ.dvd_of_dvd_pow h2)
    · exact gQ_not_dvd_gPb (prime_gQ.dvd_of_dvd_pow h2)
  · exact gQ_not_dvd_gQb (prime_gQ.dvd_of_dvd_pow h1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma vv_inj {K s t s' t' : ℕ} (h : vv K s t = vv K s' t') : s = s' ∧ t = t' := by
  constructor
  · apply pow_exp_eq prime_gP (gP_not_dvd_rest K s t) (gP_not_dvd_rest K s' t')
    have e1 : vv K s t = gP ^ s * (gPb ^ (K - s) * gQ ^ t * gQb ^ (K - t)) := by
      simp only [vv]; ring
    have e2 : vv K s' t' = gP ^ s' * (gPb ^ (K - s') * gQ ^ t' * gQb ^ (K - t')) := by
      simp only [vv]; ring
    rw [← e1, ← e2, h]
  · apply pow_exp_eq prime_gQ (gQ_not_dvd_rest K s t) (gQ_not_dvd_rest K s' t')
    have e1 : vv K s t = gQ ^ t * (gP ^ s * gPb ^ (K - s) * gQb ^ (K - t)) := by
      simp only [vv]; ring
    have e2 : vv K s' t' = gQ ^ t' * (gP ^ s' * gPb ^ (K - s') * gQb ^ (K - t')) := by
      simp only [vv]; ring
    rw [← e1, ← e2, h]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def labels (K : ℕ) : Finset (ℕ × ℕ) := Finset.range (K + 1) ×ˢ Finset.range (K + 1)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma card_labels (K : ℕ) : (labels K).card = (K + 1) ^ 2 := by
  rw [labels, Finset.card_product, Finset.card_range, sq]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma mem_labels {K : ℕ} {x : ℕ × ℕ} : x ∈ labels K ↔ x.1 ≤ K ∧ x.2 ≤ K := by
  simp [labels]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def labelPairs (K : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (labels K ×ˢ labels K).filter (fun p => p.1 ≠ p.2)


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def dd (K : ℕ) (p : (ℕ × ℕ) × (ℕ × ℕ)) : GaussianInt := vv K p.1.1 p.1.2 - vv K p.2.1 p.2.2


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
def commonDen (K : ℕ) : ℕ := ∏ p ∈ labelPairs K, (dd K p).norm.natAbs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma dd_ne_zero {K : ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ labelPairs K) : dd K p ≠ 0 := by
  simp only [labelPairs, Finset.mem_filter] at hp
  intro h
  apply hp.2
  have h' : vv K p.1.1 p.1.2 = vv K p.2.1 p.2.2 := sub_eq_zero.mp h
  obtain ⟨h1, h2⟩ := vv_inj h'
  exact Prod.ext h1 h2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma dd_eq {K : ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ labelPairs K) :
    (dd K p : ℂ) = (gΔ K : ℂ) * (rot p.1.1 p.1.2 - rot p.2.1 p.2.2) := by
  simp only [labelPairs, Finset.mem_filter, Finset.mem_product, mem_labels] at hp
  rw [dd, GaussianInt.toComplex_sub, vv_eq hp.1.1.1 hp.1.1.2, vv_eq hp.1.2.1 hp.1.2.2]
  ring

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma commonDen_pos (K : ℕ) : 0 < commonDen K := by
  apply Finset.prod_pos
  intro p hp
  have h := dd_ne_zero hp
  rw [Int.natAbs_pos]
  exact (GaussianInt.norm_pos).mpr h |>.ne'


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma commonDen_div {K : ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ labelPairs K) :
    ∃ c : GaussianInt, (c : ℂ) * (rot p.1.1 p.1.2 - rot p.2.1 p.2.2) = (commonDen K : ℂ) := by
  set d := dd K p
  set n := d.norm.natAbs
  have hn : n ∣ commonDen K := Finset.dvd_prod_of_mem (fun q => (dd K q).norm.natAbs) hp
  refine ⟨((commonDen K / n : ℕ) : GaussianInt) * gΔ K * star d, ?_⟩
  have hd := dd_eq hp
  have hnorm : (d : ℂ) * conj (d : ℂ) = (n : ℂ) := by
    rw [Complex.mul_conj, ← GaussianInt.intCast_real_norm]
    have : (n : ℤ) = d.norm := GaussianInt.abs_natCast_norm d
    rw [← this]
    push_cast
    rfl
  calc _ = ((commonDen K / n : ℕ) : ℂ) * conj (d : ℂ) *
          ((gΔ K : ℂ) * (rot p.1.1 p.1.2 - rot p.2.1 p.2.2)) := by
        simp only [map_mul, map_natCast, GaussianInt.toComplex_star]
        ring
    _ = ((commonDen K / n : ℕ) : ℂ) * ((d : ℂ) * conj (d : ℂ)) := by rw [← hd]; ring
    _ = ((commonDen K / n : ℕ) : ℂ) * (n : ℂ) := by rw [hnorm]
    _ = (commonDen K : ℂ) := by
        rw [← Nat.cast_mul, Nat.div_mul_cancel hn]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma norm_rot_sub_ge {K : ℕ} {p : (ℕ × ℕ) × (ℕ × ℕ)} (hp : p ∈ labelPairs K) :
    1 / Real.sqrt 65 ^ K ≤ ‖rot p.1.1 p.1.2 - rot p.2.1 p.2.2‖ := by
  have hd := dd_eq hp
  have hd1 : 1 ≤ ‖(dd K p : ℂ)‖ := by
    by_contra hlt
    exact dd_ne_zero hp (gaussianInt_eq_zero_of_norm_lt_one (lt_of_not_ge hlt))
  rw [hd, norm_mul, cnorm_gΔ] at hd1
  have hpos : 0 < Real.sqrt 65 ^ K := by positivity
  rw [div_le_iff₀ hpos]
  linarith [mul_comm (Real.sqrt 65 ^ K) ‖rot p.1.1 p.1.2 - rot p.2.1 p.2.2‖]


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
lemma commonDen_le (K : ℕ) : commonDen K ≤ (4 * 65 ^ K) ^ ((K + 1) ^ 4) := by
  have hfac : ∀ p ∈ labelPairs K, (dd K p).norm.natAbs ≤ 4 * 65 ^ K := by
    intro p hp
    have hp' := hp
    simp only [labelPairs, Finset.mem_filter, Finset.mem_product, mem_labels] at hp'
    have h1 := cnorm_vv (K := K) hp'.1.1.1 hp'.1.1.2
    have h2 := cnorm_vv (K := K) hp'.1.2.1 hp'.1.2.2
    have hle : ‖(dd K p : ℂ)‖ ≤ 2 * Real.sqrt 65 ^ K := by
      rw [dd, GaussianInt.toComplex_sub]
      calc _ ≤ ‖(vv K p.1.1 p.1.2 : ℂ)‖ + ‖(vv K p.2.1 p.2.2 : ℂ)‖ := norm_sub_le _ _
        _ = 2 * Real.sqrt 65 ^ K := by rw [h1, h2]; ring
    have hsq : ((dd K p).norm : ℝ) ≤ 4 * 65 ^ K := by
      rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
      have h0 : 0 ≤ ‖(dd K p : ℂ)‖ := norm_nonneg _
      calc ‖(dd K p : ℂ)‖ ^ 2 ≤ (2 * Real.sqrt 65 ^ K) ^ 2 := by gcongr
        _ = 4 * 65 ^ K := by
            rw [mul_pow, ← pow_mul, mul_comm K 2, pow_mul, Real.sq_sqrt (by norm_num)]
            norm_num
    have hnn : 0 ≤ (dd K p).norm := GaussianInt.norm_nonneg _
    have : ((dd K p).norm.natAbs : ℝ) ≤ 4 * 65 ^ K := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonneg (by exact_mod_cast hnn)]
      exact hsq
    exact_mod_cast this
  calc commonDen K ≤ (4 * 65 ^ K) ^ (labelPairs K).card :=
        Finset.prod_le_pow_card _ _ _ hfac
    _ ≤ (4 * 65 ^ K) ^ ((K + 1) ^ 4) := by
        apply Nat.pow_le_pow_right (by positivity)
        calc (labelPairs K).card ≤ (labels K ×ˢ labels K).card := Finset.card_filter_le _ _
          _ = (K + 1) ^ 4 := by rw [Finset.card_product, card_labels]; ring

end OMA.Port25
