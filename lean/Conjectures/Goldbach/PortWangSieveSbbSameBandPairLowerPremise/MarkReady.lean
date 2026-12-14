import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkFourier
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Packet
import Conjectures.Goldbach.WeakChenLi2026S2SieveLower.CutReady
import Conjectures.Goldbach.PortWangSieveSbbSameBandPairLowerPremise.MarkCombine

/- MarkCap -/
section

/-! Coefficient bounds for the two marked layers. The sieve support calculation
uses the signed indicator of PortWangSieveS1BaseCountLowerPremise/SieveLayers.lean
(Goldbach-Proofs 535756d182695a46dcc52db63def774131db933d, Apache-2.0). -/

open Finset WangSieve Dyadic2k.RI
open WangS1.Split (Bounded Length liftSeed)
open Wang2.Pack (Small Capped Weight mul_item)
open scoped Classical
noncomputable section
namespace BB.Mark

variable {k D N n : ℕ} {s t : ℝ} {A B P : Finset ℕ} {seed : ArithmeticFunction ℝ}
  {u : Bool}

private lemma sift_data (h : sift u k D s t P n ≠ 0) :
    (large k s t n ↔ u = true) ∧ rosserPermitted P D false n := by
  change (if large k s t n ↔ u = true then
    Wang2.Sort.outer (Fee.pass s t) false k D P n else 0) ≠ 0 at h
  split at h
  · refine ⟨by assumption, ?_⟩
    change Wang2.Cut.weight (Wang2.Sort.allow k (Fee.pass s t)) P D n ≠ 0 at h
    have h' := (Wang2.Cut.weight_ne h).2
    change mainRosser P D false n ≠ 0 at h'
    by_contra hh
    exact h' (by rw [rosser_signed_indicator, ite_eq_right hh])
  · exact (h rfl).elim

private lemma sift_sup (hp : ∀ p ∈ P, Nat.Prime p) :
    HasPrimeSupport P (sift u k D s t P) := by
  intro n hn
  obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp (sift_data hn).2.1
  have h := Nat.primeFactors_mono hd hne
  rwa [Nat.primeFactors_prod hp] at h

private lemma sift_size : Small 0 (sift u k D s t P) := by
  intro n
  rw [pow_zero]
  change |if large k s t n ↔ u = true then
    Wang2.Sort.outer (Fee.pass s t) false k D P n else 0| ≤ 1
  split
  · exact Wang2.Cut.weight_abs_le_one (Wang2.Sort.allow k (Fee.pass s t)) P D n
  · simp

private lemma tag_mem_one (hn : tags A n ≠ 0) : n ∈ A ∧ tags A n = 1 := by
  rw [tags, arith_sum_apply] at hn ⊢
  obtain ⟨p,hp,h⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [WangSieve.mark_apply] at h
  split at h
  · obtain ⟨rfl,hne⟩ : n = p ∧ n ≠ 0 := by assumption
    refine ⟨hp, ?_⟩
    rw [sum_eq_single_of_mem n hp]
    · simp [WangSieve.mark_apply, hne]
    · intro q _ hq
      simp [WangSieve.mark_apply, Ne.symm hq]
  · exact (h rfl).elim

/-- Dividing off a prime from a disjoint set has at most one nonzero contribution. -/
private lemma single_tag {g : Weight} (hp : ∀ p ∈ A, Nat.Prime p)
    (avoid : ∀ p ∈ A, ∀ d, g d ≠ 0 → ¬p ∣ d) (hg : Small 0 g) :
    Small 0 (tags A * g) := by
  intro m
  by_cases hn : (tags A * g) m = 0
  · simp [hn]
  have hpos := Wang2.Pack.pos hn
  obtain ⟨p,d,rfl,hp',hd⟩ := mul_item hn
  have hmem := tag_mem_one hp'
  have hprime := hp p hmem.1
  rw [ArithmeticFunction.mul_apply, sum_eq_single_of_mem (p,d)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,hpos.ne'⟩)]
  · change |tags A p * g d| ≤ _
    simpa only [hmem.2,one_mul,pow_zero] using hg d
  · rintro ⟨q,e⟩ hqe hne
    change tags A q * g e = 0
    by_contra h
    have he := right_ne_zero_of_mul h
    have hq := (tag_mem_one (left_ne_zero_of_mul h)).1
    have hmul : q*e = p*d := (Nat.mem_divisorsAntidiagonal.mp hqe).1
    have hdvd : p ∣ q*e := hmul.symm ▸ dvd_mul_right _ _
    have hpq := (hprime.dvd_mul.mp hdvd).resolve_right (avoid p hmem.1 e he)
    have heq := (Nat.prime_dvd_prime_iff_eq hprime (hp q hq)).mp hpq
    subst q
    exact hne (Prod.ext rfl (Nat.eq_of_mul_eq_mul_left hprime.pos hmul))

private lemma sift_avoids (hp : ∀ p ∈ P, Nat.Prime p) {p : ℕ} (hp' : p.Prime)
    (h : p ∉ P) (hn : sift u k D s t P n ≠ 0) : ¬p ∣ n :=
  fun hd => h (sift_sup hp n hn (Nat.mem_primeFactors.mpr
    ⟨hp',hd,(Wang2.Pack.pos hn).ne'⟩))

theorem line_small (f : Data k D s t A B P) (u : Bool)
    (hs : Bounded 0 (liftSeed seed)) :
    Wang2.Pack.Small 1 (line u k D s t A B P seed) := by
  have hseed : Small 0 seed := by
    intro n
    have hi := hs n
    change ‖(seed n : ℂ)‖ ≤ _ at hi
    simpa using hi
  unfold line
  rw [mul_assoc (tags A)]
  apply hseed.times (J := 0)
  refine single_tag (fun p h => (f.left p h).1) ?_
    (single_tag (fun q h => (f.right q h).1) ?_ sift_size)
  · intro p hp n hn hpd
    have hprime := (f.left p hp).1
    obtain ⟨q,d,rfl,hq,hd⟩ := mul_item hn
    have hq' := (tag_mem_one hq).1
    rcases hprime.dvd_mul.mp hpd with he|he
    · have hpq := (Nat.prime_dvd_prime_iff_eq hprime (f.right q hq').1).mp he
      exact disjoint_left.mp f.ab hp (hpq.symm ▸ hq')
    · exact sift_avoids f.f.prime hprime (disjoint_left.mp f.ap hp) hd he
  · intro q hq n hn
    exact sift_avoids f.f.prime (f.right q hq).1 (disjoint_left.mp f.bp hq) hn

theorem line_unit (f : Data k D s t A B P) (u : Bool)
    (hs : Wang2.Pack.Unit N seed)
    (hc : ∀ p ∈ A ∪ B ∪ P, ¬p ∣ N) :
    Wang2.Pack.Unit N (line u k D s t A B P seed) := by
  refine hs.times (Wang2.Pack.Unit.times (Wang2.Pack.Unit.times ?_ ?_) ?_)
  · intro p hp
    have h := (tag_mem_one hp).1
    exact ((f.left p h).1.coprime_iff_not_dvd.mpr
      (hc p (mem_union_left _ (mem_union_left _ h)))).symm
  · intro p hp
    have h := (tag_mem_one hp).1
    exact ((f.right p h).1.coprime_iff_not_dvd.mpr
      (hc p (mem_union_left _ (mem_union_right _ h)))).symm
  · intro n hn
    exact prime_support_coprime (fun p h => hc p (mem_union_right _ h))
      (sift_sup f.f.prime) hn

theorem line_eq (k D : ℕ) (s t : ℝ) (A B P : Finset ℕ) (seed : ArithmeticFunction ℝ) :
    line true k D s t A B P seed + line false k D s t A B P seed =
      seed * ((tags A * tags B) * Wang2.Sort.outer (Fee.pass s t) false k D P) := by
  rw [line,line,← mul_add,← mul_add]
  congr 2
  ext d
  rw [add_apply]
  by_cases hd : large k s t d <;> simp [sift, hd]

private lemma cap_tags (hk : 0 < k) {a : ℝ}
    (hA : ∀ p ∈ A, p.Prime ∧ (p : ℝ) ≤ (2^k:ℝ)^(0.201:ℝ) ∧ up k p = a)
    (hn : tags A n ≠ 0) : (n:ℝ) ≤ (2^k:ℝ)^a := by
  obtain ⟨_,hn',rfl⟩ := hA n (tag_mem_one hn).1
  rw [show (0.201:ℝ) = 201/1000 by norm_num] at hn'
  unfold up
  exact (JointTenth.Sort.bin_covers hk hn').trans
    (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
      (le_add_of_nonneg_right (by positivity)))

private lemma line_cap_of (f : Data k D s t A B P) (hk : 0 < k)
    (hl : Length k (1/100000) (liftSeed seed)) {a b : ℝ}
    (hcap : ∀ d, sift u k D s t P d ≠ 0 → (d:ℝ) ≤ (2^k:ℝ)^a)
    (hab : 1/100000 + (s+t+a) ≤ b) :
    Capped (2^k) b (line u k D s t A B P seed) := by
  intro n hn
  unfold line at hn
  obtain ⟨z,m,rfl,hz,hm⟩ := mul_item hn
  obtain ⟨y,d,rfl,hy,hd⟩ := mul_item hm
  obtain ⟨p,q,rfl,hp,hq⟩ := mul_item hy
  have hz' := hl z (by simpa [liftSeed] using hz)
  refine ⟨by positivity, ?_⟩
  push_cast
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hab)
  have hpos : (0:ℝ) < 2^k := by positivity
  rw [Real.rpow_add hpos,Real.rpow_add hpos,Real.rpow_add hpos]
  gcongr
  · exact cap_tags hk f.left hp
  · exact cap_tags hk f.right hq
  · exact hcap d hd

theorem line_capped (f : Data k D s t A B P) (u : Bool) (hk : 0 < k)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Wang2.Pack.Capped (2^k) 0.595 (line u k D s t A B P seed) := by
  apply line_cap_of f hk hl (a := 0.59495 - s - t - 1/100000)
  · intro d hd
    have hd' : (d : ℝ) < D := Nat.cast_lt.mpr (sift_data hd).2.2.1
    exact hd'.le.trans f.f.cost
  · linarith

theorem line_low_capped (f : Data k D s t A B P) (hk : 0 < k)
    (hl : Length k (1/100000) (liftSeed seed)) :
    Wang2.Pack.Capped (2^k) 0.49501 (line false k D s t A B P seed) := by
  apply line_cap_of f hk hl (a := 0.495 - s - t)
  · intro d hd
    have he := sift_data hd
    have hs : ¬large k s t d := fun h => Bool.false_ne_true (he.1.mp h)
    have hsum : ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p ≤ 0.495 - s - t := by
      change ¬0.495 ≤ s + t + ∑ p ∈ d.primeFactors, Wang2.Sort.bin k p at hs
      linarith
    have hsq := Nat.squarefree_prod_primeFactors (∏ p ∈ P, p)
    rw [Nat.primeFactors_prod f.f.prime] at hsq
    have hprod := Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd
      (Nat.mem_divisors.mp he.2.1).1)
    have hpos : (0:ℝ) < 2^k := by positivity
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) hsum)
    rw [Real.rpow_sum_of_pos hpos]
    nth_rw 1 [← hprod]
    push_cast
    refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) ?_
    intro p hp
    exact JointTenth.Sort.bin_covers hk ((f.f.cap p (sift_sup f.f.prime d hd hp)).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by norm_num)))
  · linarith

end BB.Mark
end

end

/- MarkData -/
section

/-! Dyadic frame and exclusion of small primes, adapted from
WeakChenLi2026S2SieveLower/CutReady.lean at goldbach-proofs
af9cab63c3166acd61386b8627e2019becb05e4d (Apache-2.0), itself based on
logtrusoul's RoughSemiprimeJointTenth/SieveWeights.lean at
535756d182695a46dcc52db63def774131db933d (Apache-2.0). -/

open Finset Filter WangSieve Dyadic2k.RI Goldbach.Dyadic2k.HighModulus
open WangS1.Split (block_half rough_cut)
namespace BB.Mark
variable {k N : ℕ} {s t η : ℝ}

private lemma band_cap (hu : N ≤ 2^k) {p : ℕ} (hp : p ∈ band η (9/100) N) :
    (p:ℝ) ≤ (2^k:ℝ)^(0.09:ℝ) := by
  rw [show (0.09:ℝ) = 9/100 by norm_num]
  exact (band_mem.mp hp).2.2.2.2.trans
    (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num))

private lemma frame (hn : 2 ≤ N) (hu : N ≤ 2^k) (hlo : 0.155 ≤ s)
    (hst : s ≤ t) (hhi : t ≤ 0.19532) (hd : 2 ≤ ⌊(N:ℝ)^(0.2:ℝ)⌋₊) :
    Wang2.Sort.Frame (0.59495-s-t) k ⌊(N:ℝ)^(0.59490-s-t)⌋₊ (band η (9/100) N) := by
  have hm : (N:ℝ) ≤ (2:ℝ)^k := by exact_mod_cast hu
  have ht : (1:ℝ) ≤ (2:ℝ)^k := one_le_pow₀ (by norm_num)
  have hD : (⌊(N:ℝ)^(0.59490-s-t)⌋₊:ℝ) ≤ (2^k:ℝ)^(0.59490-s-t) :=
    (Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(0.59490-s-t))).trans
      (Real.rpow_le_rpow (by positivity) hm (by linarith))
  have hs {a : ℝ} (ha : a ≤ 1) : (2^k:ℝ)^a ≤ ((2^k : ℕ) : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le ht ha).trans_eq (by simp)
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact ⟨hd.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le h1 (by linarith))),
    hD.trans (Real.rpow_le_rpow_of_exponent_le ht (by linarith)),
    Nat.cast_le.mp (hD.trans (hs (by linarith))),fun _ h => (band_mem.mp h).1,
    fun _ h => (band_cap hu h).trans (Real.rpow_le_rpow_of_exponent_le ht (by norm_num)),
    fun _ h => Nat.cast_le.mp ((band_cap hu h).trans (hs (by norm_num)))⟩

private lemma separated {C : Finset ℕ} (hn : 2 ≤ N)
    (hC : ∀ p ∈ C, p ∈ WangS4.marks N (31/200) (25/128)) :
    Disjoint C (band η (9/100) N) := by
  refine disjoint_left.mpr fun p hp hp' => ?_
  have h1 : (1:ℝ) < N := by exact_mod_cast hn
  have hh := Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num : (9/100:ℝ) < 31/200)
  exact (not_le_of_gt hh) ((WangS4.mem_marks.mp (hC p hp)).2.2.2.2.1.trans
    (band_mem.mp hp').2.2.2.2)

theorem data_eventually (hη : 0 < η) (hη' : η ≤ 1/10^10) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N → 2^k ≤ 2*N → N ≤ 2^k →
      ∀ (s t : ℝ) (A B : Finset ℕ),
      0.155 ≤ s → s ≤ t → t ≤ 0.19532 →
      (∀ p ∈ A, p ∈ WangS4.marks N (31/200) (25/128) ∧ up k p = s) →
      (∀ p ∈ B, p ∈ WangS4.marks N (31/200) (25/128) ∧ up k p = t) →
      Disjoint A B →
      Data k ⌊(N:ℝ)^(0.59490-s-t)⌋₊ s t A B (band η (9/100) N) := by
  have hd := (floor_power_tendsto (by norm_num : (0:ℝ) < 0.2)).eventually_ge_atTop 2
  filter_upwards [rough_cut (half_pos hη),eventually_on_block hd] with
    k hr hd' N hn hl hu s t A B hs hst ht hA hB hab
  have hN : (1:ℝ) < N := by exact_mod_cast hn
  have hmark (p : ℕ) (hp : p ∈ WangS4.marks N (31/200) (25/128)) : (N:ℝ)^η < p :=
    (Real.rpow_lt_rpow_of_exponent_lt hN (by linarith : η < 31/200)).trans_le
      (WangS4.mem_marks.mp hp).2.2.2.2.1
  have hc (p : ℕ) (hp : p ∈ WangS4.marks N (31/200) (25/128)) :
      (p:ℝ) ≤ (2^k:ℝ)^(0.201:ℝ) := by
    rw [show (0.201:ℝ) = 201/1000 by norm_num]
    exact mark_cap hn hu hp
  refine ⟨frame hn hu hs hst ht (hd' N hl),fun _ hp => band_cap hu hp,?_,hs,hst,ht,
    fun p hp => ⟨(WangS4.mem_marks.mp (hA p hp).1).2.1, hc p (hA p hp).1, (hA p hp).2⟩,
    fun p hp => ⟨(WangS4.mem_marks.mp (hB p hp).1).2.1, hc p (hB p hp).1, (hB p hp).2⟩,
    hab,separated hn (fun p hp => (hA p hp).1),separated hn (fun p hp => (hB p hp).1)⟩
  intro p hp he
  have h : (N:ℝ)^η < p := by
    rcases mem_union.mp hp with hp|hp
    · rcases mem_union.mp hp with hp|hp
      · exact hmark p (hA p hp).1
      · exact hmark p (hB p hp).1
    · exact (band_mem.mp hp).2.2.2.1
  have hx := (block_half hn hl hη.le).trans_lt h
  exact (hr.trans_lt hx).not_ge (Nat.cast_le.mpr (Nat.mem_primesLE.mp he).1)

end BB.Mark

end

/- MarkReady -/
section

/-! Splitting the marked lower sieve into two ranges.
Seed bounds adapted from WeakChenLi2026S2SieveLower/CutReady.lean at
goldbach-proofs af9cab63c3166acd61386b8627e2019becb05e4d (Apache-2.0). -/

open Finset Filter WangSieve Dyadic2k.RI
open WangS1.Split (Bounded Length liftSeed)
namespace BB.Mark

theorem both_ready {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/10^10) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2 ≤ N →
      2^k ≤ 2*N → N ≤ 2^k →
      ∀ (s t : ℝ) (A B : Finset ℕ) (seed : ArithmeticFunction ℝ),
      0.155 ≤ s → s ≤ t → t ≤ 0.19532 →
      (∀ p ∈ A, p ∈ WangS4.marks N (31/200) (25/128) ∧ up k p = s) →
      (∀ p ∈ B, p ∈ WangS4.marks N (31/200) (25/128) ∧ up k p = t) →
      Disjoint A B → WangSieve.Seed η N seed →
      let D := ⌊(N:ℝ)^(0.59490-s-t)⌋₊
      let P := band η (9/100) N
      let whi := line true k D s t A B P seed
      let wlo := line false k D s t A B P seed
      Pack.Ready k N J whi ∧ Wang2.Pack.Unit N wlo ∧ Wang2.Pack.Small 1 wlo ∧
        Wang2.Pack.Capped (2^k) 0.49501 wlo := by
  obtain ⟨J,hJ,hc⟩ := combine η hη
  refine ⟨J,hJ,?_⟩
  filter_upwards [hc,data_eventually hη hη',eventually_gt_atTop 0] with
    k he hd hk N hN hl hu s t A B seed hs hst ht hA hB hab hseed
  have f := hd N hN hl hu s t A B hs hst ht hA hB hab
  have hs₀ : Bounded 0 (liftSeed seed) := by
    intro n
    change ‖(seed n:ℂ)‖ ≤ _
    simpa using hseed.bounded n
  have hsL : Length k (1/100000) (liftSeed seed) := by
    intro n hn
    have hn' : n ≤ smallLevel N := le_of_not_gt (fun h => hn
      (by simp [liftSeed,hseed.support n (by omega)]))
    exact (Nat.cast_le.mpr hn').trans
      ((Nat.floor_le (by positivity : 0 ≤ (N:ℝ)^(1/100000:ℝ))).trans
        (Real.rpow_le_rpow (by positivity) (by exact_mod_cast hu) (by norm_num)))
  have hunit : Wang2.Pack.Unit N seed :=
    fun _ h => prime_support_coprime (fun _ hp => (primeSet_mem.mp hp).2.2.1) hseed.prime h
  have hcp : ∀ p ∈ A ∪ B ∪ band η (9/100) N, ¬ p ∣ N := by
    intro p hp
    rcases mem_union.mp hp with hp|hp
    · rcases mem_union.mp hp with hp|hp
      · exact (WangS4.mem_marks.mp (hA p hp).1).2.2.2.1
      · exact (WangS4.mem_marks.mp (hB p hp).1).2.2.2.1
    · exact (band_mem.mp hp).2.2.1
  exact ⟨he hN hl hu f (fun _ hp => (band_mem.mp hp).2.2.2.1.le) hseed
    (line_unit f true hunit hcp) (line_small f true hs₀) (line_capped f true hk hsL),
    line_unit f false hunit hcp,line_small f false hs₀,line_low_capped f hk hsL⟩

end BB.Mark

end
