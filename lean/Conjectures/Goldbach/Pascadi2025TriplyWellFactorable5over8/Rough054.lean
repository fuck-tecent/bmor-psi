import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough053
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Prime045

-- Fixed-residue adaptation of RoughFinish, RoughSplit, RoughTuples, RoughRows, RoughLayout, RoughDyadic, RoughFactorable.
section SourceRoughFinish

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

theorem eventually_bad_modulus_saving (a J B C A K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, (Z:ℝ) ≤ (log H)^K →
      ∀ S : Finset ℕ, S ⊆ badModuli H Z δ →
      ∀ c w : ℕ → ℝ,
      (∀ d ∈ S, |c d| ≤ tau d^J) →
      (∀ n ∈ Icc 1 H, |w n| ≤ scaleLog H^C*tau n^B) →
      ∑ d ∈ S, |c d| * |∑ n ∈ Icc 1 H, w n * hbKernel a d n| ≤
        (H:ℝ)/(log H)^A := by
  let D := reciprocalBudget J B C A
  let E := A+1+C+2^J
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall : ∀ᶠ H : ℕ in atTop, tau a^B * scaleLog H^E ≤ (H:ℝ)^(37/100:ℝ) := by
    have hb := ((isLittleO_log_rpow_rpow_atTop (E:ℝ) (by norm_num : (0:ℝ) < 37/100)).const_mul_left
      (tau a^B*2^E)).eventuallyLE
    filter_upwards [tendsto_natCast_atTop_atTop.eventually hb,hl.eventually_ge_atTop 1] with H hh hH
    change 1 ≤ log (H:ℝ) at hH
    have hlog : 0 ≤ log (H:ℝ) := zero_le_one.trans hH
    have hconst : 0 ≤ tau a^B*(2:ℝ)^E := mul_nonneg (pow_nonneg (tau_nonneg _) _) (by positivity)
    have hh' : tau a^B*2^E*log (H:ℝ)^E ≤ (H:ℝ)^(37/100:ℝ) := by
      simpa only [Real.rpow_natCast,Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hconst (pow_nonneg hlog _)),
        abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg H) _)] using hh
    calc
      _ ≤ tau a^B*(2*log (H:ℝ))^E := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (zero_le_one.trans (scaleLog_ge_one H))
          (by dsimp [scaleLog]; linarith) _) (pow_nonneg (tau_nonneg _) _)
      _ ≤ _ := by rw [mul_pow,← mul_assoc]; exact hh'
  filter_upwards [eventually_smoothTail (2*(D+1)) K hδ,eventually_ge_atTop (max a 1),
    hsmall,hl.eventually_ge_atTop 5] with H ht hH hsmall hlog
  change 5 ≤ log (H:ℝ) at hlog
  intro Z hZ S hS c w hc hw
  have hH1 := (le_max_right a 1).trans hH
  have ha := (le_max_left a 1).trans hH
  have hcap : S ⊆ Icc 1 (modulusCap H) := hS.trans (filter_subset _ _)
  have hS' : S ⊆ Icc 1 H := hcap.trans (Icc_subset_Icc_right (modulusCap_le hH1))
  have hL : 6 ≤ scaleLog H := by dsimp [scaleLog]; linarith
  have hL0 : 0 < scaleLog H := by linarith
  have hlog0 : 0 < log (H:ℝ) := by linarith
  have htail : smoothTail ⌊(H:ℝ)^δ⌋₊ H Z ≤ 1/(log H)^(2*(D+1)) := by
    simpa only [Real.rpow_neg hlog0.le,Real.rpow_natCast,Nat.cast_add,Nat.cast_ofNat,one_div]
      using ht Z H hZ
  have hR : (∑ d ∈ S, (d:ℝ)⁻¹) ≤ 1/scaleLog H^D := by
    have ht' := (sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity : _)).trans
      (sum_bad_reciprocal (Z := Z) (δ := δ) hH1)
    have hh : scaleLog H^(D+1) ≤ log (H:ℝ)^(2*(D+1)) := by
      rw [pow_mul]
      have hn : scaleLog H ≤ log (H:ℝ)^2 := by
        dsimp [scaleLog]
        nlinarith only [hlog,sq_nonneg (log (H:ℝ)-1)]
      exact pow_le_pow_left₀ (by positivity) hn _
    simp only [one_div] at ht'
    refine ht'.trans ((mul_le_mul_of_nonneg_left htail hL0.le).trans ?_)
    rw [mul_one_div]
    apply (div_le_div_iff₀ (pow_pos hlog0 _) (pow_pos hL0 _)).mpr
    simpa only [← pow_succ',one_mul] using hh
  have hpoint : scaleLog H^C*tau a^B*(∑ d ∈ S, tau d^J) ≤ (H:ℝ)/scaleLog H^(A+1) := by
    have hsum : (∑ d ∈ S, tau d^J) ≤ (H:ℝ)^(63/100:ℝ)*scaleLog H^(2^J) := by
      calc
        _ ≤ ∑ d ∈ S, (H:ℝ)^(63/100:ℝ)*(tau d^J/(d:ℝ)) := by
          refine sum_le_sum fun d hd => ?_
          have hd' := mem_Icc.mp (hcap hd)
          have hdx : (d:ℝ) ≤ (H:ℝ)^(63/100:ℝ) :=
            (Nat.cast_le.mpr hd'.2).trans (Nat.floor_le (by positivity))
          rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr hd'.1),mul_comm (tau d^J)]
          exact mul_le_mul_of_nonneg_right hdx (pow_nonneg (tau_nonneg _) _)
        _ ≤ _ := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine (sum_le_sum_of_subset_of_nonneg hS' (fun d _ _ =>
            div_nonneg (pow_nonneg (tau_nonneg d) _) (Nat.cast_nonneg d))).trans ?_
          exact ExceptionalModuli.sum_divisors_pow_div_le J H hH1
    apply (le_div_iff₀ (pow_pos hL0 _)).mpr
    calc
      _ ≤ (scaleLog H^C*tau a^B*((H:ℝ)^(63/100:ℝ)*scaleLog H^(2^J)))*scaleLog H^(A+1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum
          (mul_nonneg (pow_nonneg hL0.le _) (pow_nonneg (tau_nonneg _) _))) (by positivity)
      _ = (H:ℝ)^(63/100:ℝ)*(tau a^B*scaleLog H^E) := by
        dsimp [E]
        simp only [pow_add]
        ring
      _ ≤ (H:ℝ)^(63/100:ℝ)*(H:ℝ)^(37/100:ℝ) := mul_le_mul_of_nonneg_left hsmall (by positivity)
      _ = H := by rw [← Real.rpow_add (Nat.cast_pos.mpr hH1),show (63:ℝ)/100+37/100=1 by norm_num,
        Real.rpow_one]
  exact finite_centered_kernel a H J B C A S hH1 ha hL hS' hR hpoint c w hc hw

end Pascal.Rough

end SourceRoughFinish

section SourceRoughSplit

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

def smoothPart (Z n : ℕ) : ℕ :=
  (((n.primeFactorsList : List ℕ) : Multiset ℕ).filter (fun p => p ∈ generatorPrimes Z)).prod

def roughPart (Z n : ℕ) : ℕ :=
  (((n.primeFactorsList : List ℕ) : Multiset ℕ).filter (fun p => p ∉ generatorPrimes Z)).prod

theorem parts_mul (Z : ℕ) {n : ℕ} (hn : n ≠ 0) :
    smoothPart Z n * roughPart Z n = n := by
  rw [smoothPart,roughPart,Multiset.prod_filter_mul_prod_filter_not,
    Multiset.prod_coe,Nat.prod_primeFactorsList hn]

theorem smoothPart_factored (Z n : ℕ) :
    smoothPart Z n ∈ Nat.factoredNumbers (generatorPrimes Z) := by
  change (n.primeFactorsList.filter (fun p => p ∈ generatorPrimes Z)).prod ∈ _
  exact Nat.prod_mem_factoredNumbers _ _

private theorem prime_dvd_list_prod {p : ℕ} (hp : p.Prime)
    (l : List ℕ) (hd : p ∣ l.prod) : p ∈ l ∨ ∃ q ∈ l, p ∣ q := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons q l ih =>
    rw [List.prod_cons] at hd
    rcases hp.dvd_mul.mp hd with hd | hd
    · exact Or.inr ⟨q,List.mem_cons_self,hd⟩
    · rcases ih hd with h | ⟨v,hv,hvd⟩
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr ⟨v,List.mem_cons_of_mem _ hv,hvd⟩

theorem roughPart_rough {Z n p : ℕ} (hp : p.Prime) (hd : p ∣ roughPart Z n) : Z < p := by
  change p ∣ (n.primeFactorsList.filter (fun q => decide (q ∉ generatorPrimes Z))).prod at hd
  have hm : p ∈ n.primeFactorsList.filter (fun q => decide (q ∉ generatorPrimes Z)) := by
    rcases prime_dvd_list_prod hp _ hd with h | ⟨q,hq,hpq⟩
    · exact h
    · have hq' := (List.mem_filter.mp hq).1
      have he := (Nat.prime_dvd_prime_iff_eq hp (Nat.prime_of_mem_primeFactorsList hq')).mp hpq
      simpa only [he] using hq
  have hnot : p ∉ generatorPrimes Z := by simpa using (List.mem_filter.mp hm).2
  exact lt_of_not_ge (fun h => hnot (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.two_le,h⟩,hp⟩))

theorem mem_bad_of_smoothPart {H Z d v : ℕ} {δ : ℝ}
    (hd : d ∈ Icc 1 (modulusCap H)) (hv : v ∣ d)
    (h : ⌊(H:ℝ)^δ⌋₊ < smoothPart Z v) :
    d ∈ badModuli H Z δ := by
  have hv0 : v ≠ 0 := fun hz => (Nat.ne_of_gt (mem_Icc.mp hd).1) (Nat.zero_dvd.mp (hz ▸ hv))
  exact mem_filter.mpr ⟨hd, smoothPart Z v, (show smoothPart Z v ∣ v from
    ⟨roughPart Z v,(parts_mul Z hv0).symm⟩).trans hv,h,smoothPart_factored Z v⟩

theorem eventually_bad_weighted_sum (a J B C A K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, (Z:ℝ) ≤ (log H)^K →
      ∀ S : Finset ℕ, S ⊆ badModuli H Z δ →
      ∀ c w : ℕ → ℝ,
      (∀ d ∈ S, |c d| ≤ tau d^J) →
      (∀ n ∈ Icc 1 H, |w n| ≤ scaleLog H^C*tau n^B) →
      |∑ d ∈ S, c d * ∑ n ∈ Icc 1 H, w n * hbKernel a d n| ≤
        (H:ℝ)/(log H)^A := by
  filter_upwards [eventually_bad_modulus_saving a J B C A K hδ] with H hH Z hZ S hS c w hc hw
  exact (abs_sum_le_sum_abs _ _).trans (by simpa only [abs_mul] using hH Z hZ S hS c w hc hw)

end
end Pascal.Rough

end SourceRoughSplit

section SourceRoughTuples

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

def tripleModulus (p : ℕ×ℕ×ℕ) : ℕ := p.1*p.2.1*p.2.2

def tripleWeight (T : Finset (ℕ×ℕ×ℕ)) (f : (ℕ×ℕ×ℕ) → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ T.filter (fun p => tripleModulus p = d), f p

theorem tripleWeight_bound {T : Finset (ℕ×ℕ×ℕ)} {f : (ℕ×ℕ×ℕ) → ℝ}
    {d J : ℕ} (hd : d ≠ 0) (hf : ∀ p ∈ T, |f p| ≤ tau (tripleModulus p)^J) :
    |tripleWeight T f d| ≤ tau d^(J+2) := by
  let S := T.filter (fun p => tripleModulus p = d)
  have hcard : (S.card:ℝ) ≤ (tau d)^2 := by
    unfold tau
    rw [← Nat.cast_pow,pow_two,← card_product]
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun p : ℕ×ℕ×ℕ => (p.1,p.2.1))
    · intro p hp
      have he := (mem_filter.mp hp).2
      unfold tripleModulus at he
      refine mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨?_,hd⟩,Nat.mem_divisors.mpr ⟨?_,hd⟩⟩
      · exact ⟨p.2.1*p.2.2,he.symm.trans (by ring)⟩
      · exact ⟨p.1*p.2.2,he.symm.trans (by ring)⟩
    · rintro ⟨v,w,s⟩ hp ⟨v',w',s'⟩ hp' he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      have h := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      change v*w*s = v*w*s' at h
      have hp0 : v*w ≠ 0 := fun hz => hd (by simpa [tripleModulus,hz] using (mem_filter.mp hp).2.symm)
      rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0) h]
  calc
    _ ≤ ∑ p ∈ S, |f p| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ S, tau d^J :=
      sum_le_sum fun p hp => by simpa [(mem_filter.mp hp).2] using hf p (mem_filter.mp hp).1
    _ = (S.card:ℝ)*tau d^J := by simp [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [pow_add, mul_comm (tau d^J)]
      exact mul_le_mul_of_nonneg_right hcard (pow_nonneg (tau_nonneg _) _)

theorem eventually_bad_triples (a J B C A K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, (Z:ℝ) ≤ (log H)^K →
      ∀ T : Finset (ℕ×ℕ×ℕ), (∀ p ∈ T, tripleModulus p ∈ badModuli H Z δ) →
      ∀ (f : (ℕ×ℕ×ℕ) → ℝ) (w : ℕ → ℝ),
      (∀ p ∈ T, |f p| ≤ tau (tripleModulus p)^J) →
      (∀ n ∈ Icc 1 H, |w n| ≤ scaleLog H^C*tau n^B) →
      |∑ p ∈ T, f p * ∑ n ∈ Icc 1 H, w n * hbKernel a (tripleModulus p) n| ≤
        (H:ℝ)/(log H)^A := by
  filter_upwards [eventually_bad_weighted_sum a (J+2) B C A K hδ] with H hH Z hZ T hT f w hf hw
  let D := T.image tripleModulus
  let E (d : ℕ) := ∑ n ∈ Icc 1 H, w n * hbKernel a d n
  have hD : D ⊆ badModuli H Z δ := by
    intro d hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hd
    exact hT p hp
  have hregroup : (∑ p ∈ T, f p * E (tripleModulus p)) =
      ∑ d ∈ D, tripleWeight T f d * E d := by
    rw [← sum_fiberwise_of_maps_to (t := D) (g := tripleModulus)
      (fun p hp => mem_image_of_mem tripleModulus hp) (fun p => f p * E (tripleModulus p))]
    refine sum_congr rfl fun d _ => ?_
    rw [tripleWeight,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [(mem_filter.mp hp).2]
  change |∑ p ∈ T, f p * E (tripleModulus p)| ≤ _
  rw [hregroup]
  exact hH Z hZ D hD (tripleWeight T f) w (fun d hd =>
    tripleWeight_bound (Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (hD hd)).1).1) hf) hw

end
end Pascal.Rough

end SourceRoughTuples

section SourceRoughRows

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

def rowWeight (P : Finset (ℕ×ℕ)) (B F : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ p ∈ P.filter (fun p => p.1*p.2 = d), B p.1 * F p.2

theorem rowWeight_bound {P : Finset (ℕ×ℕ)} {H C D J K d : ℕ} {B F : ℕ → ℝ}
    (hd : d ≠ 0)
    (hB : ∀ p ∈ P, |B p.1| ≤ scaleLog H^C * tau p.1^J)
    (hF : ∀ p ∈ P, |F p.2| ≤ scaleLog H^D * tau p.2^K) :
    |rowWeight P B F d| ≤ scaleLog H^(C+D) * tau d^(J+K+1) := by
  let S := P.filter (fun p => p.1*p.2 = d)
  let L := scaleLog H
  have hL : 0 ≤ L := zero_le_one.trans (scaleLog_ge_one H)
  have hcard : (S.card:ℝ) ≤ tau d := by
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro p hp
      exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hd⟩
    · rintro ⟨x,y⟩ hp ⟨x',y'⟩ hp' he
      have h : x = x' := he
      subst x'
      have hp0 : x ≠ 0 := fun hz => hd (by simpa [hz] using (mem_filter.mp hp).2.symm)
      have h : x*y = x*y' := (mem_filter.mp hp).2.trans (mem_filter.mp hp').2.symm
      rw [Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hp0) h]
  have hterm (p : ℕ×ℕ) (hp : p ∈ S) : |B p.1 * F p.2| ≤ L^(C+D)*tau d^(J+K) := by
    rw [abs_mul,pow_add,pow_add]
    have hpp := (mem_filter.mp hp).1
    have hdp {n : ℕ} (hn : n ∣ d) : tau n ≤ tau d :=
      Nat.cast_le.mpr (ExceptionalModuli.divisors_card_le_of_dvd hn hd)
    have h₁ := hdp (show p.1 ∣ d from ⟨p.2,(mem_filter.mp hp).2.symm⟩)
    have h₂ := hdp (show p.2 ∣ d from ⟨p.1,(mem_filter.mp hp).2.symm.trans (mul_comm _ _)⟩)
    calc
      _ ≤ (L^C*tau d^J)*(L^D*tau d^K) := by
        exact mul_le_mul ((hB p hpp).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (tau_nonneg _) h₁ _) (pow_nonneg hL _)))
          ((hF p hpp).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (tau_nonneg _) h₂ _) (pow_nonneg hL _)))
          (abs_nonneg _) (mul_nonneg (pow_nonneg hL _) (pow_nonneg (tau_nonneg _) _))
      _ = _ := by ring
  calc
    _ ≤ ∑ p ∈ S, |B p.1 * F p.2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ S, L^(C+D)*tau d^(J+K) := sum_le_sum hterm
    _ = (S.card:ℝ)*(L^(C+D)*tau d^(J+K)) := by simp [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_right hcard
        (mul_nonneg (pow_nonneg hL _) (pow_nonneg (tau_nonneg _) _))).trans_eq ?_
      rw [pow_succ]
      ring

theorem rowWeight_sum {P : Finset (ℕ×ℕ)} {H : ℕ} {B F : ℕ → ℝ}
    (hP : ∀ p ∈ P, p.1*p.2 ∈ Icc 1 H) (G : ℕ → ℝ) :
    (∑ p ∈ P, B p.1*F p.2*G (p.1*p.2)) =
      ∑ n ∈ Icc 1 H, rowWeight P B F n * G n := by
  rw [← sum_fiberwise_of_maps_to hP (fun p => B p.1*F p.2*G (p.1*p.2))]
  apply sum_congr rfl
  intro n _
  rw [rowWeight,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

theorem rowWeight_rect (I J : Finset ℕ) {H : ℕ} (B F : ℕ → ℝ)
    (hi : ∀ m ∈ I, ∀ n ∈ J, B m*F n ≠ 0 → 1 ≤ m*n ∧ m*n ≤ H) (G : ℕ → ℝ) :
    (∑ m ∈ I, ∑ n ∈ J, B m*F n*G (m*n)) =
      ∑ n ∈ Icc 1 H, rowWeight ((I ×ˢ J).filter (fun p => p.1*p.2 ∈ Icc 1 H)) B F n * G n := by
  rw [← sum_product', ← rowWeight_sum (fun p hp => (mem_filter.mp hp).2) G]
  symm
  refine sum_subset (filter_subset _ _) fun p hp hn => ?_
  have hb : B p.1*F p.2 = 0 := by
    by_contra! hh
    obtain ⟨hm,hn'⟩ := mem_product.mp hp
    exact hn (mem_filter.mpr ⟨hp,mem_Icc.mpr (hi _ hm _ hn' hh)⟩)
  simp [hb]

theorem eventually_bad_rectangles (a B J K C D A Zpow : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, (Z:ℝ) ≤ (log H)^Zpow →
      ∀ T : Finset (ℕ×ℕ×ℕ), (∀ p ∈ T, tripleModulus p ∈ badModuli H Z δ) →
      ∀ f : (ℕ×ℕ×ℕ) → ℝ, (∀ p ∈ T, |f p| ≤ tau (tripleModulus p)^B) →
      ∀ I V : Finset ℕ, ∀ F G : ℕ → ℝ,
        (∀ m ∈ I, |F m| ≤ scaleLog H^C*tau m^J) →
        (∀ n ∈ V, |G n| ≤ scaleLog H^D*tau n^K) →
        (∀ m ∈ I, ∀ n ∈ V, F m*G n ≠ 0 → 1 ≤ m*n ∧ m*n ≤ H) →
        |∑ p ∈ T, f p * ∑ m ∈ I, ∑ n ∈ V, F m*G n*hbKernel a (tripleModulus p) (m*n)| ≤
          (H:ℝ)/(log H)^A := by
  filter_upwards [eventually_bad_triples a B (J+K+1) (C+D) A Zpow hδ] with
    H hH Z hZ T hT f hf I V F G hF hG hs
  simp_rw [rowWeight_rect I V F G hs]
  exact hH Z hZ T hT f _ hf (fun n hn =>
    rowWeight_bound (Nat.ne_of_gt (mem_Icc.mp hn).1)
      (fun p hp => hF _ (mem_product.mp (mem_filter.mp hp).1).1)
      (fun p hp => hG _ (mem_product.mp (mem_filter.mp hp).1).2))

end
end Pascal.Rough

end SourceRoughRows

section SourceRoughLayout

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

def smoothCap (H : ℕ) (δ : ℝ) : ℕ := ⌊(H:ℝ)^(δ/2)⌋₊

def smoothPairs (H : ℕ) (δ : ℝ) : Finset (ℕ×ℕ) :=
  Icc 1 (smoothCap H δ) ×ˢ Icc 1 (smoothCap H δ)

def smoothKey (Z : ℕ) (p : ℕ×ℕ×ℕ) : ℕ×ℕ :=
  (smoothPart Z p.2.1, smoothPart Z p.2.2)

def retained (H Z : ℕ) (δ : ℝ) (T : Finset (ℕ×ℕ×ℕ)) :=
  T.filter (fun p => smoothKey Z p ∈ smoothPairs H δ)

def roughColumn (Z u : ℕ) (R : Finset ℕ) : Finset ℕ :=
  (R.filter (fun r => smoothPart Z r = u)).image (roughPart Z)

def outerColumn (u v : ℕ) (Q : Finset ℕ) : Finset ℕ :=
  Q.image (fun q => q*u*v)

theorem small_pairs_card {H : ℕ} (hH : 1 ≤ H) (δ : ℝ) :
    ((smoothPairs H δ).card:ℝ) ≤ (H:ℝ)^δ := by
  have hp : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have hcap : (smoothCap H δ:ℝ) ≤ (H:ℝ)^(δ/2) :=
    Nat.floor_le (Real.rpow_nonneg hp.le _)
  rw [smoothPairs,card_product,Nat.card_Icc]
  simp only [Nat.cast_mul]
  calc
    (smoothCap H δ:ℝ)*(smoothCap H δ:ℝ) ≤ (H:ℝ)^(δ/2)*(H:ℝ)^(δ/2) :=
      mul_le_mul hcap hcap (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hp]; congr 1; ring

theorem small_parts_product_le {H : ℕ} (hH : 1 ≤ H) {δ : ℝ} {uv : ℕ×ℕ}
    (huv : uv ∈ smoothPairs H δ) :
    (uv.1:ℝ)*uv.2 ≤ (H:ℝ)^δ := by
  have hx : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  have hU : (smoothCap H δ:ℝ) ≤ (H:ℝ)^(δ/2) := Nat.floor_le (by positivity)
  calc
    _ ≤ (H:ℝ)^(δ/2)*(H:ℝ)^(δ/2) := mul_le_mul
      ((Nat.cast_le.mpr (mem_Icc.mp hu).2).trans hU) ((Nat.cast_le.mpr (mem_Icc.mp hv).2).trans hU)
      (Nat.cast_nonneg _) (by positivity)
    _ = _ := by rw [← Real.rpow_add hx]; congr 1; ring

theorem fixed_outer_multiplicity (H : ℕ) (δ : ℝ) {q : ℕ} (hq : q ≠ 0) :
    ((smoothPairs H δ).filter (fun uv => uv.1*uv.2 ∣ q)).card ≤ q.divisors.card^2 := by
  rw [pow_two,← card_product]
  apply card_le_card
  intro uv huv
  have hd := (mem_filter.mp huv).2
  exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans hd,hq⟩,
    Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hd,hq⟩⟩

theorem smoothPart_pos {Z n : ℕ} (hn : 0 < n) : 0 < smoothPart Z n := by
  have h := parts_mul Z hn.ne'
  by_contra! hh
  have hz : smoothPart Z n = 0 := Nat.eq_zero_of_le_zero hh
  simp [hz] at h
  omega

theorem roughPart_pos {Z n : ℕ} (hn : 0 < n) : 0 < roughPart Z n := by
  have h := parts_mul Z hn.ne'
  by_contra! hh
  have hz : roughPart Z n = 0 := Nat.eq_zero_of_le_zero hh
  simp [hz] at h
  omega

theorem roughColumn_mem {Z u : ℕ} {R : Finset ℕ} (hR : ∀ r ∈ R, 0 < r)
    {r : ℕ} (hr : r ∈ roughColumn Z u R) :
    u*r ∈ R ∧ 0 < r ∧ ∀ p : ℕ, p.Prime → p ∣ r → Z < p := by
  obtain ⟨s,hs,rfl⟩ := mem_image.mp hr
  obtain ⟨hs',he⟩ := mem_filter.mp hs
  exact ⟨by rwa [← he,parts_mul Z (hR _ hs').ne'],roughPart_pos (hR _ hs'),
    fun p hp hd => roughPart_rough hp hd⟩

theorem outerColumn_mem {u v q : ℕ} {Q : Finset ℕ} (hu : 0 < u) (hv : 0 < v)
    (hq : q ∈ outerColumn u v Q) :
    q/(u*v) ∈ Q ∧ u*v ∣ q := by
  obtain ⟨q₀,hq₀,rfl⟩ := mem_image.mp hq
  have he : q₀*u*v = q₀*(u*v) := by ring
  rw [he, Nat.mul_div_cancel _ (Nat.mul_pos hu hv)]
  exact ⟨hq₀,dvd_mul_left _ _⟩

private theorem roughColumn_sum (Z u : ℕ) (R : Finset ℕ) (g : ℕ → ℝ)
    (hR : ∀ r ∈ R, 0 < r) :
    (∑ r ∈ R.filter (fun r => smoothPart Z r = u), g r) =
      ∑ r ∈ roughColumn Z u R, g (u*r) := by
  unfold roughColumn
  have hinj : Set.InjOn (roughPart Z) (R.filter (fun r => smoothPart Z r = u)) := by
    intro r hr s hs he
    obtain ⟨hr',hur⟩ := mem_filter.mp hr
    obtain ⟨hs',hus⟩ := mem_filter.mp hs
    rw [← parts_mul Z (hR _ hr').ne',← parts_mul Z (hR _ hs').ne',hur,hus,he]
  rw [sum_image hinj]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨hr,hu⟩ := mem_filter.mp hr
  rw [← hu,parts_mul Z (hR _ hr).ne']

private theorem outerColumn_sum (Q : Finset ℕ) {u v : ℕ} (hu : 0 < u) (hv : 0 < v)
    (g : ℕ → ℕ → ℝ) :
    (∑ q ∈ Q, g q (q*u*v)) = ∑ q ∈ outerColumn u v Q, g (q/(u*v)) q := by
  unfold outerColumn
  have hInj : Set.InjOn (fun q : ℕ => q*u*v) Q := by
    intro q _ q' _ he
    exact mul_right_cancel₀ hu.ne' (mul_right_cancel₀ hv.ne' he)
  rw [sum_image hInj]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_assoc q u v,Nat.mul_div_cancel _ (Nat.mul_pos hu hv)]

theorem retained_sum (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (α β γ G : ℕ → ℝ) :
    (∑ p ∈ retained H Z δ (Q ×ˢ (R ×ˢ S)),
      α p.1 * β p.2.1 * γ p.2.2 * G (tripleModulus p)) =
      ∑ uv ∈ smoothPairs H δ, ∑ q ∈ outerColumn uv.1 uv.2 Q,
        ∑ r ∈ roughColumn Z uv.1 R, ∑ s ∈ roughColumn Z uv.2 S,
          α (q/(uv.1*uv.2))*β (uv.1*r)*γ (uv.2*s)*G (q*r*s) := by
  let T := Q ×ˢ (R ×ˢ S)
  let W (p : ℕ×ℕ×ℕ) := α p.1*β p.2.1*γ p.2.2*G (tripleModulus p)
  unfold retained
  rw [← sum_fiberwise_eq_sum_filter T (smoothPairs H δ) (smoothKey Z) W]
  refine sum_congr rfl fun uv huv => ?_
  have hv := mem_product.mp huv
  have huvP : 0 < uv.1 ∧ 0 < uv.2 := ⟨(mem_Icc.mp hv.1).1,(mem_Icc.mp hv.2).1⟩
  have he : T.filter (fun p => smoothKey Z p = uv) =
      Q ×ˢ ((R.filter (fun r => smoothPart Z r = uv.1)) ×ˢ
        (S.filter (fun s => smoothPart Z s = uv.2))) := by
    ext ⟨q,r,s⟩
    simp [T,smoothKey,Prod.ext_iff,and_assoc,and_left_comm]
  rw [he]
  simp only [sum_product,W,tripleModulus]
  simp_rw [roughColumn_sum Z uv.2 S _ hS,roughColumn_sum Z uv.1 R _ hR]
  let g (q₀ q : ℕ) : ℝ := ∑ r ∈ roughColumn Z uv.1 R, ∑ s ∈ roughColumn Z uv.2 S,
    α q₀ * β (uv.1*r) * γ (uv.2*s) * G (q*r*s)
  calc
    _ = ∑ q ∈ Q, g q (q*uv.1*uv.2) := by
      apply sum_congr rfl
      intro q _
      apply sum_congr rfl
      intro r _
      apply sum_congr rfl
      intro s _
      congr 2
      ring
    _ = _ := outerColumn_sum Q huvP.1 huvP.2 g

end
end Pascal.Rough

end SourceRoughLayout

section SourceRoughDyadic

open Finset Real
open scoped Classical

namespace Pascal.Rough

noncomputable section

def dyadicIndices (S : Finset ℕ) : Finset ℕ := S.image (Nat.log 2)

def dyadicPiece (S : Finset ℕ) (j : ℕ) : Finset ℕ :=
  S.filter (fun n => Nat.log 2 n = j)

theorem dyadic_indices_card {S : Finset ℕ} {H : ℕ} (hS : ∀ n ∈ S, n ≤ H) :
    (dyadicIndices S).card ≤ Nat.log 2 H + 1 := by
  refine (card_le_card (t := range (Nat.log 2 H+1)) ?_).trans_eq (card_range _)
  intro j hj
  obtain ⟨n,hn,rfl⟩ := mem_image.mp hj
  exact mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (hS n hn)))

theorem dyadicPiece_mem {S : Finset ℕ} {j n : ℕ} (hn : n ∈ dyadicPiece S j)
    (hS : ∀ n ∈ S, 0 < n) :
    n ∈ S ∧ n ∈ Ico (2^j) (2*2^j) := by
  obtain ⟨hSn,hj⟩ := mem_filter.mp hn
  refine ⟨hSn,mem_Ico.mpr ⟨?_,?_⟩⟩
  · rw [← hj]
    exact Nat.pow_log_le_self _ (hS _ hSn).ne'
  · rw [← hj, mul_comm 2, ← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) n

theorem dyadic_partition (S : Finset ℕ) (f : ℕ → ℝ) :
    (∑ n ∈ S, f n) = ∑ j ∈ dyadicIndices S, ∑ n ∈ dyadicPiece S j, f n :=
  (sum_fiberwise_of_maps_to (fun _ hn => mem_image_of_mem (Nat.log 2) hn) f).symm

def columnBlock (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ) :
    Finset ((ℕ×ℕ)×(ℕ×ℕ×ℕ)) :=
  (smoothPairs H δ).biUnion fun uv =>
    ({uv} : Finset (ℕ×ℕ)) ×ˢ
      (dyadicIndices (outerColumn uv.1 uv.2 Q) ×ˢ
        (dyadicIndices (roughColumn Z uv.1 R) ×ˢ dyadicIndices (roughColumn Z uv.2 S)))

theorem columnBlock_mem {H Z : ℕ} {δ : ℝ} {Q R S : Finset ℕ}
    {uv : ℕ×ℕ} {i j k : ℕ} (h : (uv,i,j,k) ∈ columnBlock H Z δ Q R S) :
    uv ∈ smoothPairs H δ ∧ i ∈ dyadicIndices (outerColumn uv.1 uv.2 Q) ∧
      j ∈ dyadicIndices (roughColumn Z uv.1 R) ∧ k ∈ dyadicIndices (roughColumn Z uv.2 S) := by
  obtain ⟨uv',huv',hp⟩ := mem_biUnion.mp h
  obtain ⟨he,h⟩ := mem_product.mp hp
  have he' : uv = uv' := mem_singleton.mp he
  subst uv'
  obtain ⟨hi,hjk⟩ := mem_product.mp h
  exact ⟨huv',hi,mem_product.mp hjk⟩

theorem retained_dyadic_sum (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s) (α β γ G : ℕ → ℝ) :
    (∑ p ∈ retained H Z δ (Q ×ˢ (R ×ˢ S)),
      α p.1 * β p.2.1 * γ p.2.2 * G (tripleModulus p)) =
      ∑ uv ∈ smoothPairs H δ,
        ∑ i ∈ dyadicIndices (outerColumn uv.1 uv.2 Q),
        ∑ j ∈ dyadicIndices (roughColumn Z uv.1 R),
        ∑ k ∈ dyadicIndices (roughColumn Z uv.2 S),
        ∑ q ∈ dyadicPiece (outerColumn uv.1 uv.2 Q) i,
        ∑ r ∈ dyadicPiece (roughColumn Z uv.1 R) j,
        ∑ s ∈ dyadicPiece (roughColumn Z uv.2 S) k,
          α (q/(uv.1*uv.2))*β (uv.1*r)*γ (uv.2*s)*G (q*r*s) := by
  rw [retained_sum H Z δ Q R S hR hS α β γ G]
  refine sum_congr rfl fun uv _ => ?_
  let A := outerColumn uv.1 uv.2 Q
  let B := roughColumn Z uv.1 R
  let C := roughColumn Z uv.2 S
  let f (q r s : ℕ) := α (q/(uv.1*uv.2))*β (uv.1*r)*γ (uv.2*s)*G (q*r*s)
  change (∑ q ∈ A, ∑ r ∈ B, ∑ s ∈ C, f q r s) =
      ∑ i ∈ dyadicIndices A, ∑ j ∈ dyadicIndices B, ∑ k ∈ dyadicIndices C,
        ∑ q ∈ dyadicPiece A i, ∑ r ∈ dyadicPiece B j, ∑ s ∈ dyadicPiece C k, f q r s
  rw [dyadic_partition A (fun q => ∑ r ∈ B, ∑ s ∈ C, f q r s)]
  refine sum_congr rfl fun i _ => ?_
  simp_rw [dyadic_partition B (fun r => ∑ s ∈ C, f _ r s)]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp_rw [dyadic_partition C (fun s => f _ _ s)]
  simp_rw [sum_comm (s := dyadicPiece B j) (t := dyadicIndices C)]
  rw [sum_comm (s := dyadicPiece A i) (t := dyadicIndices C)]

end
end Pascal.Rough

end SourceRoughDyadic

section SourceRoughFactorable

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

theorem column_product_mem {a : ℕ} {Q R S X : ℝ} (he : R*S*X = Q)
    {p : ℕ×ℕ×ℕ}
    (hp : p ∈ Pascal.Prime.sourceModuli a R ×ˢ (Pascal.Prime.sourceModuli a S ×ˢ Pascal.Prime.sourceModuli a X)) :
    tripleModulus p ∈ Pascal.Prime.sourceModuli a Q := by
  obtain ⟨hq,h⟩ := mem_product.mp hp
  obtain ⟨hr,hs⟩ := mem_product.mp h
  obtain ⟨⟨hq₁,hq₂⟩,hq₃⟩ := (mem_filter.mp hq).imp_left mem_Icc.mp
  obtain ⟨⟨hr₁,hr₂⟩,hr₃⟩ := (mem_filter.mp hr).imp_left mem_Icc.mp
  obtain ⟨⟨hs₁,hs₂⟩,hs₃⟩ := (mem_filter.mp hs).imp_left mem_Icc.mp
  have cast_le {n : ℕ} {x : ℝ} (hn : 1 ≤ n) (hx : n ≤ ⌊x⌋₊) : (n:ℝ) ≤ x := by
    have hxx : 0 ≤ x := Nat.floor_pos.mp (hn.trans hx) |>.trans' (by norm_num)
    exact (Nat.cast_le.mpr hx).trans (Nat.floor_le hxx)
  have hqR := cast_le hq₁ hq₂
  have hrS := cast_le hr₁ hr₂
  have hsX := cast_le hs₁ hs₂
  have hle : (tripleModulus p:ℝ) ≤ Q := by
    unfold tripleModulus
    push_cast
    rw [← he]
    exact mul_le_mul
      (mul_le_mul hqR hrS (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hqR))
      hsX (Nat.cast_nonneg _)
      (mul_nonneg ((Nat.cast_nonneg _).trans hqR) ((Nat.cast_nonneg _).trans hrS))
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos hq₁ hr₁) hs₁,Nat.le_floor hle⟩,
    (hq₃.mul_left hr₃).mul_left hs₃⟩

private def divisorsPair (d : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  d.divisors.sigma (fun q => (d/q).divisors)

private def divisorTriple (d : ℕ) (z : Σ _ : ℕ, ℕ) : ℕ×ℕ×ℕ :=
  (z.1,z.2,d/z.1/z.2)

private theorem divisorTriple_prod {d : ℕ} {z : Σ _ : ℕ, ℕ} (hz : z ∈ divisorsPair d) :
    tripleModulus (divisorTriple d z) = d := by
  obtain ⟨hq,hr⟩ := mem_sigma.mp hz
  have hq' := (Nat.mem_divisors.mp hq).1
  have hr' := (Nat.mem_divisors.mp hr).1
  change z.1*z.2*(d/z.1/z.2) = d
  rw [mul_assoc,Nat.mul_div_cancel' hr',Nat.mul_div_cancel' hq']

private theorem divisorTriple_pos {d : ℕ} {z : Σ _ : ℕ, ℕ} (hz : z ∈ divisorsPair d) :
    0 < z.1 ∧ 0 < z.2 ∧ 0 < d/z.1/z.2 := by
  obtain ⟨hq,hr⟩ := mem_sigma.mp hz
  have hh := divisorTriple_prod hz
  have hd := (Nat.mem_divisors.mp hq).2
  change z.1*z.2*(d/z.1/z.2) = d at hh
  have h' : z.1*z.2*(d/z.1/z.2) ≠ 0 := fun h => hd (hh.symm.trans h)
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := (mul_ne_zero_iff.mp h').imp_left mul_ne_zero_iff.mp
  exact ⟨Nat.pos_of_ne_zero h₁,Nat.pos_of_ne_zero h₂,Nat.pos_of_ne_zero h₃⟩

theorem triply_factorable_regroup (a : ℕ) {Q R S X : ℝ} (hQ : R*S*X = Q)
    {lam α β γ : ℕ → ℝ}
    (hα : ∀ n : ℕ, R < (n:ℝ) → α n = 0)
    (hβ : ∀ n : ℕ, S < (n:ℝ) → β n = 0)
    (hγ : ∀ n : ℕ, X < (n:ℝ) → γ n = 0)
    (hLam : ∀ d : ℕ, 1 ≤ d → lam d =
      ∑ q ∈ d.divisors, ∑ r ∈ (d/q).divisors, α q*β r*γ (d/q/r))
    (G : ℕ → ℝ) :
    (∑ d ∈ Pascal.Prime.sourceModuli a Q, lam d*G d) =
      ∑ p ∈ Pascal.Prime.sourceModuli a R ×ˢ (Pascal.Prime.sourceModuli a S ×ˢ Pascal.Prime.sourceModuli a X),
        α p.1*β p.2.1*γ p.2.2*G (tripleModulus p) := by
  let A := Pascal.Prime.sourceModuli a R
  let B := Pascal.Prime.sourceModuli a S
  let C := Pascal.Prime.sourceModuli a X
  let T := A ×ˢ (B ×ˢ C)
  let g (p : ℕ×ℕ×ℕ) := α p.1*β p.2.1*γ p.2.2
  rw [← sum_fiberwise_of_maps_to (fun _ hp => column_product_mem hQ hp)
    (fun p => g p*G (tripleModulus p))]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨⟨hd₁,_⟩,hda⟩ := (mem_filter.mp hd).imp_left mem_Icc.mp
  let E := divisorsPair d
  let U := E.image (divisorTriple d)
  let V := T.filter (fun p => tripleModulus p = d)
  have himage : Set.InjOn (divisorTriple d) E := by
    intro v _ w _ he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    have h₃ := (Prod.mk.inj h₂).1
    rcases v with ⟨v₁,v₂⟩
    rcases w with ⟨w₁,w₂⟩
    change v₁ = w₁ at h₁
    change v₂ = w₂ at h₃
    subst w₁
    subst w₂
    rfl
  have hsub : V ⊆ U := by
    intro p hp
    obtain ⟨hpT,hprod⟩ := mem_filter.mp hp
    obtain ⟨hq,h⟩ := mem_product.mp hpT
    obtain ⟨hr,hs⟩ := mem_product.mp h
    have hq₁ : 0 < p.1 := (mem_Icc.mp (mem_filter.mp hq).1).1
    have hr₁ : 0 < p.2.1 := (mem_Icc.mp (mem_filter.mp hr).1).1
    have hs₁ : 0 < p.2.2 := (mem_Icc.mp (mem_filter.mp hs).1).1
    have hqr : d / p.1 = p.2.1*p.2.2 := by
      rw [← hprod, tripleModulus,mul_assoc,Nat.mul_div_cancel_left _ hq₁]
    have hquot : d / p.1 / p.2.1 = p.2.2 := by
      rw [hqr,Nat.mul_div_cancel_left _ hr₁]
    exact mem_image.mpr ⟨⟨p.1,p.2.1⟩,mem_sigma.mpr
      ⟨Nat.mem_divisors.mpr ⟨⟨p.2.1*p.2.2,hprod.symm.trans (by unfold tripleModulus; ring)⟩,Nat.ne_of_gt hd₁⟩,
        Nat.mem_divisors.mpr ⟨⟨p.2.2,hqr⟩,by rw [hqr]; exact (Nat.mul_pos hr₁ hs₁).ne'⟩⟩,
        by simp [divisorTriple,hquot]⟩
  have hz (p : ℕ×ℕ×ℕ) (hp : p ∈ U) (hn : p ∉ V) : g p = 0 := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨hq,hr,hs⟩ := divisorTriple_pos hz
    have he := divisorTriple_prod hz
    have hdvdq : z.1 ∣ d := ⟨z.2*(d/z.1/z.2),he.symm.trans (by unfold tripleModulus divisorTriple; ring)⟩
    have hdvdr : z.2 ∣ d := ⟨z.1*(d/z.1/z.2),he.symm.trans (by unfold tripleModulus divisorTriple; ring)⟩
    have hdvds : d/z.1/z.2 ∣ d :=
      ⟨z.1*z.2,he.symm.trans (by unfold tripleModulus divisorTriple; ring)⟩
    unfold g divisorTriple
    by_cases hq' : (z.1:ℝ) ≤ R
    · by_cases hr' : (z.2:ℝ) ≤ S
      · by_cases hs' : ((d/z.1/z.2:ℕ):ℝ) ≤ X
        · exact (hn (mem_filter.mpr ⟨mem_product.mpr ⟨
            mem_filter.mpr ⟨mem_Icc.mpr ⟨hq,Nat.le_floor hq'⟩,hda.coprime_dvd_left hdvdq⟩,
            mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hr,Nat.le_floor hr'⟩,hda.coprime_dvd_left hdvdr⟩,
              mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,Nat.le_floor hs'⟩,hda.coprime_dvd_left hdvds⟩⟩⟩,he⟩)).elim
        · simp [hγ _ (lt_of_not_ge hs')]
      · simp [hβ _ (lt_of_not_ge hr')]
    · simp [hα _ (lt_of_not_ge hq')]
  have hsum : lam d = ∑ p ∈ V, g p := by
    rw [hLam _ hd₁,sum_subset hsub hz]
    rw [sum_image himage]
    simp only [E,divisorsPair,sum_sigma',g,divisorTriple]
  change lam d*G d = ∑ p ∈ V, g p*G (tripleModulus p)
  rw [hsum,sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

end
end Pascal.Rough

end SourceRoughFactorable
