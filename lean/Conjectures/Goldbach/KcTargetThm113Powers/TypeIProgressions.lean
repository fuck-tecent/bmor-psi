import Conjectures.Goldbach.KcTargetThm113Powers.Sources.ChenProgressionsNThirtiethPrimeBV

open Finset Filter

namespace GoldbachPreparation.TypeIProgressions

/-- The count at modulus one is the complete prime-counting function. -/
noncomputable def piCount (x : ℝ) : ℝ := ChenCore.primeAPCount x 1 0

noncomputable def discrepancy (y : ℝ) (q c : ℕ) : ℝ :=
  (ChenCore.primeAPCount y q c : ℝ) - piCount y / (q.totient : ℝ)

/-- A single envelope, valid for every endpoint and every reduced residue. -/
noncomputable def envelope (X : ℝ) (q : ℕ) : ℝ :=
  ChenCore.maxPrimeAPError X q + ChenCore.maxPrimeAPError X 1 / (q.totient : ℝ)

lemma envelope_nonneg (X : ℝ) (q : ℕ) : 0 ≤ envelope X q := by
  exact add_nonneg (PrimeBV.maxPrimeAPError_nonneg X q)
    (div_nonneg (PrimeBV.maxPrimeAPError_nonneg X 1) (Nat.cast_nonneg _))

theorem abs_discrepancy_le {X y : ℝ} (hy : 0 ≤ y) (hyX : y ≤ X) {q c : ℕ}
    (hc : c < q) (hcp : c.Coprime q) : |discrepancy y q c| ≤ envelope X q := by
  have hs := PrimeBV.abs_primeAPCount_sub_li2_le_max hy hyX hc hcp
  have h1 := PrimeBV.abs_primeAPCount_sub_li2_le_max hy hyX (by decide : 0 < 1) (by decide : Nat.Coprime 0 1)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
  have hqφ : 0 ≤ (q.totient : ℝ) := Nat.cast_nonneg _
  have he : discrepancy y q c = ((ChenCore.primeAPCount y q c : ℝ) - ChenCore.li2 y / (q.totient : ℝ)) -
      (piCount y - ChenCore.li2 y) / (q.totient : ℝ) := by unfold discrepancy; ring
  rw [he]
  apply (abs_sub _ _).trans
  unfold envelope
  rw [abs_div, abs_of_nonneg hqφ]
  exact add_le_add hs (div_le_div_of_nonneg_right h1 hqφ)

/-- Bombieri--Vinogradov, centered on the actual prime count (not an integral),
at all endpoints and all reduced classes, averaged up to `X^0.49`. -/
theorem mean_envelope (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ Q : ℕ, 1 ≤ Q → ((Q : ℝ) ≤ X ^ (49 / 100 : ℝ)) →
      ∑ q ∈ Icc 1 Q, envelope X q ≤ C * X * (Real.log X) ^ (-A) := by
  obtain ⟨C,hC,hBV⟩ := PrimeBV.max_prime_bv_weighted (49 / 100) (by norm_num) 0 (A+1) (by linarith)
  refine ⟨C * (1 + 2 * Real.exp 1),by positivity,?_⟩
  filter_upwards [hBV, Real.tendsto_log_atTop.eventually_ge_atTop 1, eventually_ge_atTop (2 : ℝ)]
    with X hX hL h2
  intro Q hQ hQX
  let L := Real.log X
  change 1 ≤ L at hL
  have hLp : 0 < L := by linarith
  have hXp : 1 ≤ X := by linarith
  simp only [pow_zero,one_mul] at hX
  have hcut : Q ≤ ⌊X ^ (49 / 100 : ℝ)⌋₊ := Nat.le_floor hQX
  have hB : ∑ q ∈ Icc 1 Q, ChenCore.maxPrimeAPError X q ≤ C * X * L ^ (-(A+1)) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hcut)
      (fun q _ _ => PrimeBV.maxPrimeAPError_nonneg X q)).trans hX
  have hB1 : ChenCore.maxPrimeAPError X 1 ≤ C * X * L ^ (-(A+1)) :=
    (Finset.single_le_sum (fun q _ => PrimeBV.maxPrimeAPError_nonneg X q)
      (Finset.mem_Icc.mpr ⟨le_rfl,hQ⟩)).trans hB
  have hQL : Real.log (Q : ℝ) ≤ L := Real.log_le_log (by exact_mod_cast (by omega : 0 < Q))
    (hQX.trans (Real.rpow_le_self_of_one_le hXp (by norm_num)))
  have hh := ExceptionalModuli.sum_inv_totient_le Q hQ
  have hsum : (∑ q ∈ Icc 1 Q, envelope X q) = (∑ q ∈ Icc 1 Q, ChenCore.maxPrimeAPError X q) +
      ChenCore.maxPrimeAPError X 1 * ∑ q ∈ Icc 1 Q, (1 : ℝ) / (q.totient : ℝ) := by
    simp only [envelope,Finset.sum_add_distrib,Finset.mul_sum,mul_one_div]
  rw [hsum]
  calc
    _ ≤ C * X * L ^ (-(A+1)) + C * X * L ^ (-(A+1)) * (Real.exp 1 * (2 * L)) := by
      refine add_le_add hB (mul_le_mul hB1 (hh.trans ?_) (Finset.sum_nonneg fun _ _ => by positivity) (by positivity))
      gcongr
      linarith
    _ ≤ C * X * L ^ (-(A+1)) * L * (1 + 2 * Real.exp 1) := by
      have hn : 0 ≤ C * X * L ^ (-(A+1)) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hL hn]
    _ = _ := by
      have hr : L ^ (-(A+1)) * L = L ^ (-A) := by
        rw [show -(A+1) = -A - 1 by ring, Real.rpow_sub_one hLp.ne']; field_simp
      change _ = C * (1 + 2 * Real.exp 1) * X * L ^ (-A)
      rw [show C * X * L ^ (-(A+1)) * L = (C*X) * (L^(-(A+1)) * L) by ring,hr]
      ring

/-- Lemma 16.9(ii)'s scale comparison for the Type I application: `X = N/a`,
with the enlarged sieve modulus at most `N^(12/25)`. -/
theorem eventually_mean_of_multiplier (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ a : ℝ, 1 ≤ a → a ≤ N ^ (1 / 100 : ℝ) →
      ∑ q ∈ Icc 1 ⌊N ^ (12 / 25 : ℝ)⌋₊, envelope (N / a) q ≤
        C * (N / a) * (Real.log N) ^ (-A) := by
  obtain ⟨C,hC,hmean⟩ := mean_envelope A hA
  obtain ⟨T,hT⟩ := eventually_atTop.mp hmean
  refine ⟨C * (99 / 100 : ℝ)^(-A),by positivity,?_⟩
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99 / 100)).eventually_ge_atTop T,
    eventually_ge_atTop (2 : ℝ)] with N hNT hN a ha haN
  have hNp : 0 < N := by linarith
  have hN1 : 1 ≤ N := by linarith
  have hap : 0 < a := by linarith
  have hX : N ^ (99 / 100 : ℝ) ≤ N / a := by
    apply (le_div_iff₀ hap).2
    calc N ^ (99 / 100 : ℝ) * a ≤ N ^ (99 / 100 : ℝ) * N ^ (1 / 100 : ℝ) := by gcongr
         _ = N := by rw [← Real.rpow_add hNp]; norm_num
  have hcut : N ^ (12 / 25 : ℝ) ≤ (N/a) ^ (49 / 100 : ℝ) := calc
    _ ≤ N ^ ((99/100 : ℝ) * (49/100)) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
    _ = (N ^ (99/100 : ℝ)) ^ (49/100 : ℝ) := Real.rpow_mul hNp.le _ _
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hX (by norm_num)
  have hℓ : (99 / 100 : ℝ) * Real.log N ≤ Real.log (N/a) := by
    simpa only [Real.log_rpow hNp] using (Real.log_le_log (Real.rpow_pos_of_pos hNp _) hX)
  have hLpos : 0 < Real.log N := Real.log_pos (by linarith)
  have hpow := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (99 / 100 : ℝ) * Real.log N) hℓ (neg_nonpos.mpr hA.le)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 99 / 100) hLpos.le] at hpow
  let Q := ⌊N ^ (12 / 25 : ℝ)⌋₊
  have hQ : 1 ≤ Q := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow hN1 (by norm_num : (0 : ℝ) ≤ 12 / 25)
  have hQr : (Q : ℝ) ≤ (N/a) ^ (49/100 : ℝ) := (Nat.floor_le (by positivity : 0 ≤ N ^ (12/25 : ℝ))).trans hcut
  apply (hT (N/a) (hNT.trans hX) Q hQ hQr).trans
  calc C * (N/a) * Real.log (N/a) ^ (-A) ≤ C * (N/a) * ((99 / 100 : ℝ)^(-A) * Real.log N ^ (-A)) := by gcongr
       _ = _ := by ring

theorem rough_smooth_injective (T : Finset (ℕ × ℕ)) (z : ℝ)
    (hpos : ∀ u ∈ T, 0 < u.1 ∧ 0 < u.2)
    (hr : ∀ u ∈ T, ∀ p ∈ u.1.primeFactors, z < (p : ℝ))
    (hs : ∀ u ∈ T, ∀ p ∈ u.2.primeFactors, (p : ℝ) ≤ z) :
    Set.InjOn (fun u : ℕ × ℕ => u.1 * u.2) ↑T := by
  have hcop (u v : ℕ × ℕ) (hu : u ∈ T) (hv : v ∈ T) : u.1.Coprime v.2 := by
    by_contra hn
    obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    exact (hr u hu p (Nat.mem_primeFactors.mpr ⟨hp,hd,(hpos u hu).1.ne'⟩)).not_ge
      (hs v hv p (Nat.mem_primeFactors.mpr ⟨hp,he,(hpos v hv).2.ne'⟩))
  intro u hu v hv he
  change u.1 * u.2 = v.1 * v.2 at he
  have huv : u.1 ∣ v.1 := (hcop u v hu hv).dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _)
  have hvu : v.1 ∣ u.1 := (hcop v u hv hu).dvd_of_dvd_mul_right (he ▸ dvd_mul_right _ _)
  have h := Nat.dvd_antisymm huv hvu
  rw [← h] at he
  exact Prod.ext h (Nat.eq_of_mul_eq_mul_left (hpos u hu).1 he)

/-- Prime progression errors with bounded variation in the prime endpoint.
For each pair `(h,e)` the sum of the absolute coefficients of the initial sums is at most `W`.
This includes endpoint differences and finite Abel summation. -/
theorem sum_prefix_errors {ι : Type*} (T : Finset (ℕ × ℕ)) (U : Finset ι)
    (z X W : ℝ) (Q : ℕ) (w y : ℕ × ℕ → ι → ℝ) (c : ℕ × ℕ → ℕ)
    (hW : 0 ≤ W) (hy : ∀ u ∈ T, ∀ i ∈ U, 0 ≤ y u i ∧ y u i ≤ X)
    (hc : ∀ u ∈ T, c u < u.1 * u.2 ∧ (c u).Coprime (u.1 * u.2))
    (hmod : ∀ u ∈ T, u.1 * u.2 ≤ Q) (hw : ∀ u ∈ T, ∑ i ∈ U, |w u i| ≤ W)
    (hpos : ∀ u ∈ T, 0 < u.1 ∧ 0 < u.2)
    (hr : ∀ u ∈ T, ∀ p ∈ u.1.primeFactors, z < (p : ℝ))
    (hs : ∀ u ∈ T, ∀ p ∈ u.2.primeFactors, (p : ℝ) ≤ z) :
    |∑ u ∈ T, ∑ i ∈ U, w u i * discrepancy (y u i) (u.1*u.2) (c u)| ≤
      W * ∑ q ∈ Icc 1 Q, envelope X q := by
  let m (u : ℕ × ℕ) := u.1*u.2
  have hinj := rough_smooth_injective T z hpos hr hs
  have hsub : T.image m ⊆ Icc 1 Q := by
    intro q hq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hq
    exact mem_Icc.mpr ⟨Nat.mul_pos (hpos u hu).1 (hpos u hu).2,hmod u hu⟩
  have hone (u) (hu : u ∈ T) : |∑ i ∈ U, w u i * discrepancy (y u i) (m u) (c u)| ≤ W * envelope X (m u) := calc
    _ ≤ ∑ i ∈ U, |w u i * discrepancy (y u i) (m u) (c u)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ U, |w u i| * envelope X (m u) := Finset.sum_le_sum fun i hi => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        (abs_discrepancy_le (hy u hu i hi).1 (hy u hu i hi).2 (hc u hu).1 (hc u hu).2) (abs_nonneg _)
    _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (hw u hu) (envelope_nonneg ..)
  calc
    _ ≤ ∑ u ∈ T, |∑ i ∈ U, w u i * discrepancy (y u i) (m u) (c u)| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ u ∈ T, W * envelope X (m u) := Finset.sum_le_sum hone
    _ = W * ∑ q ∈ T.image m, envelope X q := by rw [Finset.sum_image hinj,Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => envelope_nonneg X q)) hW

lemma abel_identity (f D : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, f i * (D (i+1) - D i)) =
      f n * D n - f 0 * D 0 + ∑ i ∈ range n, (f i - f (i+1)) * D (i+1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,sum_range_succ]; ring

/-- Abel summation for a nonnegative decreasing weight, including the two boundary terms. -/
theorem abel_antitone_bound (f D : ℕ → ℝ) (n : ℕ) {E : ℝ}
    (hf : Antitone f) (hfn : 0 ≤ f n) (hD : ∀ i ≤ n, |D i| ≤ E) :
    |∑ i ∈ range n, f i * (D (i+1) - D i)| ≤ 2 * f 0 * E := by
  have hf0 := hfn.trans (hf (Nat.zero_le n))
  have hd (i : ℕ) : 0 ≤ f i - f (i+1) := sub_nonneg.mpr (hf (Nat.le_succ i))
  have ht (t : ℕ) : (∑ i ∈ range t, (f i - f (i+1))) = f 0 - f t := by
    induction t with
    | zero => simp
    | succ t ih => rw [sum_range_succ,ih]; ring
  have hv : |∑ i ∈ range n, (f i-f (i+1)) * D (i+1)| ≤ (f 0-f n)*E := calc
    _ ≤ ∑ i ∈ range n, |(f i-f (i+1))*D (i+1)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i ∈ range n, (f i-f (i+1))*E := sum_le_sum fun i hi => by
      rw [abs_mul,abs_of_nonneg (hd i)]
      exact mul_le_mul_of_nonneg_left (hD _ (mem_range.mp hi)) (hd i)
    _ = _ := by rw [← sum_mul,ht]
  have hn := mul_le_mul_of_nonneg_left (hD n le_rfl) hfn
  have h0 := mul_le_mul_of_nonneg_left (hD 0 (Nat.zero_le n)) hf0
  rw [abel_identity]
  apply (abs_add_le ..).trans
  have hb := abs_sub (f n * D n) (f 0 * D 0)
  rw [abs_mul,abs_mul,abs_of_nonneg hfn,abs_of_nonneg hf0] at hb
  linarith

lemma sieve_modulus_cutoff {N : ℝ} (hN : 0 < N) {d m e : ℕ}
    (hd : (d : ℝ) ≤ N ^ (3/50 : ℝ)) (hm : (m : ℝ) ≤ N ^ (2/5 : ℝ))
    (he : (e : ℝ) ≤ N ^ (1/50 : ℝ)) : d*m*e ≤ ⌊N ^ (12/25 : ℝ)⌋₊ := by
  apply Nat.le_floor
  push_cast
  calc
    _ ≤ N ^ (3/50 : ℝ) * N ^ (2/5 : ℝ) * N ^ (1/50 : ℝ) := by gcongr
    _ = _ := by rw [← Real.rpow_add hN,← Real.rpow_add hN]; norm_num

/-- The normalized mean of Type I errors is small uniformly for every finite family of
multipliers `a ≤ N^(1/100)`. Each scalar error may use the two logarithmic weight factors
in Step 3 of the proof. `V` is the exact reciprocal mass of the chosen family. -/
theorem normalized_errors (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ (S : Finset ℕ) (R : ℕ → ℝ),
      (∀ a ∈ S, 1 ≤ a ∧ (a : ℝ) ≤ N ^ (1/100 : ℝ)) →
      (∀ a ∈ S, |R a| ≤ (Real.log N)^2 * ∑ q ∈ Icc 1 ⌊N^(12/25 : ℝ)⌋₊, envelope (N/a) q) →
      let V := ∑ a ∈ S, 1 / (a : ℝ)
      |(∑ a ∈ S, R a) / V| ≤ C * N * (Real.log N)^(-A) := by
  obtain ⟨C,hC,hB⟩ := eventually_mean_of_multiplier (A+2) (by linarith)
  refine ⟨C,hC,?_⟩
  filter_upwards [hB,eventually_ge_atTop (2 : ℝ)] with N hN h2
  intro S R ha hR V
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hmain : 0 ≤ C * N * Real.log N^(-A) := by positivity
  have hc (a) (hm : a ∈ S) : |R a| ≤ (C*N*Real.log N^(-A)) * (1/(a:ℝ)) := calc
    _ ≤ (Real.log N)^2 * ∑ q ∈ Icc 1 ⌊N^(12/25 : ℝ)⌋₊, envelope (N/a) q := hR a hm
    _ ≤ (Real.log N)^2 * (C*(N/a)*Real.log N^(-(A+2))) := mul_le_mul_of_nonneg_left
      (hN a (by exact_mod_cast (ha a hm).1) (ha a hm).2) (sq_nonneg _)
    _ = _ := by
      have hh : Real.log N ^ (2 : ℕ) * Real.log N ^ (-(A+2)) = Real.log N ^ (-A) := by
        rw [← Real.rpow_two, ← Real.rpow_add hL]; congr 1; ring
      rw [← hh]; ring
  by_cases hV : V = 0
  · simpa [hV] using hmain
  · have hVp : 0 < V := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ => by positivity) (Ne.symm hV)
    rw [abs_div,abs_of_pos hVp,div_le_iff₀ hVp]
    calc |∑ a ∈ S, R a| ≤ ∑ a ∈ S, |R a| := abs_sum_le_sum_abs ..
         _ ≤ ∑ a ∈ S, (C*N*Real.log N^(-A)) * (1/(a:ℝ)) := Finset.sum_le_sum hc
         _ = _ := by rw [← Finset.mul_sum]

/-- The residue for `he ∣ N - ap` really is a reduced residue class; in particular
the maximum over reduced classes in the BV theorem applies. -/
theorem exists_reduced_class {N a q : ℕ} (hq : 0 < q) (ha : a.Coprime q) (hN : N.Coprime q) :
    ∃ c : ℕ, c < q ∧ c.Coprime q ∧ ∀ p : ℕ, a*p ≤ N → (q ∣ N-a*p ↔ p % q = c) := by
  let : NeZero q := ⟨hq.ne'⟩
  let u := ZMod.unitOfCoprime a ha
  let r : ZMod q := ↑u⁻¹ * (N : ZMod q)
  have hr : IsUnit r := (u⁻¹).isUnit.mul ((ZMod.isUnit_iff_coprime N q).2 hN)
  refine ⟨r.val,r.val_lt,(ZMod.isUnit_iff_coprime r.val q).1 (by rwa [ZMod.natCast_zmod_val]),?_⟩
  intro p hp
  rw [← Nat.modEq_iff_dvd' hp, ← ZMod.natCast_eq_natCast_iff, Nat.cast_mul]
  have heq : p % q = r.val ↔ (p : ZMod q) = r := by
    have hh : p % q = r.val ↔ (p : ZMod q) = (r.val : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff]; change _ ↔ _ = _ % q
      rw [Nat.mod_eq_of_lt r.val_lt]
    simpa only [ZMod.natCast_zmod_val] using hh
  rw [heq]
  change (u : ZMod q) * p = N ↔ (p : ZMod q) = (u⁻¹ : (ZMod q)ˣ) * (N : ZMod q)
  constructor
  · intro h; rw [← h,← mul_assoc,Units.inv_mul,one_mul]
  · intro h; rw [h,← mul_assoc,Units.mul_inv,one_mul]

/-- The actual weighted progression error at `Y = N/a`, tested on arbitrary endpoint
grids and arbitrary decreasing nonnegative prime weights. The outer coefficient times
twice the weight's supremum may be as large as `(log N)^2`. -/
theorem weighted_typeI (A : ℝ) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℝ in atTop, ∀ a : ℝ, 1 ≤ a → a ≤ N^(1/100 : ℝ) →
      ∀ (T : Finset (ℕ × ℕ)) (z : ℝ) (n : ℕ) (c : ℕ × ℕ → ℕ)
        (g : ℕ × ℕ → ℝ) (f y : ℕ × ℕ → ℕ → ℝ),
      (∀ u ∈ T, 0 < u.1 ∧ 0 < u.2) → (∀ u ∈ T, ∀ p ∈ u.1.primeFactors, z < (p : ℝ)) →
      (∀ u ∈ T, ∀ p ∈ u.2.primeFactors, (p : ℝ) ≤ z) →
      (∀ u ∈ T, u.1*u.2 ≤ ⌊N^(12/25 : ℝ)⌋₊) →
      (∀ u ∈ T, c u < u.1*u.2 ∧ (c u).Coprime (u.1*u.2)) →
      (∀ u ∈ T, ∀ i ≤ n, 0 ≤ y u i ∧ y u i ≤ N/a) →
      (∀ u ∈ T, Antitone (f u) ∧ 0 ≤ f u n ∧ |g u| * (2*f u 0) ≤ (Real.log N)^2) →
      |∑ u ∈ T, g u * ∑ i ∈ range n, f u i *
        (discrepancy (y u (i+1)) (u.1*u.2) (c u) - discrepancy (y u i) (u.1*u.2) (c u))| ≤
        C * (N/a) * (Real.log N)^(-A) := by
  obtain ⟨C,hC,hbv⟩ := eventually_mean_of_multiplier (A+2) (by linarith)
  refine ⟨C,hC,?_⟩
  filter_upwards [hbv,eventually_ge_atTop (2 : ℝ)] with N hN h2N a ha haN T z n c g f y hp hr hs hQ hc hy hf
  let m (u : ℕ × ℕ) := u.1*u.2
  let D u i := discrepancy (y u i) (m u) (c u)
  have hinj := rough_smooth_injective T z hp hr hs
  have hsub : T.image m ⊆ Icc 1 ⌊N^(12/25 : ℝ)⌋₊ := by
    intro v hv; obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact mem_Icc.mpr ⟨Nat.mul_pos (hp u hu).1 (hp u hu).2,hQ u hu⟩
  have hone (u) (hu : u ∈ T) : |g u * ∑ i ∈ range n, f u i * (D u (i+1) - D u i)| ≤
      Real.log N ^ 2 * envelope (N/a) (m u) := by
    rw [abs_mul]
    have h := abel_antitone_bound (f u) (D u) n (hf u hu).1 (hf u hu).2.1
      (fun i hi => abs_discrepancy_le (hy u hu i hi).1 (hy u hu i hi).2 (hc u hu).1 (hc u hu).2)
    calc _ ≤ |g u| * (2 * f u 0 * envelope (N/a) (m u)) := mul_le_mul_of_nonneg_left h (abs_nonneg _)
         _ = (|g u| * (2*f u 0)) * envelope (N/a) (m u) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right (hf u hu).2.2 (envelope_nonneg ..)
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun q _ _ => envelope_nonneg (N/a) q)
  calc
    _ ≤ ∑ u ∈ T, |g u * ∑ i ∈ range n, f u i * (D u (i+1) - D u i)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ u ∈ T, Real.log N ^ 2 * envelope (N/a) (m u) := Finset.sum_le_sum hone
    _ = Real.log N ^ 2 * ∑ q ∈ T.image m, envelope (N/a) q := by rw [sum_image hinj,mul_sum]
    _ ≤ Real.log N ^ 2 * (C*(N/a)*Real.log N^(-(A+2))) := mul_le_mul_of_nonneg_left (hsum.trans (hN a ha haN)) (sq_nonneg _)
    _ = _ := by
      have hL : 0 < Real.log N := Real.log_pos (by linarith)
      have hh : Real.log N ^ (2 : ℕ) * Real.log N ^ (-(A+2)) = Real.log N ^ (-A) := by
        rw [← Real.rpow_two, ← Real.rpow_add hL]; congr 1; ring
      rw [← hh]; ring

end GoldbachPreparation.TypeIProgressions
