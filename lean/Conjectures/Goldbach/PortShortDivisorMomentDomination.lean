import Mathlib

-- Independent proof of the estimate in Nero-17, goldbach-below-two,
-- ShortAPDivisor.lean, tau_pow_le_short_divisors, at commit 42aa1e5976dce65dc63631490c0f67958089c104.
-- https://github.com/Nero-17/goldbach-below-two/blob/42aa1e5976dce65dc63631490c0f67958089c104/lean/GoldbachBelowTwo/Distribution/R2/KernelReduction/ShortAPDivisor.lean#L478
-- Each step removes a divisor just beyond the cutoff, costing one prime
-- and a short divisor. This gives the stronger exponents 8 and 9.

private noncomputable def shortTau (a : ℕ) : ℝ := a.divisors.card

private theorem shortTau_mul (a b : ℕ) :
    shortTau (a*b) ≤ shortTau a * shortTau b := by
  have sub : (a*b).divisors ⊆
      (a.divisors ×ˢ b.divisors).image (fun z => z.1 * z.2) := by
    intro x hx
    obtain ⟨hd, hn⟩ := Nat.mem_divisors.mp hx
    obtain ⟨i,j,hi,hj,he⟩ := exists_dvd_and_dvd_of_dvd_mul hd
    have ha : a ≠ 0 := left_ne_zero_of_mul hn
    have hb : b ≠ 0 := right_ne_zero_of_mul hn
    exact Finset.mem_image.mpr ⟨(i,j), Finset.mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hi, ha⟩, Nat.mem_divisors.mpr ⟨hj, hb⟩⟩, he.symm⟩
  have h := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_product] at h
  unfold shortTau
  exact_mod_cast h

private theorem remove_short_factor {m : ℕ} {h : ℝ} (hh : 1 ≤ h) (hm : h < (m : ℝ)) :
    ∃ a p r : ℕ, m = (a * p) * r ∧ (a : ℝ) ≤ h ∧ p.Prime ∧ h < ((a*p : ℕ) : ℝ) := by
  have hm0 : m ≠ 0 := by
    intro he
    rw [he, Nat.cast_zero] at hm
    linarith
  let S := m.divisors.filter (fun i : ℕ => (i : ℝ) ≤ h)
  have h1 : 1 ∈ S := Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hm0, by simpa using hh⟩
  obtain ⟨a, ha, hmax⟩ := Finset.exists_max_image S (fun i => i) ⟨1,h1⟩
  obtain ⟨had, hah⟩ := Finset.mem_filter.mp ha
  have ha0 : 0 < a := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp had).1 (Nat.pos_of_ne_zero hm0)
  obtain ⟨b, he⟩ := (Nat.mem_divisors.mp had).1
  have hb : b ≠ 1 := by
    intro hb
    rw [hb, mul_one] at he
    exact (not_lt_of_ge hah) (he ▸ hm)
  obtain ⟨p, hp, r, hr⟩ := Nat.exists_prime_and_dvd hb
  have heq : m = (a*p)*r := by rw [he, hr, mul_assoc]
  refine ⟨a,p,r,heq,hah,hp,lt_of_not_ge fun hap => ?_⟩
  have hx : a*p ∈ S := Finset.mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨⟨r,heq⟩, hm0⟩, hap⟩
  exact (not_le_of_gt (lt_mul_of_one_lt_right ha0 hp.one_lt)) (hmax _ hx)

private theorem short_cutoff_bound {h D : ℝ} (hh : 1 ≤ h) (hD : 1 ≤ D)
    (k m : ℕ) (hm : (m : ℝ) ≤ h^k)
    (hmax : ∀ a : ℕ, a ∣ m → (a : ℝ) ≤ h → shortTau a ≤ D) :
    shortTau m ≤ (2*D)^k * D := by
  have hD0 : 0 ≤ D := by linarith
  induction k generalizing m with
  | zero =>
    rw [pow_zero, one_mul]
    rw [pow_zero] at hm
    exact hmax m dvd_rfl (hm.trans hh)
  | succ k ih =>
    by_cases hsmall : (m : ℝ) ≤ h
    · exact (hmax m dvd_rfl hsmall).trans (le_mul_of_one_le_left hD0
        (one_le_pow₀ (by linarith : 1 ≤ 2*D)))
    obtain ⟨a,p,r,he,hah,hp,hap⟩ := remove_short_factor hh (lt_of_not_ge hsmall)
    have hrh : (r : ℝ) ≤ h^k := by
      apply le_of_mul_le_mul_left _ (by linarith : 0 < h)
      calc
        h * (r : ℝ) ≤ ((a*p : ℕ) : ℝ) * (r : ℝ) := by gcongr
        _ = (m : ℝ) := by rw [he, Nat.cast_mul (a*p) r]
        _ ≤ h * h^k := by rwa [pow_succ'] at hm
    have hr : r ∣ m := he.symm ▸ dvd_mul_left r (a*p)
    have ha : a ∣ m := ⟨p*r, by rw [he,mul_assoc]⟩
    have hrec := ih r hrh (fun x hxr => hmax x (hxr.trans hr))
    have hp2 : shortTau p ≤ 2 := by
      unfold shortTau
      rw [hp.divisors]
      exact_mod_cast (Finset.card_le_two : ({1,p} : Finset ℕ).card ≤ 2)
    have hblock : shortTau (a*p) ≤ 2*D := by
      rw [mul_comm 2]
      exact (shortTau_mul a p).trans (mul_le_mul (hmax a ha hah) hp2
        (by unfold shortTau; positivity) hD0)
    calc
      shortTau m = shortTau ((a*p)*r) := by rw [he]
      _ ≤ shortTau (a*p) * shortTau r := shortTau_mul _ _
      _ ≤ (2*D) * ((2*D)^k * D) := mul_le_mul hblock hrec
        (by unfold shortTau; positivity) (by positivity)
      _ = (2*D)^(k+1)*D := by rw [pow_succ',← mul_assoc (2*D) _ D]

theorem Conjectures.Goldbach.PortShortDivisorMomentDomination : (by
  classical
  exact
    let tau := fun n : ℕ => (n.divisors.card : ℝ)
    ∀ (h : ℝ), 1 ≤ h → ∀ (n : ℕ), 1 ≤ n → (n : ℝ) ≤ h ^ 8 →
      ∀ C : ℕ, tau n ^ C ≤ (2 : ℝ) ^ (16 * C) *
        ∑ d ∈ n.divisors.filter (fun d : ℕ => (d : ℝ) ≤ h), tau d ^ (17 * C)) := by
  intro tau h hh n hn hnh C
  let S := n.divisors.filter (fun i : ℕ => (i : ℝ) ≤ h)
  have h1 : 1 ∈ S := Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr (by omega), by simpa using hh⟩
  obtain ⟨d, hd, hmax⟩ := Finset.exists_max_image S shortTau ⟨1,h1⟩
  have hd1 : 1 ≤ shortTau d := by simpa [shortTau] using hmax 1 h1
  have hb := short_cutoff_bound hh hd1 8 n hnh (fun a ha hah =>
    hmax a (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨ha, by omega⟩, hah⟩))
  have ht : shortTau n ≤ (2:ℝ)^16 * shortTau d ^ 17 := by
    calc
      shortTau n ≤ (2*shortTau d)^8 * shortTau d := hb
      _ = (2:ℝ)^8 * shortTau d ^ 9 := by rw [mul_pow, pow_succ (shortTau d) 8, mul_assoc]
      _ ≤ (2:ℝ)^16 * shortTau d ^ 17 := by gcongr <;> norm_num
  have hs : shortTau d ^ (17*C) ≤ ∑ i ∈ S, shortTau i ^ (17*C) :=
    Finset.single_le_sum (f := fun i => shortTau i ^ (17*C)) (fun i _ => by unfold shortTau; positivity) hd
  calc
    shortTau n ^ C ≤ ((2:ℝ)^16 * shortTau d ^ 17)^C :=
      pow_le_pow_left₀ (by unfold shortTau; positivity) ht C
    _ = (2:ℝ)^(16*C) * shortTau d ^ (17*C) := by rw [mul_pow, ← pow_mul, ← pow_mul]
    _ ≤ (2:ℝ)^(16*C) * ∑ i ∈ S, shortTau i ^ (17*C) :=
      mul_le_mul_of_nonneg_left hs (by positivity)


