import Conjectures.Goldbach.WeakChenUnrestrictedComplementMass.ChenPrimeHarmonicBlock

/-!
A sharp upper bound for products of two ordered primes above a power cutoff.
The lower prime is split into finitely many bands on a logarithmic scale.
The harmonic masses telescope after comparison with log u − log (1−u).
Only the prime number theorem and the prime-block limit are needed.

The partition identity is adapted from Goldbach-Proofs,
Chen1973SwitchedP3IntegralUpperBound/ChenOuterPrimeMass.lean,
revision c6a5a42cd0b842eec733443a0beacaa839792dba, Apache-2.0.
Modified by Tazocin for reuse on the inner prime.
-/

noncomputable section
namespace ChenMass

open Finset Filter ChenP3
open scoped Classical Topology

private def oddsLog (x : ℝ) := Real.log x - Real.log (1-x)

private theorem odds_cell {u v δ : ℝ} (hu : 0 < u) (h : u ≤ v) (hv : v ≤ 1/2)
    (hd : 0 < δ) (hgap : v-u ≤ δ/2) :
    (1+δ)/(1-v)*Real.log (v/u) ≤ (1+δ)^2 * (oddsLog v - oddsLog u) := by
  have hv' : 0 < v := hu.trans_le h
  have hx : 0 < 1-u := by linarith
  have hy : 0 < 1-v := by linarith
  let L := Real.log (v/u)
  let R := Real.log ((1-u)/(1-v))
  have hL : u * L ≤ v-u := by
    calc
      _ ≤ u * (v/u - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hv' hu)) hu.le
      _ = _ := by field_simp
  have hR : v-u ≤ (1-u)*R := by
    calc
      _ = (1-u)*(1-((1-u)/(1-v))⁻¹) := by rw [inv_div]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.one_sub_inv_le_log_of_pos (div_pos hx hy)) hx.le
  have hpos : 0 ≤ L + R := add_nonneg
    (Real.log_nonneg ((one_le_div hu).mpr h))
    (Real.log_nonneg ((one_le_div hy).mpr (by linarith)))
  have hm : 1-u ≤ (1+δ)*(1-v) := by
    nlinarith only [hgap,mul_nonneg hd.le (sub_nonneg.mpr hv)]
  have hb : L / (1-v) ≤ (1+δ)*(L+R) := by
    apply (div_le_iff₀ hy).mpr
    calc
      _ ≤ (1-u)*(L+R) := by linarith only [hL,hR]
      _ ≤ (1+δ)*(1-v)*(L+R) := mul_le_mul_of_nonneg_right hm hpos
      _ = _ := by ring
  have he : oddsLog v - oddsLog u = L + R := by
    unfold oddsLog L R
    rw [Real.log_div hv'.ne' hu.ne',Real.log_div hx.ne' hy.ne']
    ring
  rw [he,div_mul_eq_mul_div,mul_div_assoc,sq,mul_assoc]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

private theorem odds_mesh {τ δ : ℝ} (ht : 0 < τ) (ht' : τ < 1/2) (hd : 0 < δ) :
    ∃ (M : ℕ) (x : ℕ → ℝ), Monotone x ∧ x 0 = τ ∧ x M = 1/2 ∧
      (∑ j ∈ range M, (1+δ)/(1-x (j+1))*Real.log (x (j+1)/x j)) ≤
        (1+δ)^2 * Real.log ((1-τ)/τ) := by
  have hw := sub_pos.mpr ht'
  obtain ⟨M,hM⟩ := exists_nat_gt ((1/2-τ)/(δ/2))
  have hp := (div_pos hw (half_pos hd)).trans hM
  let a := (1/2-τ)/(M:ℝ)
  let x := fun j : ℕ => τ + j*a
  have ha : 0 < a := div_pos hw hp
  have he : a ≤ δ/2 := (div_le_iff₀ hp).mpr (by
    rw [mul_comm]
    exact ((div_lt_iff₀ (half_pos hd)).mp hM).le)
  have hm : Monotone x := by intro i j hij; unfold x; gcongr
  have hx : x 0 = τ := by simp [x]
  have hx' : x M = 1/2 := by unfold x a; field_simp; ring
  refine ⟨M,x,hm,hx,hx',?_⟩
  calc
    _ ≤ ∑ j ∈ range M,(1+δ)^2*(oddsLog (x (j+1))-oddsLog (x j)) := by
      refine sum_le_sum fun j hj => odds_cell ?_ (hm (Nat.le_succ j)) ?_ hd ?_
      · exact ht.trans_le (hx.symm.trans_le (hm (Nat.zero_le j)))
      · exact (hm (Nat.succ_le_of_lt (mem_range.mp hj))).trans_eq hx'
      · have hg : x (j+1)-x j = a := by unfold x; push_cast; ring
        exact hg.trans_le he
    _ = _ := by
      rw [← mul_sum,sum_range_sub (fun j => oddsLog (x j)),hx,hx']
      unfold oddsLog
      rw [Real.log_div (by linarith : (1-τ) ≠ 0) ht.ne',show (1:ℝ)-1/2=1/2 by norm_num]
      ring

private theorem inner_pi (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ y : ℝ in atTop, (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (1+δ)*y / Real.log y := by
  have hden : ∀ᶠ y : ℝ in atTop, y / Real.log y ≠ 0 := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with y hy
    exact (div_pos (zero_lt_one.trans hy) (Real.log_pos hy)).ne'
  have hl := (Asymptotics.isEquivalent_iff_tendsto_one hden).mp Nat.isEquivalent_primeCounting
  filter_upwards [hl.eventually_lt_const (lt_add_of_pos_right _ hd),
    eventually_gt_atTop (1:ℝ)] with y h hy
  rw [mul_div_assoc]
  exact ((div_lt_iff₀ (div_pos (zero_lt_one.trans hy) (Real.log_pos hy))).mp h).le

private theorem inner_pi_weight (T : ℕ) (hT : 1 < (T:ℝ)) {δ : ℝ} (hd : 0 < δ)
    (hp : ∀ y : ℝ, (T:ℝ) ^ (1/2:ℝ) ≤ y →
      (Nat.primeCounting ⌊y⌋₊ : ℝ) ≤ (1+δ)*y / Real.log y)
    {u v : ℝ} (hv : v ≤ 1/2) (q : ℕ) (hq : q ∈ primeBlock (T:ℝ) u v) :
    (Real.log T/T) * (Nat.primeCounting ⌊(T:ℝ)/q⌋₊ : ℝ) ≤
      (1+δ)/(1-v) * (1/(q:ℝ)) := by
  have ht := zero_lt_one.trans hT
  have hlog := Real.log_pos hT
  have h₁ : 0 < 1-v := by linarith
  obtain ⟨hprime,_,hqv⟩ := mem_primeBlock.mp hq
  have hq' : (0:ℝ) < q := by exact_mod_cast hprime.pos
  have h₀ : (T:ℝ)^(1-v) ≤ (T:ℝ)/q := by
    apply (le_div_iff₀ hq').mpr
    calc
      _ ≤ (T:ℝ)^(1-v)*(T:ℝ)^v :=
        mul_le_mul_of_nonneg_left hqv.le (by positivity)
      _ = _ := by rw [← Real.rpow_add ht,sub_add_cancel,Real.rpow_one]
  have hπ := hp ((T:ℝ)/q)
    ((Real.rpow_le_rpow_of_exponent_le hT.le (by linarith : (1:ℝ)/2 ≤ 1-v)).trans h₀)
  have hl := Real.log_le_log (by positivity) h₀
  rw [Real.log_rpow ht] at hl
  refine (mul_le_mul_of_nonneg_left (hπ.trans
    (div_le_div_of_nonneg_left (by positivity) (mul_pos h₁ hlog) hl))
    (div_nonneg hlog.le ht.le)).trans_eq ?_
  field_simp

private theorem inner_card {T : ℕ} {τ : ℝ} {S : Finset (ℕ × ℕ)}
    (hs : ∀ v ∈ S, v.1.Prime ∧ v.2.Prime ∧ (T:ℝ)^τ ≤ v.1 ∧
      v.1 < v.2 ∧ v.1*v.2 ≤ T) :
    S.card ≤ ∑ q ∈ primeBlock T τ (1/2), Nat.primeCounting ⌊(T:ℝ)/q⌋₊ := by
  let B := (primeBlock T τ (1/2)).sigma fun q => Nat.primesLE ⌊(T:ℝ)/q⌋₊
  let f : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun v => (v.1,v.2)
  have hu : S ⊆ B.image f := by
    rintro ⟨q,r⟩ h
    obtain ⟨hq,hr,hlo,hle,hprod⟩ := hs _ h
    change q*r ≤ T at hprod
    have hqq : q*q < T := (Nat.mul_lt_mul_of_pos_left hle hq.pos).trans_le hprod
    have hhi : (q:ℝ) < (T:ℝ) ^ (1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.lt_sqrt_of_sq_lt (by rw [sq]; exact_mod_cast hqq)
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq.pos
    have hcut : (r:ℝ) ≤ (T:ℝ)/q := by
      apply (le_div_iff₀ hq').mpr
      rw [mul_comm]
      exact_mod_cast hprod
    exact mem_image.mpr ⟨⟨q,r⟩,mem_sigma.mpr ⟨mem_primeBlock.mpr ⟨hq,hlo,hhi⟩,
      Nat.mem_primesLE.mpr ⟨Nat.le_floor hcut,hr⟩⟩,rfl⟩
  refine ((card_le_card hu).trans card_image_le).trans_eq ?_
  unfold B
  rw [card_sigma]
  simp only [Nat.primesLE_card_eq_primeCounting]

private theorem short_diff {X a b : ℝ} (hX : 1 ≤ X) (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ q ∈ primeBlock X a b, f q =
      (∑ q ∈ strictPrimes (X^b),f q) - ∑ q ∈ strictPrimes (X^a),f q := by
  apply sum_sdiff_eq_sub
  intro p hp
  obtain ⟨pr,hp'⟩ := mem_strictPrimes.mp hp
  exact mem_strictPrimes.mpr ⟨pr,hp'.trans_le (Real.rpow_le_rpow_of_exponent_le hX hab)⟩

theorem primeBlock_partition (M : ℕ) (t : ℕ → ℝ) (ht : Monotone t)
    {X : ℝ} (hX : 1 ≤ X) (f : ℕ → ℝ) :
    ∑ q ∈ primeBlock X (t 0) (t M), f q =
      ∑ j ∈ range M, ∑ q ∈ primeBlock X (t j) (t (j+1)), f q := by
  rw [short_diff hX (ht (Nat.zero_le M))]
  symm
  calc
    _ = ∑ j ∈ range M, ((∑ q ∈ strictPrimes (X^(t (j+1))),f q) -
          ∑ q ∈ strictPrimes (X^(t j)),f q) :=
      sum_congr rfl (fun j _ => short_diff hX (ht (Nat.le_succ j)) f)
    _ = _ := sum_range_sub (fun j => ∑ q ∈ strictPrimes (X^(t j)),f q) M


/-- A sharp eventual upper estimate for any family of ordered pairs of primes.
The first prime can have any fixed positive logarithmic cutoff below one half. -/
theorem semiprime_mass_upper {τ c : ℝ} (ht : 0 < τ) (ht' : τ < 1/2) (hc : 1 < c) :
    ∀ᶠ T : ℕ in atTop, ∀ S : Finset (ℕ × ℕ),
      (∀ v ∈ S, v.1.Prime ∧ v.2.Prime ∧ (T:ℝ)^τ ≤ v.1 ∧
        v.1 < v.2 ∧ v.1*v.2 ≤ T) →
      (S.card:ℝ) ≤ c * ((T:ℝ)/Real.log T) * Real.log ((1-τ)/τ) := by
  let δ := (min c 2 - 1)/4
  have hd : 0 < δ := by unfold δ; linarith [lt_min hc (by norm_num : (1:ℝ) < 2)]
  have hpow : (1+δ)^2 < c := by
    have h₁ : 1+4*δ ≤ c := by unfold δ; linarith [min_le_left c 2]
    have h₂ : δ ≤ 1/4 := by unfold δ; linarith [min_le_right c 2]
    nlinarith only [h₁,hd,mul_nonneg hd.le (show 0 ≤ 1-δ by linarith)]
  obtain ⟨M,x,hm,hx,hx',hmesh⟩ := odds_mesh ht ht' hd
  let K (j : ℕ) := (1+δ)/(1-x (j+1))
  let H (T j : ℕ) := ∑ q ∈ primeBlock T (x j) (x (j+1)), 1/(q:ℝ)
  have hpos (j : ℕ) : 0 < x j := ht.trans_le (hx.symm.trans_le (hm (Nat.zero_le j)))
  have hlim (j : ℕ) : Tendsto (fun T => K j * H T j) atTop
      (𝓝 (K j * Real.log (x (j+1)/x j))) :=
    ((primeBlock_tendsto (hpos j) (hm (Nat.le_succ j))).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (K j)
  have hsum : Tendsto (fun T => ∑ j ∈ range M, K j * H T j) atTop
      (𝓝 (∑ j ∈ range M, K j * Real.log (x (j+1)/x j))) :=
    tendsto_finsetSum _ (fun j _ => hlim j)
  have hp : 0 < Real.log ((1-τ)/τ) := Real.log_pos ((one_lt_div ht).mpr (by linarith))
  have hev := hsum.eventually_lt_const (hmesh.trans_lt (mul_lt_mul_of_pos_right hpow hp))
  obtain ⟨z,hz⟩ := eventually_atTop.1 (inner_pi δ hd)
  have hlimT : Tendsto (fun T : ℕ => (T:ℝ)^(1/2:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlimT.eventually (eventually_ge_atTop z),
    eventually_ge_atTop (2:ℕ),hev] with T hlarge hT hs S hS
  have hT₁ : (1:ℝ) < T := by exact_mod_cast hT
  have hT₀ := zero_lt_one.trans hT₁
  have hlog := Real.log_pos hT₁
  have hpT := fun y (hy : (T:ℝ)^(1/2:ℝ) ≤ y) => hz y (hlarge.trans hy)
  have hcount : (S.card : ℝ) ≤ ∑ q ∈ primeBlock T τ (1/2),
      (Nat.primeCounting ⌊(T:ℝ)/q⌋₊ : ℝ) := by exact_mod_cast inner_card hS
  have hpart := primeBlock_partition M x hm hT₁.le (fun q =>
    (Nat.primeCounting ⌊(T:ℝ)/q⌋₊ : ℝ))
  rw [hx,hx'] at hpart
  rw [hpart] at hcount
  have hn : (Real.log T / T)*(S.card:ℝ) ≤ c*Real.log ((1-τ)/τ) := by
    refine (mul_le_mul_of_nonneg_left hcount (div_nonneg hlog.le hT₀.le)).trans ?_
    refine le_trans ?_ hs.le
    rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    unfold H
    rw [mul_sum,mul_sum]
    exact sum_le_sum (inner_pi_weight T hT₁ hd hpT
      ((hm (Nat.succ_le_of_lt (mem_range.mp hj))).trans_eq hx'))
  calc
    _ = ((Real.log T / T)*(S.card:ℝ)) * ((T:ℝ)/Real.log T) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right hn (div_nonneg hT₀.le hlog.le)).trans_eq (by ring)

end ChenMass
end
