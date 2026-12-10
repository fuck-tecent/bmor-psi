import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.PrimeWindow
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.SplitCofactors
import Conjectures.Goldbach.Iwaniec1972PrimesSumTwoSquaresPlusOne.AffineSelberg

open Finset Filter Real
namespace IwaniecShift
open Selberg.CentralSelberg

private lemma singular_slope {k q : ℕ} (hk : 0 < k)
    (hgood : ∀ p ∈ k.primeFactors, p % 4 = 1) (hp : q.Prime) (hq : q % 4 = 3) :
    singular (2*(k*q)) ≤ 2 * singular k := by
  have hk2 : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr fun hd => by
    have h := hgood 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,hk.ne'⟩); omega
  have hq2 : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have hkq : q.Coprime k := hp.coprime_iff_not_dvd.mpr fun hd => by
    have h := hgood q (Nat.mem_primeFactors.mpr ⟨hp,hd,hk.ne'⟩); omega
  have h3 : 2<q := by omega
  have hq3 : (3:ℝ) ≤ q := by exact_mod_cast h3
  rw [singular_mul (hk2.mul_right hq2),singular_mul hkq.symm]
  have htwo : singular 2 = 1 := by
    rw [singular,Nat.prime_two.primeFactors,show ({2}:Finset ℕ).filter (fun p => 2<p) = ∅ by decide,prod_empty]
  have hprime : singular q ≤ 2 := by
    rw [singular,hp.primeFactors,filter_eq_self.mpr (fun x hx => (mem_singleton.mp hx) ▸ h3),prod_singleton]
    have h1 : 1/((q:ℝ)-2) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    linarith
  rw [htwo,one_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right hprime (zero_le_one.trans (singular_one_le _))

private lemma pair_indices {ε : ℝ} {N k q : ℕ} (hN : 1 < (N:ℝ)) (hk : 0 < k)
    (hzq : cutoff ε N ≤ q) {r : ℕ} (hr : r ∈ affinePairs N (cutoff ε N) k q) :
    k ≤ ⌊(N:ℝ)^(2*ε)⌋₊ ∧ (∀ p ∈ k.primeFactors, p % 4 = 1) ∧
      q ∈ (Icc (cutoff ε N) ⌊Real.sqrt N⌋₊).filter (fun p => p.Prime ∧ p % 4 = 3) := by
  obtain ⟨hI,hkz,hgood,hp,h3,_⟩ := mem_filter.mp hr
  obtain ⟨hqr,hrY⟩ := mem_Icc.mp hI
  have hn : (0:ℝ)<N := by linarith
  let x := (N:ℝ)^(1/2-ε)
  have hx : 0<x := Real.rpow_pos_of_pos hn _
  have hprod : x^2 * (N:ℝ)^(2*ε) = N := by
    rw [show x^2 = (N:ℝ)^((1/2-ε)*2) from (Real.rpow_mul_natCast hn.le _ _).symm,
      ← Real.rpow_add hn,show (1/2-ε)*2+2*ε=1 by ring,Real.rpow_one]
  have hkN : (k:ℝ)*x^2 ≤ N := calc
    _ ≤ (k:ℝ)*(cutoff ε N:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le (Nat.le_ceil _) _) (by positivity)
    _ ≤ _ := by exact_mod_cast hkz.trans (Nat.div_le_self N 2)
  have hkX : k ≤ ⌊(N:ℝ)^(2*ε)⌋₊ := by
    apply (Nat.le_floor_iff (Real.rpow_nonneg hn.le _)).mpr
    apply le_of_mul_le_mul_right (a := x^2) _ (by positivity)
    rw [mul_comm ((N:ℝ)^(2*ε)),hprod]; exact hkN
  have hbound := (Nat.le_div_iff_mul_le (Nat.mul_pos (Nat.mul_pos (by decide) hk) hp.pos)).mp hrY
  have hqq : q^2 ≤ N := calc
    _ ≤ r*q := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ r*(2*k*q) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))
    _ ≤ N := hbound
  exact ⟨hkX,hgood,mem_filter.mpr ⟨mem_Icc.mpr ⟨hzq,(Nat.le_floor_iff (Real.sqrt_nonneg _)).mpr
    ((Real.le_sqrt (by positivity) hn.le).mpr (by exact_mod_cast hqq))⟩,hp,h3⟩⟩

/-- Uniform exceptional-pair estimate at the half-dimensional cutoff. -/
theorem pair_bound :
    ∃ U : ℝ, 0 < U ∧ ∀ ε : ℝ, 0 < ε → ε < 1/6 → ∀ᶠ N : ℕ in atTop,
      pairCountSum N (cutoff ε N) ≤ U * ε * Real.sqrt ε * N /
        ((Real.log N)^((3:ℝ)/2)) := by
  obtain ⟨C,hC,hcof⟩ := split_cofactor_bound
  obtain ⟨Y₀,hY₀⟩ := eventually_atTop.mp Selberg.affine_prime_bound
  refine ⟨74052 * 3 * C * Real.sqrt 2, by positivity, ?_⟩
  intro ε he he'
  have ht := (tendsto_rpow_atTop (by linarith : 0 < 1/2-ε)).comp tendsto_natCast_atTop_atTop
  have ht' := (tendsto_rpow_atTop (by linarith : 0 < 2*ε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (Y₀:ℝ),ht'.eventually_ge_atTop 2,
      inert_prime_window he he',eventually_ge_atTop (3:ℕ)] with N hlarge hX2 hqsum hN
  let z := cutoff ε N
  let X := ⌊(N:ℝ)^(2*ε)⌋₊
  let T := (Icc 1 X).filter fun k => ∀ p ∈ k.primeFactors, p % 4 = 1
  let Q := (Icc z ⌊Real.sqrt N⌋₊).filter fun p => p.Prime ∧ p % 4 = 3
  let H := 74052 * (N:ℝ) / (Real.log N)^2
  let M (v : ℕ × ℕ) := ((affinePairs N z v.1 v.2).card:ℝ)
  have hn : (1:ℝ)<N := by exact_mod_cast (show 1<N by omega)
  have hlog := Real.log_pos hn
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hz : (N:ℝ)^(1/2-ε) ≤ z := Nat.le_ceil _
  have hYz : Y₀ ≤ z := by exact_mod_cast hlarge.trans hz
  have hzpos : (0:ℝ)<z := (Real.rpow_pos_of_pos (by linarith) _).trans_le hz
  have hzlog := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hz
  rw [Real.log_rpow (by linarith)] at hzlog
  have hthird : Real.log N / 3 ≤ Real.log z := by
    nlinarith only [hzlog,mul_nonneg (sub_nonneg.mpr he'.le) hlog.le]
  have hrestrict : pairCountSum N z ≤ ∑ v ∈ T ×ˢ Q, M v := by
    change (∑ v ∈ (Icc 1 (N/2)) ×ˢ (Icc z N), M v) ≤ _
    classical
    rw [← sum_filter_ne_zero (s := (Icc 1 (N/2)) ×ˢ (Icc z N)) (f := M)]
    apply sum_le_sum_of_subset_of_nonneg _ (fun v _ _ => Nat.cast_nonneg _)
    intro v hv'
    obtain ⟨hv,hv0⟩ := mem_filter.mp hv'
    obtain ⟨hk,hq⟩ := mem_product.mp hv
    obtain ⟨r,hr⟩ := card_pos.mp (show 0<(affinePairs N z v.1 v.2).card by
      by_contra! h; exact hv0 (by simp [M, Nat.eq_zero_of_le_zero h]))
    obtain ⟨hkX,hg,hQ⟩ := pair_indices hn (mem_Icc.mp hk).1 (mem_Icc.mp hq).1 hr
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hk).1,hkX⟩,hg⟩,hQ⟩
  have hpoint (k : ℕ) (hk : k ∈ T) (q : ℕ) (hq : q ∈ Q) :
      M (k,q) ≤ H * (singular k / k) * (1/(q:ℝ)) := by
    obtain ⟨hkI,hg⟩ := mem_filter.mp hk
    have hk1 := (mem_Icc.mp hkI).1
    obtain ⟨hqI,hp,h3⟩ := mem_filter.mp hq
    let Y := N/(2*k*q)
    by_cases hne : (affinePairs N z k q).Nonempty
    · obtain ⟨r,hr⟩ := hne
      obtain ⟨hqr,hrY⟩ := mem_Icc.mp (mem_filter.mp hr).1
      have hzy : z ≤ Y := (mem_Icc.mp hqI).1.trans (by omega)
      have hyl : Real.log N / 3 ≤ Real.log Y := hthird.trans (Real.log_le_log hzpos (by exact_mod_cast hzy))
      have hs := hY₀ Y (hYz.trans hzy) (k*q) (Nat.mul_pos hk1 hp.pos)
      have hsub : affinePairs N z k q ⊆ Selberg.affinePrimeSet Y (k*q) := by
        intro s hh
        obtain ⟨hI,_,_,_,_,hsp,_,hpair⟩ := mem_filter.mp hh
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(by have := (mem_Icc.mp hI).1; omega),(mem_Icc.mp hI).2⟩,
          hsp,by simpa [mul_assoc] using hpair⟩
      have hcm : M (k,q) ≤ (Selberg.affinePrimeSet Y (k*q)).card := by
        dsimp only [M]; exact_mod_cast card_le_card hsub
      have hnon : 0 ≤ M (k,q) := Nat.cast_nonneg _
      have hxlog : (Real.log N)^2 ≤ 9*(Real.log Y)^2 := by
        have hf : Real.log N ≤ 3*Real.log Y := by linarith
        nlinarith only [pow_le_pow_left₀ hlog.le hf 2]
      have hyN : (Y:ℝ)*(k:ℝ)*q ≤ N := by
        have hh := Nat.div_mul_le_self N (2*k*q)
        have hkq : k*q ≤ 2*k*q := Nat.mul_le_mul_right q (by omega)
        exact_mod_cast (show Y*k*q ≤ N by rw [Nat.mul_assoc]; exact (Nat.mul_le_mul_left _ hkq).trans hh)
      have hsing := singular_slope hk1 hg hp h3
      have hsize : M (k,q) * (Real.log N)^2 ≤ 74052 * singular k * Y := by
        nlinarith only [mul_le_mul_of_nonneg_left hxlog hnon,
          mul_le_mul_of_nonneg_right hcm (sq_nonneg (Real.log Y)),hs,
          mul_le_mul_of_nonneg_right hsing (Nat.cast_nonneg (α := ℝ) Y)]
      dsimp only [H]
      have hkpos : (0:ℝ)<k := by exact_mod_cast hk1
      have hqpos : (0:ℝ)<q := by exact_mod_cast hp.pos
      field_simp
      have h1 := mul_le_mul_of_nonneg_right hsize (mul_nonneg hkpos.le hqpos.le)
      have h2 := mul_le_mul_of_nonneg_left hyN (zero_le_one.trans (singular_one_le k))
      nlinarith only [h1,h2]
    · rw [show M (k,q) = 0 by simp [M,not_nonempty_iff_eq_empty.mp hne]]
      exact mul_nonneg (mul_nonneg hH (div_nonneg (zero_le_one.trans (singular_one_le k))
        (Nat.cast_nonneg _))) (by positivity)
  have hx2 : 2 ≤ X := (Nat.le_floor_iff (Real.rpow_nonneg (by positivity) _)).mpr (by exact_mod_cast hX2)
  have hxlog := Real.log_le_log (show 0<(X:ℝ) by exact_mod_cast (show 0<X by omega))
    (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  rw [Real.log_rpow (by linarith)] at hxlog
  have hT := (hcof X hx2).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hxlog) hC.le)
  change (∑ k ∈ T, singular k / k) ≤ _ at hT
  change (∑ q ∈ Q, (1:ℝ)/q) ≤ _ at hqsum
  have hfac : (∑ v ∈ T ×ˢ Q, M v) ≤ H * (∑ k ∈ T, singular k/k) * ∑ q ∈ Q, (1:ℝ)/q := by
    calc _ ≤ ∑ v ∈ T ×ˢ Q, H * (singular v.1 / v.1) * (1/(v.2:ℝ)) :=
          sum_le_sum fun v hv => hpoint v.1 (mem_product.mp hv).1 v.2 (mem_product.mp hv).2
         _ = _ := by simp [sum_product,← mul_sum,← sum_mul]
  have hscale : (Real.log N)^((3:ℝ)/2) * Real.sqrt (Real.log N) = (Real.log N)^2 := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hlog]; norm_num
  refine (hrestrict.trans hfac).trans ((mul_le_mul
      (mul_le_mul_of_nonneg_left hT hH) hqsum (sum_nonneg fun _ _ => by positivity)
      (by positivity)).trans ?_)
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*ε),Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  apply (le_div_iff₀ (Real.rpow_pos_of_pos hlog _)).mpr
  dsimp [H]
  calc _ = (74052 * (3*C*Real.sqrt 2) * ε * Real.sqrt ε * N) *
          (((Real.log N)^((3:ℝ)/2)*Real.sqrt (Real.log N))/(Real.log N)^2) := by ring
       _ ≤ _ := by rw [hscale,div_self (by positivity)]; ring_nf; rfl

end IwaniecShift
