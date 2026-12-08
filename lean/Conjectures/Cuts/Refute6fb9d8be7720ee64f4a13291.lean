import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

section

namespace PrimeDrift

noncomputable def R (n : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime),
    Real.log (p : ℝ) * Real.log ((n-p : ℕ) : ℝ)

def primeMods (Y : ℕ) : Finset ℕ := (Finset.Ioc Y (2*Y)).filter Nat.Prime

def window (T : ℕ) : Finset ℕ := (Finset.Ioc (2*T) (4*T)).filter Even

noncomputable def residueMass (q a T : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc (q*T) (2*(q*T))).filter (fun p => p.Prime ∧ p % q = a),
    Real.log (p : ℝ)

end PrimeDrift

end

section

open Filter Finset

namespace PrimeDrift

private noncomputable def apPrefix (q a X : ℕ) : ℝ :=
  ∑ n ∈ (range (X + 1)).filter (fun n => n % q = a), ArithmeticFunction.vonMangoldt n

private theorem residue_vonMangoldt_le (q a T : ℕ) :
    apPrefix q a (2*(q*T)) - apPrefix q a (q*T) ≤
      residueMass q a T + (Chebyshev.psi (2*(q*T) : ℕ) - Chebyshev.theta (2*(q*T) : ℕ)) := by
  classical
  let lo := q*T
  let hi := 2*lo
  let S := (Ioc lo hi).filter (fun n : ℕ => n % q = a)
  have hi_eq : Ioc lo hi = Ico (lo+1) (hi+1) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  have hdiff : apPrefix q a hi - apPrefix q a lo = ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    simp only [apPrefix, S, sum_filter, hi_eq]
    exact (sum_Ico_eq_sub _ (by dsimp [hi]; omega : lo+1 ≤ hi+1)).symm
  have hpr : S.filter Nat.Prime = (Ioc (q*T) (2*(q*T))).filter
      (fun p : ℕ => p.Prime ∧ p % q = a) := by
    ext p
    simp [S, hi, lo, and_assoc, and_left_comm, and_comm]
  have hprime : (∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n) =
      residueMass q a T := by
    rw [hpr]
    apply sum_congr rfl
    intro n hn
    exact ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hn).2.1
  have hrest : (∑ n ∈ S.filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n) ≤
      Chebyshev.psi (hi:ℝ) - Chebyshev.theta (hi:ℝ) := by
    rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
    apply sum_le_sum_of_subset_of_nonneg
    · intro n hn
      rcases mem_filter.mp hn with ⟨hn, hnp⟩
      have hint := mem_Ioc.mp (mem_filter.mp hn).1
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, hint.2⟩, hnp⟩
    · exact fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
  change apPrefix q a hi - apPrefix q a lo ≤ residueMass q a T + _
  rw [hdiff, ← sum_filter_add_sum_filter_not S Nat.Prime, hprime]
  exact add_le_add le_rfl hrest

private theorem size_bounds {Y q X : ℕ} (hY : 2 ≤ Y) (hq : 0 < q) (hqY : q ≤ 2*Y)
    (hX : 2 ≤ X) (hXh : X ≤ 2*(q*Y^15)) :
    Real.sqrt (X:ℝ) ≤ 2*(Y:ℝ)^8 ∧
    Real.log (2*(q:ℝ)*(X:ℝ)) ≤ 25*(Y:ℝ) ∧
    Real.log (X:ℝ) ≤ 25*(Y:ℝ) := by
  have hy : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hy0 : 0 < (Y:ℝ) := by positivity
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hx0 : 0 < (X:ℝ) := by positivity
  have hqr : (q:ℝ) ≤ 2*Y := by exact_mod_cast hqY
  have hxr : (X:ℝ) ≤ 2*((q:ℝ)*Y^15) := by exact_mod_cast hXh
  have hx' : (X:ℝ) ≤ 4*(Y:ℝ)^16 := calc
    _ ≤ 2*((q:ℝ)*Y^15) := hxr
    _ ≤ 2*((2*(Y:ℝ))*Y^15) := by gcongr
    _ = _ := by ring
  have hroot : Real.sqrt (X:ℝ) ≤ 2*(Y:ℝ)^8 := by
    apply (Real.sqrt_le_left (by positivity)).2
    convert hx' using 1
    ring
  have harg : 2*(q:ℝ)*(X:ℝ) ≤ 16*(Y:ℝ)^17 := calc
    _ ≤ 2*(2*(Y:ℝ))*(4*(Y:ℝ)^16) := by gcongr
    _ = _ := by ring
  have hlog : Real.log (2*(q:ℝ)*(X:ℝ)) ≤ 25*(Y:ℝ) := calc
    _ ≤ Real.log (16*(Y:ℝ)^17) := Real.log_le_log (by positivity) harg
    _ = Real.log 16 + 17*Real.log (Y:ℝ) := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ hy0.ne'), Real.log_pow]; norm_num
    _ ≤ 25*(Y:ℝ) := by
      have h16 := Real.log_le_self (by norm_num : (0:ℝ) ≤ 16)
      linarith [Real.log_le_self hy0.le]
  refine ⟨hroot, hlog, (Real.log_le_log hx0 ?_).trans hlog⟩
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast hq
  nlinarith

theorem eventual_residue_mass :
    ∀ᶠ Y : ℕ in atTop, ∀ q ∈ primeMods Y, ∀ a : ℕ, 0<a → a<q →
      ((Y^15 : ℕ) : ℝ)/2 ≤ residueMass q a (Y^15) := by
  obtain ⟨C, hC, hAP⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  filter_upwards [eventually_ge_atTop 2, (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop
    (5000*C+200)] with Y hY hCY
  intro q hq a ha haq
  rcases mem_filter.mp hq with ⟨hqI, hprime⟩
  obtain ⟨hqlo, hqY⟩ := mem_Ioc.mp hqI
  have hcp : a.Coprime q := (hprime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ha haq)).symm
  have hy : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hy1 : 1 ≤ (Y:ℝ) := by linarith
  have hQ : 0 < q := hprime.pos
  let T := Y^15
  let lo := q*T
  let hi := 2*lo
  have ht : 1 ≤ T := Nat.one_le_pow _ _ (by omega)
  have hlo : 2 ≤ lo := by dsimp [lo]; nlinarith [Nat.mul_le_mul_left q ht]
  have hhi : 2 ≤ hi := by dsimp [hi]; omega
  have hlohi : lo ≤ hi := by dsimp [hi]; omega
  have err (x : ℕ) (h2 : 2 ≤ x) (hmax : x ≤ hi) :
      |apPrefix q a x - (x:ℝ)/(q.totient:ℝ)| ≤ 1250*C*(Y:ℝ)^10 := by
    have h := hAP q a x hQ hcp h2
    rw [Nat.mod_eq_of_lt haq] at h
    obtain ⟨hs, hlog, _⟩ := size_bounds hY hQ hqY h2 hmax
    have hqR : 1 ≤ (q:ℝ) := by exact_mod_cast hQ
    have hxR : 2 ≤ (x:ℝ) := by exact_mod_cast h2
    have hl0 : 0 ≤ Real.log (2*(q:ℝ)*(x:ℝ)) := Real.log_nonneg (by nlinarith)
    apply h.trans
    calc
      _ ≤ C*(2*(Y:ℝ)^8)*(25*(Y:ℝ))^2 := by gcongr
      _ = _ := by ring
  have e₁ := (abs_le.mp (err lo hlo hlohi)).2
  have e₂ := (abs_le.mp (err hi hhi le_rfl)).1
  have powerLoss : Chebyshev.psi (hi:ℝ) - Chebyshev.theta (hi:ℝ) ≤ 100*(Y:ℝ)^10 := by
    obtain ⟨hs, _, hl⟩ := size_bounds hY hQ hqY hhi (show hi ≤ 2*(q*Y^15) from le_rfl)
    have hh : (1:ℝ) ≤ hi := by exact_mod_cast (by omega : 1 ≤ hi)
    calc
      _ ≤ 2*Real.sqrt (hi:ℝ)*Real.log (hi:ℝ) := Chebyshev.psi_sub_theta_le hh
      _ ≤ 2*(2*(Y:ℝ)^8)*(25*(Y:ℝ)) := by gcongr
      _ = 100*(Y:ℝ)^9 := by ring
      _ ≤ 100*(Y:ℝ)^10 := by gcongr; norm_num
  have diff := residue_vonMangoldt_le q a T
  change apPrefix q a hi - apPrefix q a lo ≤ residueMass q a T +
    (Chebyshev.psi (hi:ℝ) - Chebyshev.theta (hi:ℝ)) at diff
  have htR : 0 < (q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hQ
  have mainTerm : (T:ℝ) ≤ (hi:ℝ)/(q.totient:ℝ) - (lo:ℝ)/(q.totient:ℝ) := by
    rw [← sub_div, le_div_iff₀ htR]
    dsimp [hi, lo]
    push_cast
    have hφ : (q.totient:ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    nlinarith [mul_le_mul_of_nonneg_right hφ (Nat.cast_nonneg (α:=ℝ) T)]
  have absorb : (2500*C+100)*(Y:ℝ)^10 ≤ (T:ℝ)/2 := by
    have hK : 2500*C+100 ≤ (Y:ℝ)/2 := by linarith
    calc
      _ ≤ ((Y:ℝ)/2)*(Y:ℝ)^14 := by gcongr; norm_num
      _ = (T:ℝ)/2 := by dsimp [T]; push_cast; ring
  change (T:ℝ)/2 ≤ _
  linarith

end PrimeDrift

end

section

namespace PrimeDrift

open Finset

private def classPrimes (q a T : ℕ) : Finset ℕ :=
  (Ioc (q*T) (2*(q*T))).filter (fun p => p.Prime ∧ p % q = a)

private def primePairsAt (m : ℕ) : Finset ℕ :=
  (range (m+1)).filter (fun p => p.Prime ∧ (m-p).Prime)

private def sources (q T : ℕ) : Finset (Σ _ : ℕ, ℕ × ℕ) :=
  (Ico 1 q).sigma (fun a => classPrimes q a T ×ˢ classPrimes q (q-a) T)

private def targets (q T : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (window T).sigma (fun n => primePairsAt (q*n))

private def pairCode (q : ℕ) (i : Σ _ : ℕ, ℕ × ℕ) : Σ _ : ℕ, ℕ :=
  ⟨(i.2.1 + i.2.2)/q, i.2.1⟩

private theorem pair_data {T q : ℕ} (hT : 2 ≤ T) (hq : q.Prime) (h3 : 3 ≤ q)
    {i : Σ _ : ℕ, ℕ × ℕ} (hi : i ∈ sources q T) :
    i.2.1 % q = i.1 ∧ q * (pairCode q i).1 = i.2.1 + i.2.2 ∧
      pairCode q i ∈ targets q T := by
  rcases i with ⟨a,p,r⟩
  obtain ⟨ha,hproduct⟩ := mem_sigma.mp hi
  obtain ⟨hp,hr⟩ := mem_product.mp hproduct
  change a ∈ Ico 1 q at ha
  change p ∈ classPrimes q a T at hp
  change r ∈ classPrimes q (q-a) T at hr
  obtain ⟨hpI,hpp,hpa⟩ := mem_filter.mp hp
  obtain ⟨hrI,hrp,hra⟩ := mem_filter.mp hr
  obtain ⟨hal,hau⟩ := mem_Ico.mp ha
  obtain ⟨hpl,hpu⟩ := mem_Ioc.mp hpI
  obtain ⟨hrl,hru⟩ := mem_Ioc.mp hrI
  have hdiv : q ∣ p+r := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod,hpa,hra,show a+(q-a)=q by omega,Nat.mod_self]
  let n := (p+r)/q
  have heq : q*n=p+r := Nat.mul_div_cancel' hdiv
  have hnlo : 2*T < n := by
    apply (Nat.mul_lt_mul_left hq.pos).mp
    rw [heq, show q*(2*T) = 2*(q*T) by ring]
    omega
  have hnhi : n ≤ 4*T := by
    apply Nat.le_of_mul_le_mul_left (c := q)
    · rw [heq, show q*(4*T)=4*(q*T) by ring]
      omega
    · exact hq.pos
  have hqT : q ≤ q*T := (Nat.le_mul_of_pos_right q (by omega))
  have hpo : Odd p := hpp.odd_of_ne_two (by omega)
  have hro : Odd r := hrp.odd_of_ne_two (by omega)
  have hqo : Odd q := hq.odd_of_ne_two (by omega)
  have hnEven : Even n := by
    have he : Even (q*n) := heq ▸ hpo.add_odd hro
    exact (Nat.even_mul.mp he).resolve_left (by
      rintro ⟨u,hu⟩
      obtain ⟨v,hv⟩ := hqo
      omega)
  refine ⟨hpa,heq,mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_Ioc.mpr ⟨hnlo,hnhi⟩,hnEven⟩,?_⟩⟩
  change p ∈ primePairsAt (q*n)
  rw [heq]
  exact mem_filter.mpr ⟨mem_range.mpr (by omega),hpp,by simpa using hrp⟩

private theorem mass_le_total {T q : ℕ} (hT : 2 ≤ T) (hq : q.Prime) (h3 : 3 ≤ q) :
    (∑ a ∈ Ico 1 q, residueMass q a T * residueMass q (q-a) T) ≤
      ∑ n ∈ window T, R (q*n) := by
  classical
  let f (i : Σ _ : ℕ, ℕ × ℕ) := Real.log (i.2.1 : ℝ) * Real.log (i.2.2 : ℝ)
  let g (j : Σ _ : ℕ, ℕ) := Real.log (j.2 : ℝ) * Real.log ((q*j.1-j.2 : ℕ) : ℝ)
  have hinj : Set.InjOn (pairCode q) (sources q T) := by
    rintro ⟨a,p,r⟩ hi ⟨b,s,t⟩ hj he
    have hp : p=s := congrArg Sigma.snd he
    have hn : (p+r)/q=(s+t)/q := congrArg Sigma.fst he
    obtain ⟨ha,hi',_⟩ := pair_data hT hq h3 hi
    obtain ⟨hb,hj',_⟩ := pair_data hT hq h3 hj
    change p % q = a at ha
    change s % q = b at hb
    change q*((p+r)/q)=p+r at hi'
    change q*((s+t)/q)=s+t at hj'
    have hh := congrArg (q*·) hn
    have hr : r=t := by omega
    have hab : a=b := ha.symm.trans ((congrArg (fun x : ℕ => x % q) hp).trans hb)
    rw [hab,hp,hr]
  calc
    (∑ a ∈ Ico 1 q, residueMass q a T * residueMass q (q-a) T) =
        ∑ i ∈ sources q T, f i := by
      simp only [sources, sum_sigma, sum_product, f, residueMass, classPrimes, sum_mul_sum]
    _ ≤ ∑ j ∈ targets q T, g j := by
      apply sum_le_sum_of_injOn (pairCode q) hinj
      · intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
        exact (pair_data hT hq h3 hi).2.2
      · intro i hi
        obtain ⟨_,heq,_⟩ := pair_data hT hq h3 hi
        change Real.log (i.2.1 : ℝ)*Real.log (i.2.2 : ℝ) ≤
          Real.log (i.2.1 : ℝ)*Real.log ((q * (pairCode q i).1 - i.2.1 : ℕ) : ℝ)
        simp [heq]
      · intro j _ _
        exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    _ = ∑ n ∈ window T, R (q*n) := by
      simp only [targets, sum_sigma, g, R, primePairsAt]

theorem modulus_average {T q : ℕ} (hT : 2≤T) (hq : q.Prime) (h3 : 3≤q)
    (hmass : ∀ a : ℕ, 0<a → a<q → (T:ℝ)/2≤residueMass q a T) :
    (T:ℝ)/32 ≤ ∑ n ∈ window T, R (q*n)/((q*n:ℕ):ℝ) := by
  have hrT : 0 < (T:ℝ) := by exact_mod_cast (show 0<T by omega)
  have hqr : 2 ≤ (q:ℝ) := by exact_mod_cast hq.two_le
  have hlow : ((q:ℝ)-1)*((T:ℝ)/2)^2 ≤ ∑ n ∈ window T, R (q*n) := by
    apply le_trans _ (mass_le_total hT hq h3)
    calc
      ((q:ℝ)-1)*((T:ℝ)/2)^2 = ∑ _a ∈ Ico 1 q, ((T:ℝ)/2)^2 := by
        simp [Nat.cast_sub hq.one_le]
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        obtain ⟨hl,hu⟩ := mem_Ico.mp ha
        have h1 := hmass a (by omega) hu
        have h2 := hmass (q-a) (by omega) (by omega)
        rw [sq]
        exact mul_le_mul h1 h2 (by positivity) ((by positivity : 0 ≤ (T:ℝ)/2).trans h1)
  have hupp : (∑ n ∈ window T, R (q*n)) ≤
      ((q:ℝ)*(4*T)) * ∑ n ∈ window T, R (q*n)/((q*n:ℕ):ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro n hn
    obtain ⟨hi,_⟩ := mem_filter.mp hn
    obtain ⟨hlo,hhi⟩ := mem_Ioc.mp hi
    have hpos : 0 < ((q*n:ℕ):ℝ) := by exact_mod_cast Nat.mul_pos hq.pos (by omega)
    have hRn : 0 ≤ R (q*n) := by
      unfold R
      apply sum_nonneg
      intro p _
      exact mul_nonneg (Real.log_natCast_nonneg _) (Real.log_natCast_nonneg _)
    calc
      R (q*n) = ((q*n:ℕ):ℝ)*(R (q*n)/((q*n:ℕ):ℝ)) := by field_simp
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (div_nonneg hRn hpos.le)
        exact_mod_cast Nat.mul_le_mul_left q hhi
  have hfactor : 0 < (q:ℝ)*(4*T) := by positivity
  apply le_of_mul_le_mul_left _ hfactor
  apply le_trans _ (hlow.trans hupp)
  nlinarith [mul_nonneg (show 0 ≤ (q:ℝ)-2 by linarith) (sq_nonneg (T:ℝ))]

end PrimeDrift

end

section

open Finset

namespace PrimeDrift

/-- Averaging the normalized representation counts over the same even endpoints
provides an endpoint which works for the entire set of moduli. -/
theorem large_average {T : ℕ} (hT : 2 ≤ T) (P : Finset ℕ)
    (hmod : ∀ q ∈ P, (T : ℝ)/64 ≤ ∑ n ∈ window T, R (q*n) / ((q*n : ℕ) : ℝ)) :
    ∃ n ∈ window T, (P.card : ℝ)/128 ≤ ∑ q ∈ P, R (q*n) / ((q*n : ℕ) : ℝ) := by
  classical
  by_contra! hsmall
  have hwin : (window T).Nonempty := by
    refine ⟨4*T, mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, le_rfl⟩, ?_⟩⟩
    exact ⟨2*T, by omega⟩
  have hcard : (window T).card ≤ 2*T := by
    calc
      _ ≤ (Ioc (2*T) (4*T)).card := card_filter_le _ _
      _ ≤ _ := by rw [Nat.card_Ioc]; omega
  have hc : ((window T).card : ℝ) ≤ 2*(T:ℝ) := by exact_mod_cast hcard
  have hL : (P.card : ℝ)*((T:ℝ)/64) ≤
      ∑ n ∈ window T, ∑ q ∈ P, R (q*n) / ((q*n : ℕ) : ℝ) := by
    rw [Finset.sum_comm]
    simpa using (sum_le_sum hmod)
  have hU : (∑ n ∈ window T, ∑ q ∈ P, R (q*n) / ((q*n : ℕ) : ℝ)) <
      (P.card : ℝ)*((T:ℝ)/64) := by
    calc
      _ < ∑ _n ∈ window T, (P.card : ℝ)/128 := sum_lt_sum_of_nonempty hwin hsmall
      _ = ((window T).card : ℝ) * ((P.card : ℝ)/128) := by simp
      _ ≤ (2*(T:ℝ)) * ((P.card : ℝ)/128) := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  exact (not_lt_of_ge hL) hU

end PrimeDrift

end

section

open Finset Filter

namespace PrimeDrift

private theorem eventually_prime_count :
    ∀ᶠ Y : ℕ in atTop, (Y : ℝ)/2 ≤ ((primeMods Y).card : ℝ) * Real.log (2*(Y : ℝ)) := by
  have h₂ : Tendsto (fun x : ℝ => Chebyshev.theta (2*x)/(2*x)) atTop (nhds 1) :=
    Chebyshev.tendsto_theta_div_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<2))
  have ha := h₂.eventually (lt_mem_nhds (by norm_num : (7/8:ℝ) < 1))
  have hb := Chebyshev.tendsto_theta_div_atTop.eventually (gt_mem_nhds (by norm_num : (1:ℝ)<5/4))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ha, tendsto_natCast_atTop_atTop.eventually hb,
    eventually_gt_atTop (0:ℕ)] with Y h₂Y h₁Y hY
  have hy : (0 : ℝ) < Y := by exact_mod_cast hY
  have lower : (Y : ℝ)/2 ≤ Chebyshev.theta (2*Y) - Chebyshev.theta Y := by
    have hf := (lt_div_iff₀ (show 0<2*(Y:ℝ) by positivity)).mp h₂Y
    have hg := (div_lt_iff₀ hy).mp h₁Y
    linarith
  have hset : (2*Y).primesLE \ Y.primesLE = (Ioc Y (2*Y)).filter Nat.Prime := by
    ext p
    by_cases hpr : p.Prime <;> simp [Nat.mem_primesLE, hpr]
    omega
  have hsub := Nat.primesLE_mono (show Y ≤ 2*Y by omega)
  apply lower.trans
  rw [show 2*(Y:ℝ) = ((2*Y : ℕ) : ℝ) by simp, Chebyshev.theta_eq_sum_primesLE_log,
    Chebyshev.theta_eq_sum_primesLE_log, ←sum_sdiff_eq_sub hsub, hset]
  calc
    _ ≤ ∑ _ ∈ (Ioc Y (2*Y)).filter Nat.Prime, Real.log ((2*Y : ℕ) : ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨hi, hpr⟩ := mem_filter.mp hp
      exact Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast (mem_Ioc.mp hi).2)
    _ = _ := by simp [primeMods]

theorem R_div_le_log_sq (n : ℕ) (hn : 1 ≤ n) :
    R n / (n : ℝ) ≤ 2 * Real.log (n : ℝ) ^ 2 := by
  classical
  let s := (range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < n := by linarith
  have hcard : (s.card : ℝ) ≤ (n : ℝ)+1 := by
    exact_mod_cast (show s.card ≤ n+1 by
      simpa [s] using card_filter_le (range (n+1)) (fun p => p.Prime ∧ (n-p).Prime))
  apply (div_le_iff₀ hnpos).mpr
  calc
    R n ≤ ∑ _ ∈ s, Real.log (n:ℝ) ^ 2 := by
      apply sum_le_sum
      intro p hps
      obtain ⟨hr, hp, hq⟩ := mem_filter.mp (show p ∈ (range (n+1)).filter
        (fun p => p.Prime ∧ (n-p).Prime) from hps)
      have hpn : p ≤ n := by have := mem_range.mp hr; omega
      have hlp := Real.log_le_log (by exact_mod_cast hp.pos : (0 : ℝ) < p)
        (by exact_mod_cast hpn : (p : ℝ) ≤ n)
      have hlq := Real.log_le_log (by exact_mod_cast hq.pos : (0 : ℝ) < (n-p : ℕ))
        (by exact_mod_cast Nat.sub_le n p : ((n-p : ℕ) : ℝ) ≤ n)
      rw [sq]
      exact mul_le_mul hlp hlq (Real.log_nonneg (by exact_mod_cast hq.one_le))
        (Real.log_nonneg hnR)
    _ = (s.card : ℝ) * Real.log (n:ℝ)^2 := by simp
    _ ≤ ((n:ℝ)+1) * Real.log (n:ℝ)^2 := by gcongr
    _ ≤ _ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hnR) (sq_nonneg (Real.log (n:ℝ)))]

private theorem eventually_log_sq_le_prime_card :
    ∀ᶠ Y : ℕ in atTop, 204800 * Real.log (Y : ℝ)^2 ≤ ((primeMods Y).card : ℝ) := by
  have ho := (Real.isLittleO_pow_log_id_atTop (n := 3)).bound (by norm_num : (0:ℝ)<1/819200)
  filter_upwards [eventually_prime_count, tendsto_natCast_atTop_atTop.eventually ho,
    eventually_ge_atTop (2:ℕ)] with Y hcount hsmall hY
  have hYreal : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hy : (0:ℝ) < Y := by linarith
  have hl : 0 < Real.log (Y:ℝ) := Real.log_pos (by linarith)
  have hcube : Real.log (Y : ℝ)^3 ≤ (1/819200:ℝ)*Y := by
    simpa [Real.norm_eq_abs, abs_of_nonneg hl.le, abs_of_nonneg hy.le] using hsmall
  have htwice : Real.log (2*(Y:ℝ)) ≤ 2*Real.log (Y:ℝ) := by
    rw [Real.log_mul (by norm_num) hy.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hYreal]
  have hc := hcount.trans (mul_le_mul_of_nonneg_left htwice (by positivity))
  apply le_of_mul_le_mul_right _ hl
  nlinarith only [hc, hcube]

theorem eventually_window_growth (d X₀ : ℕ) (C : ℝ) :
    ∀ᶠ Y : ℕ in atTop, (primeMods Y).Nonempty ∧ ∀ n ∈ window (Y^15),
      X₀ ≤ n ∧ Y^15 ≤ n ∧ n < Y^20 ∧
      R n/(n : ℝ) ≤ ((primeMods Y).card : ℝ)/256 ∧
      C*((primeMods Y).card : ℝ)^d <
        (1+(Nat.log 2 n : ℝ))*(((primeMods Y).card : ℝ)/256)^d := by
  obtain ⟨K, hK⟩ := exists_nat_gt (C*(256:ℝ)^d)
  filter_upwards [eventually_log_sq_le_prime_card, eventually_ge_atTop (2:ℕ),
    eventually_ge_atTop X₀, eventually_ge_atTop (2^K)] with Y hcard hY hYX hYK
  have hYreal : (2:ℝ) ≤ Y := by exact_mod_cast hY
  have hl : 0 < Real.log (Y:ℝ) := Real.log_pos (by linarith)
  have hcpos : (0:ℝ) < (primeMods Y).card := lt_of_lt_of_le (by positivity) hcard
  refine ⟨card_pos.mp (by exact_mod_cast hcpos), ?_⟩
  intro n hn
  obtain ⟨hlo, hhi⟩ := mem_Ioc.mp (mem_filter.mp hn).1
  have hpow : Y ≤ Y^15 := by
    calc
      Y = Y^1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right' (by omega : 1 ≤ Y) (by decide)
  have hYn : Y^15 ≤ n := by omega
  have hYn' := hpow.trans hYn
  have hnlarge : n < Y^20 := by
    have h5 : 4 < Y^5 := lt_of_lt_of_le (by decide : 4 < (2:ℕ)^5) (Nat.pow_le_pow_left hY 5)
    calc
      n ≤ 4*Y^15 := hhi
      _ < Y^15 * Y^5 := by
        rw [Nat.mul_comm 4]
        exact Nat.mul_lt_mul_of_pos_left h5 (pow_pos (by omega) _)
      _ = Y^20 := (pow_add Y 15 5).symm
  have hnone : 1 ≤ n := by omega
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hnone
  refine ⟨hYX.trans hYn', hYn, hnlarge, ?_, ?_⟩
  · have hlog := Real.log_le_log (by linarith : (0:ℝ) < n)
      (by exact_mod_cast hnlarge.le : (n:ℝ) ≤ (Y:ℝ)^20)
    rw [Real.log_pow] at hlog
    have hsq := pow_le_pow_left₀ (Real.log_nonneg hnR) hlog 2
    norm_num at hsq
    calc
      R n/(n:ℝ) ≤ 2 * Real.log (n:ℝ)^2 := R_div_le_log_sq n hnone
      _ ≤ 2*(20*Real.log (Y:ℝ))^2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ ≤ _ := by nlinarith only [hcard]
  · have hKlog : K ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (hYK.trans hYn')
    have hcoeff : C*(256:ℝ)^d < 1+(Nat.log 2 n : ℝ) := by
      have hKreal : (K:ℝ) ≤ (Nat.log 2 n : ℝ) := by exact_mod_cast hKlog
      linarith
    calc
      C*((primeMods Y).card : ℝ)^d =
          (C*(256:ℝ)^d)*(((primeMods Y).card : ℝ)/256)^d := by rw [div_pow]; field_simp
      _ < _ := mul_lt_mul_of_pos_right hcoeff (pow_pos (by positivity) _)

end PrimeDrift

end

theorem Conjectures.Cuts.Refute6fb9d8be7720ee64f4a13291 : ¬ (by
  classical
  exact
    let R : ℕ → ℝ := fun n =>
      ∑ p ∈ (Finset.range (n+1)).filter (fun p => p.Prime ∧ (n-p).Prime),
        Real.log (p : ℝ) * Real.log ((n-p : ℕ) : ℝ)
    ∃ d X₀ : ℕ, 2 ≤ d ∧ 16 ≤ X₀ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ n Y : ℕ, X₀ ≤ n → Even n → Y^15 ≤ n → n < Y^20 →
        let P := (Finset.Ioc Y (2*Y)).filter Nat.Prime
        let drift := ∑ l ∈ P, R (l*n) / ((l*n : ℕ) : ℝ) - R n/(n : ℝ)
        ((1 + (Nat.log 2 n : ℝ)) * (max 0 drift)^d) ≤ C*(P.card : ℝ)^d) := by
  classical
  intro claim
  obtain ⟨d, X₀, _hd, _hX₀, C, _hC, claimed⟩ := claim
  have hevent := PrimeDrift.eventual_residue_mass.and
    ((PrimeDrift.eventually_window_growth d X₀ C).and (Filter.eventually_ge_atTop 2))
  obtain ⟨Y, hmass, hgrowth, hY⟩ := hevent.exists
  let T := Y^15
  let P := PrimeDrift.primeMods Y
  have hT : 2 ≤ T := by
    dsimp [T]
    exact (by decide : 2 ≤ 2^15).trans (Nat.pow_le_pow_left hY _)
  have perMod : ∀ q ∈ P, (T:ℝ)/64 ≤
      ∑ n ∈ PrimeDrift.window T, PrimeDrift.R (q*n) / ((q*n : ℕ) : ℝ) := by
    intro q hq
    obtain ⟨hqI, hp⟩ := Finset.mem_filter.mp hq
    have hq3 : 3 ≤ q := by have := (Finset.mem_Ioc.mp hqI).1; omega
    exact (by nlinarith [Nat.cast_nonneg (α:=ℝ) T] : (T:ℝ)/64 ≤ (T:ℝ)/32).trans
      (PrimeDrift.modulus_average hT hp hq3 (hmass q hq))
  obtain ⟨n, hn, hsum⟩ := PrimeDrift.large_average hT P perMod
  obtain ⟨hx, hlo, hhi, hR, hstrict⟩ := hgrowth.2 n hn
  have heven : Even n := (Finset.mem_filter.mp hn).2
  let S : ℝ := ∑ q ∈ P, PrimeDrift.R (q*n) / ((q*n : ℕ) : ℝ)
  change (P.card : ℝ)/128 ≤ S at hsum
  change PrimeDrift.R n / (n:ℝ) ≤ (P.card : ℝ)/256 at hR
  have hmax : (P.card : ℝ)/256 ≤ max 0 (S - PrimeDrift.R n / (n:ℝ)) :=
    (by linarith : (P.card : ℝ)/256 ≤ S - PrimeDrift.R n / (n:ℝ)).trans (le_max_right _ _)
  have hcontra := claimed n Y hx heven hlo hhi
  change (1+(Nat.log 2 n:ℝ)) * (max 0 (S - PrimeDrift.R n/(n:ℝ)))^d ≤
    C*(P.card:ℝ)^d at hcontra
  have hbound := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax d)
    (by positivity : 0 ≤ 1 + (Nat.log 2 n:ℝ))
  exact (not_lt_of_ge (hbound.trans hcontra)) hstrict
