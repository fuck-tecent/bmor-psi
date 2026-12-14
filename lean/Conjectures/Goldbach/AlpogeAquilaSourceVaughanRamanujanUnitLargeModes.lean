import Mathlib
import Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientSparseDensity

/-!
# The large-mode unit part of the sparse quotient density sum

Adapted from the accepted DensityLeftFactor proof at commit
4bce22eecd73d81a1f0dc2d719f9460c28c83784. The restricted period set
retains both large quotient modes, and the complementary divisor equals one.
The CRT identity is valid for arbitrary finite divisor subsets. The outer
cofactor cancellation estimate and the divisor-cardinality bound are reused.
-/

open Finset
open Filter
open private ChowlaReflectedTypeIProof.ap_moebius_coprime_bound
  from Conjectures.Goldbach.ChowlaReflectedTypeICancellation

open private
  AquilaSparseDensity.mu
  AquilaSparseDensity.abs_marked
  AquilaSparseDensity.marked
  AquilaSparseDensity.sectionSum
  AquilaSparseDensity.section_bound
  AquilaSparseDensity.abs_weight_sum
  AquilaSparseDensity.kernel_algebra
  AquilaSparseDensity.A
  AquilaSparseDensity.S
  AquilaSparseDensity.w
  AquilaSparseDensity.corePairs
  AquilaSparseDensity.relatedPairs
  AquilaSparseDensity.core_pos
  AquilaSparseDensity.productNat
  AquilaSparseDensity.spaced
  AquilaSparseDensity.side
  AquilaSparseDensity.geom
  AquilaSparseDensity.markedAt
  AquilaSparseDensity.marked_eq
  AquilaSparseDensity.modEq_gap
  AquilaSparseDensity.core_rewrite
  AquilaSparseDensity.related_rewrite
  AquilaSparseDensity.interaction_guard
  AquilaSparseDensity.ite_sum_zero
  AquilaSparseDensity.eventual_bounds
  AquilaSparseDensity.absorb_exponents
  from Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanQuotientSparseDensity

namespace AquilaUnitLargeModes

private noncomputable def periods (N k l R : ℕ) : Finset ℕ := by
  classical
  let g := k.gcd l
  let Bₛ := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
  let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
    (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
  exact ((k.lcm l)/g).divisors.filter (fun m =>
    R < g*m^2 ∧ Bₛ < E (g*m) l ∧ Bₛ < E (g*m) k ∧ ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊ < m/(m.gcd (l/g)) ∧ ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊ < m/(m.gcd (k/g)))

private noncomputable def F (N a q t D k l R : ℕ) (I : Finset ℕ) : ℝ := by
  classical
  exact
      let s := k.lcm l
      let g := k.gcd l
      let Bₛ := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
      let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
        (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ (s/g).divisors.filter (fun m =>
          R < g*m^2 ∧ Bₛ < E (g*m) l ∧ Bₛ < E (g*m) k ∧ ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊ < m/(m.gcd (l/g)) ∧ ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊ < m/(m.gcd (k/g))),
          ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ m/d = 1),
            (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
              (((I.card : ℝ)*(D.totient : ℝ)) / ((D : ℝ)*(g : ℝ)*(d : ℝ)))) / ((s/g : ℕ) : ℝ)

private noncomputable def K₀ (N D k l R : ℕ) : ℝ := by
  classical
  let g := k.gcd l
  exact (D.totient : ℝ)/(D:ℝ) * ((g:ℝ)/((k:ℝ)*(l:ℝ))) *
    ∑ m ∈ periods N k l R, ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ m/d = 1),
      (ArithmeticFunction.moebius (m/d) : ℝ)

private theorem kernel_eq (N a q t D k l R : ℕ) (I : Finset ℕ)
    (hk : 0 < k) (hl : 0 < l) (hD : 0 < D)
    (hcopk : k.Coprime (a*q)) (hcopl : l.Coprime (a*t))
    (hgqt : k.gcd l ∣ max q t - min q t) :
    F N a q t D k l R I = (I.card : ℝ)*K₀ N D k l R := by
  classical
  let g := k.gcd l
  let s := k.lcm l
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hs : 0 < s := Nat.lcm_pos hk hl
  have hgs : g ∣ s := (Nat.gcd_dvd_left k l).trans (Nat.dvd_lcm_left k l)
  have hsg : 0 < s/g := Nat.div_pos (Nat.le_of_dvd hs hgs) hg
  obtain ⟨b,hb,hu⟩ := AlpogeAquilaCutoffGap.crt_system_unique_and_exists N a q t k l hk hl hcopk hcopl hgqt
  have hsing : (range s).filter (fun b => (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l) = {b} := by
    ext x
    simp only [mem_singleton]
    exact ⟨hu x, fun he => he ▸ hb⟩
  have hratio : ((s/g:ℕ):ℝ)*(g:ℝ)^2 = (k:ℝ)*(l:ℝ) := by
    exact_mod_cast (show s/g*g^2 = k*l by
      rw [pow_two, ← mul_assoc, Nat.div_mul_cancel hgs, mul_comm s, Nat.gcd_mul_lcm])
  have hgR : (g:ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  have hDR : (D:ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsgR : ((s/g:ℕ):ℝ) ≠ 0 := by exact_mod_cast hsg.ne'
  have hkR : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hlR : (l:ℝ) ≠ 0 := by exact_mod_cast hl.ne'
  unfold F
  dsimp only
  rw [hsing, sum_singleton]
  exact AquilaSparseDensity.kernel_algebra _ _ _ _ _ _ _ hratio hgR hDR hsgR hkR hlR
    (periods N k l R) (fun m => m.divisors.filter (fun d => R < g*d ∧ m/d = 1))
    (fun m d => (ArithmeticFunction.moebius (m/d):ℝ))
    (fun _ _ _ hd => Nat.pos_of_mem_divisors (mem_filter.mp hd).1)

private theorem kernel_bound (N D k l R : ℕ) (B G : ℝ)
    (hk : 0 < k) (hl : 0 < l) (hD : 0 < D) (hB : 0 ≤ B)
    (hG : (k.gcd l:ℝ) ≤ G) (hτ : ∀ n ≤ k*l, (n.divisors.card:ℝ) ≤ B) :
    |K₀ N D k l R| ≤ B^2*G/((k:ℝ)*(l:ℝ)) := by
  classical
  let g := k.gcd l
  let s := k.lcm l
  let T := periods N k l R
  have hs : 0 < s := Nat.lcm_pos hk hl
  have hs' : s ≤ k*l := Nat.le_of_dvd (Nat.mul_pos hk hl) (Nat.lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
  have hsub : T ⊆ (s/g).divisors := filter_subset _ _
  have hcard : (T.card:ℝ) ≤ B :=
    (show (T.card:ℝ) ≤ ((s/g).divisors.card:ℝ) by exact_mod_cast card_le_card hsub).trans
      (hτ _ ((Nat.div_le_self _ _).trans hs'))
  have hg : 0 < g := Nat.gcd_pos_of_pos_left l hk
  have hn : s/g ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hs ((Nat.gcd_dvd_left _ _).trans (Nat.dvd_lcm_left _ _))) hg).ne'
  let W := fun m => ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ m/d = 1), (ArithmeticFunction.moebius (m/d):ℝ)
  have hW : |∑ m ∈ T, W m| ≤ B^2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _m ∈ T, B := by
        apply sum_le_sum
        intro m hm
        have hms : m ≤ s/g := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.dvd_of_mem_divisors (hsub hm))
        refine (abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ _d ∈ m.divisors.filter (fun d => R < g*d ∧ m/d = 1), (1:ℝ) := by
            apply sum_le_sum
            intro d _
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m/d)
          _ ≤ (m.divisors.card:ℝ) := by simp; exact_mod_cast card_filter_le _ _
          _ ≤ B := hτ _ (hms.trans ((Nat.div_le_self _ _).trans hs'))
      _ = (T.card:ℝ)*B := by simp [nsmul_eq_mul]
      _ ≤ B^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hcard hB
  have hG0 : 0 ≤ G := (Nat.cast_nonneg _).trans hG
  have hphi : (D.totient:ℝ)/(D:ℝ) ≤ 1 := (div_le_one (by exact_mod_cast hD)).mpr (by exact_mod_cast Nat.totient_le D)
  change |(D.totient:ℝ)/(D:ℝ)*((g:ℝ)/((k:ℝ)*(l:ℝ)))*(∑ m ∈ T, W m)| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (D.totient:ℝ)/(D:ℝ)*((g:ℝ)/((k:ℝ)*(l:ℝ))))]
  calc
    _ ≤ (1*((G:ℝ)/((k:ℝ)*(l:ℝ))))*B^2 := by
      apply mul_le_mul _ hW (abs_nonneg _) (by positivity : 0 ≤ (1:ℝ)*(G/((k:ℝ)*(l:ℝ))))
      exact mul_le_mul hphi (div_le_div_of_nonneg_right hG (by positivity)) (by positivity) zero_le_one
    _ = _ := by ring

open scoped Classical

private noncomputable def raw (N a h U V W M J K R G G₀ H : ℕ) : ℝ := by
  classical
  let Q : Finset ℕ := (Icc 1 ((N-1)/(a*R))).filter (fun q =>
    q.Coprime N ∧ (N:ℝ)^(49/100:ℝ) < (q:ℝ))
  let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
  exact ∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ AquilaSparseDensity.spaced H t q),
    ∑ v ∈ VQ q, ∑ z ∈ VQ t,
      let I := (Ico R (2*R)).filter (fun r =>
        M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
      ∑ x ∈ (AquilaSparseDensity.S N a q J).filter (fun x => K < AquilaSparseDensity.productNat x),
        ∑ y ∈ (AquilaSparseDensity.S N a t J).filter (fun y =>
          K < AquilaSparseDensity.productNat y ∧ R ≤ G*(AquilaSparseDensity.productNat x).lcm (AquilaSparseDensity.productNat y) ∧
          (AquilaSparseDensity.productNat x).gcd (AquilaSparseDensity.productNat y) ≤ G₀ ∧
          (AquilaSparseDensity.productNat x).gcd (AquilaSparseDensity.productNat y) ∣ max q t-min q t),
          AquilaSparseDensity.A N h U q v * AquilaSparseDensity.A N h U t z * AquilaSparseDensity.w x * AquilaSparseDensity.w y *
            F N a q t (h*N) (AquilaSparseDensity.productNat x) (AquilaSparseDensity.productNat y) R I

private noncomputable def expanded (N a h U V W M J K R G G₀ H : ℕ) : ℝ := by
  classical
  let Q := (N-1)/(a*R)
  exact ∑ x ∈ AquilaSparseDensity.corePairs N a J K, ∑ y ∈ AquilaSparseDensity.relatedPairs N a J K R G G₀ (AquilaSparseDensity.productNat x),
    ∑ r ∈ Ico R (2*R),
      AquilaSparseDensity.w x*AquilaSparseDensity.w y*K₀ N (h*N) (AquilaSparseDensity.productNat x) (AquilaSparseDensity.productNat y) R *
        (∑ t ∈ (Icc 1 Q).filter (AquilaSparseDensity.side N a r (AquilaSparseDensity.productNat y)),
          AquilaSparseDensity.marked N h U V W M r t *
            AquilaSparseDensity.sectionSum N a h U V W M r Q (AquilaSparseDensity.productNat x) t H ((AquilaSparseDensity.productNat x).gcd (AquilaSparseDensity.productNat y)))

private lemma term_kernel (N a J K R G G₀ q t h : ℕ) (I : Finset ℕ) (x y : ℕ × ℕ)
    (hx : x ∈ AquilaSparseDensity.corePairs N a J K)
    (hy : y ∈ AquilaSparseDensity.relatedPairs N a J K R G G₀ (AquilaSparseDensity.productNat x))
    (hD : 0 < h*N)
    (hqx : q.Coprime (AquilaSparseDensity.productNat x)) (hty : t.Coprime (AquilaSparseDensity.productNat y))
    (hg : q % (AquilaSparseDensity.productNat x).gcd (AquilaSparseDensity.productNat y) = t % (AquilaSparseDensity.productNat x).gcd (AquilaSparseDensity.productNat y)) :
    F N a q t (h*N) (AquilaSparseDensity.productNat x) (AquilaSparseDensity.productNat y) R I =
      (I.card:ℝ) * K₀ N (h*N) (AquilaSparseDensity.productNat x) (AquilaSparseDensity.productNat y) R := by
  have hy' := (mem_filter.mp hy).1
  have ha := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hx).2.2.2).1
  have ha' := (Nat.coprime_mul_iff_right.mp (mem_filter.mp hy').2.2.2).1
  exact kernel_eq N a q t (h*N) _ _ R I (AquilaSparseDensity.core_pos hx) (AquilaSparseDensity.core_pos hy') hD
    (Nat.coprime_mul_iff_right.mpr ⟨ha,hqx.symm⟩)
    (Nat.coprime_mul_iff_right.mpr ⟨ha',hty.symm⟩) ((AquilaSparseDensity.modEq_gap _ _ _).mpr hg)

private noncomputable def interaction
    (N a h U V W M H R r q t v z : ℕ) (x y : ℕ × ℕ) : ℝ := by
  classical
  let k := AquilaSparseDensity.productNat x
  let l := AquilaSparseDensity.productNat y
  let g := k.gcd l
  exact if ((AquilaSparseDensity.side N a r k q ∧ q % g=t % g ∧ AquilaSparseDensity.spaced H t q) ∧ q.gcd t≤U) ∧
        AquilaSparseDensity.side N a r l t ∧ AquilaSparseDensity.markedAt N V W M r q v ∧ AquilaSparseDensity.markedAt N V W M r t z
    then AquilaSparseDensity.A N h U q v*AquilaSparseDensity.A N h U t z*AquilaSparseDensity.w x*AquilaSparseDensity.w y*K₀ N (h*N) k l R
    else 0

private theorem raw_interaction (N a h U V W M J K R G G₀ H : ℕ) (hD : 0 < h*N) :
    raw N a h U V W M J K R G G₀ H =
      ∑ q ∈ Icc 1 ((N-1)/(a*R)), ∑ t ∈ Icc 1 ((N-1)/(a*R)),
        ∑ v ∈ q.divisors, ∑ z ∈ t.divisors, ∑ x ∈ AquilaSparseDensity.corePairs N a J K,
          ∑ y ∈ AquilaSparseDensity.relatedPairs N a J K R G G₀ (AquilaSparseDensity.productNat x), ∑ r ∈ Ico R (2*R),
            interaction N a h U V W M H R r q t v z x y := by
  classical
  unfold raw
  simp only [AquilaSparseDensity.core_rewrite, AquilaSparseDensity.related_rewrite, filter_filter]
  simp_rw [sum_filter]
  apply sum_congr rfl
  intro q _
  try simp_rw [AquilaSparseDensity.ite_sum_zero]
  apply sum_congr rfl
  intro t _
  try simp_rw [AquilaSparseDensity.ite_sum_zero]
  apply sum_congr rfl
  intro v _
  try simp_rw [AquilaSparseDensity.ite_sum_zero]
  apply sum_congr rfl
  intro z _
  try simp_rw [AquilaSparseDensity.ite_sum_zero]
  apply sum_congr rfl
  intro x hx
  try simp_rw [AquilaSparseDensity.ite_sum_zero]
  apply sum_congr rfl
  intro y hy
  -- All the filter conditions except the row interval are now pointwise.
  split_ifs with hq ht hv hz hqx hty
  all_goals try
    symm
    apply sum_eq_zero
    intro r _
    simp only [interaction, AquilaSparseDensity.interaction_guard]
    apply ite_eq_right
    tauto
  rw [term_kernel N a J K R G G₀ q t h _ x y hx hy hD hqx hty.1 hty.2]
  have hcard :
      (((Ico R (2*R)).filter (fun r =>
        M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)).card:ℝ) =
      ∑ r ∈ Ico R (2*R), if M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N
        then (1:ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  rw [hcard, sum_mul, mul_sum]
  apply sum_congr rfl
  intro r _
  simp only [interaction, AquilaSparseDensity.interaction_guard]
  simp only [hq, ht, hv, hz, hqx, hty, true_and]
  split_ifs
  all_goals first | rfl | simp [one_mul, zero_mul, mul_zero] <;> done | (exfalso; tauto)

private theorem interaction_expanded
    (N a h U V W M R H r Q : ℕ) (x y : ℕ × ℕ) :
    (∑ t ∈ Icc 1 Q, ∑ q ∈ Icc 1 Q, ∑ v ∈ q.divisors, ∑ z ∈ t.divisors,
      interaction N a h U V W M H R r q t v z x y) =
    AquilaSparseDensity.w x*AquilaSparseDensity.w y*K₀ N (h*N) (AquilaSparseDensity.productNat x) (AquilaSparseDensity.productNat y) R *
      (∑ t ∈ (Icc 1 Q).filter (AquilaSparseDensity.side N a r (AquilaSparseDensity.productNat y)),
        AquilaSparseDensity.marked N h U V W M r t *
          AquilaSparseDensity.sectionSum N a h U V W M r Q (AquilaSparseDensity.productNat x) t H ((AquilaSparseDensity.productNat x).gcd (AquilaSparseDensity.productNat y))) := by
  classical
  simp only [AquilaSparseDensity.sectionSum, sum_filter, AquilaSparseDensity.marked_eq]
  simp only [mul_sum, sum_mul, mul_ite, AquilaSparseDensity.ite_sum_zero, mul_zero, zero_mul]
  refine sum_congr rfl fun t _ => sum_congr rfl fun q _ => ?_
  refine sum_congr rfl fun v _ => sum_congr rfl fun z _ => ?_
  unfold interaction
  dsimp only
  simp only [ite_and, mul_ite, ite_mul, zero_mul, mul_zero]
  split_ifs <;> ring

private theorem raw_expanded (N a h U V W M J K R G G₀ H : ℕ) (hD : 0 < h*N) :
    raw N a h U V W M J K R G G₀ H = expanded N a h U V W M J K R G G₀ H := by
  rw [raw_interaction N a h U V W M J K R G G₀ H hD]
  simp_rw [sum_comm (t := AquilaSparseDensity.corePairs N a J K)]
  apply sum_congr rfl
  intro x _
  simp_rw [sum_comm (t := AquilaSparseDensity.relatedPairs N a J K R G G₀ (AquilaSparseDensity.productNat x))]
  apply sum_congr rfl
  intro y _
  simp_rw [sum_comm (t := Ico R (2*R))]
  apply sum_congr rfl
  intro r _
  rw [sum_comm]
  exact interaction_expanded N a h U V W M R H r _ x y

private theorem expanded_bound (C : ℝ) (hC : 1 ≤ C)
    (hAP : ∀ (g E a B : ℕ), 1 ≤ g → 1 ≤ E →
      |∑ e ∈ (Icc 1 B).filter (fun e => e % g = a % g ∧ e.Coprime E), AquilaSparseDensity.mu e| ≤
        C * (2*(g:ℝ)*(E:ℝ))^(1/1000:ℝ) * ((B:ℝ)+1)^((3:ℝ)/4+1/1000))
    (N a h U V W M J K R G G₀ H : ℕ) (hN : 1 ≤ N) (ha : 1 ≤ a) (hh : 1 ≤ h)
    (hR : 1 ≤ R) (hhN : (h:ℝ) ≤ (N:ℝ)^(1/10:ℝ))
    (hU : U = ⌊(N:ℝ)^(1/100:ℝ)⌋₊)
    (hG : (G₀:ℝ) ≤ (N:ℝ)^(1/20000:ℝ))
    (B : ℝ) (hB : 1+Real.log (N:ℝ) ≤ B)
    (hτ : ∀ j ≤ N^2, (j.divisors.card:ℝ) ≤ B) :
    |expanded N a h U V W M J K R G G₀ H| ≤
      ((N:ℝ)^2/(R:ℝ))*B^10*(N:ℝ)^(1/20000:ℝ)*
        (16*C*(N:ℝ)^(-(1/5000:ℝ))*B^2 + B^3*(N:ℝ)^(-(1/100:ℝ))) := by
  classical
  let X := AquilaSparseDensity.corePairs N a J K
  let Y := fun x : ℕ × ℕ => AquilaSparseDensity.relatedPairs N a J K R G G₀ (AquilaSparseDensity.productNat x)
  let Q := (N-1)/(a*R)
  let lN := 1+Real.log (N:ℝ)
  let D := 16*C*(N:ℝ)^(-(1/5000:ℝ))*B^2 + B^3*(N:ℝ)^(-(1/100:ℝ))
  let G' := (N:ℝ)^(1/20000:ℝ)
  let f := fun x => |AquilaSparseDensity.w x|/(AquilaSparseDensity.productNat x:ℝ)
  have fpos (x : ℕ × ℕ) : 0 ≤ f x := by dsimp [f]; positivity
  have hlog : 0 ≤ lN := by
    have := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
    dsimp [lN]
    linarith
  have hB0 := hlog.trans hB
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hG0 : 0 ≤ G' := by dsimp [G']; positivity
  have hQ : Q ≤ N := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hN2 : N ≤ N^2 := le_self_pow₀ hN (by decide)
  have hRreal : 0 < (R:ℝ) := by exact_mod_cast hR
  have hUreal : (N:ℝ)^(1/100:ℝ) ≤ (U:ℝ)+1 := by
    rw [hU]
    exact (Nat.lt_floor_add_one _).le
  let T := fun (y : ℕ × ℕ) (r : ℕ) => (Icc 1 Q).filter (AquilaSparseDensity.side N a r (AquilaSparseDensity.productNat y))
  let K' := fun (x y : ℕ × ℕ) => K₀ N (h*N) (AquilaSparseDensity.productNat x) (AquilaSparseDensity.productNat y) R
  let sumT := fun (x y : ℕ × ℕ) (r : ℕ) =>
    ∑ t ∈ T y r, AquilaSparseDensity.marked N h U V W M r t *
      AquilaSparseDensity.sectionSum N a h U V W M r Q (AquilaSparseDensity.productNat x) t H ((AquilaSparseDensity.productNat x).gcd (AquilaSparseDensity.productNat y))
  have hY (x : ℕ × ℕ) : Y x ⊆ X := filter_subset _ _
  have hcT (y : ℕ × ℕ) (r : ℕ) : (T y r).card ≤ Q := by
    dsimp [T]
    exact (card_filter_le _ _).trans (by simp [Nat.card_Icc])
  have hkg (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ Y x) :
      0 < AquilaSparseDensity.productNat x ∧ 0 < AquilaSparseDensity.productNat y ∧ AquilaSparseDensity.productNat x ≤ N ∧ AquilaSparseDensity.productNat y ≤ N ∧
      (((AquilaSparseDensity.productNat x).gcd (AquilaSparseDensity.productNat y):ℕ):ℝ) ≤ G' := by
    exact ⟨AquilaSparseDensity.core_pos hx, AquilaSparseDensity.core_pos (hY x hy), (mem_filter.mp hx).2.1,
      (mem_filter.mp (hY x hy)).2.1, (by exact_mod_cast (mem_filter.mp hy).2.2 : _ ≤ (G₀:ℝ)) |>.trans hG⟩
  have hSec (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ Y x) (r t : ℕ) (ht : t ∈ T y r) :
    |AquilaSparseDensity.sectionSum N a h U V W M r Q (AquilaSparseDensity.productNat x) t H ((AquilaSparseDensity.productNat x).gcd (AquilaSparseDensity.productNat y))| ≤
      (Q:ℝ)*D := by
    obtain ⟨hk,hl,hkN,_,hgN⟩ := hkg x hx y hy
    have ht' := mem_Icc.mp (mem_filter.mp ht).1
    have hEN : ((N*AquilaSparseDensity.productNat x*h:ℕ):ℝ) ≤ (N:ℝ)^(21/10:ℝ) := calc
      _ ≤ (N:ℝ)*(N:ℝ)*(N:ℝ)^(1/10:ℝ) := by
        push_cast
        gcongr
      _ = _ := by
        rw [show (N:ℝ)*(N:ℝ) = (N:ℝ)^(2:ℝ) by norm_num [Real.rpow_natCast, pow_two],
          ← Real.rpow_add (show 0 < (N:ℝ) by exact_mod_cast hN)]
        norm_num
    apply (AquilaSparseDensity.section_bound C hC hAP N a h U V W M r Q (AquilaSparseDensity.productNat x) t H
      ((AquilaSparseDensity.productNat x).gcd (AquilaSparseDensity.productNat y)) hN hk (Nat.gcd_pos_of_pos_left _ hk) hh ht'.1 hU
      hgN hEN hQ B hB0 (fun j hj => hτ j (hj.trans (hQ.trans hN2)))
      (hτ t (ht'.2.trans (hQ.trans hN2)))).trans
    have hInv : 1/((U:ℝ)+1) ≤ (N:ℝ)^(-(1/100:ℝ)) := by
      rw [Real.rpow_neg (Nat.cast_nonneg N), ← one_div]
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by exact_mod_cast hN) _) hUreal
    have hL : (1+Real.log (N:ℝ))^2 ≤ B^2 := pow_le_pow_left₀ hlog hB 2
    have hdiv : B^3/((U:ℝ)+1) ≤ B^3*(N:ℝ)^(-(1/100:ℝ)) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hInv (by positivity)
    dsimp only [D]
    gcongr
  have hST (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ Y x) (r : ℕ) :
      |sumT x y r| ≤ (Q:ℝ)^2*B^2*D := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ t ∈ T y r, B^2*((Q:ℝ)*D) := by
        apply sum_le_sum
        intro t ht
        rw [abs_mul]
        have htQ := (mem_Icc.mp (mem_filter.mp ht).1).2
        exact mul_le_mul (AquilaSparseDensity.abs_marked N h U V W M r t B hB0
          (fun j hj => hτ j (hj.trans (htQ.trans (hQ.trans hN2))))) (hSec x hx y hy r t ht)
          (abs_nonneg _) (by positivity)
      _ = ((T y r).card:ℝ)*(B^2*((Q:ℝ)*D)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (Q:ℝ)*(B^2*((Q:ℝ)*D)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcT y r) (by positivity)
      _ = _ := by ring
  have hterm (x : ℕ × ℕ) (hx : x ∈ X) (y : ℕ × ℕ) (hy : y ∈ Y x) (r : ℕ) :
      |AquilaSparseDensity.w x * AquilaSparseDensity.w y * K' x y * sumT x y r| ≤ f x*f y*((Q:ℝ)^2*B^4*G'*D) := by
    obtain ⟨hk,hl,hkN,hlN,hgN⟩ := hkg x hx y hy
    have hkl : AquilaSparseDensity.productNat x*AquilaSparseDensity.productNat y ≤ N^2 := by rw [pow_two]; gcongr
    have hb := kernel_bound N (h*N) (AquilaSparseDensity.productNat x) (AquilaSparseDensity.productNat y) R B G' hk hl
      (Nat.mul_pos hh hN) hB0 hgN (fun n hn => hτ n (hn.trans hkl))
    rw [abs_mul, abs_mul, abs_mul]
    calc
      _ ≤ |AquilaSparseDensity.w x| * |AquilaSparseDensity.w y| * (B^2*G'/((AquilaSparseDensity.productNat x:ℝ)*(AquilaSparseDensity.productNat y:ℝ)))*((Q:ℝ)^2*B^2*D) := by
        apply mul_le_mul _ (hST x hx y hy r) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hb (by positivity)
      _ = _ := by dsimp [f]; ring
  have hQR : (Q:ℝ)*R ≤ N := by
    have h := Nat.div_mul_le_self (N-1) (a*R)
    have h' : Q*R ≤ Q*(a*R) := Nat.mul_le_mul_left Q (by simpa using Nat.mul_le_mul_right R ha)
    exact_mod_cast h'.trans (h.trans (Nat.sub_le _ _))
  have hscale : (R:ℝ)*(Q:ℝ)^2 ≤ (N:ℝ)^2/(R:ℝ) := by
    apply (le_div_iff₀ hRreal).mpr
    nlinarith only [pow_le_pow_left₀ (show 0 ≤ (Q:ℝ)*R by positivity) hQR 2]
  let Z := (R:ℝ)*((Q:ℝ)^2*B^4*G'*D)
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have hz (x y : ℕ × ℕ) (hx : x ∈ X) (hy : y ∈ Y x) :
      |∑ r ∈ Ico R (2*R), AquilaSparseDensity.w x*AquilaSparseDensity.w y*K' x y*sumT x y r| ≤ Z*f x*f y := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun r _ => hterm x hx y hy r).trans_eq ?_)
    rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show 2*R-R=R by omega]
    dsimp [Z]
    ring
  change |∑ x ∈ X, ∑ y ∈ Y x, ∑ r ∈ Ico R (2*R), AquilaSparseDensity.w x*AquilaSparseDensity.w y*K' x y*sumT x y r| ≤ _
  calc
    _ ≤ ∑ x ∈ X, ∑ y ∈ Y x, Z*f x*f y := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply sum_le_sum
      intro x hx
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y hy => hz x y hx hy)
    _ ≤ ∑ x ∈ X, ∑ y ∈ X, Z*f x*f y := by
      exact sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (hY x) fun y _ _ =>
        mul_nonneg (mul_nonneg hZ (fpos x)) (fpos y)
    _ = Z*(∑ x ∈ X, f x)^2 := by rw [pow_two, sum_mul_sum, mul_sum]; simp only [mul_sum,mul_assoc]
    _ ≤ Z*(B^3)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (sum_nonneg fun x _ => fpos x) (AquilaSparseDensity.abs_weight_sum N a J K hN hB) 2) hZ
    _ = ((R:ℝ)*(Q:ℝ)^2)*(B^10*G'*D) := by dsimp [Z]; ring
    _ ≤ _ := by
      dsimp only [D,G']
      rw [← mul_assoc, ← mul_assoc]
      gcongr

private theorem raw_bound :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀,
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → 1 ≤ R → (h:ℝ) ≤ Real.log (N:ℝ)^15 →
        let U := ⌊(N:ℝ)^(1/100:ℝ)⌋₊
        let M := ⌊(N:ℝ)^(11/20:ℝ)⌋₊
        let J := ⌊(N:ℝ)^(1/2000:ℝ)⌋₊
        let K := ⌊(N:ℝ)^(1/250:ℝ)⌋₊
        let G := ⌊(N:ℝ)^(1/10000:ℝ)⌋₊
        let G₀ := ⌊(N:ℝ)^(1/20000:ℝ)⌋₊
        let H := ⌊(N:ℝ)^(1/10:ℝ)⌋₊
        |raw N a h U V W M J K R G G₀ H| ≤ C * (N:ℝ)^2 / ((R:ℝ)*Real.log (N:ℝ)^52) := by
  obtain ⟨C,hC,hAP⟩ := ChowlaReflectedTypeIProof.ap_moebius_coprime_bound
  obtain ⟨T,hT⟩ := eventually_atTop.mp AquilaSparseDensity.eventual_bounds
  refine ⟨16*C+1,by linarith,max 4 T,le_max_left _ _,?_⟩
  intro N hN a h V W R ha hh hR hlogh
  obtain ⟨hN4,hB,hτ,h15,h52⟩ := hT N ((le_max_right _ _).trans hN)
  intro U M J K G G₀ H
  have hn : 1 ≤ N := by omega
  have hnR : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hhDry : 0 < h*N := Nat.mul_pos hh hn
  have hG : (G₀:ℝ) ≤ (N:ℝ)^(1/20000:ℝ) := Nat.floor_le (by positivity)
  rw [raw_expanded N a h U V W M J K R G G₀ H hhDry]
  have hb := expanded_bound C hC (by simpa only [AquilaSparseDensity.mu] using hAP) N a h U V W M J K R G G₀ H hn ha hh hR
    (hlogh.trans h15) rfl hG _ hB hτ
  refine hb.trans ?_
  have hAbs := AquilaSparseDensity.absorb_exponents hnR (show 0 ≤ C by linarith)
  have hRpos : 0 < (R:ℝ) := by exact_mod_cast hR
  have hlog : 0 < Real.log (N:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have h52pos : 0 < Real.log (N:ℝ)^52 := by positivity
  have hinv : (N:ℝ)^(-(1/10000:ℝ)) ≤ (Real.log (N:ℝ)^52)⁻¹ := by
    rw [Real.rpow_neg (Nat.cast_nonneg N)]
    exact inv_anti₀ h52pos h52
  calc
    _ = ((N:ℝ)^2/(R:ℝ))*(((N:ℝ)^(1/1000000:ℝ))^10*(N:ℝ)^(1/20000:ℝ)*
      (16*C*(N:ℝ)^(-(1/5000:ℝ))*((N:ℝ)^(1/1000000:ℝ))^2 +
        ((N:ℝ)^(1/1000000:ℝ))^3*(N:ℝ)^(-(1/100:ℝ)))) := by ring
    _ ≤ ((N:ℝ)^2/(R:ℝ))*((16*C+1)*(N:ℝ)^(-(1/10000:ℝ))) :=
      mul_le_mul_of_nonneg_left hAbs (by positivity)
    _ ≤ ((N:ℝ)^2/(R:ℝ))*((16*C+1)*(Real.log (N:ℝ)^52)⁻¹) := by gcongr
    _ = _ := by ring

end AquilaUnitLargeModes

theorem Conjectures.Goldbach.AlpogeAquilaSourceVaughanRamanujanUnitLargeModes : (by
  classical
  exact
    let A := fun (N h U q v : ℕ) =>
      ∑ d ∈ (q/v).divisors.filter (fun d =>
          U < d ∧ U < (q/v)/d ∧ d.Coprime h ∧ ((q/v)/d).Coprime h ∧
            (N : ℝ)^(47/100 : ℝ) < ((v*d : ℕ) : ℝ)),
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius ((q/v)/d) : ℝ)
    let S := fun (N a q J : ℕ) =>
      ((Finset.Icc (J+1) N) ×ˢ (Finset.Icc (J+1) N)).filter (fun x : ℕ × ℕ =>
        x.1*x.2 ≤ N ∧ (x.1*x.2).Coprime (a*q*N))
    let w := fun x : ℕ × ℕ =>
      (ArithmeticFunction.moebius x.1 : ℝ) * ArithmeticFunction.vonMangoldt x.2
    let F := fun (N a q t D k l R : ℕ) (I : Finset ℕ) =>
      let s := k.lcm l
      let g := k.gcd l
      let Bₛ := ⌊(N : ℝ)^(21/200000 : ℝ)⌋₊
      let E := fun (u v : ℕ) => ∏ p ∈ u.primeFactors.filter
        (fun p => ¬ p^u.factorization p ∣ v), p^u.factorization p
      (∑ b ∈ (Finset.range s).filter (fun b : ℕ =>
          (a*q*b) % k = N % k ∧ (a*t*b) % l = N % l),
        ∑ m ∈ (s/g).divisors.filter (fun m =>
          R < g*m^2 ∧ Bₛ < E (g*m) l ∧ Bₛ < E (g*m) k ∧ ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊ < m/(m.gcd (l/g)) ∧ ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊ < m/(m.gcd (k/g))),
          ∑ d ∈ m.divisors.filter (fun d => R < g*d ∧ m/d = 1),
            (d : ℝ) * (ArithmeticFunction.moebius (m/d) : ℝ) *
              (((I.card : ℝ)*(D.totient : ℝ)) / ((D : ℝ)*(g : ℝ)*(d : ℝ)))) / ((s/g : ℕ) : ℝ)
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, 4 ≤ N₀ ∧ ∀ N ≥ N₀, Even N →
      let L := Real.log (N : ℝ)
      let U := ⌊(N : ℝ)^(1/100 : ℝ)⌋₊
      let M := ⌊(N : ℝ)^(11/20 : ℝ)⌋₊
      let J := ⌊(N : ℝ)^(1/2000 : ℝ)⌋₊
      let K := ⌊(N : ℝ)^(1/250 : ℝ)⌋₊
      let G := ⌊(N : ℝ)^(1/10000 : ℝ)⌋₊
      let G₀ := ⌊(N : ℝ)^(1/20000 : ℝ)⌋₊
      let H := ⌊(N : ℝ)^(1/10 : ℝ)⌋₊
      ∀ a h V W R : ℕ, 1 ≤ a → 1 ≤ h → h ∣ a → a.Coprime N →
        (a : ℝ) ≤ L^42 → (h : ℝ) ≤ L^15 →
        L^70 ≤ (V : ℝ) → V ≤ W → (W : ℝ) ≤ (N : ℝ)^(9/20 : ℝ) →
        1 ≤ R → (R : ℝ) ≤ (N : ℝ)^(51/100 : ℝ) →
        let Q : Finset ℕ := (Finset.Icc 1 ((N-1)/(a*R))).filter (fun q : ℕ =>
          q.Coprime N ∧ (N : ℝ)^(49/100 : ℝ) < (q : ℝ))
        let VQ := fun q : ℕ => q.divisors.filter (fun v => V ≤ v ∧ v ≤ W ∧ v.Coprime N)
        |∑ q ∈ Q, ∑ t ∈ Q.filter (fun t => q.gcd t ≤ U ∧ (q+H < t ∨ t+H < q)),
          ∑ v ∈ VQ q, ∑ z ∈ VQ t,
            let I := (Finset.Ico R (2*R)).filter (fun r : ℕ =>
              M < (q/v)*r ∧ M < (t/z)*r ∧ a*r*q < N ∧ a*r*t < N)
            ∑ x ∈ (S N a q J).filter (fun x : ℕ × ℕ => K < x.1*x.2), ∑ y ∈ (S N a t J).filter (fun y : ℕ × ℕ =>
              K < y.1*y.2 ∧ R ≤ G * (x.1*x.2).lcm (y.1*y.2) ∧
                (x.1*x.2).gcd (y.1*y.2) ≤ G₀ ∧
                (x.1*x.2).gcd (y.1*y.2) ∣ max q t-min q t),
                A N h U q v * A N h U t z * w x * w y *
                  F N a q t (h*N) (x.1*x.2) (y.1*y.2) R I| ≤ C * (N : ℝ)^2 / ((R : ℝ)*L^52)) := by
  classical
  obtain ⟨C,hC,N₀,hN₀,h⟩ := AquilaUnitLargeModes.raw_bound
  refine ⟨C,hC,N₀,hN₀,?_⟩
  intro N hN _
  dsimp only
  intro a h₁ V W R ha hh _ _ _ hhlog _ _ _ hR _
  have hb := h N hN a h₁ V W R ha hh hR hhlog
  dsimp only [AquilaUnitLargeModes.raw,AquilaSparseDensity.A,AquilaSparseDensity.S,
    AquilaSparseDensity.w,AquilaUnitLargeModes.F,AquilaSparseDensity.productNat,
    AquilaSparseDensity.spaced] at hb
  convert hb using 1
  congr
