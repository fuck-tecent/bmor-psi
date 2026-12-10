import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.RegularSixthBound
import Conjectures.Goldbach.BlomerPascadi2026BilinearKloostermanExceptional.OddSquarefreeMoment

section

namespace BlomerPascadiResearch

theorem sixth_numeric_shape {c d H : ℕ} (hc : 0<c) (hd : 0<d)
    (hH : H^2 ≤ c) (hg : sixthAdmissible c d) :
    (d:ℝ)*(H:ℝ)^8*((c:ℝ)+(H:ℝ)^2*((Nat.floorRoot 2 (c*d):ℝ)/d)+
      (H:ℝ)^4*((Nat.floorRoot 2 (c*d):ℝ)/(d:ℝ)^3)) ≤ 3*(c:ℝ)^(93/16:ℝ) := by
  let U := (c:ℝ)^(13/16:ℝ)
  let V := (c:ℝ)^(3/16:ℝ)
  let F := (Nat.floorRoot 2 (c*d):ℝ)
  have hcR : 0<(c:ℝ) := by exact_mod_cast hc
  have hdR : 0<(d:ℝ) := by exact_mod_cast hd
  have hu : 0≤U := Real.rpow_nonneg hcR.le _
  have hF : 0≤F := by dsimp only [F]; positivity
  obtain ⟨hdu,hfu,hv⟩ := hg
  change (d:ℝ) ≤ U at hdu
  change F ≤ U at hfu
  change F*V ≤ (d:ℝ)^2 at hv
  have huv : U*V=(c:ℝ) := by dsimp only [U,V]; rw [← Real.rpow_add hcR]; norm_num
  have htail : (c:ℝ)*(F/(d:ℝ)^2) ≤ U := by
    calc
      _ = U*((F*V)/(d:ℝ)^2) := by rw [← huv]; ring
      _ ≤ U*1 := mul_le_mul_of_nonneg_left ((div_le_one (sq_pos_of_pos hdR)).mpr hv) hu
      _ = _ := mul_one _
  have h2 : (H:ℝ)^2 ≤ c := by exact_mod_cast hH
  have h4 : (H:ℝ)^4 ≤ (c:ℝ)^2 := by simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h2 2
  have h8 : (H:ℝ)^8 ≤ (c:ℝ)^4 := by simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg _) h2 4
  have ha : (d:ℝ)*c ≤ (c:ℝ)*U := by simpa [mul_comm] using mul_le_mul_of_nonneg_right hdu hcR.le
  have hb : (H:ℝ)^2*F ≤ (c:ℝ)*U := mul_le_mul h2 hfu hF hcR.le
  have hz : (H:ℝ)^4*(F/(d:ℝ)^2) ≤ (c:ℝ)*U := by
    calc
      _ ≤ (c:ℝ)^2*(F/(d:ℝ)^2) := mul_le_mul_of_nonneg_right h4 (div_nonneg hF (sq_nonneg _))
      _ = (c:ℝ)*((c:ℝ)*(F/(d:ℝ)^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htail hcR.le
  let Y := (c:ℝ)+(H:ℝ)^2*(F/d)+(H:ℝ)^4*(F/(d:ℝ)^3)
  have hy : (d:ℝ)*Y ≤ 3*((c:ℝ)*U) := by
    calc
      _ = (d:ℝ)*c+(H:ℝ)^2*F+(H:ℝ)^4*(F/(d:ℝ)^2) := by dsimp only [Y]; field_simp
      _ ≤ _ := by linarith
  have hexp : (c:ℝ)^4*((c:ℝ)*U)=(c:ℝ)^(93/16:ℝ) := by
    dsimp only [U]
    rw [show (c:ℝ)^4*((c:ℝ)*(c:ℝ)^(13/16:ℝ))=(c:ℝ)^5*(c:ℝ)^(13/16:ℝ) by ring,
      ← Real.rpow_natCast (c:ℝ) 5,← Real.rpow_add hcR]
    norm_num
  calc
    _ = (H:ℝ)^8*((d:ℝ)*Y) := by ring
    _ ≤ (c:ℝ)^4*(3*((c:ℝ)*U)) := mul_le_mul h8 hy (by dsimp only [Y,F]; positivity) (by positivity)
    _ = 3*((c:ℝ)^4*((c:ℝ)*U)) := by ring
    _ = _ := by rw [hexp]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical MatrixGroups
open Matrix

namespace BlomerPascadiResearch

theorem regular_sixth_gate {η : ℝ} (hη : 0<η) :
    ∃ A : ℝ, 0<A ∧ ∀ (c q e d H : ℕ) [NeZero c] [NeZero d] [Fintype (RingLine (ZMod c))] [DecidableEq (RingLine (ZMod c))]
      (hd : d ∣ c) [Fintype (modulusHom hd).range] [DecidableEq (modulusHom hd).range],
      c=q*(e*d) → 0<H → H^2≤c → sixthAdmissible c d →
      (4*(c.divisors.card:ℝ)^2)^2*((((q*q.divisors.card)^2*(e^2*e.divisors.card)):ℕ):ℝ)*
        ‖((regularGram (modulusHom hd).rangeRestrict H)^3).trace‖ ≤
        (c:ℝ)^2*(A*(c:ℝ)^(31/16+η:ℝ))^3 := by
  let δ := η/4
  have hδ : 0<δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,htr⟩ := regular_sixth_estimate hδ
  obtain ⟨D,hD,hτ⟩ := Conjectures.Goldbach.LinnikK3EhOnly.BundledOutside.LinnikK3Outside.MinorDivisorBounds.divisor_card_le_rpow hδ
  let A := max 1 (48*C*D^11)
  have hA : 1≤A := le_max_left _ _
  have hA3 : 48*C*D^11 ≤ A^3 := (le_max_right ..).trans (le_self_pow₀ hA (by decide : (3:ℕ)≠0))
  refine ⟨A,by linarith,?_⟩
  intro c q e d H _ _ _ _ hd _ _ heq hH hs hg
  let T := (c.divisors.card:ℝ)
  let Z := (c:ℝ)^δ
  let U := (c:ℝ)^(93/16:ℝ)
  let Y := (c:ℝ)+(H:ℝ)^2*((Nat.floorRoot 2 (c*d):ℝ)/d)+(H:ℝ)^4*((Nat.floorRoot 2 (c*d):ℝ)/(d:ℝ)^3)
  have hT : 0≤T := Nat.cast_nonneg _
  have hY : 0≤Y := by dsimp only [Y]; positivity
  have hZ : 0≤Z := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hU : 0≤U := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hc := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcR : 0<(c:ℝ) := by exact_mod_cast hc
  have heqR : (c:ℝ)=(q:ℝ)*((e:ℝ)*d) := by exact_mod_cast heq
  have hm (k : ℕ) (hk : k∣c) : (k.divisors.card:ℝ) ≤ T := by
    dsimp only [T]
    exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hc.ne' hk)
  have hq := hm q (heq ▸ dvd_mul_right q (e*d))
  have he := hm e (heq ▸ (dvd_mul_right e d).trans (dvd_mul_left (e*d) q))
  have hdd := hm d hd
  have hB : ((((q*q.divisors.card)^2*(e^2*e.divisors.card)):ℕ):ℝ) ≤
      ((q:ℝ)*T)^2*((e:ℝ)^2*T) := by push_cast; gcongr
  have htr' := htr c d H hd hH
  have htr'' : ‖((regularGram (modulusHom hd).rangeRestrict H)^3).trace‖ ≤
      C*Z*(d:ℝ)^3*T*T^3*(H:ℝ)^8*Y := by
    apply htr'.trans
    change C*Z*(d:ℝ)^3*d.divisors.card*T^3*(H:ℝ)^8*Y ≤ _
    gcongr
  have hg' : (d:ℝ)*(H:ℝ)^8*Y ≤ 3*U := sixth_numeric_shape hc (Nat.pos_of_ne_zero (NeZero.ne d)) hs hg
  have htD : T≤D*Z := hτ c hc
  have hexp : Z*Z^11*U=((c:ℝ)^(31/16+η:ℝ))^3 := by
    dsimp only [Z,U]
    rw [← Real.rpow_mul_natCast hcR.le,← Real.rpow_add hcR,← Real.rpow_add hcR,← Real.rpow_mul_natCast hcR.le]
    congr 1
    dsimp only [δ]; push_cast; ring
  calc
    _ ≤ (4*T^2)^2*(((q:ℝ)*T)^2*((e:ℝ)^2*T))*(C*Z*(d:ℝ)^3*T*T^3*(H:ℝ)^8*Y) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB (sq_nonneg _)) htr'' (norm_nonneg _) (by positivity)
    _ = ((q:ℝ)*((e:ℝ)*d))^2*(16*C*Z*T^11)*((d:ℝ)*(H:ℝ)^8*Y) := by ring
    _ = (c:ℝ)^2*(16*C*Z*T^11)*((d:ℝ)*(H:ℝ)^8*Y) := by rw [heqR]
    _ ≤ (c:ℝ)^2*(16*C*Z*(D*Z)^11)*(3*U) := by gcongr
    _ = (c:ℝ)^2*((48*C*D^11)*(Z*Z^11*U)) := by ring
    _ ≤ (c:ℝ)^2*(A^3*((c:ℝ)^(31/16+η:ℝ))^3) := by rw [hexp]; gcongr
    _ = _ := by rw [mul_pow]

end BlomerPascadiResearch

end

section

open scoped BigOperators Classical
open Matrix OnePoint

namespace BlomerPascadiResearch

noncomputable def localWordTrace (p : ℕ) (t : ShiftTriple) (r : ℤ) : ℂ :=
  if hp : p.Prime then
    have : Fact p.Prime := ⟨hp⟩
    (projectiveReducedTrace (fourProjectiveSteps (F := ZMod p) t.1 t.2.1 t.2.2 r) : ℂ)
  else 0

theorem product_word_as_factors (c : ℕ) (t : ShiftTriple) (r : ℤ) :
    productWordTrace c t.1 t.2.1 t.2.2 r = ∏ p ∈ c.primeFactors, localWordTrace p t r := by
  rw [← Finset.prod_coe_sort c.primeFactors (fun p => localWordTrace p t r)]
  apply Finset.prod_congr rfl
  intro p _
  simp only [localWordTrace, dite_eq_left (Nat.prime_of_mem_primeFactors p.property)]

theorem product_word_coprime {d q : ℕ} (hc : d.Coprime q) (t : ShiftTriple) (r : ℤ) :
    productWordTrace (d * q) t.1 t.2.1 t.2.2 r =
      productWordTrace d t.1 t.2.1 t.2.2 r * productWordTrace q t.1 t.2.1 t.2.2 r := by
  simp only [product_word_as_factors, hc.primeFactors_mul, Finset.prod_union hc.disjoint_primeFactors]

theorem local_word_period {p : ℕ} (hp : p.Prime) (t : ShiftTriple) {x y : ℤ}
    (he : (x : ZMod p) = y) : localWordTrace p t x = localWordTrace p t y := by
  simp only [localWordTrace, dite_eq_left hp, fourProjectiveSteps, he]

theorem local_word_norm {p : ℕ} (hp : p.Prime) (t : ShiftTriple) (r : ℤ) :
    ‖localWordTrace p t r‖ ≤ p := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  let g := fourProjectiveSteps (F := ZMod p) t.1 t.2.1 t.2.2 r
  let X := OnePoint (ZMod p)
  let f (x : X) : ℤ := if g • x = x then 1 else 0
  have h0 : 0 ≤ ∑ x, f x := Finset.sum_nonneg (fun x _ => by dsimp only [f]; split <;> decide)
  have h1 : (∑ x, f x) ≤ ∑ _x : X, (1 : ℤ) := Finset.sum_le_sum (fun x _ => by dsimp only [f]; split <;> decide)
  have hcard : Fintype.card X = p + 1 := (Fintype.card_option (α := ZMod p)).trans (by rw [ZMod.card])
  have h2 : (∑ x, f x) ≤ (p : ℤ) + 1 := by simpa [hcard] using h1
  have h3 : |(∑ x, f x) - 1| ≤ (p : ℤ) := abs_le.mpr ⟨by have := hp.pos; omega, by omega⟩
  rw [localWordTrace, dite_eq_left hp, Complex.norm_intCast]
  exact_mod_cast h3

theorem prime_factor_moment_reduction {p q : ℕ} [NeZero p] (hp : p.Prime) (hc : p.Coprime q)
    (H : ℕ) (a : ShiftTriple → ℂ) (w : ℤ → ℂ) :
    let a' (u : ZMod p) (t : ShiftTriple) := (p : ℂ)⁻¹ * a t * localWordTrace p t (u.val : ℤ)
    let w' (u : ZMod p) (r : ℤ) := if (r : ZMod p) = u then w r else 0
    mixedProductMoment (p * q) H a w = (p : ℂ) * ∑ u : ZMod p, mixedProductMoment q H (a' u) (w' u) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  dsimp only
  simp only [mixedProductMoment, Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (ZMod p)))]
  apply Finset.sum_congr rfl
  intro v _
  let t := wordTriple v
  let r := v.2.2.2
  change (a t * w r) * productWordTrace (p * q) t.1 t.2.1 t.2.2 r = _
  rw [product_word_coprime hc t r, product_word_as_factors p t r, hp.primeFactors, Finset.prod_singleton]
  rw [Finset.sum_eq_single (r : ZMod p)]
  · have he : (((r : ZMod p).val : ℤ) : ZMod p) = r := by simp
    simp only [ite_eq_left (show (v.2.2.2 : ZMod p) = (r : ZMod p) from rfl)]
    change a t * w r * (localWordTrace p t r * _) =
      (p : ℂ) * ((((p : ℂ)⁻¹ * a t * localWordTrace p t ((r : ZMod p).val)) * w r) * _)
    rw [local_word_period hp t he]
    have hpc : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
    field_simp
    rfl
  · intro u _ hne
    simp [Ne.symm hne, r]
  · simp

theorem all_squarefree_mixed_moment {η : ℝ} (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (c H : ℕ), Squarefree c → 0 < H → 2 * H ^ 2 ≤ c →
      ∀ (a : ShiftTriple → ℂ) (w : ℤ → ℂ), (∀ t ∈ tripleBox H, ‖a t‖ ≤ 1) →
        (∀ r ∈ symmetricInterval H, ‖w r‖ ≤ 1) →
        ‖mixedProductMoment c H a w‖ ≤ C * (c : ℝ) ^ (15 / 8 + η) := by
  obtain ⟨C,hC,hodd⟩ := odd_mixed_moment_bound hη
  refine ⟨4 * C, by positivity, ?_⟩
  intro c H hc hH hsq a w ha hw
  by_cases he : 2 ∣ c
  · obtain ⟨q, rfl⟩ := he
    obtain ⟨hcop, _, hq⟩ := Nat.squarefree_mul_iff.mp hc
    have ho : ¬2 ∣ q := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mp hcop
    have hqs : H ^ 2 ≤ q := by omega
    let A (u : ZMod 2) (t : ShiftTriple) := (2 : ℂ)⁻¹ * a t * localWordTrace 2 t (u.val : ℤ)
    let W (u : ZMod 2) (r : ℤ) := if (r : ZMod 2) = u then w r else 0
    have hA (u : ZMod 2) (t : ShiftTriple) (ht : t ∈ tripleBox H) : ‖A u t‖ ≤ 1 := by
      simp only [A, norm_mul, norm_inv, Complex.norm_ofNat]
      have hn := local_word_norm Nat.prime_two t (u.val : ℤ)
      calc
        _ ≤ (2 : ℝ)⁻¹ * 1 * 2 := by
          gcongr
          · exact ha t ht
          · exact_mod_cast hn
        _ = _ := by norm_num
    have hW (u : ZMod 2) (r : ℤ) (hr : r ∈ symmetricInterval H) : ‖W u r‖ ≤ 1 := by
      by_cases h : (r : ZMod 2) = u <;> simp [W, h, hw r hr]
    have hm (u : ZMod 2) : ‖mixedProductMoment q H (A u) (W u)‖ ≤ C * (q : ℝ) ^ (15 / 8 + η) :=
      hodd q H hq ho hH hqs (A u) (W u) (hA u) (hW u)
    have hs := norm_sum_le_card_times (Finset.univ : Finset (ZMod 2)) _ _ (fun u _ => hm u)
    have ht := prime_factor_moment_reduction Nat.prime_two hcop H a w
    change mixedProductMoment (2 * q) H a w = (2 : ℂ) * ∑ u, mixedProductMoment q H (A u) (W u) at ht
    rw [ht, norm_mul, Complex.norm_ofNat]
    simp only [Finset.card_univ, ZMod.card, Nat.cast_ofNat] at hs
    push_cast
    calc
      _ ≤ 2 * (2 * (C * (q : ℝ) ^ (15 / 8 + η))) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ ≤ _ := by
        have hpow : (q : ℝ) ^ (15 / 8 + η) ≤ (2 * (q : ℝ)) ^ (15 / 8 + η) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by linarith)
        nlinarith [mul_le_mul_of_nonneg_left hpow hC.le]
  · have h := hodd c H hc he hH (by omega) a w ha hw
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (Nat.cast_nonneg c) _))

end BlomerPascadiResearch

end
