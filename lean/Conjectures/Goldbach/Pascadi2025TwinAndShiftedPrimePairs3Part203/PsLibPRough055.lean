import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibPRough054
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsLibTDispEnvelope

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from Goldbach-Proofs contributors, Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough055
-- at 7e36bd86704bf69029636c7bdbcd987c88472e0b. Shared sieve and
-- character estimates are imported only once, from the Wang sieve library.

-- Fixed-residue adaptation of RoughRemoved, RoughBlock, RoughGrouped, RoughGroupSum, RoughGroupBudget, RoughGroupGeometry, RoughLow.
section SourceRoughRemoved

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

private theorem smallCap_scaling {H : ℕ} (hH : 4 ≤ H) {δ : ℝ} (hδ : 0 < δ) :
    ⌊((4*H:ℕ):ℝ)^(δ/4)⌋₊ ≤ smoothCap H δ := by
  unfold smoothCap
  apply Nat.floor_mono
  have hh : ((4*H:ℕ):ℝ) ≤ (H:ℝ)^2 := by
    push_cast
    have h : (4:ℝ) ≤ H := by exact_mod_cast hH
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg H)]
  calc
    _ ≤ ((H:ℝ)^2)^(δ/4) := Real.rpow_le_rpow (Nat.cast_nonneg _) hh (by linarith)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (Nat.cast_nonneg H)]
      congr 1
      norm_num
      ring

theorem eventually_removed_rectangles (a A K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, (Z:ℝ) ≤ (log H)^K →
      ∀ T : Finset (ℕ×ℕ×ℕ), (∀ p ∈ T, 1 ≤ tripleModulus p ∧
        (tripleModulus p:ℝ) ≤ (H:ℝ)^(5/8:ℝ)) →
      ∀ f : (ℕ×ℕ×ℕ) → ℝ, (∀ p ∈ T, |f p| ≤ 1) →
      ∀ M N : ℕ, M*N ≤ H →
      ∀ B F : ℕ → ℝ,
        (∀ m ∈ Ioc M (2*M), |B m| ≤ (log H*tau m)^6) →
        (∀ n ∈ Ioc N (2*N), |F n| ≤ (log H*tau n)^6) →
        |∑ p ∈ T \ retained H Z δ T, f p *
          Pascal.Prime.rectangle a (tripleModulus p) M N B F| ≤ (H:ℝ)/(log H)^A := by
  have hfour : Tendsto (fun n : ℕ => 4*n) atTop atTop := by
    exact tendsto_atTop_mono (fun n => show n ≤ 4*n by omega) tendsto_id
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hfour.eventually (eventually_bad_rectangles a 0 6 6 6 6 (A+2) K
    (show 0 < δ/4 by linarith)),eventually_ge_atTop 4,hl.eventually_ge_atTop 2] with H hh hH hL
  change 2 ≤ log (H:ℝ) at hL
  intro Z hZ T hT f hf M N hMN B F hB hF
  let X := 4*H
  let E := T \ retained H Z δ T
  have hx : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hX : (H:ℝ) ≤ X := by
    dsimp [X]
    push_cast
    nlinarith
  have hlog := Real.log_le_log (zero_lt_one.trans_le hx) hX
  have hLX : 0 < log (X:ℝ) := (by linarith : 0 < log (H:ℝ)).trans_le hlog
  change ∀ (Z : ℕ), (Z:ℝ) ≤ (log X)^K → _ at hh
  have hZX := hZ.trans (pow_le_pow_left₀ (Real.log_natCast_nonneg _) hlog K)
  have hE (p : ℕ×ℕ×ℕ) (hp : p ∈ E) : tripleModulus p ∈ badModuli X Z (δ/4) := by
    obtain ⟨hpT,hpRet⟩ := mem_sdiff.mp hp
    obtain ⟨hp₁,hp₂⟩ := hT p hpT
    have hbound : tripleModulus p ∈ Icc 1 (modulusCap X) := by
      refine mem_Icc.mpr ⟨hp₁,Nat.le_floor ?_⟩
      exact hp₂.trans ((Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (5:ℝ)/8≤63/100)).trans
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hX (by norm_num)))
    have hcut : ¬ smoothKey Z p ∈ smoothPairs H δ := fun h => hpRet (mem_filter.mpr ⟨hpT,h⟩)
    have hr : 0 < p.2.1 := Nat.pos_of_ne_zero (fun hz => by simp [tripleModulus,hz] at hp₁)
    have hs : 0 < p.2.2 := Nat.pos_of_ne_zero (fun hz => by simp [tripleModulus,hz] at hp₁)
    have hex :
        smoothCap H δ < smoothPart Z p.2.1 ∨ smoothCap H δ < smoothPart Z p.2.2 := by
      by_contra! hn
      exact hcut (mem_product.mpr ⟨mem_Icc.mpr ⟨smoothPart_pos hr,hn.1⟩,
        mem_Icc.mpr ⟨smoothPart_pos hs,hn.2⟩⟩)
    have hsc : ⌊(X:ℝ)^(δ/4)⌋₊ ≤ smoothCap H δ := smallCap_scaling hH hδ
    rcases hex with hr' | hs'
    · refine mem_bad_of_smoothPart hbound ?_ (hsc.trans_lt hr')
      exact (dvd_mul_left p.2.1 p.1).trans (dvd_mul_right _ _)
    · exact mem_bad_of_smoothPart hbound (dvd_mul_left _ _) (hsc.trans_lt hs')
  have hcoef (p : ℕ×ℕ×ℕ) (hp : p ∈ E) : |f p| ≤ tau (tripleModulus p)^0 := by
    simpa only [pow_zero] using hf p (mem_sdiff.mp hp).1
  have hw (n : ℕ) {w : ℝ} (h : |w| ≤ (log H*tau n)^6) :
      |w| ≤ scaleLog X^6*tau n^6 := by
    rw [← mul_pow]
    exact h.trans (pow_le_pow_left₀ (mul_nonneg (Real.log_natCast_nonneg _) (tau_nonneg n))
      (mul_le_mul_of_nonneg_right (hlog.trans (by unfold scaleLog; linarith)) (tau_nonneg n)) _)
  have hp (m : ℕ) (hm : m ∈ Ioc M (2*M)) (n : ℕ) (hn : n ∈ Ioc N (2*N)) :
      1 ≤ m*n ∧ m*n ≤ X := by
    obtain ⟨hm₁,hm₂⟩ := mem_Ioc.mp hm
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    refine ⟨Nat.mul_pos (Nat.zero_lt_of_lt hm₁) (Nat.zero_lt_of_lt hn₁),?_⟩
    exact (Nat.mul_le_mul hm₂ hn₂).trans ((show (2*M)*(2*N) = 4*(M*N) by ring).trans_le
      (Nat.mul_le_mul_left 4 hMN))
  have hb := hh Z hZX E hE f hcoef (Ioc M (2*M)) (Ioc N (2*N)) B F
    (fun m hm => hw m (hB m hm)) (fun n hn => hw n (hF n hn)) (fun m hm n hn _ => hp m hm n hn)
  refine hb.trans ?_
  have hlog0 : 0 < log (H:ℝ) := by linarith
  have hXval : (X:ℝ) = 4*(H:ℝ) := by dsimp [X]; push_cast; rfl
  calc
    _ ≤ (X:ℝ)/(log H)^(A+2) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hlog0 _) (pow_le_pow_left₀ hlog0.le hlog _)
    _ = ((H:ℝ)/(log H)^A)*(4/(log H)^2) := by rw [pow_add,hXval]; ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      ((div_le_one (sq_pos_of_pos hlog0)).mpr (by nlinarith [sq_nonneg (log (H:ℝ)-2)]))

end Pascal.Rough

end SourceRoughRemoved

section SourceRoughBlock

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

theorem columnBlock_sum (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ)
    (f : ((ℕ×ℕ)×(ℕ×ℕ×ℕ)) → ℝ) :
    (∑ p ∈ columnBlock H Z δ Q R S, f p) =
      ∑ uv ∈ smoothPairs H δ, ∑ i ∈ dyadicIndices (outerColumn uv.1 uv.2 Q),
        ∑ j ∈ dyadicIndices (roughColumn Z uv.1 R), ∑ k ∈ dyadicIndices (roughColumn Z uv.2 S),
          f (uv,i,j,k) := by
  unfold columnBlock
  rw [sum_biUnion]
  · simp only [sum_product,sum_singleton]
  · intro u _ v _ hn
    refine disjoint_left.mpr fun p hp hp' => hn ?_
    have h := mem_singleton.mp (mem_product.mp hp).1
    have h' := mem_singleton.mp (mem_product.mp hp').1
    exact h.symm.trans h'

def blockValue (Z : ℕ) (Q R S : Finset ℕ) (α β γ G : ℕ → ℝ)
    (p : (ℕ×ℕ)×(ℕ×ℕ×ℕ)) : ℝ :=
  let uv := p.1
  ∑ q ∈ dyadicPiece (outerColumn uv.1 uv.2 Q) p.2.1,
  ∑ r ∈ dyadicPiece (roughColumn Z uv.1 R) p.2.2.1,
  ∑ s ∈ dyadicPiece (roughColumn Z uv.2 S) p.2.2.2,
    α (q/(uv.1*uv.2))*β (uv.1*r)*γ (uv.2*s)*G (q*r*s)

theorem retained_block_sum (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ)
    (hR : ∀ r ∈ R, 0 < r) (hS : ∀ s ∈ S, 0 < s)
    (α β γ G : ℕ → ℝ) :
    (∑ p ∈ retained H Z δ (Q ×ˢ (R ×ˢ S)),
      α p.1 * β p.2.1 * γ p.2.2 * G (tripleModulus p)) =
      ∑ p ∈ columnBlock H Z δ Q R S, blockValue Z Q R S α β γ G p := by
  rw [columnBlock_sum, retained_dyadic_sum H Z δ Q R S hR hS α β γ G]
  rfl

theorem outerColumn_bound {Q : Finset ℕ} {u v q : ℕ} {R : ℝ}
    (hR : ∀ q ∈ Q, (q:ℝ) ≤ R) (hq : q ∈ outerColumn u v Q) :
    (q:ℝ) ≤ R*u*v := by
  obtain ⟨q₀,hq₀,rfl⟩ := mem_image.mp hq
  push_cast
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hR _ hq₀) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)

theorem column_modulus_mem {a Z u v q r s : ℕ} {Q R S X : ℝ}
    (he : R*S*X = Q) (hu : 0 < u) (hv : 0 < v)
    (hq : q ∈ outerColumn u v (Pascal.Prime.sourceModuli a R))
    (hr : r ∈ roughColumn Z u (Pascal.Prime.sourceModuli a S))
    (hs : s ∈ roughColumn Z v (Pascal.Prime.sourceModuli a X)) :
    q*r*s ∈ Pascal.Prime.sourceModuli a Q := by
  have hqo := outerColumn_mem hu hv hq
  have hr' : u*r ∈ Pascal.Prime.sourceModuli a S := (roughColumn_mem
    (fun _ hn => (mem_Icc.mp (mem_filter.mp hn).1).1) hr).1
  have hs' : v*s ∈ Pascal.Prime.sourceModuli a X := (roughColumn_mem
    (fun _ hn => (mem_Icc.mp (mem_filter.mp hn).1).1) hs).1
  have hp : (q/(u*v),u*r,v*s) ∈ Pascal.Prime.sourceModuli a R ×ˢ
      (Pascal.Prime.sourceModuli a S ×ˢ Pascal.Prime.sourceModuli a X) :=
    mem_product.mpr ⟨hqo.1,mem_product.mpr ⟨hr',hs'⟩⟩
  have h := column_product_mem he hp
  have he' : tripleModulus (q/(u*v),u*r,v*s) = q*r*s := by
    unfold tripleModulus
    change (q/(u*v))*(u*r)*(v*s) = q*r*s
    rw [show q/(u*v)*(u*r)*(v*s) = ((u*v)*(q/(u*v)))*r*s by ring,
      Nat.mul_div_cancel' hqo.2]
  simpa only [he'] using h

end
end Pascal.Rough

end SourceRoughBlock

section SourceRoughGrouped

open Finset Filter Real Goldbach.Dyadic2k.HighModulus TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

def rowMods (Q : Finset ℕ) (i : ℕ) (uv : ℕ×ℕ) : Finset ℕ :=
  dyadicPiece (outerColumn uv.1 uv.2 Q) i

def restrictedColumn (Z u j : ℕ) (R : Finset ℕ) (β : ℕ → ℝ) (r : ℕ) : ℂ :=
  if r ∈ dyadicPiece (roughColumn Z u R) j then (β (u*r):ℂ) else 0

def rowCoeff (Z : ℕ) (uv : ℕ×ℕ) (j k : ℕ) (R S : Finset ℕ) (β γ : ℕ → ℝ) : ℕ → ℂ :=
  splitWeight (2^j) (2^k) (fun r s => restrictedColumn Z uv.1 j R β r * restrictedColumn Z uv.2 k S γ s)

theorem rowMods_in_window {Q : Finset ℕ} {uv : ℕ×ℕ} {i : ℕ}
    (hu : 0 < uv.1) (hv : 0 < uv.2) (hQ : ∀ q ∈ Q, 0 < q) :
    rowMods Q i uv ⊆ Icc (2^i) (2*(2^i)) := by
  intro q hq
  have hpos (q : ℕ) (hq : q ∈ outerColumn uv.1 uv.2 Q) : 0 < q := by
    obtain ⟨q₀,hq₀,rfl⟩ := mem_image.mp hq
    exact Nat.mul_pos (Nat.mul_pos (hQ _ hq₀) hu) hv
  obtain ⟨_,h⟩ := dyadicPiece_mem hq hpos
  exact mem_Icc.mpr ⟨(mem_Ico.mp h).1,(mem_Ico.mp h).2.le⟩

theorem rowMods_multiplicity {H : ℕ} {δ : ℝ} {Q : Finset ℕ} (i : ℕ) {q : ℕ} (hq : q ≠ 0) :
    ((smoothPairs H δ).filter (fun uv => q ∈ rowMods Q i uv)).card ≤ q.divisors.card^2 := by
  refine (card_le_card ?_).trans (fixed_outer_multiplicity H δ hq)
  intro uv huv
  obtain ⟨huv,hq⟩ := mem_filter.mp huv
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  exact mem_filter.mpr ⟨huv,(outerColumn_mem (mem_Icc.mp hu).1 (mem_Icc.mp hv).1 (mem_filter.mp hq).1).2⟩

private theorem restricted_nonzero {Z u j r : ℕ} {R : Finset ℕ} {β : ℕ → ℝ}
    (h : restrictedColumn Z u j R β r ≠ 0) :
    r ∈ dyadicPiece (roughColumn Z u R) j := by
  by_contra hn
  exact h (by simp [restrictedColumn,hn])

private theorem restricted_norm {Z u j : ℕ} {R : Finset ℕ} {β : ℕ → ℝ}
    (hβ : ∀ n, |β n| ≤ 1) (r : ℕ) : ‖restrictedColumn Z u j R β r‖ ≤ 1 := by
  unfold restrictedColumn
  split
  · simpa using hβ (u*r)
  · simp

private theorem restricted_odd {Z u j r : ℕ} {R : Finset ℕ} {β : ℕ → ℝ}
    (hR : ∀ n ∈ R, 0 < n) (hZ : 2 ≤ Z) (h : restrictedColumn Z u j R β r ≠ 0) :
    Odd r := by
  apply Nat.not_even_iff_odd.mp
  intro he
  have hh := (roughColumn_mem hR (mem_filter.mp (restricted_nonzero h)).1).2.2 2 Nat.prime_two
    (even_iff_two_dvd.mp he)
  omega

theorem rowCoeff_weight {H Z j k K : ℕ} {uv : ℕ×ℕ} {R S : Finset ℕ} {β γ : ℕ → ℝ}
    (hZ : log (H:ℝ)^K ≤ Z)
    (hR : ∀ n ∈ R, 0 < n) (hS : ∀ n ∈ S, 0 < n)
    (hβ : ∀ n, |β n| ≤ 1) (hγ : ∀ n, |γ n| ≤ 1) :
    Pascal.ColumnWeight H (2^j) (2^k) 1 K (rowCoeff Z uv j k R S β γ) := by
  constructor
  · intro t ht
    have hpos : 0 < t :=
      (Nat.mul_pos (Nat.two_pow_pos j) (Nat.two_pow_pos k)).trans_le (mem_Icc.mp (mem_filter.mp ht).1).1
    have h := norm_splitWeight_le (R := 2^j)
      (fun r s => restrictedColumn Z uv.1 j R β r * restrictedColumn Z uv.2 k S γ s)
      (Nat.two_pow_pos k) hpos (show (0:ℝ) ≤ 1 by norm_num) (fun r _ s _ => by
        rw [norm_mul]
        have hb := restricted_norm (Z := Z) (u := uv.1) (j := j) (R := R) hβ r
        have hg := restricted_norm (Z := Z) (u := uv.2) (j := k) (R := S) hγ s
        simpa only [one_mul] using mul_le_mul hb hg (norm_nonneg _) (by norm_num))
    simpa [rowCoeff] using h
  · intro t ht hnonzero p hp hpd
    by_contra! hh
    apply hnonzero
    unfold rowCoeff splitWeight
    refine sum_eq_zero fun s _ => sum_eq_zero fun r _ => ?_
    split_ifs with he
    · by_contra hn
      have hr := restricted_nonzero (mul_ne_zero_iff.mp hn).1
      have hs := restricted_nonzero (mul_ne_zero_iff.mp hn).2
      have hd : p ∣ r*s := he ▸ hpd
      rcases hp.dvd_mul.mp hd with hd | hd
      · have hb := (roughColumn_mem hR (mem_filter.mp hr).1).2.2 p hp hd
        exact hh.not_ge (hZ.trans (Nat.cast_le.mpr hb.le))
      · have hb := (roughColumn_mem hS (mem_filter.mp hs).1).2.2 p hp hd
        exact hh.not_ge (hZ.trans (Nat.cast_le.mpr hb.le))
    · rfl

theorem rowCoeff_fold {Z j k : ℕ} {uv : ℕ×ℕ} {R S : Finset ℕ} {β γ : ℕ → ℝ}
    (hZ : 2 ≤ Z) (hR : ∀ n ∈ R, 0 < n) (hS : ∀ n ∈ S, 0 < n)
    (G : ℕ → ℂ) :
    (∑ t ∈ bulkT (2^j) (2^k), rowCoeff Z uv j k R S β γ t * G t) =
      ∑ r ∈ dyadicPiece (roughColumn Z uv.1 R) j, ∑ s ∈ dyadicPiece (roughColumn Z uv.2 S) k,
        (β (uv.1*r):ℂ)*(γ (uv.2*s):ℂ)*G (r*s) := by
  let U := dyadicPiece (roughColumn Z uv.1 R) j
  let V := dyadicPiece (roughColumn Z uv.2 S) k
  have hu : U ⊆ Icc (2^j) (2*2^j) := by
    intro r hr
    obtain ⟨_,h⟩ := dyadicPiece_mem hr (fun _ hh => (roughColumn_mem hR hh).2.1)
    exact Ico_subset_Icc_self h
  have hv : V ⊆ Icc (2^k) (2*2^k) := by
    intro s hs
    obtain ⟨_,h⟩ := dyadicPiece_mem hs (fun _ hh => (roughColumn_mem hS hh).2.1)
    exact Ico_subset_Icc_self h
  rw [rowCoeff,splitWeight_fold]
  · rw [← sum_subset hu]
    · refine sum_congr rfl fun r hr => ?_
      rw [← sum_subset hv]
      · refine sum_congr rfl fun s hs => ?_
        simp [restrictedColumn,hr,hs]
      · intro s _ hs
        simp [restrictedColumn,show s ∉ dyadicPiece (roughColumn Z uv.2 S) k from hs]
    · intro r _ hr
      apply sum_eq_zero
      intro s _
      simp [restrictedColumn,show r ∉ dyadicPiece (roughColumn Z uv.1 R) j from hr]
  · intro r _ s _ ho
    by_contra! hh
    exact ho ((restricted_odd hR hZ (mul_ne_zero_iff.mp hh).1).mul
      (restricted_odd hS hZ (mul_ne_zero_iff.mp hh).2))

theorem blockValue_le_grouped {Z i j k : ℕ} {uv : ℕ×ℕ} {Q R S : Finset ℕ} {α β γ G : ℕ → ℝ}
    (hZ : 2 ≤ Z) (hR : ∀ n ∈ R, 0 < n) (hS : ∀ n ∈ S, 0 < n)
    (hα : ∀ n, |α n| ≤ 1) :
    |blockValue Z Q R S α β γ G (uv,i,j,k)| ≤
      ∑ q ∈ rowMods Q i uv, ‖∑ t ∈ bulkT (2^j) (2^k),
        rowCoeff Z uv j k R S β γ t * (G (q*t):ℂ)‖ := by
  let rows := rowMods Q i uv
  let A (q : ℕ) : ℂ := ∑ t ∈ bulkT (2^j) (2^k), rowCoeff Z uv j k R S β γ t * (G (q*t):ℂ)
  have he : (blockValue Z Q R S α β γ G (uv,i,j,k):ℂ) =
      ∑ q ∈ rows, (α (q/(uv.1*uv.2)):ℂ) * A q := by
    simp only [blockValue, Complex.ofReal_sum, Complex.ofReal_mul]
    refine sum_congr rfl fun q _ => ?_
    dsimp only [A]
    rw [rowCoeff_fold hZ hR hS (fun t => (G (q*t):ℂ)),mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun s _ => ?_
    simp only [← mul_assoc]
  calc
    _ = ‖(blockValue Z Q R S α β γ G (uv,i,j,k):ℂ)‖ := (Complex.norm_real _).symm
    _ ≤ ∑ q ∈ rows, ‖(α (q/(uv.1*uv.2)):ℂ) * A q‖ := by rw [he]; exact norm_sum_le _ _
    _ ≤ _ := by
      refine sum_le_sum fun q _ => ?_
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (by simpa using hα _)

end
end Pascal.Rough

end SourceRoughGrouped

section SourceRoughGroupSum

open Finset Filter Real Goldbach.Dyadic2k.HighModulus TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

def groupIndices (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ) : Finset (ℕ×ℕ×ℕ) :=
  (columnBlock H Z δ Q R S).image Prod.snd

def groupPairs (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ) (p : ℕ×ℕ×ℕ) : Finset (ℕ×ℕ) :=
  (smoothPairs H δ).filter (fun uv => (uv,p) ∈ columnBlock H Z δ Q R S)

theorem groupPairs_card {H Z : ℕ} {δ : ℝ} {Q R S : Finset ℕ} {p : ℕ×ℕ×ℕ} (hH : 1 ≤ H) :
    ((groupPairs H Z δ Q R S p).card:ℝ) ≤ (H:ℝ)^δ :=
  (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (small_pairs_card hH δ)

theorem groupPairs_multiplicity {H Z : ℕ} {δ : ℝ} {Q R S : Finset ℕ} (p : ℕ×ℕ×ℕ)
    {q : ℕ} (hq : q ≠ 0) :
    ((groupPairs H Z δ Q R S p).filter (fun uv => q ∈ rowMods Q p.1 uv)).card ≤
      q.divisors.card^2 := by
  refine (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
    (rowMods_multiplicity (Q := Q) p.1 hq)

theorem groupIndices_card {H Z : ℕ} {δ : ℝ} {Q R S : Finset ℕ}
    {D : ℕ}
    (hQ : ∀ uv ∈ smoothPairs H δ, ∀ q ∈ outerColumn uv.1 uv.2 Q, q ≤ D)
    (hR : ∀ uv ∈ smoothPairs H δ, ∀ r ∈ roughColumn Z uv.1 R, r ≤ D)
    (hS : ∀ uv ∈ smoothPairs H δ, ∀ s ∈ roughColumn Z uv.2 S, s ≤ D) :
    (groupIndices H Z δ Q R S).card ≤ (Nat.log 2 D+1)^3 := by
  let I := range (Nat.log 2 D+1)
  have hsub : groupIndices H Z δ Q R S ⊆ I ×ˢ (I ×ˢ I) := by
    intro p hp
    obtain ⟨⟨uv,i,j,k⟩,hp',he⟩ := mem_image.mp hp
    change (i,j,k) = p at he
    subst p
    obtain ⟨huv,hi,hj,hk⟩ := columnBlock_mem hp'
    obtain ⟨q,hq,hi⟩ := mem_image.mp hi
    obtain ⟨r,hr,hj⟩ := mem_image.mp hj
    obtain ⟨s,hs,hk⟩ := mem_image.mp hk
    subst i
    subst j
    subst k
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (hQ uv huv q hq))),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (hR uv huv r hr))),
        mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right (b := 2) (hS uv huv s hs)))⟩⟩
  refine (card_le_card hsub).trans_eq ?_
  simp only [card_product,I,card_range]
  ring

theorem columnBlock_group_sum (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ)
    (f : ((ℕ×ℕ)×(ℕ×ℕ×ℕ)) → ℝ) :
    (∑ p ∈ columnBlock H Z δ Q R S, f p) =
      ∑ p ∈ groupIndices H Z δ Q R S, ∑ uv ∈ groupPairs H Z δ Q R S p, f (uv,p) := by
  rw [← sum_fiberwise_of_maps_to (t := groupIndices H Z δ Q R S) (g := Prod.snd)
    (fun _ hp => mem_image_of_mem Prod.snd hp) f]
  refine sum_congr rfl fun p _ => ?_
  have h : (columnBlock H Z δ Q R S).filter (fun x => x.2 = p) =
      (groupPairs H Z δ Q R S p).image (fun uv => (uv,p)) := by
    ext ⟨uv,s⟩
    constructor
    · intro hz
      obtain ⟨hz,hp⟩ := mem_filter.mp hz
      change s = p at hp
      subst s
      exact mem_image.mpr ⟨uv,mem_filter.mpr ⟨(columnBlock_mem hz).1,hz⟩,rfl⟩
    · intro hz
      obtain ⟨uv',hz',he⟩ := mem_image.mp hz
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
      exact mem_filter.mpr ⟨(mem_filter.mp hz').2,rfl⟩
  rw [h,sum_image (fun x _ y _ he => (Prod.mk.inj he).1)]

theorem grouped_blocks_bound {H Z : ℕ} {δ : ℝ} {Q R S : Finset ℕ} {D : ℕ}
    (hZ : 2 ≤ Z) (hr : ∀ n ∈ R, 0 < n) (hs : ∀ n ∈ S, 0 < n)
    (hQ : ∀ uv ∈ smoothPairs H δ, ∀ q ∈ outerColumn uv.1 uv.2 Q, q ≤ D)
    (hR : ∀ uv ∈ smoothPairs H δ, ∀ r ∈ roughColumn Z uv.1 R, r ≤ D)
    (hS : ∀ uv ∈ smoothPairs H δ, ∀ s ∈ roughColumn Z uv.2 S, s ≤ D)
    {α β γ G : ℕ → ℝ} (hα : ∀ n, |α n| ≤ 1) {err : ℝ} (he : 0 ≤ err)
    (h : ∀ p ∈ groupIndices H Z δ Q R S,
      ∑ uv ∈ groupPairs H Z δ Q R S p, ∑ q ∈ rowMods Q p.1 uv,
        ‖∑ t ∈ bulkT (2^p.2.1) (2^p.2.2),
          rowCoeff Z uv p.2.1 p.2.2 R S β γ t * (G (q*t):ℂ)‖ ≤ err) :
    |∑ p ∈ columnBlock H Z δ Q R S, blockValue Z Q R S α β γ G p| ≤
      ((Nat.log 2 D+1:ℕ):ℝ)^3 * err := by
  rw [columnBlock_group_sum]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ groupIndices H Z δ Q R S, err := by
      refine sum_le_sum fun p hp => (abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans (sum_le_sum fun uv _ => ?_) (h p hp)
      exact blockValue_le_grouped hZ hr hs hα
    _ = ((groupIndices H Z δ Q R S).card:ℝ)*err := by simp [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      rw [← Nat.cast_pow]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (groupIndices_card hQ hR hS)) he

theorem eventually_choose_smooth_cut (K : ℕ) :
    ∀ᶠ H : ℕ in atTop, ∃ Z : ℕ, 2 ≤ Z ∧ (log H)^K ≤ (Z:ℝ) ∧ (Z:ℝ) ≤ (log H)^(K+1) := by
  filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2] with H hh
  change 2 ≤ log (H:ℝ) at hh
  let Z := max 2 ⌈(log H)^K⌉₊
  refine ⟨Z,le_max_left _ _, (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right ..)),?_⟩
  have hp : 1 ≤ (log (H:ℝ))^K := one_le_pow₀ (by linarith)
  have hp' : (2:ℝ) ≤ (log (H:ℝ))^(K+1) := by
    rw [pow_succ]
    exact hh.trans (le_mul_of_one_le_left (by linarith) hp)
  have hc : (⌈(log (H:ℝ))^K⌉₊:ℝ) ≤ (log (H:ℝ))^(K+1) := by
    refine (Nat.ceil_lt_add_one (show 0 ≤ (log (H:ℝ))^K by positivity)).le.trans ?_
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hh (zero_le_one.trans hp)]
  simp only [Z,Nat.cast_max,Nat.cast_ofNat]
  exact max_le hp' hc

end
end Pascal.Rough

end SourceRoughGroupSum

section SourceRoughGroupBudget

open Finset Filter Real

namespace Pascal.Rough

theorem dyad_log_le {H : ℕ} (hH : 1 ≤ H) :
    ((Nat.log 2 (H*H)+1:ℕ):ℝ) ≤ (2/log 2+1)*log H+1 := by
  have hH0 : (0:ℝ) < H := Nat.cast_pos.mpr hH
  let j := Nat.log 2 (H*H)
  have hnat : 2^j ≤ H*H := Nat.pow_log_le_self 2 (Nat.mul_pos hH hH).ne'
  have h := Real.log_le_log (show (0:ℝ) < (2:ℝ)^j by positivity)
    (by exact_mod_cast hnat : (2:ℝ)^j ≤ (H:ℝ)*(H:ℝ))
  rw [Real.log_pow, Real.log_mul hH0.ne' hH0.ne'] at h
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hJ : (j:ℝ) ≤ 2*log H/log 2 := (le_div_iff₀ h2).mpr (by linarith)
  change ((j+1:ℕ):ℝ) ≤ _
  push_cast
  have hh := Real.log_natCast_nonneg H
  rw [add_mul,div_mul_eq_mul_div,one_mul]
  linarith

theorem eventually_group_cost :
    ∀ᶠ H : ℕ in atTop, 2*((Nat.log 2 (H*H)+1:ℕ):ℝ)^3 ≤ (log H)^5 := by
  let C : ℝ := 2/log 2+2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hl.eventually_ge_atTop (max 1 (2*C^3)),eventually_ge_atTop 1] with H hL hH
  change max 1 (2*C^3) ≤ log (H:ℝ) at hL
  have hL1 := (le_max_left (1:ℝ) (2*C^3)).trans hL
  have hLC := (le_max_right (1:ℝ) (2*C^3)).trans hL
  have hN : ((Nat.log 2 (H*H)+1:ℕ):ℝ) ≤ C*log H := by
    refine (dyad_log_le hH).trans ?_
    dsimp [C]
    linarith
  calc
    _ ≤ 2*(C*log H)^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hN _) (by norm_num)
    _ = (2*C^3)*log H^3 := by ring
    _ ≤ log H^1*log H^3 := mul_le_mul_of_nonneg_right (by simpa using hLC) (by positivity)
    _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by norm_num)

end Pascal.Rough

end SourceRoughGroupBudget

section SourceRoughGroupGeometry

open Finset Real
open scoped Classical

namespace Pascal.Rough

theorem sourceModuli_cast_le {a n : ℕ} {Y : ℝ} (hn : n ∈ Pascal.Prime.sourceModuli a Y) :
    (n:ℝ) ≤ Y := by
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp hn).1
  exact (Nat.cast_le.mpr h₂).trans (Nat.floor_le ((by norm_num : (0:ℝ) ≤ 1).trans
    (Nat.floor_pos.mp (h₁.trans h₂))))

theorem group_scales {a H Z : ℕ} (hH : 1 ≤ H) {δ : ℝ} {Q R S X : ℝ}
    (he : R*S*X = Q) {p : ℕ×ℕ×ℕ}
    (hp : p ∈ groupIndices H Z δ (Pascal.Prime.sourceModuli a R)
      (Pascal.Prime.sourceModuli a S) (Pascal.Prime.sourceModuli a X)) :
    ((2^p.1:ℕ):ℝ) ≤ R*(H:ℝ)^δ ∧
    ((2^p.2.1:ℕ):ℝ) ≤ S ∧ ((2^p.2.2:ℕ):ℝ) ≤ X ∧
    ((2^p.1*2^p.2.1*2^p.2.2:ℕ):ℝ) ≤ Q := by
  let A := Pascal.Prime.sourceModuli a R
  let B := Pascal.Prime.sourceModuli a S
  let C := Pascal.Prime.sourceModuli a X
  obtain ⟨⟨uv,i,j,k⟩,hp',h⟩ := mem_image.mp hp
  change (i,j,k) = p at h
  subst p
  obtain ⟨huv,hi,hj,hk⟩ := columnBlock_mem hp'
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  have hu₁ : 1 ≤ uv.1 := (mem_Icc.mp hu).1
  have hv₁ : 1 ≤ uv.2 := (mem_Icc.mp hv).1
  obtain ⟨q,hq,hi⟩ := mem_image.mp hi
  obtain ⟨r,hr,hj⟩ := mem_image.mp hj
  obtain ⟨s,hs,hk⟩ := mem_image.mp hk
  have hnr (n : ℕ) (hn : n ∈ B) : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  have hns (n : ℕ) (hn : n ∈ C) : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  have hq0 : 0 < q := by
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hq
    exact Nat.mul_pos (Nat.mul_pos (mem_Icc.mp (mem_filter.mp hv).1).1 hu₁) hv₁
  have hr0 := (roughColumn_mem hnr hr).2.1
  have hs0 := (roughColumn_mem hns hs).2.1
  have hqL : 2^i ≤ q := hi ▸ Nat.pow_log_le_self 2 hq0.ne'
  have hrL : 2^j ≤ r := hj ▸ Nat.pow_log_le_self 2 hr0.ne'
  have hsL : 2^k ≤ s := hk ▸ Nat.pow_log_le_self 2 hs0.ne'
  have hRx : 0 ≤ R := (Nat.cast_nonneg _).trans (sourceModuli_cast_le (outerColumn_mem hu₁ hv₁ hq).1)
  refine ⟨?_,?_,?_,?_⟩
  · refine (Nat.cast_le.mpr hqL).trans ((outerColumn_bound (fun _ hn => sourceModuli_cast_le hn) hq).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (small_parts_product_le hH huv) hRx
  · exact (Nat.cast_le.mpr (hrL.trans (Nat.le_mul_of_pos_left r hu₁))).trans
      (sourceModuli_cast_le (roughColumn_mem hnr hr).1)
  · exact (Nat.cast_le.mpr (hsL.trans (Nat.le_mul_of_pos_left s hv₁))).trans
      (sourceModuli_cast_le (roughColumn_mem hns hs).1)
  · exact (Nat.cast_le.mpr (Nat.mul_le_mul (Nat.mul_le_mul hqL hrL) hsL)).trans
      (sourceModuli_cast_le (column_modulus_mem he hu₁ hv₁ hq hr hs))

end Pascal.Rough

end SourceRoughGroupGeometry

section SourceRoughLow

open Finset Filter Real Goldbach.Dyadic2k.HighModulus TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

theorem rowCoeff_support {Z j k t : ℕ} {uv : ℕ×ℕ} {R S : Finset ℕ} {β γ : ℕ → ℝ}
    (hn : rowCoeff Z uv j k R S β γ t ≠ 0) :
    ∃ r ∈ dyadicPiece (roughColumn Z uv.1 R) j, ∃ s ∈ dyadicPiece (roughColumn Z uv.2 S) k, t = r*s := by
  by_contra! he
  apply hn
  unfold rowCoeff splitWeight
  refine sum_eq_zero fun s _ => sum_eq_zero fun r _ => ?_
  split_ifs with h
  · by_contra hbad
    have hr := (mul_ne_zero_iff.mp hbad).1
    have hs := (mul_ne_zero_iff.mp hbad).2
    have hmr : r ∈ dyadicPiece (roughColumn Z uv.1 R) j := by
      by_contra hh
      exact hr (by simp [restrictedColumn,hh])
    have hms : s ∈ dyadicPiece (roughColumn Z uv.2 S) k := by
      by_contra hh
      exact hs (by simp [restrictedColumn,hh])
    exact he r hmr s hms h
  · rfl

def groupError (H Z : ℕ) (δ : ℝ) (Q R S : Finset ℕ) (β γ G : ℕ → ℝ) (p : ℕ×ℕ×ℕ) : ℝ :=
  ∑ uv ∈ groupPairs H Z δ Q R S p, ∑ q ∈ rowMods Q p.1 uv,
    ‖∑ t ∈ bulkT (2^p.2.1) (2^p.2.2), rowCoeff Z uv p.2.1 p.2.2 R S β γ t * (G (q*t):ℂ)‖

theorem groupError_le_divisor_sum (a H Z : ℕ) (δ : ℝ) (Q R S X : ℝ)
    (he : R*S*X = Q) (hZ : 1 ≤ Z) (β γ G : ℕ → ℝ)
    (hβ : ∀ n, |β n| ≤ 1) (hγ : ∀ n, |γ n| ≤ 1) (p : ℕ×ℕ×ℕ) :
    groupError H Z δ (Pascal.Prime.sourceModuli a R)
      (Pascal.Prime.sourceModuli a S) (Pascal.Prime.sourceModuli a X) β γ G p ≤
      ∑ d ∈ (Icc 1 (8*(2^p.1)*(2^p.2.1)*(2^p.2.2))).filter (fun d => d.Coprime a),
        tau d^4*|G d| := by
  let A := Pascal.Prime.sourceModuli a R
  let B := Pascal.Prime.sourceModuli a S
  let C := Pascal.Prime.sourceModuli a X
  let U := groupPairs H Z δ A B C p
  let qscale := 2^p.1
  let rscale := 2^p.2.1
  let sscale := 2^p.2.2
  let coeff := fun uv => rowCoeff Z uv p.2.1 p.2.2 B C β γ
  let D := (Icc 1 (8*qscale*rscale*sscale)).filter (fun d => d.Coprime a)
  let T := U.sigma (fun uv =>
    ((rowMods A p.1 uv) ×ˢ bulkT rscale sscale).filter (fun x => coeff uv x.2 ≠ 0))
  let prod (x : Σ _ : ℕ×ℕ, ℕ×ℕ) : ℕ := x.2.1*x.2.2
  have hT (x : Σ _ : ℕ×ℕ, ℕ×ℕ) (hx : x ∈ T) :
      x.1 ∈ U ∧ x.2.1 ∈ rowMods A p.1 x.1 ∧ x.2.2 ∈ bulkT rscale sscale ∧ coeff x.1 x.2.2 ≠ 0 := by
    obtain ⟨hu,hx⟩ := mem_sigma.mp hx
    obtain ⟨⟨hq,ht⟩,hc⟩ := (mem_filter.mp hx).imp_left mem_product.mp
    exact ⟨hu,hq,ht,hc⟩
  have huv (uv : ℕ×ℕ) (hu : uv ∈ U) : 0 < uv.1 ∧ 0 < uv.2 := by
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hu).1
    exact ⟨(mem_Icc.mp hu).1,(mem_Icc.mp hv).1⟩
  have hq₀ (n : ℕ) (hn : n ∈ A) : 0 < n := (mem_Icc.mp (mem_filter.mp hn).1).1
  have hmaps (x : Σ _ : ℕ×ℕ, ℕ×ℕ) (hx : x ∈ T) : prod x ∈ D := by
    obtain ⟨hu,hq,ht,hc⟩ := hT x hx
    obtain ⟨hu₁,hu₂⟩ := huv _ hu
    have hq' := mem_Icc.mp (rowMods_in_window hu₁ hu₂ hq₀ hq)
    have ht' := mem_Icc.mp (mem_filter.mp ht).1
    obtain ⟨r,hr,s,hs,eq⟩ := rowCoeff_support hc
    have hcoprime : (prod x).Coprime a := by
      have hm := column_modulus_mem he hu₁ hu₂ (mem_filter.mp hq).1
        (mem_filter.mp hr).1 (mem_filter.mp hs).1
      have hh := (mem_filter.mp hm).2
      simpa only [prod,eq,mul_assoc] using hh
    have hPos := Nat.mul_pos ((Nat.two_pow_pos _).trans_le hq'.1)
      ((Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)).trans_le ht'.1)
    have hBound := Nat.mul_le_mul hq'.2 ht'.2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hPos,hBound.trans_eq (by ring)⟩,hcoprime⟩
  have hτ x (hx : x ∈ T) : ‖coeff x.1 x.2.2‖ ≤ tau (prod x) := by
    obtain ⟨hu,hq,ht,_⟩ := hT x hx
    have hcoef := rowCoeff_weight (H := H) (K := 0) (R := B) (S := C)
      (uv := x.1) (j := p.2.1) (k := p.2.2) (by simpa using (Nat.cast_le.mpr hZ : (1:ℝ) ≤ Z))
      (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1)
      (fun _ h => (mem_Icc.mp (mem_filter.mp h).1).1) hβ hγ
    have hc : ‖coeff x.1 x.2.2‖ ≤ tau x.2.2 := by
      simpa only [tau,pow_one] using hcoef.size _ ht
    exact hc.trans (Nat.cast_le.mpr (ExceptionalModuli.divisors_card_le_of_dvd
      (dvd_mul_left _ _) (Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (hmaps x hx)).1).1)))
  have hCard (d : ℕ) (hd : d ∈ D) :
      (T.filter (fun p => prod p = d)).card ≤ d.divisors.card^3 := by
    have hd₀ : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1
    rw [show d.divisors.card^3 = d.divisors.card*(d.divisors.card*d.divisors.card) by ring,
      ← card_product, ← card_product]
    apply card_le_card_of_injOn (fun x : Σ _ : ℕ×ℕ, ℕ×ℕ => (x.2.1,x.1.1,x.1.2))
    · intro x hx
      obtain ⟨hxt,hxd⟩ := mem_filter.mp hx
      obtain ⟨hu,hq,_,_⟩ := hT x hxt
      obtain ⟨hu₁,hu₂⟩ := huv _ hu
      have hdiv := (outerColumn_mem hu₁ hu₂ (mem_filter.mp hq).1).2
      have hdiv' : x.2.1 ∣ d := ⟨x.2.2,hxd.symm⟩
      exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hdiv',hd₀⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨(dvd_mul_right _ _).trans (hdiv.trans hdiv'),hd₀⟩,
          Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans (hdiv.trans hdiv'),hd₀⟩⟩⟩
    · rintro ⟨⟨u,v⟩,q,t⟩ hx ⟨⟨u',v'⟩,q',t'⟩ hy hEq
      obtain ⟨hq,huv⟩ := Prod.mk.inj hEq
      obtain ⟨hu,hv⟩ := Prod.mk.inj huv
      change q = q' at hq
      change u = u' at hu
      change v = v' at hv
      subst q'
      subst u'
      subst v'
      have h := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
      change q*t = q*t' at h
      have hq0 : 0 < q := Nat.pos_of_ne_zero (fun hz => hd₀
        (by simpa [prod,hz] using (mem_filter.mp hx).2.symm))
      rw [Nat.eq_of_mul_eq_mul_left hq0 h]
  unfold groupError
  calc
    _ ≤ ∑ x ∈ T, ‖coeff x.1 x.2.2‖*|G (prod x)| := by
      simp only [T,sum_sigma,sum_filter,sum_product,prod]
      refine sum_le_sum fun uv _ => sum_le_sum fun q _ => (norm_sum_le _ _).trans ?_
      apply sum_le_sum
      intro t _
      rw [norm_mul,Complex.norm_real]
      change ‖coeff uv t‖ * |G (q*t)| ≤
        if coeff uv t ≠ 0 then ‖coeff uv t‖*|G (q*t)| else 0
      by_cases h : coeff uv t = 0 <;> simp [h]
    _ ≤ ∑ x ∈ T, tau (prod x)*|G (prod x)| :=
      sum_le_sum fun x hx => mul_le_mul_of_nonneg_right (hτ x hx) (abs_nonneg _)
    _ = ∑ d ∈ D, (((T.filter (fun p => prod p = d)).card:ℕ):ℝ)*(tau d*|G d|) := by
      rw [← sum_fiberwise_of_maps_to hmaps (fun x => tau (prod x)*|G (prod x)|)]
      refine sum_congr rfl fun d _ => ?_
      rw [← nsmul_eq_mul,← sum_const]
      refine sum_congr rfl fun x hx => ?_
      rw [(mem_filter.mp hx).2]
    _ ≤ _ := by
      refine sum_le_sum fun d hd => ?_
      refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hCard d hd))
        (mul_nonneg (tau_nonneg _) (abs_nonneg _))).trans_eq ?_
      push_cast
      unfold tau
      ring

theorem groupError_le_cutoff (a H Z : ℕ) (δ : ℝ) (Q R S X Y : ℝ)
    (he : R*S*X = Q) (hZ : 1 ≤ Z) (β γ G : ℕ → ℝ)
    (hβ : ∀ n, |β n| ≤ 1) (hγ : ∀ n, |γ n| ≤ 1) (p : ℕ×ℕ×ℕ)
    (hcut : ((8*(2^p.1)*(2^p.2.1)*(2^p.2.2):ℕ):ℝ) ≤ Y) :
    groupError H Z δ (Pascal.Prime.sourceModuli a R)
      (Pascal.Prime.sourceModuli a S) (Pascal.Prime.sourceModuli a X) β γ G p ≤
      ∑ d ∈ Pascal.Prime.sourceModuli a Y, tau d^4*|G d| := by
  refine (groupError_le_divisor_sum a H Z δ Q R S X he hZ β γ G hβ hγ p).trans ?_
  apply sum_le_sum_of_subset_of_nonneg _ (fun d _ _ => mul_nonneg
    (pow_nonneg (tau_nonneg d) _) (abs_nonneg _))
  intro d hd
  obtain ⟨⟨hd₁,hd₂⟩,hda⟩ := (mem_filter.mp hd).imp_left mem_Icc.mp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₁,hd₂.trans (Nat.le_floor hcut)⟩,hda⟩

end
end Pascal.Rough

end SourceRoughLow
