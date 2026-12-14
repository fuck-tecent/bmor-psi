import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough055
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough047
import Conjectures.Goldbach.Pascadi2025TriplyWellFactorable5over8.Rough004

-- Fixed-residue adaptation of RoughGroupReduction, RoughGroupSupport, RoughGroupWindows.
section SourceRoughGroupReduction

open Finset Filter Real Goldbach.Dyadic2k.HighModulus
open scoped Classical

namespace Pascal.Rough

noncomputable section

theorem eventually_rectangles_from_groups (a A K : ℕ) {δ : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    ∀ᶠ H : ℕ in atTop, ∀ Z : ℕ, 2 ≤ Z → (Z:ℝ) ≤ (log H)^(K+1) →
      ∀ M N : ℕ, M*N ≤ H → ∀ B F : ℕ → ℝ,
        (∀ m ∈ Ioc M (2*M), |B m| ≤ (log H*tau m)^6) →
        (∀ n ∈ Ioc N (2*N), |F n| ≤ (log H*tau n)^6) →
      ∀ Q R S T : ℝ, Q ≤ (H:ℝ)^(5/8:ℝ) → 1 ≤ R → 1 ≤ S → 1 ≤ T → R*S*T = Q →
      ∀ lam : ℕ → ℝ, Pascal.Prime.TriplyFactorable Q lam →
      (∀ β γ : ℕ → ℝ, (∀ n, |β n| ≤ 1) → (∀ n, |γ n| ≤ 1) →
        ∀ p ∈ groupIndices H Z δ (Pascal.Prime.sourceModuli a R)
          (Pascal.Prime.sourceModuli a S) (Pascal.Prime.sourceModuli a T),
          groupError H Z δ (Pascal.Prime.sourceModuli a R)
            (Pascal.Prime.sourceModuli a S) (Pascal.Prime.sourceModuli a T) β γ
            (fun d => Pascal.Prime.rectangle a d M N B F) p ≤ (H:ℝ)/(log H)^(A+5)) →
      |∑ q ∈ Pascal.Prime.sourceModuli a Q, lam q * Pascal.Prime.rectangle a q M N B F| ≤
        (H:ℝ)/(log H)^A := by
  have hl := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_removed_rectangles a (A+1) (K+1) hδ, eventually_group_cost,
    eventually_ge_atTop 1,
    hl.eventually_ge_atTop 2] with H hBad hGroup hH hL
  change 2 ≤ log (H:ℝ) at hL
  intro Z hZ₂ hZ M N hMN B F hB hF Q R S T hQ hR hS hT he lam hlam hblock
  let Q₀ := Pascal.Prime.sourceModuli a R
  let R₀ := Pascal.Prime.sourceModuli a S
  let S₀ := Pascal.Prime.sourceModuli a T
  let V := Q₀ ×ˢ (R₀ ×ˢ S₀)
  let G := fun d => Pascal.Prime.rectangle a d M N B F
  have hp : (1:ℝ) ≤ H := Nat.cast_le.mpr hH
  have hlog : 0 < log (H:ℝ) := by linarith
  have hQ' : Q ≤ H := hQ.trans ((Real.rpow_le_rpow_of_exponent_le hp
    (by norm_num : (5:ℝ)/8 ≤ 1)).trans_eq (Real.rpow_one _))
  have hR' : R ≤ Q := by
    rw [← he]
    exact (le_mul_of_one_le_right (zero_le_one.trans hR) hS).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hR) (zero_le_one.trans hS)) hT)
  have hS' : S ≤ Q := by
    rw [← he]
    exact (le_mul_of_one_le_left (zero_le_one.trans hS) hR).trans
      (le_mul_of_one_le_right (mul_nonneg (zero_le_one.trans hR) (zero_le_one.trans hS)) hT)
  have hT' : T ≤ Q := by
    rw [← he]
    exact le_mul_of_one_le_left (zero_le_one.trans hT)
      (one_le_mul_of_one_le_of_one_le hR hS)
  have cap {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : n ∈ Pascal.Prime.sourceModuli a x) :
      (n:ℝ) ≤ x :=
    (Nat.cast_le.mpr (mem_Icc.mp (mem_filter.mp hn).1).2).trans (Nat.floor_le (zero_le_one.trans hx))
  have capH {x : ℝ} (hx : x ≤ Q) (hx₁ : 1 ≤ x) {n : ℕ} (hn : n ∈ Pascal.Prime.sourceModuli a x) :
      n ≤ H := by exact_mod_cast (cap hx₁ hn).trans (hx.trans hQ')
  have hvp (p : ℕ×ℕ×ℕ) (hp' : p ∈ V) :
      1 ≤ tripleModulus p ∧ (tripleModulus p:ℝ) ≤ (H:ℝ)^(5/8:ℝ) := by
    have h := column_product_mem he hp'
    exact ⟨(mem_Icc.mp (mem_filter.mp h).1).1,(cap (hR.trans hR') h).trans hQ⟩
  have hR₀ (r : ℕ) (hr : r ∈ R₀) : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
  have hS₀ (s : ℕ) (hs : s ∈ S₀) : 0 < s := (mem_Icc.mp (mem_filter.mp hs).1).1
  obtain ⟨α,β,γ,hα,hβ,hγ,heLam⟩ := hlam.2 R S T hR hS hT he
  let f (p : ℕ×ℕ×ℕ) := α p.1*β p.2.1*γ p.2.2
  have hf (p : ℕ×ℕ×ℕ) (_hp : p ∈ V) : |f p| ≤ 1 := by
    unfold f
    simp only [abs_mul]
    exact (mul_le_mul (mul_le_mul (hα _).1 (hβ _).1 (abs_nonneg _) zero_le_one)
      (hγ _).1 (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have heWhole := triply_factorable_regroup a he (fun n hn => (hα n).2 (Or.inr hn))
    (fun n hn => (hβ n).2 (Or.inr hn)) (fun n hn => (hγ n).2 (Or.inr hn)) heLam G
  change |∑ q ∈ Pascal.Prime.sourceModuli a Q, lam q*G q| ≤ _
  rw [heWhole,← sum_sdiff (filter_subset _ _ : retained H Z δ V ⊆ V)]
  have hbad := hBad Z hZ V hvp f hf M N hMN B F hB hF
  have hGood : |∑ p ∈ retained H Z δ V, f p*G (tripleModulus p)| ≤ (H:ℝ)/(2*log H^A) := by
    rw [retained_block_sum H Z δ Q₀ R₀ S₀ hR₀ hS₀ α β γ G]
    have hqU (uv : ℕ×ℕ) (huv : uv ∈ smoothPairs H δ)
        (q : ℕ) (hq : q ∈ outerColumn uv.1 uv.2 Q₀) : q ≤ H*H := by
      have hqa := outerColumn_bound (fun q hq => Nat.cast_le.mpr (capH hR' hR hq)) hq
      have hUV := (small_parts_product_le hH huv).trans ((Real.rpow_le_rpow_of_exponent_le hp hδ₁).trans_eq
        (Real.rpow_one _))
      have hqb : (q:ℝ) ≤ (H:ℝ)*H := hqa.trans (by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hUV (Nat.cast_nonneg _))
      exact_mod_cast hqb
    have hSec {x : ℝ} (hx : x ≤ Q) (hx₁ : 1 ≤ x) {u r : ℕ} (hu : 0 < u)
        (hr : r ∈ roughColumn Z u (Pascal.Prime.sourceModuli a x)) : r ≤ H*H := by
      have hn := (roughColumn_mem (fun _ hn => (mem_Icc.mp (mem_filter.mp hn).1).1) hr).1
      exact ((Nat.le_mul_of_pos_left r hu).trans (capH hx hx₁ hn)).trans (Nat.le_mul_of_pos_left H hH)
    have hb := grouped_blocks_bound (H := H) (δ := δ) (D := H*H) hZ₂ hR₀ hS₀ hqU
      (fun uv huv r hr => hSec hS' hS (mem_Icc.mp (mem_product.mp huv).1).1 hr)
      (fun uv huv s hs => hSec hT' hT (mem_Icc.mp (mem_product.mp huv).2).1 hs)
      (α := α) (β := β) (γ := γ) (G := G) (fun n => (hα n).1)
      (show 0 ≤ (H:ℝ)/(log H)^(A+5) by positivity)
      (hblock β γ (fun n => (hβ n).1) (fun n => (hγ n).1))
    refine hb.trans ?_
    let L := ((Nat.log 2 (H*H)+1:ℕ):ℝ)
    change L^3 * ((H:ℝ)/(log H)^(A+5)) ≤ _
    have hhalf : L^3/(log H)^5 ≤ (1:ℝ)/2 := by
      apply (div_le_iff₀ (pow_pos hlog _)).2
      change 2*L^3 ≤ (log H)^5 at hGroup
      linarith
    calc
      _ = ((H:ℝ)/(log H)^A)*(L^3/(log H)^5) := by rw [pow_add]; ring
      _ ≤ ((H:ℝ)/(log H)^A)*(1/2) := mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ = _ := by ring
  have hbad' : |∑ p ∈ V \ retained H Z δ V, f p*G (tripleModulus p)| ≤ (H:ℝ)/(2*log H^A) := by
    exact hbad.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (mul_pos (by norm_num) (pow_pos hlog _)) (by
        rw [pow_succ,mul_comm 2]
        exact mul_le_mul_of_nonneg_left hL (by positivity)))
  refine (abs_add_le _ _).trans ((add_le_add hbad' hGood).trans_eq ?_)
  ring

end
end Pascal.Rough

end SourceRoughGroupReduction

section SourceRoughGroupSupport

open Finset Real TwinSwitch.Disp TwinSwitch.ETwo
open scoped Classical

namespace Pascal.Rough

noncomputable section

theorem source_pos {a q : ℕ} {Y : ℝ} (hq : q ∈ Pascal.Prime.sourceModuli a Y) :
    0 < q :=
  (mem_Icc.mp (mem_filter.mp hq).1).1

theorem roughColumn_coprime {a Z u r : ℕ} {Y : ℝ}
    (hr : r ∈ roughColumn Z u (Pascal.Prime.sourceModuli a Y)) :
    (u*r).Coprime a :=
  (mem_filter.mp (roughColumn_mem (fun _ hn => source_pos hn) hr).1).2

theorem groupPairs_coprime {a H Z : ℕ} {δ : ℝ} {Q R S : ℝ} {p : ℕ×ℕ×ℕ} {uv : ℕ×ℕ}
    (h : uv ∈ groupPairs H Z δ (Pascal.Prime.sourceModuli a Q)
      (Pascal.Prime.sourceModuli a R) (Pascal.Prime.sourceModuli a S) p) :
    uv.1.Coprime a ∧ uv.2.Coprime a := by
  obtain ⟨_,_,hj,hk⟩ := columnBlock_mem (mem_filter.mp h).2
  obtain ⟨r,hr,_⟩ := mem_image.mp hj
  obtain ⟨s,hs,_⟩ := mem_image.mp hk
  exact ⟨(roughColumn_coprime hr).coprime_dvd_left (dvd_mul_right _ _),
    (roughColumn_coprime hs).coprime_dvd_left (dvd_mul_right _ _)⟩

theorem rowMods_coprime {a i q : ℕ} {Y : ℝ} {uv : ℕ×ℕ}
    (hu : uv.1.Coprime a) (hv : uv.2.Coprime a)
    (hq : q ∈ rowMods (Pascal.Prime.sourceModuli a Y) i uv) : q.Coprime a := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp (mem_filter.mp hq).1
  exact ((mem_filter.mp hk).2.mul_left hu).mul_left hv

theorem rowCoeff_coprime {a Z j k t : ℕ} {Y W : ℝ} {uv : ℕ×ℕ} {β γ : ℕ → ℝ}
    (ht : rowCoeff Z uv j k (Pascal.Prime.sourceModuli a Y)
      (Pascal.Prime.sourceModuli a W) β γ t ≠ 0) : t.Coprime a := by
  obtain ⟨r,hr,s,hs,rfl⟩ := rowCoeff_support ht
  exact ((roughColumn_coprime (mem_filter.mp hr).1).coprime_dvd_left (dvd_mul_left _ _)).mul_left
    ((roughColumn_coprime (mem_filter.mp hs).1).coprime_dvd_left (dvd_mul_left _ _))

def rowFactor (Z u j : ℕ) (R : Finset ℕ) (β : ℕ → ℝ) (r : ℕ) : ℝ :=
  if r ∈ dyadicPiece (roughColumn Z u R) j then β (u*r) else 0

theorem rowFactor_column {a Z u j : ℕ} {Y : ℝ} {β : ℕ → ℝ} (hZ : 2 ≤ Z)
    (hβ : ∀ n, |β n| ≤ 1) :
    ColumnFactor a (2^j) (rowFactor Z u j (Pascal.Prime.sourceModuli a Y) β) := by
  let V := dyadicPiece (roughColumn Z u (Pascal.Prime.sourceModuli a Y)) j
  constructor
  · intro n
    change |if n ∈ V then β (u*n) else 0| ≤ 1
    split
    · exact hβ _
    · simp
  · intro n h
    have hn : n ∈ V := by
      by_contra hh
      apply h
      change (if n ∈ V then β (u*n) else 0) = 0
      rw [ite_eq_right hh]
    have hn' := (mem_filter.mp hn).1
    have hrough := (roughColumn_mem (fun _ hn => source_pos hn) hn').2
    obtain ⟨_,hnwin⟩ := dyadicPiece_mem hn (fun _ h => (roughColumn_mem (fun _ hn => source_pos hn) h).2.1)
    have hOdd : Odd n := by
      apply Nat.not_even_iff_odd.mp
      intro he
      exact (not_lt_of_ge hZ) (hrough.2 2 Nat.prime_two (even_iff_two_dvd.mp he))
    exact ⟨Ico_subset_Icc_self hnwin,hOdd,(roughColumn_coprime hn').coprime_dvd_left
      (dvd_mul_left _ _)⟩

theorem rowCoeff_eq_splitFactors {Z j k : ℕ} {uv : ℕ×ℕ} {R S : Finset ℕ} {β γ : ℕ → ℝ} :
    rowCoeff Z uv j k R S β γ =
      splitWeight (2^j) (2^k) (fun r s => (rowFactor Z uv.1 j R β r:ℂ)*
        (rowFactor Z uv.2 k S γ s:ℂ)) := by
  have h (u b : ℕ) (V : Finset ℕ) (w : ℕ → ℝ) (n : ℕ) :
      (rowFactor Z u b V w n:ℂ) = restrictedColumn Z u b V w n := by
    by_cases h : n ∈ dyadicPiece (roughColumn Z u V) b <;> simp [rowFactor,restrictedColumn,h]
  simp only [rowCoeff,h]

end

end Pascal.Rough

end SourceRoughGroupSupport

section SourceRoughGroupWindows

open Finset Filter Real TwinSwitch.Disp
open scoped Classical

namespace Pascal.Rough

theorem SW_mono {H N U V J L : ℕ} {F : ℕ → ℝ} (hH : 1 ≤ log (H:ℝ))
    (hUV : U ≤ V) (hJL : J ≤ L) (h : Pascal.Prime.SW H N V 2 L F) :
    Pascal.Prime.SW H N U 2 J F := by
  intro q inst χ hχ hq d a b hd hdH
  exact (h q χ hχ (hq.trans (pow_le_pow_right₀ hH hUV)) d a b hd hdH).trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos (zero_lt_one.trans_le hH) _)
      (pow_le_pow_right₀ hH hJL))

theorem eventually_group_windows (P : ℕ) {η δ σ : ℝ}
    (hη : 0 < η) (hδ : δ ≤ η/40) (hσ : σ ≤ η/12) :
    ∀ᶠ H : ℕ in atTop, ∀ (a Z M N : ℕ) (D U V W : ℝ),
      0 < N → (N:ℝ) ≤ (H:ℝ)^(3/8:ℝ) → (H:ℝ)/log H^P ≤ (M:ℝ)*N →
      D ≤ (H:ℝ)^(5/8-η) → U*V*W = D →
      U ≤ (H:ℝ)^(log N/log H-η/3) → V ≤ (H:ℝ)^(3/8-log N/log H) →
      W ≤ (H:ℝ)^(1/4-η/2) →
      ∀ p ∈ groupIndices H Z σ (Pascal.Prime.sourceModuli a U)
        (Pascal.Prime.sourceModuli a V) (Pascal.Prime.sourceModuli a W),
      ((2^p.1:ℕ):ℝ) ≤ (H:ℝ)^(log N/log H-η/4) ∧
      ((2^p.2.1:ℕ):ℝ) ≤ (H:ℝ)^(3/8-log N/log H) ∧
      ((2^p.2.2:ℕ):ℝ) ≤ (H:ℝ)^(1/4-η/2) ∧
      4*((2^p.2.1)*(2^p.2.2):ℕ) ≤ H ∧
      ((2^p.1:ℕ):ℝ)*(H:ℝ)^(η/4) ≤ N ∧
      ((2^p.1:ℕ):ℝ)*((2^p.2.1:ℕ):ℝ)*((2^p.2.2:ℕ):ℝ)*(H:ℝ)^(10*δ) ≤ M := by
  have hsmall := (tendsto_rpow_atTop (by norm_num : 0 < (1/4:ℝ))).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_gt_atTop (1:ℕ),hsmall.eventually_ge_atTop (4:ℝ),
    log_le_power (P:ℝ) (η/2) (by positivity)] with H hH hAbs hLog
  change 4 ≤ (H:ℝ)^(1/4:ℝ) at hAbs
  rw [Real.rpow_natCast] at hLog
  intro a Z M N D U V W hN hNhi hNM hD he hU hV hW p hp
  have hx : (1:ℝ) < H := Nat.one_lt_cast.mpr hH
  have hx0 := zero_lt_one.trans hx
  let n := log (N:ℝ)/log (H:ℝ)
  let Q : ℕ := 2^p.1
  let R : ℕ := 2^p.2.1
  let S : ℕ := 2^p.2.2
  obtain ⟨hQ,hR,hS,hProd⟩ := group_scales hH.le he hp
  change (Q:ℝ) ≤ U*(H:ℝ)^σ at hQ
  change (R:ℝ) ≤ V at hR
  change (S:ℝ) ≤ W at hS
  change ((Q*R*S:ℕ):ℝ) ≤ D at hProd
  push_cast at hProd
  have hn : (H:ℝ)^n = N := short_exponent hH hN
  have hn0 : 0 ≤ n := (Real.rpow_le_rpow_left_iff hx).mp
    (by simpa only [Real.rpow_zero,hn] using (Nat.one_le_cast.mpr hN : (1:ℝ) ≤ N))
  have hQ' : (Q:ℝ) ≤ (H:ℝ)^(n-η/4) := by
    refine hQ.trans ((mul_le_mul_of_nonneg_right hU (by positivity)).trans ?_)
    rw [← Real.rpow_add hx0]
    exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
  have hR' := hR.trans hV
  have hS' := hS.trans hW
  change (Q:ℝ) ≤ (H:ℝ)^(n-η/4) ∧ (R:ℝ) ≤ (H:ℝ)^(3/8-n) ∧ (S:ℝ) ≤ (H:ℝ)^(1/4-η/2) ∧
    4*(R*S) ≤ H ∧ (Q:ℝ)*(H:ℝ)^(η/4) ≤ N ∧
    (Q:ℝ)*R*S*(H:ℝ)^(10*δ) ≤ M
  refine ⟨hQ',hR',hS',?_,?_,?_⟩
  · have hrs : (R:ℝ)*S ≤ (H:ℝ)^(3/4:ℝ) := by
      refine (mul_le_mul hR' hS' (Nat.cast_nonneg _) (by positivity)).trans ?_
      rw [← Real.rpow_add hx0]
      exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
    have hrsh : 4*((R:ℝ)*S) ≤ H := by
      refine (mul_le_mul hAbs hrs (by positivity) (by positivity)).trans_eq ?_
      rw [← Real.rpow_add hx0,show (1/4:ℝ)+3/4 = 1 by norm_num,Real.rpow_one]
    exact_mod_cast hrsh
  · refine (mul_le_mul_of_nonneg_right hQ' (by positivity)).trans_eq ?_
    rw [← Real.rpow_add hx0,show n-η/4+η/4 = n by ring]
    exact hn
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hN)
    calc
      ((Q:ℝ)*R*S*(H:ℝ)^(10*δ))*N
          ≤ ((H:ℝ)^(5/8-η)*(H:ℝ)^(10*δ))*(H:ℝ)^(3/8:ℝ) := by
            gcongr
            exact hProd.trans hD
      _ ≤ (H:ℝ)^(1-η/2) := by
        rw [← Real.rpow_add hx0,← Real.rpow_add hx0]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (by linarith)
      _ ≤ (H:ℝ)/log H^P := by
        apply (le_div_iff₀ (pow_pos (Real.log_pos hx) _)).2
        refine (mul_le_mul_of_nonneg_left hLog (by positivity)).trans_eq ?_
        rw [← Real.rpow_add hx0,show 1-η/2+η/2 = 1 by ring,Real.rpow_one]
      _ ≤ (M:ℝ)*N := hNM

end Pascal.Rough

end SourceRoughGroupWindows
