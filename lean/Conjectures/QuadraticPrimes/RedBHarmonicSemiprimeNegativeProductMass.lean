import Mathlib
import Conjectures.Goldbach.Iwaniec1978QuadraticPolynomialAlmostPrimes

namespace Q229
open Iwaniec1978
/-- Along k = 229n + 4 the value is always 65 modulo 229. -/
def poly : QuadPoly where
  a := 4*229^2
  b := 8*229*4
  c := 65
  ha := by decide
  hdisc := by intro d; norm_num; nlinarith [sq_nonneg d]
  hloc := by
    intro p hp
    by_cases h : (p:ℤ) ∣ 65
    · refine ⟨1, ?_⟩
      norm_num
      intro h'
      have h1 : p ∣ 65 := Int.natCast_dvd_natCast.mp h
      have h2 : p ∣ 217157 := Int.natCast_dvd_natCast.mp h'
      have hg := Nat.dvd_gcd h1 h2
      exact hp.not_dvd_one (by simpa using hg)
    · exact ⟨0,by simpa using h⟩
def val (k : ℕ) := 4*k^2+1
def idx (k : ℕ) := 229*k+4
theorem eval_eq (k : ℕ) : poly.eval k = (val (idx k) : ℕ) := by
  unfold Iwaniec1978.QuadPoly.eval poly val idx
  push_cast
  ring
theorem poly_coprime (k : ℤ) : (poly.eval k).natAbs.Coprime poly.badMod := by
  have hmod : poly.badMod = 2^7*229^4 := by decide
  rw [hmod]
  have h2 : Nat.Prime 2 := by decide
  have h229 : Nat.Prime 229 := by norm_num
  have hh (p : ℕ) (hp : p.Prime) (h : ¬(p:ℤ) ∣ poly.eval k) : (poly.eval k).natAbs.Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd => h (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd))).symm
  have hg : poly.eval k = 209764*k^2+7328*k+65 := by rfl
  apply Nat.Coprime.mul_right
  · apply Nat.Coprime.pow_right _ (hh 2 h2 ?_)
    rw [hg]
    omega
  · apply Nat.Coprime.pow_right _ (hh 229 h229 ?_)
    rw [hg]
    omega
theorem idx_char (k : ℕ) : jacobiSym (val (idx k) : ℤ) 229 = -1 := by
  calc _ = jacobiSym 65 229 := by
          apply jacobiSym.mod_left'
          unfold val idx
          push_cast
          ring_nf
          omega
       _ = -1 := by norm_num
noncomputable section
open Classical

def good (k : ℕ) : Prop :=
  let p := (val k).minFac
  let q := val k / p
  p.Prime ∧ q.Prime ∧ p<q ∧ val k=p*q ∧ p≠229 ∧ jacobiSym (val k : ℤ) 229 = -1

private theorem sorted_factors {k p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≤ q) (he : val k = p*q) (hs : jacobiSym (val k : ℤ) 229 = -1) : good k := by
  have hn : val k ≠ 1 := by have h := Nat.mul_le_mul hp.two_le hq.two_le; omega
  have hm := Nat.minFac_prime hn
  have hd := Nat.minFac_dvd (val k)
  have hmp : (val k).minFac = p := by
    have hl := Nat.minFac_le_of_dvd hp.two_le (he ▸ dvd_mul_right p q)
    have hd' : (val k).minFac ∣ p*q := dvd_trans hd (he ▸ dvd_refl (p*q))
    rcases hm.dvd_mul.mp hd' with h|h
    · exact (Nat.prime_dvd_prime_iff_eq hm hp).mp h
    · have hh := (Nat.prime_dvd_prime_iff_eq hm hq).mp h
      omega
  have hchi : jacobiSym (p:ℤ) 229 * jacobiSym (q:ℤ) 229 = -1 := by
    simpa only [he,Nat.cast_mul,jacobiSym.mul_left] using hs
  have hneq : p ≠ q := by
    rintro rfl
    nlinarith [sq_nonneg (jacobiSym (p:ℤ) 229)]
  have h229 : p ≠ 229 := by
    rintro rfl
    norm_num at hchi
  dsimp only [good]
  rw [hmp,he,Nat.mul_div_cancel_left _ hp.pos]
  exact ⟨hp,hq,lt_of_le_of_ne hpq hneq,rfl,h229,he ▸ hs⟩

def pair (n : ℕ) : Prop := (val (idx n)).Prime ∨
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p*q=val (idx n)
lemma transport_prefix {c : ℝ} (hc : 0 < c) (N : ℕ)
    (h : ∀ Y ≥ N, c*(Y:ℝ)/Real.log Y ≤ (((Finset.Icc 1 Y).filter (fun k => pair k)).card : ℝ)) :
    ∃ B : ℕ, ∀ Y ≥ B, (c/512)*(Y:ℝ)/Real.log Y ≤
      (((Finset.Icc 1 Y).filter (fun k => (val k).Prime ∨ good k)).card : ℝ) := by
  classical
  refine ⟨256*(N+4),?_⟩
  intro Y hY
  let Z := Y/256
  have hZN : N ≤ Z := by dsimp [Z]; omega
  have hZ : 2 ≤ Z := by dsimp [Z]; omega
  have hZY : Z ≤ Y := Nat.div_le_self _ _
  have hYZ : Y ≤ 512*Z := by dsimp [Z]; omega
  have hcard : ((Finset.Icc 1 Z).filter pair).card ≤
      ((Finset.Icc 1 Y).filter (fun k => (val k).Prime ∨ good k)).card := by
    apply Finset.card_le_card_of_injOn idx
    · intro k hk
      obtain ⟨hr,hp⟩ := Finset.mem_filter.mp hk
      obtain ⟨hk1,hkZ⟩ := Finset.mem_Icc.mp hr
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨by dsimp [idx];omega, by dsimp [idx,Z] at *;omega⟩,?_⟩
      rcases hp with hh|⟨p,q,hp,hq,he⟩
      · exact Or.inl hh
      · right
        rcases le_total p q with hle|hle
        · exact sorted_factors hp hq hle he.symm (idx_char k)
        · exact sorted_factors hq hp hle (by rw [he.symm,Nat.mul_comm]) (idx_char k)
    · intro a ha b hb he; dsimp [idx] at he; omega
  have hlogZ : 0 < Real.log Z := Real.log_pos (by exact_mod_cast (show 1 < Z by omega))
  have hlogY := Real.log_le_log (show (0:ℝ)<Z by exact_mod_cast (show 0 < Z by omega))
    (show (Z:ℝ) ≤ Y by exact_mod_cast hZY)
  have hb := h Z hZN
  calc (c/512)*(Y:ℝ)/Real.log Y ≤ (c*(Z:ℝ))/Real.log Y := by
          apply div_le_div_of_nonneg_right _ (hlogZ.le.trans hlogY)
          have h' : (Y:ℝ) ≤ 512*Z := by exact_mod_cast hYZ
          nlinarith [mul_le_mul_of_nonneg_left h' hc.le]
       _ ≤ c*Z/Real.log Z := div_le_div_of_nonneg_left (by positivity) hlogZ hlogY
       _ ≤ _ := hb.trans (by exact_mod_cast hcard)

end
end Q229




open Finset
namespace Q229
private lemma dyadic_single (m k u : ℕ) (hk : 0<k) (hu : 0<u) :
    (∑ j ∈ range m, if k ≤ u*2^j then ((u*2^j : ℕ) : ℝ)⁻¹ else 0) ≤
      2 / (max k u : ℕ) := by
  induction m generalizing u with
  | zero => simp; positivity
  | succ m ih =>
    rw [sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ', ← Nat.mul_assoc]
    have hh := ih (2*u) (by omega)
    rw [Nat.mul_comm 2 u] at hh
    by_cases h : k ≤ u
    · rw [if_pos h, max_eq_right h]
      have hh' : k ≤ u*2 := by omega
      rw [max_eq_right hh'] at hh
      push_cast at hh
      have hp : (0:ℝ)<u := by exact_mod_cast hu
      have hfrac : 2 / ((u:ℝ)*2) + (u:ℝ)⁻¹ = 2/(u:ℝ) := by field_simp; ring
      push_cast
      linarith
    · rw [if_neg h, add_zero]
      exact hh.trans (div_le_div_of_nonneg_left (by norm_num)
        (by exact_mod_cast (hk.trans_le (le_max_left k u)))
        (by exact_mod_cast (show max k u ≤ max k (u*2) by omega)))

lemma dyadic_mass (W : Finset ℕ) (hW : ∀ k ∈ W, 0<k) (u m : ℕ) (hu : 0<u) :
    (∑ j ∈ range m, (((W.filter (· ≤ u*2^j)).card : ℝ) / (u*2^j : ℕ))) ≤
      2 * ∑ k ∈ W, (k:ℝ)⁻¹ := by
  classical
  calc _ = ∑ j ∈ range m, ∑ k ∈ W, if k ≤ u*2^j then ((u*2^j : ℕ):ℝ)⁻¹ else 0 := by
          apply sum_congr rfl; intro j hj
          rw [← sum_filter]; simp [div_eq_mul_inv]
       _ = ∑ k ∈ W, ∑ j ∈ range m, if k ≤ u*2^j then ((u*2^j : ℕ):ℝ)⁻¹ else 0 := sum_comm
       _ ≤ ∑ k ∈ W, 2*(k:ℝ)⁻¹ := by
          apply sum_le_sum; intro k hk
          exact (dyadic_single m k u (hW k hk) hu).trans (by
            rw [← div_eq_mul_inv]
            exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hW k hk)
              (by exact_mod_cast le_max_left k u))
       _ = _ := (mul_sum ..).symm

private lemma square_le_pow_two {m : ℕ} (hm : 4 ≤ m) : m^2 ≤ 2^m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ 2]
    nlinarith [Nat.mul_le_mul_left m hm]

/-- Sum cumulative counts over overlapping dyadic prefixes. Each index contributes at most twice its reciprocal. -/
theorem harmonic_from_prefix (P : ℕ → Prop) [DecidablePred P] {c : ℝ} (hc : 0 < c)
    (N : ℕ) (h : ∀ Y ≥ N, c*(Y:ℝ)/Real.log Y ≤ (((Icc 1 Y).filter P).card : ℝ)) :
    ∃ d : ℝ, 0 < d ∧ ∃ X₀ : ℕ, 3 ≤ X₀ ∧ ∀ X ≥ X₀,
      d ≤ ∑ k ∈ (Ioc X (X^2)).filter P, (k:ℝ)⁻¹ := by
  obtain ⟨R,hR⟩ := exists_nat_gt (32/c)
  let M := max 4 (max N R)
  have hM : 4 ≤ M := le_max_left _ _
  refine ⟨c/16,by positivity,4^M,?_,?_⟩
  · exact le_trans (by decide : 3 ≤ 4^4) (Nat.pow_le_pow_right (by decide) hM)
  intro X hX
  let m := Nat.log 4 X
  have hmM : M ≤ m := Nat.le_log_of_pow_le (by decide) hX
  have hm : 4 ≤ m := hM.trans hmM
  have hNp : N ≤ m := (le_max_left N R).trans ((le_max_right 4 _).trans hmM)
  have hRle : R ≤ m := (le_max_right N R).trans ((le_max_right 4 _).trans hmM)
  have hXpos : 0 < X := (pow_pos (by decide : 0 < 4) M).trans_le hX
  have hlo : 2^(2*m) ≤ X := by rw [pow_mul]; change 4^m ≤ X; exact Nat.pow_log_le_self 4 hXpos.ne'
  have hhi : X < 4 * 2^(2*m) := by
    have hh := Nat.lt_pow_succ_log_self (b:=4) (by decide) X
    change X < 4^(m+1) at hh
    rw [pow_mul]; change X < 4*4^m; simpa only [pow_succ, Nat.mul_comm 4] using hh
  let u := 2^(3*m)
  have hu : 0 < u := pow_pos (by decide) _
  let W := (Ioc X (X^2)).filter P
  have hWp (k : ℕ) (hk : k ∈ W) : 0 < k := hXpos.trans (mem_Ioc.mp (mem_filter.mp hk).1).1
  have hdy := dyadic_mass W hWp u m hu
  have hsingle (j : ℕ) (hj : j ∈ range m) :
      c/(8*(m:ℝ)) ≤ (((W.filter (· ≤ u*2^j)).card : ℝ) / (u*2^j : ℕ)) := by
    let Y := u*2^j
    have hYP : 0 < Y := Nat.mul_pos hu (by positivity)
    have hYu : u ≤ Y := Nat.le_mul_of_pos_right u (by positivity)
    have hYN : N ≤ Y := by
      have h1 : m < 2^m := Nat.lt_two_pow_self
      exact hNp.trans (h1.le.trans ((Nat.pow_le_pow_right (by decide) (by omega : m ≤ 3*m)).trans hYu))
    have hYhi : Y ≤ 2^(4*m) := by
      dsimp [Y,u]; rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      have := mem_range.mp hj
      omega
    have hYX : Y ≤ X^2 := by
      apply hYhi.trans
      convert Nat.pow_le_pow_left hlo 2 using 1
      rw [← pow_mul]; congr 1; omega
    have hYR : 1 < Y := by
      have hh : 2^1 ≤ 2^(3*m) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hl := h Y hYN
    have hlogpos := Real.log_pos (show (1:ℝ)<Y by exact_mod_cast hYR)
    have hlog : Real.log (Y : ℝ) ≤ 4*(m:ℝ) := by
      have hh := Real.log_le_log (show (0:ℝ)<Y by exact_mod_cast hYP)
        (show (Y:ℝ) ≤ (2:ℝ)^(4*m) by exact_mod_cast hYhi)
      rw [Real.log_pow] at hh
      push_cast at hh
      have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
      nlinarith [mul_le_mul_of_nonneg_left h2 (by positivity : (0:ℝ) ≤ 4*(m:ℝ))]
    have hcard : ((Icc 1 Y).filter P).card ≤ X+(W.filter (·≤Y)).card := by
      have hh : (Icc 1 Y).filter P ⊆ Icc 1 X ∪ (W.filter (· ≤ Y)) := by
        intro k hk
        obtain ⟨hi,hp⟩ := mem_filter.mp hk
        obtain ⟨hk1,hkY⟩ := mem_Icc.mp hi
        by_cases hx : k ≤ X
        · exact mem_union_left _ (mem_Icc.mpr ⟨hk1,hx⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
            ⟨mem_Ioc.mpr ⟨by omega,hkY.trans hYX⟩, hp⟩, hkY⟩)
      simpa using (card_le_card hh).trans (card_union_le _ _)
    have hbound : 8*(m:ℝ)*(X:ℝ) ≤ c*Y := by
      have hmreal : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hRreal : 32 ≤ c*(m:ℝ) := by
        have h' := (div_lt_iff₀ hc).mp hR
        have hRm : (R:ℝ) ≤ (m:ℝ) := by exact_mod_cast hRle
        nlinarith [mul_le_mul_of_nonneg_left hRm hc.le]
      have hsqr : (m:ℝ)^2 ≤ 2^m := by exact_mod_cast square_le_pow_two hm
      have h32 : 32*(m:ℝ) ≤ c*2^m := by
        nlinarith [mul_le_mul_of_nonneg_right hRreal hmreal.le, mul_le_mul_of_nonneg_left hsqr hc.le]
      have hXhi : (X:ℝ) ≤ 4*2^(2*m) := by exact_mod_cast hhi.le
      have huR : (u:ℝ) = 2^m*2^(2*m) := by
        dsimp [u]; push_cast; rw [← pow_add]; congr 1; omega
      have hYuR : (u:ℝ) ≤ Y := by exact_mod_cast hYu
      rw [huR] at hYuR
      nlinarith [mul_le_mul_of_nonneg_right h32 (by positivity : (0:ℝ)≤2^(2*m)),
        mul_le_mul_of_nonneg_left hXhi (by positivity : (0:ℝ)≤8*m),
        mul_le_mul_of_nonneg_left hYuR hc.le]
    have hL := (div_le_iff₀ hlogpos).mp hl
    have hcR : (((Icc 1 Y).filter P).card : ℝ) ≤ (X:ℝ)+(W.filter (·≤Y)).card := by exact_mod_cast hcard
    have hL' := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg ((Icc 1 Y).filter P).card)
    have hL'' := mul_le_mul_of_nonneg_right hcR (by positivity : (0:ℝ)≤4*m)
    change c/(8*(m:ℝ)) ≤ ((W.filter (·≤Y)).card : ℝ) / (Y:ℝ)
    exact (div_le_div_iff₀ (by positivity) (by exact_mod_cast hYP)).mpr (by nlinarith)
  have hsum := sum_le_sum hsingle
  simp only [sum_const,card_range,nsmul_eq_mul] at hsum
  have hmne : (m:ℝ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hdiv : (m:ℝ)*(c/(8*m)) = c/8 := by field_simp
  rw [hdiv] at hsum
  change c/16 ≤ ∑ k ∈ W, (k:ℝ)⁻¹
  linarith

end Q229




theorem Conjectures.QuadraticPrimes.RedBHarmonicSemiprimeNegativeProductMass : (by
  classical
  exact
    let F : ℕ → ℕ := fun k => 4*k^2+1
    (∃ K : ℕ, ∀ k>K, ¬(F k).Prime) →
      ∃ c : ℝ, 0<c ∧ ∃ X₀ : ℕ, 3≤X₀ ∧ ∀ X≥X₀,
        let W := (Finset.Ioc X (X^2)).filter (fun k =>
          let p := (F k).minFac
          let q := F k/p
          p.Prime ∧ q.Prime ∧ p<q ∧ F k=p*q ∧ p≠229 ∧ jacobiSym (Int.ofNat (F k)) 229 = -1)
        c ≤ ∑ k ∈ W, (k : ℝ)⁻¹) := by
  classical
  dsimp only
  rintro ⟨K,hK⟩
  obtain ⟨c,N,hc,hN,hlow⟩ := Iwaniec1978.quad_almost_primes_lower_bound Q229.poly (by exact ⟨3664,rfl⟩) Q229.poly_coprime
  have hl (Y : ℕ) (hY : N ≤ Y) :
      c*(Y:ℝ)/Real.log Y ≤ (((Finset.Icc 1 Y).filter Q229.pair).card : ℝ) := by
    apply (hlow Y hY).trans
    exact_mod_cast Finset.card_le_card (show _ ⊆ (Finset.Icc 1 Y).filter Q229.pair from by
      intro n hn
      obtain ⟨hr,_,hn⟩ := Finset.mem_filter.mp hn
      apply Finset.mem_filter.mpr
      refine ⟨hr,?_⟩
      simpa only [Q229.pair,Q229.eval_eq,Int.natAbs_natCast] using hn)
  obtain ⟨B,hB⟩ := Q229.transport_prefix hc N hl
  obtain ⟨d,hd,X₀,hX₀,hX⟩ := Q229.harmonic_from_prefix
    (fun k => (Q229.val k).Prime ∨ Q229.good k) (show 0<c/512 by positivity) B hB
  refine ⟨d,hd,max X₀ K,hX₀.trans (le_max_left _ _),?_⟩
  intro X h
  have hh := hX X ((le_max_left _ _).trans h)
  have hKX := (le_max_right X₀ K).trans h
  convert hh using 2
  ext k
  simp only [Finset.mem_filter]
  apply and_congr_right
  intro hmem
  have hk := (Finset.mem_Ioc.mp hmem).1
  have hnp : ¬ (Q229.val k).Prime := hK k (hKX.trans_lt hk)
  change Q229.good k ↔ (Q229.val k).Prime ∨ Q229.good k
  simp [hnp]
