import Mathlib
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYPrimePowerSlicing
import Conjectures.Goldbach.AgfImagQnegTwentythreeMitsuiTernaryTheorem.MAYBoundaryBoxes

-- Apache-2.0. Adapted for the ternary theorem in discriminant -23.
-- Based on sudaoer, goldbach-proofs, Maynard2020IncompleteNormFormsAsymptotic4k,
-- revision f4ef75465d2f098184841c6659f81293635ed421.

namespace MaynardPrimePowerWindow

open Finset Filter

def reduced (D : ℕ) (c : ℤ) : ℕ := D / D.gcd c.natAbs

def windowExponent (d M p : ℕ) : ℕ := (M.factorization p + d - 1) / d

def windowModulus (d M : ℕ) : ℕ :=
  ∏ p ∈ M.primeFactors, p^(windowExponent d M p)

theorem reduced_pos {D : ℕ} (hD : 0 < D) (c : ℤ) : 0 < reduced D c :=
  Nat.div_pos (Nat.le_of_dvd hD (Nat.gcd_dvd_left D c.natAbs))
    (Nat.gcd_pos_of_pos_left c.natAbs hD)

theorem reduced_le (D : ℕ) (c : ℤ) : reduced D c ≤ D := Nat.div_le_self ..

theorem reduced_factorization {D : ℕ} (hD : 0 < D) {c : ℤ} (hc : c ≠ 0) (p : ℕ) :
    (reduced D c).factorization p = D.factorization p - c.natAbs.factorization p := by
  unfold reduced
  rw [Nat.factorization_div (Nat.gcd_dvd_left D c.natAbs),
    Nat.factorization_gcd hD.ne' (Int.natAbs_pos.mpr hc).ne']
  change D.factorization p - min (D.factorization p) (c.natAbs.factorization p) = _
  omega

private theorem mul_window_ge (M p : ℕ) {d : ℕ} (hd : 0 < d) :
    M.factorization p ≤ d * windowExponent d M p := by
  change M.factorization p ≤ d * (M.factorization p ⌈/⌉ d)
  exact (ceilDiv_le_iff_le_mul hd).mp le_rfl

theorem window_pos {M p d : ℕ} (hp : p ∈ M.primeFactors) (hd : 0 < d) :
    0 < windowExponent d M p := by
  have h := Nat.mem_primeFactors.mp hp
  have hpos := h.1.factorization_pos_of_dvd h.2.2 h.2.1
  by_contra! hsmall
  have hzero := Nat.eq_zero_of_le_zero hsmall
  have hlarge := mul_window_ge M p hd
  rw [hzero, Nat.mul_zero] at hlarge
  omega

theorem window_strict {D p d : ℕ} (hD : 0 < D) {c : ℤ} (hc : c ≠ 0) (hd : 0 < d)
    (hp : p ∈ (reduced D c).primeFactors) :
    padicValInt p c + d*(windowExponent d (reduced D c) p - 1) < D.factorization p := by
  let M := reduced D c
  let s := windowExponent d M p
  have hs : 0 < s := window_pos hp hd
  have hlow : d*(s-1) < M.factorization p := by
    by_contra! h
    have hbad : M.factorization p ⌈/⌉ d ≤ s-1 := (ceilDiv_le_iff_le_mul hd).mpr h
    change s ≤ s-1 at hbad
    omega
  have hf : M.factorization p = D.factorization p - c.natAbs.factorization p :=
    reduced_factorization hD hc p
  have hval : padicValInt p c = c.natAbs.factorization p := (Nat.factorization_def _ (Nat.mem_primeFactors.mp hp).1).symm
  change padicValInt p c + d*(s-1) < D.factorization p
  rw [hval]
  omega

theorem window_modulus_pos (d M : ℕ) : 0 < windowModulus d M :=
  prod_pos fun _ hp => Nat.pow_pos (Nat.mem_primeFactors.mp hp).1.pos

theorem reduced_le_window_pow {d M : ℕ} (hd : 0 < d) (hM : 0 < M) :
    M ≤ windowModulus d M ^ d := by
  calc
    M = ∏ p ∈ M.primeFactors, p^(M.factorization p) :=
      Nat.prod_primeFactors_pow_factorization hM.ne'
    _ ≤ ∏ p ∈ M.primeFactors, (p^(windowExponent d M p))^d := by
      apply Finset.prod_le_prod
      intro p hp
      rw [←pow_mul, Nat.mul_comm (windowExponent ..)]
      exact Nat.pow_le_pow_right (Nat.mem_primeFactors.mp hp).1.pos (mul_window_ge M p hd)
    _ = _ := Finset.prod_pow ..

theorem window_divisibilities {d M : ℕ} (hd : 0 < d) (hM : 0 < M) :
    windowModulus d M ∣ M ∧ M ∣ windowModulus d M ^ d := by
  have hprod := Nat.prod_primeFactors_pow_factorization hM.ne'
  constructor
  · apply dvd_trans _ (dvd_of_eq hprod.symm)
    apply Finset.prod_dvd_prod_of_dvd
    intro p _
    apply pow_dvd_pow
    change M.factorization p ⌈/⌉ d ≤ M.factorization p
    exact (ceilDiv_le_iff_le_mul hd).mpr (Nat.le_mul_of_pos_left _ hd)
  · apply dvd_trans (dvd_of_eq hprod)
    rw [windowModulus, ← Finset.prod_pow]
    apply Finset.prod_dvd_prod_of_dvd
    intro p _
    rw [← pow_mul, mul_comm (windowExponent ..)]
    exact pow_dvd_pow p (mul_window_ge M p hd)

theorem window_ge_rpow {d M : ℕ} (hd : 0 < d) (hM : 0 < M) :
    (M:ℝ)^(1/(d:ℝ)) ≤ (windowModulus d M : ℝ) := by
  let W := windowModulus d M
  have hdR : 0 < (d:ℝ) := by exact_mod_cast hd
  have hpow : (M:ℝ) ≤ (W:ℝ)^d := by exact_mod_cast reduced_le_window_pow hd hM
  calc
    _ ≤ ((W:ℝ)^d)^(1/(d:ℝ)) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hpow (by positivity)
    _ = _ := by
      rw [← Real.rpow_natCast (W:ℝ) d, ← Real.rpow_mul (Nat.cast_nonneg W),
        show (d:ℝ)*(1/(d:ℝ))=1 by field_simp, Real.rpow_one]

theorem window_pairwise (d M : ℕ) :
    ((M.primeFactors : Finset ℕ) : Set ℕ).Pairwise
      (fun p q => Nat.Coprime (p^(windowExponent d M p)) (q^(windowExponent d M q))) := by
  intro p hp q hq hpq
  have hcop := (Nat.coprime_primes (Nat.mem_primeFactors.mp hp).1 (Nat.mem_primeFactors.mp hq).1).mpr hpq
  exact (hcop.pow_left _).pow_right _

theorem unit_modulus (d : ℕ) (c : ℤ) :
    reduced 1 c = 1 ∧ windowModulus d (reduced 1 c) = 1 := by simp [reduced,windowModulus]

private theorem prod_base_rpow {S : Finset ℕ} (ε : ℝ) :
    (∏ p ∈ S, (p : ℝ)^ε) = ((∏ p ∈ S, p : ℕ) : ℝ)^ε := by
  induction S using Finset.induction with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg p) (Nat.cast_nonneg _), ih]

theorem omega_subpower (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 0 < M →
      (d : ℝ)^M.primeFactors.card ≤ C * (M : ℝ)^ε := by
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    (((tendsto_rpow_atTop hε).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop (d : ℝ))
  let b := max 1 (d : ℝ)
  have hb : 1 ≤ b := le_max_left ..
  refine ⟨b^T, pow_pos (zero_lt_one.trans_le hb) _, ?_⟩
  intro M hM
  let S := M.primeFactors
  let w (p : ℕ) := if p < T then b else 1
  have hw (p : ℕ) : 0 ≤ w p := by by_cases h : p < T <;> simp only [w,h,↓reduceIte] <;> linarith
  have hd (p : ℕ) (hp : p ∈ S) : (d : ℝ) ≤ w p * (p : ℝ)^ε := by
    by_cases h : p < T
    · rw [show w p = b by simp [w,h]]
      have h1 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.mem_primeFactors.mp hp).1.pos
      exact (le_max_right ..).trans (le_mul_of_one_le_right (zero_le_one.trans hb) (Real.one_le_rpow h1 hε.le))
    · rw [show w p = 1 by simp [w,h], one_mul]
      exact hT p (le_of_not_gt h)
  have hcard : (S.filter (fun p => p < T)).card ≤ T :=
    (card_le_card (show S.filter (fun p => p<T) ⊆ range T from fun _ hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range T)
  have hprodw : (∏ p ∈ S, w p) ≤ b^T := by
    have he : (∏ p ∈ S, w p) = b^(S.filter (fun p => p<T)).card := by
      unfold w
      rw [← prod_filter, prod_const]
    rw [he]
    exact pow_le_pow_right₀ hb hcard
  have hprod : (∏ p ∈ S, p) ≤ M := Nat.le_of_dvd hM (Nat.prod_primeFactors_dvd M)
  calc
    (d:ℝ)^S.card = ∏ _p ∈ S, (d:ℝ) := (prod_const ..).symm
    _ ≤ ∏ p ∈ S, (w p * (p:ℝ)^ε) := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg d) hd
    _ = (∏ p ∈ S, w p) * ((∏ p ∈ S,p : ℕ):ℝ)^ε := by rw [prod_mul_distrib, prod_base_rpow]
    _ ≤ _ := mul_le_mul hprodw (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hprod) hε.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (zero_le_one.trans hb) _)

theorem reduced_omega_subpower (d : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℕ, 0 < D → ∀ c : ℤ,
      (d : ℝ)^(reduced D c).primeFactors.card ≤ C * (D : ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := omega_subpower d ε hε
  refine ⟨C,hC, fun D hD c => (h _ (reduced_pos hD c)).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast reduced_le D c) hε.le) hC.le

end MaynardPrimePowerWindow

namespace MaynardResidueCover
open Finset
open scoped Classical Function

theorem interval_count_product {ι : Type*} (P : Finset ι) (q : ι → ℕ) (A : ∀ i, Finset (ZMod (q i)))
    (hq : ∀ i ∈ P, 0 < q i) (hcop : (P : Set ι).Pairwise (fun i j => (q i).Coprime (q j)))
    (b : ℤ) (Y : ℕ) :
    ((Ico b (b+(Y:ℤ))).filter (fun t : ℤ => ∀ i ∈ P, (t : ZMod (q i)) ∈ A i)).card ≤
      (∏ i ∈ P, (A i).card) * (Y / (∏ i ∈ P, q i) + 1) := by
  classical
  let Q := ∏ i : P, q i
  have hQ : 0 < Q := prod_pos fun i _ => hq i i.property
  have hQr : 0 < (Q : ℤ) := by exact_mod_cast hQ
  have hQeq : Q = ∏ i ∈ P, q i := prod_coe_sort P q
  let cp : Pairwise (fun i j : P => (q i).Coprime (q j)) :=
    fun i j hij => hcop i.property j.property (fun he => hij (Subtype.ext he))
  let crt := ZMod.prodEquivPi (fun i : P => q i) cp
  let C := Fintype.piFinset (fun i : P => A i)
  let J := Icc (0 : ℤ) ((Y/Q : ℕ) : ℤ)
  let encode (t : ℤ) : ((i : P) → ZMod (q i)) × ℤ := ⟨fun i => (t : ZMod (q i)), (t-b)/(Q : ℤ)⟩
  calc
    _ ≤ (C ×ˢ J).card := by
      apply card_le_card_of_injOn encode
      · intro t ht
        obtain ⟨hI,hA⟩ := mem_filter.mp ht
        obtain ⟨hbt,hby⟩ := mem_Ico.mp hI
        refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => hA i i.property),mem_Icc.mpr ⟨?_,?_⟩⟩
        · exact Int.ediv_nonneg (by omega) hQr.le
        · change (t-b)/(Q:ℤ) ≤ ((Y/Q : ℕ):ℤ)
          rw [Int.natCast_ediv]
          exact Int.ediv_le_ediv hQr (by omega)
      · intro t _ u _ he
        have hdiv : (t-b)/(Q:ℤ) = (u-b)/(Q:ℤ) := congrArg Prod.snd he
        have hc : (t : ZMod Q) = (u : ZMod Q) := by
          apply crt.injective
          funext i
          change ((ZMod.prodEquivPi (fun j : P => q j) cp) (t : ZMod Q)) i = _
          simp only [crt, ZMod.prodEquivPi_apply, map_intCast]
          exact congrFun (congrArg Prod.fst he) i
        have hm : (t-b) % (Q:ℤ) = (u-b) % (Q:ℤ) := (ZMod.intCast_eq_intCast_iff' (t-b) (u-b) Q).mp (by simp only [Int.cast_sub, hc])
        have H := Int.ext_ediv_emod hdiv hm
        omega
    _ = (∏ i ∈ P, (A i).card) * (Y / (∏ i ∈ P, q i) + 1) := by
      simp only [card_product, C, Fintype.card_piFinset, J, Int.card_Icc, sub_zero,
        Int.toNat_natCast_add_one, hQeq]
      rw [prod_coe_sort P (fun i => (A i).card)]

theorem interval_count_indexed {ι : Type*} (P : Finset ι) (q : ι → ℕ) (A : ∀ i, Finset (ZMod (q i)))
    (hq : ∀ i ∈ P, 0 < q i) (hcop : (P : Set ι).Pairwise (fun i j => (q i).Coprime (q j)))
    (d : ℕ) (hA : ∀ i ∈ P, (A i).card ≤ d) (b : ℤ) (Y : ℕ) :
    ((Ico b (b+(Y:ℤ))).filter (fun t : ℤ => ∀ i ∈ P, (t : ZMod (q i)) ∈ A i)).card ≤
      d^P.card * (Y / (∏ i ∈ P, q i) + 1) := by
  apply (interval_count_product P q A hq hcop b Y).trans
  apply Nat.mul_le_mul_right
  simpa only [prod_const] using (prod_le_prod hA)

theorem interval_count (P : Finset ℕ) (A : ∀ q : ℕ, Finset (ZMod q))
    (hq : ∀ q ∈ P, 0 < q) (hcop : (P : Set ℕ).Pairwise Nat.Coprime)
    (d : ℕ) (hA : ∀ i ∈ P, (A i).card ≤ d) (b : ℤ) (Y : ℕ) :
    ((Ico b (b+(Y:ℤ))).filter (fun t : ℤ => ∀ q ∈ P, (t : ZMod q) ∈ A q)).card ≤
      d^P.card * (Y / (∏ q ∈ P, q) + 1) := interval_count_indexed P id A hq hcop d hA b Y

theorem interval_count_prime_powers (P : Finset ℕ) (s : ℕ → ℕ) (A : ∀ p : ℕ, Finset (ZMod (p^(s p))))
    (hp : ∀ p ∈ P, p.Prime) (d : ℕ) (hA : ∀ p ∈ P, (A p).card ≤ d) (b : ℤ) (Y : ℕ) :
    ((Ico b (b+(Y:ℤ))).filter (fun t : ℤ => ∀ p ∈ P, (t : ZMod (p^(s p))) ∈ A p)).card ≤
      d^P.card * (Y / (∏ p ∈ P, p ^ (s p)) + 1) := by
  apply interval_count_indexed P (fun p => p^s p) A (fun p h => pow_pos (hp p h).pos _) _ d hA b Y
  intro p h₁ q h₂ hne
  exact ((Nat.coprime_primes (hp p h₁) (hp q h₂)).mpr hne).pow _ _

end MaynardResidueCover

namespace MaynardPolynomialWindow
open Polynomial Finset MaynardPrimePowerWindow MaynardResidueCover MaynardPadic
open scoped Classical Polynomial

def solutions (f : ℤ[X]) (D : ℕ) (b : ℤ) (Y : ℕ) : Finset ℤ :=
  (Ico b (b+(Y : ℤ))).filter fun x => (D : ℤ) ∣ f.eval x

theorem window_count (f : ℤ[X]) (hd : 0 < f.natDegree) {D : ℕ} (hD : 0 < D) (b : ℤ) (Y : ℕ) :
    let M := reduced D f.leadingCoeff
    (solutions f D b Y).card ≤ f.natDegree ^ M.primeFactors.card * (Y / windowModulus f.natDegree M + 1) := by
  classical
  let S := solutions f D b Y
  let M := reduced D f.leadingCoeff
  let s := windowExponent f.natDegree M
  let A (p : ℕ) := S.image (fun x : ℤ => (x : ZMod (p ^ s p)))
  have hf : f ≠ 0 := by intro h; simp [h] at hd
  have hA (p : ℕ) (hp : p ∈ M.primeFactors) : (A p).card ≤ f.natDegree := by
    let _ : Fact p.Prime := ⟨(Nat.mem_primeFactors.mp hp).1⟩
    apply residue_image_bound f hf (window_pos hp hd) (window_strict hD (leadingCoeff_ne_zero.mpr hf) hd hp)
    intro x hx
    have hdiv : (p:ℤ)^(D.factorization p) ∣ (D:ℤ) := by exact_mod_cast Nat.ordProj_dvd D p
    exact hdiv.trans (mem_filter.mp hx).2
  have hs : S ⊆ (Ico b (b+(Y:ℤ))).filter (fun x : ℤ => ∀p∈M.primeFactors, (x : ZMod (p^s p)) ∈ A p) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,fun p _ => mem_image_of_mem _ hx⟩
  exact (card_le_card hs).trans (interval_count_prime_powers M.primeFactors s A
    (fun p hp => (Nat.mem_primeFactors.mp hp).1) f.natDegree hA b Y)

theorem window_count_subpower (d : ℕ) (hd : 0 < d) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℤ[X]), f.natDegree = d → ∀ (D : ℕ), 0 < D → ∀ (b : ℤ) (Y : ℕ),
      ((solutions f D b Y).card : ℝ) ≤ C * (D : ℝ)^ε *
        (1 + (Y : ℝ) / (reduced D f.leadingCoeff : ℝ)^(1/(d:ℝ))) := by
  obtain ⟨C,hC,hω⟩ := reduced_omega_subpower d ε hε
  refine ⟨C,hC,fun f hfd D hD b Y => ?_⟩
  let M := reduced D f.leadingCoeff
  let W := windowModulus d M
  have hM : 0 < M := reduced_pos hD _
  have hMr : 0 < (M:ℝ) := by exact_mod_cast hM
  have hNat := window_count f (hfd ▸ hd) hD b Y
  dsimp only at hNat
  rw [hfd] at hNat
  have hbound : ((solutions f D b Y).card : ℝ) ≤ (d:ℝ)^M.primeFactors.card * (((Y/W:ℕ):ℝ)+1) := by exact_mod_cast hNat
  have hW : (M:ℝ)^(1/(d:ℝ)) ≤ (W:ℝ) := window_ge_rpow hd hM
  have hdiv : ((Y/W:ℕ):ℝ) ≤ (Y:ℝ)/(M:ℝ)^(1/(d:ℝ)) := Nat.cast_div_le.trans
    (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos hMr _) hW)
  apply hbound.trans
  apply mul_le_mul (hω D hD f.leadingCoeff) (by linarith only [hdiv]) (by positivity)
  exact mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end MaynardPolynomialWindow

namespace MaynardPolynomialWindow

open Polynomial Finset MaynardPrimePowerWindow
open scoped Classical Polynomial

noncomputable def smallSolutions (f : ℤ[X]) (D : ℕ) (b : ℤ) (Y : ℕ) (B : ℝ) : Finset ℤ :=
  (solutions f D b Y).filter fun x => |((f.eval x : ℤ) : ℝ)| ≤ B

private theorem in_interval_of_near {x : ℤ} {z : ℂ} {r : ℝ}
    (hx : ‖(x : ℂ)-z‖ ≤ r) :
    x ∈ Ico ⌈z.re-r⌉ (⌈z.re-r⌉ + ((⌊2*r⌋₊+1:ℕ):ℤ)) := by
  have h := (Complex.abs_re_le_norm ((x : ℂ)-z)).trans hx
  simp only [Complex.sub_re, Complex.intCast_re, abs_le] at h
  have hl : ⌈z.re-r⌉ ≤ x := Int.ceil_le.mpr (by linarith)
  have hu := Int.le_ceil (z.re-r)
  have hh := Nat.lt_floor_add_one (2*r)
  have ht : (x:ℝ) < (⌈z.re-r⌉:ℝ) + ((⌊2*r⌋₊:ℕ):ℝ) + 1 := by linarith
  apply mem_Ico.mpr
  refine ⟨hl, ?_⟩
  rw [Nat.cast_add, Nat.cast_one, ← add_assoc]
  exact_mod_cast ht

private theorem monic_cover (f : ℤ[X]) (hd : 0 < f.natDegree) {r : ℝ} (hr : 0 ≤ r) :
    ∃ Z : Finset ℂ, Z.card ≤ f.natDegree ∧ ∀ x : ℤ,
      |((f.eval x : ℤ) : ℝ)| ≤ |((f.leadingCoeff : ℤ) : ℝ)| * r^f.natDegree →
        ∃ z ∈ Z, x ∈ Ico ⌈z.re-r⌉ (⌈z.re-r⌉ + ((⌊2*r⌋₊+1:ℕ):ℤ)) := by
  classical
  let φ := Int.castRingHom ℂ
  have hφ : Function.Injective φ := Int.cast_injective
  let p := f.map φ
  have hf : f ≠ 0 := by intro h; simp [h] at hd
  have hp : p ≠ 0 := (Polynomial.map_ne_zero_iff hφ).mpr hf
  let q := p * C p.leadingCoeff⁻¹
  have hq : q.Monic := monic_mul_leadingCoeff_inv hp
  have hdeg : q.natDegree = f.natDegree := (natDegree_mul_leadingCoeff_inv p hp).trans (natDegree_map_eq_of_injective hφ f)
  refine ⟨q.roots.toFinset, ((Multiset.toFinset_card_le _).trans (card_roots' q)).trans_eq hdeg, ?_⟩
  intro x hx
  have hl : p.leadingCoeff = φ f.leadingCoeff := leadingCoeff_map_of_injective hφ _
  have hnorm (t : ℤ) : ‖φ t‖ = |(t : ℝ)| := by simp [φ, Complex.norm_intCast]
  have hev : p.eval (x : ℂ) = φ (f.eval x) := eval_map_apply (p := f) φ x
  have hp0 := norm_pos_iff.mpr (leadingCoeff_ne_zero.mpr hp)
  have hv : ‖q.eval (x : ℂ)‖ ≤ r^q.natDegree := by
    rw [show q = p * C p.leadingCoeff⁻¹ from rfl, eval_mul, eval_C, norm_mul, norm_inv, ← div_eq_mul_inv, div_le_iff₀ hp0, hdeg, hl, hev, hnorm, hnorm, mul_comm]
    exact hx
  obtain ⟨z,hz,hz'⟩ := MaynardSmallNorm.exists_near_root q hq (hdeg ▸ hd) (x : ℂ) r hr hv
  exact ⟨z, Multiset.mem_toFinset.mpr hz, in_interval_of_near hz'⟩

theorem simultaneous_count (f : ℤ[X]) (hd : 0 < f.natDegree) {D : ℕ} (hD : 0 < D)
    (b : ℤ) (Y : ℕ) {r B : ℝ} (hr : 0 ≤ r) (hB : B ≤ |(f.leadingCoeff : ℝ)| * r^f.natDegree) :
    let d := f.natDegree
    let M := reduced D f.leadingCoeff
    (smallSolutions f D b Y B).card ≤ d * d^M.primeFactors.card *
      (min Y (⌊2*r⌋₊+1) / windowModulus d M + 1) := by
  classical
  let M := reduced D f.leadingCoeff
  let W := windowModulus f.natDegree M
  let L := ⌊2*r⌋₊+1
  let S := smallSolutions f D b Y B
  by_cases hYL : Y ≤ L
  · rw [min_eq_left hYL]
    have hS : S.card ≤ (solutions f D b Y).card := card_le_card (filter_subset ..)
    have h := hS.trans (window_count f hd hD b Y)
    exact h.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hd))
  · rw [min_eq_right (by omega : L ≤ Y)]
    obtain ⟨Z,hZ,hcover⟩ := monic_cover f hd hr
    let pieces (z : ℂ) := solutions f D ⌈z.re-r⌉ L
    have hs : S ⊆ Z.biUnion pieces := by
      intro x hx
      obtain ⟨hx1,hx2⟩ := mem_filter.mp hx
      obtain ⟨z,hz,hnear⟩ := hcover x (hx2.trans hB)
      exact mem_biUnion.mpr ⟨z,hz,mem_filter.mpr ⟨hnear,(mem_filter.mp hx1).2⟩⟩
    have hp (z : ℂ) : (pieces z).card ≤ f.natDegree^M.primeFactors.card * (L/W+1) :=
      window_count f hd hD _ _
    calc
      _ ≤ (Z.biUnion pieces).card := card_le_card hs
      _ ≤ ∑ z ∈ Z, (pieces z).card := card_biUnion_le
      _ ≤ ∑ _z ∈ Z, f.natDegree^M.primeFactors.card*(L/W+1) := sum_le_sum (fun z _ => hp z)
      _ = Z.card*(f.natDegree^M.primeFactors.card*(L/W+1)) := by simp
      _ ≤ _ := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hZ

theorem integer_poly_bound (f : ℤ[X]) (hd : 0 < f.natDegree) {D : ℕ} (hD : 0 < D)
    (b : ℤ) (Y : ℕ) {B : ℝ} (hB : 0 ≤ B) :
    let d := f.natDegree
    let M := reduced D f.leadingCoeff
    let r := (B / |((f.leadingCoeff : ℤ) : ℝ)|) ^ (d : ℝ)⁻¹
    (smallSolutions f D b Y B).card ≤ d * d^M.primeFactors.card *
      (min Y (⌊2*r⌋₊+1) / windowModulus d M + 1) := by
  have hf : f ≠ 0 := by intro h; simp [h] at hd
  have hc : (f.leadingCoeff : ℝ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hf
  apply simultaneous_count f hd hD b Y (Real.rpow_nonneg (div_nonneg hB (abs_nonneg _)) _)
  rw [Real.rpow_inv_natCast_pow (div_nonneg hB (abs_nonneg _)) hd.ne']
  exact le_of_eq (mul_div_cancel₀ B (abs_ne_zero.mpr hc)).symm

end MaynardPolynomialWindow
