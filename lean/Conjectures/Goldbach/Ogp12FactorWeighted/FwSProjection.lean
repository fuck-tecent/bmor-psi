import Conjectures.Goldbach.Ogp12FactorWeighted.FwSLinear
import Conjectures.QuadraticPrimes.FiLemmaGDeterminantAndLp

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset Matrix
noncomputable section

/- Short directions in Lemma G of OurGoldbachProofs/fouvry-iwaniec-bv-and-artin.
   The five-row determinant bound and the triple divisibility argument use
   Conjectures.QuadraticPrimes.FiLemmaGDeterminantAndLp. -/
set_option maxRecDepth 4096 in
structure FiveRange (B R Δ F Z : ℝ) (H : ℕ) : Prop where
  base : 1000000 ≤ F
  saving : 1 ≤ Z
  small : Z ≤ F
  length : F ^ 5 ≤ H
  radius : (H : ℝ)^12 ≤ R
  upper : R ≤ (2 * (H : ℝ))^12
  side : (H : ℝ) ≤ B
  box : B ≤ F * (H : ℝ)^6
  width : 0 ≤ Δ
  thin : F ^ 100 * (H : ℝ)^32 * Δ < 1
  divisor : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ R^1000 → (n.divisors.card : ℝ) ≤ F

variable {B R Δ F Z : ℝ} {H : ℕ}

lemma FiveRange.ones (h : FiveRange B R Δ F Z H) :
    1 ≤ F ∧ F ≤ H ∧ (H : ℝ) ≤ R ∧ 1 ≤ (H : ℝ) ∧ 1 ≤ R ∧ 1 ≤ B := by
  have hf := h.saving.trans h.small
  have hf' := (le_self_pow₀ hf (by decide : (5 : ℕ) ≠ 0)).trans h.length
  have hh := hf.trans hf'
  have hh' := (le_self_pow₀ hh (by decide : (12 : ℕ) ≠ 0)).trans h.radius
  exact ⟨hf,hf',hh',hh,hh.trans hh',hh.trans h.side⟩

set_option maxRecDepth 4096 in
lemma FiveRange.det_cond (h : FiveRange B R Δ F Z H) :
    120 * (2 * R)^5 * (H : ℝ)^4 * Δ^2 < 1 := by
  obtain ⟨hf,_,_,hh,hr,_⟩ := h.ones
  have hd := h.width
  calc
    _ ≤ 120 * (2 * (2 * (H : ℝ))^12)^5 * H^4 * Δ^2 := by gcongr; exact h.upper
    _ = (120 * (2 * 2^12)^5 : ℝ) * (H : ℝ)^64 * Δ^2 := by ring
    _ ≤ (F^100)^2 * (H : ℝ)^64 * Δ^2 := by
      gcongr
      refine le_trans ?_ (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 1000000^5) ((pow_le_pow_left₀ (by norm_num) h.base 5).trans (pow_le_pow_right₀ hf (by decide : 5 ≤ 100))) 2)
      norm_num
    _ = (F^100 * (H : ℝ)^32 * Δ)^2 := by ring
    _ < 1 := pow_lt_one₀ (by positivity) h.thin (by decide)

def frow (y : ℕ → ℚ) (j : ℕ) : Fin 5 → ℤ :=
  ![(y j).den, (y j).den * (j : ℤ), (y j).den * (j : ℤ)^2, (y j).num, (j : ℤ)*(y j).num]

structure FiveFit (S : Finset ℕ) (y : ℕ → ℚ) (R : ℝ) (a b c d e : ℤ) : Prop where
  primitive : ∃ A B C D E : ℤ, A*a+B*b+C*c+D*d+E*e = 1
  coeff : |(a : ℝ)| ≤ R^21 ∧ |(b : ℝ)| ≤ R^21 ∧ |(c : ℝ)| ≤ R^21 ∧
    |(d : ℝ)| ≤ R^21 ∧ |(e : ℝ)| ≤ R^21
  relation : ∀ j ∈ S, (d*(j : ℤ)+e)*(y j).num =
    (a*(j : ℤ)^2+b*(j : ℤ)+c)*(y j).den

lemma five_det_zero (h : FiveRange B R Δ F Z H) (S : Finset ℕ) (y : ℕ → ℚ)
    {t l : ℝ} (hs : ∀ j ∈ S, j ≤ H)
    (hr : ∀ j ∈ S, ((y j).den : ℝ) ≤ R) (hy : ∀ j ∈ S, |(y j : ℝ) - (t + l*j)| ≤ Δ)
    (j : Fin 5 → ℕ) (hj : ∀ k, j k ∈ S) : (Matrix.of fun i => frow y (j i)).det = 0 := by
  have h' := Conjectures.QuadraticPrimes.FiLemmaGDeterminantAndLp.1 H R Δ t l j (fun i => y (j i))
    (fun i => ⟨hs _ (hj i), hy _ (hj i), (hr _ (hj i)).trans (by linarith [h.ones.2.2.2.2.1])⟩)
  let A : Matrix (Fin 5) (Fin 5) ℝ :=
    Matrix.of fun i => ![1,j i,(j i : ℝ)^2,y (j i),(j i : ℝ)*(y (j i) : ℝ)]
  have ha : A.det = 0 := (h'.2 h.det_cond).1
  let d := fun i => ((y (j i)).den : ℝ)
  have he : (Int.castRingHom ℝ) (Matrix.of (fun i => frow y (j i))).det = (∏ i, d i) * A.det := by
    rw [RingHom.map_det, ← det_mul_column, RingHom.mapMatrix_apply]
    congr 1
    ext i k
    have hh : ((y (j i)).num : ℝ) = ((y (j i)).den : ℝ) * (y (j i) : ℝ) := by
      exact_mod_cast (Rat.den_mul_eq_num (y (j i))).symm
    change ((frow y (j i) k : ℤ) : ℝ) = d i * A i k
    fin_cases k <;> norm_num [frow,d,A,hh]
    ring
  rw [ha, mul_zero] at he
  change ((Matrix.of (fun i => frow y (j i))).det : ℝ) = 0 at he
  exact_mod_cast he

lemma five_row_bound (h : FiveRange B R Δ F Z H) (y : ℕ → ℚ) {j : ℕ} (hj : j ≤ H)
    (hr : ((y j).den : ℝ) ≤ R) (hy : |(y j : ℝ)| ≤ R^2) (k : Fin 5) :
    |(frow y j k : ℝ)| ≤ R^4 := by
  obtain ⟨_,_,hh,_,hr',_⟩ := h.ones
  have hj' := (Nat.cast_le.mpr hj).trans hh
  have hn : |((y j).num : ℝ)| ≤ R^3 := by
    have hn : ((y j).num : ℝ) = ((y j).den : ℝ) * (y j : ℝ) := by
      exact_mod_cast (Rat.den_mul_eq_num (y j)).symm
    rw [hn, abs_mul, Nat.abs_cast, pow_succ']
    gcongr
  have h34 := pow_le_pow_right₀ hr' (by decide : 3 ≤ 4)
  fin_cases k
  · simpa [frow] using hr.trans (le_self_pow₀ hr' (by decide : (4:ℕ) ≠ 0))
  · simpa [frow, abs_mul,sq] using (mul_le_mul hr hj' (by positivity) (by positivity)).trans
      (show R*R ≤ R^4 by rw [← sq]; exact pow_le_pow_right₀ hr' (by decide))
  · simpa [frow, abs_mul, abs_pow] using
      (mul_le_mul hr (pow_le_pow_left₀ (by positivity) hj' 2) (by positivity) (by positivity)).trans
      (show R*R^2 ≤ R^4 by rw [← pow_succ']; exact h34)
  · simpa [frow] using hn.trans h34
  · simpa [frow, abs_mul] using (mul_le_mul hj' hn (by positivity) (by positivity)).trans
      (show R*R^3 ≤ R^4 by rw [← pow_succ'])

lemma five_fit (h : FiveRange B R Δ F Z H) (S : Finset ℕ) (y : ℕ → ℚ)
    {t l : ℝ} (hs : ∀ j ∈ S, j ≤ H) (hb : ∀ j ∈ S, |(y j : ℝ)| ≤ R^2)
    (hr : ∀ j ∈ S, ((y j).den : ℝ) ≤ R) (hy : ∀ j ∈ S, |(y j : ℝ) - (t + l*j)| ≤ Δ) :
    ∃ a b c d e : ℤ, FiveFit S y R a b c d e := by
  obtain ⟨_,hf,hh,_,hr',_⟩ := h.ones
  obtain ⟨v,w,hw,hv,hc⟩ := five_bounded_kernel S (frow y) (M := R^4) (one_le_pow₀ hr')
    (fun j hj => five_row_bound h y (hs j hj) (hr j hj) (hb j hj)) (five_det_zero h S y hs hr hy)
  have hk (i : Fin 5) := (hc i).trans (show 120 * (R ^ 4) ^ 5 ≤ R ^ 21 by
    rw [← pow_mul, pow_succ' R 20]
    exact mul_le_mul_of_nonneg_right ((show (120 : ℝ) ≤ 1000000 by norm_num).trans
      (h.base.trans (hf.trans hh))) (by positivity))
  refine ⟨-v 2,-v 1,-v 0,v 4,v 3,⟨-w 2,-w 1,-w 0,w 4,w 3,?_⟩,?_,fun j hj => ?_⟩
  · rw [Fin.sum_univ_five] at hw
    linear_combination hw
  · simpa only [Int.cast_neg, abs_neg] using And.intro (hk 2)
      (And.intro (hk 1) (And.intro (hk 0) (And.intro (hk 4) (hk 3))))
  · specialize hv j hj
    norm_num [Fin.sum_univ_five, frow] at hv
    linear_combination hv

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux


namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ}

lemma five_floor_aux {x : ℝ} (hx : 1 ≤ x) : x ≤ 2 * (⌊x⌋₊ : ℝ) := by
  have hp : 1 ≤ (⌊x⌋₊ : ℝ) := Nat.one_le_cast.mpr (Nat.floor_pos.mpr hx)
  linarith [Nat.lt_floor_add_one x]

lemma five_close_cell {x y k : ℕ} (hk : 0 < k) (h : x / k = y / k) :
    |(x : ℤ) - y| ≤ k := by
  have h1 := Nat.mod_add_div x k
  have h2 := Nat.mod_add_div y k
  rw [h] at h1
  have h3 := Nat.mod_lt x hk
  have h4 := Nat.mod_lt y hk
  rw [abs_le]
  omega

/- On each short interval and for each divisor only two bad points can survive. -/
lemma five_few_labels (h : FiveRange B R Δ F Z H) (S : Finset ℕ) (f : ℕ → ℕ) {n : ℕ}
    (hs : ∀ i ∈ S, i ≤ H) (hn : 0 < n) (hn' : (n:ℝ) ≤ R^1000)
    (hf : ∀ i ∈ S, f i ∣ n)
    (hc : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → f i = f j → f i = f k →
      |((i : ℤ) - j : ℤ)| ≤ (⌊F ^ 5⌋₊ : ℤ) → |((i : ℤ) - k : ℤ)| ≤ (⌊F ^ 5⌋₊ : ℤ) →
      |((j : ℤ) - k : ℤ)| ≤ (⌊F ^ 5⌋₊ : ℤ) → False) : 100 * (S.card : ℝ) * F ^ 2 ≤ H := by
  classical
  obtain ⟨hf1,_,_,hh,_,_⟩ := h.ones
  let K := ⌊F ^ 5⌋₊
  have hk : 0 < K := Nat.floor_pos.mpr (one_le_pow₀ hf1)
  let g := fun i => (i / K, f i)
  let A := range (H/K + 1) ×ˢ n.divisors
  have hm : Set.MapsTo g S A := by
    intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs i hi))),
      Nat.mem_divisors.mpr ⟨hf i hi,hn.ne'⟩⟩
  have hb : S.card ≤ A.card * 2 := by
    rw [card_eq_sum_card_fiberwise hm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun a _ => ?_
    by_contra! hbig
    obtain ⟨i,hi,j,hj,k,hk',hij,hik,hjk⟩ := two_lt_card.mp hbig
    obtain ⟨hi,hi'⟩ := mem_filter.mp hi
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    obtain ⟨hk',hk''⟩ := mem_filter.mp hk'
    have h1 := Prod.mk.inj (show (i/K,f i) = (j/K,f j) from hi'.trans hj'.symm)
    have h2 := Prod.mk.inj (show (i/K,f i) = (k/K,f k) from hi'.trans hk''.symm)
    exact hc i hi j hj k hk' hij hik hjk h1.2 h2.2 (five_close_cell hk h1.1)
      (five_close_cell hk h2.1) (five_close_cell hk (h1.1.symm.trans h2.1))
  have hs1 : ((H/K + 1 : ℕ):ℝ) * F^5 ≤ 3 * H := by
    have hv : ((H/K:ℕ):ℝ) * (K:ℝ) ≤ H := by exact_mod_cast Nat.div_mul_le_self H K
    have h₁ := mul_le_mul_of_nonneg_left (five_floor_aux (one_le_pow₀ hf1 (n := 5)))
      (Nat.cast_nonneg (α := ℝ) (H/K))
    have h₂ := (pow_le_pow_right₀ hf1 (by decide : 5 ≤ 5)).trans h.length
    rw [Nat.cast_add, Nat.cast_one]
    change ((H/K:ℕ):ℝ) * F ^ 5 ≤ ((H/K:ℕ):ℝ) * (2 * K) at h₁
    linarith only [h₁,h₂,hv]
  have hs2 : (S.card : ℝ) ≤ ((H/K+1:ℕ):ℝ) * F * 2 := by
    unfold A at hb
    rw [card_product, card_range] at hb
    refine (Nat.cast_le.mpr hb).trans ?_
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
    gcongr; exact h.divisor n hn hn'
  apply (mul_le_mul_iff_left₀ (show 0 < F^2 by positivity)).mp
  calc
    _ ≤ 100 * (((H/K+1:ℕ):ℝ)*F*2) * F^2 * F^2 := by gcongr
    _ = 200 * (((H/K+1:ℕ):ℝ) * F^5) := by ring
    _ ≤ 200 * (3 * H) := by gcongr
    _ ≤ (H:ℝ) * F^2 := by
      rw [← mul_assoc, mul_comm]
      gcongr
      exact le_trans (by norm_num : (200:ℝ)*3 ≤ 1000000) (h.base.trans (le_self_pow₀ hf1 (by decide)))

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ}

def fp (a b c : ℤ) (i : ℕ) : ℤ := a*(i : ℤ)^2+b*(i : ℤ)+c
def fq (d e : ℤ) (i : ℕ) : ℤ := d*(i : ℤ)+e
def fres (a b c d e : ℤ) := a*e^2-b*d*e+c*d^2
def fcancel (a b c d e : ℤ) (j : ℕ) := Int.gcd (fp a b c j) (fq d e j)

lemma five_res_id (a b c d e : ℤ) (j : ℕ) :
    d^2 * fp a b c j - (a*d*(j:ℤ) + (b*d-a*e)) * fq d e j = fres a b c d e := by
  unfold fp fq fres; ring

lemma five_res_divides (a b c d e : ℤ) (j : ℕ) :
    fcancel a b c d e j ∣ (fres a b c d e).natAbs := by
  rw [← Int.natCast_dvd, ← five_res_id a b c d e j]
  exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left _ _) _) (dvd_mul_of_dvd_right (Int.gcd_dvd_right _ _) _)

lemma five_den_aux (x : ℚ) {P Q : ℤ} (h : Q*x.num = P*x.den) :
    x.den ∣ Q.natAbs ∧ Q.natAbs ≤ x.den * Int.gcd P Q := by
  have he : Q.natAbs * x.num.natAbs = P.natAbs * x.den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs h
  have hd : x.den ∣ Q.natAbs := x.reduced.symm.dvd_of_dvd_mul_right (he ▸ dvd_mul_left _ _)
  refine ⟨hd, ?_⟩
  obtain ⟨k,hk⟩ := hd
  have hp : P.natAbs = k*x.num.natAbs := by
    apply Nat.mul_right_cancel x.den_pos
    rw [← he, hk]; ring
  have hd' : k ∣ Int.gcd P Q := by
    change k ∣ Nat.gcd P.natAbs Q.natAbs
    rw [hp,hk]
    exact Nat.dvd_gcd (dvd_mul_right _ _) (dvd_mul_left _ _)
  rw [hk]
  by_cases hk' : k = 0
  · simp [hk']
  exact Nat.mul_le_mul_left _ (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by rw [hk]; exact Nat.mul_pos x.den_pos (by omega))) hd')

variable {S : Finset ℕ} {y : ℕ → ℚ} {a b c d e : ℤ}

lemma FiveFit.res_small (h : FiveRange B R Δ F Z H) (f : FiveFit S y R a b c d e) :
    ((fres a b c d e).natAbs : ℝ) ≤ R^1000 := by
  have hr := h.ones.2.2.2.2.1
  have hr' : 3 ≤ R := by linarith [h.base, h.ones.2.1, h.ones.2.2.1]
  obtain ⟨ha,hb,hc,hd,he⟩ := f.coeff
  rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, fres]
  push_cast
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  simp only [abs_mul, abs_pow]
  calc
    _ ≤ R^21 * (R^21)^2 + R^21 * R^21 * R^21 + R^21*(R^21)^2 := by gcongr
    _ = 3*R^63 := by ring
    _ ≤ R*R^63 := by gcongr
    _ ≤ R^1000 := by rw [← pow_succ']; exact pow_le_pow_right₀ hr (by decide)

lemma FiveFit.triple_dvd (f : FiveFit S y R a b c d e) {i j k : ℕ}
    (h1 : fcancel a b c d e i = fcancel a b c d e j)
    (h2 : fcancel a b c d e i = fcancel a b c d e k) :
    (fcancel a b c d e i : ℤ) ∣ ((j:ℤ)-i) * ((k:ℤ)-i) * ((k:ℤ)-j) := by
  apply Conjectures.QuadraticPrimes.FiLemmaGDeterminantAndLp.2.2.1 a b c d e _ _ _ _ f.primitive
  intro x hx
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl|rfl|rfl
  · exact ⟨Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _⟩
  · rw [h1]; exact ⟨Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _⟩
  · rw [h2]; exact ⟨Int.gcd_dvd_left _ _,Int.gcd_dvd_right _ _⟩

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ}

lemma FiveRange.wide_triple (h : FiveRange B R Δ F Z H) (S : Finset ℕ)
    (hc : (H : ℝ) < 2 * (S.card : ℝ) * F^2) :
    ∃ i ∈ S, ∃ j ∈ S, ∃ k ∈ S,
     H ≤ |(i:ℝ)-j| * F^4 ∧ H ≤ |(i:ℝ)-k| * F^4 ∧ H ≤ |(j:ℝ)-k| * F^4 := by
  obtain ⟨hf,_,_,hh,_,_⟩ := h.ones
  have ht := (pow_le_pow_right₀ hf (by decide : 3 ≤ 5)).trans h.length
  have hd : 1 ≤ (H:ℝ)/F^3 := (one_le_div (by positivity)).mpr ht
  let D := ⌊(H:ℝ)/F^3⌋₊
  have hp : 0 < D := Nat.floor_pos.mpr hd
  have hD : (D:ℝ)*F^3 ≤ H := (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hs : 2 * D < S.card := by
    by_contra! hv
    have hv' : (S.card:ℝ) ≤ 2*D := by exact_mod_cast hv
    refine hc.not_ge (le_trans ?_ hD)
    calc
      _ ≤ 2 * (2*(D:ℝ))*F^2 := by gcongr
      _ = D*(4*F^2) := by ring
      _ ≤ (D:ℝ)*F^3 := by rw [pow_succ' F 2]; gcongr; linarith [h.base]
  have hcell : ∃ d ∈ range D, 2 < (S.filter fun i => i % D = d).card := by
    by_contra! hv
    have hm : Set.MapsTo (fun i => i % D) S (range D) := fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
    have hb := sum_le_sum hv
    rw [← card_eq_sum_card_fiberwise hm, sum_const, card_range, smul_eq_mul, mul_comm] at hb
    exact hs.not_ge hb
  obtain ⟨d,_,hv⟩ := hcell
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp hv
  have h1 : H ≤ (D:ℝ) * F^4 := by
    have h2 : (H:ℝ) ≤ 2*D*F^3 := (div_le_iff₀ (by positivity)).mp (five_floor_aux hd)
    exact h2.trans (by rw [pow_succ' F 3, mul_comm 2, mul_assoc]; gcongr; linarith [h.base])
  have hw (x y : ℕ) (hx : x % D = d) (hy : y % D = d) (hne : x ≠ y) :
      H ≤ |(x:ℝ)-y| *F^4 := by
    have hne' : (x:ℤ) ≠ y := by exact_mod_cast hne
    have hv : (D:ℤ) ∣ (x:ℤ)-y := Int.modEq_iff_dvd.mp
      (Int.natCast_modEq_iff.mpr (show Nat.ModEq D y x from hy.trans hx.symm))
    have he : (D:ℝ) ≤ |(x:ℝ)-y| := by
      exact_mod_cast Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr hne')) ((dvd_abs _ _).mpr hv)
    exact h1.trans (by gcongr)
  obtain ⟨hi,h1⟩ := mem_filter.mp hi
  obtain ⟨hj,h2⟩ := mem_filter.mp hj
  obtain ⟨hk,h3⟩ := mem_filter.mp hk
  exact ⟨i,hi,j,hj,k,hk,hw i j h1 h2 hij,hw i k h1 h3 hik,hw j k h2 h3 hjk⟩

lemma five_lead_bound {X Y T a b c H E F : ℝ} (h0 : 0 < H) (_hf : 0 ≤ F)
    (hx : X ∈ Set.Icc 0 H) (hy : Y ∈ Set.Icc 0 H) (ht : T ∈ Set.Icc 0 H)
    (hxy : H ≤ |X-Y| *F^4) (hxt : H ≤ |X-T| *F^4) (hyt : H ≤ |Y-T| *F^4)
    (h1 : |a*X^2 + b*X + c| ≤ E) (h2 : |a*Y^2 + b*Y + c| ≤ E)
    (h3 : |a*T^2 + b*T + c| ≤ E) : |a| * H^2 ≤ 3 * E * F^12 := by
  have he := (abs_nonneg _).trans h1
  have hterm {x y z : ℝ} (hb : |a*x^2+b*x+c| ≤ E)
      (hy : y ∈ Set.Icc 0 H) (hz : z ∈ Set.Icc 0 H) :
      |(a*x^2+b*x+c)*(y-z)| ≤ E*H := by
    rw [abs_mul]
    exact mul_le_mul hb (abs_le.mpr ⟨by linarith [hy.1,hz.2],by linarith [hy.2,hz.1]⟩) (abs_nonneg _) he
  have hsum : |a| * (|X-Y| *|X-T| *|Y-T|) ≤ 3*E*H := by
    rw [← abs_mul, ← abs_mul, ← abs_mul, show a*((X-Y)*(X-T)*(Y-T)) =
      (a*X^2+b*X+c)*(Y-T)+(a*Y^2+b*Y+c)*(T-X)+(a*T^2+b*T+c)*(X-Y) by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) (hterm h3 hx hy)).trans ?_)
    linarith only [hterm h1 hy ht,hterm h2 ht hx]
  apply (mul_le_mul_iff_left₀ h0).mp
  calc
    _ = |a| *(H*H*H) := by ring
    _ ≤ |a| *(|X-Y| *F^4*(|X-T| *F^4)*(|Y-T| *F^4)) := by gcongr
    _ = |a| *(|X-Y| *|X-T| *|Y-T|)*F^12 := by ring
    _ ≤ 3*E*H*F^12 := by gcongr
    _ = _ := by ring

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ}

/- An affine slope approximation shares its denominator with the label of a
   selected point. A strong approximation instead has a small absolute
   denominator independent of the selected point. -/
def fiveAffine (F Δ l : ℝ) (r : ℚ) := ∃ k : ℕ, 0 < k ∧ (k:ℝ) ≤ F^5 ∧ ∃ p : ℤ,
  |l - p / ((r.den:ℝ)*k)| ≤ 2*Δ

def fiveUpper (F : ℝ) (H : ℕ) := F^21 * (H:ℝ)^11
def fiveError (F Δ : ℝ) (H : ℕ) := F^29 * (H:ℝ)^10 * Δ

def fiveStrong (F Δ l : ℝ) (H : ℕ) := ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ fiveUpper F H ∧
    ∃ p : ℤ, |l*m - p| ≤ fiveError F Δ H

lemma five_repeat {l t : ℝ} {i j : ℕ} {r s : ℚ}
    (hf : 1 ≤ F) (hij : i < j) (hgap : j - i ≤ ⌊F^5⌋₊) (hden : r.den = s.den)
    (hi : |(r : ℝ) - (t+l*i)| ≤ Δ) (hj : |(s : ℝ) - (t+l*j)| ≤ Δ) :
    fiveAffine F Δ l r := by
  have hd := (abs_nonneg _).trans hi
  have hg : (1:ℝ) ≤ (j:ℝ)-i := by exact_mod_cast (show (1:ℤ) ≤ (j:ℤ)-i by omega)
  have hg' : 0 < (j:ℝ)-i := by linarith
  have hr : (r.den:ℝ) * r = r.num := by exact_mod_cast Rat.den_mul_eq_num r
  have hs : (r.den:ℝ) * s = s.num := by rw [hden]; exact_mod_cast Rat.den_mul_eq_num s
  have hp := r.den_pos
  refine ⟨j-i,by omega, (Nat.cast_le.mpr hgap).trans (Nat.floor_le (by positivity)),s.num-r.num,?_⟩
  rw [Nat.cast_sub hij.le, Int.cast_sub, ← hs, ← hr, ← mul_sub,
    mul_div_mul_left _ _ (by positivity : (r.den:ℝ) ≠ 0), sub_div' hg'.ne', abs_div, abs_of_pos hg']
  apply (div_le_iff₀ hg').mpr
  have hx := (abs_sub ((r:ℝ)-(t+l*i)) ((s:ℝ)-(t+l*j))).trans (add_le_add hi hj)
  rw [show l*((j:ℝ)-i) - (s-r) = ((r:ℝ)-(t+l*i)) - ((s:ℝ)-(t+l*j)) by ring]
  exact hx.trans (by nlinarith)

variable {S : Finset ℕ} {y : ℕ → ℚ} {a b c d e : ℤ}

lemma FiveFit.few_roots (f : FiveFit S y R a b c d e) :
    (S.filter fun i => fq d e i = 0).card ≤ 2 := by
  by_contra! h
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := two_lt_card.mp h
  have hz (x : ℕ) (hx : x ∈ S.filter fun i => fq d e i = 0) : fcancel a b c d e x = 0 := by
    obtain ⟨hx,h0⟩ := mem_filter.mp hx
    have he : fq d e x * (y x).num = fp a b c x * (y x).den := f.relation x hx
    have hp := (y x).den_pos
    rw [h0, zero_mul] at he
    have h' := (mul_eq_zero.mp he.symm).resolve_right (by positivity)
    simp [fcancel,h0,h']
  have he := f.triple_dvd ((hz i hi).trans (hz j hj).symm) ((hz i hi).trans (hz k hk).symm)
  rw [hz i hi,Nat.cast_zero,zero_dvd_iff] at he
  exact (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hij.symm))
    (sub_ne_zero.mpr (by exact_mod_cast hik.symm))) (sub_ne_zero.mpr (by exact_mod_cast hjk.symm))) he

lemma FiveFit.common (h : FiveRange B R Δ F Z H) (f : FiveFit S y R a b c d e)
    (ht : fres a b c d e = 0) :
    ∃ n : ℕ, 0 < n ∧ (n:ℝ) ≤ R^1000 ∧ ∀ i ∈ S, fq d e i ≠ 0 → (y i).den ∣ n := by
  have hr := h.ones.2.2.2.2.1
  obtain ⟨_,_,_,hd,he⟩ := f.coeff
  by_cases hd0 : d = 0
  · by_cases he0 : e = 0
    · exact ⟨1,by decide,by simpa using (one_le_pow₀ (n:=1000) hr),
        fun i _ hi => False.elim (hi (by simp [fq,hd0,he0]))⟩
    refine ⟨e.natAbs, Int.natAbs_pos.mpr he0, ?_, fun i hi _ => ?_⟩
    · rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
      exact he.trans (pow_le_pow_right₀ hr (by decide))
    · have hy := (five_den_aux _ (f.relation i hi)).1
      simpa [hd0] using hy
  refine ⟨(d^2).natAbs, Int.natAbs_pos.mpr (by positivity), ?_, fun i hi hn => ?_⟩
  · rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, Int.cast_pow, abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hd 2).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ hr (by decide))
  · have herr := five_res_id a b c d e i
    have heq : fq d e i * (y i).num = fp a b c i * (y i).den := f.relation i hi
    rw [ht, sub_eq_zero] at herr
    apply (five_den_aux _ (P := a*d*(i:ℤ)+(b*d-a*e)) _).1
    apply mul_left_cancel₀ hn
    rw [mul_left_comm, heq, ← mul_assoc, herr]
    ring

lemma FiveFit.affine_few (h : FiveRange B R Δ F Z H) (f : FiveFit S y R a b c d e)
    {l t : ℝ} (hs : ∀ j ∈ S, j ≤ H) (hy : ∀ j ∈ S, |(y j : ℝ) - (t + l*j)| ≤ Δ)
    (ht : fres a b c d e = 0) (hb : ∀ j ∈ S, ¬ fiveAffine F Δ l (y j)) :
    (S.card:ℝ) * F^2 ≤ H := by
  obtain ⟨n,hn,hn',hd⟩ := f.common h ht
  let T := S.filter fun i => fq d e i ≠ 0
  have hin : T ⊆ S := filter_subset _ _
  have hv : 100 * (T.card:ℝ) * F^2 ≤ H := by
    apply five_few_labels h T (fun i => (y i).den) (fun i hi => hs i (hin hi)) hn hn'
      (fun i hi => hd _ (hin hi) (mem_filter.mp hi).2)
    intro i hi j hj k _ hij _ _ he _ hgap _ _
    have hgap' := abs_le.mp hgap
    rcases lt_or_gt_of_ne hij with h1|h1
    · exact hb i (hin hi) (five_repeat h.ones.1 h1 (by omega) he (hy i (hin hi)) (hy j (hin hj)))
    · exact hb j (hin hj) (five_repeat h.ones.1 h1 (by omega) he.symm (hy j (hin hj)) (hy i (hin hi)))
  have hm : S.card ≤ T.card + 2 := by
    have hc := card_filter_add_card_filter_not (s:=S) (fun i => fq d e i = 0)
    have hd := f.few_roots
    change S.card ≤ (S.filter fun i => ¬fq d e i = 0).card + 2
    omega
  have hc : (S.card:ℝ) ≤ T.card + 2 := by exact_mod_cast hm
  have hf := h.ones.1
  have ht : 100*F^2 ≤ H := by
    refine le_trans ?_ h.length
    refine le_trans ?_ (pow_le_pow_right₀ hf (by decide : 3 ≤ 5))
    rw [pow_succ' F 2]; gcongr; linarith [h.base]
  linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg F), hv,ht,Nat.cast_nonneg (α:=ℝ) H]

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ} {S : Finset ℕ} {y : ℕ → ℚ} {a b c d e : ℤ}

lemma FiveFit.large_few (h : FiveRange B R Δ F Z H) (f : FiveFit S y R a b c d e)
    (hs : ∀ j ∈ S, j ≤ H) (ht : fres a b c d e ≠ 0) :
    100 * ((S.filter fun i => F^15 < (fcancel a b c d e i : ℝ)).card : ℝ) * F^2 ≤ H := by
  have hf := h.ones.1
  apply five_few_labels h _ (fcancel a b c d e) (fun i hi => hs i (mem_filter.mp hi).1)
    (Int.natAbs_pos.mpr ht) (f.res_small h) (fun i _ => five_res_divides _ _ _ _ _ _)
  intro i hi j hj k hk hij hik hjk hx hy hij' hik' hjk'
  have hn : 0 < |((j:ℤ)-i)*((k:ℤ)-i)*((k:ℤ)-j)| := abs_pos.mpr (mul_ne_zero
    (mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hij.symm)) (sub_ne_zero.mpr (by exact_mod_cast hik.symm)))
    (sub_ne_zero.mpr (by exact_mod_cast hjk.symm)))
  have hle := Int.le_of_dvd hn ((dvd_abs _ _).mpr (f.triple_dvd hx hy))
  rw [abs_mul,abs_mul, abs_sub_comm (j:ℤ) i, abs_sub_comm (k:ℤ) i, abs_sub_comm (k:ℤ) j] at hle
  have hcast : (fcancel a b c d e i : ℝ) ≤ (⌊F^5⌋₊ : ℝ)*(⌊F^5⌋₊ : ℝ)*(⌊F^5⌋₊ : ℝ) := by
    exact_mod_cast hle.trans (mul_le_mul (mul_le_mul hij' hik' (abs_nonneg _) (by positivity)) hjk'
      (abs_nonneg _) (by positivity))
  have hg := Nat.floor_le (by positivity : 0 ≤ F^5)
  refine (mem_filter.mp hi).2.not_ge (hcast.trans ?_)
  calc
    _ ≤ F^5 * F^5 * F^5 := by gcongr
    _ = F^15 := by ring

lemma FiveFit.point_estimate (h : FiveRange B R Δ F Z H) (f : FiveFit S y R a b c d e)
    {l t : ℝ} {i : ℕ} (hi : i ∈ S) (hr : ((y i).den:ℝ) ≤ R)
    (hy : |(y i : ℝ) - (t+l*i)| ≤ Δ) (hv : (fcancel a b c d e i:ℝ) ≤ F^15) :
    |(d:ℝ)*i+e| ≤ R*F^15 ∧
    |((a:ℝ)-l*d)*(i:ℝ)^2+((b:ℝ)-t*d-l*e)*i+((c:ℝ)-t*e)| ≤ (R*F^15)*Δ := by
  have hf := h.ones.1
  have hp := h.ones.2.2.2.2.1
  have hn := (y i).den_pos
  have rel : ((d:ℝ)*i+e) * (y i).num = ((a:ℝ)*(i:ℝ)^2+b*i+c)*(y i).den := by
    exact_mod_cast f.relation i hi
  have hy' : ((y i).den : ℝ) * (y i) = (y i).num := by exact_mod_cast Rat.den_mul_eq_num (y i)
  have he : ((d:ℝ)*i+e) * (y i) = (a:ℝ)*(i:ℝ)^2+b*i+c := by
    apply mul_right_cancel₀ (by positivity : ((y i).den:ℝ) ≠ 0)
    rw [mul_assoc, mul_comm (y i:ℝ), hy',rel]
  have hq : |(d:ℝ)*i+e| ≤ R*F^15 := by
    have hd : ((fq d e i).natAbs:ℝ) ≤ ((y i).den:ℝ) * (fcancel a b c d e i : ℝ) := by
      exact_mod_cast (five_den_aux _ (f.relation i hi)).2
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,fq] at hd
    push_cast at hd
    exact hd.trans (by gcongr)
  refine ⟨hq,?_⟩
  rw [show ((a:ℝ)-l*d)*(i:ℝ)^2+((b:ℝ)-t*d-l*e)*i+((c:ℝ)-t*e) =
    ((d:ℝ)*i+e)*((y i:ℝ)-(t+l*i)) by rw [mul_sub,he]; ring, abs_mul]
  exact mul_le_mul hq hy (abs_nonneg _) (by positivity)

set_option maxRecDepth 4096 in
lemma FiveRange.error_lt (h : FiveRange B R Δ F Z H) : fiveError F Δ H < 1 := by
  obtain ⟨hf,_,_,hh,_,_⟩ := h.ones
  have hd := h.width
  unfold fiveError
  exact lt_of_le_of_lt (by gcongr <;> norm_num) h.thin

lemma five_strong_bounds (h : FiveRange B R Δ F Z H) {t : ℝ}
    (hres : fres a b c d e ≠ 0)
    (hd : |(d:ℝ)| * H ≤ 2*(R*F^15)*F^4)
    (herr : |(a:ℝ) - t*d| * (H:ℝ)^2 ≤ 3*(R*F^15*Δ)*F^12) : fiveStrong F Δ t H := by
  obtain ⟨hf,_,_,hh,hr,_⟩ := h.ones
  have hw := h.width
  have hco : (12288:ℝ) ≤ F^2 :=
    (by norm_num : (12288:ℝ) ≤ 1000000).trans (h.base.trans (le_self_pow₀ hf (by decide)))
  have hm : |(d:ℝ)| ≤ fiveUpper F H := by
    apply (mul_le_mul_iff_left₀ (show (0:ℝ) < H by positivity)).mp
    refine hd.trans ?_
    calc
      _ ≤ 2*((2*(H:ℝ))^12*F^15)*F^4 := by gcongr; exact h.upper
      _ = 8192 * F^19 * (H:ℝ)^12 := by ring
      _ ≤ F^2 * F^19 * (H:ℝ)^12 := by gcongr; linarith
      _ = _ := by unfold fiveUpper; ring
  have hv : |(a:ℝ) - t*d| ≤ fiveError F Δ H := by
    apply (mul_le_mul_iff_left₀ (show 0 < (H:ℝ)^2 by positivity)).mp
    refine herr.trans ?_
    calc
      _ ≤ 3*((2*(H:ℝ))^12*F^15*Δ)*F^12 := by gcongr; exact h.upper
      _ = 12288 * F^27 * (H:ℝ)^12 * Δ := by ring
      _ ≤ F^2 * F^27 * (H:ℝ)^12 * Δ := by gcongr
      _ = _ := by unfold fiveError; ring
  have hn : d ≠ 0 := by
    intro hd0
    have ha : a = 0 := by
      apply Int.abs_lt_one_iff.mp
      have hx := hv.trans_lt h.error_lt
      rw [hd0,Int.cast_zero,mul_zero,sub_zero] at hx
      exact_mod_cast hx
    exact hres (by simp [fres,ha,hd0])
  refine ⟨d.natAbs, Int.natAbs_pos.mpr hn, ?_, ?_⟩
  · rwa [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
  · rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]
    rcases lt_or_gt_of_ne hn with hl|hl
    · refine ⟨-a,?_⟩
      rw [abs_of_neg (by exact_mod_cast hl : (d:ℝ)<0), Int.cast_neg, mul_neg,neg_sub_neg]
      exact hv
    · exact ⟨a, by rw [abs_of_pos (by exact_mod_cast hl : (0:ℝ)<d),abs_sub_comm]; exact hv⟩

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ} {S : Finset ℕ} {y : ℕ → ℚ} {a b c d e : ℤ}

set_option maxHeartbeats 900000 in
lemma five_bad_nat (h : FiveRange B R Δ F Z H) {l t : ℝ}
    (hs : ∀ j ∈ S, j ≤ H) (hb : ∀ j ∈ S, |(y j : ℝ)| ≤ R^2)
    (hr : ∀ j ∈ S, ((y j).den : ℝ) ≤ R) (hy : ∀ j ∈ S, |(y j : ℝ) - (t + l*j)| ≤ Δ)
    (hbad : ∀ j ∈ S, ¬ (fiveAffine F Δ l (y j) ∨ fiveStrong F Δ l H)) :
    (S.card:ℝ)*F^2 ≤ H := by
  obtain ⟨a,b,c,d,e,f⟩ := five_fit h S y hs hb hr hy
  by_cases ht : fres a b c d e = 0
  · exact f.affine_few h hs hy ht (fun i hi h1 => hbad i hi (Or.inl h1))
  by_contra! hbig
  let T := S.filter fun i => ¬ F^15 < (fcancel a b c d e i : ℝ)
  have hc : (H:ℝ) < 2 * (T.card:ℝ)*F^2 := by
    have h1 := f.large_few h hs ht
    have hc : ((S.filter fun i => F^15 < (fcancel a b c d e i : ℝ)).card:ℝ) + T.card = S.card := by
      rw [← Nat.cast_add]
      exact congrArg (fun n : ℕ => (n:ℝ)) (card_filter_add_card_filter_not (s:=S) (fun i => F^15 < (fcancel a b c d e i : ℝ)))
    linarith only [h1,hbig,congrArg (fun t : ℝ => t*F^2) hc,
      Nat.cast_nonneg (α:=ℝ) H]
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := h.wide_triple T hc
  obtain ⟨hf,_,_,hh,_,_⟩ := h.ones
  have hT : T ⊆ S := filter_subset _ _
  have hX (n : ℕ) (hn : n ∈ T) : (n:ℝ) ∈ Set.Icc 0 (H:ℝ) :=
    ⟨by positivity, Nat.cast_le.mpr (hs n (hT hn))⟩
  have he (n : ℕ) (hn : n ∈ T) :=
    f.point_estimate h (hT hn) (hr n (hT hn)) (hy n (hT hn)) (not_lt.mp (mem_filter.mp hn).2)
  apply hbad i (hT hi)
  right
  apply five_strong_bounds h ht
  · have hx := (abs_sub _ _).trans (add_le_add (he i hi).1 (he j hj).1)
    rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, ← two_mul] at hx
    exact (mul_le_mul_of_nonneg_left hij (abs_nonneg (d:ℝ))).trans (by
      rw [← mul_assoc]
      gcongr)
  · exact five_lead_bound (by positivity) (by positivity) (hX i hi) (hX j hj) (hX k hk)
      hij hik hjk (he i hi).2 (he j hj).2 (he k hk).2

lemma five_bad_segment {ι : Type*} (h : FiveRange B R Δ F Z H)
    (T : Finset ι) (x : ι → ℤ) (r : ι → ℚ) {l t : ℝ}
    (hi : Set.InjOn x T) (hg : ∀ i ∈ T, ∀ j ∈ T, |x i - x j| ≤ (H:ℤ))
    (hb : ∀ j ∈ T, |(r j : ℝ)| ≤ R^2)
    (hr : ∀ j ∈ T, ((r j).den : ℝ) ≤ R) (hy : ∀ j ∈ T, |(r j : ℝ) - (t + l*x j)| ≤ Δ)
    (hbad : ∀ j ∈ T, ¬ (fiveAffine F Δ l (r j) ∨ fiveStrong F Δ l H)) :
    (T.card:ℝ)*F^2 ≤ H := by
  classical
  rcases T.eq_empty_or_nonempty with he|⟨k,hk⟩
  · simp [he]
  obtain ⟨m,hm,hmin⟩ := exists_min_image T x ⟨k,hk⟩
  let g := fun i => (x i - x m).toNat
  have hg' (i : ι) (hi : i ∈ T) : (g i:ℤ) = x i - x m :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (hmin i hi))
  have hginj : Set.InjOn g T := by
    intro i h₁ j h₂ he
    exact hi h₁ h₂ (sub_left_inj.mp ((hg' i h₁).symm.trans ((congrArg Int.ofNat he).trans (hg' j h₂))))
  let U := T.image g
  let _ : Nonempty ι := ⟨k⟩
  choose! f hf using fun n (hn : n ∈ U) => mem_image.mp hn
  have hS (n : ℕ) (hn : n ∈ U) : n ≤ H := by
    have h1 := hg' _ (hf n hn).1
    rw [(hf n hn).2] at h1
    have h2 := (le_abs_self _).trans (hg _ (hf n hn).1 m hm)
    omega
  rw [← card_image_of_injOn hginj]
  apply five_bad_nat h (y:=fun n => r (f n)) (t:= t + l*x m) (l:=l) hS
    (fun n hn => hb _ (hf n hn).1) (fun n hn => hr _ (hf n hn).1) _
    (fun n hn => hbad _ (hf n hn).1)
  intro n hn
  have h1 := hg' _ (hf n hn).1
  rw [(hf n hn).2] at h1
  have h2 : (n:ℝ) = (x (f n):ℝ)-x m := by exact_mod_cast h1
  rw [h2,show t+l*x m + l*((x (f n):ℝ)-x m) = t+l*x (f n) by ring]
  exact hy _ (hf n hn).1

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux

namespace Conjectures.Goldbach.Ogp12FactorWeighted_aux

open Finset
open scoped Classical
noncomputable section

variable {B R Δ F Z : ℝ} {H : ℕ}

def fiveDot (z : ℤ × ℤ) (t : ℝ × ℝ) : ℝ := z.1 * t.1 + z.2 * t.2

def fiveDirs : Fin 5 → ℤ × ℤ := ![(1,0),(0,1),(1,1),(1,2),(1,3)]

def fiveSlope (i : Fin 5) (t : ℝ × ℝ) := fiveDot (fiveDirs i) t

def fiveX (i : Fin 5) (z : ℤ × ℤ) := if i=1 then z.2 else z.1

def fiveY (i : Fin 5) (z : ℤ × ℤ) := if i=1 then z.1 else z.2 - (fiveDirs i).2 * z.1

def fiveIntercept (i : Fin 5) (t : ℝ × ℝ) (k : ℤ) := if i=1 then k*t.1 else k*t.2

lemma five_dot_decomp (i : Fin 5) (z : ℤ × ℤ) (t : ℝ × ℝ) :
    fiveDot z t = fiveIntercept i t (fiveY i z) + fiveSlope i t * fiveX i z := by
  fin_cases i <;> norm_num [fiveIntercept,fiveY,fiveX,fiveSlope,fiveDot,fiveDirs] <;> ring

lemma five_coord_inj (i : Fin 5) {z w : ℤ × ℤ} (hx : fiveX i z = fiveX i w)
    (hy : fiveY i z = fiveY i w) : z = w := by
  by_cases he : i=1
  · simpa [fiveX,fiveY,he,Prod.ext_iff] using And.intro hy hx
  · simp only [fiveX, fiveY, ite_eq_right he] at hx hy
    rw [hx] at hy
    exact Prod.ext hx (sub_left_inj.mp hy)

lemma five_coord_size (i : Fin 5) (z : ℤ × ℤ)
    (hz : |(z.1:ℝ)| ≤ B ∧ |(z.2:ℝ)| ≤ B) :
    |fiveX i z| ≤ (⌊B⌋₊:ℤ) ∧ |fiveY i z| ≤ (⌊4*B⌋₊:ℤ) := by
  have h₀ : 0 ≤ B := (abs_nonneg _).trans hz.1
  have hbound {x : ℤ} {A : ℝ} (hx : |(x : ℝ)| ≤ A) : |x| ≤ (⌊A⌋₊:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast Nat.le_floor (by simpa using hx : (x.natAbs : ℝ) ≤ A)
  obtain ⟨hx,hy⟩ := hz
  by_cases he : i=1
  · rw [fiveX,fiveY,ite_eq_left he,ite_eq_left he]
    exact ⟨hbound hy,hbound (hx.trans (by linarith))⟩
  · rw [fiveX,fiveY,ite_eq_right he,ite_eq_right he]
    refine ⟨hbound hx, hbound ?_⟩
    rw [Int.cast_sub, Int.cast_mul]
    have hk : |((fiveDirs i).2:ℝ)| ≤ 3 := by fin_cases i <;> norm_num [fiveDirs]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact (add_le_add hy (mul_le_mul hk hx (abs_nonneg _) (by norm_num))).trans_eq (by ring)

lemma FiveRange.row_space (h : FiveRange B R Δ F Z H) :
    (((2*⌊B⌋₊/H+1) * (2*⌊4*B⌋₊+1) : ℕ) : ℝ) * H ≤ 27 * B^2 := by
  obtain ⟨_,_,_,hh,_,hb⟩ := h.ones
  rw [Nat.cast_mul, mul_right_comm]
  have h₁ : ((2*⌊B⌋₊/H+1 : ℕ) : ℝ) * H ≤ 3 * B := by
    have ht : (((2*⌊B⌋₊/H:ℕ):ℝ)*H) ≤ 2 * (⌊B⌋₊:ℝ) := by
      exact_mod_cast Nat.div_mul_le_self (2*⌊B⌋₊) H
    rw [Nat.cast_add,Nat.cast_one]
    linarith [h.side, Nat.floor_le (show 0 ≤ B by linarith)]
  have h₂ : ((2*⌊4*B⌋₊+1:ℕ):ℝ) ≤ 9*B := by
    push_cast
    linarith [Nat.floor_le (show 0 ≤ 4*B by positivity)]
  exact (mul_le_mul h₁ h₂ (by positivity) (by positivity)).trans_eq (by ring)

variable {S : Finset (ℤ × ℤ)} {r : ℤ × ℤ → ℚ} {t : ℝ × ℝ}

lemma five_bad_rows (h : FiveRange B R Δ F Z H) (i : Fin 5)
    (hs : ∀ w ∈ S, |(w.1:ℝ)| ≤ B ∧ |(w.2:ℝ)| ≤ B)
    (hb : ∀ w ∈ S, |(r w : ℝ)| ≤ R^2)
    (hr : ∀ w ∈ S, ((r w).den : ℝ) ≤ R) (hy : ∀ w ∈ S, |(r w : ℝ) - fiveDot w t| ≤ Δ)
    (hbad : ∀ w ∈ S, ¬ (fiveAffine F Δ (fiveSlope i t) (r w) ∨ fiveStrong F Δ (fiveSlope i t) H)) :
    (S.card:ℝ) * F^2 ≤ 27 * B^2 := by
  let g := fun z => ((fiveX i z + ⌊B⌋₊).toNat/H, fiveY i z)
  let T := range (2*⌊B⌋₊/H+1) ×ˢ Icc (-(⌊4*B⌋₊:ℤ)) (⌊4*B⌋₊:ℤ)
  have hp : 0 < H := Nat.one_le_cast.mp h.ones.2.2.2.1
  have hm : Set.MapsTo g S T := by
    intro w hw
    obtain ⟨hx,hy⟩ := five_coord_size i w (hs w hw)
    have he := abs_le.mp hx
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega))),
      mem_Icc.mpr (abs_le.mp hy)⟩
  have hcard : T.card = (2*⌊B⌋₊/H+1) * (2*⌊4*B⌋₊+1) := by
    unfold T
    rw [card_product,card_range,Int.card_Icc]
    congr 1; omega
  refine le_trans (b := (T.card:ℝ) * H) ?_ (by rw [hcard]; exact h.row_space)
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum, sum_mul, ← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun a _ => ?_
  let U := S.filter fun w => g w = a
  have hU : U ⊆ S := filter_subset _ _
  have hg (w) (hw : w ∈ U) : g w = a := (mem_filter.mp hw).2
  have hY (w) (hw : w ∈ U) : fiveY i w = a.2 := congrArg Prod.snd (hg w hw)
  apply five_bad_segment h U (fiveX i) r (l:=fiveSlope i t) (t:=fiveIntercept i t a.2)
    _ _ (fun w hw => hb w (hU hw)) (fun w hw => hr w (hU hw)) _ (fun w hw => hbad w (hU hw))
  · intro w hw v hv he
    exact five_coord_inj i he ((hY w hw).trans (hY v hv).symm)
  · intro w hw v hv
    have h1 := abs_le.mp (five_coord_size i w (hs w (hU hw))).1
    have h2 := abs_le.mp (five_coord_size i v (hs v (hU hv))).1
    have h3 := five_close_cell hp (show (fiveX i w + ⌊B⌋₊).toNat / H = (fiveX i v + ⌊B⌋₊).toNat / H
      from congrArg Prod.fst ((hg w hw).trans (hg v hv).symm))
    have h4 := abs_le.mp h3
    rw [abs_le]; omega
  · intro w hw
    rw [← hY w hw, ← five_dot_decomp]
    exact hy _ (hU hw)

/- Remove the union of all five exceptional sets. The common surviving
   point gives the same label in all affine approximations. -/
lemma five_meet (h : FiveRange B R Δ F Z H)
    (hs : ∀ w ∈ S, |(w.1:ℝ)| ≤ B ∧ |(w.2:ℝ)| ≤ B)
    (hb : ∀ w ∈ S, |(r w : ℝ)| ≤ R^2)
    (hr : ∀ w ∈ S, ((r w).den : ℝ) ≤ R) (hy : ∀ w ∈ S, |(r w : ℝ) - fiveDot w t| ≤ Δ)
    (hc : B^2/Z < S.card) :
    ∃ w ∈ S, ∀ i : Fin 5, fiveAffine F Δ (fiveSlope i t) (r w) ∨ fiveStrong F Δ (fiveSlope i t) H := by
  let bad := fun i => S.filter fun w =>
    ¬ (fiveAffine F Δ (fiveSlope i t) (r w) ∨ fiveStrong F Δ (fiveSlope i t) H)
  by_contra! hn
  have hsub : S ⊆ univ.biUnion bad := by
    intro w hw
    obtain ⟨i,hi⟩ := hn w hw
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨hw, not_or.mpr hi⟩⟩
  have hsmall : (S.card:ℝ)*F^2 ≤ ∑ _ : Fin 5, 27 * B^2 := by
    have hsize := (card_le_card hsub).trans (card_biUnion_le (s:=univ) (t:=bad))
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hsize) (sq_nonneg F)).trans ?_
    rw [Nat.cast_sum, sum_mul]
    refine sum_le_sum fun i _ => ?_
    have hle : bad i ⊆ S := filter_subset _ _
    exact five_bad_rows (t:=t) (r:=r) h i (fun w hw => hs w (hle hw)) (fun w hw => hb w (hle hw))
      (fun w hw => hr w (hle hw)) (fun w hw => hy w (hle hw)) (fun _ hw => (mem_filter.mp hw).2)
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hsmall
  have hz := h.saving
  have hf := h.ones.1
  have hb' := (div_lt_iff₀ (by positivity : 0 < Z)).mp hc
  apply hsmall.not_gt
  push_cast
  have hle : (135:ℝ)*Z ≤ F*F := mul_le_mul (by linarith [h.base]) h.small (by positivity) (by positivity)
  linarith only [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α:=ℝ) S.card), hb']

end
end Conjectures.Goldbach.Ogp12FactorWeighted_aux
