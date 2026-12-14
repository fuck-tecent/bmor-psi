import Mathlib
import Conjectures.Goldbach.VdpMissingDigitAndSparseCor
namespace VDPH
open Finset DigitsV
noncomputable section

def hist {b n : ℕ} (w : W b n) (d : Fin b) : ℕ := (univ.filter fun j => w j = d).card

def layer {b : ℕ} (n : ℕ) (cnt : Fin b → ℕ) := univ.filter (fun w : W b n => hist w = cnt)

def freq {b : ℕ} (n : ℕ) (cnt : Fin b → ℕ) (d : Fin b) := (cnt d:ℝ) / n

private lemma mode_prod {b n : ℕ} {M : Type*} [CommMonoid M]
    (p : Fin b → M) (w : W b n) :
    ∏ i, p (w i) = ∏ d, p d ^ hist w d := by
  simpa only [prod_const, hist] using (prod_fiberwise' univ w p).symm

-- 逐词展开与多项式定理给出同一单项式的系数。
open MvPolynomial in
private lemma mode_card {b n : ℕ} (cnt : Fin b → ℕ) (hc : ∑ d, cnt d = n) :
    (layer n cnt).card = Nat.multinomial univ cnt := by
  classical
  let a : Fin b →₀ ℕ := Finsupp.indicator univ (fun d _ => cnt d)
  have ha : (a : Fin b → ℕ) = cnt := by
    funext d
    exact Finsupp.indicator_of_mem (mem_univ d) _
  have hs : a.sum (fun _ m => m) = n := by
    rw [Finsupp.sum_of_support_subset a (subset_univ _) _ (by simp)]
    exact ha ▸ hc
  have h := coeff_sum_X_pow_of_fintype (R := ℕ) a n
  rw [ite_eq_left hs, Finsupp.multinomial_eq_of_support_subset (subset_univ _),
    ha, Nat.cast_id, Fintype.sum_pow, coeff_sum] at h
  rw [← h]
  refine (show (layer n cnt).card = ∑ w : W b n, if hist w = cnt then 1 else 0 by
    simp [layer]).trans ?_
  refine sum_congr rfl fun w _ => ?_
  rw [mode_prod (fun i => (X i : MvPolynomial (Fin b) ℕ)) w, coeff_prod_X_pow]
  have he : a = Finsupp.indicator univ (fun i _ => hist w i) ↔ hist w = cnt := by
    constructor
    · intro e
      rw [← ha, e]
      funext i
      exact (Finsupp.indicator_of_mem (mem_univ i) (fun i _ => hist w i)).symm
    · intro e
      rw [e]
  simp only [he]

open scoped Nat

-- 交叉相乘比较 c^k / k! 和 c^c / c!，允许 c = 0。
private lemma mode_factor (c k : ℕ) :
    c ! * c ^ k ≤ k ! * c ^ c := by
  rcases le_total c k with h | h
  · calc
      c ! * c ^ k = (c ! * c ^ (k - c)) * c ^ c := by
        rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]
      _ ≤ k ! * c ^ c := Nat.mul_le_mul_right _ (Nat.factorial_mul_pow_sub_le_factorial h)
  · have he := Nat.factorial_mul_descFactorial (Nat.sub_le c k)
    rw [Nat.sub_sub_self h] at he
    calc
      c ! * c ^ k = (k ! * c.descFactorial (c - k)) * c ^ k := by rw [he]
      _ ≤ (k ! * c ^ (c - k)) * c ^ k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _))
      _ = k ! * c ^ c := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel h]

private lemma mode_term {b n : ℕ} (cnt k : Fin b → ℕ)
    (hc : ∑ d, cnt d = n) (hk : ∑ d, k d = n) :
    Nat.multinomial univ k * ∏ d, cnt d ^ k d ≤
      Nat.multinomial univ cnt * ∏ d, cnt d ^ cnt d := by
  have h := prod_le_prod (s := univ) (fun d _ => mode_factor (cnt d) (k d))
  rw [prod_mul_distrib, prod_mul_distrib] at h
  have e : (∏ d, (cnt d)!) * Nat.multinomial univ cnt =
      (∏ d, (k d)!) * Nat.multinomial univ k := by
    rw [Nat.multinomial_spec, Nat.multinomial_spec, hc, hk]
  apply Nat.le_of_mul_le_mul_left _ (Nat.prod_factorial_pos univ cnt)
  rw [← mul_assoc, ← mul_assoc, e, mul_right_comm _ (Nat.multinomial univ k),
    mul_right_comm _ (Nat.multinomial univ k)]
  exact Nat.mul_le_mul_right _ h

-- 每个多项式展开项都不超过 cnt 对应的项，项数至多为 (n+1)^b。
private lemma mode_bound {b n : ℕ} (cnt : Fin b → ℕ) (hc : ∑ d, cnt d = n) :
    n ^ n ≤ (n + 1) ^ b * (Nat.multinomial univ cnt * ∏ d, cnt d ^ cnt d) := by
  have hsub : piAntidiag (univ : Finset (Fin b)) n ⊆
      Fintype.piFinset (fun _ : Fin b => range (n + 1)) := by
    intro k hk
    refine Fintype.mem_piFinset.mpr fun d => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (mem_univ d)).trans_eq
      (mem_piAntidiag.mp hk).1
  have hcard := card_le_card hsub
  rw [Fintype.card_piFinset_const, card_range] at hcard
  calc
    n ^ n = ∑ k ∈ piAntidiag univ n, Nat.multinomial univ k * ∏ d, cnt d ^ k d := by
      simpa only [hc, Nat.cast_id] using sum_pow_eq_sum_piAntidiag univ cnt n
    _ ≤ ∑ _k ∈ piAntidiag (univ : Finset (Fin b)) n,
        Nat.multinomial univ cnt * ∏ d, cnt d ^ cnt d :=
      sum_le_sum fun k hk => mode_term cnt k hc (mem_piAntidiag.mp hk).1
    _ ≤ _ := by
      rw [sum_const, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hcard

theorem mode_mass {b n : ℕ} (hb : 2 ≤ b) (hn : 0 < n) (cnt : Fin b → ℕ)
    (hc : ∑ d, cnt d = n) :
    1 ≤ ((n : ℝ) + 1)^b * ∑ w ∈ layer n cnt, DigitsV.mass (freq n cnt) w := by
  clear hb -- 计数论证适用于任意有限字母表。
  have hw : ∀ w ∈ layer n cnt, mass (freq n cnt) w =
      (∏ d, (cnt d : ℝ) ^ cnt d) / (n : ℝ) ^ n := by
    intro w h
    have he : hist w = cnt := (mem_filter.mp h).2
    rw [mass, mode_prod (freq n cnt) w, he]
    simp only [freq, div_pow, prod_div_distrib, prod_pow_eq_pow_sum, hc]
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, mode_card cnt hc, ← mul_div_assoc,
    ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
  exact_mod_cast mode_bound cnt hc

end
end VDPH


namespace VDPH
open Finset DigitsV
noncomputable section
variable {b n : ℕ}

private lemma roots_filter {N : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N)
    {s t : ℕ} (hs : s < N) (ht : t < N) :
    (∑ j ∈ range N, (ζ^s / ζ^t)^j) = if s = t then (N : ℂ) else 0 := by
  have hn : N ≠ 0 := by omega
  have hz := hζ.ne_zero hn
  have hp : ζ^t ≠ 0 := pow_ne_zero _ hz
  split
  · rename_i he
    simp [he,div_self hp]
  · rename_i hne
    have hx : ζ^s / ζ^t ≠ 1 := fun h => hne (hζ.pow_inj hs ht ((div_eq_one_iff_eq hp).mp h))
    apply (mul_eq_zero.mp (show (∑ j ∈ range N, (ζ^s / ζ^t)^j) *
      (ζ^s / ζ^t - 1) = 0 by
        rw [geom_sum_mul,div_pow,←pow_mul,←pow_mul,mul_comm s,mul_comm t,
          pow_mul,pow_mul,hζ.pow_eq_one,one_pow,one_pow,div_one,sub_self])).resolve_right
    exact sub_ne_zero.mpr hx

lemma mass_hist (P : Fin b → ℝ) (w : W b n) :
    mass P w = ∏ d, P d ^ hist w d := by
  simpa only [mass, hist, prod_const] using (prod_fiberwise' univ w P).symm

lemma hist_filter (P : Fin b → ℝ) (G : W b n → ℂ) (U : ℝ) (cnt : Fin b → ℕ)
    (h : ∀ B : Fin b → ℂ, (∀ d, ‖B d‖ = 1) →
      ‖∑ w : W b n, coef P B w * G w‖ ≤ U) :
    ‖∑ w ∈ layer n cnt, (mass P w : ℂ) * G w‖ ≤ U := by
  classical
  let A := fun T : Finset (Fin b) =>
    univ.filter (fun w : W b n => ∀ d ∈ T, hist w d = cnt d)
  have ha (T : Finset (Fin b)) (B : Fin b → ℂ) (hB : ∀ d, ‖B d‖ = 1) :
      ‖∑ w ∈ A T, coef P B w * G w‖ ≤ U := by
    induction T using Finset.induction_on generalizing B with
    | empty => simpa [A] using h B hB
    | @insert d T hd ih =>
      let t := cnt d
      let N := n+t+1
      have hn : 0 < N := Nat.succ_pos _
      let ζ := Complex.exp (2 * Real.pi * Complex.I / N)
      have hz : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N hn.ne'
      have hu : ‖ζ‖ = 1 := hz.norm'_eq_one hn.ne'
      let C := fun (j : ℕ) (e : Fin b) => B e * (if e = d then ζ^j else 1)
      let Y := fun j : ℕ => (∑ w ∈ A T, coef P (C j) w * G w) / (ζ^t)^j
      have hy (j : ℕ) : ‖Y j‖ ≤ U := by
        unfold Y
        rw [norm_div,norm_pow,norm_pow,hu,one_pow,one_pow,div_one]
        exact ih _ (fun e => by unfold C; split <;> simp [hB,norm_pow,hu])
      have he (w : W b n) (j : ℕ) : coef P (C j) w =
          coef P B w * (ζ^(hist w d))^j := by
        simp only [coef,C,← mul_assoc,prod_mul_distrib]
        rw [prod_ite, prod_const, prod_const, one_pow, mul_one, ← pow_mul, mul_comm j, pow_mul]
        rfl
      have heq : (∑ j ∈ range N, Y j) =
          (N : ℂ) * (∑ w ∈ A (insert d T), coef P B w * G w) := by
        have hai : A (insert d T) = (A T).filter fun w => hist w d = t := by
          ext w
          simp [A,t,and_comm]
        simp only [Y,hai,Finset.sum_div,Finset.sum_filter,Finset.mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun w _ => ?_
        have hc : hist w d ≤ n := by
          simpa [hist] using card_filter_le (univ : Finset (Fin n)) (fun i => w i = d)
        calc
          _ = (∑ j ∈ range N, (ζ^hist w d / ζ^t)^j) * (coef P B w * G w) := by
            rw [sum_mul]
            refine sum_congr rfl fun j _ => ?_
            rw [he,div_pow]
            ring
          _ = _ := by
            rw [roots_filter hz (by unfold N; omega) (by unfold N; omega)]
            split <;> simp
      have hsum := (norm_sum_le (range N) Y).trans (sum_le_sum (fun j _ => hy j))
      rw [heq,norm_mul,Complex.norm_natCast,sum_const,card_range,nsmul_eq_mul] at hsum
      exact le_of_mul_le_mul_left hsum (Nat.cast_pos.mpr hn)
  have hall : layer n cnt = A univ := by ext w; simp [layer, A, funext_iff]
  rw [hall]
  simpa only [coef,mass,Complex.ofReal_prod,mul_one] using ha univ (fun _ => 1) (fun _ => norm_one)

end
end VDPH

namespace VDPH
open Finset DigitsV
noncomputable section
variable {b n : ℕ}

theorem unweight (P : Fin b → ℝ) (G : W b n → ℂ) (U : ℝ) (cnt : Fin b → ℕ)
    (hM : 1 ≤ ((n:ℝ)+1)^b * ∑ w ∈ layer n cnt, mass P w)
    (h : ∀ B : Fin b → ℂ, (∀ d, ‖B d‖ = 1) →
      ‖∑ w : W b n, coef P B w * G w‖ ≤ U) :
    ‖∑ w ∈ layer n cnt, G w‖ ≤ ((n:ℝ)+1)^b * U * ((layer n cnt).card:ℝ) := by
  let M := ∏ d, P d ^ cnt d
  let A := layer n cnt
  have hm (w) (hw : w ∈ A) : mass P w = M := by
    rw [mass_hist, (mem_filter.mp hw).2]
  have hw := hist_filter P G U cnt h
  rw [sum_congr (s₂:=A) rfl (fun w hw => hm w hw),sum_const,nsmul_eq_mul] at hM
  have heq : (∑ w ∈ A, (mass P w : ℂ) * G w) = (M:ℂ) * ∑ w ∈ A, G w := by
    rw [mul_sum]
    exact sum_congr rfl fun w hw => by rw [hm w hw]
  rw [heq,norm_mul,Complex.norm_real,Real.norm_eq_abs] at hw
  calc
    _ ≤ (((n:ℝ)+1)^b * ((A.card:ℝ) * M)) * ‖∑ w ∈ A, G w‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hM
    _ = ((n:ℝ)+1)^b * (M * ‖∑ w ∈ A, G w‖) * (A.card:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (le_abs_self M) (norm_nonneg _)).trans hw)
      (by positivity)) (Nat.cast_nonneg _)

theorem hdigit (d : Fin b) (w : W b n) (i : Fin n) :
    (num (lo d w) / b ^ (i.val+1)) % b = (w i).val := by
  rw [← Fin.val_succ, digit]
  simp only [lo, Fin.cons_succ]

theorem layer_sum {R : Type} [AddCommMonoid R] {k : ℕ} (hk : k = n+1)
    (d : Fin b) (cnt : Fin b → ℕ) (F : ℕ → R) :
    let E := (range (b ^ k)).filter (fun x =>
      x % b = d.val ∧ ∀ e : Fin b,
        ((range (k - 1)).filter (fun j => (x / b ^ (j + 1)) % b = e.val)).card = cnt e)
    (∑ x ∈ E, F x) = ∑ w ∈ layer n cnt, F (num (lo d w)) := by
  subst k
  intro E
  let G (x : ℕ) := if ∀ e : Fin b,
      ((range n).filter (fun j => (x / b ^ (j + 1)) % b = e.val)).card = cnt e
    then F x else 0
  unfold E layer
  rw [sum_filter,sum_filter]
  calc
    _ = ∑ x ∈ range (b^(n+1)), if x % b = d.val then G x else 0 := by
      refine sum_congr rfl fun x _ => ?_
      by_cases h : x % b = d.val <;> simp [G, h]
    _ = ∑ w : W b n, G (num (lo d w)) := DigitsV.select d G
    _ = _ := by
      refine sum_congr rfl fun w _ => ?_
      have he (e : Fin b) : ((range n).filter (fun j =>
          (num (lo d w) / b ^ (j + 1)) % b = e.val)).card = hist w e := by
        rw [hist,card_filter,card_filter,sum_range]
        simp only [hdigit,Fin.val_inj]
      simp only [G, he, funext_iff]

theorem poly_save (hb : 2 ≤ b) {α : ℝ} (ha : 0 < α) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k : ℕ,
      (k:ℝ)^b * ((b^k : ℕ) : ℝ)^(-α) ≤ C * ((b^k : ℕ) : ℝ)^(-η) := by
  have hb1 : (1:ℝ) < b := by exact_mod_cast hb
  have hb0 : (0:ℝ) < b := by linarith
  let η := α / 2
  have hp : 0 < η := half_pos ha
  let p := Real.log b * η / b
  have hpp : 0 < p := div_pos (mul_pos (Real.log_pos hb1) hp) hb0
  refine ⟨(1/p)^b,η,by positivity,hp,fun k => ?_⟩
  have he : (k:ℝ) ≤ (1/p) * Real.exp (k*p) := by
    have h := Real.add_one_le_exp ((k:ℝ)*p)
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hpp]
    linarith
  have hk := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) k) he b
  rw [mul_pow, ← Real.exp_nat_mul, show (b:ℝ) * (k * p) = k * Real.log b * η by
    unfold p; field_simp] at hk
  rw [Nat.cast_pow, show -α = -(η+η) by unfold η; ring, Real.rpow_neg (by positivity),
    Real.rpow_add (by positivity), Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    ← div_eq_mul_inv, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_le_iff₀ (by positivity), Real.rpow_def_of_pos (by positivity),Real.log_pow]
  exact hk

end
end VDPH

namespace VDPH
open Finset DigitsV
noncomputable section

theorem first : (∀ (b : ℕ) (hb : 2 ≤ b) (ε : ℝ), 0 < ε → ∀ (d1 d2 : Fin b), Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b → ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (hk : 4 ≤ k) (cnt : Fin b → ℕ), (∑ d : Fin b, cnt d) = k - 1 → ε * (k : ℝ) ≤ (cnt d1 : ℝ) → ε * (k : ℝ) ≤ (cnt d2 : ℝ) → ∀ (h0 : ℤ) (a0 : Fin b), Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b → ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ → let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧ ∀ d : Fin b, ((Finset.range (k - 1)).filter (fun j => (x / b ^ (j + 1)) % b = d.1)).card = cnt d); ‖∑ x ∈ E, starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤ C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) := by
  intro b hb ε hε d₁ d₂ hd
  obtain ⟨r,hr,hr1,hg⟩ := contraction hb ε hε
  obtain ⟨α,hα,hs⟩ := powerSaving hb hr hr1
  obtain ⟨C,η,hC,hη,hsave⟩ := poly_save hb hα
  refine ⟨C,η,hC,hη,?_⟩
  intro k hk cnt hc h₁ h₂ h a ha χ hp E
  let n := k - 1
  let m := k / 2 - 1
  have hn : 0 < n := by omega
  have hkn : k = n+1 := by omega
  have hm : k / 2 = m+1 := by omega
  let P := freq n cnt
  have hP (z) : 0 ≤ P z := by unfold P freq; positivity
  have h1 : ∑ z, P z = 1 := by
    unfold P freq
    rw [← sum_div, ← Nat.cast_sum, hc, div_self (by positivity)]
  have hfreq (z) (hz : ε * k ≤ (cnt z : ℝ)) : ε ≤ P z := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega : n ≤ k)) hε.le).trans hz
  have hgood := hg P hP h1 d₁ d₂ (hfreq _ h₁) (hfreq _ h₂) hd
  have hw := unweight P (fun w : W b n => twist χ h (num (lo a w))) (r^m) cnt
    (mode_mass hb hn cnt hc) (fun B hB =>
      whole hb hk hm P hP h1 r hr.le hgood χ hp h a (unit.mpr ha) B hB n hkn)
  have hcard : E.card = (layer n cnt).card := by
    simpa using layer_sum hkn a cnt (fun _ => (1:ℕ))
  change ‖∑ x ∈ E, twist χ h x‖ ≤ _
  rw [hcard]
  unfold E
  rw [layer_sum hkn a cnt]
  apply hw.trans
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [show (n:ℝ) + 1 = k by exact_mod_cast hkn.symm]
  exact (mul_le_mul_of_nonneg_left (hs k m hk hm) (by positivity)).trans (hsave k)

end
end VDPH

namespace VDPM
open DigitsV Finset
noncomputable section
variable {b m : ℕ}

abbrev PairW (b m : ℕ) := W b m × W b m

def Free (x : PairW b m) (i : Fin m) : Prop :=
  i.val % 3 = 1 ∧ i.val+1 < m ∧
    ∀ j : Fin m, j.val+1 = i.val ∨ i.val+1 = j.val →
      (x.1 j).val = 0 ∧ (x.2 j).val = 0

open scoped Classical in
def gain (r : ℝ) (x : PairW b m) (i : Fin m) := if Free x i then r else 1

open scoped Classical in
def step (x : PairW b m) (i : Fin m) (d e : Fin b) : ℝ :=
  if Free x i then (if e.val ≤ 1 then (1:ℝ)/2 else 0) else (if e = d then 1 else 0)

def K (x y : PairW b m) : ℝ :=
  ∏ i, step x i (x.1 i) (y.1 i) * step x i (x.2 i) (y.2 i)

end
end VDPM

noncomputable section
namespace VDPM
open DigitsV Finset
def Legal {b l : ℕ} (w : W b l) : Prop :=
  (∀ i, (w i).val ≤ 1) ∧ (∀ i j : Fin l, i.val+1 = j.val → ¬ ((w i).val = 1 ∧ (w j).val = 1))

open scoped Classical in
def LegalWords (b l : ℕ) := univ.filter (fun w : W b l => Legal w)

def MarkovBound : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ (k l m : ℕ),
  6 ≤ k → k = l+1 → k/2 = m+1 →
    ∀ (h : ℤ) (d : Fin b), IsUnit (((d.val : ℤ) + h : ℤ) : ZMod b) →
    ∀ χ : DirichletCharacter ℂ (b^k), χ.IsPrimitive →
    ‖∑ w ∈ LegalWords b l, twist χ h (num (lo d w))‖ ≤
      s ^ (m/3) * ((LegalWords b l).card : ℝ)
end VDPM
end


namespace VDPM

-- 参照 quietsmile 的 DigitsV.powerSaving。允许 m / 3 = 0 的短字串。
theorem markov_rate {b : ℕ} (hb : 2 ≤ b) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) :
    ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ k m : ℕ, k / 2 = m + 1 →
      s ^ (m / 3) ≤ C * ((b^k : ℕ) : ℝ) ^ (-η) := by
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  have hlog := Real.log_pos hb'
  have hneg := Real.log_neg hs hs1
  refine ⟨s⁻¹, -Real.log s / (7 * Real.log b), inv_pos.mpr hs,
    div_pos (neg_pos.mpr hneg) (by positivity), fun k m hm => ?_⟩
  have hkm : (k : ℝ) ≤ 7 * ((↑(m/3+1 : ℕ)) : ℝ) := by
    exact_mod_cast (by omega : k ≤ 7 * (m/3+1))
  rw [inv_mul_eq_div, le_div_iff₀ hs, ← pow_succ, Nat.cast_pow,
    Real.rpow_def_of_pos (by positivity), Real.log_pow,
    ← Real.exp_log (pow_pos hs (m/3+1)), Real.log_pow, Real.exp_le_exp]
  calc
    _ ≤ Real.log s * k / 7 := by nlinarith
    _ = _ := by field_simp

end VDPM

namespace VDPM
open DigitsV Finset

def legalNumbers {b : ℕ} (d : Fin b) (n : ℕ) :=
  (range (b ^ (n+1))).filter (fun x => x % b = d.val ∧
    (∀ j : Fin n, (x / b ^ (j.val + 1)) % b ≤ 1) ∧
    (∀ j : Fin (n+1-2), ¬ ((x / b ^ (j.val + 1)) % b = 1 ∧
      (x / b ^ (j.val + 2)) % b = 1)))

lemma legalDigits {b n : ℕ} (d : Fin b) (w : W b n) :
    ((∀ j : Fin n, (num (lo d w) / b ^ (j.val + 1)) % b ≤ 1) ∧
     (∀ j : Fin (n+1-2), ¬ ((num (lo d w) / b ^ (j.val + 1)) % b = 1 ∧
      (num (lo d w) / b ^ (j.val + 2)) % b = 1))) ↔ Legal w := by
  have hd (i : Fin n) : (num (lo d w) / b ^ (i.val + 1)) % b = (w i).val :=
    (digit (lo d w) i.succ).trans (by rw [lo, Fin.cons_succ])
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i => by rw [← hd]; exact h₁ i, ?_⟩
    intro i j hij h
    apply h₂ ⟨i.val, by omega⟩
    change (num (lo d w) / b ^ (i.val + 1)) % b = 1 ∧
      (num (lo d w) / b ^ (i.val + 2)) % b = 1
    rw [hd i, show i.val + 2 = j.val + 1 by omega, hd j]
    exact h
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun i => by rw [hd]; exact h₁ i, ?_⟩
    intro i
    let u : Fin n := ⟨i.val, by omega⟩
    let v : Fin n := ⟨i.val + 1, by omega⟩
    have h := h₂ u v rfl
    rw [← hd u, ← hd v] at h
    exact h

lemma legalSum {b : ℕ} {R : Type} [AddCommMonoid R] (d : Fin b) (n : ℕ) (f : ℕ → R) :
    (∑ x ∈ legalNumbers d n, f x) =
      ∑ w ∈ LegalWords b n, f (num (lo d w)) := by
  classical
  unfold legalNumbers LegalWords
  rw [sum_filter, sum_filter]
  simp only [ite_and]
  rw [DigitsV.select d]
  refine sum_congr rfl fun w _ => ?_
  rw [← ite_and]
  exact if_congr (legalDigits d w) rfl rfl

theorem second (hmain : VDPM.MarkovBound) : (∀ (b : ℕ) (hb : 2 ≤ b), ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (hk : 6 ≤ k) (h0 : ℤ) (a0 : Fin b), Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b → ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ → let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧ (∀ j : Fin (k - 1), (x / b ^ (j.1 + 1)) % b ≤ 1) ∧ (∀ j : Fin (k - 2), ¬ ((x / b ^ (j.1 + 1)) % b = 1 ∧ (x / b ^ (j.1 + 2)) % b = 1))); ‖∑ x ∈ E, starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤ C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) := by
  intro b hb
  obtain ⟨s, hs, hs1, ht⟩ := hmain b hb
  obtain ⟨C, η, hC, hη, hr⟩ := markov_rate hb hs hs1
  refine ⟨C, η, hC, hη, ?_⟩
  rintro (_|n) hk h d hd χ hp
  · omega
  let m := (n+1)/2 - 1
  have hm : (n+1)/2 = m+1 := by unfold m; omega
  have hbound := ht (n+1) n m hk rfl hm h d (DigitsV.unit.mpr hd) χ hp
  have hcard : ((legalNumbers d n).card : ℝ) = ((LegalWords b n).card : ℝ) := by
    simpa only [sum_const, nsmul_eq_mul, mul_one] using legalSum d n (fun _ => (1 : ℝ))
  change ‖∑ x ∈ legalNumbers d n, twist χ h x‖ ≤
    C * ((b^(n+1) : ℕ) : ℝ) ^ (-η) * ((legalNumbers d n).card : ℝ)
  rw [legalSum d n (twist χ h), hcard]
  exact hbound.trans (mul_le_mul_of_nonneg_right (hr _ _ hm) (Nat.cast_nonneg _))
end VDPM

namespace VDPM
open DigitsV Finset
noncomputable section
variable {b m n : ℕ}

def Safe (u v : W b m) : Prop :=
  ∀ i, v i = u i ∨ (v i).val = 0 ∨
    ((v i).val ≤ 1 ∧ 0 < i.val ∧ i.val+1 < m ∧
      ∀ j : Fin m, j.val+1 = i.val ∨ i.val+1 = j.val → (v j).val = 0)

lemma Safe.refl (u : W b m) : Safe u u := fun _ => Or.inl rfl

lemma Safe.legal {u v : W b m} (h : Safe u v) (hu : Legal u) : Legal v := by
  constructor
  · intro i
    have := hu.1 i
    rcases h i with he | he | he
    · rwa [he]
    · omega
    · exact he.1
  intro i j hij hv
  apply hu.2 i j hij
  constructor
  · rcases h i with he | he | he
    · exact he ▸ hv.1
    · omega
    · have := he.2.2.2 j (Or.inr hij)
      omega
  · rcases h j with he | he | he
    · exact he ▸ hv.2
    · omega
    · have := he.2.2.2 i (Or.inl hij)
      omega

lemma Safe.append {u v : W b m} {u' v' : W b n} (h : Safe u v) (h' : Safe u' v') :
    Safe (Fin.append u u') (Fin.append v v') := by
  intro i
  cases i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left,Fin.val_castAdd]
    rcases h i with he | he | ⟨ha,hb,hc,hd⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    refine Or.inr (Or.inr ⟨ha,hb,by omega,?_⟩)
    intro j hj
    cases j using Fin.addCases with
    | left j => rw [Fin.append_left]; exact hd j hj
    | right j => simp only [Fin.val_natAdd] at hj; omega
  | right i =>
    simp only [Fin.append_right,Fin.val_natAdd]
    rcases h' i with he | he | ⟨ha,hb,hc,hd⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    refine Or.inr (Or.inr ⟨ha,by omega,by omega,?_⟩)
    intro j hj
    cases j using Fin.addCases with
    | left j => simp only [Fin.val_castAdd] at hj; omega
    | right j =>
      rw [Fin.append_right]
      simp only [Fin.val_natAdd] at hj
      exact hd j (by omega)

lemma Safe.hi {u v : W b m} (h : Safe u v) (z : Fin b) :
    Safe (DigitsV.hi z u) (DigitsV.hi z v) := by
  intro i
  cases i using Fin.lastCases with
  | last => left; simp [DigitsV.hi]
  | cast i =>
    simp only [DigitsV.hi,Fin.snoc_castSucc,Fin.val_castSucc]
    rcases h i.rev with he | he | ⟨ha,hb,hc,hd⟩
    · exact Or.inl he
    · exact Or.inr (Or.inl he)
    simp only [Fin.rev] at hb hc
    refine Or.inr (Or.inr ⟨ha,by omega,by omega,?_⟩)
    intro j hj
    cases j using Fin.lastCases with
    | last => simp only [Fin.val_last] at hj; omega
    | cast j =>
      rw [Fin.snoc_castSucc]
      simp only [Fin.val_castSucc] at hj
      exact hd j.rev (by simp only [Fin.rev]; omega)

def glued (u : W b n) (z : Fin b) (x : PairW b m) : W b (m+n+(m+1)) :=
  Fin.append (Fin.append x.1 u) (hi z x.2)

def block (m : ℕ) (u : W b n) (z : Fin b) : Finset (PairW b m) := by
  classical
  exact univ.filter (fun x => Legal (glued u z x))

lemma mem_block {u : W b n} {z : Fin b} {x : PairW b m} :
    x ∈ block m u z ↔ Legal (glued u z x) := by simp [block]

lemma safe_down {u v : W b m} (hu : ∀ i, (u i).val ≤ 1) (hle : ∀ i, (v i).val ≤ (u i).val) :
    Safe u v := by
  intro i
  have := hu i
  have := hle i
  by_cases h : (v i).val = 0
  · exact Or.inr (Or.inl h)
  exact Or.inl (Fin.ext (by have := hu i; omega))

lemma binary {u : W b n} {z : Fin b} {x : PairW b m} (hx : x ∈ block m u z) (i : Fin m) :
    (x.1 i).val ≤ 1 ∧ (x.2 i).val ≤ 1 := by
  have h := (mem_block.mp hx).1
  constructor
  · simpa only [glued, Fin.append_left] using h ((i.castAdd n).castAdd (m+1))
  · simpa only [glued, Fin.append_right, hi, Fin.snoc_castSucc, Fin.rev_rev] using
      h (Fin.natAdd (m+n) i.rev.castSucc)

lemma block_down (u : W b n) (z : Fin b) (x : PairW b m) (hx : x ∈ block m u z)
    (y : PairW b m) (hle : ∀ i, (y.1 i).val ≤ (x.1 i).val ∧ (y.2 i).val ≤ (x.2 i).val) :
    y ∈ block m u z := by
  have h₁ := safe_down (fun i => (binary hx i).1) (fun i => (hle i).1)
  have h₂ := safe_down (fun i => (binary hx i).2) (fun i => (hle i).2)
  exact mem_block.mpr (((h₁.append (Safe.refl u)).append (h₂.hi z)).legal (mem_block.mp hx))

end
end VDPM

/- 改写 quietsmile 在 goldbach-proofs 的 9872178a9 中 DigitsV.paired 的中点展开
   （Apache-2.0）。各位分布允许变化，两侧独立，非自由位取无损界。 -/
namespace VDPM
open Finset DigitsV Conjectures.Goldbach
noncomputable section
variable {b k m : ℕ}

def PairStep (P Q : Fin b → ℝ) (r : ℝ) := ∀ (v : ℤ), IsUnit (v : ZMod b) →
    ∀ x : Fin b → ℂ, (∑ z, ‖∑ d, ((Real.sqrt (P d * Q z) : ℝ) : ℂ) *
      VdpInv.e b (v * d.val * (z.val : ℤ)) * x d‖ ^ 2) ≤ r ^ 2 * ∑ d, ‖x d‖ ^ 2

lemma step_one (hb : 2 ≤ b) (P Q : Fin b → ℝ)
    (hp : ∀ d, 0 ≤ P d) (hq : ∀ d, 0 ≤ Q d)
    (hp1 : ∑ d, P d = 1) (hq1 : ∑ d, Q d = 1) : PairStep P Q 1 := by
  intro v _ x
  rw [one_pow,one_mul]
  exact (VdpPairingStepContraction b hb P Q v hp hq hp1 hq1).1 x

set_option maxHeartbeats 900000 in
theorem var_paired (hb : 2 ≤ b) (hk : 4 ≤ k) (hm : k / 2 = m + 1)
    (P Q : Fin m → Fin b → ℝ) (r : Fin m → ℝ)
    (hP : ∀ i d, 0 ≤ P i d) (hQ : ∀ i d, 0 ≤ Q i d)
    (h1 : ∀ i, ∑ d, P i d = 1) (h2 : ∀ i, ∑ d, Q i d = 1)
    (hr : ∀ i, 0 ≤ r i) (hg : ∀ i, PairStep (P i) (Q i) (r i))
    (χ : DirichletCharacter ℂ (b^k)) (hp : χ.IsPrimitive) (h : ℤ) (d z : Fin b)
    (hd : IsUnit (((d.val : ℤ) + h : ℤ) : ZMod b)) :
    ‖∑ a : W b m, ∑ y : W b m, ((∏ i, P i (a i) * Q i (y i) : ℝ) : ℂ) *
      twist χ h (num (lo d a) + b^(k-(m+1)) * num (hi z y))‖ ≤ ∏ i, r i := by
  have hn : 2 ≤ m + 1 := by omega
  obtain ⟨v, hv⟩ := invExists hb (by decide : 0 < 1) hd
  rw [pow_one] at hv
  have hvu : IsUnit (v : ZMod b) := isUnit_of_mul_isUnit_right (hv ▸ isUnit_one : IsUnit
    ((((d.val : ℤ) + h : ℤ) : ZMod b) * (v : ZMod b)))
  have mid := VdpMidpointLinearization b k hb (by omega) χ
  dsimp only at mid
  rw [hm] at mid
  obtain ⟨c,hc,hmid⟩ := mid
  obtain ⟨φ, top, hφ, ht, part⟩ := VdpBAdicInverseDigitStep b (m+1) hb hn c h d.val
    d.isLt (unit.mp hd) v hv
  let ψ := fun (i : Fin m) (p : Fin i.val → Fin b) (w : Fin b) =>
    φ i (Fin.cons (α := fun _ => ℕ) d.val (fun j => (p j).val)) w.val
  let F := fun a : W b m => twist χ h (num (lo d a))
  let G := fun _ : W b m => top z.val
  have hv' : IsUnit ((c*v*v : ℤ) : ZMod b) := by
    rw [Int.cast_mul, Int.cast_mul]; exact ((unit.mpr (hc hp)).mul hvu).mul hvu
  have hF (a) : ‖F a‖ ≤ 1 := by
    unfold F twist
    rw [Complex.norm_conj]
    exact χ.norm_le_one _
  have hG (y) : ‖G y‖ ≤ 1 := (ht _).le
  have H := VdpDigitPairingMaster b m hb P Q r (c*v*v) hP hQ h1 h2 hr
    (fun i => hg i _ hv') ψ F G (fun _ _ _ => (hφ _ _ _).le) hF hG
  refine le_trans (le_of_eq (congrArg norm ?_)) H
  refine sum_congr rfl fun a _ => sum_congr rfl fun y _ => ?_
  have ha : IsUnit ((h + num (lo d a) : ℤ) : ZMod b) := by
    rw [numLo]
    push_cast
    simp only [ZMod.natCast_self, zero_mul, add_zero, add_comm (h : ZMod b)]
    simpa only [Int.cast_add, Int.cast_natCast] using hd
  obtain ⟨u,hu⟩ := invExists hb (by omega : 0 < m+1) ha
  rw [twistMid χ c h u _ (n := m+1) hmid _ _ hu]
  have hh := part (fun i => (lo d a i).val) (fun i => (hi z y i).val)
    (by simp [lo]) (fun i => (lo d a i).isLt) (fun i => (hi z y i).isLt) u
  have hncast (w : W b (m+1)) :
      (num w : ℤ) = ∑ i, ((w i).val : ℤ) * ((b ^ i.val : ℕ) : ℤ) := by
    unfold num
    simp only [Nat.cast_sum, Nat.cast_mul]
  rw [← hncast, ← hncast] at hh
  rw [hh hu]
  have htop : hi z y ⟨m+1-1, by omega⟩ = z := Fin.snoc_last _ _
  have hlow (i : Fin m) : lo d a ⟨i.val+1, by omega⟩ = a i := Fin.cons_succ _ _ _
  simp only [htop, hiRev, hlow, front, ψ, F, G]
  ac_rfl


end
end VDPM
namespace VDPM
open DigitsV Finset
noncomputable section
variable {b k m : ℕ}

theorem step_nn (x : PairW b m) (i : Fin m) (d e : Fin b) :
    0 ≤ step x i d e := by
  unfold step
  split_ifs <;> norm_num

theorem step_sum (hb : 2 ≤ b) (x : PairW b m) (i : Fin m) (d : Fin b) :
    ∑ e, step x i d e = 1 := by
  classical
  by_cases hf : Free x i
  · simp only [step,ite_eq_left hf]
    let a : Fin b := ⟨0,by omega⟩
    let c : Fin b := ⟨1,by omega⟩
    have ha : a ≠ c := by simp [a,c,Fin.ext_iff]
    have hfilt : (univ.filter (fun e : Fin b => e.val ≤ 1)) = {a,c} := by
      ext e
      simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton,Fin.ext_iff,a,c]
      omega
    rw [← sum_filter,hfilt,sum_pair ha]
    norm_num
  · simp [step,hf]

theorem K_sum {b m : ℕ} (hb : 2 ≤ b) (x : PairW b m) : ∑ y, K x y = 1 := by
  have hs (a : W b m) : (∑ y : W b m, ∏ i, step x i (a i) (y i)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin m => Fin b) (fun i => step x i (a i))]
    simp [step_sum hb]
  rw [Fintype.sum_prod_type]
  simp only [K,prod_mul_distrib,← mul_sum,hs,mul_one]

theorem K_bound {b : ℕ} (hb : 2 ≤ b) :
    ∃ r : ℝ, 0 < r ∧ r < 1 ∧ ∀ {k m : ℕ}, 4 ≤ k → k / 2 = m + 1 →
      ∀ (χ : DirichletCharacter ℂ (b^k)), χ.IsPrimitive → ∀ (h : ℤ) (d z : Fin b),
      IsUnit (((d.val : ℤ) + h : ℤ) : ZMod b) → ∀ x : PairW b m,
      ‖∑ y : PairW b m, (K x y : ℂ) *
        twist χ h (num (lo d y.1) + b^(k-(m+1)) * num (hi z y.2))‖ ≤ ∏ i, gain r x i := by
  classical
  obtain ⟨r,hr,hlt,hc⟩ := contraction hb (1/2) (by norm_num)
  refine ⟨r,hr,hlt,?_⟩
  intro k m hk hm χ hp h d z hd x
  let P := fun i => step x i (x.1 i)
  let Q := fun i => step x i (x.2 i)
  have hP (i) := step_nn x i (x.1 i)
  have hQ (i) := step_nn x i (x.2 i)
  have h1 (i) := step_sum hb x i (x.1 i)
  have h2 (i) := step_sum hb x i (x.2 i)
  have hg (i) : PairStep (P i) (Q i) (gain r x i) := by
    by_cases hi : Free x i
    · have heq : Q i = P i := by funext e; simp [P,Q,step,hi]
      rw [heq,gain,ite_eq_left hi]
      let one : Fin b := ⟨1,by omega⟩
      let zero : Fin b := ⟨0,by omega⟩
      exact hc (P i) (hP i) (h1 i) one zero (by simp [one,P,step,hi])
        (by simp [zero,P,step,hi]) (by simp [one,zero])
    · rw [gain,ite_eq_right hi]
      exact step_one hb (P i) (Q i) (hP i) (hQ i) (h1 i) (h2 i)
  have hnn (i) : 0 ≤ gain r x i := by unfold gain; split <;> positivity
  rw [Fintype.sum_prod_type]
  exact var_paired hb hk hm P Q (gain r x) hP hQ h1 h2 hnn hg χ hp h d z hd

end
end VDPM

/- The estimates below use the word type W of quietsmile's
   VdpMissingDigitAndSparseCor (9872178a9). The counting argument
   records four neighbouring digits before replacing them by zero. -/
namespace VDPM
open DigitsV Finset
noncomputable section
open scoped Classical
namespace Blocks

variable {m b : ℕ}

def mid (i : Fin (m/3)) : Fin m := ⟨3*i.val+1, by omega⟩
def first (i : Fin (m/3)) : Fin m := ⟨3*i.val, by omega⟩
def last (i : Fin (m/3)) : Fin m := ⟨3*i.val+2, by omega⟩

def wipe (hb : 2 ≤ b) (i : Fin (m/3)) (x : W b m) : W b m := fun j =>
  if j = first i ∨ j = last i then ⟨0, by omega⟩ else x j

def cleared (hb : 2 ≤ b) (i : Fin (m/3)) (x : PairW b m) : PairW b m :=
  (wipe hb i x.1, wipe hb i x.2)

def history (i : Fin (m/3)) (x : PairW b m) : (Fin b × Fin b) × (Fin b × Fin b) :=
  ((x.1 (first i), x.1 (last i)), (x.2 (first i), x.2 (last i)))

theorem wipe_le (hb : 2 ≤ b) (i : Fin (m/3)) (x : W b m) (j : Fin m) :
    (wipe hb i x j).val ≤ (x j).val := by
  unfold wipe
  split <;> simp

theorem recover {hb : 2 ≤ b} {i : Fin (m/3)} {x y : W b m}
    (hw : wipe hb i x = wipe hb i y)
    (hr : (x (first i), x (last i)) = (y (first i), y (last i))) : x = y := by
  funext j
  by_cases hj : j = first i ∨ j = last i
  · rcases hj with rfl | rfl
    · exact (Prod.mk.inj hr).1
    · exact (Prod.mk.inj hr).2
  · simpa only [wipe, ite_eq_right hj] using congrFun hw j

theorem inject (hb : 2 ≤ b) (i : Fin (m/3)) :
    Function.Injective (fun x : PairW b m => (history i x, cleared hb i x)) := by
  intro x y h
  obtain ⟨hh,hc⟩ := Prod.mk.inj h
  exact Prod.ext (recover (Prod.mk.inj hc).1 (Prod.mk.inj hh).1)
    (recover (Prod.mk.inj hc).2 (Prod.mk.inj hh).2)

theorem free_clear (hb : 2 ≤ b) (i : Fin (m/3)) (x : PairW b m) :
    Free (cleared hb i x) (mid i) := by
  refine ⟨by unfold mid; simp only; omega, by unfold mid; simp only; omega, ?_⟩
  intro j hj
  have hj' : j = first i ∨ j = last i := by
    simp only [mid] at hj
    simp only [Fin.ext_iff, first, last]
    omega
  simp only [cleared, wipe, ite_eq_left hj', and_self]

theorem free_other (hb : 2 ≤ b) (i j : Fin (m/3)) (hne : j ≠ i) (x : PairW b m) :
    Free (cleared hb i x) (mid j) ↔ Free x (mid j) := by
  unfold Free
  refine and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun t =>
    forall_congr' fun ht => ?_
  have ht' : ¬(t = first i ∨ t = last i) := by
    simp only [mid] at ht
    simp only [Fin.ext_iff, first, last]
    omega
  simp only [cleared, wipe, ite_eq_right ht']

theorem all_gain (r : ℝ) (x : PairW b m) :
    (∏ i, gain r x i) = ∏ j : Fin (m/3), gain r x (mid j) := by
  let S := (univ : Finset (Fin (m/3))).image mid
  have sub : S ⊆ univ := subset_univ _
  have inj : Function.Injective (mid (m := m)) := by
    intro i j h
    simp only [mid,Fin.ext_iff] at h
    omega
  rw [← prod_subset sub, show S = _ from rfl, prod_image inj.injOn]
  intro i _ hi
  unfold gain
  refine ite_eq_right fun h => hi (mem_image.mpr ?_)
  obtain ⟨hm,hl,_⟩ := h
  refine ⟨⟨i.val/3,by omega⟩, mem_univ _, Fin.ext ?_⟩
  simp only [mid]
  omega

end Blocks
end
end VDPM

namespace VDPM
open DigitsV Finset
noncomputable section
open scoped Classical
namespace Blocks
variable {b m : ℕ}

theorem fraction (hb : 2 ≤ b) (A : Finset (PairW b m))
    (hA : ∀ x ∈ A, ∀ y : PairW b m, (∀ i, (y.1 i).val ≤ (x.1 i).val ∧
      (y.2 i).val ≤ (x.2 i).val) → y ∈ A)
    (i : Fin (m/3)) (f : PairW b m → ℝ) (hf : ∀ x, 0 ≤ f x)
    (he : ∀ x, f (cleared hb i x) = f x) :
    (∑ x ∈ A, f x) ≤ (b:ℝ)^4 * ∑ x ∈ A with Free x (mid i), f x := by
  let H := (Fin b × Fin b) × (Fin b × Fin b)
  let B := A.filter fun x => Free x (mid i)
  calc
    _ ≤ ∑ y ∈ (univ : Finset H) ×ˢ B, f y.2 := by
      refine sum_le_sum_of_injOn (fun x => (history i x, cleared hb i x))
        (inject hb i).injOn ?_ (fun x _ => (he x).symm.le) (fun y _ _ => hf _)
      intro p hp
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
      refine mem_product.mpr ⟨mem_univ _, mem_filter.mpr ⟨?_, free_clear hb i x⟩⟩
      exact hA x hx _ (fun j => ⟨wipe_le hb i x.1 j, wipe_le hb i x.2 j⟩)
    _ = _ := by
      rw [sum_product]
      change (∑ _ : H, ∑ y ∈ B, f y) = _
      rw [sum_const, nsmul_eq_mul, card_univ]
      have hc : (Fintype.card H : ℝ) = (b:ℝ)^4 := by
        simp only [H, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        ring
      rw [hc]

def rate (b : ℕ) (r : ℝ) := 1 - (1-r)/(b:ℝ)^4

theorem rate_mem (hb : 2 ≤ b) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    0 < rate b r ∧ rate b r < 1 := by
  have h : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hp : (0:ℝ) < b := zero_lt_one.trans_le h
  unfold rate
  exact ⟨sub_pos.mpr ((div_lt_one (by positivity)).mpr
    ((sub_lt_self _ hr).trans_le (one_le_pow₀ h))), sub_lt_self _ (by positivity)⟩

theorem step_sum (hb : 2 ≤ b) {r : ℝ} (hr1 : r < 1) (A : Finset (PairW b m))
    (hA : ∀ x ∈ A, ∀ y : PairW b m, (∀ i, (y.1 i).val ≤ (x.1 i).val ∧
      (y.2 i).val ≤ (x.2 i).val) → y ∈ A)
    (i : Fin (m/3)) (f : PairW b m → ℝ) (hf : ∀ x, 0 ≤ f x)
    (he : ∀ x, f (cleared hb i x) = f x) :
    (∑ x ∈ A, gain r x (mid i) * f x) ≤ rate b r * ∑ x ∈ A, f x := by
  have hb0 : 0 < (b:ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hp : (∑ x ∈ A, f x) / (b:ℝ)^4 ≤ ∑ x ∈ A with Free x (mid i), f x :=
    (div_le_iff₀' (by positivity)).mpr (fraction hb A hA i f hf he)
  calc
    _ = (∑ x ∈ A, f x) - (1-r) * (∑ x ∈ A with Free x (mid i), f x) := by
      rw [sum_filter, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      unfold gain
      by_cases h : Free x (mid i) <;> simp only [h, ↓reduceIte] <;> ring
    _ ≤ (∑ x ∈ A, f x) - (1-r) * ((∑ x ∈ A, f x) / (b:ℝ)^4) :=
      sub_le_sub_left (mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hr1.le)) _
    _ = _ := by unfold rate; ring

theorem many (hb : 2 ≤ b) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) (A : Finset (PairW b m))
    (hA : ∀ x ∈ A, ∀ y : PairW b m, (∀ i, (y.1 i).val ≤ (x.1 i).val ∧
      (y.2 i).val ≤ (x.2 i).val) → y ∈ A)
    (S : Finset (Fin (m/3))) :
    (∑ x ∈ A, ∏ i ∈ S, gain r x (mid i)) ≤ rate b r ^ S.card * (A.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    let f (x : PairW b m) := ∏ j ∈ S, gain r x (mid j)
    have hf (x) : 0 ≤ f x := by
      refine prod_nonneg fun j _ => ?_
      unfold gain
      split <;> positivity
    have he (x) : f (cleared hb i x) = f x := by
      refine prod_congr rfl fun j hj => ?_
      have hne : j ≠ i := fun e => hi (e ▸ hj)
      simp only [gain, free_other hb i j hne x]
    simp only [prod_insert hi, card_insert_of_notMem hi, pow_succ', mul_assoc]
    exact (step_sum hb hr1 A hA i f hf he).trans
      (mul_le_mul_of_nonneg_left ih (rate_mem hb hr hr1).1.le)

end Blocks

theorem gain_sum {b : ℕ} (hb : 2 ≤ b) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ {m : ℕ} (A : Finset (PairW b m)),
      (∀ x ∈ A, ∀ y : PairW b m, (∀ i, (y.1 i).val ≤ (x.1 i).val ∧
        (y.2 i).val ≤ (x.2 i).val) → y ∈ A) →
      (∑ x ∈ A, ∏ i, gain r x i) ≤ s ^ (m/3) * (A.card : ℝ) := by
  obtain ⟨hs,hs1⟩ := Blocks.rate_mem hb hr hr1
  refine ⟨Blocks.rate b r, hs, hs1, ?_⟩
  intro m A hA
  simp only [Blocks.all_gain]
  simpa only [card_univ, Fintype.card_fin] using Blocks.many hb hr hr1 A hA univ

end
end VDPM

namespace VDPM
open DigitsV Finset
noncomputable section
variable {b m n : ℕ} {x y : PairW b m}

lemma K_edit (hk : K x y ≠ 0) (i : Fin m) :
    (y.1 i = x.1 i ∧ y.2 i = x.2 i) ∨
      (Free x i ∧ (y.1 i).val ≤ 1 ∧ (y.2 i).val ≤ 1) := by
  classical
  by_contra! h
  apply hk
  unfold K
  apply prod_eq_zero (mem_univ i)
  by_cases hf : Free x i
  · simp only [step,hf,↓reduceIte]
    split_ifs <;> simp_all
    omega
  · simp only [step,hf,↓reduceIte]
    split_ifs <;> simp_all

lemma K_off (hk : K x y ≠ 0) {i j : Fin m} (h : i.val % 3 = 1)
    (hj : j.val+1 = i.val ∨ i.val+1 = j.val) :
    y.1 j = x.1 j ∧ y.2 j = x.2 j := by
  rcases K_edit hk j with he | ⟨hf,_⟩
  · exact he
  have := hf.1
  omega

lemma K_free (hk : K x y ≠ 0) (i : Fin m) : Free x i ↔ Free y i := by
  constructor
  · rintro ⟨ha,hb,hc⟩
    refine ⟨ha,hb,fun j hj => ?_⟩
    rw [(K_off hk ha hj).1,(K_off hk ha hj).2]
    exact hc j hj
  · rintro ⟨ha,hb,hc⟩
    refine ⟨ha,hb,fun j hj => ?_⟩
    rw [← (K_off hk ha hj).1,← (K_off hk ha hj).2]
    exact hc j hj

lemma K_safe (hk : K x y ≠ 0) : Safe x.1 y.1 ∧ Safe x.2 y.2 := by
  constructor
  · intro i
    rcases K_edit hk i with h | ⟨⟨ha,hb,hc⟩,hl,_⟩
    · exact Or.inl h.1
    refine Or.inr (Or.inr ⟨hl,by omega,hb,fun j hj => ?_⟩)
    rw [(K_off hk ha hj).1]
    exact (hc j hj).1
  · intro i
    rcases K_edit hk i with h | ⟨⟨ha,hb,hc⟩,_,hl⟩
    · exact Or.inl h.2
    refine Or.inr (Or.inr ⟨hl,by omega,hb,fun j hj => ?_⟩)
    rw [(K_off hk ha hj).2]
    exact (hc j hj).2

lemma K_support {u : W b n} {z : Fin b} (hx : x ∈ block m u z) (hk : K x y ≠ 0) :
    y ∈ block m u z := by
  obtain ⟨h₁,h₂⟩ := K_safe hk
  exact mem_block.mpr (((h₁.append (Safe.refl u)).append (h₂.hi z)).legal (mem_block.mp hx))

lemma K_rev {u : W b n} {z : Fin b} (hx : x ∈ block m u z) (hy : y ∈ block m u z)
    (hk : K x y ≠ 0) : K x y = K y x := by
  classical
  unfold K
  refine prod_congr rfl fun i _ => ?_
  by_cases h : Free x i
  · simp only [step,h,(K_free hk i).mp h,↓reduceIte,(binary hx i).1,(binary hx i).2,
      (binary hy i).1,(binary hy i).2]
  · simp only [step,h,mt (K_free hk i).mpr h,↓reduceIte]
    simp only [eq_comm]

lemma K_symm {u : W b n} {z : Fin b} (hx : x ∈ block m u z) (hy : y ∈ block m u z) :
    K x y = K y x := by
  by_cases h : K x y = 0
  · by_cases h' : K y x = 0
    · exact h.trans h'.symm
    exact (K_rev hy hx h').symm
  exact K_rev hx hy h

end
end VDPM

namespace VDPM
open DigitsV Finset
noncomputable section
variable {b m n : ℕ}

lemma station (hb : 2 ≤ b) (u : W b n) (z : Fin b) (F : PairW b m → ℂ) :
    (∑ y ∈ block m u z, F y) =
      ∑ x ∈ block m u z, ∑ y : PairW b m, (K x y : ℂ) * F y := by
  let A := block m u z
  have hsum (x : PairW b m) (hx : x ∈ A) (f : PairW b m → ℂ) :
      (∑ y ∈ A, (K x y : ℂ) * f y) = ∑ y, (K x y : ℂ) * f y := by
    refine sum_subset (subset_univ _) fun y _ ny => ?_
    have hy : K x y = 0 := by
      by_contra hn
      exact ny (K_support hx hn)
    rw [hy,Complex.ofReal_zero,zero_mul]
  calc
    _ = ∑ y ∈ A, ∑ x ∈ A, (K y x : ℂ) * F y := by
      refine sum_congr rfl fun y hy => ?_
      rw [hsum y hy (fun _ => F y),← sum_mul,← Complex.ofReal_sum,K_sum hb,
          Complex.ofReal_one,one_mul]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x hx => ?_
      rw [← hsum x hx F]
      exact sum_congr rfl fun y hy => by rw [K_symm hy hx]

lemma legal_split (f : W b (m+n+(m+1)) → ℂ) :
    (∑ w ∈ LegalWords b (m+n+(m+1)), f w) =
      ∑ u : W b n, ∑ z : Fin b, ∑ x ∈ block m u z, f (glued u z x) := by
  classical
  rw [LegalWords,sum_filter,DigitsV.splitSum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun z _ => ?_
  rw [block,sum_filter,Fintype.sum_prod_type]
  rfl

lemma legal_card (b m n : ℕ) :
    ((LegalWords b (m+n+(m+1))).card:ℝ) =
      ∑ u : W b n, ∑ z : Fin b, ((block m u z).card:ℝ) := by
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum,Complex.ofReal_natCast,sum_const,nsmul_eq_mul,mul_one] using
    legal_split (fun _ : W b (m+n+(m+1)) => (1:ℂ))

lemma moved {k : ℕ} (hk : k = m+n+(m+1)+1)
    (χ : DirichletCharacter ℂ (b^k)) (h : ℤ) (d : Fin b)
    (u : W b n) (z : Fin b) (x : PairW b m) :
    twist χ h (num (lo d (glued u z x))) =
      twist χ (h + ((b^(m+1) * num u : ℕ) : ℤ))
        (num (lo d x.1) + b^(k-(m+1)) * num (hi z x.2)) := by
  rw [glued,numSplit,show k-(m+1) = m+1+n by omega]
  unfold twist
  rw [show ((num (lo d x.1) + b^(m+1) * num u + b^(m+1+n) * num (hi z x.2) : ℕ) : ℤ) + h =
      ((num (lo d x.1) + b^(m+1+n) * num (hi z x.2) : ℕ) : ℤ) +
      (h + ((b^(m+1) * num u : ℕ) : ℤ)) by push_cast; ring]

theorem main_bound : MarkovBound := by
  intro b hb
  obtain ⟨r, hr, hlt, hrow⟩ := K_bound hb
  obtain ⟨s, hs, hlt', havg⟩ := gain_sum hb hr hlt
  refine ⟨s,hs,hlt',?_⟩
  intro k l m hk hl hm h d hd χ hp
  obtain ⟨n,hn⟩ : ∃ n : ℕ, l = m+n+(m+1) := ⟨l-(m+m+1),by omega⟩
  subst l
  rw [legal_split,legal_card, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun u _ => ?_)
  rw [mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun z _ => ?_)
  rw [station hb]
  refine (norm_sum_le _ _).trans (le_trans ?_ (havg (block m u z) (block_down u z)))
  refine sum_le_sum fun x _ => ?_
  have hd' : IsUnit (((d.val : ℤ) + (h + ((b^(m+1) * num u : ℕ) : ℤ)) : ℤ) : ZMod b) := by
    simp only [Int.cast_add,Int.cast_natCast,Int.cast_mul,Int.cast_pow,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_self,
      zero_pow (Nat.succ_ne_zero m),zero_mul,add_zero]
    simpa only [Int.cast_add, Int.cast_natCast] using hd
  simp only [moved hl]
  exact hrow (by omega : 4 ≤ k) hm χ hp _ d z hd' x

end
end VDPM

theorem Conjectures.Goldbach.Vdp2HistogramAndMarkovCor : (∀ (b : ℕ) (hb : 2 ≤ b) (ε : ℝ), 0 < ε → ∀ (d1 d2 : Fin b), Nat.Coprime ((d1.1 : ℤ) - (d2.1 : ℤ)).natAbs b → ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (hk : 4 ≤ k) (cnt : Fin b → ℕ), (∑ d : Fin b, cnt d) = k - 1 → ε * (k : ℝ) ≤ (cnt d1 : ℝ) → ε * (k : ℝ) ≤ (cnt d2 : ℝ) → ∀ (h0 : ℤ) (a0 : Fin b), Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b → ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ → let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧ ∀ d : Fin b, ((Finset.range (k - 1)).filter (fun j => (x / b ^ (j + 1)) % b = d.1)).card = cnt d); ‖∑ x ∈ E, starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤ C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) ∧ (∀ (b : ℕ) (hb : 2 ≤ b), ∃ (C η : ℝ), 0 < C ∧ 0 < η ∧ ∀ (k : ℕ) (hk : 6 ≤ k) (h0 : ℤ) (a0 : Fin b), Nat.Coprime ((a0.1 : ℤ) + h0).natAbs b → ∀ (χ : DirichletCharacter ℂ (b ^ k)), DirichletCharacter.IsPrimitive χ → let E := (Finset.range (b ^ k)).filter (fun x => x % b = a0.1 ∧ (∀ j : Fin (k - 1), (x / b ^ (j.1 + 1)) % b ≤ 1) ∧ (∀ j : Fin (k - 2), ¬ ((x / b ^ (j.1 + 1)) % b = 1 ∧ (x / b ^ (j.1 + 2)) % b = 1))); ‖∑ x ∈ E, starRingEnd ℂ (χ (((x : ℤ) + h0 : ℤ) : ZMod (b ^ k)))‖ ≤ C * ((b ^ k : ℕ) : ℝ) ^ (-η) * (E.card : ℝ)) :=
  ⟨VDPH.first, VDPM.second VDPM.main_bound⟩
