import Mathlib
import Main
import Conjectures.Goldbach.GrhProgressionError

section
open Finset Filter Real
open scoped ComplexConjugate
noncomputable section
namespace Window

def B (f : ℕ → ℂ) := (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
  ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b

def I (X H : ℝ) := Ioc ⌊X⌋₊ ⌊X+H⌋₊

lemma bounds {X H : ℝ} (hx : 0 ≤ X) {n : ℕ} (hn : n ∈ I X H) :
    X < n ∧ (n : ℝ) ≤ X + H := by
  obtain ⟨ha,hb⟩ := mem_Ioc.mp hn
  have h := (Nat.floor_lt hx).mp ha
  have : 0 ≤ X + H := by
    by_contra! hneg
    rw [Nat.floor_of_nonpos hneg.le] at hb
    omega
  exact ⟨h, (Nat.cast_le.mpr hb).trans (Nat.floor_le this)⟩

lemma uniqN {X H : ℝ} (hx : 0 ≤ X) {n m p : ℕ}
    (hn : n ∈ I X H) (hm : m ∈ I X H) (hp : H < p)
    (hd : p ∣ n+1) (he : p ∣ m+1) : n = m := by
  have lt : ∀ a b : ℕ, a ∈ I X H → b ∈ I X H → p ∣ a+1 → p ∣ b+1 → a ≤ b := by
    intro a b ha hb hda hdb
    by_contra! h
    have hle := Nat.le_of_dvd (show 0 < a+1-(b+1) by omega) (Nat.dvd_sub hda hdb)
    have h' : (p:ℝ) + b ≤ a := by exact_mod_cast (show p+b ≤ a by omega)
    linarith [(bounds hx ha).2, (bounds hx hb).1]
  exact le_antisymm (lt _ _ hn hm hd he) (lt _ _ hm hn he hd)

lemma uniqP {X H : ℝ} (hx : 0 ≤ X) (hh : 0 < H) (hs : X+H+1 < H*H)
    {n p q : ℕ} (hn : n ∈ I X H) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hl : H < p) (hr : H < q) (hd : p ∣ n+1) (he : q ∣ n+1) : p = q := by
  by_contra h
  have hle := Nat.le_of_dvd (Nat.succ_pos n)
    (((Nat.coprime_primes hp hq).mpr h).mul_dvd_of_dvd_of_dvd hd he)
  have h' : (p:ℝ)*q ≤ n+1 := by exact_mod_cast hle
  linarith [mul_lt_mul_of_pos_right hl hh, mul_lt_mul_of_pos_left hr (hh.trans hl), (bounds hx hn).2]

def good (X H : ℝ) : Finset ℕ := by
  classical
  exact (I X H).filter fun n => Squarefree n ∧ ∃ p : ℕ, Nat.Prime p ∧ H < p ∧ p ∣ n+1

lemma mem_good {X H : ℝ} {n : ℕ} : n ∈ good X H ↔
    n ∈ I X H ∧ Squarefree n ∧ ∃ p : ℕ, Nat.Prime p ∧ H < p ∧ p ∣ n+1 := by
  classical
  exact mem_filter

lemma signs {X H : ℝ} (hx : 0 ≤ X) (hh : 0 < H) (hs : X+H+1 < H*H)
    (g : ℕ → ℂ) (hg : ∀ n ∈ good X H, ‖g n‖ = 1) :
    ∃ f : ℕ → ℂ, B f ∧ f 1 = 1 ∧ ((good X H).card : ℝ) ≤
      ‖∑ n ∈ I X H, g n * f (n+1)‖ := by
  classical
  let P := fun p : ℕ => ∃ n ∈ good X H, H < p ∧ p ∣ n+1
  let w := fun (z : ℂ) (p : ℕ) => if h : P p then z * conj (g h.choose) else 1
  let F := fun (z : ℂ) (a : ℕ) => ∏ p ∈ a.primeFactors, w z p
  have valid : ∀ z : ℂ, ‖z‖ = 1 → B (F z) ∧ F z 1 = 1 := by
    intro z hz
    refine ⟨⟨?_,?_⟩,by simp [F]⟩
    · intro a _
      rw [show F z a = _ from rfl, norm_prod]
      apply le_of_eq
      apply prod_eq_one
      intro p _
      have hw : ‖w z p‖ = 1 := by
        unfold w
        split
        · next h => rw [norm_mul, hz, Complex.norm_conj, hg _ h.choose_spec.1, one_mul]
        · exact norm_one
      exact hw
    · intro a b _ _ hab
      unfold F
      rw [hab.primeFactors_mul, prod_union hab.disjoint_primeFactors]
  have eval : ∀ n ∈ good X H, ∀ z : ℂ, g n * F z (n+1) = z := by
    intro n hn z
    obtain ⟨hi,_,p,hp,hl,hd⟩ := mem_good.mp hn
    have h : P p := ⟨n,hn,hl,hd⟩
    have he : h.choose = n := uniqN hx (mem_good.mp h.choose_spec.1).1 hi hl h.choose_spec.2.2 hd
    have hF : F z (n+1) = w z p := by
      apply prod_eq_single
      · intro q hq hne
        apply dite_eq_right
        intro hhq
        exact hne (uniqP hx hh hs hi (Nat.prime_of_mem_primeFactors hq) hp
          hhq.choose_spec.2.1 hl (Nat.dvd_of_mem_primeFactors hq) hd)
      · exact fun hn' => (hn' (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩)).elim
    rw [hF, show w z p = z * conj (g n) by simp [w, h, he], mul_left_comm,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, hg n hn]
    simp
  let S := fun z : ℂ => ∑ n ∈ I X H, g n * F z (n+1)
  have diff : S 1 - S (-1) = ((good X H).card : ℂ) * 2 := by
    unfold S
    rw [← sum_sub_distrib]
    calc
      _ = ∑ _n ∈ good X H, (2:ℂ) := by
        have sub : good X H ⊆ I X H := fun _ h => (mem_good.mp h).1
        rw [← sum_subset sub (f := fun n => g n * F 1 (n+1) - g n * F (-1) (n+1)) (by
          intro n hi hn
          have hw : ∀ z : ℂ, F z (n+1) = 1 := by
            intro z
            apply prod_eq_one
            intro p hp
            apply dite_eq_right
            intro h
            exact hn ((uniqN hx (mem_good.mp h.choose_spec.1).1 hi h.choose_spec.2.1
              h.choose_spec.2.2 (Nat.dvd_of_mem_primeFactors hp)) ▸ h.choose_spec.1)
          rw [hw, hw, sub_self])]
        exact sum_congr rfl fun n hn => by rw [eval n hn, eval n hn]; norm_num
      _ = _ := by simp
  have t := norm_sub_le (S 1) (S (-1))
  rw [diff,norm_mul,Complex.norm_natCast] at t
  norm_num at t
  by_cases h : ((good X H).card : ℝ) ≤ ‖S 1‖
  · exact ⟨F 1,(valid 1 norm_one).1,(valid 1 norm_one).2,h⟩
  · have v := valid (-1) (by simp)
    exact ⟨F (-1),v.1,v.2,show ((good X H).card : ℝ) ≤ ‖S (-1)‖ by linarith⟩
end Window
end
end

section
open Finset Filter Real ArithmeticFunction
noncomputable section
namespace Window

def wt (n : ℕ) : ℝ := if Nat.Prime n then Real.log n else 0

lemma wt_nonneg (n : ℕ) : 0 ≤ wt n := by
  unfold wt
  split
  · next hp => exact log_nonneg (by exact_mod_cast hp.one_le)
  · exact le_rfl

lemma wt_le (n : ℕ) : wt n ≤ vonMangoldt n := by
  unfold wt
  split
  · next hp => exact (vonMangoldt_apply_prime hp).ge
  · exact vonMangoldt_nonneg

def AP (X E : ℝ) := ∀ (a b q r : ℕ), 2 ≤ a → a ≤ b → (b:ℝ) ≤ 3*X →
  0 < q → (q:ℝ) ≤ X → Nat.Coprime r q →
  |(∑ n ∈ Ioc a b with n % q = r % q, wt n) -
     ((b:ℝ) - a) / (q.totient:ℝ)| ≤ E

theorem ap_exists : ∃ C : ℝ, 1 ≤ C ∧ ∀ X : ℝ, 6 ≤ X → 1 ≤ log X →
    AP X (C * √X * log X ^ 2) := by
  obtain ⟨c,hc,h⟩ := Conjectures.Goldbach.GrhProgressionError LFunction_eq_zero_re
  refine ⟨100*c+10,by linarith,?_⟩
  intro X hx hl a b q r ha hab hb hq hqX hr
  have hx0 : 0 < X := by linarith
  have hlog : log (3*X) ≤ 2*log X := by
    rw [log_mul (by norm_num) hx0.ne']
    linarith [log_le_log (show (0:ℝ) < 3 by norm_num) (show (3:ℝ) ≤ X by linarith)]
  have hs : √(3*X) ≤ 2 * √X := by
    rw [sqrt_mul (by norm_num)]
    gcongr
    exact (sqrt_le_iff.mpr (by norm_num))
  let U := fun n : ℕ => ∑ i ∈ range (n+1) with i % q = r % q, vonMangoldt i
  have disc : ∀ n : ℕ, 2 ≤ n → (n:ℝ) ≤ 3*X →
      |U n - n / (q.totient:ℝ)| ≤ c * (2 * √X) * (4 * log X) ^ 2 := by
    intro n hn hnX
    have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have h0 : 1 ≤ 2 * (q:ℝ) * n := by nlinarith
    have hL : log (2 * (q:ℝ) * n) ≤ 4 * log X := by
      rw [show 4 * log X = log (X^4) by rw [log_pow]; norm_num]
      apply log_le_log (by linarith)
      calc
        _ ≤ 2 * X * (3*X) := by gcongr
        _ = 6 * X^2 := by ring
        _ ≤ X^2 * X^2 := by gcongr; nlinarith
        _ = X^4 := by ring
    apply (h q r n hq hr hn).trans
    have hnon := log_nonneg h0
    have hsn := (sqrt_le_sqrt hnX).trans hs
    gcongr
  have haX : (a:ℝ) ≤ 3*X := (Nat.cast_le.mpr hab).trans hb
  have da := abs_le.mp (disc a ha haX)
  have db := abs_le.mp (disc b (ha.trans hab) hb)
  let s := (Ioc a b).filter fun n => n % q = r % q
  have eq : ∑ n ∈ s, vonMangoldt n = U b - U a := by
    have hi : Ioc a b = Ico (a+1) (b+1) := by ext; simp
    simp only [s,U,hi, sum_filter, sum_Ico_eq_sub _ (Nat.succ_le_succ hab)]
  have hsub : s ⊆ Ioc 0 b := by
    intro n hn
    obtain ⟨h1,h2⟩ := mem_Ioc.mp (mem_filter.mp hn).1
    exact mem_Ioc.mpr ⟨by omega,h2⟩
  have corr : ∑ n ∈ s, (vonMangoldt n - wt n) ≤ 2*(2*√X)*(2*log X) := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 b, (vonMangoldt n - wt n) :=
        sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => sub_nonneg.mpr (wt_le n)
      _ = Chebyshev.psi b - Chebyshev.theta b := by
        simp only [sum_sub_distrib, Chebyshev.psi, Chebyshev.theta, Nat.floor_natCast, sum_filter,wt]
      _ ≤ 2 * √(b:ℝ) * Real.log b := Chebyshev.psi_sub_theta_le (by exact_mod_cast (show 1 ≤ b by omega))
      _ ≤ _ := by
        have hb' : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
        have hsb := (sqrt_le_sqrt hb).trans hs
        have hlb := (log_le_log (by linarith : 0 < (b:ℝ)) hb).trans hlog
        have hn := log_nonneg hb'
        gcongr
  rw [sum_sub_distrib,eq] at corr
  have le := sum_le_sum (s := s) (fun i _ => wt_le i)
  rw [eq] at le
  change |∑ n ∈ s, wt n - _| ≤ _
  rw [sub_div]
  have hx1 : 0 ≤ √X := sqrt_nonneg _
  have e : √X * log X ≤ √X * log X ^ 2 := by gcongr; nlinarith
  have ep : 0 ≤ c * √X * log X ^ 2 := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [da.1,da.2,db.1,db.2,le,corr,e,ep,
    show 0 ≤ √X * log X ^ 2 by positivity]
end Window
end
end

section
open Finset Filter Real
noncomputable section
namespace Window

def bad (a b k j : ℕ) := (Ioc a b).filter fun p =>
  Nat.Prime (j+1) ∧ (j+1)^2 ∣ k*p-1

lemma log_bound {X : ℝ} (hx : 6 ≤ X) {b : ℕ} (hb : (b:ℝ) ≤ 3*X)
    (p : ℕ) (hp : p ≤ b) : wt p ≤ 2*log X := by
  have hx0 : 0 < X := by linarith
  have h : log (3*X) ≤ 2*log X := by
    rw [log_mul (by norm_num) hx0.ne']
    linarith [log_le_log (show (0:ℝ) < 3 by norm_num) (show (3:ℝ) ≤ X by linarith)]
  unfold wt
  split
  · next hpr =>
      exact (log_le_log (by exact_mod_cast hpr.pos) ((Nat.cast_le.mpr hp).trans hb)).trans h
  · exact mul_nonneg (by norm_num) (log_nonneg (by linarith))

lemma small {a b k j : ℕ} {X E : ℝ}
    (ha : 2 ≤ a) (hab : a ≤ b) (hb : (b:ℝ) ≤ 3*X) (hk : 0 < k)
    (hj : 2 ≤ j) (hm : ((j:ℝ)+1)^2 ≤ X) (hE : 0 ≤ E) (h : AP X E) :
    ∑ p ∈ bad a b k j, wt p ≤ ((b:ℝ)-a)/((j:ℝ)*((j:ℝ)+1)) + E := by
  have hV : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  by_cases hn : (bad a b k j).Nonempty
  · obtain ⟨r,hr⟩ := hn
    have mod1 : ∀ p ∈ bad a b k j, k*p ≡ 1 [MOD (j+1)^2] := by
      intro p hp
      obtain ⟨hi,_,hd⟩ := mem_filter.mp hp
      have hp1 := (mem_Ioc.mp hi).1
      exact ((Nat.modEq_iff_dvd' (by exact Nat.mul_pos hk (by omega) : 1 ≤ k*p)).mpr hd).symm
    have hk' := Nat.coprime_of_mul_modEq_one r (mod1 r hr)
    have hr' := Nat.coprime_of_mul_modEq_one k (show r*k ≡ 1 [MOD (j+1)^2] by
      rw [mul_comm]; exact mod1 r hr)
    have hm' : (((j+1)^2:ℕ):ℝ) ≤ X := by push_cast; exact hm
    have hs := (abs_le.mp (h a b _ r ha hab hb (by positivity) hm' hr')).2
    rw [Nat.totient_prime_pow (mem_filter.mp hr).2.1 (by decide : 0 < 2)] at hs
    simp only [Nat.add_sub_cancel, Nat.reduceSub, pow_one, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hs
    rw [mul_comm ((j:ℝ)+1)] at hs
    refine le_trans ?_ (sub_le_iff_le_add'.mp hs)
    apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => wt_nonneg p)
    intro p hp
    exact mem_filter.mpr ⟨(mem_filter.mp hp).1,
      Nat.ModEq.cancel_left_of_coprime hk'.symm ((mod1 p hp).trans (mod1 r hr).symm)⟩
  · rw [not_nonempty_iff_eq_empty.mp hn, sum_empty]
    positivity

lemma large {a b k j : ℕ} {X : ℝ}
    (hx : 6 ≤ X) (ha : 2 ≤ a) (hb : (b:ℝ) ≤ 3*X) (hk : 0 < k)
    (hkb : (k:ℝ)*b ≤ 3*X) (hj : 1 ≤ j) :
    ∑ p ∈ bad a b k j, wt p ≤ (6*X*log X)/((j:ℝ)*((j:ℝ)+1)) := by
  let s := bad a b k j
  let f := fun p : ℕ => (k*p-1) / (j+1)^2
  have eq : ∀ p ∈ s, (j+1)^2 * f p = k*p-1 := fun p hp =>
    Nat.mul_div_cancel' (mem_filter.mp hp).2.2
  have pos : ∀ p ∈ s, 1 < k*p := by
    intro p hp
    have h1 := (mem_Ioc.mp (mem_filter.mp hp).1).1
    exact lt_of_lt_of_le (by omega : 1 < p) (Nat.le_mul_of_pos_left _ hk)
  have hc : s.card ≤ (Icc 1 (k*b / (j+1)^2)).card := by
    apply card_le_card_of_injOn f
    · intro p hp
      apply mem_Icc.mpr
      constructor
      · have h1 := eq p hp
        have h2 := pos p hp
        by_contra! h3
        rw [show f p = 0 by omega, mul_zero] at h1
        omega
      · exact Nat.div_le_div_right ((Nat.sub_le (k*p) 1).trans
          (Nat.mul_le_mul_left k (mem_Ioc.mp (mem_filter.mp hp).1).2))
    · intro p hp q hq he
      have he' := eq p hp
      rw [he,eq q hq] at he'
      have h1 := pos p hp
      have h2 := pos q hq
      exact Nat.eq_of_mul_eq_mul_left hk (by omega)
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  have hc1 : (s.card:ℝ)*((j:ℝ)+1)^2 ≤ (k:ℝ)*b := by
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0 < (j+1)^2)).mp hc
  have hc2 : (s.card:ℝ)*((j:ℝ)*(j+1)) ≤ 3*X := by
    apply le_trans _ (hc1.trans hkb)
    gcongr; nlinarith [(Nat.cast_nonneg (α := ℝ) j)]
  have hl := log_nonneg (by linarith : 1 ≤ X)
  have hj0 : (0:ℝ) < j := by exact_mod_cast (show 0 < j by omega)
  calc
    _ ≤ ∑ _p ∈ s, 2*log X :=
      sum_le_sum fun p hp => log_bound hx hb _ (mem_Ioc.mp (mem_filter.mp hp).1).2
    _ = (s.card:ℝ) * (2*log X) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity)).mpr
      linarith only [mul_le_mul_of_nonneg_right hc2 hl]

lemma telescoping (m n : ℕ) (hm : 0 < m) (A : ℝ) (hA : 0 ≤ A) :
    ∑ j ∈ Icc m n, A / ((j:ℝ)*(j+1)) ≤ A / m := by
  by_cases h : m ≤ n
  · calc
      _ = ∑ j ∈ Icc m n, ((-A / (↑(j+1:ℕ):ℝ)) - (-A / (j:ℝ))) := by
        apply sum_congr rfl
        intro j hj
        have hj0 := hm.trans_le (mem_Icc.mp hj).1
        push_cast
        field_simp
        ring
      _ = -A / (↑(n+1:ℕ):ℝ) - -A / m := sum_Icc_sub h (fun j => -A / (j:ℝ))
      _ ≤ _ := by
        rw [neg_div,neg_div]
        linarith [show 0 ≤ A / (↑(n+1:ℕ):ℝ) by positivity]
  · rw [Icc_eq_empty_of_lt (by omega), sum_empty]
    positivity
end Window
end
end

section
open Finset Filter Real
noncomputable section
namespace Window

def row (a b k : ℕ) := (Ioc a b).filter fun p => Nat.Prime p ∧ Squarefree (k*p-1)

lemma cover (a b k : ℕ) (ha : 2 ≤ a) (hk : 0 < k) (he : 2 ∣ k) (M : ℕ) :
    ∑ p ∈ Ioc a b, wt p ≤ (∑ p ∈ row a b k, wt p) +
      (∑ j ∈ Icc 2 M, ∑ p ∈ bad a b k j, wt p) +
      (∑ j ∈ Icc (M+1) (k*b), ∑ p ∈ bad a b k j, wt p) := by
  let u := fun p : ℕ => if Nat.Prime p ∧ Squarefree (k*p-1) then wt p else 0
  let v := fun (p j : ℕ) => if Nat.Prime (j+1) ∧ (j+1)^2 ∣ k*p-1 then wt p else 0
  have hv : ∀ p j, 0 ≤ v p j := by
    intro p j
    unfold v
    split <;> simp [wt_nonneg]
  have hu : ∀ p, 0 ≤ u p := by
    intro p
    unfold u
    split <;> simp [wt_nonneg]
  simp only [row, bad, sum_filter]
  rw [sum_comm (s := Icc 2 M), sum_comm (s := Icc (M+1) (k*b)), ← sum_add_distrib, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  change wt p ≤ u p + (∑ j ∈ Icc 2 M, v p j) + ∑ j ∈ Icc (M+1) (k*b), v p j
  have h1 : 0 ≤ ∑ j ∈ Icc 2 M, v p j := sum_nonneg fun j _ => hv p j
  have h2 : 0 ≤ ∑ j ∈ Icc (M+1) (k*b), v p j := sum_nonneg fun j _ => hv p j
  by_cases hpr : Nat.Prime p
  · by_cases hsf : Squarefree (k*p-1)
    · rw [show u p = wt p by simp [u,hpr,hsf]]
      linarith
    rw [Nat.squarefree_iff_prime_squarefree] at hsf
    push Not at hsf
    obtain ⟨r,hr,hd⟩ := hsf
    obtain ⟨hpa,hpb⟩ := mem_Ioc.mp hp
    have hkp : 1 < k*p := lt_of_lt_of_le (by omega : 1 < p) (Nat.le_mul_of_pos_left _ hk)
    have hrd := dvd_trans (dvd_mul_right r r) hd
    have hr3 : 3 ≤ r := by
      have hne : r ≠ 2 := by
        intro hr2
        rw [hr2] at hrd
        have hke : 2 ∣ k*p := dvd_mul_of_dvd_left he _
        omega
      have := hr.two_le
      omega
    have hrb := Nat.le_of_dvd (by omega : 0 < k*p-1) hrd
    have hpb' := Nat.mul_le_mul_left k hpb
    have ve : v p (r-1) = wt p := by
      simp [v,show r-1+1=r by omega, hr, pow_two, hd]
    by_cases hl : r-1 ≤ M
    · have hh := single_le_sum (f := v p) (fun j _ => hv p j)
        (show r-1 ∈ Icc 2 M from mem_Icc.mpr ⟨by omega,hl⟩)
      linarith [hu p]
    · have hh := single_le_sum (f := v p) (fun j _ => hv p j)
        (show r-1 ∈ Icc (M+1) (k*b) from mem_Icc.mpr ⟨by omega,by omega⟩)
      linarith [hu p]
  · rw [show wt p = 0 by simp [wt,hpr]]
    linarith [hu p]

lemma row_bound {X E : ℝ} {a b k M : ℕ}
    (hx : 6 ≤ X) (ha : 2 ≤ a) (hab : a ≤ b) (hb : (b:ℝ) ≤ 3*X)
    (hk : 0 < k) (he : 2 ∣ k) (hkb : (k:ℝ)*b ≤ 3*X)
    (hm : 2 ≤ M) (hmx : ((M:ℝ)+1)^2 ≤ X)
    (hE : 0 ≤ E) (h : AP X E)
    (err : 100*(M:ℝ)*E ≤ (b:ℝ)-a)
    (tail : 100*X*log X ≤ ((b:ℝ)-a)*(M:ℝ)) :
    (b:ℝ)-a ≤ 8*(row a b k).card * log X := by
  have hV : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
  have hm' : (2:ℝ) ≤ M := by exact_mod_cast hm
  have hlow := (abs_le.mp (h a b 1 0 ha hab hb (by decide) (by norm_num; linarith) (by decide))).1
  simp [Nat.mod_one] at hlow
  have hs : (∑ j ∈ Icc 2 M, ∑ p ∈ bad a b k j, wt p) ≤
      ((b:ℝ)-a)/2 + M*E := by
    calc
      _ ≤ ∑ j ∈ Icc 2 M, (((b:ℝ)-a)/((j:ℝ)*(j+1)) + E) := by
        apply sum_le_sum
        intro j hj
        obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
        exact small ha hab hb hk hj1 (by apply le_trans _ hmx; gcongr) hE h
      _ ≤ _ := by
        rw [sum_add_distrib,sum_const,nsmul_eq_mul]
        apply add_le_add
        · simpa using telescoping 2 M (by decide) _ hV
        · gcongr
          rw [Nat.card_Icc]
          omega
  have hl := log_nonneg (by linarith : 1 ≤ X)
  have hx0 : 0 < X := by linarith
  have ht : (∑ j ∈ Icc (M+1) (k*b), ∑ p ∈ bad a b k j, wt p) ≤ ((b:ℝ)-a)/10 := by
    calc
      _ ≤ ∑ j ∈ Icc (M+1) (k*b), (6*X*log X)/((j:ℝ)*(j+1)) := by
        apply sum_le_sum
        intro j hj
        exact large hx ha hb hk hkb (by have := (mem_Icc.mp hj).1; omega)
      _ ≤ _ := by
        apply le_trans (telescoping _ _ (by omega) _ (by positivity))
        rw [div_le_iff₀ (by positivity)]
        push_cast
        linarith [mul_nonneg hx0.le hl]
  have hu : ∑ p ∈ row a b k, wt p ≤ (row a b k).card * (2*log X) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun p hp => log_bound hx hb _ (mem_Ioc.mp (mem_filter.mp hp).1).2
  have herr := mul_le_mul_of_nonneg_right hm' hE
  linarith only [hV, hlow, cover a b k ha hk he M, hs, ht, hu, herr, err, hE]
end Window
end
end

section
open Finset Filter Real
noncomputable section
namespace Window

def lo (X : ℝ) (k : ℕ) := ⌊(X+1)/(k:ℝ)⌋₊
def hi (X H : ℝ) (k : ℕ) := ⌊(X+H+1)/(k:ℝ)⌋₊
def block (X H : ℝ) (i : ℕ) := row (lo X (2*i)) (hi X H (2*i)) (2*i)

lemma scale {X W P C H : ℝ}
    (hx : 6 ≤ X) (hl : 1 ≤ log X) (hP : 16 ≤ P) (hW : 1000 ≤ W)
    (hpw : P ≤ W) (hlw : log X ≤ W) (hC : 1 ≤ C) (hcw : C ≤ W)
    (hX : W^12 ≤ √X) (hH : H*P = X) (h : AP X (C*√X*log X^2)) :
    0 < H ∧ X+H+1 < H*H ∧ ∀ i : ℕ, 1 ≤ i → 4*(i:ℝ) ≤ P →
    H * (i:ℝ)⁻¹ ≤ 32 * (block X H i).card * log X := by
  have hx0 : 0 < X := by linarith
  have hp0 : 0 < P := by linarith
  have hw : 1 ≤ W := by linarith
  have hw0 : 0 < W := by linarith
  have hc0 : 0 < C := by linarith
  have hl0 : 0 < log X := by linarith
  have hh : 0 < H := pos_of_mul_pos_left (hH.symm ▸ hx0 : 0 < H*P) hp0.le
  have hhx : H ≤ X := by nlinarith
  have hroot : 3*P ≤ √X := by
    apply le_trans _ hX
    have e : W^2 ≤ W^12 := pow_le_pow_right₀ hw (by decide)
    nlinarith
  have big : 9*P^2 ≤ X := by nlinarith [sq_le_sq₀ (by positivity) (sqrt_nonneg X) |>.mpr hroot,sq_sqrt hx0.le]
  have hbig : 9*P ≤ H := by
    apply le_of_mul_le_mul_right _ hp0
    nlinarith
  have hs : X+H+1 < H*H := by nlinarith
  refine ⟨hh,hs,?_⟩
  intro i hi1 hip
  let k := 2*i
  let a := lo X k
  let b := hi X H k
  let M := ⌊W^4⌋₊
  have hk : 0 < k := by dsimp [k]; omega
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have hkp : (k:ℝ) ≤ P := by dsimp [k]; push_cast; linarith
  have hkw := hkp.trans hpw
  have hm : (M:ℝ) ≤ W^4 := Nat.floor_le (by positivity)
  have hm1 : W^4 < (M:ℝ)+1 := Nat.lt_floor_add_one _
  have hm2 : 2 ≤ M := by
    apply Nat.le_floor
    norm_num
    exact le_trans (by linarith : 2 ≤ W) (le_self_pow₀ hw (by decide))
  have hmx : ((M:ℝ)+1)^2 ≤ X := by
    apply (Real.le_sqrt (by positivity) hx0.le).mp
    apply le_trans _ hX
    have h5 : W^5 ≤ W^12 := pow_le_pow_right₀ hw (by decide)
    have h4 : 1 ≤ W^4 := one_le_pow₀ hw
    nlinarith only [hm,h4,h5,mul_le_mul_of_nonneg_right hW (show 0 ≤ W^4 by positivity)]
  have ha : 2 ≤ a := by
    apply Nat.le_floor
    apply (le_div_iff₀ hk0).mpr
    norm_num
    linarith
  have hab : a ≤ b := Nat.floor_mono (by gcongr; linarith : (X+1)/(k:ℝ) ≤ (X+H+1)/k)
  have hkb : (k:ℝ)*b ≤ 3*X := by
    have hfl : (b:ℝ) ≤ (X+H+1)/k := Nat.floor_le (by positivity)
    linarith [(le_div_iff₀ hk0).mp hfl]
  have hb : (b:ℝ) ≤ 3*X := by nlinarith [Nat.cast_nonneg (α := ℝ) b]
  have hV : H ≤ 2*((b:ℝ)-a)*k := by
    have hfl : (a:ℝ) ≤ (X+1)/k := Nat.floor_le (by positivity)
    have hfu : (X+H+1)/(k:ℝ) < (b:ℝ)+1 := Nat.lt_floor_add_one _
    linarith [(le_div_iff₀ hk0).mp hfl,(div_lt_iff₀ hk0).mp hfu]
  have hV2 : X ≤ 2*((b:ℝ)-a)*k*P := by
    linarith only [hH,mul_le_mul_of_nonneg_right hV hp0.le]
  have err : 100*(M:ℝ)*(C*√X*log X^2) ≤ (b:ℝ)-a := by
    apply le_of_mul_le_mul_right _ (show 0 < 2*(k:ℝ)*P by positivity)
    calc
      _ ≤ 100*W^4*(W*√X*W^2)*(2*W*W) := by gcongr
      _ = 200*W^9*√X := by ring
      _ ≤ W^12 * √X := by
        apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg _)
        have h10 : W^10 ≤ W^12 := pow_le_pow_right₀ hw (by decide)
        linarith only [h10,mul_le_mul_of_nonneg_right hW (show 0 ≤ W^9 by positivity),
          show 0 ≤ W^9 by positivity]
      _ ≤ √X * √X := by gcongr
      _ = X := Real.mul_self_sqrt hx0.le
      _ ≤ _ := by linarith only [hV2]
  have tail : 100*X*log X ≤ ((b:ℝ)-a)*M := by
    have hM : 200*(k:ℝ)*P*log X ≤ M := by
      calc
        _ ≤ 200*W*W*W := by gcongr
        _ ≤ _ := by
          have h3 : 1 ≤ W^3 := one_le_pow₀ hw
          linarith only [hm1,h3,mul_le_mul_of_nonneg_right hW (show 0 ≤ W^3 by positivity)]
    have hn : 0 ≤ (b:ℝ)-a := sub_nonneg.mpr (Nat.cast_le.mpr hab)
    linarith only [mul_le_mul_of_nonneg_right hV2 hl0.le, mul_le_mul_of_nonneg_left hM hn]
  have hr := row_bound hx ha hab hb hk (show 2 ∣ k from dvd_mul_right _ _) hkb hm2 hmx
    (by positivity) h err tail
  change H * (i:ℝ)⁻¹ ≤ 32 * (row a b k).card * log X
  rw [← div_eq_mul_inv,div_le_iff₀ (by exact_mod_cast hi1 : (0:ℝ) < i)]
  have hki : (k:ℝ) = 2*(i:ℝ) := by simp [k]
  rw [hki] at hV
  linarith only [hV,mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) i)]
end Window
end
end

section
open Finset Filter Real
noncomputable section
namespace Window

lemma count {X H P : ℝ} {N : ℕ}
    (hx : 6 ≤ X) (hh : 0 < H) (hs : X+H+1 < H*H)
    (hH : H*P = X) (hN : 4*(N:ℝ) ≤ P) :
    ∑ i ∈ Icc 1 N, (block X H i).card ≤ (good X H).card := by
  let s : Finset (Σ _ : ℕ, ℕ) := (Icc 1 N).sigma (block X H)
  let f := fun x : (Σ _ : ℕ, ℕ) => 2*x.1*x.2-1
  have hx0 : 0 ≤ X := by linarith
  have mem : ∀ x ∈ s, f x ∈ I X H ∧ Squarefree (f x) ∧ Nat.Prime x.2 ∧
      H < x.2 ∧ f x+1 = 2*x.1*x.2 := by
    rintro ⟨i,p⟩ hp
    obtain ⟨hii,hr⟩ := mem_sigma.mp hp
    change i ∈ Icc 1 N at hii
    change p ∈ row (lo X (2*i)) (hi X H (2*i)) (2*i) at hr
    obtain ⟨hw,hpr,hsf⟩ := mem_filter.mp hr
    obtain ⟨ha,hb⟩ := mem_Ioc.mp hw
    obtain ⟨hi1,hi2⟩ := mem_Icc.mp hii
    have hk : (0:ℝ) < ↑(2*i:ℕ) := by exact_mod_cast (by omega : 0 < 2*i)
    have h1 : X+1 < (p:ℝ)*↑(2*i:ℕ) :=
      (div_lt_iff₀ hk).mp ((Nat.floor_lt (by positivity : 0 ≤ (X+1)/↑(2*i:ℕ))).mp ha)
    have h2 : (p:ℝ)*↑(2*i:ℕ) ≤ X+H+1 :=
      (le_div_iff₀ hk).mp ((Nat.le_floor_iff (by positivity : 0 ≤ (X+H+1)/↑(2*i:ℕ))).mp hb)
    have hkP : (↑(2*i:ℕ):ℝ) ≤ P := by
      push_cast
      linarith [Nat.cast_le (α := ℝ) |>.mpr hi2, Nat.cast_nonneg (α := ℝ) i]
    have hpl : H < p := by
      apply lt_of_mul_lt_mul_right _ hk.le
      linarith only [hH,h1,mul_le_mul_of_nonneg_left hkP hh.le]
    have hpos : 1 ≤ 2*i*p := Nat.mul_pos (by omega) hpr.pos
    have eq : 2*i*p-1+1 = 2*i*p := by omega
    refine ⟨?_,hsf,hpr,hpl,eq⟩
    change 2*i*p-1 ∈ Ioc ⌊X⌋₊ ⌊X+H⌋₊
    rw [mem_Ioc,Nat.floor_lt hx0,Nat.le_floor_iff (by positivity),Nat.cast_sub hpos,
      Nat.cast_one,Nat.cast_mul]
    constructor <;> linarith
  rw [← card_sigma]
  apply card_le_card_of_injOn f
  · intro x hx'
    obtain ⟨hi,hf,hp,hl,he⟩ := mem x hx'
    exact mem_good.mpr ⟨hi,hf,x.2,hp,hl,he.symm ▸ dvd_mul_left _ _⟩
  · intro x hx' y hy' hxy
    obtain ⟨hi,_,hp,hl,he⟩ := mem x hx'
    obtain ⟨_,_,hq,hr,hf⟩ := mem y hy'
    rw [← hxy] at hf
    have hq' : x.2 = y.2 := uniqP hx0 hh hs hi hp hq hl hr
      (by rw [he]; exact dvd_mul_left _ _) (by rw [hf]; exact dvd_mul_left _ _)
    rw [← hq'] at hf
    have hi' := Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
      (Nat.eq_of_mul_eq_mul_right hp.pos (he.symm.trans hf))
    exact Sigma.ext hi' (heq_of_eq hq')

end Window
end
end

open Window Finset Filter Real

theorem Conjectures.Goldbach.Ogp03WindowLower : (by
  classical
  exact
    let B := fun f : ℕ → ℂ => (∀ n : ℕ, 0 < n → ‖f n‖ ≤ 1) ∧
      ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → f (a*b) = f a * f b
    ∀ D : ℝ, 0 < D → ∃ c X₀ : ℝ, 0 < c ∧ ∀ X : ℝ, X₀ ≤ X →
    let H := X / Real.log X ^ D
    ∀ g : ℕ → ℂ, B g → ((∀ n : ℕ, 0 < n → ‖g n‖ = 1) ∨ (∀ n, g n = ArithmeticFunction.moebius n)) →
    ∃ f : ℕ → ℂ, B f ∧ f 1 = 1 ∧ c*H*Real.log (Real.log X)/Real.log X ≤
    ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊X+H⌋₊, g n*f (n+1)‖) := by
  classical
  intro B D hD
  obtain ⟨C,hC,ap⟩ := ap_exists
  have ev : ∀ᶠ X : ℝ in atTop, 6 ≤ X ∧ 1000 ≤ log X ∧ C ≤ log X ∧
      16 ≤ log X ^ D ∧ (log X ^ (D+1))^12 ≤ √X := by
    have hlim := (isLittleO_log_rpow_rpow_atTop ((D+1)*(↑(12:ℕ):ℝ))
      (by norm_num : (0:ℝ) < 1/2)).bound (by norm_num : (0:ℝ) < 1)
    filter_upwards [eventually_ge_atTop (6:ℝ),tendsto_log_atTop.eventually (eventually_ge_atTop 1000),
      tendsto_log_atTop.eventually (eventually_ge_atTop C),
      ((tendsto_rpow_atTop hD).comp tendsto_log_atTop).eventually (eventually_ge_atTop 16),
      hlim] with X hx hl hc hp he
    refine ⟨hx,hl,hc,hp,?_⟩
    change ‖log X ^ ((D+1)*(↑(12:ℕ):ℝ))‖ ≤ 1 * ‖X ^ (1/2:ℝ)‖ at he
    rw [rpow_mul_natCast (by linarith : 0 ≤ log X), ← sqrt_eq_rpow, one_mul,
      Real.norm_eq_abs,Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)] at he
    exact (le_abs_self _).trans he
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.1 ev
  refine ⟨D/64,X₀,by positivity,?_⟩
  intro X hX H g _ hg
  obtain ⟨hx,hl,hc,hp,he⟩ := hX₀ X hX
  let P := log X ^ D
  let W := log X ^ (D+1)
  let Y := log X ^ (D/2)
  let N := ⌊Y⌋₊
  have hx0 : 0 < X := by linarith
  have hl0 : 0 < log X := by linarith
  have hp' : 16 ≤ P := hp
  have hp0 : 0 < P := by linarith
  have hl1 : 1 ≤ log X := by linarith
  have how : W = P*log X := by unfold W P; rw [rpow_add hl0,rpow_one]
  have hlw : log X ≤ W := by nlinarith
  have hpw : P ≤ W := by nlinarith
  have hH : H*P = X := div_mul_cancel₀ X hp0.ne'
  obtain ⟨hh,hs,hr⟩ := scale hx hl1 hp' (by linarith : 1000 ≤ W) hpw hlw hC
    (hc.trans hlw) he hH (ap X hx hl1)
  have hy : Y^2 = P := by
    unfold Y P
    rw [← rpow_mul_natCast hl0.le]
    congr 1
    push_cast
    ring
  have hy0 : 0 < Y := by unfold Y; positivity
  have hN : 4*(N:ℝ) ≤ P := by
    have hy4 : 4 ≤ Y := by nlinarith
    nlinarith [show (N:ℝ) ≤ Y from Nat.floor_le hy0.le]
  have hcard := count hx hh hs hH hN
  have harmonicLB : D/2*log (log X) ≤ ∑ i ∈ Icc 1 N, (i:ℝ)⁻¹ := by
    have h := log_le_harmonic_floor Y hy0.le
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    simpa only [N,Y,log_rpow hl0] using h
  have sumLB : H * (D/2*log (log X)) ≤ 32 * ((good X H).card:ℝ) * log X := by
    calc
      _ ≤ H * ∑ i ∈ Icc 1 N, (i:ℝ)⁻¹ := mul_le_mul_of_nonneg_left harmonicLB hh.le
      _ = ∑ i ∈ Icc 1 N, H * (i:ℝ)⁻¹ := mul_sum _ _ _
      _ ≤ ∑ i ∈ Icc 1 N, 32 * (block X H i).card * log X := by
        apply sum_le_sum
        intro i hi
        obtain ⟨h1,h2⟩ := mem_Icc.mp hi
        exact hr i h1 (le_trans (by gcongr) hN)
      _ ≤ _ := by
        rw [← sum_mul,← mul_sum,← Nat.cast_sum]
        gcongr
  have hg' : ∀ n ∈ good X H, ‖g n‖ = 1 := by
    intro n hn
    obtain ⟨hi,hsf,_⟩ := mem_good.mp hn
    rcases hg with h | h
    · exact h n (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1)
    · rw [h,ArithmeticFunction.moebius_apply_of_squarefree hsf]
      simp
  obtain ⟨f,hf,hf1,hf2⟩ := signs hx0.le hh hs g hg'
  refine ⟨f,hf,hf1,le_trans ?_ hf2⟩
  apply (div_le_iff₀ hl0).mpr
  linarith only [sumLB]
