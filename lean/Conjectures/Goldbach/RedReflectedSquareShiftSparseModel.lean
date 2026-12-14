import Mathlib

namespace SparseModel
open Finset

def digits : Finset ℕ := (range 25).filter fun d => d % 5 = 0 ∨ d % 5 = 4

lemma digit_mem {d : ℕ} : d ∈ digits ↔ d < 25 ∧ (d % 5 = 0 ∨ d % 5 = 4) := by
  simp [digits]

lemma step {d e u v h : ℕ} (hd : d ∈ digits) (he : e ∈ digits)
    (eq : 25*u+d+3*h^2 = 25*v+e) : 5 ∣ h := by
  rw [digit_mem] at hd he
  have hmod : (3*h^2) % 5 = 3 * (h % 5)^2 % 5 := by
    rw [Nat.mul_mod, Nat.pow_mod h, ← Nat.mul_mod]
  rw [Nat.dvd_iff_mod_eq_zero]
  have ht := Nat.mod_lt h (by decide : 0 < 5)
  generalize hx : h % 5 = t at *
  interval_cases t <;> norm_num at hmod <;> omega

lemma build (M : ℕ) (r : ℕ) : ∃ R : Finset ℕ,
    R.card = 10^r*M ∧
    (∀ u ∈ R, u < 25^r*M ∧ 25^r*M-1-u ∈ R) ∧
    ∀ u ∈ R, ∀ h : ℕ, u+3*h^2 ∈ R → 5^r ∣ h := by
  induction r with
  | zero =>
    refine ⟨range M, by simp, ?_, by simp⟩
    simp only [mem_range, pow_zero, one_mul]
    intros
    omega
  | succ r ih =>
    obtain ⟨R, hc, hb, hs⟩ := ih
    let f : ℕ × ℕ → ℕ := fun p => 25*p.1+p.2
    refine ⟨(R ×ˢ digits).image f, ?_, ?_, ?_⟩
    · have hi : Set.InjOn f ↑(R ×ˢ digits) := by
        rintro ⟨u,d⟩ hud ⟨v,e⟩ hve h
        have hd := (digit_mem.mp (mem_product.mp hud).2).1
        have he := (digit_mem.mp (mem_product.mp hve).2).1
        change 25*u+d = 25*v+e at h
        exact Prod.ext (by dsimp; omega) (by dsimp; omega)
      rw [card_image_of_injOn hi, card_product, hc, show digits.card = 10 by decide, pow_succ]
      ring
    · intro x hx
      obtain ⟨⟨u,d⟩, hud, rfl⟩ := mem_image.mp hx
      obtain ⟨hu, hd⟩ := mem_product.mp hud
      obtain ⟨h1,h2⟩ := hb u hu
      rw [digit_mem] at hd
      rw [pow_succ', mul_assoc]
      constructor
      · change 25*u+d < 25*(25^r*M)
        omega
      · refine mem_image.mpr ⟨(25^r*M-1-u,24-d), mem_product.mpr ⟨h2, digit_mem.mpr ?_⟩, ?_⟩
        · dsimp; omega
        · dsimp [f]; omega
    · intro x hx h hy
      obtain ⟨⟨u,d⟩, hud, rfl⟩ := mem_image.mp hx
      obtain ⟨⟨v,e⟩, hve, eq⟩ := mem_image.mp hy
      obtain ⟨hu, hd⟩ := mem_product.mp hud
      obtain ⟨hv, he⟩ := mem_product.mp hve
      change 25*v+e = 25*u+d+3*h^2 at eq
      obtain ⟨k, rfl⟩ := step hd he eq.symm
      rw [pow_succ']
      apply mul_dvd_mul_left
      apply hs u hu k
      rw [show u+3*k^2 = v by
        rw [digit_mem] at hd he
        rw [mul_pow] at eq
        norm_num at eq
        omega]
      exact hv

lemma odd_set (M r n : ℕ) (hn : n = 2*(25^r*M)) :
    ∃ S : Finset ℕ, S ⊆ Icc 1 (n-1) ∧ (∀ x ∈ S, Odd x ∧ n-x ∈ S) ∧
    S.card = 10^r*M ∧ (∀ x ∈ S, ∀ h : ℕ, x+6*h^2 ∈ S → 5^r ∣ h) := by
  obtain ⟨R,hc,hb,hs⟩ := build M r
  refine ⟨R.image (fun y => 2*y+1), ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    have := (hb u hu).1
    rw [mem_Icc]
    omega
  · intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨hlt,href⟩ := hb u hu
    exact ⟨⟨u,rfl⟩, mem_image.mpr ⟨_,href,by omega⟩⟩
  · rw [card_image_of_injOn, hc]
    intro x _ y _ eq
    dsimp at eq
    omega
  · intro x hx h hy
    obtain ⟨u, hu, rfl⟩ := mem_image.mp hx
    obtain ⟨v, hv, eq⟩ := mem_image.mp hy
    apply hs u hu h
    rwa [show u+3*h^2 = v by omega]

lemma count (S : Finset ℕ) (D H : ℕ)
    (hs : ∀ x ∈ S, ∀ h : ℕ, x+6*h^2 ∈ S → D ∣ h) :
    D * (∑ h ∈ Icc 1 H, (S.filter fun x => x+6*h^2 ∈ S).card) ≤ H*S.card := by
  have sub : ((Icc 1 H).filter fun h => D ∣ h) ⊆ (Icc 1 (H/D)).image (fun k => k*D) := by
    intro h hh
    obtain ⟨hh1,hh2⟩ := mem_filter.mp hh
    obtain ⟨h1,h2⟩ := mem_Icc.mp hh1
    have he : h/D*D = h := Nat.div_mul_cancel hh2
    refine mem_image.mpr ⟨h/D, mem_Icc.mpr ⟨?_,Nat.div_le_div_right h2⟩, he⟩
    by_contra! ht
    rw [Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ht), zero_mul] at he
    omega
  have hc := (card_le_card sub).trans card_image_le
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  calc
    _ ≤ D * (∑ h ∈ Icc 1 H, if D ∣ h then S.card else 0) := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro h _
      split
      · exact card_filter_le _ _
      · next hn =>
        have he : (S.filter fun x => x+6*h^2 ∈ S) = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          intro x hx
          obtain ⟨h1,h2⟩ := mem_filter.mp hx
          exact hn (hs x h1 h h2)
        rw [he, card_empty]
    _ ≤ H*S.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, ← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left D hc).trans (Nat.mul_div_le H D))

open Filter

lemma parameters (X : ℕ) : ∃ n r M : ℕ, X ≤ n ∧ 4 ≤ n ∧ n = 2*(25^r*M) ∧
    10 ≤ r ∧ (5/2 : ℝ)^r ≤ (Real.log n)^2 ∧ (Real.log n)^2 < (5/2 : ℝ)^(r+1) := by
  have tn : Tendsto (fun m : ℕ => 2*25^m) atTop (atTop : Filter ℕ) := by
    apply tendsto_atTop_mono (f := fun m : ℕ => 25^m) (fun m => by omega)
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide)
  have tl : Tendsto (fun m : ℕ => Real.log (↑(2*25^m : ℕ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp tn)
  have ts := tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 5/2 by norm_num)
  obtain ⟨m,hX,h4,hL,hm,he⟩ := ((tn.eventually (eventually_ge_atTop X)).and
    ((tn.eventually (eventually_ge_atTop 4)).and
    ((tl.eventually (eventually_ge_atTop (100 : ℝ))).and
    ((eventually_ge_atTop (1 : ℕ)).and (ts.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/625))))))).exists
  let n : ℕ := 2*25^m
  let L := Real.log (n : ℝ)
  change 100 ≤ L at hL
  have hlarge : (5/2 : ℝ)^10 ≤ L^2 := by nlinarith
  have hsmall : L^2 ≤ (5/2 : ℝ)^m := by
    have hl : L ≤ 25*(m : ℝ) := by
      dsimp [L,n]
      push_cast
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 25)
      have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    change (m : ℝ)^2 / (5/2)^m < 1/625 at he
    have hh := (div_lt_iff₀ (by positivity : (0 : ℝ) < (5/2)^m)).mp he
    nlinarith [pow_le_pow_left₀ (show 0 ≤ L by linarith) hl 2]
  obtain ⟨r,hr,hr'⟩ := exists_nat_pow_near (show 1 ≤ L^2 by nlinarith) (show (1 : ℝ) < 5/2 by norm_num)
  have hrm := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 5/2)).mp (hr.trans hsmall)
  have hr10 : 10 ≤ r := by
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 5/2)).mp (hlarge.trans_lt hr')
    omega
  refine ⟨n,r,25^(m-r),hX,h4,?_,hr10,hr,hr'⟩
  rw [← pow_add, Nat.add_sub_of_le hrm]

lemma saving (L : ℝ) (r : ℕ) (hr : 10 ≤ r) (hl : L^2 < (5/2 : ℝ)^(r+1)) :
    L^5 < 2*(5/2 : ℝ)^r*5^r := by
  have hp : (5/2 : ℝ)^5 ≤ 4*(8/5 : ℝ)^r := by
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 8/5) hr
    linarith
  have hsq : (L^5)^2 < (2*(5/2 : ℝ)^r*5^r)^2 := by
    calc
      (L^5)^2 = (L^2)^5 := by ring
      _ < ((5/2 : ℝ)^(r+1))^5 := pow_lt_pow_left₀ hl (sq_nonneg _) (by decide)
      _ = (5/2 : ℝ)^5 * ((5/2 : ℝ)^5)^r := by rw [pow_succ _ r, mul_pow, ← pow_mul, mul_comm r, pow_mul, mul_comm]
      _ ≤ (4*(8/5 : ℝ)^r) * ((5/2 : ℝ)^5)^r := mul_le_mul_of_nonneg_right hp (by positivity)
      _ = (2*(5/2 : ℝ)^r*5^r)^2 := by
        rw [mul_assoc, ← mul_pow, mul_pow _ _ 2, mul_pow _ _ 2, ← pow_mul _ r 2, ← pow_mul _ r 2, Nat.mul_comm r 2, pow_mul, pow_mul, mul_assoc (2^2 : ℝ), ← mul_pow _ _ r]
        norm_num
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

end SparseModel

open SparseModel

theorem Conjectures.Goldbach.RedReflectedSquareShiftSparseModel : (by
  classical
  exact
    ∀ X : ℕ, ∃ n : ℕ, X ≤ n ∧ 4 ≤ n ∧ Even n ∧
      ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (n-1) ∧
        (∀ x ∈ S, Odd x ∧ n-x ∈ S) ∧
        (n : ℝ) ≤ 4 * (Real.log (n : ℝ))^2 * (S.card : ℝ) ∧
        (Real.log (n : ℝ))^2 * (S.card : ℝ) ≤ 2 * (n : ℝ) ∧
        let H := Nat.sqrt (Nat.sqrt n)
        let T := ∑ h ∈ Finset.Icc 1 H, (S.filter fun x => x + 6*h^2 ∈ S).card
        (Real.log (n : ℝ))^5 * (T : ℝ) < (n : ℝ) * (H : ℝ)) := by
  classical
  intro X
  obtain ⟨n,r,M,hX,h4,hn,hr,hlo,hhi⟩ := parameters X
  obtain ⟨S,hsub,href,hcard,hs⟩ := odd_set M r n hn
  have he : (n : ℝ) = 2 * (5/2 : ℝ)^r * S.card := by
    rw [hn,hcard]
    push_cast
    rw [mul_assoc, ← mul_assoc ((5/2 : ℝ)^r), ← mul_pow]
    norm_num
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hsp : (0 : ℝ) < S.card := by
    by_contra! h
    have hz := le_antisymm h (by positivity)
    rw [hz,mul_zero] at he
    linarith
  refine ⟨n,hX,h4,⟨25^r*M,by rw [hn,two_mul]⟩,S,hsub,href,?_,?_,?_⟩
  · have := mul_le_mul_of_nonneg_right hlo hsp.le
    nlinarith [mul_nonneg (sq_nonneg (Real.log (n : ℝ))) hsp.le]
  · rw [pow_succ _ r] at hhi
    have := mul_lt_mul_of_pos_right hhi hsp
    nlinarith
  · let H := Nat.sqrt (Nat.sqrt n)
    let T := ∑ h ∈ Finset.Icc 1 H, (S.filter fun x => x+6*h^2 ∈ S).card
    have ht : (5 : ℝ)^r * T ≤ (H : ℝ)*S.card := by
      exact_mod_cast count S (5^r) H hs
    have hH : (0 : ℝ) < H := by
      exact_mod_cast (Nat.sqrt_pos.mpr (Nat.sqrt_pos.mpr (by omega : 0 < n)))
    have hl := saving _ r hr hhi
    have hl0 := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
    apply lt_of_mul_lt_mul_left _ (show (0 : ℝ) ≤ 5^r by positivity)
    calc
      (5 : ℝ)^r * ((Real.log (n : ℝ))^5 * T) = (Real.log (n : ℝ))^5 * (5^r * T) := by ring
      _ ≤ (Real.log (n : ℝ))^5 * ((H : ℝ)*S.card) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ < (2*(5/2 : ℝ)^r*5^r) * ((H : ℝ)*S.card) := mul_lt_mul_of_pos_right hl (by positivity)
      _ = 5^r * ((n : ℝ)*H) := by rw [he]; ring
