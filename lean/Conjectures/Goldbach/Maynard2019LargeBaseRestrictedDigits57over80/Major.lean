import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Reduction

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical

open Maynard2019PrimesMissingDecimalDigit

def near (X B a d : ℕ) (u : ℤ) : Prop :=
  1 ≤ d ∧ d ≤ B ∧ |(d:ℝ)*a - (X:ℝ)*u| ≤ B

def smoothArc (q k B a : ℕ) : Prop :=
  ∃ d : ℕ, ∃ u : ℤ, near (q^k) B a d u ∧ ∃ i : ℕ, (d:ℤ) ∣ u * (q:ℤ)^i

def otherArc (q k B a : ℕ) : Prop :=
  ∃ d : ℕ, ∃ u : ℤ, near (q^k) B a d u ∧ ∀ i : ℕ, ¬ (d:ℤ) ∣ u * (q:ℤ)^i

def majorSet (X B : ℕ) := (range X).filter (fun a => ∃ d u, near X B a d u)
def otherSet (q k B : ℕ) := (range (q^k)).filter (otherArc q k B)
def smoothSet (q k B : ℕ) := (range (q^k)).filter (smoothArc q k B)

lemma major_count {X B : ℕ} (hb : 1 ≤ B) :
    (majorSet X B).card ≤ 15 * B^3 := by
  let V := (Icc 1 B) ×ˢ ((Icc (-(2*(B:ℤ))) (2*(B:ℤ))) ×ˢ (Icc (-(B:ℤ)) (B:ℤ)))
  let g : ℕ × ℤ × ℤ → ℕ := fun p => ((X:ℤ)*p.2.1+p.2.2).toNat / p.1
  have hs : majorSet X B ⊆ V.image g := by
    intro a ha
    obtain ⟨ha',d,u,hd,hd',hr⟩ := mem_filter.mp ha
    let r : ℤ := (d:ℤ)*a - (X:ℤ)*u
    have hr' : |r| ≤ B := by unfold r; exact_mod_cast hr
    have hx := mem_range.mp ha'
    have hX : (1:ℤ) ≤ X := by omega
    have hdu : |(X:ℤ)*u| ≤ (X:ℤ)*(2*B) := by
      have hh : (d:ℤ)*a ≤ B*(X:ℤ) := by gcongr
      have hh' := abs_le.mp hr'
      unfold r at hh'
      rw [abs_le]
      constructor <;> nlinarith [hh'.1,hh'.2]
    have hu : |u| ≤ 2*(B:ℤ) := by
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg X)] at hdu
      exact le_of_mul_le_mul_left hdu (by omega)
    refine mem_image.mpr ⟨(d,u,r),mem_product.mpr ⟨mem_Icc.mpr ⟨hd,hd'⟩,
      mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp hu),mem_Icc.mpr (abs_le.mp hr')⟩⟩,?_⟩
    change ((X:ℤ)*u+r).toNat/d = a
    rw [show (X:ℤ)*u+r = ↑(d*a:ℕ) by unfold r; push_cast;ring, Int.toNat_natCast]
    exact Nat.mul_div_cancel_left a hd
  have h1 : (Icc (-(2*(B:ℤ))) (2*(B:ℤ))).card ≤ 5*B := by rw [Int.card_Icc]; omega
  have h2 : (Icc (-(B:ℤ)) (B:ℤ)).card ≤ 3*B := by rw [Int.card_Icc]; omega
  apply (card_le_card hs).trans
  apply card_image_le.trans
  unfold V
  rw [card_product,card_product,Nat.card_Icc, Nat.add_sub_cancel]
  exact (Nat.mul_le_mul_left B (Nat.mul_le_mul h1 h2)).trans_eq (by ring)

lemma near_distance {q k B a d : ℕ} {u : ℤ} (hq : 1 < q)
    (h : near (q^k) B a d u) {i : ℕ} (hne : ¬ (d:ℤ) ∣ u*(q:ℤ)^i)
    (hi : (2:ℝ)*B * (q:ℝ)^i ≤ (q:ℝ)^k) :
    1/2 ≤ distInt ((a:ℝ)/(q:ℝ)^k * (q:ℝ)^i) * d := by
  let x := (a:ℝ)/(q:ℝ)^k * (q:ℝ)^i
  let z := round x
  have he : u*(q:ℤ)^i - (d:ℤ)*z ≠ 0 := fun hh => hne ⟨z,sub_eq_zero.mp hh⟩
  have hh : (1:ℝ) ≤ |(u:ℝ)*(q:ℝ)^i - (d:ℝ)*z| := by exact_mod_cast Int.one_le_abs he
  have hp : 0 < (q:ℝ)^k := by positivity
  have hr := h.2.2
  rw [Nat.cast_pow] at hr
  have h1 : |(u:ℝ)*(q:ℝ)^i - d*x| ≤ 1/2 := by
    rw [abs_sub_comm, show (d:ℝ)*x - u*(q:ℝ)^i =
      ((d:ℝ)*a - (q:ℝ)^k*u)*(q:ℝ)^i / (q:ℝ)^k by unfold x;field_simp,
      abs_div,abs_mul,abs_of_pos hp,abs_of_nonneg (by positivity : 0 ≤ (q:ℝ)^i),
      div_le_iff₀ hp]
    exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans (by linarith)
  have h2 := abs_sub_le ((u:ℝ)*(q:ℝ)^i) (d*x) (d*(z:ℝ))
  rw [← mul_sub, abs_mul (d:ℝ), abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ))] at h2
  change 1/2 ≤ |x-(z:ℝ)| * d
  linarith

lemma other_point {q m k B a r : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q)
    (hB : 2 * B ≤ q^r) (hr : r*(r+1) ≤ k/2) (ha : otherArc q k B a) :
    W q m k a ≤ decay q m ^ r := by
  obtain ⟨d,u,h,hn⟩ := ha
  refine (F_truncate (by omega) (by omega) hmq (by omega : r*(r+1) ≤ k) _).trans
    (F_blocks hq hm hmq _ r r ?_)
  intro i hi
  have hl : r+i ≤ k := by
    have he : r ≤ r*(r+1) := by nlinarith
    omega
  have h1 : 2*(B:ℝ)*(q:ℝ)^i ≤ (q:ℝ)^k := by
    have hh := (Nat.mul_le_mul_right (q^i) hB).trans
      (show (q:ℕ)^r * q^i ≤ q^k by rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) hl)
    exact_mod_cast hh
  have hd : (d:ℝ) ≤ (q:ℝ)^r := by
    exact_mod_cast (by have hle := h.2.1; omega : d ≤ q^r)
  exact (near_distance hq h (hn i) h1).trans
    (mul_le_mul_of_nonneg_left hd (distInt_nonneg _))

def baseWindow (q k P : ℕ) := levels (q^k)^P

lemma window_bound (q k P : ℕ) (hq : 1 < q) (hk : 2 ≤ k) :
    baseWindow q k P ≤ ((6*q+6) * (k/2))^P := by
  have hh := count_levels hq (by omega : 1 ≤ k)
  simp only [dyads,card_range] at hh
  have hle : k ≤ 3*(k/2) := by omega
  have h := Nat.mul_le_mul_left q hle
  apply Nat.pow_le_pow_left
  unfold levels
  nlinarith [show 1 ≤ k/2 by omega]

lemma window_size {q : ℕ} (hq : 1 < q) (P : ℕ) :
    ∀ᶠ k : ℕ in atTop, 2 * baseWindow q k P ≤ q^(blockLength (k/2)) := by
  have hq' : (1:ℝ)<q := by exact_mod_cast hq
  have ht : Tendsto (fun k : ℕ => k/2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with k hk
    omega
  have h := subexponential (by positivity) (inv_lt_one_of_one_lt₀ hq') P
    (2 * (↑(6*q+6:ℕ):ℝ)^P) (by positivity)
  filter_upwards [ht.eventually h,eventually_ge_atTop (2:ℕ)] with k hh hk
  rw [inv_pow,← div_eq_mul_inv,div_le_one (by positivity),mul_assoc,← mul_pow] at hh
  exact (Nat.mul_le_mul_left 2 (window_bound q k P hq hk)).trans (by exact_mod_cast hh)

theorem other_small {q m : ℕ} (hq : 1 < q) (hm : 2 ≤ m) (hmq : m ≤ q) (P A : ℕ) :
    ∀ᶠ k : ℕ in atTop, ∑ a ∈ otherSet q k (baseWindow q k P), W q m k a ≤ 1/(k:ℝ)^A := by
  obtain ⟨hp,hdec⟩ := decay_spec hq hm
  have ht : Tendsto (fun k : ℕ => k/2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (2*b)] with k hk
    omega
  let c := (↑(6*q+6:ℕ):ℝ)
  have hc : 0 < c := by unfold c; positivity
  have h := subexponential hp.le hdec (P*3+A) (15*(c^P)^3*3^A) (by positivity)
  filter_upwards [ht.eventually h, window_size hq P, eventually_ge_atTop (8:ℕ)] with k hh hw hk
  let B := baseWindow q k P
  let r := blockLength (k/2)
  let S := otherSet q k B
  have hr := (blockLength_size (show 4 ≤ k/2 by omega)).2.1
  have hB : 1 ≤ B := Nat.one_le_pow _ _ (by have := levels_three (q^k); omega)
  have hsub : S ⊆ majorSet (q^k) B := by
    intro a ha
    obtain ⟨hh',d,u,h₁,_⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨hh',d,u,h₁⟩
  have hc' : S.card ≤ 15 * (((6*q+6) * (k/2))^P)^3 :=
    ((card_le_card hsub).trans (major_count hB)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (window_bound q k P hq (by omega)) _))
  have hcR : (S.card:ℝ) ≤ 15 * ((c * (↑(k/2:ℕ):ℝ))^P)^3 := by
    unfold c; exact_mod_cast hc'
  have hk3 : (k:ℝ) ≤ 3*(↑(k/2:ℕ):ℝ) := by exact_mod_cast (by omega : k ≤ 3*(k/2))
  have hlo := sum_le_card_nsmul S (W q m k) (decay q m ^ r)
    (fun _ ha => other_point hq hm hmq hw hr (mem_filter.mp ha).2)
  rw [nsmul_eq_mul] at hlo
  apply hlo.trans
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hcR (pow_nonneg hp.le r))
    (pow_le_pow_left₀ (by positivity) hk3 A) (by positivity) (by positivity))
  rw [pow_add,pow_mul] at hh
  unfold r
  rw [mul_pow,mul_pow,mul_pow]
  linarith only [hh]

lemma other_or_minor {q k a A : ℕ}
    (h : ¬smoothArc q k (baseWindow q k (100*A+1000)) a) :
    otherArc q k (baseWindow q k (100*A+1000)) a ∨ minor (q^k) A a := by
  by_cases hmin : minor (q^k) A a
  · exact Or.inr hmin
  left
  unfold minor at hmin
  obtain ⟨d,u,hd,hd',hu⟩ := not_not.mp hmin
  have he : (↑(baseWindow q k (100*A+1000)):ℝ) = cut (levels (q^k)) A := by
    simp only [baseWindow,Nat.cast_pow,cut]
  have hnear : near (q^k) (baseWindow q k (100*A+1000)) a d u :=
    ⟨hd,Nat.cast_le.mp (hd'.trans_eq he.symm),hu.trans_eq he.symm⟩
  exact ⟨d,u,hnear,fun i hi => h ⟨d,u,hnear,i,hi⟩⟩

lemma non_smooth_total {q m k A : ℕ}
    (hq : 1 < q) (hk : 2 ≤ k)
    (hother : ∑ a ∈ otherSet q k (baseWindow q k (100*A+1000)), W q m k a ≤
      1/(k:ℝ)^(A+2))
    (S : ℕ → ℝ)
    (hs : ∀ a, S a ≤ 4 * ((↑(q^k:ℕ)):ℝ))
    (hminor : ∀ T ⊆ range (q^k), (∀ a ∈ T, minor (q^k) A a) →
      (∑ a ∈ T, W q m k a * S a) ≤ (↑(q^k:ℕ):ℝ)/(levels (q^k):ℝ)^A)
    (E : Finset ℕ) (he : E ⊆ range (q^k))
    (ho : ∀ a ∈ E, ¬smoothArc q k (baseWindow q k (100*A+1000)) a) :
    ∑ a ∈ E, W q m k a * S a ≤ 2*(↑(q^k:ℕ):ℝ)/(k:ℝ)^A := by
  let X := (↑(q^k:ℕ):ℝ)
  have hx : 0 < X := by unfold X; positivity
  have hlev : (k:ℝ) ≤ levels (q^k) := by
    have hl : k ≤ Nat.log 2 (q^k) :=
      Nat.le_log_of_pow_le (by norm_num) (Nat.pow_le_pow_left hq k)
    exact_mod_cast (show k ≤ levels (q^k) by unfold levels;omega)
  let T := E.filter (fun a => ¬ minor (q^k) A a)
  have hsub : T ⊆ otherSet q k (baseWindow q k (100*A+1000)) := by
    intro a ha
    obtain ⟨ha',hno⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨he ha',(other_or_minor (ho a ha')).resolve_right hno⟩
  have hb : ∑ a ∈ T, W q m k a * S a ≤ X/(k:ℝ)^A := by
    calc
      _ ≤ ∑ a ∈ T, W q m k a * (4*X) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hs a) (F_nonneg _ _ _ _)
      _ ≤ 1/(k:ℝ)^(A+2)*(4*X) := by
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right
          ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => F_nonneg _ _ _ _)).trans hother) (by positivity)
      _ ≤ _ := by
        rw [pow_add]
        have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
        field_simp
        nlinarith
  rw [← sum_filter_add_sum_filter_not E (minor (q^k) A)]
  have ht := hminor (E.filter (minor (q^k) A)) ((filter_subset _ _).trans he)
    (fun a ha => (mem_filter.mp ha).2)
  have h1 : X/(levels (q^k):ℝ)^A ≤ X/(k:ℝ)^A :=
    div_le_div_of_nonneg_left hx.le (by positivity) (pow_le_pow_left₀ (by positivity) hlev _)
  exact (add_le_add (ht.trans h1) hb).trans_eq (by unfold X;ring)

theorem non_smooth_box {q m : ℕ} (hf : Fine q m) (hm : 2 ≤ m) (hmq : m ≤ q)
    (A : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      let X := q^k
      ∀ lo hi n : ℕ, lo ≤ hi →
      (X:ℝ)^((9:ℝ)/25) ≤ n →
      (n:ℝ) ≤ (X:ℝ)^((42495:ℝ)/100000) →
      (↑(hi-lo+1:ℕ):ℝ)*n ≤ 4*(X:ℝ) →
      ∀ J : Finset ℕ, (∀ j ∈ J, 1 ≤ j ∧ j ≤ n) →
      ∀ α β : ℕ → ℂ, (∀ i ∈ Icc lo hi, ‖α i‖ ≤ 1) → (∀ j ∈ J, ‖β j‖ ≤ 1) →
      ∀ E : Finset ℕ, E ⊆ range X →
      (∀ a ∈ E, ¬smoothArc q k (baseWindow q k (100*A+1000)) a) →
      (∑ a ∈ E, W q m k a * bilinear X lo hi J α β a) ≤
        2*(X:ℝ)/(k:ℝ)^A := by
  filter_upwards [eventually_ready hf (by omega) hmq A,
    other_small hf.base hm hmq (100*A+1000) (A+2), eventually_ge_atTop 2] with k hr ho hk
  intro X lo hi n h hn1 hn2 hprod J hj α β ha hb E hE hmin
  exact non_smooth_total hf.base hk ho _ (bilinear_trivial h hprod hj ha hb)
    (fun _ hT hminor => total_bound hr hT (bin_bound hr h hn1 hn2 hprod hj ha hb hT hminor)
      (fun _ => norm_nonneg _) (bilinear_trivial h hprod hj ha hb)) E hE hmin

-- Reducing an admissible center leaves only primes dividing the radix.
lemma smooth_reduce {q k B a : ℕ} (hs : smoothArc q k B a) :
    ∃ d : ℕ, ∃ u : ℤ, near (q^k) B a d u ∧ ∃ i : ℕ, d ∣ q^i := by
  obtain ⟨d,u,⟨hd,hd',herr⟩,i,hdv⟩ := hs
  obtain ⟨r,z,hr,hrd,he,hdiv⟩ := reduced_denom hd u
  obtain ⟨v,hv⟩ := hdv
  have hq : r ∣ q^i := hdiv _ v (by rw [Nat.cast_pow,mul_comm ((q:ℤ)^i),hv])
  refine ⟨r,z,⟨hr,hrd.trans hd',?_⟩,i,hq⟩
  have heq : (d:ℝ)*z = (r:ℝ)*u := by exact_mod_cast he
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (d:ℝ))
  calc
    _ = (r:ℝ)*|(d:ℝ)*a-(↑(q^k:ℕ):ℝ)*u| := by
      rw [← abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ)),← abs_mul,
        ← abs_of_nonneg (Nat.cast_nonneg r : 0 ≤ (r:ℝ)),← abs_mul]
      rw [abs_of_nonneg (Nat.cast_nonneg r : 0 ≤ (r:ℝ)),abs_of_nonneg (Nat.cast_nonneg d : 0 ≤ (d:ℝ))]
      congr 1
      linear_combination -(↑(q^k:ℕ):ℝ) * heq
    _ ≤ _ := mul_le_mul (Nat.cast_le.mpr hrd) herr (abs_nonneg _) (by positivity)

lemma smooth_pow {q d i k : ℕ} (hd : 0 < d) (h : d ∣ q^i)
    (hk : d ≤ 2^k) : d ∣ q^k := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p j hp hj
  by_cases h0 : j = 0
  · simp [h0]
  have hpd : p ∣ d := dvd_trans (dvd_pow_self p h0) hj
  have hpq := hp.dvd_of_dvd_pow (hpd.trans h)
  have hh : 2^j ≤ 2^k := (Nat.pow_le_pow_left hp.two_le j).trans
    ((Nat.le_of_dvd hd hj).trans hk)
  exact (pow_dvd_pow_of_dvd hpq j).trans (Nat.pow_dvd_pow q
    ((pow_le_pow_iff_right₀ (by decide : 1<2)).mp hh))

lemma smooth_shift {q k B a : ℕ} (hs : smoothArc q k B a) (hk : B ≤ 2^k) :
    ∃ d : ℕ, ∃ u h : ℤ, 1 ≤ d ∧ d ≤ B ∧ d ∣ q^k ∧
      d*h.natAbs ≤ B ∧ (a:ℤ) = (↑(q^k/d:ℕ):ℤ)*u + h := by
  obtain ⟨d,u,⟨hd,hd',he⟩,i,hq⟩ := smooth_reduce hs
  let h := (a:ℤ) - (↑(q^k/d:ℕ):ℤ)*u
  have hdiv := smooth_pow hd hq (hd'.trans hk)
  refine ⟨d,u,h,hd,hd',hdiv,?_,by unfold h;ring⟩
  have hx : (d:ℤ)*h = (d:ℤ)*a - (↑(q^k:ℕ):ℤ)*u := by
    unfold h
    rw [mul_sub,← mul_assoc, ← Nat.cast_mul d (q^k/d), Nat.mul_div_cancel' hdiv]
  have hh : |(d:ℤ)*h| ≤ (B:ℤ) := by rw [hx];exact_mod_cast he
  rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg d), ← Int.natCast_natAbs] at hh
  exact_mod_cast hh

def nearRadix (q k a : ℕ) (T : ℝ) : Prop :=
  ∃ j : ℤ, |(q:ℝ)*a - (q:ℝ)^k*j| ≤ q*T

lemma radix_mass {q m k : ℕ} {s T : ℝ} (hb : MassBound q m s) (hm : 0 < m) (hmq : m ≤ q)
    (ht : 1 ≤ T) {S : Finset ℕ} (hS : S ⊆ range (q^k))
    (hn : ∀ a ∈ S, nearRadix q k a T) :
    ∑ a ∈ S, W q m k a ≤ (32 * (q:ℝ)^4 * T)^s := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hb.base.le
  have hle : (q:ℝ) ≤ q*T := le_mul_of_one_le_right (by positivity) ht
  have hbound := multiples_mass (r:=1) hb hq hle le_rfl (by linarith)
    (by norm_num : (1:ℝ) ≤ ↑(1:ℕ)) hS (fun a ha => by
      obtain ⟨j,hj⟩ := hn a ha
      exact ⟨q,j,one_dvd _,le_rfl,by linarith,hj⟩)
  refine (sum_le_sum (fun a ha => F_grid_le_G (by have := hb.base; omega : 0 < q) hm hmq k a
    (mem_range.mp (hS ha)))).trans (hbound.trans_eq ?_)
  rw [show 32*(q:ℝ)^2*q*(q*T)/1 = 32*(q:ℝ)^4*T by ring]

lemma exponential_sum_decomposition {X : ℕ} (_hx : 0 < X) (A : Finset ℕ) (hA : A ⊆ range X)
    {n : ℕ} (hn : n < X) :
    ∑ a ∈ range X, (∑ t ∈ A, e ((t:ℝ)*(a/X))) * e (-((a:ℝ)*n/X)) =
      (X:ℂ) * ((indSet A n:ℝ):ℂ) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  calc
    _ = ∑ t ∈ A, if t = n then (X:ℂ) else 0 := by
      refine sum_congr rfl fun t ht => ?_
      have hh := orthogonal (mem_range.mp (hA ht)) hn 0
      rw [← hh]
      refine sum_congr rfl fun a _ => ?_
      rw [zero_add,phase_eq,e_mul_nat,← Complex.inv_eq_conj (by simp [norm_pow,norm_e]),
        e_neg, show (a:ℝ)*n/X = (n:ℝ)*(a/X) by ring,e_mul_nat]
    _ = _ := by simp [indSet]; split <;> simp_all

def centers (q k : ℕ) : Finset ℕ :=
  (range q).image (fun j => j * q^(k-1))

def radixBias (q m n : ℕ) : ℝ :=
  indSet (range m) (n % q) - ((usable q m).card:ℝ) / q.totient

def wave (X a n : ℕ) := e (-((a:ℝ)*n/X))

def coeff (q m k a : ℕ) := fourier q m k ((a:ℝ)/(q:ℝ)^k)

lemma centers_sub (q k : ℕ) (hk : 0 < k) : centers q k ⊆ range (q^k) := by
  intro a ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  have ht := mem_range.mp hj
  have hq : 0 < q := by omega
  rw [mem_range,← pow_sub_one_mul (show k ≠ 0 by omega) q, mul_comm]
  exact Nat.mul_lt_mul_of_pos_left ht (by positivity : 0 < q^(k-1))

lemma coeff_exp (q m k a : ℕ) : coeff q m k a =
    ∑ t ∈ digits q m k, e ((t:ℝ) * (a/↑(q^k:ℕ))) := by
  simp only [coeff,fourier,Nat.cast_pow,e_mul_nat,phase_eq]

lemma centers_eval {q m : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q) (k n : ℕ) :
    ∑ a ∈ centers q (k+1), coeff q m (k+1) a * wave (q^(k+1)) a n =
      (m:ℂ)^k * (q:ℂ) * (indSet (range m) (n % q):ℂ) := by
  have hp : 0 < (q:ℝ) := by positivity
  have ht := exponential_sum_decomposition hq (range m) (range_mono hmq) (Nat.mod_lt n hq)
  rw [mul_assoc, ← ht, mul_sum, centers,Nat.add_sub_cancel,sum_image (by
    intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_right (by positivity : 0 < q^k) h)]
  refine sum_congr rfl fun j _ => ?_
  have hw : wave (q^(k+1)) (j*q^k) n = e (-((j:ℝ)*↑(n % q:ℕ)/q)) := by
    have hn : (n:ℝ) = ↑(n % q:ℕ) + q * (↑(n/q:ℕ):ℝ) := by exact_mod_cast (Nat.mod_add_div n q).symm
    unfold wave
    push_cast
    rw [show -((j:ℝ)*q^k*n/q^(k+1)) = -((j:ℝ)*↑(n % q:ℕ)/q) - (j:ℝ) * ↑(n/q:ℕ) by
      rw [pow_succ]
      field_simp
      linear_combination -j * hn, sub_eq_add_neg,e_add,e_neg ((j:ℝ) * ↑(n/q:ℕ)),← Nat.cast_mul j (n/q),e_nat, inv_one, mul_one]
  have hf : fourier q m k (j:ℝ) = (m:ℂ)^k := by
    simp [fourier,phase_nat,digit_count hq hm hmq]
  rw [hw,coeff,Nat.cast_mul,Nat.cast_pow,pow_succ,
    show (j:ℝ)*q^k / ((q:ℝ)^k * q) = j/q by field_simp,
    fourier_step hq hm hmq,div_mul_cancel₀ _ hp.ne',hf]
  simp only [digitalKernel,phase_eq,e_mul_nat]
  ring

def complement (q k : ℕ) := range (q^k) \ centers q k

lemma discrepancy_fourier {q m k : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (hk : 0 < k) {n : ℕ} (hn : n < q^k) :
    (discrepancy q m k n:ℂ) =
      ((m:ℂ)/q)^(k-1) * (radixBias q m n:ℂ) +
      (1/(q:ℂ)^k) * ∑ a ∈ complement q k, coeff q m k a * wave (q^k) a n := by
  have hfull : (∑ a ∈ range (q^k), coeff q m k a * wave (q^k) a n) =
      (q:ℂ)^k * (indSet (digits q m k) n:ℂ) := by
    simp only [coeff_exp,wave, ← Nat.cast_pow]
    exact exponential_sum_decomposition (by positivity) _ (filter_subset _ _) hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [← sum_sdiff (centers_sub q _ hk), centers_eval hq hm hmq] at hfull
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hm' : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ht' : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  rw [complement, eq_sub_of_add_eq hfull,discrepancy,oneWeight,density,localFactor,radixBias,
    Nat.succ_sub_one]
  push_cast
  simp only [Nat.succ_eq_add_one,pow_succ,div_pow]
  field_simp
  ring

theorem fourier_bound {q m k : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q) (hk : 0 < k)
    {ι : Type} (S : Finset ι) (n : ι → ℕ) (hn : ∀ i ∈ S, n i < q^k) (c : ι → ℝ) :
    |∑ i ∈ S, c i * discrepancy q m k (n i)| ≤
      ((m:ℝ)/q)^(k-1) * |∑ i ∈ S, c i * radixBias q m (n i)| +
      ((m:ℝ)/q)^k * ∑ a ∈ complement q k, W q m k a *
        ‖∑ i ∈ S, (c i:ℂ) * wave (q^k) a (n i)‖ := by
  let R (a : ℕ) := ∑ i ∈ S, (c i:ℂ) * wave (q^k) a (n i)
  have hid : ((∑ i ∈ S, c i * discrepancy q m k (n i) : ℝ):ℂ) =
      ((m:ℂ)/q)^(k-1) * ((∑ i ∈ S, c i * radixBias q m (n i):ℝ):ℂ) +
      (1/(q:ℂ)^k) * ∑ a ∈ complement q k, coeff q m k a * R a := by
    unfold R
    simp only [Complex.ofReal_sum,Complex.ofReal_mul, mul_sum]
    rw [sum_comm (s:=complement q k),← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [discrepancy_fourier hq hm hmq hk (hn i hi),mul_add]
    congr 1
    · ring
    simp only [mul_sum]
    exact sum_congr rfl fun a _ => by ring
  rw [← Real.norm_eq_abs,← Complex.norm_real,hid]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul,norm_pow,norm_div,Complex.norm_natCast,Complex.norm_natCast,
      Complex.norm_real,Real.norm_eq_abs]
  · rw [norm_mul,norm_div,norm_one,norm_pow,Complex.norm_natCast]
    apply (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
    rw [mul_sum,mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [norm_mul,W,F,← show coeff q m k a = fourier q m k ((a:ℝ)/(q:ℝ)^k) from rfl,div_pow]
    unfold R
    field_simp
    exact le_rfl

end
end LargeBaseDigits
