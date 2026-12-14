import Conjectures.TwinPrimes.FqF3tFrobeniusDiffTwoPointChowla.PrimeBands

/-
Split by the monic gcd with the modulus to remove the coprimality condition on short
intervals. Use a translation of one prime variable and Cauchy–Schwarz to reduce the bilinear
average to these interval bounds.
-/

section

open Polynomial Wave151A
open Finset hiding normalize_gcd
open scoped Classical

namespace F3Chowla

noncomputable section

theorem mult_ball {D v : Poly} (hd : D.Monic) {b : ℕ} :
    D*v ∈ ball (D.natDegree+b) ↔ v ∈ ball b := by
  rw [mem_ball,mem_ball,degree_mul,degree_eq_natDegree hd.ne_zero]
  by_cases hv : v = 0
  · rw [hv,degree_zero,WithBot.add_bot]
    exact iff_of_true (WithBot.bot_lt_coe (D.natDegree+b)) (WithBot.bot_lt_coe b)
  rw [degree_eq_natDegree hv]
  rw [← Nat.cast_add]
  exact (WithBot.coe_lt_coe (α:=ℕ)).trans (Nat.add_lt_add_iff_left.trans
    WithBot.coe_lt_coe.symm)

def row (D P : Poly) (b : ℕ) : ℤ :=
  ∑ v ∈ ball b, liou P * liou (P+D*v)

theorem restricted_eq (g : Modulus) (n b : ℕ) :
    restricted g n (g.val.natDegree+b) =
      ∑ P ∈ MD n, if IsCoprime P g.val then row g.val P b else 0 := by
  unfold restricted
  refine sum_congr rfl fun P _ => ?_
  by_cases hp : IsCoprime P g.val
  · simp only [hp, true_and, ite_true,← sum_filter]
    symm
    apply sum_nbij' (g.val * ·) (· /ₘ g.val)
    · exact fun v hv => mem_filter.mpr ⟨(mult_ball g.property).mpr hv, dvd_mul_right _ _⟩
    · intro H hh
      obtain ⟨hb,x,rfl⟩ := mem_filter.mp hh
      rw [mul_divByMonic_cancel_left _ g.property]
      exact (mult_ball g.property).mp hb
    · exact fun v _ => mul_divByMonic_cancel_left _ g.property
    · intro H hh
      obtain ⟨_,x,rfl⟩ := mem_filter.mp hh
      rw [mul_divByMonic_cancel_left _ g.property]
    · exact fun _ _ => rfl
  simp only [hp,false_and,ite_false,sum_const_zero]

theorem row_factor {a P D : Poly} (ha : a.Monic) {n b : ℕ} (hp : P ∈ MD n)
    (hd : D.Monic) (hb : D.natDegree+b ≤ n) :
    row (a*D) (a*P) b = row D P b := by
  refine sum_congr rfl fun v hv => ?_
  have h := add_short hp ((mem_ball.mp ((mult_ball hd).mpr hv)).trans_le (WithBot.coe_le_coe.mpr hb))
  rw [mul_assoc,← mul_add,liou_mul ha.ne_zero (mem_MD.mp hp).1.ne_zero,
    liou_mul ha.ne_zero (mem_MD.mp h).1.ne_zero,mul_mul_mul_comm,liou_sq,one_mul]

theorem monic_common {P D : Poly} (hd : D.Monic) : (GCDMonoid.gcd P D).Monic := by
  have h := monic_normalize (gcd_ne_zero_of_right (a:=P) hd.ne_zero)
  rwa [normalize_gcd] at h

theorem gcd_factor {a P D : Poly} (ha : a.Monic) (hd : D.Monic) :
    GCDMonoid.gcd (a*P) (a*D) = a ↔ IsCoprime P D := by
  constructor
  · intro h
    have hc := isCoprime_div_gcd_div_gcd (p:=a*P) (ha.mul hd).ne_zero
    rwa [h,← divByMonic_eq_div _ ha,← divByMonic_eq_div _ ha,
      mul_divByMonic_cancel_left _ ha,mul_divByMonic_cancel_left _ ha] at hc
  rintro ⟨x,y,h⟩
  have hx : GCDMonoid.gcd (a*P) (a*D) ∣ a := by
    have he : a = x*(a*P) + y*(a*D) := by
      calc
        _ = a * (x*P+y*D) := by rw [h,mul_one]
        _ = _ := by ring
    exact (dvd_add (dvd_mul_of_dvd_right (gcd_dvd_left (a*P) (a*D)) x)
      (dvd_mul_of_dvd_right (gcd_dvd_right (a*P) (a*D)) y)).trans (dvd_of_eq he.symm)
  exact (gcd_eq_normalize hx (dvd_gcd (dvd_mul_right _ _) (dvd_mul_right _ _))).trans
    ha.normalize_eq_self

def layer (D a : Poly) (n b : ℕ) : ℤ :=
  ∑ P ∈ MD n with GCDMonoid.gcd P D = a, row D P b

theorem layer_eq {a : Poly} (ha : a.Monic) (g : Modulus) {n b : ℕ}
    (hn : (a*g.val).natDegree + b ≤ n) :
    layer (a*g.val) a n b = restricted g (n-a.natDegree) (g.val.natDegree+b) := by
  rw [natDegree_mul ha.ne_zero g.property.ne_zero] at hn
  rw [layer,restricted_eq]
  have hf : (MD n).filter (fun P => GCDMonoid.gcd P (a*g.val) = a) =
      ((MD n).filter (fun P => a ∣ P)).filter (fun P => GCDMonoid.gcd P (a*g.val) = a) := by
    ext P
    rw [mem_filter,mem_filter,mem_filter]
    exact ⟨fun ⟨hp,h⟩ => ⟨⟨hp,h ▸ gcd_dvd_left P (a*g.val)⟩,h⟩,
      fun ⟨⟨hp,_⟩,h⟩ => ⟨hp,h⟩⟩
  rw [hf,sum_filter,sum_filter_dvd_MD_eq (show n = n-a.natDegree+a.natDegree by omega) ha ha.ne_zero]
  refine sum_congr rfl fun P hp => ?_
  simp only [gcd_factor ha g.property,row_factor ha hp g.property (show g.val.natDegree+b ≤
    n-a.natDegree by omega)]

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

structure RangeOK (n b r L : ℕ) : Prop where
  wide : L + r ≤ b
  room : r + b ≤ n
  near : r < n
  save : ∀ m : ℕ, n ≤ m+r → m ≤ n →
    (3 : ℝ)^(4*r) * ((L : ℝ)*3^L + m*((3*(m:ℝ))^2 + 3)) ≤ 3^L * m

variable {n b r L : ℕ}

theorem layer_small (h : RangeOK n b r L) {D a : Poly} (hd : D.Monic)
    (hr : D.natDegree < r) (ha : a.Monic) (hv : a ∣ D) :
    (3:ℝ)^(4*r) * (layer D a n b : ℝ) ≤ 3^(n+b+r) := by
  obtain ⟨g,rfl⟩ := hv
  have hg := ha.of_mul_monic_left hd
  let G : Modulus := ⟨g,hg⟩
  have hw := h.wide
  have hn := h.room
  have hf := h.near
  rw [natDegree_mul ha.ne_zero hg.ne_zero] at hr
  let m := n-a.natDegree
  have hm : 0 < m := by unfold m; omega
  have hy : g.natDegree + b ≤ m := by unfold m; omega
  have hz : L + 2*g.natDegree ≤ g.natDegree+b := by omega
  have ht := short_interval G hm hy hz
  have hu := h.save m (by unfold m; omega) (Nat.sub_le _ _)
  have he : (a*g).natDegree+b ≤ n := by rw [natDegree_mul ha.ne_zero hg.ne_zero]; omega
  rw [layer_eq ha G he]
  apply le_of_mul_le_mul_left _ (show 0 < (3:ℝ)^L*m by positivity)
  calc
    _ = 3^(4*r) * ((3:ℝ)^L * (m * (restricted G m (g.natDegree+b) : ℝ))) := by
        change 3^L * (m:ℝ) * (3^(4*r) * (restricted G m (g.natDegree+b) : ℝ)) = _
        ring
    _ ≤ 3^(4*r) * (3^(m+(g.natDegree+b)) * ((L:ℝ)*3^L + m*((3*(m:ℝ))^2+3))) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ (3:ℝ)^L * m * 3^(n+b+r) := by
      rw [mul_left_comm,mul_comm (3^L * (m:ℝ))]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by unfold m; omega)) hu
        (by positivity) (by positivity)

def commonParts (D : Poly) (r : ℕ) :=
  (ball r).filter fun a => a.Monic ∧ a ∣ D

theorem common_mem {D : Poly} (hd : D.Monic) (hr : D.natDegree < r) (P : Poly) :
    GCDMonoid.gcd P D ∈ commonParts D r := by
  have hm := monic_common (P:=P) hd
  have hv := gcd_dvd_right P D
  rw [commonParts,mem_filter,mem_ball,degree_eq_natDegree hm.ne_zero]
  exact ⟨WithBot.coe_lt_coe.mpr ((natDegree_le_of_dvd hv hd.ne_zero).trans_lt hr),hm,hv⟩

theorem progression (h : RangeOK n b r L) {D : Poly} (hd : D.Monic) (hr : D.natDegree < r) :
    (3:ℝ)^(2*r) * (↑(∑ P ∈ MD n, row D P b) : ℝ) ≤ 3^(n+b) := by
  have hc : (#(commonParts D r):ℝ) ≤ 3^r := by
    exact_mod_cast (card_filter_le (ball r) (fun a => a.Monic ∧ a ∣ D)).trans (card_ball r).le
  have hs : (∑ a ∈ commonParts D r, layer D a n b) = ∑ P ∈ MD n, row D P b :=
    sum_fiberwise_of_maps_to (g:=fun P => GCDMonoid.gcd P D)
      (fun P _ => common_mem hd hr P) (fun P => row D P b)
  apply le_of_mul_le_mul_left _ (show 0 < (3:ℝ)^(2*r) by positivity)
  rw [← mul_assoc,← pow_add,show 2*r+2*r = 4*r by omega,← hs,Int.cast_sum,mul_sum]
  calc
    _ ≤ ∑ _a ∈ commonParts D r, (3:ℝ)^(n+b+r) := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨_,hm,hv⟩ := mem_filter.mp ha
      exact layer_small h hd hr hm hv
    _ ≤ 3^r * (3:ℝ)^(n+b+r) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← pow_add,← pow_add,show r+(n+b+r) = 2*r+(n+b) by omega]

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

theorem pair_bound (n : ℕ) (D : Poly) : |pairAvg n D| ≤ 1 := by
  refine avg_bound fun P _ => ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (lam_le _)).trans (lam_le _)

theorem pair_translate {n : ℕ} {D : Poly} (hd : D.degree < (n:WithBot ℕ)) (E : Poly) :
    avg n (fun x => lam (x+D) * lam (x+E)) = pairAvg n (E-D) := by
  rw [pairAvg,← avg_shift hd (fun x => lam x * lam (x+(E-D)))]
  refine avg_congr fun x _ => ?_
  rw [add_assoc,add_sub_cancel]

theorem pair_flip {n : ℕ} {D : Poly} (hd : D.degree < (n:WithBot ℕ)) :
    pairAvg n (-D) = pairAvg n D := by
  have h := pair_translate hd 0
  rw [zero_sub] at h
  rw [← h]
  refine avg_congr fun x _ => ?_
  rw [add_zero,mul_comm]

theorem avg_cross (n r : ℕ) (f : Poly → Poly → ℝ) :
    avg n (fun x => (avg r (f x))^2) =
      avg r (fun i => avg r (fun j => avg n (fun x => f x i * f x j))) := by
  refine Eq.trans ?_ (avg_congr fun i _ => avg_comm n r (fun x j => f x i * f x j))
  rw [← avg_comm n r (fun x i => avg r (fun j => f x i * f x j))]
  refine avg_congr fun x _ => ?_
  simp only [avg_smul,avg_mul,sq]

theorem shear {n r : ℕ} (A : Poly → ℝ) (D : Poly → Poly)
    (hd : ∀ i ∈ MD r, (D i).degree < (n:WithBot ℕ)) :
    (avg r (fun i => A i * pairAvg n (D i)))^2 ≤
      avg r (fun i => avg r (fun j => A i * A j * pairAvg n (D j - D i))) := by
  have hx : avg r (fun i => A i * pairAvg n (D i)) =
      avg n (fun x => lam x * avg r (fun i => A i * lam (x+D i))) := by
    simp_rw [pairAvg, ← avg_smul]
    rw [avg_comm r n]
    refine avg_congr fun x _ => avg_congr fun i _ => ?_
    rw [mul_left_comm]
  rw [hx]
  apply (avg_cs n lam (fun x => avg r (fun i => A i * lam (x+D i)))).trans
  simp only [lam_sq,avg_const,one_mul]
  rw [avg_cross n r (fun x i => A i * lam (x+D i))]
  refine le_of_eq (avg_congr fun i hi => avg_congr fun j _ => ?_)
  rw [← pair_translate (hd i hi), ← avg_smul]
  exact avg_congr fun x _ => mul_mul_mul_comm _ _ _ _

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

variable {n b r L : ℕ}

theorem step_short (h : RangeOK n b r L) {D : Poly} (hd : D ∈ ball r)
    {q : Poly} (hq : q ∈ MD b) : (D*q).degree < (n:WithBot ℕ) := by
  by_cases hz : D = 0
  · rw [hz,zero_mul,degree_zero]
    exact WithBot.bot_lt_coe _
  have he := mem_ball.mp hd
  rw [degree_eq_natDegree hz] at he
  rw [degree_eq_natDegree (mul_ne_zero hz (mem_MD.mp hq).1.ne_zero),
    natDegree_mul hz (mem_MD.mp hq).1.ne_zero,(mem_MD.mp hq).2]
  exact WithBot.coe_lt_coe.mpr ((Nat.add_lt_add_right (WithBot.coe_lt_coe.mp he) b).trans_le h.room)

theorem row_avg (n b : ℕ) (D : Poly) :
    ∑ v ∈ ball b, pairAvg n (D*v) = ((3:ℝ)^n)⁻¹ * (↑(∑ P ∈ MD n, row D P b) : ℝ) := by
  simp only [pairAvg, avg, lam, row, Int.cast_sum, Int.cast_mul]
  rw [← mul_sum,sum_comm]

theorem diff_avg (n : ℕ) (D : Poly) {q : Poly} (hq : q ∈ MD b) :
    avg b (fun t => pairAvg n (D*t - D*q)) =
      ((3:ℝ)^(n+b))⁻¹ * (↑(∑ P ∈ MD n, row D P b) : ℝ) := by
  rw [avg]
  have hv : (∑ t ∈ MD b, pairAvg n (D*t-D*q)) = ∑ v ∈ ball b, pairAvg n (D*v) := by
    apply sum_nbij' (· - q) (q + ·)
    · exact fun _ ht => mem_ball.mpr (diff_small ht hq)
    · exact fun _ ht => add_short hq (mem_ball.mp ht)
    · exact fun _ _ => add_sub_cancel _ _
    · exact fun _ _ => add_sub_cancel_left _ _
    · exact fun _ _ => by rw [mul_sub]
  rw [hv,row_avg,pow_add,mul_inv]
  ring

theorem shift_monic (h : RangeOK n b r L) {D : Poly} (hd : D ∈ ball r)
    (hm : D.Monic) :
    |avg b (fun q => pairAvg n (D*q))| ≤ ((3:ℝ)^r)⁻¹ := by
  have hr := mem_ball.mp hd
  rw [degree_eq_natDegree hm.ne_zero] at hr
  have hu := progression h hm (WithBot.coe_lt_coe.mp hr)
  have he := shear (n:=n) (r:=b) (fun _ => 1) (D * ·) (fun _ hq => step_short h hd hq)
  simp only [one_mul] at he
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,inv_pow,← pow_mul,mul_comm r]
  apply he.trans
  refine le_trans (b:=avg b (fun _ => ((3:ℝ)^(2*r))⁻¹)) ?_ (avg_const _ _).le
  refine avg_le fun q hq => ?_
  rw [diff_avg n D hq,inv_mul_le_iff₀ (by positivity),← div_eq_mul_inv,
    le_div_iff₀ (by positivity),mul_comm]
  exact hu

theorem monic_choice {D : Poly} (hd : D ≠ 0) : D.Monic ∨ (-D).Monic := by
  have ht : ∀ t : ZMod 3, t ≠ 0 → t = 1 ∨ -t = 1 := by decide
  rw [Monic,Monic,leadingCoeff_neg]
  exact ht _ (leadingCoeff_ne_zero.mpr hd)

theorem shift_small (h : RangeOK n b r L) {D : Poly} (hd : D ∈ ball r) (hz : D ≠ 0) :
    |avg b (fun q => pairAvg n (D*q))| ≤ ((3:ℝ)^r)⁻¹ := by
  rcases monic_choice hz with hp | hp
  · exact shift_monic h hd hp
  have he : avg b (fun q => pairAvg n (D*q)) = avg b (fun q => pairAvg n (-D*q)) := by
    refine avg_congr fun q hq => ?_
    rw [neg_mul,pair_flip (step_short h hd hq)]
  rw [he]
  exact shift_monic h (by rwa [mem_ball,degree_neg,← mem_ball]) hp

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

variable {n k l r L : ℕ}

theorem flag_short (p : Prop) : |flag p| ≤ 1 := by
  rw [abs_of_nonneg (flag_pos _)]
  exact flag_le _

theorem avg_masked_sq (b : ℕ) (U : Poly → ℝ) (hp : ∀ p : Poly, |U p| ≤ 1)
    (F : Poly → ℝ) : (avg b (fun p => U p * F p))^2 ≤ avg b (fun p => (F p)^2) := by
  apply (avg_sq_bound b _).trans
  refine avg_le fun p _ => ?_
  rw [mul_pow]
  apply mul_le_of_le_one_left (sq_nonneg _)
  simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hp p) 2

theorem diagonal {i : Poly} (hi : i ∈ MD r) :
    avg r (fun j => flag (j=i)) = ((3:ℝ)^r)⁻¹ := by
  rw [avg,flag_card,filter_eq',ite_eq_left hi,card_singleton,Nat.cast_one,mul_one]

theorem linear_diag (h : RangeOK n l r L) {i j : Poly} (hi : i ∈ MD r) (hj : j ∈ MD r)
    (U : Poly → ℝ) (hu : ∀ p, |U p| ≤ 1) :
    avg l (fun q => U i * U j * pairAvg n ((j-i)*q)) ≤
      flag (j=i) + ((3:ℝ)^r)⁻¹ := by
  rw [avg_smul]
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul]
  have hb : |U i| * |U j| ≤ 1 := (mul_le_of_le_one_right (abs_nonneg _) (hu j)).trans (hu i)
  apply (mul_le_of_le_one_left (abs_nonneg _) hb).trans
  by_cases he : j = i
  · rw [flag_yes he]
    exact (avg_bound (c:=1) (fun _ _ => pair_bound _ _)).trans (le_add_of_nonneg_right (by positivity))
  rw [flag_no he,zero_add]
  exact shift_small h (mem_ball.mpr (diff_small hj hi)) (sub_ne_zero.mpr he)

theorem linear_second (h : RangeOK n l r L) (U : Poly → ℝ) (hu : ∀ p, |U p| ≤ 1) :
    avg l (fun q => avg r (fun i => avg r (fun j =>
      U i * U j * pairAvg n ((j-i)*q)))) ≤ 2 * ((3:ℝ)^r)⁻¹ := by
  rw [avg_comm l r]
  refine le_trans ?_ (avg_const r _).le
  refine avg_le fun i hi => ?_
  rw [avg_comm l r]
  apply le_trans (avg_le (fun j hj => linear_diag h hi hj U hu))
  rw [avg_add,diagonal hi,avg_const,two_mul]

theorem shift_second (h : RangeOK n l r L) (U D : Poly → ℝ) (hu : ∀ p, |U p| ≤ 1)
    (hd : ∀ p, |D p| ≤ 1) (P : Poly → Poly)
    (hp : ∀ i ∈ MD r, P i ∈ MD k) (hs : ∀ i j, P j - P i = j - i) (hn : k+l < n) :
    (avg l (fun q => D q * avg r (fun i => U i * pairAvg n (P i*q)))) ^ 2 ≤
      2 * ((3:ℝ)^r)⁻¹ := by
  apply (avg_masked_sq l D hd _).trans
  apply le_trans _ (linear_second h U hu)
  refine avg_le fun q hq => ?_
  have he (i : Poly) (hi : i ∈ MD r) : (P i * q).degree < (n:WithBot ℕ) := by
    rw [degree_mul,monic_degree (hp i hi),monic_degree hq]
    exact_mod_cast hn
  have hh := shear (r:=r) (n:=n) U (fun i => P i * q) he
  simp only [← sub_mul,hs] at hh
  exact hh

end

end F3Chowla

end

section

open Polynomial Wave151A Finset
open scoped Classical

namespace F3Chowla

noncomputable section

variable {n k l r L : ℕ}

def productMean (n k l : ℕ) (A B : Poly → ℝ) : ℝ :=
  avg k (fun p => A p * avg l (fun q => B q * pairAvg n (p*q)))

def step (r : ℕ) (p i : Poly) := p + (i-X^r)

theorem step_lt (hr : r ≤ k) {i : Poly} (hi : i ∈ MD r) :
    (i - X^r).degree < (k:WithBot ℕ) :=
  (diff_small hi (power_mem r)).trans_le (WithBot.coe_le_coe.mpr hr)

theorem translation_mean (hr : r ≤ k) (n l : ℕ) (A B : Poly → ℝ) :
    productMean n k l A B = avg k (fun p =>
      avg l (fun q => B q * avg r (fun i => A (step r p i) * pairAvg n (step r p i*q)))) := by
  refine Eq.trans (avg_const r (productMean n k l A B)).symm ?_
  let F : Poly → Poly → ℝ := fun p i => A (step r p i) *
    avg l (fun q => B q * pairAvg n (step r p i*q))
  refine Eq.trans (b:=avg r (fun i => avg k (fun p => F p i))) ?_ ?_
  · refine avg_congr fun i hi => ?_
    exact (avg_shift (step_lt hr hi) (fun p =>
      A p * avg l (fun q => B q * pairAvg n (p*q)))).symm
  · rw [← avg_comm k r F]
    refine avg_congr fun p _ => ?_
    unfold F
    simp_rw [← avg_smul]
    rw [avg_comm r l]
    refine avg_congr fun q _ => avg_congr fun i _ => ?_
    rw [mul_left_comm]

theorem product_bound (h : RangeOK n l r L) (hr : r ≤ k) (hn : k+l < n)
    (A B : Poly → ℝ) (ha : ∀ p, |A p| ≤ 1) (hb : ∀ q, |B q| ≤ 1) :
    productMean n k l A B ^ 2 ≤ 2 * ((3:ℝ)^r)⁻¹ := by
  rw [translation_mean hr]
  apply (avg_sq_bound k _).trans
  refine le_trans ?_ (avg_const k _).le
  refine avg_le fun p hp => ?_
  exact shift_second h (fun i => A (step r p i)) B (fun _ => ha _) hb (step r p)
    (fun _ hi => add_short hp (step_lt hr hi)) (fun i j => by unfold step; abel) hn

def onPrime (p : Poly) : ℝ := flag (Irreducible p)

theorem weighted_rack (b : ℕ) (F : Poly → ℝ) :
    avg b (fun p => onPrime p * F p) = ∑ p ∈ rack b, rho p * F p := by
  unfold onPrime
  rw [avg,flag_sum,mul_sum]
  refine sum_congr rfl fun p hp => ?_
  rw [rho,(mem_rack.mp hp).2]

theorem two_racks (h : RangeOK n l r L) (hr : r ≤ k) (hn : k+l < n) :
    (∑ p ∈ rack k, rho p * ∑ q ∈ rack l, rho q * pairAvg n (p*q))^2 ≤
      2 * ((3:ℝ)^r)⁻¹ := by
  have he := product_bound h hr hn onPrime onPrime (fun _ => flag_short _) (fun _ => flag_short _)
  rw [productMean,weighted_rack] at he
  refine le_trans (le_of_eq ?_) he
  congr 1
  refine sum_congr rfl fun p _ => ?_
  rw [weighted_rack]

end

end F3Chowla

end
