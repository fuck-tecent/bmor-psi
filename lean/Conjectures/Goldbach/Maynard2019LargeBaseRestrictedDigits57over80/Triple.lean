import Conjectures.Goldbach.Maynard2019LargeBaseRestrictedDigits57over80.Rough

namespace LargeBaseDigits
noncomputable section
open Finset Filter
open scoped Classical

open Maynard2019PrimesMissingDecimalDigit

def triple (X L : ℕ) (U V : Finset ℕ) (α β : ℕ → ℝ) (g : ℕ → ℂ) :=
  ∑ u ∈ U, ∑ v ∈ V, (α u:ℂ)*(β v:ℂ) * ∑ n ∈ (siftSet X (u*v) L).erase 1, g (u*v*n)

def triOsc (X L : ℕ) (U V : Finset ℕ) (α β : ℕ → ℝ) (a : ℕ) :=
  ‖triple X L U V α β (wave X a)‖

structure Trio (z : ℕ) (U V : Finset ℕ) (α β : ℕ → ℝ) (A R : ℝ) : Prop where
  ha : 1 ≤ A
  hr : 1 ≤ R
  u : ∀ u ∈ U, 2 ≤ u ∧ isRough z u ∧ |α u| ≤ A
  v : ∀ v ∈ V, 1 ≤ v ∧ isRough z v ∧ |β v| ≤ A
  uv : (∑ u ∈ U, (1:ℝ) / u) * (∑ v ∈ V, (1:ℝ) / v) ≤ R
  vinv : (∑ v ∈ V, (1:ℝ) / v) ≤ R

def triSize (X : ℕ) (A R D K : ℝ) := A^2 * R * D * X / K

section
variable {X z L B q k m : ℕ} {K D δ A R : ℝ} {U V : Finset ℕ} {α β : ℕ → ℝ}

lemma tri_nonneg (r : Regular X z B K D δ) (T : Trio z U V α β A R) :
    0 ≤ triSize X A R D K := by
  have hr : 0 ≤ R := by have := T.hr;linarith
  have hd : 0 ≤ D := by have := r.hd;linarith
  have hk : 0 ≤ K := by have := r.hk;linarith
  unfold triSize
  positivity

lemma upper_without_one (r : Regular X z B K D δ)
    {Y : ℕ} (hy : Y ≤ X) {S : Finset ℕ}
    (hs : ∀ n ∈ S, 2 ≤ n ∧ n ≤ Y ∧ isRough z n) :
    (S.card:ℝ) ≤ D * Y / K := by
  have hd : 0 ≤ D := by have := r.hd;linarith
  have hk : 0 ≤ K := by have := r.hk;linarith
  by_cases h : 1 ≤ Y
  · have hv : 1 ∉ S := fun hh => (by have := (hs 1 hh).1;omega)
    have hsub : insert 1 S ⊆ roughList Y z := by
      intro n hn
      rcases mem_insert.mp hn with rfl | hh
      · exact mem_roughList.mpr ⟨le_rfl,h,isRough_one z⟩
      · exact mem_roughList.mpr ⟨(by have := (hs n hh).1;omega),(hs n hh).2⟩
    have hle : (↑(insert 1 S).card:ℝ) ≤ 1 + D * Y / K :=
      (Nat.cast_le.mpr (card_le_card hsub)).trans (r.card z Y le_rfl hy)
    rw [card_insert_of_notMem hv,Nat.cast_add,Nat.cast_one] at hle
    linarith
  · have he : S = ∅ := eq_empty_of_forall_notMem fun n hn => by
      obtain ⟨h1,h2,_⟩ := hs n hn
      omega
    rw [he,card_empty,Nat.cast_zero]
    positivity

lemma tri_boundary (r : Regular X z B K D δ) (T : Trio z U V α β A R) (hl : z ≤ L) :
    ∑ u ∈ U, ∑ v ∈ V, (if u*v*L < X then (1:ℝ) else 0) ≤
      D * (X:ℝ)/L/K * R := by
  have hd : 0 ≤ D := by have := r.hd;linarith
  have hk : 0 ≤ K := by have := r.hk;linarith
  have hL := r.hz.trans hl
  rw [sum_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left T.vinv (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  have hv1 := (T.v v hv).1
  have hvL : 0 < v*L := by positivity
  let S := U.filter (fun u => u*v*L < X)
  have hs : ∀ u ∈ S, 2 ≤ u ∧ u ≤ X/(v*L) ∧ isRough z u := by
    intro u hu
    obtain ⟨h1,h2⟩ := mem_filter.mp hu
    obtain ⟨h3,h4,_⟩ := T.u u h1
    exact ⟨h3,(Nat.le_div_iff_mul_le hvL).mpr (by rw [← mul_assoc];exact h2.le),h4⟩
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  apply (upper_without_one r (Nat.div_le_self _ _) hs).trans
  have hx : (↑(X/(v*L):ℕ):ℝ) ≤ (X:ℝ)/(v*L) := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self X (v*L)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hx hd) hk).trans_eq
    (by simp only [div_eq_mul_inv,mul_inv];ring)

lemma tri_coprime (T : Trio z U V α β A R) {u v d : ℕ} (hu : u ∈ U) (hv : v ∈ V)
    (hd : 0 < d) (hdz : d < z) : (u*v).Coprime d :=
  (rough_coprime hd hdz (T.u u hu).2.1).mul_left (rough_coprime hd hdz (T.v v hv).2.1)

lemma sift_empty {b : ℕ} (hl : X ≤ b*L) :
    (siftSet X b L).erase 1 = ∅ := by
  refine eq_empty_of_forall_notMem fun n hn => ?_
  obtain ⟨hne,hh⟩ := mem_erase.mp hn
  obtain ⟨h₁,_,h₂,hr⟩ := mem_siftSet.mp hh
  obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd hne
  exact h₂.not_ge (hl.trans (Nat.mul_le_mul_left b ((hr p hp hpn).trans (Nat.le_of_dvd h₁ hpn))))

theorem triple_bound (r : Regular X z B K D δ) (T : Trio z U V α β A R) (hl : z ≤ L)
    (g : ℕ → ℂ) {c μ : ℝ} (hc : 0 ≤ c) (hμ : 0 ≤ μ)
    (hg : ∀ u ∈ U, ∀ v ∈ V,
      ‖∑ n ∈ (siftSet X (u*v) L).erase 1, g (u*v*n)‖ ≤
        c * D * ((X:ℝ)/↑(u*v:ℕ)/K) + μ*L/K) :
    ‖triple X L U V α β g‖ ≤ (c + μ/K) * triSize X A R D K := by
  have hk : 0 < K := by have := r.hk;linarith
  have hd : 0 < D := by have := r.hd;linarith
  have hA : 0 < A := by have := T.ha;linarith
  have hL := r.hz.trans hl
  let p (u v : ℕ) := (1/(u:ℝ))*(1/(v:ℝ))
  let w (u v : ℕ) := if u*v*L < X then (1:ℝ) else 0
  let F := A^2*(c*D*X/K)
  let G := A^2*(μ*L/K)
  have hf : 0 ≤ F := by unfold F;positivity
  have hG : 0 ≤ G := by unfold G;positivity
  have hb : ‖triple X L U V α β g‖ ≤ ∑ u ∈ U, ∑ v ∈ V, (F*p u v + G*w u v) := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun u hu => (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
    have ha := (T.u u hu).2.2
    have hbb := (T.v v hv).2.2
    by_cases h : u*v*L < X
    · rw [norm_mul, norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
      have hh : |α u| * |β v| ≤ A^2 := by rw [sq];exact mul_le_mul ha hbb (abs_nonneg _) hA.le
      apply (mul_le_mul hh (hg u hu v hv) (norm_nonneg _) (sq_nonneg A)).trans_eq
      simp only [p,w,h,ite_true,F,G,Nat.cast_mul,div_eq_mul_inv,mul_inv]
      ring
    · rw [sift_empty (not_lt.mp h),sum_empty,mul_zero,norm_zero]
      simp only [w, h,ite_false,mul_zero,add_zero]
      unfold p
      positivity
  have hp : (∑ u ∈ U, ∑ v ∈ V, p u v) ≤ R := by
    unfold p
    simp only [← mul_sum,← sum_mul]
    exact T.uv
  have hw := tri_boundary r T hl
  change (∑ u ∈ U, ∑ v ∈ V, w u v) ≤ _ at hw
  simp only [sum_add_distrib,← mul_sum] at hb
  refine hb.trans ((add_le_add (mul_le_mul_of_nonneg_left hp hf)
    (mul_le_mul_of_nonneg_left hw hG)).trans_eq ?_)
  unfold F G triSize
  field_simp

theorem triple_mode (r : Regular X z B K D δ) (T : Trio z U V α β A R) (hl : z ≤ L)
    {d : ℕ} {h : ℤ} {f : ℕ → ℂ} (hm : Mode d B h f) :
    let Y := ‖triple X L U V α β (fun n => f n * slow X h n)‖
    let M := triSize X A R D K
    (avgUnit d f = 0 → Y ≤ δ * M) ∧
      (h ≠ 0 → Y ≤ (δ+5/K)*M ∧ Y ≤ (δ+1/h.natAbs)*M) := by
  intro Y M
  have hk : 0 < K := by have := r.hk;linarith
  have hδ := r.hδ
  have hdz : d < z := by have := r.hw;have := hm.hd;have := hm.hdb;omega
  have he (u v : ℕ) :
      (∑ n ∈ (siftSet X (u*v) L).erase 1, f (u*v*n) * slow X h (u*v*n)) =
        siftTwist X (u*v) L h f := by
    refine sum_congr rfl fun n _ => ?_
    exact mul_comm _ _
  have hh (u : ℕ) (hu : u ∈ U) (v : ℕ) (hv : v ∈ V) :=
    siftTwist_bound r hm (Nat.mul_pos (by have := (T.u u hu).1; omega : 0 < u)
      (T.v v hv).1) (tri_coprime T hu hv hm.hd hdz) hl
  unfold Y M
  constructor
  · intro h0
    refine (triple_bound r T hl _ (c:=δ) (μ:=0) hδ le_rfl ?_).trans_eq (by ring)
    intro u hu v hv
    rw [he]
    simpa using (hh u hu v hv).1 h0
  intro h0
  constructor
  · refine (triple_bound r T hl _ (c:=δ+3/K) (μ:=2) (by positivity) (by norm_num)
      ?_).trans_eq (by ring)
    intro u hu v hv
    rw [he]
    exact ((hh u hu v hv).2 h0).1
  · refine (triple_bound r T hl _ (c:=δ+1/h.natAbs) (μ:=0) (by positivity) le_rfl
      ?_).trans_eq (by ring)
    intro u hu v hv
    rw [he]
    simpa using ((hh u hu v hv).2 h0).2

end

section
variable {q k m : ℕ}
def radixScale (q : ℕ) := Real.sqrt (32*(q:ℝ)^4)

lemma near_mono {a : ℕ} {T H : ℝ} (h : nearRadix q k a T) (hh : T ≤ H) :
    nearRadix q k a H := by
  obtain ⟨j,hj⟩ := h
  exact ⟨j,hj.trans (mul_le_mul_of_nonneg_left hh (by positivity))⟩

lemma radix_sqrt (hf : Fine q m) (hm : 0 < m) (hmq : m ≤ q)
    {T : ℝ} (ht : 1 ≤ T) {S : Finset ℕ} (hs : S ⊆ range (q^k))
    (hn : ∀ a ∈ S, nearRadix q k a T) :
    ∑ a ∈ S, W q m k a ≤ radixScale q * Real.sqrt T := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hf.base.le
  have hh : 1 ≤ 32*(q:ℝ)^4*T := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hq)) ht
  apply (radix_mass hf hm hmq ht hs hn).trans
  rw [radixScale,← Real.sqrt_mul (by positivity),Real.sqrt_eq_rpow]
  exact Real.rpow_le_rpow_of_exponent_le hh (by norm_num)

lemma radix_sum {S : Finset ℕ} (hf : Fine q m) (hm : 0 < m) (hmq : m ≤ q)
    (hs : S ⊆ range (q^k)) {T M : ℝ} (ht : 1 ≤ T) (hM : 0 ≤ M)
    (g : ℕ → ℝ) (hg : ∀ a ∈ S, g a ≤ M/T)
    (hnear : ∀ a ∈ S, ∀ R : ℝ, T ≤ R → M/R < g a → nearRadix q k a R)
    (n : ℕ) (hn : ∀ a ∈ S, 0 < g a → nearRadix q k a (4^n*T)) :
    ∑ a ∈ S, W q m k a*g a ≤ 4 * radixScale q * M / Real.sqrt T := by
  induction n generalizing S T with
  | zero =>
    let D := S.filter (fun a => 0 < g a)
    have hp : 0 < T := by linarith
    have hd : ∑ a ∈ D, W q m k a ≤ radixScale q * Real.sqrt T := by
      refine radix_sqrt hf hm hmq ht ((filter_subset _ _).trans hs) (fun a ha => ?_)
      simpa using hn a (mem_filter.mp ha).1 (mem_filter.mp ha).2
    have hsc : 0 ≤ radixScale q := Real.sqrt_nonneg _
    rw [← sum_filter_add_sum_filter_not S (fun a => 0 < g a)]
    have hneg : (∑ a ∈ S.filter (fun a => ¬ 0 < g a), W q m k a * g a) ≤ 0 :=
      sum_nonpos fun a ha => mul_nonpos_of_nonneg_of_nonpos (F_nonneg _ _ _ _)
        (not_lt.mp (mem_filter.mp ha).2)
    apply (add_le_of_nonpos_right hneg).trans
    apply (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hg a (mem_filter.mp ha).1)
      (F_nonneg _ _ _ _)).trans
    rw [← sum_mul]
    apply (mul_le_mul_of_nonneg_right hd (by positivity)).trans
    field_simp
    rw [Real.sq_sqrt hp.le]
    nlinarith [mul_nonneg hsc hM]
  | succ n ih =>
    have hp : 0 < T := by linarith
    have ht4 : T ≤ 4*T := by linarith
    let D := S.filter (fun a => nearRadix q k a (4*T))
    let E := S.filter (fun a => ¬ nearRadix q k a (4*T))
    have hd : ∑ a ∈ D, W q m k a ≤ radixScale q * Real.sqrt (4*T) :=
      radix_sqrt hf hm hmq (ht.trans ht4) ((filter_subset _ _).trans hs)
        (fun a ha => (mem_filter.mp ha).2)
    have h₁ : ∑ a ∈ D, W q m k a*g a ≤ 2 * radixScale q * M / Real.sqrt T := by
      apply (sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hg a (mem_filter.mp ha).1)
        (F_nonneg _ _ _ _)).trans
      rw [← sum_mul]
      apply (mul_le_mul_of_nonneg_right hd (by positivity)).trans_eq
      rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num]
      field_simp
      rw [Real.sq_sqrt hp.le]
      ring
    have h₂ : ∑ a ∈ E, W q m k a*g a ≤ 4 * radixScale q * M / Real.sqrt (4*T) := by
      refine ih ((filter_subset _ _).trans hs) (ht.trans ht4) ?_ ?_ ?_
      · intro a ha
        exact le_of_not_gt fun h => (mem_filter.mp ha).2 (hnear a (mem_filter.mp ha).1 _ ht4 h)
      · exact fun a ha R hr => hnear a (mem_filter.mp ha).1 R (ht4.trans hr)
      · intro a ha h
        rw [← mul_assoc,← pow_succ]
        exact hn a (mem_filter.mp ha).1 h
    rw [← sum_filter_add_sum_filter_not S (fun a => nearRadix q k a (4*T))]
    exact (add_le_add h₁ h₂).trans_eq (by
      rw [Real.sqrt_mul (by norm_num),show Real.sqrt 4 = 2 by norm_num]
      ring)
end

section
variable {X z L B q k m : ℕ} {K D δ A R : ℝ} {U V : Finset ℕ} {α β : ℕ → ℝ}

lemma pointwise_smooth (r : Regular (q^k) z B K D δ) (T : Trio z U V α β A R) (hl : z ≤ L)
    (hq : 0 < q) (hk : 0 < k) (hb : B ≤ 2^k) {a : ℕ}
    (ha : a ∈ complement q k) (hs : smoothArc q k B a) :
    let M := triSize (q^k) A R D K
    let y := triOsc (q^k) L U V α β a - δ * M
    y ≤ 5*M/K ∧ (0 < y → nearRadix q k a B) ∧
      ∀ H : ℝ, K ≤ H → 5*M/H < y → nearRadix q k a H := by
  intro M y
  obtain ⟨d,u,h,hd,hdb,_,hh,he,hcase⟩ := smooth_structure hq hk ha hs hb
  have hm : Mode d B h (tone d u) :=
    ⟨hd,hdb,hh,tone_period hd _,fun _ _ => (norm_e _).le⟩
  have hy := triple_mode r T hl hm
  have hm0 : 0 ≤ M := tri_nonneg r T
  have hk0 : 0 < K := by have := r.hk;linarith
  have hyy : y = ‖triple (q^k) L U V α β (fun n => tone d u n * slow (q^k) h n)‖ - δ*M := by
    unfold y triOsc
    rw [funext he]
  rw [hyy]
  rcases hcase with hzero | ⟨hh0,hnear⟩
  · have hz := sub_nonpos.mpr (hy.1 hzero)
    refine ⟨hz.trans (by positivity),fun hy => (hy.not_ge hz).elim,?_⟩
    intro H hH hy'
    have hp := hk0.trans_le hH
    exact (hy'.not_ge (hz.trans (by positivity))).elim
  · obtain ⟨h1,h2⟩ := hy.2 hh0
    refine ⟨(sub_le_iff_le_add.mpr (h1.trans_eq (by unfold M;ring))),fun _ =>
      near_mono hnear (Nat.cast_le.mpr hh),?_⟩
    intro H hH hy'
    apply near_mono hnear
    by_contra! hgt
    have hp := hk0.trans_le hH
    have he' : (1/(h.natAbs:ℝ))*M ≤ 5*M/H :=
      (mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hp hgt.le) hm0).trans
        (by field_simp;linarith)
    have h2' : ‖triple (q^k) L U V α β (fun n => tone d u n * slow (q^k) h n)‖ ≤
        (δ+1/h.natAbs)*M := h2
    rw [add_mul] at h2'
    linarith

theorem smooth_total (r : Regular (q^k) z B K D δ) (T : Trio z U V α β A R)
    (hl : z ≤ L) (hf : Fine q m) (hm : 0 < m) (hmq : m ≤ q)
    (hk : 0 < k) (hb : B ≤ 2^k) (hb0 : 1 ≤ B)
    {S : Finset ℕ} (hs : S ⊆ complement q k) (hsm : ∀ a ∈ S, smoothArc q k B a) :
    (∑ a ∈ S, W q m k a * triOsc (q^k) L U V α β a) ≤
      (15*(B:ℝ)^3*δ + 20*radixScale q / Real.sqrt K) * triSize (q^k) A R D K := by
  let M := triSize (q^k) A R D K
  let g (a : ℕ) := triOsc (q^k) L U V α β a - δ*M
  have hq : 0 < q := by have := hf.base;omega
  have hM : 0 ≤ M := tri_nonneg r T
  have hd := r.hδ
  have h₁ := fun a (ha : a ∈ S) => pointwise_smooth r T hl hq hk hb (hs ha) (hsm a ha)
  have hS : S ⊆ range (q^k) := hs.trans sdiff_subset
  have hS' : S ⊆ majorSet (q^k) B := by
    intro a ha
    obtain ⟨d,u,hd',_⟩ := hsm a ha
    exact mem_filter.mpr ⟨hS ha,d,u,hd'⟩
  have hcard : (S.card:ℝ) ≤ 15*(B:ℝ)^3 :=
    by exact_mod_cast (card_le_card hS').trans (major_count hb0)
  have hwt : ∑ a ∈ S, W q m k a ≤ 15*(B:ℝ)^3 := by
    refine (sum_le_card_nsmul _ _ 1 (fun a _ => F_le_one hq hm hmq k _)).trans ?_
    rwa [nsmul_eq_mul,mul_one]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (B:ℝ) (by norm_num : (1:ℝ) < 4)
  have hBN : (B:ℝ) ≤ 4^n*K := hn.le.trans (le_mul_of_one_le_right (by positivity) r.hk)
  have hh : ∑ a ∈ S, W q m k a*g a ≤ 4 * radixScale q * (5*M) / Real.sqrt K :=
    radix_sum hf hm hmq hS r.hk (by positivity) _ (fun a ha => (h₁ a ha).1)
      (fun a ha => (h₁ a ha).2.2) n (fun a ha h => near_mono ((h₁ a ha).2.1 h) hBN)
  have hspl : (∑ a ∈ S, W q m k a * triOsc (q^k) L U V α β a) =
      (∑ a ∈ S, W q m k a) * (δ*M) + ∑ a ∈ S, W q m k a*g a := by
    rw [sum_mul,← sum_add_distrib]
    exact sum_congr rfl fun a _ => by unfold g;ring
  rw [hspl]
  exact (add_le_add (mul_le_mul_of_nonneg_right hwt (by positivity)) hh).trans_eq
    (by unfold M;ring)

theorem bias_total (r : Regular X z B K D δ) (T : Trio z U V α β A R)
    (hl : z ≤ L) (hq : 0 < q) (hmq : m ≤ q) (hqb : q ≤ B) :
    ‖triple X L U V α β (fun n => (radixBias q m n:ℂ))‖ ≤ δ * triSize X A R D K := by
  have hm : Mode q B 0 (fun n => (radixBias q m n:ℂ)) := by
    refine ⟨hq,hqb,by simp,fun n => ?_,fun n _ => radixBias_le hq hmq n⟩
    simp [radixBias]
  have hz : avgUnit q (fun n => (radixBias q m n:ℂ)) = 0 := by
    simpa only [one_mul] using radixBias_avg hq hmq (Nat.coprime_one_left q)
  simpa [slow,e_zero] using (triple_mode r T hl hm).1 hz

end

def triReal (X L : ℕ) (U V : Finset ℕ) (α β g : ℕ → ℝ) :=
  ∑ u ∈ U, ∑ v ∈ V, ∑ n ∈ (siftSet X (u*v) L).erase 1, α u * β v * g (u*v*n)

theorem tri_fourier {q m k : ℕ} (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q) (hk : 0 < k)
    (L : ℕ) (U V : Finset ℕ) (α β : ℕ → ℝ) :
    |triReal (q^k) L U V α β (discrepancy q m k)| ≤
      ((m:ℝ)/q)^(k-1) * ‖triple (q^k) L U V α β (fun n => (radixBias q m n:ℂ))‖ +
      ((m:ℝ)/q)^k * ∑ a ∈ complement q k, W q m k a * triOsc (q^k) L U V α β a := by
  let S := (U ×ˢ V).sigma (fun p => (siftSet (q^k) (p.1*p.2) L).erase 1)
  let n (p : Σ _ : ℕ × ℕ, ℕ) := p.1.1*p.1.2*p.2
  let c (p : Σ _ : ℕ × ℕ, ℕ) := α p.1.1 * β p.1.2
  have hn : ∀ i ∈ S, n i < q^k := by
    intro i hi
    exact (mem_siftSet.mp (mem_erase.mp (mem_sigma.mp hi).2).2).2.2.1
  have he : triple (q^k) L U V α β (fun n => (radixBias q m n:ℂ)) =
      ((∑ i ∈ S, c i * radixBias q m (n i):ℝ):ℂ) := by
    simp only [triple,S,n,c,sum_sigma,sum_product,mul_sum,Complex.ofReal_sum,Complex.ofReal_mul]
  rw [he,Complex.norm_real,Real.norm_eq_abs]
  have hh := fourier_bound hq hm hmq hk S n hn c
  simpa only [S,n,c,sum_sigma,sum_product,triReal,triple,triOsc,mul_sum,Complex.ofReal_mul] using hh

def outside (q k B : ℕ) := (complement q k).filter (fun a => ¬smoothArc q k B a)

lemma scale_triangle {q m k B : ℕ} (hq : 0 < q) (hm : 0 < m) (hk : 0 < k) (hb : 1 ≤ B)
    (hk' : 1 ≤ thickness (q^k)) :
    let X := q^k
    let K := thickness X
    let δ := tolerance X B
    ((m:ℝ)/q)^(k-1) * δ +
      ((m:ℝ)/q)^k * (15*(B:ℝ)^3*δ + 20*radixScale q / Real.sqrt K) ≤
      ((m:ℝ)/q)^k * ((q+15+20*radixScale q)/Real.sqrt K) := by
  intro X K δ
  have hkp : 0 < K := by change 1 ≤ K at hk';linarith
  have hs : 1 ≤ Real.sqrt K := Real.one_le_sqrt.mpr hk'
  have hk0 : Real.sqrt K ≤ K := by nlinarith [Real.sq_sqrt hkp.le]
  have hδ : δ ≤ 1 / Real.sqrt K := by
    exact one_div_le_one_div_of_le (by positivity) (hk0.trans
      (le_mul_of_one_le_left hkp.le (one_le_pow₀ (by exact_mod_cast hb : (1:ℝ) ≤ B))))
  have he : 15*(B:ℝ)^3*δ ≤ 15 / Real.sqrt K := by
    rw [show 15*(B:ℝ)^3*δ = 15/K by unfold δ tolerance K; field_simp]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hk0
  have he' : ((m:ℝ)/q)^(k-1) ≤ ((m:ℝ)/q)^k*q := by
    calc
      _ ≤ ((m:ℝ)/q)^(k-1)*m := le_mul_of_one_le_right (by positivity) (by exact_mod_cast hm)
      _ = _ := by
        rw [← pow_sub_one_mul hk.ne' ((m:ℝ)/q),mul_assoc,div_mul_cancel₀ _ (by positivity)]
  have hd : 0 ≤ δ := by unfold δ tolerance;change 0 ≤ 1/((B:ℝ)^3*K);positivity
  exact (add_le_add (mul_le_mul he' hδ hd (by positivity))
    (mul_le_mul_of_nonneg_left (add_le_add he le_rfl) (by positivity))).trans_eq (by ring)

def arcConstant (q : ℕ) (A R : ℝ) :=
  ((q:ℝ)+15+20*radixScale q) * A^2 * R * 40000

theorem reduce_to_outside {q m k B : ℕ} (hf : Fine q m) (hm : 0 < m) (hmq : m ≤ q)
    (hk : 0 < k) (hb : B ≤ 2^k) (hqb : q ≤ B) {z L : ℕ}
    (r : Regular (q^k) z B (thickness (q^k)) 40000 (tolerance (q^k) B))
    {U V : Finset ℕ} {α β : ℕ → ℝ} {A R : ℝ} (T : Trio z U V α β A R) (hl : z ≤ L) :
    let X := q^k
    let K := thickness X
    |triReal X L U V α β (discrepancy q m k)| ≤
      arcConstant q A R / Real.sqrt K * ((m:ℝ)^k / K) +
      ((m:ℝ)/q)^k * ∑ a ∈ outside q k B, W q m k a * triOsc X L U V α β a := by
  intro X K
  let S := (complement q k).filter (smoothArc q k B)
  have hq : 0 < q := by have := hf.base;omega
  have hb0 : 1 ≤ B := by omega
  have hh := smooth_total r T hl hf hm hmq hk hb hb0 (filter_subset (smoothArc q k B) (complement q k))
    (fun a ha => (mem_filter.mp ha).2)
  have hu := bias_total r T hl hq hmq hqb
  apply (tri_fourier hq hm hmq hk _ _ _ _ _).trans
  rw [← sum_filter_add_sum_filter_not (complement q k) (smoothArc q k B),mul_add,← add_assoc]
  apply add_le_add _ le_rfl
  refine (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
    (mul_le_mul_of_nonneg_left hh (by positivity))).trans ?_
  have hs := mul_le_mul_of_nonneg_right (scale_triangle hq hm hk hb0 r.hk) (tri_nonneg r T)
  rw [add_mul,mul_assoc _ (tolerance _ _) _, mul_assoc _ (_ + _) _] at hs
  refine hs.trans_eq ?_
  unfold triSize arcConstant K X
  rw [Nat.cast_pow,div_pow]
  have hk0 : 0 < thickness (q^k) := by have := r.hk;linarith
  field_simp

lemma windows_eventual {q : ℕ} (hq : 1 < q) {P : ℕ} (hp : 1 ≤ P) :
    ∀ᶠ k : ℕ in atTop, q ≤ baseWindow q k P ∧ baseWindow q k P ≤ 2^k := by
  have h : Tendsto (fun k : ℕ => (↑(6*q+6:ℕ):ℝ)^P * ((k:ℝ)^P/2^k)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt P
      (by norm_num : (1:ℝ) < 2)).const_mul ((↑(6*q+6:ℕ):ℝ)^P)
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one), eventually_ge_atTop q] with k hh hk
  have h1 : k ≤ Nat.log 2 (q^k) :=
    Nat.le_log_of_pow_le (by decide) (Nat.pow_le_pow_left hq _)
  have he : q ≤ levels (q^k) := by unfold levels;omega
  refine ⟨he.trans (Nat.le_self_pow (by omega : P ≠ 0) _),?_⟩
  rw [← mul_div_assoc,← mul_pow,div_lt_one (by positivity)] at hh
  have he' : ((6*q+6)*k)^P ≤ 2^k := by exact_mod_cast hh.le
  exact (window_bound q k P hq (by omega)).trans
    ((Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.div_le_self k 2)) _).trans he')

theorem major_reduction {C : ℝ} (hc : APControl C) {q m P : ℕ} (hf : Fine q m)
    (hm : 0 < m) (hmq : m ≤ q) (hp : 1 ≤ P) {ε : ℝ} (hε : 0 < ε) (A R : ℝ) :
    ∀ᶠ k : ℕ in atTop,
      let X := q^k
      let E := outside q k (baseWindow q k P)
      ∀ z L : ℕ, (X:ℝ)^((1:ℝ)/2500) ≤ (z:ℝ) → z ≤ L →
      ∀ (U V : Finset ℕ) (α β : ℕ → ℝ), Trio z U V α β A R →
      |triReal X L U V α β (discrepancy q m k)| ≤
        ε * ((m:ℝ)^k / k) +
        ((m:ℝ)/q)^k * ∑ a ∈ E, W q m k a * triOsc X L U V α β a := by
  let c := arcConstant q A R * 2500 / (Real.log q * ε)
  have hq := hf.base
  have ht := tendsto_pow_atTop_atTop_of_one_lt hq
  have hlog := Real.log_pos (show (1:ℝ)<q by exact_mod_cast hq)
  filter_upwards [ht.eventually (eventually_regular hc P),windows_eventual hq hp,
    ht.eventually (thickness_large.eventually (eventually_ge_atTop (c^2))),
    eventually_ge_atTop 1] with k hr hw hK hk
  intro X E z L hz hl U V α β h
  have hs : c ≤ Real.sqrt (thickness X) :=
    (le_abs_self _).trans ((Real.sqrt_sq_eq_abs c).ge.trans (Real.sqrt_le_sqrt hK))
  have hk0 := (hr z hz).hk
  have hk' : 0 < thickness X := by change 1 ≤ thickness X at hk0; linarith
  have he : thickness X = (k:ℝ) * Real.log q / 2500 := by
    unfold X thickness;rw [Nat.cast_pow,Real.log_pow]
  refine (reduce_to_outside hf hm hmq hk hw.2 hw.1 (hr z hz) h hl).trans
    (add_le_add ?_ le_rfl)
  change arcConstant q A R / Real.sqrt (thickness X) * ((m:ℝ)^k / thickness X) ≤ _
  conv_lhs => rhs;rw [he]
  unfold c at hs
  rw [div_le_iff₀ (by positivity)] at hs
  field_simp
  linarith

end
end LargeBaseDigits
