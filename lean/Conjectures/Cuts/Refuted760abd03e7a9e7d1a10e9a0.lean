import Conjectures.Goldbach.DynShiftSieve

/-!
A high lower-layer value forces a complementary prime pair and a
third nearby prime. We count these incidences over a whole interval.
-/
namespace LayerTail
open Finset Filter
open scoped Classical

def primes (n : ℕ) := (Ico 3 n).filter Nat.Prime

def load (n x : ℕ) : ℕ :=
  (if x ∈ primes n then 1 else 0) + (if n-x ∈ primes n then 1 else 0)

def system (n : ℕ) (u v : ℕ → ℚ) : Prop :=
  ∀ i < n/2,
    4*u i = (load n (2*i+1):ℚ) + v i + u ((i+3) % (n/2)) + u ((i+n/2-3) % (n/2)) ∧
    4*v i = u i + v ((i+3) % (n/2)) + v ((i+n/2-3) % (n/2))

lemma load_le (n x : ℕ) : load n x ≤ 2 := by
  unfold load
  split_ifs <;> decide

lemma bound {m : ℕ} (hm : 0 < m) (f : ℕ → ℚ) (a : ℚ) (ha : 2 < a)
    (hf : ∀ i < m, a * f i ≤ 2 + f ((i+3) % m) + f ((i+m-3) % m)) :
    ∀ i < m, (a-2) * f i ≤ 2 := by
  obtain ⟨j,hj,hmax⟩ := exists_max_image (range m) f (nonempty_range_iff.mpr hm.ne')
  intro i hi
  have h := hf j (mem_range.mp hj)
  apply le_trans (mul_le_mul_of_nonneg_left (hmax i (mem_range.mpr hi)) (sub_nonneg.mpr ha.le))
  linarith only [h,hmax _ (mem_range.mpr (Nat.mod_lt (j+3) hm)),
    hmax _ (mem_range.mpr (Nat.mod_lt (j+m-3) hm))]

/- Weighted addition of the equations on seven consecutive sites
for the sum of the layers, and on three for their difference. -/
set_option maxHeartbeats 800000 in
lemma local_test (s w : ℕ → ℚ) (h : ℕ → ℕ)
    (hs : ∀ j ≤ 6, 3*s (j+1) = (h j:ℚ) + s j + s (j+2))
    (hw : ∀ j ≤ 6, 5*w (j+1) = (h j:ℚ) + w j + w (j+2))
    (bs : ∀ j ≤ 8, (3-2)*s j ≤ 2)
    (bw : ∀ j ≤ 8, (5-2)*w j ≤ 2)
    (h2 : ∀ j ≤ 6, h j ≤ 2)
    (hi : 3/2 < s 4 + w 4) :
    ∃ a ≤ 6, h a = 2 ∧ ∃ b ≤ 6, b ≠ a ∧ 0 < h b := by
  have es : 47 * s 4 ≤ 4 + (h 0:ℚ) + 3*h 1 + 8*h 2 + 21*h 3 + 8*h 4 + 3*h 5 + h 6 := by
    linarith only [hs 0 (by decide),hs 1 (by decide),hs 2 (by decide),hs 3 (by decide),
      hs 4 (by decide),hs 5 (by decide),hs 6 (by decide),bs 0 (by decide),bs 8 (by decide)]
  have ew : 25 * w 4 ≤ 8/3 + (h 2:ℚ) + 5*h 3 + h 4 := by
    have e : 23*w 4 = 5*(h 3:ℚ) + h 2 + h 4 + w 2 + w 6 := by
      linarith only [hw 2 (by decide),hw 3 (by decide),hw 4 (by decide)]
    linarith only [e,bw 2 (by decide),bw 6 (by decide),bw 4 (by decide)]
  by_contra! hf
  by_cases h₁ : ∀ j ≤ 6, h j ≤ 1
  · have lim (j : ℕ) (hj : j ≤ 6) : (h j : ℚ) ≤ 1 := by exact_mod_cast h₁ j hj
    linarith only [hi,es,ew,lim 0 (by decide),lim 1 (by decide),lim 2 (by decide),
      lim 3 (by decide),lim 4 (by decide),lim 5 (by decide),lim 6 (by decide)]
  push Not at h₁
  obtain ⟨a,ha,hg⟩ := h₁
  have hv := h2 a ha
  have he : h a = 2 := by omega
  have oth := hf a ha he
  have tot : h 0 + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 ≤ 2 := by
    have z (j : ℕ) (hj : j ≤ 6) : j = a ∨ h j = 0 :=
      or_iff_not_imp_left.mpr (fun hne => Nat.eq_zero_of_le_zero (oth j hj hne))
    have z0 := z 0 (by decide)
    have z1 := z 1 (by decide)
    have z2 := z 2 (by decide)
    have z3 := z 3 (by decide)
    have z4 := z 4 (by decide)
    have z5 := z 5 (by decide)
    have z6 := z 6 (by decide)
    interval_cases a <;> omega
  have t : (h 0:ℚ) + h 1 + h 2 + h 3 + h 4 + h 5 + h 6 ≤ 2 := by exact_mod_cast tot
  linarith only [hi,es,ew,t,Nat.cast_nonneg (α:=ℚ) (h 0),Nat.cast_nonneg (α:=ℚ) (h 1),
    Nat.cast_nonneg (α:=ℚ) (h 2),Nat.cast_nonneg (α:=ℚ) (h 4),Nat.cast_nonneg (α:=ℚ) (h 5),
    Nat.cast_nonneg (α:=ℚ) (h 6)]

def upper (X d : ℕ) := (primes X).filter fun p => p-d ∈ primes X

def closePrimes (X : ℕ) : Finset ℕ :=
  (Icc 1 36).biUnion fun d => upper X d ∪ (upper X d).image (fun p => p-d)

def pairs (X n : ℕ) := (closePrimes X ×ˢ primes X).filter fun z => z.1 + z.2 = n

def window (p : ℕ) := Icc (p/2-9) (p/2+9)

lemma monotone_primes {n X : ℕ} (hn : n ≤ X) : primes n ⊆ primes X := by
  intro p hp
  obtain ⟨h1,h2⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem_Ico.mpr ⟨(mem_Ico.mp h1).1, (mem_Ico.mp h1).2.trans_le hn⟩,h2⟩

lemma mem_close {p r X : ℕ} (hp : p ∈ primes X) (hr : r ∈ primes X)
    (hne : p ≠ r) (hpr : p ≤ r+36) (hrp : r ≤ p+36) : p ∈ closePrimes X := by
  rcases lt_or_gt_of_ne hne with lt | gt
  · apply mem_biUnion.mpr
    refine ⟨r-p, mem_Icc.mpr ⟨by omega, by omega⟩, mem_union_right _ ?_⟩
    exact mem_image.mpr ⟨r,mem_filter.mpr ⟨hr,by rwa [Nat.sub_sub_self lt.le]⟩,
      Nat.sub_sub_self lt.le⟩
  · exact mem_biUnion.mpr ⟨p-r,mem_Icc.mpr ⟨by omega, by omega⟩,
      mem_union_left _ (mem_filter.mpr ⟨hp,by rwa [Nat.sub_sub_self gt.le]⟩)⟩

set_option maxHeartbeats 800000 in
lemma interior {X n i : ℕ} (hn : n ≤ X) (hleft : 12 ≤ i) (hright : i+12 < n/2)
    {u v : ℕ → ℚ} (sys : system n u v) (high : 3/4 < u i) :
    i ∈ (pairs X n).biUnion (fun z => window z.1 ∪ window z.2) := by
  have hm : 0 < n/2 := by omega
  let f := fun j => u j + v j
  let g := fun j => u j - v j
  have eqs (j : ℕ) (hj : j < n/2) :
      3 * f j = (load n (2*j+1):ℚ) + f ((j+3) % (n/2)) + f ((j+n/2-3) % (n/2)) ∧
      5 * g j = (load n (2*j+1):ℚ) + g ((j+3) % (n/2)) + g ((j+n/2-3) % (n/2)) := by
    obtain ⟨h₁,h₂⟩ := sys j hj
    dsimp only [f,g]
    constructor <;> linarith only [h₁,h₂]
  have hle (j : ℕ) : (load n (2*j+1) : ℚ) ≤ 2 := by exact_mod_cast load_le n (2*j+1)
  have bs := bound hm f 3 (by norm_num) (fun j hj => by
    rw [(eqs j hj).1]; exact add_le_add_left (add_le_add_left (hle j) _) _)
  have bw := bound hm g 5 (by norm_num) (fun j hj => by
    rw [(eqs j hj).2]; exact add_le_add_left (add_le_add_left (hle j) _) _)
  let ix := fun j : ℕ => i - 12 + 3*j
  let x := fun j : ℕ => 2*ix (j+1)+1
  have inside (j : ℕ) (hj : j ≤ 8) : ix j < n/2 := by dsimp [ix]; omega
  have eq (j : ℕ) (hj : j ≤ 6) :
      3*f (ix (j+1)) = (load n (x j):ℚ) + f (ix j) + f (ix (j+2)) ∧
      5*g (ix (j+1)) = (load n (x j):ℚ) + g (ix j) + g (ix (j+2)) := by
    have e := eqs (ix (j+1)) (inside _ (by omega))
    have ep : (ix (j+1)+3) % (n/2) = ix (j+2) := by
      rw [show ix (j+1)+3 = ix (j+2) by dsimp [ix]; omega, Nat.mod_eq_of_lt (inside _ (by omega))]
    have em : (ix (j+1)+n/2-3) % (n/2) = ix j := by
      rw [show ix (j+1)+n/2-3 = ix j+n/2 by dsimp [ix]; omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (inside j (by omega))]
    rw [ep,em] at e
    unfold x
    constructor <;> linarith only [e.1,e.2]
  have hc : 3/2 < f (ix 4) + g (ix 4) := by
    rw [show ix 4 = i by dsimp [ix]; omega]
    dsimp [f,g]
    linarith
  obtain ⟨a,ha,ha2,b,hb,hne,hb1⟩ := local_test (fun j => f (ix j)) (fun j => g (ix j))
    (fun j => load n (x j)) (fun j hj => (eq j hj).1) (fun j hj => (eq j hj).2)
    (fun j hj => bs _ (inside j hj)) (fun j hj => bw _ (inside j hj)) (fun _ _ => load_le ..) hc
  have hx : x a ∈ primes n ∧ n-x a ∈ primes n := by
    unfold load at ha2
    split_ifs at ha2 <;> first | exact ⟨by assumption,by assumption⟩ | omega
  have hy : x b ∈ primes n ∨ n-x b ∈ primes n := by
    by_contra! h
    simp [load,h.1,h.2] at hb1
  have hp := monotone_primes hn hx.1
  have hq := monotone_primes hn hx.2
  have hin : i ∈ window (x a) := by
    apply mem_Icc.mpr
    dsimp [x,ix]
    omega
  have hxa : x a < n := (mem_Ico.mp (mem_filter.mp hx.1).1).2
  have hxb : x b < n := by dsimp [x,ix]; omega
  have dab : x a ≤ x b + 36 := by dsimp [x,ix]; omega
  have dba : x b ≤ x a + 36 := by dsimp [x,ix]; omega
  have dif : x a ≠ x b := by dsimp [x,ix]; omega
  apply mem_biUnion.mpr
  rcases hy with hy|hy
  · have h := mem_close hp (monotone_primes hn hy) dif dab dba
    exact ⟨(x a,n-x a),mem_filter.mpr ⟨mem_product.mpr ⟨h,hq⟩,Nat.add_sub_of_le hxa.le⟩,
      mem_union_left _ hin⟩
  · have h := mem_close hq (monotone_primes hn hy) (by omega) (by omega) (by omega)
    exact ⟨(n-x a,x a),mem_filter.mpr ⟨mem_product.mpr ⟨h,hp⟩,Nat.sub_add_cancel hxa.le⟩,
      mem_union_right _ hin⟩

lemma high_card {X n : ℕ} (hn : n ≤ X) {u v : ℕ → ℚ} (sys : system n u v) :
    ((range (n/2)).filter (fun i => 3/4 < u i)).card ≤
      24 + 38*(pairs X n).card := by
  let Z := range 12 ∪ Ico (n/2-12) (n/2)
  let W := fun z : ℕ × ℕ => window z.1 ∪ window z.2
  have hz : Z.card ≤ 24 := by
    apply (card_union_le _ _).trans
    rw [card_range, Nat.card_Ico]
    omega
  have hw (p : ℕ) : (window p).card ≤ 19 := by
    unfold window
    rw [Nat.card_Icc]
    omega
  have hW (z : ℕ × ℕ) : (W z).card ≤ 38 :=
    (card_union_le _ _).trans (Nat.add_le_add (hw z.1) (hw z.2))
  have hU : ((pairs X n).biUnion W).card ≤ 38*(pairs X n).card := by
    refine card_biUnion_le.trans ?_
    have h := sum_le_sum (s:=pairs X n) (fun z _ => hW z)
    simpa only [sum_const, smul_eq_mul, mul_comm] using h
  refine (card_le_card ?_).trans ((card_union_le Z ((pairs X n).biUnion W)).trans
    (Nat.add_le_add hz hU))
  intro i hi
  obtain ⟨hi,hu⟩ := mem_filter.mp hi
  have hi' := mem_range.mp hi
  by_cases hl : 12 ≤ i
  · by_cases hr : i + 12 < n/2
    · exact mem_union_right _ (interior hn hl hr sys hu)
    · exact mem_union_left _ (mem_union_right _ (mem_Ico.mpr ⟨by omega,hi'⟩))
  · exact mem_union_left _ (mem_union_left _ (mem_range.mpr (by omega)))

lemma sum_pairs (M : ℕ) :
    ∑ t ∈ Ico M (2*M), (pairs (4*M) (2*t)).card ≤
      (closePrimes (4*M)).card * (primes (4*M)).card := by
  let A := closePrimes (4*M) ×ˢ primes (4*M)
  let key := fun z : ℕ × ℕ => (z.1 + z.2)/2
  have hs (t : ℕ) : pairs (4*M) (2*t) ⊆ A.filter (fun z => key z = t) := by
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,by dsimp only [key]; omega⟩
  refine (sum_le_sum (s:=Ico M (2*M)) (fun t _ => card_le_card (hs t))).trans ?_
  rw [sum_card_fiberwise_eq_card_filter]
  exact (card_filter_le _ _).trans_eq (card_product ..)

def Prediction : Prop :=
  ∀ n : ℕ, 65536 ≤ n → Even n → ∃ u v : ℕ → ℚ, system n u v ∧
    n ≤ (Nat.log 2 n + 1)^2 * ((range (n/2)).filter (fun i => 3/4 < u i)).card

lemma aggregate (pred : Prediction) (M : ℕ) (hM : 65536 ≤ M) :
    M^2 ≤ (Nat.log 2 (4*M) + 1)^2 *
      (24*M + 38*((closePrimes (4*M)).card * (primes (4*M)).card)) := by
  let k := Nat.log 2 (4*M) + 1
  have h (t : ℕ) (ht : t ∈ Ico M (2*M)) :
      M ≤ k^2 * (24 + 38*(pairs (4*M) (2*t)).card) := by
    obtain ⟨ht₁,ht₂⟩ := mem_Ico.mp ht
    have hle : 2*t ≤ 4*M := by omega
    obtain ⟨u,v,sys,hh⟩ := pred (2*t) (by omega) ⟨t,by omega⟩
    have hk : Nat.log 2 (2*t) + 1 ≤ k := Nat.succ_le_succ (Nat.log_mono_right hle)
    exact (show M ≤ 2*t by omega).trans (hh.trans
      (Nat.mul_le_mul (Nat.pow_le_pow_left hk _) (high_card hle sys)))
  have hsum := sum_le_sum h
  rw [sum_const, smul_eq_mul, Nat.card_Ico,show 2*M-M = M by omega,← sq, ← mul_sum,
    sum_add_distrib,sum_const, smul_eq_mul, Nat.card_Ico,show 2*M-M = M by omega,
    ← mul_sum, mul_comm M 24] at hsum
  exact hsum.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _
    (sum_pairs M)) _))

open Conjectures.Goldbach.ShiftPairSieve
open Conjectures.Goldbach.ShiftPairSieve.Foundation
open Conjectures.Goldbach.ShiftPairSieve.Foundation.CentralSelberg
open Conjectures.Goldbach.ShiftPairSieve.Foundation.OAI.Problem337

lemma pair_count (X d y : ℕ) :
    ((upper X d).card:ℝ) ≤
      (((Ico d (d+X)).filter (fun t => (primorial y).Coprime (t*(t-d)))).card : ℝ) + y := by
  let T := upper X d
  let F := (Ico d (d+X)).filter (fun t => (primorial y).Coprime (t*(t-d)))
  have aux {p : ℕ} (hp : p ∈ T) : 3 ≤ p-d ∧ p < X := by
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact ⟨(mem_Ico.mp (mem_filter.mp h₂).1).1,(mem_Ico.mp (mem_filter.mp h₁).1).2⟩
  have small : (T.filter (fun p => p-d ≤ y)).card ≤ y := by
    apply le_trans (card_le_card_of_injOn (t:=Icc 1 y) (fun p => p-d) ?_ ?_) (by simp)
    · intro p hp
      obtain ⟨hp,hpy⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨le_trans (by decide) (aux hp).1,hpy⟩
    · intro p hp q hq he
      have := (aux (mem_filter.mp hp).1).1
      have := (aux (mem_filter.mp hq).1).1
      change p-d = q-d at he
      omega
  have large : (T.filter (fun p => ¬ p-d ≤ y)).card ≤ F.card := by
    apply card_le_card
    intro p hp
    obtain ⟨hp,hpy⟩ := mem_filter.mp hp
    obtain ⟨hpd,hpx⟩ := aux hp
    obtain ⟨hm,hn⟩ := mem_filter.mp hp
    have h1 := (mem_filter.mp hm).2
    have h2 := (mem_filter.mp hn).2
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,
      (h1.coprime_iff_not_dvd.mpr (fun hu => by have := h1.dvd_primorial_iff.mp hu; omega)).symm.mul_right
        (h2.coprime_iff_not_dvd.mpr (fun hu => hpy (h2.dvd_primorial_iff.mp hu))).symm⟩
  have split := card_filter_add_card_filter_not (s:=T) (fun p : ℕ => p-d ≤ y)
  change (T.card:ℝ) ≤ F.card + y
  exact_mod_cast (show T.card ≤ F.card + y by omega)

/- Use the translated Selberg sieve in DynShiftSieve with the smaller
prime as the free variable. The shift is bounded independently of X. -/
set_option maxHeartbeats 800000 in
lemma shift_estimate :
    ∀ᶠ X : ℕ in atTop, ∀ d : ℕ, 0 < d →
      ((upper X d).card:ℝ) * (Real.log X)^2 ≤ 4114 * X * singular d := by
  filter_upwards [scales,eventually_ge_atTop (2:ℕ)] with X hscale hX
  intro d hd
  have hsing := singular_one_le d
  by_cases hn : (upper X d).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonneg (by positivity) (zero_le_one.trans hsing)
  obtain ⟨x,hx⟩ := hn
  obtain ⟨hp,hq⟩ := mem_filter.mp hx
  obtain ⟨hi,hp⟩ := mem_filter.mp hp
  obtain ⟨hj,hq⟩ := mem_filter.mp hq
  have hu := (mem_Ico.mp hi).1
  have hv := (mem_Ico.mp hj).1
  have he : 2 ∣ d := by
    obtain ⟨a,ha⟩ := hp.odd_of_ne_two (by omega)
    obtain ⟨b,hb⟩ := hq.odd_of_ne_two (by omega)
    exact ⟨a-b, by omega⟩
  obtain ⟨y,hy,hlog,herr⟩ := hscale
  let D := GoldbachSelberg.denominator d (primorial y) (y^8)
  have hz : 1 ≤ y^8 := Nat.one_le_pow _ _ (by omega)
  have hD : 0 < D := GoldbachSelberg.denominator_pos d _ he (squarefree_primorial _) hz
  have hL : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hDen : (Real.log X)^2 ≤ 4096 * singular d * D := by
    have hsq := pow_le_pow_left₀ hL.le hlog 2
    have hEu := euler_mass d y he hd
    have hcut := retained d y he hy
    change _ ≤ 2*singular d * mass d y at hEu
    change mass d y ≤ 2*D at hcut
    nlinarith only [hsq,hEu,mul_le_mul_of_nonneg_left hcut (a := singular d) (by linarith)]
  have hmain : ((X:ℝ)/D)*(Real.log X)^2 ≤ 4096*(X:ℝ)*singular d := by
    calc
      _ ≤ ((X:ℝ)/D)*(4096*singular d*D) := mul_le_mul_of_nonneg_left hDen (by positivity)
      _ = _ := by field_simp
  have hk := (pair_count X d y).trans (add_le_add_left
    (sifted_bound d X (primorial y) (y^8) he (squarefree_primorial y) hz) (y:ℝ))
  have hk' := mul_le_mul_of_nonneg_right hk (sq_nonneg (Real.log X))
  dsimp only [D] at hmain
  nlinarith only [hk', hmain, herr, mul_le_mul_of_nonneg_left hsing (Nat.cast_nonneg (α:=ℝ) X),
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) y) (sq_nonneg (Real.log X))]

theorem close_estimate : ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℕ in atTop,
    ((closePrimes X).card:ℝ) * (Real.log X)^2 ≤ C * X := by
  let D := Icc 1 36
  let K := ∑ d ∈ D, singular d
  have hK : 0 ≤ K := sum_nonneg (fun d _ => zero_le_one.trans (singular_one_le d))
  refine ⟨8228*K + 1, by positivity, ?_⟩
  filter_upwards [shift_estimate] with X hX
  have hc : (closePrimes X).card ≤ ∑ d ∈ D, 2 * (upper X d).card := by
    apply card_biUnion_le.trans
    apply sum_le_sum
    intro d _
    have hu := card_union_le (upper X d) ((upper X d).image (fun p => p-d))
    rw [two_mul]
    exact hu.trans (Nat.add_le_add_left card_image_le _)
  have ht : ((closePrimes X).card : ℝ) ≤ ∑ d ∈ D, 2 * ((upper X d).card:ℝ) := by exact_mod_cast hc
  refine (mul_le_mul_of_nonneg_right ht (sq_nonneg (Real.log X))).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ d ∈ D, (8228*X:ℝ)*singular d := by
      apply sum_le_sum
      intro d hd
      linarith only [hX d (mem_Icc.mp hd).1]
    _ ≤ _ := by
      rw [← mul_sum]
      change 8228 * (X:ℝ) * K ≤ _
      nlinarith only [Nat.cast_nonneg (α:=ℝ) X]

lemma prime_estimate : ∀ᶠ X : ℕ in atTop, ((primes X).card:ℝ) * Real.log X ≤ 5 * X := by
  have h := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (by norm_num : (0:ℝ)<1))
  filter_upwards [h,eventually_ge_atTop (2:ℕ)] with X hx hX
  rw [Nat.floor_natCast] at hx
  have hL : 0 < Real.log (X:ℝ) := Real.log_pos (by exact_mod_cast (show 1<X by omega))
  have hc : (primes X).card ≤ X.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    apply card_le_card
    intro p hp
    obtain ⟨hi,hp⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ico.mp hi).2.le,hp⟩
  have hstep := (le_div_iff₀ hL).mp ((Nat.cast_le (α:=ℝ) |>.mpr hc).trans hx)
  exact hstep.trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]) (by positivity))

lemma bits (X : ℕ) (hX : 1 < X) (hl : 1 ≤ Real.log X) :
    ((Nat.log 2 X + 1 : ℕ):ℝ) ≤ 3 * Real.log X := by
  have hp : (2:ℝ)^(Nat.log 2 X) ≤ (X:ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (show X ≠ 0 by omega)
  have h := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at h
  push_cast
  nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X)]

lemma cube_bound {x : ℝ} (hx : 0 < x) (hl : 0 ≤ Real.log x) :
    (Real.log x)^3 ≤ 27*x := by
  have h := Real.log_le_rpow_div hx.le (by norm_num : (0:ℝ) < 1/3)
  have hp : (x^(1/3 : ℝ))^3 = x := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  refine (pow_le_pow_left₀ hl h 3).trans ?_
  rw [div_pow,hp]
  exact le_of_eq (by ring)

set_option maxHeartbeats 800000 in
lemma contradiction_at_scale (M X : ℕ) (hMX : X = 4*M) (hM : 65536 ≤ M)
    (C : ℝ) (hC : 0 < C)
    (hl : 24000 + 28000*C < Real.log (X:ℝ))
    (hp : ((primes X).card:ℝ) * Real.log X ≤ 5 * X)
    (ht : ((closePrimes X).card:ℝ) * (Real.log X)^2 ≤ C * X)
    (ha : M^2 ≤ (Nat.log 2 X + 1)^2 *
      (24*M + 38*((closePrimes X).card * (primes X).card))) : False := by
  let L := Real.log (X:ℝ)
  let k : ℝ := ((Nat.log 2 X + 1 : ℕ):ℝ)
  let a : ℝ := (closePrimes X).card
  let b : ℝ := (primes X).card
  have h0 : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hl1 : 1 ≤ L := by dsimp only [L]; linarith
  have hl0 : 0 < L := zero_lt_one.trans_le hl1
  have hk : k ≤ 3*L := bits X (by omega) hl1
  have hcube : L^3 ≤ 27*(X:ℝ) := cube_bound (by exact_mod_cast (show X > 0 by omega)) hl0.le
  have hX : (X:ℝ) = 4*M := by exact_mod_cast hMX
  have hab : a * b * L^3 ≤ 5*C*(X:ℝ)^2 := by
    calc
      _ = (a*L^2) * (b*L) := by ring
      _ ≤ (C*X) * (5*X) := mul_le_mul ht hp (by positivity) (by positivity)
      _ = _ := by ring
  have ha' : (M:ℝ)^2 ≤ k^2 * (24*M + 38*(a*b)) := by
    dsimp only [k,a,b]
    exact_mod_cast ha
  have hfin : (M:ℝ)^2 * L ≤ (23328+27360*C)*(M:ℝ)^2 := by
    have hk' := pow_le_pow_left₀ (show 0 ≤ k by positivity) hk 2
    calc
      _ ≤ (3*L)^2 * (24*(M:ℝ) + 38*(a*b)) * L :=
        mul_le_mul_of_nonneg_right (ha'.trans (mul_le_mul_of_nonneg_right hk' (by positivity))) hl0.le
      _ = 216 * M * L^3 + 342 * (a*b*L^3) := by ring
      _ ≤ 216 * M * (27*(X:ℝ)) + 342 * (5*C*(X:ℝ)^2) := by
        exact add_le_add (mul_le_mul_of_nonneg_left hcube (by positivity))
          (mul_le_mul_of_nonneg_left hab (by norm_num))
      _ = _ := by rw [hX]; ring
  have hlt : 23328+27360*C < L := by dsimp only [L]; linarith
  exact (not_lt_of_ge hfin) (by rw [mul_comm ((M:ℝ)^2)]; exact mul_lt_mul_of_pos_right hlt (by positivity))

theorem impossible : ¬ Prediction := by
  intro pred
  obtain ⟨C,hC,ht⟩ := close_estimate
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop (24000 + 28000*C)
  obtain ⟨M,hM⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (65536:ℕ)).and (hlog.and (prime_estimate.and ht)))
  have hm := (hM M le_rfl).1
  obtain ⟨_,hl,hp,hb⟩ := hM (4*M) (by omega)
  exact contradiction_at_scale M _ rfl hm C hC hl hp hb (aggregate pred M hm)

end LayerTail

theorem Conjectures.Cuts.Refuted760abd03e7a9e7d1a10e9a0 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let h := fun i : ℕ => (if i ∈ P then 1 else 0 : ℕ) +
        (if n-i ∈ P then 1 else 0 : ℕ)
      let m := n/2
      ∃ u v : ℕ → ℚ, (∀ i < m,
        4*u i = (h (2*i+1):ℚ) + v i + u ((i+3) % m) + u ((i+m-3) % m) ∧
        4*v i = u i + v ((i+3) % m) + v ((i+m-3) % m)) ∧
        n ≤ k^2 * ((Finset.range m).filter (fun i => (3:ℚ)/4 < u i)).card) := by
  exact LayerTail.impossible
