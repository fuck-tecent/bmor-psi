import Conjectures.Goldbach.AgocHighdegZzetaFifteenAllspaceUniversalConjecture.Cone
import Conjectures.Goldbach.AgocHighdegZzetaSevenAllspaceUniversalConjecture.Part031

/- Adapted from @zhengjieji, Seven, 17 (108bb05fa).
   Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 15, degree eight and five positions. -/
open Seven

-- CubeCRT
section
open NumberField CMGold Finset
open scoped Classical BigOperators
namespace Fifteen
noncomputable section

lemma short_remainder {d : O} (hd : d ≠ 0) (x : O) :
    ∃ r : O, d ∣ x - r ∧ ht r ≤ geoConst K * ht d := by
  let n := nrm d
  have hn : 0 < n := Nat.pos_of_ne_zero (nrm_eq_zero.not.mpr hd)
  obtain ⟨b,hb⟩ := dvd_natCast_nrm d
  change (n:O) = d * b at hb
  let a := qModMk (n:O) (b*x)
  let y := qRepNat K hn a
  have hy : ht y ≤ n := ht_qRepNat_le K hn a
  have hdv : (n:O) ∣ b*x-y := qModMk_eq_iff.mp (qModMk_qRepNat K hn a).symm
  obtain ⟨q,hq⟩ := hdv
  refine ⟨x-d*q, by rw [sub_sub_cancel]; exact dvd_mul_right _ _, ?_⟩
  have he : (n:ℤ) • (x-d*q) = d * y := by
    rw [zsmul_eq_mul,Int.cast_natCast,show y = b*x - (n:O)*q by rw [← hq,sub_sub_cancel]]
    rw [hb]
    ring
  have hh := (ht_mul_le d y).trans (mul_le_mul_of_nonneg_left hy
    (mul_nonneg (geoConst_pos K).le (ht_nonneg d)))
  rw [← he,ht_zsmul,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),mul_comm _ (n:ℝ)] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem small_representative (τ : O →+ G) (hs : Function.Surjective τ)
    (hm : ∀ a, τ a = 0 → ∀ b, τ (a*b) = 0) {H : ℕ}
    (hc : Fintype.card G < H^8) (g : G) :
    ∃ r : O, τ r = g ∧ ht r ≤ geoConst K * H := by
  let C := coneCell H 0
  have h1 : ¬ Set.InjOn τ (↑C) := by
    intro h
    have he := card_le_univ (C.image τ)
    rw [card_image_of_injOn h, show C.card = H^8 from coneCell_card _ _] at he
    exact hc.not_ge he
  unfold Set.InjOn at h1
  push Not at h1
  obtain ⟨a,ha,b,hb,he,hne⟩ := h1
  obtain ⟨x,rfl⟩ := hs g
  obtain ⟨r,⟨z,hz⟩,hr⟩ := short_remainder (sub_ne_zero.mpr hne) x
  refine ⟨r,?_,hr.trans (mul_le_mul_of_nonneg_left (coneCell_ht ha hb) (geoConst_pos K).le)⟩
  have hk : τ (x-r) = 0 := by rw [hz,hm _ (by rw [map_sub,he,sub_self])]
  rw [map_sub] at hk
  exact (sub_eq_zero.mp hk).symm

def cubeBase (n : ℕ) := coneCell n 0

lemma cube_mem (n : ℕ) (x : O) :
    x ∈ cubeBase n ↔ ∀ i, 0 ≤ coord x i ∧ coord x i < (n:ℤ) := by
  simp [cubeBase,coneCell_mem]

lemma cube_card (n : ℕ) : (cubeBase n).card = n^8 := coneCell_card n _

def cubeBias (B : ℕ) : O :=
  (RingOfIntegers.basis K).equivFun.symm fun _ => (B:ℤ)

lemma coord_cubeBias (B : ℕ) (i : Idx K) : coord (cubeBias B) i = B := by
  change (RingOfIntegers.basis K).equivFun ((RingOfIntegers.basis K).equivFun.symm _) i = _
  rw [LinearEquiv.apply_symm_apply]

lemma cube_overlap {n B : ℕ} {a : O} (ha : ht a ≤ B) {x : O}
    (hx : x ∈ cubeBase (n-2*B)) :
    x + cubeBias B ∈ cubeBase n ∧ x + cubeBias B + a ∈ cubeBase n := by
  have hi (i : Idx K) : -(B:ℤ) ≤ coord a i ∧ coord a i ≤ (B:ℤ) := by
    have h := (ht_le_iff (by positivity)).mp ha i
    rw [← abs_le]
    exact_mod_cast h
  constructor <;> rw [cube_mem] <;> intro i <;>
    simp only [coord_add,coord_cubeBias] <;>
    have := (cube_mem _ _).mp hx i <;> specialize hi i <;> omega


lemma sum_omitted {α : Type*} (s t : Finset α) (f : α → ℝ) {L : ℝ}
    (hf : ∀ x, |f x| ≤ L) (hs : s ⊆ t) :
    |(∑ x ∈ t, f x) - ∑ x ∈ s, f x| ≤ ((t.card:ℝ) - s.card) * L := by
  rw [← sum_sdiff_eq_sub hs]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hf x).trans_eq ?_)
  rw [sum_const,card_sdiff_of_subset hs,nsmul_eq_mul,Nat.cast_sub (card_le_card hs)]

lemma sum_compare {α : Type*} (s t : Finset α) (f g : α → ℝ) {L : ℝ}
    (hf : ∀ x, |f x| ≤ L) (hg : ∀ x, |g x| ≤ L)
    (e d : α ↪ α) (he : s.map e ⊆ t) (hd : s.map d ⊆ t)
    (h : ∀ x ∈ s, f (e x) = g (d x)) :
    |(∑ x ∈ t, f x) - ∑ x ∈ t, g x| ≤ 2 * ((t.card:ℝ) - s.card) * L := by
  have h1 := sum_omitted _ _ _ hf he
  have h2 := sum_omitted _ _ _ hg hd
  rw [sum_map,card_map,sum_congr rfl h] at h1
  rw [sum_map,card_map,abs_sub_comm] at h2
  apply (abs_sub_le _ (∑ x ∈ s, g (d x)) _).trans
  exact (add_le_add h1 h2).trans_eq (by ring)

lemma cube_translate {n B : ℕ} {a : O} (ha : ht a ≤ B) {L : ℝ}
    (f : O → ℝ) (hf : ∀ x, |f x| ≤ L) :
    |(∑ x ∈ cubeBase n, f (x+a)) - ∑ x ∈ cubeBase n, f x| ≤
      2 * ((n:ℝ)^8 - ((n-2*B:ℕ):ℝ)^8) * L := by
  let e := (Equiv.addRight (cubeBias B)).toEmbedding
  let d := (Equiv.addRight (cubeBias B + a)).toEmbedding
  have he : (cubeBase (n-2*B)).map e ⊆ cubeBase n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact (cube_overlap ha hx).1
  have hd : (cubeBase (n-2*B)).map d ⊆ cubeBase n := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change x + (cubeBias B + a) ∈ cubeBase n
    rw [← add_assoc]
    exact (cube_overlap ha hx).2
  have hh := sum_compare _ _ (fun x => f (x+a)) f (fun _ => hf _) hf e d he hd
    (fun x _ => congrArg f (add_assoc x (cubeBias B) a))
  simpa only [cube_card,Nat.cast_pow] using hh


abbrev CubeSample (n : ℕ) := ↥(cubeBase n)

def cubeLoss (n B : ℕ) : ℝ :=
  2 * ((n:ℝ)^8 - ((n-2*B:ℕ):ℝ)^8) / (n:ℝ)^8

lemma cubeLoss_nonneg (n B : ℕ) : 0 ≤ cubeLoss n B := by
  have h : ((n-2*B:ℕ):ℝ)^8 ≤ (n:ℝ)^8 := by gcongr; exact Nat.sub_le _ _
  exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr h)) (by positivity)

def cubeAverage (τ : O →+ G) (n : ℕ) (f : G → ℝ) (y : G) :=
  𝔼 x : CubeSample n, f (τ (x : O) + y)

omit [Fintype G] in
lemma cube_average_eq (τ : O →+ G) (n : ℕ) (f : G → ℝ) (y : G) :
    cubeAverage τ n f y = (∑ x ∈ cubeBase n, f (τ x + y)) / (n:ℝ)^8 := by
  unfold cubeAverage
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_coe,cube_card,Nat.cast_pow]
  congr 1
  exact Finset.sum_attach (cubeBase n) (fun x => f (τ x + y))

lemma cube_mean_zero (τ : O →+ G) (n : ℕ) {f : G → ℝ} (hf : ∑ y, f y = 0) :
    ∑ y, cubeAverage τ n f y = 0 := by
  have he (x : CubeSample n) : (∑ y, f (τ (x:O) + y)) = 0 :=
    (Equiv.sum_comp (Equiv.addLeft _) f).trans hf
  simp only [cubeAverage,← expect_sum_comm,he,expect_const_zero]

lemma mean_zero_abs {f : G → ℝ} (hf : ∑ y, f y = 0) (x : G) {L : ℝ}
    (h : ∀ y, |f y - f x| ≤ L) : |f x| ≤ L := by
  have ht := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s := univ) fun y _ => h y)
  rw [sum_sub_distrib,hf,zero_sub,abs_neg,sum_const,sum_const,card_univ,nsmul_eq_mul,
    nsmul_eq_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at ht
  exact le_of_mul_le_mul_left ht (by positivity)

theorem cube_contract (τ : O →+ G) {n B : ℕ}
    (hr : ∀ g, ∃ r, τ r = g ∧ ht r ≤ B)
    {L : ℝ} {f : G → ℝ} (hf : ∑ y, f y = 0) (hL : ∀ y, |f y| ≤ L) (y : G) :
    |cubeAverage τ n f y| ≤ cubeLoss n B * L := by
  apply mean_zero_abs (cube_mean_zero τ n hf)
  intro z
  obtain ⟨a,ha,hb⟩ := hr (z-y)
  have hh := cube_translate (n := n) hb (fun x => f (τ x + y)) (fun _ => hL _)
  simp only [map_add,ha,add_assoc,sub_add_cancel] at hh
  rw [cube_average_eq,cube_average_eq,← sub_div,abs_div,abs_of_nonneg (by positivity :
    (0:ℝ) ≤ (n:ℝ)^8),cubeLoss,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right hh (by positivity)


abbrev CubeDraw (n k : ℕ) := Fin k → CubeSample n

def cubeSum {n k : ℕ} (x : CubeDraw n k) : O := ∑ i, (x i : O)

def cubeMix (τ : O →+ G) (n k : ℕ) (f : G → ℝ) (y : G) :=
  𝔼 x : CubeDraw n k, f (τ (cubeSum x) + y)

omit [Fintype G] in
lemma cubeMix_zero (τ : O →+ G) (n : ℕ) (f : G → ℝ) :
    cubeMix τ n 0 f = f := by
  funext y
  simp [cubeMix,cubeSum]

omit [Fintype G] in
lemma cubeMix_succ (τ : O →+ G) (n k : ℕ) (f : G → ℝ) :
    cubeMix τ n (k+1) f = cubeAverage τ n (cubeMix τ n k f) := by
  funext y
  unfold cubeAverage cubeMix
  rw [← expect_product',univ_product_univ]
  symm
  refine Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (k+1) => CubeSample n)) _ _ fun z => ?_
  simp only [Fin.consEquiv_apply,cubeSum,Fin.sum_univ_succ,Fin.cons_succ,Fin.cons_zero,map_add]
  congr 1
  abel

theorem cube_mixing (τ : O →+ G) {n B : ℕ}
    (hr : ∀ g, ∃ r, τ r = g ∧ ht r ≤ B)
    {f : G → ℝ} (hf : ∑ y, f y = 0) (hL : ∀ y, |f y| ≤ 1) (k : ℕ) :
    (∑ y, cubeMix τ n k f y) = 0 ∧ ∀ y, |cubeMix τ n k f y| ≤ cubeLoss n B ^ k := by
  induction k with
  | zero => rw [cubeMix_zero,pow_zero]; exact ⟨hf,hL⟩
  | succ k ih =>
    rw [cubeMix_succ,pow_succ']
    exact ⟨cube_mean_zero τ n ih.1,cube_contract τ hr ih.1 ih.2⟩

lemma cubeSample_nonempty {n : ℕ} (hn : 0 < n) : Nonempty (CubeSample n) := by
  have he : 0 < (cubeBase n).card := by rw [cube_card]; positivity
  exact (card_pos.mp he).to_subtype

theorem cube_uniform (τ : O →+ G) (hs : Function.Surjective τ)
    (hm : ∀ a, τ a = 0 → ∀ b, τ (a*b) = 0) {H n B : ℕ}
    (hc : Fintype.card G < H^8) (hn : 0 < n) (hb : geoConst K * H ≤ B)
    (k : ℕ) (y z : G) :
    |(𝔼 x : CubeDraw n k, if τ (cubeSum x) + y = z then (1:ℝ) else 0) -
      1 / (Fintype.card G:ℝ)| ≤ cubeLoss n B ^ k := by
  have hr (g : G) : ∃ r, τ r = g ∧ ht r ≤ B := by
    obtain ⟨r,h1,h2⟩ := small_representative τ hs hm hc g
    exact ⟨r,h1,h2.trans hb⟩
  let f (w : G) : ℝ := (if w = z then 1 else 0) - 1 / Fintype.card G
  have hq : 0 < (Fintype.card G:ℝ) := by positivity
  have hf : ∑ w, f w = 0 := by
    simp only [f,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
    field_simp
    ring
  have hL (w) : |f w| ≤ 1 := by
    have h1 : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast Fintype.card_pos
    have h2 : 1 / (Fintype.card G:ℝ) ≤ 1 := (div_le_iff₀ hq).mpr (by simpa using h1)
    have h3 : (0:ℝ) ≤ 1 / Fintype.card G := by positivity
    unfold f
    rw [abs_le]
    split <;> constructor <;> linarith only [h2,h3]
  have : Nonempty (CubeSample n) := cubeSample_nonempty hn
  have hh := (cube_mixing τ (n := n) hr hf hL k).2 y
  simpa only [cubeMix,f,expect_sub_distrib,Fintype.expect_const] using hh


lemma cubeLoss_le (n B : ℕ) (hn : 0 < n) :
    cubeLoss n B ≤ 32 * B / n := by
  have hh : 0 < (n:ℝ) := by positivity
  let r : ℝ := ((n-2*B:ℕ):ℝ)
  have h1 : r ≤ n := by unfold r; exact_mod_cast Nat.sub_le _ _
  have h2 : (n:ℝ) ≤ r + 2*B := by unfold r; exact_mod_cast (by omega : n ≤ n-2*B + 2*B)
  have hr : 0 ≤ r := by unfold r; positivity
  have hs (j : ℕ) : (n:ℝ)^(j+1) - r^(j+1) ≤ (j+1:ℝ)*n^j*(2*B) := by
    induction j with
    | zero => simp; linarith
    | succ j ih =>
      have hb := mul_le_mul_of_nonneg_left ih hh.le
      have he := mul_le_mul (show (n:ℝ) - r ≤ 2*B by linarith)
        (pow_le_pow_left₀ hr h1 (j+1)) (by positivity) (by positivity)
      push_cast
      simp only [pow_succ] at hb he ⊢
      linarith only [hb,he]
  have ht : (n:ℝ)^8 - r^8 ≤ 8*(n:ℝ)^7*(2*B) := by
    have hj := hs 7
    norm_num at hj
    exact sub_le_iff_le_add.mpr hj
  unfold cubeLoss
  rw [div_le_div_iff₀ (by positivity) hh]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht
    (by norm_num : (0:ℝ) ≤ 2)) hh.le).trans_eq (by ring)

lemma cubeSum_bound {n k : ℕ} (x : CubeDraw n k) : ht (cubeSum x) ≤ k * (n:ℝ) := by
  have hh (i : Fin k) : ht (x i : O) ≤ n := by
    have hn := (card_pos.mpr (show (cubeBase n).Nonempty from ⟨_,(x i).property⟩))
    rw [cube_card] at hn
    have hp : 0 < n := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have hz : (0:O) ∈ cubeBase n := (cube_mem n 0).mpr (by simp [coord,hp])
    simpa using coneCell_ht (h := n) (n := 0) (x i).property hz
  have he : ∀ S : Finset (Fin k), ht (∑ i ∈ S, (x i:O)) ≤ S.card * (n:ℝ) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp [ht_zero]
    | @insert i S hi ih =>
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      exact (ht_add_le _ _).trans ((add_le_add (hh i) ih).trans_eq (by ring))
  simpa [cubeSum] using he univ

end
end Fifteen
end

-- CubeModel
section
open NumberField CMGold Finset
open scoped Classical BigOperators
namespace Fifteen
noncomputable section

variable {P Ω : Type*} (F : P → Type*) [∀ p, Fintype (F p)]
    (I : Finset P) (J : I → Ideal O)

def cubeMap : O →+ ((p : I) → O ⧸ J p) where
  toFun x p := Ideal.Quotient.mk (J p) x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma cubeMap_surj (hc : Pairwise (Function.onFun IsCoprime J)) :
    Function.Surjective (cubeMap I J) := by
  intro z
  obtain ⟨y,hy⟩ := Ideal.pi_quotient_surjective hc z
  exact ⟨y,funext hy⟩

lemma cubeMap_mul (x : O) (hx : cubeMap I J x = 0) (y : O) : cubeMap I J (x*y) = 0 := by
  funext p
  change Ideal.Quotient.mk _ _ = 0
  rw [map_mul,show Ideal.Quotient.mk (J p) x = 0 from congrFun hx p,zero_mul]

def crtMass : ℝ := ∏ p ∈ I, 1 / (Fintype.card (F p):ℝ)

lemma cubeMap_card [∀ p, Fintype (O ⧸ J p)] (e : ∀ p : I, O ⧸ J p ≃ F p) :
    Fintype.card ((p : I) → O ⧸ J p) = ∏ p ∈ I, Fintype.card (F p) := by
  rw [Fintype.card_pi,← prod_attach I (fun p => Fintype.card (F p))]
  exact prod_congr rfl fun p _ => Fintype.card_congr (e p)

lemma crtMass_eq : crtMass F I = 1 / ((∏ p ∈ I, Fintype.card (F p) : ℕ) : ℝ) := by
  rw [crtMass,prod_div_distrib,prod_const_one,Nat.cast_prod]

set_option maxHeartbeats 700000 in
theorem cube_approx (hc : Pairwise (Function.onFun IsCoprime J))
    {n k B H : ℕ} (hn : 0 < n) (hb : geoConst K * H ≤ B)
    (hq : (∏ p ∈ I, Fintype.card (F p)) < H^8)
    (a : CubeDraw n k → ∀ p, F p)
    (e : ∀ p : I, (O ⧸ J p) ≃ F p)
    (ha : ∀ x, ∀ p : I, a x p = e p (Ideal.Quotient.mk _ (cubeSum x)))
    (y : ∀ p, F p) :
    |(𝔼 x : CubeDraw n k, if ∀ p ∈ I, a x p = y p then (1:ℝ) else 0) - crtMass F I| ≤
      (32*B / (n:ℝ))^k := by
  let _ : ∀ p, Fintype (O ⧸ J p) := fun p => Fintype.ofEquiv (F p) (e p).symm
  let z (p : I) := (e p).symm (y p)
  have h1 := cubeMap_card F I J e
  have he (x : CubeDraw n k) :
      (∀ p ∈ I, a x p = y p) ↔ cubeMap I J (cubeSum x) + 0 = z := by
    rw [add_zero, funext_iff]
    constructor
    · intro h p
      exact (e p).eq_symm_apply.mpr ((ha x p).symm.trans (h p p.property))
    intro h p hp
    rw [ha x ⟨p,hp⟩]
    exact (e ⟨p,hp⟩).eq_symm_apply.mp (h ⟨p,hp⟩)
  have ht := cube_uniform (cubeMap I J) (cubeMap_surj I J hc) (cubeMap_mul I J)
    (h1.trans_lt hq) hn hb k 0 z
  have he' (x : CubeDraw n k) :
      (if ∀ p ∈ I, a x p = y p then (1:ℝ) else 0) =
        @ite ℝ (cubeMap I J (cubeSum x) + 0 = z) (Classical.propDecidable _) 1 0 := by
    by_cases h : ∀ p ∈ I, a x p = y p
    · rw [ite_eq_left h, ite_eq_left ((he x).mp h)]
    rw [ite_eq_right h, ite_eq_right (mt (he x).mpr h)]
  simp_rw [he',crtMass_eq]
  rw [h1] at ht
  exact ht.trans (pow_le_pow_left₀ (cubeLoss_nonneg n B) (cubeLoss_le n B hn) k)


def cubeWeight {n k : ℕ} (w : Ω → ℝ) (u : Ω × CubeDraw n k) :=
  w u.1 / (Fintype.card (CubeDraw n k):ℝ)

lemma cubeWeight_sum {n k : ℕ} (S : Finset Ω) (w : Ω → ℝ) (f : Ω × CubeDraw n k → ℝ) :
    (∑ x ∈ S ×ˢ univ, cubeWeight w x * f x) = ∑ a ∈ S, w a * 𝔼 r, f (a,r) := by
  rw [sum_product]
  refine sum_congr rfl fun a _ => ?_
  simp only [cubeWeight,Fintype.expect_eq_sum_div_card,← mul_sum]
  ring

lemma cubeWeight_total (S : Finset Ω) (w : Ω → ℝ) {n : ℕ} (hn : 0 < n) (k : ℕ) :
    (∑ x ∈ S ×ˢ (univ : Finset (CubeDraw n k)), cubeWeight w x) = ∑ x ∈ S, w x := by
  have : Nonempty (CubeSample n) := cubeSample_nonempty hn
  simpa using cubeWeight_sum S w (fun _ : Ω × CubeDraw n k => (1:ℝ))

set_option maxHeartbeats 500000 in
theorem cube_CRTApprox (hc : Pairwise (Function.onFun IsCoprime J))
    {n k B H : ℕ} (hn : 0 < n) (hb : geoConst K * H ≤ B)
    (hq : (∏ p ∈ I, Fintype.card (F p)) < H^8)
    {η : ℝ} (hη : (32*B / (n:ℝ))^k * (H:ℝ)^8 ≤ η)
    (S : Finset Ω) (w : Ω → ℝ) (hw : ∀ x ∈ S, 0 ≤ w x) (h1 : ∑ x ∈ S, w x = 1)
    (a : Ω × CubeDraw n k → ∀ p, F p)
    (e : Ω → ∀ p : I, (O ⧸ J p) ≃ F p)
    (ha : ∀ x ∈ S, ∀ r, ∀ p : I, a (x,r) p = e x p (Ideal.Quotient.mk _ (cubeSum r))) :
    CRTApprox (S ×ˢ univ) (cubeWeight w) F a I η := by
  intro y
  let W := crtMass F I
  let f (x : Ω × CubeDraw n k) : ℝ := if ∀ p ∈ I, a x p = y p then 1 else 0
  let D := (32*B / (n:ℝ))^k
  have he : (∑ x ∈ S ×ˢ univ, cubeWeight w x * f x) - W =
      ∑ x ∈ S, w x * ((𝔼 r, f (x,r)) - W) := by
    simp only [cubeWeight_sum,mul_sub,sum_sub_distrib,← sum_mul,h1,one_mul]
  change |(∑ x ∈ S ×ˢ univ, cubeWeight w x * f x) - W| ≤ η * W
  rw [he]
  have hu : |∑ x ∈ S, w x * ((𝔼 r, f (x,r)) - W)| ≤ D := by
    apply (abs_sum_le_sum_abs _ _).trans
    have ht : ∑ x ∈ S, w x * D = D := by rw [← sum_mul,h1,one_mul]
    apply le_trans _ ht.le
    refine sum_le_sum fun x hx => ?_
    rw [abs_mul,abs_of_nonneg (hw x hx)]
    exact mul_le_mul_of_nonneg_left (cube_approx F I J hc hn hb hq
      (fun r => a (x,r)) (e x) (ha x hx) y) (hw x hx)
  have hp : 0 < ((∏ p ∈ I, Fintype.card (F p) : ℕ):ℝ) := by
    have ht (p : I) : 0 < Fintype.card (F p.val) :=
      Fintype.card_pos_iff.mpr ⟨y p⟩
    exact_mod_cast (prod_pos (fun p h => ht ⟨p,h⟩) : 0 < ∏ p ∈ I, Fintype.card (F p))
  apply hu.trans
  rw [show W = _ from crtMass_eq F I,mul_one_div,le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hq.le) (by unfold D; positivity)).trans hη

end
end Fifteen
end
