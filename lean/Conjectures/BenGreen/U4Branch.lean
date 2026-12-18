import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical Pointwise
namespace BranchGrowth
noncomputable section
variable {p n : ℕ}

abbrev V (p n : ℕ) := Fin n → ZMod p

def cut (k : ℕ) (x : V p n) : V p n := fun j => if j.val < k then x j else 0

lemma cut_full (x : V p n) : cut n x = x := by
  funext j
  exact ite_eq_left j.isLt

lemma cut_cut (i : Fin n) (x : V p n) : cut i.val (cut (i.val+1) x) = cut i.val x := by
  funext j
  by_cases h : j.val < i.val
  · simp [cut,h,Nat.lt_succ_of_lt h]
  · simp [cut,h]

lemma cut_eq (k : ℕ) (x y : V p n) :
    cut k x = cut k y ↔ ∀ j : Fin n, j.val < k → x j = y j := by
  constructor
  · intro h j hj
    simpa only [cut,ite_eq_left hj] using congrFun h j
  · intro h
    funext j
    by_cases hj : j.val < k
    · simp [cut,hj,h j hj]
    · simp [cut,hj]

lemma growth (E : ℕ → Finset (V p n)) (b : Fin n → ℕ)
    (h0 : (E 0).Nonempty)
    (hs : ∀ i : Fin n, ∀ x ∈ E i.val, ∃ C : Finset (ZMod p), b i ≤ C.card ∧
      ∀ t ∈ C, ∃ y ∈ E (i.val+1), cut i.val y = x ∧ y i = t) :
    ∏ i, b i ≤ (E n).card := by
  let I (k : ℕ) := univ.filter fun j : Fin n => j.val < k
  have step (i : Fin n) : (E i.val).card * b i ≤ (E (i.val+1)).card := by
    calc
      _ = ∑ _x ∈ E i.val, b i := by rw [sum_const,smul_eq_mul]
      _ ≤ ∑ x ∈ E i.val, ((E (i.val+1)).filter fun y => cut i.val y = x).card := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨C,hC,ht⟩ := hs i x hx
        refine hC.trans (card_le_card_of_surjOn (fun y => y i) ?_)
        intro t htc
        obtain ⟨y,hy,he,hi⟩ := ht t htc
        exact ⟨y,mem_filter.mpr ⟨hy,he⟩,hi⟩
      _ ≤ _ := by
        rw [sum_card_fiberwise_eq_card_filter]
        exact card_le_card (filter_subset _ _)
  have aux (k : ℕ) (hk : k ≤ n) : ∏ i ∈ I k, b i ≤ (E k).card := by
    induction k with
    | zero =>
      simpa [I] using (card_pos.mpr h0 : 1 ≤ (E 0).card)
    | succ k ih =>
      let i : Fin n := ⟨k,hk⟩
      have he : I (k+1) = insert i (I k) := by
        ext j
        simp only [I,mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,i]
        omega
      rw [he,prod_insert (by simp [i,I]),mul_comm]
      exact (Nat.mul_le_mul_right _ (ih (by omega))).trans (step i)
  have he : I n = univ := by ext j; simp [I]
  simpa only [he] using aux n le_rfl

def child (D : Finset (V p n)) (i : Fin n) (x : V p n) :=
  (D.filter fun y => ∀ j : Fin n, j < i → x j = y j).image fun y => y i

def dif (D : Finset (V p n)) := (D ×ˢ D).image fun z => z.1 - z.2

def width (p m : ℕ) := min p (m+m-1)

variable [Fact p.Prime]

lemma diff_count (D : Finset (V p n)) (m : Fin n → ℕ) (hD : D.Nonempty)
    (hm : ∀ i, 1 ≤ m i ∧ m i ≤ p ∧ ∀ x ∈ D, m i ≤ (child D i x).card) :
    ∏ i, width p (m i) ≤ (dif D).card := by
  let E (k : ℕ) := (dif D).image (cut k)
  have he : E n = dif D := by simp [E,show cut (p:=p) (n:=n) n = id from funext cut_full]
  rw [← he]
  apply growth
  · obtain ⟨x,hx⟩ := hD
    have hx' : x-x ∈ dif D := mem_image.mpr ⟨(x,x),mem_product.mpr ⟨hx,hx⟩,rfl⟩
    exact ⟨_,mem_image_of_mem _ hx'⟩
  intro i x hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := mem_image.mp hw
  obtain ⟨hu,hv⟩ := mem_product.mp huv
  let S := child D i u
  let T := child D i v
  have hs : m i ≤ S.card := (hm i).2.2 u hu
  have ht : m i ≤ (-T).card := by rw [card_neg]; exact (hm i).2.2 v hv
  refine ⟨S + -T,?_,?_⟩
  · have hi := (hm i).1
    refine le_trans ?_ (ZMod.cauchy_davenport Fact.out (card_pos.mp (hi.trans hs))
      (card_pos.mp (hi.trans ht)))
    unfold width
    omega
  · intro t h
    obtain ⟨a,ha,c,hn,rfl⟩ := mem_add.mp h
    obtain ⟨b,hb,rfl⟩ := mem_neg.mp hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb
    obtain ⟨hy,huy⟩ := mem_filter.mp hy
    obtain ⟨hz,hvz⟩ := mem_filter.mp hz
    have hd : y-z ∈ dif D := mem_image.mpr ⟨(y,z),mem_product.mpr ⟨hy,hz⟩,rfl⟩
    refine ⟨_,mem_image_of_mem (cut (i.val+1)) hd,?_,?_⟩
    · rw [cut_cut,cut_eq]
      intro j hj
      change y j - z j = u j - v j
      rw [huy j hj,hvz j hj]
    · simp [cut,sub_eq_add_neg]

def thin (p : ℕ) (m : Fin n → ℕ) := univ.filter fun i => 4*m i ≤ 3*p

def valid (D : Finset (V p n)) (m : Fin n → ℕ) (v : V p n) :=
  ∀ i ∈ thin p m, ∀ x ∈ D, ∀ y ∈ D, cut i.val (x-y) = cut i.val v →
    ∃ t ∈ child D i x, t-v i ∈ child D i y

lemma subspace (D : Finset (V p n)) (m : Fin n → ℕ)
    (h : ∀ i, 4*m i ≤ 3*p → ∃ (b : ZMod p) (a : V p n), ∀ x ∈ D,
      b + ∑ j ∈ univ.filter (fun j => j < i), a j * x j ∈ child D i x) :
    ∃ U : Submodule (ZMod p) (V p n), n - Module.finrank (ZMod p) U ≤ (thin p m).card ∧
      ∀ v ∈ U, valid D m v := by
  let I := thin p m
  have hh (i : I) := h i.val (mem_filter.mp i.property).2
  choose b a ha using hh
  let s (i : I) := univ.filter (fun j => j < i.val)
  let f : V p n →ₗ[ZMod p] (I → ZMod p) :=
    { toFun := fun v i => v i.val - ∑ j ∈ s i, a i j * v j
      map_add' := by
        intro x y
        funext i
        simp only [Pi.add_apply,mul_add,sum_add_distrib]
        ring
      map_smul' := by
        intro c x
        funext i
        simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sub,mul_sum]
        congr 1
        exact sum_congr rfl fun j _ => by ring }
  refine ⟨f.ker,?_,?_⟩
  · have h1 := f.finrank_range_add_finrank_ker
    have h2 := f.range.finrank_le
    simp only [V,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at h1 h2
    unfold V
    unfold I at h1 h2
    omega
  · intro v hv i hi x hx y hy hxy
    let t : I := ⟨i,hi⟩
    have he : v i - ∑ j ∈ s t, a t j * v j = 0 :=
      congrFun (LinearMap.mem_ker.mp hv) t
    have hm : v i = (∑ j ∈ s t, a t j * x j) - ∑ j ∈ s t, a t j * y j := by
      rw [sub_eq_zero.mp he,← sum_sub_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [← (cut_eq _ _ _).mp hxy j (mem_filter.mp hj).2,Pi.sub_apply,mul_sub]
    refine ⟨_,ha t x hx,?_⟩
    rw [hm,add_sub_assoc,sub_sub_cancel]
    exact ha t y hy

def choices (p m : ℕ) := if 4*m ≤ 3*p then 1 else 2*m-p

lemma common (A B : Finset (ZMod p)) (v : ZMod p) :
    A.card + B.card - p ≤ (A.filter fun t => t-v ∈ B).card := by
  let C := B.image (fun y => y+v)
  have hC : C.card = B.card := card_image_of_injective _ (fun _ _ he => add_right_cancel he)
  have he : (A.filter fun t => t-v ∈ B) = A ∩ C := by
    ext t
    simp only [mem_filter,mem_inter,C,mem_image]
    constructor
    · rintro ⟨h,h'⟩
      exact ⟨h,t-v,h',sub_add_cancel _ _⟩
    · rintro ⟨h,y,hy,rfl⟩
      exact ⟨h,by simpa using hy⟩
  rw [he]
  have h := card_union_add_card_inter A C
  have hu := card_le_univ (A ∪ C)
  rw [ZMod.card] at hu
  omega

def nodes (D : Finset (V p n)) (v : V p n) (k : ℕ) :=
  ((D ×ˢ D).filter fun t => cut k (t.1-t.2) = cut k v).image fun t => cut k t.1

lemma many (D : Finset (V p n)) (m : Fin n → ℕ) (hD : D.Nonempty)
    (hm : ∀ i, 1 ≤ m i ∧ m i ≤ p ∧ ∀ x ∈ D, m i ≤ (child D i x).card)
    (v : V p n) (hv : valid D m v) :
    ∏ i, choices p (m i) ≤ (D.filter fun x => x-v ∈ D).card := by
  have he : nodes D v n ⊆ D.filter fun x => x-v ∈ D := by
    intro x hx
    obtain ⟨⟨y,z⟩,h,rfl⟩ := mem_image.mp hx
    simp only [mem_filter,mem_product,cut_full] at h
    rw [cut_full,mem_filter,← h.2,sub_sub_cancel]
    exact h.1
  refine le_trans (growth (nodes D v) _ ?_ ?_) (card_le_card he)
  · obtain ⟨x,hx⟩ := hD
    exact ⟨_,mem_image.mpr ⟨(x,x),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hx⟩,by
      simp [cut_eq]⟩,rfl⟩⟩
  intro i w hw
  obtain ⟨⟨x,y⟩,h,rfl⟩ := mem_image.mp hw
  obtain ⟨hxy,hv'⟩ := mem_filter.mp h
  obtain ⟨hx,hy⟩ := mem_product.mp hxy
  refine ⟨(child D i x).filter fun t => t-v i ∈ child D i y,?_,?_⟩
  · unfold choices
    split
    · rename_i hi
      obtain ⟨t,ht,ht'⟩ := hv i (mem_filter.mpr ⟨mem_univ _,hi⟩) x hx y hy hv'
      exact card_pos.mpr ⟨t,mem_filter.mpr ⟨ht,ht'⟩⟩
    · apply le_trans _ (common _ _ _)
      have hx' := (hm i).2.2 x hx
      have hy' := (hm i).2.2 y hy
      omega
  · intro t ht
    obtain ⟨htx,hty⟩ := mem_filter.mp ht
    obtain ⟨u,hu,hu'⟩ := mem_image.mp htx
    obtain ⟨z,hz,hz'⟩ := mem_image.mp hty
    obtain ⟨hu,hxu⟩ := mem_filter.mp hu
    obtain ⟨hz,hyz⟩ := mem_filter.mp hz
    have hh : cut (i.val+1) (u-z) = cut (i.val+1) v := by
      rw [cut_eq]
      intro j hj
      by_cases hi : j = i
      · subst j
        rw [Pi.sub_apply,hu',hz',sub_sub_cancel]
      · have hj' : j < i := by omega
        rw [Pi.sub_apply,← hxu j hj',← hyz j hj']
        exact (cut_eq _ _ _).mp hv' j hj'
    refine ⟨cut (i.val+1) u,mem_image.mpr ⟨(u,z),mem_filter.mpr
      ⟨mem_product.mpr ⟨hu,hz⟩,hh⟩,rfl⟩,?_,?_⟩
    · rw [cut_cut,cut_eq]
      exact fun j hj => (hxu j hj).symm
    · simpa [cut] using hu'

omit [Fact p.Prime] in
lemma width_ge (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ p) : m ≤ width p m := by
  unfold width
  omega

omit [Fact p.Prime] in
lemma choices_pos (m : ℕ) (_h : 1 ≤ m) : 0 < choices p m := by
  unfold choices
  split <;> omega

omit [Fact p.Prime] in
lemma thin_cost (hp : 5 ≤ p) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ p) :
    (if 4*m ≤ 3*p then Real.log p else 0) ≤
      Real.log p - Real.log m + 4*(Real.log (width p m) - Real.log m)*Real.log p := by
  have hm : (0:ℝ) < m := by exact_mod_cast h1
  have hp1 : (1:ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hw : (m:ℝ) ≤ width p m := by exact_mod_cast width_ge m h1 h2
  have hl := Real.log_nonneg hp1
  have hle := Real.log_le_log hm (show (m:ℝ) ≤ p by exact_mod_cast h2)
  have hge := Real.log_le_log hm hw
  split
  · rename_i h
    by_cases he : m = 1
    · subst m
      simp only [Nat.cast_one,Real.log_one] at *
      nlinarith
    · have hw' : (4:ℝ)/3 ≤ (width p m:ℝ)/m := by
        rw [div_le_div_iff₀ (by norm_num) hm]
        exact_mod_cast (show 4*m ≤ width p m * 3 by unfold width; omega)
      have hg := Real.log_le_log (by norm_num) hw'
      rw [Real.log_div (by linarith) hm.ne'] at hg
      have hc : (1:ℝ)/4 ≤ Real.log (4/3) := by
        have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4/3)
        norm_num at this
        linarith
      nlinarith only [hle,mul_le_mul_of_nonneg_right (hc.trans hg) hl]
  · nlinarith only [hle,mul_nonneg (sub_nonneg.mpr hge) hl]

omit [Fact p.Prime] in
lemma choice_cost (hp : 5 ≤ p) (m : ℕ) (h1 : 1 ≤ m) (h2 : m ≤ p) :
    Real.log p - Real.log (choices p m) ≤
      4*(Real.log p - Real.log m) + (if 4*m ≤ 3*p then Real.log p else 0) := by
  have hm : (0:ℝ) < m := by exact_mod_cast h1
  have hmp : (m:ℝ) ≤ p := by exact_mod_cast h2
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  unfold choices
  split
  · simp only [Nat.cast_one,Real.log_one]
    linarith [Real.log_le_log hm hmp]
  · rename_i h
    have h3 : 3*(p:ℝ) < 4*m := by exact_mod_cast (lt_of_not_ge h)
    let t := (m:ℝ)/p
    have ht : 3/4 ≤ t := (le_div_iff₀ hp0).mpr (by linarith)
    have ht1 : t ≤ 1 := (div_le_one hp0).mpr hmp
    have hg : 0 ≤ t^3 + t^2 + t - 1 := by
      nlinarith only [ht,pow_le_pow_left₀ (by norm_num) ht 2,pow_le_pow_left₀ (by norm_num) ht 3]
    have hc : t^4 ≤ (↑(2*m-p:ℕ):ℝ)/p := by
      rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
      have he : (2*(m:ℝ)-p)/p = 2*t-1 := by unfold t; field_simp
      rw [he]
      nlinarith only [mul_nonneg (sub_nonneg.mpr ht1) hg]
    have hc' := Real.log_le_log (by unfold t; positivity) hc
    have hz : (0:ℝ) < ↑(2*m-p:ℕ) := by exact_mod_cast (show 0 < 2*m-p by omega)
    unfold t at hc'
    rw [Real.log_pow,Real.log_div hz.ne' hp0.ne',
      Real.log_div hm.ne' hp0.ne'] at hc'
    norm_num at hc'
    linarith

omit [Fact p.Prime] in
lemma log_estimates (hp : 5 ≤ p) (m : Fin n → ℕ)
    (hm : ∀ i, 1 ≤ m i ∧ m i ≤ p) {d u : ℝ} (hu : 0 ≤ u)
    (hd : (p:ℝ)^n * (p:ℝ)^(-u) ≤ d)
    (hw : (∏ i, (width p (m i):ℝ)) ≤ Real.exp u * d)
    (hmul : d ≤ Real.exp u * ∏ i, (m i : ℝ)) :
    (thin p m).card ≤ 23*u ∧
    (p:ℝ)^n * (p:ℝ)^(-(23*u)) ≤ ∏ i, (choices p (m i):ℝ) := by
  have hm0 (i) : (0:ℝ) < m i := by exact_mod_cast (hm i).1
  have hw0 (i) : (0:ℝ) < width p (m i) :=
    (hm0 i).trans_le (Nat.cast_le.mpr (width_ge _ (hm i).1 (hm i).2))
  have hc0 (i) : (0:ℝ) < choices p (m i) := by exact_mod_cast choices_pos _ (hm i).1
  have hp0 : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hp1 : 1/2 ≤ Real.log p := by
    have he := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)
    have hl := Real.log_le_log (by norm_num : (0:ℝ) < 2)
      (show (2:ℝ) ≤ p by exact_mod_cast (show 2 ≤ p by omega))
    linarith
  have hl : 0 < Real.log p := by linarith
  have hd0 : 0 < d := lt_of_lt_of_le (by positivity) hd
  have hs := Real.log_le_log (by positivity) hd
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow hp0] at hs
  have ht := Real.log_le_log hd0 hmul
  rw [Real.log_mul (by positivity) (prod_pos (fun i _ => hm0 i)).ne',Real.log_exp,
    Real.log_prod (fun i _ => (hm0 i).ne')] at ht
  have hv := Real.log_le_log (prod_pos (fun i _ => hw0 i)) hw
  rw [Real.log_mul (by positivity) hd0.ne',Real.log_exp,
    Real.log_prod (fun i _ => (hw0 i).ne')] at hv
  have hden : (∑ i, (Real.log p - Real.log (m i))) ≤ 3*u*Real.log p := by
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    nlinarith only [hs,ht,mul_le_mul_of_nonneg_left hp1 hu]
  have hdif : (∑ i, (Real.log (width p (m i)) - Real.log (m i))) ≤ 2*u := by
    rw [sum_sub_distrib]
    linarith only [ht,hv]
  have hthin : ((thin p m).card:ℝ)*Real.log p ≤ 11*u*Real.log p := by
    have h := sum_le_sum (s:=univ) fun i _ => thin_cost hp (m i) (hm i).1 (hm i).2
    rw [← sum_filter,sum_const,nsmul_eq_mul,sum_add_distrib,← sum_mul,← mul_sum] at h
    change ((thin p m).card:ℝ)*Real.log p ≤ _ at h
    linarith only [h,hden,mul_le_mul_of_nonneg_right hdif hl.le]
  constructor
  · linarith only [le_of_mul_le_mul_right hthin hl,hu]
  · apply (Real.log_le_log_iff (by positivity) (prod_pos fun i _ => hc0 i)).mp
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_rpow hp0,
      Real.log_prod (fun i _ => (hc0 i).ne')]
    have h := sum_le_sum (s:=univ) fun i _ => choice_cost hp (m i) (hm i).1 (hm i).2
    rw [sum_add_distrib,← mul_sum,← sum_filter,sum_const,nsmul_eq_mul] at h
    have hk := h.trans (add_le_add (mul_le_mul_of_nonneg_left hden (by norm_num : (0:ℝ) ≤ 4)) hthin)
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hk
    linarith only [hk]

end
end BranchGrowth
open BranchGrowth

theorem Conjectures.BenGreen.U4Branch : (
by
  classical
  exact
    ∀ B : ℝ, 0 < B →
    ∃ K : ℝ, 0 < K ∧
    ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ n : ℕ,
    let V := Fin n → ZMod p
    let N := (p : ℝ)^n
    let dif := fun D : Finset V => (D ×ˢ D).image (fun z => z.1 - z.2)
    let pop := fun (D : Finset V) (v : V) => ((D.filter (fun x => x - v ∈ D)).card : ℝ)
    let pre := fun (i : Fin n) (x y : V) => ∀ j : Fin n, j < i → x j = y j
    let child := fun (E : Finset V) (i : Fin n) (x : V) => (E.filter (pre i x)).image (fun y => y i)
    ∀ (l : ℝ) (D : Finset V) (m : Fin n → ℕ), Real.log 2 ≤ l → D.Nonempty →
    N * (p : ℝ)^(-(B*l)) ≤ D.card → ((dif D).card : ℝ) ≤ Real.exp (B*l) * D.card →
    (D.card : ℝ) ≤ Real.exp (B*l) * ∏ i, (m i : ℝ) →
    (∀ i, 1 ≤ m i ∧ m i ≤ p ∧ ∀ x ∈ D, m i ≤ (child D i x).card) →
    (∀ i, 4*m i ≤ 3*p → ∃ (b : ZMod p) (a : V), ∀ x ∈ D,
     b + ∑ j ∈ Finset.univ.filter (fun j => j < i), a j * x j ∈ child D i x) →
    ∃ U : Submodule (ZMod p) V, ((n - Module.finrank (ZMod p) U : ℕ) : ℝ) ≤ K*l ∧
      ∀ v ∈ U, N * (p : ℝ)^(-(K*l)) ≤ pop D v) := by
  intro B hB
  refine ⟨23*B,by positivity,?_⟩
  intro p _ hp n V N dif pop pre child l D m hl hD hd hf hmul hm h
  have hl0 : 0 ≤ l := le_trans (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) hl
  have hw : (∏ i, (width p (m i):ℝ)) ≤ Real.exp (B*l)*D.card := by
    refine le_trans ?_ hf
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (diff_count D m hD hm)
  obtain ⟨h1,h2⟩ := log_estimates hp m (fun i => ⟨(hm i).1,(hm i).2.1⟩)
    (mul_nonneg hB.le hl0) hd hw hmul
  obtain ⟨U,hu,hv⟩ := subspace D m h
  refine ⟨U,?_,?_⟩
  · rw [mul_assoc]
    exact le_trans (Nat.cast_le.mpr hu) h1
  · intro v hmem
    rw [mul_assoc (23:ℝ) B l]
    refine h2.trans ?_
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (many D m hD hm v (hv v hmem))
