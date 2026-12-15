import Mathlib

/- Support restriction and the small rank case in Song and Zhang, Lemma 3.13. -/
namespace SZC
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

def Bit (M : Matrix I J ℝ) : Prop := ∀ i j, M i j = 0 ∨ M i j = 1

lemma bit_card {M : Matrix I J ℝ} (h : Bit M) (hd : Function.Injective M.row) :
    Fintype.card I ≤ 2 ^ M.rank := by
  rw [M.rank_eq_finrank_span_cols]
  let c := Set.range M.col
  let d := Module.finrank ℝ (Submodule.span ℝ c)
  obtain ⟨f,hf,hs,-⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ c
  let code (i : I) := fun k : Fin d => decide (f k i = 1)
  have hc : Function.Injective code := by
    intro i u he
    have eq (a : I → ℝ) (ha : a ∈ Submodule.span ℝ c) : a i = a u := by
      rw [← hs] at ha
      induction ha using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨k,rfl⟩ := hw
        have h₁ : f k i = 1 ↔ f k u = 1 := by
          simpa only [code,decide_eq_decide] using congrFun he k
        obtain ⟨j,hj⟩ := hf k
        rw [← hj] at h₁ ⊢
        change M i j = 1 ↔ M u j = 1 at h₁
        change M i j = M u j
        rcases h i j with hz|ho
        · exact hz.trans ((h u j).resolve_right fun ho => zero_ne_one (hz.symm.trans (h₁.mpr ho))).symm
        · exact ho.trans (h₁.mp ho).symm
      | zero => rfl
      | add x y _ _ hx hy => simp only [Pi.add_apply,hx,hy]
      | smul a x _ hx => simp only [Pi.smul_apply,hx]
    exact hd (funext fun j => eq (M.col j) (Submodule.subset_span ⟨j,rfl⟩))
  simpa only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using
    Fintype.card_le_of_injective code hc

def Law (p : I → ℝ) : Prop := (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1

def Full (p : I → ℝ) : Prop := (∀ i, 0 < p i) ∧ ∑ i, p i = 1

lemma Full.law {p : I → ℝ} (hp : Full p) : Law p :=
  ⟨fun i => (hp.1 i).le,hp.2⟩

lemma Law.support {p : I → ℝ} (hp : Law p) : ∃ i, 0 < p i := by
  by_contra! hn
  have h : ∑ i, p i = 0 := sum_eq_zero fun i _ => (hp.1 i).antisymm (hn i) |>.symm
  exact zero_ne_one (h.symm.trans hp.2)

lemma Full.dim {n : ℕ} {p : Fin n → ℝ} (hp : Full p) : 0 < n := by
  obtain ⟨i,-⟩ := hp.law.support
  exact i.pos

end
end SZC

namespace SZC
open Finset
open scoped Classical
noncomputable section

variable {I J : Type} [Fintype I]

structure Classes (p : I → ℝ) (f : I → J) (d : ℕ) where
  rep : Fin d → I
  w : Fin d → ℝ
  pull : Finset (Fin d) → Finset I
  pos : ∀ j, 0 < p (rep j)
  uniq : Function.Injective (fun j => f (rep j))
  full : Full w
  mass : ∀ s, ∑ i ∈ pull s, p i = ∑ j ∈ s, w j
  access : ∀ s, ∀ i ∈ pull s, 0 < p i ∧ ∃ j ∈ s, f i = f (rep j)

theorem classes {K : Type} (p : I → ℝ) (hp : Law p) (f : I → K) :
    ∃ d, Nonempty (Classes p f d) := by
  let T := univ.filter fun i => 0 < p i
  let S := T.image f
  let e := S.equivFin.symm
  have hrep (j : Fin S.card) : ∃ i, 0 < p i ∧ f i = (e j).val := by
    obtain ⟨i,hi,he⟩ := mem_image.mp (e j).property
    exact ⟨i,(mem_filter.mp hi).2,he⟩
  choose r hr he using hrep
  let tag : I → Fin S.card := fun i => if ht : i ∈ T then
    S.equivFin ⟨f i,mem_image_of_mem f ht⟩ else S.equivFin ⟨f (Classical.choose hp.support),
      mem_image_of_mem f (mem_filter.mpr ⟨mem_univ _,Classical.choose_spec hp.support⟩)⟩
  have ht {i : I} (hi : i ∈ T) : (e (tag i)).val = f i := by
    simp only [tag,dite_eq_left hi,e,Equiv.symm_apply_apply]
  have htag (j : Fin S.card) : tag (r j) = j := by
    apply e.injective
    exact Subtype.ext ((ht (mem_filter.mpr ⟨mem_univ _,hr j⟩)).trans (he j))
  let w (j : Fin S.card) := ∑ i ∈ T with tag i = j, p i
  let pull (s : Finset (Fin S.card)) := T.filter fun i => tag i ∈ s
  have hm (s : Finset (Fin S.card)) : ∑ i ∈ pull s, p i = ∑ j ∈ s, w j := by
    rw [← sum_fiberwise_of_maps_to (s := pull s) (t := s) (g := tag)
      (fun _ hi => (mem_filter.mp hi).2)]
    refine sum_congr rfl fun j hj => ?_
    have ee : (pull s).filter (fun i => tag i = j) = T.filter (fun i => tag i = j) := by
      ext i
      simp only [pull,mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun ⟨h,g⟩ => ⟨⟨h,g.symm ▸ hj⟩,g⟩⟩
    rw [ee]
  refine ⟨S.card,⟨⟨r,w,pull,hr,?_,⟨?_,?_⟩,hm,?_⟩⟩⟩
  · intro i j hij
    exact e.injective (Subtype.ext ((he i).symm.trans (hij.trans (he j))))
  · intro j
    exact sum_pos' (fun _ _ => hp.1 _) ⟨r j,mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,hr j⟩,htag j⟩,hr j⟩
  · rw [← hm, ← hp.2]
    refine sum_subset (subset_univ _) fun i _ hi => ?_
    exact (hp.1 i).antisymm' (le_of_not_gt fun h =>
      hi (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,mem_univ _⟩))
  · intro s i hi
    obtain ⟨hi,hj⟩ := mem_filter.mp hi
    exact ⟨(mem_filter.mp hi).2,tag i,hj,(ht hi).symm.trans (he _).symm⟩

end
end SZC

namespace SZC
open Finset
open scoped Classical
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] {m n : ℕ}

lemma Classes.cover {p : I → ℝ} {f : I → K} (c : Classes p f m)
    (hp : Law p) {i : I} (hi : 0 < p i) : ∃ j, f i = f (c.rep j) := by
  have h : i ∈ c.pull univ := by
    by_contra h
    have he := sum_le_sum_of_subset_of_nonneg
      (subset_univ (insert i (c.pull univ))) (f := p) (fun j _ _ => hp.1 j)
    rw [sum_insert h,c.mass,c.full.2,hp.2] at he
    linarith
  obtain ⟨j,_,hj⟩ := (c.access _ _ h).2
  exact ⟨j,hj⟩

def mask (M : Matrix I J ℝ) (q : J → ℝ) (i : I) (j : J) :=
  if 0 < q j then M i j else 0

omit [Fintype I] [Fintype J] in
lemma mask_eq {M : Matrix I J ℝ} {q : J → ℝ} {i u : I}
    (he : mask M q i = mask M q u) {j : J} (hj : 0 < q j) : M i j = M u j := by
  simpa only [mask,ite_eq_left hj] using congrFun he j

lemma distinct {M : Matrix I J ℝ} {p : I → ℝ} {q : J → ℝ}
    (hq : Law q) (r : Classes p (mask M q) m) (c : Classes q (mask M.transpose p) n) :
    Function.Injective (M.submatrix r.rep c.rep).row := by
  intro i u he
  apply r.uniq
  ext j
  by_cases hj : 0 < q j
  · obtain ⟨v,hv⟩ := c.cover hq hj
    have hi : M (r.rep i) j = M (r.rep i) (c.rep v) := mask_eq hv (r.pos i)
    have hu : M (r.rep u) j = M (r.rep u) (c.rep v) := mask_eq hv (r.pos u)
    simp only [mask,ite_eq_left hj]
    exact hi.trans ((congrFun he v).trans hu.symm)
  · simp only [mask,ite_eq_right hj]

def HasRect (M : Matrix I J ℝ) (p : I → ℝ) (q : J → ℝ) (x : ℝ) :=
  ∃ (A : Finset I) (B : Finset J),
    x ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) ∧ ∃ a : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = a

omit [Fintype I] [Fintype J] in
lemma HasRect.mono {M : Matrix I J ℝ} {p : I → ℝ} {q : J → ℝ} {x y : ℝ}
    (h : HasRect M p q x) (he : y ≤ x) : HasRect M p q y := by
  obtain ⟨A,B,hm,ha⟩ := h
  exact ⟨A,B,he.trans hm,ha⟩

lemma lift {M : Matrix I J ℝ} {p : I → ℝ} {q : J → ℝ}
    (r : Classes p (mask M q) m) (c : Classes q (mask M.transpose p) n) {x : ℝ}
    (hr : HasRect (M.submatrix r.rep c.rep) r.w c.w x) : HasRect M p q x := by
  obtain ⟨A,B,hm,a,ha⟩ := hr
  refine ⟨r.pull A,c.pull B,by rw [r.mass,c.mass]; exact hm,a,?_⟩
  intro i hi j hj
  obtain ⟨_,u,hu,he⟩ := r.access _ i hi
  obtain ⟨hj,v,hv,hf⟩ := c.access _ j hj
  have ht : M (r.rep u) j = M (r.rep u) (c.rep v) := mask_eq hf (r.pos u)
  exact (mask_eq he hj).trans (ht.trans (ha u hu v hv))

theorem compress {M : Matrix I J ℝ} {p : I → ℝ} {q : J → ℝ}
    (hb : Bit M) (hp : Law p) (hq : Law q) :
    ∃ (s t : ℕ) (N : Matrix (Fin s) (Fin t) ℝ) (w : Fin s → ℝ) (v : Fin t → ℝ),
      Bit N ∧ Full w ∧ Full v ∧ Function.Injective N.row ∧ Function.Injective N.col ∧
      s ≤ 2^N.rank ∧ t ≤ 2^N.rank ∧ N.rank ≤ M.rank ∧
      ∀ x, HasRect N w v x → HasRect M p q x := by
  obtain ⟨s,⟨r⟩⟩ := classes p hp (mask M q)
  obtain ⟨t,⟨c⟩⟩ := classes q hq (mask M.transpose p)
  let N := M.submatrix r.rep c.rep
  have hn : Bit N := fun _ _ => hb _ _
  have hr : Function.Injective N.row := distinct hq r c
  have hc : Function.Injective N.transpose.row := distinct (M := M.transpose) hp c r
  have ht : Bit N.transpose := fun _ _ => hb _ _
  refine ⟨s,t,N,r.w,c.w,hn,r.full,c.full,hr,hc,?_,?_,M.rank_submatrix_le _ _,fun _ => lift r c⟩
  · simpa only [Fintype.card_fin] using bit_card hn hr
  · simpa only [Fintype.card_fin, Matrix.rank_transpose] using bit_card ht hc

end
end SZC

namespace SZC
open Finset
open scoped Classical
noncomputable section

variable {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ} {p : Fin m → ℝ} {q : Fin n → ℝ}

lemma half_row (hb : Bit M) (hq : Law q) (i : Fin m) :
    ∃ B : Finset (Fin n), 1/2 ≤ ∑ j ∈ B, q j ∧ ∃ a, ∀ j ∈ B, M i j = a := by
  have hh := sum_filter_add_sum_filter_not univ (fun j => M i j = 0) q
  rw [hq.2] at hh
  by_cases h : 1/2 ≤ ∑ j ∈ univ.filter (fun j => M i j = 0), q j
  · exact ⟨_,h,0,fun _ hj => (mem_filter.mp hj).2⟩
  · exact ⟨univ.filter (fun j => ¬ M i j = 0),by linarith only [hh,h],1,
      fun j hj => (hb i j).resolve_left (mem_filter.mp hj).2⟩

lemma elementary (hb : Bit M) (hp : Law p) (hq : Law q) {d : ℕ} (hm : m ≤ 2^d) :
    HasRect M p q ((2:ℝ)^(d+1))⁻¹ := by
  obtain ⟨i₀,-⟩ := hp.support
  obtain ⟨i,_,hi⟩ := exists_max_image univ p ⟨i₀,mem_univ _⟩
  obtain ⟨B,hB,a,ha⟩ := half_row hb hq i
  refine ⟨{i},B,?_,a,?_⟩
  · have hmax : 1 ≤ (2:ℝ)^d * p i := by
      calc
        1 = ∑ x, p x := hp.2.symm
        _ ≤ ∑ _ : Fin m, p i := sum_le_sum hi
        _ = (m : ℝ) * p i := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (hp.1 _)
    rw [sum_singleton,inv_le_iff_one_le_mul₀ (by positivity),pow_succ]
    calc
      _ ≤ (2:ℝ)^d * p i * (2 * ∑ j ∈ B, q j) :=
        one_le_mul_of_one_le_of_one_le hmax (by linarith only [hB])
      _ = _ := by ring
  · intro u hu j hj
    rw [mem_singleton.mp hu]
    exact ha j hj

theorem linear_bound (hb : Bit M) (hp : Law p) (hq : Law q) :
    HasRect M p q ((2:ℝ)^(M.rank+1))⁻¹ := by
  obtain ⟨_,_,_,_,_,hb',hp',hq',_,_,hs,_,hr,hl⟩ := compress hb hp hq
  exact hl _ (elementary hb' hp'.law hq'.law (hs.trans (Nat.pow_le_pow_right (by decide) hr)))

def bound (C : ℝ) (r : ℕ) := C * (r:ℝ) ^ (1/3 : ℝ) * (Real.log (2*(r:ℝ)))^7

theorem bound_le {C D : ℝ} {r s : ℕ} (hc : 0 ≤ C) (h : C ≤ D)
    (hr : 1 ≤ r) (hs : r ≤ s) : bound C r ≤ bound D s := by
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hs' : (r:ℝ) ≤ s := by exact_mod_cast hs
  have hh : 1 ≤ 2*(r:ℝ) := by linarith
  have hl := Real.log_nonneg hh
  have hd := hc.trans h
  exact mul_le_mul (mul_le_mul h (Real.rpow_le_rpow (by positivity) hs' (by norm_num))
    (by positivity) hd) (pow_le_pow_left₀ hl (Real.log_le_log (by linarith)
    (by linarith only [hs'])) 7) (by positivity) (by positivity)

def startup (N : ℕ) := ((N:ℝ)+1) / (Real.log 2)^7

lemma startup_pos (N : ℕ) : 0 < startup N :=
  div_pos (by positivity) (pow_pos (Real.log_pos (by norm_num)) _)

lemma startup_bound (N : ℕ) {C : ℝ} (hc : startup N ≤ C) {r : ℕ} (hr : 1 ≤ r) :
    Real.exp (-bound C r) ≤ ((2:ℝ)^(N+1))⁻¹ := by
  have hl : ((N+1:ℕ) : ℝ) ≤ bound C r := by
    refine le_trans ?_ (bound_le (startup_pos N).le hc le_rfl hr)
    unfold bound startup
    rw [Nat.cast_one,mul_one, Real.one_rpow,mul_one,Nat.cast_succ,
      div_mul_cancel₀ _ (pow_ne_zero _ (Real.log_pos (by norm_num : (1:ℝ)<2)).ne')]
  rw [Real.exp_neg]
  apply inv_anti₀ (by positivity)
  have he : 2 ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  refine (pow_le_pow_left₀ (by norm_num) he (N+1)).trans ?_
  rw [← Real.exp_nat_mul,mul_one]
  exact Real.exp_le_exp.mpr hl

end
end SZC

namespace SZC
open Finset
open scoped Classical
noncomputable section

def Reduced : Prop :=
  ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 1 ≤ N ∧
    ∀ {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ),
      Bit M → N ≤ M.rank →
      m ≤ 2^M.rank → n ≤ 2^M.rank →
      Function.Injective M.row → Function.Injective M.col →
      ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), Full p → Full q →
      HasRect M p q (Real.exp (-bound C M.rank))

def Product : Prop := (by
  classical
  exact
    ∃ C : ℝ, 0 < C ∧ ∀ (m n : ℕ) (M : Matrix (Fin m) (Fin n) ℝ), 0 < m → 0 < n → (∀ i j, M i j = 0 ∨ M i j = 1) →
    1 ≤ M.rank →
    ∀ (p : Fin m → ℝ) (q : Fin n → ℝ), (∀ i, 0 ≤ p i) → (∀ j, 0 ≤ q j) →
    (∑ i, p i) = 1 → (∑ j, q j) = 1 →
    ∃ (A : Finset (Fin m)) (B : Finset (Fin n)), Real.exp (-(C * Real.rpow (M.rank : ℝ) (1/3 : ℝ) * (Real.log (2*(M.rank : ℝ)))^7)) ≤ (∑ i ∈ A, p i) * (∑ j ∈ B, q j) ∧ ∃ a : ℝ, ∀ i ∈ A, ∀ j ∈ B, M i j = a)

theorem reduce (core : Reduced) : Product := by
  obtain ⟨C,N,hc,hn,h⟩ := core
  let D := max C (startup N)
  have hd : 0 < D := hc.trans_le (le_max_left _ _)
  refine ⟨D,hd,?_⟩
  intro m n M _ _ hb hr p q hp hq hp1 hq1
  obtain ⟨s,t,A,w,v,ha,hw,hv,hrow,hcol,hs,ht,hr',hl⟩ :=
    compress (M := M) hb (p := p) (q := q) ⟨hp,hp1⟩ ⟨hq,hq1⟩
  change HasRect M p q (Real.exp (-bound D M.rank))
  apply hl
  by_cases hn' : N ≤ A.rank
  · exact (h A ha hn' hs ht hrow hcol w v hw hv).mono (Real.exp_le_exp.mpr
      (neg_le_neg (bound_le hc.le (le_max_left _ _) (hn.trans hn') hr')))
  · have he := elementary ha hw.law hv.law
      (hs.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_ge hn')))
    exact he.mono (startup_bound N (le_max_right _ _) hr)

theorem equivalence : Product ↔ Reduced := by
  refine ⟨?_,reduce⟩
  rintro ⟨C,hc,h⟩
  refine ⟨C,1,hc,le_rfl,?_⟩
  intro m n M hb hr _ _ _ _ p q hp hq
  exact h m n M hp.dim hq.dim hb hr p q hp.law.1 hq.law.1 hp.2 hq.2

end
end SZC
