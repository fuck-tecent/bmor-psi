import Mathlib
import Conjectures.Goldbach.R20ZmodUnitPairCountGlobal
import Conjectures.Goldbach.CosetLograngeAp
open Finset Filter
open scoped Classical
noncomputable section
namespace Window
variable {m : ℕ} [NeZero m]

def U (m : ℕ) [NeZero m] (c : ZMod m) :=
  (univ : Finset (ZMod m × ZMod m)).filter fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1+x.2=c
lemma upos : 1 ≤ ((U m 0).card : ℝ) := by
  exact_mod_cast show 1 ≤ (U m 0).card from card_pos.mpr ⟨(1,-1),by simp [U]⟩

def w (p : ℕ) : ℝ := 1 / p
lemma large (K : ℝ) : ∃ m : ℕ, 0 < m ∧ K ≤ ∑ p ∈ m.primeFactors, w p := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  apply summable_of_sum_le (c := K) (fun p => by dsimp; positivity)
  intro s
  let t := s.image (fun p => p.val)
  let n := ∏ p ∈ t, p
  have hp : ∀ p ∈ t, Nat.Prime p := by
    intro p h
    obtain ⟨a,_,rfl⟩ := mem_image.mp h
    exact a.prop
  have hn : 0 < n := prod_pos fun p h => (hp p h).pos
  refine le_trans ?_ (h n hn).le
  change ∑ p ∈ s, w p.val ≤ _
  rw [← sum_image (f := w) (g := fun p : Nat.Primes => p.val) (by exact Subtype.val_injective.injOn)]
  exact sum_le_sum_of_subset_of_nonneg (fun p h => Nat.mem_primeFactors.mpr
    ⟨hp p h,dvd_prod_of_mem (fun x => x) h,hn.ne'⟩) (fun p _ _ => by unfold w; positivity)

lemma gain (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (f : ℕ → ℝ)
    (hf : ∀ p, 0 ≤ f p) (g : ℕ → ℝ) (hg : ∀ p ∈ s, f p * (1+g p) ≤
      ((p ^ (m.factorization p - 1) * (p-1) : ℕ) : ℝ)) (h0 : ∀ p, 0 ≤ g p) :
    (∏ p ∈ s, f p) * (1+∑ p ∈ s, g p) ≤
      ∏ p ∈ s, ((p ^ (m.factorization p - 1) * (p-1) : ℕ) : ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,prod_insert ha,sum_insert ha]
    have hh := ih (fun p h => hs p (mem_insert_of_mem h)) (fun p h => hg p (mem_insert_of_mem h))
    have hp := prod_nonneg (s := s) (fun p _ => hf p)
    have hq := sum_nonneg (s := s) (fun p _ => h0 p)
    have := mul_le_mul (hg a (mem_insert_self ..)) hh
      (mul_nonneg hp (by linarith)) (by positivity)
    nlinarith only [this,mul_nonneg (mul_nonneg (hf a) hp) (mul_nonneg (h0 a) hq)]

lemma ratio (K : ℝ) (hk : K ≤ ∑ p ∈ m.primeFactors, w p) (d : ℕ) (hd : 0 < d)
    (c : ZMod m) (hc : c = d ∨ c = -(d : ZMod m)) :
    (U m c).card * K ≤ ((U m 0).card : ℝ) * (1+d) := by
  let g := fun p => if p ∣ d then 0 else w p
  let f := fun p : ℕ => ((p ^ (m.factorization p - 1) *
    (if (p : ZMod m) ∣ c then p-1 else p-2) : ℕ) : ℝ)
  have h0 (p) : 0 ≤ g p := by unfold g w; split <;> positivity
  have h1 : ((U m c).card : ℝ) * (1+∑ p ∈ m.primeFactors, g p) ≤ (U m 0).card := by
    unfold U
    rw [Conjectures.Goldbach.R20ZmodUnitPairCountGlobal,Conjectures.Goldbach.R20ZmodUnitPairCountGlobal]
    simp only [dvd_zero, ite_true, Nat.cast_prod]
    apply gain (m := m) _ (fun p h => Nat.prime_of_mem_primeFactors h) f (fun _ => by unfold f; positivity) g _ h0
    intro p hp
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    have h3 : (2:ℝ) ≤ p := by exact_mod_cast h2
    unfold f g w
    rw [Nat.cast_mul,Nat.cast_mul,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : p ∣ d
    · rw [if_pos h,add_zero,mul_one]
      exact_mod_cast (show (if (p : ZMod m) ∣ c then p-1 else p-2) ≤ p-1 by split <;> omega)
    have hh : ¬ (p : ZMod m) ∣ c := by
      intro he
      have ht := map_dvd (ZMod.castHom (Nat.dvd_of_mem_primeFactors hp) (ZMod p)) he
      rcases hc with rfl|rfl <;> simp only [map_neg,map_natCast,ZMod.natCast_self,zero_dvd_iff,neg_eq_zero,ZMod.natCast_eq_zero_iff] at ht <;> exact h ht
    rw [if_neg hh,if_neg h,Nat.cast_sub h2,Nat.cast_sub (by omega : 1 ≤ p)]
    push_cast
    field_simp
    linarith
  have h2 : K ≤ (1+∑ p ∈ m.primeFactors, g p) * (1+d) := by
    have he : ∑ p ∈ m.primeFactors, w p ≤ ∑ p ∈ m.primeFactors, g p + (d:ℝ) + 1 := by
      rw [add_assoc]
      let s := m.primeFactors.filter (· ∣ d)
      have hsub : s ⊆ range (d+1) := fun p hp => mem_range.mpr
        (Nat.lt_succ_of_le (Nat.le_of_dvd hd (mem_filter.mp hp).2))
      have hb : (s.card : ℝ) ≤ (d:ℝ)+1 := by exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
      refine le_trans ?_ (add_le_add_right hb _)
      rw [← show ∑ _p ∈ s, (1:ℝ) = s.card by simp]
      unfold s
      rw [sum_filter,← sum_add_distrib]
      apply sum_le_sum
      intro p hp
      have ht : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      unfold g w
      split <;> simp_all only [add_zero,zero_add] 
      simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) ht
      exact le_rfl
    nlinarith [sum_nonneg (s := m.primeFactors) (fun p _ => h0 p)]
  exact (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h1 (by positivity))

def P (x : ℕ) := (range (x+1)).filter Nat.Prime
def R (x : ℕ) := (P (x^2)).filter (x < ·)
def A (S : Finset ℕ) (r : ZMod m) := S.filter fun p : ℕ => (p : ZMod m) = r
def W (n : ℕ) (r : ZMod m) := ∑ p ∈ A (P n) r, Real.log p
lemma ap : ∀ᶠ n : ℕ in atTop, ∀ r : ZMod m, IsUnit r →
    (n:ℝ) / (2*m.totient) ≤ W n r ∧ W n r ≤ 2*n/(m.totient:ℝ) := by
  obtain ⟨C,hC,X,h⟩ := Conjectures.Goldbach.CosetLograngeAp 1 1
  have hm := NeZero.pos m
  have ht : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop X,hl.eventually_ge_atTop (m:ℝ),
    hl.eventually_ge_atTop (2*C*m.totient)] with n hn hl1 hl2
  intro r hr
  change (m:ℝ) ≤ Real.log n at hl1
  change 2*C*m.totient ≤ Real.log n at hl2
  have hp : 0 < Real.log n := lt_of_lt_of_le (by positivity) hl2
  have hh := h n hn m hm (by simpa using hl1) r.val r.val_lt
    ((ZMod.isUnit_iff_coprime r.val m).mp (by simpa using hr))
  have he : W n r = ∑ k ∈ (range (n+1)).filter (fun k => k % m = r.val),
      if k.Prime then Real.log k else 0 := by
    unfold W A P
    rw [← sum_filter,filter_filter,filter_filter]
    congr 1
    ext k
    have hx : (k : ZMod m) = r ↔ k % m = r.val := by
      rw [← ZMod.val_natCast]; exact ZMod.val_injective _ |>.eq_iff.symm
    simp [hx,and_comm]
  rw [he]
  rw [pow_one,abs_le] at hh
  have hb : C*n/Real.log n ≤ (n:ℝ)/(2*m.totient) := by
    rw [div_le_div_iff₀ hp (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg n)]
  rw [show (n:ℝ)/(2*m.totient) = (n:ℝ)/m.totient/2 by ring] at hb ⊢
  rw [mul_div_assoc]
  constructor <;> linarith

lemma small (x : ℕ) (S : Finset ℕ) :
    ((S.filter (· ≤ x)).card : ℝ) ≤ (x:ℝ)+1 := by
  have hs : S.filter (· ≤ x) ⊆ range (x+1) := fun p hp =>
    mem_range.mpr (Nat.lt_succ_of_le (mem_filter.mp hp).2)
  exact_mod_cast (card_le_card hs).trans_eq (card_range _)

lemma boxes (D : ℝ) (hD : 1 ≤ D) : ∃ (x : ℕ) (B : ℝ), 65536 ≤ x ∧
    0 < B ∧ D*(x+1) ≤ B ∧
    (∀ r : ZMod m, IsUnit r → B ≤ (A (R x) r).card) ∧
    (∀ r : ZMod m, ((A (P (2*x^2)) r).card : ℝ) ≤ 64*B ∧
      (¬ IsUnit r → ((A (P (2*x^2)) r).card : ℝ) ≤ (x:ℝ)+1)) := by
  have hm := NeZero.pos m
  have ht : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  have hd : 0 < D := by linarith
  have hl := Real.isLittleO_log_id_atTop.bound (show 0 < 1/(16*D*m.totient) by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ap (m:=m))
  obtain ⟨x,hx,hxm,hxn,hlog⟩ := ((eventually_ge_atTop 65536).and
    ((eventually_ge_atTop m).and ((eventually_ge_atTop N).and
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually hl)))).exists
  have hx1 : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
  have hx0 : (0:ℝ) < x := by linarith
  have hp := Real.log_pos hx1
  simp only [id_eq,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hx0] at hlog
  let B := (x:ℝ)^2/(8*m.totient*Real.log x)
  have hb : 0 < B := by unfold B; positivity
  have hbig : D*((x:ℝ)+1) ≤ B := by
    unfold B
    rw [le_div_iff₀ (by positivity)]
    have ht' : 16*D*m.totient*Real.log x ≤ x := by
      field_simp at hlog
      linarith
    nlinarith only [mul_le_mul_of_nonneg_left ht' (show 0 ≤ (x:ℝ)+1 by positivity),sq_nonneg ((x:ℝ)-1),hx1]
  have hsmall : (x:ℝ)+1 ≤ B := by nlinarith
  have hB : B*Real.log x = (x:ℝ)^2/(8*m.totient) := by unfold B; field_simp
  have hxx : x ≤ x^2 := by nlinarith
  refine ⟨x,B,hx,hb,hbig,?_,?_⟩
  · intro r hr
    have hlow := (hN (x^2) (by omega) r hr).1
    push_cast at hlow
    have hu : W (x^2) r ≤ ((A (P (x^2)) r).card : ℝ) * (2*Real.log x) := by
      unfold W
      rw [← nsmul_eq_mul]
      apply sum_le_card_nsmul
      intro p h
      obtain ⟨hp1,hp2⟩ := mem_filter.mp (mem_filter.mp h).1
      have he : (p:ℝ) ≤ (x:ℝ)^2 := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hp1)
      simpa using (Real.log_le_log (by exact_mod_cast hp2.pos) he).trans_eq (Real.log_pow _ _)
    have hc : ((A (P (x^2)) r).card : ℝ) ≤ (x:ℝ)+1+(A (R x) r).card := by
      have hh := small x (A (P (x^2)) r)
      have he : A (R x) r = (A (P (x^2)) r).filter (fun p => ¬ p ≤ x) := by
        ext; simp [A,R,and_comm,and_left_comm,and_assoc]
      rw [he]
      have heq := congrArg (Nat.cast : ℕ → ℝ) (card_filter_add_card_filter_not (s:=A (P (x^2)) r) (fun p => p ≤ x))
      rw [Nat.cast_add] at heq
      linarith
    have hq : (x:ℝ)^2/(2*m.totient) = 4*(B*Real.log x) := by rw [hB]; ring
    apply le_of_mul_le_mul_right _ hp
    nlinarith only [hlow,hu,hq,mul_le_mul_of_nonneg_right hc hp.le,mul_le_mul_of_nonneg_right hsmall hp.le]
  · intro r
    let S := A (P (2*x^2)) r
    have hbad (hr : ¬ IsUnit r) : (S.card:ℝ) ≤ (x:ℝ)+1 := by
      have he : S.filter (· ≤ x) = S := by
        apply filter_true_of_mem
        intro p h
        obtain ⟨hp1,hp2⟩ := mem_filter.mp h
        by_contra! hh
        apply hr
        rw [← hp2,ZMod.isUnit_iff_coprime,(mem_filter.mp hp1).2.coprime_iff_not_dvd]
        exact fun h => by have := Nat.le_of_dvd hm h; omega
      simpa only [he] using small x S
    refine ⟨?_,hbad⟩
    by_cases hr : IsUnit r
    · have hu := (hN (2*x^2) (by omega) r hr).2
      push_cast at hu
      have he : 2*(2*(x:ℝ)^2)/m.totient = 32*(B*Real.log x) := by rw [hB]; ring
      have hw : ((S.filter (fun p => ¬ p ≤ x)).card:ℝ)*Real.log x ≤ W (2*x^2) r := by
        rw [← nsmul_eq_mul,← sum_const]
        refine le_trans (sum_le_sum (g:=fun p : ℕ => Real.log p) ?_)
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => Real.log_natCast_nonneg _))
        intro p h
        exact Real.log_le_log hx0 (by exact_mod_cast (not_le.mp (mem_filter.mp h).2).le)
      have hh := card_filter_add_card_filter_not (s:=S) (fun p => p ≤ x)
      have hh' := congrArg Nat.cast (α:=ℕ) (β:=ℝ) hh
      rw [Nat.cast_add] at hh'
      change (S.card:ℝ) ≤ _
      apply le_of_mul_le_mul_right _ hp
      nlinarith only [hu,he,hw,mul_le_mul_of_nonneg_right ((small x S).trans hsmall) hp.le,
        congrArg (· * Real.log x) hh',mul_pos hb hp]
    · change (S.card:ℝ) ≤ _
      linarith [hbad hr]

def M (S : Finset ℕ) (c : ZMod m) :=
  (S ×ˢ S).filter fun z : ℕ × ℕ => ((z.1+z.2:ℕ) : ZMod m) = c
lemma mass (S : Finset ℕ) (c : ZMod m) :
    ((M S c).card:ℝ) = ∑ z : ZMod m × ZMod m, if z.1+z.2=c then
    ((A S z.1).card:ℝ)*(A S z.2).card else 0 := by
  let f := fun z : ℕ × ℕ => ((z.1:ZMod m),(z.2:ZMod m))
  rw [← show ∑ _z ∈ M S c, (1:ℝ) = (M S c).card by simp,
    ← sum_fiberwise _ f]
  apply sum_congr rfl
  intro z _
  have he : (M S c).filter (fun t => f t = z) =
      if z.1+z.2=c then A S z.1 ×ˢ A S z.2 else ∅ := by
    ext t
    simp only [M,A,mem_filter,mem_product,f,Nat.cast_add]
    split <;> simp only [mem_product,mem_filter,notMem_empty] <;> grind
  rw [he]; split <;> simp

def base (m : ℕ) [NeZero m] (B : ℝ) := ((U m 0).card : ℝ)*B^2
lemma lower (S : Finset ℕ) (B : ℝ) (hb : 0 < B)
    (h : ∀ r : ZMod m, IsUnit r → B ≤ (A S r).card) :
    base m B ≤ (M S (0:ZMod m)).card := by
  rw [mass]
  unfold base
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) ?_)
  · intro z hz
    obtain ⟨ha,hb',hc⟩ := (mem_filter.mp hz).2
    rw [if_pos hc,sq]
    exact mul_le_mul (h _ ha) (h _ hb') hb.le (by positivity)
  · intro z _ _; split <;> positivity
lemma upper (S : Finset ℕ) (B K : ℝ) (hb : 0 < B) (hk : 0 < K)
    (hs : K ≤ ∑ p ∈ m.primeFactors, w p) (x : ℕ)
    (hx : (64*(m:ℝ)^2*K+1)*(x+1) ≤ B)
    (h : ∀ r : ZMod m, ((A S r).card : ℝ) ≤ 64*B ∧
      (¬ IsUnit r → ((A S r).card : ℝ) ≤ (x:ℝ)+1))
    (d : ℕ) (hd : 0 < d) (c : ZMod m) (hc : c = d ∨ c = -(d : ZMod m)) :
    (M S c).card*K ≤ 4097*base m B*(1+d) := by
  rw [mass]
  let E := ((x:ℝ)+1)*(64*B)
  have he : 0 ≤ E := by unfold E; positivity
  have hu : (∑ z : ZMod m × ZMod m, if z.1+z.2=c then
      ((A S z.1).card:ℝ)*(A S z.2).card else 0) ≤
      ((U m c).card:ℝ)*(64*B)^2+(m:ℝ)^2*E := by
    unfold U
    rw [← nsmul_eq_mul,← sum_const,sum_filter]
    rw [show (m:ℝ)^2*E = ∑ _z : ZMod m × ZMod m, E by simp [ZMod.card,sq],
      ← sum_add_distrib]
    apply sum_le_sum
    intro z _
    split
    next hsum =>
      split
      · rw [sq]
        exact le_add_of_le_of_nonneg (mul_le_mul (h _).1 (h _).1 (by positivity) (by positivity)) he
      next hno =>
        rw [zero_add]
        by_cases ha : IsUnit z.1
        · have hn : ¬ IsUnit z.2 := fun ht => hno ⟨ha,ht,hsum⟩
          rw [mul_comm]
          exact mul_le_mul ((h _).2 hn) (h _).1 (by positivity) (by positivity)
        · exact mul_le_mul ((h _).2 ha) (h _).1 (by positivity) (by positivity)
    · split <;> positivity
  have hE : (m:ℝ)^2*E*K ≤ base m B := by
    unfold base E
    calc
      _ ≤ B*B := by nlinarith only [mul_le_mul_of_nonneg_right hx hb.le, mul_nonneg (by positivity : 0 ≤ (x:ℝ)+1) hb.le]
      _ ≤ _ := by rw [← sq]; exact le_mul_of_one_le_left (by positivity) upos
  refine (mul_le_mul_of_nonneg_right hu hk.le).trans ?_
  have ht := mul_le_mul_of_nonneg_right (ratio K hs d hd c hc) (sq_nonneg (64*B))
  unfold base at *
  nlinarith only [ht,hE,show 0 ≤ ((U m 0).card:ℝ)*B^2*d by positivity]

def v (d : ℕ) : ℝ := ((d:ℝ)^2)*(9/10:ℝ)^((d/2)^2)
lemma vp (d : ℕ) : 0 ≤ v d := by unfold v; positivity
lemma vs : Summable (fun d : ℕ => v d * (1+d)) := by
  have h : ‖(9/10:ℝ)‖ < 1 := by norm_num
  apply Summable.of_norm_bounded_eventually
    ((summable_pow_mul_geometric_of_norm_lt_one 2 h).add
    (summable_pow_mul_geometric_of_norm_lt_one 3 h))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_ge_atTop 6] with d hd
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (vp _) (by positivity))]
  have he : d ≤ (d/2)^2 := by nlinarith [show 3 ≤ d/2 by omega,show d ≤ 2*(d/2)+1 by omega]
  unfold v
  calc
    _ ≤ (d:ℝ)^2 * (9/10:ℝ)^d * (1+d) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 9/10) (by norm_num) he) (by positivity)) (by positivity)
    _ = _ := by ring

def J (m x : ℕ) := (range (2*x^2+1)).filter fun n : ℕ =>
  65536 ≤ n ∧ Even n ∧ (n : ZMod m) = 0
def T (n : ℕ) := (Ico 3 n).filter Nat.Prime
def L (n : ℕ) (S : Finset ℕ) := (S ×ˢ S).filter (fun z => z.1+z.2=n)
def V (n : ℕ) (z : ℕ × ℕ) := v (Nat.dist (z.1+z.2) n)
lemma center (x : ℕ) (hx : 65536 ≤ x) :
    ((M (R x) (0:ZMod m)).card:ℝ) ≤ ∑ n ∈ J m x, ((L n (T n)).card:ℝ) := by
  let f := fun z : ℕ × ℕ => z.1+z.2
  have hr {p : ℕ} (h : p ∈ R x) : x < p ∧ p ≤ x^2 ∧ p.Prime ∧ Odd p := by
    obtain ⟨hp,hh⟩ := mem_filter.mp h
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact ⟨hh,Nat.le_of_lt_succ (mem_range.mp ha),hb,hb.odd_of_ne_two (by omega)⟩
  have hf : ∀ z ∈ M (R x) (0:ZMod m), f z ∈ J m x := by
    intro z h
    obtain ⟨hz,he⟩ := mem_filter.mp h
    obtain ⟨h1,h2,_,h3⟩ := hr (mem_product.mp hz).1
    obtain ⟨h4,h5,_,h6⟩ := hr (mem_product.mp hz).2
    exact mem_filter.mpr ⟨mem_range.mpr (by unfold f; omega),by unfold f; omega,h3.add_odd h6,he⟩
  rw [← show ∑ _z ∈ M (R x) (0:ZMod m), (1:ℝ) = (M (R x) (0:ZMod m)).card by simp,
    ← sum_fiberwise_of_maps_to hf]
  apply sum_le_sum
  intro n _
  simp only [sum_const,nsmul_eq_mul,mul_one]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z h
  obtain ⟨hz,he⟩ := mem_filter.mp h
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hz).1
  obtain ⟨h1,_,h2,_⟩ := hr ha
  obtain ⟨h3,_,h4,_⟩ := hr hb
  unfold f at he
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_filter.mpr ⟨mem_Ico.mpr (by omega),h2⟩,
    mem_filter.mpr ⟨mem_Ico.mpr (by omega),h4⟩⟩,he⟩

lemma shells (x s : ℕ) (hs : s ≤ 4*x^2) :
    ∑ n ∈ J m x, v (Nat.dist s n) ≤ ∑ d ∈ range (4*x^2+1),
      ((if (s:ZMod m) = d then v d else 0)+(if (s:ZMod m) = -(d:ZMod m) then v d else 0)) := by
  have hf : ∀ n ∈ J m x, Nat.dist s n ∈ range (4*x^2+1) := by
    intro n h
    have hh := mem_range.mp (mem_filter.mp h).1
    apply mem_range.mpr
    rcases le_total s n with ht|ht
    · rw [Nat.dist_eq_sub_of_le ht]; omega
    · rw [Nat.dist_eq_sub_of_le_right ht]; omega
  rw [← sum_fiberwise_of_maps_to hf]
  apply sum_le_sum
  intro d _
  let a := if (s:ZMod m) = d then ({s-d} : Finset ℕ) else ∅
  let b := if (s:ZMod m) = -(d:ZMod m) then ({s+d} : Finset ℕ) else ∅
  let I := (J m x).filter fun n => Nat.dist s n = d
  have hsub : I ⊆ a ∪ b := by
    intro n h
    obtain ⟨hn,hd⟩ := mem_filter.mp h
    have hn0 := (mem_filter.mp hn).2.2.2
    apply mem_union.mpr
    rcases le_total s n with ht|ht
    · rw [Nat.dist_eq_sub_of_le ht] at hd
      have he : (s:ZMod m) = -(d:ZMod m) := by
        rw [eq_neg_iff_add_eq_zero,← Nat.cast_add,show s+d=n by omega,hn0]
      right; simp [b,he,show n=s+d by omega]
    · rw [Nat.dist_eq_sub_of_le_right ht] at hd
      have he : (s:ZMod m) = d := by
        calc
          _ = ((n+d:ℕ) : ZMod m) := by rw [show n+d=s by omega]
          _ = _ := by rw [Nat.cast_add,hn0,zero_add]
      left; simp [a,he,show n=s-d by omega]
  calc
    _ = ∑ _n ∈ I, v d := sum_congr rfl (fun n h => congrArg v (mem_filter.mp h).2)
    _ ≤ ∑ _n ∈ a ∪ b, v d := sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => vp d)
    _ ≤ (∑ _n ∈ a, v d)+(∑ _n ∈ b, v d) := by
      rw [← sum_union_inter]
      exact le_add_of_nonneg_right (sum_nonneg fun _ _ => vp _)
    _ = _ := by unfold a b; split_ifs <;> simp

def total := ∑' d : ℕ, v d * (1+d)
lemma bound (x : ℕ) (B K : ℝ) (hb : 0 < B) (hk : 0 < K)
    (hs : K ≤ ∑ p ∈ m.primeFactors, w p)
    (hx : (64*(m:ℝ)^2*K+1)*(x+1) ≤ B)
    (h : ∀ r : ZMod m, ((A (P (2*x^2)) r).card : ℝ) ≤ 64*B ∧
      (¬ IsUnit r → ((A (P (2*x^2)) r).card : ℝ) ≤ (x:ℝ)+1)) :
    (∑ n ∈ J m x, ∑ z ∈ T n ×ˢ T n, V n z)*K ≤ 8194*base m B*total := by
  let S := P (2*x^2)
  let D := range (4*x^2+1)
  let F := fun (z : ℕ × ℕ) (d : ℕ) => (if ((z.1+z.2:ℕ):ZMod m) = d then v d else 0)+
    (if ((z.1+z.2:ℕ):ZMod m) = -(d:ZMod m) then v d else 0)
  have hsub (n) (hn : n ∈ J m x) : T n ⊆ S := by
    intro p hp
    have ha := mem_range.mp (mem_filter.mp hn).1
    obtain ⟨ha',hb⟩ := mem_filter.mp hp
    have := (mem_Ico.mp ha').2
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),hb⟩
  have hf (d : ℕ) : (∑ z ∈ S ×ˢ S, F z d)*K ≤ 8194*base m B*(v d*(1+d)) := by
    by_cases hd : d = 0
    · simp [hd,F,v]
    have hu := upper S B K hb hk hs x hx h d (Nat.pos_of_ne_zero hd)
    have he (c : ZMod m) : (∑ z ∈ S ×ˢ S, if ((z.1+z.2:ℕ):ZMod m) = c then v d else 0) =
        ((M S c).card:ℝ)*v d := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
    unfold F
    rw [sum_add_distrib,he,he]
    nlinarith only [mul_le_mul_of_nonneg_right (hu _ (Or.inl rfl)) (vp d),
      mul_le_mul_of_nonneg_right (hu _ (Or.inr rfl)) (vp d)]
  calc
    _ ≤ (∑ n ∈ J m x, ∑ z ∈ S ×ˢ S, V n z)*K := by
      apply mul_le_mul_of_nonneg_right _ hk.le
      apply sum_le_sum
      intro n hn
      exact sum_le_sum_of_subset_of_nonneg (product_subset_product (hsub n hn) (hsub n hn))
        (fun _ _ _ => vp _)
    _ = (∑ z ∈ S ×ˢ S, ∑ n ∈ J m x, V n z)*K := by rw [sum_comm]
    _ ≤ (∑ z ∈ S ×ˢ S, ∑ d ∈ D, F z d)*K := by
      apply mul_le_mul_of_nonneg_right _ hk.le
      apply sum_le_sum
      intro z hz
      have ha := mem_range.mp (mem_filter.mp (mem_product.mp hz).1).1
      have hb' := mem_range.mp (mem_filter.mp (mem_product.mp hz).2).1
      exact shells (m:=m) x (z.1+z.2) (by omega)
    _ ≤ 8194*base m B*(∑ d ∈ D, v d*(1+d)) := by
      rw [sum_comm,sum_mul,mul_sum]
      exact sum_le_sum fun d _ => hf d
    _ ≤ _ := mul_le_mul_of_nonneg_left (vs.sum_le_tsum D (fun d _ => mul_nonneg (vp d) (by positivity)))
      (by unfold base; positivity)

def term (d : ℕ) : ℚ :=
  let e : ℕ := (d/2)^2
  ((e:ℚ)-1)*(9/10:ℚ)^e
lemma sign (n : ℕ) (h : 0 < ∑ p ∈ T n, ∑ q ∈ T n, term (Nat.dist (p+q) n)) :
    ((L n (T n)).card:ℝ) ≤ ∑ z ∈ T n ×ˢ T n, V n z := by
  have hp : 0 < ∑ z ∈ T n ×ˢ T n, (term (Nat.dist (z.1+z.2) n):ℝ) := by
    rw [sum_product]
    exact_mod_cast h
  have hh : (∑ z ∈ T n ×ˢ T n, (term (Nat.dist (z.1+z.2) n):ℝ)) ≤
      (∑ z ∈ T n ×ˢ T n, V n z) - ((L n (T n)).card:ℝ) := by
    unfold L
    rw [← sum_boole,← sum_sub_distrib]
    apply sum_le_sum
    intro z _
    unfold V term v
    split
    next he => norm_num [Nat.dist_eq_zero he]
    next =>
      rw [sub_zero]
      push_cast
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (sub_le_self _ zero_le_one)
      gcongr
      exact Nat.div_le_self _ _
  linarith
end Window
open Window

theorem Conjectures.Cuts.Refute7ccd581db4346e73d53d1d87 : ¬ (by
  classical
  exact
    ∀ n : ℕ, 65536 ≤ n → Even n →
      let P := (Finset.Ico 3 n).filter Nat.Prime
      let k := Nat.log 2 n + 1
      let F := fun t : ℚ => ∑ p ∈ P, ∑ q ∈ P,
        let e : ℕ := (Nat.dist (p+q) n / 2)^2
        ((e:ℚ)-1)*t^e
      F (1/(k:ℚ)) < 0 ∧ 0 < F (9/10)) := by
  intro H
  let K := 8194*total+1
  have ht : 0 ≤ total := tsum_nonneg fun d => mul_nonneg (vp d) (by positivity)
  have hk : 0 < K := by unfold K; positivity
  obtain ⟨m,hm,hs⟩ := large K
  letI : NeZero m := ⟨hm.ne'⟩
  obtain ⟨x,B,hx,hb,hd,hl,hu⟩ := boxes (m:=m) (64*(m:ℝ)^2*K+1)
    (le_add_of_nonneg_left (by positivity))
  have hc := (lower (R x) B hb hl).trans (center x hx)
  have hq : base m B ≤ ∑ n ∈ J m x, ∑ z ∈ T n ×ˢ T n, V n z := by
    refine hc.trans (sum_le_sum ?_)
    intro n hn
    obtain ⟨hn1,hn2,_⟩ := (mem_filter.mp hn).2
    exact sign n (H n hn1 hn2).2
  have he := (mul_le_mul_of_nonneg_right hq hk.le).trans (bound x B K hb hk hs hd hu)
  have hp : 0 < base m B := mul_pos (lt_of_lt_of_le zero_lt_one upos) (by positivity)
  unfold K at he
  nlinarith only [hp,he]
