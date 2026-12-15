import Conjectures.Goldbach.Anon16Fermat7p11.Part14Geometry

noncomputable section
namespace F711.HeightData.Geo
open Valuative Polynomial Filter
open scoped Classical

def specialize : (ℕ → K) →+* L :=
  liftF.comp (Germ.coeRingHom (hyperfilter ℕ : Filter ℕ))

def Tracks (u : ℕ → K[X]) (f : L[X]) :=
  ∀ i : ℕ, f.coeff i = specialize (fun n => (u n).coeff i)

def collect (d : ℕ) (u : ℕ → K[X]) : L[X] :=
  ofFn (d+1) (points (fun n (i : Fin (d+1)) => (u n).coeff i))

theorem tracks_collect {d : ℕ} {u : ℕ → K[X]} (h : ∀ n, (u n).natDegree ≤ d) :
    Tracks u (collect d u) := by
  intro i
  by_cases hi : i < d+1
  · exact ofFn_coeff_eq_val_of_lt _ hi
  rw [collect,ofFn_coeff_eq_zero_of_ge _ (le_of_not_gt hi),
    show (fun n => (u n).coeff i) = 0 by
      funext n
      exact coeff_eq_zero_of_natDegree_lt ((h n).trans_lt (by omega)),map_zero]

theorem tracks_curve (p : K[X]) : Tracks (fun _ => p) (curve p) := by
  intro i
  rw [curve,coeff_map]
  rfl

namespace Tracks
variable {u v : ℕ → K[X]} {f g : L[X]}

theorem unique (h : Tracks u f) (h' : Tracks u g) : f = g :=
  by ext i; exact (h i).trans (h' i).symm

theorem mul (h : Tracks u f) (k : Tracks v g) :
    Tracks (fun n => u n * v n) (f*g) := by
  intro i
  rw [coeff_mul]
  simp only [h _,k _,← map_mul,← map_sum]
  apply congrArg specialize
  funext n
  simp only [Finset.sum_apply,Pi.mul_apply,coeff_mul]

theorem sub (h : Tracks u f) (k : Tracks v g) :
    Tracks (fun n => u n - v n) (f-g) := by
  intro i
  rw [coeff_sub,h,k,← map_sub]
  simp only [coeff_sub]
  rfl

theorem sq (h : Tracks u f) : Tracks (fun n => u n ^ 2) (f^2) := by
  simp only [pow_two]
  exact h.mul h

theorem dvd (h : Tracks u f) (k : Tracks v g) {d : ℕ} (hb : ∀ n, (v n).natDegree ≤ d)
    (hd : ∀ n, u n ∣ v n) : f ∣ g := by
  have H (n : ℕ) : ∃ q : K[X], q.natDegree ≤ d ∧ v n = u n * q := by
    by_cases hn : v n = 0
    · exact ⟨0,by simp,by simp [hn]⟩
    obtain ⟨q,hq⟩ := hd n
    exact ⟨q,(natDegree_le_of_dvd ⟨u n,hq.trans (mul_comm _ _)⟩ hn).trans (hb n),hq⟩
  choose q hq he using H
  refine ⟨collect d q,k.unique ?_⟩
  have m := h.mul (tracks_collect hq)
  rwa [show (fun n => u n * q n) = v by funext n; exact (he n).symm] at m

theorem inv (h : Tracks u f) : invariant f := by
  intro σ
  ext i
  rw [coeff_map,h]
  exact σ.commutes _

end Tracks

variable {p : K[X]}

theorem tracks_first (a : ℕ → Pair p) : Tracks (fun n => (a n).u) (first a) :=
  tracks_collect (d := 5) fun n => (a n).small

theorem tracks_second (a : ℕ → Pair p) : Tracks (fun n => (a n).v) (second a) :=
  tracks_collect (d := 5) fun n => (natDegree_le_natDegree (a n).rem.le).trans (a n).small

theorem first_div (a : ℕ → Pair p) : first a ∣ curve p - second a ^ 2 := by
  apply (tracks_first a).dvd ((tracks_curve p).sub (tracks_second a).sq)
    (d := max p.natDegree 10) _ (fun n => (a n).div)
  intro n
  apply (natDegree_sub_le _ _).trans
  rw [natDegree_pow]
  exact max_le_max le_rfl (by
    have := (natDegree_le_natDegree (a n).rem.le).trans (a n).small
    omega)

theorem first_cop (a : ℕ → Pair p) : IsCoprime (curve p) (first a) := by
  have H (n : ℕ) : ∃ q : K[X], q.natDegree ≤ 5 ∧ (a n).u ∣ 1 - q*p := by
    obtain ⟨r,s,he⟩ := (a n).cop
    refine ⟨r %ₘ (a n).u,(natDegree_modByMonic_le _ (a n).monic).trans (a n).small,
      s + r /ₘ (a n).u * p,?_⟩
    rw [modByMonic_eq_sub_mul_div,← he]
    ring
  choose q hq he using H
  have ho : Tracks (fun _ => (1:K[X])) 1 := by
    simpa [curve] using tracks_curve 1
  obtain ⟨w,hw⟩ := (tracks_first a).dvd (ho.sub ((tracks_collect hq).mul (tracks_curve p)))
    (d := 5 + p.natDegree) (fun n => (natDegree_sub_le _ _).trans (max_le
      (by simp) (natDegree_mul_le.trans (Nat.add_le_add (hq n) le_rfl)))) he
  refine ⟨collect 5 q,w,?_⟩
  linear_combination -hw

theorem valid (a : ℕ → Pair p) (P : Pt) (h : P ∈ divisor a) : onCurve p P := by
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp h
  have he := (mem_roots (first_spec a).1.ne_zero).mp hx
  have ht := he.dvd (first_div a)
  rw [IsRoot,eval_sub,eval_pow,sub_eq_zero] at ht
  refine ⟨?_,ht.symm⟩
  intro h0
  obtain ⟨r,s,eq⟩ := first_cop a
  have bad := congrArg (Polynomial.eval x) eq
  change (second a).eval x = 0 at h0
  simp [eval_add,eval_mul,he.eq_zero,ht,h0] at bad

def sectionPair (s : ℕ → Coord p) : L[X] × L[X] :=
  (collect 7 (fun n => (s n).re),collect 2 (fun n => (s n).im))

def normPoly (p : K[X]) (u : L[X] × L[X]) := u.1^2 - curve p * u.2^2

variable {a b c : ℕ → Pair p} {s : ℕ → Coord p}

theorem tracks_norm (hs : ∀ n, (a n).Section (b n) (c n) (s n)) :
    Tracks (fun n => (s n).norm) (normPoly p (sectionPair s)) := by
  simp_rw [Descent.norm_formula]
  exact (tracks_collect (fun n => (hs n).2.1)).sq.sub
    ((tracks_curve p).mul (tracks_collect (fun n => (hs n).2.2.1)).sq)

theorem norm_transfer (hs : ∀ n, (a n).Section (b n) (c n) (s n)) :
    Associated (normPoly p (sectionPair s)) (first a * first b * first c) := by
  have hm := ((tracks_first a).mul (tracks_first b)).mul (tracks_first c)
  have hb (n : ℕ) : ((a n).u * (b n).u * (c n).u).natDegree ≤ 15 :=
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_mul_le.trans
      (Nat.add_le_add (a n).small (b n).small)) (c n).small)
  apply dvd_dvd_iff_associated.mp
  refine ⟨(tracks_norm hs).dvd hm hb (fun n => (hs n).1.dvd),
    hm.dvd (tracks_norm hs) (d := 15) (fun n => ?_) (fun n => (hs n).1.symm.dvd)⟩
  rw [natDegree_eq_of_degree_eq (degree_eq_degree_of_associated (hs n).1)]
  exact hb n

theorem divisor_degree (a : ℕ → Pair p) : (divisor a).card = (first a).natDegree := by
  rw [divisor,Multiset.card_map,← (IsAlgClosed.splits _).natDegree_eq_card_roots]

theorem divisor_prod (a : ℕ → Pair p) :
    ((divisor a).map fun P => X - C P.1).prod = first a := by
  rw [divisor,Multiset.map_map]
  exact ((IsAlgClosed.splits (first a)).eq_prod_roots_of_monic (first_spec a).1).symm

theorem norm_degree (hd : p.natDegree = 11) (u : L[X] × L[X]) :
    (normPoly p u).natDegree =
    max (2 * u.1.natDegree) (if u.2 = 0 then 0 else 11 + 2 * u.2.natDegree) := by
  unfold normPoly
  by_cases hu : u.2 = 0
  · simp [hu,natDegree_pow]
  have hf : (curve p).natDegree = 11 := by rw [curve,natDegree_map,hd]
  have hn : curve p ≠ 0 := fun h => by simp [h] at hf
  have hr : (curve p * u.2^2).natDegree = 11 + 2*u.2.natDegree := by
    rw [natDegree_mul hn (pow_ne_zero _ hu),hf,natDegree_pow]
  have hl := natDegree_pow u.1 2
  rw [ite_eq_right hu]
  rcases lt_or_gt_of_ne (show (u.1^2).natDegree ≠ (curve p * u.2^2).natDegree by omega) with h|h
  · rw [natDegree_sub_eq_right_of_natDegree_lt h]; omega
  rw [natDegree_sub_eq_left_of_natDegree_lt h]; omega

def Orders (p : K[X]) : Prop :=
  ∀ (a b c : ℕ → Pair p) (s : ℕ → Coord p),
    (∀ n, (a n).Section (b n) (c n) (s n)) →
    ∀ P, onCurve p P →
      orderAt (curve p) (sectionPair s) P ((divisor a + divisor b + divisor c).count P)

theorem cut_of_orders (hd : p.natDegree = 11) (ho : Orders p) : CutLaw p := by
  intro a b c s hs
  have he := norm_transfer hs
  refine ⟨sectionPair s,(tracks_collect fun n => (hs n).2.1).inv,
    (tracks_collect fun n => (hs n).2.2.1).inv,?_,?_,?_,ho a b c s hs⟩
  · rw [← norm_degree hd,natDegree_eq_of_degree_eq (degree_eq_degree_of_associated he),
      Multiset.card_add,Multiset.card_add,divisor_degree,divisor_degree,divisor_degree]
    have ha := (first_spec a).1.ne_zero
    have hb := (first_spec b).1.ne_zero
    rw [natDegree_mul (mul_ne_zero ha hb) (first_spec c).1.ne_zero,natDegree_mul ha hb]
  · rw [Multiset.map_add,Multiset.map_add,Multiset.prod_add,Multiset.prod_add,
      divisor_prod,divisor_prod,divisor_prod]
    exact he
  intro P hP
  rw [Multiset.mem_add,Multiset.mem_add] at hP
  rcases hP with (h|h)|h
  · exact valid a P h
  · exact valid b P h
  exact valid c P h

end F711.HeightData.Geo
end

noncomputable section
namespace F711.HeightData.Geo
open Polynomial

structure Bounded (u : ℕ → K[X]) (f : L[X]) : Prop where
  tracks : Tracks u f
  bd : ∃ d, ∀ n, (u n).natDegree ≤ d

namespace Bounded
variable {u v : ℕ → K[X]} {f g : L[X]}

theorem const (p : K[X]) : Bounded (fun _ => p) (curve p) :=
  ⟨tracks_curve _,_,fun _ => le_rfl⟩

theorem mul (h : Bounded u f) (k : Bounded v g) :
    Bounded (fun n => u n * v n) (f*g) := by
  obtain ⟨d,hd⟩ := h.bd
  obtain ⟨e,he⟩ := k.bd
  exact ⟨h.tracks.mul k.tracks,d+e,fun n => natDegree_mul_le.trans (Nat.add_le_add (hd n) (he n))⟩

theorem add (h : Bounded u f) (k : Bounded v g) :
    Bounded (fun n => u n + v n) (f+g) := by
  obtain ⟨d,hd⟩ := h.bd
  obtain ⟨e,he⟩ := k.bd
  refine ⟨?_,max d e,fun n => (natDegree_add_le _ _).trans (max_le_max (hd n) (he n))⟩
  intro i
  rw [coeff_add,h.tracks,k.tracks,← map_add]
  simp only [coeff_add]
  rfl

theorem neg (h : Bounded u f) : Bounded (fun n => -u n) (-f) := by
  obtain ⟨d,hd⟩ := h.bd
  refine ⟨?_,d,fun n => by rw [natDegree_neg]; exact hd n⟩
  intro i
  rw [coeff_neg,h.tracks,← map_neg]
  simp only [coeff_neg]
  rfl

theorem sub (h : Bounded u f) (k : Bounded v g) :
    Bounded (fun n => u n - v n) (f-g) := by
  simp only [sub_eq_add_neg]
  exact h.add k.neg

theorem dvd (h : Bounded v g) (hu : Tracks u f) (hd : ∀ n, u n ∣ v n) : f ∣ g := by
  obtain ⟨d,hb⟩ := h.bd
  exact hu.dvd h.tracks hb hd

end Bounded

abbrev Bin := L[X] × L[X]

def mul (p : K[X]) (f g : Bin) : Bin :=
  (f.1 * g.1 + curve p * f.2 * g.2,f.1 * g.2 + f.2 * g.1)

variable {p : K[X]} {a b c : ℕ → Pair p} {s : ℕ → Coord p}

def gen (a : ℕ → Pair p) : Bool → Bin
  | false => (first a,0)
  | true => (-second a,1)

def MatchPair (x : ℕ → Coord p) (f : Bin) :=
  Bounded (fun n => (x n).re) f.1 ∧ Bounded (fun n => (x n).im) f.2

theorem MatchPair.mul {x y : ℕ → Coord p} {f g : Bin} (hx : MatchPair x f) (hy : MatchPair y g) :
    MatchPair (fun n => x n * y n) (Geo.mul p f g) := by
  unfold MatchPair
  simp only [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,zero_mul,add_zero]
  exact ⟨(hx.1.mul hy.1).add (((Bounded.const p).mul hx.2).mul hy.2),
    (hx.1.mul hy.2).add (hx.2.mul hy.1)⟩

theorem match_gen (a : ℕ → Pair p) (i : Bool) :
    MatchPair (fun n => (a n).gen i) (gen a i) := by
  cases i
  · have h : Bounded (fun _ => (0:K[X])) 0 := by simpa [curve] using Bounded.const 0
    exact ⟨⟨tracks_first a,5,fun n => (a n).small⟩,h⟩
  have h : Bounded (fun _ => (1:K[X])) 1 := by simpa [curve] using Bounded.const 1
  have hv : Bounded (fun n => (a n).v) (second a) :=
    ⟨tracks_second a,5,fun n => (natDegree_le_natDegree (a n).rem.le).trans (a n).small⟩
  exact ⟨hv.neg,h⟩

theorem transfer_product (hs : ∀ n, (a n).Section (b n) (c n) (s n))
    (i j k : Bool) :
    ∃ q : Bin, mul p (mul p (gen a i) (gen b j)) (gen c k) = mul p (sectionPair s) q := by
  let t (n : ℕ) := (a n).gen i * (b n).gen j * (c n).gen k
  let x := sectionPair s
  let y := mul p (mul p (gen a i) (gen b j)) (gen c k)
  have ht : MatchPair t y := ((match_gen a i).mul (match_gen b j)).mul (match_gen c k)
  have hr : Bounded (fun n => (s n).re) x.1 :=
    ⟨tracks_collect (fun n => (hs n).2.1),7,fun n => (hs n).2.1⟩
  have hi : Bounded (fun n => (s n).im) x.2 :=
    ⟨tracks_collect (fun n => (hs n).2.2.1),2,fun n => (hs n).2.2.1⟩
  have hd (n : ℕ) : s n ∣ t n := (hs n).2.2.2 i j k
  obtain ⟨r,er⟩ := ((hr.mul ht.1).sub (((Bounded.const p).mul hi).mul ht.2)).dvd
    (tracks_norm hs) (fun n => by
      obtain ⟨z,hz⟩ := hd n
      refine ⟨z.re,?_⟩
      rw [hz,Descent.norm_formula,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
      ring)
  obtain ⟨v,ev⟩ := ((hr.mul ht.2).sub (hi.mul ht.1)).dvd (tracks_norm hs) (fun n => by
    obtain ⟨z,hz⟩ := hd n
    refine ⟨z.im,?_⟩
    rw [hz,Descent.norm_formula,QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul]
    ring)
  have hn : normPoly p x ≠ 0 := (norm_transfer hs).ne_zero_iff.mpr
    (mul_ne_zero (mul_ne_zero (first_spec a).1.ne_zero (first_spec b).1.ne_zero)
      (first_spec c).1.ne_zero)
  change x.1*y.1 - curve p*x.2*y.2 = normPoly p x * r at er
  change x.1*y.2 - x.2*y.1 = normPoly p x * v at ev
  refine ⟨(r,v),?_⟩
  change y = mul p x (r,v)
  apply Prod.ext <;> apply mul_left_cancel₀ hn <;> simp only [mul,normPoly] at *
  · linear_combination x.1 * er + curve p * x.2 * ev
  linear_combination x.2 * er + x.1 * ev

end F711.HeightData.Geo
end

noncomputable section
namespace F711.HeightData.Geo
open Polynomial
open scoped Classical

def diff (p : K[X]) (x : Bin) : Bin :=
  (2 * curve p * derivative x.2 + derivative (curve p) * x.2, 2 * derivative x.1)

variable {p : K[X]} {P : Pt} {u v : Bin} {m n : ℕ}

theorem iter_succ (p : K[X]) (x : Bin) (k : ℕ) :
    iter (curve p) (k+1) x = iter (curve p) k (diff p x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change diff p (iter (curve p) (k+1) x) = diff p (iter (curve p) k (diff p x))
    rw [ih]

theorem iter_add (p : K[X]) (x y : Bin) (k : ℕ) :
    iter (curve p) k (x+y) = iter (curve p) k x + iter (curve p) k y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [iter,ih,Prod.fst_add,Prod.snd_add,map_add]
    apply Prod.ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> ring

theorem leibniz (p : K[X]) (x y : Bin) (P : Pt) (k : ℕ) :
    test (curve p) (mul p x y) P (k+1) = test (curve p) (mul p (diff p x) y) P k +
      test (curve p) (mul p x (diff p y)) P k := by
  have h : diff p (mul p x y) = mul p (diff p x) y + mul p x (diff p y) := by
    apply Prod.ext <;>
      simp only [diff,mul,Prod.fst_add,Prod.snd_add,map_add,derivative_mul] <;> ring
  simp only [test,iter_succ,h,iter_add,Prod.fst_add,Prod.snd_add,eval_add]
  ring

def van (p : K[X]) (P : Pt) (x : Bin) (m : ℕ) := ∀ i < m, test (curve p) x P i = 0

theorem van.diff' (h : van p P u m) : van p P (diff p u) (m-1) := by
  intro i hi
  simpa only [test,iter_succ] using h (i+1) (by omega)

theorem van.mul' (hp : onCurve p P) (a : van p P u m) (b : van p P v n) : van p P (mul p u v) (m+n) := by
  intro k
  induction k generalizing m n u v with
  | zero =>
    intro hk
    have h : test (curve p) u P 0 = 0 ∨ test (curve p) v P 0 = 0 := by
      by_cases hm : 0 < m
      · exact Or.inl (a 0 hm)
      exact Or.inr (b 0 (by omega))
    simp only [test,iter,mul,eval_add,eval_mul] at *
    rcases h with h|h
    · linear_combination (v.1.eval P.1 + P.2 * v.2.eval P.1) * h - u.2.eval P.1 * v.2.eval P.1 * hp.2
    linear_combination (u.1.eval P.1 + P.2 * u.2.eval P.1) * h - u.2.eval P.1 * v.2.eval P.1 * hp.2
  | succ k ih =>
    intro hk
    rw [leibniz,ih a.diff' b (by omega),ih a b.diff' (by omega),add_zero]

theorem test_diff (p : K[X]) (x : Bin) (P : Pt) (k : ℕ) :
    test (curve p) (diff p x) P k = test (curve p) x P (k+1) := by
  simp only [test,iter_succ]

theorem leading (hp : onCurve p P) (a : van p P u m) (b : van p P v n) :
    test (curve p) (mul p u v) P (m+n) =
    ((m+n).choose m : L) * test (curve p) u P m * test (curve p) v P n := by
  induction m generalizing u n v with
  | zero =>
    induction n generalizing v with
    | zero =>
      simp only [Nat.add_zero,Nat.choose_zero_right,Nat.cast_one,one_mul,test,iter,mul,eval_add,eval_mul]
      linear_combination -u.2.eval P.1 * v.2.eval P.1 * hp.2
    | succ n ih =>
      have h := van.mul' hp a.diff' b n (by omega)
      rw [Nat.add_succ,leibniz,Nat.zero_add,h,zero_add]
      have e := ih (v := diff p v) b.diff'
      simp only [Nat.zero_add,test_diff,Nat.choose_zero_right] at e ⊢
      exact e
  | succ m ih =>
    induction n generalizing v with
    | zero =>
      have h := van.mul' hp a b.diff' m (by omega)
      rw [Nat.add_zero,leibniz,h,add_zero]
      have e := ih (u := diff p u) a.diff' b
      simp only [Nat.add_zero,test_diff,Nat.choose_self] at e ⊢
      exact e
    | succ n jh =>
      have e := jh (v := diff p v) b.diff'
      have e' := ih (u := diff p u) a.diff' b
      rw [Nat.add_succ,leibniz]
      simp only [Nat.succ_add,Nat.add_succ,test_diff] at e e' ⊢
      rw [e',e,Nat.choose_succ_succ (m+n).succ m,Nat.cast_add]
      ring

theorem product_order (hp : onCurve p P)
    (a : orderAt (curve p) u P m) (b : orderAt (curve p) v P n) :
    orderAt (curve p) (mul p u v) P (m+n) := by
  let := charF
  refine ⟨?_,van.mul' hp a.2 b.2⟩
  rw [leading hp a.2 b.2]
  exact mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr
    (Nat.choose_pos (Nat.le_add_right m n)).ne') a.1) b.1

theorem order_bound (hp : onCurve p P) (a : orderAt (curve p) (mul p u v) P m) :
    ¬ van p P u (m+1) :=
  fun h => a.1 (van.mul' hp h (show van p P v 0 from fun _ h => by omega) m (by omega))

theorem order_unique (a : orderAt (curve p) u P m) (b : orderAt (curve p) u P n) : m = n := by
  rcases lt_trichotomy m n with h|h|h
  · exact (a.1 (b.2 _ h)).elim
  · exact h
  exact (b.1 (a.2 _ h)).elim

theorem smaller (h : ¬ van p P u (m+1)) : ∃ k ≤ m, orderAt (curve p) u P k := by
  unfold van at h
  push Not at h
  have he : ∃ k, test (curve p) u P k ≠ 0 := ⟨_,h.choose_spec.2⟩
  refine ⟨Nat.find he, (Nat.find_min' he h.choose_spec.2).trans (Nat.le_of_lt_succ h.choose_spec.1),
    Nat.find_spec he,fun i hi => ?_⟩
  exact not_not.mp (Nat.find_min he hi)

theorem poly_order (hp : onCurve p P) (S : Multiset L) :
    orderAt (curve p) ((S.map fun x => X - C x).prod,0) P (S.count P.1) := by
  let := charF
  induction S using Multiset.induction_on with
  | empty => simp [orderAt,test,iter]
  | cons x S ih =>
    have hx : orderAt (curve p) (X-C x,0) P (if P.1 = x then 1 else 0) := by
      split
      · rename_i h
        constructor
        · simp [test,iter,hp.1]
        intro i hi
        have : i = 0 := by omega
        simp [test,this,iter,h]
      rename_i h
      simp [orderAt,test,iter,sub_ne_zero.mpr h]
    have he := product_order hp hx ih
    simp only [mul,mul_zero,zero_mul,add_zero] at he
    rw [Multiset.map_cons,Multiset.prod_cons,Multiset.count_cons,add_comm]
    exact he

theorem first_order (hp : onCurve p P) (a : ℕ → Pair p) :
    orderAt (curve p) (first a,0) P ((first a).roots.count P.1) := by
  have h := poly_order hp (first a).roots
  rwa [← (IsAlgClosed.splits _).eq_prod_roots_of_monic (first_spec a).1] at h

def mate (P : Pt) : Pt := (P.1,-P.2)
def flipBin (u : Bin) : Bin := (u.1,-u.2)

theorem mate_on (hp : onCurve p P) : onCurve p (mate P) := by
  simpa only [onCurve,mate,neg_ne_zero,neg_sq] using hp

theorem count_div (a : ℕ → Pair p) (P : Pt) :
    (divisor a).count P =
    if P.2 = (second a).eval P.1 then (first a).roots.count P.1 else 0 := by
  let f := fun x => (x,(second a).eval x)
  have hf : Function.Injective f := fun x y h => congrArg Prod.fst h
  split
  · rename_i h
    have e : f P.1 = P := Prod.ext rfl h.symm
    have H := Multiset.count_map_eq_count' f (first a).roots hf P.1
    rwa [e] at H
  rename_i h
  apply Multiset.count_eq_zero.mpr
  intro he
  obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp he
  exact h rfl

theorem choose_gen (hp : onCurve p P) (a : ℕ → Pair p) :
    ∃ i, orderAt (curve p) (gen a i) P ((divisor a).count P) := by
  rw [count_div]
  split
  · exact ⟨false,first_order hp a⟩
  rename_i h
  refine ⟨true,?_,by simp⟩
  simpa [test,gen,iter,sub_eq_neg_add] using sub_ne_zero.mpr h

theorem count_mate (hp : onCurve p P) (a : ℕ → Pair p) :
    (divisor a).count P + (divisor a).count (mate P) = (first a).roots.count P.1 := by
  let := charF
  rw [count_div,count_div]
  simp only [mate]
  by_cases hr : P.1 ∈ (first a).roots
  · have h := ((mem_roots (first_spec a).1.ne_zero).mp hr).dvd (first_div a)
    rw [IsRoot,eval_sub,eval_pow,sub_eq_zero] at h
    have he := sq_eq_sq_iff_eq_or_eq_neg.mp (hp.2.trans h)
    have ne : -P.2 ≠ P.2 := fun e => hp.1 (by
      apply (mul_eq_zero.mp (show 2 * P.2 = 0 by linear_combination -e)).resolve_left
      exact two_ne_zero)
    rcases he with e|e
    · erw [ite_eq_left e,ite_eq_right (show -P.2 ≠ _ from fun h => ne (h.trans e.symm)),add_zero]
    have e' := neg_eq_iff_eq_neg.mpr e
    erw [ite_eq_right (show P.2 ≠ _ from fun h => ne (e'.trans h.symm)),ite_eq_left e',zero_add]
  simp [Multiset.count_eq_zero_of_notMem hr]

theorem iter_flip (p : K[X]) (k : ℕ) (u : Bin) :
    iter (curve p) k (flipBin u) =
      (C ((-1 : L)^k) * (iter (curve p) k u).1,
      -(C ((-1 : L)^k) * (iter (curve p) k u).2)) := by
  induction k with
  | zero => simp [iter,flipBin]
  | succ k ih =>
    simp only [iter,ih,pow_succ,map_mul,map_neg,map_one,derivative_mul,derivative_C]
    apply Prod.ext <;> dsimp only <;> ring

theorem test_flip (p : K[X]) (P : Pt) (u : Bin) (k : ℕ) :
    test (curve p) (flipBin u) P k = (-1)^k * test (curve p) u (mate P) k := by
  simp only [test,iter_flip,eval_neg,eval_mul,eval_C,mate]
  ring

theorem order_flip (a : orderAt (curve p) u (mate P) m) :
    orderAt (curve p) (flipBin u) P m := by
  simp only [orderAt,test_flip]
  exact ⟨mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) a.1,
    fun i hi => by rw [a.2 _ hi,mul_zero]⟩

variable {a b c : ℕ → Pair p} {s : ℕ → Coord p}

theorem upper (hp : onCurve p P) (hs : ∀ n, (a n).Section (b n) (c n) (s n)) :
    ∃ k ≤ (divisor a + divisor b + divisor c).count P, orderAt (curve p) (sectionPair s) P k := by
  obtain ⟨i,hi⟩ := choose_gen hp a
  obtain ⟨j,hj⟩ := choose_gen hp b
  obtain ⟨k,hk⟩ := choose_gen hp c
  have h := product_order hp (product_order hp hi hj) hk
  obtain ⟨q,hq⟩ := transfer_product hs i j k
  rw [hq] at h
  rw [Multiset.count_add,Multiset.count_add]
  exact smaller (order_bound hp h)

theorem norm_order (hp : onCurve p P) (hs : ∀ n, (a n).Section (b n) (c n) (s n)) :
    orderAt (curve p) (mul p (sectionPair s) (flipBin (sectionPair s))) P
      ((divisor a + divisor b + divisor c).count P +
       (divisor a + divisor b + divisor c).count (mate P)) := by
  have hx (x : Bin) : mul p x (flipBin x) = (normPoly p x,0) := by
    apply Prod.ext <;> simp only [mul,normPoly,flipBin] <;> ring
  rw [hx]
  obtain ⟨u,hu⟩ := (norm_transfer hs).symm
  obtain ⟨r,hr,er⟩ := Polynomial.isUnit_iff.mp u.isUnit
  rw [← er] at hu
  have h₀ : orderAt (curve p) (C r,0) P 0 := by simp [orderAt,test,iter,hr.ne_zero]
  have h := product_order hp (product_order hp
    (product_order hp (first_order hp a) (first_order hp b)) (first_order hp c)) h₀
  simp only [mul,mul_zero,zero_mul,add_zero,hu] at h
  rw [← count_mate hp a,← count_mate hp b,← count_mate hp c] at h
  simp only [Multiset.count_add]
  convert h using 1
  omega

theorem orders (p : K[X]) : Orders p := by
  intro a b c s hs P hp
  obtain ⟨m,hm,em⟩ := upper hp hs
  obtain ⟨n,hn,en⟩ := upper (mate_on hp) hs
  have e := order_unique (product_order hp em (order_flip en)) (norm_order hp hs)
  rwa [show (divisor a + divisor b + divisor c).count P = m by omega]

theorem cut_law (p : K[X]) (hd : p.natDegree = 11) : CutLaw p :=
  cut_of_orders hd (orders p)

end F711.HeightData.Geo
end

noncomputable section
namespace F711.HeightData.Interpolation
open Polynomial

variable {R A ι : Type} [CommRing R] [CommRing A] [Algebra R A]

theorem combine (I H : Ideal A) (J : ι → Ideal A) (s : Multiset ι)
    (h : ∀ j ∈ s, I ≤ H ⊔ I * J j) :
    I ≤ H ⊔ I * (s.map J).prod := by
  induction s using Multiset.induction_on with
  | empty =>
    rw [Multiset.map_zero,Multiset.prod_zero,mul_one]
    exact le_sup_right
  | cons i s ih =>
    have hi := h i (Multiset.mem_cons_self _ _)
    have hs := ih fun j hj => h j (Multiset.mem_cons_of_mem hj)
    rw [Multiset.map_cons,Multiset.prod_cons,← mul_assoc]
    refine hs.trans (sup_le le_sup_left ((Ideal.mul_mono hi le_rfl).trans ?_))
    rw [Ideal.sup_mul]
    exact sup_le_sup Ideal.mul_le_left le_rfl

/-- The parameter t generates the simultaneous residue algebra if it
separates each pair of points and generates the first jets at repeats.
The list is allowed to have arbitrary multiplicities. -/
theorem interpolate (t : A) (I : ι → Ideal A) (r : ι → R) (s : Multiset ι)
    (ht : ∀ i ∈ s, t - algebraMap R A (r i) ∈ I i)
    (hr : ∀ i ∈ s, ∀ b : A, ∃ a : R, b - algebraMap R A a ∈ I i)
    (h : ∀ i ∈ s, ∀ j ∈ s, I i ≤ Ideal.span {t - algebraMap R A (r i)} ⊔ I i * I j)
    (b : A) : ∃ f : R[X], b - aeval t f ∈ (s.map I).prod := by
  induction s using Multiset.induction_on generalizing b with
  | empty =>
    refine ⟨0,?_⟩
    rw [Multiset.map_zero,Multiset.prod_zero,Ideal.one_eq_top]
    exact Submodule.mem_top
  | cons i s ih =>
    have hi := Multiset.mem_cons_self i s
    have hs (j) (hj : j ∈ s) : j ∈ i ::ₘ s := Multiset.mem_cons_of_mem hj
    obtain ⟨a,ha⟩ := hr i hi b
    have hb := combine (I i) (Ideal.span {t - algebraMap R A (r i)}) I s
      (fun j hj => h i hi j (hs j hj)) ha
    obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hb
    obtain ⟨k,rfl⟩ := Ideal.mem_span_singleton.mp hu
    obtain ⟨f,hf⟩ := ih (fun j hj => ht j (hs j hj)) (fun j hj => hr j (hs j hj))
      (fun j hj k hk => h j (hs j hj) k (hs k hk)) k
    refine ⟨C a + (X - C (r i))*f,?_⟩
    rw [map_add,map_mul,map_sub,aeval_C,aeval_X,aeval_C,Multiset.map_cons,Multiset.prod_cons,
      sub_add_eq_sub_sub,← he]
    convert (I i * (s.map I).prod).add_mem (Ideal.mul_mem_mul (ht i hi) hf) hv using 1
    ring

/-- For u = x-xᵢ, v = y-yᵢ and t = u+βv on y²=f(x), take
d = y+yᵢ + β(f(x)-f(xᵢ))/(x-xᵢ) and e = y+yᵢ.
Only the resulting polynomial identity is needed. -/
theorem secant (u v β d e : A) (J : Ideal A) (hb : IsUnit β)
    (he : d * u = e * (u+β*v))
    (hj : ∃ r s : A, 1 - (r * d + s * (u+β*v)) ∈ J) :
    Ideal.span {u,v} ≤ Ideal.span {u+β*v} ⊔ Ideal.span {u,v} * J := by
  obtain ⟨r,s,h⟩ := hj
  let I := Ideal.span {u,v}
  let H := Ideal.span {u+β*v} ⊔ I * J
  have ht : u+β*v ∈ H := Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
  have hu : u ∈ H := by
    have h₁ : u * (1 - (r*d + s*(u+β*v))) ∈ H :=
      Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.subset_span (by simp)) h)
    have h₂ := H.mul_mem_left (r*e+s*u) ht
    convert H.add_mem h₁ h₂ using 1
    linear_combination r * he
  have hv : v ∈ H := by
    have h' := H.sub_mem ht hu
    rw [add_sub_cancel_left] at h'
    obtain ⟨k,hk⟩ := isUnit_iff_exists_inv'.mp hb
    have hh := H.mul_mem_left k h'
    rwa [← mul_assoc,hk,one_mul] at hh
  rw [Ideal.span_le]
  rintro x (rfl|hx)
  · exact hu
  rw [Set.mem_singleton_iff] at hx
  exact hx.symm ▸ hv

end F711.HeightData.Interpolation
end

namespace F711.HeightData.Geo
open Polynomial

theorem models_of_two
    (hd : ∀ q : K[X], Irreducible q → q.natDegree = 11 → DetLaw q)
    (hl : ∀ q : K[X], Irreducible q → q.natDegree = 11 → LocalLaw q) :
    Nonempty (Model c3) ∧ Nonempty (Model d0) ∧ Nonempty (Model d4) :=
  models_of_laws hd (fun p _ => cut_law p) hl

end F711.HeightData.Geo
