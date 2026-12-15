import Conjectures.Erdos.Oai14Nagell.Gaussian.Conclusion
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Factorization.Basic

/-
SPDX-License-Identifier: Apache-2.0
The local and global fiber arguments below adapt OpenAI/math
d8a83e95f2784780115951f4e26343f0de305676, source files Cyclic/FiberLocal,
Cyclic/FiberGlobal, and Cyclic/Rational, via the verified Goldbach port
Conjectures.Erdos.Oai14Beal.CyclicPart01.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Cyclic
https://www.apache.org/licenses/LICENSE-2.0

The local estimate now takes a divisor of the difference. At primes
outside its support both roots can use the inactive estimate, even when
the difference has valuation one or two. The height bound then charges
no extra factor for primes dividing x - 1 alone. We vary the minimum
order and allow a cost for primes in the base as well.
-/

noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Real Shape



section

private def ngU (F : Fiber) (p : ℕ) : ℝ :=
  if F = three then 0 else if p = 2 then 1 else 0

private def ngOffset (F : Fiber) (p : ℕ) : ℝ :=
  F.ngU p + F.s.wild p + F.s.vd p

private structure NgSafe (F : Fiber) (p : ℕ) : Prop where
  u_nonneg : 0 ≤ F.ngU p
  base : F.s.vd p ≤ F.loss p
  cost : F.s.wild p + F.ngU p ≤ F.s.vd p + F.loss p
  vf : ∀ b, F.s.vf p b ≤ F.s.vd p
  off0 : 0 ≤ F.ngOffset p
  off1 : F.ngOffset p ≤ F.minM - 1
  compensate : F.cap * F.ngOffset p ≤ F.loss p + F.s.vf p true + F.s.vf p F.same

private lemma ngSafe (F : Fiber) (p : ℕ) : NgSafe F p := by
  cases F <;> constructor <;>
    simp [ngU, ngOffset, loss, s, same, minM, cap, vf, vd, wild, n]
  all_goals split_ifs <;> first | omega | norm_num

variable {F : Fiber} {p : Nat.Primes} {M j : ℝ}
  {X Y r : PadicAlgCl p.val} {x y tax t : ℝ}

private lemma ngInactive (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
    (nn : 0 ≤ tax) (hr : r ^ F.k = X / Y) :
    F.s.Local p F.q r (-tax - F.loss p.val) := by
  have S := F.ngSafe p.val
  have hk : VExact p.val (F.k : PadicAlgCl p.val) (F.ngU p.val) := by
    unfold k ngU
    split
    · rw [Nat.cast_one]; exact .one
    · rw [Nat.cast_ofNat]; exact .two
  have vx := hx.nonneg
  have vy := hy.nonneg
  have vd := F.d_pos
  have hp : JExact (r ^ F.k) (x-y) (x-y - (tax + (x+y)/F.d)) := by
    rw [hr]
    exact JExact.div_loss (hx.rebate.mono (by gcongr; linarith))
      (hy.rebate.mono (by gcongr; linarith))
  have h := hp.of_pow hk
  rw [sub_sub _ (tax + _) _] at h
  have vu := S.u_nonneg
  refine .inactive h (by positivity) (le_min ?_ ?_)
  · linarith only [nn, S.base]
  · have abs_eq : |x - y| = x + y := by
      rcases le_total x y with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith only [cop, min_eq_left h]
      · rw [abs_of_nonneg (by linarith)]
        linarith only [cop, min_eq_right h]
    rw [abs_div, abs_eq, abs_of_nonneg (Nat.cast_nonneg _), div_div, d]
    linarith only [S.cost]


private def NgInput (F : Fiber) (M j : ℝ) {l : ℕ} [Fact l.Prime]
    (A B : PadicAlgCl l) (g : ℝ) : Prop :=
  F.Input M j A B g ∨
    ∃ x y, F.Pays A x 0 ∧ F.Pays B y 0 ∧ min x y = 0 ∧ g = 0

private lemma NgInput.padMin {l : ℕ} [Fact l.Prime] {A B a b : PadicAlgCl l} {g : ℝ}
    (h : F.NgInput M j A B g) (ha : a ^ F.k = A) (hb : b ^ F.k = B) :
    F.s.padMin a b = 0 := by
  rcases h with h | ⟨u,v,hx,hy,cop,_⟩
  · exact h.padMin ha hb
  subst A B
  have vx := hx.one.val.of_pow F.k_pos.ne'
  have vy := hy.one.val.of_pow F.k_pos.ne'
  rw [Shape.padMin, vx.padVal, vy.padVal, min_div_div_right (Nat.cast_nonneg _)]
  rw [cop, zero_div, mul_zero]

private lemma NgInput.gain (h : F.Valid M j) {g : ℝ} (inp : F.NgInput M j X Y g)
    (hr : r ^ F.k = X / Y) :
    ∃ a b, F.s.Local p F.q r a ∧ F.s.Local p F.q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b := by
  rcases inp with inp | ⟨u,v,hx,hy,cop,hg⟩
  · exact inp.gain h hr
  refine ⟨_, _, ngInactive (p := p) hx hy cop le_rfl hr,
    ngInactive (p := p) hx hy cop le_rfl ((F.mate_pow r).trans hr), ?_⟩
  linarith only [hg]


end

section

variable {F : Fiber} {M j : ℝ}

private lemma ngSumLoss (F : Fiber) :
    HasPrimeSum (fun p => F.loss p.val) F.totalLoss := by
  cases F
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.three.div_const 2
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.two
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

variable {ι : Type}

variable {X Y : ι → Qbar}

private def NgGood (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

private lemma NgGood.inv {r : Qbar} (h : NgGood r) : NgGood r⁻¹ := by
  simp [NgGood, inv_eq_iff_eq_inv] at *
  exact h

private lemma Family.ngAvoids (fam : F.Family X Y) (i : ι)
    {r : Qbar} (h : r ^ F.k = X i / Y i) : NgGood r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow F.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · unfold k at eq
    split at eq
    · exact fam.opp ‹_› i (by simpa using eq)
    · exact fam.xy i (by simpa using eq)

private lemma ngEnvelope [Fintype ι] (fam : F.Family X Y) (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ F.k = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * F.k) ∧
      (∀ r ∈ R, NgGood r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset F.k (X i / Y i)
  have card : S.card ≤ Fintype.card ι * F.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ F.k = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset F.k_pos]
  have ok (r : Qbar) (hr : r ∈ S) : NgGood r := by
    obtain ⟨i,eq⟩ := (mem r).mp hr
    exact fam.ngAvoids i eq
  refine ⟨S ∪ S.image Inv.inv, ?_, ?_, ?_, ?_⟩
  · exact fun i r h => Finset.mem_union_left _ ((mem r).mpr ⟨i,h⟩)
  · rw [two_mul]
    exact (Finset.card_union_le _ _).trans
      (Nat.add_le_add card (Finset.card_image_le.trans card))
  · intro r hr
    simp only [Finset.mem_union, Finset.mem_image] at hr
    rcases hr with h|⟨r,h,rfl⟩
    · exact ok r h
    · exact (ok r h).inv
  · intro r hr σ
    have map (z : Qbar) (hz : z ∈ S) : σ z ∈ S := by
      obtain ⟨i,eq⟩ := (mem z).mp hz
      rw [mem, ← map_pow, eq]
      exact fam.map σ i
    simp only [Finset.mem_union, Finset.mem_image] at hr ⊢
    rcases hr with h|⟨r,h,rfl⟩
    · exact ⟨fun _ => .inl (map _ h), fun _ => .inr ⟨_, map _ h, rfl⟩⟩
    · rw [map_inv₀, inv_inv]
      exact ⟨fun _ => .inr ⟨_, map _ h, rfl⟩, fun _ => .inl (map _ h)⟩

private lemma ngArchPow (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2:ℝ)/F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

private structure NgRoots (F : Fiber) (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i)^F.k = X
  hb : ∀ i, (b i)^F.k = Y
  mate : a false / b false = F.mate (a true / b true)

private lemma ngRoots (F : Fiber) (X Y : Qbar) : Nonempty (NgRoots F X Y) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_|_) <;> simp [mate_pow, ha]
  · unfold mate; split <;> simp [neg_div]

private lemma ngLocalPair (h : F.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : NgRoots F X Y) {g : ℝ}
    (inp : F.NgInput M j (σ X) (σ Y) g) :
    ∃ f : Bool → ℝ,
      (∀ i, F.s.Local p F.q (σ (rt.a i) / σ (rt.b i)) (f i) ∧
        F.s.padMin (σ (rt.a i)) (σ (rt.b i)) = 0) ∧
      2 * (g - F.loss p.val) ≤ ∑ i, f i := by
  have xa i : (σ (rt.a i))^F.k = σ X := by rw [← map_pow, rt.ha]
  have xb i : (σ (rt.b i))^F.k = σ Y := by rw [← map_pow, rt.hb]
  obtain ⟨a,b,ha,hb,ge⟩ :=
    inp.gain h (show (σ (rt.a true) / σ (rt.b true))^F.k = σ X / σ Y
      from by rw [div_pow, xa, xb])
  refine ⟨fun i => bif i then a else b, fun i => ⟨?_, inp.padMin (xa i) (xb i)⟩, ?_⟩
  · cases i
    · have mapMate (z : Qbar) : σ (F.mate z) = F.mate (σ z) := by
        unfold mate
        split <;> simp
      rw [← map_div₀, rt.mate, mapMate, map_div₀]
      exact hb
    · exact ha
  · rw [Fintype.sum_bool]
    exact ge

private theorem ngBound [Fintype ι] [Nonempty ι]
    (global : Global Shape.Local) (h : F.Valid M j) (fam : F.Family X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, F.NgInput M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + F.expense (Fintype.card ι) := by
  let t (i : ι) := (ngRoots F (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w,hw⟩ := F.s.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := ngEnvelope fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, NgRoots.ha, NgRoots.hb]
  have net := sum.sub F.ngSumLoss
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global F.s w R a b F.q A _ _ hw stable avoid ab F.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [ngArchPow, ngArchPow, ← map_pow, ← map_pow, NgRoots.ha, NgRoots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => ngLocalPair h p σ (t i) (inp i)
    refine ⟨fun i => f i.1 i.2,
      fun i => ⟨(loc _ _).1, (loc _ _).2.le⟩, ?_⟩
    have e (i : ι × Bool) : F.s.padMin (σ (a i)) (σ (b i)) = 0 := (loc _ _).2
    simp only [e, add_zero, Fintype.card_prod, Fintype.card_bool]
    rw [Fintype.sum_prod_type]
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => total i))
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    push_cast
    linarith only [ge]
  · have n_pos := F.s.n_pos
    have c_pos : 0 < R.card := Finset.card_pos.mpr ⟨_,ab (Classical.ofNonempty)⟩
    gcongr
    rw [d, div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have le : (R.card : ℝ) ≤ 2 * (Fintype.card ι * F.k : ℝ) := by exact_mod_cast card
    linarith only [mul_le_mul_of_nonneg_left le (Nat.cast_nonneg F.s.n)]

end

variable {F : Fiber} {T U V m u v : ℕ} {r j : ℝ}

private def ngOrder (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val

private lemma ngOrder_nonneg (p : Nat.Primes) (U : ℕ) : 0 ≤ ngOrder p U :=
  Nat.cast_nonneg _

private lemma ngOrder_order (p : Nat.Primes) (full : Full u U) :
    ngOrder p U = 0 ∨ (u : ℝ) ≤ ngOrder p U := by
  by_cases hd : p.val ∣ U
  · exact .inr (Nat.cast_le.mpr (full _ p.property hd))
  · left; simp [ngOrder, Nat.factorization_eq_zero_of_not_dvd hd]

private lemma ngPaysInt (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : Full u U) (nn : 0 ≤ r) (rate : 1 ≤ r*u + u / F.d) :
    F.Pays (X : PadicAlgCl p.val) (ngOrder p U) (r * ngOrder p U) := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (ngOrder p U) (ngOrder p U - 1) := by
    rw [ngOrder, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨ngOrder_nonneg p U, one, ?_⟩
  rcases ngOrder_order p full with e | large
  · simpa [e] using (JBound.intCast X).exact one.val
  · have := F.d_pos
    exact one.mono (sub_le_sub_left (rate.trans (by gcongr)) _)

private lemma nagFactor (global : Global Shape.Local)
    {U T N : ℕ} (bigU : 1 < U) (diff : U - 1 = T)
    (posN : 0 < N) (dvdT : N ∣ T) (fU : Full u U) (fN : Full m N)
    (good : six.Valid m j) (j0 : 0 ≤ j) (r0 : 0 ≤ r) (rate : 1 ≤ r * u + u / six.d)
    {A : ℝ} (big : 9 ≤ A) (top : log ((U : ℝ) ^ ((1 : ℝ)/3) + 1) ≤ A) :
    j * log N - r * log U ≤ A + six.expense 1 := by
  have posU : 0 < U := by omega
  have posT : 0 < T := by omega
  let x : ℤ := U
  let y : ℤ := 1
  have absX : x.natAbs = U := by simp [x]
  have absY : y.natAbs = 1 := by simp [y]
  have dxy : x - y = (T : ℤ) := by unfold x y; omega
  have fam : six.Family (fun _ : Unit => (x : Qbar)) (fun _ => (y : Qbar)) := by
    have xx : (x : Qbar) ≠ 0 := by exact_mod_cast show x ≠ 0 from by omega
    have yy : (y : Qbar) ≠ 0 := by simp [y]
    have xy : (x : Qbar) ≠ y := by exact_mod_cast show x ≠ y from by omega
    refine ⟨fun _ => xx, fun _ => yy, fun _ => xy, ?_, ?_⟩
    · intro heq
      cases heq
    · simp
  rw [← Fintype.card_unit]
  refine ngBound global good fam
    (((HasPrimeSum.factorization N).const_mul j).sub ((HasPrimeSum.factorization U).const_mul r)) big ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, absX, absY, d_six, Nat.cast_one, Real.one_rpow]
    rwa [show (2:ℝ)/6 = 1/3 by norm_num]
  · intro p σ
    rw [map_intCast, map_intCast]
    have f1 : Full 6 1 := fun q hq hd => False.elim (hq.not_dvd_one hd)
    have px := ngPaysInt (F := six) p posU absX fU r0 rate
    have tax := mul_nonneg r0 (ngOrder_nonneg p U)
    have py : six.Pays (y : PadicAlgCl p.val) (ngOrder p 1) 0 := by
      simpa only [zero_mul] using
        (ngPaysInt (F := six) p (by decide : 0 < 1) absY f1 (le_refl 0)
          (by norm_num [d_six]))
    have cop : min (ngOrder p U) (ngOrder p 1) = 0 := by
      have h1 : ngOrder p 1 = 0 := by simp [ngOrder]
      rw [h1, min_eq_right (ngOrder_nonneg p U)]
    have inp : six.NgInput m j (x : PadicAlgCl p.val) y (j * ngOrder p N - r * ngOrder p U) := by
      by_cases h : p.val ∣ N ∨ p.val ∣ U
      · have ht : ngOrder p N ≤ ngOrder p T :=
          Nat.cast_le.mpr (((Nat.factorization_le_iff_dvd posN.ne' posT.ne').mpr dvdT) p.val)
        left
        refine .mk (t := ngOrder p T) px (py.mono tax) cop ?_ ?_ tax ?_
        · rw [← Int.cast_sub, dxy, Int.cast_natCast, ngOrder, Nat.factorization_def _ p.property]
          exact .natCast posT.ne'
        · rcases h with h | h
          · right
            exact (Nat.cast_le.mpr (fN _ p.property h)).trans ht
          · have ht0 : ¬ p.val ∣ T := by
              intro hdt
              have hv := Nat.dvd_sub h hdt
              rw [show U - T = 1 by omega] at hv
              exact p.property.not_dvd_one hv
            left
            simp [ngOrder, Nat.factorization_eq_zero_of_not_dvd ht0]
        · exact sub_le_sub_right (mul_le_mul_of_nonneg_left ht j0) _
      · have nn : ¬ p.val ∣ N := fun d => h (.inl d)
        have nu : ¬ p.val ∣ U := fun d => h (.inr d)
        have hz : r * ngOrder p U = 0 := by simp [ngOrder, Nat.factorization_eq_zero_of_not_dvd nu]
        rw [hz] at px
        exact .inr ⟨_, _, px, py, cop, by
          rw [hz]
          simp [ngOrder, Nat.factorization_eq_zero_of_not_dvd nn]⟩
    exact ⟨fun _ => _, fun _ => inp, by simp [ngOrder]⟩

private lemma increase {m J L : ℝ} (lo : 3 ≤ m) (capped : J ≤ 2 / 3 * ((m - 1) / m))
    (pos : 0 ≤ L) (sqr : L ^ 2 * (8/9) ≤ ((m-1)/m)*(2*1-(m-1)/m))
    (cost : J ≤ L * (0.40026 + 16/23) - 16/23) : six.Valid m J := by
  refine ⟨by simpa [minM] using lo, by simpa [cap] using capped, ?_⟩
  have hh : L * √(8/9) ≤ √(((m-1)/m)*(2*1-(m-1)/m)) := by
    apply Real.le_sqrt_of_sq_le
    rwa [mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 8/9)]
  have bound (b : Bool) :
      L * (six.unitGain 3 b + 16/23) ≤ six.unitGain m b + 16/23 := by
    have hh' := mul_le_mul_of_nonneg_left hh
      (show 0 ≤ exp (-(six.s.weightLog b) / 2) * √(31/8) by positivity)
    simp only [unitGain, score, q]
    rw [show ((3:ℝ)-1)/3*(2*1-(3-1)/3)=8/9 by norm_num]
    linear_combination (16/23) * hh'
  have h := mul_le_mul_of_nonneg_left valid_six.tame pos
  linarith only [h, cost, bound true, bound six.same]

lemma fifth : six.Valid 5 0.4432 := by
  apply increase (L := 103923/100000) <;> norm_num

lemma twentyNine : six.Valid 29 0.466 := by
  apply increase (L := 53/50) <;> norm_num

end OAI.NumberTheory.Beal.Cyclic.Fiber

namespace NagellHeight

open Real OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

private lemma logPlusOne {y : ℝ} (hy : 16 ≤ y) :
    log (y + 1) ≤ log y + 1 / 16 := by
  have hp : 0 < y := by linarith
  have ht : log ((17 : ℝ) / 16) ≤ 1 / 16 := by
    linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 17/16)]
  calc
    log (y + 1) ≤ log (y * (17 / 16)) := log_le_log (by positivity) (by linarith)
    _ = log y + log (17 / 16) := log_mul hp.ne' (by norm_num)
    _ ≤ log y + 1 / 16 := by gcongr


private lemma archEstimate (x n : ℕ) (hx : 8 ≤ x) (hn : 5 ≤ n) :
    log (((x ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) + 1)
      ≤ (n : ℝ) / 3 * log x + 1 / 16 := by
  have hx' : 8 ≤ (x : ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have hn' : 5 ≤ (n : ℝ) := by exact_mod_cast hn
  have lo : 16 ≤ ((x ^ n : ℕ) : ℝ) ^ ((1 : ℝ)/3) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hx0.le]
    calc
      (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) := by norm_num
      _ = (8 : ℝ) ^ ((4:ℝ)/3) := by
        rw [show (8:ℝ)=2^(3:ℕ) by norm_num, ← Real.rpow_natCast_mul (by norm_num),
          show ((3:ℕ):ℝ)*(4/3)=((4:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      _ ≤ (x : ℝ) ^ ((4:ℝ)/3) := by gcongr
      _ ≤ (x : ℝ) ^ ((n : ℝ) * (1 / 3)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  apply (logPlusOne lo).trans
  rw [Real.log_rpow (by positivity), Nat.cast_pow, Real.log_pow]
  exact le_of_eq (by ring)

theorem estimate (global : Global Shape.Local)
    {x n y q m : ℕ} {j r : ℝ} (hx : 8 ≤ x) (hn : 5 ≤ n) (hy : 0 < y) (hm : m ≤ q)
    (good : Fiber.six.Valid m j) (j0 : 0 ≤ j) (r0 : 0 ≤ r) (rate : 1 ≤ r * n + (n : ℝ) / 6)
    (eqn : (∑ i ∈ Finset.range n, x ^ i) = y ^ q) :
    j * ((n:ℝ) - 1) * log x - r * n * log x ≤
      max 9 ((n:ℝ)/3 * log x + 1/16) + 3.002 := by
  let N : ℕ := ∑ i ∈ Finset.range n, x ^ i
  have bigU : 1 < x ^ n := one_lt_pow₀ (by omega : 1 < x) (by omega)
  have dvdT : N ∣ x ^ n - 1 :=
    ⟨x - 1, (geom_sum_mul_of_one_le (by omega : 1 ≤ x) n).symm⟩
  have posN : 0 < N := Nat.pos_of_dvd_of_pos dvdT (by omega)
  have fU : Full n (x ^ n) := Full.pow (by omega : 0 < x) n
  have fN : Full m N := by
    unfold N
    rw [eqn]
    exact (Full.pow hy q).mono hm
  have h := Fiber.nagFactor global bigU rfl posN dvdT fU fN good j0 r0
    (by simpa only [Fiber.d_six] using rate)
    (le_max_left 9 ((n : ℝ)/3 * log x + 1/16))
    ((archEstimate x n hx hn).trans (le_max_right _ _))
  have leN : x ^ (n-1) ≤ N :=
    Finset.single_le_sum (f := fun i : ℕ => x ^ i) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr (show n-1 < n by omega))
  have le := Real.log_le_log (by positivity : (0:ℝ) < ((x ^ (n-1):ℕ):ℝ))
    (Nat.cast_le.mpr leN)
  rw [Nat.cast_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at le
  rw [Nat.cast_pow, Real.log_pow] at h
  linarith only [h, mul_le_mul_of_nonneg_left le j0, Fiber.expense_six]

end NagellHeight

end
