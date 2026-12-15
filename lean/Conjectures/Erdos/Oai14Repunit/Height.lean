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
no extra factor for primes dividing x - 1 alone.
-/

noncomputable section

namespace OAI.NumberTheory.Beal.Cyclic.Fiber

open Real Shape



section

private def repU (F : Fiber) (p : ℕ) : ℝ :=
  if F = three then 0 else if p = 2 then 1 else 0

private def repOffset (F : Fiber) (p : ℕ) : ℝ :=
  F.repU p + F.s.wild p + F.s.vd p

private structure RepSafe (F : Fiber) (p : ℕ) : Prop where
  u_nonneg : 0 ≤ F.repU p
  base : F.s.vd p ≤ F.loss p
  cost : F.s.wild p + F.repU p ≤ F.s.vd p + F.loss p
  vf : ∀ b, F.s.vf p b ≤ F.s.vd p
  off0 : 0 ≤ F.repOffset p
  off1 : F.repOffset p ≤ F.minM - 1
  compensate : F.cap * F.repOffset p ≤ F.loss p + F.s.vf p true + F.s.vf p F.same

private lemma repSafe (F : Fiber) (p : ℕ) : RepSafe F p := by
  cases F <;> constructor <;>
    simp [repU, repOffset, loss, s, same, minM, cap, vf, vd, wild, n]
  all_goals split_ifs <;> first | omega | norm_num

variable {F : Fiber} {p : Nat.Primes} {M j : ℝ}
  {X Y r : PadicAlgCl p.val} {x y tax t : ℝ}

private lemma repInactive (hx : F.Pays X x tax) (hy : F.Pays Y y tax) (cop : min x y = 0)
    (nn : 0 ≤ tax) (hr : r ^ F.k = X / Y) :
    F.s.Local p F.q r (-tax - F.loss p.val) := by
  have S := F.repSafe p.val
  have hk : VExact p.val (F.k : PadicAlgCl p.val) (F.repU p.val) := by
    unfold k repU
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


private def RepInput (F : Fiber) (M j : ℝ) {l : ℕ} [Fact l.Prime]
    (A B : PadicAlgCl l) (g : ℝ) : Prop :=
  F.Input M j A B g ∨
    ∃ x y, F.Pays A x 0 ∧ F.Pays B y 0 ∧ min x y = 0 ∧ g = 0

private lemma RepInput.padMin {l : ℕ} [Fact l.Prime] {A B a b : PadicAlgCl l} {g : ℝ}
    (h : F.RepInput M j A B g) (ha : a ^ F.k = A) (hb : b ^ F.k = B) :
    F.s.padMin a b = 0 := by
  rcases h with h | ⟨u,v,hx,hy,cop,_⟩
  · exact h.padMin ha hb
  subst A B
  have vx := hx.one.val.of_pow F.k_pos.ne'
  have vy := hy.one.val.of_pow F.k_pos.ne'
  rw [Shape.padMin, vx.padVal, vy.padVal, min_div_div_right (Nat.cast_nonneg _)]
  rw [cop, zero_div, mul_zero]

private lemma RepInput.gain (h : F.Valid M j) {g : ℝ} (inp : F.RepInput M j X Y g)
    (hr : r ^ F.k = X / Y) :
    ∃ a b, F.s.Local p F.q r a ∧ F.s.Local p F.q (F.mate r) b ∧
      2 * (g - F.loss p.val) ≤ a + b := by
  rcases inp with inp | ⟨u,v,hx,hy,cop,hg⟩
  · exact inp.gain h hr
  refine ⟨_, _, repInactive (p := p) hx hy cop le_rfl hr,
    repInactive (p := p) hx hy cop le_rfl ((F.mate_pow r).trans hr), ?_⟩
  linarith only [hg]


end

section

variable {F : Fiber} {M j : ℝ}

private lemma repSumLoss (F : Fiber) :
    HasPrimeSum (fun p => F.loss p.val) F.totalLoss := by
  cases F
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.three.div_const 2
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using HasPrimeSum.two
  · simpa [loss, s, Shape.vd, Shape.wild, Shape.n, totalLoss] using
      (HasPrimeSum.three.div_const 2).add HasPrimeSum.two

variable {ι : Type}

variable {X Y : ι → Qbar}

private def RepGood (r : Qbar) := r ≠ 0 ∧ r ≠ 1 ∧ r ≠ -1

private lemma RepGood.inv {r : Qbar} (h : RepGood r) : RepGood r⁻¹ := by
  simp [RepGood, inv_eq_iff_eq_inv] at *
  exact h

private lemma Family.repAvoids (fam : F.Family X Y) (i : ι)
    {r : Qbar} (h : r ^ F.k = X i / Y i) : RepGood r := by
  have eq := (div_eq_iff (fam.y i)).mp h.symm
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl
  · exact fam.x i (by rwa [zero_pow F.k_pos.ne', zero_mul] at eq)
  · exact fam.xy i (by simpa using eq)
  · unfold k at eq
    split at eq
    · exact fam.opp ‹_› i (by simpa using eq)
    · exact fam.xy i (by simpa using eq)

private lemma repEnvelope [Fintype ι] (fam : F.Family X Y) (w : Qbar) :
    ∃ R : Finset Qbar,
      (∀ i r, r ^ F.k = X i / Y i → r ∈ R) ∧
      R.card ≤ 2 * (Fintype.card ι * F.k) ∧
      (∀ r ∈ R, RepGood r) ∧ inverseStable w R := by
  classical
  let S := Finset.univ.biUnion fun i => Polynomial.nthRootsFinset F.k (X i / Y i)
  have card : S.card ≤ Fintype.card ι * F.k :=
    Finset.card_biUnion_le_card_mul _ _ _ fun _ _ =>
      (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have mem (r : Qbar) : r ∈ S ↔ ∃ i, r ^ F.k = X i / Y i := by
    simp [S, Polynomial.mem_nthRootsFinset F.k_pos]
  have ok (r : Qbar) (hr : r ∈ S) : RepGood r := by
    obtain ⟨i,eq⟩ := (mem r).mp hr
    exact fam.repAvoids i eq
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

private lemma repArchPow (F : Fiber) (z : ℂ) :
    ‖z‖ ^ ((2:ℝ)/F.s.n) = ‖z ^ F.k‖ ^ (2 / F.d) := by
  have kn : (F.k : ℝ) ≠ 0 := by exact_mod_cast F.k_pos.ne'
  rw [norm_pow, ← rpow_natCast_mul (norm_nonneg _), d, ← div_div,
    ← mul_div_assoc, mul_div_cancel₀ _ kn]

private structure RepRoots (F : Fiber) (X Y : Qbar) where
  a : Bool → Qbar
  b : Bool → Qbar
  ha : ∀ i, (a i)^F.k = X
  hb : ∀ i, (b i)^F.k = Y
  mate : a false / b false = F.mate (a true / b true)

private lemma repRoots (F : Fiber) (X Y : Qbar) : Nonempty (RepRoots F X Y) := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq X F.k_pos
  obtain ⟨b,hb⟩ := IsAlgClosed.exists_pow_nat_eq Y F.k_pos
  refine ⟨⟨fun i => bif i then a else F.mate a, fun _ => b, ?_, fun _ => hb, ?_⟩⟩
  · rintro (_|_) <;> simp [mate_pow, ha]
  · unfold mate; split <;> simp [neg_div]

private lemma repLocalPair (h : F.Valid M j) (p : Nat.Primes)
    (σ : Qbar →+* PadicAlgCl p.val) {X Y : Qbar} (rt : RepRoots F X Y) {g : ℝ}
    (inp : F.RepInput M j (σ X) (σ Y) g) :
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

private theorem repBound [Fintype ι] [Nonempty ι]
    (global : Global Shape.Local) (h : F.Valid M j) (fam : F.Family X Y)
    {A G : ℝ} {g : Nat.Primes → ℝ} (sum : HasPrimeSum g G)
    (big : 9 ≤ A)
    (atInfinity : ∀ (σ : Qbar →+* ℂ) i, F.arch (σ (X i)) (σ (Y i)) ≤ A)
    (atFinite : ∀ (p : Nat.Primes) (σ : Qbar →+* PadicAlgCl p.val),
      ∃ u : ι → ℝ, (∀ i, F.RepInput M j (σ (X i)) (σ (Y i)) (u i)) ∧
        Fintype.card ι * g p ≤ ∑ i, u i) :
    G ≤ A + F.expense (Fintype.card ι) := by
  let t (i : ι) := (repRoots F (X i) (Y i)).some
  let a (i : ι × Bool) := (t i.1).a i.2
  let b (i : ι × Bool) := (t i.1).b i.2
  obtain ⟨w,hw⟩ := F.s.exists_root Qbar
  obtain ⟨R,mem,card,avoid,stable⟩ := repEnvelope fam w
  have ab (i : ι × Bool) : a i / b i ∈ R := by
    apply mem i.1
    unfold a b
    rw [div_pow, RepRoots.ha, RepRoots.hb]
  have net := sum.sub F.repSumLoss
  rw [expense, ← add_assoc, ← add_assoc, ← sub_le_iff_le_add, ← net.eq]
  refine (global F.s w R a b F.q A _ _ hw stable avoid ab F.one_lt_q
    net.fin HasPrimeSum.zero.fin ?_ ?_ (by rwa [HasPrimeSum.zero.eq, add_zero])).trans ?_
  · intro i σ
    unfold a b
    rw [repArchPow, repArchPow, ← map_pow, ← map_pow, RepRoots.ha, RepRoots.hb]
    exact atInfinity σ i.1
  · intro p σ
    obtain ⟨u,inp,ge⟩ := atFinite p σ
    choose f loc total using fun i => repLocalPair h p σ (t i) (inp i)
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

private def rOrder (p : Nat.Primes) (U : ℕ) : ℝ := U.factorization p.val

private lemma rOrder_nonneg (p : Nat.Primes) (U : ℕ) : 0 ≤ rOrder p U :=
  Nat.cast_nonneg _

private lemma rOrder_order (p : Nat.Primes) (full : Full u U) :
    rOrder p U = 0 ∨ (u : ℝ) ≤ rOrder p U := by
  by_cases hd : p.val ∣ U
  · exact .inr (Nat.cast_le.mpr (full _ p.property hd))
  · left; simp [rOrder, Nat.factorization_eq_zero_of_not_dvd hd]

private lemma repPaysInt (p : Nat.Primes) (pos : 0 < U) {X : ℤ} (absEq : X.natAbs = U)
    (full : Full u U) (nn : 0 ≤ r) (rate : 1 ≤ r*u + u / F.d) :
    F.Pays (X : PadicAlgCl p.val) (rOrder p U) (r * rOrder p U) := by
  have ne : X ≠ 0 := by omega
  have one : JExact (X : PadicAlgCl p.val) (rOrder p U) (rOrder p U - 1) := by
    rw [rOrder, Nat.factorization_def U p.property, ← absEq]
    exact .intCast ne
  refine ⟨rOrder_nonneg p U, one, ?_⟩
  rcases rOrder_order p full with e | large
  · simpa [e] using (JBound.intCast X).exact one.val
  · have := F.d_pos
    exact one.mono (sub_le_sub_left (rate.trans (by gcongr)) _)

private lemma onFactor (global : Global Shape.Local)
    {U T N : ℕ} (bigU : 1 < U) (diff : U - 1 = T)
    (posN : 0 < N) (dvdT : N ∣ T) (fU : Full 6 U) (fN : Full 3 N)
    {A : ℝ} (big : 9 ≤ A) (top : log ((U : ℝ) ^ ((1 : ℝ)/3) + 1) ≤ A) :
    0.40026 * log N ≤ A + six.expense 1 := by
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
  refine repBound global valid_six fam
    ((HasPrimeSum.factorization N).const_mul 0.40026) big ?_ ?_
  · intro σ i
    have norm (z : ℤ) : ‖σ z‖ = z.natAbs := by simp
    rw [arch, norm, norm, absX, absY, d_six, Nat.cast_one, Real.one_rpow]
    rwa [show (2:ℝ)/6 = 1/3 by norm_num]
  · intro p σ
    rw [map_intCast, map_intCast]
    have f1 : Full 6 1 := fun q hq hd => False.elim (hq.not_dvd_one hd)
    have px : six.Pays (x : PadicAlgCl p.val) (rOrder p U) 0 := by
      simpa only [zero_mul] using
        (repPaysInt (F := six) p posU absX fU (le_refl 0) (by norm_num [d_six]))
    have py : six.Pays (y : PadicAlgCl p.val) (rOrder p 1) 0 := by
      simpa only [zero_mul] using
        (repPaysInt (F := six) p (by decide : 0 < 1) absY f1 (le_refl 0)
          (by norm_num [d_six]))
    have cop : min (rOrder p U) (rOrder p 1) = 0 := by
      have h1 : rOrder p 1 = 0 := by simp [rOrder]
      rw [h1, min_eq_right (rOrder_nonneg p U)]
    have inp : six.RepInput 3 0.40026 (x : PadicAlgCl p.val) y (0.40026 * rOrder p N) := by
      by_cases h : p.val ∣ N
      · have hn : 3 ≤ rOrder p N := by unfold rOrder; exact_mod_cast fN _ p.property h
        have ht : rOrder p N ≤ rOrder p T :=
          Nat.cast_le.mpr (((Nat.factorization_le_iff_dvd posN.ne' posT.ne').mpr dvdT) p.val)
        left
        refine .mk (t := rOrder p T) px py cop ?_ (.inr (hn.trans ht)) le_rfl ?_
        · rw [← Int.cast_sub, dxy, Int.cast_natCast, rOrder, Nat.factorization_def _ p.property]
          exact .natCast posT.ne'
        · rw [sub_zero]
          exact mul_le_mul_of_nonneg_left ht (by norm_num)
      · exact .inr ⟨_, _, px, py, cop, by simp [rOrder, Nat.factorization_eq_zero_of_not_dvd h]⟩
    exact ⟨fun _ => _, fun _ => inp, by simp [rOrder]⟩

end OAI.NumberTheory.Beal.Cyclic.Fiber


namespace RepunitProof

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

private lemma archEstimate (x n : ℕ) (hx : 2 ≤ x) (hn : 12 ≤ n) :
    log (((x ^ n : ℕ) : ℝ) ^ ((1 : ℝ) / 3) + 1)
      ≤ (n : ℝ) / 3 * log x + 1 / 16 := by
  have hx' : 2 ≤ (x : ℝ) := by exact_mod_cast hx
  have hx0 : 0 < (x : ℝ) := by linarith
  have hn' : 12 ≤ (n : ℝ) := by exact_mod_cast hn
  have lo : 16 ≤ ((x ^ n : ℕ) : ℝ) ^ ((1 : ℝ)/3) := by
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul hx0.le]
    calc
      (16 : ℝ) = 2 ^ (4 : ℕ) := by norm_num
      _ ≤ (x : ℝ) ^ (4 : ℕ) := by gcongr
      _ = (x : ℝ) ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (x : ℝ) ^ ((n : ℝ) * (1 / 3)) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  apply (logPlusOne lo).trans
  rw [Real.log_rpow (by positivity), Nat.cast_pow, Real.log_pow]
  exact le_of_eq (by ring)

theorem heightOfGlobal (global : Global Shape.Local)
    (x n : ℕ) (hx : 2 ≤ x) (hn : 12 ≤ n)
    (hfull : ∀ p : ℕ, p.Prime → p ∣ (∑ i ∈ Finset.range n, x^i) →
      p^3 ∣ (∑ i ∈ Finset.range n, x^i)) :
    (2/5:ℝ) * Real.log (∑ i ∈ Finset.range n, x^i : ℕ) ≤
      max 9 ((n:ℝ)/3 * Real.log x + 1/16) + 3.002 := by
  let N : ℕ := ∑ i ∈ Finset.range n, x ^ i
  have bigU : 1 < x ^ n := one_lt_pow₀ (by omega : 1 < x) (by omega)
  have dvdT : N ∣ x ^ n - 1 :=
    ⟨x - 1, (geom_sum_mul_of_one_le (by omega : 1 ≤ x) n).symm⟩
  have posN : 0 < N := Nat.pos_of_dvd_of_pos dvdT (by omega)
  have fU : Full 6 (x ^ n) := (Full.pow (by omega : 0 < x) n).mono (by omega)
  have fN : Full 3 N := fun p hp hd =>
    (hp.pow_dvd_iff_le_factorization posN.ne').mp (hfull p hp hd)
  have h := Fiber.onFactor global bigU rfl posN dvdT fU fN
    (le_max_left 9 ((n : ℝ)/3 * log x + 1/16))
    ((archEstimate x n hx hn).trans (le_max_right _ _))
  exact (mul_le_mul_of_nonneg_right (by norm_num : (2/5:ℝ) ≤ 0.40026)
    (Real.log_natCast_nonneg N)).trans
    (h.trans (add_le_add le_rfl Fiber.expense_six))

end RepunitProof

end

namespace RepunitProof

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem height (x n : ℕ) (hx : 2 ≤ x) (hn : 12 ≤ n)
    (hfull : ∀ p : ℕ, p.Prime → p ∣ (∑ i ∈ Finset.range n, x^i) →
      p^3 ∣ (∑ i ∈ Finset.range n, x^i)) :
    (2/5:ℝ) * Real.log (∑ i ∈ Finset.range n, x^i : ℕ) ≤
      max 9 ((n:ℝ)/3 * Real.log x + 1/16) + 3.002 := by
  exact heightOfGlobal (global_of_spectral @Spectral.inequality localBridge) x n hx hn hfull

end RepunitProof
