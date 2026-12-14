import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuMesh
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuWangProducts
import Conjectures.Goldbach.Pascadi2025TwinAndShiftedPrimePairs3Part203.PsCount
import Conjectures.Goldbach.SynthLichtman2023TwfGoldbachUpperBound33907.WuPrefixPieces

section PsBinsThinScope

/-!
SPDX-License-Identifier: Apache-2.0

Adapted from Goldbach-Proofs contributors, tazocin, WuRankBins.lean,
179912877bbcea1146409ff2eb00f3fa9d2e7521.
Import WuMesh directly in place of WuPrefixPolicy.

Rounding a decreasing Rosser tuple up to the endpoints of dyadic
prime bins costs at most any fixed positive tolerance once k is
large enough, uniformly over ranks at most R.
Adapted from Goldbach-Proofs, PortWangSieveS1BaseCountLowerPremise/Termination.lean
and PortWangSieveS2SecondCutoffBaseLower/Products.lean at revision
acd786e73c02e7cfeba4e7cda998230a839c7413.
-/

noncomputable section
namespace WuChen.Mesh
open Finset Filter Dyadic2k.RI WangS1.Split
open WangS1 (bin)
open WangSieve (band band_mem band_info)
open WangS4.Pack (UpperData)
open scoped Classical

structure Suffix (r : ℕ) (v : Fin r → ℝ) (A z : ℝ) (t : Bool) : Prop where
  pos : ∀ i, 0 ≤ v i
  cap : ∀ i, v i ≤ z
  total : mass v (List.finRange r) ≤ A
  square : ∀ j : ℕ, acc v (List.finRange r) j + 2*term v (List.finRange r) j ≤ A
  upper : t = true → UpperData A v (List.finRange r)

variable {k r D : ℕ} {x : Fin r → ℕ} {v : Fin r → ℝ} {z d τ A : ℝ} {t : Bool}

private lemma bin_cap_tol (hk : 0 < k) (hτ : 2 ≤ (k:ℝ)*τ) {p : ℕ} (hp : 0 < p)
    (he : (p:ℝ) ≤ (2^k:ℝ)^z) : bin k p ≤ z+τ/2 := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k:ℝ) := by rw [Real.log_pow]; positivity
  have h := Real.log_le_log (by exact_mod_cast hp) he
  rw [Real.log_rpow (by positivity)] at h
  have hd : Real.log 2 ≤ τ/2 * Real.log (2^k:ℝ) := by
    rw [Real.log_pow, ← mul_assoc]
    exact le_mul_of_one_le_left h2.le (by linarith only [hτ])
  apply le_of_mul_le_mul_right _ hL
  linarith only [bin_log hk hp, h, hd]

private lemma bin_log_tol (hk : 0 < k) (hτ : (r:ℝ)+2 ≤ (k:ℝ)*τ)
    (hp : ∀ i, 0 < x i) (hD : (D:ℝ) ≤ (2^k:ℝ)^d)
    (I : Finset (Fin r)) (j : Fin r) (he : (∏ i ∈ I, x i) * x j ^ 2 < D) :
    (∑ i ∈ I, bin k (x i)) + 2 * bin k (x j) ≤ d + τ := by
  have h2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hL : 0 < Real.log (2^k:ℝ) := by rw [Real.log_pow]; positivity
  have hc : I.card ≤ r := (card_le_univ I).trans_eq (Fintype.card_fin r)
  have hδ : ((I.card:ℝ)+2) * Real.log 2 ≤ τ * Real.log (2^k:ℝ) := by
    have hc' : (I.card:ℝ) ≤ r := by exact_mod_cast hc
    rw [Real.log_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc', hτ]) h2.le
  have hprod : 0 < (∏ i ∈ I, x i)*x j^2 :=
    Nat.mul_pos (prod_pos (fun i _ => hp i)) (pow_pos (hp j) 2)
  have h := Real.log_le_log (by exact_mod_cast hprod :
      (0:ℝ) < (((∏ i ∈ I, x i)*x j^2:ℕ):ℝ)) ((Nat.cast_le.mpr he.le).trans hD)
  rw [Nat.cast_mul, Nat.cast_prod, Nat.cast_pow,
    Real.log_mul (by exact_mod_cast (prod_pos fun i (_ : i ∈ I) => hp i).ne')
      (by have := hp j; positivity),
    Real.log_prod (fun i _ => by exact_mod_cast (hp i).ne'), Real.log_pow, Real.log_rpow
      (by positivity)] at h
  have hh := sum_le_sum fun i (_ : i ∈ I) => bin_log hk (hp i)
  rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul] at hh
  apply le_of_mul_le_mul_right _ hL
  push_cast at h
  linarith only [h, hh, hδ, bin_log hk (hp j)]

private lemma lower_squares (hp : ∀ j, 0 ≤ term v (List.finRange r) j)
    (hm : Antitone (term v (List.finRange r)))
    (hz : 2 * term v (List.finRange r) 0 ≤ A)
    (hc : ∀ i : ℕ, i < r → Odd i →
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ A) (j : ℕ) :
    acc v (List.finRange r) j + 2 * term v (List.finRange r) j ≤ A := by
  induction j with
  | zero => rwa [acc_zero, zero_add]
  | succ j ih =>
    by_cases hj : j + 1 < r
    · by_cases he : Odd (j + 1)
      · linarith only [hc _ hj he, hp (j+1)]
      have ho : Odd j := by rw [Nat.odd_add_one] at he; exact of_not_not he
      rw [acc_succ]
      linarith only [hc j (by omega) ho, hm (Nat.le_succ j)]
    rw [term_out (le_of_not_gt hj), acc_succ]
    linarith only [ih, hp j]

private lemma suffix_of_cubes (hz : 0 ≤ z) (hA : 2*z ≤ A)
    (hp : ∀ i, 0 ≤ v i) (hb : ∀ i, v i ≤ z) (hb' : ∀ i, v i ≤ 9/100)
    (hm : Antitone v)
    (hc : ∀ i : ℕ, i < r → (if t then ¬Even (i+1) else Even (i+1)) →
      acc v (List.finRange r) i + 3 * term v (List.finRange r) i ≤ A) :
    Suffix r v A z t := by
  have hp' (j : ℕ) : 0 ≤ term v (List.finRange r) j := by
    by_cases hj : j < r
    · rw [term_fin hj]; exact hp _
    rw [term_out (le_of_not_gt hj)]
  have hcap {u : ℝ} (hu : 0 ≤ u) (hu' : ∀ i, v i ≤ u) (j : ℕ) :
      term v (List.finRange r) j ≤ u := by
    by_cases hj : j < r
    · rw [term_fin hj]; exact hu' _
    rwa [term_out (le_of_not_gt hj)]
  have hm' : Antitone (term v (List.finRange r)) := by
    intro i j hij
    by_cases hj : j < r
    · rw [term_fin hj, term_fin (hij.trans_lt hj)]
      exact hm hij
    rw [term_out (le_of_not_gt hj)]
    exact hp' i
  cases t with
  | true =>
    have hu : UpperData A v (List.finRange r) :=
      UpperData.of_cube (by linarith only [hz, hA]) hp' (hcap (by norm_num) hb') hm'
        (fun j hj he => hc j hj (by simpa [Nat.even_add_one]))
    exact ⟨hp, hb, hu.total, hu.square, fun _ => hu⟩
  | false =>
    have hs := lower_squares hp' hm' ((mul_le_mul_of_nonneg_left (hcap hz hb 0)
      (by norm_num : (0:ℝ) ≤ 2)).trans hA)
      (fun j hj ho => hc j hj (by simpa [Nat.even_add_one]))
    refine ⟨hp, hb, ?_, hs, fun he => False.elim (Bool.false_ne_true he)⟩
    have hh := hs r
    rw [term_out le_rfl, acc, List.take_of_length_le (by simp)] at hh
    simpa using hh

private lemma suffix_bin (hk : 0 < k) (hτ : (r:ℝ)+2 ≤ (k:ℝ)*τ)
    (hz : 0 < z) (hd : 2*z ≤ d) (hτ' : 0 < τ)
    (hp : ∀ i, 0 < x i) (hb : ∀ i, (x i:ℝ) ≤ (2^k:ℝ)^z)
    (hD : (D:ℝ) ≤ (2^k:ℝ)^d) (ht : tupleRosserCut D t x) :
    Suffix r (fun i => bin k (x i)) (d+τ) (z+τ/2) t := by
  have h2 : 2 ≤ (k:ℝ)*τ := (le_add_of_nonneg_left (Nat.cast_nonneg r)).trans hτ
  refine suffix_of_cubes (by positivity) (by linarith only [hd])
    (fun _ => bin_nonneg _ _) (fun i => bin_cap_tol hk h2 (hp i) (hb i))
    (fun _ => bin_le _ _) ((WangS1.Split.bin_mono k).comp_antitone ht.1.antitone) ?_
  intro i hi hsign
  let j : Fin r := ⟨i, hi⟩
  have hj := ht.2.2 j hsign
  have he : Iic j = initial r (i+1) := by
    ext u
    rw [mem_Iic, mem_initial]
    exact (Nat.lt_succ_iff (m := u.val) (n := i)).symm
  rw [he] at hj
  have hh := bin_log_tol hk hτ hp hD _ _ hj
  rw [← acc_fin (show i+1 ≤ r by omega), acc_succ, term_fin hi] at hh
  rw [term_fin hi]
  change acc _ _ _ + 3 * bin k (x j) ≤ _
  linarith only [hh]

theorem suffix_eventually {η z d τ : ℝ} {t : Bool} (R : ℕ)
    (hη : 0 < η) (hz : 0 < z) (hd : 2*z ≤ d) (hτ : 0 < τ) :
    ∀ᶠ k : ℕ in atTop, ∀ N : ℕ, 2^k ≤ 2*N → N ≤ 2^k →
      ∀ r : ℕ, r ≤ R → ∀ j ∈ boxProfiles (band η z N) (2^k) r ⌊(N:ℝ)^d⌋₊ t,
        Suffix r (fun i => tagWeight k (j i)) (d+τ) (z+τ/2) t := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop
    (((R:ℝ)+2)/τ+η)] with k hk N _ hu r hr j hj
  have hk0 : 0 < k := by
    exact_mod_cast show (0:ℝ) < k from lt_of_lt_of_le (by positivity) hk
  have hkr : (r:ℝ)+2 ≤ (k:ℝ)*τ :=
    (add_le_add_left (Nat.cast_le.mpr hr) _).trans
      ((div_le_iff₀ hτ).mp ((le_add_of_nonneg_right hη.le).trans hk))
  obtain ⟨x,hx,ht⟩ := (mem_filter.mp hj).2
  have hp (i : Fin r) : x i ∈ band η z N :=
    (mem_filter.mp (Fintype.mem_piFinset.mp hx i)).1
  have hu' : (N:ℝ) ≤ (2^k:ℝ) := by exact_mod_cast hu
  have hD : (⌊(N:ℝ)^d⌋₊:ℝ) ≤ (2^k:ℝ)^d :=
    (Nat.floor_le (by positivity)).trans (Real.rpow_le_rpow (by positivity)
      hu' (by linarith only [hz, hd]))
  rw [← WangS4.Pack.weight_eq hx]
  exact suffix_bin hk0 hkr hz hd hτ (fun i => (band_info (hp i)).1.pos)
    (fun i => (band_mem.mp (hp i)).2.2.2.2.trans (Real.rpow_le_rpow (by positivity) hu' hz.le))
    hD ht

end WuChen.Mesh
end

end PsBinsThinScope

section PsPlacementScope

noncomputable section
namespace PS
open WuChen.Mesh
open WangS4.Pack

structure Position (n : ℕ) (xs : List ℕ) (R s : ℝ) : Prop where
  total : (xs.map (top n)).sum + R = D
  sp : 0 ≤ s
  left : s ≤ R
  cap : s ≤ a
  fit : ∀ ν : ℝ, 59/1000 ≤ ν → ν ≤ 3/8 →
    ∃ q r w : List ℕ, xs.Perm (q ++ r ++ w) ∧
      (q.map (top n)).sum ≤ ξ*ν ∧ (r.map (top n)).sum ≤ ξ*(3/8-ν) ∧
      (w.map (top n)).sum = a-s

def Packed {ι : Type} (v : ι → ℝ) (l : List ι) (ν : ℝ) : Prop :=
  ∃ (τ : ℝ) (q r w : List ι), 0 ≤ τ ∧ τ ≤ a ∧ l.Perm (q ++ r ++ w) ∧
    (q.map v).sum ≤ ξ*ν + 0.000012 ∧
    (r.map v).sum ≤ ξ*(3/8-ν) + τ/2 ∧
    (w.map v).sum ≤ a-τ + 0.000075

def Allows (n : ℕ) (xs : List ℕ) (d z : ℝ) (t : Bool) : Prop :=
  ∀ (r : ℕ) (v : Fin r → ℝ), Suffix r v (d+1/100000) (z+(1/100000)/2) t →
    ∀ ν : ℝ, 59/1000 ≤ ν → ν ≤ 3/8 →
      Packed (Sum.elim (top n) v) (xs.map Sum.inl ++ (List.finRange r).map Sum.inr) ν

structure Primes {ι : Type} (P : Finset ℕ) (k : ℕ) (v : ι → ℝ) (g : ι → ArithmeticFunction ℂ) : Prop where
  bounded : ∀ i n, ‖g i n‖ ≤ 1
  size : ∀ i, Length k (v i) (g i)
  prime : ∀ i n, g i n ≠ 0 → n.Prime ∧ n ∉ P

end PS
end

end PsPlacementScope

section PsLockScope

noncomputable section
namespace PS
open WuChen.Mesh
open WangS1.Split (Room mass room_of_prefix)

private theorem lock_shuffle {α : Type} (q r w l k : List α) :
    (q ++ r ++ w ++ (l ++ k)).Perm (q ++ l ++ (r ++ k) ++ w) := by
  have a₁ : (w ++ (l ++ k)).Perm ((l ++ k) ++ w) := List.perm_append_comm
  have a₂ : (r ++ l).Perm (l ++ r) := List.perm_append_comm
  have h₁ := (a₁.append_left r).append_left q
  have h₂ := (a₂.append_right (k ++ w)).append_left q
  simp only [List.append_assoc] at h₁ h₂ ⊢
  exact h₁.trans h₂

private theorem lock_room {n r : ℕ} {v : Fin r → ℝ} {A : ℝ} {ys : List (Fin r)}
    (h : Room v A ys) : Room (Sum.elim (top n) v) A (ys.map Sum.inr) := by
  induction ys generalizing A with
  | nil => trivial
  | cons y ys ih =>
    rw [Room] at h
    rw [List.map_cons, Room]
    exact ⟨h.1, ih h.2⟩

theorem Position.lock {n i : ℕ} {xs : List ℕ} {R s d z : ℝ}
    (p : Position n xs R s) (hd : d = R - top n i - s/2)
    (hfit : top n i ≤ d) (t : Bool) : Allows n (xs ++ [i]) d z t := by
  intro m v h ν hν hν'
  obtain ⟨q, r, w, e, hq, hr, hw⟩ := p.fit ν hν hν'
  let A := ξ*ν + 0.000012 - (q.map (top n)).sum
  let B := ξ*(3/8-ν) + s/2 - (r.map (top n)).sum
  let u : ℕ ⊕ Fin m → ℝ := Sum.elim (top n) v
  have ha : 0 ≤ A := by dsimp [A]; linarith only [hq]
  have hb : 0 ≤ B := by dsimp [B]; linarith only [hr, p.sp]
  have budget : A + B = d + top n i + 0.000012 := by
    have e' := (e.map (top n)).sum_eq
    simp only [List.map_append, List.sum_append] at e'
    have hD : ξ * (3/8) + a = D := by norm_num [ξ, a, D]
    dsimp [A, B]
    linarith only [e', p.total, hw, hD, hd]
  have hroom : Room u (A+B) (Sum.inl i :: (List.finRange m).map Sum.inr) := by
    rw [Room]
    refine ⟨?_, (lock_room (n := n) (room_of_prefix h.square)).mono ?_⟩
    · change 2 * top n i ≤ A + B
      linarith only [budget, hfit]
    · change d + 1/100000 ≤ A + B - top n i
      linarith only [budget]
  obtain ⟨l, k, e', hl, hk⟩ := hroom.pack ha hb
  let f : ℕ → ℕ ⊕ Fin m := Sum.inl
  have hm (ys : List ℕ) : mass u (ys.map f) = (ys.map (top n)).sum := by
    simp [mass, u, f, Function.comp_def]
  refine ⟨s, q.map f ++ l, r.map f ++ k, w.map f, p.sp, p.cap, ?_, ?_, ?_, ?_⟩
  · apply List.Perm.trans _ (lock_shuffle (q.map f) (r.map f) (w.map f) l k)
    simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append, f] using (e.map f).append e'
  · change mass u (q.map f ++ l) ≤ _
    rw [WangS1.Split.mass_append, hm]
    exact add_le_of_le_sub_left hl
  · change mass u (r.map f ++ k) ≤ _
    rw [WangS1.Split.mass_append, hm]
    exact add_le_of_le_sub_left hk
  · change mass u (w.map f) ≤ _
    rw [hm, hw]
    linarith

end PS
end

end PsLockScope

section PsPositionScope

/-!
SPDX-License-Identifier: Apache-2.0

The small-suffix induction adapts WuRankMove.lean and WuRankLeaves.lean,
Goldbach-Proofs contributors, tazocin, 179912877bbcea1146409ff2eb00f3fa9d2e7521.
Use the rescaled three-column capacities and charge the extra copy
of each small factor to the slack in the last column.
-/

noncomputable section
namespace PS
open WuChen.Mesh
open WangS1.Split (Room room_of_prefix)

private theorem addFirst {ι : Type} {xs q r w : List ι} (p : xs.Perm (q ++ r ++ w))
    (i : ι) : (xs ++ [i]).Perm ((i :: q) ++ r ++ w) :=
  List.perm_append_comm.trans (p.cons i)

private theorem addSecond {ι : Type} {xs q r w : List ι} (p : xs.Perm (q ++ r ++ w))
    (i : ι) : (xs ++ [i]).Perm (q ++ (i :: r) ++ w) := by
  rw [List.append_assoc] at p ⊢
  exact (List.perm_append_comm.trans (p.cons i)).trans List.perm_middle.symm

private theorem addThird {ι : Type} {xs q r w : List ι} (p : xs.Perm (q ++ r ++ w))
    (i : ι) : (xs ++ [i]).Perm (q ++ r ++ (i :: w)) :=
  (List.perm_append_comm.trans (p.cons i)).trans List.perm_middle.symm

private theorem totalColumns {ι : Type} {xs q r w : List ι}
    (p : xs.Perm (q ++ r ++ w)) (v : ι → ℝ) :
    (xs.map v).sum = (q.map v).sum + (r.map v).sum + (w.map v).sum := by
  simpa only [List.map_append,List.sum_append] using (p.map v).sum_eq

private theorem capacities (ν : ℝ) : ξ*ν + ξ*(3/8-ν) + a = D := by
  unfold ξ a D
  ring

theorem Position.empty (n : ℕ) : Position n [] D a := by
  refine ⟨by simp, by norm_num [a], by norm_num [a,D], le_rfl, ?_⟩
  intro ν hl hu
  refine ⟨[],[],[],.refl _,?_,?_,by simp⟩
  · simp only [List.map_nil,List.sum_nil]
    exact mul_nonneg (by norm_num [ξ]) (by linarith only [hl])
  · simp only [List.map_nil,List.sum_nil]
    exact mul_nonneg (by norm_num [ξ]) (sub_nonneg.mpr hu)

theorem Position.putS {n i : ℕ} {xs : List ℕ} {R s : ℝ}
    (p : Position n xs R s) (hi : top n i ≤ s) :
    Position n (xs ++ [i]) (R-top n i) (s-top n i) := by
  refine ⟨?_,sub_nonneg.mpr hi,sub_le_sub p.left le_rfl,?_,?_⟩
  · simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    linarith only [p.total]
  · exact (sub_le_self _ (top_nonneg n i)).trans p.cap
  intro ν hl hu
  obtain ⟨q,r,w,hp,hq,hr,hw⟩ := p.fit ν hl hu
  refine ⟨q,r,i::w,addThird hp i,hq,hr,?_⟩
  rw [List.map_cons,List.sum_cons,hw]
  ring

theorem Position.putB {n i : ℕ} {xs : List ℕ} {R s : ℝ}
    (p : Position n xs R s) (hi : 2 * top n i ≤ R-s) :
    Position n (xs ++ [i]) (R-top n i) s := by
  refine ⟨?_,p.sp,?_,p.cap,?_⟩
  · simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton]
    linarith only [p.total]
  · linarith only [hi,top_nonneg n i]
  intro ν hl hu
  obtain ⟨q,r,w,hp,hq,hr,hw⟩ := p.fit ν hl hu
  have hh : ξ*ν - (q.map (top n)).sum + (ξ*(3/8-ν) - (r.map (top n)).sum) = R-s := by
    linarith only [totalColumns hp (top n),p.total,hw,capacities ν]
  rcases le_total (ξ*ν - (q.map (top n)).sum) (ξ*(3/8-ν) - (r.map (top n)).sum) with hq'|hr'
  · refine ⟨q,i::r,w,addSecond hp i,hq,?_,hw⟩
    rw [List.map_cons,List.sum_cons]
    linarith only [hh,hi,hq']
  · refine ⟨i::q,r,w,addFirst hp i,?_,hr,hw⟩
    rw [List.map_cons,List.sum_cons]
    linarith only [hh,hi,hr']

theorem Position.swap {n i j : ℕ} {R s : ℝ} (p : Position n [i,j] R s) :
    Position n [j,i] R s := by
  have he := List.Perm.swap i j []
  refine ⟨by rw [(he.map (top n)).sum_eq]; exact p.total,p.sp,p.left,p.cap,?_⟩
  intro ν hl hu
  obtain ⟨q,r,w,hp,hq,hr,hw⟩ := p.fit ν hl hu
  exact ⟨q,r,w,he.trans hp,hq,hr,hw⟩

/-- No transfer of capacity is needed for ordinary suffixes. -/
private def Placed {ι : Type} (v : ι → ℝ) (xs : List ι) (ν : ℝ) : Prop :=
  ∃ q r w : List ι, xs.Perm (q ++ r ++ w) ∧
    (q.map v).sum ≤ ξ*ν ∧ (r.map v).sum ≤ ξ*(3/8-ν) ∧
    (w.map v).sum ≤ a + 0.000075

private theorem Placed.step {ι : Type} {v : ι → ℝ} {xs : List ι} {ν : ℝ} {i : ι}
    (p : Placed v xs ν) (hi : (xs.map v).sum + 3*v i ≤ D+0.000075) :
    Placed v (xs ++ [i]) ν := by
  obtain ⟨q,r,w,hp,hq,hr,hw⟩ := p
  by_cases hq' : v i + (q.map v).sum ≤ ξ*ν
  · exact ⟨i::q,r,w,addFirst hp i,by simpa only [List.map_cons,List.sum_cons] using hq',hr,hw⟩
  by_cases hr' : v i + (r.map v).sum ≤ ξ*(3/8-ν)
  · exact ⟨q,i::r,w,addSecond hp i,hq,by simpa only [List.map_cons,List.sum_cons] using hr',hw⟩
  refine ⟨q,r,i::w,addThird hp i,hq,hr,?_⟩
  rw [List.map_cons,List.sum_cons]
  linarith only [totalColumns hp v,capacities ν,hi,hq',hr']

private theorem fill {ι : Type} {n : ℕ} {v : ι → ℝ} {A ν : ℝ}
    {xs : List (ℕ ⊕ ι)} {ys : List ι}
    (p : Placed (Sum.elim (top n) v) xs ν) (hr : Room v A ys)
    (hA : (xs.map (Sum.elim (top n) v)).sum + A ≤ D+1/100000)
    (hc : ∀ i, v i ≤ h+(1/100000)/2) :
    Packed (Sum.elim (top n) v) (xs ++ ys.map Sum.inr) ν := by
  induction ys generalizing xs A with
  | nil =>
    obtain ⟨q,r,w,hp,hq,hr,hw⟩ := p
    rw [List.map_nil,List.append_nil]
    exact ⟨0,q,r,w,le_rfl,by norm_num [a],hp,by linarith only [hq],
      by simpa using hr,by simpa using hw⟩
  | cons i ys ih =>
    rw [Room] at hr
    have hi := hc i
    unfold h at hi
    have h3 : (xs.map (Sum.elim (top n) v)).sum + 3*v i ≤ D+0.000075 := by
      linarith only [hi,hr.1,hA]
    have hp := p.step (i := Sum.inr i) h3
    rw [List.map_cons,← List.singleton_append,← List.append_assoc]
    refine ih hp hr.2 ?_
    simp only [List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      Sum.elim_inr]
    linarith only [hA]

theorem Position.ordinary {n : ℕ} {xs : List ℕ} {R s : ℝ} (p : Position n xs R s)
    {z : ℝ} (hz : z ≤ h) (t : Bool) : Allows n xs R z t := by
  intro m v hv ν hl hu
  let u := Sum.elim (top n) v
  have he : u ∘ Sum.inl = top n := rfl
  have hp : Placed u (xs.map Sum.inl) ν := by
    obtain ⟨q,r,w,hw,hq,hr,hs⟩ := p.fit ν hl hu
    refine ⟨q.map Sum.inl,r.map Sum.inl,w.map Sum.inl,?_,?_,?_,?_⟩
    · simpa only [List.map_append] using hw.map (Sum.inl : ℕ → ℕ ⊕ Fin m)
    · rwa [List.map_map,he]
    · rwa [List.map_map,he]
    · rw [List.map_map,he,hs]
      linarith only [p.sp]
  refine fill hp (room_of_prefix hv.square) ?_ (fun i => (hv.cap i).trans (by linarith only [hz]))
  change ((xs.map Sum.inl).map u).sum + (R+1/100000) ≤ _
  rw [List.map_map,he,← add_assoc,p.total]

end PS
end

end PsPositionScope
