import Mathlib

/- A block with a one-vote majority gives a predecessor y-2^i whose
majority word differs just at that block. Thus each such block independently
excludes one choice of label if y is uncovered. Sum the resulting product
bound over binary words, using the middle binomial coefficient. -/

namespace MajorityCover
open Finset
noncomputable section

private def bits (B y j : ℕ) :=
  (range B).filter fun i => y.testBit (j*B+i) = true

private def word (B m y : ℕ) (j : Fin m) : Bool :=
  decide (B < 2*(bits B y j.val).card)

private def active (B m y : ℕ) :=
  univ.filter fun j : Fin m => (bits B y j.val).card = B/2+1

private def weight (B : ℕ) (u : Finset ℕ) : ℝ :=
  if u.card = B/2+1 then 72/73 else 1

private lemma wt_nn (B : ℕ) (u : Finset ℕ) : 0 ≤ weight B u := by
  unfold weight; split <;> norm_num

private lemma clear_bit (y i : ℕ) (hy : y.testBit i = true) :
    ∃ x : ℕ, x+2^i = y ∧ ∀ k, x.testBit k = true ↔ y.testBit k = true ∧ i ≠ k := by
  let q := y/2^(i+1)
  let t := y % 2^(i+1)
  have ht : t < 2^(i+1) := Nat.mod_lt _ (by positivity)
  have hti : t.testBit i = true := by simp [t,hy]
  have hge := Nat.ge_two_pow_of_testBit hti
  have hlow : t-2^i < 2^i := by rw [pow_succ] at ht; omega
  have hyq : 2^(i+1)*q+t = y := Nat.div_add_mod _ _
  refine ⟨2^(i+1)*q+(t-2^i),by omega,?_⟩
  intro k
  rw [Nat.testBit_two_pow_mul_add q (show t-2^i < 2^(i+1) by omega),
    ← hyq, Nat.testBit_two_pow_mul_add q ht]
  rcases lt_trichotomy k i with h|h|h
  · have hp := Nat.testBit_two_pow_add_gt h (t-2^i)
    rw [Nat.add_sub_of_le hge] at hp
    simp [show k < i+1 by omega, hp, ne_of_gt h]
  · subst k; simp [Nat.testBit_lt_two_pow hlow]
  · simp [show ¬ k < i+1 by omega, ne_of_lt h]

private lemma diff_index {j k i l B : ℕ} (hne : j ≠ k) (hi : i < B) (hl : l < B) :
    j*B+i ≠ k*B+l := by
  rcases lt_or_gt_of_ne hne with h|h
  · have := Nat.mul_le_mul_right B h
    rw [Nat.succ_mul] at this
    omega
  · have := Nat.mul_le_mul_right B h
    rw [Nat.succ_mul] at this
    omega

private lemma predecessor (M B m y : ℕ) (hm : m*B ≤ M) (j : Fin m) (hj : j ∈ active B m y) :
    ∃ x : ℕ, (∃ i < M, x+2^i = y) ∧ word B m x j = false ∧
      ∀ k : Fin m, j ≠ k → word B m x k = word B m y k := by
  have hcount := (mem_filter.mp hj).2
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < (bits B y j.val).card by omega)
  obtain ⟨hi', hi''⟩ := mem_filter.mp hi
  have hiB := mem_range.mp hi'
  obtain ⟨x,hx,hxb⟩ := clear_bit _ _ hi''
  have hlt : j.val*B+i < M := by
    have hh := (Nat.mul_le_mul_right B j.isLt).trans hm
    rw [Nat.succ_mul] at hh
    omega
  refine ⟨x, ⟨_,hlt,hx⟩,?_,?_⟩
  · have he : bits B x j.val = (bits B y j.val).erase i := by
      ext l
      simp only [bits, mem_filter, hxb, mem_erase]
      grind
    unfold word
    rw [he, card_erase_of_mem hi]
    exact decide_eq_false (by omega)
  · intro k hk
    have he : bits B x k.val = bits B y k.val := by
      ext l
      simp only [bits, mem_filter, hxb]
      exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,
        diff_index (fun e => hk (Fin.ext e)) hiB (mem_range.mp h.1)⟩⟩
    unfold word
    rw [he]


private lemma avoid {α ι : Type} [Fintype α] [DecidableEq α] (S : Finset ι)
    (g : ι → α) (h : ι → Fin 73) (hg : Set.InjOn g S)
    (W : Finset (α → Fin 73)) (hw : ∀ τ ∈ W, ∀ j ∈ S, τ (g j) ≠ h j) :
    (W.card : ℝ) ≤ ((univ : Finset (α → Fin 73)).card:ℝ) * (72/73)^S.card := by
  classical
  let U := S.image g
  let F := fun a : α => univ.filter fun k : Fin 73 => ∀ j ∈ S, g j = a → k ≠ h j
  have hsub : W ⊆ Fintype.piFinset F := by
    intro τ hτ
    apply Fintype.mem_piFinset.mpr
    intro a
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rintro j hj rfl
    exact hw τ hτ j hj
  have hcard (a : α) : ((F a).card:ℝ) ≤ 73*(if a ∈ U then 72/73 else 1) := by
    split
    · rename_i ha
      obtain ⟨j, hj, rfl⟩ := mem_image.mp ha
      have hs : F (g j) ⊆ univ.erase (h j) := by
        intro x hx
        exact mem_erase.mpr ⟨(mem_filter.mp hx).2 j hj rfl, mem_univ _⟩
      have hh := card_le_card hs
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hh
      norm_num at hh ⊢
      exact_mod_cast hh
    · have hh := card_le_univ (F a)
      rw [Fintype.card_fin] at hh
      rw [mul_one]
      exact_mod_cast hh
  calc
    _ ≤ ((Fintype.piFinset F).card:ℝ) := by exact_mod_cast card_le_card hsub
    _ = ∏ a, ((F a).card:ℝ) := by rw [Fintype.card_piFinset, Nat.cast_prod]
    _ ≤ ∏ a : α, (73:ℝ)*(if a ∈ U then 72/73 else 1) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun a _ => hcard a)
    _ = _ := by
      rw [prod_mul_distrib, prod_const, prod_ite_mem, univ_inter, prod_const]
      have hU : U.card = S.card := card_image_of_injOn hg
      simp [hU]


private lemma misses (M B m y : ℕ) (hm : m*B ≤ M) (hB : B = 2*(B/2)+1)
    (n : ℕ → ℕ) (W : Finset ((Fin m → Bool) → Fin 73))
    (hw : ∀ τ ∈ W, ∀ x i : ℕ, i < M → x+2^i = y →
      (n x + 73 - (τ (word B m x)).val) % 73 ≠ 1) :
    (W.card : ℝ) ≤ ((univ : Finset ((Fin m → Bool) → Fin 73)).card : ℝ) *
      ∏ j : Fin m, weight B (bits B y j.val) := by
  choose! x hx h0 h1 using predecessor M B m y hm
  let h := fun j => (⟨(n (x j) + 72) % 73, Nat.mod_lt _ (by decide)⟩ : Fin 73)
  let g := fun j => word B m (x j)
  have hg : Set.InjOn g (active B m y) := by
    intro j hj k hk eq
    by_contra hne
    have ha : word B m y k = true := by
      have hk' := (mem_filter.mp hk).2
      exact decide_eq_true (by omega)
    have he : word B m (x j) k = word B m (x k) k := congrFun eq k
    rw [h0 k hk, h1 j hj k hne, ha] at he
    contradiction
  have hw' : ∀ τ ∈ W, ∀ j ∈ active B m y, τ (g j) ≠ h j := by
    intro τ hτ j hj he
    obtain ⟨i,hi,hi'⟩ := hx j hj
    apply hw τ hτ (x j) i hi hi'
    change (n (x j) + 73 - (τ (g j)).val) % 73 = 1
    rw [he]
    change (n (x j) + 73 - (n (x j) + 72) % 73) % 73 = 1
    omega
  unfold weight
  rw [← prod_filter,prod_const]
  exact avoid _ g h hg W hw'

private lemma bits_sum (M B m : ℕ) (hm : m*B ≤ M) (hB : 0 < B) :
    (∑ y ∈ range (2^M), ∏ j : Fin m, weight B (bits B y j.val)) ≤
    (2:ℝ)^(M-m*B)*(∑ u ∈ (range B).powerset, weight B u)^m := by
  let F := fun y : ℕ => (y / 2^(m*B), fun j : Fin m => bits B y j.val)
  let T := range (2^(M-m*B)) ×ˢ Fintype.piFinset (fun _ : Fin m => (range B).powerset)
  let V := fun p : ℕ × (Fin m → Finset ℕ) => ∏ j, weight B (p.2 j)
  have hi : Function.Injective F := by
    intro x y he
    have hq : x / 2^(m*B) = y / 2^(m*B) := congrArg Prod.fst he
    have hs (j : Fin m) : bits B x j.val = bits B y j.val :=
      congrFun (congrArg Prod.snd he) j
    apply Nat.eq_of_testBit_eq
    intro i
    rcases lt_or_ge i (m*B) with h|h
    · have hj := (Nat.div_lt_iff_lt_mul hB).mpr h
      have ht := hs ⟨i/B,hj⟩
      have heq : (i/B)*B + i % B = i := by rw [mul_comm, Nat.div_add_mod]
      have hz : i % B ∈ bits B x (i/B) ↔ i % B ∈ bits B y (i/B) := by rw [ht]
      simp only [bits, mem_filter, mem_range, Nat.mod_lt i hB, true_and, heq] at hz
      exact Bool.eq_iff_iff.mpr hz
    · have hz := congrArg (fun a : ℕ => a.testBit (i-m*B)) hq
      simpa only [Nat.testBit_div_two_pow, Nat.sub_add_cancel h] using hz
  have hs : (range (2^M)).image F ⊆ T := by
    intro p hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hp
    apply mem_product.mpr
    constructor
    · apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (2:ℕ)^(m*B))).mpr
      rw [← pow_add,Nat.sub_add_cancel hm]
      exact mem_range.mp hy
    · exact Fintype.mem_piFinset.mpr fun _ => mem_powerset.mpr (filter_subset _ _)
  calc
    _ = ∑ p ∈ (range (2^M)).image F, V p := (sum_image hi.injOn).symm
    _ ≤ ∑ p ∈ T, V p := sum_le_sum_of_subset_of_nonneg hs fun p _ _ =>
      prod_nonneg fun _ _ => wt_nn _ _
    _ = _ := by
      unfold T V
      rw [sum_product]
      dsimp only
      rw [sum_const, nsmul_eq_mul, card_range, Nat.cast_pow, Nat.cast_ofNat,
        ← sum_pow']

private lemma weight_sum (B : ℕ) (hB : B = 2*(B/2)+1) :
    (1 + 1/(73*((B:ℝ)+1))) * (∑ u ∈ (range B).powerset, weight B u) ≤ (2:ℝ)^B := by
  let P := (range B).powerset
  let k := B/2+1
  have hmax : 2^B ≤ (B+1)*B.choose k := by
    have hk : B.choose k = B.choose (B/2) := by
      rw [Nat.choose_symm (show k ≤ B by unfold k; omega) |>.symm,
        show B-k = B/2 by unfold k; omega]
    rw [hk, ← Nat.sum_range_choose]
    calc
      _ ≤ ∑ _ ∈ range (B+1), B.choose (B/2) := sum_le_sum fun i _ => Nat.choose_le_middle _ _
      _ = _ := by rw [sum_const, smul_eq_mul, card_range]
  have hp : P.filter (fun u => u.card = k) = (range B).powersetCard k := by
    ext u
    simp [P]
  let W := ∑ u ∈ P, weight B u
  have he : W = 2^B - (B.choose k:ℝ)/73 := by
    have ew (u : Finset ℕ) : weight B u = 1 - (if u.card = k then 1/73 else 0) := by
      unfold weight k; split <;> norm_num
    unfold W
    simp_rw [ew]
    rw [sum_sub_distrib, ← sum_filter, hp, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
      card_powersetCard, card_range, show P.card = 2^B by simp [P]]
    push_cast
    ring
  have hm : (2:ℝ)^B ≤ ((B:ℝ)+1)*B.choose k := by exact_mod_cast hmax
  change (1 + 1/(73*((B:ℝ)+1)))*W ≤ _
  rw [he]
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) (B.choose k)]

private lemma bit_total (M B m : ℕ) (hm : m*B ≤ M) (hB : B = 2*(B/2)+1)
    (ε : ℝ) (he : 73*((B:ℝ)+1) < ε^2*m) :
    (∑ y ∈ range (2^M), ∏ j : Fin m, weight B (bits B y j.val)) < ε^2*(2:ℝ)^M := by
  let W := ∑ u ∈ (range B).powerset, weight B u
  have hW : 0 ≤ W := sum_nonneg fun _ _ => wt_nn _ _
  let t := 1/(73*((B:ℝ)+1))
  have ht : 0 < t := by unfold t; positivity
  have hm' : 1 < ε^2*(1+t)^m := by
    have hmt : 1 < ε^2*((m:ℝ)*t) := by
      unfold t; field_simp; exact he
    exact hmt.trans_le (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left zero_le_one).trans (one_add_mul_le_pow (by linarith) _)) (sq_nonneg ε))
  have hwp : (1+t)^m*W^m ≤ (2:ℝ)^(m*B) := by
    rw [← mul_pow, mul_comm m B, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (weight_sum B hB) _
  apply lt_of_le_of_lt (bits_sum M B m hm (by omega))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (1+t)^m by positivity)
  calc
    _ = 2^(M-m*B)*((1+t)^m*W^m) := by unfold W; ring
    _ ≤ 2^(M-m*B)*(2:ℝ)^(m*B) := mul_le_mul_of_nonneg_left hwp (by positivity)
    _ = (2:ℝ)^M := by rw [← pow_add, Nat.sub_add_cancel hm]
    _ < ε^2*(1+t)^m*2^M := by simpa using mul_lt_mul_of_pos_right hm' (by positivity : 0 < (2:ℝ)^M)
    _ = _ := by ring

private lemma double_count {α : Type} (G : Finset ℕ) (Ω : Finset α) (T : α → Finset ℕ)
    (hΩ : Ω.Nonempty) (hG : G.Nonempty) (ε : ℝ) (he : 0 < ε)
    (p : ℕ → ℝ)
    (hs : (∑ y ∈ G, p y) < ε^2*G.card)
    (hw : ∀ y ∈ G, ((Ω.filter fun τ => y ∉ T τ).card:ℝ) ≤ Ω.card*p y) :
    ((Ω.filter fun τ => ((T τ).card:ℝ) ≤ (1-ε)*G.card).card:ℝ) < ε*Ω.card := by
  let A := Ω.filter fun τ => ((T τ).card:ℝ) ≤ (1-ε)*G.card
  have hd : (∑ τ ∈ Ω, ((G \ T τ).card:ℝ)) = ∑ y ∈ G, ((Ω.filter fun τ => y ∉ T τ).card:ℝ) := by
    have hdiff (τ : α) : G \ T τ = G.filter fun y => y ∉ T τ := by ext; simp
    simp_rw [hdiff, card_filter, Nat.cast_sum]
    rw [sum_comm]
  have hp : 0 < (G.card:ℝ) := by exact_mod_cast card_pos.mpr hG
  have hq : 0 < (Ω.card:ℝ) := by exact_mod_cast card_pos.mpr hΩ
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ ε*G.card by positivity)
  calc
    _ = ∑ _ ∈ A, ε*G.card := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ τ ∈ A, ((G \ T τ).card:ℝ) := by
      apply sum_le_sum
      intro τ hτ
      have ht := (mem_filter.mp hτ).2
      have hb : (G.card:ℝ) ≤ (G \ T τ).card + ((T τ).card:ℝ) := by
        exact_mod_cast (show G.card ≤ (G \ T τ).card + (T τ).card by
          have := le_card_sdiff (T τ) G; omega)
      linarith
    _ ≤ ∑ τ ∈ Ω, ((G \ T τ).card:ℝ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    _ = _ := hd
    _ ≤ ∑ y ∈ G, (Ω.card:ℝ) * p y := sum_le_sum hw
    _ = (Ω.card:ℝ) * ∑ y ∈ G, p y := (mul_sum _ _ _).symm
    _ < (Ω.card:ℝ) * (ε^2*G.card) := mul_lt_mul_of_pos_left hs hq
    _ = _ := by ring


private lemma growth (K M : ℕ) (hm : 162*K^2+2 ≤ M) :
    let N : ℕ := 4*2^M
    let B := 2*((⌊(Real.log N)^((1:ℝ)/10)⌋₊ - 1)/2)+1
    K*(B+1) ≤ M/B := by
  intro N B
  let u := (Real.log N)^((1:ℝ)/10)
  let v := ⌊u⌋₊
  have hN : (1:ℝ) ≤ N := by
    exact_mod_cast (show 1 ≤ N by change 0 < 4*2^M; positivity)
  have hl := Real.log_nonneg hN
  have hu : u^10 = Real.log N := by
    unfold u
    rw [one_div]
    simpa using Real.rpow_inv_natCast_pow hl (show (10:ℕ) ≠ 0 by decide)
  have hv : v^10 ≤ 2*M := by
    have hlog : Real.log N ≤ 2*(M:ℝ) := by
      have hn : (N:ℝ) = 2^(M+2) := by unfold N; push_cast; ring
      have hM : (2:ℝ) ≤ M := by exact_mod_cast (show 2 ≤ M by omega)
      rw [hn,Real.log_pow]
      push_cast
      nlinarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hup : (v:ℝ)^10 ≤ u^10 :=
      pow_le_pow_left₀ (by positivity) (Nat.floor_le (by unfold u; positivity)) _
    rw [hu] at hup
    exact_mod_cast hup.trans hlog
  have hB : 0 < B ∧ B+1 ≤ v+2 := by change 0 < 2*((v-1)/2)+1 ∧ 2*((v-1)/2)+1+1 ≤ v+2; omega
  have hh : (B+1)^4 ≤ 162*M := by
    rcases v.eq_zero_or_pos with h|h
    · have hz := Nat.pow_le_pow_left (show B+1 ≤ 2 by omega) 4
      omega
    calc
      _ ≤ (3*v)^4 := Nat.pow_le_pow_left (by omega) _
      _ = 81*v^4 := by ring
      _ ≤ 81*v^10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h (by decide))
      _ ≤ _ := by omega
  have hs : K*(B+1)^2 ≤ M := by
    have ht : (K*(B+1)^2)^2 ≤ M^2 := calc
      _ = K^2*(B+1)^4 := by ring
      _ ≤ K^2*(162*M) := Nat.mul_le_mul_left _ hh
      _ = 162*K^2*M := by ring
      _ ≤ _ := by rw [sq M]; exact Nat.mul_le_mul_right M (by omega)
    nlinarith
  apply (Nat.le_div_iff_mul_le hB.1).mpr
  exact (Nat.mul_le_mul_left (K*(B+1)) (Nat.le_succ B)).trans (by rw [mul_assoc, ← sq]; exact hs)

end
end MajorityCover


open Finset MajorityCover in
theorem Conjectures.TriangleLogSaving.Lc2 : (
open scoped Classical in
∀ ε : ℝ, 0 < ε → ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ M : ℕ, m₀ ≤ M →
let H : ℕ := 2^M
let N := 4*H
let G := Finset.range H
let n := fun x : ℕ => N/2+2*x+1
let D := (Finset.range M).image (fun i => 2^i : ℕ → ℕ)
let T := fun B : Finset ℕ => (B.biUnion fun x => D.image (fun d => x+d)) ∩ G
let B := 2*((⌊(Real.log N)^((1:ℝ)/10)⌋₊ - 1)/2)+1
let m := M/B
let tag := fun (x : ℕ) (j : Fin m) =>
 decide (B < 2*((Finset.range B).filter fun i => x.testBit (j.val*B+i) = true).card)
let Ω := (Finset.univ : Finset ((Fin m → Bool) → Fin 73))
let S := fun τ : (Fin m → Bool) → Fin 73 => G.filter fun x =>
 (n x + 73 - (τ (tag x)).val) % 73 ∈ ({1,3,5} : Finset ℕ)
let bad := Ω.filter fun τ => ((T (S τ)).card:ℝ) ≤ (1-ε)*H
(bad.card:ℝ) < ε*Ω.card
) := by
  intro ε hε
  obtain ⟨K,hK⟩ := exists_nat_gt (73 / ε^2)
  refine ⟨162*K^2+2, by omega, ?_⟩
  intro M hM H N G n D T B m tag Ω S bad
  have hB : B = 2*(B/2)+1 := by unfold B; omega
  have hm : m*B ≤ M := Nat.div_mul_le_self _ _
  have hk : K*(B+1) ≤ m := growth K M hM
  have he : 73*((B:ℝ)+1) < ε^2*m := by
    have hK' : 73 < (K:ℝ)*ε^2 := (div_lt_iff₀ (by positivity : 0 < ε^2)).mp hK
    have hh : (K:ℝ)*(B+1) ≤ m := by exact_mod_cast hk
    calc
      _ < (K:ℝ)*ε^2*(B+1) := mul_lt_mul_of_pos_right hK' (by positivity)
      _ = ε^2*(K*(B+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  let p := fun y => ∏ j : Fin m, weight B (bits B y j.val)
  have hG : G.card = H := card_range _
  have hg : G.Nonempty := card_pos.mp (by rw [hG]; unfold H; positivity)
  have hs : (∑ y ∈ G, p y) < ε^2*G.card := by
    rw [hG]
    unfold H
    push_cast
    exact bit_total M B m hm hB ε he
  have hw : ∀ y ∈ G, ((Ω.filter fun τ => y ∉ T (S τ)).card:ℝ) ≤ Ω.card*p y := by
    intro y hy
    apply misses M B m y hm hB n
    intro τ hτ x i hi hxy hmod
    apply (mem_filter.mp hτ).2
    have hx : x ∈ G := mem_range.mpr (lt_of_le_of_lt
      (show x ≤ y by rw [← hxy]; exact Nat.le_add_right _ _) (mem_range.mp hy))
    have hx' : x ∈ S τ := by
      apply mem_filter.mpr
      exact ⟨hx,mem_insert.mpr (Or.inl hmod)⟩
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨x,hx',mem_image.mpr
      ⟨2^i,mem_image.mpr ⟨i,mem_range.mpr hi,rfl⟩,hxy⟩⟩,hy⟩
  have hb := double_count G Ω (fun τ => T (S τ)) univ_nonempty hg ε hε p hs hw
  rw [hG] at hb
  exact hb
