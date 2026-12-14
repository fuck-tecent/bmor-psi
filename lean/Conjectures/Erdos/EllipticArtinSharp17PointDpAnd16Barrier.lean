import Mathlib

namespace Artin190
open Finset

def A := fun s : ℕ => ((s : ℚ)^2 - 1) * ((s : ℚ)^2 - s)
def c := fun s : ℕ => (s : ℚ)^3 - 2*s - 1
def loss := fun s d : ℕ =>
  (Finset.Icc 1 d).sum fun j =>
    (-1 : ℚ)^(j+1) * (Nat.choose d j : ℚ) / (s : ℚ)^(min j 6)
def q := fun s d : ℕ => 1 - 1 / A s - c s / A s * loss s d
def w := fun s d i : ℕ =>
  if i ≤ 5 ∧ i ≤ d then
    (Finset.range (min (d-i) (5-i) + 1)).sum fun j =>
      (-1 : ℤ)^j * (Nat.choose (d-i) j : ℤ) * ((s : ℤ)^(6-i-j) - 1)
  else (0 : ℤ)
def parts := fun s n : ℕ =>
  (Finset.univ : Finset (Fin s → Fin (n+1))).filter fun b =>
    (Finset.univ.sum fun j => (b j).val) = n
def score := fun (s : ℕ) (h : ℕ → ℚ) (n : ℕ) (b : Fin s → Fin (n+1)) =>
  let T := Finset.univ.filter fun j => 0 < (b j).val
  (A s - c s - 1) / A s * h n + c s / (A s * (s : ℚ)^6) *
    (T.powerset.sum fun J => (w s T.card J.card : ℚ) * h (n - J.sum (fun j => (b j).val)))
noncomputable def step := fun (s : ℕ) (h : ℕ → ℚ) (n : ℕ) =>
  if n < 13 then (0 : ℚ) else
  if hp : (parts s n).Nonempty then (parts s n).inf' hp (score s h n) else 0
def base := fun n : ℕ => if n < 13 then (0 : ℚ) else
  max 0 (1 - (33/1000 : ℚ) * n / ((n : ℚ) - 12))
noncomputable def h₂ := step 2 (step 3 (step 5 (step 7 base)))
def zerosAt (s : ℕ) [Fact (Nat.Prime s)] (t : ZMod s) : Finset (Fin 6 → ZMod s) :=
  univ.filter fun a => (∑ k : Fin 6, a k * t^k.val) = 0

lemma zeros_card (s : ℕ) [Fact (Nat.Prime s)] (E : Finset (ZMod s)) :
    (E.inf (zerosAt s)).card = s ^ (6 - min E.card 6) := by
  classical
  let M : Matrix E (Fin 6) (ZMod s) := Matrix.of fun t k => t.val ^ k.val
  have hrank : M.rank = min E.card 6 := by
    apply le_antisymm
    · exact le_min (M.rank_le_card_height.trans_eq (Fintype.card_coe E))
        (M.rank_le_card_width.trans_eq (Fintype.card_fin 6))
    let m := min E.card 6
    let r : Fin m → E := fun i => E.equivFin.symm (Fin.castLE (min_le_left E.card 6) i)
    let col : Fin m → Fin 6 := Fin.castLE (min_le_right E.card 6)
    let z : Fin m → ZMod s := fun i => (r i).val
    have hz : Function.Injective z := by
      intro i j hij
      have he : r i = r j := Subtype.ext hij
      have hi := E.equivFin.symm.injective he
      exact Fin.ext (congrArg (fun a : Fin E.card => a.val) hi)
    have hd : (Matrix.vandermonde z).det ≠ 0 :=
      Matrix.det_vandermonde_ne_zero_iff.mpr hz
    have hl : (Matrix.vandermonde z).rank ≤ M.rank := M.rank_submatrix_le r col
    rw [Matrix.rank_of_det_ne_zero hd, Fintype.card_fin] at hl
    exact hl
  have hk : Module.finrank (ZMod s) (LinearMap.ker M.mulVecLin) = 6 - min E.card 6 := by
    have he := M.mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_pi, Fintype.card_fin] at he
    change M.rank + Module.finrank (ZMod s) (LinearMap.ker M.mulVecLin) = 6 at he
    rw [hrank] at he
    omega
  have hm (a : Fin 6 → ZMod s) : a ∈ E.inf (zerosAt s) ↔ a ∈ LinearMap.ker M.mulVecLin := by
    have hev (t : E) : M.mulVecLin a t = ∑ k : Fin 6, a k * t.val ^ k.val := by
      change (∑ k : Fin 6, t.val ^ k.val * a k) = _
      exact sum_congr rfl fun _ _ => mul_comm _ _
    rw [← Finset.singleton_subset_iff]
    change {a} ≤ E.inf (zerosAt s) ↔ _
    rw [Finset.le_inf_iff]
    simp only [Finset.singleton_subset_iff, zerosAt, mem_filter,
      mem_univ, true_and, LinearMap.mem_ker, funext_iff, Pi.zero_apply]
    constructor
    · exact fun ha t => (hev t).trans (ha t.val t.property)
    · exact fun ha t ht => (hev ⟨t, ht⟩).symm.trans (ha ⟨t, ht⟩)
  have e : ↥(E.inf (zerosAt s)) ≃ ↥(LinearMap.ker M.mulVecLin) :=
    Equiv.subtypeEquivRight hm
  calc
    _ = Nat.card ↥(E.inf (zerosAt s)) := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ = Nat.card ↥(LinearMap.ker M.mulVecLin) := Nat.card_congr e
    _ = _ := by rw [Module.natCard_eq_pow_finrank (K := ZMod s), Nat.card_zmod, hk]


private def rt_set (s : ℕ) [Fact (Nat.Prime s)] (E : Finset (ZMod s))
    (a : Fin 6 → ZMod s) :=
  E.filter fun t => (∑ k : Fin 6, a k * t ^ k.val) = 0

private def rt_exact (s : ℕ) [Fact (Nat.Prime s)] (E S : Finset (ZMod s)) :=
  univ.filter fun a : Fin 6 → ZMod s => a ≠ 0 ∧ rt_set s E a = S

private lemma rt_trim (s d i : ℕ) (hi : i ≤ d) :
    (∑ j ∈ range (d-i+1), (-1 : ℤ)^j * (Nat.choose (d-i) j : ℤ) *
      ((s : ℤ)^(6-i-j) - 1)) = w s d i := by
  unfold w
  split_ifs with h
  · symm
    refine sum_subset (range_mono (by omega)) ?_
    intro j hj hnot
    rw [mem_range] at hj
    rw [mem_range] at hnot
    simp [show 6-i-j = 0 by omega]
  · refine sum_eq_zero fun j _ => ?_
    simp [show 6-i-j = 0 by omega]

private lemma rt_count (s : ℕ) [Fact (Nat.Prime s)] (E S : Finset (ZMod s)) (hS : S ⊆ E) :
    ((rt_exact s E S).card : ℤ) = w s E.card S.card := by
  let p := fun a : Fin 6 → ZMod s => a ≠ 0 ∧ a ∈ S.inf (zerosAt s)
  have he : rt_exact s E S = ((E \ S).inf fun t => (zerosAt s t)ᶜ).filter p := by
    ext a
    simp only [rt_exact, p, mem_filter, mem_univ, true_and, mem_inf, mem_compl, zerosAt]
    constructor
    · rintro ⟨ha, h⟩
      refine ⟨?_, ha, ?_⟩
      · intro t ht hz
        obtain ⟨htE,htS⟩ := mem_sdiff.mp ht
        exact htS (h ▸ (show t ∈ rt_set s E a from mem_filter.mpr ⟨htE,hz⟩))
      · intro t ht
        have hm : t ∈ rt_set s E a := h.symm ▸ ht
        exact (mem_filter.mp hm).2
    · rintro ⟨hmiss,ha,hzero⟩
      refine ⟨ha, ?_⟩
      ext t
      constructor
      · intro ht
        obtain ⟨htE,hz⟩ := mem_filter.mp ht
        by_contra hnot
        exact hmiss t (mem_sdiff.mpr ⟨htE,hnot⟩) hz
      · exact fun ht => mem_filter.mpr ⟨hS ht, hzero t ht⟩
  have hc := Finset.inclusion_exclusion_sum_inf_compl (E \ S) (zerosAt s)
    (fun a => if p a then (1 : ℤ) else 0)
  simp only [sum_boole, zsmul_eq_mul] at hc
  rw [he, hc]
  calc
    _ = ∑ T ∈ (E \ S).powerset, (-1 : ℤ)^T.card * ((s : ℤ)^(6-S.card-T.card) - 1) := by
      refine sum_congr rfl fun T hT => ?_
      have hdis : Disjoint S T := disjoint_left.mpr fun t ht ht' =>
        (mem_sdiff.mp (mem_powerset.mp hT ht')).2 ht
      have hset : (T.inf (zerosAt s)).filter p = ((S ∪ T).inf (zerosAt s)).erase 0 := by
        ext a
        simp only [mem_filter, p, mem_inf, mem_erase, mem_union]
        grind
      have hz : (0 : Fin 6 → ZMod s) ∈ (S ∪ T).inf (zerosAt s) := by
        simp [mem_inf, zerosAt]
      have h1 : 1 ≤ ((S ∪ T).inf (zerosAt s)).card := card_pos.mpr ⟨_, hz⟩
      rw [hset, card_erase_of_mem hz, Nat.cast_sub h1, zeros_card, card_union_of_disjoint hdis,
        Nat.cast_pow, Nat.cast_one, show 6 - min (S.card + T.card) 6 = 6-S.card-T.card by omega]
      simp
    _ = ∑ j ∈ range ((E \ S).card + 1), (E \ S).card.choose j •
        ((-1 : ℤ)^j * ((s : ℤ)^(6-S.card-j) - 1)) :=
      Finset.sum_powerset_apply_card (fun j => (-1 : ℤ)^j * ((s : ℤ)^(6-S.card-j) - 1))
    _ = _ := by
      rw [card_sdiff_of_subset hS, ← rt_trim s E.card S.card (card_le_card hS)]
      refine sum_congr rfl fun j _ => ?_
      rw [nsmul_eq_mul]
      ring

lemma ws_nonneg (s : ℕ) [Fact (Nat.Prime s)] (d i : ℕ) (hd : d ≤ s) : 0 ≤ w s d i := by
  by_cases hi : i ≤ d
  · have hd' : d ≤ (univ : Finset (ZMod s)).card := by rwa [card_univ, ZMod.card]
    obtain ⟨E, _, hE⟩ := exists_subset_card_eq hd'
    obtain ⟨S, hS, hcard⟩ := exists_subset_card_eq (show i ≤ E.card from hE.symm ▸ hi)
    have he := rt_count s E S hS
    rw [hE, hcard] at he
    rw [← he]
    positivity
  · simp [w, hi]

private lemma rt_total (s : ℕ) [Fact (Nat.Prime s)] (E : Finset (ZMod s)) :
    (∑ i ∈ range (E.card+1), (E.card.choose i : ℤ) * w s E.card i) = (s : ℤ)^6 - 1 := by
  let U := (univ : Finset (Fin 6 → ZMod s)).erase 0
  have hm : ∀ a ∈ U, rt_set s E a ∈ E.powerset :=
    fun _ _ => mem_powerset.mpr (filter_subset _ _)
  have hf (S : Finset (ZMod s)) : U.filter (fun a => rt_set s E a = S) = rt_exact s E S := by
    ext a
    simp [U, rt_exact]
  have he := sum_fiberwise_of_maps_to hm (fun _ => (1 : ℤ))
  simp only [hf, sum_const, nsmul_eq_mul, mul_one] at he
  calc
    _ = ∑ S ∈ E.powerset, w s E.card S.card := by
      rw [sum_powerset_apply_card (w s E.card)]
      simp only [nsmul_eq_mul]
    _ = ∑ S ∈ E.powerset, ((rt_exact s E S).card : ℤ) :=
      sum_congr rfl fun S hS => (rt_count s E S (mem_powerset.mp hS)).symm
    _ = (U.card : ℤ) := he
    _ = _ := by
      have h1 : 1 ≤ (univ : Finset (Fin 6 → ZMod s)).card := card_pos.mpr ⟨0, mem_univ _⟩
      unfold U
      rw [card_erase_of_mem (mem_univ _), Nat.cast_sub h1, card_univ, Fintype.card_fun,
        Fintype.card_fin, ZMod.card, Nat.cast_pow, Nat.cast_one]

theorem exact_distribution : ∀ (s : ℕ) [Fact (Nat.Prime s)] (E : Finset (ZMod s)),
  let d := E.card
  (∀ S : Finset (ZMod s), S ⊆ E →
    let exactRoots := (Finset.univ : Finset (Fin 6 → ZMod s)).filter fun a =>
      a ≠ 0 ∧ (E.filter fun t => (Finset.univ.sum fun k : Fin 6 => a k * t^k.val) = 0) = S
    (exactRoots.card : ℤ) = w s d S.card) ∧
  (∀ i : ℕ, 0 ≤ w s d i) ∧
  ((Finset.range (d+1)).sum fun i => (Nat.choose d i : ℤ) * w s d i) = (s : ℤ)^6 - 1 := by
  intro s inst E d
  have hd : d ≤ s := (card_le_univ E).trans_eq (ZMod.card s)
  exact ⟨rt_count s E, fun i => ws_nonneg s d i hd, rt_total s E⟩


def upto : ℕ → (ℕ → Bool) → Bool
  | 0, p => p 0
  | n+1, p => p (n+1) && upto n p

lemma upto_spec {n : ℕ} {p : ℕ → Bool} (h : upto n p = true) (i : ℕ) (hi : i ≤ n) :
    p i = true := by
  induction n with
  | zero => obtain rfl : i = 0 := by omega
            exact h
  | succ n ih =>
    rw [upto, Bool.and_eq_true] at h
    rcases hi.eq_or_lt with hh|hh
    · exact hh.symm ▸ h.1
    · exact ih h.2 (by omega)

def enumOK : ℕ → ℕ → ℕ → (List ℕ → Bool) → Bool
  | 0, _, n, P => if n = 0 then P [] else true
  | k+1, lo, n, P =>
    if lo*(k+1) ≤ n then
      upto n (fun i => if lo ≤ i then enumOK k i (n-i) (fun l => P (i :: l)) else true)
    else true

lemma enum_spec {l : List ℕ} (hl : l.Pairwise (· ≤ ·)) (lo : ℕ) (hlo : ∀ i ∈ l, lo ≤ i)
    (P : List ℕ → Bool) (h : enumOK l.length lo l.sum P = true) : P l = true := by
  induction l generalizing lo P with
  | nil => exact h
  | cons i l ih =>
    obtain ⟨hil,hll⟩ := List.pairwise_cons.mp hl
    have hi := hlo i (by simp)
    have hlen : lo * (l.length+1) ≤ i + l.sum := by
      have ht : lo * l.length ≤ l.sum := by
        have hh : ∀ x ∈ l, lo ≤ x := fun x hx => hlo x (by simp [hx])
        clear h hlo hl hil hll ih
        induction l with
        | nil => simp
        | cons x l ih =>
          have hx := hh x (by simp)
          have h' := ih fun y hy => hh y (by simp [hy])
          rw [List.length_cons, List.sum_cons, Nat.mul_succ]
          omega
      rw [Nat.mul_succ]
      omega
    rw [List.length_cons, List.sum_cons, enumOK, ite_eq_left hlen] at h
    have he := upto_spec h i (by omega)
    simp only [ite_eq_left hi, Nat.add_sub_cancel_left] at he
    exact ih hll i hil _ he

def scale : ℕ := 10000000000
def tab (a b d e f : ℕ) (n : ℕ) : ℕ :=
  if n = 17 then f else if n = 16 then e else if n = 15 then d else
  if n = 14 then b else if n = 13 then a else 0

def b0 := tab 5710000000 7690000000 8350000000 8680000000 8878000000
def b7 := tab 5093938244 6860312627 7615870617 8025754604 8331047507
def b5 := tab 4269946189 5750593029 6383932463 6883662971 7330729650
def b3 := tab 2928998581 3944658335 4379101820 4721895355 5028563779
def b2 := tab 1342457682 1807968403 2007088334 2164202037 2304758398

def tree (s d : ℕ) (H : ℕ → ℕ) : List ℕ → ℕ → ℕ → ℕ
  | [], n, i => (w s d i).toNat * H n
  | j :: l, n, i => tree s d H l n i + tree s d H l (n-j) (i+1)

def na (s : ℕ) := (s^2-1)*(s^2-s)
def nc (s : ℕ) := s^3-2*s-1

def checks (s : ℕ) (H G : ℕ → ℕ) :=
  upto 4 fun t =>
    let n := t + 13
    upto s fun d => enumOK d 1 n fun l =>
      decide (G n * na s * s^6 ≤
        (na s - nc s - 1) * s^6 * H n + nc s * tree s d H l n 0)

lemma parts_nonempty (s n : ℕ) (hs : 1 ≤ s) : (parts s n).Nonempty := by
  let i : Fin s := ⟨0,hs⟩
  refine ⟨fun j => if i = j then ⟨n, Nat.lt_succ_self n⟩ else 0, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Ne.symm h]
  · simp

set_option maxHeartbeats 750000 in
lemma c7 : checks 7 b0 b7 = true := by decide +kernel
set_option maxHeartbeats 750000 in
lemma c5 : checks 5 b7 b5 = true := by decide +kernel
lemma c3 : checks 3 b5 b3 = true := by decide +kernel
lemma c2 : checks 2 b3 b2 = true := by decide +kernel

lemma arranged {s : ℕ} (b : Fin s → ℕ) (T : Finset (Fin s)) (d : ℕ) (H : ℕ → ℕ) :
    ∃ l : List ℕ, l.length = T.card ∧ l.sum = T.sum b ∧ l.Pairwise (· ≤ ·) ∧
    (∀ x ∈ l, ∃ i ∈ T, b i = x) ∧
    ∀ n i, tree s d H l n i =
      ∑ J ∈ T.powerset, (w s d (i + J.card)).toNat * H (n - J.sum b) := by
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with h|h
    · subst T
      exact ⟨[], by simp [tree]⟩
    obtain ⟨j,hj,hmin⟩ := T.exists_min_image b h
    let U := T.erase j
    have hu : j ∉ U := notMem_erase _ _
    have hi : insert j U = T := insert_erase hj
    obtain ⟨l,hlen,hsum,hpair,hel,ht⟩ := ih U (erase_ssubset hj)
    have hsub : U ⊆ T := erase_subset _ _
    refine ⟨b j :: l, ?_, ?_, ?_, ?_, ?_⟩
    · rw [List.length_cons, hlen, ← hi, card_insert_of_notMem hu]
    · rw [List.sum_cons, hsum, ← hi, sum_insert hu]
    · rw [List.pairwise_cons]
      refine ⟨?_,hpair⟩
      intro x hx
      obtain ⟨k,hk,rfl⟩ := hel x hx
      exact hmin k (hsub hk)
    · intro x hx
      rcases List.mem_cons.mp hx with h'|h'
      · exact ⟨j,hj,h'.symm⟩
      obtain ⟨k,hk,he⟩ := hel x h'
      exact ⟨k,hsub hk,he⟩
    · intro n i
      rw [tree, ht, ht, ← hi, sum_powerset_insert hu]
      congr 1
      refine sum_congr rfl fun J hJ => ?_
      have hn : j ∉ J := notMem_mono (mem_powerset.mp hJ) hu
      rw [card_insert_of_notMem hn, sum_insert hn]
      rw [show i + 1 + J.card = i + (J.card+1) by omega, Nat.sub_sub]

def lower (H : ℕ → ℕ) (h : ℕ → ℚ) : Prop :=
  ∀ n ≤ 17, (H n : ℚ) ≤ (scale : ℚ) * h n

lemma base_lower : lower b0 base := by
  intro n hn
  interval_cases n <;> norm_num [b0, tab, scale, base, max_def]

lemma one_step (s : ℕ) [Fact (Nat.Prime s)] (H G : ℕ → ℕ) (h : ℕ → ℚ)
    (hh : lower H h) (hg : ∀ n < 13, G n = 0)
    (ha : 0 < na s) (hac : nc s + 1 ≤ na s)
    (chk : checks s H G = true) : lower G (step s h) := by
  intro n hn
  by_cases hlow : n < 13
  · simp [step, hlow, hg n hlow]
  have hs : 2 ≤ s := (Fact.out : Nat.Prime s).two_le
  have hsp : 0 < s := by omega
  have hp := parts_nonempty s n (by omega)
  rw [step, ite_eq_right hlow, dite_eq_left hp]
  obtain ⟨b, hb, he⟩ := exists_mem_eq_inf' hp (score s h n)
  rw [he]
  let B := fun j => (b j).val
  let T := univ.filter fun j => 0 < B j
  have hsum : T.sum B = n := by
    refine Eq.trans (sum_subset (filter_subset _ _) ?_) (mem_filter.mp hb).2
    intro i _ hi
    by_contra hv
    exact hi (mem_filter.mpr ⟨mem_univ _,Nat.pos_of_ne_zero hv⟩)
  have hd : T.card ≤ s := (card_le_univ T).trans_eq (Fintype.card_fin s)
  obtain ⟨l,hlen,hlSum,hpair,hel,ht⟩ := arranged B T T.card H
  have hpos : ∀ x ∈ l, 1 ≤ x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := hel x hx
    exact (mem_filter.mp hi).2
  have cn := upto_spec chk (n-13) (by omega)
  dsimp only at cn
  rw [Nat.sub_add_cancel (by omega : 13 ≤ n)] at cn
  have cd := upto_spec cn T.card hd
  rw [← hlen, ← hsum, ← hlSum] at cd
  have cp := enum_spec hpair 1 hpos _ cd
  rw [hlen, hlSum, hsum, decide_eq_true_eq] at cp
  have hA : (na s : ℚ) = A s := by
    have h2 : s ≤ s^2 := by nlinarith
    simp only [na, A, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_sub (show 1 ≤ s^2 by omega),
      Nat.cast_pow, Nat.cast_one]
  have hc : (nc s : ℚ) = c s := by
    have h2 : 2*s+1 ≤ s^3 := by nlinarith [Nat.mul_le_mul_right (s*s) hs]
    simp only [nc, c, Nat.cast_sub (show 1 ≤ s^3-2*s by omega),
      Nat.cast_sub (show 2*s ≤ s^3 by omega), Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
  have hgap : (↑(na s - nc s - 1) : ℚ) = A s - c s - 1 := by
    rw [Nat.cast_sub (show 1 ≤ na s - nc s by omega), Nat.cast_sub (show nc s ≤ na s by omega),
      hA, hc, Nat.cast_one]
  have cpos : 0 ≤ c s := hc ▸ Nat.cast_nonneg _
  have apos : 0 < A s := hA ▸ Nat.cast_pos.mpr ha
  have gpos : 0 ≤ A s - c s - 1 := hgap ▸ Nat.cast_nonneg _
  have bound : (tree s T.card H l n 0 : ℚ) ≤
      (scale : ℚ) * ∑ J ∈ T.powerset, (w s T.card J.card : ℚ) * h (n - J.sum B) := by
    rw [ht, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun J _ => ?_
    have hw := ws_nonneg s T.card J.card hd
    have hw' : (0 : ℚ) ≤ (w s T.card J.card : ℚ) := by exact_mod_cast hw
    rw [zero_add, Nat.cast_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hw, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hh _ (by omega)) hw'
  have ci := Nat.cast_le (α := ℚ) |>.mpr cp
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, hA, hc, hgap] at ci
  have cle := ci.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hh n hn) (mul_nonneg gpos (by positivity)))
    (mul_le_mul_of_nonneg_left bound cpos))
  change (G n : ℚ) ≤ scale * ((A s - c s - 1) / A s * h n + c s / (A s * (s : ℚ)^6) *
    ∑ J ∈ T.powerset, (w s T.card J.card : ℚ) * h (n - J.sum B))
  field_simp
  linarith only [cle]

lemma dp_bound : h₂ 17 - 17/10000 > 2287758/10^7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have p7 := one_step 7 b0 b7 base base_lower (by intro n hn; simp [b7, tab]; split_ifs <;> omega)
    (by decide) (by decide) c7
  have p5 := one_step 5 b7 b5 _ p7 (by intro n hn; simp [b5, tab]; split_ifs <;> omega)
    (by decide) (by decide) c5
  have p3 := one_step 3 b5 b3 _ p5 (by intro n hn; simp [b3, tab]; split_ifs <;> omega)
    (by decide) (by decide) c3
  have p2 := one_step 2 b3 b2 _ p3 (by intro n hn; simp [b2, tab]; split_ifs <;> omega)
    (by decide) (by decide) c2
  have hh := p2 17 le_rfl
  change _ ≤ _ * h₂ 17 at hh
  norm_num [b2, tab, scale] at hh
  linarith only [hh]


private def rcTake (s : ℕ) : Bool :=
  if s ≤ 10000 then
    if s ≤ 13 then decide (Nat.Prime s) else decide (s.gcd (Nat.factorial 13) = 1)
  else false

private def rcVal (s : ℕ) : ℕ :=
  if rcTake s then 100000000 / (s * (s - 1)) + 1 else 0

private def rcTree : ℕ → ℕ → ℕ
  | 0, a => rcVal a
  | k+1, a => rcTree k a + rcTree k (a + 2^k)

private lemma rcTreeEq (k a : ℕ) :
    rcTree k a = ∑ s ∈ Ico a (a + 2^k), rcVal s := by
  induction k generalizing a with
  | zero => simp [rcTree]
  | succ k ih =>
    rw [rcTree, ih, ih, sum_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    rw [pow_succ, Nat.mul_two, add_assoc]

set_option maxHeartbeats 1200000 in
private lemma rcConcrete : rcTree 14 8 < 3300000 := by
  decide +kernel

private lemma rcPrime {s : ℕ} (hs : s.Prime) (hle : s ≤ 10000) : rcTake s = true := by
  unfold rcTake
  rw [ite_eq_left hle]
  split
  · exact decide_eq_true hs
  · apply decide_eq_true
    exact hs.coprime_iff_not_dvd.mpr fun h => by
      have := hs.dvd_factorial.mp h
      omega

private lemma rcTerm {s : ℕ} (hs : s.Prime) (hle : s ≤ 10000) :
    (1 : ℚ) / ((s : ℚ) * ((s : ℚ) - 1)) ≤ (rcVal s : ℚ) / 100000000 := by
  have ht : 1 < s := hs.one_lt
  have hp : 0 < s * (s - 1) := Nat.mul_pos hs.pos (by omega)
  have hu : 100000000 ≤ rcVal s * (s * (s - 1)) := by
    apply le_of_lt
    rw [rcVal, ite_eq_left (rcPrime hs hle)]
    exact (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
  have hd : (s : ℚ) * ((s : ℚ) - 1) = ((s * (s - 1) : ℕ) : ℚ) := by
    rw [Nat.cast_mul, Nat.cast_sub ht.le, Nat.cast_one]
  rw [hd, div_le_div_iff₀ (Nat.cast_pos.mpr hp) (by norm_num), one_mul]
  exact_mod_cast hu

lemma reciprocal_bound :
    (((Finset.Icc 8 10000).filter Nat.Prime).sum fun s =>
      (1 : ℚ) / ((s : ℚ) * ((s : ℚ)-1))) < 33/1000 := by
  have hsub : (Icc 8 10000).filter Nat.Prime ⊆ Ico 8 (8 + 2^14) := by
    intro s hs
    obtain ⟨h₁, h₂⟩ := mem_Icc.mp (mem_filter.mp hs).1
    exact mem_Ico.mpr ⟨h₁, h₂.trans_lt (by decide)⟩
  calc
    _ ≤ ∑ s ∈ (Icc 8 10000).filter Nat.Prime, (rcVal s : ℚ) / 100000000 :=
      sum_le_sum fun _ h => rcTerm (mem_filter.mp h).2 (mem_Icc.mp (mem_filter.mp h).1).2
    _ ≤ ∑ s ∈ Ico 8 (8 + 2^14), (rcVal s : ℚ) / 100000000 :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = (rcTree 14 8 : ℚ) / 100000000 := by rw [rcTreeEq, Nat.cast_sum, sum_div]
    _ < (3300000 : ℚ) / 100000000 :=
      div_lt_div_of_pos_right (by exact_mod_cast rcConcrete) (by norm_num)
    _ = _ := by norm_num

lemma real_bound :
    (2215/10000 : ℝ)^5 < Real.pi^9 * Real.sqrt (248/100) /
      (48 * 8^3 * (15293571/10^6)^3) := by
  have hs : (1574/1000 : ℝ) ≤ Real.sqrt (248/100) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  calc
    _ < (3.1415 : ℝ)^9 * (1574/1000) / (48 * 8^3 * (15293571/10^6)^3) := by norm_num
    _ ≤ _ := div_le_div_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ (by norm_num) Real.pi_gt_d4.le 9) hs
        (by norm_num) (pow_nonneg Real.pi_pos.le 9)) (by norm_num)

section PrProduct

private def prNum (x : ℕ) := x^8 + 31*x^7 + 415*x^6 + 3135*x^5 + 14623*x^4 +
  43145*x^3 + 78670*x^2 + 81090*x + 36199

private def prDen (x : ℕ) := x^8 + 31*x^7 + 419*x^6 + 3225*x^5 + 15460*x^4 +
  47264*x^3 + 89984*x^2 + 97536*x + 46080

private def prTake (s : ℕ) : Bool :=
  if s ≤ 997 then
    if s ≤ 31 then decide (Nat.Prime s) else decide (s.gcd (Nat.factorial 31) = 1)
  else false

private def prAt (f : ℕ → ℕ) (s : ℕ) := if prTake s then f (s - 4) else 1

private def prTree (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => f a
  | k+1, a => prTree f k a * prTree f k (a + 2^k)

private lemma pr_tree_eq (f : ℕ → ℕ) (k a : ℕ) :
    prTree f k a = ∏ s ∈ Ico a (a + 2^k), f s := by
  induction k generalizing a with
  | zero => simp [prTree]
  | succ k ih =>
    rw [prTree, ih, ih, prod_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)]
    rw [pow_succ, Nat.mul_two, add_assoc]

set_option maxHeartbeats 750000 in
private lemma pr_concrete :
    9779 * 10^7 * prTree (prAt prNum) 10 4 <
    2212190 * 31104 * prTree (prAt prDen) 10 4 := by
  decide +kernel

private lemma pr_den_pos (x : ℕ) : 0 < prDen x := by unfold prDen; positivity

private lemma pr_test {s : ℕ} (hs : s ≤ 997) : prTake s = true ↔ s.Prime := by
  unfold prTake
  rw [ite_eq_left hs]
  split
  · exact decide_eq_true_iff
  · rename_i h
    rw [decide_eq_true_iff]
    change s.Coprime (Nat.factorial 31) ↔ s.Prime
    refine ⟨fun hc => ?_, fun hp => hp.coprime_factorial_of_lt (by omega)⟩
    have hm := (Nat.coprime_factorial_iff (m := s) (by omega)).mp hc
    refine Nat.prime_def_le_sqrt.mpr ⟨by omega, ?_⟩
    intro d hd hd' hdv
    have ha := Nat.minFac_le_of_dvd hd hdv
    have hb : Nat.sqrt s < 32 := Nat.sqrt_lt.mpr (by omega)
    omega

set_option maxHeartbeats 750000 in
private lemma pr_tail (s : ℕ) (hs : 4 ≤ s) :
    q s 4 = (prNum (s - 4) : ℚ) / prDen (s - 4) := by
  obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hs
  have h : Icc 1 (4 : ℕ) = {1, 2, 3, 4} := by decide
  have ha : 0 < A (4 + x) := by
    unfold A
    push_cast
    have hx : 0 ≤ (x : ℚ) := by positivity
    apply mul_pos <;> nlinarith
  have hd : 0 < (prDen x : ℚ) := by exact_mod_cast pr_den_pos x
  have hp : 0 < (4 : ℚ) + x := by positivity
  rw [Nat.add_sub_cancel_left]
  unfold q
  norm_num [loss, h, sum_insert, Nat.choose, min_def]
  field_simp
  unfold A c prNum prDen
  push_cast
  ring

private lemma pr_head :
    (∏ s ∈ (Ico 2 4).filter Nat.Prime, q s (min 4 s)) = (9779 : ℚ)/31104 := by
  have h : (Ico 2 4).filter Nat.Prime = {2, 3} := by decide
  have h2 : Icc 1 (2 : ℕ) = {1, 2} := by decide
  have h3 : Icc 1 (3 : ℕ) = {1, 2, 3} := by decide
  rw [h]
  norm_num [prod_insert, q, A, c, loss, h2, h3, sum_insert, Nat.choose, min_def]

private lemma pr_factor (s : ℕ) (hs : s ∈ Ico 4 (4 + 2^10)) :
    (prAt prNum s : ℚ) / prAt prDen s =
      if s < 998 then (if s.Prime then q s (min 4 s) else 1) else 1 := by
  have hlo := (mem_Ico.mp hs).1
  by_cases hh : s < 998
  · rw [ite_eq_left hh]
    by_cases hp : s.Prime
    · rw [ite_eq_left hp, min_eq_left hlo, pr_tail s hlo]
      simp only [prAt, ite_eq_left ((pr_test (by omega : s ≤ 997)).mpr hp)]
    · have hn := mt (pr_test (by omega : s ≤ 997)).mp hp
      simp [prAt, hp, hn]
  · simp [hh, prAt, prTake, show ¬ s ≤ 997 by omega]

private lemma pr_clear (n d : ℕ) (hd : 0 < d)
    (h : 9779 * 10^7 * n < 2212190 * 31104 * d) :
    (9779 : ℚ)/31104 * (n / (d : ℚ)) < 2212190/10^7 := by
  have ht : (9779 : ℚ) * 10^7 * n < 2212190 * 31104 * (d : ℚ) := by exact_mod_cast h
  have hd' : 0 < (d : ℚ) := by exact_mod_cast hd
  field_simp
  linarith only [ht]

theorem prod_bound :
    (((Finset.Icc 2 997).filter Nat.Prime).prod fun s => q s (min 4 s)) < 2212190/10^7 := by
  have hd : 0 < prTree (prAt prDen) 10 4 := by
    rw [pr_tree_eq]
    apply prod_pos
    intro s _
    unfold prAt
    split
    · exact pr_den_pos _
    · exact Nat.one_pos
  have hl := pr_clear _ _ hd pr_concrete
  have htail :
      (prTree (prAt prNum) 10 4 : ℚ) / (prTree (prAt prDen) 10 4 : ℚ) =
      ∏ s ∈ (Ico 4 998).filter Nat.Prime, q s (min 4 s) := by
    rw [pr_tree_eq, pr_tree_eq, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    have hi : Ico 4 998 = (Ico 4 (4+2^10)).filter (fun s : ℕ => s < 998) := by
      ext s
      simp only [mem_Ico, mem_filter]
      omega
    rw [hi, prod_filter, prod_filter]
    exact Finset.prod_congr rfl pr_factor
  rw [show Icc 2 (997 : ℕ) = Ico 2 998 by rw [← Ico_add_one_right_eq_Icc]; rfl, prod_filter,
    ← prod_Ico_consecutive _ (show (2 : ℕ) ≤ 4 by decide) (show 4 ≤ 998 by decide),
    ← prod_filter, ← prod_filter, pr_head, ← htail]
  exact hl

end PrProduct


end Artin190

open Artin190 in
theorem Conjectures.Erdos.EllipticArtinSharp17PointDpAnd16Barrier : (
let A := fun s : ℕ => ((s : ℚ)^2 - 1) * ((s : ℚ)^2 - s)
let c := fun s : ℕ => (s : ℚ)^3 - 2*s - 1
let loss := fun s d : ℕ =>
  (Finset.Icc 1 d).sum fun j =>
    (-1 : ℚ)^(j+1) * (Nat.choose d j : ℚ) / (s : ℚ)^(min j 6)
let q := fun s d => 1 - 1 / A s - c s / A s * loss s d
let w := fun s d i : ℕ =>
  if i ≤ 5 ∧ i ≤ d then
    (Finset.range (min (d-i) (5-i) + 1)).sum fun j =>
      (-1 : ℤ)^j * (Nat.choose (d-i) j : ℤ) * ((s : ℤ)^(6-i-j) - 1)
  else (0 : ℤ)
let parts := fun s n : ℕ =>
  (Finset.univ : Finset (Fin s → Fin (n+1))).filter fun b =>
    (Finset.univ.sum fun j => (b j).val) = n
let score := fun (s : ℕ) (h : ℕ → ℚ) (n : ℕ) (b : Fin s → Fin (n+1)) =>
  let T := Finset.univ.filter fun j => 0 < (b j).val
  (A s - c s - 1) / A s * h n + c s / (A s * (s : ℚ)^6) *
    (T.powerset.sum fun J => (w s T.card J.card : ℚ) * h (n - J.sum (fun j => (b j).val)))
let step := fun (s : ℕ) (h : ℕ → ℚ) (n : ℕ) =>
  if n < 13 then (0 : ℚ) else
  if hp : (parts s n).Nonempty then (parts s n).inf' hp (score s h n) else 0
let base := fun n : ℕ => if n < 13 then (0 : ℚ) else
  max 0 (1 - (33/1000 : ℚ) * n / ((n : ℚ) - 12))
let h₂ := step 2 (step 3 (step 5 (step 7 base)))
(∀ (s : ℕ) [Fact (Nat.Prime s)] (E : Finset (ZMod s)),
  let d := E.card
  (∀ S : Finset (ZMod s), S ⊆ E →
    let exactRoots := (Finset.univ : Finset (Fin 6 → ZMod s)).filter fun a =>
      a ≠ 0 ∧ (E.filter fun t => (Finset.univ.sum fun k : Fin 6 => a k * t^k.val) = 0) = S
    (exactRoots.card : ℤ) = w s d S.card) ∧
  (∀ i : ℕ, 0 ≤ w s d i) ∧
  ((Finset.range (d+1)).sum fun i => (Nat.choose d i : ℤ) * w s d i) = (s : ℤ)^6 - 1) ∧
(∀ s n : ℕ, 1 ≤ s → (parts s n).Nonempty) ∧
(((Finset.Icc 8 10000).filter Nat.Prime).sum fun s => (1 : ℚ) / ((s : ℚ) * ((s : ℚ)-1))) < 33/1000 ∧
h₂ 17 - 17/10000 > 2287758/10^7 ∧ (2287758 : ℚ)/10^7 > 225/1000 ∧
(((Finset.Icc 2 997).filter Nat.Prime).prod fun s => q s (min 4 s)) < 2212190/10^7 ∧
(2215/10000 : ℝ)^5 < Real.pi^9 * Real.sqrt (248/100) / (48 * 8^3 * (15293571/10^6)^3)) := by
  intro A c loss q w parts score step base h₂
  exact ⟨exact_distribution, parts_nonempty, reciprocal_bound, dp_bound,
    by norm_num, prod_bound, real_bound⟩
