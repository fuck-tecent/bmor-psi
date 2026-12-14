import Mathlib

open Finset

section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

private theorem cfSqrt (hc : ringChar K ≠ 2) (x : K) :
    (((univ : Finset K).filter fun y => y ^ 2 = x).card : ℤ) =
      quadraticChar K x + 1 := by
  simpa only [Set.toFinset_ofPred] using quadraticChar_card_sqrts hc x

private theorem cfPoints (hc : ringChar K ≠ 2) (f : K → K) :
    (((univ : Finset (K × K)).filter fun xy => xy.2 ^ 2 = f xy.1).card : ℤ) =
      ∑ x : K, (quadraticChar K (f x) + 1) := by
  rw [natCast_card_filter, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [← cfSqrt hc (f x), natCast_card_filter]

private theorem cfFiber (hc : ringChar K ≠ 2) (h2 : (2 : K) ≠ 0)
    {b : K} (hb : b ≠ 0) (z : K) :
    ((((univ : Finset K).erase 0).filter fun u => u + b / u = z).card : ℤ) =
      quadraticChar K (z ^ 2 - 4 * b) + 1 := by
  rw [← cfSqrt hc]
  apply congrArg (Nat.cast : ℕ → ℤ)
  apply card_equiv ((Equiv.mulLeft₀ 2 h2).trans (Equiv.subRight z))
  intro u
  simp only [mem_filter, mem_erase, mem_univ, and_true, true_and]
  change (u ≠ 0 ∧ u + b / u = z) ↔ (2 * u - z) ^ 2 = z ^ 2 - 4 * b
  have h4 : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by ring]
    exact mul_ne_zero h2 h2
  constructor
  · rintro ⟨hu, he⟩
    have he' : b = (z - u) * u := (div_eq_iff hu).mp (by
      linear_combination he)
    linear_combination 4 * he'
  · intro he
    have he' : b = (z - u) * u := by
      apply mul_left_cancel₀ h4
      linear_combination he
    have hu : u ≠ 0 := by
      intro h
      exact hb (by simpa only [h, mul_zero] using he')
    refine ⟨hu, ?_⟩
    rw [(div_eq_iff hu).mpr he']
    ring

private theorem cfSum (hc : ringChar K ≠ 2) (h2 : (2 : K) ≠ 0)
    {b : K} (hb : b ≠ 0) (g : K → ℤ) :
    (∑ u ∈ (univ : Finset K).erase 0, g (u + b / u)) =
      ∑ z : K, (quadraticChar K (z ^ 2 - 4 * b) + 1) * g z := by
  rw [← sum_fiberwise' (univ.erase 0) (fun u : K => u + b / u) g]
  apply sum_congr rfl
  intro z _
  rw [sum_const, nsmul_eq_mul, cfFiber hc h2 hb]


private theorem cfNoFixed (hc : ringChar K ≠ 2) {b : K}
    (hb : quadraticChar K b = -1) (z : K) : z ^ 2 - 4 * b ≠ 0 := by
  intro h
  apply quadraticChar_neg_one_iff_not_isSquare.mp hb
  refine (isSquare_iff_exists_sq b).mpr ⟨z / 2, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero 2 (Ring.two_ne_zero hc))]
  linear_combination -h

private theorem cfMod (hc : ringChar K ≠ 2) {a b : K} (hb : b ≠ 0)
    (hd : a ^ 2 - 4 * b ≠ 0) :
    (4 ∣ ∑ z : K, (quadraticChar K (z ^ 2 - 4 * b) + 1) *
      (quadraticChar K (z + a) + 1)) ↔
      quadraticChar K b = -1 ∧ quadraticChar K (a ^ 2 - 4 * b) = -1 := by
  have hsum : 4 ∣ ∑ z : K,
      ((quadraticChar K (z ^ 2 - 4 * b) + 1) * (quadraticChar K (z + a) + 1) -
       (if z = -a then quadraticChar K (z ^ 2 - 4 * b) + 1 else 0) -
       (if z ^ 2 = 4 * b then quadraticChar K (z + a) + 1 else 0)) := by
    apply dvd_sum
    intro z _
    by_cases hz : z = -a
    · subst z
      rw [ite_eq_left rfl, neg_sq, ite_eq_right (sub_ne_zero.mp hd), neg_add_cancel,
        quadraticChar_zero]
      simp
    rw [ite_eq_right hz]
    by_cases hw : z ^ 2 = 4 * b
    · rw [ite_eq_left hw, hw, sub_self, quadraticChar_zero]
      simp
    rw [ite_eq_right hw]
    have hza : z + a ≠ 0 := fun h => hz (by linear_combination h)
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr hw) with h | h <;>
      rcases quadraticChar_dichotomy hza with k | k <;> rw [h, k] <;> norm_num
  rw [sum_sub_distrib, sum_sub_distrib, Fintype.sum_ite_eq', neg_sq, ← sum_filter] at hsum
  by_cases hs : quadraticChar K b = -1
  · have hempty : ((univ : Finset K).filter fun z => z ^ 2 = 4 * b) = ∅ := by
      ext z
      simp only [mem_filter_univ, notMem_empty, iff_false]
      exact sub_ne_zero.mp (cfNoFixed hc hs z)
    rw [hempty, sum_empty] at hsum
    rcases quadraticChar_dichotomy hd with h | h <;> omega
  have hs' := (quadraticChar_dichotomy hb).resolve_right hs
  obtain ⟨v, hv⟩ := (isSquare_iff_exists_sq b).mp
    ((quadraticChar_one_iff_isSquare hb).mp hs')
  let w := 2 * v
  have hw : 4 * b = w ^ 2 := by rw [hv]; dsimp [w]; ring
  have hw0 : w ≠ 0 := mul_ne_zero (Ring.two_ne_zero hc) (by
    intro h
    exact hb (by simpa only [h, zero_pow (by decide : 2 ≠ 0)] using hv))
  have hpair : ((univ : Finset K).filter fun z => z ^ 2 = 4 * b) = {w, -w} := by
    ext z
    rw [mem_filter_univ, hw, sq_eq_sq_iff_eq_or_eq_neg, mem_insert, mem_singleton]
  have hne : w ≠ -w := Ne.symm (mt (Ring.eq_self_iff_eq_zero_of_char_ne_two hc).mp hw0)
  rw [hpair, sum_pair hne] at hsum
  have hprod : a ^ 2 - 4 * b = (w + a) * (-w + a) := by rw [hw]; ring
  rw [hprod] at hd
  have hl := left_ne_zero_of_mul hd
  have hr := right_ne_zero_of_mul hd
  rw [hprod, map_mul] at hsum
  rcases quadraticChar_dichotomy hl with h | h <;>
    rcases quadraticChar_dichotomy hr with k | k <;> rw [h, k] at hsum <;> omega


omit [Fintype K] [DecidableEq K] in
private theorem cfSmooth {A B r : K} (hr : r ^ 3 + A * r + B = 0) :
    4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ↔
      3 * r ^ 2 + A ≠ 0 ∧ (3 * r) ^ 2 - 4 * (3 * r ^ 2 + A) ≠ 0 := by
  have he : 4 * A ^ 3 + 27 * B ^ 2 =
      -((3 * r ^ 2 + A) ^ 2) * ((3 * r) ^ 2 - 4 * (3 * r ^ 2 + A)) := by
    rw [show B = -(r ^ 3 + A * r) by linear_combination hr]
    ring
  rw [he, mul_ne_zero_iff, neg_ne_zero]
  simp only [ne_eq, sq_eq_zero_iff]

private theorem cfAtRoot (hc : ringChar K ≠ 2) {A B r : K}
    (hr : r ^ 3 + A * r + B = 0) (hs : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0) :
    let f := fun x : K => x ^ 3 + A * x + B
    let a := 3 * r
    let b := 3 * r ^ 2 + A
    (((univ : Finset K).filter fun x => f x = 0).card = 1 ↔
      quadraticChar K (a ^ 2 - 4 * b) = -1) ∧
    ((1 + ((univ : Finset (K × K)).filter fun xy => xy.2 ^ 2 = f xy.1).card) % 4 = 2 ↔
      quadraticChar K b = -1 ∧ quadraticChar K (a ^ 2 - 4 * b) = -1) := by
  intro f a b
  obtain ⟨hb, hd⟩ := (cfSmooth hr).mp hs
  change b ≠ 0 at hb
  change a ^ 2 - 4 * b ≠ 0 at hd
  have h2 := Ring.two_ne_zero hc
  have hf (u : K) (hu : u ≠ 0) : f (u + r) = u ^ 2 * (u + b / u + a) := by
    have hx : u ^ 2 * (b / u) = u * b := by
      rw [sq, mul_assoc, mul_div_cancel₀ b hu]
    dsimp [f, a, b]
    dsimp [b] at hx
    linear_combination hr - hx
  constructor
  · let R := (univ : Finset K).filter fun x => f x = 0
    have hm : r ∈ R := (mem_filter_univ r).mpr hr
    have he : (((univ : Finset K).erase 0).filter fun u => u + b / u = -a).card =
        (R.erase r).card := by
      apply card_equiv (Equiv.addRight r)
      intro u
      simp only [R, mem_filter, mem_erase, mem_univ, and_true, true_and]
      change (u ≠ 0 ∧ u + b / u = -a) ↔ (u + r ≠ r ∧ f (u + r) = 0)
      rw [show u + r ≠ r ↔ u ≠ 0 by simp]
      apply and_congr_right
      intro hu
      rw [hf u hu, mul_eq_zero, or_iff_right (pow_ne_zero 2 hu), add_eq_zero_iff_eq_neg]
    have hc' := cfFiber hc h2 hb (-a)
    rw [he, card_erase_of_mem hm, neg_sq] at hc'
    have hp : 0 < R.card := card_pos.mpr ⟨r, hm⟩
    change R.card = 1 ↔ _
    omega
  · have hp := cfPoints hc f
    have hshift := Equiv.sum_comp (Equiv.addRight r) (fun x => quadraticChar K (f x) + 1)
    change (∑ u : K, (quadraticChar K (f (u + r)) + 1)) = _ at hshift
    rw [← hshift, ← add_sum_erase _ _ (mem_univ (0 : K)), zero_add,
      show f r = 0 from hr, quadraticChar_zero] at hp
    have hrest :
        (∑ u ∈ (univ : Finset K).erase 0, (quadraticChar K (f (u + r)) + 1)) =
        ∑ z : K, (quadraticChar K (z ^ 2 - 4 * b) + 1) * (quadraticChar K (z + a) + 1) := by
      rw [← cfSum hc h2 hb (fun z => quadraticChar K (z + a) + 1)]
      apply sum_congr rfl
      intro u hu
      have hu' := (mem_erase.mp hu).1
      rw [hf u hu', map_mul, quadraticChar_sq_one' hu', one_mul]
    rw [hrest] at hp
    rw [← cfMod hc hb hd]
    omega


private theorem cfHasRoot (hc : ringChar K ≠ 2) (f : K → K)
    (ho : (1 + ((univ : Finset (K × K)).filter
      fun xy => xy.2 ^ 2 = f xy.1).card) % 4 = 2) : ∃ r, f r = 0 := by
  by_contra hn
  have he : (2 : ℤ) ∣ ∑ x : K, (quadraticChar K (f x) + 1) := by
    apply dvd_sum
    intro x _
    have hx : f x ≠ 0 := fun h => hn ⟨x, h⟩
    rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> norm_num
  have hp := cfPoints hc f
  omega

private theorem cfCount (hc : ringChar K ≠ 2) (h3 : (3 : K) ≠ 0) :
    4 * ((univ : Finset (K × K)).filter fun br => quadraticChar K br.1 = -1 ∧
      quadraticChar K ((3 * br.2) ^ 2 - 4 * br.1) = -1).card + 1 =
      Fintype.card K ^ 2 := by
  let n := (Fintype.card K : ℤ)
  have hsign (x : K) :
      2 * (if quadraticChar K x = -1 then (1 : ℤ) else 0) +
        (quadraticChar K x + 1) + (if x = 0 then 1 else 0) = 2 := by
    by_cases hx : x = 0
    · subst x
      rw [quadraticChar_zero]
      norm_num
    rcases quadraticChar_dichotomy hx with h | h <;> rw [ite_eq_right hx, h] <;> norm_num
  have hN : 2 * (∑ b : K, if quadraticChar K b = -1 then (1 : ℤ) else 0) = n - 1 := by
    have he := sum_congr (show (univ : Finset K) = univ from rfl) (fun x _ => hsign x)
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib,
      quadraticChar_sum_zero hc, Fintype.sum_ite_eq' (0 : K) (fun _ => (1 : ℤ))] at he
    simp only [sum_const, card_univ, nsmul_eq_mul] at he
    dsimp [n]
    omega
  have hrow (b : K) (hb : quadraticChar K b = -1) :
      2 * (∑ r : K, if quadraticChar K ((3 * r) ^ 2 - 4 * b) = -1 then (1 : ℤ) else 0) =
        n + 1 := by
    have hb0 : b ≠ 0 := by
      intro h
      rw [h, quadraticChar_zero] at hb
      omega
    have htotal := cfSum hc (Ring.two_ne_zero hc) hb0 (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ (0 : K)),
      card_univ] at htotal
    have ht := Equiv.sum_comp (Equiv.mulLeft₀ 3 h3)
      (fun z => quadraticChar K (z ^ 2 - 4 * b) + 1)
    have hs : (∑ r : K, (quadraticChar K ((3 * r) ^ 2 - 4 * b) + 1)) = n - 1 := by
      refine ht.trans ?_
      rw [← htotal, Nat.cast_sub (Fintype.card_pos (α := K)), Nat.cast_one]
    have he := sum_congr (show (univ : Finset K) = univ from rfl)
      (fun r _ => hsign ((3 * r) ^ 2 - 4 * b))
    have hz : (∑ r : K, if (3 * r) ^ 2 - 4 * b = 0 then (1 : ℤ) else 0) = 0 := by
      apply sum_eq_zero
      intro r _
      exact ite_eq_right (cfNoFixed hc hb (3 * r))
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, hs, hz, sum_const, card_univ,
      nsmul_eq_mul] at he
    dsimp [n] at he ⊢
    omega
  have hM :
      2 * (∑ b : K, ∑ r : K, if quadraticChar K b = -1 ∧
          quadraticChar K ((3 * r) ^ 2 - 4 * b) = -1 then (1 : ℤ) else 0) =
        (∑ b : K, if quadraticChar K b = -1 then (1 : ℤ) else 0) * (n + 1) := by
    rw [mul_sum, sum_mul]
    apply sum_congr rfl
    intro b _
    by_cases hb : quadraticChar K b = -1
    · simp only [and_iff_right hb, ite_eq_left hb, one_mul]
      exact hrow b hb
    · rw [ite_eq_right hb, zero_mul, mul_eq_zero]
      right
      apply sum_eq_zero
      intro r _
      exact ite_eq_right (fun h => hb h.1)
  suffices he : (4 : ℤ) * (((univ : Finset (K × K)).filter fun br =>
      quadraticChar K br.1 = -1 ∧ quadraticChar K ((3 * br.2) ^ 2 - 4 * br.1) = -1).card : ℤ)
        + 1 = (Fintype.card K : ℤ) ^ 2 by exact_mod_cast he
  rw [natCast_card_filter, Fintype.sum_prod_type]
  change 4 * (∑ b : K, ∑ r : K, if quadraticChar K b = -1 ∧
    quadraticChar K ((3 * r) ^ 2 - 4 * b) = -1 then (1 : ℤ) else 0) + 1 = n ^ 2
  rw [show (4 : ℤ) = 2 * 2 by norm_num, mul_assoc, hM, ← mul_assoc, hN]
  ring

end

theorem Conjectures.PrimeCertificates.CurveOrderTwoModFour : (by
  classical
  exact
    ∀ (p : ℕ) [Fact p.Prime], 3 < p →
    let S := (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)
    let order := fun a : ZMod p × ZMod p =>
      1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a.1 * xy.1 + a.2)).card

    let test := fun a : ZMod p × ZMod p =>
      let R := (Finset.univ : Finset (ZMod p)).filter fun x => x^3 + a.1*x + a.2 = 0
      R.card = 1 ∧ ∃ x ∈ R, ¬ ∃ y : ZMod p, y^2 = 3*x^2+a.1
    (∀ a ∈ S, (order a % 4 = 2 ↔ test a)) ∧
      4 * (S.filter (fun a => order a % 4 = 2)).card = p^2-1) := by
  classical
  intro p inst hp S order test
  have hc : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    omega
  have h3 : (3 : ZMod p) ≠ 0 := by
    have h := mt (ZMod.natCast_eq_zero_iff 3 p).mp (Nat.not_dvd_of_pos_of_lt (by decide) hp)
    simpa only [Nat.cast_ofNat] using h
  have hns (x : ZMod p) :
      quadraticChar (ZMod p) x = -1 ↔ ¬ ∃ y : ZMod p, y ^ 2 = x := by
    rw [quadraticChar_neg_one_iff_not_isSquare, isSquare_iff_exists_sq]
    exact not_congr (exists_congr fun _ => eq_comm)
  have hcrit : ∀ c ∈ S, order c % 4 = 2 ↔ test c := by
    intro c hs
    have hs' : 4 * c.1 ^ 3 + 27 * c.2 ^ 2 ≠ 0 := (mem_filter.mp hs).2
    constructor
    · intro ho
      obtain ⟨r, hr⟩ := cfHasRoot hc (fun x => x ^ 3 + c.1 * x + c.2) ho
      obtain ⟨hu, hv⟩ := cfAtRoot hc hr hs'
      obtain ⟨hb, hd⟩ := hv.mp ho
      exact ⟨hu.mpr hd, r, mem_filter.mpr ⟨mem_univ _, hr⟩, (hns _).mp hb⟩
    · rintro ⟨hcard, r, hr, hb⟩
      have hr' : r ^ 3 + c.1 * r + c.2 = 0 := (mem_filter.mp hr).2
      obtain ⟨hu, hv⟩ := cfAtRoot hc hr' hs'
      exact hv.mpr ⟨(hns _).mpr hb, hu.mp hcard⟩
  refine ⟨hcrit, ?_⟩
  let P := (univ : Finset (ZMod p × ZMod p)).filter fun br =>
    quadraticChar (ZMod p) br.1 = -1 ∧
      quadraticChar (ZMod p) ((3 * br.2) ^ 2 - 4 * br.1) = -1
  let T := S.filter fun c => order c % 4 = 2
  let C := fun br : ZMod p × ZMod p =>
    (br.1 - 3 * br.2 ^ 2, -(br.2 ^ 3 + (br.1 - 3 * br.2 ^ 2) * br.2))
  have hroot (br : ZMod p × ZMod p) :
      br.2 ^ 3 + (C br).1 * br.2 + (C br).2 = 0 := by
    exact add_neg_cancel _
  have hder (br : ZMod p × ZMod p) : 3 * br.2 ^ 2 + (C br).1 = br.1 := by
    dsimp [C]
    ring
  have hmap (br : ZMod p × ZMod p) (hm : br ∈ P) : C br ∈ T := by
    obtain ⟨hb, hd⟩ := (mem_filter.mp hm).2
    have hs : 4 * (C br).1 ^ 3 + 27 * (C br).2 ^ 2 ≠ 0 := by
      rw [cfSmooth (hroot br), hder]
      constructor
      · intro h
        rw [h, quadraticChar_zero] at hb
        omega
      · exact cfNoFixed hc hb _
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hs⟩, ?_⟩
    apply (cfAtRoot hc (hroot br) hs).2.mpr
    rw [hder]
    exact ⟨hb, hd⟩
  have he : P.card = T.card := by
    refine card_bij (fun br _ => C br) hmap ?_ ?_
    · intro x _ y hy hxy
      change C x = C y at hxy
      obtain ⟨hs, ho⟩ := mem_filter.mp (hmap y hy)
      have ht := (hcrit (C y) hs).mp ho
      have hx := hroot x
      rw [hxy] at hx
      have hr : x.2 = y.2 := card_le_one_iff.mp ht.1.le
        (mem_filter.mpr ⟨mem_univ _, hx⟩) (mem_filter.mpr ⟨mem_univ _, hroot y⟩)
      refine Prod.ext ?_ hr
      calc
        x.1 = 3 * x.2 ^ 2 + (C x).1 := (hder x).symm
        _ = 3 * y.2 ^ 2 + (C y).1 := by rw [hr, hxy]
        _ = y.1 := hder y
    · intro c hm
      obtain ⟨hs, ho⟩ := mem_filter.mp hm
      have hs' : 4 * c.1 ^ 3 + 27 * c.2 ^ 2 ≠ 0 := (mem_filter.mp hs).2
      obtain ⟨r, hr⟩ := cfHasRoot hc (fun x => x ^ 3 + c.1 * x + c.2) ho
      have hbr := (cfAtRoot hc hr hs').2.mp ho
      refine ⟨(3 * r ^ 2 + c.1, r), mem_filter.mpr ⟨mem_univ _, hbr⟩, ?_⟩
      apply Prod.ext
      · dsimp [C]
        ring
      · dsimp [C]
        linear_combination -hr
  have hn := cfCount hc h3
  rw [ZMod.card] at hn
  change 4 * P.card + 1 = p ^ 2 at hn
  change 4 * T.card = p ^ 2 - 1
  omega
