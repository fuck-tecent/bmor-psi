import Mathlib

namespace SmoothRatio

noncomputable section

def part (n : ℕ) := 2 ^ n.factorization 2 * 3 ^ n.factorization 3

def rest (n : ℕ) := ordCompl[3] (ordCompl[2] n)

lemma part_pos (n : ℕ) : 0 < part n := by
  unfold part
  positivity

lemma decomp (n : ℕ) : part n * rest n = n := by
  have e : (ordCompl[2] n).factorization 3 = n.factorization 3 := by
    rw [Nat.factorization_ordCompl, Finsupp.erase_ne (by decide : 3 ≠ (2 : ℕ))]
  unfold part rest
  rw [mul_assoc, ← e, Nat.ordProj_mul_ordCompl_eq_self, Nat.ordProj_mul_ordCompl_eq_self]

lemma rest_mul (a b : ℕ) : rest (a * b) = rest a * rest b := by
  simp only [rest, Nat.ordCompl_mul]

lemma coprimes {n : ℕ} (hn : n ≠ 0) :
    (rest n).Coprime 2 ∧ (rest n).Coprime 3 := by
  constructor
  · exact (Nat.Coprime.of_dvd_right (Nat.ordCompl_dvd _ 3)
      (Nat.coprime_ordCompl Nat.prime_two hn)).symm
  · exact (Nat.coprime_ordCompl Nat.prime_three (Nat.ordCompl_pos 2 hn).ne').symm

lemma cop12 {n : ℕ} (hn : n ≠ 0) : (rest n).Coprime 12 := by
  obtain ⟨h2, h3⟩ := coprimes hn
  exact (h2.pow_right 2).mul_right h3

def modulus (h : ℕ) := part h * 12

lemma copMod {n : ℕ} (hn : n ≠ 0) (h : ℕ) : (rest n).Coprime (modulus h) := by
  obtain ⟨h2, h3⟩ := coprimes hn
  exact ((h2.pow_right _).mul_right (h3.pow_right _)).mul_right (cop12 hn)

lemma cancelShift {h n m : ℕ} (hh : h ≠ 0)
    (e : n * (m+h) ≡ m * (n+h) [MOD modulus h]) : n ≡ m [MOD 12] := by
  rw [mul_add, mul_add, mul_comm n m, mul_comm n h, mul_comm m h] at e
  have f : h * n ≡ h * m [MOD modulus h] := Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) e
  have g : part h * (rest h * n) ≡ part h * (rest h * m) [MOD part h * 12] := by
    rw [← mul_assoc, ← mul_assoc, decomp]
    exact f
  exact Nat.ModEq.cancel_left_of_coprime (cop12 hh).symm
    (Nat.ModEq.mul_left_cancel' (part_pos h).ne' g)

abbrev Key (J h : ℕ) := ZMod J × ZMod J × Additive (ZMod (modulus h))ˣ

def code (J h n : ℕ) : Key J h :=
  if hn : n ≠ 0 then
    ((n.factorization 2 : ZMod J), (n.factorization 3 : ZMod J),
      Additive.ofMul (ZMod.unitOfCoprime (rest n) (copMod hn h)))
  else 0

lemma code_mul (J h : ℕ) {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    code J h (a*b) = code J h a + code J h b := by
  simp only [code, dite_eq_left ha, dite_eq_left hb, dite_eq_left (mul_ne_zero ha hb),
    Nat.factorization_mul ha hb, Finsupp.add_apply, Nat.cast_add, Prod.mk_add_mk]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  apply Additive.toMul.injective
  apply Units.ext
  simp [rest_mul]

lemma code_coprime (J h : ℕ) {a : ℕ} (ha : a.Coprime 6) :
    (code J h a).1 = 0 ∧ (code J h a).2.1 = 0 ∧
    ((code J h a).2.2.toMul.val : ZMod (modulus h)) = (a : ZMod (modulus h)) := by
  have an : a ≠ 0 := by
    intro he
    subst a
    norm_num at ha
  have h2 := Nat.prime_two.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_right (by decide : 2 ∣ 6) ha).symm
  have h3 := Nat.prime_three.coprime_iff_not_dvd.mp
    (Nat.Coprime.of_dvd_right (by decide : 3 ∣ 6) ha).symm
  have he : rest a = a := by
    rw [rest, (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_two).mpr (.inr h2),
      (Nat.ordCompl_eq_self_iff_zero_or_not_dvd _ Nat.prime_three).mpr (.inr h3)]
  simp [code, an, Nat.factorization_eq_zero_of_not_dvd h2,
    Nat.factorization_eq_zero_of_not_dvd h3, he]

lemma code_period (J h : ℕ) {a b : ℕ} (ha : a.Coprime 6) (hb : b.Coprime 6)
    (he : a % modulus h = b % modulus h) : code J h a = code J h b := by
  obtain ⟨a1, a2, a3⟩ := code_coprime J h ha
  obtain ⟨b1, b2, b3⟩ := code_coprime J h hb
  refine Prod.ext (a1.trans b1.symm) (Prod.ext (a2.trans b2.symm) ?_)
  apply Additive.toMul.injective
  apply Units.ext
  exact a3.trans (((ZMod.natCast_eq_natCast_iff _ _ _).mpr he).trans b3.symm)

lemma recover {J h a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha2 : a.factorization 2 < J) (ha3 : a.factorization 3 < J)
    (hb2 : b.factorization 2 < J) (hb3 : b.factorization 3 < J)
    (he : code J h a = code J h b) : a ≡ b [MOD modulus h] := by
  simp only [code, dite_eq_left ha, dite_eq_left hb, Prod.mk.injEq] at he
  have e2 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he.1).eq_of_lt_of_lt ha2 hb2
  have e3 := ((ZMod.natCast_eq_natCast_iff _ _ _).mp he.2.1).eq_of_lt_of_lt ha3 hb3
  have ep : part a = part b := by rw [part, part, e2, e3]
  have er : rest a ≡ rest b [MOD modulus h] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    exact congrArg (fun x : Additive (ZMod (modulus h))ˣ => x.toMul.val) he.2.2
  have eq := er.mul_left (part a)
  rw [decomp, ep, decomp] at eq
  exact eq

def Good (L h n : ℕ) : Prop :=
  0 < n ∧ ¬ 2^L ∣ n ∧ ¬ 3^L ∣ n ∧ ¬ 2^L ∣ n+h ∧ ¬ 3^L ∣ n+h

lemma small_val {p L a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : ¬ p^L ∣ a) (hb' : ¬ p^L ∣ b) : (a*b).factorization p < L+L := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]
  exact Nat.add_lt_add (lt_of_not_ge (ha' ∘ (hp.pow_dvd_iff_le_factorization ha).mpr))
    (lt_of_not_ge (hb' ∘ (hp.pow_dvd_iff_le_factorization hb).mpr))

def ratio (L h n : ℕ) := code (L+L) h n - code (L+L) h (n+h)

lemma separate {L h n m : ℕ} (hh : h ≠ 0) (hn : Good L h n) (hm : Good L h m)
    (he : ratio L h n = ratio L h m) : n % 12 = m % 12 := by
  obtain ⟨n0,n2,n3,nh2,nh3⟩ := hn
  obtain ⟨m0,m2,m3,mh2,mh3⟩ := hm
  have nh : n+h ≠ 0 := by omega
  have mh : m+h ≠ 0 := by omega
  apply cancelShift hh
  apply recover (J := L+L) (mul_ne_zero n0.ne' mh) (mul_ne_zero m0.ne' nh)
    (small_val Nat.prime_two n0.ne' mh n2 mh2)
    (small_val Nat.prime_three n0.ne' mh n3 mh3)
    (small_val Nat.prime_two m0.ne' nh m2 nh2)
    (small_val Nat.prime_three m0.ne' nh m3 nh3)
  rw [code_mul _ _ n0.ne' mh, code_mul _ _ m0.ne' nh]
  exact sub_eq_sub_iff_add_eq_add.mp he

open scoped Classical in
def indicator (L h r : ℕ) (x : Key (L+L) h) : ℂ :=
  if ∃ m, Good L h m ∧ m % 12 = r ∧ ratio L h m = x then 1 else 0

lemma indicator_good {L h n : ℕ} (r : ℕ) (hh : h ≠ 0) (hn : Good L h n) :
    indicator L h r (ratio L h n) = if n % 12 = r then 1 else 0 := by
  unfold indicator
  have hi : (∃ m, Good L h m ∧ m % 12 = r ∧ ratio L h m = ratio L h n) ↔ n % 12 = r := by
    constructor
    · rintro ⟨m,hm,hr,he⟩
      exact (separate hh hn hm he.symm).trans hr
    · exact fun e => ⟨n,hn,e,rfl⟩
  simp only [hi]

lemma expand {G : Type} [AddCommGroup G] [Finite G] (f : G → ℂ) :
    ∃ (k : ℕ) (z : Fin k → ℂ) (χ : Fin k → AddChar G ℂ),
      ∀ a b : G, ∑ i, z i * χ i a * star (χ i b) = f (a - b) := by
  classical
  let e := (Fintype.equivFin (AddChar G ℂ)).symm
  let B := AddChar.complexBasis G
  refine ⟨_, fun i => B.repr f (e i), e, ?_⟩
  intro a b
  have he := congrFun (B.sum_repr f) (a-b)
  simp only [Fintype.sum_apply, Pi.smul_apply, smul_eq_mul] at he
  refine Eq.trans (Fintype.sum_equiv e _ _ ?_) he
  intro i
  rw [show B (e i) = ⇑(e i) from AddChar.complexBasis_apply (e i), sub_eq_add_neg,
    AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, mul_assoc]
  rfl

def cost (q t n : ℕ) : ℝ := if q ∣ n+t then 1 else 0

lemma cost_nonneg (q t n : ℕ) : 0 ≤ cost q t n := by
  unfold cost
  split <;> norm_num

lemma point_bound {L h n : ℕ} (r : ℕ) (hh : h ≠ 0) (hn : 0 < n) :
    ‖(if n % 12 = r then (1 : ℂ) else 0) - indicator L h r (ratio L h n)‖ ≤
    cost (2^L) 0 n + cost (3^L) 0 n + cost (2^L) h n + cost (3^L) h n := by
  by_cases hg : Good L h n
  · rw [indicator_good r hh hg, sub_self, norm_zero]
    exact add_nonneg (add_nonneg (add_nonneg (cost_nonneg ..) (cost_nonneg ..))
      (cost_nonneg ..)) (cost_nonneg ..)
  have bound : ‖(if n % 12 = r then (1 : ℂ) else 0) - indicator L h r (ratio L h n)‖ ≤ 1 := by
    unfold indicator
    split_ifs <;> norm_num
  apply bound.trans
  have a := cost_nonneg (2^L) 0 n
  have b := cost_nonneg (3^L) 0 n
  have c := cost_nonneg (2^L) h n
  have d := cost_nonneg (3^L) h n
  simp only [Good, hn, true_and, not_and_or, not_not] at hg
  rcases hg with e | e | e | e
  · rw [show cost (2^L) 0 n = 1 by simp [cost,e]]
    linarith
  · rw [show cost (3^L) 0 n = 1 by simp [cost,e]]
    linarith
  · rw [show cost (2^L) h n = 1 by simp [cost,e]]
    linarith
  · rw [show cost (3^L) h n = 1 by simp [cost,e]]
    linarith

lemma count (q t N : ℕ) :
    (∑ n ∈ Finset.Icc 1 N, cost q t n) ≤ (((N+t) / q : ℕ) : ℝ) := by
  let S := (Finset.Icc 1 N).filter fun n => q ∣ n+t
  have hc : S.card ≤ (Finset.Icc 1 ((N+t)/q)).card := by
    apply Finset.card_le_card_of_injOn (fun n => (n+t)/q)
    · intro n hn
      obtain ⟨hn',hd⟩ := Finset.mem_filter.mp hn
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn'
      apply Finset.mem_Icc.mpr
      refine ⟨?_, Nat.div_le_div_right (Nat.add_le_add_right h2 t)⟩
      have hm := Nat.div_mul_cancel hd
      apply Nat.one_le_iff_ne_zero.mpr
      intro hl
      change (n+t)/q = 0 at hl
      rw [hl, zero_mul] at hm
      omega
    · intro n hn m hm he
      have hd := (Finset.mem_filter.mp hn).2
      have hd' := (Finset.mem_filter.mp hm).2
      change (n+t)/q = (m+t)/q at he
      have hmul := congrArg (fun x : ℕ => x*q) he
      simp only [Nat.div_mul_cancel hd, Nat.div_mul_cancel hd'] at hmul
      omega
  rw [Nat.card_Icc, Nat.add_sub_cancel] at hc
  unfold cost
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast hc

lemma cost_bound {ε X : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 8/ε < (L : ℝ))
    {p : ℕ} (hp : 1 < p) {t : ℕ} (ht : (t : ℝ) ≤ X) :
    (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, cost (p^L) t n) ≤ ε*X/4 := by
  apply (count _ _ _).trans
  have hx : 0 ≤ X := (Nat.cast_nonneg t).trans ht
  have hq : (L : ℝ) < ((p^L : ℕ) : ℝ) := by exact_mod_cast Nat.lt_pow_self hp
  have h8 := (div_lt_iff₀ hε).mp (hL.trans hq)
  have hc : ((p^L : ℕ) : ℝ) * (((⌊X⌋₊+t) / p^L : ℕ) : ℝ) ≤ (⌊X⌋₊ : ℝ) + t := by
    exact_mod_cast Nat.mul_div_le (⌊X⌋₊+t) (p^L)
  have hf := Nat.floor_le hx
  apply le_of_mul_le_mul_left _ (lt_of_le_of_lt (Nat.cast_nonneg L) hq)
  linarith [mul_le_mul_of_nonneg_right h8.le hx]

lemma sum_bound {ε X : ℝ} (hε : 0 < ε) {L : ℕ} (hL : 8/ε < (L : ℝ))
    {h : ℕ} (hh : h ≠ 0) (hx : (h : ℝ) ≤ X) (r : ℕ) :
    (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖(if n % 12 = r then (1 : ℂ) else 0) -
      indicator L h r (ratio L h n)‖) ≤ ε*X := by
  have hz : ((0 : ℕ) : ℝ) ≤ X := by
    rw [Nat.cast_zero]
    exact (Nat.cast_nonneg h).trans hx
  refine le_trans (Finset.sum_le_sum fun n hn =>
    point_bound (L := L) r hh (Finset.mem_Icc.mp hn).1) ?_
  simp only [Finset.sum_add_distrib]
  linarith [cost_bound hε hL (by decide : 1 < (2 : ℕ)) hz,
    cost_bound hε hL (by decide : 1 < (3 : ℕ)) hz,
    cost_bound hε hL (by decide : 1 < (2 : ℕ)) hx,
    cost_bound hε hL (by decide : 1 < (3 : ℕ)) hx]

end

end SmoothRatio

open SmoothRatio



theorem Conjectures.Erdos.SmoothTriplesProgressionByMultiplicativeRatioPhases : (by
  classical
  exact let allowed : (ℕ → ℂ) → Prop := fun u =>
      (∀ n : ℕ, 0 < n → ‖u n‖ = 1) ∧
      (∀ a b : ℕ, 0 < a → 0 < b → u (a*b) = u a * u b) ∧
      ∃ M : ℕ, 0 < M ∧ ∀ a b : ℕ, Nat.Coprime a 6 → Nat.Coprime b 6 →
        a % M = b % M → u a = u b
    ∀ h r : ℕ, 0 < h → r < 12 → ∀ ε : ℝ, 0 < ε →
      ∃ (k : ℕ) (z : Fin k → ℂ) (u : Fin k → ℕ → ℂ),
        (∀ i, allowed (u i)) ∧
        ∀ᶠ X : ℝ in Filter.atTop,
          (∑ n ∈ Finset.Icc 1 ⌊X⌋₊, ‖(if n % 12 = r then (1 : ℂ) else 0) -
            ∑ i, z i * u i n * star (u i (n+h))‖) ≤ ε * X) := by
  classical
  intro allowed h r hh _ ε hε
  obtain ⟨L,hL⟩ := exists_nat_gt (8/ε)
  have hLp : 0 < L := by
    have : (0 : ℝ) < L := lt_trans (by positivity) hL
    exact_mod_cast this
  let : NeZero (L+L) := ⟨by omega⟩
  have hM : 0 < modulus h := Nat.mul_pos (part_pos h) (by decide)
  let : NeZero (modulus h) := ⟨hM.ne'⟩
  obtain ⟨k,z,χ,he⟩ := expand (indicator L h r)
  refine ⟨k,z,fun i n => χ i (code (L+L) h n), ?_, ?_⟩
  · intro i
    refine ⟨fun n _ => (χ i).norm_apply _, ?_, modulus h, hM, ?_⟩
    · intro a b ha hb
      simp only [code_mul _ _ ha.ne' hb.ne', AddChar.map_add_eq_mul]
    · intro a b ha hb hab
      exact congrArg (χ i) (code_period _ _ ha hb hab)
  · filter_upwards [Filter.eventually_ge_atTop (h : ℝ)] with X hx
    simp only [he]
    exact sum_bound hε hL hh.ne' hx r
