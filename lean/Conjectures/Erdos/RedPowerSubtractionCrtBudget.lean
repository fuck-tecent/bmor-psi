import Mathlib

namespace SubtractionBudget

theorem size_bound {p X : ℕ} (hp : 3 ≤ p) (hx : 1 ≤ X)
    (h : (p:ℝ) ≤ Real.log X) : p + 2^p ≤ X := by
  have hp' : (3:ℝ) ≤ p := by exact_mod_cast hp
  have hx' : (0:ℝ) < X := by exact_mod_cast hx
  have lim : (2:ℝ)^(p+1) ≤ X := by
    apply (Real.log_le_log_iff (by positivity) hx').mp
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
    have h2 : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
    linarith [mul_le_mul_of_nonneg_left h2 (show (0:ℝ) ≤ p + 1 by positivity)]
  have step : 2^(p+1) ≤ X := by exact_mod_cast lim
  rw [pow_succ] at step
  have : p < 2^p := Nat.lt_two_pow_self
  omega

theorem shrink {p : ℕ} (hp : p.Prime) (h : 3 ≤ p) (k : ℕ) :
    ∃ l : ℕ, 0 < l ∧ l ≤ p ∧ 2^k ≡ 2^l [MOD p] := by
  have co : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (by omega)
  have e := Nat.pow_totient_mod (x:=2) (k:=k) hp.one_lt co
  by_cases hz : k % p.totient = 0
  · refine ⟨p.totient,Nat.totient_pos.mpr hp.pos,Nat.totient_le p,?_⟩
    rw [Nat.ModEq,e,hz,pow_zero,Nat.mod_eq_of_lt hp.one_lt,
        Nat.pow_totient_mod_eq_one hp.one_lt co]
  · exact ⟨k % p.totient,Nat.pos_of_ne_zero hz,
      (Nat.mod_lt _ (Nat.totient_pos.mpr hp.pos)).le.trans (Nat.totient_le p),e⟩

theorem escape {n p X : ℕ} (hn : X < n) (hp : p.Prime) (h : 3 ≤ p)
    (hs : p + 2^p ≤ X)
    (hw : ∀ k : ℕ, 0 < k → 2^k < n → (n-2^k).Prime)
    (k : ℕ) : n % p ≠ (2^k) % p := by
  obtain ⟨l,hl,hlp,he⟩ := shrink hp h k
  have sm : 2^l ≤ 2^p := Nat.pow_le_pow_right (by decide) hlp
  intro bad
  have eq : 2^l ≡ n [MOD p] := he.symm.trans (show n ≡ 2^k [MOD p] from bad).symm
  have dv := (Nat.modEq_iff_dvd' (by omega : 2^l ≤ n)).mp eq
  have pr := hw l hl (by omega)
  rcases (Nat.dvd_prime pr).mp dv with h' | h' <;> omega

noncomputable def period (p : ℕ) : ℕ := orderOf (2 : ZMod p)

noncomputable def forbidden (p : ℕ) : Finset ℕ :=
  (Finset.range (period p)).image (fun i : ℕ => (2^i) % p)

noncomputable def allowed (p : ℕ) : Finset ℕ := Finset.range p \ forbidden p

theorem residues (p : ℕ) (hp : 0 < p) :
    (allowed p).card + orderOf (2 : ZMod p) = p := by
  have sub : forbidden p ⊆ Finset.range p := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_range.mpr (Nat.mod_lt _ hp)
  have count : (forbidden p).card = orderOf (2 : ZMod p) := by
    unfold forbidden
    rw [Finset.card_image_of_injOn, Finset.card_range]
    · rfl
    intro a ha b hb eq
    have he : ((2^a:ℕ) : ZMod p) = ((2^b:ℕ):ZMod p) :=
      (ZMod.natCast_eq_natCast_iff _ _ p).mpr eq
    push_cast at he
    exact pow_injOn_Iio_orderOf (x:=(2:ZMod p)) (Finset.mem_range.mp ha)
      (Finset.mem_range.mp hb) he
  rw [← count, allowed, Finset.card_sdiff_add_card_eq_card sub, Finset.card_range]

theorem combine (S : Finset ℕ) (a b : ℕ) (hs : ∀ p ∈ S, Nat.Prime p)
    (he : ∀ p ∈ S, a % p = b % p) : a ≡ b [MOD ∏ p ∈ S, p] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq,Nat.mod_one]
  | @insert p S hn ih =>
    have hp := hs p (Finset.mem_insert_self _ _)
    have ht (q) (hq : q ∈ S) := hs q (Finset.mem_insert_of_mem hq)
    have co : p.Coprime (∏ q ∈ S, q) := by
      refine Nat.coprime_prod_right_iff.mpr ?_
      intro q hq
      exact (Nat.coprime_primes hp (ht q hq)).mpr (by rintro rfl; contradiction)
    rw [Finset.prod_insert hn, ← Nat.modEq_and_modEq_iff_modEq_mul co]
    exact ⟨he p (Finset.mem_insert_self _ _),
      ih ht (fun q hq => he q (Finset.mem_insert_of_mem hq))⟩

theorem countBudget (X : ℕ) (S R : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (bound : ∀ n ∈ R, X < n ∧ n ≤ 2 * X)
    (ha : ∀ n ∈ R, ∀ p ∈ S, ∀ k : ℕ, n % p ≠ (2^k) % p) :
    R.card * (∏ p ∈ S, p) ≤ (X + ∏ p ∈ S, p) * ∏ p ∈ S, (allowed p).card := by
  classical
  let P := ∏ p ∈ S, p
  let D := Fintype.piFinset (fun p : ↥S => allowed p.val)
  let key : ℕ → ℕ × (↥S → ℕ) := fun n => ((n-X)/P, fun p => n % p.val)
  have count : R.card ≤ ((Finset.range (X/P+1)) ×ˢ D).card := by
    apply Finset.card_le_card_of_injOn key
    · intro n hn
      have nb := bound n hn
      refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega : n-X ≤ X))), ?_⟩
      apply Fintype.mem_piFinset.mpr
      intro p
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ (hp p.val p.property).pos),?_⟩
      intro bad
      obtain ⟨k,_,he⟩ := Finset.mem_image.mp bad
      exact ha n hn p.val p.property k he.symm
    · intro a ha' b hb' eq
      have h1 : (a-X)/P = (b-X)/P := congrArg Prod.fst eq
      have h2 (p : ℕ) (h : p ∈ S) : a % p = b % p :=
        congrFun (congrArg Prod.snd eq) ⟨p,h⟩
      have ia := bound a ha'
      have ib := bound b hb'
      have hmod : (a-X) % P = (b-X) % P := by
        apply Nat.ModEq.add_left_cancel' X
        rw [Nat.add_sub_of_le ia.1.le, Nat.add_sub_of_le ib.1.le]
        exact combine S a b hp h2
      have da := Nat.mod_add_div (a-X) P
      have db := Nat.mod_add_div (b-X) P
      rw [hmod,h1] at da
      omega
  have cd : D.card = ∏ p ∈ S, (allowed p).card := by
    unfold D
    rw [Fintype.card_piFinset, ← Finset.attach_eq_univ]
    exact Finset.prod_attach S (fun p => (allowed p).card)
  rw [Finset.card_product,Finset.card_range,cd] at count
  let T := ∏ p ∈ S, (allowed p).card
  calc
    _ ≤ (X/P+1) * T * P := Nat.mul_le_mul_right P count
    _ = (X/P*P + P) * T := by ring
    _ ≤ _ := Nat.mul_le_mul_right T (Nat.add_le_add_right (Nat.div_mul_le_self X P) P)

theorem weightedBudget (X : ℕ) (S R : Finset ℕ) (hp : ∀ p ∈ S, Nat.Prime p)
    (bound : ∀ n ∈ R, X < n ∧ n ≤ 2 * X)
    (ha : ∀ n ∈ R, ∀ p ∈ S, ∀ k : ℕ, n % p ≠ (2^k) % p) :
    (R.card:ℝ) ≤ ((X:ℝ)+(↑(∏ p ∈ S, p):ℝ)) *
        ∏ p ∈ S, (1 - (orderOf (2:ZMod p):ℝ) / p) := by
  let P := ∏ p ∈ S, p
  let A := ∏ p ∈ S, (allowed p).card
  have hpos : 0 < P := Finset.prod_pos fun p h => (hp p h).pos
  have hr : (R.card:ℝ)*P ≤ ((X:ℝ)+P)*A := by
    exact_mod_cast countBudget X S R hp bound ha
  have ratio : (∏ p ∈ S, (1 - (orderOf (2:ZMod p):ℝ)/p)) = (A:ℝ)/P := by
    unfold A P
    rw [Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro p h
    have p0 : (0:ℝ) < p := by exact_mod_cast (hp p h).pos
    have hc : ((allowed p).card:ℝ) + (orderOf (2:ZMod p):ℝ) = p := by
      exact_mod_cast residues p (hp p h).pos
    have e : (p:ℝ) - orderOf (2:ZMod p) = (allowed p).card := by linarith only [hc]
    rw [← div_self p0.ne', ← sub_div, e]
  rw [ratio, ← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ)<P)]
  exact hr

end SubtractionBudget

open SubtractionBudget

theorem Conjectures.Erdos.RedPowerSubtractionCrtBudget : (by
  classical
  exact
    let W := fun n : ℕ => 2 < n ∧ ∀ k : ℕ, 0 < k → 2^k < n → (n-2^k).Prime
    ∀ c : ℝ, 0 < c → c < 1 → ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let S := (Finset.Icc 3 X).filter fun p => Nat.Prime p ∧ (p:ℝ) ≤ c*Real.log X
      let P := ∏ p ∈ S, p
      let R := (Finset.Ioc X (2*X)).filter W
      (∀ n ∈ R, ∀ p ∈ S, ∀ k : ℕ, n % p ≠ (2^k) % p) ∧
      (R.card:ℝ) ≤ ((X:ℝ)+P) *
        ∏ p ∈ S, (1 - (orderOf (2:ZMod p):ℝ)/p)) := by
  classical
  intro W c _ hc
  refine ⟨1, ?_⟩
  intro X hx S P R
  have primes (p) (hp : p ∈ S) : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
  have bound (n) (hn : n ∈ R) : X < n ∧ n ≤ 2*X :=
    Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1
  have ha (n) (hn : n ∈ R) (p) (hp : p ∈ S) (k : ℕ) : n % p ≠ (2^k) % p := by
    obtain ⟨hpx,hpr,hc'⟩ := Finset.mem_filter.mp hp
    have hp3 := (Finset.mem_Icc.mp hpx).1
    have hlog : 0 ≤ Real.log X := Real.log_nonneg (by exact_mod_cast hx)
    have hle : (p:ℝ) ≤ Real.log X :=
      hc'.trans (mul_le_of_le_one_left hlog hc.le)
    exact escape (bound n hn).1 hpr hp3 (size_bound hp3 hx hle) (Finset.mem_filter.mp hn).2.2 k
  exact ⟨ha,weightedBudget X S R primes bound ha⟩
