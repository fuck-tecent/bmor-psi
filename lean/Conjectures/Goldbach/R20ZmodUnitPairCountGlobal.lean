import Mathlib

namespace upc2NS

noncomputable def F (n : ℕ) (c : ZMod n) : ℕ := Nat.card {x : ZMod n // IsUnit x ∧ IsUnit (c - x)}

def H (n v : ℕ) : ℕ :=
  ∏ p ∈ n.primeFactors, p ^ (Nat.factorization n p - 1) * (if p ∣ v then p - 1 else p - 2)

lemma F_one (v : ℕ) : F 1 (v : ZMod 1) = 1 := by
  unfold F
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun a b => Subtype.ext (Subsingleton.elim (α := ZMod 1) _ _)⟩,
    ⟨⟨0, isUnit_of_subsingleton (M := ZMod 1) _, isUnit_of_subsingleton (M := ZMod 1) _⟩⟩⟩

lemma H_one (v : ℕ) : H 1 v = 1 := by simp [H]

lemma H_mul (a b v : ℕ) (h : a.Coprime b) : H (a * b) v = H a v * H b v := by
  unfold H
  rw [Nat.Coprime.primeFactors_mul h, Finset.prod_union h.disjoint_primeFactors]
  congr 1
  · apply Finset.prod_congr rfl
    intro p hp
    have hpb : ¬ p ∣ b := by
      intro hb
      have := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) hb
      rw [h.gcd_eq_one] at this
      exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.mp this)
    rw [Nat.factorization_mul_apply_of_coprime h, Nat.factorization_eq_zero_of_not_dvd hpb, add_zero]
  · apply Finset.prod_congr rfl
    intro p hp
    have hpa : ¬ p ∣ a := by
      intro ha
      have := Nat.dvd_gcd ha (Nat.dvd_of_mem_primeFactors hp)
      rw [h.gcd_eq_one] at this
      exact (Nat.prime_of_mem_primeFactors hp).one_lt.ne' (Nat.dvd_one.mp this)
    rw [Nat.factorization_mul_apply_of_coprime h, Nat.factorization_eq_zero_of_not_dvd hpa, zero_add]

lemma F_mul (a b v : ℕ) (h : a.Coprime b) :
    F (a * b) (v : ZMod (a * b)) = F a (v : ZMod a) * F b (v : ZMod b) := by
  unfold F
  rw [← Nat.card_prod]
  let e := ZMod.chineseRemainder h
  refine Nat.card_congr ((Equiv.subtypeEquiv e.toEquiv ?_).trans
    (Equiv.subtypeProdEquivProd (p := fun y : ZMod a => IsUnit y ∧ IsUnit ((v : ZMod a) - y))
      (q := fun y : ZMod b => IsUnit y ∧ IsUnit ((v : ZMod b) - y))))
  intro x
  have h1 : IsUnit x ↔ IsUnit (e x) := (isUnit_map_iff e x).symm
  have h2 : IsUnit ((v : ZMod (a * b)) - x) ↔ IsUnit (e ((v : ZMod (a * b)) - x)) :=
    (isUnit_map_iff e _).symm
  rw [h1, h2, map_sub, map_natCast, Prod.isUnit_iff, Prod.isUnit_iff]
  simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_natCast, Prod.snd_natCast, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  exact and_and_and_comm

lemma unit_iff (p k : ℕ) (hp : p.Prime) (hk : 0 < k) (x : ZMod (p ^ k)) :
    IsUnit x ↔ ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x ≠ 0 := by
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [ZMod.castHom_apply, ZMod.cast_eq_val, Ne, ZMod.natCast_eq_zero_iff]
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff hk, Nat.coprime_comm, hp.coprime_iff_not_dvd]

lemma core (p k v : ℕ) (hp : p.Prime) (hk : 0 < k) :
    F (p ^ k) (v : ZMod (p ^ k)) = p ^ (k - 1) * (if p ∣ v then p - 1 else p - 2) := by
  classical
  haveI : NeZero (p ^ k) := ⟨pow_ne_zero _ hp.ne_zero⟩
  haveI : Fact p.Prime := ⟨hp⟩
  have hfib : ∀ r : ZMod p, (Finset.univ.filter
      (fun x : ZMod (p ^ k) => ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x = r)).card
        = p ^ (k - 1) := by
    intro r
    have e1 : ∀ r : ZMod p, (Finset.univ.filter
        (fun x : ZMod (p ^ k) => ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x = r)).card =
        (Finset.univ.filter
        (fun x : ZMod (p ^ k) => ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x = 0)).card :=
      fun r => AddMonoidHom.card_fiber_eq_of_mem_range _ (ZMod.castHom_surjective _ r)
        (ZMod.castHom_surjective _ 0)
    have e2 := Finset.card_eq_sum_card_fiberwise
      (f := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))
      (s := (Finset.univ : Finset (ZMod (p ^ k)))) (t := Finset.univ)
      (fun x _ => Finset.mem_coe.2 (Finset.mem_univ _))
    rw [Finset.sum_congr rfl (fun r _ => e1 r), Finset.sum_const, Finset.card_univ,
      Finset.card_univ, ZMod.card, ZMod.card, smul_eq_mul] at e2
    rw [e1 r]
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← e2, ← pow_succ']
    congr 1
    omega
  unfold F
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hs : Finset.univ.filter (fun x : ZMod (p ^ k) => IsUnit x ∧ IsUnit ((v : ZMod (p ^ k)) - x))
      = Finset.univ.filter (fun x => ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x ∈
          Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ (v : ZMod p) - r ≠ 0)) := by
    apply Finset.filter_congr
    intro x _
    rw [unit_iff p k hp hk, unit_iff p k hp hk, Finset.mem_filter, map_sub, map_natCast]
    simp
  rw [hs, Finset.card_eq_sum_card_fiberwise (f := ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p))
    (t := Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ (v : ZMod p) - r ≠ 0))
    (fun x hx => by simpa using hx)]
  have hf : ∀ r ∈ Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ (v : ZMod p) - r ≠ 0),
      (Finset.filter (fun a => ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) a = r)
        (Finset.univ.filter (fun x => ZMod.castHom (dvd_pow_self p hk.ne') (ZMod p) x ∈
          Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ (v : ZMod p) - r ≠ 0)))).card
        = p ^ (k - 1) := by
    intro r hr
    rw [Finset.filter_filter, ← hfib r]
    congr 1
    apply Finset.filter_congr
    intro a _
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hr, h⟩⟩
  rw [Finset.sum_congr rfl hf, Finset.sum_const, smul_eq_mul, mul_comm]
  congr 1
  split_ifs with hv
  · have h0 : (v : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff v p).2 hv
    have : Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ (v : ZMod p) - r ≠ 0)
        = Finset.univ.erase 0 := by
      ext r
      simp [h0]
    rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  · have h0 : (v : ZMod p) ≠ 0 := fun h => hv ((ZMod.natCast_eq_zero_iff v p).1 h)
    have : Finset.univ.filter (fun r : ZMod p => r ≠ 0 ∧ (v : ZMod p) - r ≠ 0)
        = (Finset.univ.erase 0).erase (v : ZMod p) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, sub_eq_zero, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun h => h2 h.symm, h1⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h2, fun h => h1 h.symm⟩
    rw [this, Finset.card_erase_of_mem (by simpa using h0),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega

lemma H_pp (p k v : ℕ) (hp : p.Prime) (hk : 0 < k) :
    H (p ^ k) v = p ^ (k - 1) * (if p ∣ v then p - 1 else p - 2) := by
  unfold H
  rw [Nat.primeFactors_prime_pow hk.ne' hp, Finset.prod_singleton, Nat.factorization_pow,
    Finsupp.smul_apply, hp.factorization_self, smul_eq_mul, mul_one]

theorem main : ∀ n : ℕ, n ≠ 0 → ∀ v : ℕ, F n (v : ZMod n) = H n v := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _ v
    rw [core p k v hp hk, H_pp p k v hp hk]
  | zero => intro hn; exact absurd rfl hn
  | one => intro _ v; rw [F_one, H_one]
  | coprime a b ha hb hab iha ihb =>
    intro _ v
    rw [F_mul a b v hab, H_mul a b v hab, iha (by omega), ihb (by omega)]

lemma dvd_iff (n p : ℕ) [NeZero n] (hpn : p ∣ n) (c : ZMod n) :
    (p : ZMod n) ∣ c ↔ p ∣ c.val := by
  constructor
  · intro h
    have := map_dvd (ZMod.castHom hpn (ZMod p)) h
    rw [map_natCast, ZMod.natCast_self, zero_dvd_iff, ZMod.castHom_apply, ZMod.cast_eq_val,
      ZMod.natCast_eq_zero_iff] at this
    exact this
  · intro h
    obtain ⟨w, hw⟩ := h
    refine ⟨(w : ZMod n), ?_⟩
    rw [← ZMod.natCast_zmod_val c, hw, Nat.cast_mul]

def pairEquiv (n : ℕ) (c : ZMod n) :
    {x : ZMod n × ZMod n // IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c} ≃
      {x : ZMod n // IsUnit x ∧ IsUnit (c - x)} where
  toFun x := ⟨x.1.1, x.2.1, by
    have h : c - x.1.1 = x.1.2 := by rw [sub_eq_iff_eq_add']; exact x.2.2.2.symm
    rw [h]; exact x.2.2.1⟩
  invFun y := ⟨(y.1, c - y.1), y.2.1, y.2.2, by ring⟩
  left_inv x := by
    obtain ⟨⟨a, b⟩, ha, hb, rfl⟩ := x
    apply Subtype.ext
    exact Prod.ext rfl (by show a + b - a = b; ring)
  right_inv y := rfl

end upc2NS

theorem Conjectures.Goldbach.R20ZmodUnitPairCountGlobal : (by
    classical
    exact ∀ (n : ℕ) [NeZero n] (c : ZMod n),
      ((Finset.univ : Finset (ZMod n × ZMod n)).filter
        (fun x => IsUnit x.1 ∧ IsUnit x.2 ∧ x.1 + x.2 = c)).card =
        ∏ p ∈ n.primeFactors, p ^ (Nat.factorization n p - 1) *
          (if (p : ZMod n) ∣ c then p - 1 else p - 2)) := by
  intro n _ c
  rw [← Fintype.card_subtype, Fintype.card_eq_nat_card, Nat.card_congr (upc2NS.pairEquiv n c)]
  have hF : Nat.card {x : ZMod n // IsUnit x ∧ IsUnit (c - x)} = upc2NS.F n c := rfl
  rw [hF]
  conv_lhs => rw [← ZMod.natCast_zmod_val c]
  rw [upc2NS.main n (NeZero.ne n) c.val]
  unfold upc2NS.H
  apply Finset.prod_congr rfl
  intro p hp
  have key := upc2NS.dvd_iff n p (Nat.dvd_of_mem_primeFactors hp) c
  by_cases h : p ∣ c.val
  · have h' := key.2 h
    simp only [h, h', ite_true]
  · have h' : ¬ (p : ZMod n) ∣ c := fun h' => h (key.1 h')
    simp only [h, h', ite_false]
