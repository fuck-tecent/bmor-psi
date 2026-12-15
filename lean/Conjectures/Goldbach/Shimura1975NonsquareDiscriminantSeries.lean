import Mathlib

-- Residue classes, Chinese remaindering and local bounds
noncomputable section
open Finset
namespace Shim
-- Adapted from BlomerPascadiResearch.fixed_square_roots_count in BlomerPascadi2026BilinearKloostermanExceptional.FixedSquareRoots.
theorem fixed_count (n : ℕ) [NeZero n] (D : ℤ) (B : ℕ) (hh : ∀ d : ℕ, d ∣ n → d ∣ 4 * D.natAbs → d ≤ B) :
    (Finset.univ.filter (fun y : ZMod n => y ^ 2 = (D : ZMod n))).card ≤
      n.divisors.card * (B) := by
  classical
  let S := Finset.univ.filter (fun y : ZMod n => y ^ 2 = (D : ZMod n))
  change S.card ≤ _
  obtain hempty | hne := S.eq_empty_or_nonempty
  · simp [hempty]
  obtain ⟨a,ha⟩ := hne
  let x : ℤ := a.val
  let z (y : ZMod n) : ℤ := y.val
  let g (y : ZMod n) := n.gcd (x - z y).natAbs
  let e (y : ZMod n) := n / g y
  let L (y : ZMod n) := (g y).lcm (e y)
  have hn := Nat.pos_of_ne_zero (NeZero.ne n)
  have hxn : (x : ZMod n) ^ 2 = (D : ZMod n) := by
    simpa [x] using (Finset.mem_filter.mp ha).2
  have hzn (y : ZMod n) (hy : y ∈ S) : (z y : ZMod n) ^ 2 = (D : ZMod n) := by
    simpa [z] using (Finset.mem_filter.mp hy).2
  have hgd (y : ZMod n) : g y ∣ n := Nat.gcd_dvd_left ..
  have hge (y : ZMod n) : g y * e y = n := Nat.mul_div_cancel' (hgd _)
  have hgp (y : ZMod n) : 0 < g y := Nat.gcd_pos_of_pos_left _ hn
  have hep (y : ZMod n) : 0 < e y := Nat.div_pos (Nat.le_of_dvd hn (hgd y)) (hgp y)
  have hlp (y : ZMod n) : 0 < L y := Nat.lcm_pos (hgp _) (hep _)
  have hfirst (y : ZMod n) : (g y : ℤ) ∣ x - z y :=
    Int.natCast_dvd.mpr (Nat.gcd_dvd_right ..)
  have hsecond (y : ZMod n) (hy : y ∈ S) : (e y : ℤ) ∣ x + z y := by
    have h : (x + z y) * (x - z y) ≡ 0 * (x - z y) [ZMOD (n : ℤ)] := by
      apply (ZMod.intCast_eq_intCast_iff ..).mp
      push_cast
      linear_combination hxn - hzn y hy
    have he := h.cancel_right_div_gcd (by exact_mod_cast hn)
    have he' : x + z y ≡ 0 [ZMOD (e y : ℤ)] := by
      simpa only [e, g, Int.natCast_ediv, Int.gcd, Int.natAbs_natCast] using he
    simpa only [sub_zero] using he'.symm.dvd
  have hsmall (y : ZMod n) (hy : y ∈ S) : (g y).gcd (e y) ≤ B := by
    let t := (g y).gcd (e y)
    have ht1 : (t : ℤ) ∣ (g y : ℤ) := by exact_mod_cast Nat.gcd_dvd_left (g y) (e y)
    have ht2 : (t : ℤ) ∣ (e y : ℤ) := by exact_mod_cast Nat.gcd_dvd_right (g y) (e y)
    have htx : (t : ℤ) ∣ 2 * x := by
      convert dvd_add (ht1.trans (hfirst y)) (ht2.trans (hsecond y hy)) using 1; ring
    have htn : (t : ℤ) ∣ (n : ℤ) := ht1.trans (by exact_mod_cast hgd y)
    have hdvd : (n : ℤ) ∣ x ^ 2 - D := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp
      simpa only [Int.cast_sub, Int.cast_pow, sub_eq_zero] using hxn
    have htD : (t : ℤ) ∣ 4 * D := by
      convert dvd_sub (dvd_mul_of_dvd_left htx (2*x)) (dvd_mul_of_dvd_right (htn.trans hdvd) 4) using 1; ring
    have hnat := Int.natCast_dvd.mp htD
    simp only [Int.natAbs_mul] at hnat
    exact hh t ((Nat.gcd_dvd_left ..).trans (hgd y)) hnat
  let code (y : ZMod n) := (g y, y.val / L y)
  calc
    S.card ≤ (n.divisors ×ˢ Finset.range (B)).card := by
      apply Finset.card_le_card_of_injOn code
      · intro y hy
        refine Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hgd y,hn.ne'⟩, Finset.mem_range.mpr ?_⟩
        apply Nat.lt_of_lt_of_le _ (hsmall y hy)
        apply (Nat.div_lt_iff_lt_mul (hlp y)).mpr
        rw [show (g y).gcd (e y) * L y = n from (Nat.gcd_mul_lcm ..).trans (hge y)]
        exact ZMod.val_lt y
      · intro u hu v hv heq
        have hgu : g u = g v := congrArg Prod.fst heq
        have heu : e u = e v := by simp only [e, hgu]
        have hlu : L u = L v := by simp only [L, hgu, heu]
        have hmod₁ : (u.val : ℤ) ≡ (v.val : ℤ) [ZMOD (g v : ℤ)] := by
          apply Int.modEq_of_dvd
          have h1 := hfirst u
          rw [hgu] at h1
          convert dvd_sub h1 (hfirst v) using 1; dsimp [z]; ring
        have hmod₂ : (u.val : ℤ) ≡ (v.val : ℤ) [ZMOD (e v : ℤ)] := by
          apply Int.modEq_of_dvd
          have h2 := hsecond u hu
          rw [heu] at h2
          convert dvd_sub (hsecond v hv) h2 using 1; dsimp [z]; ring
        have hm : u.val ≡ v.val [MOD L v] :=
          Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨Int.natCast_modEq_iff.mp hmod₁, Int.natCast_modEq_iff.mp hmod₂⟩
        have hdiv : u.val / L u = v.val / L v := congrArg Prod.snd heq
        rw [hlu] at hdiv
        apply ZMod.val_injective n
        calc
          u.val = u.val % L v + L v * (u.val / L v) := (Nat.mod_add_div ..).symm
          _ = v.val % L v + L v * (v.val / L v) := by rw [show u.val % L v = v.val % L v from hm, hdiv]
          _ = _ := Nat.mod_add_div ..
    _ = _ := by simp

def D (t : ℤ) := t^2 - 4
def rho (t : ℤ) (q : ℕ) := ((range (2*q)).filter
      (fun b : ℕ => Int.ModEq (4*(q : ℤ)) ((b : ℤ)^2+4) (t^2))).card
def R (t : ℤ) (q : ℕ) [NeZero q] :=
  (univ.filter (fun x : ZMod q => x^2 = (D t : ZMod q))).card

lemma crt (t : ℤ) {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    R t (m*n) = R t m * R t n := by
  unfold R
  rw [← card_product]
  let e := ZMod.chineseRemainder h
  apply card_bij' (fun x _ => e x) (fun y _ => e.symm y)
  · intro a ha
    have he := congrArg e (mem_filter.mp ha).2
    rw [map_pow, map_intCast] at he
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, congrArg Prod.fst he⟩,
      mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd he⟩⟩
  · intro b hb
    obtain ⟨hl,hr⟩ := mem_product.mp hb
    refine mem_filter.mpr ⟨mem_univ _, e.injective ?_⟩
    rw [map_pow,map_intCast,e.apply_symm_apply]
    exact Prod.ext (mem_filter.mp hl).2 (mem_filter.mp hr).2
  · exact fun a _ => e.symm_apply_apply a
  · exact fun b _ => e.apply_symm_apply b

lemma double (t : ℤ) (q : ℕ) [NeZero q] : R t (4*q) = 2 * rho t q := by
  let P (b : ℕ) := Int.ModEq (4*(q : ℤ)) ((b : ℤ)^2+4) (t^2)
  have hP (b : ℕ) : P b ↔ (b : ZMod (4*q))^2 = (D t : ZMod (4*q)) := by
    unfold P
    rw [show 4*(q:ℤ) = ((4*q : ℕ) : ℤ) by push_cast; rfl,
      ← ZMod.intCast_eq_intCast_iff]
    unfold D
    push_cast
    exact eq_sub_iff_add_eq.symm
  have hper (b : ℕ) : P (2*q+b) ↔ P b := by
    have he : Int.ModEq (4*(q : ℤ)) (((2*q+b:ℕ) : ℤ)^2+4) ((b : ℤ)^2+4) := by
      apply Int.modEq_of_dvd
      refine ⟨-((q:ℤ)+b), ?_⟩
      push_cast
      ring
    exact ⟨fun hh => he.symm.trans hh, fun hh => he.trans hh⟩
  calc
    _ = ((range (4*q)).filter P).card := by
      symm
      unfold R
      apply card_bij' (fun (b : ℕ) _ => (b : ZMod (4*q))) (fun x _ => x.val)
      · exact fun b hb => mem_filter.mpr ⟨mem_univ _, (hP b).mp (mem_filter.mp hb).2⟩
      · intro x hx
        refine mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt x), (hP _).mpr ?_⟩
        rw [ZMod.natCast_zmod_val]
        exact (mem_filter.mp hx).2
      · exact fun b hb => ZMod.val_natCast_of_lt (mem_range.mp (mem_filter.mp hb).1)
      · exact fun x _ => ZMod.natCast_zmod_val x
    _ = _ := by
      change _ = 2 * ((range (2*q)).filter P).card
      simp only [card_filter]
      rw [show 4*q = 2*q+2*q by omega, sum_range_add, two_mul (∑ i ∈ range (2*q), if P i then 1 else 0)]
      congr 1
      apply sum_congr rfl
      intro i hi
      simp only [hper]

lemma rho_one (t : ℤ) : rho t 1 = 1 := by
  have h : t^2 ≡ 0 [ZMOD 4] ∨ t^2 ≡ 1 [ZMOD 4] := by
    have he := (Int.mod_modEq t 4).pow 2
    have h := Int.emod_nonneg t (by decide : (4:ℤ) ≠ 0)
    have h' := Int.emod_lt_of_pos t (by decide : (0:ℤ) < 4)
    interval_cases t % 4 <;> first | exact Or.inl (he.symm.trans (by decide)) | exact Or.inr (he.symm.trans (by decide))
  unfold rho
  rw [card_filter]
  rcases h with h|h <;> unfold Int.ModEq at * <;> norm_num [sum_range_succ, h] <;> decide

lemma rho_odd_mul (t : ℤ) {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) (ho : Odd n) :
    rho t (m*n) = rho t m * R t n := by
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  have hc : Nat.Coprime 4 n := (Nat.coprime_two_left.mpr ho).pow_left 2
  have H := crt t (hc.mul_left h)
  rw [← double, ← mul_assoc 2, ← double, ← H]
  congr 1
  exact (mul_assoc _ _ _).symm

lemma rho_odd (t : ℤ) {n : ℕ} [NeZero n] (ho : Odd n) : rho t n = R t n := by
  simpa [rho_one] using rho_odd_mul t (Nat.coprime_one_left n) ho

lemma rho_mul (t : ℤ) {m n : ℕ} [NeZero m] [NeZero n] (h : m.Coprime n) :
    rho t (m*n) = rho t m * rho t n := by
  have hh : Odd m ∨ Odd n := by
    by_contra hn
    rw [not_or,Nat.odd_iff,Nat.odd_iff] at hn
    have H := Nat.dvd_gcd (show 2 ∣ m by omega)
      (show 2 ∣ n by omega)
    rw [h.gcd_eq_one] at H
    omega
  rcases hh with ho|ho
  · rw [mul_comm, rho_odd_mul t h.symm ho, ← rho_odd t ho, mul_comm]
  · rw [rho_odd_mul t h ho, ← rho_odd t ho]
def frozen (t : ℤ) (q : ℕ) : ℕ := by
  classical
  exact ((Finset.range (2*q)).filter
      (fun b => Int.ModEq (4*(q : ℤ)) ((b : ℤ)^2+4) (t^2))).card
lemma frozen_eq (t : ℤ) (q : ℕ) : frozen t q = rho t q := by
  classical
  unfold frozen rho
  symm
  apply card_bij (fun (b : ℕ) _ => (b : ℤ))
  · intro a ha
    simp at ha ⊢
    exact ha
  · exact fun a _ b _ h => Int.ofNat_inj.mp h
  · intro b hb
    simp at hb
    obtain ⟨⟨a, ha, rfl⟩,he⟩ := hb
    exact ⟨a, mem_filter.mpr ⟨mem_range.mpr ha, he⟩, rfl⟩

def M (t : ℤ) := 4 * (D t).natAbs
lemma mpos {t : ℤ} (ht : t^2 ≠ 4) : 0 < M t :=
  Nat.mul_pos (by decide) (Int.natAbs_pos.mpr (sub_ne_zero.mpr ht))

lemma globalBound {t : ℤ} (ht : t^2 ≠ 4) (n : ℕ) [NeZero n] :
    rho t n ≤ n.divisors.card * (3 * M t) := by
  have hh := fixed_count (4*n) (D t) (M t) (fun d _ hd => Nat.le_of_dvd (mpos ht) hd)
  change R t (4*n) ≤ _ at hh
  rw [double] at hh
  have hd : (4*n).divisors.card ≤ (4:ℕ).divisors.card * n.divisors.card := by
    rw [← card_product]
    apply card_le_card_of_surjOn (fun x : ℕ × ℕ => x.1*x.2)
    intro d hd
    obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hd)
    exact ⟨(a,b), mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨ha,by decide⟩,
      Nat.mem_divisors.mpr ⟨hb,NeZero.ne n⟩⟩,he⟩
  rw [show (4:ℕ).divisors.card = 3 by decide] at hd
  exact (show rho t n ≤ 2 * rho t n by omega).trans (hh.trans
    ((Nat.mul_le_mul_right _ hd).trans_eq (by ring)))

lemma localBound {t : ℤ} (ht : t^2 ≠ 4) {p : ℕ} (hp : p.Prime) (k : ℕ) :
    rho t (p^k) ≤ (k+3) * p^((M t).factorization p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hb (e : ℕ) : R t (p^e) ≤ (e+1) * p^((M t).factorization p) := by
    have hh := fixed_count (p^e) (D t) (p^((M t).factorization p)) (by
      intro d hd h
      obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp hd
      exact Nat.le_of_dvd (pow_pos hp.pos _) ((hp.pow_dvd_iff_dvd_ordProj (mpos ht).ne').mp h))
    rw [Nat.divisors_prime_pow hp,card_map,card_range] at hh
    exact hh
  rcases hp.eq_two_or_odd with rfl|ho
  · have h := hb (k+2)
    have he : R t (2^(k+2)) = R t (4*2^k) := by congr 1; ring
    rw [he, double, show k+2+1=k+3 by omega] at h
    omega
  · rw [rho_odd t (n := p^k) ((Nat.odd_iff.mpr ho).pow)]
    exact (hb k).trans (Nat.mul_le_mul_right _ (by omega))
end Shim
end

-- The nonprincipal Jacobi character on odd arguments
noncomputable section
namespace Shim
open Finset

-- Jacobi nonresidue argument adapted from HeathBrownLi2017PrimesA2PlusP4.CharacterSumBound.
lemma jacneg {m : ℕ} [NeZero m] (hodd : Odd m) (hnsq : ¬ IsSquare m) :
    ∃ x : ℕ, jacobiSym x m = -1 := by
  have hm_pos : 0 < m := NeZero.pos m
  have hex_p : ∃ p ∈ m.primeFactors, Odd (m.factorization p) := by
    by_contra hall
    push Not at hall
    apply hnsq
    refine ⟨∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2), ?_⟩
    have hprod := Nat.prod_factorization_pow_eq_self hm_pos.ne'
    rw [Finsupp.prod, Nat.support_factorization] at hprod
    rw [← Finset.prod_mul_distrib]
    symm
    calc ∏ p ∈ m.primeFactors, p ^ (m.factorization p / 2) * p ^ (m.factorization p / 2)
        = ∏ p ∈ m.primeFactors, p ^ (m.factorization p) := by
          apply Finset.prod_congr rfl
          intro p hp
          rw [← pow_add]
          congr 1
          rcases hall p hp with ⟨k, hk⟩
          omega
      _ = m := hprod
  rcases hex_p with ⟨p, hp_mem, hp_odd⟩
  have hp : Nat.Prime p := Nat.prime_of_mem_primeFactors hp_mem
  have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactors hp_mem
  have hp_ne2 : p ≠ 2 := by
    intro h2; subst h2
    have : ¬ Odd m := by
      rcases hp_dvd with ⟨k, rfl⟩
      rw [Nat.odd_iff]; omega
    exact this hodd
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one (F := ZMod p) (by rw [ZMod.ringChar_zmod_n]; exact hp_ne2)
  set a₀ : ℤ := (u.val : ℤ)
  have ha₀ : legendreSym p a₀ = -1 := by
    change quadraticChar (ZMod p) ((u.val : ℤ) : ZMod p) = -1
    simpa [Int.cast_natCast, ZMod.natCast_zmod_val] using hu
  set e := m.factorization p
  set m₁ := p ^ e
  set m₂ := m / m₁
  have hm₁_dvd : m₁ ∣ m := Nat.ordProj_dvd m p
  have hm_eq : m = m₁ * m₂ := (Nat.mul_div_cancel' hm₁_dvd).symm
  have hcop12 : Nat.Coprime m₁ m₂ := by
    have hp_ndvd : ¬ p ∣ m₂ := Nat.not_dvd_ordCompl hp hm_pos.ne'
    exact (hp.coprime_iff_not_dvd.mpr hp_ndvd).pow_left e
  set r₁ : ℕ := (a₀ % p).toNat
  have hr₁_eq : (r₁ : ℤ) ≡ a₀ [ZMOD (p : ℤ)] := by
    have hnn : 0 ≤ a₀ % p := Int.emod_nonneg a₀ (by exact_mod_cast hp.ne_zero)
    dsimp only [r₁]
    rw [Int.toNat_of_nonneg hnn]
    exact Int.mod_modEq a₀ p
  obtain ⟨x, hx1, hx2⟩ := Nat.chineseRemainder hcop12 r₁ 1
  have hjac_m₁ : jacobiSym (x : ℤ) m₁ = -1 := by
    dsimp only [m₁]
    rw [jacobiSym.pow_right]
    have hx_mod_p : (x : ℤ) % (p : ℤ) = a₀ % (p : ℤ) := by
      have he1 : 1 ≤ e := by
        have : e ≠ 0 := by
          intro h0
          rw [h0] at hp_odd
          exact Nat.not_odd_zero hp_odd
        omega
      have hp_dvd_m₁ : p ∣ m₁ := dvd_pow_self p (by omega)
      have hx_mod : x ≡ r₁ [MOD p] := hx1.of_dvd hp_dvd_m₁
      have hx_zmod : (x : ℤ) ≡ (r₁ : ℤ) [ZMOD (p : ℤ)] := Int.natCast_modEq_iff.mpr hx_mod
      exact hx_zmod.trans hr₁_eq
    have hjp : jacobiSym (x : ℤ) p = -1 := by
      have h1 : jacobiSym (x : ℤ) p = jacobiSym a₀ p := jacobiSym.mod_left' hx_mod_p
      rw [h1, ← jacobiSym.legendreSym.to_jacobiSym]
      exact ha₀
    rw [hjp]
    exact hp_odd.neg_one_pow
  have hjac_m₂ : jacobiSym (x : ℤ) m₂ = 1 := by
    have hx_zmod : (x : ℤ) % (m₂ : ℤ) = (1 : ℤ) % (m₂ : ℤ) :=
      Int.natCast_modEq_iff.mpr hx2
    rw [jacobiSym.mod_left' hx_zmod, jacobiSym.one_left]
  have hm₂_pos : 0 < m₂ := Nat.div_pos (Nat.le_of_dvd hm_pos hm₁_dvd) (pow_pos hp.pos e)
  have : NeZero m₂ := ⟨hm₂_pos.ne'⟩
  have hjac_m : jacobiSym (x : ℤ) m = -1 := by
    rw [hm_eq, jacobiSym.mul_right, hjac_m₁, hjac_m₂, mul_one]
  exact ⟨x,hjac_m⟩

lemma jacnegD {t : ℤ} (ht : t^2 ≠ 4) : ∃ n : ℕ, Odd n ∧ jacobiSym (D t) n = -1 := by
  by_cases h : t^2 < 4
  · have hh : -1 ≤ t ∧ t ≤ 1 := by constructor <;> nlinarith
    refine ⟨11,by decide,?_⟩
    obtain ⟨hl,hr⟩ := hh
    interval_cases t <;> norm_num [D]
  have hd : 0 < D t := by unfold D; omega
  have ha : ((D t).natAbs : ℤ) = D t := Int.natAbs_of_nonneg hd.le
  obtain ⟨k,m,hm,he⟩ := Nat.exists_eq_two_pow_mul_odd (Int.natAbs_ne_zero.mpr hd.ne')
  have : NeZero m := ⟨by have := Nat.odd_iff.mp hm; omega⟩
  have hc : Nat.Coprime 8 m := (Nat.coprime_two_left.mpr hm).pow_left 3
  have form (n : ℕ) (hn : n % 4 = 1) :
      jacobiSym (D t) n = (ZMod.χ₈ n)^k * jacobiSym n m := by
    have ho : Odd n := Nat.odd_iff.mpr (by omega)
    rw [← ha, he, Nat.cast_mul, Nat.cast_pow, jacobiSym.mul_left,
      jacobiSym.pow_left, Nat.cast_ofNat, jacobiSym.at_two ho,
      jacobiSym.quadratic_reciprocity_one_mod_four' hm hn]
  by_cases hs : IsSquare m
  · have hk : Odd k := by
      by_contra hh
      obtain ⟨u,hu⟩ := Nat.not_odd_iff_even.mp hh
      obtain ⟨w,hw⟩ := hs
      rw [hu,pow_add,hw, mul_mul_mul_comm] at he
      rw [he, Nat.cast_mul] at ha
      let v : ℤ := ↑(2^u*w : ℕ)
      have hv : 0 ≤ v := by unfold v; positivity
      change v*v = t^2-4 at ha
      have hab : |t| ≥ 3 := by unfold D at hd; nlinarith [sq_abs t, abs_nonneg t]
      have hl : v < |t| := by nlinarith [sq_abs t]
      nlinarith [sq_abs t]
    obtain ⟨n,hn,hn'⟩ := Nat.chineseRemainder hc 5 1
    change n % 8 = 5 at hn
    refine ⟨n,Nat.odd_iff.mpr (by omega),?_⟩
    rw [form n (by omega),jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hn'),
      Nat.cast_one, jacobiSym.one_left,mul_one,ZMod.χ₈_nat_eq_if_mod_eight,
      ite_eq_right (by omega), ite_eq_right (by omega), hk.neg_one_pow]
  · obtain ⟨x,hx⟩ := jacneg hm hs
    obtain ⟨n,hn,hn'⟩ := Nat.chineseRemainder hc 1 x
    change n % 8 = 1 at hn
    refine ⟨n,Nat.odd_iff.mpr (by omega),?_⟩
    rw [form n (by omega),jacobiSym.mod_left' (Int.natCast_modEq_iff.mpr hn'),
      hx,ZMod.χ₈_nat_eq_if_mod_eight,ite_eq_right (by omega),ite_eq_left (by omega),one_pow,one_mul]

def J (t : ℤ) (n : ℕ) : ℂ := if Odd n then (jacobiSym (D t) n : ℂ) else 0

lemma Jmod (t : ℤ) (n : ℕ) : J t (n % M t) = J t n := by
  have ho : Odd (n % M t) ↔ Odd n := by
    rw [Nat.odd_iff,Nat.odd_iff,Nat.mod_mod_of_dvd _ (show 2 ∣ M t from
      dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)]
  unfold J
  split_ifs with h h' h'
  · unfold M; rw [← jacobiSym.mod_right (D t) h']
  · exact (h' (ho.mp h)).elim
  · exact (h (ho.mpr h')).elim
  · rfl

lemma Jmul (t : ℤ) (m n : ℕ) : J t (m*n) = J t m * J t n := by
  unfold J
  simp only [Nat.odd_mul]
  by_cases h : Odd m
  · by_cases hn : Odd n
    · have hm0 : m ≠ 0 := by have := Nat.odd_iff.mp h; omega
      have hn0 : n ≠ 0 := by have := Nat.odd_iff.mp hn; omega
      simp [h, hn, jacobiSym.mul_right' (D t) hm0 hn0]
    · simp [hn]
  · simp [h]

lemma Junit (t : ℤ) (n : ℕ) (h : J t n ≠ 0) : n.Coprime (M t) := by
  unfold J at h
  split at h
  next ho =>
    have hn : jacobiSym (D t) n ≠ 0 := by exact_mod_cast h
    have hc := not_not.mp (fun hc => hn (jacobiSym.eq_zero_iff.mpr ⟨by have := Nat.odd_iff.mp ho; omega,hc⟩))
    rw [Int.gcd_def,Int.natAbs_natCast] at hc
    exact ((Nat.coprime_two_left.mpr ho).symm.pow_right 2).mul_right (Nat.Coprime.symm hc)
  · contradiction

def chi (t : ℤ) [NeZero (M t)] : DirichletCharacter ℂ (M t) where
  toFun a := J t a.val
  map_one' := by
    rw [← Nat.cast_one (R := ZMod (M t)), ZMod.val_natCast,Jmod]
    simp [J]
  map_mul' a b := by rw [ZMod.val_mul,Jmod,Jmul]
  map_nonunit' a ha := by
    by_contra hn
    apply ha
    simpa using (ZMod.isUnit_iff_coprime _ _).mpr (Junit t _ hn)

lemma chi_val (t : ℤ) [NeZero (M t)] (n : ℕ) : chi t n = J t n := by
  change J t (n : ZMod (M t)).val = _
  rw [ZMod.val_natCast,Jmod]

lemma nonprincipal {t : ℤ} [NeZero (M t)] (ht : t^2 ≠ 4) : chi t ≠ 1 := by
  obtain ⟨n,ho,h⟩ := jacnegD ht
  have he : J t n = -1 := by simp [J,ho,h]
  have hu := (ZMod.isUnit_iff_coprime _ _).mpr (Junit t n (by rw [he]; norm_num))
  intro H
  have hx := chi_val t n
  rw [H,MulChar.one_apply hu,he] at hx
  norm_num at hx
end Shim
end

-- Unique lifting at the unramified odd primes
noncomputable section
namespace Shim
open Finset

lemma lift_root {p : ℕ} [Fact p.Prime] {d : ℤ} (h : (d : ZMod p) ≠ 0)
    (h2 : (2 : ZMod p) ≠ 0) (a : ZMod p) (ha : a^2 = (d : ZMod p)) (k : ℕ) :
    ∃ x : ℤ, (x : ZMod p) = a ∧ (p : ℤ)^(k+1) ∣ x^2-d := by
  induction k with
  | zero =>
    obtain ⟨x,rfl⟩ := ZMod.intCast_surjective a
    refine ⟨x,rfl,?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    exact sub_eq_zero.mpr ha
  | succ k ih =>
    obtain ⟨x,hx,b,hb⟩ := ih
    have h0 : 2 * a ≠ 0 := mul_ne_zero h2 (by intro he; simp [he] at ha; exact h ha.symm)
    obtain ⟨u,hu⟩ := ZMod.intCast_surjective (-(b:ZMod p)/(2*a))
    have hh : (p:ℤ) ∣ b + 2*x*u := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hx,hu,mul_div_cancel₀ _ h0,add_neg_cancel]
    obtain ⟨c,hc⟩ := hh
    refine ⟨x + (p:ℤ)^(k+1)*u, by simp [hx], c+(p:ℤ)^k*u^2, ?_⟩
    linear_combination hb + (p:ℤ)^(k+1)*hc

lemma good_count {t : ℤ} {p : ℕ} [fp : Fact p.Prime] (hp : ¬p ∣ M t) (k : ℕ) :
    (rho t (p^(k+1)) : ℤ) = jacobiSym (D t) p + 1 := by
  have h2 : p ≠ 2 := by
    intro he
    exact hp (he.symm ▸ (show 2 ∣ M t from dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _))
  have h2' : (2 : ZMod p) ≠ 0 := by
    simpa using (show (↑(2:ℕ) : ZMod p) ≠ 0 by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd => h2 ((Nat.prime_dvd_prime_iff_eq fp.out Nat.prime_two).mp hd))
  have h : (D t : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    exact fun hd => hp (dvd_mul_of_dvd_right hd _)
  rw [rho_odd t (n := p^(k+1)) (fp.out.odd_of_ne_two h2).pow,
      ← jacobiSym.legendreSym.to_jacobiSym, ← legendreSym.card_sqrts p h2]
  congr 1
  let e := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero k)) (ZMod p)
  unfold R
  apply card_bij (fun x _ => e x)
  · intro x hx
    have he := congrArg e (mem_filter.mp hx).2
    rw [map_pow,map_intCast] at he
    exact Set.mem_toFinset.mpr he
  · intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    have he' := congrArg e hx'
    rw [map_pow,map_intCast] at he'
    have hn : e (x+y) ≠ 0 := by
      rw [map_add,← he,← two_mul]
      exact mul_ne_zero h2' (by intro hz; simp [hz] at he'; exact h he'.symm)
    have hu : IsUnit (x+y) := by
      generalize x+y = z at hn ⊢
      rw [← ZMod.natCast_zmod_val z] at hn ⊢
      rw [map_natCast,Ne,ZMod.natCast_eq_zero_iff] at hn
      exact (ZMod.isUnit_natCast_iff_not_dvd_pow fp.out (by omega)).mpr hn
    apply hu.mul_left_cancel
    linear_combination hx' - hy'
  · intro a ha
    obtain ⟨x,hx,hd⟩ := lift_root h h2' a (Set.mem_toFinset.mp ha) k
    refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,by rw [map_intCast,hx]⟩
    rw [← sub_eq_zero, ← Int.cast_pow, ← Int.cast_sub,ZMod.intCast_zmod_eq_zero_iff_dvd,
      Nat.cast_pow]
    exact hd
end Shim
end

-- Euler products in the half-plane of absolute convergence
noncomputable section
open Finset
namespace Shim

def X (p : ℕ) (s : ℂ) := (p:ℂ)^(-s)
def raw (t : ℤ) (s : ℂ) (n : ℕ) := (rho t n : ℂ) * X n s
def F (t : ℤ) (p : ℕ) (s : ℂ) := ∑' k : ℕ, (rho t (p^k) : ℂ) * X p s ^ k
def C (t : ℤ) (p : ℕ) (s : ℂ) := F t p s * (1-J t p * X p s) / (1 + X p s)
def B (t : ℤ) (s : ℂ) := ∏ p ∈ (M t).primeFactors, C t p s

lemma raw_sum {t : ℤ} (ht : t^2 ≠ 4) {s : ℂ} (hs : 1 < s.re) : Summable (raw t s) := by
  have h := LSeriesSummable_one_iff.mpr hs
  have h' : Summable fun n : ℕ => (n.divisors.card:ℂ) * X n s := by
    have he := h.convolution h
    unfold LSeriesSummable at he
    refine he.congr (fun n => ?_)
    rw [LSeries.term_of_ne_zero' (Complex.ne_zero_of_one_lt_re hs), LSeries.convolution_def]
    dsimp only
    rw [
      Nat.sum_divisorsAntidiagonal (fun i j => (1 : ℕ → ℂ) i * (1 : ℕ → ℂ) j)]
    simp [X,Complex.cpow_neg,div_eq_mul_inv]
  apply Summable.of_norm_bounded (h'.norm.mul_left (3*(M t:ℝ)))
  intro n
  by_cases hn : n = 0
  · simp [hn,raw,rho]
  have : NeZero n := ⟨hn⟩
  simp only [raw,norm_mul,Complex.norm_natCast]
  rw [← mul_assoc, mul_comm (3 * _)]
  gcongr
  exact_mod_cast globalBound ht n

lemma raw_prod {t : ℤ} (ht : t^2 ≠ 4) {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes => F t p s) (∑' n, raw t s n) := by
  let f := riemannZetaSummandHom (Complex.ne_zero_of_one_lt_re hs)
  have hmul {m n : ℕ} (hc : m.Coprime n) : raw t s (m*n) = raw t s m * raw t s n := by
    by_cases hm : m = 0
    · simp [hm,raw,rho]
    by_cases hn : n = 0
    · simp [hn,raw,rho]
    have : NeZero m := ⟨hm⟩
    have : NeZero n := ⟨hn⟩
    have he : X (m*n) s = X m s * X n s := map_mul f _ _
    rw [raw,he,rho_mul t hc,Nat.cast_mul,raw,raw]
    ring
  have H := EulerProduct.eulerProduct_hasProd (f := raw t s)
    (by simp [raw,rho_one,X]) (fun hc => hmul hc) (raw_sum ht hs).norm (by simp [raw,rho])
  apply H.congr_fun
  intro p
  unfold F
  apply tsum_congr
  intro k
  have he : X (p.val^k) s = X p s ^ k := map_pow f _ _
  rw [raw,he]

lemma X_lt {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : ‖X p s‖ < 1 := by
  rw [X,Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs)

lemma plusX {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) : 1 + X p s ≠ 0 := by
  intro h
  have he : X p s = -1 := by linear_combination h
  simpa [he] using X_lt hp hs

lemma good_corr {t : ℤ} {p : ℕ} (hp : p.Prime) (hg : ¬ p ∣ M t)
    {s : ℂ} (hs : 0 < s.re) : C t p s = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by
    rintro rfl
    exact hg (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _)
  have hn : (D t : ZMod p) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_dvd]
    exact fun hd => hg (dvd_mul_of_dvd_right hd _)
  have hj : J t p ^ 2 = 1 := by
    rw [J,ite_eq_left (hp.odd_of_ne_two h2),← jacobiSym.legendreSym.to_jacobiSym]
    exact_mod_cast legendreSym.sq_one p hn
  have hcount (k : ℕ) : (rho t (p^(k+1)):ℂ) = J t p + 1 := by
    rw [J,ite_eq_left (hp.odd_of_ne_two h2)]
    exact_mod_cast good_count hg k
  have hgeo := hasSum_geometric_of_norm_lt_one (X_lt hp hs)
  have he : F t p s = 1 + ((J t p + 1) * X p s) * (1-X p s)⁻¹ := by
    have hh := hgeo.mul_left ((J t p + 1) * X p s)
    have htail : HasSum (fun k : ℕ => (rho t (p^(k+1)):ℂ) * X p s ^ (k+1))
        (((J t p + 1) * X p s) * (1-X p s)⁻¹) := by
      convert hh using 1
      ext k
      rw [hcount,pow_succ]
      ring
    have hsum := (summable_nat_add_iff (f := fun k => (rho t (p^k):ℂ) * X p s ^ k) 1).mp htail.summable
    rw [F,hsum.tsum_eq_zero_add,htail.tsum_eq]
    simp [rho_one]
  have hx : 1 - X p s ≠ 0 := sub_ne_zero.mpr (by
    intro h; simpa [← h] using X_lt hp hs)
  rw [C,he,div_eq_iff (plusX hp hs),one_mul]
  field_simp
  linear_combination - X p s ^ 2 * hj

lemma corr_prod {t : ℤ} (ht : t^2 ≠ 4) {s : ℂ} (hs : 0 < s.re) :
    HasProd (fun p : Nat.Primes => C t p s) (B t s) := by
  rw [B,← Finset.prod_subtype_of_mem (fun p => C t p s)
    (fun _ h => Nat.prime_of_mem_primeFactors h)]
  apply hasProd_prod_of_ne_finset_one
  intro p hp
  apply good_corr p.property _ hs
  intro hd
  exact hp (Finset.mem_subtype.mpr (Nat.mem_primeFactors.mpr ⟨p.property, hd, (mpos ht).ne'⟩))

def Z (t : ℤ) (s : ℂ) := riemannZeta (2*s) / riemannZeta s * ∑' n : ℕ, raw t s n

lemma euler {t : ℤ} [NeZero (M t)] (ht : t^2 ≠ 4) {s : ℂ} (hs : 1 < s.re) :
    Z t s = (chi t).LFunction s * B t s := by
  have hs0 : 0 < s.re := by linarith
  have hs2 : 1 < (2*s).re := by simp; linarith
  have hl := (chi t).LSeries_eulerProduct_hasProd hs
  rw [← DirichletCharacter.LFunction_eq_LSeries _ hs] at hl
  have hh := ((riemannZeta_eulerProduct_hasProd hs).mul hl).mul (corr_prod ht hs0)
  have hh' := (riemannZeta_eulerProduct_hasProd hs2).mul (raw_prod ht hs)
  rw [Z,div_mul_eq_mul_div,div_eq_iff (riemannZeta_ne_zero_of_one_lt_re hs),
    mul_comm _ (riemannZeta s),← mul_assoc (riemannZeta s)]
  apply hh'.unique
  apply hh.congr_fun
  intro p
  let x := X p s
  have he : (p.val:ℂ)^(-(2*s)) = x^2 := by
    rw [show -(2*s) = (↑(2:ℕ):ℂ)*(-s) by push_cast; ring, Complex.cpow_nat_mul]
    rfl
  have hx := X_lt p.property hs0
  have h1 : 1 - x ≠ 0 := sub_ne_zero.mpr (by intro h; change ‖x‖ < 1 at hx; simp [←h] at hx)
  have h2 := plusX p.property hs0
  have h3 : 1 - J t p * x ≠ 0 := by
    have hle : ‖J t p * x‖ < 1 := by
      rw [norm_mul,← chi_val]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((chi t).norm_le_one _)).trans_lt hx
    intro h
    rw [← sub_eq_zero.mp h,norm_one] at hle
    exact lt_irrefl _ hle
  change ((1 - (p.val:ℂ)^(-(2*s)))⁻¹ * F t p s) =
    (1 - x)⁻¹ * (1 - chi t (p.val : ZMod (M t)) * x)⁻¹ * C t p s
  rw [he,chi_val,C,show 1 - x^2 = (1-x)*(1+x) by ring]
  change 1+x ≠ 0 at h2
  change _ = _ * (F t p s * (1 - J t p * x) / (1+x))
  field_simp
  rw [mul_comm x (J t p),mul_div_cancel_right₀ _ h3]
end Shim
end

-- Abel summation for the character bound
-- Abel summation estimates adapted from Conjectures.Goldbach.CosetBlockMostPositive.
-- The analytic estimates there were adapted from OpenAI openai/math,
-- lean/OAI/NumberTheory/PrimeGaps, revision f5702854040e97fa7675c21ba37a9608f5f92dd3, Apache 2.0.
namespace ShimAbel
namespace LargePrimeGaps
open Filter
open Set Filter MeasureTheory
open scoped Topology ContDiff
open Asymptotics
open scoped Classical
open scoped ContDiff
open Topology
open scoped Convolution ContDiff Pointwise
open scoped ComplexConjugate
open Filter Topology
open Complex Filter Topology
open Complex Filter Topology Set MeasureTheory Asymptotics
noncomputable def discrepancyTail (A : ℝ → ℂ) (u : ℝ) (s : ℂ) : ℂ :=
  ∫ t in Ioi u, A t * (t:ℂ)^(-(s+1))

lemma discrepancyTail_integrable {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t => A t * (t:ℂ)^(-(s+1))) (Ioi u) := by
  have hp : (-(s+1)).re < -1 := by simp only [neg_re,add_re,one_re]; linarith
  have hi := (integrableOn_Ioi_norm_cpow_of_lt hp hu).const_mul D
  have hm := (integrableOn_Ioi_cpow_of_lt hp hu).aestronglyMeasurable
  refine hi.mono (hA.aestronglyMeasurable.restrict.mul hm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hD (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)

lemma discrepancyTail_norm_le {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (_hD : 0 ≤ D)
    (_hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖discrepancyTail A u s‖ ≤ D * u^(-s.re)/s.re := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu).const_mul D
  calc
    _ ≤ ∫ t in Ioi u, D*t^(-s.re-1) := by
      apply norm_integral_le_of_norm_le hi
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hu.trans ht)]
      simp only [neg_re,add_re,one_re,neg_add_rev]
      have he : -1 + -s.re = -s.re-1 := by ring
      rw [he]
      exact mul_le_mul_of_nonneg_right (hbound t ht) (Real.rpow_nonneg (hu.trans ht).le _)
    _ = _ := by
      rw [integral_const_mul,integral_Ioi_rpow_of_lt (by linarith : -s.re-1 < -1) hu]
      ring_nf

lemma discrepancyTail_eq_mellin {A : ℝ → ℂ} {u : ℝ} (hu : 0 ≤ u) (s : ℂ) :
    discrepancyTail A u s = mellin ((Ioi u).indicator A) (-s) := by
  rw [mellin]
  simp_rw [←Set.indicator_smul]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
  have he : Ioi u ∩ Ioi 0 = Ioi u := Set.inter_eq_left.mpr (fun t ht => hu.trans_lt ht)
  rw [he]
  unfold discrepancyTail
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  simp only [smul_eq_mul]
  rw [mul_comm]
  congr 2
  ring

lemma discrepancyTail_differentiableAt {A : ℝ → ℂ} {u D : ℝ} (hu : 0 < u) (hD : 0 ≤ D)
    (hA : Measurable A) (hbound : ∀ t, u < t → ‖A t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (discrepancyTail A u) s := by
  let B := (Ioi u).indicator A
  have hm : Measurable B := hA.indicator measurableSet_Ioi
  have hb : ∀ t, ‖B t‖ ≤ D := by
    intro t
    by_cases ht : u < t
    · simpa [B,ht] using hbound t ht
    · simpa [B,ht] using hD
  have hloc : LocallyIntegrableOn B (Ioi 0) :=
    ((locallyIntegrable_const D).mono hm.aestronglyMeasurable
      (.of_forall (fun t => (hb t).trans (le_abs_self D)))).locallyIntegrableOn _
  have htop : B =O[atTop] (fun t : ℝ => t^(-(0:ℝ))) := by
    refine isBigO_iff.mpr ⟨D,Eventually.of_forall ?_⟩
    intro t
    simpa using hb t
  have hbot : B =O[𝓝[>] 0] (fun t : ℝ => t^(-(-s.re-1))) := by
    refine isBigO_iff.mpr ⟨0,?_⟩
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds hu)] with t ht
    simp [B,not_lt.mpr ht.le]
  have hd := mellin_differentiableAt_of_isBigO_rpow hloc htop
    (by simpa using hs : (-s).re < 0) hbot (by simp : -s.re-1 < (-s).re)
  have he : discrepancyTail A u = fun z => mellin B (-z) := funext (discrepancyTail_eq_mellin hu.le)
  rw [he]
  exact hd.comp s differentiableAt_id.neg

open Finset
lemma periodic_sum_norm_le {f : ℕ → ℂ} {q : ℕ} (hq : 0 < q)
    (hp : ∀ n, f (q+n) = f n) (hz : ∑ n ∈ range q, f n = 0)
    (hb : ∀ n, ‖f n‖ ≤ 1) (N : ℕ) : ‖∑ n ∈ range N, f n‖ ≤ q := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases hN : N < q
    · calc
        _ ≤ ∑ n ∈ range N, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ range N, (1:ℝ) := sum_le_sum (fun n _ => hb n)
        _ = N := by simp
        _ ≤ q := by exact_mod_cast hN.le
    · have he : q+(N-q) = N := Nat.add_sub_of_le (not_lt.mp hN)
      rw [←he, sum_range_add, hz, zero_add]
      simp_rw [hp]
      exact ih _ (Nat.sub_lt (lt_of_lt_of_le hq (not_lt.mp hN)) hq)

lemma char_sum_range_zero {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) : ∑ n ∈ range q, χ (n : ZMod q) = 0 := by
  rw [←Fin.sum_univ_eq_sum_range]
  have he := (ZMod.finEquiv q).toEquiv.sum_comp χ
  cases q with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ q =>
    have hz := he.trans (MulChar.sum_eq_zero_of_ne_one hχ)
    change (∑ i : Fin (q+1), χ i) = 0 at hz
    calc
      _ = ∑ i : Fin (q+1), χ (i : Fin (q+1)) := by
        apply Finset.sum_congr rfl
        intro i hi
        congr 1
        exact Fin.cast_val_eq_self i
      _ = 0 := hz

lemma char_sum_Icc_norm_le {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (N : ℕ) : ‖∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ ≤ q+1 := by
  have hr := periodic_sum_norm_le (NeZero.pos q)
    (f := fun n => χ (n : ZMod q)) (by intro n; simp)
    (char_sum_range_zero hχ) (fun n => χ.norm_le_one _) (N+1)
  have he : ∑ n ∈ range (N+1), χ (n : ZMod q) =
      χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q) := by
    rw [Nat.range_succ_eq_Icc_zero, ←Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N)]
    simp
  rw [he] at hr
  calc
    _ = ‖(χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)) - χ 0‖ := by congr 1; ring
    _ ≤ ‖χ (0 : ZMod q) + ∑ n ∈ Icc 1 N, χ (n : ZMod q)‖ + ‖χ 0‖ := norm_sub_le _ _
    _ ≤ q+1 := add_le_add hr (χ.norm_le_one _)

noncomputable def seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) (t : ℝ) : ℂ :=
  (∑ n ∈ Icc 1 ⌊t⌋₊, f n) - c*t

lemma measurable_seriesDiscrepancy (f : ℕ → ℂ) (c : ℂ) :
    Measurable (seriesDiscrepancy f c) := by
  exact ((measurable_of_countable (fun N : ℕ => ∑ n ∈ Icc 1 N, f n)).comp
    Nat.measurable_floor).sub (measurable_const.mul Complex.continuous_ofReal.measurable)

noncomputable def regularSeries (f : ℕ → ℂ) (c : ℂ) (s : ℂ) : ℂ :=
  c+s*discrepancyTail (seriesDiscrepancy f c) 1 s

lemma regularSeries_differentiableAt {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (regularSeries f c) s := by
  exact (differentiableAt_const c).add (differentiableAt_id.mul
    (discrepancyTail_differentiableAt zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs))

lemma regularSeries_eq_LSeries_sub {f : ℕ → ℂ} {c : ℂ} {D : ℝ}
    (hf : ∀ n, ‖f n‖ ≤ 1) (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 1 < s.re) :
    regularSeries f c s = LSeries f s - c/(s-1) := by
  have hO : (fun n => ∑ k ∈ Icc 1 n, ‖f k‖) =O[atTop] (fun n => (n:ℝ)^(1:ℝ)) := by
    refine isBigO_iff.mpr ⟨1, .of_forall (fun n => ?_)⟩
    simp only [Real.rpow_one, one_mul, Real.norm_eq_abs]
    rw [abs_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _))]
    calc
      _ ≤ ∑ _k ∈ Icc 1 n, (1:ℝ) := sum_le_sum (fun n _ => hf n)
      _ ≤ |(n:ℝ)| := by simp
  rw [LSeries_eq_mul_integral' f zero_le_one hs hO]
  have hiA := discrepancyTail_integrable zero_lt_one hD (measurable_seriesDiscrepancy f c) hb
    (zero_lt_one.trans hs)
  have hi := integrableOn_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one
  have he (t : ℝ) (ht : 1 < t) :
      (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1)) =
      seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) := by
    have ht0 : (t:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans ht).ne'
    have ht1 : (t:ℂ)*(t:ℂ)^(-(s+1)) = (t:ℂ)^(-s) := by
      nth_rw 1 [←Complex.cpow_one (t:ℂ)]
      rw [←Complex.cpow_add _ _ ht0]
      congr 1
      ring
    dsimp [seriesDiscrepancy]
    rw [sub_mul, mul_assoc c, ht1]
    ring
  have hs0 : s-1 ≠ 0 := by intro h; have := congrArg Complex.re h; simp at this; linarith
  have hv : ∫ t in Ioi (1:ℝ), (t:ℂ)^(-s) = 1/(s-1) := by
    rw [integral_Ioi_cpow_of_lt (by simpa using neg_lt_neg hs : (-s).re < -1) zero_lt_one]
    simp only [ofReal_one, one_cpow]
    have he : -s+1 = -(s-1) := by ring
    rw [he, neg_div_neg_eq]
  have hint : (∫ t in Ioi (1:ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, f k) * (t:ℂ)^(-(s+1))) =
      ∫ t in Ioi (1:ℝ), seriesDiscrepancy f c t * (t:ℂ)^(-(s+1)) + c*(t:ℂ)^(-s) :=
    setIntegral_congr_fun measurableSet_Ioi (fun {t} ht => he t ht)
  rw [hint,
    integral_add hiA (hi.const_mul c), integral_const_mul, hv]
  dsimp [regularSeries,discrepancyTail]
  field_simp [hs0]
  ring

def positiveCoefficients (f : ℕ → ℂ) (n : ℕ) : ℂ := if n = 0 then 0 else f n

lemma positiveCoefficients_zero (f : ℕ → ℂ) : positiveCoefficients f 0 = 0 := by simp [positiveCoefficients]

lemma positiveCoefficients_norm_le {f : ℕ → ℂ} (hf : ∀ n, ‖f n‖ ≤ 1) (n : ℕ) :
    ‖positiveCoefficients f n‖ ≤ 1 := by
  by_cases hn : n=0 <;> simp [positiveCoefficients,hn,hf]

lemma sum_positiveCoefficients (f : ℕ → ℂ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, positiveCoefficients f n = ∑ n ∈ Icc 1 N, f n := by
  apply sum_congr rfl
  intro n hn
  simp [positiveCoefficients,show n ≠ 0 from Nat.ne_of_gt (mem_Icc.mp hn).1]

lemma LSeries_positiveCoefficients (f : ℕ → ℂ) (s : ℂ) :
    LSeries (positiveCoefficients f) s = LSeries f s := by
  apply LSeries_congr
  intro n hn
  simp [positiveCoefficients,hn]

lemma discrepancy_character_bound {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖seriesDiscrepancy (positiveCoefficients (fun n => χ (n : ZMod q))) 0 t‖ ≤ q+1 := by
  simpa [seriesDiscrepancy,sum_positiveCoefficients] using char_sum_Icc_norm_le hχ ⌊t⌋₊
lemma regularSeries_character_eq {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    regularSeries (positiveCoefficients (fun n => χ (n : ZMod q))) 0 s = χ.LFunction s := by
  let f := positiveCoefficients (fun n => χ (n : ZMod q))
  have hfrac : AnalyticOnNhd ℂ (regularSeries f 0) {s : ℂ | 0 < s.re} := by
    apply DifferentiableOn.analyticOnNhd ?_ (show IsOpen {z : ℂ | 0 < z.re} from isOpen_lt continuous_const Complex.continuous_re)
    intro s hs
    exact (regularSeries_differentiableAt (by positivity : (0:ℝ) ≤ q+1)
      (fun t _ => discrepancy_character_bound hχ t) hs).differentiableWithinAt
  have hL : AnalyticOnNhd ℂ χ.LFunction {s : ℂ | 0 < s.re} :=
    fun s _ => (DirichletCharacter.differentiable_LFunction hχ).analyticAt s
  have he : regularSeries f 0 =ᶠ[𝓝 (2:ℂ)] χ.LFunction := by
    filter_upwards [(continuous_re.tendsto (2:ℂ)).eventually (lt_mem_nhds (by norm_num : (1:ℝ) < (2:ℂ).re))] with z hz
    rw [regularSeries_eq_LSeries_sub (positiveCoefficients_norm_le (fun n => χ.norm_le_one _))
      (by positivity : (0:ℝ) ≤ q+1) (fun t _ => discrepancy_character_bound hχ t) hz]
    simp only [zero_div,sub_zero]
    rw [LSeries_positiveCoefficients,DirichletCharacter.LFunction_eq_LSeries χ hz]
  exact hfrac.eqOn_of_preconnected_of_eventuallyEq hL (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ {s:ℂ | 0<s.re} by norm_num) he hs

lemma regularSeries_norm_simple {f : ℕ → ℂ} {c : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hb : ∀ t, 1 < t → ‖seriesDiscrepancy f c t‖ ≤ D) {s : ℂ} (hs : 0 < s.re) :
    ‖regularSeries f c s‖ ≤ ‖c‖+‖s‖*D/s.re := by
  have h := discrepancyTail_norm_le zero_lt_one hD (measurable_seriesDiscrepancy f c) hb hs
  simp only [Real.one_rpow,mul_one] at h
  calc
    _ ≤ ‖c‖+‖s*discrepancyTail (seriesDiscrepancy f c) 1 s‖ := norm_add_le _ _
    _ ≤ ‖c‖+‖s‖*(D/s.re) := by rw [norm_mul]; gcongr
    _ = _ := by ring
end LargePrimeGaps
end ShimAbel

-- Uniform control of the finite Euler corrections
open Finset
noncomputable section
namespace Shim

def geom (a : ℝ) := (2:ℝ)^(-a)
def weight (a : ℝ) (k : ℕ) := ((k:ℝ)+3) * geom a ^ k
lemma gpos (a : ℝ) : 0 < geom a := by unfold geom; positivity
lemma glt {a : ℝ} (ha : 0 < a) : geom a < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
lemma weight_sum {a : ℝ} (ha : 0 < a) : Summable (weight a) := by
  have h : ‖geom a‖ < 1 := by rw [Real.norm_of_nonneg (gpos a).le]; exact glt ha
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 h
  have h2 := (summable_geometric_of_norm_lt_one h).mul_left 3
  unfold weight
  simpa only [weight,pow_one,add_mul] using h1.add h2

lemma X_bound {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a < s.re) :
    ‖X p s‖ ≤ geom a := by
  rw [X,Complex.norm_natCast_cpow_of_pos hp.pos,Complex.neg_re]
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ (p:ℝ)) (neg_le_neg hs.le)).trans
    (Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by linarith))

def proj (t : ℤ) (p : ℕ) : ℝ := (p:ℝ)^((M t).factorization p)
lemma local_term {t : ℤ} (ht : t^2 ≠ 4) {p : ℕ} (hp : p.Prime) {a : ℝ} (ha : 0 < a)
    (k : ℕ) (s : ℂ) (hs : a < s.re) :
    ‖(rho t (p^k) : ℂ) * X p s ^ k‖ ≤ weight a k * proj t p := by
  rw [norm_mul,norm_pow,Complex.norm_natCast,weight,mul_right_comm]
  have hl : (rho t (p^k):ℝ) ≤ ((k:ℝ)+3)*proj t p := by
    unfold proj
    exact_mod_cast localBound ht hp k
  exact mul_le_mul hl (pow_le_pow_left₀ (norm_nonneg _) (X_bound hp ha hs) _)
    (by positivity) ((Nat.cast_nonneg _).trans hl)

lemma diff_X {p : ℕ} (hp : p.Prime) (s : ℂ) : DifferentiableAt ℂ (X p) s :=
  differentiableAt_id.neg.const_cpow (Or.inl (by exact_mod_cast hp.ne_zero))

lemma diff_F {t : ℤ} (ht : t^2 ≠ 4) {p : ℕ} (hp : p.Prime) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (F t p) s := by
  let a := s.re/2
  have ha : 0 < a := half_pos hs
  let U := {z : ℂ | a < z.re}
  have hu : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have h : DifferentiableOn ℂ (F t p) U := by
    apply Complex.differentiableOn_tsum_of_summable_norm
      (F := fun k z => (rho t (p^k) : ℂ) * X p z ^ k)
      ((weight_sum ha).mul_right (proj t p)) _ hu
    · exact local_term ht hp ha
    · intro k z _
      exact (differentiableAt_const _).differentiableWithinAt.mul
        ((diff_X hp z).pow k).differentiableWithinAt
  exact h.differentiableAt (hu.mem_nhds (half_lt_self hs))

lemma diff_B {t : ℤ} (ht : t^2 ≠ 4) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (B t) s := by
  apply DifferentiableAt.fun_finsetProd (f := C t)
  intro p h
  have hp := Nat.prime_of_mem_primeFactors h
  unfold C
  exact ((diff_F ht hp hs).mul (differentiableAt_const _ |>.sub
    ((differentiableAt_const _).mul (diff_X hp s)))).div
    ((differentiableAt_const _).add (diff_X hp s)) (plusX hp hs)

def K (a : ℝ) := 1 + (∑' k, weight a k) / (1-geom a)
lemma K_ge {a : ℝ} (ha : 0 < a) : 1 ≤ K a := by
  have hn : 0 ≤ ∑' k, weight a k := tsum_nonneg (fun k => by
    have := gpos a; unfold weight; positivity)
  exact le_add_of_nonneg_right (div_nonneg hn (sub_nonneg.mpr (glt ha).le))

lemma C_bound {t : ℤ} (ht : t^2 ≠ 4) {a : ℝ} (ha : 0 < a) {p : ℕ}
    (hp : p ∈ (M t).primeFactors) {s : ℂ} (hs : a < s.re) :
    ‖C t p s‖ ≤ K a * proj t p := by
  have hpr := Nat.prime_of_mem_primeFactors hp
  have hj : J t p = 0 := by
    by_contra h
    exact hpr.coprime_iff_not_dvd.mp (Junit t p h) (Nat.dvd_of_mem_primeFactors hp)
  have hsum := (weight_sum ha).mul_right (proj t p)
  have hle := local_term ht hpr ha
  have hf : ‖F t p s‖ ≤ (∑' k, weight a k)*proj t p := by
    rw [← tsum_mul_right]
    have hm := hsum.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => hle k s hs)
    exact (norm_tsum_le_tsum_norm hm).trans (hm.tsum_le_tsum (fun k => hle k s hs) hsum)
  have hden : 1-geom a ≤ ‖1 + X p s‖ := by
    have h := norm_sub_norm_le (1:ℂ) (-X p s)
    rw [norm_one,norm_neg,sub_neg_eq_add] at h
    exact (sub_le_sub_left (X_bound hpr ha hs) 1).trans h
  rw [C,hj,zero_mul,sub_zero,mul_one,norm_div]
  refine (div_le_div₀ ((norm_nonneg _).trans hf) hf (sub_pos.mpr (glt ha)) hden).trans ?_
  rw [K,add_mul,one_mul,div_mul_eq_mul_div]
  exact le_add_of_nonneg_left (by unfold proj; positivity)

lemma prodK {A : ℝ} (hA : 1 ≤ A) {m : ℕ} (hm : 0 < m) :
    (∏ _p ∈ m.primeFactors, A) ≤ A ^ ⌈A⌉₊ * m := by
  let w (p : ℕ) := if p < ⌈A⌉₊ then A else 1
  have hw (p : ℕ) : 1 ≤ w p := by unfold w; split <;> first | assumption | exact le_rfl
  have hp : (∏ p ∈ m.primeFactors, w p) ≤ A ^ ⌈A⌉₊ := by
    have he : (∏ p ∈ m.primeFactors, w p) = ∏ p ∈ m.primeFactors ∩ range ⌈A⌉₊, w p := by
      symm
      apply prod_subset inter_subset_left
      intro p hp hn
      exact ite_eq_right (fun hh => hn (mem_inter.mpr ⟨hp,mem_range.mpr hh⟩))
    rw [he]
    refine (prod_le_prod_of_subset_of_one_le₀ inter_subset_right (fun p _ => zero_le_one.trans (hw p)) (fun p _ _ => hw p)).trans_eq ?_
    rw [prod_congr (s₂ := range ⌈A⌉₊) (g := fun _ => A) rfl (fun p hp => ite_eq_left (mem_range.mp hp))]
    simp
  have h1 : 0 ≤ A := by linarith
  calc
    _ ≤ ∏ p ∈ m.primeFactors, w p * (p:ℝ) := by
      apply prod_le_prod₀ (fun _ _ => h1)
      intro p hp
      have h2 : (1:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
      unfold w
      split
      · exact le_mul_of_one_le_right h1 h2
      next h =>
        rw [one_mul]
        exact (Nat.le_ceil A).trans (by exact_mod_cast le_of_not_gt h)
    _ ≤ _ := by
      rw [prod_mul_distrib]
      exact mul_le_mul hp (by rw [← Nat.cast_prod]; exact_mod_cast Nat.le_of_dvd hm m.prod_primeFactors_dvd)
        (by positivity) (by positivity)

lemma B_bound {t : ℤ} (ht : t^2 ≠ 4) {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : a < s.re) :
    ‖B t s‖ ≤ K a ^ ⌈K a⌉₊ * (M t : ℝ)^2 := by
  have hm := mpos ht
  have he : (∏ p ∈ (M t).primeFactors, proj t p) = (M t : ℝ) := by
    have he := Nat.prod_factorization_pow_eq_self hm.ne'
    rw [Finsupp.prod,Nat.support_factorization] at he
    unfold proj
    exact_mod_cast he
  rw [B,norm_prod]
  refine (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun p hp => C_bound ht ha hp hs)).trans ?_
  rw [prod_mul_distrib,he,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (prodK (K_ge ha) hm) (by positivity)

open ShimAbel.LargePrimeGaps in
lemma L_bound {t : ℤ} [NeZero (M t)] (ht : t^2 ≠ 4) {s : ℂ} (hs : 0 < s.re) :
    ‖(chi t).LFunction s‖ ≤ ‖s‖ * ((M t:ℝ)+1) / s.re := by
  have hχ := nonprincipal ht
  have hb := regularSeries_norm_simple (by positivity : (0:ℝ) ≤ M t+1)
    (fun u _ => discrepancy_character_bound hχ u) hs
  rw [regularSeries_character_eq hχ hs,norm_zero,zero_add] at hb
  exact hb
end Shim
end

-- The archimedean integral as a Mellin transform
noncomputable section
open MeasureTheory Filter Set Asymptotics
open scoped Topology
namespace Shim
def A (x : ℝ) := 1+x^2
lemma A_ge (x : ℝ) : 1 ≤ A x := by unfold A; nlinarith
lemma A_pos (x : ℝ) : 0 < A x := zero_lt_one.trans_le (A_ge x)
lemma sqA (x : ℝ) : x^2 ≤ A x := by unfold A; linarith

def Q (t : ℤ) (y : ℝ) : ℂ :=
  (y : ℂ)^2 + Complex.I * (t : ℂ) * (y : ℂ) - ((t : ℂ)^2-4)/4

lemma Q_norm (t : ℤ) (y : ℝ) :
    ‖Q t y‖^2 = (y^2 + ((t:ℝ)-2)^2/4) * (y^2 + ((t:ℝ)+2)^2/4) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  unfold Q
  simp [pow_two]
  ring

lemma Q_lower {t : ℤ} (ht : t^2 ≠ 4) (y : ℝ) :
    A t ≤ 40 * ‖Q t y‖ ∧ A y ≤ 40 * ‖Q t y‖ := by
  have h1 : (1:ℝ) ≤ ((t:ℝ)-2)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ (t-2)^2 by
      have : t ≠ 2 := by rintro rfl; norm_num at ht
      rcases lt_or_gt_of_ne this with h | h <;> nlinarith)
  have h2 : (1:ℝ) ≤ ((t:ℝ)+2)^2 := by
    exact_mod_cast (show (1:ℤ) ≤ (t+2)^2 by
      have : t ≠ -2 := by rintro rfl; norm_num at ht
      rcases lt_or_gt_of_ne this with h | h <;> nlinarith)
  have aux (v : ℝ) (hv : 0 ≤ v)
      (hl : v ≤ 40 * (y^2 + ((t:ℝ)-2)^2/4)) (hr : v ≤ 40 * (y^2 + ((t:ℝ)+2)^2/4)) :
      v ≤ 40 * ‖Q t y‖ := by
    have he := mul_le_mul hl hr hv (hv.trans hl)
    nlinarith [Q_norm t y,norm_nonneg (Q t y)]
  constructor
  · apply aux _ (A_pos _).le
    · unfold A
      nlinarith [sq_nonneg ((t:ℝ)-4)]
    · unfold A
      nlinarith [sq_nonneg ((t:ℝ)+4)]
  · apply aux _ (A_pos _).le <;> unfold A <;> nlinarith

def L : ℝ := 40^12
lemma Lpos : 0 < L := by unfold L; positivity
def ker (t : ℤ) (y : ℝ) : ℂ := (Q t y ^ (23/2:ℂ))⁻¹

lemma ker_est {t : ℤ} (ht : t^2 ≠ 4) (y : ℝ) :
    ‖ker t y‖ ≤ L / A t ^ 4 / A y ^ 7 := by
  obtain ⟨ht',hy⟩ := Q_lower ht y
  have hq : (1:ℝ)/40 ≤ ‖Q t y‖ := by linarith [A_ge y]
  have hq' : 0 < ‖Q t y‖ := by linarith
  have he : 1 ≤ 40 * ‖Q t y‖ ^ (1/2:ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt hq'.le,Real.sqrt_nonneg ‖Q t y‖]
  have ha := A_pos t
  have hb := A_pos y
  rw [ker,norm_inv,show (23/2:ℂ) = ((23/2:ℝ):ℂ) by push_cast; rfl,
    Complex.norm_cpow_real,div_div,inv_eq_one_div]
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    _ ≤ (40*‖Q t y‖)^4 * (40*‖Q t y‖)^7 := by gcongr
    _ ≤ ((40*‖Q t y‖)^4 * (40*‖Q t y‖)^7) * (40 * ‖Q t y‖ ^ (1/2:ℝ)) :=
      le_mul_of_one_le_right (by positivity) he
    _ = _ := by
      rw [show (23/2:ℝ) = (↑(11:ℕ):ℝ)+1/2 by norm_num,Real.rpow_add hq',Real.rpow_natCast]
      unfold L
      ring

lemma ker_int {t : ℤ} (ht : t^2 ≠ 4) : Integrable (ker t) := by
  have hm : Measurable (ker t) := by unfold ker Q; fun_prop
  apply (integrable_inv_one_add_sq.const_mul (L / A t ^ 4)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro y
  refine (ker_est ht y).trans ?_
  change _ ≤ _ * (A y)⁻¹
  rw [← div_eq_mul_inv]
  have := Lpos
  have := A_pos t
  have := A_pos y
  exact div_le_div_of_nonneg_left (by positivity) (A_pos y)
    (le_self_pow₀ (A_ge y) (by decide))

lemma ker_diff {t : ℤ} (ht : t^2 ≠ 4) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 2) :
    DifferentiableAt ℂ (mellin (ker t)) (s + 11) := by
  have hL := Lpos
  have ha := A_pos t
  refine mellin_differentiableAt_of_isBigO_rpow (a := 14) (b := 0)
    (ker_int ht).integrableOn.locallyIntegrableOn ?_ (by simp; linarith) ?_ (by simp; linarith)
  · refine isBigO_iff.mpr ⟨L / A t ^ 4, ?_⟩
    filter_upwards [eventually_gt_atTop (0:ℝ)] with y hy
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hy.le _),Real.rpow_neg hy.le,
      show (14:ℝ) = ↑(14:ℕ) by norm_num, Real.rpow_natCast,← div_eq_mul_inv]
    refine (ker_est ht y).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
    rw [show y^14 = (y^2)^7 by ring]
    exact pow_le_pow_left₀ (sq_nonneg _) (sqA y) _
  · refine isBigO_iff.mpr ⟨L / A t ^ 4, Eventually.of_forall (fun y => ?_)⟩
    simp only [neg_zero,Real.rpow_zero,norm_one,mul_one]
    exact (ker_est ht y).trans (div_le_self (by positivity) (one_le_pow₀ (A_ge y)))

def G : ℂ := Complex.Gamma (23/2) * Complex.Gamma (1/2) / Complex.Gamma 12
def I (t : ℤ) (s : ℂ) := G *
    (∫ y : ℝ in Ioi 0, (y:ℂ)^(s+10) / (Q t y ^ (23/2:ℂ)))

lemma diff_I {t : ℤ} (ht : t^2 ≠ 4) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 2) :
    DifferentiableAt ℂ (I t) s := by
  have he : I t = fun z => G * mellin (ker t) (z+11) := by
    funext z
    simp only [I,mellin,smul_eq_mul,ker,div_eq_mul_inv,show z+11-1=z+10 by ring]
  rw [he]
  exact (differentiableAt_const _).mul ((ker_diff ht hs hs').comp (f := fun z : ℂ => z + 11) (g := mellin (ker t)) s
    (differentiableAt_id.add_const (11:ℂ)))

def Iconst := ‖G‖ * L * (∫ y : ℝ in Ioi 0, (1+y^2)⁻¹)
lemma IC_nonneg : 0 ≤ Iconst := by
  have h := Lpos
  unfold Iconst
  apply mul_nonneg (by positivity)
  exact integral_nonneg (fun y => by positivity)

lemma I_bound {t : ℤ} (ht : t^2 ≠ 4) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 2) :
    ‖I t s‖ ≤ Iconst / (A t)^4 := by
  have hL := Lpos
  have ha := A_pos t
  rw [I,norm_mul]
  have hb : ‖∫ y : ℝ in Ioi 0, (y:ℂ)^(s+10) / (Q t y ^ (23/2:ℂ))‖ ≤
      ∫ y : ℝ in Ioi 0, (L / A t ^ 4) * (1+y^2)⁻¹ := by
    apply norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _).integrableOn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    change 0 < y at hy
    have hb := A_pos y
    have hnum : y ^ (s+10).re ≤ A y ^ 6 := by
      by_cases hy1 : y ≤ 1
      · have he : y ^ (s+10).re ≤ y ^ (0:ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hy hy1 (by simp; linarith)
        rw [Real.rpow_zero] at he
        exact he.trans (one_le_pow₀ (A_ge y))
      · have he : y ^ (s+10).re ≤ y ^ (↑(12:ℕ):ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by simp; linarith)
        rw [Real.rpow_natCast,show y^12 = (y^2)^6 by ring] at he
        exact he.trans (pow_le_pow_left₀ (sq_nonneg _) (sqA y) _)
    rw [div_eq_mul_inv,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hy]
    change _ * ‖ker t y‖ ≤ L / A t ^ 4 * (A y)⁻¹
    refine (mul_le_mul hnum (ker_est ht y) (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  rw [integral_const_mul] at hb
  refine (mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq ?_
  unfold Iconst
  ring
end Shim
end

-- Normal convergence and comparison with the initial series
noncomputable section
open Filter
namespace Shim

lemma M_bound (t : ℤ) : (M t:ℝ) + 1 ≤ 17 * A t := by
  have he : (M t:ℝ) = 4 * |(t:ℝ)^2-4| := by
    unfold M D
    push_cast
    have h (n : ℤ) : (n.natAbs:ℝ) = |(n:ℝ)| := by
      simpa only [Int.cast_natCast, Int.cast_abs] using
        congrArg (fun z : ℤ => (z : ℝ)) (Int.natCast_natAbs n)
    rw [h]
    push_cast
    rfl
  rw [he,A]
  rcases le_total 0 ((t:ℝ)^2-4) with h|h
  · rw [abs_of_nonneg h]; nlinarith
  · rw [abs_of_nonpos h]; nlinarith

def W (t : ℤ) (s : ℂ) : ℂ :=
  if ht : t^2 = 4 then 0 else
    letI : NeZero (M t) := ⟨(mpos ht).ne'⟩
    (I t s + I (-t) s) * ((chi t).LFunction s * B t s)

lemma W_eq {t : ℤ} [NeZero (M t)] (ht : t^2 ≠ 4) :
    W t = fun s => (I t s + I (-t) s) * ((chi t).LFunction s * B t s) := by
  funext s
  simp only [W,dite_eq_right ht]

lemma diff_W (t : ℤ) {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 2) :
    DifferentiableAt ℂ (W t) s := by
  by_cases ht : t^2 = 4
  · have he : W t = fun _ => 0 := funext fun _ => by simp [W,ht]
    rw [he]
    exact differentiableAt_const _
  have : NeZero (M t) := ⟨(mpos ht).ne'⟩
  rw [W_eq ht]
  exact ((diff_I ht hs hs').add (diff_I (t := -t) (by simpa) hs hs')).mul
    (((DirichletCharacter.differentiable_LFunction (nonprincipal ht)) s).mul (diff_B ht hs))

def cost (a r : ℝ) := (2 * Iconst) * (r * 17 / a) * (K a ^ ⌈K a⌉₊ * 17^2)

lemma W_bound (t : ℤ) {a r : ℝ} (ha : 0 < a) {s : ℂ}
    (hs : a < s.re) (hs' : s.re < 2) (hr : ‖s‖ < r) :
    ‖W t s‖ ≤ cost a r / A t := by
  have hr0 := (norm_nonneg s).trans hr.le
  have hA := A_pos t
  have hK := zero_le_one.trans (K_ge ha)
  have hc := IC_nonneg
  by_cases ht : t^2 = 4
  · rw [W,dite_eq_left ht,norm_zero]
    unfold cost
    positivity
  have : NeZero (M t) := ⟨(mpos ht).ne'⟩
  have h0 := ha.trans hs
  have hi : ‖I t s + I (-t) s‖ ≤ 2 * Iconst / A t ^ 4 := by
    have hh := I_bound (t := -t) (by simpa) h0 hs'
    rw [Int.cast_neg,show A (-(t:ℝ)) = A t by simp [A]] at hh
    exact (norm_add_le _ _).trans ((add_le_add (I_bound ht h0 hs') hh).trans_eq (by ring))
  have hm := M_bound t
  have hl : ‖(chi t).LFunction s‖ ≤ r * (17 * A t) / a := by
    refine (L_bound ht h0).trans (div_le_div₀ (by positivity) ?_ ha hs.le)
    exact mul_le_mul hr.le hm (by positivity) hr0
  have hb : ‖B t s‖ ≤ K a ^ ⌈K a⌉₊ * (17 * A t)^2 := by
    refine (B_bound ht ha hs).trans ?_
    have hm' : (M t:ℝ) ≤ 17 * A t := by linarith
    gcongr
  rw [W_eq ht,norm_mul,norm_mul]
  refine (mul_le_mul hi (mul_le_mul hl hb (norm_nonneg _) (by positivity))
    (by positivity) (by positivity)).trans_eq ?_
  unfold cost
  field_simp

lemma sum_cost (a r : ℝ) : Summable (fun t : ℤ => cost a r / A t) := by
  have h : Summable (fun t : ℤ => 1 / A t) := by
    let f (t : ℤ) := if t = 0 then (1:ℝ) else 0
    have hf : Summable f := summable_of_ne_finset_zero (s := {0}) (by simp [f])
    apply (hf.add (Real.summable_one_div_int_pow.mpr (by decide : 1 < (2:ℕ)))).of_nonneg_of_le
    · intro t; exact one_div_nonneg.mpr (A_pos t).le
    · intro t
      by_cases ht : t = 0
      · simp [f,ht,A]
      · simp only [f,ite_eq_right ht,zero_add]
        exact one_div_le_one_div_of_le (by positivity) (sqA t)
  simpa only [← mul_div_assoc, mul_one] using h.mul_left (cost a r)

def U (s : ℂ) := ∑' t : ℤ, W t s
lemma has_W {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 2) : HasSum (fun t => W t s) (U s) := by
  have h := Summable.of_norm_bounded (f := fun t => W t s) (sum_cost (s.re/2) (‖s‖+1))
    (fun t => W_bound t (half_pos hs) (half_lt_self hs) hs' (by linarith))
  exact h.hasSum

lemma diff_U {s : ℂ} (hs : 0 < s.re) (hs' : s.re < 2) : DifferentiableAt ℂ U s := by
  let a := s.re / 2
  let r := ‖s‖ + 1
  have ha : 0 < a := half_pos hs
  let V := {z : ℂ | a < z.re ∧ z.re < 2 ∧ ‖z‖ < r}
  have ho : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt Complex.continuous_re continuous_const).inter
      (isOpen_lt continuous_norm continuous_const))
  have hd : DifferentiableOn ℂ U V :=
    Complex.differentiableOn_tsum_of_summable_norm (F := W) (sum_cost a r)
      (fun t z hz => (diff_W t (ha.trans hz.1) hz.2.1).differentiableWithinAt) ho
      (fun t z hz => W_bound t ha hz.1 hz.2.1 hz.2.2)
  exact hd.differentiableAt (ho.mem_nhds (show s ∈ V from ⟨half_lt_self hs,hs',by unfold r; linarith⟩))

def ds (t : ℤ) (s : ℂ) (n : ℕ) := (frozen t (n+1) : ℂ) * ((n : ℂ)+1)^(-s)
lemma ds_eq (t : ℤ) (s : ℂ) (n : ℕ) : ds t s n = raw t s (n+1) := by
  simp only [ds,frozen_eq,raw,X,Nat.cast_add,Nat.cast_one]

lemma ds_sum {s : ℂ} (hs : 1 < s.re) (t : ℤ) (ht : t^2 ≠ 4) : Summable (ds t s) :=
  ((summable_nat_add_iff 1).mpr (raw_sum ht hs)).congr (fun n => (ds_eq t s n).symm)

def original (s : ℂ) (t : ℤ) := if t^2 = 4 then (0:ℂ) else
  (I t s + I (-t) s) * (riemannZeta (2*s) / riemannZeta s * ∑' n, ds t s n)

lemma orig_eq {s : ℂ} (hs : 1 < s.re) : original s = (fun t => W t s) := by
  funext t
  by_cases ht : t^2 = 4
  · simp [original,W,ht]
  have : NeZero (M t) := ⟨(mpos ht).ne'⟩
  have he : ∑' n, raw t s n = ∑' n, ds t s n := by
    rw [(raw_sum ht hs).tsum_eq_zero_add,show raw t s 0 = 0 by simp [raw,rho],zero_add]
    exact tsum_congr (fun n => (ds_eq t s n).symm)
  rw [original,ite_eq_right ht,W_eq ht]
  dsimp only
  rw [← euler ht hs,Z,he]
end Shim
end

theorem Conjectures.Goldbach.Shimura1975NonsquareDiscriminantSeries : (by
  classical
  exact
    let rho := fun (t : ℤ) (q : ℕ) => ((Finset.range (2*q)).filter
      (fun b => Int.ModEq (4*(q : ℤ)) ((b : ℤ)^2+4) (t^2))).card
    let ds := fun (t : ℤ) (s : ℂ) (n : ℕ) => (rho t (n+1) : ℂ) * ((n : ℂ)+1)^(-s)
    let Z := fun (t : ℤ) (s : ℂ) => riemannZeta (2*s) / riemannZeta s * ∑' n : ℕ, ds t s n
    let I := fun (t : ℤ) (s : ℂ) => Complex.Gamma (23/2) * Complex.Gamma (1/2) / Complex.Gamma 12 *
      (∫ y : ℝ in Set.Ioi 0, (y : ℂ)^(s+10) /
        (((y : ℂ)^2 + Complex.I * (t : ℂ) * (y : ℂ) - ((t : ℂ)^2-4)/4) ^ (23/2 : ℂ)))
    let term := fun (s : ℂ) (t : ℤ) =>
      if t^2 = 4 then (0 : ℂ) else (I t s + I (-t) s) * Z t s
    let strip := {s : ℂ | 0 < s.re ∧ s.re < 2}
    ∃ U : ℂ → ℂ, DifferentiableOn ℂ U strip ∧
      ∀ s : ℂ, 1 < s.re → s.re < 2 →
        (∀ t : ℤ, t^2 ≠ 4 → Summable (ds t s)) ∧ HasSum (term s) (U s)) := by
  classical
  refine ⟨Shim.U, ?_, ?_⟩
  · intro s hs
    exact (Shim.diff_U hs.1 hs.2).differentiableWithinAt
  · intro s hs hs'
    refine ⟨Shim.ds_sum hs, ?_⟩
    change HasSum (Shim.original s) (Shim.U s)
    rw [Shim.orig_eq hs]
    exact Shim.has_W (zero_lt_one.trans hs) hs'

