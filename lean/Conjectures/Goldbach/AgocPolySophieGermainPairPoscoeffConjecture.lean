import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial

namespace GermainSplit

def primesTo (b : ℕ) := (Finset.range (b+1)).filter Nat.Prime

lemma exists_bound (b : ℕ) :
    ∃ u : ℕ, b < u ∧ (∏ p ∈ primesTo b, p ^ 2) ≤ u :=
  ⟨b + 1 + ∏ p ∈ primesTo b, p ^ 2, by omega, by omega⟩

noncomputable def cap (b : ℕ) := Classical.choose (exists_bound b)

lemma cap_gt (b : ℕ) : b < cap b := (Classical.choose_spec (exists_bound b)).1

lemma boundedCRT (b : ℕ) (a : ℕ → ℤ) :
    ∃ x : ℤ, 1 ≤ x ∧ x ≤ (cap b : ℤ) ∧
      ∀ p : ℕ, p.Prime → p ≤ b → x ≡ a p [ZMOD (p : ℤ)^2] := by
  let t := primesTo b
  let r := fun p : ℕ => ((a p - 1) % (p : ℤ)^2).toNat
  have mem : ∀ p, p ∈ t ↔ p.Prime ∧ p ≤ b := by
    intro p
    simp [t, primesTo, and_comm]
  have nz : ∀ p ∈ t, p^2 ≠ 0 :=
    fun p hp => pow_ne_zero _ ((mem p).mp hp).1.ne_zero
  have pw : Set.Pairwise (↑t : Set ℕ) (fun p q => Nat.Coprime (p^2) (q^2)) := by
    intro p hp q hq hne
    exact ((Nat.coprime_primes ((mem p).mp hp).1 ((mem q).mp hq).1).mpr hne).pow _ _
  let y := Nat.chineseRemainderOfFinset r (fun p => p^2) t nz pw
  have hy : y.val < ∏ p ∈ primesTo b, p^2 :=
    Nat.chineseRemainderOfFinset_lt_prod r (fun p => p^2) nz pw
  refine ⟨(y.val : ℤ) + 1, by omega, ?_, ?_⟩
  · have hcap : (∏ p ∈ primesTo b, p ^ 2) ≤ cap b := (Classical.choose_spec (exists_bound b)).2
    omega
  intro p hp pb
  have e := y.property p ((mem p).mpr ⟨hp,pb⟩)
  have h : (y.val : ℤ) ≡ a p - 1 [ZMOD (p : ℤ)^2] := by
    have h' := congrArg (fun z : ℕ => (z : ℤ))
      (show y.val % (p^2) = r p % (p^2) from e)
    have hpos : (p : ℤ)^2 ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
    simp only [Int.natCast_emod, Int.natCast_pow, r,
      Int.toNat_of_nonneg (Int.emod_nonneg (a p - 1) hpos), Int.emod_emod] at h'
    exact h'
  simpa using h.add_right 1

lemma reduceSq {p x y : ℤ} (h : x ≡ y [ZMOD p^2]) : x ≡ y [ZMOD p] :=
  h.of_dvd (dvd_pow_self _ (by decide))

lemma prime_not_one {p : ℕ} (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 :=
  (Nat.prime_iff_prime_int.mp hp).not_dvd_one

lemma prime_not_two {p : ℕ} (hp : p.Prime) (hne : p ≠ 2) : ¬ (p : ℤ) ∣ 2 := by
  intro h
  have h' : p ∣ 2 := by exact_mod_cast h
  have := Nat.le_of_dvd (by decide : 0 < 2) h'
  have := hp.two_le
  omega

noncomputable def b₁ := cap 11
noncomputable def b₂ := cap b₁
noncomputable def H := cap b₂ + 1

lemma bounds : 11 < b₁ ∧ b₁ < b₂ ∧ b₂ < cap b₂ :=
  ⟨cap_gt 11, cap_gt b₁, cap_gt b₂⟩

lemma mid (z : ℤ) : ∃ x : ℤ, 1 ≤ x ∧ x ≤ (b₁ : ℤ) ∧
    3 ∣ x ∧ 5 ∣ x ∧ 7 ∣ z - x ∧ 11 ∣ z - x := by
  obtain ⟨x,hx,xb,e⟩ := boundedCRT 11 (fun p => if p ≤ 5 then 0 else z)
  refine ⟨x,hx,xb,?_,?_,?_,?_⟩
  · exact Int.modEq_zero_iff_dvd.mp (reduceSq (e 3 (by decide) (by decide)))
  · exact Int.modEq_zero_iff_dvd.mp (reduceSq (e 5 (by decide) (by decide)))
  · exact Int.modEq_iff_dvd.mp (reduceSq (e 7 (by decide) (by decide)))
  · exact Int.modEq_iff_dvd.mp (reduceSq (e 11 (by decide) (by decide)))

lemma top (z : ℤ) : ∃ y : ℤ, 1 ≤ y ∧ y ≤ (b₂ : ℤ) ∧
    (∀ p : ℕ, p.Prime → p ≤ b₁ → ¬ (p : ℤ) ∣ y) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ≤ 11 → ¬ (p : ℤ) ∣ z - y) := by
  obtain ⟨y,hy,yb,e⟩ := boundedCRT b₁
    (fun p => if p ≠ 2 ∧ (p : ℤ) ∣ z - 1 then 2 else 1)
  refine ⟨y,hy,yb,?_,?_⟩
  · intro p hp pb
    rw [(reduceSq (e p hp pb)).dvd_iff]
    split
    · rename_i h
      exact prime_not_two hp h.1
    · exact prime_not_one hp
  intro p hp pn pb
  rw [((reduceSq (e p hp (pb.trans bounds.1.le))).sub_left z).dvd_iff]
  split
  · rename_i h
    intro hd
    apply prime_not_one hp
    convert dvd_sub h.2 hd using 1
    ring
  · rename_i h
    exact fun hd => h ⟨pn,hd⟩

noncomputable def baseResidue (z : ℤ) (p : ℕ) : ℤ :=
  if p = 3 then 3 else if p = 5 then 2 else if p = 7 then z - 7
  else if p = 11 then z - 5 else if p ≤ b₁ then -1 else z + 1

lemma base (z : ℤ) : ∃ x : ℤ, 1 ≤ x ∧ x ≤ (cap b₂ : ℤ) ∧
    x ≡ 3 [ZMOD (3 : ℤ)^2] ∧ 2*x+1 ≡ 5 [ZMOD (5 : ℤ)^2] ∧
    z-x ≡ 7 [ZMOD (7 : ℤ)^2] ∧ 2*(z-x)+1 ≡ 11 [ZMOD (11 : ℤ)^2] ∧
    (∀ p : ℕ, p.Prime → (p = 2 ∨ 11 < p) → p ≤ b₁ → x ≡ -1 [ZMOD (p : ℤ)]) ∧
    (∀ p : ℕ, p.Prime → b₁ < p → p ≤ b₂ → z-x ≡ -1 [ZMOD (p : ℤ)]) := by
  obtain ⟨x,hx,xb,e⟩ := boundedCRT b₂ (baseResidue z)
  obtain ⟨h1,h2,_⟩ := bounds
  have h : 11 ≤ b₂ := le_trans h1.le h2.le
  refine ⟨x,hx,xb,?_,?_,?_,?_,?_,?_⟩
  · exact e 3 (by decide) (le_trans (by decide : 3 ≤ 11) h)
  · have t : x ≡ 2 [ZMOD (5 : ℤ)^2] :=
      e 5 (by decide) (le_trans (by decide : 5 ≤ 11) h)
    exact (t.mul_left 2).add_right 1
  · have t : x ≡ z-7 [ZMOD (7 : ℤ)^2] :=
      e 7 (by decide) (le_trans (by decide : 7 ≤ 11) h)
    simpa using t.sub_left z
  · have t : x ≡ z-5 [ZMOD (11 : ℤ)^2] := e 11 (by decide) h
    have u : z-x ≡ 5 [ZMOD (11 : ℤ)^2] := by simpa using t.sub_left z
    exact (u.mul_left 2).add_right 1
  · intro p hp hn pb
    have t := reduceSq (e p hp (pb.trans h2.le))
    simpa only [baseResidue, ite_eq_right (show p ≠ 3 by omega), ite_eq_right (show p ≠ 5 by omega),
      ite_eq_right (show p ≠ 7 by omega), ite_eq_right (show p ≠ 11 by omega), ite_eq_left pb] using t
  · intro p hp hn pb
    have t := (reduceSq (e p hp pb)).sub_left z
    simp only [baseResidue, ite_eq_right (show p ≠ 3 by omega), ite_eq_right (show p ≠ 5 by omega),
      ite_eq_right (show p ≠ 7 by omega), ite_eq_right (show p ≠ 11 by omega), ite_eq_right (not_le.mpr hn)] at t
    simpa using t

lemma boundDvd {x : ℤ} (hx : 1 ≤ x) {b : ℕ} (xb : x ≤ (b : ℤ))
    {p : ℕ} (hd : (p : ℤ) ∣ x) : p ≤ b := by
  have := Nat.le_of_dvd (show 0 < x.natAbs by omega) (Int.natCast_dvd.mp hd)
  omega

lemma prim {P : ℤ[X]}
    (h : ∀ p : ℕ, p.Prime → (∀ i, (p : ℤ) ∣ P.coeff i) → False) :
    P.IsPrimitive := by
  rw [isPrimitive_iff_isUnit_of_C_dvd]
  intro r hr
  rw [Int.isUnit_iff_natAbs_eq]
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  exact h p hp fun i => dvd_trans (Int.natCast_dvd.mpr hd) ((C_dvd_iff_dvd_coeff r P).mp hr i)

lemma twiceCoeff (P : ℤ[X]) (k : ℕ) :
    (2 * P + 1).coeff k = 2 * P.coeff k + if k = 0 then 1 else 0 := by
  rw [coeff_add, coeff_one, ← show C (2 : ℤ) = (2 : ℤ[X]) by simp, coeff_C_mul]

lemma primBoth {P : ℤ[X]}
    (h : ∀ p : ℕ, p.Prime → (∀ i, i ≠ 0 → (p : ℤ) ∣ P.coeff i) →
      P.coeff 0 ≡ -1 [ZMOD (p : ℤ)]) :
    P.IsPrimitive ∧ (2 * P + 1).IsPrimitive := by
  constructor
  · apply prim
    intro p hp hd
    have hu := (h p hp (fun i _ => hd i)).dvd_iff.mp (hd 0)
    exact prime_not_one hp (by simpa using hu)
  apply prim
  intro p hp hd
  have c := hd 0
  rw [twiceCoeff, ite_eq_left rfl] at c
  have hn : p ≠ 2 := by
    rintro rfl
    apply prime_not_one hp
    have u : (2 : ℤ) ∣ 2 * P.coeff 0 := dvd_mul_right _ _
    simpa using dvd_sub c u
  have ht := h p hp fun i hi => by
    have d := hd i
    rw [twiceCoeff, ite_eq_right hi, add_zero] at d
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd d).resolve_left (prime_not_two hp hn)
  have u := ((ht.mul_left 2).add_right 1).dvd_iff.mp c
  exact prime_not_one hp (by norm_num at u; simpa using u)

lemma eisen {P : ℤ[X]} {n p : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hd : P.natDegree = n) (hu : P.IsPrimitive) (hl : ¬ (p : ℤ) ∣ P.coeff n)
    (hc : P.coeff 0 ≡ (p : ℤ) [ZMOD (p : ℤ)^2])
    (hm : ∀ k : ℕ, 0 < k → k < n → (p : ℤ) ∣ P.coeff k) :
    Irreducible P := by
  have pr := Nat.prime_iff_prime_int.mp hp
  apply irreducible_of_eisenstein_criterion
    ((Ideal.span_singleton_prime pr.ne_zero).mpr pr) _ _ _ _ hu
  · rw [Ideal.mem_span_singleton, leadingCoeff, hd]
    exact hl
  · intro k hk
    rw [Ideal.mem_span_singleton]
    by_cases he : k = 0
    · subst k
      exact (reduceSq hc).dvd_iff.mpr dvd_rfl
    exact hm k (Nat.pos_of_ne_zero he) (hd ▸ coe_lt_degree.mp hk)
  · exact natDegree_pos_iff_degree_pos.mp (hd.symm ▸ hn)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton, hc.dvd_iff, pow_two]
    intro h
    apply prime_not_one hp
    exact (mul_dvd_mul_iff_left pr.ne_zero).mp (by simpa using h)

lemma twiceEisen {P : ℤ[X]} {n p : ℕ} (hp : p.Prime) (hne : p ≠ 2) (hn : 0 < n)
    (hd : P.natDegree = n) (hu : (2*P+1).IsPrimitive) (hl : ¬ (p : ℤ) ∣ P.coeff n)
    (hc : 2*P.coeff 0+1 ≡ (p : ℤ) [ZMOD (p : ℤ)^2])
    (hm : ∀ k : ℕ, 0 < k → k < n → (p : ℤ) ∣ P.coeff k) :
    Irreducible (2*P+1) := by
  have lead : ¬ (p : ℤ) ∣ (2*P+1).coeff n := by
    rw [twiceCoeff, ite_eq_right hn.ne', add_zero]
    intro h
    exact hl (((Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h).resolve_left (prime_not_two hp hne))
  apply eisen hp hn _ hu lead
  · simpa only [twiceCoeff, ite_true, eq_self] using hc
  · intro k hk hkn
    rw [twiceCoeff, ite_eq_right hk.ne', add_zero]
    exact dvd_mul_of_dvd_right (hm k hk hkn) 2
  · apply natDegree_eq_of_le_of_coeff_ne_zero _ (fun h => lead (by rw [h]; exact dvd_zero _))
    rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [twiceCoeff, ite_eq_right (hn.trans hk).ne',
      coeff_eq_zero_of_natDegree_lt (hd ▸ hk : P.natDegree < k), mul_zero, add_zero]

lemma build (n : ℕ) (a : ℕ → ℤ) :
    ∃ P : ℤ[X], P.natDegree ≤ n ∧ ∀ k ≤ n, P.coeff k = a k := by
  refine ⟨∑ i ∈ Finset.range (n+1), monomial i (a i), ?_, ?_⟩
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    exact coeff_monomial_of_ne _ (by omega)
  intro k hk
  rw [finsetSum_coeff, Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (by omega)),
    coeff_monomial_same]
  intro i _ hi
  exact coeff_monomial_of_ne _ hi.symm

end GermainSplit

open GermainSplit

set_option maxHeartbeats 1200000 in
theorem Conjectures.Goldbach.AgocPolySophieGermainPairPoscoeffConjecture : (by
  classical
  exact ∀ n : ℕ, 2 ≤ n →
    ∃ H₀ : ℕ, ∀ f : Polynomial ℤ,
      f.natDegree = n →
      (∀ k : ℕ, k ≤ n → (H₀ : ℤ) ≤ f.coeff k) →
      ∃ g h : Polynomial ℤ,
        g.natDegree = n ∧ h.natDegree = n ∧
        (∀ k : ℕ, k ≤ n → 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k) ∧
        Irreducible g ∧ Irreducible (2 * g + 1) ∧
        Irreducible h ∧ Irreducible (2 * h + 1) ∧
        g + h = f) := by
  intro n hn
  refine ⟨H, ?_⟩
  intro f hf hfpos
  obtain ⟨h1,h2,h3⟩ := bounds
  obtain ⟨x,hx,xb,x3,x5,x7,x11,xg,xh⟩ := base (f.coeff 0)
  obtain ⟨y,hy,yb,yh,yg⟩ := top (f.coeff n)
  let m := fun k => Classical.choose (mid (f.coeff k))
  have hm : ∀ k, 1 ≤ m k ∧ m k ≤ (b₁ : ℤ) ∧
      3 ∣ m k ∧ 5 ∣ m k ∧ 7 ∣ f.coeff k - m k ∧ 11 ∣ f.coeff k - m k :=
    fun k => Classical.choose_spec (mid (f.coeff k))
  let a := fun k : ℕ => if k = 0 then x else if k = n then f.coeff n - y else m k
  obtain ⟨g,gl,gc⟩ := build n a
  let h := f - g
  have hc (k : ℕ) : h.coeff k = f.coeff k - g.coeff k := coeff_sub _ _ _
  have g0 : g.coeff 0 = x := gc 0 (Nat.zero_le n)
  have h0 : h.coeff 0 = f.coeff 0 - x := by rw [hc, g0]
  have gn : g.coeff n = f.coeff n - y := by
    simpa only [a, ite_eq_right (show n ≠ 0 by omega), ite_true, eq_self] using gc n le_rfl
  have ht : h.coeff n = y := by rw [hc, gn]; ring
  have gm (k : ℕ) (hk : 0 < k) (kn : k < n) : g.coeff k = m k := by
    simpa only [a, ite_eq_right hk.ne', ite_eq_right kn.ne] using gc k kn.le
  have pos : ∀ k ≤ n, 1 ≤ g.coeff k ∧ 1 ≤ h.coeff k := by
    intro k hk
    have big := hfpos k hk
    unfold H at big
    rw [hc]
    by_cases kz : k = 0
    · subst k
      rw [g0]
      omega
    by_cases ke : k = n
    · subst k
      rw [gn]
      omega
    rw [gm k (Nat.pos_of_ne_zero kz) (lt_of_le_of_ne hk ke)]
    obtain ⟨hs,hu,_⟩ := hm k
    omega
  have gd := natDegree_eq_of_le_of_coeff_ne_zero gl (ne_of_gt (show 0 < g.coeff n from lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (pos n le_rfl).1))
  have hl : h.natDegree ≤ n := (natDegree_sub_le f g).trans (max_le hf.le gl)
  have hd := natDegree_eq_of_le_of_coeff_ne_zero hl (ne_of_gt (show 0 < h.coeff n from lt_of_lt_of_le (by decide : (0 : ℤ) < 1) (pos n le_rfl).2))
  have gp : g.IsPrimitive ∧ (2*g+1).IsPrimitive := by
    apply primBoth
    intro p hp hdv
    have d := hdv 1 one_ne_zero
    rw [gm 1 (by decide) hn] at d
    rw [g0]
    apply xg p hp _ (boundDvd (hm 1).1 (hm 1).2.1 d)
    by_contra! he
    have u := hdv n (by omega)
    rw [gn] at u
    exact yg p hp he.1 he.2 u
  have hp' : h.IsPrimitive ∧ (2*h+1).IsPrimitive := by
    apply primBoth
    intro p hp hdv
    have d := hdv n (by omega)
    rw [ht] at d
    rw [h0]
    exact xh p hp (lt_of_not_ge fun pb => yh p hp pb d) (boundDvd hy yb d)
  have sn : 0 < n := by omega
  refine ⟨g,h,gd,hd,pos,?_,?_,?_,?_,by dsimp [h]; abel⟩
  · apply eisen (p := 3) (by decide) sn gd gp.1
    · rw [gn]
      exact yg 3 (by decide) (by decide) (by decide)
    · rw [g0]
      exact x3
    · intro k hk kn
      rw [gm k hk kn]
      exact (hm k).2.2.1
  · apply twiceEisen (p := 5) (by decide) (by decide) sn gd gp.2
    · rw [gn]
      exact yg 5 (by decide) (by decide) (by decide)
    · rw [g0]
      exact x5
    · intro k hk kn
      rw [gm k hk kn]
      exact (hm k).2.2.2.1
  · apply eisen (p := 7) (by decide) sn hd hp'.1
    · rw [ht]
      exact yh 7 (by decide) (le_trans (by decide : 7 ≤ 11) h1.le)
    · rw [h0]
      exact x7
    · intro k hk kn
      rw [hc,gm k hk kn]
      exact (hm k).2.2.2.2.1
  · apply twiceEisen (p := 11) (by decide) (by decide) sn hd hp'.2
    · rw [ht]
      exact yh 11 (by decide) h1.le
    · rw [h0]
      exact x11
    · intro k hk kn
      rw [hc,gm k hk kn]
      exact (hm k).2.2.2.2.2
