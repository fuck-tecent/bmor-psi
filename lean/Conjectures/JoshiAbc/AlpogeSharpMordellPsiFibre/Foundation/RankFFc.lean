import Mathlib
import Conjectures.JoshiAbc.AlpogeSharpMordellPsiFibre.Foundation.RankLattice

/- Adapted from Conjectures.JoshiAbc.AlpogeParshinPluriformRank.FFc at 47fa4090b. -/

open Polynomial

namespace PsiFibrePluriRank

noncomputable section

namespace FFcAux

variable {k : Type} [Field k]

/-- degree bound predicate: c is zero or has degree at most r at infinity -/
def Sb (r : ℤ) (c : RatFunc k) : Prop := c = 0 ∨ c.intDegree ≤ r

lemma Sb_zero (r : ℤ) : Sb r (0 : RatFunc k) := Or.inl rfl

lemma Sb_mono {r r' : ℤ} (h : r ≤ r') {c : RatFunc k} (hc : Sb r c) : Sb r' c := by
  rcases hc with hc | hc
  · exact Or.inl hc
  · exact Or.inr (hc.trans h)

lemma Sb_add {r : ℤ} {c d : RatFunc k} (hc : Sb r c) (hd : Sb r d) : Sb r (c + d) := by
  by_cases h : c + d = 0
  · exact Or.inl h
  rcases hc with hc | hc
  · rw [hc, zero_add]; exact hd
  rcases hd with hd | hd
  · rw [hd, add_zero]; exact Or.inr hc
  exact Or.inr ((RatFunc.intDegree_add_le h).trans (max_le hc hd))

lemma Sb_neg {r : ℤ} {c : RatFunc k} (hc : Sb r c) : Sb r (-c) := by
  rcases hc with hc | hc
  · left; rw [hc, neg_zero]
  · right; rwa [RatFunc.intDegree_neg]

lemma Sb_sub {r : ℤ} {c d : RatFunc k} (hc : Sb r c) (hd : Sb r d) : Sb r (c - d) := by
  rw [sub_eq_add_neg]; exact Sb_add hc (Sb_neg hd)

lemma Sb_mul {r r' : ℤ} {c d : RatFunc k} (hc : Sb r c) (hd : Sb r' d) :
    Sb (r + r') (c * d) := by
  by_cases h0 : c = 0
  · left; rw [h0, zero_mul]
  by_cases h1 : d = 0
  · left; rw [h1, mul_zero]
  rcases hc with hc | hc
  · exact absurd hc h0
  rcases hd with hd | hd
  · exact absurd hd h1
  right; rw [RatFunc.intDegree_mul h0 h1]; omega

lemma Sb_self (c : RatFunc k) : Sb c.intDegree c := Or.inr le_rfl

lemma Sb_algebraMap (a : k) : Sb 0 (algebraMap k (RatFunc k) a) := by
  right; rw [RatFunc.algebraMap_eq_C, RatFunc.intDegree_C]

lemma Sb_smul {r : ℤ} (a : k) {c : RatFunc k} (hc : Sb r c) : Sb r (a • c) := by
  rw [Algebra.smul_def]; simpa using Sb_mul (Sb_algebraMap a) hc

/-- the k-subspace of functions of degree at most r -/
def SbSub (r : ℤ) : Submodule k (RatFunc k) where
  carrier := {c | Sb r c}
  zero_mem' := (Sb_zero r); add_mem' := Sb_add
  smul_mem' a _ hc := Sb_smul a hc

lemma mem_SbSub {r : ℤ} {c : RatFunc k} : c ∈ (SbSub r : Submodule k (RatFunc k)) ↔ Sb r c :=
  Iff.rfl

lemma intDegree_X_pow (n : ℕ) : (RatFunc.X ^ n : RatFunc k).intDegree = n := by
  rw [← RatFunc.algebraMap_X, ← map_pow, RatFunc.intDegree_polynomial, natDegree_X_pow]

lemma intDegree_X_zpow (n : ℤ) : (RatFunc.X ^ n : RatFunc k).intDegree = n := by
  rcases n with n | n
  · rw [Int.ofNat_eq_natCast, zpow_natCast, intDegree_X_pow]
  · rw [zpow_negSucc, RatFunc.intDegree_inv, intDegree_X_pow, Int.negSucc_eq]; push_cast; ring

lemma X_zpow_ne_zero (n : ℤ) : (RatFunc.X ^ n : RatFunc k) ≠ 0 := zpow_ne_zero n RatFunc.X_ne_zero

lemma Sb_X_zpow (n : ℤ) : Sb n (RatFunc.X ^ n : RatFunc k) := Or.inr (intDegree_X_zpow n).le

lemma Sb_X_pow (n : ℕ) : Sb n (RatFunc.X ^ n : RatFunc k) := Or.inr (intDegree_X_pow n).le

lemma P_ne_zero {p : k[X]} (hp : p ≠ 0) : algebraMap k[X] (RatFunc k) p ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp

lemma P_C (a : k) :
    algebraMap k[X] (RatFunc k) (Polynomial.C a) = algebraMap k (RatFunc k) a := by
  rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

lemma Sb_P (p : k[X]) : Sb p.natDegree (algebraMap k[X] (RatFunc k) p) :=
  Or.inr (RatFunc.intDegree_polynomial).le

lemma mem_Oinf_iff (c : RatFunc k) : c ∈ Oinf k ↔ Sb 0 c := by
  classical
  unfold Oinf
  rw [Valuation.mem_valuationSubring_iff, RatFunc.inftyValuation_apply]
  by_cases hc : c = 0
  · simp [hc, Sb, RatFunc.InftyValuation.map_zero']
  · rw [RatFunc.inftyValuation_of_ne_zero k hc]
    simp [Sb, hc]

lemma Sb_X_sq_iff (c : RatFunc k) : Sb 0 (RatFunc.X ^ 2 * c) ↔ Sb (-2) c := by
  by_cases hc : c = 0
  · simp [hc, Sb]
  have h2 : (RatFunc.X ^ 2 : RatFunc k) ≠ 0 := pow_ne_zero 2 RatFunc.X_ne_zero
  simp only [Sb, hc, mul_eq_zero, h2, false_or, RatFunc.intDegree_mul h2 hc, intDegree_X_pow]
  push_cast; omega

lemma poly_eq_zero_of_Sb {p : k[X]} (h : Sb (-1) (algebraMap k[X] (RatFunc k) p)) : p = 0 := by
  by_contra hp
  rcases h with h | h
  · exact P_ne_zero hp h
  · rw [RatFunc.intDegree_polynomial] at h; omega

lemma exists_poly_sub (c : RatFunc k) :
    ∃ q : k[X], Sb (-1) (c - algebraMap k[X] (RatFunc k) q) := by
  have hd : c.denom.Monic := RatFunc.monic_denom c
  refine ⟨Polynomial.divByMonic c.num c.denom, ?_⟩
  have hdiv := Polynomial.modByMonic_add_div c.num c.denom
  have hd0 : algebraMap k[X] (RatFunc k) c.denom ≠ 0 := P_ne_zero (RatFunc.denom_ne_zero c)
  have key : c - algebraMap k[X] (RatFunc k) (Polynomial.divByMonic c.num c.denom) =
      algebraMap k[X] (RatFunc k) (Polynomial.modByMonic c.num c.denom) /
        algebraMap k[X] (RatFunc k) c.denom := by
    have hcd : c * algebraMap k[X] (RatFunc k) c.denom = algebraMap k[X] (RatFunc k) c.num :=
      ((div_eq_iff hd0).mp (RatFunc.num_div_denom c)).symm
    have hP := congrArg (algebraMap k[X] (RatFunc k)) hdiv
    rw [map_add, map_mul] at hP
    rw [eq_div_iff hd0, sub_mul, hcd]
    linear_combination (-1 : RatFunc k) * hP
  rw [key]
  by_cases hR : Polynomial.modByMonic c.num c.denom = 0
  · left; rw [hR, map_zero, zero_div]
  right
  have hd1 : c.denom ≠ 1 := by
    intro h; apply hR; rw [h]; exact Polynomial.modByMonic_one _
  have hlt := Polynomial.natDegree_modByMonic_lt c.num hd hd1
  rw [RatFunc.intDegree_div (P_ne_zero hR) hd0, RatFunc.intDegree_polynomial,
    RatFunc.intDegree_polynomial]
  omega

lemma poly_const_of_Sb {q : k[X]} (h : Sb 0 (algebraMap k[X] (RatFunc k) q)) :
    ∃ b : k, algebraMap k[X] (RatFunc k) q = algebraMap k (RatFunc k) b := by
  refine ⟨q.coeff 0, ?_⟩
  rw [← P_C]
  congr 1
  apply Polynomial.eq_C_of_natDegree_le_zero
  rcases h with h | h
  · rw [(map_eq_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mp h]; simp
  · rw [RatFunc.intDegree_polynomial] at h; omega

lemma exists_lead_neg_one {z : RatFunc k} (hz : Sb (-1) z) :
    ∃ b : k, Sb (-2) (z - algebraMap k (RatFunc k) b * RatFunc.X⁻¹) := by
  have hu : Sb 0 (RatFunc.X * z) := by
    have := Sb_mul (Sb_X_pow (k := k) 1) hz
    simpa using this
  obtain ⟨q, hq⟩ := exists_poly_sub (RatFunc.X * z)
  have hq0 : Sb 0 (algebraMap k[X] (RatFunc k) q) := by
    have := Sb_sub hu (Sb_mono (by norm_num) hq)
    simpa using this
  obtain ⟨b, hb⟩ := poly_const_of_Sb hq0
  refine ⟨b, ?_⟩
  have h2 := Sb_mul (Sb_X_zpow (k := k) (-1)) hq
  rw [hb] at h2
  have e : RatFunc.X ^ (-1 : ℤ) * (RatFunc.X * z - algebraMap k (RatFunc k) b) =
      z - algebraMap k (RatFunc k) b * RatFunc.X⁻¹ := by
    rw [zpow_neg_one]; field_simp [RatFunc.X_ne_zero]
  rw [e] at h2
  simpa using h2


lemma exists_decomp (c : RatFunc k) : ∃ a : k, ∃ p : k[X],
    Sb (-2) (c - algebraMap k[X] (RatFunc k) p - algebraMap k (RatFunc k) a * RatFunc.X⁻¹) := by
  obtain ⟨q, hq⟩ := exists_poly_sub c
  obtain ⟨b, hb⟩ := exists_lead_neg_one hq
  exact ⟨b, q, hb⟩

lemma decomp_unique {c : RatFunc k} {a a' : k} {p p' : k[X]}
    (h : Sb (-2) (c - algebraMap k[X] (RatFunc k) p - algebraMap k (RatFunc k) a * RatFunc.X⁻¹))
    (h' : Sb (-2)
      (c - algebraMap k[X] (RatFunc k) p' - algebraMap k (RatFunc k) a' * RatFunc.X⁻¹)) :
    a = a' := by
  have h2 := Sb_mul (Sb_X_pow (k := k) 1) (Sb_sub h' h)
  have e : RatFunc.X ^ 1 *
      ((c - algebraMap k[X] (RatFunc k) p' - algebraMap k (RatFunc k) a' * RatFunc.X⁻¹) -
        (c - algebraMap k[X] (RatFunc k) p - algebraMap k (RatFunc k) a * RatFunc.X⁻¹)) =
      algebraMap k[X] (RatFunc k) ((p - p') * Polynomial.X + Polynomial.C (a - a')) := by
    rw [map_add, map_mul, map_sub, RatFunc.algebraMap_X, P_C, map_sub]
    field_simp [RatFunc.X_ne_zero]
    ring
  rw [e] at h2
  have h3 := poly_eq_zero_of_Sb (Sb_mono (by norm_num) h2)
  have hc := congrArg (fun f : k[X] => f.coeff 0) h3
  simp at hc
  exact sub_eq_zero.mp hc

/-- the coefficient of t^(-1) in the decomposition k(t) = k[t] + k t^(-1) + t^(-2) O_infinity -/
def lamFun (c : RatFunc k) : k := Classical.choose (exists_decomp c)

lemma lamFun_spec (c : RatFunc k) : ∃ p : k[X],
    Sb (-2) (c - algebraMap k[X] (RatFunc k) p -
      algebraMap k (RatFunc k) (lamFun c) * RatFunc.X⁻¹) :=
  Classical.choose_spec (exists_decomp c)

lemma lamFun_eq {c : RatFunc k} {a : k} {p : k[X]}
    (h : Sb (-2) (c - algebraMap k[X] (RatFunc k) p - algebraMap k (RatFunc k) a * RatFunc.X⁻¹)) :
    lamFun c = a := by
  obtain ⟨p', hp'⟩ := lamFun_spec c
  exact decomp_unique hp' h

/-- the residue-type functional on k(t) -/
def lam : RatFunc k →ₗ[k] k where
  toFun := lamFun
  map_add' c d := by
    obtain ⟨p, hp⟩ := lamFun_spec c
    obtain ⟨q, hq⟩ := lamFun_spec d
    apply lamFun_eq (p := p + q)
    convert Sb_add hp hq using 1
    rw [map_add, map_add]; ring
  map_smul' a c := by
    obtain ⟨p, hp⟩ := lamFun_spec c
    apply lamFun_eq (p := Polynomial.C a * p)
    convert Sb_smul a hp using 1
    simp only [RingHom.id_apply, smul_eq_mul, Algebra.smul_def, map_mul, P_C]; ring

lemma lam_apply (c : RatFunc k) : lam c = lamFun c := rfl

lemma lam_P (p : k[X]) : lam (algebraMap k[X] (RatFunc k) p) = 0 :=
  lamFun_eq (p := p) (by simp [Sb_zero])

lemma lam_of_Sb {c : RatFunc k} (h : Sb (-2) c) : lam c = 0 :=
  lamFun_eq (p := 0) (by simpa using h)

lemma lam_X_inv : lam (RatFunc.X⁻¹ : RatFunc k) = 1 :=
  lamFun_eq (p := 0) (by simp [Sb_zero])

lemma lam_ne_zero {z : RatFunc k} (hz : z ≠ 0) (hd : z.intDegree = -1) : lam z ≠ 0 := by
  intro h0
  obtain ⟨p, hp⟩ := lamFun_spec z
  rw [← lam_apply, h0, map_zero, zero_mul, sub_zero] at hp
  have hz1 : Sb (-1) z := Or.inr hd.le
  have hp1 : Sb (-1) (algebraMap k[X] (RatFunc k) p) := by
    have := Sb_sub hz1 (Sb_mono (by norm_num) hp)
    simpa using this
  rw [poly_eq_zero_of_Sb hp1, map_zero, sub_zero] at hp
  rcases hp with hp | hp
  · exact hz hp
  · omega

lemma lam_X_zpow (n : ℤ) : lam (RatFunc.X ^ n : RatFunc k) = if n = -1 then 1 else 0 := by
  split_ifs with hn
  · rw [hn, zpow_neg_one, lam_X_inv]
  rcases le_or_gt 0 n with h | h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    rw [zpow_natCast, ← RatFunc.algebraMap_X, ← map_pow, lam_P]
  · exact lam_of_Sb (Sb_mono (by omega) (Sb_X_zpow n))

/-- Claim A -/
lemma mem_range_of_lam {y : RatFunc k}
    (h : ∀ p : k[X], lam (algebraMap k[X] (RatFunc k) p * y) = 0) :
    y ∈ Set.range (algebraMap k[X] (RatFunc k)) := by
  obtain ⟨q, hq⟩ := exists_poly_sub y
  by_cases hz : y - algebraMap k[X] (RatFunc k) q = 0
  · exact ⟨q, (sub_eq_zero.mp hz).symm⟩
  exfalso
  rcases hq with hq | hq
  · exact hz hq
  set z := y - algebraMap k[X] (RatFunc k) q with hzdef
  set m : ℕ := (-1 - z.intDegree).toNat with hm
  have hdeg : (RatFunc.X ^ m * z).intDegree = -1 := by
    rw [RatFunc.intDegree_mul (pow_ne_zero _ RatFunc.X_ne_zero) hz, intDegree_X_pow]; omega
  apply lam_ne_zero (mul_ne_zero (pow_ne_zero _ RatFunc.X_ne_zero) hz) hdeg
  have e : RatFunc.X ^ m * z = algebraMap k[X] (RatFunc k) (Polynomial.X ^ m) * y -
      algebraMap k[X] (RatFunc k) (Polynomial.X ^ m * q) := by
    rw [hzdef, map_mul, map_pow, RatFunc.algebraMap_X]; ring
  rw [e, map_sub, h, lam_P, sub_zero]

/-- Claim B -/
lemma Sb_of_lam {y : RatFunc k} (h : ∀ c : RatFunc k, Sb 0 c → lam (c * y) = 0) :
    Sb (-2) y := by
  by_contra hy
  have hy0 : y ≠ 0 := fun h0 => hy (Or.inl h0)
  have hyd : -2 < y.intDegree := by
    by_contra h'; exact hy (Or.inr (by omega))
  apply lam_ne_zero (mul_ne_zero (X_zpow_ne_zero (-1 - y.intDegree)) hy0) ?_
    (h _ (Sb_mono (by omega) (Sb_X_zpow _)))
  rw [RatFunc.intDegree_mul (X_zpow_ne_zero _) hy0, intDegree_X_zpow]; ring

lemma exists_step (R : ℕ) {c : RatFunc k} (hc : Sb (-((R:ℤ) + 1)) c) :
    ∃ b : k, Sb (-((R:ℤ) + 2)) (c - b • RatFunc.X ^ (-((R:ℤ) + 1))) := by
  have hz : Sb (-1) (RatFunc.X ^ (R:ℤ) * c) := Sb_mono (by omega) (Sb_mul (Sb_X_zpow _) hc)
  obtain ⟨b, hb⟩ := exists_lead_neg_one hz
  refine ⟨b, ?_⟩
  have h2 := Sb_mul (Sb_X_zpow (k := k) (-(R:ℤ))) hb
  have hx : (-(R:ℤ) + -1) = -((R:ℤ) + 1) := by ring
  have e : RatFunc.X ^ (-(R:ℤ)) *
      (RatFunc.X ^ (R:ℤ) * c - algebraMap k (RatFunc k) b * RatFunc.X⁻¹) =
      c - b • RatFunc.X ^ (-((R:ℤ) + 1)) := by
    rw [Algebra.smul_def, mul_sub, ← mul_assoc, ← zpow_add₀ RatFunc.X_ne_zero, neg_add_cancel,
      zpow_zero, one_mul, ← zpow_neg_one, mul_left_comm, ← zpow_add₀ RatFunc.X_ne_zero, hx]
  rw [e] at h2
  exact Sb_mono (by omega) h2

lemma exists_decomp_R (R : ℕ) (c : RatFunc k) : ∃ q : k[X], ∃ b : ℕ → k,
    Sb (-((R:ℤ) + 1)) (c - algebraMap k[X] (RatFunc k) q -
      ∑ j ∈ Finset.range R, b j • RatFunc.X ^ (-((j:ℤ) + 1))) := by
  induction R with
  | zero =>
    obtain ⟨q, hq⟩ := exists_poly_sub c
    exact ⟨q, fun _ => 0, by simpa using hq⟩
  | succ R ih =>
    obtain ⟨q, b, h⟩ := ih
    obtain ⟨b', hb'⟩ := exists_step R h
    refine ⟨q, fun j => if j = R then b' else b j, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_left rfl]
    have hs : ∑ j ∈ Finset.range R,
        (if j = R then b' else b j) • (RatFunc.X ^ (-((j:ℤ) + 1)) : RatFunc k) =
        ∑ j ∈ Finset.range R, b j • RatFunc.X ^ (-((j:ℤ) + 1)) :=
      Finset.sum_congr rfl (fun j hj => by rw [ite_eq_right (Finset.mem_range.mp hj).ne])
    rw [hs]
    refine Sb_mono (r := -((R:ℤ) + 2)) (le_of_eq (by push_cast; ring)) ?_
    convert hb' using 1
    ring

lemma decomp_eq (R : ℕ) (a : RatFunc k) : ∃ q : k[X], ∃ b : ℕ → k, ∃ rem : RatFunc k,
    Sb (-((R:ℤ) + 1)) rem ∧ a = algebraMap k[X] (RatFunc k) q +
      ∑ j ∈ Finset.range R, b j • RatFunc.X ^ (-((j:ℤ) + 1)) + rem := by
  obtain ⟨q, b, h⟩ := exists_decomp_R R a
  exact ⟨q, b, _, h, by ring⟩

lemma exists_bound (T : Finset (RatFunc k)) : ∃ r : ℤ, ∀ y ∈ T, Sb r y := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a T _ ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨max r a.intDegree, fun y hy => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Sb_mono (le_max_right _ _) (Sb_self _)
    · exact Sb_mono (le_max_left _ _) (hr y hy)

/-- polynomials of bounded degree inside k(t) -/
def PolyBd (m : ℤ) : Submodule k (RatFunc k) where
  carrier := {c | c ∈ (algebraMap k[X] (RatFunc k)).range ∧ Sb m c}
  zero_mem' := (⟨Subring.zero_mem _, Sb_zero m⟩); add_mem' ha hb := ⟨Subring.add_mem _ ha.1 hb.1, Sb_add ha.2 hb.2⟩
  smul_mem' a c hc := ⟨by rw [Algebra.smul_def, ← P_C]; exact Subring.mul_mem _ ⟨_, rfl⟩ hc.1,
    Sb_smul a hc.2⟩

instance PolyBd_finite (m : ℤ) : Module.Finite k (PolyBd (k := k) m) := by
  have hle : PolyBd (k := k) m ≤ Submodule.map
      (IsScalarTower.toAlgHom k k[X] (RatFunc k)).toLinearMap
      (Polynomial.degreeLT k (m.toNat + 1)) := by
    rintro c ⟨⟨p, rfl⟩, hc⟩
    refine ⟨p, ?_, rfl⟩
    rw [SetLike.mem_coe, Polynomial.mem_degreeLT]
    by_cases hp : p = 0
    · rw [hp, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rcases hc with hc | hc
      · exact absurd hc (P_ne_zero hp)
      rw [RatFunc.intDegree_polynomial] at hc
      rw [Polynomial.degree_eq_natDegree hp]
      exact_mod_cast (by omega : p.natDegree < m.toNat + 1)
  have : Module.Finite k (Polynomial.degreeLT k (m.toNat + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv k _).symm
  exact Submodule.finiteDimensional_of_le hle

variable {V : Type} [AddCommGroup V] [Module (RatFunc k) V] [Module k V]
  [IsScalarTower k (RatFunc k) V]

omit [IsScalarTower k (RatFunc k) V] in
lemma N_bound {N : Submodule k V} (hN : IsInfLattice N) (v : V) :
    ∃ r : ℤ, ∀ c : RatFunc k, Sb (-r) c → c • v ∈ N := by
  have hv : v ∈ Submodule.span (RatFunc k) (N : Set V) := by rw [hN.2]; trivial
  induction hv using Submodule.span_induction with
  | mem x hx => exact ⟨0, fun c hc => hN.1 c ((mem_Oinf_iff c).mpr (by simpa using hc)) x hx⟩
  | zero => exact ⟨0, fun c _ => by rw [smul_zero]; exact N.zero_mem⟩
  | add x y _ _ hx hy =>
    obtain ⟨r1, h1⟩ := hx
    obtain ⟨r2, h2⟩ := hy
    refine ⟨max r1 r2, fun c hc => ?_⟩
    rw [smul_add]
    exact N.add_mem (h1 c (Sb_mono (by omega) hc)) (h2 c (Sb_mono (by omega) hc))
  | smul a x _ hx =>
    obtain ⟨r, h⟩ := hx
    refine ⟨r + a.intDegree, fun c hc => ?_⟩
    rw [smul_smul]
    exact h _ (Sb_mono (by omega) (Sb_mul hc (Sb_self a)))

lemma B_smul_right (B : LinearMap.BilinForm (RatFunc k) V) (a : k) (v w : V) :
    B v (a • w) = a • B v w := by
  rw [← algebraMap_smul (RatFunc k) a w, map_smul, algebraMap_smul]

lemma B_smul_left (B : LinearMap.BilinForm (RatFunc k) V) (a : k) (v w : V) :
    B (a • v) w = a • B v w := by
  rw [← algebraMap_smul (RatFunc k) a v, map_smul, LinearMap.smul_apply, algebraMap_smul]

/-- the pairing w maps to the functional v to lam (B v w) -/
def pairing (B : LinearMap.BilinForm (RatFunc k) V) : V →ₗ[k] Module.Dual k V :=
  LinearMap.mk₂ k (fun w v => lam (B v w))
    (fun w1 w2 v => by rw [map_add, map_add])
    (fun a w v => by rw [B_smul_right, map_smul, smul_eq_mul])
    (fun w v1 v2 => by rw [map_add, LinearMap.add_apply, map_add])
    (fun a w v => by rw [B_smul_left, map_smul, smul_eq_mul])

lemma pairing_apply (B : LinearMap.BilinForm (RatFunc k) V) (w v : V) :
    pairing B w v = lam (B v w) := rfl

end FFcAux

open FFcAux

variable {k : Type} [Field k] {V : Type} [AddCommGroup V] [Module (RatFunc k) V] [Module k V]
  [IsScalarTower k (RatFunc k) V]

/-- FF-c main: h1(M, N) = h0(polyDual M, infDual2 N), and h1 is finite -/
theorem FFc_duality [FiniteDimensional (RatFunc k) V] (B : LinearMap.BilinForm (RatFunc k) V)
    (hB : B.Nondegenerate) (M N : Submodule k V) (hM : IsPolyLattice M) (hN : IsInfLattice N) :
    Module.Finite k (V ⧸ (M ⊔ N)) ∧
      Module.finrank k (V ⧸ (M ⊔ N)) = Module.finrank k ↥(polyDual B M ⊓ infDual2 B N) := by
  classical
  obtain ⟨bs, hbsM, hspan, hli⟩ := exists_linearIndependent (RatFunc k) (M : Set V)
  have hsp : ⊤ ≤ Submodule.span (RatFunc k) (Set.range ((↑) : bs → V)) := by
    rw [Subtype.range_coe, hspan, hM.2]
  let e : Module.Basis bs (RatFunc k) V := Module.Basis.mk hli hsp
  have : Finite bs := Module.Finite.finite_basis e
  have : Fintype bs := Fintype.ofFinite bs
  have heM : ∀ i, e i ∈ M := fun i => by rw [Module.Basis.mk_apply]; exact hbsM i.2
  choose rr hrr using fun i => N_bound hN (e i)
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ i, rr i ≤ R := by
    refine ⟨(∑ i, |rr i|).toNat, fun i => ?_⟩
    have h1 : rr i ≤ ∑ j, |rr j| := (le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |rr j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    omega
  have heN : ∀ i, ∀ c : RatFunc k, Sb (-((R:ℤ) + 1)) c → c • e i ∈ N := by
    intro i c hc
    exact hrr i c (Sb_mono (by have := hR i; omega) hc)
  have hPM : ∀ (p : k[X]) i, algebraMap k[X] (RatFunc k) p • e i ∈ M :=
    fun p i => hM.1 p _ (heM i)
  -- finiteness of the quotient
  have hfin : Module.Finite k (V ⧸ (M ⊔ N)) := by
    let G : bs × Fin R → V ⧸ (M ⊔ N) := fun p =>
      (M ⊔ N).mkQ ((RatFunc.X ^ (-(((p.2 : ℕ) : ℤ) + 1)) : RatFunc k) • e p.1)
    have htop : (⊤ : Submodule k (V ⧸ (M ⊔ N))) ≤ Submodule.span k (Set.range G) := by
      rintro y -
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ y
      rw [← e.sum_repr v, map_sum]
      refine Submodule.sum_mem _ (fun i _ => ?_)
      generalize e.repr v i = a
      obtain ⟨q, b, rem, hq, rfl⟩ := decomp_eq R a
      rw [add_smul, add_smul, map_add, map_add]
      refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
      · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.mem_sup_left (hPM q i))]
        exact zero_mem _
      · rw [Finset.sum_smul, map_sum]
        refine Submodule.sum_mem _ (fun j hj => ?_)
        rw [smul_assoc, map_smul]
        exact Submodule.smul_mem _ _
          (Submodule.subset_span ⟨(i, ⟨j, Finset.mem_range.mp hj⟩), rfl⟩)
      · rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero _).mpr
          (Submodule.mem_sup_right (heN i _ hq))]
        exact zero_mem _
    rw [Module.finite_def]
    refine ⟨(Set.finite_range G).toFinset, ?_⟩
    rw [Set.Finite.coe_toFinset]
    exact le_antisymm le_top htop
  refine ⟨hfin, ?_⟩
  -- the pairing
  have hann : ∀ w : ↥(polyDual B M ⊓ infDual2 B N),
      pairing B (w : V) ∈ (M ⊔ N).dualAnnihilator := by
    rintro ⟨w, hwM, hwN⟩
    rw [Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    rw [map_add, pairing_apply, pairing_apply]
    obtain ⟨p, hp⟩ := hwM y hy
    rw [← hp, lam_P, zero_add]
    exact lam_of_Sb ((Sb_X_sq_iff _).mp ((mem_Oinf_iff _).mp (hwN z hz)))
  let Ψ := LinearMap.codRestrict _ ((pairing B).domRestrict (polyDual B M ⊓ infDual2 B N)) hann
  have hΨ : ∀ w v, ((Ψ w : (M ⊔ N).dualAnnihilator) : Module.Dual k V) v = lam (B v w) :=
    fun _ _ => rfl
  have hinj : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨w, hw⟩ h0
    have h1 : ∀ v, lam (B v w) = 0 := fun v => by
      have := congrArg (fun f : (M ⊔ N).dualAnnihilator => (f : Module.Dual k V) v) h0
      simpa only [hΨ, ZeroMemClass.coe_zero, LinearMap.zero_apply] using this
    have h2 : ∀ v, B v w = 0 := by
      intro v
      by_contra hb
      have := h1 ((RatFunc.X⁻¹ * (B v w)⁻¹) • v)
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hb, mul_one,
        lam_X_inv] at this
      exact one_ne_zero this
    exact Subtype.ext (hB.2 w h2)
  have hsurj : Function.Surjective Ψ := by
    rintro ⟨φ, hφ⟩
    rw [Submodule.mem_dualAnnihilator] at hφ
    have hφM : ∀ x ∈ M, φ x = 0 := fun x hx => hφ x (Submodule.mem_sup_left hx)
    have hφN : ∀ x ∈ N, φ x = 0 := fun x hx => hφ x (Submodule.mem_sup_right hx)
    let f : bs → RatFunc k := fun i => ∑ j ∈ Finset.range R,
      φ ((RatFunc.X ^ (-((j:ℤ) + 1)) : RatFunc k) • e i) • (RatFunc.X : RatFunc k) ^ j
    have hfP : ∀ i, f i ∈ (algebraMap k[X] (RatFunc k)).range := by
      intro i
      refine Subring.sum_mem _ (fun j _ => ?_)
      rw [Algebra.smul_def, ← P_C, ← RatFunc.algebraMap_X, ← map_pow, ← map_mul]
      exact ⟨_, rfl⟩
    have hfS : ∀ i, Sb ((R:ℤ) - 1) (f i) := by
      intro i
      show f i ∈ (SbSub ((R:ℤ) - 1) : Submodule k (RatFunc k))
      refine Submodule.sum_mem _ (fun j hj => ?_)
      rw [mem_SbSub]
      exact Sb_smul _ (Sb_mono (by have := Finset.mem_range.mp hj; omega) (Sb_X_pow j))
    have hloc : ∀ i (a : RatFunc k), lam (a * f i) = φ (a • e i) := by
      intro i a
      obtain ⟨q, b, rem, hq, rfl⟩ := decomp_eq R a
      rw [add_mul, add_mul, add_smul, add_smul, map_add, map_add, map_add, map_add]
      have t1 : lam (algebraMap k[X] (RatFunc k) q * f i) = 0 := by
        obtain ⟨p, hp⟩ := hfP i
        rw [← hp, ← map_mul, lam_P]
      have t2 : φ (algebraMap k[X] (RatFunc k) q • e i) = 0 := hφM _ (hPM q i)
      have t3 : lam (rem * f i) = 0 := lam_of_Sb (Sb_mono (by omega) (Sb_mul hq (hfS i)))
      have t4 : φ (rem • e i) = 0 := hφN _ (heN i _ hq)
      rw [t1, t2, t3, t4, add_zero, add_zero, zero_add, zero_add, Finset.sum_mul, Finset.sum_smul,
        map_sum, map_sum]
      refine Finset.sum_congr rfl (fun m hm => ?_)
      rw [smul_mul_assoc, smul_assoc, map_smul, map_smul]
      congr 1
      rw [Finset.mul_sum, map_sum]
      have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
      simp_rw [mul_smul_comm, map_smul, ← zpow_natCast, ← zpow_add₀ hX0, lam_X_zpow]
      rw [Finset.sum_eq_single m]
      · rw [ite_eq_left (by ring), smul_eq_mul, mul_one]
      · intro j _ hjm
        rw [ite_eq_right (by omega), smul_zero]
      · intro hm'; exact absurd hm hm'
    let ℓ : Module.Dual (RatFunc k) V := e.constr (RatFunc k) f
    let w := (B.flip.toDual hB.flip).symm ℓ
    have hBw : ∀ v, B v w = ℓ v := fun v => by
      have := LinearMap.BilinForm.apply_toDual_symm_apply (B := B.flip) (hB := hB.flip) ℓ v
      rw [← this]; rfl
    have hkey : ∀ v, lam (B v w) = φ v := by
      intro v
      rw [hBw]
      conv_lhs => rw [← e.sum_repr v]
      conv_rhs => rw [← e.sum_repr v]
      rw [map_sum, map_sum, map_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [map_smul, Module.Basis.constr_basis, smul_eq_mul, hloc]
    have hwM : w ∈ polyDual B M := by
      show ∀ x ∈ M, B x w ∈ Set.range (algebraMap k[X] (RatFunc k))
      intro x hx
      apply mem_range_of_lam
      intro p
      rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hkey]
      exact hφM _ (hM.1 p x hx)
    have hwN : w ∈ infDual2 B N := by
      show ∀ x ∈ N, RatFunc.X ^ 2 * B x w ∈ Oinf k
      intro x hx
      rw [mem_Oinf_iff, Sb_X_sq_iff]
      apply Sb_of_lam
      intro c hc
      rw [← smul_eq_mul, ← LinearMap.smul_apply, ← map_smul, hkey]
      exact hφN _ (hN.1 c ((mem_Oinf_iff c).mpr hc) x hx)
    refine ⟨⟨w, hwM, hwN⟩, ?_⟩
    apply Subtype.ext
    ext v
    rw [hΨ, hkey]
  let E := LinearEquiv.ofBijective Ψ ⟨hinj, hsurj⟩
  rw [← Subspace.dual_finrank_eq,
    LinearEquiv.finrank_eq (Submodule.dualQuotEquivDualAnnihilator (M ⊔ N)),
    LinearEquiv.finrank_eq E.symm]

/-- FF-c finiteness of h0 for bounded lattices -/
theorem FFc_h0_finite [FiniteDimensional (RatFunc k) V] (M N : Submodule k V)
    (hM : ∃ s : Finset V, ∀ x ∈ M, ∃ c : V → k[X],
      x = ∑ v ∈ s, (algebraMap k[X] (RatFunc k) (c v)) • v)
    (hN : ∃ s : Finset V, ∀ x ∈ N, ∃ c : V → RatFunc k,
      (∀ v, c v ∈ Oinf k) ∧ x = ∑ v ∈ s, c v • v) :
    Module.Finite k ↥(M ⊓ N) := by
  classical
  obtain ⟨s, hs⟩ := hM
  obtain ⟨s', hs'⟩ := hN
  obtain ⟨e⟩ : Nonempty (Module.Basis (Fin (Module.finrank (RatFunc k) V)) (RatFunc k) V) :=
    ⟨Module.finBasis (RatFunc k) V⟩
  obtain ⟨D, hD0, hD⟩ : ∃ D : k[X], D ≠ 0 ∧ ∀ i, ∀ v ∈ s,
      algebraMap k[X] (RatFunc k) D * e.coord i v ∈ (algebraMap k[X] (RatFunc k)).range := by
    refine ⟨∏ p ∈ (Finset.univ ×ˢ s), (e.coord p.1 p.2).denom,
      Finset.prod_ne_zero_iff.mpr (fun p _ => RatFunc.denom_ne_zero _), fun i v hv => ?_⟩
    have hmem : (i, v) ∈ (Finset.univ ×ˢ s) := Finset.mem_product.mpr ⟨Finset.mem_univ _, hv⟩
    have hy : algebraMap k[X] (RatFunc k) (e.coord i v).denom * e.coord i v =
        algebraMap k[X] (RatFunc k) (e.coord i v).num := by
      rw [mul_comm]
      exact ((div_eq_iff (P_ne_zero (RatFunc.denom_ne_zero _))).mp
        (RatFunc.num_div_denom (e.coord i v))).symm
    refine ⟨(∏ p ∈ (Finset.univ ×ˢ s).erase (i, v), (e.coord p.1 p.2).denom) *
      (e.coord i v).num, ?_⟩
    rw [← Finset.mul_prod_erase _ _ hmem]
    dsimp only
    rw [map_mul, map_mul, ← hy]
    ring
  obtain ⟨r, hr0⟩ := exists_bound
    ((Finset.univ ×ˢ s').image (fun p : Fin (Module.finrank (RatFunc k) V) × V => e.coord p.1 p.2))
  have hr : ∀ i, ∀ v ∈ s', Sb r (e.coord i v) := by
    intro i v hv
    apply hr0
    rw [Finset.mem_image]
    exact ⟨(i, v), Finset.mem_product.mpr ⟨Finset.mem_univ i, hv⟩, rfl⟩
  have hcoord : ∀ x ∈ M ⊓ N, ∀ i, algebraMap k[X] (RatFunc k) D * e.coord i x ∈
      PolyBd (k := k) ((D.natDegree : ℤ) + r) := by
    intro x hx i
    obtain ⟨hxM, hxN⟩ := Submodule.mem_inf.mp hx
    constructor
    · obtain ⟨c, hc⟩ := hs x hxM
      rw [hc, map_sum, Finset.mul_sum]
      refine Subring.sum_mem _ (fun v hv => ?_)
      rw [map_smul, smul_eq_mul, mul_left_comm]
      exact Subring.mul_mem _ ⟨_, rfl⟩ (hD i v hv)
    · obtain ⟨c, hc, hxc⟩ := hs' x hxN
      have h1 : Sb r (e.coord i x) := by
        rw [hxc, map_sum]
        show _ ∈ (SbSub r : Submodule k (RatFunc k))
        refine Submodule.sum_mem _ (fun v hv => ?_)
        rw [mem_SbSub, map_smul, smul_eq_mul]
        simpa using Sb_mul ((mem_Oinf_iff _).mp (hc v)) (hr i v hv)
      exact Sb_mul (Sb_P D) h1
  let g : ↥(M ⊓ N) →ₗ[k] (Fin (Module.finrank (RatFunc k) V) →
      PolyBd (k := k) ((D.natDegree : ℤ) + r)) :=
    LinearMap.pi (fun i => LinearMap.codRestrict _
      ((LinearMap.mulLeft k (algebraMap k[X] (RatFunc k) D)) ∘ₗ
        ((e.coord i).restrictScalars k) ∘ₗ (M ⊓ N).subtype) (fun x => hcoord x.1 x.2 i))
  have hg : Function.Injective g := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have h2 : ∀ i, e.coord i x = 0 := by
      intro i
      have h1 : algebraMap k[X] (RatFunc k) D * e.coord i x = 0 := by
        have := congrArg (fun f => ((f i : PolyBd (k := k) ((D.natDegree : ℤ) + r)) : RatFunc k)) hx
        exact this
      exact (mul_eq_zero.mp h1).resolve_left (P_ne_zero hD0)
    exact Subtype.ext (e.forall_coord_eq_zero_iff.mp h2)
  exact FiniteDimensional.of_injective g hg

end

end PsiFibrePluriRank
