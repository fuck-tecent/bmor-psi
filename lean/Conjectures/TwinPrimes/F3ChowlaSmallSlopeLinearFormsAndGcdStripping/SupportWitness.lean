import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportGrouped
import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportShifted

/- WitnessSimple -/
namespace Chowla02
open Polynomial Finset UniqueFactorizationMonoid

variable {S : Finset R3} {A : R3}

/-- A squarefree witness of degree greater than half the degree of A
contains a prime which occurs only once in A. -/
theorem witnessSimple (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (ha : A ≠ 0)
    (hd : (∏ P ∈ S, P) ∣ A) (hlt : A.natDegree < 2*(∏ P ∈ S, P).natDegree) :
    ∃ P ∈ S, P ∣ A ∧ ¬ P^2 ∣ A := by
  have hc (P : R3) (hp : P ∈ S) (Q : R3) (hq : Q ∈ S) (hne : P ≠ Q) :
      IsCoprime P Q := by
    obtain ⟨hpm,hpi⟩ := hS P hp
    obtain ⟨hqm,hqi⟩ := hS Q hq
    apply hpi.coprime_iff_not_dvd.mpr
    exact fun h => hne (eq_of_monic_of_associated hpm hqm (hpi.associated_of_dvd hqi h))
  by_contra h
  have hs : (∏ P ∈ S, P)^2 ∣ A := by
    rw [← prod_pow]
    refine Finset.prod_dvd_of_coprime (fun P hp Q hq hn =>
      (hc P hp Q hq hn).pow_left.pow_right) ?_
    intro P hp
    by_contra hp2
    exact h ⟨P,hp,(dvd_prod_of_mem (fun Q => Q) hp).trans hd,hp2⟩
  have he := natDegree_le_of_dvd hs ha
  rw [natDegree_pow] at he
  exact hlt.not_ge he

theorem witnessSimple_count (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (ha : A ≠ 0)
    (hd : (∏ P ∈ S, P) ∣ A) (hlt : A.natDegree < 2*(∏ P ∈ S, P).natDegree) :
    ∃ P ∈ S, (normalizedFactors A).count P = 1 := by
  obtain ⟨P,hp,h₁,h₂⟩ := witnessSimple hS ha hd hlt
  obtain ⟨hpm,hpi⟩ := hS P hp
  exact ⟨P,hp,count_normalizedFactors_eq hpi hpm.normalize_eq_self (by rwa [pow_one]) h₂⟩

end Chowla02

/- WitnessWindow -/
namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

variable {n d e r : ℕ} {M L p f g h : R3}

theorem Window.wideA_twice (H : Window n d e r) (he : M.natDegree = e)
    (hr : p.natDegree = r) (hf : f.natDegree = n-d) :
    (W (M*p) f).natDegree < 2*Window.wideA n d e r := by
  have hb := H.budget
  have hp := H.pos
  have ht := W_natDegree_le (M*p) f
  have hm : (M*p).natDegree ≤ e+r := natDegree_mul_le_of_le he.le hr.le
  unfold Window.wideA Window.a Window.v Window.Δ Window.s Window.m
  omega

theorem witness_ord_one {P A : R3} (ha : A ≠ 0) (hm : P.Monic) (hi : Irreducible P)
    (hd : P ∣ A) (h₂ : ¬ P^2 ∣ A) : FqtPellet.ord P A = 1 := by
  have hp := (mem_primes_iff ha).mpr ⟨hm,hi,hd⟩
  rw [FqtPellet.ord_vp ha hp]
  have hle := (pow_dvd_iff_le_vp hm hi ha 1).mp (by simpa only [pow_one] using hd)
  have hlt : ¬ 2 ≤ vp P A := fun hl => h₂ ((pow_dvd_iff_le_vp hm hi ha 2).mpr hl)
  omega

/-- The first witness always contributes a usable prime, even if there
are no large odd factors. Non-divisibility of the determinant separates
the two rows and also excludes divisors of M. -/
theorem witness_active (H : Window n d e r) (he : M.natDegree = e)
    (hi : Irreducible p) (hr : p.natDegree = r) (hf : f.natDegree = n-d)
    (hd : M*g-L*f = h) (hz : W (M*p) f ≠ 0) (S : Finset R3)
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r)
    (ha : (∏ P ∈ S,P).natDegree = Window.wideA n d e r)
    (hdiv : (∏ P ∈ S,P) ∣ W (M*p) f)
    (hc : IsCoprime (∏ P ∈ S,P) (W (p*(M*L)) h)) :
    ∃ P ∈ S, P ∈ FqtPellet.avoid (W (M*p) f) (M*p) ∧
      FqtPellet.ord P (W (M*p) f) = 1 ∧ ¬ P ∣ W (L*p) g ∧
      r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r := by
  have hlt := H.wideA_twice he hr hf
  rw [← ha] at hlt
  obtain ⟨P,hP,h₁,h₂⟩ := witnessSimple (fun P hP => ⟨(hS P hP).1,(hS P hP).2.1⟩) hz hdiv hlt
  obtain ⟨hm,hpi,hlo,hhi⟩ := hS P hP
  have hn : ¬ P ∣ W (p*(M*L)) h := fun hp => hpi.not_isUnit
    (hc.isUnit_of_dvd' (dvd_prod_of_mem (fun Q => Q) hP) hp)
  have hM : ¬ P ∣ M := by
    intro hp
    apply hn
    rw [witness_det p hd]
    exact dvd_sub ((dvd_pow hp (by decide : 2 ≠ 0)).mul_right _) (h₁.mul_left _)
  have hpp : ¬ P ∣ p := by
    intro hv
    have eq := natDegree_le_of_dvd (hpi.associated_of_dvd hi hv).symm.dvd hm.ne_zero
    have := H.pos
    omega
  refine ⟨P,hP,?_,witness_ord_one hz hm hpi h₁ h₂,
    fun hp => hn (common_support_dvd hd h₁ hp),hlo,hhi⟩
  exact mem_sel.mpr ⟨(mem_primes_iff hz).mpr ⟨hm,hpi,h₁⟩,
    fun hp => (hpi.prime.dvd_or_dvd hp).elim hM hpp⟩

end Chowla02

/- SmoothCRT -/
namespace Chowla02
open Polynomial Finset
open scoped Classical BigOperators

/-- Each translation of the target can be lifted to a translation of
the source. Averaging the translated identity gives uniformity. -/
theorem smoothCRT_average {X Y : Type} [AddCommGroup X] [Fintype X]
    [AddCommGroup Y] [Fintype Y] (g : X → Y)
    (hg : ∀ y : Y, ∃ z : X, ∀ x : X, g (x+z) = g x + y) (f : Y → ℝ) :
    (𝔼 x, f (g x)) = 𝔼 y, f y := by
  have ht (y : Y) : (𝔼 x, f (g x+y)) = 𝔼 x, f (g x) := by
    obtain ⟨z,hz⟩ := hg y
    exact Fintype.expect_equiv (Equiv.addRight z) _ _ fun x => congrArg f (hz x).symm
  have hu (x : X) : (𝔼 y, f (g x+y)) = 𝔼 y, f y :=
    Fintype.expect_equiv (Equiv.addLeft (g x)) _ _ fun _ => rfl
  calc
    _ = 𝔼 y : Y, 𝔼 x, f (g x+y) := by simp_rw [ht]; rw [Fintype.expect_const]
    _ = 𝔼 x, 𝔼 y, f (g x+y) := expect_comm _ _ _
    _ = _ := by simp_rw [hu]; rw [Fintype.expect_const]

/-- At the degree of the product, injectivity and equality of cardinalities
give all residue tuples. A larger box contains this box. -/
theorem smoothCRT_surjective (S : Finset R3) [∀ P : S, Fintype (AdjoinRoot P.val)]
    {m : ℕ} (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∏ P ∈ S,P).natDegree ≤ m) (Q : R3) (hq : ∀ P ∈ S, IsCoprime P Q) :
    Function.Surjective (fun x : V3 m => fun P : S => AdjoinRoot.mk P.val (Q*x.val)) := by
  let L := ∏ P ∈ S, P
  have hl : L.Monic := monic_prod_of_monic S _ (fun P hp => (hS P hp).1)
  let _ := boxFintype L.natDegree
  let g (x : V3 L.natDegree) (P : S) := AdjoinRoot.mk P.val (Q*x.val)
  have hi : Function.Injective g := by
    intro x y he
    have hu : L ∣ x.val-y.val := by
      apply varShared_prod_dvd hS
      intro P hp
      have h : Q*x.val - Q*y.val = Q*(x.val-y.val) := (mul_sub _ _ _).symm
      apply (hq P hp).dvd_mul_right_iff.mp
      rw [mul_comm, ← h]
      exact AdjoinRoot.mk_eq_mk.mp (congrFun he ⟨P,hp⟩)
    apply Subtype.ext
    by_contra hn
    exact shortLock_diff hl le_rfl
      ((basisBox_mem _ _).mpr (mem_degreeLT.mp x.property))
      ((basisBox_mem _ _).mpr (mem_degreeLT.mp y.property)) hn hu
  have hc : Fintype.card (V3 L.natDegree) = Fintype.card ((P : S) → AdjoinRoot P.val) := by
    rw [degreeLT_card_three, Fintype.card_pi]
    exact_mod_cast (shortOne_volume S (fun P hp => (hS P hp).1)).symm
  intro y
  obtain ⟨x,hx⟩ := ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hi,hc⟩).surjective y
  have hm : x.val ∈ V3 m :=
    mem_degreeLT.mpr ((mem_degreeLT.mp x.property).trans_le (Nat.cast_le.mpr hd))
  exact ⟨⟨x.val,hm⟩,hx⟩

variable (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
  [∀ P : S, Fintype (AdjoinRoot P.val)]
  {m : ℕ} [Fintype (V3 m)]

theorem smoothCRT [∀ P : S, DecidableEq (AdjoinRoot P.val)]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∏ P ∈ S,P).natDegree ≤ m) (Q c : R3) (hq : ∀ P ∈ S, IsCoprime P Q)
    (f : ((P : S) → AdjoinRoot P.val) → ℝ) :
    (𝔼 x : V3 m, f (fun P => AdjoinRoot.mk P.val (Q*x.val+c))) = 𝔼 y, f y := by
  refine smoothCRT_average (fun x : V3 m => fun P : S => AdjoinRoot.mk P.val (Q*x.val+c)) ?_ f
  intro y
  obtain ⟨z,hz⟩ := smoothCRT_surjective S hS hd Q hq y
  refine ⟨z, fun x => ?_⟩
  funext P
  change AdjoinRoot.mk P.val (Q*(x.val+z.val)+c) = AdjoinRoot.mk P.val (Q*x.val+c) + y P
  rw [mul_add, add_right_comm, map_add, ← congrFun hz P]

theorem smoothCRTSteps [∀ P : S, DecidableEq (AdjoinRoot P.val)]
    {J : Type} [Fintype J] [DecidableEq J]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P)
    (hd : (∏ P ∈ S,P).natDegree ≤ m) (Q : J → R3)
    (hq : ∀ P ∈ S, ∀ j, IsCoprime P (Q j))
    (f : ((P : S) → J → AdjoinRoot P.val) → ℝ) :
    (𝔼 h : J → V3 m, f (fun P j => AdjoinRoot.mk P.val (Q j*(h j).val))) = 𝔼 y, f y := by
  refine smoothCRT_average
    (fun h : J → V3 m => fun (P : S) j => AdjoinRoot.mk P.val (Q j*(h j).val)) ?_ f
  intro y
  have hpre (j : J) : ∃ z : V3 m, ∀ P : S, AdjoinRoot.mk P.val (Q j*z.val) = y P j := by
    obtain ⟨z,hz⟩ := smoothCRT_surjective S hS hd (Q j) (fun P hp => hq P hp j) (fun P => y P j)
    exact ⟨z,congrFun hz⟩
  choose z hz using hpre
  refine ⟨z, fun x => ?_⟩
  funext P j
  change AdjoinRoot.mk P.val (Q j*((x j).val+(z j).val)) =
    AdjoinRoot.mk P.val (Q j*(x j).val) + y P j
  rw [mul_add, map_add, hz]

end Chowla02

/- PelletRow -/
namespace Chowla02
open Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped Classical

/-- A single choice of residue shifts and scalar works for the whole
degree-preserving monic fiber. The Wronskian is constant along it. -/
theorem pelletRow {mu : R3 → ℤ} (hmu : IsMobius3 mu) {A f : R3}
    (hm : A.Monic) (hx : IsCoprime f A) (hd : W A f ≠ 0) :
    ∃ (z : ℂ) (c : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ w : R3, (f+A*w^3).Monic →
      (f+A*w^3).natDegree = f.natDegree →
      (mu (f+A*w^3) : ℂ) = z * ∏ P ∈ FqtPellet.avoid (W A f) A,
        (FqtPellet.eta P (w+c P) : ℂ)^FqtPellet.ord P (W A f) := by
  have ho : Odd (Fintype.card (ZMod 3)) := by
    rw [ZMod.card]
    exact ⟨1, rfl⟩
  obtain ⟨c,hc⟩ := FqtPellet.good_exists hd A 0 f
  let m := f.natDegree
  let u := ((-1 : ZMod 3)^(m*(m-1)/2 + m*(W A f).natDegree) *
    (W A f).leadingCoeff^m) / f.resultant A
  let z : ℤ := (-1)^m * quadraticChar (ZMod 3) u *
    ∏ P ∈ primes (W A f), FqtPellet.eta P (FqtPellet.base A f P)^FqtPellet.ord P (W A f)
  refine ⟨(z : ℂ), c, ?_, ?_⟩
  · dsimp only [z]
    rw [Int.cast_mul, norm_mul, Int.cast_mul, norm_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, norm_pow, norm_neg, norm_one, one_pow, one_mul, Complex.norm_intCast]
    refine (mul_le_of_le_one_left (norm_nonneg _) (quad_abs_le_one u)).trans ?_
    rw [Int.cast_prod, norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun P hp => ?_
    obtain ⟨hP,hi,_⟩ := (mem_primes_iff hd).mp hp
    rw [← FqtPellet.eta_res ho hP hi, Int.cast_pow, norm_pow, Complex.norm_intCast]
    exact pow_le_one₀ (abs_nonneg _) (quad_abs_le_one _)
  · intro w hw he
    have hW : A * derivative (f+A*w^3) - derivative A * (f+A*w^3) = W A f := by
      simpa only [W, hasseDeriv_one] using W_add_cube A f w
    have ht := FqtPellet.deriv_nonzero ho (r := 0) (s := w) hm hx
    dsimp only at ht
    rw [ringChar.eq (ZMod 3) 3, zero_add, mul_zero, add_zero, hW, he] at ht
    have hz : FqtPellet.mu (f+A*w^3) = z * ∏ P ∈ FqtPellet.avoid (W A f) A,
        FqtPellet.eta P (w+c P)^FqtPellet.ord P (W A f) := ht hw rfl hd c hc
    rw [mu_eq_fqtPellet hmu _ hw, hz, Int.cast_mul, Int.cast_prod]
    simp only [Int.cast_pow]

end Chowla02

/- PelletCRT -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The quotient used for Pellet's local factor is the residue field
underlying AdjoinRoot. The choices of decision procedures agree. -/
theorem pelletEta (P : R3) [Fact (Irreducible P)] [Fintype (AdjoinRoot P)]
    [DecidableEq (AdjoinRoot P)] (x : R3) :
    FqtPellet.eta P x = quadraticChar (AdjoinRoot P) (AdjoinRoot.mk P x) := by
  rw [quadraticChar_apply]
  unfold FqtPellet.eta quadraticCharFun
  congr 2

/-- One common shift realizes all local shifts simultaneously, for every
length of the summation box. -/
theorem pelletCRT (S : Finset R3) [∀ P : S, Fact (Irreducible P.val)]
    [∀ P : S, Fintype (AdjoinRoot P.val)] [∀ P : S, DecidableEq (AdjoinRoot P.val)]
    (hS : ∀ P ∈ S, P.Monic ∧ Irreducible P) (a : R3 → R3) :
    ∃ c : R3, ∀ {m : ℕ} (w : V3 m),
      (∏ P ∈ S, (FqtPellet.eta P (w.val+a P) : ℂ)) = shortSingle S c w := by
  obtain ⟨c,hc⟩ := smoothCRT_surjective S hS le_rfl 1 (fun _ _ => ⟨0,1,by simp⟩)
    (fun P => AdjoinRoot.mk P.val (a P.val))
  have he (P : S) : AdjoinRoot.mk P.val c.val = AdjoinRoot.mk P.val (a P.val) := by
    simpa only [one_mul] using congrFun hc P
  refine ⟨c.val, ?_⟩
  intro m w
  rw [← prod_coe_sort S (fun P => (FqtPellet.eta P (w.val+a P) : ℂ)), shortSingle,
    Complex.ofReal_prod]
  refine prod_congr rfl fun P _ => ?_
  rw [pelletEta P.val, map_add (AdjoinRoot.mk P.val), map_add (AdjoinRoot.mk P.val), he]
  norm_cast

end Chowla02

/- Local source credit: Chowla02, Task02Witness.lean. The proof text is included here. -/
