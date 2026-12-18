import Mathlib
import Conjectures.TwinPrimes.F3ConicGoodFibreBombieriWeil
import Conjectures.TwinPrimes.FqChar3ConicDerivativeSurjectivityAndPellet

/- The polynomial boxes, row decomposition, packing interface and prime selector below
   adapt kamyururi, F3ConicGoodFibreBombieriWeil, 4f3ec465c, to arbitrary finite
   fields of characteristic three, scaled variables and unequal row multipliers.
   The pure character estimates in that proof use lovelytoady, TgfqtLong.Stepanov.
   Derivative coordinates: caot0115, FqChar3ConicDerivativeSurjectivityAndPellet.
   Resultants: polarisl1n, FqtPelletDerivativeFiber; valuations: susuqqim,
   FqtBezoutUnitsAndProgressionAvg. The cubic alignment and progression kernel
   follow Changlong Du, fq-char3-two-point-chowla, 8d2c9e4, paper/main.tex. -/

namespace GoodFibreFq
open ConicFiberFq FqtPellet Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
open ConicGoodFibre (qProd ByBins pack_periodic avg_box_bound by_bins_bound)

abbrev Vec (E : Type) (m : ℕ) := Fin m → E

def toPoly (m : ℕ) : Vec K m →+ (Polynomial K) where
  toFun := pol m
  map_zero' := by simp [pol]
  map_add' := by intros; simp [pol, add_mul, sum_add_distrib]

def scaleBox (B : (Polynomial K)) (k m : ℕ) : Vec K k →+ Vec K m where
  toFun u i := (B * pol k u).coeff i.val
  map_zero' := by ext; simp [pol]
  map_add' := by
    intro u v
    ext i
    have h : pol k (u + v) = pol k u + pol k v := (toPoly (K:=K) k).map_add u v
    simp only [h, mul_add, coeff_add, Pi.add_apply]

lemma scale_pol (B : (Polynomial K)) {k m : ℕ} (h : B.natDegree + k ≤ m) (u : Vec K k) :
    pol m (scaleBox B k m u) = B * pol k u := by
  ext i
  by_cases hi : i < m
  · exact coef m _ ⟨i,hi⟩
  rw [low_iff.mp (low_pol _ _) i (not_lt.mp hi)]
  rcases low_pol k u with hu|hu
  · simp [hu]
  exact (coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt natDegree_mul_le (by omega))).symm

def boxEval (p T : (Polynomial K)) (m : ℕ) : Vec K m →+ AdjoinRoot p :=
  ((AdjoinRoot.mk p).toAddMonoidHom.comp (AddMonoidHom.mulLeft T)).comp (toPoly m)

lemma scale_injective {p B T : (Polynomial K)} {k m : ℕ} (hp : Irreducible p) (hT : ¬p ∣ T) (hB : ¬p ∣ B)
    (hk : k ≤ p.natDegree) (hm : B.natDegree + k ≤ m) :
    Function.Injective ((boxEval p T m).comp (scaleBox B k m)) := by
  intro u v huv
  change AdjoinRoot.mk p (T * pol m (scaleBox B k m u)) =
    AdjoinRoot.mk p (T * pol m (scaleBox B k m v)) at huv
  rw [scale_pol B hm, scale_pol B hm, AdjoinRoot.mk_eq_mk, ← mul_sub, ← mul_sub] at huv
  have hdiv := (hp.coprime_iff_not_dvd.mpr hB).dvd_of_dvd_mul_left
    ((hp.coprime_iff_not_dvd.mpr hT).dvd_of_dvd_mul_left huv)
  apply inj_pol k
  apply sub_eq_zero.mp
  by_contra hn
  exact (not_le_of_gt ((low_sub (low_pol k u) (low_pol k v)).resolve_left hn))
    (hk.trans (natDegree_le_of_dvd hdiv hn))

lemma char_box {p T : (Polynomial K)} [Fact (Irreducible p)] [Fintype (AdjoinRoot p)]
    [DecidableEq (AdjoinRoot p)] (m : ℕ) (x : Vec K m) (c : (Polynomial K)) :
    qProd {-AdjoinRoot.mk p c} (boxEval p T m x) = (FqtPellet.eta p (T * pol m x + c) : ℝ) := by
  rw [qProd, prod_singleton, sub_neg_eq_add, quadraticChar_apply]
  apply congrArg (fun z : ℤ => (z : ℝ))
  change ((quadraticCharFun (AdjoinRoot p)
    (AdjoinRoot.mk p (T * pol m x) + AdjoinRoot.mk p c)) : ℤ) = _
  rw [← map_add]
  unfold FqtPellet.eta quadraticCharFun
  congr 2

lemma vec_card (k : ℕ) : Fintype.card (Vec K k) = (Fintype.card K)^k := by
  simp [Vec]

lemma size_room {d H m : ℕ} (q : ℝ) (hq : 1 ≤ q) (hl : 2*H ≤ d) (hu : d+2*H ≤ 2*m) :
    Real.sqrt (q^d) * q^H ≤ q^(min m d) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, ← pow_add, ← pow_mul]
  apply pow_le_pow_right₀ hq
  omega

theorem polynomial_bins {I : Type*} (s : Finset I) (Q : I → (Polynomial K)) (g : I → (Polynomial K) → ℝ)
    {p : (Polynomial K)} (hp : p.Monic) (hir : Irreducible p) (c T : (Polynomial K)) (hT : ¬p ∣ T) (H m a : ℕ)
    (hl : 2*H ≤ p.natDegree) (hu : p.natDegree+2*H ≤ 2*m) (ha : a+H ≤ m)
    (hsmall : ∀ i ∈ s, 0 < (Q i).natDegree ∧ (Q i).natDegree ≤ a)
    (hmass : 2 * ∑ i ∈ s, (Q i).natDegree ≤ 14*a)
    (hnd : ∀ i ∈ s, ¬p ∣ Q i)
    (habs : ∀ i ∈ s, ∀ x : (Polynomial K), |g i x| ≤ 1)
    (hper : ∀ i ∈ s, ∀ x y : (Polynomial K), Q i ∣ y → g i (x + y) = g i x)
    (w : ℝ) (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (Fintype.card K : ℝ)^H) :
    |𝔼 x : Vec K m, (∏ i ∈ s, g i (pol m x)) * (FqtPellet.eta p (T * pol m x + c) : ℝ)| ≤
      ((2:ℝ)^14 + 32) / w := by
  classical
  let : Fact (Irreducible p) := ⟨hir⟩
  have : Module.Finite K (AdjoinRoot p) := hp.finite_adjoinRoot
  have : Finite (AdjoinRoot p) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot p) := Fintype.ofFinite _
  let : DecidableEq (AdjoinRoot p) := Classical.decEq _
  let : CharP (AdjoinRoot p) 3 :=
    charP_of_injective_algebraMap (algebraMap K (AdjoinRoot p)).injective _
  have hfield : ringChar (AdjoinRoot p) ≠ 2 := by
    rw [ringChar.eq _ 3]
    decide
  have hcard : Fintype.card (AdjoinRoot p) = (Fintype.card K)^p.natDegree := by
    rw [Module.card_eq_pow_finrank (K:=K), PowerBasis.finrank (AdjoinRoot.powerBasis' hp),
      AdjoinRoot.powerBasis'_dim]
  have hbins : ByBins (Vec K H) (boxEval p T m) 14 (fun x => ∏ i ∈ s, g i (pol m x)) := by
    apply pack_periodic (boxEval p T m) s (fun i => (Q i).natDegree) a 14
      (fun i x => g i (pol m x)) hsmall hmass (fun i hi x => habs i hi _)
    intro b hb hba
    let B := ∏ i ∈ b, Q i
    have hn : ¬ p ∣ B := (UniqueFactorizationMonoid.irreducible_iff_prime.mp hir).not_dvd_finsetProd
      (fun i hi => hnd i (hb hi))
    have hm : B.natDegree + H ≤ m :=
      (Nat.add_le_add_right ((natDegree_prod_le _ _).trans hba) _).trans ha
    refine ⟨scaleBox B H m, scale_injective hir hT hn (by omega) hm, ?_⟩
    intro i hi x u
    have he : pol m (x + scaleBox B H m u) = pol m x + pol m (scaleBox B H m u) :=
      (toPoly m).map_add _ _
    rw [he, scale_pol B hm]
    exact hper i (hb hi) _ _ (dvd_mul_of_dvd_left (dvd_prod_of_mem Q hi) _)
  let L := min m p.natDegree
  let e := scaleBox (K:=K) 1 L m
  have hi : Function.Injective ((boxEval p T m).comp e) :=
    scale_injective hir hT (fun h => hir.not_isUnit (isUnit_of_dvd_one h)) (min_le_right _ _)
      (by simp [L])
  have hroom : Real.sqrt (Fintype.card (AdjoinRoot p)) * Fintype.card (Vec K H) ≤
      (Fintype.card (Vec K L) : ℝ) := by
    rw [hcard, vec_card, vec_card, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow]
    exact size_room _ (by exact_mod_cast (Fintype.card_pos (α:=K))) hl hu
  have hone : (1 : ℝ) ≤ Fintype.card (Vec K H) := by exact_mod_cast Fintype.card_pos
  have hf := avg_box_bound hfield (boxEval p T m) e hi (2^14) _ hone hroom
  have hw' : w^(2^(14+1) : ℕ) ≤ (Fintype.card (Vec K H) : ℝ) := by
    rw [vec_card, Nat.cast_pow]
    exact hW
  have h := by_bins_bound _ (2^14) hf _ _ hbins {-AdjoinRoot.mk p c}
    (singleton_nonempty _) (by simp) w hw hw'
  simp only [char_box, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h
def IsMu (μ : (Polynomial K) → ℤ) : Prop :=
  ∀ f : (Polynomial K), (f = 0 → μ f = 0) ∧ (f ≠ 0 →
    (Squarefree f → μ f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
    (¬ Squarefree f → μ f = 0))

lemma mu_eq (μ : (Polynomial K) → ℤ) (hm : IsMu μ) (f : (Polynomial K)) : μ f = FqtPellet.mu f := by
  by_cases hf : f = 0
  · rw [(hm f).1 hf, hf]
    simp [FqtPellet.mu]
  by_cases hs : Squarefree f
  · have hpf : primes f = (UniqueFactorizationMonoid.normalizedFactors f).toFinset := by
      ext p
      rw [mem_primes_iff hf, Multiset.mem_toFinset, Polynomial.mem_normalizedFactors_iff hf]
      tauto
    have hnd := (UniqueFactorizationMonoid.squarefree_iff_nodup_normalizedFactors hf).mp hs
    rw [((hm f).2 hf).1 hs, FqtPellet.mu, ite_eq_left hs, hpf, Multiset.toFinset_card_of_nodup hnd]
  rw [((hm f).2 hf).2 hs, FqtPellet.mu, ite_eq_right hs]

lemma odd_three : Odd (Fintype.card K) := by
  apply Nat.odd_iff.mpr
  apply FiniteField.odd_card_of_char_ne_two
  rw [ringChar.eq K 3]
  decide

lemma mu_abs (f : (Polynomial K)) : |(FqtPellet.mu f : ℝ)| ≤ 1 := by
  unfold FqtPellet.mu
  split_ifs <;> simp [abs_pow]

lemma eta_abs (q f : (Polynomial K)) : |(FqtPellet.eta q f : ℝ)| ≤ 1 := by
  unfold FqtPellet.eta quadraticCharFun
  split_ifs <;> norm_num

lemma eta_per (q c x y : (Polynomial K)) (h : q ∣ y) :
    FqtPellet.eta q (x + y + c) = FqtPellet.eta q (x + c) := by
  have he : Ideal.Quotient.mk (Ideal.span {q}) y = 0 := AdjoinRoot.mk_eq_zero.mpr h
  unfold FqtPellet.eta
  rw [map_add, map_add, he, add_zero, ← map_add]

lemma mu_coprime {g f : (Polynomial K)} (hg : g.Monic) (hf : f.Monic) (hc : IsCoprime g f) :
    FqtPellet.mu (g*f) = FqtPellet.mu g * FqtPellet.mu f := by
  rw [pellet odd_three _ (hg.mul hf), pellet odd_three _ hg, pellet odd_three _ hf,
    discr_mul hg hf, natDegree_mul hg.ne_zero hf.ne_zero, map_mul, map_mul,
    quadraticChar_sq_one' (resultant_ne_zero g f hc), mul_one, pow_add]
  ring

lemma wronskian {g a π A : (Polynomial K)} (hA : g*A = π^2) :
    g^2 * (A * derivative a - derivative A * a) = π * derivative (π * (g*a)) := by
  calc
    _ = (g*A) * derivative (g*a) - derivative (g*A) * (g*a) := by
      rw [derivative_mul, derivative_mul]
      ring
    _ = _ := by
      have h3 : (3:(Polynomial K)) = 0 := by exact_mod_cast CharP.cast_eq_zero (Polynomial K) 3
      simp only [hA, sq, derivative_mul]
      linear_combination -π * derivative π * (g*a) * h3

lemma weight_preserve {g π D C q : (Polynomial K)} (hdiv : g ∣ π) (he : g^2 * D = π * C)
    (hq : Irreducible q) (hn : ¬q ∣ π) (k : ℕ) : q^k ∣ D ↔ q^k ∣ C := by
  have hπ := hq.coprime_iff_not_dvd.mpr hn
  have hg : IsCoprime (q^k) (g^2) := (hπ.of_isCoprime_of_dvd_right hdiv).pow
  have hp : IsCoprime (q^k) π := hπ.pow_left
  rw [← hg.dvd_mul_left_iff, he, hp.dvd_mul_left_iff]

lemma avoid_preserve {g π A D C : (Polynomial K)} (hg : g ≠ 0) (hdiv : g ∣ π) (hA : g*A = π^2)
    (he : g^2 * D = π * C) (hD : D ≠ 0) (hC : C ≠ 0) :
    avoid D A = avoid C π := by
  have hπA : π ∣ A := by
    obtain ⟨b,hb⟩ := hdiv
    refine ⟨b, ?_⟩
    apply mul_left_cancel₀ hg
    rw [hA, hb]
    ring
  ext q
  simp only [avoid, mem_sel, mem_primes_iff hD, mem_primes_iff hC]
  constructor
  · rintro ⟨⟨hm,hi,hd⟩,hn⟩
    have hq : ¬q ∣ π := fun h => hn (h.trans hπA)
    have hw : q ∣ D ↔ q ∣ C := by simpa using weight_preserve hdiv he hi hq 1
    exact ⟨⟨hm,hi,hw.mp hd⟩,hq⟩
  · rintro ⟨⟨hm,hi,hd⟩,hn⟩
    have hq : ¬q ∣ A := fun h => hn ((hi.squarefree.dvd_pow_iff_dvd
      (by decide : 2 ≠ 0)).mp (h.trans ⟨g, by rw [← hA, mul_comm]⟩))
    have hw : q ∣ D ↔ q ∣ C := by simpa using weight_preserve hdiv he hi hn 1
    exact ⟨⟨hm,hi,hw.mpr hd⟩,hq⟩

lemma ord_preserve {g π A D C q : (Polynomial K)} (hdiv : g ∣ π) (he : g^2 * D = π * C)
    (hD : D ≠ 0) (hC : C ≠ 0) (ha : avoid D A = avoid C π)
    (hq : q ∈ avoid C π) : ord q D = ord q C := by
  obtain ⟨hqc,hn⟩ := mem_sel.mp hq
  obtain ⟨hm,hi,_⟩ := (mem_primes_iff hC).mp hqc
  have hqd : q ∈ primes D := (mem_sel.mp (show q ∈ avoid D A by rwa [ha])).1
  rw [ord_vp hD hqd, ord_vp hC hqc]
  have hw (k : ℕ) : k ≤ vp q D ↔ k ≤ vp q C := by
    rw [← pow_dvd_iff_le_vp hm hi hD, ← pow_dvd_iff_le_vp hm hi hC]
    exact weight_preserve hdiv he hi hn k
  exact le_antisymm ((hw _).mp le_rfl) ((hw _).mpr le_rfl)

def localConstant (a A D : (Polynomial K)) : ℤ :=
  (-1)^a.natDegree * quadraticChar K
    (((-1:K)^(a.natDegree*(a.natDegree-1)/2 + a.natDegree*D.natDegree) *
      D.leadingCoeff^a.natDegree) / a.resultant A) *
  (∏ q ∈ primes D, FqtPellet.eta q (base A a q) ^ ord q D)

lemma localConstant_abs (a A D : (Polynomial K)) : |(localConstant a A D : ℝ)| ≤ 1 := by
  have hchi (x : K) : |(quadraticChar K x : ℝ)| ≤ 1 := by
    rw [quadraticChar_apply]
    unfold quadraticCharFun
    split_ifs <;> norm_num
  simp only [localConstant, Int.cast_mul, Int.cast_prod, Int.cast_pow, Int.cast_neg, Int.cast_one,
    abs_mul, abs_prod, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  apply le_trans _ (show (1:ℝ)*1 ≤ 1 by norm_num)
  apply mul_le_mul (hchi _) _ (prod_nonneg (fun _ _ => by positivity)) zero_le_one
  refine le_trans ?_ (prod_const_one (s := primes D)).le
  refine prod_le_prod₀ (fun _ _ => by positivity) fun q _ => ?_
  simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _)
    (eta_abs q (base A a q)) (ord q D)

lemma low_cube {π x : (Polynomial K)} {m n : ℕ} (hx : Low m x)
    (hm : m = (n - 2*π.natDegree + 2)/3) :
    Low n (π^2 * x^3) := by
  rcases hx with rfl|hx
  · exact .inl (by simp)
  right
  refine lt_of_le_of_lt natDegree_mul_le ?_
  rw [natDegree_pow, natDegree_pow]
  omega

lemma wronskian_shift (a A x : (Polynomial K)) :
    A * derivative (a + A*x^3) - derivative A * (a + A*x^3) =
      A * derivative a - derivative A * a := by
  rw [derivative_add, derivative_mul, derivative_pow,
    (CharP.cast_eq_zero_iff K 3 3).mpr (dvd_refl _), map_zero]
  ring

lemma row_local {a A D : (Polynomial K)} (hA : A.Monic) (ha : IsCoprime a A)
    (hd : D = A * derivative a - derivative A * a) (hD : D ≠ 0) (c : (Polynomial K) → (Polynomial K))
    (hc : good D A 0 a c) (x : (Polynomial K)) (hf : (a + A*x^3).Monic)
    (hn : (a + A*x^3).natDegree = a.natDegree) :
    FqtPellet.mu (a + A*x^3) = localConstant a A D *
      ∏ q ∈ avoid D A, FqtPellet.eta q (x + c q) ^ ord q D := by
  have hr := deriv_nonzero (r:=0) (s:=x) odd_three hA ha
  dsimp only at hr
  rw [zero_add, ringChar.eq K 3, wronskian_shift, ← hd, mul_zero, add_zero, hn] at hr
  exact hr hf rfl hD c hc

lemma gcd_quotient_coprime {π f g a A : (Polynomial K)}
    (hg : g = GCDMonoid.gcd f (π^2)) (hg0 : g ≠ 0) (ha : g*a = f) (hA : g*A = π^2) :
    IsCoprime a A := by
  apply IsRelPrime.isCoprime
  intro d hda hdA
  have h : g*d ∣ g := by
    conv_rhs => rw [hg]
    apply GCDMonoid.dvd_gcd
    · rw [← ha]
      exact mul_dvd_mul_left g hda
    · rw [← hA]
      exact mul_dvd_mul_left g hdA
  apply isUnit_of_dvd_one
  exact (mul_dvd_mul_iff_left hg0).mp (by rwa [mul_one])

theorem row_decomp {π f C : (Polynomial K)} (hπ : π.Monic) (hf : f.Monic)
    (hC : C ≠ 0) (he : C = derivative (π*f))
    (m : ℕ) (hm : m = (f.natDegree - 2*π.natDegree + 2)/3) :
    ∃ (a₀ : ℝ) (c : (Polynomial K) → (Polynomial K)), |a₀| ≤ 1 ∧ ∀ x : (Polynomial K), Low m x →
      (FqtPellet.mu (f + π^2*x^3) : ℝ) =
        a₀ * ∏ q ∈ avoid C π, (FqtPellet.eta q (x + c q) : ℝ)^ord q C := by
  let g := GCDMonoid.gcd f (π^2)
  have hg0 : g ≠ 0 := gcd_ne_zero_of_left hf.ne_zero
  have hg : g.Monic := (normalize_eq_self_iff_monic hg0).mp (NormalizedGCDMonoid.normalize_gcd _ _)
  obtain ⟨a,haf⟩ := (show g ∣ f from gcd_dvd_left _ _)
  obtain ⟨A,hAπ⟩ := (show g ∣ π^2 from gcd_dvd_right _ _)
  have hmul (x : (Polynomial K)) : f + π^2*x^3 = g*(a+A*x^3) := by
    rw [haf, hAπ, mul_add, mul_assoc]
  by_cases hsq : Squarefree g
  · have hdiv : g ∣ π := (hsq.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp ⟨A,hAπ⟩
    have hgA : g ∣ A := by
      apply (mul_dvd_mul_iff_left hg0).mp
      rw [← sq, ← hAπ]
      exact pow_dvd_pow_of_dvd hdiv _
    have hma : a.Monic := hg.of_mul_monic_left (by rwa [← haf])
    have hmA : A.Monic := hg.of_mul_monic_left (by rw [← hAπ]; exact hπ.pow _)
    have hcop : IsCoprime a A := gcd_quotient_coprime rfl hg0 haf.symm hAπ.symm
    let D := A * derivative a - derivative A * a
    have hrel : g^2 * D = π * C := by
      rw [he, haf]
      exact wronskian hAπ.symm
    have hD : D ≠ 0 := fun hz => (mul_ne_zero hπ.ne_zero hC) (by rw [← hrel, hz, mul_zero])
    have hav := avoid_preserve hg0 hdiv hAπ.symm hrel hD hC
    obtain ⟨c,hc⟩ := good_exists hD A 0 a
    refine ⟨(FqtPellet.mu g : ℝ) * (localConstant a A D : ℝ),c,?_,?_⟩
    · rw [abs_mul]
      simpa using mul_le_mul (mu_abs g) (localConstant_abs a A D) (abs_nonneg _) zero_le_one
    intro x hx
    have hfx : (f + π^2*x^3).Monic ∧ (f + π^2*x^3).natDegree = f.natDegree := by
      rw [add_comm]
      exact mem_mon_iff.mp (shift_mon (mem_mon_iff.mpr ⟨hf,rfl⟩) (low_cube hx hm))
    rw [hmul] at hfx ⊢
    have hax : (a + A*x^3).Monic := hg.of_mul_monic_left hfx.1
    have hdeg : (a + A*x^3).natDegree = a.natDegree := by
      have ht := hfx.2
      rw [haf, natDegree_mul hg0 hax.ne_zero, natDegree_mul hg0 hma.ne_zero] at ht
      exact Nat.add_left_cancel ht
    have hcp : IsCoprime g (a + A*x^3) :=
      ((hcop.add_mul_left_left _).of_isCoprime_of_dvd_right hgA).symm
    rw [mu_coprime hg hax hcp, row_local hmA hcop rfl hD c hc x hax hdeg, hav,
      Int.cast_mul, Int.cast_mul, Int.cast_prod, ← mul_assoc]
    congr 1
    refine prod_congr rfl fun q hq => ?_
    rw [Int.cast_pow, ord_preserve hdiv hrel hD hC hav hq]
  · refine ⟨0, fun _ => 0, by simp, ?_⟩
    intro x _
    have hns : ¬ Squarefree (f + π^2*x^3) := fun h =>
      hsq (Squarefree.squarefree_of_dvd ⟨a+A*x^3,hmul x⟩ h)
    simp [FqtPellet.mu, hns]

open UniqueFactorizationMonoid
def monicPoly (n : ℕ) (x : Fin n → K) : (Polynomial K) := X ^ n + pol n x

def repDeg (N : ℕ) (U : (Polynomial K)) : ℕ :=
  ∑ d ∈ Finset.range (N + 1),
    d * (@Finset.filter (Fin d → K)
      (fun c => Irreducible (monicPoly d c) ∧ (monicPoly d c) ^ 2 ∣ U)
      (Classical.decPred _) Finset.univ).card

def bigSimpleDeg (N a : ℕ) (U : (Polynomial K)) : ℕ :=
  ∑ d ∈ Finset.range (N + 1),
    if a < d then
      d * (@Finset.filter (Fin d → K)
        (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ U ∧ ¬((monicPoly d c) ^ 2 ∣ U))
        (Classical.decPred _) Finset.univ).card
    else 0

lemma monicPoly_monic_degree (d : ℕ) (c : Fin d → K) :
    (monicPoly d c).Monic ∧ (monicPoly d c).natDegree = d := by
  have hdeg : (pol d c).degree < (X ^ d : (Polynomial K)).degree := by
    rw [degree_X_pow, degree_lt_iff_coeff_zero]
    exact low_iff.mp (low_pol d c)
  exact ⟨(monic_X_pow d).add_of_left hdeg,
    (natDegree_add_eq_left_of_degree_lt hdeg).trans (natDegree_X_pow d)⟩

lemma monicPoly_inj (d : ℕ) : Function.Injective (monicPoly (K:=K) d) := by
  intro c e h
  exact inj_pol d (add_left_cancel h)

lemma monicPoly_repr {d : ℕ} {q : (Polynomial K)} (hm : q.Monic) (hd : q.natDegree = d) :
    ∃ c : Fin d → K, monicPoly d c = q := by
  have hh : Low d (q - X ^ d) := by
    apply low_iff.mpr
    intro i hi
    rw [coeff_sub, coeff_X_pow]
    rcases hi.eq_or_lt with h | h
    · rw [ite_eq_left h.symm, ← h, ← hd, hm.coeff_natDegree, sub_self]
    · rw [ite_eq_right (ne_of_gt h), coeff_eq_zero_of_natDegree_lt (hd ▸ h), sub_zero]
  obtain ⟨c,hc⟩ := repr_low hh
  refine ⟨c, ?_⟩
  rw [monicPoly, ← hc, add_sub_cancel]

def ps (U : (Polynomial K)) : Finset (Polynomial K) := (normalizedFactors U).toFinset

lemma mem_ps {U q : (Polynomial K)} (hU : U ≠ 0) :
    q ∈ ps U ↔ Irreducible q ∧ q.Monic ∧ q ∣ U :=
  Multiset.mem_toFinset.trans (Polynomial.mem_normalizedFactors_iff hU)

lemma mem_cf {α : Type} {p : α → Prop} {s : Finset α} {x : α} :
    x ∈ @Finset.filter α p (Classical.decPred _) s ↔ x ∈ s ∧ p x :=
  @mem_filter _ _ (Classical.decPred _) _ _

def primeDeg (U : (Polynomial K)) (f : (Polynomial K) → Prop) : ℕ :=
  ∑ q ∈ @Finset.filter (Polynomial K) f (Classical.decPred _) (ps U), q.natDegree

lemma deg_by_card (N : ℕ) (U : (Polynomial K)) (f : (Polynomial K) → Prop) (hU : U ≠ 0) (hN : U.natDegree ≤ N) :
    primeDeg U f = ∑ d ∈ range (N+1),
      d * (@Finset.filter _ (fun c : Fin d → K => Irreducible (monicPoly d c) ∧
        monicPoly d c ∣ U ∧ f (monicPoly d c)) (Classical.decPred _) univ).card := by
  classical
  unfold primeDeg
  let T := @Finset.filter (Polynomial K) f (Classical.decPred _) (ps U)
  change ∑ q ∈ T, q.natDegree = _
  have ht : ∀ q ∈ T, q.natDegree ∈ range (N+1) := by
    intro q hq
    have hd := (mem_ps hU).mp (mem_filter.mp hq).1
    exact mem_range.mpr ((Polynomial.natDegree_le_of_dvd hd.2.2 hU).trans hN |>.trans_lt (by omega))
  rw [← sum_fiberwise_of_maps_to' ht (fun d => d)]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  symm
  apply card_bij (fun c _ => monicPoly d c)
  · intro c hc
    obtain ⟨_, hi, hdiv, hf⟩ := mem_cf.mp hc
    have hmd := monicPoly_monic_degree d c
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_ps hU).mpr ⟨hi,hmd.1,hdiv⟩,hf⟩,hmd.2⟩
  · intro c _ e _
    exact monicPoly_inj d (a₁ := c) (a₂ := e)
  · intro q hq
    obtain ⟨ht', hd⟩ := mem_filter.mp hq
    obtain ⟨hp, hf⟩ := mem_filter.mp ht'
    obtain ⟨hi,hm,hdv⟩ := (mem_ps hU).mp hp
    obtain ⟨c,rfl⟩ := monicPoly_repr hm hd
    exact ⟨c, mem_cf.mpr ⟨mem_univ _,hi,hdv,hf⟩, rfl⟩

lemma repDeg_eq (N : ℕ) (U : (Polynomial K)) (hU : U ≠ 0) (hN : U.natDegree ≤ N) :
    repDeg N U = primeDeg U (fun q => q^2 ∣ U) := by
  rw [deg_by_card N U _ hU hN, repDeg]
  refine sum_congr rfl fun d _ => congrArg (fun c : ℕ => d*c) ?_
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h, h2⟩
    exact ⟨h, (dvd_pow_self _ (by decide : 2 ≠ 0)).trans h2, h2⟩
  · rintro ⟨h, _, h2⟩
    exact ⟨h, h2⟩

lemma bigSimpleDeg_eq (N a : ℕ) (U : (Polynomial K)) (hU : U ≠ 0) (hN : U.natDegree ≤ N) :
    bigSimpleDeg N a U = primeDeg U (fun q => a < q.natDegree ∧ ¬ q^2 ∣ U) := by
  rw [deg_by_card N U _ hU hN, bigSimpleDeg]
  refine sum_congr rfl fun d _ => ?_
  by_cases hd : a < d
  · rw [ite_eq_left hd]
    congr 2
    ext c
    simp [mem_filter, (monicPoly_monic_degree d c).2, hd]
  · rw [ite_eq_right hd]
    have he : (@Finset.filter _ (fun c : Fin d → K => Irreducible (monicPoly d c) ∧
          monicPoly d c ∣ U ∧ (a < (monicPoly d c).natDegree ∧ ¬ (monicPoly d c)^2 ∣ U))
          (Classical.decPred _) univ) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro c hc
      exact hd ((monicPoly_monic_degree d c).2 ▸ (mem_cf.mp hc).2.2.2.1)
    rw [he, card_empty, mul_zero]

lemma one_le_primeDeg {U q : (Polynomial K)} (f : (Polynomial K) → Prop) (hq : q ∈ ps U) (hf : f q) :
    q.natDegree ≤ primeDeg U f := by
  classical
  exact single_le_sum (f := Polynomial.natDegree) (fun _ _ => by omega) (mem_filter.mpr ⟨hq,hf⟩)

lemma two_le_primeDeg {U p q : (Polynomial K)} (f : (Polynomial K) → Prop) (hp : p ∈ ps U) (hq : q ∈ ps U)
    (hfp : f p) (hfq : f q) (hne : p ≠ q) :
    p.natDegree + q.natDegree ≤ primeDeg U f := by
  classical
  let T := @Finset.filter (Polynomial K) f (Classical.decPred _) (ps U)
  have hS : {p,q} ⊆ T := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_filter.mpr ⟨hp,hfp⟩
    · rw [mem_singleton] at hx
      exact mem_filter.mpr ⟨hx ▸ hq,hx ▸ hfq⟩
  have he := sum_le_sum_of_subset_of_nonneg (f := Polynomial.natDegree) hS (fun _ _ _ => Nat.zero_le _)
  simpa [sum_insert, hne, primeDeg, T] using he

lemma rep_one {N : ℕ} {U q : (Polynomial K)} (hU : U ≠ 0) (hN : U.natDegree ≤ N)
    (hm : q.Monic) (hi : Irreducible q) (hd : q^2 ∣ U) :
    q.natDegree ≤ repDeg N U := by
  rw [repDeg_eq N U hU hN]
  exact one_le_primeDeg _ ((mem_ps hU).mpr ⟨hi,hm,(dvd_pow_self _ (by decide : 2 ≠ 0)).trans hd⟩) hd

lemma simple_one {N a : ℕ} {U q : (Polynomial K)} (hU : U ≠ 0) (hN : U.natDegree ≤ N)
    (hm : q.Monic) (hi : Irreducible q) (hd : q ∣ U) (hs : ¬q^2 ∣ U) (hb : a < q.natDegree) :
    q.natDegree ≤ bigSimpleDeg N a U := by
  rw [bigSimpleDeg_eq N a U hU hN]
  exact one_le_primeDeg _ ((mem_ps hU).mpr ⟨hi,hm,hd⟩) ⟨hb,hs⟩

lemma simple_two {N a : ℕ} {U p q : (Polynomial K)} (hU : U ≠ 0) (hN : U.natDegree ≤ N)
    (hp : p.Monic ∧ Irreducible p ∧ p ∣ U ∧ ¬p^2 ∣ U ∧ a < p.natDegree)
    (hq : q.Monic ∧ Irreducible q ∧ q ∣ U ∧ ¬q^2 ∣ U ∧ a < q.natDegree)
    (hne : p ≠ q) :
    p.natDegree + q.natDegree ≤ bigSimpleDeg N a U := by
  rw [bigSimpleDeg_eq N a U hU hN]
  exact two_le_primeDeg _ ((mem_ps hU).mpr ⟨hp.2.1,hp.1,hp.2.2.1⟩)
    ((mem_ps hU).mpr ⟨hq.2.1,hq.1,hq.2.2.1⟩) ⟨hp.2.2.2.2,hp.2.2.2.1⟩
    ⟨hq.2.2.2.2,hq.2.2.2.1⟩ hne

lemma not_repeat_of_large {N a H : ℕ} {U q : (Polynomial K)} (hU : U ≠ 0) (hN : U.natDegree ≤ N)
    (ha : H ≤ a) (hr : repDeg N U ≤ H) (hm : q.Monic) (hi : Irreducible q)
    (hq : a < q.natDegree) : ¬q^2 ∣ U := by
  intro hd
  have he := rep_one hU hN hm hi hd
  omega

lemma giant_controls (N a H : ℕ) (U V p : (Polynomial K)) (hU : U ≠ 0) (hV : V ≠ 0)
    (hNu : U.natDegree ≤ N) (hNv : V.natDegree ≤ N) (hha : H ≤ a)
    (hu : repDeg N U ≤ H) (hv : repDeg N V ≤ H)
    (hbudget : bigSimpleDeg N a U + bigSimpleDeg N a V < 2*a)
    (hm : p.Monic) (hi : Irreducible p) (hd : p ∣ U) (ha : a < p.natDegree) :
    p.natDegree ≤ 2*a ∧ ¬p^2 ∣ U ∧ ¬p ∣ V ∧
      ∀ q : (Polynomial K), q.Monic → Irreducible q → (q ∣ U ∨ q ∣ V) → q ≠ p → q.natDegree ≤ a := by
  have hs := not_repeat_of_large hU hNu hha hu hm hi ha
  have hp := simple_one hU hNu hm hi hd hs ha
  refine ⟨by omega, hs, ?_, ?_⟩
  · intro h
    have he := simple_one hV hNv hm hi h (not_repeat_of_large hV hNv hha hv hm hi ha) ha
    omega
  · intro q hqm hqi hqd hne
    by_contra! hq
    rcases hqd with h | h
    · have he := simple_two hU hNu (p := p) (q := q) ⟨hm,hi,hd,hs,ha⟩
        ⟨hqm,hqi,h,not_repeat_of_large hU hNu hha hu hqm hqi hq,hq⟩ hne.symm
      omega
    · have he := simple_one hV hNv hqm hqi h
        (not_repeat_of_large hV hNv hha hv hqm hqi hq) hq
      omega

theorem select_prime (N a H : ℕ) (b : ℝ) (C₀ C₁ : (Polynomial K))
    (h0 : C₀ ≠ 0) (h1 : C₁ ≠ 0) (hd0 : C₀.natDegree = N) (hd1 : C₁.natDegree = N)
    (hsmall : 2*H ≤ a) (_hpos : 0 < H)
    (hdiff : C₀ ≠ C₁) (hdifdeg : (C₁ - C₀).natDegree < 2*H)
    (hb : b < 2*(a:ℝ)) (hrep0 : repDeg N C₀ ≤ H) (hrep1 : repDeg N C₁ ≤ H)
    (hbig : (bigSimpleDeg N a C₀:ℝ) + (bigSimpleDeg N a C₁:ℝ) ≤ b)
    (hanchor : ∃ p : (Polynomial K), p.Monic ∧ Irreducible p ∧ p ∣ C₀ ∧ ¬p^2 ∣ C₀ ∧ 2*H ≤ p.natDegree) :
    ∃ p : (Polynomial K), p.Monic ∧ Irreducible p ∧ 2*H ≤ p.natDegree ∧ p.natDegree ≤ 2*a ∧
      ((p ∣ C₀ ∧ ¬p^2 ∣ C₀ ∧ ¬p ∣ C₁) ∨ (p ∣ C₁ ∧ ¬p^2 ∣ C₁ ∧ ¬p ∣ C₀)) ∧
      ∀ q : (Polynomial K), q.Monic → Irreducible q → (q ∣ C₀ ∨ q ∣ C₁) → q ≠ p → q.natDegree ≤ a := by
  have hbudget : bigSimpleDeg N a C₀ + bigSimpleDeg N a C₁ < 2*a := by
    exact_mod_cast hbig.trans_lt hb
  by_cases he : ∃ p : (Polynomial K), p.Monic ∧ Irreducible p ∧ (p ∣ C₀ ∨ p ∣ C₁) ∧ a < p.natDegree
  · obtain ⟨p,hm,hi,hd,ha⟩ := he
    rcases hd with h | h
    · obtain ⟨hs,h2,hn,ho⟩ := giant_controls N a H C₀ C₁ p h0 h1 hd0.le hd1.le
        (by omega) hrep0 hrep1 hbudget hm hi h ha
      exact ⟨p,hm,hi,by omega, hs, Or.inl ⟨h,h2,hn⟩, ho⟩
    · have hbudget' : bigSimpleDeg N a C₁ + bigSimpleDeg N a C₀ < 2*a := by omega
      obtain ⟨hs,h2,hn,ho⟩ := giant_controls N a H C₁ C₀ p h1 h0 hd1.le hd0.le
        (by omega) hrep1 hrep0 hbudget' hm hi h ha
      exact ⟨p,hm,hi,by omega, hs, Or.inr ⟨h,h2,hn⟩, fun q hqm hqi hqd hqn => ho q hqm hqi hqd.symm hqn⟩
  · have hall (p : (Polynomial K)) (hm : p.Monic) (hi : Irreducible p) (hd : p ∣ C₀ ∨ p ∣ C₁) :
        p.natDegree ≤ a := by
      by_contra! h
      exact he ⟨p,hm,hi,hd,h⟩
    obtain ⟨p,hm,hi,hd,h2,hp⟩ := hanchor
    have hh := hall p hm hi (Or.inl hd)
    have hn : ¬p ∣ C₁ := by
      intro h
      have hdeg := Polynomial.natDegree_le_of_dvd (dvd_sub h hd) (sub_ne_zero.mpr hdiff.symm)
      omega
    exact ⟨p,hm,hi,hp,by omega,Or.inl ⟨hd,h2,hn⟩, fun q hqm hqi hqd _ => hall q hqm hqi hqd⟩
private lemma fibre_coordinates {n r : ℕ} {π : (Polynomial K)}
    (hr : π.natDegree = r) (c : Fin n → K)
    (x : Fin ((n - 2*r + 2)/3) → K) :
    ∃ d : Fin n → K, pol n d = pol n c + π^2 * pol _ x ^ 3 := by
  have hlow : Low n (π^2 * pol _ x ^ 3) := by
    rcases low_pol _ x with hx | hx
    · simp [hx, Low]
    right
    apply lt_of_le_of_lt natDegree_mul_le
    rw [natDegree_pow, natDegree_pow, hr]
    omega
  have hadd : Low n (pol n c + π^2 * pol _ x ^ 3) := by
    apply low_iff.mpr
    intro i hi
    rw [coeff_add, low_iff.mp (low_pol n c) i hi, low_iff.mp hlow i hi, add_zero]
  obtain ⟨d,hd⟩ := repr_low hadd
  exact ⟨d,hd.symm⟩

private lemma fibre_sum {n r : ℕ} {π C₀ : (Polynomial K)} (hπ : π.Monic)
    (hr : π.natDegree = r) (hs : Squarefree π) (c : Fin n → K) (hc : out π n c = C₀)
    (W : (Polynomial K) → ℝ) :
    (∑ d ∈ (univ : Finset (Fin n → K)).filter (fun d => out π n d = C₀),
      W (X^n + pol n d)) =
    ∑ x : Fin ((n - 2 * r + 2) / 3) → K, W (X^n + pol n c + π ^ 2 * pol _ x ^ 3) := by
  choose d hd using fibre_coordinates hr c
  symm
  refine Finset.sum_bij (fun x _ => d x) ?_ ?_ ?_ ?_
  · intro x _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have hder : derivative (π * pol n (d x)) = derivative (π * pol n c) :=
      (ker hπ hr hs _ _ (low_pol _ _) (low_pol _ _)).mpr
        ⟨x, by rw [hd, add_sub_cancel_left]⟩
    rw [← hc, out, out, mul_add, mul_add, map_add, map_add, hder]
  · intro x _ y _ hxy
    have h := (hd x).symm.trans ((congrArg (pol n) hxy).trans (hd y))
    exact inj_pol _ (cube_inj (mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) (add_left_cancel h)))
  · intro b hb
    have h := out_eq (((mem_filter.mp hb).2).trans hc.symm)
    obtain ⟨x,hx⟩ := (ker hπ hr hs _ _ (low_pol _ _) (low_pol _ _)).mp h
    refine ⟨x,mem_univ _,inj_pol _ ?_⟩
    rw [hd, ← hx, add_sub_cancel]
  · intro x _
    rw [hd, add_assoc]

theorem vectorize (π C₀ : (Polynomial K)) (n r : ℕ) (hp : π.Monic) (hr : π.natDegree = r)
    (hs : Squarefree π) (hn : 2*r < n) (hu : Good (n+r) C₀) (G : (Polynomial K) → ℝ) :
    ∃ f : (Polynomial K), f.Monic ∧ f.natDegree = n ∧ derivative (π*f) = C₀ ∧
      (((Fintype.card K : ℝ)^((n-2*r+2)/3))⁻¹ * ∑ c ∈ @Finset.filter (Fin n → K)
        (fun c => derivative (π * (X^n + pol n c)) = C₀) (Classical.decPred _) Finset.univ,
        G (X^n + pol n c)) =
        𝔼 x : Fin ((n-2*r+2)/3) → K, G (f + π^2 * pol _ x ^ 3) := by
  obtain ⟨c,hc⟩ := onto hn hp hr hs C₀ hu
  refine ⟨X ^ n + pol n c, ?_, ?_, hc, ?_⟩
  · apply monic_X_pow_add
    by_cases h : pol n c = 0
    · simp [h]
    rw [degree_eq_natDegree h]
    exact WithBot.coe_lt_coe.mpr ((low_pol n c).resolve_left h)
  · by_cases h : pol n c = 0
    · simp [h]
    rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa using (low_pol n c).resolve_left h
  · have ef : @Finset.filter (Fin n → K)
        (fun d => derivative (π * (X^n + pol n d)) = C₀) (Classical.decPred _) Finset.univ =
        (univ : Finset (Fin n → K)).filter (fun d => out π n d = C₀) :=
      Finset.filter_congr_decidable _ _ _
    rw [ef, fibre_sum hp hr hs c hc G, Fintype.expect_eq_sum_div_card, div_eq_mul_inv, mul_comm]
    simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
lemma avoid_degree {C : (Polynomial K)} (π : (Polynomial K)) (hC : C ≠ 0) :
    (∑ q ∈ avoid C π, q.natDegree) ≤ C.natDegree := by
  have hm := monic_normalize hC
  have hs : avoid C π ⊆ primes (normalize C) := by
    intro q hq
    obtain ⟨hmq,hiq,hd⟩ := (mem_primes_iff hC).mp (mem_sel.mp hq).1
    exact (mem_primes_iff hm.ne_zero).mpr ⟨hmq,hiq,dvd_normalize_iff.mpr hd⟩
  calc
    _ ≤ ∑ q ∈ primes (normalize C), q.natDegree := sum_le_sum_of_subset hs
    _ ≤ ∑ q ∈ primes (normalize C), vp q (normalize C) * q.natDegree := by
      refine sum_le_sum fun q hq => ?_
      exact Nat.le_mul_of_pos_left _ (vp_pos_of_mem_primes hm.ne_zero hq)
    _ = C.natDegree := sum_vp_mul_natDegree _ _ hm natDegree_normalize

lemma simple_ord {p C : (Polynomial K)} (hC : C ≠ 0) (hm : p.Monic) (hi : Irreducible p)
    (hd : p ∣ C) (hs : ¬ p^2 ∣ C) : ord p C = 1 := by
  have hp := (mem_primes_iff hC).mpr ⟨hm,hi,hd⟩
  rw [ord_vp hC hp]
  have hl := vp_pos_of_mem_primes hC hp
  rw [pow_dvd_iff_le_vp hm hi hC] at hs
  omega

def residueWeight (C : (Polynomial K)) (c : (Polynomial K) → (Polynomial K)) (q x : (Polynomial K)) : ℝ :=
  (FqtPellet.eta q (x + c q) : ℝ)^ord q C

lemma residueWeight_abs (C : (Polynomial K)) (c : (Polynomial K) → (Polynomial K)) (q x : (Polynomial K)) : |residueWeight C c q x| ≤ 1 := by
  rw [residueWeight, abs_pow]
  simpa using pow_le_pow_left₀ (abs_nonneg _) (eta_abs q (x + c q)) (ord q C)

lemma residueWeight_per (C : (Polynomial K)) (c : (Polynomial K) → (Polynomial K)) (q x y : (Polynomial K)) (hy : q ∣ y) :
    residueWeight C c q (x+y) = residueWeight C c q x := by
  simp only [residueWeight, eta_per q (c q) x y hy]

theorem pair_weights {π ρ T p C D : (Polynomial K)} (hC : C ≠ 0) (hD : D ≠ 0)
    (hp : p.Monic) (hir : Irreducible p) (hπ : ¬p ∣ π) (hT : ¬p ∣ T)
    (hc : p ∣ C) (hs : ¬p^2 ∣ C) (hd : ¬p ∣ D)
    (c d : (Polynomial K) → (Polynomial K)) (H m a : ℕ)
    (hl : 2*H ≤ p.natDegree) (hu : p.natDegree+2*H ≤ 2*m) (ha : a+H ≤ m)
    (hmass : 2 * (C.natDegree + D.natDegree) ≤ 14*a)
    (hsmall : ∀ q : (Polynomial K), q.Monic → Irreducible q → (q ∣ C ∨ q ∣ D) → q ≠ p → q.natDegree ≤ a)
    (w : ℝ) (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (Fintype.card K : ℝ)^H) :
    |𝔼 x : Vec K m, (∏ q ∈ avoid C π, residueWeight C c q (T * pol m x)) *
      (∏ q ∈ avoid D ρ, residueWeight D d q (T * pol m x))| ≤ ((2:ℝ)^14 + 32) / w := by
  let S := (avoid C π).erase p
  let U := avoid D ρ
  let s := S.disjSum U
  let Q : (Polynomial K) ⊕ (Polynomial K) → (Polynomial K) := Sum.elim id id
  let g : (Polynomial K) ⊕ (Polynomial K) → (Polynomial K) → ℝ := fun i x => Sum.elim (residueWeight C c) (residueWeight D d) i (T * x)
  have hmem (i : (Polynomial K) ⊕ (Polynomial K)) (hi : i ∈ s) : (Q i).Monic ∧ Irreducible (Q i) ∧
      ((Q i) ∣ C ∨ (Q i) ∣ D) ∧ (Q i) ≠ p := by
    rcases mem_disjSum.mp hi with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩
    · obtain ⟨hne,hqa⟩ := mem_erase.mp hq
      obtain ⟨hm,hqir,hdiv⟩ := (mem_primes_iff hC).mp (mem_sel.mp hqa).1
      exact ⟨hm,hqir,Or.inl hdiv,hne⟩
    · obtain ⟨hm,hqir,hdiv⟩ := (mem_primes_iff hD).mp (mem_sel.mp hq).1
      exact ⟨hm,hqir,Or.inr hdiv,fun he => hd ((show q = p from he) ▸ hdiv)⟩
  have hsize (i) (hi : i ∈ s) : 0 < (Q i).natDegree ∧ (Q i).natDegree ≤ a := by
    obtain ⟨hm,hi',hdiv,hne⟩ := hmem i hi
    exact ⟨irreducible_natDegree_pos hi', hsmall _ hm hi' hdiv hne⟩
  have hnd (i) (hi : i ∈ s) : ¬p ∣ Q i := by
    obtain ⟨hm,hi',_,hne⟩ := hmem i hi
    intro hdv
    exact hne (monic_eq_of_irreducible_dvd_pow hm hi' hp hir (a:=1) (by simpa using hdv)).symm
  have hwt : 2 * ∑ i ∈ s, (Q i).natDegree ≤ 14*a := by
    have hS : (∑ q ∈ S, q.natDegree) ≤ C.natDegree :=
      (sum_le_sum_of_subset (erase_subset p _)).trans (avoid_degree π hC)
    apply le_trans _ hmass
    apply Nat.mul_le_mul_left
    rw [show s = S.disjSum U from rfl, sum_disjSum]
    exact Nat.add_le_add hS (avoid_degree ρ hD)
  have hg (i) (_ : i ∈ s) (x : (Polynomial K)) : |g i x| ≤ 1 := by
    cases i <;> exact residueWeight_abs _ _ _ _
  have hper (i) (_ : i ∈ s) (x y : (Polynomial K)) (hy : Q i ∣ y) : g i (x + y) = g i x := by
    unfold g
    rw [mul_add]
    cases i <;> exact residueWeight_per _ _ _ _ _ (dvd_mul_of_dvd_right hy T)
  have hpm : p ∈ avoid C π := mem_sel.mpr ⟨(mem_primes_iff hC).mpr ⟨hp,hir,hc⟩,hπ⟩
  have he (x : (Polynomial K)) :
      (∏ q ∈ avoid C π, residueWeight C c q (T*x)) * (∏ q ∈ avoid D ρ, residueWeight D d q (T*x)) =
      (∏ i ∈ s, g i x) * (FqtPellet.eta p (T*x + c p) : ℝ) := by
    have h1 : residueWeight C c p (T*x) = (FqtPellet.eta p (T*x + c p) : ℝ) := by
      rw [residueWeight, simple_ord hC hp hir hc hs, pow_one]
    rw [← prod_erase_mul _ _ hpm, h1, show s = S.disjSum U from rfl, prod_disjSum]
    exact mul_right_comm _ _ _
  simp_rw [he]
  exact polynomial_bins s Q g hp hir (c p) T hT H m a hl hu ha hsize hwt hnd hg hper w hw hW

theorem pair_cancel {π ρ T p C D f g : (Polynomial K)} (hπ : π.Monic) (hρ : ρ.Monic) (hT : ¬p ∣ T)
    (hf : f.Monic) (hg : g.Monic) (hC : C ≠ 0) (hD : D ≠ 0)
    (heC : C = derivative (π*f)) (heD : D = derivative (ρ*g))
    (hp : p.Monic) (hir : Irreducible p) (hnp : ¬p ∣ π) (hnr : ¬p ∣ ρ)
    (hsel : (p ∣ C ∧ ¬p^2 ∣ C ∧ ¬p ∣ D) ∨ (p ∣ D ∧ ¬p^2 ∣ D ∧ ¬p ∣ C))
    (H m a : ℕ) (hm : m + T.natDegree = (f.natDegree - 2*π.natDegree + 2)/3)
    (hm' : m + T.natDegree = (g.natDegree - 2*ρ.natDegree + 2)/3)
    (hl : 2*H ≤ p.natDegree) (hu : p.natDegree+2*H ≤ 2*m) (ha : a+H ≤ m)
    (hmass : 2 * (C.natDegree + D.natDegree) ≤ 14*a)
    (hsmall : ∀ q : (Polynomial K), q.Monic → Irreducible q → (q ∣ C ∨ q ∣ D) → q ≠ p → q.natDegree ≤ a)
    (w : ℝ) (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (Fintype.card K : ℝ)^H) :
    |𝔼 x : Vec K m, (FqtPellet.mu (f + π^2 * (T * pol m x) ^ 3) : ℝ) *
      (FqtPellet.mu (g + ρ^2 * (T * pol m x) ^ 3) : ℝ)| ≤ ((2:ℝ)^14 + 32) / w := by
  obtain ⟨α,c,hα,hc⟩ := row_decomp hπ hf hC heC _ hm
  obtain ⟨β,d,hβ,hd⟩ := row_decomp hρ hg hD heD _ hm'
  let A (x : Vec K m) := ∏ q ∈ avoid C π, residueWeight C c q (T * pol m x)
  let B (x : Vec K m) := ∏ q ∈ avoid D ρ, residueWeight D d q (T * pol m x)
  have hwt : |𝔼 x : Vec K m, A x * B x| ≤ ((2:ℝ)^14 + 32) / w := by
    rcases hsel with ⟨hdv,hs,hn⟩|⟨hdv,hs,hn⟩
    · exact pair_weights hC hD hp hir hnp hT hdv hs hn c d H m a hl hu ha hmass hsmall w hw hW
    · simp_rw [mul_comm (A _) (B _)]
      rw [add_comm C.natDegree] at hmass
      exact pair_weights hD hC hp hir hnr hT hdv hs hn d c H m a hl hu ha hmass
        (fun q hmq hiq hh => hsmall q hmq hiq hh.symm) w hw hW
  have he (x : Vec K m) :
      (FqtPellet.mu (f + π^2 * (T * pol m x) ^ 3) : ℝ) * (FqtPellet.mu (g + ρ^2 * (T * pol m x) ^ 3) : ℝ) =
        (α*β) * (A x * B x) := by
    have hlo : Low (m + T.natDegree) (T * pol m x) := by
      rcases low_pol m x with hz|hz
      · exact Or.inl (by rw [hz,mul_zero])
      exact Or.inr (lt_of_le_of_lt natDegree_mul_le (by omega))
    rw [hc _ hlo, hd _ hlo]
    exact mul_mul_mul_comm _ _ _ _
  simp_rw [he]
  rw [← mul_expect, abs_mul, abs_mul]
  have hab : |α| * |β| ≤ 1 := by
    simpa using mul_le_mul hα hβ (abs_nonneg _) zero_le_one
  exact (mul_le_of_le_one_left (abs_nonneg _) hab).trans hwt

end
end GoodFibreFq


namespace GoodFibreFq
open ConicFiberFq FqtPellet Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
lemma sq_pow_bound (k : ℕ) (hk : 4 ≤ k) : k*k ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ]
    nlinarith

lemma large_clog (q n : ℕ) (hq : 1 < q) (hn : 10^95 ≤ n) :
    10 * (Nat.clog q n + 1) ≤ n / 10^42 := by
  let H := n / 10^42
  let k := H / 20
  have hl : 10^48 ≤ k := by unfold k H; omega
  have he : n ≤ k * k := by
    refine le_trans ?_ (Nat.mul_le_mul_left k hl)
    unfold k H
    omega
  have hc : Nat.clog q n ≤ k :=
    Nat.clog_le_of_le_pow (he.trans ((sq_pow_bound k (by omega)).trans
      (Nat.pow_le_pow_left hq k)))
  unfold k H at *
  omega

structure Budget (n r H a : ℕ) : Prop where
  hH : 100 ≤ H
  hn : 100000 * H ≤ n
  hr : r ≤ H + 1
  ha : a = n / 3 - 5 * H

lemma mkBudget {n r : ℕ} (hn : 10^95 ≤ n)
    (hr : r = n / 10^42 ∨ r = n / 10^42 + 1) :
    Budget n r (n/10^42) (n/3 - 5 * (n/10^42)) := by
  constructor <;> omega

lemma power_rate (q n : ℕ) (hq : 1 < q) (hn : 10^95 ≤ n) :
    let c := (1 : ℝ) / ((2:ℝ)^16 * (10:ℝ)^42)
    let w := (q:ℝ) ^ (c * n)
    1 ≤ w ∧ w^(2^15 : ℕ) ≤ (q:ℝ)^(n/10^42) ∧
    ((2:ℝ)^14 + 32) / w = ((2:ℝ)^14 + 32) * (q:ℝ)^(-c * n) := by
  intro c w
  have hhalf : n ≤ 2 * (n / 10^42) * 10^42 := by omega
  have h1 : (1:ℝ) ≤ q := by exact_mod_cast hq.le
  have hc : 0 < c := by unfold c; positivity
  refine ⟨Real.one_le_rpow h1 (by positivity), ?_, ?_⟩
  · unfold w
    rw [← Real.rpow_mul_natCast (by positivity : (0:ℝ) ≤ q),
      ← Real.rpow_natCast (q:ℝ) (n / 10^42)]
    apply Real.rpow_le_rpow_of_exponent_le h1
    have hh : (n:ℝ) ≤ 2 * (↑(n/10^42 : ℕ):ℝ) * 10^42 := by exact_mod_cast hhalf
    unfold c
    norm_num
    linarith
  · unfold w
    rw [neg_mul, Real.rpow_neg (by positivity : (0:ℝ) ≤ q), div_eq_mul_inv]

lemma field_card : 1 < Fintype.card K := Fintype.one_lt_card

/-- The selection threshold n/23 is much larger than the differencing width H.
    Its double fits strictly between the degree of the perturbation and the anchor. -/
lemma keep_prime {n r H a N : ℕ} (hb : Budget n r H a)
    {U V : Polynomial K} (hU : U ≠ 0) (hV : V ≠ 0)
    (hu : U.natDegree = N) (hv : V.natDegree = N)
    (hne : U ≠ V) (hdelta : (V - U).natDegree < 2 * (n/23))
    (huR : repDeg N U ≤ H) (hvR : repDeg N V ≤ H)
    (hsum : (bigSimpleDeg N a U:ℝ) + (bigSimpleDeg N a V:ℝ) ≤ 2 * (a:ℝ) - H)
    (hanc : ∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p ∣ U ∧ ¬p^2 ∣ U ∧
          (9:ℝ)/100 * n ≤ p.natDegree) :
    ∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ 2*(n/23) ≤ p.natDegree ∧ p.natDegree ≤ 2*a ∧
      ((p ∣ U ∧ ¬p^2 ∣ U ∧ ¬p ∣ V) ∨ (p ∣ V ∧ ¬p^2 ∣ V ∧ ¬p ∣ U)) ∧
      ∀ q : Polynomial K, q.Monic → Irreducible q → (q ∣ U ∨ q ∣ V) → q ≠ p → q.natDegree ≤ a := by
  obtain ⟨hH,hn,hr,ha⟩ := hb
  refine select_prime N a (n/23) _ U V hU hV hu hv (by omega) (by omega) hne hdelta
    (sub_lt_self _ (by exact_mod_cast (by omega : 0 < H))) (by omega) (by omega) hsum ?_
  obtain ⟨p,pm,pi,pd,ps,pa⟩ := hanc
  have hpn : 9 * n ≤ 100 * p.natDegree := by
    exact_mod_cast (show (9:ℝ) * n ≤ 100 * p.natDegree by linarith)
  exact ⟨p,pm,pi,pd,ps,by omega⟩

end
end GoodFibreFq


namespace GoodFibreFq
open ConicFiberFq FqtPellet Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
structure Rows (n H a N : ℕ) (U V : Polynomial K) : Prop where
  rep0 : repDeg N U ≤ H
  rep1 : repDeg N V ≤ H
  total : (bigSimpleDeg N a U : ℝ) + (bigSimpleDeg N a V : ℝ) ≤ 2 * (a:ℝ) - H
  anchor : ∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p ∣ U ∧ ¬p^2 ∣ U ∧
    (9:ℝ)/100 * n ≤ p.natDegree

lemma no_factor {p B : Polynomial K} (hb : B ≠ 0) (hlt : B.natDegree < p.natDegree) : ¬p ∣ B :=
  fun h => (not_le_of_gt hlt) (natDegree_le_of_dvd h hb)

lemma shifted_top {U e : Polynomial K} (h : e.natDegree < U.natDegree) :
    U + e ≠ 0 ∧ (U + e).natDegree = U.natDegree := by
  have ht := natDegree_add_eq_left_of_natDegree_lt h
  refine ⟨fun he => ?_,ht⟩
  rw [he,natDegree_zero] at ht
  omega

lemma paired {n r H a N m : ℕ} (hb : Budget n r H a)
    {w : ℝ} (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (Fintype.card K : ℝ)^H)
    {U e : Polynomial K} (hU : U ≠ 0) (hN : U.natDegree = N)
    (he : e ≠ 0) (he' : e.natDegree < 2*(n/23)) (hnN : 2*(n/23) ≤ N)
    (hrows : Rows n H a N U (U+e)) (hmass : 4*N ≤ 14*a) (hfree : a+H ≤ m)
    {f g π ρ T S R : Polynomial K}
    (hf : f.Monic) (hg : g.Monic) (hπ : π.Monic) (hρ : ρ.Monic) (ht : T.Monic)
    (heu : U = S * derivative (π * f)) (hev : U+e = R * derivative (ρ * g))
    (hS : S.natDegree < 2*(n/23)) (hR : R.natDegree < 2*(n/23))
    (htd : T.natDegree < 2*(n/23)) (hpd : π.natDegree < 2*(n/23))
    (hrd : ρ.natDegree < 2*(n/23))
    (hm : m + T.natDegree = (f.natDegree - 2*π.natDegree + 2)/3)
    (hm' : m + T.natDegree = (g.natDegree - 2*ρ.natDegree + 2)/3) :
    |𝔼 x : Vec K m, (FqtPellet.mu (f + π^2 * (T * pol m x) ^ 3) : ℝ) *
      (FqtPellet.mu (g + ρ^2 * (T * pol m x) ^ 3) : ℝ)| ≤ ((2:ℝ)^14 + 32) / w := by
  have ⟨hV,hv⟩ := shifted_top (U:=U) (e:=e) (by omega)
  have hne : U ≠ U + e := by simpa [eq_comm] using he
  obtain ⟨p,hpm,hpi,hpl,hpu,hsel,hsmall⟩ := keep_prime hb hU hV hN (hv.trans hN) hne
    (by rw [add_sub_cancel_left]; exact he') hrows.rep0 hrows.rep1 hrows.total hrows.anchor
  let C := derivative (π * f)
  let D := derivative (ρ * g)
  have hSC : S * C ≠ 0 := heu ▸ hU
  have hRD : R * D ≠ 0 := hev ▸ hV
  have hU0 := left_ne_zero_of_mul hSC
  have hV0 := left_ne_zero_of_mul hRD
  have hC := right_ne_zero_of_mul hSC
  have hD := right_ne_zero_of_mul hRD
  have hnS : ¬p ∣ S := no_factor hU0 (by omega)
  have hnR : ¬p ∣ R := no_factor hV0 (by omega)
  have hcu : C ∣ U := ⟨S,heu.trans (mul_comm S C)⟩
  have hdv : D ∣ U + e := ⟨R,hev.trans (mul_comm R D)⟩
  have hcdeg := natDegree_le_of_dvd hcu hU
  have hddeg := natDegree_le_of_dvd hdv hV
  have hsel' : (p ∣ C ∧ ¬p^2 ∣ C ∧ ¬p ∣ D) ∨ (p ∣ D ∧ ¬p^2 ∣ D ∧ ¬p ∣ C) := by
    rcases hsel with ⟨hd,hs,ho⟩|⟨hd,hs,ho⟩
    · rw [heu] at hd
      exact Or.inl ⟨(hpi.prime.dvd_or_dvd hd).resolve_left hnS,
        fun h => hs (h.trans hcu),fun h => ho (h.trans hdv)⟩
    · rw [hev] at hd
      exact Or.inr ⟨(hpi.prime.dvd_or_dvd hd).resolve_left hnR,
        fun h => hs (h.trans hdv),fun h => ho (h.trans hcu)⟩
  obtain ⟨hH,hn,hr,ha⟩ := hb
  exact pair_cancel hπ hρ (T:=T) (no_factor ht.ne_zero (by omega)) hf hg hC hD rfl rfl
    hpm hpi (no_factor hπ.ne_zero (by omega)) (no_factor hρ.ne_zero (by omega))
    hsel' H m a hm hm' (by omega) (by omega) hfree (by omega)
    (fun q hq hi hh => hsmall q hq hi (hh.imp (fun h => h.trans hcu) (fun h => h.trans hdv)))
    w hw hW

lemma ordinary_pair {n r H a m : ℕ} (hb : Budget n r H a)
    {w : ℝ} (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (Fintype.card K : ℝ)^H)
    (μ : Polynomial K → ℤ) (hμ : IsMu μ) {π T h U f : Polynomial K}
    (hπ : π.Monic) (hpr : π.natDegree = r) (hT : T.Monic) (hd : T.natDegree ≤ H)
    (hf : f.Monic) (hfn : f.natDegree = n) (hfe : derivative (π*f) = U)
    (hh : 100*h.natDegree ≤ 8*n) (he : derivative (π*h) ≠ 0)
    (hk : ¬3 ∣ n+r) (hu : Good (n+r) U)
    (hrows : Rows n H a (n+r-1) U (U+derivative (π*h)))
    (hm : m + T.natDegree = (n - 2*r + 2)/3) :
    |𝔼 x : Vec K m, (μ (f + π^2 * (T * pol m x) ^ 3) : ℝ) *
      (μ (f + π^2 * (T * pol m x) ^ 3 + h) : ℝ)| ≤ ((2:ℝ)^14 + 32) / w := by
  have ⟨hH,hn,hr,ha⟩ := hb
  obtain ⟨hU,hN⟩ := good_high hu hk
  have hfh : (f + h).Monic ∧ (f + h).natDegree = n := by
    rw [add_comm]
    exact mem_mon_iff.mp (shift_mon (mem_mon_iff.mpr ⟨hf,hfn⟩) (.inr (by omega)))
  have ht : (derivative (π*h)).natDegree < 2*(n/23) := by
    have h1 := natDegree_derivative_le (π*h)
    have h2 := natDegree_mul_le (p:=π) (q:=h)
    omega
  have h1 : U = 1 * derivative (π*f) := by rw [one_mul,hfe]
  have h2 : U + derivative (π*h) = 1 * derivative (π*(f+h)) := by
    rw [one_mul,mul_add,map_add,hfe]
  simp_rw [mu_eq μ hμ, add_right_comm f _ h]
  exact paired hb hw hW hU hN he ht (by omega) hrows (by omega) (m:=m) (by omega)
    hf hfh.1 hπ hπ hT h1 h2 (by rw [natDegree_one]; omega) (by rw [natDegree_one]; omega)
    (by omega) (by omega) (by omega) (by rw [hfn,hpr]; exact hm)
    (by rw [hfh.2,hpr]; exact hm)

end
end GoodFibreFq


namespace GoodFibreFq
open ConicFiberFq FqtPellet Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
lemma low_plus {n : ℕ} {f g : Polynomial K} (hf : Low n f) (hg : Low n g) : Low n (f+g) := by
  apply low_iff.mpr
  intro i hi
  rw [coeff_add, low_iff.mp hf _ hi, low_iff.mp hg _ hi, zero_add]

lemma along {n r m : ℕ} {π : Polynomial K} (hp : π.Monic) (hr : π.natDegree = r)
    (hs : Squarefree π) (hm : m = (n-2*r+2)/3)
    (test : Polynomial K → Prop) (W : Polynomial K → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hmatch : ∀ c d : Vec K n, test (pol n c) → (test (pol n d) ↔
      derivative (π * pol n d) = derivative (π * pol n c)))
    (hbound : ∀ c : Vec K n, test (pol n c) →
      |𝔼 x : Vec K m, W (pol n c + π^2 * pol m x ^ 3)| ≤ b) :
    |((Fintype.card K : ℝ)^m)⁻¹ * ∑ c ∈ @Finset.filter (Vec K n)
      (fun c => test (pol n c)) (Classical.decPred _) Finset.univ, W (pol n c)| ≤ b := by
  let S := @Finset.filter (Vec K n) (fun c => test (pol n c)) (Classical.decPred _) Finset.univ
  change |((Fintype.card K : ℝ)^m)⁻¹ * ∑ c ∈ S, W (pol n c)| ≤ b
  rcases S.eq_empty_or_nonempty with he | ⟨c,hc⟩
  · simpa [he] using hb
  have hc' := (mem_cf.mp hc).2
  subst m
  let M := (n-2*r+2)/3
  have hex (x : Vec K M) : ∃ d : Vec K n, pol n d = pol n c + π^2 * pol M x ^ 3 := by
    have hlow : Low n (π^2 * pol M x^3) := low_cube (low_pol M x) (by rw [hr])
    obtain ⟨d,hd⟩ := repr_low (low_plus (low_pol n c) hlow)
    exact ⟨d,hd.symm⟩
  choose d hd using hex
  have heq : (∑ x : Vec K M, W (pol n c + π^2 * pol M x ^ 3)) = ∑ y ∈ S, W (pol n y) := by
    refine sum_bij (fun x _ => d x) ?_ ?_ ?_ ?_
    · intro x _
      refine mem_cf.mpr ⟨mem_univ _,(hmatch c _ hc').mpr ?_⟩
      exact (ker hp hr hs _ _ (low_pol _ _) (low_pol _ _)).mpr
        ⟨x,by rw [hd,add_sub_cancel_left]⟩
    · intro x _ y _ hxy
      have h := (hd x).symm.trans ((congrArg (pol n) hxy).trans (hd y))
      exact inj_pol _ (cube_inj (mul_left_cancel₀ (pow_ne_zero 2 hp.ne_zero) (add_left_cancel h)))
    · intro y hy
      obtain ⟨x,hx⟩ := (ker hp hr hs _ _ (low_pol _ _) (low_pol _ _)).mp
        ((hmatch c y hc').mp (mem_cf.mp hy).2)
      refine ⟨x,mem_univ _,inj_pol _ ?_⟩
      rw [hd,← hx,add_sub_cancel]
    · intro x _
      rw [hd]
  have h := hbound c hc'
  rw [Fintype.expect_eq_sum_div_card,heq,vec_card,Nat.cast_pow,div_eq_mul_inv,mul_comm] at h
  exact h

lemma ordinary {n r H a : ℕ} (hb : Budget n r H a)
    {w : ℝ} (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (Fintype.card K : ℝ)^H)
    (μ : Polynomial K → ℤ) (hμ : IsMu μ) {π h U : Polynomial K}
    (hπ : π.Monic) (hpr : π.natDegree = r) (hs : Squarefree π)
    (hh : 100*h.natDegree ≤ 8*n) (he : derivative (π*h) ≠ 0)
    (hk : ¬3 ∣ n+r) (hu : Good (n+r) U)
    (hrows : Rows n H a (n+r-1) U (U+derivative (π*h))) :
    |((Fintype.card K : ℝ)^((n - 2*r + 2)/3))⁻¹ * ∑ c ∈ @Finset.filter (Vec K n)
      (fun c => derivative (π * monicPoly n c) = U) (Classical.decPred _) Finset.univ,
      (μ (monicPoly n c) : ℝ) * (μ (monicPoly n c + h) : ℝ)| ≤ ((2:ℝ)^14 + 32) / w := by
  have ⟨hH,hn,hr,ha⟩ := hb
  let G := fun f : Polynomial K => (μ f : ℝ) * (μ (f + h) : ℝ)
  obtain ⟨f,hf,hfn,hfe,hvec⟩ := vectorize π U n r hπ hpr hs (by omega) hu G
  have hp := ordinary_pair hb hw hW μ hμ hπ hpr (monic_one (R:=K)) (by simp)
    hf hfn hfe hh he hk hu hrows (m:=(n-2*r+2)/3) (by simp)
  simp only [one_mul] at hp
  exact (congrArg abs hvec).le.trans hp

lemma progression {n r H a d : ℕ} (hb : Budget n r H a)
    {w : ℝ} (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (Fintype.card K : ℝ)^H)
    (μ : Polynomial K → ℤ) (hμ : IsMu μ) {D A π h U : Polynomial K}
    (hD : D.Monic) (hDd : D.natDegree = d) (hsD : Squarefree D) (hd : d ≤ H)
    (hA : A.Monic) (hAn : A.natDegree = n)
    (hπ : π.Monic) (hpr : π.natDegree = r) (hs : Squarefree π) (hc : IsCoprime π D)
    (hh : 100*h.natDegree ≤ 8*n) (he : derivative (π*h) ≠ 0)
    (hk : ¬3 ∣ n+r) (hu : Good (n+r) U)
    (hrows : Rows n H a (n+r-1) U (U+derivative (π*h))) :
    |((Fintype.card K : ℝ)^((n-3*d-2*r+2)/3))⁻¹ * ∑ c ∈ @Finset.filter (Vec K (n-d))
      (fun c => derivative (π * (A + D * pol (n-d) c)) = U) (Classical.decPred _) Finset.univ,
      (μ (A + D * pol (n-d) c) : ℝ) * (μ (A + D * pol (n-d) c + h) : ℝ)| ≤
      ((2:ℝ)^14 + 32) / w := by
  have ⟨hH,hn,hr,ha⟩ := hb
  have hps : Squarefree (π*D) := squarefree_mul_iff.mpr ⟨hc.isRelPrime,hs,hsD⟩
  have hpd : (π*D).natDegree = r+d := by rw [natDegree_mul hπ.ne_zero hD.ne_zero,hpr,hDd]
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  refine along (n:=n-d) (m:=(n-3*d-2*r+2)/3) (hπ.mul hD) hpd hps (by omega)
    (fun b => derivative (π * (A+D*b)) = U)
    (fun b => (μ (A+D*b) : ℝ) * (μ (A+D*b+h) : ℝ)) _ (by positivity) ?_ ?_
  · intro c y h
    rw [← h,mul_add,mul_add,map_add,map_add,add_right_inj,← mul_assoc,← mul_assoc]
  · intro c h
    have hf : (A+D*pol (n-d) c).Monic ∧ (A+D*pol (n-d) c).natDegree = n := by
      rw [add_comm]
      apply mem_mon_iff.mp
      apply shift_mon (mem_mon_iff.mpr ⟨hA,hAn⟩)
      rcases low_pol (n-d) c with hz|hz
      · exact Or.inl (by rw [hz,mul_zero])
      exact Or.inr (lt_of_le_of_lt natDegree_mul_le (by omega))
    have hp := ordinary_pair hb hw hW μ hμ hπ hpr hD (by omega) hf.1 hf.2 h hh he hk hu hrows
      (m:=(n-3*d-2*r+2)/3) (by omega)
    have shift (x : Polynomial K) :
        A+D*(pol (n-d) c+(π*D)^2*x^3) = A+D*pol (n-d) c+π^2*(D*x)^3 := by ring
    simp_rw [shift]
    exact hp

end
end GoodFibreFq


namespace GoodFibreFq
open ConicFiberFq FqtPellet Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
lemma mu_units (u v f : Polynomial K) (h : v*u = 1) : FqtPellet.mu (u*f) = FqtPellet.mu f := by
  have h₁ : u*f ∣ f := ⟨v, by rw [mul_comm,← mul_assoc,h,one_mul]⟩
  have h₂ : f ∣ u*f := dvd_mul_left f u
  have he : Squarefree (u*f) ↔ Squarefree f :=
    ⟨fun hs => hs.squarefree_of_dvd h₂,fun hs => hs.squarefree_of_dvd h₁⟩
  by_cases hf : f = 0
  · simp [hf]
  have huf : u*f ≠ 0 := by
    intro hz
    apply hf
    rw [← one_mul f,← h,mul_assoc,hz,mul_zero]
  have hpr : primes (u*f) = primes f := by
    ext p
    rw [mem_primes_iff huf,mem_primes_iff hf]
    exact and_congr_right fun _ => and_congr_right fun _ =>
      ⟨fun h => h.trans h₁,fun h => h.trans h₂⟩
  simp only [FqtPellet.mu,he,hpr]

lemma der_cube_mul (a b : Polynomial K) : derivative (a^3 * b) = a^3 * derivative b := by
  rw [derivative_mul,derivative_pow,(CharP.cast_eq_zero_iff K 3 3).mpr (dvd_refl _),map_zero]
  ring

lemma align_rows {A B h α β : Polynomial K} (hα : B^2*β = A^2*α+h)
    (π G : Polynomial K) :
    let U := (A*B)^3 * derivative (π * G) + derivative (A^3*B*π*α)
    U = A^3 * derivative (B * π * (B^2*G + α)) ∧
    U + derivative (π * (A*B) * h) = B^3 * derivative (A * π * (A^2*G + β)) := by
  intro U
  constructor
  · unfold U
    rw [← der_cube_mul,← map_add,← der_cube_mul]
    congr 1
    ring
  · unfold U
    rw [← der_cube_mul,← map_add,← map_add,← der_cube_mul]
    congr 1
    linear_combination -A*B*π*hα

lemma scale_der {u v : Polynomial K} (h : v*u = 1)
    (L M π f : Polynomial K) :
    M^3 * derivative (L * π * f) =
      (v*M)^3 * derivative (u*L*π*(u^2*f)) := by
  rw [show u*L*π*(u^2*f) = u^3*(L*π*f) by ring,der_cube_mul,← mul_assoc,← mul_pow,
    mul_right_comm v M u,h,one_mul]

lemma row_leading {u L G α : Polynomial K} {k : ℕ}
    (hu : (u*L).Monic) (hdu : u.natDegree = 0)
    (hg : G.Monic) (hkg : G.natDegree = k) (ha : α.natDegree < k) :
    (u^2*(L^2*G+α)).Monic ∧ (u^2*(L^2*G+α)).natDegree = 2 * L.natDegree + k := by
  have hL := right_ne_zero_of_mul hu.ne_zero
  have hu0 := left_ne_zero_of_mul hu.ne_zero
  have he : ((u*L)^2 * G).natDegree = 2*L.natDegree+k := by
    rw [natDegree_mul (pow_ne_zero _ hu.ne_zero) hg.ne_zero,natDegree_pow,
      natDegree_mul hu0 hL,hkg,hdu]
    omega
  rw [show u^2*(L^2*G+α) = u^2*α + (u*L)^2*G by ring]
  apply mem_mon_iff.mp
  apply shift_mon (mem_mon_iff.mpr ⟨(hu.pow _).mul hg,he⟩)
  right
  apply lt_of_le_of_lt natDegree_mul_le
  rw [natDegree_pow,hdu]
  omega

lemma shift_row (u L π G α x : Polynomial K) :
    u^2 * (L^2 * (G + π^2 * x^3) + α) = u^2 * (L^2 * G + α) + (u*L*π)^2 * (1*x)^3 := by ring

set_option maxHeartbeats 800000 in
lemma block_pair {n r H a k : ℕ} (hb : Budget n r H a)
    {w : ℝ} (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (Fintype.card K : ℝ)^H)
    (μ : Polynomial K → ℤ) (hμ : IsMu μ)
    {π A B α β h U u v G : Polynomial K}
    (hπ : π.Monic) (hpr : π.natDegree = r) (hg : G.Monic) (hkg : G.natDegree = k)
    (hk : n ≤ k + H) (hkn : k ≤ n)
    (hu : v*u = 1) (hdu : u.natDegree = 0) (hdv : v.natDegree = 0)
    (hA : (u*A).Monic) (hB : (u*B).Monic)
    (hda : A.natDegree ≤ H) (hdb : B.natDegree ≤ H)
    (ha : α.natDegree < k) (hb' : β.natDegree < k) (hα : B^2*β = A^2*α+h)
    (hh : 100*h.natDegree ≤ 8*n) (he : derivative (π * (A*B) * h) ≠ 0)
    (hU : U ≠ 0) (hN : U.natDegree = k + 3*(A*B).natDegree + r - 1)
    (hrows : Rows n H a (k+3*(A*B).natDegree+r-1) U (U+derivative (π * (A*B) * h)))
    (hG : (A*B)^3 * derivative (π * G) + derivative (A^3*B*π*α) = U) :
    |𝔼 x : Vec K ((k-2*r+2)/3),
      (μ (B^2 * (G + π^2 * pol _ x ^ 3) + α) : ℝ) *
      (μ (A^2 * (G + π^2 * pol _ x ^ 3) + β) : ℝ)| ≤ ((2:ℝ)^14 + 32) / w := by
  have ⟨hH,hn,hr,hcap⟩ := hb
  have hu0 := left_ne_zero_of_mul hA.ne_zero
  have hA0 := right_ne_zero_of_mul hA.ne_zero
  have hB0 := right_ne_zero_of_mul hB.ne_zero
  have hab := natDegree_mul_le (p:=A) (q:=B)
  have hpu : (u*B*π).natDegree = B.natDegree+r := by
    rw [natDegree_mul hB.ne_zero hπ.ne_zero,natDegree_mul hu0 hB0,hdu,zero_add,hpr]
  have hpv : (u*A*π).natDegree = A.natDegree+r := by
    rw [natDegree_mul hA.ne_zero hπ.ne_zero,natDegree_mul hu0 hA0,hdu,zero_add,hpr]
  have hsmall (M : Polynomial K) (hm : M.natDegree ≤ H) : ((v*M)^3).natDegree < 2*(n/23) := by
    rw [natDegree_pow]
    have := natDegree_mul_le (p:=v) (q:=M)
    omega
  have he' : (derivative (π*(A*B)*h)).natDegree < 2*(n/23) := by
    have ht := natDegree_derivative_le (π*(A*B)*h)
    have ht' := natDegree_mul_le (p:=π*(A*B)) (q:=h)
    have ht'' := natDegree_mul_le (p:=π) (q:=A*B)
    omega
  obtain ⟨hf,hfd⟩ := row_leading hB hdu hg hkg ha
  obtain ⟨hj,hjd⟩ := row_leading hA hdu hg hkg hb'
  obtain ⟨h₀,h₁⟩ := align_rows hα π G
  rw [hG,scale_der hu] at h₀ h₁
  have hp := paired hb hw hW hU hN he he' (by omega) hrows (by omega) (m:=(k-2*r+2)/3)
    (by omega) hf hj (hB.mul hπ) (hA.mul hπ) (monic_one (R:=K)) h₀ h₁ (hsmall _ hda)
    (hsmall _ hdb) (by rw [natDegree_one];omega) (by omega) (by omega)
    (by rw [natDegree_one];omega) (by rw [natDegree_one];omega)
  have hsq : v^2*u^2 = 1 := by rw [← mul_pow,hu,one_pow]
  have hm (L z : Polynomial K) (x : Polynomial K) :
      μ (L^2*(G + π^2*x^3)+z) =
        FqtPellet.mu (u^2 * (L^2 * G + z) + (u*L*π)^2 * (1*x)^3) := by
    rw [mu_eq μ hμ,← shift_row,mu_units _ _ _ hsq]
  simp_rw [hm]
  exact hp

end
end GoodFibreFq


namespace GoodFibreFq
open ConicFiberFq FqtPellet Polynomial Finset FqtBezoutUnitsAndProgressionAvgAux
open scoped BigOperators Classical
noncomputable section
variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [CharP K 3]
set_option maxHeartbeats 1000000 in
lemma block {n r H a : ℕ} (hb : Budget n r H a)
    {w : ℝ} (hw : 1 ≤ w) (hW : w^(2^15 : ℕ) ≤ (Fintype.card K : ℝ)^H)
    (μ : Polynomial K → ℤ) (hμ : IsMu μ) {h : Polynomial K}
    (hh : 100*h.natDegree ≤ 8*n)
    (A B α π U : Polynomial K) (hA : A.Monic) (hB : B.Monic)
    (hda : 10*A.natDegree ≤ H) (hdb : 10*B.natDegree ≤ H) :
    let g := EuclideanDomain.gcd A B
    g^2 ∣ h →
    let I := A / g
    let J := B / g
    let s := I*J
    let h₁ := h/g^2
    let k := n - 2 * (EuclideanDomain.lcm A B).natDegree
    let m := (k - 2*r + 2)/3
    let N := k + 3*s.natDegree + r - 1
    J^2 ∣ (I^2 * α + h₁) → (α = 0 ∨ α.natDegree < 2*J.natDegree) →
    let β := (I^2*α+h₁)/J^2
    π.Monic → π.natDegree = r → Squarefree π → derivative (π * s * h₁) ≠ 0 →
    U ≠ 0 → U.natDegree = N → Rows n H a N U (U + derivative (π*s*h₁)) →
    |((Fintype.card K : ℝ)^m)⁻¹ * ∑ c ∈ @Finset.filter (Vec K k)
      (fun c => s^3 * derivative (π * monicPoly k c) + derivative (I^3*J*π*α) = U)
      (Classical.decPred _) Finset.univ,
      (μ (J^2 * monicPoly k c + α) : ℝ) * (μ (I^2 * monicPoly k c + β) : ℝ)| ≤
      ((2:ℝ)^14 + 32) / w := by
  intro g hdiv I J s h₁ k m N hdiv' hal β hπ hpr hsq he hU hN hrows
  have ⟨hH,hn,hr,ha⟩ := hb
  have hga : g ∣ A := EuclideanDomain.gcd_dvd_left _ _
  have hgb : g ∣ B := EuclideanDomain.gcd_dvd_right _ _
  have hg : g ≠ 0 := by
    intro hgz
    rw [hgz,zero_dvd_iff] at hga
    exact hA.ne_zero hga
  have hi : g * I = A := EuclideanDomain.mul_div_cancel' hg hga
  have hj : g * J = B := EuclideanDomain.mul_div_cancel' hg hgb
  have hI : I ≠ 0 := right_ne_zero_of_mul (show g*I ≠ 0 by rw [hi];exact hA.ne_zero)
  have hJ : J ≠ 0 := right_ne_zero_of_mul (show g*J ≠ 0 by rw [hj];exact hB.ne_zero)
  have hs : s ≠ 0 := mul_ne_zero hI hJ
  have hdi : I.natDegree ≤ A.natDegree :=
    natDegree_le_of_dvd ⟨g,hi.symm.trans (mul_comm _ _)⟩ hA.ne_zero
  have hdj : J.natDegree ≤ B.natDegree :=
    natDegree_le_of_dvd ⟨g,hj.symm.trans (mul_comm _ _)⟩ hB.ne_zero
  have hl : EuclideanDomain.lcm A B ∣ A*B :=
    ⟨g,(EuclideanDomain.gcd_mul_lcm A B).symm.trans (mul_comm _ _)⟩
  have hl' := (natDegree_le_of_dvd hl (mul_ne_zero hA.ne_zero hB.ne_zero)).trans natDegree_mul_le
  have hk : n ≤ k + H := by unfold k;omega
  have hkn : k ≤ n := Nat.sub_le _ _
  have hh₁ : 100*h₁.natDegree ≤ 8*n := by
    by_cases hz : h = 0
    · simp [h₁,hz]
    have hle : h₁.natDegree ≤ h.natDegree :=
      natDegree_le_of_dvd (EuclideanDomain.div_dvd_of_dvd hdiv) hz
    omega
  have hβ : J^2 * β = I^2 * α + h₁ := EuclideanDomain.mul_div_cancel' (pow_ne_zero 2 hJ) hdiv'
  have hαd : α.natDegree ≤ 2*J.natDegree := by
    rcases hal with h|h
    · simp [h]
    · exact h.le
  have hβd : β.natDegree < k := by
    by_cases hz : I^2 * α + h₁ = 0
    · have hzero : β = 0 := by simp [β,hz]
      rw [hzero,natDegree_zero]
      omega
    have hd : β.natDegree ≤ (I^2 * α + h₁).natDegree :=
      natDegree_le_of_dvd (EuclideanDomain.div_dvd_of_dvd hdiv') hz
    have h1 := natDegree_add_le (I^2*α) h₁
    have h2 := natDegree_mul_le (p:=I^2) (q:=α)
    rw [natDegree_pow] at h2
    omega
  let u := C g.leadingCoeff
  let v := C g.leadingCoeff⁻¹
  have hvu : v*u = 1 := by
    rw [show v = C g.leadingCoeff⁻¹ from rfl,show u = C g.leadingCoeff from rfl,← C_mul,
      inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg),C_1]
  have hui : (u*I).Monic := by
    change (C g.leadingCoeff * I).leadingCoeff = 1
    rw [leadingCoeff_mul,leadingCoeff_C,← leadingCoeff_mul,hi,hA.leadingCoeff]
  have huj : (u*J).Monic := by
    change (C g.leadingCoeff * J).leadingCoeff = 1
    rw [leadingCoeff_mul,leadingCoeff_C,← leadingCoeff_mul,hj,hB.leadingCoeff]
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  refine along (n:=k) (m:=m) hπ hpr hsq rfl
    (fun b => s^3 * derivative (π * (X^k + b)) + derivative (I^3*J*π*α) = U)
    (fun b => (μ (J^2 * (X^k + b) + α) : ℝ) * (μ (I^2 * (X^k + b) + β) : ℝ)) _
    (by positivity) ?_ ?_
  · intro c d hc
    rw [← hc,add_left_inj,mul_right_inj' (pow_ne_zero 3 hs),mul_add,mul_add,map_add,map_add,add_right_inj]
  · intro c hc
    obtain ⟨hg',hkg⟩ := monicPoly_monic_degree k c
    have hp := block_pair hb hw hW μ hμ hπ hpr hg' hkg hk hkn hvu (natDegree_C _) (natDegree_C _)
      hui huj (by omega) (by omega) (by omega : α.natDegree < k) hβd hβ hh₁ he hU hN hrows hc
    simp_rw [← add_assoc (X^k) (pol k c)]
    exact hp

end
end GoodFibreFq


theorem Conjectures.TwinPrimes.FqChar3ConicGoodFibreBombieriWeil : ((
  ∃ (cBW : ℝ), 0 < cBW ∧
  ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [CharP K 3],
  let q : ℕ := Fintype.card K;
  let poly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => ∑ i : Fin k, Polynomial.C (c i) * Polynomial.X ^ (i : ℕ);
  let monicPoly : ∀ (k : ℕ), (Fin k → K) → Polynomial K :=
    fun k c => Polynomial.X ^ k + poly k c;
  ∀ (mu : Polynomial K → ℤ),
    (∀ f : Polynomial K,
      (f = 0 → mu f = 0) ∧
      (f ≠ 0 →
        (Squarefree f → mu f = (-1 : ℤ) ^ (UniqueFactorizationMonoid.normalizedFactors f).card) ∧
        (¬ Squarefree f → mu f = 0))) →
    ∃ (ABW : ℝ) (n₀ : ℕ), 0 < ABW ∧
      ∀ (n r : ℕ) (h : Polynomial K), n₀ ≤ n →
        (r = n / 10 ^ 42 ∨ r = n / 10 ^ 42 + 1) → ¬(3 ∣ n + r) →
        h ≠ 0 → 100 * h.natDegree ≤ 8 * n →
        let N : ℕ := n + r - 1;
        let m : ℕ := (n - 2 * r + 2) / 3;
        let H : ℕ := n / 10 ^ 42;
        let a : ℕ := n / 3 - 5 * H;
        let b : ℝ := (2 * a : ℝ) - (H : ℝ);
        let isV : Polynomial K → Prop :=
          fun v => (v = 0 ∨ v.natDegree < N) ∧ ∀ i : ℕ, i % 3 = 2 → v.coeff i = 0;
        let isA : Polynomial K → Prop :=
          fun U => isV (U - Polynomial.derivative ((Polynomial.X : Polynomial K) ^ (n + r)));
        let repDegAt : ℕ → Polynomial K → ℕ := fun cap U =>
          ∑ d ∈ Finset.range (cap + 1),
            d * (@Finset.filter (Fin d → K)
              (fun c => Irreducible (monicPoly d c) ∧ (monicPoly d c) ^ 2 ∣ U)
              (Classical.decPred _) Finset.univ).card;
        let bigSimpleDegAt : ℕ → Polynomial K → ℕ := fun cap U =>
          ∑ d ∈ Finset.range (cap + 1),
            if a < d then
              d * (@Finset.filter (Fin d → K)
                (fun c => Irreducible (monicPoly d c) ∧ monicPoly d c ∣ U ∧ ¬((monicPoly d c) ^ 2 ∣ U))
                (Classical.decPred _) Finset.univ).card
            else 0;
        (∀ (π C₀ : Polynomial K),
          π.Monic → π.natDegree = r → Squarefree π →
          Polynomial.derivative (π * h) ≠ 0 → isA C₀ →
          let C₁ : Polynomial K := C₀ + Polynomial.derivative (π * h);
          repDegAt N C₀ ≤ H → repDegAt N C₁ ≤ H →
          (bigSimpleDegAt N C₀ : ℝ) + (bigSimpleDegAt N C₁ : ℝ) ≤ b →
          (∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p ∣ C₀ ∧ ¬(p ^ 2 ∣ C₀) ∧
            (9 : ℝ) / 100 * (n : ℝ) ≤ (p.natDegree : ℝ)) →
          |((q : ℝ) ^ m)⁻¹ * ∑ c ∈ @Finset.filter (Fin n → K)
              (fun c => Polynomial.derivative (π * monicPoly n c) = C₀)
              (Classical.decPred _) Finset.univ,
              (mu (monicPoly n c) : ℝ) * (mu (monicPoly n c + h) : ℝ)|
            ≤ ABW * (q : ℝ) ^ (-cBW * (n : ℝ))) ∧
        (∀ (d : ℕ) (D A₀ π C₀ : Polynomial K),
          D.Monic → D.natDegree = d → Squarefree D → 10 ^ 48 * d ≤ n →
          A₀.Monic → A₀.natDegree = n →
          π.Monic → π.natDegree = r → Squarefree π → IsCoprime π D →
          Polynomial.derivative (π * h) ≠ 0 → isA C₀ →
          let mD : ℕ := (n - 3 * d - 2 * r + 2) / 3;
          let C₁ : Polynomial K := C₀ + Polynomial.derivative (π * h);
          repDegAt N C₀ ≤ H → repDegAt N C₁ ≤ H →
          (bigSimpleDegAt N C₀ : ℝ) + (bigSimpleDegAt N C₁ : ℝ) ≤ b →
          (∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p ∣ C₀ ∧ ¬(p ^ 2 ∣ C₀) ∧
            (9 : ℝ) / 100 * (n : ℝ) ≤ (p.natDegree : ℝ)) →
          |((q : ℝ) ^ mD)⁻¹ * ∑ g ∈ @Finset.filter (Fin (n - d) → K)
              (fun g => Polynomial.derivative (π * (A₀ + D * poly (n - d) g)) = C₀)
              (Classical.decPred _) Finset.univ,
              (mu (A₀ + D * poly (n - d) g) : ℝ) * (mu (A₀ + D * poly (n - d) g + h) : ℝ)|
            ≤ ABW * (q : ℝ) ^ (-cBW * (n : ℝ))) ∧
        (∀ (A B α₀ π R₀ : Polynomial K),
          A.Monic → B.Monic → A.natDegree ≤ Nat.clog q n + 1 → B.natDegree ≤ Nat.clog q n + 1 →
          let g : Polynomial K := EuclideanDomain.gcd A B;
          g ^ 2 ∣ h →
          let A₁ : Polynomial K := A / g;
          let B₁ : Polynomial K := B / g;
          let s : Polynomial K := A₁ * B₁;
          let h₁ : Polynomial K := h / g ^ 2;
          let n' : ℕ := n - 2 * (EuclideanDomain.lcm A B).natDegree;
          let m' : ℕ := (n' - 2 * r + 2) / 3;
          let capR : ℕ := n' + 3 * s.natDegree + r - 1;
          ¬(3 ∣ n' + r) → B₁ ^ 2 ∣ (A₁ ^ 2 * α₀ + h₁) →
          (α₀ = 0 ∨ α₀.natDegree < 2 * B₁.natDegree) →
          let α₁ : Polynomial K := (A₁ ^ 2 * α₀ + h₁) / B₁ ^ 2;
          π.Monic → π.natDegree = r → Squarefree π →
          Polynomial.derivative (π * s * h₁) ≠ 0 →
          R₀ ≠ 0 → R₀.natDegree = capR →
          let R₁ : Polynomial K := R₀ + Polynomial.derivative (π * s * h₁);
          repDegAt capR R₀ ≤ H → repDegAt capR R₁ ≤ H →
          (bigSimpleDegAt capR R₀ : ℝ) + (bigSimpleDegAt capR R₁ : ℝ) ≤ b →
          (∃ p : Polynomial K, p.Monic ∧ Irreducible p ∧ p ∣ R₀ ∧ ¬(p ^ 2 ∣ R₀) ∧
            (9 : ℝ) / 100 * (n : ℝ) ≤ (p.natDegree : ℝ)) →
          |((q : ℝ) ^ m')⁻¹ * ∑ gc ∈ @Finset.filter (Fin n' → K)
              (fun gc =>
                let G := monicPoly n' gc;
                s ^ 3 * Polynomial.derivative (π * G) +
                  Polynomial.derivative (A₁ ^ 3 * B₁ * π * α₀) = R₀)
              (Classical.decPred _) Finset.univ,
              (mu (B₁ ^ 2 * monicPoly n' gc + α₀) : ℝ) *
                (mu (A₁ ^ 2 * monicPoly n' gc + α₁) : ℝ)|
            ≤ ABW * (q : ℝ) ^ (-cBW * (n : ℝ)))
)) := by
  let c := (1:ℝ) / ((2:ℝ)^16 * (10:ℝ)^42)
  refine ⟨c,by unfold c; positivity,?_⟩
  intro K _ _ _ _ q poly monicPoly μ hμ
  refine ⟨(2:ℝ)^14+32,10^95,by positivity,?_⟩
  intro n r h hn hr hk _hh hh N m H a b isV isA repDegAt bigSimpleDegAt
  have budget := GoodFibreFq.mkBudget hn hr
  have hq : 1 < q := GoodFibreFq.field_card (K:=K)
  obtain ⟨hw,hW,hout⟩ := GoodFibreFq.power_rate q n hq hn
  refine ⟨?_,?_,?_⟩
  · intro π U hπ hpr hs he hu V h0 h1 hb hanc
    exact (GoodFibreFq.ordinary budget hw hW μ hμ hπ hpr hs hh he hk hu
      ⟨h0,h1,hb,hanc⟩).trans_eq hout
  · intro d D A π U hD hDd hsD hd hA hAn hπ hpr hs hc he hu mD V h0 h1 hb hanc
    have hle : d ≤ n / 10^42 := by omega
    exact (GoodFibreFq.progression budget hw hW μ hμ hD hDd hsD hle hA hAn hπ hpr hs hc
      hh he hk hu ⟨h0,h1,hb,hanc⟩).trans_eq hout
  · intro A B α π U hA hB ha hb g hg I J s h₁ k m' cap _hk hd ha' β hπ hpr hs he hU hN V h0 h1 hb' hanc
    have hc := GoodFibreFq.large_clog q n hq hn
    have hda := (Nat.mul_le_mul_left 10 ha).trans hc
    have hdb := (Nat.mul_le_mul_left 10 hb).trans hc
    exact (GoodFibreFq.block budget hw hW μ hμ hh A B α π U hA hB hda hdb hg hd ha' hπ hpr hs he
      hU hN ⟨h0,h1,hb',hanc⟩).trans_eq hout
