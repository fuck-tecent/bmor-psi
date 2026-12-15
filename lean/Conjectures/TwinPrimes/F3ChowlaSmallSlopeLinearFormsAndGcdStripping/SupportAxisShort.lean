import Conjectures.TwinPrimes.F3ChowlaSmallSlopeLinearFormsAndGcdStripping.SupportProduct

/- AxisPellet -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l : ℕ} {M L f g p h : R3} {I J : Finset R3}

/-- Only the four witness bands and the two divisibility tests remain.
The first witness is kept away from the determinant, prime by prime. -/
structure FiberWitness (n d e r : ℕ) (M L p f g h : R3) (I J : Finset R3) : Prop where
  left : ∀ P ∈ I, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r
  right : ∀ P ∈ J, 2*P.natDegree ≤ r
  degree₁ : (∏ P ∈ I,P).natDegree = Window.wideA n d e r
  degree₂ : (∏ P ∈ J,P).natDegree = Window.wideV d e r
  dvd₁ : (∏ P ∈ I,P) ∣ W (M*p) f
  dvd₂ : (∏ P ∈ J,P) ∣ W (L*p) g
  cop : IsCoprime (∏ P ∈ I,P) (W (p*(M*L)) h)

def shortGain (m k l : ℕ) := m/(4*l*l)/2^(k+1)

noncomputable def shortCostConst (k l : ℕ) : ℝ := diffConstant l (k+1)+2*k

theorem shortCostConst_pos (k l : ℕ) : 0 < shortCostConst k l := by
  exact add_pos_of_pos_of_nonneg (diffConstant_pos l (k+1)) (by positivity)

theorem shortGain_le {m W : ℕ} (hl : 0 < l) (hm : 2*m ≤ l*W) :
    shortGain m k l ≤ W := by
  obtain ⟨h₁,h₂⟩ := diffFixedExponent hl hm
  exact (Nat.div_le_self _ _).trans (h₁.trans (h₂.trans (Nat.div_le_self _ _)))

theorem axisPellet (H : Window n d e r) (hr : 100 ≤ r)
    (he : M.natDegree = e) (hL : L.natDegree = d) (hi : Irreducible p)
    (hp : p.natDegree = r) (hf : f.natDegree = n-d) (hg : g.natDegree = n-e)
    (hd : M*g-L*f = h) (hz : W (M*p) f ≠ 0) (hy : W (L*p) g ≠ 0)
    (hw : FiberWitness n d e r M L p f g h I J)
    (hdis : ∀ P ∈ FqtPellet.avoid (W (M*p) f) (M*p),
      P ∈ FqtPellet.avoid (W (L*p) g) (L*p) → P.natDegree ≤ r/2)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hm : 2*Window.m n d e r ≤ l*(r/10))
    [Fintype (V3 (Window.m n d e r))]
    (a b : R3 → R3) (χ : AddChar (V3 (Window.m n d e r)) ℂ) :
    ‖∑ w : V3 (Window.m n d e r), χ w * (pelletProduct (W (M*p) f) (M*p) a w.val *
        pelletProduct (W (L*p) g) (L*p) b w.val)‖ *
      3^shortGain (Window.m n d e r) k l ≤ shortCostConst k l * 3^Window.m n d e r := by
  obtain ⟨P,hP,hact,ho,hnd,hlo,hhi⟩ :=
    witness_active H he hi hp hf hd hz I hw.left hw.degree₁ hw.dvd₁ hw.cop
  have h₀ : pelletOne (W (M*p) f) (M*p) (W (L*p) g) (L*p) P Odd :=
    Or.inl ⟨hact,fun hv => hnd ((pelletAvoid_iff hy).mp hv).2.2.1,by rw [ho]; exact odd_one⟩
  obtain ⟨S,T,E,hst,he',hu,hs,hev,hne,hsw,htU,heU,hlarge⟩ :=
    pelletPartition (by omega : r/10 ≤ r/2) h₀ (by omega) (by omega) hdis
  have hdeg : (W (M*p) f).natDegree + (W (L*p) g).natDegree + 2 ≤ 2*n+2*r := by
    have h₁ := W_natDegree_le (M*p) f
    have h₂ := W_natDegree_le (L*p) g
    have h₃ : (M*p).natDegree ≤ e+r := natDegree_mul_le_of_le he.le hp.le
    have h₄ : (L*p).natDegree ≤ d+r := natDegree_mul_le_of_le hL.le hp.le
    have := H.degree_lt
    omega
  refine pelletShort hz hy hst he' hu hs hev hne hsw htU heU (by omega) (by omega)
    (by omega : (W (M*p) f).natDegree + (W (L*p) g).natDegree ≤ k*(r/2))
    hl hm ?_ ?_ a b χ
  · have := H.budget
    unfold Window.m
    omega
  · have ha (Q : R3) (hq : Q ∈ S) : Q.Monic ∧ Irreducible Q ∧
        (Q ∣ W (M*p) f ∨ Q ∣ W (L*p) g) := by
      apply pelletSupport (A := M*p) (C := L*p) hz hy
      rw [← hu]
      exact mem_union_left _ (mem_union_left _ hq)
    have ht := pelletDegree hz hy rfl rfl (fun Q hq => (hw.left Q hq).2.2.2)
      hw.right hw.dvd₁ hw.dvd₂ ha (by omega : P.natDegree ≤ r/2) hlarge
    rw [hw.degree₁,hw.degree₂,H.wide_total.1,H.witness.2.2.1] at ht
    have h := H.rounding
    unfold Window.Δ at ht
    omega

end Chowla02

/- PairInput -/
namespace Chowla02
open Polynomial

/-- The determinant removes the two fixed common factors. The Wronskian
conditions remove the moving prime, and the degree window keeps every
cubic translate in the original monic stratum. -/
theorem pairInput {n d e r : ℕ} {S : Finset R3} {M L p a b x h : R3}
    (H : Window n d e r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e) (hx : x ∈ S)
    (hp : Irreducible p) (hr : p.natDegree = r)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (h₁ : ¬p ∣ W (M*p) (M*x+a)) (h₂ : ¬p ∣ W (L*p) (L*x+b)) :
    IsCoprime (M*x+a) (M*p) ∧ IsCoprime (L*x+b) (L*p) ∧
    (∀ w : V3 (Window.m n d e r), (M*(x+p*w.val^3)+a).Monic ∧
      (M*(x+p*w.val^3)+a).natDegree = (M*x+a).natDegree) ∧
    (∀ w : V3 (Window.m n d e r), (L*(x+p*w.val^3)+b).Monic ∧
      (L*(x+p*w.val^3)+b).natDegree = (L*x+b).natDegree) := by
  have hcop : IsCoprime (L*M) h := by rw [mul_comm]; exact hh
  have hdet : M*b = C (1 : ZMod 3)*L*a+h := by rw [map_one,one_mul,← hab,add_sub_cancel]
  obtain ⟨hM,hL⟩ := arrangement_coprime hcop hdet x
  rw [map_one, one_mul] at hL
  have hc {Q F : R3} (hn : ¬p ∣ W (Q*p) F) : IsCoprime F p := by
    apply IsCoprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    intro hF
    apply hn
    unfold W
    exact dvd_sub ((dvd_mul_left p Q).mul_right _) (hF.mul_left _)
  have hs (w : V3 (Window.m n d e r)) : x+p*w.val^3 ∈ S := by
    obtain ⟨hm,hd⟩ := (hS x).mp hx
    have hlt : (p*w.val^3).degree < x.degree := by
      rw [degree_eq_natDegree hm.ne_zero, hd]
      exact H.shift_degree hr (mem_degreeLT.mp w.property)
    exact (hS _).mpr ⟨hm.add_of_left hlt, (natDegree_add_eq_left_of_degree_lt hlt).trans hd⟩
  obtain ⟨_,dM,_,dL⟩ := hf x hx
  refine ⟨hM.mul_right (hc h₁), hL.mul_right (hc h₂), ?_, ?_⟩
  · intro w
    obtain ⟨hm,hd,_⟩ := hf _ (hs w)
    exact ⟨hm,hd.trans dM.symm⟩
  · intro w
    obtain ⟨_,_,hm,hd⟩ := hf _ (hs w)
    exact ⟨hm,hd.trans dL.symm⟩

end Chowla02

/- SharedUnion -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

/-- The two active supports intersect only at primes of degree at most U. -/
def NoLargeOverlap (M L a b p x : R3) (U : ℕ) : Prop :=
  ∀ P ∈ FqtPellet.avoid (W (M*p) (M*x+a)) (M*p),
    P ∈ FqtPellet.avoid (W (L*p) (L*x+b)) (L*p) → P.natDegree ≤ U

/-- Every large shared prime belongs to the fixed determinant support.
The union bound needs no independence of divisibility events. -/
theorem sharedUnion (S : Finset R3) {N U : ℕ}
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = N) {p M L a b h : R3}
    (he : M*b-L*a=h) (hd : p.natDegree + 3*U ≤ N) (hn : W (p*(M*L)) h ≠ 0) :
    (S.filter fun x => W (M*p) (M*x+a) ≠ 0 ∧ W (L*p) (L*x+b) ≠ 0 ∧
      ¬NoLargeOverlap M L a b p x U).card * 3^U ≤
      (W (p*(M*L)) h).natDegree / (U+1) * S.card := by
  let D := W (p*(M*L)) h
  let T := (FqtPellet.avoid D (M*p)).filter fun P => U+1 ≤ P.natDegree
  let B (P : R3) := S.filter fun x => P ∣ W (M*p) (M*x+a)
  have ht (P : R3) (hp : P ∈ T) :
      P.Monic ∧ Irreducible P ∧ P ∣ D ∧ ¬P ∣ M*p :=
    (pelletAvoid_iff hn).mp (mem_filter.mp hp).1
  have hc : T.card ≤ D.natDegree / (U+1) := by
    have hf : (T.filter fun P => P ∣ D) = T := by
      ext P
      rw [mem_filter]
      exact and_iff_left_of_imp fun hp => (ht P hp).2.2.1
    rw [← hf]
    exact band_prime_card (Nat.succ_pos U) hn
      (fun P hp => ⟨(ht P hp).1,(ht P hp).2.1,(mem_filter.mp hp).2⟩)
  have hb (P : R3) (hp : P ∈ T) : (B P).card * 3^U ≤ S.card := by
    obtain ⟨_,hi,_,ha⟩ := ht P hp
    have hle : U+1 ≤ P.natDegree := (mem_filter.mp hp).2
    simpa only [B, min_eq_left (Nat.le_of_succ_le hle)] using sharedBad S hS a hi ha hd
  have hs : (S.filter fun x => W (M*p) (M*x+a) ≠ 0 ∧ W (L*p) (L*x+b) ≠ 0 ∧
      ¬NoLargeOverlap M L a b p x U) ⊆ T.biUnion B := by
    intro x hx
    obtain ⟨hxs,h₁,h₂,hnot⟩ := mem_filter.mp hx
    by_contra hxb
    apply hnot
    intro P hm hl
    apply le_of_not_gt
    intro hlarge
    obtain ⟨hpm,hpi,hp,ha⟩ := (pelletAvoid_iff h₁).mp hm
    have hq := ((pelletAvoid_iff h₂).mp hl).2.2.1
    have hdet : M*(L*x+b)-L*(M*x+a) = h := by rw [← he]; ring
    have hdvd : P ∣ D := common_support_dvd hdet hp hq
    have hpt : P ∈ T :=
      mem_filter.mpr ⟨(pelletAvoid_iff hn).mpr ⟨hpm,hpi,hdvd,ha⟩,hlarge⟩
    exact hxb (mem_biUnion.mpr ⟨P,hpt,mem_filter.mpr ⟨hxs,hp⟩⟩)
  refine (Nat.mul_le_mul_right _ ((card_le_card hs).trans card_biUnion_le)).trans ?_
  rw [sum_mul]
  refine (sum_le_sum hb).trans ?_
  rw [sum_const,Nat.nsmul_eq_mul]
  exact Nat.mul_le_mul_right _ hc

end Chowla02

/- ShortTransfer -/
namespace Chowla02
open Finset
open scoped Classical

/-- Transfer a saving on the nonzero support of the weight. The exceptional
set for an axis may contain points outside the summation set. -/
theorem shortTransfer {X : Type} (I : Finset X) (S : Finset R3)
    (bad : X → Finset R3) (f g : X → R3 → ℂ) {A B C L : ℝ} {u : ℕ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hc : 0 ≤ C) (hl : 0 ≤ L)
    (hf : ∀ p ∈ I, ∀ x ∈ S, ‖f p x‖ ≤ A) (hg : ∀ p ∈ I, ∀ x ∈ S, ‖g p x‖ ≤ B)
    (he : ∀ p ∈ I, ((bad p).card:ℝ)*3^u ≤ L*S.card)
    (hs : ∀ p ∈ I, ∀ x ∈ S, x ∉ bad p → f p x ≠ 0 → ‖g p x‖*3^u ≤ C*B) :
    (∑ p ∈ I, ∑ x ∈ S, ‖f p x‖*‖g p x‖)*3^u ≤ B*(S.card*(I.card*A*(C+L))) := by
  have hrow (p : X) (hp : p ∈ I) :
      (∑ x ∈ S, ‖f p x‖*‖g p x‖)*3^u ≤ B*(S.card*(A*(C+L))) := by
    have hpoint (x : R3) (hx : x ∈ S) :
        ‖f p x‖*‖g p x‖*3^u ≤ A*(C*B) + (if x ∈ bad p then A*B*3^u else 0) := by
      by_cases h : x ∈ bad p
      · rw [ite_eq_left h]
        exact (mul_le_mul_of_nonneg_right
          (mul_le_mul (hf p hp x hx) (hg p hp x hx) (norm_nonneg _) ha)
          (by positivity)).trans (le_add_of_nonneg_left (by positivity))
      · rw [ite_eq_right h, add_zero, mul_assoc]
        by_cases hz : f p x = 0
        · rw [hz, norm_zero, zero_mul]
          positivity
        exact mul_le_mul (hf p hp x hx) (hs p hp x hx h hz) (by positivity) ha
    let T := S.filter fun x => x ∈ bad p
    have hsub : T ⊆ bad p := fun _ hx => (mem_filter.mp hx).2
    have hcost : (T.card:ℝ)*3^u ≤ L*S.card :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub))
        (by positivity)).trans (he p hp)
    rw [sum_mul]
    refine (sum_le_sum hpoint).trans ?_
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    calc
      _ = S.card*(A*(C*B)) + ((T.card:ℝ)*3^u)*(A*B) := by unfold T; ring
      _ ≤ S.card*(A*(C*B)) + (L*S.card)*(A*B) := by
        exact add_le_add le_rfl (mul_le_mul hcost le_rfl (mul_nonneg ha hb)
          (mul_nonneg hl (Nat.cast_nonneg _)))
      _ = _ := by ring
  rw [sum_mul]
  refine (sum_le_card_nsmul _ _ _ hrow).trans_eq ?_
  rw [nsmul_eq_mul]
  ring

theorem shortSum_trivial (B : Finset R3) (M L a b p x : R3) {mu : R3 → ℤ}
    (hmu : IsMobius3 mu) {ψ : R3 → ℂ} (hu : ∀ u, ‖ψ u‖ = 1) :
    ‖shortSum mu M L a b ψ B p x‖ ≤ (B.card:ℝ) := by
  unfold shortSum
  refine (norm_sum_le _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (1 : ℝ) ?_).trans_eq (by rw [nsmul_eq_mul, mul_one])
  intro z _
  rw [norm_mul, norm_mul, hu, one_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (mu_bound hmu _)).trans (mu_bound hmu _)

end Chowla02

/- AxisShort -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l : ℕ} {M L a b p x h : R3} {S I J : Finset R3}
  {mu : R3 → ℤ} {ψ : R3 → ℂ}

def AxisSigns (M L p : R3) : Prop :=
  ((M*p).Monic ∧ ((L*p).Monic ∨ (-(L*p)).Monic)) ∨ ((L*p).Monic ∧ (-(M*p)).Monic)

theorem axisShort (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e) (hx : x ∈ S)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hi : Irreducible p) (hp : p.natDegree = r) (hsign : AxisSigns M L p)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (h₁ : ¬p ∣ W (M*p) (M*x+a)) (h₂ : ¬p ∣ W (L*p) (L*x+b))
    (hw : FiberWitness n d e r M L p (M*x+a) (L*x+b) h I J)
    (hdis : NoLargeOverlap M L a b p x (r/2))
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10)) :
    ‖shortSum mu M L a b ψ (basisBox (Window.m n d e r)) p x‖ *
      3^shortGain (Window.m n d e r) k l ≤
        shortCostConst k l * (basisBox (Window.m n d e r)).card := by
  let m := Window.m n d e r
  let _ := boxFintype (Window.m n d e r)
  obtain ⟨hc,he',hf₁,hf₂⟩ := pairInput H hS hx hi hp hab hh hf h₁ h₂
  have hz : W (M*p) (M*x+a) ≠ 0 := fun hz => h₁ (hz.symm ▸ dvd_zero _)
  have hy : W (L*p) (L*x+b) ≠ 0 := fun hy => h₂ (hy.symm ▸ dvd_zero _)
  have hex : ∃ (z : ℂ) (χ : AddChar (V3 m) ℂ) (c d' : R3 → R3), ‖z‖ ≤ 1 ∧ ∀ w : V3 m,
      twist (n-d-e) mu M L a b ψ (x+p*w.val^3) = z * (χ w *
        (pelletProduct (W (M*p) (M*x+a)) (M*p) c w.val *
         pelletProduct (W (L*p) (L*x+b)) (L*p) d' w.val)) := by
    rcases hsign with ⟨hm,h|h⟩ | ⟨hl',hm'⟩
    · exact pairFiber hmu _ ψ hψ₀ hψ hu hm h hc he' hz hy hf₁ hf₂
    · exact pairFiberSigned hmu _ ψ hψ₀ hψ hu hm h hc he' hz hy hf₁ hf₂
    · obtain ⟨z,χ,d',c,hz₀,hv⟩ := pairFiberSigned hmu (n-d-e) ψ hψ₀ hψ hu
        hl' hm' he' hc hy hz hf₂ hf₁
      refine ⟨z,χ,c,d',hz₀,fun w => ?_⟩
      have heq : twist (n-d-e) mu M L a b ψ (x+p*w.val^3) =
          twist (n-d-e) mu L M b a ψ (x+p*w.val^3) := by
        unfold twist
        rw [mul_right_comm]
      rw [heq, hv]
      exact congrArg (fun y => z * (χ w * y))
        (mul_comm (pelletProduct (W (L*p) (L*x+b)) (L*p) d' w.val)
          (pelletProduct (W (M*p) (M*x+a)) (M*p) c w.val))
  obtain ⟨z,χ,c,d',hz₀,hval⟩ := hex
  have hdet : M*(L*x+b)-L*(M*x+a) = h := by rw [← hab]; ring
  have hs := axisPellet H hr he hL hi hp (hf x hx).2.1 (hf x hx).2.2.2 hdet
    hz hy hw hdis hk hl hn c d' χ
  rw [← shortSum_norm (n-d-e) mu M L a b hψ hu, basisBox_sum, basisBox_card,
    Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hval]
  rw [← mul_sum, norm_mul]
  exact (mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) hz₀)
    (by positivity)).trans hs

end Chowla02

/- AxisWeighted -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l : ℕ} {M L a b h : R3} {S I : Finset R3}
  {mu : R3 → ℤ} {ψ : R3 → ℂ}

theorem shortDetDegree {p : R3} (H : Window n d e r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hp : p.natDegree = r) (hab : M*b-L*a=h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e) :
    (W (p*(M*L)) h).natDegree ≤ 2*n+2*r := by
  let x := (X : R3)^(n-d-e)
  have hx : x ∈ S := (hS x).mpr ⟨monic_X_pow _, natDegree_X_pow _⟩
  have ht : h = M*(L*x+b)-L*(M*x+a) := by rw [← hab]; ring
  have hn : h.natDegree ≤ n := by
    rw [ht]
    refine (natDegree_sub_le _ _).trans ?_
    have := H.degree_lt
    apply max_le
    · exact (natDegree_mul_le_of_le he.le (hf x hx).2.2.2.le).trans (by omega)
    · exact (natDegree_mul_le_of_le hL.le (hf x hx).2.1.le).trans (by omega)
  have := H.degree_lt
  exact (axis_det_degree p M L h).trans (by omega)

/-- Transfer the original additive twists on all axes. The weight may be
complex, provided its nonzero support has the stated witnesses. -/
theorem axisWeighted (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10))
    (f : R3 → R3 → ℂ) {A : ℝ} (ha : 0 ≤ A) (hw : ∀ p ∈ I, ∀ x ∈ S, ‖f p x‖ ≤ A)
    (hs : ∀ p ∈ I, ∀ x ∈ S, f p x ≠ 0 →
      ¬p ∣ W (M*p) (M*x+a) ∧ ¬p ∣ W (L*p) (L*x+b) ∧
      ∃ Z Y, FiberWitness n d e r M L p (M*x+a) (L*x+b) h Z Y) :
    (∑ p ∈ I, ∑ x ∈ S, ‖f p x‖ *
      ‖shortSum mu M L a b ψ (basisBox (Window.m n d e r)) p x‖) *
        3^shortGain (Window.m n d e r) k l ≤
    (basisBox (Window.m n d e r)).card * (S.card*(I.card*A*(shortCostConst k l+k))) := by
  let bad (p : R3) := S.filter fun x =>
    W (M*p) (M*x+a) ≠ 0 ∧ W (L*p) (L*x+b) ≠ 0 ∧ ¬NoLargeOverlap M L a b p x (r/2)
  refine shortTransfer I S bad f (shortSum mu M L a b ψ (basisBox (Window.m n d e r)))
    ha (by positivity) (shortCostConst_pos k l).le (by positivity) hw
    (fun p _ x _ => shortSum_trivial _ M L a b p x hmu hu) ?_ ?_
  · intro p hp
    obtain ⟨hir,hpr,_,hph⟩ := hi p hp
    have hb := H.budget
    have hd := sharedUnion S hS hab (by omega : p.natDegree + 3*(r/2) ≤ n-d-e)
      (axis_det_ne_zero hir hph)
    have hc : (W (p*(M*L)) h).natDegree/(r/2+1) ≤ k := by
      have h₀ := (shortDetDegree H hS he hL hpr hab hf).trans hk
      have h₁ := Nat.div_le_div_right (c := r/2+1) (h₀.trans (Nat.mul_le_mul_left k
        (show r/2 ≤ r/2+1 by omega)))
      rwa [Nat.mul_div_cancel _ (by omega : 0 < r/2+1)] at h₁
    have hu' : shortGain (Window.m n d e r) k l ≤ r/2 :=
      (shortGain_le hl hn).trans (by omega)
    have hbound : (bad p).card*3^shortGain (Window.m n d e r) k l ≤ k*S.card :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hu')).trans
        (hd.trans (Nat.mul_le_mul_right _ hc))
    exact_mod_cast hbound
  · intro p hp x hx hbad hfx
    obtain ⟨hir,hpr,hmp,_⟩ := hi p hp
    obtain ⟨h₁,h₂,Z,Y,hw'⟩ := hs p hp x hx hfx
    apply axisShort H hr hS hx hmu hψ₀ hψ hu he hL hir hpr hmp hab hh hf
      h₁ h₂ hw' _ hk hl hn
    by_contra hno
    exact hbad (mem_filter.mpr ⟨hx,fun hz => h₁ (hz.symm ▸ dvd_zero _),
      fun hy => h₂ (hy.symm ▸ dvd_zero _), hno⟩)

end Chowla02

/- AxisMixture -/
namespace Chowla02
open Polynomial Finset
open scoped Classical

variable {n d e r k l t : ℕ} {M L p a b h x : R3} {S I : Finset R3} {J : Finset MonicPair3}
  {c : R3 → MonicPair3 → ℂ} {mu : R3 → ℤ} {ψ : R3 → ℂ}

/-- A restriction on the coefficient support only. No reference to the
averaging variable or to a short sum occurs in this predicate. -/
def ShortBands (n d e r : ℕ) (M L p h : R3) (z : MonicPair3) : Prop :=
  ∃ U V : Finset R3, z.1.val = (∏ P ∈ U,P) ∧ z.2.val = (∏ P ∈ V,P) ∧
    (∀ P ∈ U, P.Monic ∧ Irreducible P ∧ r ≤ 10*P.natDegree ∧ 2*P.natDegree ≤ r) ∧
    (∀ P ∈ V, 2*P.natDegree ≤ r) ∧
    z.1.val.natDegree = Window.wideA n d e r ∧ z.2.val.natDegree = Window.wideV d e r ∧
    IsCoprime z.1.val (W (p*(M*L)) h)

theorem supportShort (hs : ∀ z ∈ J, c p z ≠ 0 → ShortBands n d e r M L p h z)
    (hf : weight M L a b (goodWeight (pairMixture J c)) p x ≠ 0) :
    ¬p ∣ W (M*p) (M*x+a) ∧ ¬p ∣ W (L*p) (L*x+b) ∧
      ∃ Z Y, FiberWitness n d e r M L p (M*x+a) (L*x+b) h Z Y := by
  unfold weight goodWeight at hf
  split at hf
  · exact False.elim (hf rfl)
  next hn =>
    refine ⟨fun h => hn (.inl h),fun h => hn (.inr h),?_⟩
    unfold pairMixture at hf
    obtain ⟨z,hz,hv⟩ := exists_ne_zero_of_sum_ne_zero hf
    obtain ⟨U,V,h₁,h₂,hU,hV,ha,hb,hc⟩ := hs z hz (left_ne_zero_of_mul hv)
    have hw := right_ne_zero_of_mul hv
    unfold witnessWeight at hw
    split at hw
    · rename_i hd
      rw [h₁,h₂] at hd
      rw [h₁] at ha hc
      rw [h₂] at hb
      exact ⟨U,V,hU,hV,ha,hb,hd.1,hd.2,hc⟩
    · exact False.elim (hw rfl)

/-- Only the joint low frequency estimate and numerical size conditions
remain once the coefficients have the indicated support and amplitude. -/
theorem axis_from_bands [Fintype (V3 (n-d-e))] (H : Window n d e r) (hr : 100 ≤ r)
    (hS : ∀ x, x ∈ S ↔ Monic x ∧ x.natDegree = n-d-e)
    (hmu : IsMobius3 mu) (hψ₀ : ψ 0 = 1) (hψ : ∀ u v, ψ (u+v) = ψ u*ψ v)
    (hu : ∀ u, ‖ψ u‖ = 1)
    (he : M.natDegree = e) (hL : L.natDegree = d)
    (hi : ∀ p ∈ I, Irreducible p ∧ p.natDegree = r ∧ AxisSigns M L p ∧ ¬p ∣ M*L*h)
    (hab : M*b-L*a=h) (hh : IsCoprime (M*L) h)
    (hf : ∀ x ∈ S, (M*x+a).Monic ∧ (M*x+a).natDegree = n-d ∧
      (L*x+b).Monic ∧ (L*x+b).natDegree = n-e)
    (hk : 2*n + 2*r ≤ k*(r/2)) (hl : 0 < l) (hn : 2*Window.m n d e r ≤ l*(r/10))
    (hmon : ∀ p ∈ I, p.Monic)
    (ht : 6*t + 3 ≤ r)
    (hs : ∀ p ∈ I, ∀ z ∈ J, c p z ≠ 0 → ShortBands n d e r M L p h z)
    {A α ε : ℝ} (wc : BoxControl n r S I M L a b (pairMixture J c) A)
    (hc : ∑ p ∈ I, ∑ z ∈ J, c p z = 1)
    (hdual : ∀ χ : AddChar (V3 (n-d-e)) ℂ,
      (∃ q : R3, q ≠ 0 ∧ q.natDegree ≤ 6*t ∧ ∀ x : V3 (n-d-e),
        (∃ v : R3, v.degree < dualLength r (Window.m n d e r) t ∧ x.val = q*v) → χ x = 1) →
      ‖∑ p ∈ I, ∑ z ∈ J, c p z * dualRemainder p M L a b z χ‖ ≤ α)
    (hsave : (3 : ℝ)^(12*t+4) * (α + ((2*n/r : ℕ) : ℝ) * A)^2 +
        (3 : ℝ)^(r-t) * (I.card * A^2) ≤ ε^2)
    (hbudget : (I.card:ℝ)*A*(shortCostConst k l+k) ≤ ε*3^shortGain (Window.m n d e r) k l) :
    AxisEstimate (n-d-e) S mu M L a b ψ ε := by
  let B := basisBox (Window.m n d e r)
  have hB : B.Nonempty := card_pos.mp (by unfold B; rw [basisBox_card]; positivity)
  refine axis_estimate_of_mixture H ht hS mu ψ B
    (fun p hp => ⟨hmon p hp,(hi p hp).2.1⟩) hB
    (fun z hz => (basisBox_mem _ _).mp hz) wc hc hdual hsave ?_
  have hw (p : R3) (hp : p ∈ I) (x : R3) (hx : x ∈ S) :
      ‖weight M L a b (goodWeight (pairMixture J c)) p x‖ ≤ A :=
    (goodWeight_le (pairMixture J c) p _ _).trans (wc.amp x hx p hp)
  have hu' := axisWeighted H hr hS hmu hψ₀ hψ hu he hL hi hab hh hf hk hl hn
    (weight M L a b (goodWeight (pairMixture J c))) wc.nonneg hw
    (fun p hp _ _ hfx => supportShort (hs p hp) hfx)
  apply le_of_mul_le_mul_right _ (by positivity :
    (0:ℝ) < 3^shortGain (Window.m n d e r) k l)
  refine hu'.trans ?_
  rw [mul_assoc (B.card:ℝ), mul_assoc (S.card:ℝ) ε]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbudget
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Chowla02

/- Local source credit: Chowla02, Task02AxisShort.lean. The proof text is included here. -/
