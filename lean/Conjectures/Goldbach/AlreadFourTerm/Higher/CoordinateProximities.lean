import Conjectures.Goldbach.AlreadFourTerm.Abc.RankComparison2
import Conjectures.Goldbach.AlreadFourTerm.Abc.WittCoordinates
import Conjectures.Goldbach.AlreadFourTerm.Higher.CharacteristicReduction
import Conjectures.Goldbach.AlreadFourTerm.Higher.DegreeTransfer



/-
Copyright 2026 Levent Alpöge
Copyright 2026 Andrew V. Sutherland (readable edition)
SPDX-License-Identifier: Apache-2.0
Proof by Levent Alpöge, an anonymous collaborator and Claude.
https://github.com/AndrewVSutherland/alpoge-anon-claude
本文件由 project-12 原始证明移植到 v4.36.0，重新组织模块与依赖。
完整许可及原作声明见 AlreadFourTerm.lean。
-/

/- P.M70218 -/
/- WittVector · 用首坐标的弗罗贝尼乌斯幂清分母。乘法使加权次数相加，故对乘积的每一项可统一估计。 -/
section
noncomputable section
namespace Arithmetic.V.v801307
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217

namespace w338814
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}

theorem qMemDep {ι : Type} {ω : ι → ℝ} {x y : ℝ} {A : MatCoeffCarrier K n ι} (h : A ∈ smDep p _ K ω x) (hxy : x ≤ y) :
    A ∈ smDep p _ K ω y := depIffSupp.2 fun a ha => (depIffSupp.1 h a ha).trans hxy

theorem prodMemDep {ι α : Type} {ω : ι → ℝ} (s : Finset α) (A : α → MatCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ i ∈ s, A i ∈ smDep p _ K ω (d i)) : ∏ i ∈ s, A i ∈ smDep p _ K ω (∑ i ∈ s, d i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K ω 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem w300165 {ι : Type} {ω : ι → ℝ} {a : ℕ} {γ : ℝ} (A : Fin a → MatCoeffCarrier K n ι)
    (h : ∀ j, A j ∈ smDep p _ K ω γ) : ∏ j, A j ∈ smDep p _ K ω (a * γ) := by
  have := prodMemDep Finset.univ A (fun _ => γ) fun j _ => h j
  rwa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this

theorem w413573 {ι : Type} {M : Submodule K (MatCoeffCarrier K n ι)} {c c' : ℝ} {x y : MatCoeffCarrier K n ι}
    (hx : x ∈ M * smDep p _ K 1 c) (hy : y ∈ smDep p _ K 1 c') : x * y ∈ M * smDep p _ K 1 (c + c') := by
  induction hx using Submodule.mul_induction_on' with
  | mem_mul_mem m hm d hd =>
    rw [mul_assoc]
    exact Submodule.mul_mem_mul hm (mulDep hd hy)
  | add x _ z _ hx hz =>
    rw [add_mul]
    exact add_mem hx hz

theorem w446490 {ι κ : Type} (r : Pt p κ (MatCoeffCarrier K n ι)) {b k : ℕ} {c c' : ℝ} (hb : b ≤ k) (hc : c ≤ c') :
    sm15 p K n b r * smDep p _ K 1 c ≤ sm15 p K n k r * smDep p _ K 1 c' :=
  mul_le_mul' (Submodule.map_mono (inf_le_inf_left _ fun _ h => qMemDep h (by exact_mod_cast hb)))
    fun _ h => qMemDep h hc

def v412643 {ι : Type} (l : ι) (j : ℕ) (h : j < n) : inrE fun _ : ι => n := ⟨(l, j), h⟩

def w516845 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatCoeffCarrier K n ι :=
  (aevalId p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

def w541857 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem w851645 {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    w541857 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

theorem w465393 {ι : Type} (hn : 0 < n) (l : ι) : w516845 p K n l ∈ smDep p _ K 1 1 := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hu : (aevalId p (fun _ : ι => n) K l).coeff 0 = (X (v412643 l 0 hn) : MatCoeffCarrier K n ι) := dif_pos hn
  rw [w516845, hu, X_pow_eq_monomial]
  refine depIffSupp.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [natBd, v412643, Pi.one_apply, nsmul_eq_mul, Nat.succ_sub_one]
  push_cast
  rw [pow_succ (p : ℝ) m]
  field_simp
  simp

omit [Fact p.Prime] in
theorem w686671 {α β : Type} (a : α) (j : ℕ) :
    pull p K n (Sum.inl : α → α ⊕ β) ((aevalId p (fun _ : α => n) K a).coeff j) =
      (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff j := by
  by_cases h : j < n
  · have e : (aevalId p (fun _ : α => n) K a).coeff j = X (v412643 a j h) := dif_pos h
    rw [e, pull, ev, aeval_X]
    rfl
  · have e : (aevalId p (fun _ : α => n) K a).coeff j = 0 := dif_neg h
    have e' : (aevalId p (fun _ : α ⊕ β => n) K (.inl a)).coeff j = 0 := dif_neg h
    rw [e, e', map_zero]

theorem w108034 {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {a : ℕ} (P R : Fin a → MatCoeffCarrier K n (α ⊕ β)) (g : MatCoeffCarrier K n (α ⊕ β))
    (h : ∀ j, w138053 p K n den num (P j - g * R j)) :
    w138053 p K n den num (∏ j, P j - g ^ a * ∏ j, R j) := by
  intro S _ _ x h0 hrel
  have hj : ∀ j ∈ Finset.univ, ev K _ x (P j) = ev K _ x g * ev K _ x (R j) := fun j _ => by
    have := h j S x h0 hrel
    rwa [map_sub, map_mul, sub_eq_zero] at this
  rw [map_sub, map_mul, map_pow, map_prod, map_prod, Finset.prod_congr rfl hj, Finset.prod_mul_distrib, Fin.prod_const,
    sub_self]

theorem w337314 {α β : Type} {den : MvPolynomial α (WittVector p K)} {num : β → MvPolynomial α (WittVector p K)}
    {Y Z : MatCoeffCarrier K n (α ⊕ β)} (a : ℕ) (h : w138053 p K n den num (Y - Z)) :
    w138053 p K n den num (Y ^ a - Z ^ a) := by
  intro S _ _ x h0 hrel
  have := h S x h0 hrel
  rw [map_sub, sub_eq_zero] at this
  rw [map_sub, map_pow, map_pow, this, sub_self]

theorem w687279 {α β : Type} (u : α) :
    w397321 p K n (β := β) u = pull p K n Sum.inl (w516845 p K n u) := by
  rw [w516845, map_pow, w686671]
  rfl

theorem w664838 {α β : Type} (den : MvPolynomial α (WittVector p K)) :
    w445050 p K n (β := β) den =
      pull p K n Sum.inl ((w092630 p K (aevalId p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1)) := by
  rw [map_pow, w445050]
  congr 1
  have hmapAux : (WittVector.map (pull p K n (Sum.inl : α → α ⊕ β)).toRingHom).comp
      (w092630 p K (aevalId p (fun _ : α => n) K)) = w092630 p K fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a) := by
    rw [w092630, comp_eval₂Hom, w092630]
    congr 1
    · ext c j
      simp [WittVector.map_coeff]
    · funext a
      refine WittVector.ext fun j => ?_
      rw [WittVector.map_coeff]
      exact w686671 a j
  rw [← hmapAux, RingHom.comp_apply, WittVector.map_coeff]
  rfl

variable [CharP K p]

theorem w974630 {α β : Type} (hn : 0 < n) {den : MvPolynomial α (WittVector p K)} {N : ℕ}
    (hden : den.totalDegree ≤ N) : w445050 p K n (β := β) den ∈ smDep p (fun _ : α ⊕ β => n) K 1 N := by
  have key : w445050 p K n (β := β) den =
      ((w541857 p n (MatCoeffCarrier K n (α ⊕ β))).comp (w092630 p K fun a => aevalId p (fun _ : α ⊕ β => n) K (.inl a))) den := rfl
  rw [key, w092630, comp_eval₂Hom, coe_eval₂Hom, eval₂_eq]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hc : ((w541857 p n (MatCoeffCarrier K n (α ⊕ β))).comp (WittVector.map (algebraMap K (MatCoeffCarrier K n (α ⊕ β))))) (den.coeff m) =
      algebraMap K (MatCoeffCarrier K n (α ⊕ β)) ((den.coeff m).coeff 0 ^ p ^ (n - 1)) := by
    rw [RingHom.comp_apply, w851645, WittVector.map_coeff, map_pow]
  rw [hc, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun i => (m i : ℝ) * 1)
    fun i _ => powDep (w465393 (K := K) hn (Sum.inl i : α ⊕ β)) _) ?_)
  have := (le_totalDegree hm).trans hden
  simp only [mul_one]
  exact_mod_cast this

end w338814

set_option maxHeartbeats 60000 in
open w338814 in
theorem w301973 : w266674 := by
  intro hGGIndepHspanHsize n N hn
  refine ⟨(n * N + N + 1) * 1, fun k κ a => ?_⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = a * (N + κ + 2 * k + 1) + 1 := ⟨_, rfl⟩
  have hb1 : 1 ≤ b := by omega
  have hab : ∀ x : ℕ, x ≤ N + κ + 2 * k + 1 → a * x ≤ b := fun x hx =>
    hb ▸ (Nat.mul_le_mul_left a hx).trans (Nat.le_succ _)
  refine ⟨n * (b - 1) + n + a, b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1, ?_⟩
  intro p _ K α β σ _ _ _ _ den num e u τ γ t₀ hden hnum hEq34 hτ hfam
  classical
  obtain ⟨m, P, R, A, h, hPR, listHeightLog, hhom, hY⟩ := hfam
  obtain ⟨w017867, -, -, w345046, -⟩ := hGGIndepHspanHsize p K n
  obtain ⟨T, w458332, cofNorm, hNatDegreeEq_2, w090281⟩ := w017867 α β den num N 1 hn one_pos hden hnum hEq34
  set k' : ℕ := b + n * N * b + (a + n) * N + a * k + (n * N + N + 1) * 1 with hk'
  set D := w445050 p K n (β := β) den with den12
  set H : MatCoeffCarrier K n (α ⊕ β) := grpOver p _ K (rename (fun s => Sum.inl (e s)) h) with w736681
  set sm41 : MatCoeffCarrier K n (α ⊕ β) := w397321 p K n (β := β) u with hxb
  have ht₀ : 0 ≤ t₀ := (hτ (.inl u)).1.trans (hτ (.inl u)).2
  have honeA : ∀ l : α ⊕ β, 0 ≤ (1 : α ⊕ β → ℝ) l ∧ (1 : α ⊕ β → ℝ) l ≤ 1 := fun _ => ⟨zero_le_one, le_rfl⟩
  have hD : D ∈ smDep p (fun _ : α ⊕ β => n) K 1 N := w974630 hn hden
  have hH : H ∈ smDep p (fun _ : α ⊕ β => n) K 1 κ := by
    have h1 := grpDep (p := p) (K := K) (dep := fun _ : α ⊕ β => n) (fun _ => hn) (hhom.rename_isHomogeneous
      (f := fun s => (Sum.inl (e s) : α ⊕ β)))
    exact depIffSupp.2 fun c hc => le_of_eq (depIffSupp2.1 h1 c hc)
  have w085077 : sm41 ∈ smDep p (fun _ : α ⊕ β => n) K 1 1 := w465393 hn (Sum.inl u : α ⊕ β)
  have w848627 : ∀ x : MatCoeffCarrier K n α, x ∈ smDep p _ K 1 (a * k) →
      pull p K n Sum.inl x ∈ smDep p (fun _ : α ⊕ β => n) K 1 (a * k) :=
    fun x hx => (w345046 Sum.inl Sum.inl_injective).1 1 _ x hx
  have w630199 : ∀ x : MatCoeffCarrier K n (α ⊕ β), x ∈ smDep p _ K 1 (a * k) → T x ∈ smDep p _ K 1 k' := fun x hx =>
    qMemDep (hNatDegreeEq_2 1 1 _ x zero_le_one honeA hx) (by
      have h1 : a * k + (n * N + N + 1) * 1 ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith)
  let 𝒳 : Submodule K (MatCoeffCarrier K n (α ⊕ β)) := Submodule.span K (Set.range fun f : Fin a → Fin m => T (∏ j, P (f j)))
  have hgen : ∀ f : Fin a → Fin m, T (∏ j, P (f j)) ∈ 𝒳 := fun f => Submodule.subset_span ⟨f, rfl⟩
  have w163184 : ∀ c : ℕ, maxIdealId p K n ((1 : ℕ) : ℝ) c (rel p K n den num) = sm15 p K n c (rel p K n den num) :=
    fun c => by simp only [maxIdealId, sm15, Nat.cast_one]
  refine ⟨𝒳, ?_, ?_, ?_, h, listHeightLog, hhom, ?_⟩
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact w630199 _ (w300165 _ fun j => (hPR (f j)).2.1)
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨f, rfl⟩
    exact hNatDegreeEq_2 τ t₀ _ _ ht₀ hτ (w300165 _ fun j => (hPR (f j)).1)
  · have gen : ∀ f : Fin a → Fin m, ∃ B ∈ smDep p (fun _ : α ⊕ β => n) K 1 k',
        D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - sm41 ^ a * B) ∈
          sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k' := by
      intro f
      refine ⟨T (∏ j, R (f j)), w630199 _ (w300165 _ fun j => (hPR (f j)).2.2.1), ?_⟩
      have hvan := w108034 (den := den) (num := num) (fun j => P (f j)) (fun j => R (f j)) sm41
        fun j => (hPR (f j)).2.2.2.2
      have hdegAux : ∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j) ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
        refine sub_mem (qMemDep (w300165 _ fun j => (hPR (f j)).2.1) ?_)
          (qMemDep (mulDep (powDep w085077 a) (w300165 _ fun j => (hPR (f j)).2.2.1)) ?_)
        · exact_mod_cast hab k (by omega)
        · have := hab (1 + k) (by omega)
          have h' : ((a * (1 + k) : ℕ) : ℝ) ≤ (b : ℝ) := by exact_mod_cast this
          push_cast at h' ⊢
          linarith [h']
      have hT := w090281 b _ hb1 hdegAux hvan
      rw [w163184] at hT
      have sumCond_5 : T (∏ j, P (f j) - sm41 ^ a * ∏ j, R (f j)) = T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j)) := by
        rw [map_sub, hxb, w687279, ← map_pow, w458332]
      rw [sumCond_5] at hT
      have hmul := w413573 hT (powDep hD (n + a))
      have heq : D ^ (n * (b - 1)) * (T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j))) * D ^ (n + a) =
          D ^ (n * (b - 1) + n + a) * (T (∏ j, P (f j)) - sm41 ^ a * T (∏ j, R (f j))) := by ring
      rw [heq] at hmul
      refine w446490 _ (by rw [hk']; omega) ?_ hmul
      have h1 : b + n * N * b + (a + n) * N ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at h2 ⊢
      linarith
    intro Q hQ
    induction hQ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, rfl⟩ := hx
      exact gen f
    | zero => exact ⟨0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨B₁, hB₁, h₁⟩ := hx
      obtain ⟨B₂, hB₂, h₂⟩ := hy
      refine ⟨B₁ + B₂, add_mem hB₁ hB₂, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (x + y - sm41 ^ a * (B₁ + B₂)) =
          D ^ (n * (b - 1) + n + a) * (x - sm41 ^ a * B₁) + D ^ (n * (b - 1) + n + a) * (y - sm41 ^ a * B₂) := by ring
      rw [e]
      exact add_mem h₁ h₂
    | smul c x _ hx =>
      obtain ⟨B, hB, h₁⟩ := hx
      refine ⟨c • B, Submodule.smul_mem _ c hB, ?_⟩
      have e : D ^ (n * (b - 1) + n + a) * (c • x - sm41 ^ a * (c • B)) =
          c • (D ^ (n * (b - 1) + n + a) * (x - sm41 ^ a * B)) := by
        simp only [Algebra.smul_def]
        ring
      rw [e]
      exact Submodule.smul_mem _ c h₁
  · set Y : MatCoeffCarrier K n (α ⊕ β) := ∑ i, pull p K n Sum.inl (A i) * P i with hAlgebraMapEqAeval
    have w817816 : Y ^ a = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * ∏ j, P (f j) := by
      rw [hAlgebraMapEqAeval, ← Fin.prod_const, Finset.prod_univ_sum (fun _ => Finset.univ)
        (fun _ i => pull p K n Sum.inl (A i) * P i), Fintype.piFinset_univ]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [Finset.prod_mul_distrib, map_prod]
    have hvan : w138053 p K n den num ((D * H) ^ a - Y ^ a) := w337314 a hY
    have hSgEqSm : Y ∈ smDep p (fun _ : α ⊕ β => n) K 1 (k + k) :=
      Submodule.sum_mem _ fun i _ => mulDep ((w345046 Sum.inl Sum.inl_injective).1 1 _ _ (hPR i).2.2.2.1) (hPR i).2.1
    have hdegAux : (D * H) ^ a - Y ^ a ∈ smDep p (fun _ : α ⊕ β => n) K 1 b := by
      refine sub_mem (qMemDep (powDep (mulDep hD hH) a) ?_) (qMemDep (powDep hSgEqSm a) ?_)
      · exact_mod_cast hab (N + κ) (by omega)
      · exact_mod_cast hab (k + k) (by omega)
    have hT := w090281 b _ hb1 hdegAux hvan
    rw [w163184] at hT
    have w795290 : (D * H) ^ a = pull p K n Sum.inl
        (((w092630 p K (aevalId p (fun _ : α => n) K) den).coeff 0 ^ p ^ (n - 1) * grpOver p _ K (rename e h)) ^ a) := by
      rw [map_pow, map_mul, (w345046 Sum.inl Sum.inl_injective).2.2.2.1, rename_rename, ← w664838]
      rfl
    have w846245 : T ((D * H) ^ a) = (D * H) ^ a * D ^ (n * 1) := by
      conv_lhs => rw [← mul_one ((D * H) ^ a), w795290, w458332, cofNorm, ← w795290]
    have hTY : T (Y ^ a) = ∑ f : Fin a → Fin m, pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j)) := by
      rw [w817816, map_sum]
      exact Finset.sum_congr rfl fun f _ => w458332 _ _
    have heq : D ^ (n * (b - 1) + n + a) * H ^ a =
        D ^ (n * (b - 1)) * T ((D * H) ^ a - Y ^ a) +
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) := by
      rw [map_sub, w846245, hTY, mul_sub, Finset.mul_sum]
      have : ∑ f : Fin a → Fin m, D ^ (n * (b - 1)) * (pull p K n Sum.inl (∏ j, A (f j)) * T (∏ j, P (f j))) =
          ∑ f : Fin a → Fin m, T (∏ j, P (f j)) * (D ^ (n * (b - 1)) * pull p K n Sum.inl (∏ j, A (f j))) :=
        Finset.sum_congr rfl fun f _ => by ring
      rw [this]
      ring
    rw [heq]
    refine add_mem ?_ (Submodule.sum_mem _ fun f _ => ?_)
    · refine (mul_le_mul' le_sup_right le_rfl :
        sm15 p K n k' (rel p K n den num) * smDep p _ K 1 k' ≤ (𝒳 ⊔ sm15 p K n k' (rel p K n den num)) * _) ?_
      refine w446490 _ (by rw [hk']; omega) ?_ hT
      have h1 : b + n * N * b ≤ k' := by rw [hk']; omega
      exact_mod_cast h1
    · refine Submodule.mul_mem_mul (le_sup_left (a := 𝒳) (hgen f)) ?_
      refine qMemDep (mulDep (powDep hD _) (w848627 _ (w300165 _ fun j => (hPR (f j)).2.2.2.1))) ?_
      have h1 : n * (b - 1) * N ≤ n * N * b := by
        rw [show n * (b - 1) * N = n * N * (b - 1) by ring]
        exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : n * (b - 1) * N + a * k ≤ k' := by rw [hk']; omega
      have h2 := (Nat.cast_le (α := ℝ)).2 h3
      push_cast at h2 ⊢
      linarith

end Arithmetic.V.v801307
end
end

/- P.M47698 -/
/- MvPolynomialElimInr · 在互不相交的两组变量中分离单项式，追踪支集在代入前后的变化。 -/
section
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation.w316644
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217

section degrees
variable {p : ℕ} {ι : Type} {dep : ι → ℕ} {K : Type} [CommRing K]

theorem w146448 {σ R : Type} [CommSemiring R] {r : R} {a : σ →₀ ℕ}
    (h : a ∈ (C r : MvPolynomial σ R).support) : a = 0 := by
  classical
  rw [mem_support_iff, coeff_C] at h
  split_ifs at h with h'
  · exact h'.symm
  · exact absurd rfl h

theorem w411926 (ω : ι → ℝ) : idlEqP p ω (0 : ProjH dep) = 0 := by
  rw [idlEqP, map_zero]

theorem w731873 (ω : ι → ℝ) (a b : ProjH dep) : idlEqP p ω (a + b) = idlEqP p ω a + idlEqP p ω b := by
  rw [idlEqP, idlEqP, idlEqP, map_add]

theorem w957474 (v : inrE dep) : idlEqP p 1 (Finsupp.single v 1) = natBd p v := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

variable [Fact p.Prime]

theorem w879107 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : 0 ≤ γ) : (C r : psIdl K dep) ∈ smDep p dep K ω γ :=
  depIffSupp.2 fun a ha => by rw [w146448 ha, w411926]; exact hγ

theorem w002418 {ω : ι → ℝ} {γ : ℝ} (r : K) (hγ : γ ≤ 0) : (C r : psIdl K dep) ∈ smDep3 p dep K ω γ :=
  depIffSupp3.2 fun a ha => by rw [w146448 ha, w411926]; exact hγ

theorem depMembership_2 {ω : ι → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) : (1 : psIdl K dep) ∈ smDep p dep K ω γ := by
  rw [← C_1]; exact w879107 1 hγ

theorem w584408 {ω : ι → ℝ} {γ : ℝ} (hγ : γ ≤ 0) : (1 : psIdl K dep) ∈ smDep3 p dep K ω γ := by
  rw [← C_1]; exact w002418 1 hγ

theorem w825008 [Nontrivial K] {γ : ℝ} (v : inrE dep) (h : natBd p v ≤ γ) : (X v : psIdl K dep) ∈ smDep p dep K 1 γ :=
  depIffSupp.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, w957474]; exact h

theorem w912537 [Nontrivial K] {γ : ℝ} (v : inrE dep) (h : γ ≤ natBd p v) : (X v : psIdl K dep) ∈ smDep3 p dep K 1 γ :=
  depIffSupp3.2 fun a ha => by
    rw [support_X, Finset.mem_singleton] at ha
    rw [ha, w957474]; exact h

theorem depBound {ω : ι → ℝ} {γ γ' : ℝ} (h : γ ≤ γ') : smDep p dep K ω γ ≤ smDep p dep K ω γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h

theorem w230931 {ω : ι → ℝ} {γ γ' : ℝ} (h : γ' ≤ γ) : smDep3 p dep K ω γ ≤ smDep3 p dep K ω γ' :=
  fun _ hQ => depIffSupp3.2 fun a ha => h.trans (depIffSupp3.1 hQ a ha)

end degrees

section w109966
variable {S σ : Type} [CommRing S]

theorem w275487 (Φ : WVD.MulSubgroups S) {γ : ℤ} {x : S} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    convert Φ.mul ih hx using 2
    push_cast; ring

theorem w496498 (Φ : WVD.MulSubgroups S) (s : Finset σ) (x : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ v ∈ s, x v ∈ Φ.F (γ v)) : ∏ v ∈ s, x v ^ e v ∈ Φ.F (∑ v ∈ s, (e v : ℤ) * γ v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact Φ.mul (w275487 Φ (h v (Finset.mem_insert_self _ _)) _)
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))

variable {p : ℕ} [Fact p.Prime]

theorem finsuppGtPow {Φ : WVD.MulSubgroups S} {m : ℕ} (s : Finset σ) (z : σ → WittVector p S) (e : σ → ℕ) {γ : ℤ}
    (h : ∀ v ∈ s, WVD.AnalyticAtH Φ γ m (z v)) :
    WVD.AnalyticAtH Φ (((∑ v ∈ s, e v : ℕ) : ℤ) * γ) m (∏ v ∈ s, z v ^ e v) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (WVD.AnalyticAtH.ackMem : WVD.AnalyticAtH Φ 0 m (1 : WittVector p S))
  | insert v s hvAux ih =>
    rw [Finset.prod_insert hvAux, Finset.sum_insert hvAux]
    exact (((h v (Finset.mem_insert_self _ _)).pow (e v)).mul
      (ih fun w hw => h w (Finset.mem_insert_of_mem hw))).ofeqA (by push_cast; ring)

end w109966

section w387973
variable (p : ℕ) {ι : Type} {dep : ι → ℕ} {K A : Type} [CommRing K] [CommRing A] [Algebra K A]

def w937069 (M : ℝ → Submodule K A) : AddSubgroup (psIdl A dep) := {
  carrier := {P | ∀ J, P.coeff J ∈ M (idlEqP p 1 J)}, add_mem' {a b} ha hb J := by simpa using add_mem (ha J) (hb J)
  zero_mem' J := by simp
  neg_mem' {a} ha J := by simpa using neg_mem (ha J) }

variable {p}

theorem w741777 {M : ℝ → Submodule K A} {P : psIdl A dep} :
    P ∈ w937069 p M ↔ ∀ J, P.coeff J ∈ M (idlEqP p 1 J) := Iff.rfl

variable (p dep)

def w739323 (M : ℤ → ℝ → Submodule K A) (one : (1 : A) ∈ M 0 0)
    (mul : ∀ γ δ s t, M γ s * M δ t ≤ M (γ + δ) (s + t)) : WVD.MulSubgroups (psIdl A dep) where
  F γ := w937069 p (M γ)
  one := w741777.2 fun J => by
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, w411926]; exact one
    · exact zero_mem _
  mul {γ δ a b} ha hb := w741777.2 fun J => by
    classical
    rw [coeff_mul]
    refine sum_mem fun x hx => ?_
    have hJA : idlEqP p 1 x.1 + idlEqP p 1 x.2 = idlEqP p 1 J := by
      rw [← w731873, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
    have := mul γ δ _ _ (Submodule.mul_mem_mul (w741777.1 ha x.1) (w741777.1 hb x.2))
    rwa [hJA] at this

end w387973

section outPr
variable {p : ℕ} {K : Type} [Field K] {n : ℕ} {ι κ : Type}

variable (p n) in
def w609583 : ℝ := (p : ℝ) / (p : ℝ) ^ n

theorem w050076 : 0 ≤ w609583 p n := by
  unfold w609583; positivity

theorem w870435 (v : inrE fun _ : ι => n) : natBd p v = (p : ℝ) ^ v.1.2 * w609583 p n := by
  simp only [natBd, w609583]; ring

variable (p K n ι) in
def w103404 (γ : ℤ) (s : ℝ) : Submodule K (MatCoeffCarrier K n ι) := if (γ : ℝ) * w609583 p n ≤ s then ⊤ else ⊥

theorem w228216 {γ : ℤ} {s : ℝ} {x : MatCoeffCarrier K n ι} (h : (γ : ℝ) * w609583 p n ≤ s) :
    x ∈ w103404 p K n ι γ s := by
  simp [w103404, h]

theorem w051518 {γ : ℤ} {s : ℝ} {x : MatCoeffCarrier K n ι} (hx : x ∈ w103404 p K n ι γ s)
    (h : ¬ (γ : ℝ) * w609583 p n ≤ s) : x = 0 := by
  simpa [w103404, h] using hx

variable (p K n ι) in
def w010720 : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  w739323 p _ (w103404 p K n ι) (w228216 (by simp)) fun γ δ s t => by
    by_cases h1 : (γ : ℝ) * w609583 p n ≤ s
    · by_cases h2 : (δ : ℝ) * w609583 p n ≤ t
      · have h3 : ((γ : ℝ) + δ) * w609583 p n ≤ s + t := by linarith
        simp [w103404, h1, h2, h3]
      · simp [w103404, h2]
    · simp [w103404, h1]

theorem w095031 {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (w010720 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ w103404 p K n ι γ (idlEqP p 1 J) := Iff.rfl

variable [Fact p.Prime]

variable (p K n ι) in
def w354173 : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  w739323 p _ (fun γ s => smDep p (fun _ : ι => n) K 1 (γ * w609583 p n - s)) (depMembership_2 (by simp)) fun γ δ s t =>
    Submodule.mul_le.2 fun x hx y hy => by
      have e : ((γ + δ : ℤ) : ℝ) * w609583 p n - (s + t) = (γ * w609583 p n - s) + (δ * w609583 p n - t) := by
        push_cast; ring
      show x * y ∈ smDep p (fun _ : ι => n) K 1 (((γ + δ : ℤ) : ℝ) * w609583 p n - (s + t))
      rw [e]; exact mulDep hx hy

theorem w442088 {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (w354173 p K n ι).F γ ↔ ∀ J, P.coeff J ∈ smDep p (fun _ : ι => n) K 1 (γ * w609583 p n - idlEqP p 1 J) := Iff.rfl

theorem w758169 : Monotone (w354173 p K n ι).F := fun γ δ h _ hP => w442088.2 fun J => by
  have h' : (γ : ℝ) ≤ δ := by exact_mod_cast h
  refine depBound ?_ (w442088.1 hP J)
  nlinarith [w050076 (p := p) (n := n)]

variable (K) in
def w985604 (r : Pt p κ (MatCoeffCarrier K n ι)) (lo hi e : ℝ) : Submodule K (MatCoeffCarrier K n ι) :=
  (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map (ev K (fun _ : κ => n) r).toLinearMap *
    smDep p (fun _ : ι => n) K 1 e

variable {r : Pt p κ (MatCoeffCarrier K n ι)}

theorem w171906 {lo₁ hi₁ e₁ lo₂ hi₂ e₂ lo hi e : ℝ} (hl : lo₁ + lo₂ = lo) (hh : hi₁ + hi₂ = hi)
    (he : e₁ + e₂ = e) : w985604 K r lo₁ hi₁ e₁ * w985604 K r lo₂ hi₂ e₂ ≤ w985604 K r lo hi e := by
  subst hl hh he
  unfold w985604
  rw [mul_mul_mul_comm]
  have h1 : (smDep3 p (fun _ : κ => n) K 1 lo₁ ⊓ smDep p (fun _ : κ => n) K 1 hi₁).map (ev K (fun _ : κ => n) r).toLinearMap *
      (smDep3 p (fun _ : κ => n) K 1 lo₂ ⊓ smDep p (fun _ : κ => n) K 1 hi₂).map (ev K (fun _ : κ => n) r).toLinearMap ≤
      (smDep3 p (fun _ : κ => n) K 1 (lo₁ + lo₂) ⊓ smDep p (fun _ : κ => n) K 1 (hi₁ + hi₂)).map
        (ev K (fun _ : κ => n) r).toLinearMap := by
    refine Submodule.mul_le.2 fun a ha b hb => ?_
    obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 ha
    obtain ⟨Q', hQ', rfl⟩ := Submodule.mem_map.1 hb
    refine Submodule.mem_map.2 ⟨Q * Q', Submodule.mem_inf.2 ⟨mulDep4 (Submodule.mem_inf.1 hQ).1
      (Submodule.mem_inf.1 hQ').1, mulDep (Submodule.mem_inf.1 hQ).2 (Submodule.mem_inf.1 hQ').2⟩, ?_⟩
    simp
  have h2 : smDep p (fun _ : ι => n) K 1 e₁ * smDep p (fun _ : ι => n) K 1 e₂ ≤ smDep p (fun _ : ι => n) K 1 (e₁ + e₂) :=
    Submodule.mul_le.2 fun a ha b hb => mulDep ha hb
  exact Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (h1 hx) (h2 hy)

theorem w702111 {lo hi e lo' hi' e' : ℝ} (hl : lo' ≤ lo) (hh : hi ≤ hi') (he : e ≤ e') :
    w985604 K r lo hi e ≤ w985604 K r lo' hi' e' :=
  Submodule.mul_le.2 fun _ hx _ hy => Submodule.mul_mem_mul
    (Submodule.map_mono (inf_le_inf (w230931 hl) (depBound hh)) hx) (depBound he hy)

theorem w350621 {lo hi e e' : ℝ} {x y : MatCoeffCarrier K n ι} (hx : x ∈ w985604 K r lo hi e)
    (hy : y ∈ smDep p (fun _ : ι => n) K 1 e') : x * y ∈ w985604 K r lo hi (e + e') := by
  have h := Submodule.mul_mem_mul hx hy
  unfold w985604 at h ⊢
  rw [mul_assoc] at h
  exact (Submodule.mul_le.2 fun u hu w hw => Submodule.mul_mem_mul hu
    ((Submodule.mul_le.2 fun a ha b hb => mulDep ha hb :
      smDep p (fun _ : ι => n) K 1 e * smDep p (fun _ : ι => n) K 1 e' ≤ smDep p (fun _ : ι => n) K 1 (e + e')) hw)) h

theorem w954253 {lo hi e : ℝ} {x : MatCoeffCarrier K n ι} (hl : lo ≤ 0) (hh : 0 ≤ hi)
    (hx : x ∈ smDep p (fun _ : ι => n) K 1 e) : x ∈ w985604 K r lo hi e := by
  have h1 : (1 : MatCoeffCarrier K n ι) ∈ (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨1, Submodule.mem_inf.2 ⟨w584408 hl, depMembership_2 hh⟩, by simp⟩
  have h := Submodule.mul_mem_mul h1 hx
  rw [one_mul] at h
  exact h

variable (K r) in
def w658286 (c : ℝ) : WVD.MulSubgroups (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  w739323 p _ (fun γ s => w985604 K r (γ * w609583 p n - s) (γ * w609583 p n) (c * (γ * w609583 p n) - s))
    (w954253 (by simp) (by simp) (depMembership_2 (by simp))) fun γ δ s t =>
      w171906 (by push_cast; ring) (by push_cast; ring) (by push_cast; ring)

theorem w636084 {c : ℝ} {γ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} :
    P ∈ (w658286 K r c).F γ ↔ ∀ J, P.coeff J ∈
      w985604 K r (γ * w609583 p n - idlEqP p 1 J) (γ * w609583 p n) (c * (γ * w609583 p n) - idlEqP p 1 J) := Iff.rfl

theorem w296156 {c : ℝ} {γ δ : ℤ} {P : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n} (hI : P ∈ (w010720 p K n ι).F γ)
    (hT : P ∈ (w354173 p K n ι).F δ) (hδ : (δ : ℝ) = c * γ) (hγ : 0 ≤ γ) : P ∈ (w658286 K r c).F γ :=
  w636084.2 fun J => by
    by_cases h : (γ : ℝ) * w609583 p n ≤ idlEqP p 1 J
    · refine w954253 (by linarith) (mul_nonneg (by exact_mod_cast hγ) w050076) ?_
      have := w442088.1 hT J
      rwa [hδ, mul_assoc] at this
    · rw [w051518 (w095031.1 hI J) h]; exact zero_mem _

end outPr

section surjectiveEqCoeff
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι κ : Type}

theorem w656950 {α S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (φ : S →+* S')
    (hφ : ∀ a : K, φ (algebraMap K S a) = algebraMap K S' a) (x : α → WittVector p S)
    (P : MvPolynomial α (WittVector p K)) :
    WittVector.map φ (w092630 p K x P) = w092630 p K (fun a => WittVector.map φ (x a)) P := by
  have e : (WittVector.map φ).comp (w092630 p K x) = w092630 p K (fun a => WittVector.map φ (x a)) := by
    refine MvPolynomial.ringHom_ext (fun w => ?_) fun i => ?_
    · ext j
      simp [w092630, WittVector.map_coeff, hφ]
    · simp [w092630]
  exact RingHom.congr_fun e P

theorem w369626 {α S : Type} [CommRing S] [Algebra K S] {x x' : α → WittVector p S} {N : ℕ}
    (h : ∀ a, WittVector.truncate N (x a) = WittVector.truncate N (x' a)) (P : MvPolynomial α (WittVector p K))
    {j : ℕ} (hj : j < N) : (w092630 p K x P).coeff j = (w092630 p K x' P).coeff j := by
  have e : (WittVector.truncate N).comp (w092630 p K x) = (WittVector.truncate N).comp (w092630 p K x') :=
    MvPolynomial.ringHom_ext (fun w => by simp [w092630]) fun i => by simpa [w092630] using h i
  exact DepVec.wittIffCoeff.1 (RingHom.congr_fun e P) j hj

variable (p K n ι) in
def w250085 : Pt p ι (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) :=
  Pt.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) (aevalId p (fun _ : ι => n) K)

variable (p K n ι) in
def w145317 : Pt p ι (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) := w250085 p K n ι + aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι)

theorem w466313 (P : MvPolynomial ι (WittVector p K)) {j : ℕ} (hj : j < n) :
    isRelBind p (fun _ : ι => n) K ((w092630 p K (aevalId p (fun _ : ι => n) K) P).coeff j) =
      (w092630 p K (w145317 p K n ι) P).coeff j := by
  have h1 : isRelBind p (fun _ : ι => n) K ((w092630 p K (aevalId p (fun _ : ι => n) K) P).coeff j) =
      (WittVector.map (ev K (fun _ : ι => n) (w145317 p K n ι) : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)
        (w092630 p K (aevalId p (fun _ : ι => n) K) P)).coeff j := by
    rw [WittVector.map_coeff]; rfl
  rw [h1, w656950 _ (fun a => by simp)]
  exact w369626 (fun l => wittVecE2 (w145317 p K n ι) l) P hj

theorem w719456 (P : MvPolynomial ι (WittVector p K)) :
    w092630 p K (w250085 p K n ι) P =
      WittVector.map (C : MatCoeffCarrier K n ι →+* psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) (w092630 p K (aevalId p (fun _ : ι => n) K) P) :=
  (w656950 _ (fun a => (MvPolynomial.algebraMap_apply a).symm) _ P).symm

theorem w999839 {m : ℕ} (a : WittVector p (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)) :
    WVD.AnalyticAtH (w010720 p K n ι) 0 m a := fun j _ => w095031.2 fun J => w228216 (by
  have := degNonneg (p := p) (ω := 1) (fun _ => zero_le_one) J
  simpa using this)

omit [Fact p.Prime] in
theorem w685343 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (w010720 p K n ι) 1 m (aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine w095031.2 fun J => ?_
  classical
  rw [DepVec.aevalIdL (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · refine w228216 ?_
    rw [← h, w957474, w870435]
    simp [DepVec.elimInrDep4]
  · exact zero_mem _

theorem w236421 (a : K) :
    algebraMap K (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) a ∈ (w354173 p K n ι).F 0 := w442088.2 fun J => by
  classical
  rw [MvPolynomial.algebraMap_apply, coeff_C]
  split_ifs with h
  · rw [← h, w411926, MvPolynomial.algebraMap_eq]; exact w879107 a (by simp)
  · exact zero_mem _

theorem w064278 {m : ℕ} (hm : m < n) (l : ι) : WVD.AnalyticAtH (w354173 p K n ι) 1 m (w250085 p K n ι l) :=
  fun j hj => by
    have hjn : j < n := lt_of_le_of_lt hj hm
    refine w442088.2 fun J => ?_
    classical
    simp only [w250085, Pt.map, WittVector.map_coeff, DepVec.aevalIdL (dep := fun _ : ι => n) hjn]
    rw [coeff_C]
    split_ifs with h
    · rw [← h, w411926, sub_zero]
      refine w825008 _ (le_of_eq ?_)
      rw [w870435]; simp [DepVec.elimInrDep4]
    · exact zero_mem _

theorem w566816 {m : ℕ} (hm : m < n) (l : ι) :
    WVD.AnalyticAtH (w354173 p K n ι) 1 m (aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l) := fun j hj => by
  have hjn : j < n := lt_of_le_of_lt hj hm
  refine w442088.2 fun J => ?_
  classical
  rw [DepVec.aevalIdL (dep := fun _ : ι => n) hjn, coeff_X]
  split_ifs with h
  · rw [← h, w957474, w870435]
    exact depMembership_2 (by simp [DepVec.elimInrDep4])
  · exact zero_mem _

theorem w996832 {m : ℕ} (hm : m < n) (l : ι) : WVD.AnalyticAtH (w354173 p K n ι) 1 m (w145317 p K n ι l) :=
  (w064278 hm l).add (w566816 hm l)

theorem w785610 {m : ℕ} {z : ι → WittVector p (psIdl (MatCoeffCarrier K n ι) fun _ : ι => n)}
    (hz : ∀ l, WVD.AnalyticAtH (w354173 p K n ι) 1 m (z l)) (c : ℕ) (P : MvPolynomial ι (WittVector p K))
    (hP : P.totalDegree ≤ c) : WVD.AnalyticAtH (w354173 p K n ι) c m (w092630 p K z P) := by
  classical
  rw [P.as_sum, map_sum]
  refine WVD.AnalyticAtH.mprA fun a ha => ?_
  rw [w092630, eval₂Hom_monomial]
  have h1 : WVD.AnalyticAtH (w354173 p K n ι) 0 m (WittVector.map (algebraMap K _) (P.coeff a)) :=
    WVD.AnalyticAtH.coeffEqSupp (fun w => w236421 w) (P.coeff a)
  have h2 := finsuppGtPow (m := m) a.support z (fun l => a l) (γ := 1) fun l _ => hz l
  refine (h1.mul h2).mono w758169 ?_
  have h3 : (∑ l ∈ a.support, a l) ≤ c := (le_totalDegree ha).trans hP
  have h4 : ((∑ l ∈ a.support, a l : ℕ) : ℤ) ≤ c := by exact_mod_cast h3
  linarith

theorem w768776 {m : ℕ} (hm : m < n) (P : MvPolynomial ι (WittVector p K)) :
    WVD.AnalyticAtH (w010720 p K n ι) 1 m (w092630 p K (w145317 p K n ι) P - w092630 p K (w250085 p K n ι) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [w092630, eval₂Hom_C, sub_self]; exact WVD.AnalyticAtH.aevalIff
  | add P Q hP hQ => rw [map_add, map_add, add_sub_add_comm]; exact hP.add hQ
  | mul_X P l hP =>
    have e : w092630 p K (w145317 p K n ι) (P * X l) - w092630 p K (w250085 p K n ι) (P * X l) =
        w092630 p K (w145317 p K n ι) P * aevalId p (fun _ : ι => n) (MatCoeffCarrier K n ι) l +
          (w092630 p K (w145317 p K n ι) P - w092630 p K (w250085 p K n ι) P) * w250085 p K n ι l := by
      simp only [map_mul, w092630, eval₂Hom_X', w145317, Pi.add_apply]
      ring
    rw [e]
    exact (((w999839 _).mul (w685343 hm l)).ofeqA (zero_add 1)).add
      ((hP.mul (w999839 _)).ofeqA (add_zero 1))

theorem w417030 {r : Pt p κ (MatCoeffCarrier K n ι)} (i : κ) {j : ℕ} (hj : j < n) {lo hi e : ℝ}
    (hl : lo ≤ (p : ℝ) ^ j * w609583 p n) (hh : (p : ℝ) ^ j * w609583 p n ≤ hi) (he : 0 ≤ e) :
    (r i).coeff j ∈ w985604 K r lo hi e := by
  have h1 : (r i).coeff j ∈ (smDep3 p (fun _ : κ => n) K 1 lo ⊓ smDep p (fun _ : κ => n) K 1 hi).map
      (ev K (fun _ : κ => n) r).toLinearMap :=
    Submodule.mem_map.2 ⟨X (DepVec.elimInrDep4 i j hj), Submodule.mem_inf.2
      ⟨w912537 _ (by rw [w870435]; exact hl), w825008 _ (by rw [w870435]; exact hh)⟩, by
        exact depEqCoeff r _⟩
  have h := Submodule.mul_mem_mul h1 (depMembership_2 (p := p) (dep := fun _ : ι => n) (K := K) (ω := 1) he)
  rw [mul_one] at h
  exact h

theorem w811932 {r : Pt p κ (MatCoeffCarrier K n ι)} {c : ℝ} (hc : 0 ≤ c) (i : κ) {j : ℕ} (hj : j < n) :
    (C ((r i).coeff j) : psIdl (MatCoeffCarrier K n ι) fun _ : ι => n) ∈ (w658286 K r c).F (1 * (p : ℤ) ^ j) :=
  w636084.2 fun J => by
    classical
    rw [coeff_C]
    split_ifs with h
    · rw [← h, w411926, sub_zero, sub_zero]
      exact w417030 i hj (le_of_eq (by push_cast; ring)) (le_of_eq (by push_cast; ring))
        (mul_nonneg hc (mul_nonneg (by positivity) w050076))
    · exact zero_mem _

theorem w492228 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ) (hF : ∀ i, (F i).totalDegree ≤ c)
    (i : κ) {j : ℕ} (hj : j < n) :
    isRelBind p (fun _ : ι => n) K ((w092630 p K (aevalId p (fun _ : ι => n) K) (F i)).coeff j) ∈
      (w658286 K (fun i => w092630 p K (aevalId p (fun _ : ι => n) K) (F i)) c).F ((p : ℤ) ^ j) := by
  have hm : n - 1 < n := by omega
  have hjm : j ≤ n - 1 := by omega
  rw [w466313 _ hj]
  have hT : WVD.AnalyticAtH (w354173 p K n ι) c (n - 1)
      (w092630 p K (w145317 p K n ι) (F i) - w092630 p K (w250085 p K n ι) (F i)) := by
    rw [sub_eq_add_neg]
    exact (w785610 (w996832 hm) c _ (hF i)).add
      (w785610 (w064278 hm) c _ (hF i)).exAlgClos
  have hG : WVD.AnalyticAtH (w658286 K (fun i => w092630 p K (aevalId p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (w092630 p K (w145317 p K n ι) (F i) - w092630 p K (w250085 p K n ι) (F i)) := fun j' hj' =>
    w296156 (w768776 hm (F i) j' hj') (hT j' hj') (by push_cast; ring) (by positivity)
  have hY : WVD.AnalyticAtH (w658286 K (fun i => w092630 p K (aevalId p (fun _ : ι => n) K) (F i)) c) 1 (n - 1)
      (w092630 p K (w250085 p K n ι) (F i)) := fun j' hj' => by
    rw [w719456, WittVector.map_coeff]
    exact w811932 (r := fun i => w092630 p K (aevalId p (fun _ : ι => n) K) (F i)) (Nat.cast_nonneg c) i
      (by omega)
  have h := (hY.add hG) j hjm
  have e : w092630 p K (w250085 p K n ι) (F i) +
      (w092630 p K (w145317 p K n ι) (F i) - w092630 p K (w250085 p K n ι) (F i)) =
      w092630 p K (w145317 p K n ι) (F i) := by abel
  rw [e, one_mul] at h
  exact h

theorem w041150 (F : κ → MvPolynomial ι (WittVector p K)) (c : ℕ) (hF : ∀ i, (F i).totalDegree ≤ c)
    (a : ProjH fun _ : κ => n) :
    isRelBind p (fun _ : ι => n) K
            (ev K (fun _ : κ => n) (fun i => w092630 p K (aevalId p (fun _ : ι => n) K) (F i)) (monomial a 1)) ∈
      (w658286 K (fun i => w092630 p K (aevalId p (fun _ : ι => n) K) (F i)) c).F
        (∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2) := by
  rw [ev, aeval_monomial, map_one, one_mul, map_finsuppProd]
  simp only [map_pow]
  exact w496498 _ a.support _ (fun v => a v) _ fun v _ => w492228 F c hF v.1.1 v.2

omit [Fact p.Prime] in
theorem w862867 (a : ProjH fun _ : κ => n) :
    idlEqP p 1 a = ((∑ v ∈ a.support, (a v : ℤ) * (p : ℤ) ^ v.1.2 : ℤ) : ℝ) * w609583 p n := by
  rw [idlEqP, Finsupp.weight_apply, Finsupp.sum]
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w870435]
  simp only [Pi.one_apply, one_mul, nsmul_eq_mul]
  ring

theorem w445725 [Fintype ι] (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
    (hF : ∀ i, (F i).totalDegree ≤ c) (I : ProjH fun _ : ι => n) (a : ProjH fun _ : κ => n) (addBoundCls : t ≤ idlEqP p 1 a)
    (hak : idlEqP p 1 a ≤ k) {B : MatCoeffCarrier K n ι} (hB : B ∈ smDep p (fun _ : ι => n) K 1 b) :
    D p K I (ev K (fun _ : κ => n) (fun i => w092630 p K (aevalId p (fun _ : ι => n) K) (F i)) (monomial a 1) * B) ∈
      w985604 K (fun i => w092630 p K (aevalId p (fun _ : ι => n) K) (F i)) (t - idlEqP p 1 I) k (b + c * k) := by
  classical
  rw [mulEqHasAntidiagonal]
  refine sum_mem fun x hx => ?_
  have hx' : idlEqP p 1 x.1 + idlEqP p 1 x.2 = idlEqP p 1 I := by
    rw [← w731873, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]
  have h1 := w636084.1 (w041150 F c hF a) x.1
  rw [← w862867] at h1
  have h3 := w350621 h1 (depMem x.2 hB)
  have hx1 : 0 ≤ idlEqP p 1 x.1 := degNonneg (ω := 1) (fun _ => zero_le_one) _
  have hx2 : 0 ≤ idlEqP p 1 x.2 := degNonneg (ω := 1) (fun _ => zero_le_one) _
  have hTotalLePow : (c : ℝ) * idlEqP p 1 a ≤ c * k := mul_le_mul_of_nonneg_left hak (Nat.cast_nonneg c)
  exact w702111 (by linarith) hak (by linarith) h3

end surjectiveEqCoeff

end Arithmetic.submoduleMatrix.ConstSaturation.w316644

namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 w316644

theorem w766870 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), w332132 p K n := by
  intro p _ K _ _ n ι κ _ _ F c k t b I A hF hA
  classical
  refine Submodule.mul_induction_on hA (fun x hx y hy => ?_) fun x y hx hy => ?_
  · obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hx
    rw [Q.as_sum, map_sum, Finset.sum_mul, map_sum]
    refine sum_mem fun a ha => ?_
    have e : monomial a (Q.coeff a) = Q.coeff a • monomial a 1 := by rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_mul_assoc, map_smul]
    exact Submodule.smul_mem _ _ (w445725 F c k t b hF I a
      (depIffSupp3.1 (Submodule.mem_inf.1 hQ).1 a ha) (depIffSupp.1 (Submodule.mem_inf.1 hQ).2 a ha) hy)
  · rw [map_add]; exact add_mem hx hy

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M14226 -/
/- MulMemSpanSingletonMul · 用单元素生成的子模刻画乘法约束，再在常数扩张下保持饱和条件。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation.w664320
open APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217

theorem w630639 {p : ℕ} [Fact p.Prime] {R σ : Type} [CommRing R] [CharP R p] (k : ℕ)
    (Y : MvPolynomial σ R) {J : σ →₀ ℕ} (h : (Y ^ p ^ k).coeff J ≠ 0) : ∃ m, J = p ^ k • m := by
  classical
  rw [Y.as_sum, sum_pow_char_pow] at h
  simp only [monomial_pow, coeff_sum, coeff_monomial] at h
  obtain ⟨m, -, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases e : p ^ k • m = J
  · exact ⟨m, e.symm⟩
  · exact absurd (if_neg e) hm

theorem w764880 {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {M N P Q : Submodule R A}
    (h₁ : M ≤ P) (h₂ : N ≤ Q) : M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ hm _ hn => Submodule.mul_mem_mul (h₁ hm) (h₂ hn)

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {ι : Type}

theorem valNonneg32 (a : ProjH fun _ : ι => n) : 0 ≤ idlEqP p 1 a :=
  degNonneg (fun _ => zero_le_one) a

theorem w612391 (hn : 0 < n) (j : ℕ) :
    (p : ℝ) ^ (n - 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) = (p : ℝ) ^ j := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : ℝ) ^ n = (p : ℝ) ^ (n - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hn]
  rw [e, pow_succ, mul_div_assoc', div_eq_iff (mul_ne_zero (pow_ne_zero _ hp0) hp0)]
  ring

theorem w863894 (hn : 0 < n) {m : ProjH fun _ : ι => n} (hm : m ≠ 0) :
    1 ≤ (p : ℝ) ^ (n - 1) * idlEqP p 1 m := by
  obtain ⟨v, hvAux⟩ : ∃ v, m v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (Finsupp.ext h)
  have hle : Finsupp.single v 1 ≤ m := Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hvAux)
  have hs : idlEqP p 1 (Finsupp.single v 1 : ProjH fun _ : ι => n) = (p : ℝ) ^ (v.1.2 + 1) / (p : ℝ) ^ n := by
    simp [idlEqP, Finsupp.weight_single, natBd]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  rw [← add_tsub_cancel_of_le hle, mLeAdd, hs, mul_add, w612391 hn]
  have h1 : (1 : ℝ) ≤ (p : ℝ) ^ v.1.2 := one_le_pow₀ hp1
  have h2 : 0 ≤ (p : ℝ) ^ (n - 1) * idlEqP p 1 (m - Finsupp.single v 1) :=
    mul_nonneg (pow_nonneg (by linarith) _) (valNonneg32 _)
  linarith

theorem w627578 [CharP K p] (hn : 0 < n) (Z : psIdl K fun _ : ι => n) {J : ProjH fun _ : ι => n}
    (hJA : J ≠ 0) (h : D p K J (Z ^ p ^ (n - 1)) ≠ 0) : 1 ≤ idlEqP p 1 J := by
  rw [pderiv2, map_pow] at h
  obtain ⟨m, rfl⟩ := w630639 (n - 1) _ h
  have hm : m ≠ 0 := by
    rintro rfl
    exact hJA (smul_zero _)
  have e : idlEqP p 1 (p ^ (n - 1) • m) = (p : ℝ) ^ (n - 1) * idlEqP p 1 m := by
    rw [idlEqP, map_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [e]
  exact w863894 hn hm

theorem w539898 {γ γ' : ℝ} (h : γ ≤ γ') :
    smDep p (fun _ : ι => n) K 1 γ ≤ smDep p (fun _ : ι => n) K 1 γ' :=
  fun _ hQ => depIffSupp.2 fun a ha => (depIffSupp.1 hQ a ha).trans h

theorem w887789 {σ : Type} (φ : WittVector p K →+* psIdl K fun _ : ι => n)
    (hφ : ∀ a, φ a ∈ smDep p (fun _ : ι => n) K 1 0) (x : σ → psIdl K fun _ : ι => n) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ l, x l ∈ smDep p (fun _ : ι => n) K 1 δ) (F : MvPolynomial σ (WittVector p K)) :
    eval₂Hom φ x F ∈ smDep p (fun _ : ι => n) K 1 (F.totalDegree * δ) := by
  classical
  have hsum : eval₂Hom φ x F = ∑ s ∈ F.support, eval₂Hom φ x (monomial s (F.coeff s)) := by
    conv_lhs => rw [F.as_sum]
    rw [map_sum]
  rw [hsum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [eval₂Hom_monomial]
  have hprodA : ∀ t : Finset σ, (∏ i ∈ t, x i ^ s i) ∈ smDep p (fun _ : ι => n) K 1 (((∑ i ∈ t, s i : ℕ) : ℝ) * δ) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Finset.sum_empty, Nat.cast_zero, zero_mul]
      simpa using hφ 1
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, Nat.cast_add, add_mul]
      exact mulDep (powDep (hx i) (s i)) ih
  refine w539898 ?_ (mulDep (hφ (F.coeff s)) (hprodA s.support))
  rw [zero_add]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (le_totalDegree hs)) hδ

theorem w905161 [CharP K p] (hn : 0 < n) (F : MvPolynomial ι (WittVector p K)) {c : ℕ}
    (hF : F.totalDegree ≤ c) :
    (w092630 p K (aevalId p (fun _ : ι => n) K) F).coeff 0 ^ p ^ (n - 1) ∈ smDep p (fun _ : ι => n) K 1 c := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hx : ∀ l, WittVector.constantCoeff (aevalId p (fun _ : ι => n) K l) ∈
      smDep p (fun _ : ι => n) K 1 ((p : ℝ) ^ (0 + 1) / (p : ℝ) ^ n) := fun l => by
    refine depIffSupp.2 fun a ha => ?_
    rw [show WittVector.constantCoeff (aevalId p (fun _ : ι => n) K l) = (aevalId p (fun _ : ι => n) K l).coeff 0 from rfl,
      DepVec.aevalIdL (h := hn), support_X, Finset.mem_singleton] at ha
    subst ha
    rw [idlEqP, Finsupp.weight_single]
    simp [natBd, DepVec.elimInrDep4]
  have hφ : ∀ a, (WittVector.constantCoeff.comp (WittVector.map (algebraMap K (psIdl K fun _ : ι => n)))) a ∈
      smDep p (fun _ : ι => n) K 1 0 := fun a => by
    refine depIffSupp.2 fun m hm => ?_
    rw [RingHom.comp_apply, show ∀ y : WittVector p (psIdl K fun _ : ι => n), WittVector.constantCoeff y = y.coeff 0
      from fun _ => rfl, WittVector.map_coeff, MvPolynomial.algebraMap_eq, mem_support_iff, coeff_C] at hm
    split_ifs at hm with h0
    · subst h0
      simp [idlEqP]
    · exact absurd rfl hm
  have hF' := w887789 _ hφ _ (by positivity) hx F
  rw [← comp_eval₂Hom] at hF'
  refine w539898 ?_ (powDep hF' (p ^ (n - 1)))
  rw [Nat.cast_pow, mul_left_comm, w612391 hn 0, pow_zero, mul_one]
  exact_mod_cast hF

variable [Fintype ι] [DecidableEq ι]

theorem w413573 {N : Submodule K (psIdl K fun _ : ι => n)} {x y : psIdl K fun _ : ι => n} {γ δ : ℝ}
    (hx : x ∈ N * smDep p (fun _ : ι => n) K 1 γ) (hy : y ∈ smDep p (fun _ : ι => n) K 1 δ) :
    x * y ∈ N * smDep p (fun _ : ι => n) K 1 (γ + δ) := by
  have h := Submodule.mul_mem_mul hx hy
  rw [mul_assoc] at h
  exact w764880 le_rfl (Submodule.mul_le.2 fun a ha b hb => mulDep ha hb) h

theorem w007184 {s t x : psIdl K fun _ : ι => n} {M : Submodule K (psIdl K fun _ : ι => n)}
    (hx : x ∈ Submodule.span K {s} * M) : t * x ∈ Submodule.span K {t * s} * M := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self t) hx
  rwa [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton] at h

theorem w458750 {y : psIdl K fun _ : ι => n} {γ : ℝ} (hy : y ∈ smDep p (fun _ : ι => n) K 1 γ) :
    y ∈ Submodule.span K {(1 : psIdl K fun _ : ι => n)} * smDep p (fun _ : ι => n) K 1 γ := by
  have h := Submodule.mul_mem_mul (Submodule.mem_span_singleton_self (1 : psIdl K fun _ : ι => n)) hy
  rwa [one_mul] at h

theorem w407040 {s t : psIdl K fun _ : ι => n} {γ δ : ℝ} (ht : t ∈ smDep p (fun _ : ι => n) K 1 δ) :
    Submodule.span K {s * t} * smDep p (fun _ : ι => n) K 1 γ ≤
      Submodule.span K {s} * smDep p (fun _ : ι => n) K 1 (δ + γ) := by
  rw [← Set.singleton_mul_singleton, ← Submodule.span_mul_span, mul_assoc]
  exact w764880 le_rfl (Submodule.mul_le.2 fun a ha b hb =>
    mulDep ((Submodule.span_le.2 (Set.singleton_subset_iff.2 ht)) ha) hb)

variable {g : psIdl K fun _ : ι => n} {c : ℕ}

theorem powMemSubmod_3 (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J) :
    ∀ (N k : ℕ) (I : ProjH fun _ : ι => n), k ≤ N → idlEqP p 1 I < k + 1 →
      D p K I (g ^ N) ∈ Submodule.span K {g ^ (N - k)} * smDep p (fun _ : ι => n) K 1 (c * k) := by
  intro N
  induction N with
  | zero =>
    intro k I hk _
    obtain rfl : k = 0 := by omega
    rw [pow_zero, Nat.cast_zero, mul_zero]
    have h1 : (1 : psIdl K fun _ : ι => n) ∈ smDep p (fun _ : ι => n) K 1 0 := by simpa using powDep hg 0
    exact w458750 (w539898 (sub_le_self _ (valNonneg32 I)) (depMem I h1))
  | succ N ih =>
    intro k I hk hI
    rw [pow_succ', mulEqHasAntidiagonal]
    refine Submodule.sum_mem _ fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
    by_cases h0 : q.1 = 0
    · have h2 : q.2 = I := by rw [← hq, h0, zero_add]
      rw [h0, h2, depEqOne, Module.End.one_apply]
      rcases Nat.lt_or_ge k (N + 1) with hk' | hk'
      · have h3 := w007184     (t := g) (ih k I (by omega) hI)
        rwa [← pow_succ', show N - k + 1 = N + 1 - k by omega] at h3
      · obtain rfl : k = N + 1 := by omega
        rw [Nat.sub_self, pow_zero]
        refine w458750         (w539898 ?_ (mulDep hg (depMem I (powDep hg N))))
        have := valNonneg32        (p := p) I
        push_cast
        nlinarith
    · by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h2 := valNonneg32 (p := p) q.2
        have hk1Aux : 1 ≤ k := by
          have : (0 : ℝ) < k := by linarith
          have : 0 < k := by exact_mod_cast this
          omega
        have hI2 : idlEqP p 1 q.2 < ((k - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hk1Aux, Nat.cast_one]
          linarith
        have h4 := ih (k - 1) q.2 (by omega) hI2
        rw [show N - (k - 1) = N + 1 - k by omega] at h4
        have h5 := w413573 h4 (depMem q.1 hg)
        have hle : (c : ℝ) * ((k - 1 : ℕ) : ℝ) + ((c : ℝ) - idlEqP p 1 q.1) ≤ c * k := by
          rw [Nat.cast_sub hk1Aux, Nat.cast_one]
          linarith [show (c : ℝ) * ((k : ℝ) - 1) = c * k - c by ring]
        rw [mul_comm (D p K q.1 g)]
        exact w764880 le_rfl (w539898 hle) h5

theorem w935292 (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J) (a e : ℕ) (b : ℝ)
    {A : psIdl K fun _ : ι => n} (hA : A ∈ smDep p (fun _ : ι => n) K 1 b) (I : ProjH fun _ : ι => n)
    (hI : idlEqP p 1 I < e) :
    D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * smDep p (fun _ : ι => n) K 1 (b + c * e) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := by
    have h0 : (0 : ℝ) < e := lt_of_le_of_lt (valNonneg32 I) hI
    have : 0 < e := by exact_mod_cast h0
    exact ⟨e - 1, by omega⟩
  rw [mulEqHasAntidiagonal]
  refine Submodule.sum_mem _ fun q hq => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
  have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
  have h0 := valNonneg32 (p := p) q.2
  have hq1Aux : idlEqP p 1 q.1 < k + 1 := by push_cast at hI; linarith
  have h1 := powMemSubmod_3 hg hD (a + (k + 1)) k q.1 (by omega) hq1Aux
  rw [show a + (k + 1) - k = a + 1 by omega, pow_succ] at h1
  have h3 := w413573 (w407040 hg h1) (depMem q.2 hA)
  refine w764880 le_rfl (w539898 ?_) h3
  push_cast
  linarith [show (c : ℝ) * ((k : ℝ) + 1) = c * k + c by ring]

theorem w157381 (hg : g ∈ smDep p (fun _ : ι => n) K 1 c)
    (hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J) (A : psIdl K fun _ : ι => n) :
    ∀ (e : ℕ) (I : ProjH fun _ : ι => n), idlEqP p 1 I < e →
      g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} *
        smDep p (fun _ : ι => n) K 1 (c * e) := by
  intro e
  induction e with
  | zero =>
    intro I hI
    exact absurd hI (not_lt.2 (by rw [Nat.cast_zero]; exact valNonneg32 (p := p) I))
  | succ e ih =>
    intro I hI
    have key := mulEqHasAntidiagonal (p := p) I g A
    have hmem : ((0 : ProjH fun _ : ι => n), I) ∈ Finset.HasAntidiagonal.antidiagonal I :=
      Finset.HasAntidiagonal.mem_antidiagonal.2 (zero_add I)
    rw [← Finset.add_sum_erase _ _ hmem] at key
    dsimp only at key
    rw [depEqOne, Module.End.one_apply] at key
    have hrestA := eq_sub_of_add_eq key.symm
    rw [pow_succ, mul_assoc, hrestA, mul_sub, Finset.mul_sum]
    refine Submodule.sub_mem _ ?_ (Submodule.sum_mem _ fun q hq => ?_)
    · rw [mul_comm (g ^ e)]
      refine Submodule.mul_mem_mul (Submodule.subset_span (show D p K I (g * A) ∈
        {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} from ⟨I, le_rfl, rfl⟩)) (w539898 ?_ (powDep hg e))
      push_cast
      nlinarith
    · obtain ⟨hNeA, hq⟩ := Finset.mem_erase.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
      have hdegAux : idlEqP p 1 I = idlEqP p 1 q.1 + idlEqP p 1 q.2 := by rw [← hq, mLeAdd]
      have h0 : q.1 ≠ 0 := by
        intro h
        apply hNeA
        have h2 : q.2 = I := by rw [← hq, h, zero_add]
        exact Prod.ext h h2
      by_cases hz : D p K q.1 g = 0
      · rw [hz, zero_mul, mul_zero]
        exact Submodule.zero_mem _
      · have h1 := hD q.1 h0 hz
        have h4 := ih q.2 (by push_cast at hI; linarith)
        have h5 : Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 q.2 ∧ x = D p K I' (g * A)} ≤
            Submodule.span K {x | ∃ I', idlEqP p 1 I' ≤ idlEqP p 1 I ∧ x = D p K I' (g * A)} :=
          Submodule.span_mono fun x ⟨I', hI', hx⟩ => ⟨I', by linarith, hx⟩
        rw [show g ^ e * (D p K q.1 g * D p K q.2 A) = (g ^ e * D p K q.2 A) * D p K q.1 g by ring]
        refine w764880 le_rfl (w539898 ?_)
          (w413573 (w764880 h5 le_rfl h4) (depMem q.1 hg))
        push_cast
        linarith [show (c : ℝ) * ((e : ℝ) + 1) = c * e + c by ring]

end
end Arithmetic.submoduleMatrix.ConstSaturation.w664320

open Arithmetic.submoduleMatrix.ConstSaturation.w664320 APF.PPM.WCP in
theorem Arithmetic.submoduleMatrix.ConstSaturation.w399236 : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
    Arithmetic.submoduleMatrix.v542217.w425830 p K n := by
  intro p _ K _ _ n ι _ F c e A I hn hF hI g
  classical
  have hg : g ∈ smDep p (fun _ : ι => n) K 1 c := w905161 hn F hF
  have hD : ∀ J : ProjH fun _ : ι => n, J ≠ 0 → D p K J g ≠ 0 → 1 ≤ idlEqP p 1 J :=
    fun J hJA h => w627578 hn _ hJA h
  refine ⟨?_, fun a b hA => w935292 hg hD a e b hA I hI⟩
  have h := w157381 hg hD A e I hI
  rwa [← Nat.cast_mul] at h
end
end

/- P.M36589 -/
/- Bottom · 将赋值处的条件传给截断 Witt 向量。滤过的最低层控制所需的分母。 -/
section
noncomputable section
namespace Arithmetic.V.v801307.w914032
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.V

variable {p : ℕ} [Fact p.Prime]

def w243271 (p : ℕ) [Fact p.Prime] (n : ℕ) (S : Type) [CommRing S] [CharP S p] : WittVector p S →+* S :=
  (iterateFrobenius S p (n - 1)).comp WittVector.constantCoeff

theorem w519453 {n : ℕ} {S : Type} [CommRing S] [CharP S p] (y : WittVector p S) :
    w243271 p n S y = y.coeff 0 ^ p ^ (n - 1) := rfl

def w516845 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n : ℕ) {ι : Type} (l : ι) : MatCoeffCarrier K n ι :=
  (aevalId p (fun _ : ι => n) K l).coeff 0 ^ p ^ (n - 1)

variable {K : Type} [Field K] {n : ℕ}

def bottomA {ι : Type} (hn : 0 < n) (l : ι) : inrE fun _ : ι => n := ⟨(l, 0), hn⟩

omit [Fact p.Prime] in
theorem aevalEqEqBottom {ι : Type} (hn : 0 < n) (l : ι) :
    (aevalId p (fun _ : ι => n) K l).coeff 0 = X (bottomA hn l) := by
  simp [aevalId, hn, bottomA]

omit [Fact p.Prime] in
theorem w087503 {ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (x : Pt p ι S) (l : ι) :
    ev K _ x ((aevalId p (fun _ : ι => n) K l).coeff 0) = (x l).coeff 0 := by
  rw [aevalEqEqBottom hn]
  exact depEqCoeff (K := K) x _

theorem w117167 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S) (l : ι) :
    ev K _ x (w516845 p K n l) = w243271 p n S (x l) := by
  rw [w516845, map_pow, w087503 hn, w519453]

theorem w190057 {ι : Type} (hn : 0 < n) (ω : ι → ℝ) (l : ι) :
    w516845 p K n l ∈ smDep p (fun _ : ι => n) K ω (ω l) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [w516845, aevalEqEqBottom hn, X_pow_eq_monomial]
  refine depIffSupp.2 fun a ha => le_of_eq ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), idlEqP, Finsupp.weight_apply,
    Finsupp.sum_single_index (by simp)]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn.ne'
  simp only [natBd, bottomA, nsmul_eq_mul, add_tsub_cancel_right, zero_add, pow_one]
  push_cast
  field_simp
  ring

theorem w375483 {ι : Type} (hn : 0 < n) (l : ι) : w516845 p K n l ∈ smDep p (fun _ : ι => n) K 1 1 :=
  w190057 hn 1 l

theorem qMemDep {ι : Type} {ω : ι → ℝ} {a b : ℝ} {A : MatCoeffCarrier K n ι} (h : A ∈ smDep p _ K ω a) (hab : a ≤ b) :
    A ∈ smDep p _ K ω b :=
  depIffSupp.2 fun c hc => (depIffSupp.1 h c hc).trans hab

theorem w744031 {ι : Type} {ω : ι → ℝ} {A : MatCoeffCarrier K n ι} {c t₀ : ℝ} (hω : ∀ l, ω l ≤ t₀)
    (h : A ∈ smDep2 p _ K 1 c) : A ∈ smDep p _ K ω (t₀ * c) := by
  refine SuppWt.qMemDep2 (ω' := fun _ => t₀) hω le_rfl (depIffSupp.2 fun a ha => le_of_eq ?_)
  rw [← depIffSupp2.1 h a ha]
  simp only [idlEqP, Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul, Pi.one_apply]
  exact Finset.sum_congr rfl fun v _ => by ring

theorem prodMemDep {ι α : Type} (s : Finset α) (A : α → MatCoeffCarrier K n ι) (d : α → ℝ)
    (h : ∀ a ∈ s, A a ∈ smDep p _ K 1 (d a)) : ∏ a ∈ s, A a ∈ smDep p _ K 1 (∑ a ∈ s, d a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using powDep (Submodule.zero_mem (smDep p (fun _ : ι => n) K 1 0)) 0
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact mulDep (h a (Finset.mem_insert_self _ _)) (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

theorem w083366 {α ι S : Type} [CommRing S] [Algebra K S] (hn : 0 < n) (e : α → ι) (x : Pt p ι S)
    (F : MvPolynomial α (WittVector p K)) :
    ev K _ x ((w092630 p K (fun a => aevalId p (fun _ : ι => n) K (e a)) F).coeff 0) =
      (w092630 p K (x ∘ e) F).coeff 0 := by
  have h : ((ev K (fun _ : ι => n) x).toRingHom.comp WittVector.constantCoeff).comp
        (w092630 p K (fun a => aevalId p (fun _ : ι => n) K (e a))) =
      WittVector.constantCoeff.comp (w092630 p K (x ∘ e)) := by
    refine ringHom_ext (fun c => ?_) fun a => ?_
    · simp [w092630, WittVector.map_coeff]
    · simp [w092630, w087503 hn]
  exact DFunLike.congr_fun h F

theorem w830735 {γ α S : Type} [CommRing S] [Algebra K S] (c : γ → WittVector p K)
    (x : α → WittVector p S) (F : MvPolynomial (γ ⊕ α) ℤ) :
    w092630 p K x (specialize c F) = w021680 (fun g => WittVector.map (algebraMap K S) (c g)) x F := by
  have h : (w092630 p K x).comp (aeval (Sum.elim (fun g => C (c g)) X) :
        MvPolynomial (γ ⊕ α) ℤ →ₐ[ℤ] MvPolynomial α (WittVector p K)).toRingHom =
      w021680 (fun g => WittVector.map (algebraMap K S) (c g)) x :=
    ringHom_ext (fun r => by simp) fun l => by cases l <;> simp [w092630, w021680]
  exact DFunLike.congr_fun h F

theorem w666800 {ι S : Type} [CommRing S] [Algebra K S] [CharP S p] (hn : 0 < n) (x : Pt p ι S)
    (h : MvPolynomial ι K) : ev K _ x (grpOver p (fun _ : ι => n) K h) = aeval (fun l => w243271 p n S (x l)) h := by
  have : (ev K _ x).comp (grpOver p (fun _ : ι => n) K) = aeval fun l => w243271 p n S (x l) := by
    refine algHom_ext fun l => ?_
    rw [AlgHom.comp_apply, grpOver, aeval_X, aeval_X]
    show ev K _ x (w516845 p K n l) = _
    exact w117167 hn x l
  exact DFunLike.congr_fun this h

theorem w905161 [CharP K p] {α : Type} (hn : 0 < n) (F : MvPolynomial α (WittVector p K)) :
    (w092630 p K (fun a => aevalId p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) ∈
      smDep p (fun _ : α => n) K 1 F.totalDegree := by
  have h : (w092630 p K (fun a => aevalId p (fun _ : α => n) K a) F).coeff 0 ^ p ^ (n - 1) =
      eval₂ ((w243271 p n (MatCoeffCarrier K n α)).comp (WittVector.map (algebraMap K (MatCoeffCarrier K n α))))
        (fun a => w516845 p K n a) F := by
    rw [← w519453, w092630, coe_eval₂Hom, eval₂_comp_left]
    rfl
  rw [h, eval₂_eq]
  refine Submodule.sum_mem _ fun a ha => ?_
  have hc : ((w243271 p n (MatCoeffCarrier K n α)).comp (WittVector.map (algebraMap K (MatCoeffCarrier K n α)))) (F.coeff a) =
      C ((F.coeff a).coeff 0 ^ p ^ (n - 1)) := by
    simp [w519453, WittVector.map_coeff]
  rw [hc, C_mul']
  refine Submodule.smul_mem _ _ (qMemDep (prodMemDep _ _ (fun l => (a l : ℝ) * 1)
    fun l _ => powDep (w375483 hn l) _) ?_)
  simp only [mul_one]
  exact_mod_cast le_totalDegree ha

section Homogenize
variable {σ : Type}

def v089293 (e : ℕ) (h : MvPolynomial σ K) : MvPolynomial (Option σ) K :=
  ∑ a ∈ h.support, monomial (a.mapDomain some + Finsupp.single none (e - a.degree)) (h.coeff a)

theorem w163654 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) {a : σ →₀ ℕ}
    (ha : a ∈ h.support) : a.degree ≤ e := by
  rw [Finsupp.degree_apply]
  exact (le_totalDegree ha).trans he

theorem v786488 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) :
    (v089293 e h).IsHomogeneous e :=
  IsHomogeneous.sum _ _ _ fun a ha => isHomogeneous_monomial _ (by
    have := w163654 he ha
    rw [map_add, Finsupp.degree_mapDomain, Finsupp.degree_single]
    omega)

theorem w631035 {S : Type} [CommRing S] [Algebra K S] {e : ℕ} {h : MvPolynomial σ K}
    (he : h.totalDegree ≤ e) (x : Option σ → S) (t : σ → S) (hx : ∀ l, x (some l) = x none * t l) :
    aeval x (v089293 e h) = x none ^ e * aeval t h := by
  conv_rhs => rw [h.as_sum]
  rw [v089293, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hd := w163654 he ha
  rw [aeval_monomial, aeval_monomial, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_mapDomain_index_inj (Option.some_injective σ), Finsupp.prod_single_index (h := fun i k => x i ^ k) (pow_zero _)]
  simp only [hx, mul_pow]
  rw [Finsupp.prod_mul]
  have hp : (a.prod fun _ k => x none ^ k) = x none ^ a.degree := by
    rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, Finsupp.degree_apply]
  rw [hp]
  calc _ = x none ^ (a.degree + (e - a.degree)) * ((algebraMap K S) (h.coeff a) * a.prod fun l k => t l ^ k) := by
        ring
    _ = _ := by rw [Nat.add_sub_cancel' hd]

theorem w970078 {e : ℕ} {h : MvPolynomial σ K} (he : h.totalDegree ≤ e) (h0 : h ≠ 0) :
    v089293 e h ≠ 0 := by
  intro H
  have := w631035 (S := MvPolynomial σ K) he (fun o => Option.elim o 1 X) X (fun l => by simp)
  simp only [H, map_zero, Option.elim_none, one_pow, one_mul, aeval_X_left_apply] at this
  exact h0 this.symm
end Homogenize

theorem w315789 {α β : Type} {den : MvPolynomial α (WittVector p K)}
    {num : β → MvPolynomial α (WittVector p K)} {A : MatCoeffCarrier K n (α ⊕ β)}
    (h : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra K S] (x : Pt p (α ⊕ β) S),
      (w092630 p K (x ∘ Sum.inl) den).coeff 0 ≠ 0 →
      (∀ l, w092630 p K (x ∘ Sum.inl) den * x (.inr l) = w092630 p K (x ∘ Sum.inl) (num l)) →
      ev K _ x A = 0) :
    w138053 p K n den num A := by
  intro S _ _ x h0 hrel
  let j : S →ₐ[K] AlgebraicClosure S := IsScalarTower.toAlgHom K S (AlgebraicClosure S)
  have hj : Function.Injective j := j.toRingHom.injective
  have hmapAux : ∀ F, w092630 p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) F =
      WittVector.map (j : S →+* AlgebraicClosure S) (w092630 p K (x ∘ Sum.inl) F) := by
    intro F
    have : w092630 p K (Pt.map (j : S →+* AlgebraicClosure S) x ∘ Sum.inl) =
        (WittVector.map (j : S →+* AlgebraicClosure S)).comp (w092630 p K (x ∘ Sum.inl)) := by
      refine ringHom_ext (fun c => ?_) fun a => ?_
      · ext i
        simp [w092630, WittVector.map_coeff]
      · simp [w092630, Pt.map]
    rw [this]
    rfl
  have key := h (AlgebraicClosure S) (Pt.map (j : S →+* AlgebraicClosure S) x)
    (by rw [hmapAux, WittVector.map_coeff]; exact (map_ne_zero_iff _ hj).2 h0)
    (fun l => by rw [hmapAux, hmapAux, ← hrel l, map_mul]; rfl)
  rw [← sfE] at key
  exact hj (by rw [key, map_zero])

theorem w423036 {R : Type} [CommRing R] {u v : R} (h : v * u = 1) (y : R) : u * (v * y) = y := by
  rw [← mul_assoc, mul_comm u v, h, one_mul]

theorem v467074 {S : Type} [Field S] {y : WittVector p S} (hy : IsUnit y) : y.coeff 0 ≠ 0 :=
  (hy.map (WittVector.constantCoeff (p := p) (R := S))).ne_zero

theorem w397572 {σ ν φ : Type} : Function.Injective (LeadInlCarrier.v412643 (σ := σ) (ν := ν) (φ := φ)) := by
  rintro (_ | a) (_ | b) h <;> simp_all [LeadInlCarrier.v412643]

def w618177 {ι ζ φ : Type} (s : Bool) (f : φ) : Option ζ → LeadInlCarrier ι φ ⊕ v834387 ζ φ
  | none => .inl (LeadInlCarrier.v796865 f s)
  | some i => .inr (some (f, s, i))

theorem w698729 {ι ζ φ : Type} (s : Bool) (f : φ) : Function.Injective (w618177 (ι := ι) (ζ := ζ) s f) := by
  rintro (_ | a) (_ | b) h <;> simp_all [w618177]

section SubgroupCoreConditionCondition
variable (p K n) {ι ζ φ : Type} [Fintype φ]

def w600798 (j : Fin 4) (s : Bool) (R' : φ → MatCoeffCarrier K n (Option ζ)) : MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ v834387 ζ φ) :=
  ∑ f, w516845 p K n (.inl (.inr (.inl (f, j)))) * pull p K n (w618177 s f) (R' f)

def w982053 (R' : φ → MatCoeffCarrier K n (Option ζ)) : MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ v834387 ζ φ) :=
  w516845 p K n (.inl (.inr (.inr 1))) * w600798 p K n 2 true R'

def w990461 (R' : φ → MatCoeffCarrier K n (Option ζ)) : MatCoeffCarrier K n (LeadInlCarrier ι φ ⊕ v834387 ζ φ) :=
  w600798 p K n 3 false R' + w516845 p K n (.inr none) * w600798 p K n 2 true R'

def w068763 {γ σ ν : Type} (c' : Option γ → WittVector p K) (cof : MvPolynomial (Option γ ⊕ LeadInlCarrier (σ ⊕ ν) φ) ℤ)
    (A' : MatCoeffCarrier K n (Option σ)) : MatCoeffCarrier K n (LeadInlCarrier (σ ⊕ ν) φ) :=
  (w092630 p K (fun a => aevalId p _ K a) (specialize c' cof)).coeff 0 ^ p ^ (n - 1) *
    pull p K n LeadInlCarrier.v412643 A'
end SubgroupCoreConditionCondition

end Arithmetic.V.v801307.w914032

namespace Arithmetic.V.v801307
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217 Arithmetic.V w914032

open Classical in
theorem w904249 : w550979 := by
  intro hGGIndepHspanHsize bound γ σ ν ζ φ _ _ _ _ 𝒜 n k e den cof num hn hW hP
  obtain ⟨w445246, w627057, -⟩ := bound (Option γ) (LeadInlCarrier (σ ⊕ ν) φ) cof
  refine ⟨n * k + 2 + w445246, fun p _ c' c hc m Q A R h h0 he hEq34 w180920 τ s s' hs hτ k'' hk'' => ?_⟩
  obtain ⟨-, -, -, w275348, w798851⟩ := hGGIndepHspanHsize p (ResGeo.PFC p) n
  choose R' hR' using fun i f => w798851 k (R i f) hn ((w180920 i).2 f).1
  choose A' hA' using fun i => w798851 k (A i) hn (w180920 i).1
  have hk : ((n * k + 2 + w445246 : ℕ) : ℝ) ≤ k'' := by exact_mod_cast hk''
  simp only [Nat.cast_add, Nat.cast_ofNat] at hk
  have inlInr : (0 : ℝ) ≤ w445246 := Nat.cast_nonneg _
  have hnk : (0 : ℝ) ≤ ((n * k : ℕ) : ℝ) := Nat.cast_nonneg _
  have w046004 : ∀ i f b, pull p _ n (w618177 (ι := σ ⊕ ν) b f) (R' i f) ∈
      smDep p (fun _ => n) (ResGeo.PFC p) 1 ((n * k : ℕ) : ℝ) := fun i f b =>
    (w275348 _ (w698729 b f)).1 1 _ _ (by
      rw [Pi.one_comp]; exact SuppWt.qDep (hR' i f).1)
  have w703883 : ∀ i j b, w600798 p (ResGeo.PFC p) n (ι := σ ⊕ ν) j b (R' i) ∈
      smDep p (fun _ => n) (ResGeo.PFC p) 1 (1 + ((n * k : ℕ) : ℝ)) := fun i j b =>
    Submodule.sum_mem _ fun f _ => mulDep (w375483 hn _) (w046004 i f b)
  have w146279 : ∀ i f, pull p _ n (w618177 (ι := σ ⊕ ν) true f) (R' i f) ∈
      smDep p (fun _ => n) (ResGeo.PFC p) τ (s * ((n * k : ℕ) : ℝ)) := fun i f =>
    (w275348 _ (w698729 true f)).1 τ _ _ (w744031 (fun o => by
      cases o with
      | none => exact (hτ f).1
      | some j => exact (hτ f).2.2 j) (hR' i f).1)
  have key : ∀ (S : Type) [Field S] [IsAlgClosed S] [Algebra (ResGeo.PFC p) S]
      (x : Pt p (LeadInlCarrier (σ ⊕ ν) φ ⊕ v834387 ζ φ) S),
      (w092630 p _ (x ∘ Sum.inl) (specialize c' den)).coeff 0 ≠ 0 →
      (∀ l, w092630 p _ (x ∘ Sum.inl) (specialize c' den) * x (.inr l) =
        w092630 p _ (x ∘ Sum.inl) (specialize c' (num l))) →
      (∀ i, ev (ResGeo.PFC p) _ x (w982053 p _ n (R' i) -
        w516845 p _ n (.inl (.inr (.inr 0))) * w990461 p _ n (R' i)) = 0) ∧
      ev (ResGeo.PFC p) _ x (w445050 p _ n (β := v834387 ζ φ) (specialize c' den) *
          grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.v412643 s)) (v089293 e h)) -
        ∑ i, pull p _ n Sum.inl (w068763 p _ n c' cof (A' i)) * w982053 p _ n (R' i)) = 0 := by
    intro S _ _ _ x h0 hrel
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (ResGeo.PFC p) S).injective p
    simp only [w830735] at h0 hrel
    set cS : Option γ → WittVector p S := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c' g) with w234599
    set cc : γ → WittVector p S := fun g => WittVector.map (algebraMap (ResGeo.PFC p) S) (c g) with hcc
    have hden : IsUnit (w021680 cS (x ∘ Sum.inl) den) := WittVector.isUnit_of_coeff_zero_ne_zero _ h0
    obtain ⟨-, hN⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).1 hden
    obtain ⟨w047007, w141814⟩ := hN.exists_left_inv
    have w947729 : w047007 * x (.inl (.inl none)) = 1 := w141814
    set t : σ ⊕ ν → WittVector p S := fun l => w047007 * x (.inl (.inl (some l))) with w467053
    have hMaxEqLeMaxLeft : ∀ g, cS (some g) = cS none * cc g := fun g => by simp only [cS, cc, hc g, map_mul]
    have ht' : ∀ l, x (.inl (.inl (some l))) = x (.inl (.inl none)) * t l := fun l => by
      simp only [t]; linear_combination -(x (.inl (.inl (some l)))) * w947729
    have ht : ∀ l, (x ∘ Sum.inl) (.inl (some l)) = (x ∘ Sum.inl) (.inl none) * t l := ht'
    set Θ : WittVector p S := -w021680 cc t (𝒜.W.coeff 0) with w407176
    have hΘ : w930919 cc t Θ 𝒜.W = 0 := by
      rw [w930919, 𝒜.monic.eq_X_add_C hW]
      simp [w407176]
    obtain ⟨hunit, hidAux, hEval6⟩ := (hP (WittVector p S) cS (x ∘ Sum.inl)).2 cc t Θ hMaxEqLeMaxLeft ht hΘ
    obtain ⟨-, -, hD, hB, hnuImpl, -, -⟩ := hunit.1 hden
    obtain ⟨hz, hE1⟩ := (hEval6 hden (x ∘ Sum.inr)).1 hrel
    simp only [Function.comp_apply] at hz hE1 hidAux hnuImpl
    obtain ⟨w367326, w219030⟩ := hD.exists_left_inv
    have hQ : ∀ i f, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) =
        w243271 p n S (w367326 * w930919 cc t Θ (𝒜.β f)) *
          ev (ResGeo.PFC p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f) := fun i f =>
      ((w180920 i).2 f).2 S t Θ _ _ (v467074 hD) hΘ
        (fun j => w423036 w219030 _) (w423036 w219030 _)
    have w395399 : ∀ f b j, x (.inr (some (f, b, j))) =
        x (.inl (LeadInlCarrier.v796865 f b)) * (w367326 * w930919 cc t Θ (𝒜.z f j)) := fun f b j => by
      linear_combination w367326 * hz f b j - x (.inr (some (f, b, j))) * w219030
    have hValueEqZero_16 : ∀ i f b, ev (ResGeo.PFC p) _ x (pull p _ n (w618177 b f) (R' i f)) =
        w243271 p n S (x (.inl (LeadInlCarrier.v796865 f b))) ^ (n * k) *
          ev (ResGeo.PFC p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f) := fun i f b => by
      rw [(w275348 _ (w698729 b f)).2.2.1 S x]
      exact (hR' i f).2.2 S (x ∘ w618177 b f) _ (v467074 (hnuImpl f b)) (fun j => w395399 f b j)
    have hd : w243271 p n S w367326 * w243271 p n S (w021680 cc t 𝒜.D) = 1 := by
      rw [← map_mul, w219030, map_one]
    have hcoordEach : ∀ i f b, ev (ResGeo.PFC p) _ x (pull p _ n (w618177 b f) (R' i f)) *
        w243271 p n S (w930919 cc t Θ (𝒜.β f)) = w243271 p n S (x (.inl (LeadInlCarrier.v796865 f b))) ^ (n * k) *
          w243271 p n S (w021680 cc t 𝒜.D) * ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) := fun i f b => by
      rw [hValueEqZero_16, hQ i f, map_mul]
      linear_combination -(w243271 p n S (x (.inl (LeadInlCarrier.v796865 f b))) ^ (n * k) *
        w243271 p n S (w930919 cc t Θ (𝒜.β f)) *
        ev (ResGeo.PFC p) _ (fun j => w367326 * w930919 cc t Θ (𝒜.z f j)) (R i f)) * hd
    have hL : ∀ i (j : Fin 4) b, (∑ f, w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
        ev (ResGeo.PFC p) _ x (pull p _ n (w618177 b f) (R' i f))) *
          ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
        w243271 p n S (w604323 (n * k) (x ∘ Sum.inl) (w021680 cc t 𝒜.D) (fun f => w930919 cc t Θ (𝒜.β f)) j b) *
          ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) := fun i j b => by
      simp only [w604323, map_sum, map_mul, map_pow, map_prod, Finset.sum_mul, Function.comp_apply]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f)]
      linear_combination (w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
        ∏ f' ∈ Finset.univ.erase f, w243271 p n S (w930919 cc t Θ (𝒜.β f'))) * hcoordEach i f b
    have hprodA : ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) ≠ 0 :=
      Finset.prod_ne_zero_iff.2 fun f _ => ((hB f).map (w243271 p n S)).ne_zero
    have w152260 := congrArg (w243271 p n S) hE1
    have w303391 := congrArg (w243271 p n S) hidAux
    simp only [map_mul, map_add, map_pow, map_prod] at w152260 w303391
    have w497699 : ∀ i (j : Fin 4) b, ev (ResGeo.PFC p) _ x (w600798 p _ n (ι := σ ⊕ ν) j b (R' i)) =
        ∑ f, w243271 p n S (x (.inl (.inr (.inl (f, j))))) *
          ev (ResGeo.PFC p) _ x (pull p _ n (w618177 b f) (R' i f)) := fun i j b => by
      simp only [w600798, map_sum, map_mul, w117167 hn]
    refine ⟨fun i => ?_, ?_⟩
    · rw [map_sub, map_mul, w982053, w990461, map_mul, map_add, map_mul, w497699, w497699, w117167 hn,
        w117167 hn, w117167 hn]
      refine (mul_left_inj' hprodA).1 ?_
      rw [zero_mul]
      linear_combination w243271 p n S (x (.inl (.inr (.inr 1)))) * hL i 2 true -
        w243271 p n S (x (.inl (.inr (.inr 0)))) * hL i 3 false -
        w243271 p n S (x (.inl (.inr (.inr 0)))) * w243271 p n S (x (.inr none)) * hL i 2 true +
        ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) * w152260
    ·
      have w711256 : ev (ResGeo.PFC p) _ x (w445050 p _ n (β := v834387 ζ φ) (specialize c' den)) =
          w243271 p n S (w021680 cS (x ∘ Sum.inl) den) := by
        rw [w445050, map_pow, w083366 hn Sum.inl, w830735]
        rfl
      have tendsto16 := w666800 (K := ResGeo.PFC p) hn (fun l => t (.inl l)) h
      have w274873 : ev (ResGeo.PFC p) (fun _ : LeadInlCarrier (σ ⊕ ν) φ ⊕ v834387 ζ φ => n) x
          (grpOver p _ _ (rename (fun s => Sum.inl (LeadInlCarrier.v412643 s)) (v089293 e h))) =
          w243271 p n S (x (.inl (.inl none))) ^ e * ∑ i, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) *
            ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) := by
        rw [w666800 hn, aeval_rename, w631035 he _ (fun l => w243271 p n S (t (.inl l))) (fun l => by
          show w243271 p n S (x (.inl (.inl (some (.inl l))))) =
            w243271 p n S (x (.inl (.inl none))) * w243271 p n S (t (.inl l))
          rw [ht', map_mul])]
        rw [← tendsto16, hEq34, map_sum]
        simp only [map_mul]
        rfl
      have hAv : ∀ i, ev (ResGeo.PFC p) _ x (pull p _ n Sum.inl (w068763 p _ n c' cof (A' i))) =
          w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * (w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i)) := fun i => by
        rw [(w275348 _ Sum.inl_injective).2.2.1, w068763, map_mul, map_pow,
          w083366 hn (fun a => a), (w275348 _ w397572).2.2.1, w830735,
          (hA' i).2.2 S ((x ∘ Sum.inl) ∘ LeadInlCarrier.v412643) (fun l => t (.inl l)) (v467074 hN)
            (fun l => ht' (.inl l))]
        rfl
      rw [map_sub, map_mul, w711256, w274873, map_sum]
      simp only [map_mul, hAv, w982053, w117167 hn, w497699]
      refine (mul_left_inj' hprodA).1 ?_
      rw [zero_mul]
      have hs : (∑ i, w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * (w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i)) * (w243271 p n S (x (.inl (.inr (.inr 1)))) *
            ∑ f, w243271 p n S (x (.inl (.inr (.inl (f, 2))))) *
              ev (ResGeo.PFC p) _ x (pull p _ n (w618177 true f) (R' i f)))) *
            ∏ f, w243271 p n S (w930919 cc t Θ (𝒜.β f)) =
          w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
            w243271 p n S (x (.inl (.inr (.inr 1)))) * w243271 p n S (w604323 (n * k) (x ∘ Sum.inl)
              (w021680 cc t 𝒜.D) (fun f => w930919 cc t Θ (𝒜.β f)) 2 true) *
            ∑ i, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) * ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        linear_combination (w243271 p n S (w021680 cS (x ∘ Sum.inl) cof) * w243271 p n S (x (.inl (.inl none))) ^ (n * k) *
          ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) * w243271 p n S (x (.inl (.inr (.inr 1))))) * hL i 2 true
      linear_combination (∑ i, ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (A i) *
        ev (ResGeo.PFC p) _ (fun l => t (.inl l)) (Q i)) * w303391 - hs
  refine ⟨m, fun i => w982053 p _ n (R' i), fun i => w990461 p _ n (R' i),
    fun i => w068763 p _ n c' cof (A' i), v089293 e h, fun i => ⟨?_, ?_, ?_, ?_, ?_⟩,
    w970078 he h0, v786488 he,
    w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).2⟩
  ·
    refine qMemDep (mulDep (w190057 hn τ _) (Submodule.sum_mem _ fun f _ =>
      mulDep (qMemDep (w190057 hn τ _) (hτ f).2.1) (w146279 i f))) (le_of_eq ?_)
    ring
  · exact qMemDep (mulDep (w375483 hn _) (w703883 i 2 true)) (by linarith)
  · exact add_mem (qMemDep (w703883 i 3 false) (by linarith))
      (qMemDep (mulDep (w375483 hn _) (w703883 i 2 true)) (by linarith))
  · refine qMemDep (mulDep (w905161 hn _)
      ((w275348 _ w397572).1 1 _ _ (by rw [Pi.one_comp]; exact SuppWt.qDep (hA' i).1))) ?_
    have := w627057 (WittVector p (ResGeo.PFC p)) c'
    have : ((specialize c' cof).totalDegree : ℝ) ≤ w445246 := by exact_mod_cast this
    linarith
  · exact w315789 fun S _ _ _ x h0 hrel => (key S x h0 hrel).1 i

end Arithmetic.V.v801307
end
end

/- P.M26584 -/
/- LogIdentity · 将绝对值转为对数，按数域次数归一化。正整数的高度在此恰为其对数。 -/
section
noncomputable section
namespace Arithmetic.V.v801307
open MvPolynomial NumberField Module AbcStatement Arithmetic.submoduleMatrix.v542217 Height
open Arithmetic.modularCard (varLocalHeight logDiscr)

namespace w817985

section Height
variable {F : Type} [Field F] [NumberField F]

theorem w570976 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos

theorem w695033 : ((totalWeight F : ℕ) : ℝ) = finrank ℚ F := by
  exact_mod_cast totalWeight_eq_finrank F

theorem w158926 : ht (0 : F) = 0 := by unfold ht; rw [logHeight₁_zero, zero_div]

theorem w658758 : ht (1 : F) = 0 := by unfold ht; rw [logHeight₁_one, zero_div]

theorem w080101 (x y : F) : ht (x + y) ≤ Real.log 2 + ht x + ht y := by
  have hd := w570976 (F := F)
  have h := logHeight₁_add_le x y
  rw [w695033] at h
  unfold ht
  rw [show Real.log 2 = finrank ℚ F * Real.log 2 / finrank ℚ F from
    (mul_div_cancel_left₀ (Real.log 2) hd.ne').symm, ← add_div, ← add_div]
  gcongr

theorem w748277 (x y : F) : ht (x * y) ≤ ht x + ht y := by
  unfold ht
  rw [← add_div]
  gcongr
  exact logHeight₁_mul_le x y

theorem w212495 (x : F) : ht x⁻¹ = ht x := by unfold ht; rw [logHeight₁_inv]

theorem w120988 (x : F) : ht (-x) = ht x := by unfold ht; rw [logHeight₁_neg]

theorem w879351 (x y : F) : ht (x / y) ≤ ht x + ht y := by
  rw [div_eq_mul_inv]
  have h := w748277 x y⁻¹
  rwa [w212495] at h

theorem w644862 (n : ℕ) : ht (n : F) ≤ n * Real.log 2 := by
  induction n with
  | zero => simp only [Nat.cast_zero, zero_mul, w158926, le_refl]
  | succ n ih =>
    push_cast
    have h := w080101 (n : F) 1
    rw [w658758] at h
    linarith

theorem w602686 (a : ℤ) : ht (a : F) ≤ a.natAbs * Real.log 2 := by
  rcases Int.natAbs_eq a with h | h
  · have e : (a : F) = (a.natAbs : F) := by
      conv_lhs => rw [h]
      exact Int.cast_natCast _
    rw [e]
    exact w644862 _
  · have e : (a : F) = -(a.natAbs : F) := by
      conv_lhs => rw [h]
      rw [Int.cast_neg, Int.cast_natCast]
    rw [e, w120988]
    exact w644862 _

end Height

theorem w477509 {V : Type} (P : MvPolynomial V ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (x : V → F) (L : ℝ), 0 ≤ L → (∀ v, ht (x v) ≤ L) →
      ht (eval₂ (Int.castRingHom F) x P) ≤ A * (L + 1) := by
  have diffExp : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.natAbs * Real.log 2, by positivity, fun F _ _ x L hL _ => ?_⟩
    rw [eval₂_C, eq_intCast]
    have h := w602686 (F := F) a
    have h1 : (a.natAbs : ℝ) * Real.log 2 ≤ a.natAbs * Real.log 2 * (L + 1) :=
      le_mul_of_one_le_right (by positivity) (by linarith)
    linarith
  | add p q hp hq =>
    obtain ⟨w119390, w942459, hp⟩ := hp
    obtain ⟨w138673, w511940, hq⟩ := hq
    refine ⟨w119390 + w138673 + Real.log 2, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_add]
    have h := w080101 (eval₂ (Int.castRingHom F) x p) (eval₂ (Int.castRingHom F) x q)
    have h1 := hp F x L hL hx
    have h2 := hq F x L hL hx
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right diffExp (by linarith)
    linear_combination h + h1 + h2 + h3
  | mul_X p v hp =>
    obtain ⟨w119390, w942459, hp⟩ := hp
    refine ⟨w119390 + 1, by positivity, fun F _ _ x L hL hx => ?_⟩
    rw [eval₂_mul, eval₂_X]
    have h := w748277 (eval₂ (Int.castRingHom F) x p) (x v)
    have h1 := hp F x L hL hx
    have h2 := hx v
    linear_combination h + h1 + h2

theorem w012106 {γ ι : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht (w021680 c x P) ≤ A * (L + 1) := by
  obtain ⟨A, hA0Aux, hA⟩ := w477509 P
  refine ⟨A, hA0Aux, fun F _ _ c x L hL hc hx => hA F (Sum.elim c x) L hL ?_⟩
  rintro (g | l)
  exacts [hc g, hx l]

theorem w396905 {γ ι : Type} (P : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : ∃ A : ℝ, 0 ≤ A ∧
    ∀ (F : Type) [Field F] [NumberField F] (c : γ → F) (x : ι → F) (ϑ : F) (L : ℝ), 0 ≤ L → (∀ g, ht (c g) ≤ L) →
      (∀ l, ht (x l) ≤ L) → ht ϑ ≤ L → ht (w930919 c x ϑ P) ≤ A * (L + 1) := by
  have diffExp : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  induction P using Polynomial.induction_on with
  | C a =>
    obtain ⟨A, hA0Aux, hA⟩ := w012106 a
    refine ⟨A, hA0Aux, fun F _ _ c x ϑ L hL hc hx _ => ?_⟩
    unfold w930919
    rw [Polynomial.eval₂_C]
    exact hA F c x L hL hc hx
  | add p q hp hq =>
    obtain ⟨w119390, w942459, hp⟩ := hp
    obtain ⟨w138673, w511940, hq⟩ := hq
    refine ⟨w119390 + w138673 + Real.log 2, by positivity, fun F _ _ c x ϑ L hL hc hx hValuePos_4 => ?_⟩
    have e : w930919 c x ϑ (p + q) = w930919 c x ϑ p + w930919 c x ϑ q := by
      unfold w930919; rw [Polynomial.eval₂_add]
    rw [e]
    have h := w080101 (w930919 c x ϑ p) (w930919 c x ϑ q)
    have h1 := hp F c x ϑ L hL hc hx hValuePos_4
    have h2 := hq F c x ϑ L hL hc hx hValuePos_4
    have h3 : Real.log 2 ≤ Real.log 2 * (L + 1) := le_mul_of_one_le_right diffExp (by linarith)
    linear_combination h + h1 + h2 + h3
  | monomial m a hp =>
    obtain ⟨A, hA0Aux, hA⟩ := hp
    refine ⟨A + 1, by positivity, fun F _ _ c x ϑ L hL hc hx hValuePos_4 => ?_⟩
    have e : w930919 c x ϑ (Polynomial.C a * Polynomial.X ^ (m + 1)) =
        w930919 c x ϑ (Polynomial.C a * Polynomial.X ^ m) * ϑ := by
      unfold w930919
      simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, Polynomial.eval₂_X, pow_succ, mul_assoc]
    rw [e]
    have h := w748277 (w930919 c x ϑ (Polynomial.C a * Polynomial.X ^ m)) ϑ
    have h1 := hA F c x ϑ L hL hc hx hValuePos_4
    linear_combination h + h1 + hValuePos_4

theorem w648566 {γ S : Type} [Fintype γ] [CommSemiring S] {g : MvPolynomial γ S} {a : γ →₀ ℕ}
    (ha : a ∈ g.support) : a.degree ≤ g.totalDegree := by
  have h := le_totalDegree ha
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
  rwa [Finsupp.degree_eq_sum]

theorem w371208 {γ S R : Type} [Fintype γ] [CommSemiring S] [CommRing R] (f : S →+* R)
    (g : MvPolynomial γ S) (D : ℕ) (hD : g.totalDegree ≤ D) (N : R) (x : γ → R) :
    N ^ D * eval₂ f x g = ∑ a ∈ g.support, f (g.coeff a) * N ^ (D - a.degree) * ∏ i, (N * x i) ^ a i := by
  rw [eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hdegAux : a.degree ≤ D := (w648566 ha).trans hD
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  rw [show N ^ D = N ^ (D - a.degree) * N ^ a.degree by rw [← pow_add, Nat.sub_add_cancel hdegAux]]
  ring

theorem w890621 {F γ ι : Type} [Field F] [NumberField F] (c : γ → 𝓞 F) (x : ι → 𝓞 F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    algebraMap (𝓞 F) F (w021680 c x P) = w021680 (fun g => algebraMap (𝓞 F) F (c g)) (fun l => algebraMap (𝓞 F) F (x l)) P := by
  unfold w021680
  simp only [coe_eval₂Hom]
  rw [eval₂_comp_left, Sum.comp_elim]
  congr 1

theorem w062239 {γ F R : Type} [Fintype γ] [Field F] [NumberField F] [CommRing R]
    {I : Ideal (MvPolynomial γ ℤ)} {c : γ → F} (hc : w094771 I c) (N : ℕ) (y : γ → 𝓞 F)
    (hy : ∀ g, algebraMap (𝓞 F) F (y g) = N * c g) (s : 𝓞 F →+* R) (u : R) (hu : s N * u = 1) :
    w094771 I fun g => u * s (y g) := by
  intro P hP
  have h0 : aeval c P = 0 := hc P hP
  set D := P.totalDegree
  have hF := w371208 (Int.castRingHom F) P D le_rfl (N : F) c
  rw [← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom, h0, mul_zero] at hF
  set X : 𝓞 F := ∑ a ∈ P.support, Int.castRingHom (𝓞 F) (P.coeff a) * (N : 𝓞 F) ^ (D - a.degree) * ∏ i, y i ^ a i
    with hX
  have hClBallMem : X = 0 := by
    apply IsFractionRing.injective (𝓞 F) F
    rw [hX, map_zero, hF, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_natCast, map_intCast, eq_intCast, hy]
  have hR := w371208 (Int.castRingHom R) P D le_rfl (s N) fun g => u * s (y g)
  have w324854 : ∑ a ∈ P.support, Int.castRingHom R (P.coeff a) * s N ^ (D - a.degree) * ∏ i, (s N * (u * s (y i))) ^ a i
      = s X := by
    rw [hX, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [map_mul, map_pow, map_prod, map_intCast, eq_intCast, ← mul_assoc, hu, one_mul]
  rw [w324854, hClBallMem, map_zero, ← coe_eval₂Hom, ← algebraMap_int_eq, ← aeval_eq_eval₂Hom] at hR
  have hunit : IsUnit (s N ^ D) := (isUnit_iff_exists_inv.mpr ⟨u, hu⟩).pow D
  exact hunit.mul_right_eq_zero.mp hR

theorem w302894 {σ F : Type} [Fintype σ] [Field F] [NumberField F] (bGt : w291650) {κ : ℕ} {r : ℝ}
    (P : Option σ → 𝓞 F) (N : 𝓞 F) (hN : N ≠ 0) (y : σ → 𝓞 F) (t : σ → F) (hP0 : P none = N)
    (hPs : ∀ l, P (some l) = y l) (hy : ∀ l, algebraMap (𝓞 F) F (y l) = algebraMap (𝓞 F) F N * t l)
    (h : w094033 κ r P) : w739731 κ r t := by
  classical
  obtain ⟨H, hH0, hconstAux, hHc, w189446⟩ := h
  have hdegAux : ∀ a ∈ H.support, a.degree = κ := fun a ha =>
    by_contra fun hNeA => (mem_support_iff.mp ha) (hconstAux.coeff_eq_zero hNeA)
  have hsplit : ∀ a : Option σ →₀ ℕ, a.degree = a none + ∑ l, a.some l := fun a => by
    rw [Finsupp.degree_eq_sum, Fintype.sum_option]
    simp only [Finsupp.some_apply]
  have hinj : ∀ a ∈ H.support, ∀ b ∈ H.support, a.some = b.some → a = b := by
    intro a ha b hb hab
    ext o
    cases o with
    | none =>
      have h1 := hsplit a
      have h2 := hsplit b
      rw [hdegAux a ha, hab] at h1
      rw [hdegAux b hb] at h2
      omega
    | some l => rw [← Finsupp.some_apply, hab, Finsupp.some_apply]
  set H' : MvPolynomial σ F := ∑ a ∈ H.support, monomial a.some (algebraMap (𝓞 F) F (H.coeff a)) with hHAux
  have hcoeff : ∀ b, H'.coeff b = 0 ∨ ∃ a ∈ H.support, H'.coeff b = algebraMap (𝓞 F) F (H.coeff a) := by
    intro b
    rw [hHAux, coeff_sum]
    by_cases hb : ∃ a ∈ H.support, a.some = b
    · obtain ⟨a0, ha0, hab⟩ := hb
      refine Or.inr ⟨a0, ha0, ?_⟩
      rw [Finset.sum_eq_single_of_mem a0 ha0 fun a ha hNeA => ?_]
      · rw [coeff_monomial, ite_eq_left hab]
      · rw [coeff_monomial, ite_eq_right fun h => hNeA (hinj a ha a0 ha0 (h.trans hab.symm))]
    · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
      rw [coeff_monomial, ite_eq_right fun h => hb ⟨a, ha, h⟩]
  obtain ⟨a0, ha0⟩ : ∃ a0, a0 ∈ H.support := by
    obtain ⟨a0, h⟩ := ne_zero_iff.mp hH0
    exact ⟨a0, mem_support_iff.mpr h⟩
  have hr : 0 ≤ r := (((bGt F).2 (H.coeff a0) 0).2.2.2.1).trans (hHc a0)
  refine ⟨H', ?_, ?_, ?_, ?_⟩
  · intro h0
    have hc : H'.coeff a0.some = (0 : MvPolynomial σ F).coeff a0.some := by rw [h0]
    rw [hHAux, coeff_sum, Finset.sum_eq_single_of_mem a0 ha0 fun a ha hNeA => ?_, coeff_monomial, ite_eq_left rfl] at hc
    · exact (mem_support_iff.mp ha0) (IsFractionRing.injective (𝓞 F) F (by rw [hc]; simp))
    · rw [coeff_monomial, ite_eq_right fun h => hNeA (hinj a ha a0 ha0 h)]
  · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => (totalDegree_monomial_le _ _).trans ?_)
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), ← hdegAux a ha, hsplit a]
    simp only [id_eq]
    omega
  · intro b
    rcases hcoeff b with h | ⟨a, _, h⟩
    · rw [h, w817985.w158926]; exact hr
    · rw [h]; exact (((bGt F).2 (H.coeff a) 0).2.2.2.2.2.1).trans (hHc a)
  · have key : algebraMap (𝓞 F) F (eval P H) = algebraMap (𝓞 F) F N ^ κ * eval t H' := by
      rw [eval_eq', map_sum, hHAux, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_mul, map_prod, Fintype.prod_option]
      simp only [map_pow, hP0, hPs, hy, Finsupp.some_apply, mul_pow, Finset.prod_mul_distrib,
        Finset.prod_pow_eq_pow_sum]
      have hk : a none + ∑ l, a (some l) = κ := by
        rw [← hdegAux a ha, hsplit a]; simp only [Finsupp.some_apply]
      rw [← hk, pow_add]
      ring
    rw [w189446, map_zero] at key
    have hN' : algebraMap (𝓞 F) F N ≠ 0 := fun h => hN (IsFractionRing.injective (𝓞 F) F (by rw [h, map_zero]))
    exact (mul_eq_zero.mp key.symm).resolve_left (pow_ne_zero _ hN')

theorem w980571 {ι φ F : Type} [Fintype φ] [Field F] (A : ℕ) (x : LeadInlCarrier ι φ → F) (D : F) (B : φ → F)
    (hD : D ≠ 0) (hB : ∀ f, B f ≠ 0) (j : Fin 4) (s : Bool) :
    w604323 A x D B j s = (∏ f, B f) * ∑ f, x (.inr (.inl (f, j))) * x (LeadInlCarrier.v796865 f s) ^ A / (B f / D) := by
  classical
  unfold w604323
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ B (Finset.mem_univ f)]
  field_simp [hB f, hD]

theorem w154764 (N : ℕ) (h : 0 < N) : intHt (N : ℤ) = Real.log N := by
  show Real.log (max 1 |((N : ℤ) : ℝ)|) = _
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _), max_eq_right (by exact_mod_cast h)]

end w817985

end Arithmetic.V.v801307
end
end

/- P.M26415 -/
/- EvalDistinctEval · 对两组变量分别齐次化。首一一次多项式的根等于常数项的相反数，故可消去该根。 -/
section
noncomputable section
namespace Arithmetic.V.v801307
open MvPolynomial

namespace w966555

theorem w499047 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (v : γ ⊕ ι) :
    w021680 c x (X v) = Sum.elim c x v := by
  simp [w021680]

theorem w435152 {γ ι S : Type} [CommRing S] (c : γ → S) (x : ι → S) (a : ℤ) :
    w021680 c x (C a) = a := by
  simp [w021680]

theorem w729539 {γ ι φ : Type} (P : MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          w021680 c' x Q = (c' none * x (.inl none)) ^ K * w021680 c t P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨0, fun K _ => ⟨C a * (X (.inl none) * X (.inr (.inl none))) ^ K, ?_⟩⟩
    intro R _ c' x c t _ _
    simp only [map_mul, map_pow, w499047, w435152, Sum.elim_inl, Sum.elim_inr]
    ring
  | add p q hp hq =>
    obtain ⟨midCl, hKpAux⟩ := hp
    obtain ⟨sa37, w841292⟩ := hq
    refine ⟨max midCl sa37, fun K hK => ?_⟩
    obtain ⟨w472213, hQp⟩ := hKpAux K ((le_max_left _ _).trans hK)
    obtain ⟨Qq, hQq⟩ := w841292 K ((le_max_right _ _).trans hK)
    refine ⟨w472213 + Qq, fun R _ c' x c t hc hx => ?_⟩
    rw [map_add, map_add, hQp R c' x c t hc hx, hQq R c' x c t hc hx, mul_add]
  | mul_X p v hp =>
    obtain ⟨K₀, hK₀⟩ := hp
    refine ⟨K₀ + 1, fun K hK => ?_⟩
    obtain ⟨K', rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    obtain ⟨Q, hQ⟩ := hK₀ K' (by omega)
    rcases v with g | l
    · refine ⟨Q * X (.inl (some g)) * X (.inr (.inl none)), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, w499047, Sum.elim_inl, Sum.elim_inr, hc]
      ring
    · refine ⟨Q * X (.inr (.inl (some l))) * X (.inl none), fun R _ c' x c t hc hx => ?_⟩
      simp only [map_mul, hQ R c' x c t hc hx, w499047, Sum.elim_inl, Sum.elim_inr, hx]
      ring

theorem w582813 {γ ι φ κ : Type} [Fintype κ] (P : κ → MvPolynomial (γ ⊕ ι) ℤ) :
    ∃ K₀ : ℕ, ∀ K ≥ K₀, ∃ Q : κ → MvPolynomial (Option γ ⊕ LeadInlCarrier ι φ) ℤ,
      ∀ (R : Type) [CommRing R] (c' : Option γ → R) (x : LeadInlCarrier ι φ → R) (c : γ → R) (t : ι → R),
        (∀ g, c' (some g) = c' none * c g) → (∀ l, x (.inl (some l)) = x (.inl none) * t l) →
          ∀ k, w021680 c' x (Q k) = (c' none * x (.inl none)) ^ K * w021680 c t (P k) := by
  choose K₀ hK₀ using fun k => w729539 (φ := φ) (P k)
  refine ⟨Finset.univ.sup K₀, fun K hK => ?_⟩
  choose Q hQ using fun k => hK₀ k K ((Finset.le_sup (Finset.mem_univ k)).trans hK)
  exact ⟨Q, fun R _ c' x c t hc hx k => hQ k R c' x c t hc hx⟩

theorem w663411 {γ ι ζ φ : Type} (𝒜 : v748001 γ ι ζ φ) (hW : 𝒜.W.natDegree = 1)
    {R : Type} [CommRing R] (c : γ → R) (t : ι → R) (Θ : R) (h : w930919 c t Θ 𝒜.W = 0)
    (q : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    w930919 c t Θ q = w021680 c t (q.eval (-𝒜.W.coeff 0)) := by
  have h1 : 𝒜.W.coeff 1 = 1 := by
    have := 𝒜.monic.leadingCoeff
    rwa [Polynomial.leadingCoeff, hW] at this
  have hΘ : Θ = w021680 c t (-𝒜.W.coeff 0) := by
    rw [w930919, Polynomial.eq_X_add_C_of_natDegree_le_one hW.le, h1] at h
    simp only [Polynomial.eval₂_add, Polynomial.eval₂_C, Polynomial.eval₂_X, map_one,
      one_mul] at h
    rw [map_neg]
    linear_combination h
  rw [hΘ, w930919, Polynomial.eval₂_at_apply]

theorem w546326 {R : Type} [CommRing R] {d u n a b : R} (hd : IsUnit d) (hu : IsUnit u) (hn : u * n = d * b) :
    d * a = n ↔ u * a = b := by
  constructor
  · intro h
    apply hd.mul_left_cancel
    linear_combination u * h + hn
  · intro h
    apply hu.mul_left_cancel
    linear_combination d * h - hn

theorem w905933 {R : Type} [CommRing R] {d u s n a m v : R} (hd : IsUnit d) (hus : IsUnit (u * s))
    (hn : u * s * n = d * (m * s - u * v)) : d * a = n ↔ m * s = u * (v + a * s) := by
  rw [w546326 hd hus hn]
  constructor <;> intro h <;> linear_combination -h

end w966555

open w966555 in
theorem w645073 : w213646 := by
  intro γ ι ζ φ _ _ 𝒜 A e hW
  classical
  obtain ⟨K₁, h₁⟩ := w729539 (φ := φ) 𝒜.D
  obtain ⟨K₂, h₂⟩ := w729539 (φ := φ) (∏ f, (𝒜.β f).eval (-𝒜.W.coeff 0))
  obtain ⟨K₃, h₃⟩ := w582813 (φ := φ) fun f => (𝒜.β f).eval (-𝒜.W.coeff 0)
  obtain ⟨mvP61, h₄⟩ := w582813 (φ := φ) fun w379032 : φ × ζ =>
    (𝒜.z w379032.1 w379032.2).eval (-𝒜.W.coeff 0)
  obtain ⟨w506343, h₅⟩ := w582813 (φ := φ) fun f =>
    𝒜.D * ∏ f' ∈ Finset.univ.erase f, (𝒜.β f').eval (-𝒜.W.coeff 0)
  set K := K₁ + K₂ + K₃ + mvP61 + w506343 with hK
  obtain ⟨w475032, hD⟩ := h₁ K (by omega)
  obtain ⟨w284578, hP⟩ := h₂ K (by omega)
  obtain ⟨w260298, hB⟩ := h₃ K (by omega)
  obtain ⟨w603599, hZImpl⟩ := h₄ K (by omega)
  obtain ⟨w730869, hE⟩ := h₅ K (by omega)
  refine ⟨((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inl none) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none))) ^ (K + 1) *
      ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
        (∏ f, ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f false)))) *
        (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 0))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 1))) *
        ∑ f, (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inl (f, 2)))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) ^ A * w730869 f),
    (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inl none) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none)) * w284578 * w475032 * (∏ f, w260298 f) *
      (∏ f, ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f false)))) *
      (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 0))) * ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inl none) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none))) ^ K * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none)) ^ e,
    fun l => Option.elim l
      (((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inl none) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none))) ^ (K + 1) *
        ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none)) ^ A * w475032 * (∏ f, w260298 f) *
          (∏ f, ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f false)))) *
          (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 1)))) *
        ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 1))) *
            ∑ f, (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inl (f, 2)))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) ^ A * w730869 f -
          (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 0))) *
            ∑ f, (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inl (f, 3)))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f false)) ^ A * w730869 f))
      fun w031677 => ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inl none) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none))) ^ (K + 1) *
        ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inl none)) ^ A * (∏ f, w260298 f) *
          (∏ f, ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f false)))) *
          (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 0))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inr 1))) *
          ∑ f, (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (.inr (.inl (f, 2)))) * (X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 f true)) ^ A * w730869 f) *
        ((X (R := ℤ) (σ := Option γ ⊕ LeadInlCarrier ι φ)) (.inr (LeadInlCarrier.v796865 w031677.1 w031677.2.1)) * w603599 (w031677.1, w031677.2.2)),
    fun R _ c' x => ⟨fun hu => ?_, fun c t Θ hc hx hΘ => ?_⟩⟩
  · simp only [map_mul, map_pow, w499047, Sum.elim_inl, Sum.elim_inr] at hu
    have h := (IsUnit.mul_iff.mp hu).1
    rw [isUnit_pow_succ_iff, IsUnit.mul_iff] at h
    exact h
  · have oneLeExpExp := w663411 𝒜 hW c t Θ hΘ
    have hBallMembership_2 : ∀ j s, w021680 c' x (∑ f, X (.inr (.inr (.inl (f, j)))) * X (.inr (LeadInlCarrier.v796865 f s)) ^ A * w730869 f) =
        (c' none * x (.inl none)) ^ K *
          w604323 A x (w021680 c t 𝒜.D) (fun f => w021680 c t ((𝒜.β f).eval (-𝒜.W.coeff 0))) j s := by
      intro j s
      simp only [map_sum, map_mul, map_pow, w499047, Sum.elim_inr, hE R c' x c t hc hx, map_prod, w604323,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ => ?_
      ring
    simp only [oneLeExpExp, map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr,
      hD R c' x c t hc hx, hP R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
    have hN := fun (h₁ : IsUnit (c' none)) (h₂ : IsUnit (x (.inl none))) => (h₁.mul h₂).pow K
    refine ⟨?_, by ring, ?_⟩
    · rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
          true_and] at h3
        obtain ⟨⟨⟨⟨⟨hD', hB'⟩, hn'⟩, hU'⟩, hM'⟩, hW'⟩ := h3
        refine ⟨h1, h2, hD', hB', fun f s => ?_, fun j => ?_, hW'⟩
        · cases s
          exacts [(hn' f).2, (hn' f).1]
        · fin_cases j
          exacts [hU', hM']
      · rintro ⟨h1, h2, hD', hB', hn', hU', hW'⟩
        refine ⟨⟨h1, h2⟩, ?_⟩
        simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A, true_and]
        exact ⟨⟨⟨⟨⟨hD', hB'⟩, fun f => ⟨hn' f true, hn' f false⟩⟩, hU' 0⟩, hU' 1⟩, hW'⟩
    · intro hu w
      have h := hu
      rw [IsUnit.mul_iff, isUnit_pow_succ_iff, IsUnit.mul_iff] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      simp only [IsUnit.mul_iff, IsUnit.prod_iff, Finset.mem_univ, true_implies, hN h1 h2, h2.pow A,
        true_and] at h3
      obtain ⟨⟨⟨⟨⟨hD', -⟩, -⟩, hU'⟩, -⟩, hW'⟩ := h3
      constructor
      · intro h
        refine ⟨fun f s i => ?_, ?_⟩
        · have h' := h (some (f, s, i))
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2] at h'
          exact (w546326 hu hD' (by ring)).mp h'
        · have h' := h none
          dsimp only [Option.elim] at h'
          simp only [map_mul, map_pow, map_prod, map_sub, w499047, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2] at h'
          exact (w905933 hu (hU'.mul hW') (by ring)).mp h'
      · rintro ⟨hs, hn⟩ l
        rcases l with _ | ⟨f, s, i⟩
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, map_sub, w499047, Sum.elim_inl, Sum.elim_inr,
            hD R c' x c t hc hx, hB R c' x c t hc hx, hBallMembership_2]
          exact (w905933 hu (hU'.mul hW') (by ring)).mpr hn
        · dsimp only [Option.elim]
          simp only [map_mul, map_pow, map_prod, w499047, Sum.elim_inl, Sum.elim_inr, hB R c' x c t hc hx,
            hZImpl R c' x c t hc hx, hBallMembership_2]
          exact (w546326 hu hD' (by ring)).mpr (hs f s i)

end Arithmetic.V.v801307
end
end

/- P.M48956 -/
/- Clear · 清去分母后在特征 p 中比较系数，把商的约束化为多项式关系。 -/
section
open scoped BigOperators
noncomputable section
namespace Arithmetic.submoduleMatrix.ConstSaturation
open APF APF.PPM.WCP MvPolynomial Arithmetic.submoduleMatrix.v542217

section Inverse
variable {p : ℕ} [Fact p.Prime]

theorem w123340 {A : Type*} [CommRing A] (t y : A) (n : ℕ) :
    (t + y) * ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i = t ^ n - (-y) ^ n := by
  have h := geom_sum₂_mul (-y) t n
  have e : ∑ i ∈ Finset.range n, (-1) ^ i * t ^ (n - 1 - i) * y ^ i =
      ∑ i ∈ Finset.range n, (-y) ^ i * t ^ (n - 1 - i) :=
    Finset.sum_congr rfl fun i _ => by rw [neg_pow]; ring
  rw [e]
  linear_combination (-1 : A) * h

theorem w544166 {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) :
    D * w588920 n D = WittVector.teichmuller p (D.coeff 0) ^ n -
      (-(D - WittVector.teichmuller p (D.coeff 0))) ^ n := by
  have h := w123340 (WittVector.teichmuller p (D.coeff 0))
    (D - WittVector.teichmuller p (D.coeff 0)) n
  have e : WittVector.teichmuller p (D.coeff 0) + (D - WittVector.teichmuller p (D.coeff 0)) = D := by abel
  rw [e] at h
  exact h

theorem w637908 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) {j : ℕ}
    (hj : j < n) : ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n).coeff j = 0 := by
  have h1 : WVD.ToSum.Z 1 (-(D - WittVector.teichmuller p (D.coeff 0))) := by
    intro i hi
    obtain rfl : i = 0 := by omega
    show WittVector.constantCoeff (-(D - WittVector.teichmuller p (D.coeff 0))) = 0
    rw [map_neg, map_sub]
    show -(D.coeff 0 - (WittVector.teichmuller p (D.coeff 0)).coeff 0) = 0
    rw [WittVector.teichmuller_coeff_zero, sub_self, neg_zero]
  have hpowA : ∀ m : ℕ, WVD.ToSum.Z m ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ m) := by
    intro m
    induction m with
    | zero => intro i hi; omega
    | succ m ih => rw [pow_succ]; exact WVD.ToSum.Z.mul ih h1
  exact hpowA n j hj

theorem w751048 {S : Type} [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S) :
    WittVector.truncate n (D * w588920 n D) =
      WittVector.truncate n (WittVector.teichmuller p (D.coeff 0) ^ n) := by
  have hz : WittVector.truncate n ((-(D - WittVector.teichmuller p (D.coeff 0))) ^ n) =
      WittVector.truncate n (0 : WittVector p S) :=
    DepVec.wittIffCoeff.2 fun j hj => by
      rw [WittVector.zero_coeff]; exact w637908 n D hj
  rw [w544166, map_sub, hz, map_zero, sub_zero]

theorem w467773 {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') (n : ℕ) (D : WittVector p S) :
    WittVector.map f (w588920 n D) = w588920 n (WittVector.map f D) := by
  simp only [w588920, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, WittVector.map_teichmuller,
    WittVector.map_coeff]

theorem w396691 {S : Type} [CommRing S] {m : ℕ} (hm : 0 < m) (n : ℕ) {D D' : WittVector p S}
    (h : WittVector.truncate m D = WittVector.truncate m D') :
    WittVector.truncate m (w588920 n D) = WittVector.truncate m (w588920 n D') := by
  have h0 : D.coeff 0 = D'.coeff 0 := DepVec.wittIffCoeff.1 h 0 hm
  simp only [w588920, map_sum, map_mul, map_pow, map_sub, map_neg, map_one, h, h0]

theorem w714471 {S : Type} [CommRing S] {Φ : WVD.MulSubgroups S} {m : ℕ} (n : ℕ) {D : WittVector p S}
    (hD : WVD.AnalyticAtH Φ 1 m D) : WVD.AnalyticAtH Φ ((n : ℤ) - 1) m (w588920 n D) := by
  have h0 : D.coeff 0 ∈ Φ.F 1 := by simpa using hD 0 (Nat.zero_le _)
  have ht : WVD.AnalyticAtH Φ 1 m (WittVector.teichmuller p (D.coeff 0)) := WVD.AnalyticAtH.lamVec h0
  have hs : WVD.AnalyticAtH Φ 1 m (D - WittVector.teichmuller p (D.coeff 0)) := by
    rw [sub_eq_add_neg]; exact hD.add ht.exAlgClos
  have hneg : WVD.AnalyticAtH Φ 0 m (-1 : WittVector p S) := (WVD.AnalyticAtH.ackMem (Φ := Φ) (m := m)).exAlgClos
  refine WVD.AnalyticAtH.mprA fun i hi => ?_
  have hi' : i < n := Finset.mem_range.1 hi
  exact (((hneg.pow i).mul (ht.pow (n - 1 - i))).mul (hs.pow i)).ofeqA (by omega)

end Inverse

section Grading
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

def w807021 {ι : Type} (dep : ι → ℕ) (v : inrE dep) : ℤ := (p : ℤ) ^ v.1.2

def w833786 {ι : Type} (dep : ι → ℕ) : WVD.MulSubgroups (psIdl K dep) where
  F γ := (weightedHomogeneousSubmodule K (w807021 p dep) γ).toAddSubgroup
  one := show IsWeightedHomogeneous (w807021 p dep) (1 : psIdl K dep) 0 from isWeightedHomogeneous_one K _
  mul := fun {_ _ _ _} ha hb => show IsWeightedHomogeneous _ _ _ from IsWeightedHomogeneous.mul ha hb

theorem w023754 {ι : Type} (dep : ι → ℕ) {P : psIdl K dep} {γ : ℤ} :
    P ∈ (w833786 p K dep).F γ ↔ IsWeightedHomogeneous (w807021 p dep) P γ := Iff.rfl

theorem w760643 {ι : Type} (dep : ι → ℕ) {γ : ℤ} (c : K) {P : psIdl K dep}
    (h : P ∈ (w833786 p K dep).F γ) : c • P ∈ (w833786 p K dep).F γ :=
  Submodule.smul_mem (weightedHomogeneousSubmodule K (w807021 p dep) γ) c h

theorem w927021 {ι : Type} {dep : ι → ℕ} (a : ProjH dep) :
    Finsupp.weight (w807021 p dep) a = (w724118 p a : ℤ) := by
  rw [w724118, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp [w807021]

theorem depAevalEq {ι : Type} (dep : ι → ℕ) (l : ι) (m : ℕ) :
    WVD.AnalyticAtH (w833786 p K dep) 1 m (aevalId p dep K l) := fun j _ => by
  by_cases h : j < dep l
  · rw [DepVec.aevalIdL h, one_mul]
    exact (w023754 p K dep).2 (isWeightedHomogeneous_X K _ _)
  · have h0 : (aevalId p dep K l).coeff j = 0 := by simp [aevalId, WittVector.coeff_mk, h]
    rw [h0]; exact zero_mem _

end Grading

section ConeClosedBallCondition
variable {S : Type} [CommRing S]

theorem w797579 (Φ : WVD.MulSubgroups S) {x : S} {γ : ℤ} (hx : x ∈ Φ.F γ) (e : ℕ) : x ^ e ∈ Φ.F (e * γ) := by
  induction e with
  | zero => simpa using Φ.one
  | succ e ih =>
    rw [pow_succ]
    have h := Φ.mul ih hx
    rwa [show (e : ℤ) * γ + γ = ((e + 1 : ℕ) : ℤ) * γ by push_cast; ring] at h

theorem w104459 (Φ : WVD.MulSubgroups S) {σ : Type*} (s : Finset σ) (f : σ → S) (e : σ → ℕ) (γ : σ → ℤ)
    (h : ∀ i ∈ s, f i ∈ Φ.F (γ i)) : ∏ i ∈ s, f i ^ e i ∈ Φ.F (∑ i ∈ s, (e i : ℤ) * γ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Φ.one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Φ.mul (w797579 Φ (h i (Finset.mem_insert_self _ _)) _)
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

end ConeClosedBallCondition

section w504285
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K]

theorem depMemFinsupp {κ : Type} {dep : κ → ℕ} {S : Type} [CommRing S] [Algebra K S] (Φ : WVD.MulSubgroups S) {γ : ℤ}
    (z : Pt p κ S) (hz : ∀ l j, (z l).coeff j ∈ Φ.F (γ * (p : ℤ) ^ j)) (a : ProjH dep) :
    ev K dep z (monomial a 1) ∈ Φ.F (γ * w724118 p a) := by
  have hprodA := w104459 Φ a.support (fun v : inrE dep => (z v.1.1).coeff v.1.2) a
    (fun v => γ * (p : ℤ) ^ v.1.2) (fun v _ => hz _ _)
  have e : γ * (w724118 p a : ℤ) = ∑ v ∈ a.support, (a v : ℤ) * (γ * (p : ℤ) ^ v.1.2) := by
    rw [w724118, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [smul_eq_mul, Nat.cast_mul, Nat.cast_pow]; ring
  rw [e]
  show aeval (fun v : inrE dep => (z v.1.1).coeff v.1.2) (monomial a 1) ∈ _
  rw [aeval_monomial, map_one, one_mul]
  exact hprodA

theorem w073877 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (c : S)
    (y : Pt p ι S) (a : ProjH dep) :
    ev K dep (fun l => WittVector.teichmuller p c * y l) (monomial a 1) =
      c ^ w724118 p a * ev K dep y (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, WVD.wittEqCoeff, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [w724118, Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

variable {n : ℕ}

theorem sum14 {ι : Type} (a : ProjH fun _ : ι => n) :
    idlEqP p 1 a = (w724118 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) := by
  rw [idlEqP, w724118, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Nat.cast_sum,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [natBd, Pi.one_apply, one_mul, nsmul_eq_mul, smul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  ring

theorem w316420 {ι : Type} (hn : 0 < n) {a : ProjH fun _ : ι => n} {k : ℕ} (h : idlEqP p 1 a ≤ k) :
    w724118 p a ≤ p ^ (n - 1) * k := by
  rw [sum14] at h
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hp0 : (p : ℝ) ≠ 0 := hp.ne'
  simp only [Nat.add_sub_cancel]
  have e : (w724118 p a : ℝ) * ((p : ℝ) / (p : ℝ) ^ (m + 1)) = (w724118 p a : ℝ) / (p : ℝ) ^ m := by
    rw [pow_succ]; field_simp
  rw [e, div_le_iff₀ (by positivity)] at h
  exact_mod_cast (by linarith : (w724118 p a : ℝ) ≤ (p : ℝ) ^ m * k)

theorem w499415 {ι : Type} {P : MatCoeffCarrier K n ι} {W : ℕ}
    (hP : P ∈ (w833786 p K (fun _ : ι => n)).F (W : ℤ)) :
    P ∈ smDep2 p _ K 1 ((W : ℝ) * ((p : ℝ) / (p : ℝ) ^ n)) := by
  show P ∈ restrictSupport K {a | idlEqP p 1 a = _}
  rw [mem_restrictSupport_iff]
  intro a ha
  have hw : Finsupp.weight (w807021 p _) a = (W : ℤ) := (w023754 p K _).1 hP (mem_support_iff.1 ha)
  rw [w927021] at hw
  have hW : w724118 p a = W := by exact_mod_cast hw
  show idlEqP p 1 a = _
  rw [sum14, hW]

theorem w178966 (hn : 0 < n) (k : ℕ) :
    ((n * (p ^ (n - 1) * k) : ℕ) : ℝ) * ((p : ℝ) / (p : ℝ) ^ n) = ((n * k : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [Nat.add_sub_cancel]
  push_cast
  field_simp
  ring

end w504285

section Clear
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

theorem w565207 {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k) :
    w082873 p K n k R ∈ (w833786 p K (fun _ : Option ζ => n)).F ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
  have hR' : R ∈ restrictSupport K {a | idlEqP p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hz : ∀ (w : ζ) (j : ℕ), (aevalId p (fun _ : Option ζ => n) K (some w) *
      w588920 n (aevalId p (fun _ : Option ζ => n) K none)).coeff j ∈
        (w833786 p K (fun _ : Option ζ => n)).F ((n : ℤ) * (p : ℤ) ^ j) := by
    intro w j
    have h := ((depAevalEq p K (fun _ : Option ζ => n) (some w) j).mul
      (w714471 n (depAevalEq p K (fun _ : Option ζ => n) none j))) j le_rfl
    rwa [show (1 : ℤ) + ((n : ℤ) - 1) = n by ring] at h
  have h0 : (aevalId p (fun _ : Option ζ => n) K none).coeff 0 ∈ (w833786 p K (fun _ : Option ζ => n)).F 1 := by
    simpa using depAevalEq p K (fun _ : Option ζ => n) none 0 0 le_rfl
  refine AddSubgroup.sum_mem _ fun a ha => w760643 p K _ _ ?_
  have hL : w724118 p a ≤ p ^ (n - 1) * k := w316420 p hn (hR' ha)
  have hm := depMemFinsupp p K (w833786 p K (fun _ : Option ζ => n))
    (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * w588920 n (aevalId p (fun _ : Option ζ => n) K none)) hz a
  have h := (w833786 p K (fun _ : Option ζ => n)).mul (w797579 _ h0 (n * (p ^ (n - 1) * k - w724118 p a))) hm
  have e : ((n * (p ^ (n - 1) * k - w724118 p a) : ℕ) : ℤ) * 1 + (n : ℤ) * (w724118 p a : ℤ) =
      ((n * (p ^ (n - 1) * k) : ℕ) : ℤ) := by
    rw [mul_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.mul_add, Nat.sub_add_cancel hL]
  rwa [e] at h

theorem w467779 {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k)
    (S : Type) [CommRing S] [CharP S p] [Algebra K S] (x : Pt p (Option ζ) S) (y : Pt p ζ S)
    (hxy : ∀ w, x (some w) = x none * y w) :
    ev K _ x (w082873 p K n k R) = ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R := by
  have hR' : R ∈ restrictSupport K {a | idlEqP p 1 a ≤ (k : ℝ)} := hR
  rw [mem_restrictSupport_iff] at hR'
  have hu : ∀ l, WittVector.truncate n (WittVector.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S)
      (aevalId p (fun _ : Option ζ => n) K l)) = WittVector.truncate n (x l) := fun l =>
    wittVecE2 (K := K) (dep := fun _ : Option ζ => n) x l
  have hd0Aux : ev K _ x ((aevalId p (fun _ : Option ζ => n) K none).coeff 0) = (x none).coeff 0 := by
    have h := DepVec.wittIffCoeff.1 (hu none) 0 hn
    simpa only [WittVector.map_coeff, AlgHom.coe_toRingHom, RingHom.coe_coe] using h
  have hz : ∀ w : ζ, WittVector.truncate n (Pt.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S)
      (fun w => aevalId p (fun _ : Option ζ => n) K (some w) * w588920 n (aevalId p (fun _ : Option ζ => n) K none)) w) =
        WittVector.truncate n (WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) := by
    intro w
    show WittVector.truncate n (WittVector.map _ (_ * _)) = _
    rw [map_mul, w467773, map_mul, hu, w396691 hn n (hu none), ← map_mul, hxy,
      show x none * y w * w588920 n (x none) = y w * (x none * w588920 n (x none)) by ring, map_mul,
      w751048, ← map_mul, ← map_pow, mul_comm]
  have hmono : ∀ a : ProjH fun _ : ζ => n, ev K _ x (ev K _ (fun w => aevalId p (fun _ : Option ζ => n) K (some w) *
      w588920 n (aevalId p (fun _ : Option ζ => n) K none)) (monomial a 1)) =
        (x none).coeff 0 ^ (n * w724118 p a) * ev K _ y (monomial a 1) := by
    intro a
    rw [sfE, evalId5L (z := Pt.map (ev K (fun _ : Option ζ => n) x : MatCoeffCarrier K n (Option ζ) →+* S) (fun w => aevalId p (fun _ : Option ζ => n) K
      (some w) * w588920 n (aevalId p (fun _ : Option ζ => n) K none)))
      (z' := fun w => WittVector.teichmuller p ((x none).coeff 0 ^ n) * y w) hz,
      w073877, ← pow_mul]
  rw [w082873, map_sum]
  conv_rhs => rw [R.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hL : w724118 p a ≤ p ^ (n - 1) * k := w316420 p hn (hR' ha)
  have e : n * (p ^ (n - 1) * k - w724118 p a) + n * w724118 p a = p ^ (n - 1) * (n * k) := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hL]; ring
  rw [map_smul, map_mul, map_pow, hd0Aux, hmono a,
    show monomial a (R.coeff a) = R.coeff a • monomial a (1 : K) by rw [smul_monomial, smul_eq_mul, mul_one],
    map_smul, mul_smul_comm, ← mul_assoc, ← pow_add, e, ← pow_mul]

theorem w174772 {ζ : Type} (k : ℕ) (R : MatCoeffCarrier K n ζ) (hn : 0 < n) (hR : R ∈ smDep p _ K 1 k) (h0 : R ≠ 0) :
    w082873 p K n k R ≠ 0 := by
  intro hc
  letI : Algebra K (FractionRing (MatCoeffCarrier K n ζ)) :=
    ((algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ))).comp (algebraMap K (MatCoeffCarrier K n ζ))).toAlgebra
  haveI : CharP (FractionRing (MatCoeffCarrier K n ζ)) p :=
    charP_of_injective_algebraMap (algebraMap K (FractionRing (MatCoeffCarrier K n ζ))).injective p
  let φ : MatCoeffCarrier K n ζ →ₐ[K] FractionRing (MatCoeffCarrier K n ζ) :=
    { algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) with commutes' := fun _ => rfl }
  have h := w467779 p K n k R hn hR (FractionRing (MatCoeffCarrier K n ζ))
    (fun o => o.elim 1 (Pt.map (φ : MatCoeffCarrier K n ζ →+* FractionRing (MatCoeffCarrier K n ζ)) (aevalId p _ K)))
    (Pt.map (φ : MatCoeffCarrier K n ζ →+* FractionRing (MatCoeffCarrier K n ζ)) (aevalId p _ K)) (fun w => (one_mul _).symm)
  rw [hc, map_zero, ← sfE, depEqQ] at h
  simp only [Option.elim, WittVector.one_coeff_zero, one_pow, one_mul] at h
  have h' : algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) R =
      algebraMap (MatCoeffCarrier K n ζ) (FractionRing (MatCoeffCarrier K n ζ)) 0 := by
    rw [map_zero]; exact h.symm
  exact h0 (IsFractionRing.injective _ _ h')

end Clear

theorem clear : ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ), Arithmetic.submoduleMatrix.v542217.v462320 p K n := by
  intro p _ K _ _ n
  unfold Arithmetic.submoduleMatrix.v542217.v462320
  intro ζ _ k R hn hR
  refine ⟨w082873 p K n k R, ?_, w174772 p K n k R hn hR, ?_⟩
  · have h := w499415 p K (w565207 p K n k R hn hR)
    rwa [w178966 p hn] at h
  · intro S _ _ x y _ hxy
    haveI : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
    exact w467779 p K n k R hn hR S x y hxy

end Arithmetic.submoduleMatrix.ConstSaturation
end
end

/- P.M33072 -/
/- BlockSizeAddLeAdd · 核对有限指标集的基数限制，合并整系数消失判据与分块大小界。 -/
section
namespace Arithmetic.V.w618655
open NumberField

namespace w563477

theorem w942365 {d : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {n s k J₀ Q J₁ Q₁ : ℕ}
    (h : WittEvaluationBound d ι κ n s k J₀ Q) (hJA : J₀ ≤ J₁) (hQ : Q ≤ Q₁) : WittEvaluationBound d ι κ n s k J₁ Q₁ := by
  intro F _ _ hd J z ρ u g τ γ M h1 h2 h3 h4 h5 h6Aux h7
  have hQ' : (Q : ℝ) ≤ Q₁ := Nat.cast_le.2 hQ
  have hdisc : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
    have : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
    linarith [Real.log_nonneg this]
  exact h F hd J z ρ u g τ γ M ((Nat.cast_le.2 hJA).trans h1)
    ((mul_le_mul_of_nonneg_right hQ' hdisc).trans h2) h3
    (fun i => ⟨(h4 i).1, fun a => (mul_le_mul_of_nonneg_right hQ'
      (Real.log_nonneg (le_max_left _ _))).trans ((h4 i).2.1 a), (h4 i).2.2⟩) h5 h6Aux h7

theorem w397912 (B blockSize : ℕ → ℕ) : ValH (w347205 B blockSize) := by
  refine ⟨fun a b hab => ?_, fun b => Nat.le_add_right _ _⟩
  unfold w347205
  refine Nat.add_le_add ?_ (Finset.sum_le_sum_of_subset (Finset.range_mono (by omega)))
  exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))

theorem w034780 (B blockSize : ℕ → ℕ) (k : ℕ) :
    (B (blockSize k) + 1) * (blockSize k + 1) ≤ w347205 B blockSize k := by
  unfold w347205
  exact (Finset.single_le_sum (f := fun j => (B (blockSize j) + 1) * (blockSize j + 1)) (fun _ _ => Nat.zero_le _)
    (Finset.self_mem_range_succ k)).trans (Nat.le_add_left _ _)

end w563477

open w563477 in
theorem w451582 : w563477 := by
  intro B blockSize hB hO
  refine ⟨w397912 B blockSize, ?_⟩
  intro d ι κ _ _ n s k h1 h2 h3 h4 h5 h6Aux
  have hk : k * k ≤ blockSize k := by simpa [sq] using hO.1 k
  have hkkImpl : k ≤ k * k := Nat.le_mul_self k
  have hC := hB (ι × Fin d) (κ × Fin d) Unit n s (blockSize k)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h1 h3).trans hk)
    (by simp only [Fintype.card_prod, Fintype.card_fin]; exact (Nat.mul_le_mul h2 h3).trans hk)
    (by simp only [Fintype.card_unit]; omega) h4 (by omega) (by omega)
  have hT := w034780 B blockSize k
  have hJA : B (blockSize k) ≤ w347205 B blockSize k := le_trans (by nlinarith) hT
  have hQ : (B (blockSize k) + 1) * blockSize k ≤ w347205 B blockSize k :=
    le_trans (Nat.mul_le_mul_left _ (Nat.le_succ _)) hT
  exact w942365 (hO.2 d ι κ n s k _ _ h1 h2 h3 h4 h5 h6Aux (hC.mono hJA le_rfl)) le_rfl hQ

end Arithmetic.V.w618655
end

/- P.M24045 -/
section

end

/- P.M23526 -/
/- BGtInl · 借助单调性把切向量估计中各次迭代统一到同一上界。 -/
section
noncomputable section
namespace Arithmetic.v262029.w374723.Field.MatIsSymmCases
open MvPolynomial Arithmetic.V Arithmetic.V.w618655 Arithmetic.V.w618655.Field
open Fintype (card)

namespace w071344

theorem w496146 {G : ℕ → ℕ} (hG : ValH G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have hidAux : id ≤ G := fun b =>
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b
  exact Function.monotone_iterate_of_id_le hidAux hij b

theorem w586498 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : BddDegA e P) :
    BddDegA e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end w071344

open w071344 in
theorem w973803 : w001057 := by
  intro G hG bGt g σ ν F _ _ _ _ _ S X c' x' c x hS hspImpl hDepPos_3
  let E : w198150 := ⟨X.K, S.U ⊕ S.T, S.v456095 c' (x' ∘ .inl), hS.indep⟩
  have hfam : E.FamA (G g) (x' ∘ .inl) := by
    refine ⟨?_, ?_, fun l => hS.size.2.1 (.inl l)⟩
    · have := hS.card_le
      change card (S.U ⊕ S.T) ≤ G g
      omega
    · have h1 : card σ ≤ card (σ ⊕ ν) := by rw [Fintype.card_sum]; omega
      have := hS.card_le
      omega
  obtain ⟨H, hH0, w954584, w708344⟩ := bGt.2.2.1 E (G g) σ (x' ∘ .inl) hfam hDepPos_3
  refine ⟨H, hH0, w586498 (w496146 hG (by norm_num : 2 ≤ 10) g) w954584, ?_⟩
  have h' : aeval (Sum.elim c' x') (rename (Sum.inr ∘ Sum.inl : σ → S.γ ⊕ (σ ⊕ ν)) H) = 0 := by
    rw [aeval_rename]
    exact w708344
  have := hspImpl _ h'
  rw [aeval_rename] at this
  exact this

end Arithmetic.v262029.w374723.Field.MatIsSymmCases
end
end
