import Conjectures.Goldbach.Fgkmt2018JacobsthalSieveCoveringThreshold.VaughanCore

namespace FgkmtInput1211
noncomputable section
namespace V
open MeasureTheory Real
open DirichletCharacter (IsPrimitive isPrimitive_def conductor_inv)
open scoped BigOperators Classical ComplexConjugate Convolution FourierTransform Interval
section
open Finset
lemma a9 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ r ∈ (univ : Finset (Fin (2 * N) × Fin (2 * N))),
        ‖∑ i ∈ õ Q,
          Ą (2 * N)
            (fun y => (í y : ℝ)) r i * b i‖ ^ 2 ≤
      ((N : ℝ) * 18 * ((2 * N : ℕ) + (Q : ℝ) ^ 2)) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  let a : Ā Q → ℝ := fun y => (í y : ℝ)
  let k : Ā Q → Ā Q → ℝ := fun i j =>
    (N : ℝ) * ā (2 * N) (a j - a i)
  have symmKernel (i j : Ā Q) :
      ā (2 * N) (a j - a i) = ā (2 * N) (a i - a j) :=
    (congrArg (ā (2 * N)) (neg_sub (a i) (a j)).symm).trans (af _ _)
  apply Ŷ
    (univ : Finset (Fin (2 * N) × Fin (2 * N)))
    (õ Q) (Ą (2 * N) a) b k
  · intro i _ j _
    exact mul_nonneg (Nat.cast_nonneg N) (b1 _ _)
  · intro i _ j _
    exact congrArg ((N : ℝ) * ·) (symmKernel i j)
  · intro i _
    calc
      ∑ j ∈ õ Q, k i j = (N : ℝ) * ∑ j ∈ õ Q, ā (2 * N) (a j - a i) :=
        (Finset.mul_sum ..).symm
      _ = (N : ℝ) * ∑ j ∈ õ Q, ā (2 * N) (a i - a j) :=
        congrArg ((N : ℝ) * ·) (Finset.sum_congr rfl (fun j _ => symmKernel i j))
      _ ≤ (N : ℝ) * (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (bl hQ (Nat.mul_pos (by decide : 0 < 2) hN) i) (Nat.cast_nonneg N)
      _ = _ := (mul_assoc _ _ _).symm
  · intro i _ j _
    exact (ah hN a i j).le
def Č {Q : ℕ} (b : Ā Q → ℂ) (n : ℕ) : ℂ :=
  ∑ i ∈ õ Q,
    ì ((n : ℝ) * (í i : ℝ)) * b i
def ė (N : ℕ) :
    Fin N × Fin N → Fin (2 * N) × Fin (2 * N) := fun p =>
  (⟨p.1.1 + p.2.1, by omega⟩, ⟨p.2.1, by omega⟩)
lemma ŝ (N : ℕ) :
    Function.Injective (ė N) := by
  intro p q b
  have a : p.2.1 = q.2.1 := congrArg (fun z => z.2.1) b
  have c : p.1.1 + p.2.1 = q.1.1 + q.2.1 :=
    congrArg (fun z => z.1.1) b
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    exact a
lemma Ų {Q N : ℕ}
    (b : Ā Q → ℂ) (p : Fin N × Fin N) :
    ∑ i ∈ õ Q,
        Ą (2 * N) (fun y => (í y : ℝ))
          (ė N p) i * b i =
      Č b p.1.1 := by
  apply Θ rfl
  intro i hi
  dsimp [Ą, ė, Č]
  congr 1
  rw [← ē]
  congr 1
  push_cast
  ring
lemma Ş {Q N : ℕ}
    (b : Ā Q → ℂ) :
    (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      ∑ r : Fin (2 * N) × Fin (2 * N),
        ‖∑ i ∈ õ Q,
          Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2 := by
  let g : (Fin (2 * N) × Fin (2 * N)) → ℝ := fun r =>
    ‖∑ i ∈ õ Q,
      Ą (2 * N) (fun y => (í y : ℝ)) r i * b i‖ ^ 2
  have a := ŝ N
  have c := Ű (ė N) a g
    (fun r => Ρ _)
  have d : ∑ p : Fin N × Fin N, g (ė N p) =
      (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    simp_rw [g, Ų]
    simp only [sum_const, card_univ, Fintype.card_fin, ê]
    rw [Ä]
  rw [← d]
  exact c
lemma bm {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (b : Ā Q → ℂ) :
    ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by
  have c := Ş (N := N) b
  have a := a9 hQ hN b
  have h : (N : ℝ) * ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      (N : ℝ) *
        (18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
          ∑ i ∈ õ Q, ‖b i‖ ^ 2) := by
    exact c.trans (by simpa [mul_assoc] using a)
  have d : (0 : ℝ) < N := by exact_mod_cast hN
  have f : ∑ n : Fin N, ‖Č b n.1‖ ^ 2 ≤
      18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) *
        ∑ i ∈ õ Q, ‖b i‖ ^ 2 :=
    (mul_le_mul_iff_of_pos_left d).1 h
  apply f.trans
  have g : 0 ≤ ∑ i ∈ õ Q, ‖b i‖ ^ 2 := by positivity
  have e : 18 * (((2 * N : ℕ) : ℝ) + (Q : ℝ) ^ 2) ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) := by
    push_cast
    nlinarith [Ρ (Q : ℝ)]
  exact ν e g
def Ă {Q : ℕ} (a : ℕ → ℂ) (N : ℕ)
    (i : Ā Q) : ℂ :=
  ∑ n ∈ range N,
    a n * ì ((n : ℝ) * (í i : ℝ))
lemma an {Q N : ℕ} (a : ℕ → ℂ) :
    (((∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 : ℝ) : ℝ) :
        ℂ) =
      ∑ n ∈ range N, a n *
        Č (Q := Q)
          (fun i : Ā Q => conj (Ă (Q := Q) a N i)) n := by
  have b (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = conj z * z := by
    rw [← Î, Χ]
  rw [Ê]
  simp_rw [b, Ă, Ä]
  rw [â]
  simp_rw [Č, Ä]
  apply Θ rfl
  intro n hn
  apply Θ rfl
  intro i hi
  ring
lemma b2 {Q N : ℕ} (hQ : 0 < Q) (hN : 0 < N)
    (a : ℕ → ℂ) :
    ∑ i ∈ õ Q, ‖Ă a N i‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  let S : Ā Q → ℂ := fun i => Ă a N i
  let E : ℝ := ∑ i ∈ õ Q, ‖S i‖ ^ 2
  let c : ℝ := ∑ n ∈ range N, ‖a n‖ ^ 2
  let b : Ā Q → ℂ := fun i => conj (S i)
  let T : ℕ → ℂ := fun n => Č b n
  let B : ℝ := 36 * ((N : ℝ) + (Q : ℝ) ^ 2)
  have e : 0 ≤ E := by dsimp [E]; positivity
  have k := an (Q := Q) (N := N) a
  change (E : ℂ) = ∑ n ∈ range N, a n * T n at k
  have h : E = ‖∑ n ∈ range N, a n * T n‖ := by
    calc
      E = ‖(E : ℂ)‖ := by simp [ψ e]
      _ = ‖∑ n ∈ range N, a n * T n‖ := congrArg norm k
  have o : E ≤ ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
    calc
      E = ‖∑ n ∈ range N, a n * T n‖ := h
      _ ≤ ∑ n ∈ range N, ‖a n * T n‖ := ς _ _
      _ = ∑ n ∈ range N, ‖a n‖ * ‖T n‖ := by
        apply Θ rfl
        intro n hn
        rw [Ã]
  have r : E ^ 2 ≤ (∑ n ∈ range N, ‖a n‖ * ‖T n‖) ^ 2 :=
    Α e o 2
  have s := Finset.sum_mul_sq_le_sq_mul_sq (range N)
    (fun n => ‖a n‖) (fun n => ‖T n‖)
  have p : E ^ 2 ≤ c * ∑ n ∈ range N, ‖T n‖ ^ 2 := by
    exact r.trans (by simpa [c] using s)
  have d := bm hQ hN b
  have j : ∑ n ∈ range N, ‖T n‖ ^ 2 ≤ B * E := by
    rw [sum_range]
    simpa [T, B, b, E] using d
  have f : 0 ≤ c := by dsimp [c]; positivity
  have t : E ^ 2 ≤ c * (B * E) :=
    p.trans (κ j f)
  by_cases m : E = 0
  · change E ≤ B * c
    rw [m]
    dsimp [B, c]
    positivity
  · have g : 0 < E := lt_of_le_of_ne e (Ne.symm m)
    have q : E ≤ c * B := by
      apply (mul_le_mul_iff_of_pos_right g).1
      nlinarith [t]
    change E ≤ B * c
    nlinarith

lemma ŧ {q : ℕ} [NeZero q]
    (n : ℤ) (u : (Z q)ˣ) :
    ì ((n : ℝ) * (ø u : ℝ)) =
      Ε ((n : Z q) * (u : Z q)) := by
  rw [show (n : Z q) * (u : Z q) =
    (n * u.1.val : ℤ) by norm_num]
  rw [ZMod.stdAddChar_coe]
  rw [ì, circleMap_zero]
  unfold ø
  push_cast
  field_simp [NeZero.ne q]
lemma a2 {q : ℕ} [NeZero q]
    (χ : D q) (f : Z q → ℂ) :
    ∑ u : (Z q)ˣ, χ (u : Z q) * f u =
      ∑ x : Z q, χ x * f x := by
  classical
  let s : Finset (Z q) := univ.filter IsUnit
  have c : (∑ u : (Z q)ˣ, χ (u : Z q) * f u) =
      ∑ x ∈ s, χ x * f x := by
    apply sum_bij (s := (univ : Finset (Z q)ˣ))
      (t := s) (fun u hu => (u : Z q))
    · intro u hu
      simp [s, u.isUnit]
    · intro u hu v hv e
      exact Units.ext e
    · intro x hx
      have a : IsUnit x := by simpa [s] using hx
      exact ⟨a.unit, Finset.mem_univ _, a.unit_spec⟩
    · intro u hu
      rfl
  rw [c]
  apply sum_subset (filter_subset _ _)
  intro x g d
  have b : ¬IsUnit x := by simpa [s] using d
  rw [MulChar.map_nonunit χ b, zero_mul]
def î (a : ℤ → ℂ) (M : ℤ) (N q : ℕ)
    [NeZero q] (u : (Z q)ˣ) : ℂ :=
  ∑ n ∈ Ioc M (M + (N : ℤ)),
    a n * Ε ((n : Z q) * (u : Z q))
lemma ĵ {q : ℕ} [NeZero q]
    {χ : D q} (d : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    gaussSum χ⁻¹ Ε * ô a M N q χ =
      ù (î a M N q) χ⁻¹ := by
  classical
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact d
  have c (n : ℤ) :
      ∑ u : (Z q)ˣ,
          χ⁻¹ (u : Z q) *
            Ε ((n : Z q) * (u : Z q)) =
        χ (n : Z q) * gaussSum χ⁻¹ Ε := by
    calc
      _ = ∑ x : Z q,
          χ⁻¹ x * Ε ((n : Z q) * x) :=
        a2 χ⁻¹ _
      _ = gaussSum χ⁻¹ (Ε.mulShift (n : Z q)) := by
        simp only [gaussSum, AddChar.mulShift_apply]
      _ = _ := by
        simpa using
          (gaussSum_mulShift_of_isPrimitive Ε b (n : Z q))
  unfold ô ù î
  rw [Ä]
  simp_rw [Å]
  rw [â]
  apply Θ rfl
  intro n hn
  calc
    gaussSum χ⁻¹ Ε * (a n * χ (n : Z q)) =
        a n * (χ (n : Z q) * gaussSum χ⁻¹ Ε) := by ring
    _ = a n * ∑ u : (Z q)ˣ,
        χ⁻¹ (u : Z q) * Ε ((n : Z q) * (u : Z q)) := by
      rw [c n]
    _ = ∑ u : (Z q)ˣ,
        a n * (χ⁻¹ (u : Z q) *
          Ε ((n : Z q) * (u : Z q))) := by
      rw [Ä]
    _ = ∑ u : (Z q)ˣ,
        a n * Ε ((n : Z q) * (u : Z q)) *
          χ⁻¹ (u : Z q) := by
      apply Θ rfl
      intro u hu
      ring
lemma ŗ {q : ℕ} [NeZero q]
    {χ : D q} (c : IsPrimitive χ)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
      ‖ù (î a M N q) χ⁻¹‖ ^ 2 := by
  have b : IsPrimitive χ⁻¹ := by
    rw [isPrimitive_def, conductor_inv]
    exact c
  calc
    (q : ℝ) * ‖ô a M N q χ‖ ^ 2 =
        ‖gaussSum χ⁻¹ Ε‖ ^ 2 *
          ‖ô a M N q χ‖ ^ 2 := by
      rw [ļ b]
    _ = ‖gaussSum χ⁻¹ Ε * ô a M N q χ‖ ^ 2 := by
      rw [Ã]
      ring
    _ = _ := by
      rw [ĵ c a M N]
lemma bb (q : ℕ) (f : D q → ℝ) :
    ∑ χ ∈ ë q, f χ⁻¹ =
      ∑ χ ∈ ë q, f χ := by
  classical
  apply sum_bij (s := ë q) (t := ë q)
    (fun χ hchi => χ⁻¹)
  · intro χ hchi
    have a : IsPrimitive χ := by
      simpa [ë] using hchi
    have b : IsPrimitive χ⁻¹ := by
      rw [isPrimitive_def, conductor_inv]
      exact a
    simpa [ë] using b
  · intro χ hchi c d heq
    simpa only [inv_inv] using congrArg Inv.inv heq
  · intro c d
    refine ⟨c⁻¹, ?_, ?_⟩
    · have a : IsPrimitive c := by
        simpa [ë] using d
      have b : IsPrimitive c⁻¹ := by
        rw [isPrimitive_def, conductor_inv]
        exact a
      simpa [ë] using b
    · simp
  · intro χ hchi
    rfl
lemma ĺ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  classical
  let b : (Z q)ˣ → ℂ := î a M N q
  let S : ℝ := ∑ χ ∈ ë q,
    ‖ô a M N q χ‖ ^ 2
  let E : ℝ := ∑ u : (Z q)ˣ, ‖b u‖ ^ 2
  have e : (q : ℝ) * S =
      ∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2 := by
    dsimp [S]
    rw [Ä]
    apply Θ rfl
    intro χ hchi
    have c : IsPrimitive χ := by
      simpa [ë] using hchi
    exact ŗ c a M N
  have h :
      (∑ χ ∈ ë q, ‖ù b χ⁻¹‖ ^ 2) =
        ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 := by
    exact bb q (fun χ => ‖ù b χ‖ ^ 2)
  have d :
      ∑ χ ∈ ë q, ‖ù b χ‖ ^ 2 ≤
        (φ q : ℝ) * E := by
    simpa [E] using Ŭ b
  have f : (q : ℝ) * S ≤ (φ q : ℝ) * E := by
    rw [e, h]
    exact d
  have g : 0 < (φ q : ℝ) := by
    exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  change ((q : ℝ) / (φ q : ℝ)) * S ≤ E
  calc
    ((q : ℝ) / (φ q : ℝ)) * S =
        ((q : ℝ) * S) / (φ q : ℝ) := by ring
    _ ≤ ((φ q : ℝ) * E) / (φ q : ℝ) := by
      exact (div_le_div_iff_of_pos_right g).2 f
    _ = E := by field_simp
lemma Ŏ {R : Type*} [AddCommMonoid R]
    (f : ℤ → R) (M : ℤ) (N : ℕ) :
    ∑ n ∈ Ioc M (M + (N : ℤ)), f n =
      ∑ k ∈ range N, f (M + (k : ℤ) + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
      have a : M ≤ M + (N : ℤ) := by omega
      rw [Nat.cast_succ]
      rw [← add_assoc]
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one a]
      rw [sum_insert]
      · rw [Finset.sum_range_succ, ih]
        simp [add_comm, add_assoc]
      · simp
def ÿ (a : ℤ → ℂ) (M : ℤ) (k : ℕ) : ℂ :=
  a (M + (k : ℤ) + 1)
lemma Ī
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    î a M N q u =
      ì (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) *
        Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩ := by
  rw [î, Ŏ]
  unfold Ă ÿ í
  rw [Ä]
  apply Θ rfl
  intro k hk
  rw [← ŧ (M + (k : ℤ) + 1) u]
  rw [show (((M + (k : ℤ) + 1 : ℤ) : ℝ) * (ø u : ℝ)) =
      (((M + 1 : ℤ) : ℝ) * (ø u : ℝ)) +
        ((k : ℝ) * (ø u : ℝ)) by
    push_cast
    ring]
  rw [ē]
  ring
lemma Ē
    {Q q : ℕ} [NeZero q] (hq : q ∈ Icc 1 Q)
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) (u : (Z q)ˣ) :
    ‖î a M N q u‖ =
      ‖Ă (ÿ a M) N ⟨⟨q, hq⟩, u⟩‖ := by
  rw [Ī hq a M N u]
  rw [Ã, ŷ, one_mul]
lemma Ũ {Q : ℕ} (f : Ā Q → ℝ) :
    ∑ i ∈ õ Q, f i =
      ∑ q ∈ (Icc 1 Q).attach, ∑ u : (Z q.1)ˣ, f ⟨q, u⟩ := by
  unfold õ
  rw [sum_sigma]
def đ (a : ℤ → ℂ) (M : ℤ) (N q : ℕ) : ℝ :=
  if hq : q = 0 then 0 else
    letI : NeZero q := ⟨hq⟩
    ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2
lemma ŏ {q : ℕ} [NeZero q]
    (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    đ a M N q =
      ∑ u : (Z q)ˣ, ‖î a M N q u‖ ^ 2 := by
  simp [đ, NeZero.ne q]
lemma Ļ
    (Q : ℕ) (a : ℤ → ℂ) (M : ℤ) (N : ℕ) :
    ∑ q ∈ Icc 1 Q, đ a M N q =
      ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 := by
  rw [Ũ]
  rw [← Finset.sum_attach (Icc 1 Q) (đ a M N)]
  apply Θ rfl
  intro q b
  let _ : NeZero q.1 := ⟨Ò (Ψ.1 q.2).1⟩
  rw [ŏ]
  apply Θ rfl
  intro u hu
  rw [Ē q.2 a M N u]
lemma ai (M : ℤ) (N Q : ℕ) (a : ℤ → ℂ)
    (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
        ∑ χ ∈ ë q,
          ‖ô a M N q χ‖ ^ 2 ≤
      36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
  by_cases b : N = 0
  · subst N
    simp [ô]
  have e : 0 < N := Á b
  have d : 0 < Q := Nat.zero_lt_of_lt hQ
  have c :
      (∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q : ℝ)) *
          ∑ χ ∈ ë q,
            ‖ô a M N q χ‖ ^ 2) ≤
        ∑ q ∈ Icc 1 Q, đ a M N q := by
    apply Ξ
    intro q hq
    let _ : NeZero q := ⟨Ò (Ψ.1 hq).1⟩
    rw [ŏ]
    exact ĺ a M N
  calc
    _ ≤ ∑ q ∈ Icc 1 Q, đ a M N q := c
    _ = ∑ i ∈ õ Q,
        ‖Ă (ÿ a M) N i‖ ^ 2 :=
      Ļ Q a M N
    _ ≤ 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ k ∈ range N, ‖ÿ a M k‖ ^ 2 :=
      b2 d e (ÿ a M)
    _ = 36 * ((N : ℝ) + (Q : ℝ) ^ 2) *
        ∑ n ∈ Ioc M (M + (N : ℤ)), ‖a n‖ ^ 2 := by
      rw [Ŏ (fun n => ‖a n‖ ^ 2) M N]
      rfl

lemma ų (M N Q : ℕ) (a b : ℕ → ℂ) (hQ : 1 ≤ Q) :
    ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
        ‖ě a b M N q χ‖ ≤
      √(36 * ((M : ℝ) + (Q : ℝ) ^ 2) * ú a M) *
        √(36 * ((N : ℝ) + (Q : ℝ) ^ 2) * ú b N) := by
  let S := (Icc 1 Q).sigma ë
  let w (i : Σ q : ℕ, D q) : ℝ := √((i.1 : ℝ) / (φ i.1))
  have d : ∀ (L : ℕ) (c : ℕ → ℂ),
      ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 ≤
        36 * ((L : ℝ) + (Q : ℝ) ^ 2) * ú c L := fun L c => by
    have f : ∑ i ∈ S, (w i * ‖ñ c L i.1 i.2‖) ^ 2 =
        ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q, ‖ñ c L q χ‖ ^ 2 := by
      rw [sum_sigma]; refine Θ rfl fun q _ => ?_
      rw [Ä]; refine Θ rfl fun χ _ => ?_
      dsimp [w]; rw [mul_pow, à (by positivity)]
    rw [f]; simpa [ñ, ú] using
      ai 0 L Q (ċ c) hQ
  have g : ∑ q ∈ Icc 1 Q, ((q : ℝ) / (φ q)) * ∑ χ ∈ ë q,
      ‖ě a b M N q χ‖ =
      ∑ i ∈ S, (w i * ‖ñ a M i.1 i.2‖) * (w i * ‖ñ b N i.1 i.2‖) := by
    rw [sum_sigma]; refine Θ rfl fun q _ => ?_
    rw [Ä]; refine Θ rfl fun χ _ => ?_
    change ((q : ℝ) / (φ q)) * ‖ñ a M q χ * ñ b N q χ‖ = _
    rw [Ã]; dsimp [w]
    have e : √((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q)) = (q : ℝ) / (φ q) := é (by positivity)
    calc ((q : ℝ) / (φ q)) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖)
        = (√((q : ℝ) / (φ q)) * √((q : ℝ) / (φ q))) * (‖ñ a M q χ‖ * ‖ñ b N q χ‖) := by rw [e]
      _ = _ := by ring
  rw [g]
  exact (Real.sum_mul_le_sqrt_mul_sqrt S _ _).trans (σ (Υ (d M a)) (Υ (d N b)) (Τ _) (Τ _))

end
end V
end
end FgkmtInput1211
