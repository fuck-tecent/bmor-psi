import Conjectures.Cuts.Refute19ec7793ee6330d5495ced5c.Part006


section
open Finset (mem_add mem_filter mul_sum range sum_congr sum_le_sum sum_nonneg)
section
section

namespace GS

open scoped BigOperators Pointwise

universe u v

theorem MH {G : Type v} [AddCommGroup G] [DecidableEq G]
    [Fintype G] (A T : Finset G) (x : G) :
    x ∈ Hs A T ↔ x ∉ A + T := by
  simp [Hs]

end GS

end

section

namespace GS

open scoped BigOperators Pointwise

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G]

theorem Ru {A T : Finset G} {x : G} :
    0 < rC A T x ↔ x ∈ A + T := by
  classical
  rw [rC, Finset.card_pos]
  constructor
  · rintro ⟨t, ht⟩
    rcases mem_filter.mp ht with ⟨ht, Hx⟩
    exact mem_add.mpr ⟨x - t, Hx, t, ht, sub_add_cancel x t⟩
  · intro hx
    rcases mem_add.mp hx with ⟨a, ha, t, ht, rfl⟩
    exact ⟨t, mem_filter.mpr ⟨ht, by simpa using ha⟩⟩

theorem rZ {A T : Finset G} {x : G} :
    rC A T x = 0 ↔ x ∉ A + T := by
  rw [← Ru]
  omega

theorem Rm {A A' T T' : Finset G}
    (hA : A ⊆ A') (hT : T ⊆ T') (x : G) :
    rC A T x <= rC A' T' x := by
  apply Finset.card_le_card
  intro t ht
  rcases mem_filter.mp ht with ⟨ht, Hx⟩
  exact mem_filter.mpr ⟨hT ht, hA Hx⟩

section Finite

variable [Fintype G]

theorem hZ (A T : Finset G) :
    Hs A T = Finset.univ.filter (fun x => rC A T x = 0) := by
  ext x
  simp [MH, rZ]

end Finite

end GS

end

section

namespace GS.RS

open scoped BigOperators Pointwise

section CO

variable {V ι : Type*} [DecidableEq V] [DecidableEq ι]

open SP RM

open scoped Classical

theorem ess
    {κ : Type*} (T : Finset V) {θ : ℝ} (hθ : 0 <= θ) (hT1 : θ <= 1)
    (J : Finset κ) (good : κ -> Finset V -> Prop)
    (hsm : (∑ j ∈ J,
      bm T θ (fun S => if good j S then 0 else 1)) < 1) :
    ∃ S ⊆ T, ∀ j ∈ J, good j S := by
  classical
  by_contra Hn
  have HN : ∀ S, S ⊆ T ->
      (1 : ℝ) <= ∑ j ∈ J, if good j S then 0 else 1 := by
    intro S Ht
    have HB : ∃ j ∈ J, ¬ good j S := by
      by_contra h
      apply Hn
      refine ⟨S, Ht, ?_⟩
      intro j hj
      by_contra Hj
      exact h ⟨j, hj, Hj⟩
    obtain ⟨j, hj, Hj⟩ := HB
    have hn (i : κ) (_hi : i ∈ J) :
        (0 : ℝ) <= if good i S then 0 else 1 := by split_ifs <;> norm_num
    simpa only [if_neg Hj] using Finset.single_le_sum hn hj
  have hm := Bm T hθ hT1 HN
  rw [bo, bs] at hm
  linarith

end CO

end GS.RS

end

section

namespace GS.rb

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem sDc {G : Type*} [DecidableEq G] {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (support : ι -> Finset G) (weight : ι -> ℝ)
    (K θ : ℝ) (B : Finset G) :
    RM.sD I support (fun i => K * weight i) θ B =
      K * RM.sD I support weight θ B := by
  classical
  unfold RM.sD
  rw [mul_sum]
  apply sum_congr rfl
  intro i _hi
  split_ifs <;> simp [mul_assoc]

theorem SY
    {S A : Finset G} {W : G -> Finset G} {I : Finset (G × Finset G)}
    {u : G} {d M Q J : ℕ} (hI : I ⊆ rS S W d)
    (hM : ∀ t ∈ S, (W t).card <= M)
    (hA : ∀ t ∈ S, ∀ q ∈ W t, u + t - q ∈ A)
    (hQ : ∀ q ∈ S, (S.filter (fun t => u + t - q ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (B : Finset G) {K θ : ℝ} (hK : 0 <= K) (Ht : 0 < θ) :
    RM.sD I (fun i => i.2) (fun _ => K * (θ⁻¹) ^ d) θ B <=
      K * rB S.card Q J M d θ B.card := by
  rw [sDc]
  simp only [inv_pow]
  exact mul_le_mul_of_nonneg_left
    (De hI hM hA hQ hJ B Ht) hK

end GS.rb

end

section

namespace GS.PS

open scoped BigOperators Pointwise Classical

open GS.SP GS.RM

universe u v w

section Newton

theorem NN (a : ℕ -> ℝ) (L : ℕ) :
    nV a L 0 = a 0 := by
  induction L with
  | zero => simp [nV]
  | succ L ih =>
      simpa [nV, Finset.sum_range_succ] using ih

theorem cz (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    {n : ℕ} (h : L < n) : Cn a L θ n = 0 := by
  simp [Cn, Nat.not_le.mpr h]

theorem Al (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (m n : ℕ) :
    |Cn a L θ m - Cn a L θ n| <=
      2 * iB a L θ := by
  exact (abs_sub _ _).trans (by
    have hm := aL a L θ m
    have hn := aL a L θ n
    linarith)

theorem Il (a : ℕ -> ℝ) (L : ℕ) {θ A : ℝ}
    (Ht : 0 <= θ) (ha : ∀ j, j <= L -> |a j| <= A) :
    iB a L θ <= A * ∑ j ∈ range (L+1), (θ⁻¹)^j * (L.choose j : ℝ) := by
  rw [iB, abs_of_nonneg (inv_nonneg.mpr Ht), mul_sum]
  apply sum_le_sum
  intro j hj
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ha j (Finset.mem_range_succ_iff.mp hj)) (by positivity))
    (Nat.cast_nonneg _)

theorem il (a : ℕ -> ℝ) (L : ℕ) {θ A : ℝ}
    (Ht : 0 < θ) (hT1 : θ <= 1) (hA : 0 <= A)
    (ha : ∀ j, j <= L -> |a j| <= A) :
    iB a L θ <= A * (2 : ℝ) ^ L * (θ⁻¹) ^ L := by
  have hi := (one_le_inv₀ Ht).mpr hT1
  unfold iB
  rw [abs_of_nonneg (inv_nonneg.mpr Ht.le), mul_right_comm]
  apply Sb (L+1) L le_rfl (by positivity)
  intro j hj
  have Hj := Finset.mem_range_succ_iff.mp hj
  exact mul_le_mul_of_nonneg_right (mul_le_mul (ha j Hj) (pow_le_pow_right₀ hi Hj)
    (by positivity) hA) (Nat.cast_nonneg _)

noncomputable def jE (L : ℕ) (θ K : ℝ) (n : ℕ) : ℝ :=
  K * θ⁻¹ * ∑ j ∈ range L, (θ⁻¹) ^ j * (n.choose j : ℝ)

theorem jn (L : ℕ) {θ K : ℝ} (Ht : 0 <= θ) (hK : 0 <= K)
    (n : ℕ) : 0 <= jE L θ K n := by
  apply mul_nonneg (mul_nonneg hK (inv_nonneg.mpr Ht))
  exact sum_nonneg (fun j _ =>
    mul_nonneg (pow_nonneg (inv_nonneg.mpr Ht) j) (Nat.cast_nonneg _))

theorem jm (L : ℕ) {θ K : ℝ} (Ht : 0 <= θ) (hK : 0 <= K)
    {m n : ℕ} (Hn : m <= n) : jE L θ K m <= jE L θ K n := by
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (inv_nonneg.mpr Ht))
  apply sum_le_sum
  intro j _
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (inv_nonneg.mpr Ht) j)
  exact_mod_cast Nat.choose_le_choose j Hn

theorem Iv (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ) (n : ℕ) :
    iN a (L + 1) θ (n + 1) - iN a (L + 1) θ n =
      θ⁻¹ * ∑ j ∈ range (L + 1), a (j + 1) * (θ⁻¹) ^ j * (n.choose j : ℝ) := by
  unfold iN
  rw [NS]
  unfold nV
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [pow_succ]
  ring

theorem iL (a : ℕ -> ℝ) (L : ℕ) {θ A : ℝ}
    (Ht : 0 < θ) (hT1 : θ <= 1) (hA : 0 <= A)
    (ha : ∀ j, j <= L + 1 -> |a j| <= A) :
    iB a (L + 1) θ <= jE (L + 1) θ (2 * A) (L + 1) := by
  let F := ∑ j ∈ range (L+1), (θ⁻¹)^j * ((L+1).choose j : ℝ)
  have hi := (one_le_inv₀ Ht).mpr hT1
  have hj : (θ⁻¹)^L <= F := by
    have hc : (1:ℝ) <= (L+1).choose L := by exact_mod_cast Nat.choose_pos (Nat.le_succ L)
    exact (le_mul_of_one_le_right (by positivity) hc).trans (Finset.single_le_sum
      (f:=fun j => (θ⁻¹)^j * ((L+1).choose j : ℝ)) (fun _ _ => by positivity)
      (Finset.mem_range_succ_iff.mpr le_rfl))
  have hF : 0 <= F := (pow_nonneg (inv_nonneg.mpr Ht.le) L).trans hj
  refine (Il a (L+1) Ht.le ha).trans ?_
  rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, pow_succ]
  change A*(F+(θ⁻¹)^L*θ⁻¹) <= 2*A*θ⁻¹*F
  calc
    _ <= A*(F*θ⁻¹+F*θ⁻¹) := by gcongr; exact le_mul_of_one_le_right hF hi
    _ = _ := by ring

theorem Ai (a : ℕ -> ℝ) (L : ℕ) {θ A : ℝ}
    (Ht : 0 < θ) (hT1 : θ <= 1) (hA : 0 <= A)
    (ha : ∀ j, j <= L + 1 -> |a j| <= A) (n : ℕ) :
    |Cn a (L + 1) θ (n + 1) -
        Cn a (L + 1) θ n| <=
      jE (L + 1) θ (2 * A) n := by
  have hi0 : 0 <= θ⁻¹ := inv_nonneg.mpr Ht.le
  by_cases hn : n + 1 <= L + 1
  · rw [Cn, if_pos hn, Cn,
      if_pos (show n <= L + 1 by omega), Iv,
      abs_mul, abs_of_nonneg hi0]
    have hs :
        |∑ j ∈ range (L + 1), a (j + 1) * (θ⁻¹) ^ j * (n.choose j : ℝ)| <=
          A * ∑ j ∈ range (L + 1), (θ⁻¹) ^ j * (n.choose j : ℝ) := by
      calc
        _ <= ∑ j ∈ range (L + 1),
            |a (j + 1) * (θ⁻¹) ^ j * (n.choose j : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ <= ∑ j ∈ range (L + 1),
            A * ((θ⁻¹) ^ j * (n.choose j : ℝ)) := by
          apply sum_le_sum
          intro j hj
          rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg hi0,
            abs_of_nonneg (Nat.cast_nonneg (n.choose j) : (0 : ℝ) <= _)]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right (ha (j + 1) (by
            have := Finset.mem_range.mp hj
            omega)) (mul_nonneg (pow_nonneg hi0 j) (Nat.cast_nonneg _))
        _ = _ := (mul_sum ..).symm
    have hsum : 0 <= ∑ j ∈ range (L + 1), (θ⁻¹) ^ j * (n.choose j : ℝ) :=
      sum_nonneg (fun j _ =>
        mul_nonneg (pow_nonneg hi0 j) (Nat.cast_nonneg _))
    have Hr : 0 <= A * θ⁻¹ *
        ∑ j ∈ range (L + 1), (θ⁻¹) ^ j * (n.choose j : ℝ) :=
      mul_nonneg (mul_nonneg hA hi0) hsum
    unfold jE
    exact (mul_le_mul_of_nonneg_left hs hi0).trans (by nlinarith)
  · by_cases Hn : n = L + 1
    · subst n
      rw [cz a (L + 1) θ (by omega), zero_sub, abs_neg]
      exact (aL a (L + 1) θ (L + 1)).trans
        (iL a L Ht hT1 hA ha)
    · have hL : L + 1 < n := by omega
      rw [cz a (L + 1) θ (by omega),
        cz a (L + 1) θ hL, sub_self, abs_zero]
      exact jn (L + 1) Ht.le (mul_nonneg (by norm_num) hA) n

end Newton

section SV

variable {α : Type u} [DecidableEq α]

noncomputable def bV (T : Finset α) (θ : ℝ)
    (f : Finset α -> ℝ) : ℝ :=
  bm T θ (fun S => (f S) ^ 2) - (bm T θ f) ^ 2

theorem BS (T : Finset α) (θ : ℝ) (f g : Finset α -> ℝ) :
    bm T θ (fun S => f S - g S) =
      bm T θ f - bm T θ g := by
  simp only [bm, mul_sub, Finset.sum_sub_distrib]

theorem ab (T : Finset α) {θ K : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (f g : Finset α -> ℝ)
    (hfg : ∀ S, S ⊆ T -> |f S - g S| <= K) :
    |bm T θ f - bm T θ g| <= K := by
  apply abs_le.mpr
  constructor
  · have h := Bm T Ht hT1
      (f := fun _ => -K) (g := fun S => f S - g S)
      (fun S hS => (abs_le.mp (hfg S hS)).1)
    simpa only [Bc, BS] using h
  · have h := Bm T Ht hT1
      (f := fun S => f S - g S) (g := fun _ => K)
      (fun S hS => (abs_le.mp (hfg S hS)).2)
    simpa only [Bc, BS] using h

theorem bI {T : Finset α} {t : α} (ht : t ∉ T)
    (θ : ℝ) (f : Finset α -> ℝ) :
    bm (insert t T) θ f =
      (1 - θ) * bm T θ f +
        θ * bm T θ (fun S => f (insert t S)) := by
  unfold bm
  rw [Finset.sum_powerset_insert ht]
  simp only [mul_sum]
  apply congrArg₂ (· + ·)
  · apply sum_congr rfl
    intro S hS
    have Ht : t ∉ S := fun h => ht (Finset.mem_powerset.mp hS h)
    have HT : t ∉ T \ S := fun h => ht (Finset.mem_sdiff.mp h).1
    rw [bW, Finset.insert_sdiff_of_notMem T Ht,
      Finset.card_insert_of_notMem HT, pow_succ]
    unfold bW
    ring
  · apply sum_congr rfl
    intro S hS
    have Ht : t ∉ S := fun h => ht (Finset.mem_powerset.mp hS h)
    have hD : insert t T \ insert t S = T \ S := by
      ext x
      by_cases hx : x = t
      · subst x
        simp [ht]
      · simp [hx]
    rw [bW, hD, Finset.card_insert_of_notMem Ht, pow_succ]
    unfold bW
    ring

theorem Va {T : Finset α} {t : α} (ht : t ∉ T)
    (θ : ℝ) (f : Finset α -> ℝ) :
    bV (insert t T) θ f =
      (1 - θ) * bV T θ f +
      θ * bV T θ (fun S => f (insert t S)) +
      θ * (1 - θ) *
        (bm T θ (fun S => f (insert t S)) - bm T θ f) ^ 2 := by
  unfold bV
  rw [bI ht, bI ht]
  ring

theorem Bv (T : Finset α) {θ K : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (f : Finset α -> ℝ)
    (Hj : ∀ t ∈ T, ∀ S : Finset α, S ⊆ T -> t ∉ S ->
      |f (insert t S) - f S| <= K) :
    bV T θ f <= (T.card : ℝ) * θ * (1 - θ) * K ^ 2 := by
  induction T using Finset.induction_on generalizing f with
  | empty =>
      simp [bV, bm, bW]
  | @insert t T ht ih =>
      have h0 := ih f (by
        intro q hq S hS Hq
        exact Hj q (Finset.mem_insert_of_mem hq) S
          (hS.trans (Finset.subset_insert t T)) Hq)
      have h1 := ih (fun S => f (insert t S)) (by
        intro q hq S hS Hq
        have HT : q ≠ t := fun h => ht (h ▸ hq)
        have HQ : q ∉ insert t S := by simp [HT, Hq]
        have h := Hj q (Finset.mem_insert_of_mem hq) (insert t S)
          (Finset.insert_subset_insert t hS) HQ
        simpa only [Finset.insert_comm] using h)
      have Hn := ab T Ht hT1
        (fun S => f (insert t S)) f (by
          intro S hS
          exact Hj t (Finset.mem_insert_self t T) S
            (hS.trans (Finset.subset_insert t T)) (fun h => ht (hS h)))
      have hs := pow_le_pow_left₀ (abs_nonneg _) Hn 2
      rw [sq_abs] at hs
      rw [Va ht]
      refine (add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hT1))
        (mul_le_mul_of_nonneg_left h1 Ht))
        (mul_le_mul_of_nonneg_left hs (mul_nonneg Ht (sub_nonneg.mpr hT1)))).trans_eq ?_
      rw [Finset.card_insert_of_notMem ht, Nat.cast_add, Nat.cast_one]
      ring

theorem aS (A E : Finset α) (f : Finset α -> ℝ)
    (K : α -> ℝ)
    (Hj : ∀ t ∈ A, ∀ B : Finset α, B ⊆ A -> t ∉ B ->
      |f (insert t B) - f B| <= K t)
    (hEA : E ⊆ A) :
    |f (A \ E) - f A| <= ∑ t ∈ E, K t := by
  revert hEA
  induction E using Finset.induction_on with
  | empty =>
      intro _
      simp
  | @insert t E ht ih =>
      intro hEA
      have HT : t ∈ A := hEA (Finset.mem_insert_self _ _)
      have hea : E ⊆ A := fun x hx => hEA (Finset.mem_insert_of_mem hx)
      have hse : insert t (A \ insert t E) = A \ E := by
        ext x
        by_cases hx : x = t
        · subst x
          simp [HT, ht]
        · simp [hx]
      have Ht := Hj t HT (A \ insert t E) Finset.sdiff_subset (by simp)
      rw [hse] at Ht
      calc
        |f (A \ insert t E) - f A| <=
            |f (A \ insert t E) - f (A \ E)| + |f (A \ E) - f A| :=
          abs_sub_le _ _ _
        _ <= K t + ∑ s ∈ E, K s :=
          (add_le_add) (by simpa only [abs_sub_comm] using Ht) (ih hea)
        _ = ∑ s ∈ insert t E, K s := by rw [Finset.sum_insert ht]

end SV

section FF

variable {G : Type v} [AddCommGroup G] [DecidableEq G]

theorem Rr (A S : Finset G) (t x : G)
    (ht : t ∉ S) :
    rC A (insert t S) x =
      if x - t ∈ A then rC A S x + 1 else rC A S x := by
  by_cases hx : x - t ∈ A <;>
    simp [rC, Finset.filter_insert, hx, ht]

theorem FU [Fintype G] (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (A S : Finset G) : fS a L θ A S = fS a L θ S A := by
  unfold fS
  apply sum_congr rfl
  intro x _
  rw [RG.rp]

theorem AL [Fintype G] (a : ℕ -> ℝ) (L : ℕ)
    (θ : ℝ) (A S : Finset G) (t : G) (ht : t ∉ S) :
    |fS a L θ A (insert t S) - fS a L θ A S| <=
      (A.card : ℝ) * (2 * iB a L θ) := by
  classical
  unfold fS
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ x : G, (Cn a L θ (rC A (insert t S) x) -
        Cn a L θ (rC A S x))|
        <= ∑ x : G, |Cn a L θ (rC A (insert t S) x) -
            Cn a L θ (rC A S x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ x : G, if x - t ∈ A then 2 * iB a L θ else 0 := by
      apply sum_le_sum
      intro x _
      by_cases hx : x - t ∈ A
      · rw [if_pos hx]
        exact Al a L θ _ _
      · rw [Rr A S t x ht, if_neg hx,
          sub_self, abs_zero, if_neg hx]
    _ = (A.card : ℝ) * (2 * iB a L θ) := by
      rw [← Finset.sum_filter]
      simp [ta]

theorem Af [Fintype G] (a : ℕ -> ℝ) (L : ℕ)
    (θ : ℝ) (A S : Finset G) (u : G) (hu : u ∉ A) :
    |fS a L θ (insert u A) S - fS a L θ A S| <=
      (S.card : ℝ) * (2 * iB a L θ) := by
  rw [FU a L θ (insert u A) S, FU a L θ A S]
  exact AL a L θ S A u hu

theorem Fv [Fintype G] (a : ℕ -> ℝ) (L : ℕ) {θ : ℝ}
    (hθ : 0 <= θ) (hT1 : θ <= 1) (A T : Finset G) :
    bV T θ (fS a L θ A) <=
      (T.card : ℝ) * θ * (1 - θ) *
        ((A.card : ℝ) * (2 * iB a L θ)) ^ 2 := by
  apply Bv T hθ hT1
  intro t _ S _ Ht
  exact AL a L θ A S t Ht

theorem aF [Fintype G] (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (A E S : Finset G) (hEA : E ⊆ A) :
    |fS a L θ (A \ E) S - fS a L θ A S| <=
      (E.card : ℝ) * (S.card : ℝ) * (2 * iB a L θ) := by
  have h := aS A E (fun B => fS a L θ B S)
    (fun _ => (S.card : ℝ) * (2 * iB a L θ))
    (fun t _ B _ Ht => Af a L θ B S t Ht) hEA
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_assoc] using h

end FF

end GS.PS

end

end

end

section
namespace GC
open Filter Topology gp gs
noncomputable section

def cC (k : ℕ) := ⌊(k : ℝ)^(1/16 : ℝ)⌋₊
def oC (k : ℕ) := ⌊(k : ℝ)^(3/4 : ℝ)⌋₊
def bC (d k : ℕ) := (d*k*5)*(1+cN k*cC k)
def SL (L k : ℕ) := aM L * ((theta L k)⁻¹)^L
def moment (L : ℕ) := ⌈2 / alpha L⌉₊ + 1
def ro (d L : ℕ) : ℝ := 2 * (L+1 : ℕ) * (2:ℝ)^(L * moment L) * (d+L+1 : ℕ)
def rt (d L k : ℕ) : ℝ := ro d L * k * (M L k : ℝ)^(L+1)

theorem su {L : ℕ} (hL : 2 <= L) : (L:ℝ)*es L < 1/8 := by
  have h := (gT hL).sre
  have hp : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have he : (L:ℝ)*Et L = 1/4 := by unfold Et; field_simp
  linarith only [h,he]

theorem fo (e : ℝ) : ob e (fun k => (⌊(k:ℝ)^e⌋₊ : ℕ)) :=
  (po e).dom (.of_forall fun _ => ⟨Nat.cast_nonneg _,Nat.floor_le (by positivity)⟩)

theorem Cd (d L : ℕ) : ob (1-es L) (fun k => (cP d L k : ℝ)) :=
  ((po _).scale (2*d)).dom (.of_forall fun k => ⟨Nat.cast_nonneg _,Cl d L k⟩)

theorem bO (d : ℕ) : ob (27/16) (fun k => (bC d k : ℝ)) := by
  have hr := ((cco 1).raise (show (0:ℝ) <= 5/8 + 1/16 by norm_num)).add
    ((fo (5/8)).mul (fo (1/16)))
  have h := (oo.mul hr).scale (d * 5)
  convert h using 1
  · norm_num
  · funext k
    simp [bC, cN, cC]
    ring

theorem OR (L : ℕ) : ob (es L * L) (SL L) :=
  ((iO L).pow L).scale (aM L)

theorem rro (d : ℕ) {L : ℕ} (hL : 2 <= L) :
    ob (1 + alpha L * (L+1 : ℕ)) (rt d L) := by
  have h := (oo.mul ((MO hL).pow (L+1))).scale (ro d L)
  change ob _ (fun k : ℕ => ro d L * k * (M L k : ℝ)^(L+1))
  simpa only [mul_assoc] using h

theorem pX {m : ℕ} (hm : 1 <= m) (L : ℕ) :
    (∑ j ∈ Finset.range L, ((m-1).choose j : ℝ)) <= (L:ℝ)*(m:ℝ)^L := by
  calc
    _ <= ∑ _j ∈ Finset.range L, (m:ℝ)^L := by
      apply Finset.sum_le_sum
      intro j hj
      exact_mod_cast (Nat.choose_le_pow (m-1) j).trans
        ((Nat.pow_le_pow_left (Nat.sub_le _ _) _).trans (Nat.pow_le_pow_right (by omega) (Finset.mem_range.mp hj).le))
    _ = _ := by simp

theorem Mk (L : ℕ) :
    ob (2-delta L) (fun k => (mA L k : ℝ)) := fo _

structure DB (d L k : ℕ) (β : ℝ) : Prop where
  exc : (mA L k : ℝ) + (bC d k : ℝ) + 5*(cP d L k : ℝ)^2 <= (k:ℝ)^2/4
  mas : SL L k * ((mA L k : ℝ) + (bC d k : ℝ)) <= β*(k:ℝ)^2/16
  score : (30*cN k : ℕ)*(cP d L k : ℝ)*(2*SL L k) +
    (Bd L k : ℝ)*((L:ℝ)*rt d L k) +
    2*SL L k*(mA L k : ℝ) <= 3*β*(k:ℝ)^2/64

theorem ED (d : ℕ) {L : ℕ} {β : ℝ} (hL : 2 <= L) (hβ : 0 < β) :
    ∀ᶠ k : ℕ in atTop, DB d L k β := by
  have g := gT hL
  have hl := su hL
  have hp : (0:ℝ) < alpha L := g.aP
  have hn := (Mk L).small (b := 2) (by linarith [g.da]) (c := 1/16) (by norm_num)
  have HB := (bO d).small (b := 2) (by norm_num) (c := 1/16) (by norm_num)
  have Hr := (((Cd d L).pow 2).scale 5).small (b := 2)
    (by push_cast; linarith [g.sT]) (c := 1/16) (by norm_num)
  have Hk := ((OR L).mul (Mk L)).small (b := 2)
    (by linarith [g.SK]) (c := β/64) (by positivity)
  have hLO := ((OR L).mul (bO d)).small (b := 2)
    (by linarith) (c := β/64) (by positivity)
  have Hn := ((((fo (5/8)).mul (Cd d L)).mul (OR L)).scale 60).small
    (b := 2) (by linarith [g.sT]) (c := β/128) (by positivity)
  have HR := (((bbo hL).mul (rro d hL)).scale L).small (b := 2)
    (by unfold dP; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg L) hp.le])
    (c := β/128) (by positivity)
  filter_upwards [hn,HB,Hr,Hk,hLO,Hn,HR] with k h1 h2 h3 h4 h5 h6 h7
  simp only [Real.rpow_two] at h1 h2 h3 h4 h5 h6 h7
  change 60 * ((cN k : ℝ) * (cP d L k : ℝ) * SL L k) <= _ at h6
  constructor
  · linarith
  · linarith only [h4,h5,mul_nonneg hβ.le (sq_nonneg (k:ℝ))]
  · push_cast
    linarith

end
end GC

end


section
section

namespace GS

namespace WC

open scoped BigOperators FinsetFamily

universe u v

open SP

section wc

variable {α : Type u} {ι : Type v} [DecidableEq α]

theorem wS (I : Finset ι) (support : ι -> Finset α)
    (weight : ι -> ℝ) (θ : ℝ) :
    wO I support weight θ =
      ∑ i ∈ I, ∑ j ∈ I,
        if Disjoint (support i) (support j) then 0 else
          weight i * weight j * θ ^ (support i ∪ support j).card := by
  classical
  unfold wO lO
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : Disjoint (support i) (support j) <;> simp [h, mul_assoc]

end wc

end WC

end GS

end

section

namespace GS

namespace SM

open scoped BigOperators Pointwise

open DP cm

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem mf {G : Type*} [AddCommGroup G] [DecidableEq G] (d : SD G)
    (x t : G) : t ∈ Fs d x ↔ t ∈ d.2.2.2 /\ x - t ∈ ss d := by
  simp [Fs]

theorem cf {G : Type*} [AddCommGroup G] [DecidableEq G] (d : SD G) (x : G) :
    (Fs d x).card = sC d x := rfl

theorem eH (d : SD G)
    (x : G) (hx : x ∈ eT d) : 0 < sC d x := by
  classical
  obtain ⟨t, ht, q, hq, hD, hnot⟩ := (Finset.mem_filter.mp hx).2
  rw [← cf]
  exact Finset.card_pos.mpr ⟨t, ht⟩

theorem LM (d : SD G)
    (L : ℕ) (i : G × Finset G) (hi : i ∈ nL d L) :
    i.2.image (fun u => i.1 - u) ⊆ d.2.2.2 := by
  intro t ht
  rcases Finset.mem_image.mp ht with ⟨u, hu, rfl⟩
  have Hr := ((mn d L i).mp hi).2.1 hu
  rcases Finset.mem_image.mp (Finset.mem_inter.mp Hr).1 with ⟨s, hs, hsu⟩
  rw [← hsu]
  simpa using hs

theorem As (a : ℕ -> ℝ) (θ : ℝ)
    (d : SD G) (Y : Finset G)
    (i : G × Finset G) :
    |sw a θ d Y i| <=
      |PS.Sc a θ (sC d i.1) i.2.card| := by
  classical
  unfold sw
  split_ifs
  · simp
  · by_cases hw : 0 <= PS.Sc a θ (sC d i.1) i.2.card
    · rw [min_eq_right hw, abs_zero]
      exact abs_nonneg _
    · rw [min_eq_left (le_of_not_ge hw)]
  · exact le_rfl

theorem Pw (a : ℕ -> ℝ) (θ : ℝ)
    (d : SD G) (Y : Finset G)
    (i : G × Finset G) :
    pW a θ d Y i <=
      |PS.Sc a θ (sC d i.1) i.2.card| := by
  exact (max_le (le_abs_self _) (abs_nonneg _)).trans (As a θ d Y i)

theorem Nw (a : ℕ -> ℝ) (θ : ℝ)
    (d : SD G) (Y : Finset G)
    (i : G × Finset G) :
    nW a θ d Y i <=
      |PS.Sc a θ (sC d i.1) i.2.card| := by
  exact (max_le (neg_le_abs _) (abs_nonneg _)).trans (As a θ d Y i)

end SM

end GS

end

end


section
namespace GC
open Filter Topology gp gs
noncomputable section

theorem Vs (d : ℕ) {L : ℕ} {β : ℝ} (hL : 2 <= L) (hβ : 0 < β) :
    ∀ᶠ k : ℕ in atTop,
      (d:ℝ)*k*theta L k * ((k:ℝ)*(2*SL L k))^2 <= (1/10)* (β*(k:ℝ)^2/256)^2 := by
  have h := (((oo.scale d).mul (po (-es L))).mul
    ((oo.mul ((OR L).scale 2)).pow 2)).small (b := 4)
    (by push_cast; linarith [(gT hL).ssv]) (c := (1/10)*(β/256)^2) (by positivity)
  filter_upwards [h] with k hk
  change (d:ℝ)*k*theta L k * ((k:ℝ)*(2*SL L k))^2 <= (1/10)*(β/256)^2*(k:ℝ)^(4:ℝ) at hk
  rw [show (4:ℝ) = ((4:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hk
  linarith only [hk]

theorem ees (d : ℕ) {L : ℕ} {β R : ℝ} (hL : 2 <= L) (hβ : 0 < β) (hR : 0 < R) :
    ∀ᶠ k : ℕ in atTop, 5*((d:ℝ)*k)^2 * theta L k *
      (∑ j ∈ Finset.range L, ((M L k-1).choose j : ℝ)) <=
      (1/10)*(β*(k:ℝ)^2/(16*R)) := by
  have h := (((oo.scale d).pow 2).scale 5).mul (po (-es L))
  have hv := (h.mul (((MO hL).pow L).scale L)).small (b := 2)
    (by unfold es; push_cast; nlinarith [(gT hL).aP,
      mul_nonneg (Nat.cast_nonneg L) (gT hL).aP.le])
    (c := (1/10)*(β/(16*R))) (by positivity)
  filter_upwards [hv,eventually_ge_atTop 1] with k hk Hk
  rw [Real.rpow_two] at hk
  have hp := pX (show 1 <= M L k by exact_mod_cast Mo hL Hk) L
  refine (mul_le_mul_of_nonneg_left hp (by unfold theta; positivity)).trans ?_
  change 5*((d:ℝ)*k)^2 * theta L k * (L*(M L k:ℝ)^L) <= (1/10)*(β/(16*R))*(k:ℝ)^2 at hk
  exact hk.trans_eq (by ring)

theorem sss {d L : ℕ} (hd : 0 < d) (hL : 2 <= L) :
    ∀ᶠ k : ℕ in atTop, (((d*k:ℕ):ℝ)*theta L k)^(-1/2:ℝ) <= 1/10 := by
  have h := (Nt (show 0 < 1-es L by
    linarith [(gT hL).Eo,(gT hL).rH])).const_mul_atTop (by exact_mod_cast hd : (0:ℝ)<d)
  have hli := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/2)).comp h
  filter_upwards [hli.eventually_le_const (by norm_num : (0:ℝ)<1/10),eventually_ge_atTop 1] with k hk Hk
  change ((d:ℝ)*Ss L k)^(-(1/2):ℝ) <= _ at hk
  simpa only [Se Hk,Nat.cast_mul,mul_assoc,neg_div] using hk

end
end GC

end


section
open Finset (mem_filter mem_sdiff range sum_congr sum_filter sum_le_sum sum_nonneg)
section
section

namespace GS.MD

open scoped BigOperators Pointwise

open PS

universe u

variable {G : Type u} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def rr (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (A S X : Finset G) : ℝ :=
  ∑ x ∈ Finset.univ \ X, Cn a L θ (rC A S x)

noncomputable def ri (L : ℕ) (θ K : ℝ)
    (A S X : Finset G) (u : G) : ℝ :=
  ∑ t ∈ S.filter (fun t => u + t ∉ X),
    jE L θ K (rC A S (u + t) - 1)

theorem fm (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (A S X : Finset G) :
    fS a L θ A S = rr a L θ A S X +
      ∑ x ∈ X, Cn a L θ (rC A S x) := by
  exact (Finset.sum_sdiff (Finset.subset_univ X)).symm

theorem Md {G : Type*} [AddCommGroup G] [DecidableEq G] (a : ℕ -> ℝ) (L : ℕ) (θ : ℝ)
    (A B S X : Finset G) :
    |(∑ x ∈ X, Cn a L θ (rC B S x)) -
        ∑ x ∈ X, Cn a L θ (rC A S x)| <=
      2 * iB a L θ * (X.card : ℝ) := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  simpa [mul_comm] using X.sum_le_card_nsmul _ _ fun x _ => Al a L θ
    (rC B S x) (rC A S x)

theorem ar (a : ℕ -> ℝ) (L : ℕ)
    (hL : 1 <= L) {θ C : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (hC : 0 <= C)
    (ha : ∀ j, j <= L -> |a j| <= C)
    (A B S X : Finset G) (u : G) (hBA : B ⊆ A) (Hu : u ∈ A) (HU : u ∉ B) :
    |rr a L θ (insert u B) S X - rr a L θ B S X| <=
      ri L θ (2 * C) A S X u := by
  classical
  have Hr (x : G) : rC (insert u B) S x =
      if x - u ∈ S then rC B S x + 1 else rC B S x := by
    rw [RG.rp (insert u B) S,
      Rr S B u x HU,
      RG.rp S B]
  have HR (n : ℕ) :
      |Cn a L θ (n + 1) - Cn a L θ n| <=
        jE L θ (2 * C) n := by
    have h := Ai a (L - 1) Ht hT1 hC
      (fun j hj => ha j (by omega)) n
    simpa only [Nat.sub_add_cancel hL] using h
  have hK : 0 <= 2 * C := mul_nonneg (by norm_num) hC
  unfold rr
  rw [← Finset.sum_sub_distrib]
  calc
    _ <= ∑ x ∈ Finset.univ \ X,
        |Cn a L θ (rC (insert u B) S x) -
          Cn a L θ (rC B S x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ <= ∑ x ∈ Finset.univ \ X, if x - u ∈ S then
        jE L θ (2 * C) (rC A S x - 1) else 0 := by
      apply sum_le_sum
      intro x _
      rw [Hr]
      by_cases hx : x - u ∈ S
      · rw [if_pos hx, if_pos hx]
        have HN : rC B S x + 1 <= rC A S x := by
          have h := Rm
            (Finset.insert_subset_iff.mpr ⟨Hu, hBA⟩) (Finset.Subset.refl S) x
          rw [Hr, if_pos hx] at h
          exact h
        exact (HR _).trans
          (jm L Ht.le hK (by omega))
      · rw [if_neg hx, if_neg hx, sub_self, abs_zero]
    _ = ri L θ (2 * C) A S X u := by
      unfold ri
      rw [← sum_filter]
      refine Finset.sum_bij (fun x _ => x - u) ?_ ?_ ?_ ?_
      · intro x hx
        rcases mem_filter.mp hx with ⟨HX, hhS⟩
        apply mem_filter.mpr
        refine ⟨hhS, ?_⟩
        have Hn : u + (x - u) = x := by abel
        rw [Hn]
        exact (mem_sdiff.mp HX).2
      · intro x _ y _ Hy
        exact sub_left_inj.mp Hy
      · intro t ht
        rcases mem_filter.mp ht with ⟨HT, Hx⟩
        refine ⟨u + t, mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
        · exact mem_sdiff.mpr ⟨Finset.mem_univ _, Hx⟩
        · simpa only [add_sub_cancel_left] using HT
        · exact add_sub_cancel_left u t
      · intro x _
        have hx : u + (x - u) = x := by abel
        rw [hx]

theorem AI (a : ℕ -> ℝ) (L : ℕ)
    (hL : 1 <= L) {θ C : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (hC : 0 <= C)
    (ha : ∀ j, j <= L -> |a j| <= C)
    (A E S X : Finset G) (hEA : E ⊆ A) :
    |rr a L θ (A \ E) S X - rr a L θ A S X| <=
      ∑ u ∈ E, ri L θ (2 * C) A S X u := by
  exact aS A E (fun B => rr a L θ B S X)
    (ri L θ (2 * C) A S X)
    (fun u hu B hBA Hu =>
      ar a L hL Ht hT1 hC ha A B S X u hBA hu Hu)
    hEA

theorem af (a : ℕ -> ℝ) (L : ℕ)
    (hL : 1 <= L) {θ C : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1) (hC : 0 <= C)
    (ha : ∀ j, j <= L -> |a j| <= C)
    (A E S X : Finset G) (hEA : E ⊆ A) :
    |fS a L θ (A \ E) S - fS a L θ A S| <=
      (∑ u ∈ E, ri L θ (2 * C) A S X u) +
        2 * iB a L θ * (X.card : ℝ) := by
  rw [fm a L θ (A \ E) S X, fm a L θ A S X,
    (add_sub_add_comm)]
  exact (abs_add_le ..).trans (add_le_add
    (AI a L hL Ht hT1 hC ha A E S X hEA)
    (Md a L θ A (A \ E) S X))

theorem fSd (a : ℕ -> ℝ) (L : ℕ)
    (hL : 1 <= L) {θ C K : ℝ} (Ht : 0 < θ) (hT1 : θ <= 1)
    (hC : 0 <= C) (hK : 0 <= K) (ha : ∀ j, j <= L -> |a j| <= C)
    (A E S X : Finset G) (b : ℕ) (hEA : E ⊆ A) (HB : E.card <= b)
    (Hn : ∀ u ∈ E, ri L θ (2 * C) A S X u <= K) :
    fS a L θ (A \ E) S <= fS a L θ A S +
      (b : ℝ) * K + 2 * iB a L θ * (X.card : ℝ) := by
  have h := (le_abs_self (fS a L θ (A \ E) S - fS a L θ A S)).trans
    (af a L hL Ht hT1 hC ha A E S X hEA)
  have hsum : (∑ u ∈ E, ri L θ (2 * C) A S X u) <= (b : ℝ) * K := by
    calc
      _ <= ∑ _u ∈ E, K := sum_le_sum Hn
      _ = (E.card : ℝ) * K := by simp
      _ <= (b : ℝ) * K := mul_le_mul_of_nonneg_right (by exact_mod_cast HB) hK
  linarith

end GS.MD

end

section

namespace GS.SI

open scoped BigOperators Pointwise Classical

open PS SP rb

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def sR (A T X : Finset G) (u t : G) : Finset G :=
  if u + t ∈ X then ∅ else T.filter (fun q => u + t - q ∈ A)

theorem sRc (A T X : Finset G) (u : G) (M : ℕ)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M) (t : G) :
    (sR A T X u t).card <= M := by
  by_cases hx : u + t ∈ X
  · simp [sR, hx]
  · simpa only [sR, if_neg hx, rC] using hM (u + t) hx

theorem Ge (A T X : Finset G) (u t q : G)
    (hq : q ∈ sR A T X u t) : u + t - q ∈ A := by
  by_cases hx : u + t ∈ X
  · simp [sR, hx] at hq
  · exact (mem_filter.mp (show q ∈ T.filter (fun q => u+t-q ∈ A) by simpa [sR,hx] using hq)).2

theorem Sw (A T X S : Finset G) (u t : G) (Ht : S ⊆ T)
    (hx : u + t ∉ X) :
    sR A T X u t ∩ S = S.filter (fun q => u + t - q ∈ A) := by
  ext q
  simp only [sR, if_neg hx, Finset.mem_inter, mem_filter]
  exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨Ht h.1,h.2⟩,h.1⟩⟩

theorem srS (E S : Finset G) (W : G -> Finset G) (d : ℕ)
    (hSE : S ⊆ E) :
    (rS E W d).filter (fun i => i.2 ⊆ S) = rS S W d := by
  ext i
  simp only [mem_filter, mR]
  constructor
  · rintro ⟨⟨HT, qw, Hr, Hq⟩, QS⟩
    exact ⟨QS Hq, Finset.subset_inter (qw.trans Finset.inter_subset_left) QS,
      Hr, Hq⟩
  · rintro ⟨Ht, QW, Hr, Hq⟩
    exact ⟨⟨hSE Ht, Finset.subset_inter (QW.trans Finset.inter_subset_left)
      ((QW.trans Finset.inter_subset_right).trans hSE), Hr, Hq⟩,
      QW.trans Finset.inter_subset_right⟩

theorem csr (A T X S : Finset G) (u : G) (j : ℕ)
    (Ht : S ⊆ T) (hu : u ∈ A) :
    (rS S (sR A T X u) (j + 1)).card =
      ∑ t ∈ S.filter (fun t => u + t ∉ X),
        (rC A S (u + t) - 1).choose j := by
  have Hr : (rS S (sR A T X u) (j + 1)).card =
      ∑ t ∈ S, (((sR A T X u t ∩ S).powersetCard (j + 1)).filter
        (fun Q => {t} ⊆ Q)).card := by
    have heq : rS S (sR A T X u) (j + 1) =
        RS.lR S (fun t =>
          ((sR A T X u t ∩ S).powersetCard (j + 1)).filter
            (fun Q => {t} ⊆ Q)) := by
      ext ⟨t, Q⟩
      simp only [mR, RS.ML, mem_filter,
        Finset.mem_powersetCard, Finset.singleton_subset_iff]
      tauto
    rw [heq, RS.cR]
  rw [Hr, sum_filter]
  apply sum_congr rfl
  intro t ht
  by_cases hx : u + t ∈ X
  · simp [sR, hx]
  · rw [if_pos hx]
    have HT : {t} ⊆ sR A T X u t ∩ S := by
      apply Finset.singleton_subset_iff.mpr
      rw [Sw A T X S u t Ht hx]
      exact mem_filter.mpr ⟨ht, by simpa only [add_sub_cancel_right] using hu⟩
    rw [Finset.card_filter_powersetCard_subset {t}
      (sR A T X u t ∩ S) (j + 1) HT (by simp)]
    rw [Sw A T X S u t Ht hx]
    simp only [Finset.card_singleton, Nat.add_sub_cancel]
    rfl

noncomputable def Sd (E A T X : Finset G) (u : G) (d : ℕ)
    (θ K : ℝ) (S : Finset G) : ℝ :=
  cS (rS E (sR A T X u) d)
    (fun i => i.2) (fun _ => K * (θ⁻¹) ^ d) S

theorem SG (E A T X S : Finset G) (u : G) (j : ℕ)
    (θ K : ℝ) (hSE : S ⊆ E) (Ht : S ⊆ T) (hu : u ∈ A) :
    Sd E A T X u (j + 1) θ K S =
      ∑ t ∈ S.filter (fun t => u + t ∉ X),
        K * (θ⁻¹) ^ (j + 1) *
          ((rC A S (u + t) - 1).choose j : ℝ) := by
  unfold Sd
  rw [RS.cQ, srS E S _ _ hSE,
    csr A T X S u j Ht hu, Nat.cast_sum, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => mul_comm _ _

variable [Fintype G]

theorem rII {G : Type*} [AddCommGroup G] [DecidableEq G] (A B S X : Finset G) (u : G) (L : ℕ)
    {θ K : ℝ} (Ht : 0 <= θ) (hK : 0 <= K) (hBA : B ⊆ A) :
    MD.ri L θ K B S X u <=
      MD.ri L θ K A S X u := by
  apply sum_le_sum
  intro t _
  exact jm L Ht hK
    (Nat.sub_le_sub_right (Rm hBA (Finset.Subset.refl S) (u + t)) 1)

theorem rq {G : Type*} [AddCommGroup G] [DecidableEq G]
    (E A T X S : Finset G) (u : G) (L : ℕ) (θ K : ℝ)
    (hSE : S ⊆ E) (Ht : S ⊆ T) (hu : u ∈ A) :
    MD.ri L θ K A S X u =
      ∑ j ∈ range L, Sd E A T X u (j + 1) θ K S := by
  simp_rw [SG E A T X S u _ θ K hSE Ht hu]
  rw [Finset.sum_comm]
  unfold MD.ri
  apply sum_congr rfl
  intro t _
  unfold jE
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  rw [pow_succ]
  ring

theorem sG {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A T D X : Finset G} {M d Q J nR : ℕ} {θ K : ℝ}
    (hT : T.card <= nR)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M)
    (hQ : ∀ v : G, v ∉ D -> (T.filter (fun t => t - v ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (Ht : 0 < θ) (hK : 0 <= K) (u : G) (B : Finset G) :
    RM.sD
        (rS (RS.Es T D u) (sR A T X u) d)
        (fun i => i.2) (fun _ => K * (θ⁻¹) ^ d) θ B <=
      K * rB nR Q J M d θ B.card := by
  have hc : (RS.Es T D u).card <= nR :=
    (Finset.card_le_card (RS.ES T D u)).trans hT
  exact (SY (Finset.Subset.refl _)
    (fun t _ => sRc A T X u M hM t)
    (fun t _ q hq => Ge A T X u t q hq)
    (RS.Ec hQ u) hJ B hK Ht).trans
    (mul_le_mul_of_nonneg_left
      (RS.de hc Q J M d B.card Ht.le) hK)

theorem fsD {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A E0 T D X : Finset G} {M d Q J nR z : ℕ} {θ K t : ℝ}
    (hT : T.card <= nR)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M)
    (hQ : ∀ v : G, v ∉ D -> (T.filter (fun s => s - v ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 0 <= K) (ht : 0 < t) (hz : 1 <= z)
    {u : G} (hu : u ∈ A \ E0) :
    bm T θ (fun S =>
      if u ∉ pI A E0 S D /\
          t < Sd (RS.Es T D u) A T X u d θ K S
        then 1 else 0) <=
      ((∑ j ∈ range (d + 1), ((d * z).choose j : ℝ) *
        (K * rB nR Q J M d θ j)) / t) ^ z := by
  let V := RG.oS T D u
  let E := RS.Es T D u
  let Z := Sd E A T X u d θ K
  have Hv : V ⊆ T := Finset.filter_subset _ _
  have Hn : ∀ S, S ⊆ T ->
      (if u ∉ pI A E0 S D /\ t < Z S then (1 : ℝ) else 0) <=
        (if Disjoint V S /\ t < Z S then 1 else 0) := by
    intro S hST
    by_cases HB : u ∉ pI A E0 S D /\ t < Z S
    · have HV : Disjoint V S :=
        (RS.fa hST (mem_sdiff.mp hu).1
          (mem_sdiff.mp hu).2).mp HB.1
      simp only [if_pos HB, if_pos (And.intro HV HB.2), le_refl]
    · rw [if_neg HB]
      split_ifs <;> norm_num
  calc
    _ <= bm T θ (fun S => if Disjoint V S /\ t < Z S then 1 else 0) :=
      Bm T Ht.le hT1 Hn
    _ <= bm E θ (fun S => if t < Z S then 1 else 0) :=
      RS.sj Hv Ht.le hT1 (fun S => t < Z S)
    _ <= _ := by
      apply RS.tA E
        (rS E (sR A T X u) d) (fun i => i.2)
        (fun _ => K * (θ⁻¹) ^ d) Ht.le hT1 ht
        (fun _i hi => Rd hi)
        (fun _i _hi => mul_nonneg hK (pow_nonneg (inv_nonneg.mpr Ht.le) d)) d z hz
        (fun _i hi => le_of_eq (mR.mp hi).2.2.1)
      · intro j
        exact mul_nonneg hK (RS.rn _ _ _ _ _ _ Ht.le)
      · intro j hj
        rw [RS.RL _ _ _ _ _ _ _ hj, mul_zero]
      · intro B
        exact sG hT hM hQ hJ Ht hK u B

theorem frI {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    {A E0 T D X : Finset G} {L M Q J nR z : ℕ} {θ K : ℝ}
    (threshold : ℕ -> ℝ)
    (hT : T.card <= nR)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M)
    (hQ : ∀ v : G, v ∉ D -> (T.filter (fun s => s - v ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (hθ : 0 < θ) (hT1 : θ <= 1) (hK : 0 <= K)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) (hz : 1 <= z)
    {u : G} (hu : u ∈ A \ E0) :
    bm T θ (fun S =>
      if u ∉ pI A E0 S D /\
          (∑ j ∈ range L, threshold (j + 1)) <
            MD.ri L θ K A S X u
        then 1 else 0) <=
      ∑ j ∈ range L,
        ((∑ r ∈ range (j + 1 + 1), (((j + 1) * z).choose r : ℝ) *
          (K * rB nR Q J M (j + 1) θ r)) /
            threshold (j + 1)) ^ z := by
  let E := RS.Es T D u
  let Dg (j : ℕ) (S : Finset G) :=
    u ∉ pI A E0 S D /\
      threshold (j + 1) < Sd E A T X u (j + 1) θ K S
  have Hn : ∀ S, S ⊆ T ->
      (if u ∉ pI A E0 S D /\
          (∑ j ∈ range L, threshold (j + 1)) <
            MD.ri L θ K A S X u
        then (1 : ℝ) else 0) <=
      ∑ j ∈ range L, if Dg j S then 1 else 0 := by
    intro S Ht
    by_cases HB : u ∉ pI A E0 S D /\
        (∑ j ∈ range L, threshold (j + 1)) <
          MD.ri L θ K A S X u
    · rw [if_pos HB]
      have Hv := (RS.fa Ht
        (mem_sdiff.mp hu).1 (mem_sdiff.mp hu).2).mp HB.1
      have hSE : S ⊆ E := RS.EL Ht Hv
      have hsum := HB.2
      rw [rq E A T X S u L θ K
        hSE Ht (mem_sdiff.mp hu).1] at hsum
      obtain ⟨j, hj, hHI⟩ : ∃ j ∈ range L,
          threshold (j + 1) < Sd E A T X u (j + 1) θ K S := by
        by_contra! h
        exact (not_le_of_gt hsum) (sum_le_sum h)
      have Hj : Dg j S := ⟨HB.1, hHI⟩
      simpa only [if_pos Hj] using
        (Finset.single_le_sum (f := fun j => if Dg j S then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) hj)
    · rw [if_neg HB]
      exact sum_nonneg (fun j _ => by split_ifs <;> norm_num)
  calc
    _ <= bm T θ
        (fun S => ∑ j ∈ range L, if Dg j S then 1 else 0) :=
      Bm T hθ.le hT1 Hn
    _ = ∑ j ∈ range L,
        bm T θ (fun S => if Dg j S then 1 else 0) :=
      bs _ _ _ _
    _ <= _ := by
      apply sum_le_sum
      intro j hj
      exact fsD hT hM hQ hJ hθ hT1 hK (ht j hj) hz hu

noncomputable def ib (L M Q J nR z : ℕ) (θ K : ℝ)
    (threshold : ℕ -> ℝ) : ℝ :=
  ∑ j ∈ range L,
    ((∑ r ∈ range (j + 1 + 1), (((j + 1) * z).choose r : ℝ) *
      (K * rB nR Q J M (j + 1) θ r)) /
        threshold (j + 1)) ^ z

theorem It (L M Q J nR z : ℕ) {θ K : ℝ}
    (Ht : 0 <= θ) (hK : 0 <= K) (threshold : ℕ -> ℝ)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) :
    0 <= ib L M Q J nR z θ K threshold := by
  apply sum_nonneg
  intro j hj
  apply pow_nonneg
  apply div_nonneg _ (ht j hj).le
  apply sum_nonneg
  intro r _
  exact mul_nonneg (Nat.cast_nonneg _)
    (mul_nonneg hK (RS.rn _ _ _ _ _ _ Ht))

theorem AR
    {A E0 T D X : Finset G} {L M Q J nR z : ℕ} {θ K : ℝ}
    (threshold : ℕ -> ℝ)
    (hT : T.card <= nR)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M)
    (hQ : ∀ v : G, v ∉ D -> (T.filter (fun s => s - v ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hK : 0 <= K)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) (hz : 1 <= z) :
    bm T θ (fun S => if
        ∃ u ∈ A \ E0, u ∉ pI A E0 S D /\
          (∑ j ∈ range L, threshold (j + 1)) <
            MD.ri L θ K A S X u
        then 1 else 0) <=
      (A.card : ℝ) * ib L M Q J nR z θ K threshold := by
  let bd (u : G) (S : Finset G) := u ∉ pI A E0 S D /\
    (∑ j ∈ range L, threshold (j + 1)) <
      MD.ri L θ K A S X u
  have Hn : ∀ S, S ⊆ T ->
      (if ∃ u ∈ A \ E0, bd u S then (1 : ℝ) else 0) <=
        ∑ u ∈ A \ E0, if bd u S then 1 else 0 := by
    intro S _hS
    by_cases HB : ∃ u ∈ A \ E0, bd u S
    · rw [if_pos HB]
      obtain ⟨u, hu, HB⟩ := HB
      simpa only [if_pos HB] using
        (Finset.single_le_sum (f := fun u => if bd u S then (1 : ℝ) else 0)
          (fun u _ => by split_ifs <;> norm_num) hu)
    · rw [if_neg HB]
      exact sum_nonneg (fun u _ => by split_ifs <;> norm_num)
  calc
    _ <= bm T θ
        (fun S => ∑ u ∈ A \ E0, if bd u S then 1 else 0) :=
      Bm T Ht.le hT1 Hn
    _ = ∑ u ∈ A \ E0, bm T θ
        (fun S => if bd u S then 1 else 0) := bs _ _ _ _
    _ <= ∑ _u ∈ A \ E0, ib L M Q J nR z θ K threshold := by
      apply sum_le_sum
      intro u hu
      exact frI threshold hT hM hQ hJ Ht hT1 hK ht hz hu
    _ = ((A \ E0).card : ℝ) * ib L M Q J nR z θ K threshold := by
      simp only [Finset.sum_const, nsmul_eq_mul]
    _ <= _ := mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card Finset.sdiff_subset))
      (It _ _ _ _ _ _ Ht.le hK threshold ht)

end GS.SI

end

end

end

