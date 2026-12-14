import Conjectures.Goldbach.AntCycloOddPrimePidMitsuiTernary.Basic
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TruncatedSupport
import Mathlib
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.WindowSifting
import Conjectures.Goldbach.Maynard2020IncompleteNormFormsAsymptotic4k.TypeIIReduction

namespace MaynardBilinear

open NumberField Finset CMGold
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {α : Type*}

theorem cofactor_mem {D J : Ideal (𝓞 K)} {X : ℕ} (h : D * J ∈ idealBall K X) :
    J ∈ idealBall K X := by
  obtain ⟨hne,hsize⟩ := mem_idealBall.mp h
  have hp : 0 < (D*J).absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hne)
  have hd : J.absNorm ∣ (D*J).absNorm := map_dvd Ideal.absNorm (dvd_mul_left J D)
  exact mem_idealBall.mpr ⟨fun hz => hne (by rw [hz,mul_zero]), (Nat.le_of_dvd hp hd).trans hsize⟩

theorem cofactor_sum_eq (W : Finset (Ideal (𝓞 K))) (X : ℕ) (hW : W ⊆ idealBall K X)
    (D : Ideal (𝓞 K)) (hD : D ≠ 0) (h : Ideal (𝓞 K) → ℝ) :
    (∑ I ∈ W with D ∣ I, h I) = ∑ J ∈ idealBall K X with D * J ∈ W, h (D * J) := by
  classical
  symm
  apply sum_bij (fun J _ => D*J)
  · exact fun J hJ => mem_filter.mpr ⟨(mem_filter.mp hJ).2,dvd_mul_right D J⟩
  · exact fun _ _ _ _ he => mul_left_cancel₀ hD he
  · intro I hI
    obtain ⟨hw,J,rfl⟩ := mem_filter.mp hI
    exact ⟨J,mem_filter.mpr ⟨cofactor_mem (hW hw),hw⟩,rfl⟩
  · exact fun _ _ => rfl

theorem divisor_sum_eq (W : Finset (Ideal (𝓞 K))) (X : ℕ) (hW : W ⊆ idealBall K X)
    (A : Finset α) (D : α → Ideal (𝓞 K)) (hD : ∀ a ∈ A, D a ≠ 0)
    (H : α → Ideal (𝓞 K) → ℝ) :
    (∑ I ∈ W, ∑ a ∈ A with D a ∣ I, H a I) =
      ∑ a ∈ A, ∑ J ∈ idealBall K X with D a * J ∈ W, H a (D a * J) := by
  calc
    _ = ∑ a ∈ A, ∑ I ∈ W with D a ∣ I, H a I := by
      simp only [sum_filter]
      rw [sum_comm]
    _ = _ := sum_congr rfl fun a ha => cofactor_sum_eq W X hW (D a) (hD a ha) (H a)

theorem divisor_sum_filter_eq (W : Finset (Ideal (𝓞 K))) (X : ℕ) (hW : W ⊆ idealBall K X)
    (A : Finset α) (D : α → Ideal (𝓞 K)) (hD : ∀ a ∈ A, D a ≠ 0)
    (H : α → Ideal (𝓞 K) → ℝ) (P : α → Ideal (𝓞 K) → Prop) :
    (∑ I ∈ W, ∑ a ∈ A with D a ∣ I ∧ P a I, H a I) =
      ∑ a ∈ A, ∑ J ∈ idealBall K X with D a * J ∈ W ∧ P a (D a * J), H a (D a * J) := by
  classical
  simpa only [sum_filter,ite_and] using
    divisor_sum_eq W X hW A D hD (fun a I => if P a I then H a I else 0)

end MaynardBilinear

namespace MaynardBilinear

open Finset NumberField
open scoped Classical

theorem finite_rank {α : Type*} (T : Finset α) (f : α → ℕ) :
    ∃ l : α → ℕ, Set.InjOn l ↑T ∧
      (∀ p ∈ T, ∀ q ∈ T, f p < f q → l p < l q) ∧ (∀ p ∈ T, l p < T.card) := by
  classical
  let e := Fintype.equivFin T
  let pos := fun p => if h : p ∈ T then (e ⟨p,h⟩).val else 0
  let key := fun p => f p * T.card + pos p
  let S := fun p => T.filter fun q => key q < key p
  have hs (p q : α) (hp : p ∈ T) (hlt : key p < key q) : (S p).card < (S q).card := by
    apply card_lt_card
    refine ⟨fun t h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.trans hlt⟩,?_⟩
    intro h
    have hh : p ∈ S p := h (mem_filter.mpr ⟨hp,hlt⟩)
    exact (lt_irrefl _) (mem_filter.mp hh).2
  have hk (p q : α) (hp : p ∈ T) (hlt : f p < f q) : key p < key q := by
    have hpos : pos p < T.card := by
      rw [show pos p = (e ⟨p,hp⟩).val from dite_eq_left hp, ← Fintype.card_coe]
      exact (e ⟨p,hp⟩).isLt
    calc
      key p < f p*T.card+T.card := Nat.add_lt_add_left hpos _
      _ = (f p+1)*T.card := (Nat.succ_mul _ _).symm
      _ ≤ f q*T.card := Nat.mul_le_mul_right _ hlt
      _ ≤ key q := Nat.le_add_right ..
  have hlt (p : α) (hp : p ∈ T) (q : α) (_ : q ∈ T) (h : f p < f q) :=
    hs p q hp (hk p q hp h)
  refine ⟨fun p => (S p).card,?_,hlt,?_⟩
  · intro p hp q hq heq
    have he : key p = key q := le_antisymm
      (not_lt.mp (fun h => (hs q p hq h).ne heq.symm))
      (not_lt.mp (fun h => (hs p q hp h).ne heq))
    have hf : f p = f q := le_antisymm
      (not_lt.mp (fun h => (hk q p hq h).ne he.symm))
      (not_lt.mp (fun h => (hk p q hp h).ne he))
    change p ∈ T at hp
    change q ∈ T at hq
    unfold key at he
    rw [hf] at he
    have hx := Nat.add_left_cancel he
    change pos p = pos q at hx
    simp only [pos,hp,hq,↓reduceDIte] at hx
    exact congrArg Subtype.val (e.injective (Fin.ext hx))
  · intro p hp
    apply card_lt_card
    refine ⟨filter_subset _ _,fun h => ?_⟩
    exact (lt_irrefl _) (mem_filter.mp (h hp)).2

variable {K : Type} [Field K] [NumberField K]

noncomputable def primePool (K : Type) [Field K] [NumberField K] (X : ℕ) (u : ℝ) :
    Finset (Ideal (𝓞 K)) :=
  (CMGold.idealBall K ⌊(X:ℝ)^u⌋₊).filter fun P => P.IsPrime

theorem mem_primePool (K : Type) [Field K] [NumberField K] (X : ℕ) (u : ℝ)
    (P : Ideal (𝓞 K)) :
    P ∈ primePool K X u ↔ P ≠ ⊥ ∧ P.IsPrime ∧ (P.absNorm:ℝ) ≤ (X:ℝ)^u := by
  rw [primePool,mem_filter,CMGold.mem_idealBall,Nat.le_floor_iff (by positivity)]
  change (P ≠ ⊥ ∧ _) ∧ _ ↔ _
  tauto

theorem exists_norm_rank (T : Finset (Ideal (𝓞 K))) :
    ∃ l : Ideal (𝓞 K) → ℕ, Set.InjOn l ↑T ∧
      (∀ P ∈ T, ∀ Q ∈ T, P.absNorm < Q.absNorm → l P < l Q) ∧
      (∀ P ∈ T, l P < T.card) := finite_rank T Ideal.absNorm

theorem pool_subset (K : Type) [Field K] [NumberField K] (X z : ℕ) (u : ℝ) :
    MaynardTruncated.pool K X z u ⊆ primePool K X u := by
  intro P hp
  obtain ⟨h0,hpr,hN,_⟩ := MaynardTruncated.mem_pool.mp hp
  exact (mem_primePool K X u P).mpr ⟨h0,hpr,hN⟩

end MaynardBilinear

namespace MaynardCrossing

open Finset
open scoped Classical

variable {α : Type*} [DecidableEq α]

def kept (R : Finset α) (l : α → ℕ) (d : α → ℝ) (B : ℝ) (S : Finset α) : Prop :=
  ∃ p ∈ S, (∀ q ∈ R, l p ≤ l q) ∧ (∏ s ∈ S.erase p, d s) ≤ B ∧ B < ∏ s ∈ S, d s

theorem kept_iff_forall {R S : Finset α} (hSR : S ⊆ R) (l : α → ℕ) (d : α → ℝ) (B : ℝ) :
    kept R l d B S ↔ kept S l d B S ∧ ∀ q ∈ R, ∃ p ∈ S, l p ≤ l q := by
  constructor
  · rintro ⟨p,hp,hmin,hlo,hhi⟩
    exact ⟨⟨p,hp,fun q hq => hmin q (hSR hq),hlo,hhi⟩,fun q hq => ⟨p,hp,hmin q hq⟩⟩
  · rintro ⟨⟨p,hp,hmin,hlo,hhi⟩,hw⟩
    refine ⟨p,hp,?_,hlo,hhi⟩
    intro q hq
    obtain ⟨s,hs,h⟩ := hw q hq
    exact (hmin s hs).trans h

theorem kept_iff {R S : Finset α} (hSR : S ⊆ R) (l : α → ℕ) (d : α → ℝ) (B : ℝ) :
    kept R l d B S ↔ kept S l d B S ∧ (S.image l).min ≤ (R.image l).min := by
  constructor
  · rintro ⟨p,hp,hmin,hlo,hhi⟩
    refine ⟨⟨p,hp,fun q hq => hmin q (hSR hq),hlo,hhi⟩,Finset.le_min ?_⟩
    intro a ha
    obtain ⟨q,hq,rfl⟩ := mem_image.mp ha
    exact (Finset.min_le (mem_image_of_mem l hp)).trans (WithTop.coe_le_coe.mpr (hmin q hq))
  · rintro ⟨⟨p,hp,hmin,hlo,hhi⟩,hle⟩
    have hpmin : (l p : WithTop ℕ) ≤ (S.image l).min := by
      apply Finset.le_min
      intro a ha
      obtain ⟨s,hs,rfl⟩ := mem_image.mp ha
      exact WithTop.coe_le_coe.mpr (hmin s hs)
    refine ⟨p,hp,fun q hq => ?_,hlo,hhi⟩
    exact WithTop.coe_le_coe.mp ((hpmin.trans hle).trans (Finset.min_le (mem_image_of_mem l hq)))

theorem kept_iff_at {R S : Finset α} {l : α → ℕ} {d : α → ℝ} {B : ℝ} {p : α}
    (hSR : S ⊆ R) (hl : Set.InjOn l (↑R)) (hp : p ∈ R) (hmin : ∀ q ∈ R, l p ≤ l q) :
    kept R l d B S ↔ p ∈ S ∧ (∏ s ∈ S.erase p, d s) ≤ B ∧ B < ∏ s ∈ S, d s := by
  constructor
  · rintro ⟨q,hq,hqmin,hlo,hhi⟩
    have he : q = p := hl (hSR hq) hp (le_antisymm (hqmin p hp) (hmin q (hSR hq)))
    exact he ▸ (show q ∈ S ∧ (∏ s ∈ S.erase q, d s) ≤ B ∧ B < ∏ s ∈ S, d s from ⟨hq,hlo,hhi⟩)
  · rintro ⟨hpS,hlo,hhi⟩
    exact ⟨p,hpS,hmin,hlo,hhi⟩

private theorem pair_sum {R : Finset α} {p : α} (hp : p ∈ R) (f : Finset α → ℝ) :
    ∑ S ∈ R.powerset, f S = ∑ S ∈ (R.erase p).powerset, (f S + f (insert p S)) := by
  have h := sum_powerset_insert (notMem_erase p R) f
  rwa [insert_erase hp,← sum_add_distrib] at h

theorem sum_eq_kept {T R : Finset α} (hRT : R ⊆ T) {l : α → ℕ} {d : α → ℝ} {B : ℝ}
    (hl : Set.InjOn l (↑T)) (hd : ∀ p ∈ T, 1 ≤ d p) (hB : 1 ≤ B) :
    (∑ S ∈ R.powerset.filter (fun S => B < ∏ s ∈ S, d s), (-1:ℝ)^S.card) =
      ∑ S ∈ R.powerset.filter (kept R l d B), (-1:ℝ)^S.card := by
  rcases R.eq_empty_or_nonempty with rfl | hne
  · rw [sum_filter,sum_filter,powerset_empty,sum_singleton,sum_singleton]
    simp [kept,not_lt.mpr hB]
  obtain ⟨p,hp,hmin⟩ := R.exists_min_image l hne
  have hlR : Set.InjOn l (↑R) := hl.mono hRT
  rw [sum_filter,sum_filter,pair_sum hp,pair_sum hp]
  apply sum_congr rfl
  intro S hS
  have hs := mem_powerset.mp hS
  have hsR : S ⊆ R := hs.trans (erase_subset ..)
  have hps : p ∉ S := fun h => notMem_erase p R (hs h)
  have hiR : insert p S ⊆ R := insert_subset_iff.mpr ⟨hp,hsR⟩
  have hk : ¬kept R l d B S := fun h => hps ((kept_iff_at hsR hlR hp hmin).mp h).1
  have hki : kept R l d B (insert p S) ↔
      (∏ s ∈ S, d s) ≤ B ∧ B < ∏ s ∈ insert p S, d s := by
    rw [kept_iff_at hiR hlR hp hmin,erase_insert hps,and_iff_right (mem_insert_self ..)]
  rw [ite_eq_right hk,zero_add]
  by_cases hlarge : B < ∏ s ∈ S, d s
  · have hlarge' : B < ∏ s ∈ insert p S, d s := by
      rw [prod_insert hps]
      exact hlarge.trans_le (le_mul_of_one_le_left ((zero_le_one.trans hB).trans hlarge.le) (hd p (hRT hp)))
    rw [ite_eq_left hlarge,ite_eq_left hlarge',ite_eq_right (fun h => hlarge.not_ge (hki.mp h).1),
      card_insert_of_notMem hps,pow_succ]
    ring
  · have hlo := le_of_not_gt hlarge
    simp only [hlarge, ↓reduceIte,zero_add,hki,hlo,true_and]

end MaynardCrossing

namespace MaynardCell

open NumberField Finset CMGold MaynardHarman MaynardBilinear
open scoped Classical

variable {K : Type} [Field K] [NumberField K] {X : ℕ} {l u : ℝ}

private theorem exponent_lt_iff {P : Ideal (𝓞 K)} (hP : P ≠ ⊥) (hX : 1 < (X:ℝ)) (t : ℝ) :
    t < exponent X P.absNorm ↔ (X:ℝ)^t < P.absNorm := by
  have hp : 0 < (P.absNorm:ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hP))
  rw [exponent, lt_div_iff₀ (Real.log_pos hX),Real.rpow_lt_iff_lt_log (zero_lt_one.trans hX) hp]

private theorem bandSum_difference (W : Finset (Ideal (𝓞 K))) (hW : ∀ I ∈ W, I ≠ ⊥)
    (hX : 1 < (X:ℝ)) (hlu : l ≤ u) (w : Ideal (𝓞 K) → ℝ) :
    bandSum W X l u w = ∑ I ∈ siftIdeals W X l \ siftIdeals W X u, w I := by
  have hsub : siftIdeals W X u ⊆ siftIdeals W X l := by
    intro I hI
    obtain ⟨hmem,h⟩ := (@Finset.mem_filter _ _ _ _ _).mp hI
    exact (@Finset.mem_filter _ _ _ _ _).mpr
      ⟨hmem,fun P h0 hp hd => hlu.trans_lt (h P h0 hp hd)⟩
  rw [Finset.sum_sdiff_eq_sub hsub]
  exact eq_sub_of_add_eq' (ideal_buchstab W hW hX hlu w)

def rankLower (T : Finset (Ideal (𝓞 K))) (rank : Ideal (𝓞 K) → ℕ)
    (P I : Ideal (𝓞 K)) : Prop :=
  ∀ Q ∈ T, Q ∣ I → rank P ≤ rank Q

private noncomputable def firstDivisors (T : Finset (Ideal (𝓞 K))) (rank : Ideal (𝓞 K) → ℕ)
    (X : ℕ) (l : ℝ) (I : Ideal (𝓞 K)) : Finset (Ideal (𝓞 K)) :=
  (T.filter (fun P => (X:ℝ)^l < P.absNorm)).filter
    (fun P => P ∣ I ∧ rankLower T rank P I)

private theorem first_unique {T : Finset (Ideal (𝓞 K))} {rank : Ideal (𝓞 K) → ℕ}
    (hinj : Set.InjOn rank ↑T) {I P Q : Ideal (𝓞 K)}
    (hP : P ∈ firstDivisors T rank X l I) (hQ : Q ∈ firstDivisors T rank X l I) : P = Q := by
  obtain ⟨hp,hpd,hminp⟩ := mem_filter.mp hP
  obtain ⟨hq,hqd,hminq⟩ := mem_filter.mp hQ
  have hpT := (mem_filter.mp hp).1
  have hqT := (mem_filter.mp hq).1
  exact hinj hpT hqT (le_antisymm (hminp Q hqT hqd) (hminq P hpT hpd))

private theorem first_nonempty_iff (W : Finset (Ideal (𝓞 K))) (hX : 1 < (X:ℝ))
    (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P, P ∈ T ↔ P ≠ ⊥ ∧ P.IsPrime ∧ (P.absNorm:ℝ) ≤ (X:ℝ)^u)
    (rank : Ideal (𝓞 K) → ℕ)
    (hord : ∀ P ∈ T, ∀ Q ∈ T, P.absNorm < Q.absNorm → rank P < rank Q)
    {I : Ideal (𝓞 K)} (hI : I ∈ W) :
    (firstDivisors T rank X l I).Nonempty ↔ I ∈ siftIdeals W X l \ siftIdeals W X u := by
  constructor
  · rintro ⟨P,hP⟩
    obtain ⟨hp,hpd,hmin⟩ := mem_filter.mp hP
    obtain ⟨hpT,hpl⟩ := mem_filter.mp hp
    obtain ⟨hp0,hpr,hpu⟩ := (hT P).mp hpT
    refine Finset.mem_sdiff.mpr ⟨(@Finset.mem_filter _ _ _ _ _).mpr ⟨hI,?_⟩,?_⟩
    · intro Q hq0 hq hqd
      apply (exponent_lt_iff hq0 hX l).mpr
      apply hpl.trans_le
      apply Nat.cast_le.mpr
      by_contra! hlt
      have hqT := (hT Q).mpr ⟨hq0,hq,(Nat.cast_le.mpr hlt.le).trans hpu⟩
      exact (not_lt.mpr (hmin Q hqT hqd)) (hord Q hqT P hpT hlt)
    · intro hU
      have hu := ((@Finset.mem_filter _ _ _ _ _).mp hU).2 P hp0 hpr hpd
      exact (not_lt.mpr hpu) ((exponent_lt_iff hp0 hX u).mp hu)
  · intro hR
    obtain ⟨hL,hU⟩ := Finset.mem_sdiff.mp hR
    have hbad : ¬∀ P : Ideal (𝓞 K), P ≠ ⊥ → P.IsPrime → P ∣ I → u < exponent X P.absNorm :=
      fun h => hU ((@Finset.mem_filter _ _ _ _ _).mpr ⟨hI,h⟩)
    push Not at hbad
    obtain ⟨Q,hq0,hq,hqd,hqu⟩ := hbad
    have hqT : Q ∈ T :=
      (hT Q).mpr ⟨hq0,hq,le_of_not_gt (fun h => hqu.not_gt ((exponent_lt_iff hq0 hX u).mpr h))⟩
    let U := T.filter (fun P => P ∣ I)
    have hne : U.Nonempty := ⟨Q,mem_filter.mpr ⟨hqT,hqd⟩⟩
    obtain ⟨P,hP,hmin⟩ := U.exists_min_image rank hne
    obtain ⟨hpT,hpd⟩ := mem_filter.mp hP
    obtain ⟨hp0,hpr,_⟩ := (hT P).mp hpT
    have hpl := ((@Finset.mem_filter _ _ _ _ _).mp hL).2 P hp0 hpr hpd
    refine ⟨P,mem_filter.mpr ⟨mem_filter.mpr ⟨hpT,(exponent_lt_iff hp0 hX l).mp hpl⟩,hpd,?_⟩⟩
    exact fun J hj hdiv => hmin J (mem_filter.mpr ⟨hj,hdiv⟩)

theorem rankLower_mul_iff (T : Finset (Ideal (𝓞 K))) (hp : ∀ P ∈ T, Prime P)
    (rank : Ideal (𝓞 K) → ℕ) {P : Ideal (𝓞 K)} (hP : P ∈ T) (J : Ideal (𝓞 K)) :
    rankLower T rank P (P*J) ↔ rankLower T rank P J := by
  constructor
  · exact fun h Q hQ hd => h Q hQ (hd.trans (dvd_mul_left J P))
  · intro h Q hQ hd
    rcases (hp Q hQ).dvd_or_dvd hd with hqp|hqj
    · have he := associated_iff_eq.mp ((hp Q hQ).associated_of_dvd (hp P hP) hqp)
      rw [he]
    · exact h Q hQ hqj

theorem bandSum_bilinear (W : Finset (Ideal (𝓞 K))) (Y : ℕ) (hW : W ⊆ idealBall K Y)
    (hX : 1 < (X:ℝ)) (hlu : l < u) (T : Finset (Ideal (𝓞 K)))
    (hT : ∀ P, P ∈ T ↔ P ≠ ⊥ ∧ P.IsPrime ∧ (P.absNorm:ℝ) ≤ (X:ℝ)^u)
    (rank : Ideal (𝓞 K) → ℕ) (hinj : Set.InjOn rank ↑T)
    (hord : ∀ P ∈ T, ∀ Q ∈ T, P.absNorm < Q.absNorm → rank P < rank Q)
    (w : Ideal (𝓞 K) → ℝ) :
    bandSum W X l u w =
      ∑ P ∈ T with (X:ℝ)^l < P.absNorm, ∑ J ∈ idealBall K Y
        with P*J ∈ W ∧ ∀ Q ∈ T, Q ∣ J → rank P ≤ rank Q, w (P*J) := by
  let R := siftIdeals W X l \ siftIdeals W X u
  let A := T.filter (fun P => (X:ℝ)^l < P.absNorm)
  have hp (P) (hP : P ∈ T) : Prime P :=
    Ideal.prime_of_isPrime ((hT P).mp hP).1 ((hT P).mp hP).2.1
  have hA (P) (hP : P ∈ A) : P ≠ 0 := (hp P (mem_filter.mp hP).1).ne_zero
  have hrow (I) (hi : I ∈ W) :
      (∑ _P ∈ firstDivisors T rank X l I, w I) = if I ∈ R then w I else 0 := by
    have hiff := first_nonempty_iff (l:=l) W hX T hT rank hord hi
    by_cases h : I ∈ R
    · rw [ite_eq_left h]
      obtain ⟨P,hP⟩ := hiff.mpr h
      exact sum_eq_single_of_mem P hP (fun _ hQ hne => (hne (first_unique hinj hQ hP)).elim)
    · rw [ite_eq_right h, not_nonempty_iff_eq_empty.mp (mt hiff.mp h),sum_empty]
  have hr : R ⊆ W := fun _ h =>
    ((@Finset.mem_filter _ _ _ _ _).mp (Finset.mem_sdiff.mp h).1).1
  have hw0 : ∀ I ∈ W, I ≠ ⊥ := fun _ h => (mem_idealBall.mp (hW h)).1
  calc
    _ = ∑ I ∈ R, w I := bandSum_difference W hw0 hX hlu.le w
    _ = ∑ I ∈ W, ∑ _P ∈ firstDivisors T rank X l I, w I := by
      rw [sum_congr rfl hrow, ← sum_filter, filter_mem_eq_of_subset hr]
    _ = ∑ P ∈ A, ∑ J ∈ idealBall K Y with P*J ∈ W ∧ rankLower T rank P (P*J), w (P*J) :=
      divisor_sum_filter_eq W Y hW A id hA (fun _ I => w I) (rankLower T rank)
    _ = _ := by
      apply sum_congr rfl
      intro P hP
      refine sum_congr (filter_congr ?_) (fun _ _ => rfl)
      intro J _
      exact and_congr_right fun _ => rankLower_mul_iff T hp rank (mem_filter.mp hP).1 J

end MaynardCell

namespace MaynardBilinear

open NumberField Finset CMGold MaynardTruncated MaynardCrossing MaynardHarman
open scoped Classical

noncomputable section

variable {K : Type} [Field K] [NumberField K] {X z : ℕ} {u B : ℝ}

def crossingSets (T : Finset (Ideal (𝓞 K))) (l : Ideal (𝓞 K) → ℕ) (B : ℝ) :=
  T.powerset.filter (fun S => kept S l (fun P => (P.absNorm:ℝ)) B S)

def orderedAfter (T : Finset (Ideal (𝓞 K))) (l : Ideal (𝓞 K) → ℕ)
    (S : Finset (Ideal (𝓞 K))) (J : Ideal (𝓞 K)) : Prop :=
  ∀ Q ∈ T, Q ∣ J → ∃ P ∈ S, l P ≤ l Q

private theorem subsets_iff {I : Ideal (𝓞 K)} {S : Finset (Ideal (𝓞 K))} :
    S ⊆ (pool K X z u).filter (fun P => P ∣ I) ↔ S ⊆ pool K X z u ∧ modulus S ∣ I := by
  constructor
  · intro h
    have hS := h.trans (filter_subset ..)
    exact ⟨hS,(modulus_dvd_iff hS I).mpr fun _ hp => (mem_filter.mp (h hp)).2⟩
  · rintro ⟨hs,hd⟩ P hp
    exact mem_filter.mpr ⟨hs hp,(modulus_dvd_iff hs I).mp hd P hp⟩

private theorem sum_filter_eq {I : Ideal (𝓞 K)} {l : Ideal (𝓞 K) → ℕ}
    (hl : Set.InjOn l ↑(pool K X z u)) (hB : 1 ≤ B) :
    largeCoefficient X z u B I =
      ∑ S ∈ crossingSets (pool K X z u) l B with
           modulus S ∣ I ∧ ((primorial z).Coprime I.absNorm ∧ orderedAfter (pool K X z u) l S I),
        (-1:ℝ)^S.card := by
  classical
  let T := pool K X z u
  let R := T.filter fun P => P ∣ I
  let d := fun P : Ideal (𝓞 K) => (P.absNorm:ℝ)
  by_cases hcop : (primorial z).Coprime I.absNorm
  · rw [largeCoefficient,ite_eq_left hcop]
    have hR : R ⊆ T := filter_subset ..
    have hn (P : Ideal (𝓞 K)) (hp : P ∈ T) : 1 ≤ d P := by
      have h0 : 0 < P.absNorm := Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (mem_pool.mp hp).1)
      show 1 ≤ (P.absNorm : ℝ)
      exact_mod_cast (show 1 ≤ P.absNorm from h0)
    have hf : (largeSets K X z u B).filter (fun S => modulus S ∣ I) =
        R.powerset.filter fun S => B < ∏ P ∈ S, d P := by
      ext S
      simp only [R,T,largeSets,mem_filter,mem_powerset,subsets_iff]
      rw [show ((modulus S).absNorm:ℝ) = ∏ P ∈ S, d P by rw [modulus,map_prod,Nat.cast_prod]]
      tauto
    rw [hf,sum_eq_kept hR hl hn hB]
    apply sum_congr _ (fun _ _ => rfl)
    ext S
    rw [mem_filter,mem_powerset,mem_filter,crossingSets,mem_filter,mem_powerset]
    constructor
    · rintro ⟨hs,hk⟩
      obtain ⟨hsT,hd⟩ := subsets_iff.mp hs
      obtain ⟨hk,hr⟩ := (kept_iff_forall hs l d B).mp hk
      exact ⟨⟨hsT,hk⟩,hd,hcop,fun q hq hdiv => hr q (mem_filter.mpr ⟨hq,hdiv⟩)⟩
    · rintro ⟨⟨hsT,hk⟩,hd,_,hr⟩
      have hs : S ⊆ R := subsets_iff.mpr ⟨hsT,hd⟩
      exact ⟨hs,(kept_iff_forall hs l d B).mpr ⟨hk,fun q hq =>
        hr q (mem_filter.mp hq).1 (mem_filter.mp hq).2⟩⟩
  · simp [largeCoefficient,hcop]

theorem orderedAfter_mul (l : Ideal (𝓞 K) → ℕ) {S : Finset (Ideal (𝓞 K))}
    (hS : S ⊆ pool K X z u) (J : Ideal (𝓞 K)) :
    orderedAfter (pool K X z u) l S (modulus S*J) ↔ orderedAfter (pool K X z u) l S J := by
  constructor
  · exact fun h q hq hd => h q hq (hd.trans (dvd_mul_left J _))
  · intro h q hq hd
    have hp := prime_of_pool hq
    rcases hp.dvd_or_dvd hd with hqS|hqJ
    · obtain ⟨P,hP,hdiv⟩ := (hp.dvd_finsetProd_iff id).mp hqS
      have he : q = P := associated_iff_eq.mp (hp.associated_of_dvd (prime_of_pool (hS hP)) hdiv)
      exact ⟨P,hP,he ▸ le_rfl⟩
    · exact h q hq hqJ

theorem crossing_bilinear (W : Finset (Ideal (𝓞 K))) (Y : ℕ) (hW : W ⊆ idealBall K Y)
    (l : Ideal (𝓞 K) → ℕ) (hl : Set.InjOn l ↑(pool K X z u)) (hB : 1 ≤ B)
    (w : Ideal (𝓞 K) → ℝ) :
    (∑ I ∈ W, largeCoefficient X z u B I * w I) =
      ∑ S ∈ crossingSets (pool K X z u) l B,
        ∑ J ∈ idealBall K Y with modulus S * J ∈ W ∧
          ((primorial z).Coprime J.absNorm ∧ orderedAfter (pool K X z u) l S J),
          (-1:ℝ)^S.card * w (modulus S * J) := by
  classical
  let T := pool K X z u
  let A := crossingSets T l B
  have hs (S) (hS : S ∈ A) : S ⊆ T := mem_powerset.mp (mem_filter.mp hS).1
  let P := fun S (I : Ideal (𝓞 K)) => (primorial z).Coprime I.absNorm ∧ orderedAfter T l S I
  let f := fun (S : Finset (Ideal (𝓞 K))) (I : Ideal (𝓞 K)) => (-1:ℝ)^S.card * w I
  have h := divisor_sum_filter_eq W Y hW A modulus (fun S hS => modulus_ne_zero (hs S hS)) f P
  refine Eq.trans ?_ (h.trans ?_)
  · apply sum_congr rfl
    intro I _
    rw [sum_filter_eq hl hB,sum_mul]
    apply sum_congr _ (fun _ _ => rfl)
    ext S
    simp only [A, T, P, mem_filter]
  · apply sum_congr rfl
    intro S hS
    apply sum_congr _ (fun _ _ => rfl)
    ext J
    have hcop : (primorial z).Coprime (modulus S * J).absNorm ↔ (primorial z).Coprime J.absNorm := by
      rw [map_mul,Nat.coprime_mul_iff_right,and_iff_right (modulus_coprime (hs S hS))]
    simp only [mem_filter,P,hcop,T,orderedAfter_mul l (hs S hS) J]

theorem crossing_range {l : Ideal (𝓞 K) → ℕ} {S : Finset (Ideal (𝓞 K))}
    (hS : S ∈ crossingSets (pool K X z u) l B) :
    B < (modulus S).absNorm ∧ ((modulus S).absNorm:ℝ) ≤ B * (X:ℝ)^u := by
  obtain ⟨hT,p,hp,_,ha,hb⟩ := mem_filter.mp hS
  have hu := (mem_pool.mp (mem_powerset.mp hT hp)).2.2.1
  rw [modulus,map_prod,Nat.cast_prod]
  refine ⟨hb,?_⟩
  rw [← prod_erase_mul _ _ hp]
  exact mul_le_mul ha hu (Nat.cast_nonneg _) ((prod_nonneg fun _ _ => Nat.cast_nonneg _).trans ha)

end
end MaynardBilinear
