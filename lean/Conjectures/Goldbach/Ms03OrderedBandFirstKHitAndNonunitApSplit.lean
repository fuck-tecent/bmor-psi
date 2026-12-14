import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic


open Finset
namespace HitList

theorem chooseInitial {n k : ℕ} (s : Finset (Fin n)) (h : k ≤ s.card) :
    ∃ t : Finset (Fin n), t.card=k ∧ t ⊆ s ∧
      ∀ j, j ∉ t → (∃ i ∈ t, j < i) → j ∉ s := by
  obtain ⟨t,ht,hmin⟩ := (s.powersetCard k).exists_min_image
    (fun t => ∑ j ∈ t, j.val) (powersetCard_nonempty.mpr h)
  obtain ⟨hts,hk⟩ := mem_powersetCard.mp ht
  refine ⟨t,hk,hts,?_⟩
  rintro j hj ⟨i,hi,hji⟩ hjs
  have he : j ∉ t.erase i := fun he => hj (mem_of_mem_erase he)
  have hc : insert j (t.erase i) ∈ s.powersetCard k := by
    apply mem_powersetCard.mpr
    refine ⟨insert_subset hjs (Subset.trans (erase_subset _ _) hts),?_⟩
    rw [card_insert_of_notMem he,card_erase_add_one hi,hk]
  have e := hmin _ hc
  rw [sum_insert he,← sum_erase_add t _ hi] at e
  have : j.val < i.val := hji
  omega

theorem dvd_of_pairwise {n N : ℕ} (g : Fin n → ℕ)
    (h : ∀ i j, i ≠ j → Nat.Coprime (g i) (g j))
    (d : ∀ i, g i ∣ N) (s : Finset (Fin n)) : (∏ i ∈ s, g i) ∣ N := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi]
    have hc : Nat.Coprime (g i) (∏ j ∈ s, g j) :=
      Nat.coprime_prod_right_iff.mpr (fun j hj => h i j (ne_of_mem_of_not_mem hj hi).symm)
    exact hc.mul_dvd_of_dvd_of_dvd (d i) ih

theorem dir (l a : ℕ) [NeZero l] (u : ZMod l) (hu : IsUnit u) :
    (∑ χ : DirichletCharacter ℂ l, χ (a:ZMod l) * star (χ u)) =
      if u = (a:ZMod l) then (l.totient:ℂ) else 0 := by
  let n := Monoid.exponent (ZMod l)ˣ
  have hn : n ≠ 0 := Monoid.exponent_ne_zero_of_finite
  letI : NeZero n := ⟨hn⟩
  letI : HasEnoughRootsOfUnity ℂ n := ⟨⟨_,Complex.isPrimitiveRoot_exp n hn⟩,inferInstance⟩
  have eq : Ring.inverse u = u⁻¹ := by
    obtain ⟨v,rfl⟩ := hu
    rw [Ring.inverse_unit,ZMod.inv_coe_unit]
  rw [← DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
  apply sum_congr rfl
  intro χ _
  rw [MulChar.star_apply',MulChar.inv_apply,eq,mul_comm]

end HitList

set_option maxHeartbeats 900000 in
theorem Conjectures.Goldbach.Ms03OrderedBandFirstKHitAndNonunitApSplit : (letI := Classical.propDecidable;
(∀ (B0 K : ℕ) (bands : Fin B0 → Finset ℕ),
  1 ≤ K → K ≤ B0 →
  (∀ i j : Fin B0, i ≠ j → Disjoint (bands i) (bands j)) →
  (∀ i : Fin B0, ∀ p ∈ bands i, p.Prime) →
  let omega_b : Fin B0 → ℕ → ℕ := fun i m => ((bands i).filter (fun p => p ∣ m)).card
  let hitSet : ℕ → Finset (Fin B0) := fun N =>
    Finset.univ.filter (fun i : Fin B0 => 1 ≤ omega_b i N)
  let isFirstK : Finset (Fin B0) → ℕ → Prop := fun T N =>
    T.card = K ∧ T ⊆ hitSet N ∧
      ∀ j : Fin B0, j ∉ T → (∃ i ∈ T, j < i) → j ∉ hitSet N
  (∀ (N : ℕ) (T1 T2 : Finset (Fin B0)),
    isFirstK T1 N → isFirstK T2 N → T1 = T2) ∧
  (∀ N : ℕ, K ≤ (hitSet N).card ↔ ∃ T : Finset (Fin B0), isFirstK T N) ∧
  (∀ (T : Finset (Fin B0)) (f : ℕ → ℂ),
    T.card = K →
    (∀ a b : ℕ, 1 ≤ a → 1 ≤ b → Nat.Coprime a b → f (a * b) = f a * f b) →
    (∀ n : ℕ, 1 ≤ n → ‖f n‖ ≤ 1) →
    let A_T : Finset ℕ :=
      (Fintype.piFinset (fun i : Fin B0 => if i ∈ T then bands i else ({1} : Finset ℕ))).image
        (fun g => Finset.univ.prod g)
    let F_T : ℕ → ℂ := fun N =>
      (A_T.filter (fun a => a ∣ N)).sum (fun a =>
        let t : ℕ := N / a
        if ∀ j : Fin B0, j ∉ T → (∃ i ∈ T, j < i) → omega_b j t = 0 then
          f a * f t * (T.prod (fun i => (1 : ℂ) / (((1 + omega_b i t : ℕ) : ℂ))))
        else 0)
    (∀ N : ℕ, 1 ≤ N →
      (∀ i ∈ T, ∀ p ∈ bands i, ¬ (p ^ 2 ∣ N)) →
      F_T N = (if isFirstK T N then f N else 0)) ∧
    (∀ N : ℕ, 1 ≤ N → ‖F_T N‖ ≤ 1))) ∧
(∀ (l a t : ℕ) [NeZero l] (b' : ZMod l),
  Nat.Coprime a l →
  (if (((a * t : ℕ) : ZMod l) = b') then (1 : ℂ) else 0) =
    ((Finset.univ : Finset (ZMod l)).filter (fun u => IsUnit u)).sum (fun u =>
      (if u * (t : ZMod l) = b' then (1 : ℂ) else 0) *
        ((1 / (Nat.totient l : ℂ)) *
          (Finset.univ : Finset (DirichletCharacter ℂ l)).sum
            (fun chi => chi (a : ZMod l) * star (chi u)))))) := by
  classical
  constructor
  case right =>
    intro l a t _ b h
    have ha := (ZMod.isUnit_iff_coprime a l).mpr h
    have ht : (l.totient:ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos l)).ne'
    rw [sum_eq_single (a:ZMod l)]
    · rw [HitList.dir l a _ ha,if_pos rfl,one_div,inv_mul_cancel₀ ht,mul_one,Nat.cast_mul]
    · intro u hu hn
      have hu' : IsUnit u := by simpa using hu
      rw [HitList.dir l a u hu',if_neg hn,mul_zero,mul_zero]
    · intro hn
      exfalso;apply hn;simp [ha]
  intro n k b _ _ hd hp w hit first
  refine ⟨?_,?_,?_⟩
  · rintro N A B ⟨ha,ha',ha''⟩ ⟨hb,hb',hb''⟩
    by_contra hn
    obtain ⟨i,hi,hni⟩ := not_subset.mp (show ¬ A ⊆ B from fun h =>
      hn (eq_of_subset_of_card_le h (by omega)))
    obtain ⟨j,hj,hnj⟩ := not_subset.mp (show ¬ B ⊆ A from fun h =>
      hn (eq_of_subset_of_card_le h (by omega)).symm)
    rcases lt_trichotomy i j with hij|hij|hij
    · exact hb'' i hni ⟨j,hj,hij⟩ (ha' hi)
    · exact hni (hij.symm ▸ hj)
    · exact ha'' j hnj ⟨i,hi,hij⟩ (hb' hj)
  · intro N
    refine ⟨HitList.chooseInitial (hit N),?_⟩
    rintro ⟨t,ht,hs,_⟩
    exact ht ▸ card_le_card hs
  intro T f hT hm hf A F
  let W (i : Fin n) (N : ℕ) := (letI := Classical.propDecidable; (b i).filter fun p => p ∣ N)
  have wm (i : Fin n) (N p : ℕ) : p ∈ W i N ↔ p ∈ b i ∧ p ∣ N := by simp [W]
  have ihit (i : Fin n) (N) : i ∈ hit N ↔ 1 ≤ w i N := by simp [hit]
  let ok (g : Fin n → ℕ) := ∀ i, (i ∈ T → g i ∈ b i) ∧ (i ∉ T → g i = 1)
  have am (a : ℕ) : a ∈ A ↔ ∃ g, ok g ∧ ∏ i, g i = a := by
    unfold A
    simp only [mem_image,Fintype.mem_piFinset,ok]
    apply exists_congr
    intro g
    apply and_congr_left'
    apply forall_congr'
    intro i
    by_cases hi : i ∈ T <;> simp [hi]
  have neq {i j} (hne : i ≠ j) {p q} (p1 : p ∈ b i) (p2 : q ∈ b j) : p ≠ q :=
    fun he => disjoint_left.mp (hd i j hne) p1 (he.symm ▸ p2)
  have pair {g} (hg : ok g) (i j) (hij : i ≠ j) : Nat.Coprime (g i) (g j) := by
    by_cases hi : i ∈ T
    · by_cases hj : j ∈ T
      · have h1 := (hg i).1 hi
        have h2 := (hg j).1 hj
        exact (Nat.coprime_primes (hp i _ h1) (hp j _ h2)).mpr (neq hij h1 h2)
      simp [(hg j).2 hj]
    simp [(hg i).2 hi]
  have excl {g} (hg : ok g) (i p) (hpi : p ∈ b i) (hne : p ≠ g i) :
      Nat.Coprime p (∏ j, g j) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro j _
    by_cases hj : j ∈ T
    · have hj' := (hg j).1 hj
      apply (Nat.coprime_primes (hp i _ hpi) (hp j _ hj')).mpr
      by_cases h : i = j
      · subst j;exact hne
      exact neq h hpi hj'
    simp [(hg j).2 hj]
  let S (N : ℕ) := A.filter (fun a => a ∣ N)
  let D (N : ℕ) := ∏ i ∈ T, w i N
  have count (N) : (S N).card = D N := by
    let C (i : Fin n) := if i ∈ T then W i N else {1}
    have mc (g : Fin n → ℕ) : g ∈ Fintype.piFinset C ↔ ok g ∧ ∀ i, g i ∣ N := by
      rw [Fintype.mem_piFinset]
      constructor
      · intro h
        constructor
        · intro i
          have := h i
          by_cases hi : i ∈ T <;> simp [C,hi,wm] at this ⊢
          · exact this.1
          · exact this
        · intro i
          have := h i
          by_cases hi : i ∈ T <;> simp [C,hi,wm] at this
          · exact this.2
          · simp [this]
      · rintro ⟨hg,h⟩ i
        by_cases hi : i ∈ T
        · simp [C,hi,wm,(hg i).1 hi,h i]
        simp [C,hi,(hg i).2 hi]
    have eq : S N = (Fintype.piFinset C).image (fun g => ∏ i, g i) := by
      ext a
      rw [mem_image]
      unfold S
      rw [mem_filter,am]
      constructor
      · rintro ⟨⟨g,hg,rfl⟩,h⟩
        exact ⟨g,(mc g).mpr ⟨hg,fun i => dvd_trans (dvd_prod_of_mem g (mem_univ i)) h⟩,rfl⟩
      · rintro ⟨g,hg,rfl⟩
        obtain ⟨hg,h⟩ := (mc g).mp hg
        exact ⟨⟨g,hg,rfl⟩,HitList.dvd_of_pairwise g (pair hg) h univ⟩
    rw [eq,card_image_iff.mpr _,Fintype.card_piFinset]
    · unfold D
      conv_rhs => rw [← show univ.filter (fun i => i ∈ T) = T by ext;simp,prod_filter]
      apply prod_congr rfl
      intro i _
      by_cases hi : i ∈ T <;> simp [C,hi,W,w]
    · intro g hg u hu he
      have h := ((mc g).mp hg).1
      have h' := ((mc u).mp hu).1
      funext i
      by_cases hi : i ∈ T
      · by_contra hn
        have hc := excl h' i _ ((h i).1 hi) hn
        have hn' := (hp i _ ((h i).1 hi)).coprime_iff_not_dvd.mp hc
        exact hn' (dvd_trans (dvd_prod_of_mem g (mem_univ i)) (dvd_of_eq he))
      rw [(h i).2 hi,(h' i).2 hi]
  let M (t : ℕ) := ∏ i ∈ T, (1 + w i t)
  let early (t : ℕ) := ∀ j, j ∉ T → (∃ i ∈ T, j < i) → w j t = 0
  let Z (N a : ℕ) := if early (N/a) then f a * f (N/a) / (M (N/a):ℂ) else 0
  have fsum (N) : F N = ∑ a ∈ S N, Z N a := by
    unfold F
    apply sum_congr _ _
    · ext a;simp [S]
    · intro a _
      dsimp only
      by_cases h : early (N/a)
      · rw [if_pos h]
        simp only [Z,if_pos h,M,Nat.cast_prod,prod_inv_distrib,div_eq_mul_inv,one_mul]
      rw [if_neg h]
      simp only [Z,if_neg h]
  have forTerm (N a : ℕ) (ha : a ∈ S N) :
      (D N ≤ M (N/a)) ∧
      (early (N/a) ↔ first T N) ∧
      ((∀ i ∈ T, ∀ p ∈ b i, ¬p^2 ∣ N) → D N = M (N/a) ∧ a.Coprime (N/a)) := by
    obtain ⟨haa,had⟩ := mem_filter.mp ha
    obtain ⟨g,hg,hga⟩ := (am a).mp haa
    let t := N/a
    have atn : a*t = N := Nat.mul_div_cancel' had
    have gi (i) : g i ∣ a := dvd_trans (dvd_prod_of_mem g (mem_univ i)) (dvd_of_eq hga)
    have wt (i) : W i t ⊆ W i N := by
      intro p h
      obtain ⟨h1,h2⟩ := (wm i _ p).mp h
      exact (wm i _ p).mpr ⟨h1,dvd_trans h2 ⟨a,by rw [mul_comm,atn]⟩⟩
    have nw (i p) (hp' : p ∈ W i N) (hn : p ≠ g i) : p ∈ W i t := by
      obtain ⟨h1,h2⟩ := (wm i _ p).mp hp'
      have h := excl hg i p h1 hn
      rw [hga] at h
      exact (wm i _ p).mpr ⟨h1,h.dvd_of_dvd_mul_left (atn.symm ▸ h2)⟩
    have eq (i) (hi : i ∈ T) : W i N = insert (g i) (W i t) := by
      apply Subset.antisymm
      · intro p h
        exact mem_insert.mpr (or_iff_not_imp_left.mpr (nw i p h))
      exact insert_subset ((wm i N _).mpr ⟨(hg i).1 hi,dvd_trans (gi i) had⟩) (wt i)
    have out (j) (hj : j ∉ T) : w j N = w j t := by
      change (W j N).card = (W j t).card
      apply congrArg Finset.card
      apply Subset.antisymm _ (wt j)
      intro p h
      apply nw j p h
      rw [(hg j).2 hj]
      exact (hp j p ((wm j N p).mp h).1).ne_one
    refine ⟨?_,?_,?_⟩
    · apply prod_le_prod
      intro i hi
      change (W i N).card ≤ 1 + (W i t).card
      rw [eq i hi,add_comm];exact card_insert_le _ _
    · constructor
      · intro h
        refine ⟨hT,?_,?_⟩
        · intro i hi
          rw [ihit]
          change 0 < (W i N).card
          exact card_pos.mpr ⟨_,(wm i _ _).mpr ⟨(hg i).1 hi,dvd_trans (gi i) had⟩⟩
        · intro j hj hx hj'
          have h1 := (ihit j N).mp hj'
          rw [out j hj,h j hj hx] at h1
          omega
      · intro h j hj hx
        have h1 := h.2.2 j hj hx
        rw [ihit,out j hj] at h1
        exact Nat.eq_zero_of_not_pos h1
    · intro h
      have non (i) (hi : i ∈ T) : ¬ g i ∣ t := by
        intro ht
        apply h i hi _ ((hg i).1 hi)
        rw [sq]
        exact dvd_trans (mul_dvd_mul (gi i) ht) (dvd_of_eq atn)
      constructor
      · apply prod_congr rfl
        intro i hi
        change (W i N).card = 1 + (W i t).card
        rw [eq i hi,card_insert_of_notMem (fun e => non i hi ((wm i t _).mp e).2),add_comm]
      · change a.Coprime t
        rw [← hga]
        apply Nat.coprime_prod_left_iff.mpr
        intro i _
        by_cases hi : i ∈ T
        · exact (hp i _ ((hg i).1 hi)).coprime_iff_not_dvd.mpr (non i hi)
        simp [(hg i).2 hi]
  have pos (N a) (hN : 1 ≤ N) (ha : a ∈ S N) : 1 ≤ a ∧ 1 ≤ N/a := by
    have e := Nat.mul_div_cancel' (mem_filter.mp ha).2
    exact ⟨Nat.pos_of_dvd_of_pos (mem_filter.mp ha).2 hN,Nat.pos_of_mul_pos_left (by rw [e];exact hN)⟩
  constructor
  · intro N hN hs
    rw [fsum]
    by_cases h : first T N
    · rw [if_pos h]
      have pd : 0 < D N := prod_pos (fun i hi => (ihit i N).mp (h.2.1 hi))
      have eq (a) (ha : a ∈ S N) : Z N a = f N / (D N:ℂ) := by
        have e := forTerm N a ha
        obtain ⟨hd,hc⟩ := e.2.2 hs
        obtain ⟨h1,h2⟩ := pos N a hN ha
        unfold Z
        rw [if_pos (e.2.1.mpr h),← hd,← hm a _ h1 h2 hc,Nat.mul_div_cancel' (mem_filter.mp ha).2]
      rw [sum_congr rfl eq,sum_const,count,nsmul_eq_mul]
      have hn : (D N:ℂ) ≠ 0 := by exact_mod_cast pd.ne'
      field_simp
    rw [if_neg h]
    apply sum_eq_zero
    intro a ha
    exact if_neg (mt (forTerm N a ha).2.1.mp h)
  · intro N hN
    rw [fsum]
    by_cases hz : D N = 0
    · have hs := card_eq_zero.mp ((count N).trans hz)
      simp [hs]
    have dp : (0:ℝ) < D N := by exact_mod_cast Nat.pos_of_ne_zero hz
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _a ∈ S N, 1 / (D N:ℝ) := by
        apply sum_le_sum
        intro a ha
        obtain ⟨h1,h2⟩ := pos N a hN ha
        unfold Z
        split
        · rw [norm_div,norm_mul,Complex.norm_natCast]
          have hmul : ‖f a‖ * ‖f (N/a)‖ ≤ 1 :=
            (mul_le_mul (hf a h1) (hf (N/a) h2) (norm_nonneg _) zero_le_one).trans (le_of_eq (one_mul _))
          exact (div_le_div_of_nonneg_right hmul (Nat.cast_nonneg (M (N/a)))).trans
            (one_div_le_one_div_of_le dp (Nat.cast_le.mpr (forTerm N a ha).1))
        · rw [norm_zero];exact one_div_nonneg.mpr dp.le
      _ = 1 := by rw [sum_const,count,nsmul_eq_mul,one_div,mul_inv_cancel₀ dp.ne']
