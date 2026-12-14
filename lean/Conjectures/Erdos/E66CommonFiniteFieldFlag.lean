import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


open scoped Classical
private abbrev gpV (p n : ℕ) := Fin n → ZMod p
private abbrev gpG (p n : ℕ) [Fact (Nat.Prime p)] :=
  gpV p n ≃ₗ[ZMod p] gpV p n

private noncomputable def gpHit (P : Prop) : ℝ := if P then 1 else 0
private noncomputable def gpCost {α : Type} [Fintype α] (P : α → Prop) (z : ℝ) : Prop :=
  (∑ i, gpHit (P i)) ≤ (Fintype.card α : ℝ) * z

private def gpSame {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (L : gpG p n) (x y : gpV p n) :=
  ∀ i : Fin n, i.val < t → L x i = L y i

private noncomputable def gpFib {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (L : gpG p n)
    (S : Finset (gpV p n)) (y : gpV p n) :=
  S.filter (fun x => gpSame t L x y)

private noncomputable def gpBad {p n : ℕ} [Fact (Nat.Prime p)] (s : ℕ)
    (E : Finset (gpV p n)) (L : gpG p n) :=
  E.filter (fun x => 2 ≤ (gpFib s L E x).card)

private noncomputable def gpTri {p n : ℕ} [Fact (Nat.Prime p)] (S : Finset (gpV p n)) :=
  (S.product (S.product S)).filter
    (fun z => LinearIndependent (ZMod p) ![z.2.1 - z.1, z.2.2 - z.1])

private noncomputable def gpOrd {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ)
    (S : Finset (gpV p n)) (L : gpG p n) : ℝ :=
  ∑ x ∈ S, ∑ y ∈ S, gpHit (x ≠ y ∧ gpSame t L x y)

private noncomputable def gpTr {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ)
    (S : Finset (gpV p n)) (L : gpG p n) : ℝ :=
  ∑ z ∈ gpTri S, gpHit (gpSame t L z.1 z.2.1 ∧ gpSame t L z.1 z.2.2)

private def gpProj {p n s : ℕ} (hs : s ≤ n) (x : gpV p n) : gpV p s :=
  fun i => x ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩

noncomputable local instance gpFintype {p n : ℕ} [Fact (Nat.Prime p)] : Fintype (gpG p n) :=
  Fintype.ofInjective (fun g : gpG p n => (g : gpV p n → gpV p n))
    (fun _ _ e => LinearEquiv.ext (congrFun e))


private def gpOrbJoin {p n t : ℕ} (x : gpV p n) (a : gpV p t) : gpV p n :=
  fun i => if h : i.val < t then a ⟨i.val, h⟩ else x i

private def gpOrbTail {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) :
    gpV p n →ₗ[ZMod p] gpV p n where
  toFun x i := if i.val < t then 0 else x i
  map_add' x y := by
    funext i
    by_cases hi : i.val < t <;> simp [hi]
  map_smul' k x := by
    funext i
    by_cases hi : i.val < t <;> simp [hi]

private theorem gpOrbLeft {p n t : ℕ} [Fact (Nat.Prime p)]
    {x : gpV p n} (hx : ∀ i : Fin n, i.val < t → x i = 0) (a : gpV p t) :
    gpOrbTail t (gpOrbJoin x a) = x := by
  funext i
  change (if i.val < t then 0 else gpOrbJoin x a i) = x i
  by_cases hi : i.val < t
  · simp [hi, hx i hi]
  · simp [hi, gpOrbJoin]

private theorem gpOrbRight {p n t : ℕ} (ht : t ≤ n)
    {x y : gpV p n} {a b : gpV p t} (h : gpOrbJoin x a = gpOrbJoin y b) : a = b := by
  funext i
  have hh := congrFun h (⟨i.val, lt_of_lt_of_le i.isLt ht⟩ : Fin n)
  simpa only [gpOrbJoin, dite_eq_left i.isLt] using hh

private theorem gpOrb1 {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n) :
    let S := Finset.univ.filter (fun x : gpV p n => x ≠ 0)
    (S.filter (fun x => ∀ i : Fin n, i.val < t → x i = 0)).card * p ^ t ≤ S.card := by
  intro S
  let T := S.filter (fun x => ∀ i : Fin n, i.val < t → x i = 0)
  have H : (T ×ˢ (Finset.univ : Finset (gpV p t))).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun z => gpOrbJoin z.1 z.2) ?_ ?_
    · intro z hz
      obtain ⟨hs, hx⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hz).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun he => ?_⟩
      have hleft := gpOrbLeft hx z.2
      change gpOrbJoin z.1 z.2 = 0 at he
      rw [he, map_zero] at hleft
      exact (Finset.mem_filter.mp hs).2 hleft.symm
    · intro z hz w hw h
      have hleft := congrArg (gpOrbTail (p := p) (n := n) t) h
      rw [gpOrbLeft (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2,
        gpOrbLeft (Finset.mem_filter.mp (Finset.mem_product.mp hw).1).2] at hleft
      exact Prod.ext hleft (gpOrbRight ht h)
  rw [Finset.card_product, Finset.card_univ, Fintype.card_pi_const, ZMod.card] at H
  exact H

-- Filling the zero coordinates independently preserves independence,
-- since the coordinate projection still recovers the original pair.
set_option maxHeartbeats 1200000 in
private theorem gpOrb2 {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n) :
    let S := Finset.univ.filter (fun z : gpV p n × gpV p n =>
      LinearIndependent (ZMod p) ![z.1, z.2])
    (S.filter (fun z => (∀ i : Fin n, i.val < t → z.1 i = 0) ∧
      (∀ i : Fin n, i.val < t → z.2 i = 0))).card * p ^ (2 * t) ≤ S.card := by
  intro S
  let T := S.filter (fun z => (∀ i : Fin n, i.val < t → z.1 i = 0) ∧
    (∀ i : Fin n, i.val < t → z.2 i = 0))
  have H : (T ×ˢ (Finset.univ : Finset (gpV p t × gpV p t))).card ≤ S.card := by
    refine Finset.card_le_card_of_injOn (fun z =>
      (gpOrbJoin z.1.1 z.2.1, gpOrbJoin z.1.2 z.2.2)) ?_ ?_
    · intro z hz
      obtain ⟨hs, hx, hy⟩ := Finset.mem_filter.mp (Finset.mem_product.mp hz).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply LinearIndependent.of_comp (gpOrbTail (p := p) (n := n) t)
      have he : (gpOrbTail (p := p) (n := n) t) ∘
          ![gpOrbJoin z.1.1 z.2.1, gpOrbJoin z.1.2 z.2.2] = ![z.1.1,z.1.2] := by
        funext i
        fin_cases i
        · exact gpOrbLeft hx z.2.1
        · exact gpOrbLeft hy z.2.2
      rw [he]
      exact (Finset.mem_filter.mp hs).2
    · intro z hz w hw h
      have hx := (Finset.mem_filter.mp (Finset.mem_product.mp hz).1).2
      have hy := (Finset.mem_filter.mp (Finset.mem_product.mp hw).1).2
      have h₁ : gpOrbJoin z.1.1 z.2.1 = gpOrbJoin w.1.1 w.2.1 := congrArg Prod.fst h
      have h₂ : gpOrbJoin z.1.2 z.2.2 = gpOrbJoin w.1.2 w.2.2 := congrArg Prod.snd h
      have he₁ := congrArg (gpOrbTail (p := p) (n := n) t) h₁
      have he₂ := congrArg (gpOrbTail (p := p) (n := n) t) h₂
      rw [gpOrbLeft hx.1, gpOrbLeft hy.1] at he₁
      rw [gpOrbLeft hx.2, gpOrbLeft hy.2] at he₂
      exact Prod.ext (Prod.ext he₁ he₂) (Prod.ext (gpOrbRight ht h₁) (gpOrbRight ht h₂))
  rw [Finset.card_product, Finset.card_univ, Fintype.card_prod,
    Fintype.card_pi_const, ZMod.card] at H
  rw [two_mul, pow_add]
  exact H


private theorem gpUniform {G X : Type} [Group G] [Fintype G] (S : Finset X)
    (a : X) (ha : a ∈ S) (act : G → X → X)
    (h1 : ∀ z, act 1 z = z)
    (hm : ∀ g k z, act (g * k) z = act g (act k z))
    (hs : ∀ g z, z ∈ S → act g z ∈ S)
    (htrans : ∀ z ∈ S, ∃ g, act g a = z)
    (H : X → Prop) [DecidablePred H] (q : ℕ) (hq : 0 < q)
    (hcard : (S.filter H).card * q ≤ S.card) :
    gpCost (fun g => H (act g a)) (1 / (q : ℝ)) := by
  have heq (z) (hz : z ∈ S) :
      (∑ g, gpHit (H (act g z))) = ∑ g, gpHit (H (act g a)) := by
    obtain ⟨k, rfl⟩ := htrans z hz
    refine Fintype.sum_equiv (Equiv.mulRight k) _ _ fun g => ?_
    change _ = gpHit (H (act (g*k) a))
    rw [hm]
  have hsums (g : G) : (∑ z ∈ S, gpHit (H (act g z))) = ((S.filter H).card : ℝ) := by
    calc
      _ = ∑ z ∈ S, gpHit (H z) := by
        refine Finset.sum_bij' (fun z _ => act g z) (fun z _ => act g⁻¹ z)
          (fun z hz => hs g _ hz) (fun z hz => hs g⁻¹ _ hz) ?_ ?_ (fun _ _ => rfl)
        · intro z hz; rw [← hm, inv_mul_cancel, h1]
        · intro z hz; rw [← hm, mul_inv_cancel, h1]
      _ = _ := by
        have hh : ∀ z, gpHit (H z) = if H z then (1 : ℝ) else 0 := by
          intro z; by_cases hz : H z <;> simp [gpHit, hz]
        simp only [hh, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hd : (S.card : ℝ) * (∑ g, gpHit (H (act g a))) =
      (Fintype.card G : ℝ) * ((S.filter H).card : ℝ) := by
    calc
      _ = ∑ _z ∈ S, ∑ g, gpHit (H (act g a)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ z ∈ S, ∑ g, gpHit (H (act g z)) := Finset.sum_congr rfl (fun z hz => (heq z hz).symm)
      _ = _ := by rw [Finset.sum_comm]; simp only [hsums, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
  have hpos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨a, ha⟩)
  have hr : ((S.filter H).card : ℝ) ≤ S.card * (1 / (q : ℝ)) := by
    rw [← mul_div_assoc, mul_one]
    apply (le_div_iff₀ (Nat.cast_pos.mpr hq)).mpr
    exact_mod_cast hcard
  unfold gpCost
  refine le_of_mul_le_mul_left ?_ hpos
  rw [hd, mul_left_comm (S.card : ℝ)]
  exact mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _)

private theorem gpTrans {p n : ℕ} [Fact (Nat.Prime p)] {ι : Type} [Fintype ι]
    {u v : ι → gpV p n} (hu : LinearIndependent (ZMod p) u)
    (hv : LinearIndependent (ZMod p) v) : ∃ g : gpG p n, ∀ i, g (u i) = v i := by
  let f := hu.linearCombinationEquiv.symm.trans hv.linearCombinationEquiv
  obtain ⟨g, hg⟩ := Submodule.exists_linearEquiv_restrict_eq f
  refine ⟨g, fun i => ?_⟩
  have h := hg (hu.linearCombinationEquiv (Finsupp.single i 1))
  simpa [f] using h.symm

private theorem gpEqZero {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ)
    (x y : gpV p n) (L : gpG p n) :
    gpSame t L x y ↔ ∀ i : Fin n, i.val < t → L (y - x) i = 0 := by
  simp only [gpSame, map_sub, Pi.sub_apply, sub_eq_zero]
  exact ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩

set_option maxHeartbeats 1700000 in
private theorem gpOne {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n)
    (x y : gpV p n) (h : x ≠ y) :
    gpCost (fun L : gpG p n => gpSame t L x y) (1 / (p : ℝ)^t) := by
  let S := Finset.univ.filter (fun a : gpV p n => a ≠ 0)
  have ne : y - x ≠ 0 := sub_ne_zero.mpr h.symm
  have mem : y - x ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩
  have stab (L : gpG p n) (z : gpV p n) (hz : z ∈ S) : L z ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e => (Finset.mem_filter.mp hz).2
      (L.injective (e.trans (map_zero L).symm))⟩
  have tr (z : gpV p n) (hz : z ∈ S) : ∃ L : gpG p n, L (y - x) = z := by
    have ha : LinearIndependent (ZMod p) (fun _ : Unit => y - x) :=
      linearIndependent_unique_iff.mpr ne
    have hb : LinearIndependent (ZMod p) (fun _ : Unit => z) :=
      linearIndependent_unique_iff.mpr (Finset.mem_filter.mp hz).2
    obtain ⟨L, hL⟩ := gpTrans ha hb
    exact ⟨L, hL ()⟩
  have hp := (Fact.out : Nat.Prime p).pos
  have hc := gpUniform S (y - x) mem (fun (L : gpG p n) z => L z)
    (fun _ => rfl) (fun _ _ _ => rfl) stab tr
    (fun z => ∀ i : Fin n, i.val < t → z i = 0) (p ^ t) (pow_pos hp t) (gpOrb1 t ht)
  simpa only [gpEqZero, Nat.cast_pow] using hc

set_option maxHeartbeats 2200000 in
private theorem gpTwo {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n)
    (x y z : gpV p n) (h : LinearIndependent (ZMod p) ![y - x, z - x]) :
    gpCost (fun L : gpG p n => gpSame t L x y ∧ gpSame t L x z)
      (1 / (p : ℝ)^(2*t)) := by
  let S := Finset.univ.filter (fun w : gpV p n × gpV p n =>
    LinearIndependent (ZMod p) ![w.1, w.2])
  let act := fun (L : gpG p n) (w : gpV p n × gpV p n) => (L w.1, L w.2)
  have mem : (y - x, z - x) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  have stab (L : gpG p n) (w : gpV p n × gpV p n) (hw : w ∈ S) : act L w ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hL := (Finset.mem_filter.mp hw).2.map' L.toLinearMap L.ker
    have e : (L.toLinearMap ∘ ![w.1, w.2]) = ![(act L w).1, (act L w).2] := by
      funext i
      fin_cases i <;> rfl
    rw [e] at hL
    exact hL
  have tr (w : gpV p n × gpV p n) (hw : w ∈ S) :
      ∃ L : gpG p n, act L (y - x, z - x) = w := by
    obtain ⟨L, hL⟩ := gpTrans h (Finset.mem_filter.mp hw).2
    exact ⟨L, Prod.ext (hL 0) (hL 1)⟩
  have hp := (Fact.out : Nat.Prime p).pos
  have hc := gpUniform S (y - x, z - x) mem act (fun _ => rfl)
    (fun _ _ _ => rfl) stab tr
    (fun w => (∀ i : Fin n, i.val < t → w.1 i = 0) ∧
      (∀ i : Fin n, i.val < t → w.2 i = 0))
    (p ^ (2 * t)) (pow_pos hp _) (gpOrb2 t ht)
  simpa only [gpEqZero, act, Nat.cast_pow] using hc


private theorem gpOrdAve {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n)
    (S : Finset (gpV p n)) :
    (∑ L : gpG p n, gpOrd t S L) ≤
      (Fintype.card (gpG p n) : ℝ) * ((S.card : ℝ) * ((S.card : ℝ) - 1) / (p : ℝ)^t) := by
  let w := (Fintype.card (gpG p n) : ℝ) * (1 / (p : ℝ)^t)
  unfold gpOrd
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _x ∈ S, ((S.card : ℝ) - 1) * w := by
      refine Finset.sum_le_sum fun x hx => ?_
      rw [Finset.sum_comm, ← Finset.add_sum_erase S _ hx]
      have hz : (∑ L : gpG p n, gpHit (x ≠ x ∧ gpSame t L x x)) = 0 := by simp [gpHit]
      rw [hz, zero_add]
      calc
        _ ≤ ∑ _y ∈ S.erase x, w := by
          refine Finset.sum_le_sum fun y hy => ?_
          have hne : x ≠ y := (Finset.mem_erase.mp hy).1.symm
          simp only [and_iff_right hne]
          exact gpOne t ht x y hne
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hx,
            Nat.cast_sub (Finset.card_pos.mpr ⟨x, hx⟩), Nat.cast_one]
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      unfold w
      ring

private theorem gpTrAve {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n)
    (S : Finset (gpV p n)) :
    (∑ L : gpG p n, gpTr t S L) ≤
      (Fintype.card (gpG p n) : ℝ) * (((gpTri S).card : ℝ) / (p : ℝ)^(2*t)) := by
  unfold gpTr
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _z ∈ gpTri S, (Fintype.card (gpG p n) : ℝ) * (1 / (p : ℝ)^(2*t)) := by
      exact Finset.sum_le_sum fun z hz =>
        gpTwo t ht z.1 z.2.1 z.2.2 (Finset.mem_filter.mp hz).2
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      ring


-- For two different points at most p third points lie on their affine line.
set_option maxHeartbeats 1600000 in
private theorem gpTripleCount {p n : ℕ} [Fact (Nat.Prime p)] (F : Finset (gpV p n)) :
    F.card * (F.card - 1) * (F.card - p) ≤ (gpTri F).card := by
  classical
  unfold gpTri
  rw [Finset.card_filter, show F.product (F.product F) = F ×ˢ (F ×ˢ F) by rfl,
    Finset.sum_product, Nat.mul_assoc]
  have mulcard (G : Finset (gpV p n)) (k : ℕ) :
      G.card * k = ∑ _x ∈ G, k := by rw [Finset.sum_const, smul_eq_mul]
  rw [mulcard]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [Finset.sum_product, Finset.sum_comm, ← Finset.card_erase_of_mem hx, mulcard]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset x F)
    (fun _ _ _ => Nat.zero_le _))
  refine Finset.sum_le_sum fun z hz => ?_
  have hn : z ≠ x := (Finset.mem_erase.mp hz).1
  let line := Finset.univ.image (fun a : ZMod p => a • (z - x) + x)
  have hline : line.card ≤ p := by
    exact Finset.card_image_le.trans ((Finset.card_univ.trans (ZMod.card p)).le)
  have hsub : F \ line ⊆ F.filter (fun w =>
      LinearIndependent (ZMod p) ![w - x, z - x]) := by
    intro w hw
    obtain ⟨hwF, hnot⟩ := Finset.mem_sdiff.mp hw
    refine Finset.mem_filter.mpr ⟨hwF, linearIndependent_fin2.mpr
      ⟨sub_ne_zero.mpr hn, ?_⟩⟩
    intro a ha
    change a • (z - x) = w - x at ha
    exact hnot (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (eq_sub_iff_add_eq.mp ha)⟩)
  have hsmall : (F ∩ line).card ≤ p :=
    (Finset.card_le_card Finset.inter_subset_right).trans hline
  have hlarge : F.card - p ≤ (F \ line).card := by
    apply Nat.sub_le_iff_le_add.mpr
    exact (Finset.card_sdiff_add_card_inter F line).symm.le.trans
      (Nat.add_le_add_left hsmall _)
  have hfin := hlarge.trans (Finset.card_le_card hsub)
  rw [Finset.card_filter] at hfin
  exact hfin

set_option maxHeartbeats 1600000 in
private theorem gpBig {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (S : Finset (gpV p n))
    (L : gpG p n) (y : gpV p n) (b : ℕ) (hb : p < b) (hy : b ≤ (gpFib t L S y).card) :
    (b : ℝ) * ((b : ℝ)-1) * ((b : ℝ)-(p : ℝ)) ≤ gpTr t S L := by
  classical
  let F := gpFib t L S y
  have hcount : b * (b - 1) * (b - p) ≤ (gpTri F).card := by
    exact (Nat.mul_le_mul (Nat.mul_le_mul hy (Nat.sub_le_sub_right hy 1))
      (Nat.sub_le_sub_right hy p)).trans (gpTripleCount F)
  have hcountR : (b : ℝ) * ((b : ℝ)-1) * ((b : ℝ)-(p : ℝ)) ≤ ((gpTri F).card : ℝ) := by
    have hr := (Nat.cast_le (α := ℝ)).mpr hcount
    simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ b by omega), Nat.cast_one,
      Nat.cast_sub hb.le] using hr
  have hF : F ⊆ S := Finset.filter_subset _ _
  have hsub : gpTri F ⊆ gpTri S := by
    intro z hz
    obtain ⟨he, hl⟩ := Finset.mem_filter.mp hz
    obtain ⟨h1, h23⟩ := Finset.mem_product.mp he
    obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hF h1,
      Finset.mem_product.mpr ⟨hF h2, hF h3⟩⟩, hl⟩
  have sameF {u v : gpV p n} (hu : u ∈ F) (hv : v ∈ F) : gpSame t L u v := by
    intro i hi
    exact ((Finset.mem_filter.mp hu).2 i hi).trans ((Finset.mem_filter.mp hv).2 i hi).symm
  refine hcountR.trans ?_
  unfold gpTr
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun _ _ _ => by unfold gpHit; split <;> simp))
  exact le_of_eq (by
    calc
      _ = ∑ _z ∈ gpTri F, (1 : ℝ) := by simp
      _ = _ := by
        refine Finset.sum_congr rfl fun z hz => ?_
        obtain ⟨h1, h23⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hz).1
        obtain ⟨h2, h3⟩ := Finset.mem_product.mp h23
        unfold gpHit
        split
        · rfl
        · rename_i h
          exact (h ⟨sameF h1 h2, sameF h1 h3⟩).elim)


private theorem gpRow {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ)
    (S : Finset (gpV p n)) (L : gpG p n) (x : gpV p n) (hx : x ∈ S) :
    ((gpFib t L S x).card : ℝ) = (∑ y ∈ S, gpHit (x ≠ y ∧ gpSame t L x y)) + 1 := by
  have h : (∑ y ∈ S, if x = y then (1 : ℝ) else 0) = 1 := by simp [hx]
  rw [← h, ← Finset.sum_add_distrib]
  unfold gpFib
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases e : x = y
  · subst y
    simp [gpHit, gpSame]
  · have he : gpSame t L y x ↔ gpSame t L x y :=
      ⟨fun h i hi => (h i hi).symm, fun h i hi => (h i hi).symm⟩
    simp [gpHit, e, he]

private theorem gpBadLe {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ)
    (S : Finset (gpV p n)) (L : gpG p n) :
    ((gpBad t S L).card : ℝ) ≤ gpOrd t S L := by
  unfold gpBad gpOrd
  rw [← Finset.sum_boole]
  refine Finset.sum_le_sum fun x hx => ?_
  split
  · rename_i h
    have hh : (2 : ℝ) ≤ (gpFib t L S x).card := by exact_mod_cast h
    linarith only [hh, gpRow t S L x hx]
  · exact Finset.sum_nonneg fun _ _ => by unfold gpHit; split <;> simp

set_option maxHeartbeats 2000000 in
private theorem gpVar {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n)
    (S : Finset (gpV p n)) (L : gpG p n) (y : gpV p n) :
    |((gpFib t L S y).card : ℝ) - (S.card : ℝ) / (p : ℝ)^t| ^ 2 ≤
      gpOrd t S L + (S.card : ℝ) - (S.card : ℝ)^2 / (p : ℝ)^t := by
  let f : gpV p n → gpV p t := fun x i => L x (i.castLE ht)
  let N : gpV p t → ℝ := fun z => ((S.filter (fun x => f x = z)).card : ℝ)
  have nf (x : gpV p n) : N (f x) = ((gpFib t L S x).card : ℝ) := by
    have he : S.filter (fun u => f u = f x) = gpFib t L S x := by
      unfold gpFib
      refine Finset.filter_congr fun u _ => ?_
      constructor
      · intro h i hi
        exact congrFun h (⟨i.val, hi⟩ : Fin t)
      · intro h
        exact funext fun i => h (i.castLE ht) i.isLt
    dsimp only [N]
    rw [he]
  have hn : (∑ z, N z) = (S.card : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, N] using
      Finset.sum_fiberwise S f (fun _ => (1 : ℝ))
  have h2 : (∑ z, N z ^ 2) = gpOrd t S L + (S.card : ℝ) := by
    calc
      _ = ∑ x ∈ S, N (f x) := by
        rw [← Finset.sum_fiberwise' S f N]
        exact Finset.sum_congr rfl fun z _ => by rw [Finset.sum_const, nsmul_eq_mul, sq]
      _ = _ := by
        have he := Finset.sum_congr (s₁ := S) rfl
          (fun x hx => (nf x).trans (gpRow t S L x hx))
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at he
        exact he
  let μ : ℝ := S.card / (p : ℝ)^t
  have hw : 0 < p := (Fact.out : Nat.Prime p).pos
  have hpos : (p : ℝ)^t ≠ 0 := by positivity
  have hcard : Fintype.card (gpV p t) = p ^ t := by
    unfold gpV
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rw [sq_abs, ← nf y]
  calc
    _ ≤ ∑ z, (N z - μ)^2 := Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ (f y))
    _ = ∑ z, (N z ^ 2 - (2 * μ) * N z + μ ^ 2) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h2, hn,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcard, Nat.cast_pow]
      dsimp only [μ]
      field_simp
      ring


private theorem gpColHit (P : Prop) : 0 ≤ gpHit P := by
  unfold gpHit
  split <;> simp

-- When a new point is inserted, only pairs involving that point are new.
set_option maxHeartbeats 1600000 in
private theorem gpColPairs {p r s : ℕ} [Fact (Nat.Prime p)]
    (h : ∀ x y : gpV p s, x ≠ y →
      gpCost (fun U : gpG p s => gpSame r U x y) (1 / (p : ℝ)^r))
    (J : Finset (gpV p s)) :
    gpCost (fun U : gpG p s => ∃ x ∈ J, ∃ y ∈ J, x ≠ y ∧ gpSame r U x y)
      ((Nat.choose J.card 2 : ℝ) / (p : ℝ)^r) := by
  let P := fun (S : Finset (gpV p s)) (U : gpG p s) =>
    ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ gpSame r U x y
  induction J using Finset.induction_on with
  | empty => simp [gpCost, gpHit]
  | @insert a S has ih =>
    have insert_bound (U : gpG p s) :
        gpHit (P (insert a S) U) ≤
          (∑ b ∈ S, gpHit (gpSame r U a b)) + gpHit (P S U) := by
      have nn := Finset.sum_nonneg (s := S) (f := fun b => gpHit (gpSame r U a b))
        (fun _ _ => gpColHit _)
      by_cases hh : P (insert a S) U
      · have eq : gpHit (P (insert a S) U) = 1 := by simp [gpHit, hh]
        rw [eq]
        have one (b : gpV p s) (hb : b ∈ S) (hab : gpSame r U a b) :
            1 ≤ (∑ y ∈ S, gpHit (gpSame r U a y)) + gpHit (P S U) := by
          have le := Finset.single_le_sum (f := fun y => gpHit (gpSame r U a y))
            (fun _ _ => gpColHit _) hb
          rw [show gpHit (gpSame r U a b) = 1 by simp [gpHit, hab]] at le
          exact le.trans (le_add_of_nonneg_right (gpColHit _))
        obtain ⟨x, hx, y, hy, ne, hs⟩ := hh
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact one y ((Finset.mem_insert.mp hy).resolve_left (Ne.symm ne)) hs
        rcases Finset.mem_insert.mp hy with rfl | hyS
        · exact one x hxS (fun i hi => (hs i hi).symm)
        have old : P S U := ⟨x, hxS, y, hyS, ne, hs⟩
        rw [show gpHit (P S U) = 1 by simp [gpHit, old]]
        exact le_add_of_nonneg_left nn
      · rw [show gpHit (P (insert a S) U) = 0 by simp [gpHit, hh]]
        exact add_nonneg nn (gpColHit _)
    have he : (∑ U : gpG p s, ∑ b ∈ S, gpHit (gpSame r U a b)) ≤
        ∑ _b ∈ S, (Fintype.card (gpG p s) : ℝ) * (1 / (p : ℝ)^r) := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro b hb
      exact h a b (by rintro rfl; exact has hb)
    unfold gpCost at ih ⊢
    refine (Finset.sum_le_sum (s := Finset.univ) (fun U _ => insert_bound U)).trans ?_
    rw [Finset.sum_add_distrib]
    refine (add_le_add he ih).trans (le_of_eq ?_)
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_insert_of_notMem has,
      Nat.choose_succ_succ' S.card 1, Nat.choose_one_right, Nat.cast_add]
    ring

set_option maxHeartbeats 1600000 in
private theorem gpSepLocal {p n r s B : ℕ} [Fact (Nat.Prime p)]
    (hrs : r < s) (hs : s ≤ n) (E : Finset (gpV p n)) (L : gpG p n)
    (hB : (gpBad s E L).card ≤ B) :
    gpCost (fun U : gpG p s => ∃ x ∈ gpBad s E L, ∃ y ∈ gpBad s E L,
      gpSame r U (gpProj hs (L x)) (gpProj hs (L y)) ∧ ¬ gpSame s L x y)
      ((Nat.choose (B / 2) 2 : ℝ) / (p : ℝ)^r) := by
  let f := fun x => gpProj hs (L x)
  let J := (gpBad s E L).image f
  have eq (x y) : f x = f y ↔ gpSame s L x y := by
    constructor
    · intro e i hi
      exact congrFun e (⟨i.val, hi⟩ : Fin s)
    · intro h
      exact funext fun i => h ⟨i.val, i.isLt.trans_le hs⟩ i.isLt
  have many (z) (hz : z ∈ J) :
      2 ≤ ((gpBad s E L).filter fun x => f x = z).card := by
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    have hh := (Finset.mem_filter.mp hy).2
    refine hh.trans (Finset.card_le_card ?_)
    intro x hx
    obtain ⟨hxE, hxS⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxE, ?_⟩, (eq x y).mpr hxS⟩
    refine hh.trans (Finset.card_le_card ?_)
    intro u hu
    obtain ⟨huE, huS⟩ := Finset.mem_filter.mp hu
    exact Finset.mem_filter.mpr ⟨huE, fun i hi => (huS i hi).trans (hxS i hi).symm⟩
  have hJ : J.card ≤ B / 2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    calc
      _ = ∑ _z ∈ J, (2 : ℕ) := by simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum many
      _ = (gpBad s E L).card := (Finset.card_eq_sum_card_image f (gpBad s E L)).symm
      _ ≤ B := hB
  have hp := gpColPairs (gpOne r hrs.le) J
  unfold gpCost at hp ⊢
  refine le_trans ?_ (hp.trans (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose 2 hJ))
      (pow_nonneg (Nat.cast_nonneg p) _)) (Nat.cast_nonneg _)))
  apply Finset.sum_le_sum
  intro U _
  unfold gpHit
  split
  · rename_i hit
    obtain ⟨x, hx, y, hy, hxy, ne⟩ := hit
    exact le_of_eq (ite_eq_left (by exact ⟨f x, Finset.mem_image_of_mem f hx,
      f y, Finset.mem_image_of_mem f hy, fun e => ne ((eq x y).mp e), hxy⟩)).symm
  · split <;> simp

private def gpLiftFn {p n s : ℕ} [Fact (Nat.Prime p)] (hs : s ≤ n)
    (U : gpG p s) (x : gpV p n) : gpV p n :=
  fun i => if h : i.val < s then U (gpProj hs x) ⟨i.val, h⟩ else x i

private theorem gpLiftFnProj {p n s : ℕ} [Fact (Nat.Prime p)] (hs : s ≤ n)
    (U : gpG p s) (x : gpV p n) : gpProj hs (gpLiftFn hs U x) = U (gpProj hs x) := by
  funext i
  simp only [gpProj, gpLiftFn, dite_eq_left i.isLt]

private theorem gpLiftFnInv {p n s : ℕ} [Fact (Nat.Prime p)] (hs : s ≤ n)
    (U : gpG p s) (x : gpV p n) : gpLiftFn hs U.symm (gpLiftFn hs U x) = x := by
  funext i
  by_cases hi : i.val < s
  · rw [gpLiftFn, dite_eq_left hi, gpLiftFnProj, LinearEquiv.symm_apply_apply]
    rfl
  · simp only [gpLiftFn, dite_eq_right hi]

private def gpLiftU {p n s : ℕ} [Fact (Nat.Prime p)] (hs : s ≤ n)
    (U : gpG p s) : gpG p n where
  toFun := gpLiftFn hs U
  invFun := gpLiftFn hs U.symm
  left_inv := gpLiftFnInv hs U
  right_inv := gpLiftFnInv hs U.symm
  map_add' := by
    intro x y
    have hx : gpProj hs (x + y) = gpProj hs x + gpProj hs y := rfl
    funext i
    by_cases hi : i.val < s
    · simp only [Pi.add_apply, gpLiftFn, dite_eq_left hi, hx, map_add]
    · simp only [Pi.add_apply, gpLiftFn, dite_eq_right hi]
  map_smul' := by
    intro c x
    have hx : gpProj hs (c • x) = c • gpProj hs x := rfl
    funext i
    by_cases hi : i.val < s
    · simp only [gpLiftFn, dite_eq_left hi, Pi.smul_apply, hx, map_smul, RingHom.id_apply]
    · simp only [gpLiftFn, dite_eq_right hi, Pi.smul_apply, RingHom.id_apply]

private def gpLiftPerm {p n s : ℕ} [Fact (Nat.Prime p)] (hs : s ≤ n)
    (U : gpG p s) : Equiv.Perm (gpG p n) where
  toFun L := L.trans (gpLiftU hs U)
  invFun L := L.trans (gpLiftU hs U).symm
  left_inv L := LinearEquiv.ext fun x => (gpLiftU hs U).symm_apply_apply (L x)
  right_inv L := LinearEquiv.ext fun x => (gpLiftU hs U).apply_symm_apply (L x)

private theorem gpLiftSame {p n s : ℕ} [Fact (Nat.Prime p)] (hs : s ≤ n)
    (U : gpG p s) (L : gpG p n) (x y : gpV p n) :
    gpSame s (gpLiftPerm hs U L) x y ↔ gpSame s L x y := by
  have eq (M : gpG p n) : gpSame s M x y ↔ gpProj hs (M x) = gpProj hs (M y) :=
    ⟨fun h => funext fun i => h _ i.isLt, fun h i hi => congrFun h ⟨i.val, hi⟩⟩
  rw [eq, eq]
  change gpProj hs (gpLiftFn hs U (L x)) = gpProj hs (gpLiftFn hs U (L y)) ↔ _
  rw [gpLiftFnProj, gpLiftFnProj, U.injective.eq_iff]

private theorem gpLiftBad {p n s : ℕ} [Fact (Nat.Prime p)] (hs : s ≤ n)
    (U : gpG p s) (L : gpG p n) (E : Finset (gpV p n)) :
    gpBad s E (gpLiftPerm hs U L) = gpBad s E L := by
  have eq (x) : gpFib s (gpLiftPerm hs U L) E x = gpFib s L E x := by
    ext y
    simp only [gpFib, Finset.mem_filter, gpLiftSame]
  simp only [gpBad, eq]

set_option maxHeartbeats 1200000 in
private theorem gpSep {p n r s B : ℕ} [Fact (Nat.Prime p)]
    (hrs : r < s) (hs : s ≤ n)
    (E : Finset (gpV p n)) :
    gpCost (fun L : gpG p n => (gpBad s E L).card ≤ B ∧
      ∃ x ∈ gpBad s E L, ∃ y ∈ gpBad s E L, gpSame r L x y ∧ ¬ gpSame s L x y)
      ((Nat.choose (B / 2) 2 : ℝ) / (p : ℝ)^r) := by
  let P := fun L : gpG p n => (gpBad s E L).card ≤ B ∧
      ∃ x ∈ gpBad s E L, ∃ y ∈ gpBad s E L, gpSame r L x y ∧ ¬ gpSame s L x y
  let z := (Nat.choose (B / 2) 2 : ℝ) / (p : ℝ)^r
  have hz : 0 ≤ z := div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)
  have bound (L : gpG p n) :
      (∑ U : gpG p s, gpHit (P (gpLiftPerm hs U L))) ≤ (Fintype.card (gpG p s) : ℝ) * z := by
    by_cases hB : (gpBad s E L).card ≤ B
    · have h := gpSepLocal hrs hs E L hB
      unfold gpCost at h
      refine le_trans (Finset.sum_le_sum ?_) h
      intro U _
      dsimp only [P]
      rw [gpLiftBad]
      have imp : ∀ x y, gpSame r (gpLiftPerm hs U L) x y →
          gpSame r U (gpProj hs (L x)) (gpProj hs (L y)) := by
        intro x y hxy i hi
        have eq := hxy ⟨i.val, Nat.lt_of_lt_of_le i.isLt hs⟩ hi
        change gpLiftFn hs U (L x) ⟨i.val, _⟩ = gpLiftFn hs U (L y) ⟨i.val, _⟩ at eq
        simpa only [gpLiftFn, dite_eq_left i.isLt] using eq
      unfold gpHit
      split
      · next he =>
          obtain ⟨_, x, hx, y, hy, hxy, hne⟩ := he
          have hc := mt (gpLiftSame hs U L x y).mpr hne
          rw [ite_eq_left (show ∃ x ∈ gpBad s E L, ∃ y ∈ gpBad s E L,
            gpSame r U (gpProj hs (L x)) (gpProj hs (L y)) ∧ ¬ gpSame s L x y from
              ⟨x, hx, y, hy, imp x y hxy, hc⟩)]
      · split <;> simp
    · have hn (U : gpG p s) : ¬ P (gpLiftPerm hs U L) := by
        intro h
        exact hB ((gpLiftBad hs U L E) ▸ h.1)
      simp only [gpHit, ite_eq_right (hn _), Finset.sum_const_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hz
  have hn : 0 < (Fintype.card (gpG p s) : ℝ) := by exact_mod_cast Fintype.card_pos
  unfold gpCost
  refine le_of_mul_le_mul_left ?_ hn
  calc
    _ = ∑ U : gpG p s, ∑ L : gpG p n, gpHit (P (gpLiftPerm hs U L)) := by
      simp_rw [show ∀ U : gpG p s, (∑ L : gpG p n, gpHit (P (gpLiftPerm hs U L))) =
        ∑ L : gpG p n, gpHit (P L) from
          fun U => Equiv.sum_comp (gpLiftPerm hs U) (fun L => gpHit (P L))]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ∑ _L : gpG p n, (Fintype.card (gpG p s) : ℝ) * z := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun L _ => bound L
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_left_comm]


private theorem gpMarkov {α : Type} [Fintype α] (P : α → Prop) (f : α → ℝ)
    (M z : ℝ) (hM : 0 < M) (h : ∀ i, 0 ≤ f i) (hp : ∀ i, P i → M ≤ f i)
    (hf : (∑ i, f i) ≤ (Fintype.card α : ℝ) * z) : gpCost P (z / M) := by
  unfold gpCost
  rw [← mul_div_assoc, le_div_iff₀ hM, Finset.sum_mul]
  refine le_trans (Finset.sum_le_sum ?_) hf
  intro i _
  by_cases hi : P i
  · simpa only [gpHit, ite_eq_left hi, one_mul] using hp i hi
  · simpa only [gpHit, ite_eq_right hi, zero_mul] using h i

private theorem gpUnion {α : Type} [Fintype α] {P Q : α → Prop} {a b : ℝ}
    (hp : gpCost P a) (hq : gpCost Q b) : gpCost (fun i => P i ∨ Q i) (a+b) := by
  unfold gpCost at *
  rw [mul_add]
  refine le_trans ?_ (add_le_add hp hq)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by
    by_cases h : P i <;> by_cases k : Q i <;> simp [gpHit, h, k]

private theorem gpAny {α ι : Type} [Fintype α] [Fintype ι] (P : ι → α → Prop)
    (z : ι → ℝ) (hp : ∀ j, gpCost (P j) (z j)) :
    gpCost (fun i => ∃ j, P j i) (∑ j, z j) := by
  unfold gpCost at *
  rw [Finset.mul_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun j _ => hp j)
  rw [Finset.sum_comm (s := (Finset.univ : Finset ι))]
  apply Finset.sum_le_sum
  intro i _
  have hn (j : ι) : 0 ≤ gpHit (P j i) := by unfold gpHit; split <;> simp
  by_cases h : ∃ j, P j i
  · obtain ⟨j, hj⟩ := h
    have hl := Finset.single_le_sum (f := fun k => gpHit (P k i))
      (fun k _ => hn k) (Finset.mem_univ j)
    simpa only [gpHit, ite_eq_left hj, ite_eq_left (show ∃ j, P j i from ⟨j, hj⟩)] using hl
  · simpa only [gpHit, ite_eq_right h] using
      (Finset.sum_nonneg (s := Finset.univ) (f := fun j => gpHit (P j i)) (fun j _ => hn j))

private theorem gpPick {α : Type} [Fintype α] [Nonempty α] {P : α → Prop} {z : ℝ}
    (hp : gpCost P z) (hz : z < 1) : ∃ i, ¬ P i := by
  by_contra! hh
  have he : (∑ i, gpHit (P i)) = (Fintype.card α : ℝ) := by simp [gpHit, hh]
  unfold gpCost at hp
  rw [he] at hp
  have hpos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  exact (not_lt_of_ge hp) (mul_lt_of_lt_one_right hpos hz)


private theorem gpTrNN {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (S : Finset (gpV p n))
    (L : gpG p n) : 0 ≤ gpTr t S L := by
  exact Finset.sum_nonneg fun z _ => by unfold gpHit; split <;> simp

private theorem gpTcost {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n)
    (S : Finset (gpV p n)) (b : ℕ) (hb : p < b) :
    gpCost (fun L : gpG p n => ∃ y, b ≤ (gpFib t L S y).card)
      (((gpTri S).card : ℝ) /
        ((p : ℝ) ^ (2*t) * (b : ℝ) * ((b : ℝ)-1) * ((b : ℝ)-(p : ℝ)))) := by
  have hp : 1 < p := (Fact.out : Nat.Prime p).one_lt
  have hb1 : (1 : ℝ) < b := by exact_mod_cast hp.trans hb
  have hbp : (p : ℝ) < b := by exact_mod_cast hb
  rw [mul_assoc _ _ ((b : ℝ)-(p : ℝ)), mul_assoc _ (b : ℝ), ← div_div]
  rw [← mul_assoc (b : ℝ)]
  apply gpMarkov _ (gpTr t S) _ _ _ (gpTrNN t S) _ (gpTrAve t ht S)
  · exact mul_pos (mul_pos (by positivity) (sub_pos.mpr hb1)) (sub_pos.mpr hbp)
  · rintro L ⟨y,hy⟩
    exact gpBig t S L y b hb hy

private theorem gpEcost {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n)
    (S : Finset (gpV p n)) :
    gpCost (fun L : gpG p n => ∃ z ∈ gpTri S, gpSame t L z.1 z.2.1 ∧ gpSame t L z.1 z.2.2)
      (((gpTri S).card : ℝ) / (p : ℝ)^(2*t)) := by
  have h := gpMarkov
    (fun L : gpG p n => ∃ z ∈ gpTri S, gpSame t L z.1 z.2.1 ∧ gpSame t L z.1 z.2.2)
    (gpTr t S) 1 _ zero_lt_one (gpTrNN t S) (by
      rintro L ⟨z,hz,h⟩
      unfold gpTr
      calc
        (1 : ℝ) = gpHit (gpSame t L z.1 z.2.1 ∧ gpSame t L z.1 z.2.2) := by simp [gpHit,h]
        _ ≤ _ := Finset.single_le_sum (f := fun w : gpV p n × gpV p n × gpV p n =>
          gpHit (gpSame t L w.1 w.2.1 ∧ gpSame t L w.1 w.2.2))
          (fun _ _ => by unfold gpHit; split <;> simp) hz)
    (gpTrAve t ht S)
  rwa [div_one] at h


set_option maxHeartbeats 1200000 in
private theorem gpVcost {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n)
    (S : Finset (gpV p n)) (η : ℝ) (hη : 0 < η) :
    gpCost (fun L : gpG p n => ∃ y,
      η < |((gpFib t L S y).card : ℝ) - (S.card : ℝ) / (p : ℝ)^t|) ((S.card : ℝ) / η ^ 2) := by
  refine gpMarkov _ (fun L : gpG p n =>
    gpOrd t S L + (S.card : ℝ) - (S.card : ℝ)^2 / (p : ℝ)^t) _ _ (by positivity) ?_ ?_ ?_
  · intro L
    exact (sq_nonneg _).trans (gpVar t ht S L 0)
  · rintro L ⟨y, hy⟩
    exact (pow_le_pow_left₀ hη.le hy.le 2).trans (gpVar t ht S L y)
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul]
    have ha := gpOrdAve t ht S
    have hn : 0 ≤ (Fintype.card (gpG p n) : ℝ) * ((S.card : ℝ) / (p : ℝ)^t) := by positivity
    rw [show (S.card : ℝ) * ((S.card : ℝ)-1) / (p : ℝ)^t =
      (S.card : ℝ)^2 / (p : ℝ)^t - S.card / (p : ℝ)^t by rw [← sub_div]; ring] at ha
    linarith only [ha, hn]

private theorem gpBcost {p n : ℕ} [Fact (Nat.Prime p)] (t : ℕ) (ht : t ≤ n)
    (S : Finset (gpV p n)) (B : ℕ) :
    gpCost (fun L : gpG p n => B < (gpBad t S L).card)
      ((S.card : ℝ) * ((S.card : ℝ)-1) / (((B : ℝ)+1) * (p : ℝ)^t)) := by
  rw [mul_comm ((B : ℝ)+1), ← div_div]
  refine gpMarkov _ (gpOrd t S) _ _ (by positivity) ?_ ?_ (gpOrdAve t ht S)
  · intro L
    exact (Nat.cast_nonneg _).trans (gpBadLe t S L)
  · intro L hL
    exact le_trans (by exact_mod_cast Nat.succ_le_of_lt hL) (gpBadLe t S L)


set_option maxHeartbeats 2400000 in
theorem Conjectures.Erdos.E66CommonFiniteFieldFlag : (by
  classical
  exact ∀ (p n r s B m k : ℕ) [Fact (Nat.Prime p)]
    (E : Finset (Fin n → ZMod p))
    (D : Fin m → Finset (Fin n → ZMod p)) (a : Fin m → ℕ) (η : Fin m → ℝ)
    (T : Fin k → Finset (Fin n → ZMod p)) (c b : Fin k → ℕ),
    let V := Fin n → ZMod p
    let triples := fun (S : Finset V) =>
      (S.product (S.product S)).filter
        (fun z => LinearIndependent (ZMod p) ![z.2.1 - z.1, z.2.2 - z.1])
    let same := fun (t : ℕ) (L : V ≃ₗ[ZMod p] V) (x y : V) =>
      ∀ i : Fin n, i.val < t → L x i = L y i
    let fiber := fun (t : ℕ) (L : V ≃ₗ[ZMod p] V) (S : Finset V) (y : V) =>
      S.filter (fun x => same t L x y)
    let bad := fun (L : V ≃ₗ[ZMod p] V) =>
      E.filter (fun x => 2 ≤ (fiber s L E x).card)
    1 ≤ r → r < s → s ≤ n →
    (∀ j, a j ≤ n ∧ 0 < η j) →
    (∀ j, c j ≤ n ∧ p < b j) →
    (((triples E).card : ℝ) / (p : ℝ) ^ (2 * s) +
      ((E.card : ℝ) * ((E.card : ℝ) - 1)) / (((B : ℝ) + 1) * (p : ℝ) ^ s) +
      (Nat.choose (B / 2) 2 : ℝ) / (p : ℝ) ^ r +
      (∑ j : Fin m, ((D j).card : ℝ) / (η j) ^ 2) +
      (∑ j : Fin k, ((triples (T j)).card : ℝ) /
        ((p : ℝ) ^ (2 * c j) * (b j : ℝ) * ((b j : ℝ) - 1) * ((b j : ℝ) - (p : ℝ))))) < 1 →
    ∃ L : V ≃ₗ[ZMod p] V,
      (∀ z ∈ triples E, same s L z.1 z.2.1 → ¬ same s L z.1 z.2.2) ∧
      (bad L).card ≤ B ∧
      (∀ x ∈ bad L, ∀ y ∈ bad L, same r L x y → same s L x y) ∧
      (∀ (j : Fin m) (y : V),
        |((fiber (a j) L (D j) y).card : ℝ) - ((D j).card : ℝ) / (p : ℝ) ^ a j| ≤ η j) ∧
      (∀ (j : Fin k) (y : V), (fiber (c j) L (T j) y).card < b j)) := by
  intro p n r s B m k _ E D a η T c b V triples same fiber bad _ hrs hs ha hc hbudget
  have vcost := gpAny
    (fun j (L : gpG p n) => ∃ y, η j < |((gpFib (a j) L (D j) y).card : ℝ) -
      ((D j).card : ℝ) / (p : ℝ) ^ a j|)
    (fun j => ((D j).card : ℝ) / (η j) ^ 2)
    (fun j => gpVcost (a j) (ha j).1 (D j) (η j) (ha j).2)
  have tcost := gpAny
    (fun j (L : gpG p n) => ∃ y, b j ≤ (gpFib (c j) L (T j) y).card)
    (fun j => ((gpTri (T j)).card : ℝ) /
      ((p : ℝ) ^ (2 * c j) * (b j : ℝ) * ((b j : ℝ) - 1) * ((b j : ℝ) - (p : ℝ))))
    (fun j => gpTcost (c j) (hc j).1 (T j) (b j) (hc j).2)
  obtain ⟨L, hL⟩ := gpPick (gpUnion (gpUnion (gpUnion
    (gpUnion (gpEcost s hs E) (gpBcost s hs E B)) (gpSep (B := B) hrs hs E))
    vcost) tcost) hbudget
  simp only [not_or] at hL
  obtain ⟨⟨⟨⟨he, hb⟩, hsep⟩, hv⟩, ht⟩ := hL
  have hB := le_of_not_gt hb
  have hFib : fiber = @gpFib p n _ := by
    funext t U S y
    ext x
    exact ⟨fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h), fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h)⟩
  have hBad : bad = gpBad s E := by
    funext U
    ext x
    simp only [bad, gpBad, Finset.mem_filter, hFib]
  rw [hBad, hFib]
  refine ⟨L, ?_, hB, ?_, ?_, ?_⟩
  · exact fun z hz heq heq' => he ⟨z, hz, heq, heq'⟩
  · exact fun x hx y hy heq => by
      by_contra hn
      exact hsep ⟨hB, x, hx, y, hy, heq, hn⟩
  · exact fun j y => le_of_not_gt (fun h => hv ⟨j, y, h⟩)
  · exact fun j y => lt_of_not_ge (fun h => ht ⟨j, y, h⟩)
