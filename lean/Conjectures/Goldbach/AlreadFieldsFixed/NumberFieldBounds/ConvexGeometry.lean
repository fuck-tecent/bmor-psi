import Mathlib
import Conjectures.Goldbach.AlreadRationalRadical.ModularDegreeReduction
import Conjectures.Goldbach.AlreadRationalRadical.EliminationParameterBounds

/-
Copyright 2026 Levent Alpöge. Original proof by Levent Alpöge, anonymous collaborator and Claude.
Copyright 2026 Andrew V. Sutherland. Readable edition, naming and organization.
https://github.com/AndrewVSutherland/alpoge-anon-claude
Licensed under the Apache License, Version 2.0. You may use this file only in compliance
with the License. A copy is available at https://www.apache.org/licenses/LICENSE-2.0
Distributed on an AS IS BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, express or
implied. See the License for the specific language governing permissions and limitations.
Mathlib is separately licensed under Apache 2.0.
修改说明：依据第十三项目的原证明和可读版重排依赖，迁移至 4.36.0 并补充中文说明。
-/

/-! 在非正曲率度量空间中比较中点、测地线与闭凸集上的投影。 在超乘积的商空间上比较代表元，检查标量作用能否下降到商。 对带基点的度量空间取缩放超极限，验证距离公式与完备性。 -/

/- P.M95557 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

section
variable {I : Type*} {𝒰 : Ultrafilter I} {f g : I → ℝ}
end
private theorem exFilter7 {I : Type*} (𝒰 : Ultrafilter I) (p : ℕ → I → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) : ∃ m : I → ℕ∞, (∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n ≤ m i) ∧
      ∀ i, ∀ n : ℕ, n < m i → p n i := by
  refine ⟨fun i => ⨆ (n : ℕ) (_ : ∀ k < n, p k i), (n : ℕ∞), fun n => ?_, fun i n hn => ?_⟩
  · have hallAux : ∀ᶠ i in (𝒰 : Filter I), ∀ k ∈ Set.Iio n, p k i :=
      (eventually_all_finite (Set.finite_Iio n)).2 fun k _ => hp k
    exact hallAux.mono fun i hi => le_iSup₂_of_le (f := fun (n : ℕ) (_ : ∀ k < n, p k i) => (n : ℕ∞)) n hi le_rfl
  · obtain ⟨n', hn'⟩ := lt_iSup_iff.1 hn
    obtain ⟨hp', hlt⟩ := lt_iSup_iff.1 hn'
    exact hp' n (Nat.cast_lt.1 hlt)
private theorem tendstoBound_27 {I : Type*} (𝒰 : Ultrafilter I) (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (p : ℕ → I → Prop) (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter I), p n i) :
    ∃ m : I → ℕ, Tendsto m 𝒰 atTop ∧ ∀ᶠ i in (𝒰 : Filter I), ∀ n ≤ m i, p n i := by
  obtain ⟨s, hs, hempty⟩ := hc
  obtain ⟨m, hm, hmp⟩ := exFilter7 𝒰 (fun n i => p n i ∧ i ∈ s n) fun n => (hp n).and (hs n)
  have hfin : ∀ i, m i ≠ ⊤ := fun i htop => by
    have hi : i ∈ ⋂ n, s n := Set.mem_iInter.2 fun n => (hmp i n (htop ▸ ENat.natCast_lt_top n)).2
    rw [hempty] at hi
    exact hi
  lift m to I → ℕ using hfin
  refine ⟨fun i => m i - 1, tendsto_atTop.2 fun n => (hm (n + 1)).mono fun i hi => ?_,
    (hm 1).mono fun i hi n hn => (hmp i n ?_).1⟩
  · have : n + 1 ≤ m i := Nat.cast_le.1 hi
    omega
  · have : 1 ≤ m i := Nat.cast_le.1 hi
    have : n ≤ m i - 1 := hn
    exact Nat.cast_lt.2 (by omega)
theorem tendstoBd2 (𝒰 : Ultrafilter ℕ) (h : (𝒰 : Filter ℕ) ≤ atTop) (p : ℕ → ℕ → Prop)
    (hp : ∀ n, ∀ᶠ i in (𝒰 : Filter ℕ), p n i) :
    ∃ m : ℕ → ℕ, Tendsto m 𝒰 atTop ∧ ∀ᶠ i in (𝒰 : Filter ℕ), ∀ n ≤ m i, p n i := by
  refine tendstoBound_27 𝒰 ⟨fun n => Set.Ici n, fun n => h (eventually_ge_atTop n), ?_⟩ p hp
  refine Set.eq_empty_of_forall_notMem fun i hi => ?_
  exact Nat.not_succ_le_self i (Set.mem_iInter.1 hi (i + 1))
end APF
end
end

/- P.M62246 -/
section
open Filter Topology
noncomputable section
namespace APF.LatInfComm
open RLat
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CRL (L i)]

variable {𝒰 L}

theorem SuccH.lam2 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, rkDist (a i) (b i) ≤ f i) :
    SuccH 𝒰 L a b := squeeze_zero (fun _ => valNonneg8 ..) h hf

theorem SuccH.symm {a b : ∀ i, L i} (h : SuccH 𝒰 L a b) : SuccH 𝒰 L b a := .lam2 h fun _ => (supInfCommEq ..).le

theorem SuccH.trans {a b c : ∀ i, L i} (h : SuccH 𝒰 L a b) (h' : SuccH 𝒰 L b c) : SuccH 𝒰 L a c :=
  .lam2 (by simpa using Tendsto.add h h') fun i => relBd4 _ (b i) _

theorem SuccH.smEqTop {a a' b b' : ∀ i, L i} (h : SuccH 𝒰 L a a') (h' : SuccH 𝒰 L b b') : SuccH 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : SuccH 𝒰 L (a ⊔ b) (a' ⊔ b) := .lam2 h fun _ => relLeAddLe2 ..
  have h₂ : SuccH 𝒰 L (b ⊔ a') (b' ⊔ a') := .lam2 h' fun _ => relLeAddLe2 ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem SuccH.degLeN {a a' b b' : ∀ i, L i} (h : SuccH 𝒰 L a a') (h' : SuccH 𝒰 L b b') : SuccH 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : SuccH 𝒰 L (a ⊓ b) (a' ⊓ b) := .lam2 h fun _ => relLeAddLe ..
  have h₂ : SuccH 𝒰 L (b ⊓ a') (b' ⊓ a') := .lam2 h' fun _ => relLeAddLe ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def setoidAux_17 : Setoid (∀ i, L i) := ⟨SuccH 𝒰 L, fun _ => .tendstoCongr (.of_forall fun _ => rfl), .symm, .trans⟩

def QuotientSetoidCarrier : Type u := Quotient (setoidAux_17 𝒰 L)

variable {L}

def QuotientSetoidCarrier.mk (a : ∀ i, L i) : QuotientSetoidCarrier 𝒰 L := Quotient.mk (setoidAux_17 𝒰 L) a

variable {𝒰}

theorem QuotientSetoidCarrier.surjectiveAux_10 : Function.Surjective (QuotientSetoidCarrier.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem QuotientSetoidCarrier.finsuppEqS {a b : ∀ i, L i} : QuotientSetoidCarrier.mk 𝒰 a = QuotientSetoidCarrier.mk 𝒰 b ↔ SuccH 𝒰 L a b := Quotient.eq

instance : Max (QuotientSetoidCarrier 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => SuccH.smEqTop h h'⟩
instance : Min (QuotientSetoidCarrier 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => SuccH.degLeN h h'⟩

theorem QuotientSetoidCarrier.strictEq (a b : ∀ i, L i) : QuotientSetoidCarrier.mk 𝒰 (a ⊔ b) = QuotientSetoidCarrier.mk 𝒰 a ⊔ QuotientSetoidCarrier.mk 𝒰 b := rfl
theorem QuotientSetoidCarrier.strictEq_2 (a b : ∀ i, L i) : QuotientSetoidCarrier.mk 𝒰 (a ⊓ b) = QuotientSetoidCarrier.mk 𝒰 a ⊓ QuotientSetoidCarrier.mk 𝒰 b := rfl

instance : Lattice (QuotientSetoidCarrier 𝒰 L) :=
  Lattice.mk'
    (QuotientSetoidCarrier.surjectiveAux_10.forall₂.2 fun a b => congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_comm a b))
    (QuotientSetoidCarrier.surjectiveAux_10.forall₃.2 fun a b c => congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_assoc a b c))
    (QuotientSetoidCarrier.surjectiveAux_10.forall₂.2 fun a b => congrArg (QuotientSetoidCarrier.mk 𝒰) (inf_comm a b))
    (QuotientSetoidCarrier.surjectiveAux_10.forall₃.2 fun a b c => congrArg (QuotientSetoidCarrier.mk 𝒰) (inf_assoc a b c))
    (QuotientSetoidCarrier.surjectiveAux_10.forall₂.2 fun _ _ => congrArg (QuotientSetoidCarrier.mk 𝒰) sup_inf_self)
    (QuotientSetoidCarrier.surjectiveAux_10.forall₂.2 fun _ _ => congrArg (QuotientSetoidCarrier.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def QuotientSetoidCarrier.idlInc : LatticeHom (∀ i, L i) (QuotientSetoidCarrier 𝒰 L) := ⟨⟨QuotientSetoidCarrier.mk 𝒰, QuotientSetoidCarrier.strictEq⟩, QuotientSetoidCarrier.strictEq_2⟩

theorem QuotientSetoidCarrier.monotoneAux_43 : Monotone (QuotientSetoidCarrier.mk 𝒰 (L := L)) := OrderHomClass.mono (QuotientSetoidCarrier.idlInc 𝒰 L)

theorem QuotientSetoidCarrier.supEqRightMonoLe {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    QuotientSetoidCarrier.mk 𝒰 a ≤ QuotientSetoidCarrier.mk 𝒰 b :=
  sup_eq_right.1 (QuotientSetoidCarrier.finsuppEqS.2 (.tendstoCongr (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (QuotientSetoidCarrier 𝒰 L) where
  top := QuotientSetoidCarrier.mk 𝒰 ⊤
  le_top := QuotientSetoidCarrier.surjectiveAux_10.forall.2 fun _ => QuotientSetoidCarrier.monotoneAux_43 le_top
  bot := QuotientSetoidCarrier.mk 𝒰 ⊥
  bot_le := QuotientSetoidCarrier.surjectiveAux_10.forall.2 fun _ => QuotientSetoidCarrier.monotoneAux_43 bot_le

theorem filterLeAdd_3 {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := exFilter3 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CRL.isLUBGt mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (strictMonotoneLe (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem filterBd {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := exFilter3 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CRL.isGLBGt anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (strictMonotoneLe (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem QuotientSetoidCarrier.monotoneEq_4 {A : ℕ → QuotientSetoidCarrier 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientSetoidCarrier.surjectiveAux_10 (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, QuotientSetoidCarrier.strictEq, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem QuotientSetoidCarrier.antitoneEq {A : ℕ → QuotientSetoidCarrier 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientSetoidCarrier.surjectiveAux_10 (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [QuotientSetoidCarrier.strictEq_2, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C)
include hC

theorem SuccH.subEqZeroAbsNonposIffGt {a b : ∀ i, L i} (h : SuccH 𝒰 L a b) :
    (ultralimit 𝒰 fun i => val (a i)) = ultralimit 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendstoGt25 hC a).sub (tendstoGt25 hC b)).abs h fun _ => subBd ..

def QuotientSetoidCarrier.val : QuotientSetoidCarrier 𝒰 L → ℝ := Quotient.lift (fun a => ultralimit 𝒰 fun i => APF.val (a i)) fun _ _ h => SuccH.subEqZeroAbsNonposIffGt hC h

theorem QuotientSetoidCarrier.tendstoGtTop8 (a : ∀ i, L i) : Tendsto (fun i => APF.val (a i)) 𝒰 (𝓝 (QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 a))) :=
  tendstoGt25 hC a

theorem QuotientSetoidCarrier.val_sup_add_val_inf (A B : QuotientSetoidCarrier 𝒰 L) : QuotientSetoidCarrier.val hC (A ⊔ B) + QuotientSetoidCarrier.val hC (A ⊓ B) = QuotientSetoidCarrier.val hC A + QuotientSetoidCarrier.val hC B := by
  obtain ⟨a, rfl⟩ := QuotientSetoidCarrier.surjectiveAux_10 A
  obtain ⟨b, rfl⟩ := QuotientSetoidCarrier.surjectiveAux_10 B
  exact tendsto_nhds_unique ((QuotientSetoidCarrier.tendstoGtTop8 hC (a ⊔ b)).add (QuotientSetoidCarrier.tendstoGtTop8 hC (a ⊓ b)))
    (((QuotientSetoidCarrier.tendstoGtTop8 hC a).add (QuotientSetoidCarrier.tendstoGtTop8 hC b)).congr fun i => (RLat.val_sup_add_val_inf (a i) (b i)).symm)

theorem QuotientSetoidCarrier.strict : StrictMono (QuotientSetoidCarrier.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := QuotientSetoidCarrier.surjectiveAux_10 A
  obtain ⟨b, rfl⟩ := QuotientSetoidCarrier.surjectiveAux_10 B
  have hb : QuotientSetoidCarrier.mk 𝒰 (a ⊔ b) = QuotientSetoidCarrier.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => rkDist (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a ⊔ b)) - QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 a))) :=
    ((QuotientSetoidCarrier.tendstoGtTop8 hC (a ⊔ b)).sub (QuotientSetoidCarrier.tendstoGtTop8 hC a)).congr fun i => (subE3 le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => valNonneg8 ..).lt_of_ne fun h => hAB.ne (QuotientSetoidCarrier.finsuppEqS.2 ?_))
  rwa [← h] at hd

theorem QuotientSetoidCarrier.up (A : ℕ → QuotientSetoidCarrier 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => QuotientSetoidCarrier.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => QuotientSetoidCarrier.val hC (A n)) atTop (𝓝 (QuotientSetoidCarrier.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := QuotientSetoidCarrier.monotoneEq_4 hA
  obtain rfl : A = fun n => QuotientSetoidCarrier.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hvAux⟩ := filterLeAdd_3 ha (fun n => QuotientSetoidCarrier.tendstoGtTop8 hC (a n)) (le_ciSup hb)
  have hle : ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) ≤ QuotientSetoidCarrier.mk 𝒰 b := fun n => QuotientSetoidCarrier.supEqRightMonoLe (hab n)
  refine ⟨QuotientSetoidCarrier.mk 𝒰 b, hle, ?_⟩
  suffices h : QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 b) = ⨆ n, QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((QuotientSetoidCarrier.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (QuotientSetoidCarrier.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (QuotientSetoidCarrier.tendstoGtTop8 hC b) (hvAux k)).trans (add_le_add_right hk.le _)

theorem QuotientSetoidCarrier.transitionMapA (A : ℕ → QuotientSetoidCarrier 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => QuotientSetoidCarrier.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => QuotientSetoidCarrier.val hC (A n)) atTop (𝓝 (QuotientSetoidCarrier.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := QuotientSetoidCarrier.antitoneEq hA
  obtain rfl : A = fun n => QuotientSetoidCarrier.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hvAux⟩ := filterBd ha (fun n => QuotientSetoidCarrier.tendstoGtTop8 hC (a n)) (ciInf_le hb)
  have hle : ∀ n, QuotientSetoidCarrier.mk 𝒰 b ≤ QuotientSetoidCarrier.mk 𝒰 (a n) := fun n => QuotientSetoidCarrier.supEqRightMonoLe (hab n)
  refine ⟨QuotientSetoidCarrier.mk 𝒰 b, hle, ?_⟩
  suffices h : QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 b) = ⨅ n, QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((QuotientSetoidCarrier.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (QuotientSetoidCarrier.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (QuotientSetoidCarrier.tendstoGtTop8 hC b) (hvAux k))

abbrev QuotientSetoidCarrier.sub125 : RLat (QuotientSetoidCarrier 𝒰 L) where
  val := QuotientSetoidCarrier.val hC
  val_sup_add_val_inf := QuotientSetoidCarrier.val_sup_add_val_inf hC
  strict := QuotientSetoidCarrier.strict hC
  up := QuotientSetoidCarrier.up hC
  down := QuotientSetoidCarrier.transitionMapA hC

theorem QuotientSetoidCarrier.valAux_2 : QuotientSetoidCarrier.val hC ⊥ = 0 :=
  subEqZeroAbsNonposIffGt (tendsto_const_nhds.congr fun _ => CRL.val_bot.symm)

abbrev QuotientSetoidCarrier.strictAux : CRL (QuotientSetoidCarrier 𝒰 L) := @CRL.sSupInf _ _ _ (QuotientSetoidCarrier.sub125 hC) (QuotientSetoidCarrier.valAux_2 hC)

end APF.LatInfComm
end
end

/- P.M97898 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

theorem CRL.exLimUniv {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CRL (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C) :
    ∃ (N : Type u) (_ : CRL N), Nonempty (CRL.UFProd 𝒰 L N) :=
  letI := LatInfComm.QuotientSetoidCarrier.strictAux h
  ⟨LatInfComm.QuotientSetoidCarrier 𝒰 L, this, ⟨⟨LatInfComm.QuotientSetoidCarrier.idlInc 𝒰 L, LatInfComm.QuotientSetoidCarrier.surjectiveAux_10, fun _ => rfl, C, h⟩⟩⟩
theorem CRL.subGt {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CRL (L i)] (C : ℝ)
    (h : ∀ i, totalRank (L i) ≤ C) : ∃ (N : Type u) (_ : CRL N), Nonempty (CRL.UFProd 𝒰 L N) :=
  CRL.exLimUniv 𝒰 L C (.of_forall h)
namespace CRL.UFProd
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CRL (L i)] {N : Type u} [CRL N]
  (U : CRL.UFProd 𝒰 L N)
end CRL.UFProd

end APF
end
end

/- P.M08261 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

structure UltrafilterMetricSpaceBddData {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) where
  val : ∀ i, X i
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (val i) (o i) ≤ C
namespace UltrafilterMetricSpaceBddData
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
def distTendsto (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) : ℝ := ultralimit 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
private theorem tendstoGtDist_11 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (distTendsto x y)) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  refine tendstoTendstoGt 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2
theorem distTendstoEqZero (x : UltrafilterMetricSpaceBddData 𝒰 X o s) : distTendsto x x = 0 := by simp [distTendsto]
theorem distTendstoEq (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) : distTendsto x y = distTendsto y x := by simp only [distTendsto, dist_comm]
theorem distTendstoBound (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) : distTendsto x z ≤ distTendsto x y + distTendsto y z := by
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_11 x z) ((tendstoGtDist_11 x y).add (tendstoGtDist_11 y z)) fun i => ?_
  rw [← mul_add]
  gcongr
  exact dist_triangle _ _ _
end UltrafilterMetricSpaceBddData
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : PseudoMetricSpace (UltrafilterMetricSpaceBddData 𝒰 X o s) where
  dist x y := ultralimit 𝒰 fun i => |s i| * dist (x.val i) (y.val i)
  dist_self := UltrafilterMetricSpaceBddData.distTendstoEqZero
  dist_comm := UltrafilterMetricSpaceBddData.distTendstoEq
  dist_triangle := UltrafilterMetricSpaceBddData.distTendstoBound
abbrev separationQuotientUltrafilter {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)]
    (o : ∀ i, X i) (s : I → ℝ) := SeparationQuotient (UltrafilterMetricSpaceBddData 𝒰 X o s)
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
abbrev mk (x : UltrafilterMetricSpaceBddData 𝒰 X o s) : separationQuotientUltrafilter 𝒰 X o s := SeparationQuotient.mk x
theorem dist35 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    dist (mk x) (mk y) = ultralimit 𝒰 fun i => |s i| * dist (x.val i) (y.val i) := SeparationQuotient.dist_mk x y
end separationQuotientUltrafilter

end APF
end
end

/- P.M36969 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.SurjectiveMkSeparationQuotientTheory
open separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s s' : I → ℝ}

theorem filterLeC (x : UltrafilterMetricSpaceBddData 𝒰 X o s) {y : ∀ i, X i} {D : ℝ}
    (h : ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) (x.val i) ≤ D) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (y i) (o i) ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨D + C, (h.and hC).mono fun i hi => ?_⟩
  calc |s i| * dist (y i) (o i) ≤ |s i| * (dist (y i) (x.val i) + dist (x.val i) (o i)) := by
        gcongr; exact dist_triangle _ _ _
    _ ≤ D + C := by rw [mul_add]; exact add_le_add hi.1 hi.2

theorem tendstoGtDist (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := by
  obtain ⟨C, hC⟩ := x.bdd
  obtain ⟨D, hD⟩ := y.bdd
  rw [dist35]
  refine tendstoTendstoGt 𝒰 (C := C + D) ((hC.and hD).mono fun i hi => ?_)
  rw [abs_of_nonneg (by positivity)]
  calc |s i| * dist (x.val i) (y.val i) ≤ |s i| * (dist (x.val i) (o i) + dist (y.val i) (o i)) := by
        gcongr; exact dist_triangle_right _ _ _
    _ ≤ C + D := by rw [mul_add]; exact add_le_add hi.1 hi.2

theorem distBound_108 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (x.val i) (y.val i) ≤ dist (mk x) (mk y) + 1 :=
  (tendstoGtDist x y).eventually_le_const (lt_add_one _)

theorem mk_eq_mkImpl {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := by
  rw [← dist_eq_zero]
  exact ⟨fun h => h ▸ tendstoGtDist x y, fun h => tendsto_nhds_unique (tendstoGtDist x y) h⟩

theorem mk_congrImpl {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) : mk x = mk y :=
  mk_eq_mkImpl.2 (tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi]))

/-- 逐步推得与F有关的存在性结论。 -/
theorem lipschitzWithEq (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientUltrafilter 𝒰 X o s → separationQuotientUltrafilter 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : UltrafilterMetricSpaceBddData 𝒰 X o s, ∃ y : UltrafilterMetricSpaceBddData 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s'), (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := by
  have hbdd : ∀ x : UltrafilterMetricSpaceBddData 𝒰 X o s,
      ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (x.val i)) (o' i) ≤ C := fun x => by
    obtain ⟨C, hC⟩ := x.bdd
    refine filterLeC ⟨fun i => f i (o i), ho⟩ (D := K * C) ((hf.and hC).mono fun i hi => ?_)
    exact (hi.1 _ _).trans (mul_le_mul_of_nonneg_left hi.2 K.2)
  let φ : UltrafilterMetricSpaceBddData 𝒰 X o s → UltrafilterMetricSpaceBddData 𝒰 Y o' s' := fun x => ⟨fun i => f i (x.val i), hbdd x⟩
  have hφ : ∀ x y, dist (mk (φ x)) (mk (φ y)) ≤ K * dist (mk x) (mk y) := fun x y =>
    le_of_tendsto_of_tendsto (tendstoGtDist (φ x) (φ y)) ((tendstoGtDist x y).const_mul _)
      (hf.mono fun i hi => hi _ _)
  refine ⟨SeparationQuotient.lift (fun x => mk (φ x)) fun x y hxy => ?_, LipschitzWith.of_dist_le_mul fun p q => ?_,
    fun x => ⟨φ x, fun _ => rfl⟩, fun x y hy => (mk_congrImpl hy).symm⟩
  · have h0 : dist (mk x) (mk y) = 0 := dist_eq_zero.2 (SeparationQuotient.mk_eq_mk.2 hxy)
    exact dist_le_zero.1 ((hφ x y).trans_eq (by rw [h0, mul_zero]))
  · obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    exact hφ x y

end APF.SurjectiveMkSeparationQuotientTheory
end
end

/- P.M14327 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.SurjectiveMkSeparationQuotientTheory
open separationQuotientUltrafilter CAT0
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}

theorem distLePow_32 {Z : Type*} [MetricSpace Z] [CompleteSpace Z] (c : ℝ) (z : ℕ → Z)
    (h : ∀ n, |c| * dist (z n) (z (n + 1)) ≤ 1 / 2 ^ n) : ∃ y, ∀ n, |c| * dist (z n) y ≤ 2 / 2 ^ n := by
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨z 0, fun n => by rw [abs_zero, zero_mul]; positivity⟩
  have hpos : 0 < |c| := abs_pos.2 hc
  have hstepA : ∀ n, dist (z n) (z (n + 1)) ≤ 2 / |c| / 2 / 2 ^ n := fun n =>
    ((le_div_iff₀' hpos).2 (h n)).trans_eq (by field_simp)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hstepA)
  refine ⟨y, fun n => (le_div_iff₀' hpos).1 ?_⟩
  exact (dist_le_of_le_geometric_two_of_tendsto hstepA hy n).trans_eq (by field_simp)

theorem filterLePow_2 [∀ i, CompleteSpace (X i)] (u : ℕ → ∀ i, X i)
    (hu : ∀ n, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (u n i) (u (n + 1) i) ≤ 1 / 2 ^ n) :
    ∃ y : ∀ i, X i, ∀ n, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (u n i) (y i) ≤ 2 / 2 ^ n := by
  obtain ⟨m, hm, hstepA⟩ := exFilter3 𝒰 _ hu
  have hCutEqMin : ∀ i (n : ℕ), n ≤ m i → (min (n : ℕ∞) (m i)).toNat = n := fun i n hn => by
    rw [min_eq_left hn, ENat.toNat_natCast]
  have valuationAlgebraMap_5 : ∀ i, ∃ y, ∀ n : ℕ, |s i| * dist (u (min (n : ℕ∞) (m i)).toNat i) y ≤ 2 / 2 ^ n := fun i => by
    refine distLePow_32 (s i) (fun n : ℕ => u (min (n : ℕ∞) (m i)).toNat i) fun n => ?_
    rcases lt_or_ge (n : ℕ∞) (m i) with hn | hn
    · rw [hCutEqMin i n hn.le, hCutEqMin i (n + 1) (Order.add_one_le_of_lt hn)]
      exact hstepA i n hn
    · rw [min_eq_right hn, min_eq_right (hn.trans (Nat.cast_le.2 n.le_succ)), dist_self, mul_zero]
      positivity
  choose y hy using valuationAlgebraMap_5
  exact ⟨y, fun n => (hm n).mono fun i hi => by simpa only [hCutEqMin i n hi] using hy i n⟩

theorem completeSpaceAux [∀ i, CompleteSpace (X i)] : CompleteSpace (separationQuotientUltrafilter 𝒰 X o s) := by
  refine Metric.complete_of_convergent_controlled_sequences (fun n => 1 / 2 ^ n) (fun n => by positivity)
    fun p hp => ?_
  choose u hu using fun n => SeparationQuotient.surjective_mk (p n)
  obtain rfl : p = fun n => mk (u n) := funext fun n => (hu n).symm
  obtain ⟨y, hy⟩ := filterLePow_2 (s := s) (fun n => (u n).val) fun n =>
    (tendstoGtDist (u n) (u (n + 1))).eventually_le_const (hp n n (n + 1) le_rfl n.le_succ)
  let q : UltrafilterMetricSpaceBddData 𝒰 X o s := ⟨y, filterLeC (u 0) ((hy 0).mono fun i hi => by rwa [dist_comm])⟩
  refine ⟨mk q, tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
    (fun n => le_of_tendsto (tendstoGtDist (u n) q) (hy n)) ?_)⟩
  exact tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

end APF.SurjectiveMkSeparationQuotientTheory
end
end

/- P.M80787 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

namespace SMS
variable {R : Type} [CommRing R] {M N P : SMS.{u} R} {ι κ μ J : Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]

namespace Sub
theorem iffIffConst {A B : M.Sub ι} : A ≤ B ↔ A.1 ≤ B.1 := Iff.rfl
end Sub

namespace Hom
variable (φ : M.Hom N)
end Hom

namespace StepGen
variable {𝒰 : Set (M.Sub Unit)}
end StepGen

namespace Action
variable {G : Type} [Group G] (a : Action G M)
end Action
end SMS

end APF
end
end

/- P.M11853 -/
section
noncomputable section
namespace APF.ElimPull
open SMS Function Set
universe u

variable {R : Type} [CommRing R]

variable {M : SMS.{u} R}

namespace SMSInrDepth
variable (g : SMSInrDepth M)

@[simp] theorem elimBoundEqG (j : Fin g.m) : (g.elimBd j).elimInr49 = g := rfl

variable {g} {h : SMSInrDepth M}

end SMSInrDepth

variable (c : M.RealZMODCond)

variable {c} {G H : Finset (SMSInrDepth M)} {A B : Submodule R (inrE M → M.W)}

end APF.ElimPull
end
end

/- P.M08623 -/
section
open Filter Topology Set
namespace APF.CAT0.MetMid
variable {X : Type*} [MetricSpace X]

section
variable [CAT0 X]

end

theorem midpointEuclideanGeometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] :
    CAT0 E := ⟨fun x y => ⟨midpoint ℝ x y, fun z => by
  linarith [EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z x y]⟩⟩

end APF.CAT0.MetMid
end

/- P.M03765 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

namespace CAT0
variable {X : Type*} [MetricSpace X] [CAT0 X]

theorem tendstoGt7 {α : Type*} {l : Filter α} {x y : α → X} {t : α → ℝ} {a b : X} {τ : ℝ}
    (hx : Tendsto x l (𝓝 a)) (hy : Tendsto y l (𝓝 b)) (ht : Tendsto t l (𝓝 τ)) (h : ∀ i, t i ∈ Set.Icc (0:ℝ) 1)
    (hτ : τ ∈ Set.Icc (0:ℝ) 1) : Tendsto (fun i => geodesicPt (x i) (y i) (t i)) l (𝓝 (geodesicPt a b τ)) :=
  MetMid.tendstoGt7 hx hy ht h hτ
theorem IsGeodesicallyConvex.eval24 {K K' : Set X} (h : IsGeodesicallyConvex K) (h' : IsGeodesicallyConvex K') : IsGeodesicallyConvex (K ∩ K') :=
  fun x hx y hy t ht => ⟨h x hx.1 y hy.1 t ht, h' x hx.2 y hy.2 t ht⟩
theorem ClNonemp.eval24 {K K' : Set X} (h : ClNonemp K) (h' : ClNonemp K') (ne : (K ∩ K').Nonempty) : ClNonemp (K ∩ K') :=
  ⟨h.closed.inter h'.closed, h.convex.eval24 h'.convex, ne⟩
theorem ClNonemp.haveIAux {K : Set X} (h : ClNonemp K) (x y : K) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ((haveI := h.iccI; geodesicPt x y t : K) : X) = geodesicPt (x : X) y t :=
  haveI := h.iccI; lipschitzEqEq isometry_subtype_coe x y ht
instance (priority := 100) midpointEuclideanGeometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] : CAT0 E :=
  MetMid.midpointEuclideanGeometry
end CAT0

end APF
end
end

/- P.M08834 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.SurjectiveMkSeparationQuotientTheory
open CAT0

theorem pEq_9 {X : Type*} [MetricSpace X] [CAT0 X] {x y p : X} {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ z, dist z p ^ 2 ≤ (1 - t) * dist z x ^ 2 + t * dist z y ^ 2 - t * (1 - t) * dist x y ^ 2) :
    p = geodesicPt x y t := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.2 ht.2
  refine pId ht (abs_le_of_sq_le_sq' ?_ (mul_nonneg ht.1 dist_nonneg)).2
    (abs_le_of_sq_le_sq' ?_ (mul_nonneg ht' dist_nonneg)).2
  · have hx := h x
    rw [dist_self] at hx
    exact hx.trans_eq (by ring)
  · have hy := h y
    rw [dist_self, dist_comm y p, dist_comm y x] at hy
    exact hy.trans_eq (by ring)

end APF.SurjectiveMkSeparationQuotientTheory
end
end

/- P.M44549 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

private theorem distEq_127 {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] (p q : PiLp 2 X) :
    dist p q ^ 2 = ∑ i, dist (p.ofLp i) (q.ofLp i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]
  exact Real.sq_sqrt (by positivity)

instance {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CAT0 (X i)] :
    CAT0 (PiLp 2 X) where
  exists_mid_dist_sq_le p q := by
    choose m hm using fun i => CAT0.exists_mid_dist_sq_le (p.ofLp i) (q.ofLp i)
    refine ⟨WithLp.toLp 2 m, fun z => ?_⟩
    simp only [distEq_127, Finset.sum_div, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ => hm i (z.ofLp i)
def metDist (_c : {c : ℝ // 0 < c}) (X : Type*) := X
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] : MetricSpace (metDist c X) where
  dist x y := c.1 * dist (show X from x) (show X from y)
  dist_self x := by rw [dist_self (α := X), mul_zero]
  dist_comm x y := by rw [dist_comm]
  dist_triangle x y z := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (dist_triangle (α := X) x y z) c.2.le
  eq_of_dist_eq_zero h := eq_of_dist_eq_zero (γ := X) ((mul_eq_zero.1 h).resolve_left c.2.ne')
instance (c : {c : ℝ // 0 < c}) (X : Type*) [MetricSpace X] [CAT0 X] : CAT0 (metDist c X) := by
  have hd : ∀ x y : X, dist (α := metDist c X) x y = c.1 * dist x y := fun _ _ => rfl
  let e : X → metDist c X := id
  have hlip : LipschitzWith ⟨c.1, c.2.le⟩ e := LipschitzWith.of_dist_le_mul fun x y => (hd x y).le
  have hanti : AntilipschitzWith ⟨c.1⁻¹, inv_nonneg.2 c.2.le⟩ e :=
    AntilipschitzWith.of_le_mul_dist fun x y => (inv_mul_cancel_left₀ c.2.ne' (dist x y)).ge
  have : CompleteSpace (metDist c X) :=
    ((hanti.isUniformInducing hlip.uniformContinuous).completeSpace_congr Function.surjective_id).1 inferInstance
  refine ⟨fun x y => ?_⟩
  obtain ⟨m, hm⟩ := CAT0.exists_mid_dist_sq_le (X := X) x y
  refine ⟨m, fun (z : X) => ?_⟩
  change (c.1 * dist (α := X) z m) ^ 2 ≤ ((c.1 * dist (α := X) z x) ^ 2 + (c.1 * dist (α := X) z y) ^ 2) / 2 -
    (c.1 * dist (α := X) x y) ^ 2 / 4
  nlinarith [mul_le_mul_of_nonneg_left (hm z) (sq_nonneg c.1)]
namespace CAT0
theorem ofLpEq {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)] [∀ i, CAT0 (X i)]
    (x y : PiLp 2 X) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (i : ι) :
    (geodesicPt x y t).ofLp i = geodesicPt (x.ofLp i) (y.ofLp i) t := by
  rw [← SurjectiveMkSeparationQuotientTheory.pEq_9 (p := WithLp.toLp 2 fun i => geodesicPt (x.ofLp i) (y.ofLp i) t) ht fun z => ?_]
  simp only [distEq_127, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => distle (x.ofLp i) (y.ofLp i) (z.ofLp i) ht
theorem pEqDist (c : {c : ℝ // 0 < c}) {X : Type*} [MetricSpace X] [CAT0 X] (x y : X) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : geodesicPt (X := metDist c X) x y t = geodesicPt (X := X) x y t := by
  refine (SurjectiveMkSeparationQuotientTheory.pEq_9 (X := metDist c X) ht fun (z : X) => ?_).symm
  change (c.1 * dist z (geodesicPt x y t)) ^ 2 ≤
    (1 - t) * (c.1 * dist z x) ^ 2 + t * (c.1 * dist z y) ^ 2 - t * (1 - t) * (c.1 * dist x y) ^ 2
  nlinarith [mul_le_mul_of_nonneg_left (distle (X := X) x y z ht) (sq_nonneg c.1)]
end CAT0

end APF
end
end

/- P.M64211 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

namespace CAT0
variable {X : Type*} [MetricSpace X] [CAT0 X]

theorem distLeR2 {G : Type*} [Group G] [MulAction G X] [IsIsometricSMul G X] {K : Set X} (hK : ClNonemp K)
    (x : X) (r : ℝ) (hx : ∀ g : G, g • x ∈ K) (h : ∀ g : G, dist (g • x) x ≤ r) :
    ∃ p ∈ K, (∀ g : G, g • p = p) ∧ dist p x ≤ r :=
  MetConvex.distLeR2 hK x r hx h
section dist18
variable [Nonempty X] {ι : Type*} (s : Finset ι) (w : ι → ℝ) (x : ι → X) (h0 : ∀ i ∈ s, 0 ≤ w i)
  (h1 : ∑ i ∈ s, w i = 1)
include h0 h1
end dist18
end CAT0

end APF
end
end

/- P.M96839 -/
section
open Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.SurjectiveMkSeparationQuotientTheory
open separationQuotientUltrafilter CAT0
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] {o : ∀ i, X i} {s : I → ℝ}
variable [∀ i, CAT0 (X i)]

omit [∀ i, CAT0 (X i)] in
theorem tendstoGtDist_10 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => s i ^ 2 * dist (x.val i) (y.val i) ^ 2) 𝒰 (𝓝 (dist (mk x) (mk y) ^ 2)) := by
  simpa only [mul_pow, sq_abs] using (tendstoGtDist x y).pow 2

theorem distBd37 (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X o s, ∀ i, z.val i = geodesicPt (x.val i) (y.val i) t := by
  refine ⟨⟨fun i => geodesicPt (x.val i) (y.val i) t,
    filterLeC x ((distBound_108 x y).mono fun i hi => le_trans ?_ hi)⟩, fun _ => rfl⟩
  rw [dist_comm, dist13 _ _ ht]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left dist_nonneg ht.2) (abs_nonneg _)

theorem distBound_106 (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = geodesicPt (x.val i) (y.val i) t) (p : separationQuotientUltrafilter 𝒰 X o s) : dist p (mk z) ^ 2 ≤
      (1 - t) * dist p (mk x) ^ 2 + t * dist p (mk y) ^ 2 - t * (1 - t) * dist (mk x) (mk y) ^ 2 := by
  obtain ⟨w, rfl⟩ := SeparationQuotient.surjective_mk p
  refine le_of_tendsto_of_tendsto' (tendstoGtDist_10 w z) ((((tendstoGtDist_10 w x).const_mul (1 - t)).add
    ((tendstoGtDist_10 w y).const_mul t)).sub ((tendstoGtDist_10 x y).const_mul (t * (1 - t)))) fun i => ?_
  rw [h i]
  exact (mul_le_mul_of_nonneg_left (distle (x.val i) (y.val i) (w.val i) ht) (sq_nonneg (s i))).trans_eq (by ring)

theorem toCompleteSpaceCompleteSpace : CAT0 (separationQuotientUltrafilter 𝒰 X o s) where
  toCompleteSpace := completeSpaceAux
  exists_mid_dist_sq_le p q := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk p
    obtain ⟨y, rfl⟩ := SeparationQuotient.surjective_mk q
    have ht : (1 / 2 : ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨by norm_num, by norm_num⟩
    obtain ⟨z, hz⟩ := distBd37 x y ht
    exact ⟨mk z, fun w => (distBound_106 x y z ht hz w).trans_eq (by ring)⟩

end APF.SurjectiveMkSeparationQuotientTheory
end
end

/- P.M87442 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, CAT0 (X i)]
    (o : ∀ i, X i) (s : I → ℝ) : CAT0 (separationQuotientUltrafilter 𝒰 X o s) := SurjectiveMkSeparationQuotientTheory.toCompleteSpaceCompleteSpace
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X Y : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, MetricSpace (Y i)]
  {o : ∀ i, X i} {o' : ∀ i, Y i} {s : I → ℝ}
theorem injEqIsPushout (f : ∀ i, X i → Y i) (K : ℝ≥0) (hf : ∀ i, LipschitzWith K (f i))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientUltrafilter 𝒰 X o s → separationQuotientUltrafilter 𝒰 Y o' s, LipschitzWith K F ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s), (∀ i, y.val i = f i (x.val i)) → F (mk x) = mk y := by
  obtain ⟨F, hF, -, hmkImpl⟩ := SurjectiveMkSeparationQuotientTheory.lipschitzWithEq (s := s) (s' := s) f K (.of_forall fun i a b => by
    rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left ((hf i).dist_le_mul a b) (abs_nonneg _)) ho
  exact ⟨F, hF, fun x y hy => hmkImpl x y (.of_forall hy)⟩
theorem pEqSurjectiveEq [∀ i, CAT0 (X i)] (x y z : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1)
    (h : ∀ i, z.val i = CAT0.geodesicPt (x.val i) (y.val i) t) : CAT0.geodesicPt (mk x) (mk y) t = mk z :=
  (SurjectiveMkSeparationQuotientTheory.pEq_9 ht (SurjectiveMkSeparationQuotientTheory.distBound_106 x y z ht h)).symm
theorem surjectiveAux_2 : Function.Surjective (mk : UltrafilterMetricSpaceBddData 𝒰 X o s → separationQuotientUltrafilter 𝒰 X o s) :=
  SeparationQuotient.surjective_mk
theorem tendstoGtDist (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) :
    Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 (dist (mk x) (mk y))) := SurjectiveMkSeparationQuotientTheory.tendstoGtDist x y
theorem mk_eq_mkImpl {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} :
    mk x = mk y ↔ Tendsto (fun i => |s i| * dist (x.val i) (y.val i)) 𝒰 (𝓝 0) := SurjectiveMkSeparationQuotientTheory.mk_eq_mkImpl
theorem mk_congrImpl {x y : UltrafilterMetricSpaceBddData 𝒰 X o s} (h : ∀ᶠ i in (𝒰 : Filter I), x.val i = y.val i) : mk x = mk y :=
  SurjectiveMkSeparationQuotientTheory.mk_congrImpl h
theorem lipschitzWithEq {s' : I → ℝ} (f : ∀ i, X i → Y i) (K : ℝ≥0)
    (hf : ∀ᶠ i in (𝒰 : Filter I), ∀ a b, |s' i| * dist (f i a) (f i b) ≤ K * (|s i| * dist a b))
    (ho : ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s' i| * dist (f i (o i)) (o' i) ≤ C) :
    ∃ F : separationQuotientUltrafilter 𝒰 X o s → separationQuotientUltrafilter 𝒰 Y o' s', LipschitzWith K F ∧
      (∀ x : UltrafilterMetricSpaceBddData 𝒰 X o s, ∃ y : UltrafilterMetricSpaceBddData 𝒰 Y o' s', ∀ i, y.val i = f i (x.val i)) ∧
      ∀ (x : UltrafilterMetricSpaceBddData 𝒰 X o s) (y : UltrafilterMetricSpaceBddData 𝒰 Y o' s'), (∀ᶠ i in (𝒰 : Filter I), y.val i = f i (x.val i)) →
        F (mk x) = mk y := SurjectiveMkSeparationQuotientTheory.lipschitzWithEq f K hf ho
theorem distBd37 [∀ i, CAT0 (X i)] (x y : UltrafilterMetricSpaceBddData 𝒰 X o s) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X o s, ∀ i, z.val i = CAT0.geodesicPt (x.val i) (y.val i) t := SurjectiveMkSeparationQuotientTheory.distBd37 x y ht
end separationQuotientUltrafilter

end APF
end
end

/- P.M63999 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, RMA (X i)] {s : I → ℝ}
theorem filterLeC_5 (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    ∃ C, ∀ᶠ i in (𝒰 : Filter I), |s i| * dist (a • x.val i) 0 ≤ C := by
  obtain ⟨C, hC⟩ := x.bdd
  refine ⟨a * C, hC.mono fun i hi => ?_⟩
  have h : dist (a • x.val i) 0 = a * dist (x.val i) 0 := RMA.val3 a (x.val i)
  rw [h, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hi a.2
def distTendstoNhdsUnique (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s :=
  ⟨fun i => a • x.val i, filterLeC_5 a x⟩
private theorem distEq_143 (a : ℝ≥0) (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    dist (mk (distTendstoNhdsUnique a x)) (mk (distTendstoNhdsUnique a y)) = a * dist (mk x) (mk y) :=
  tendsto_nhds_unique (tendstoGtDist _ _) (((tendstoGtDist x y).const_mul (a : ℝ)).congr fun i => by
    simp only [distTendstoNhdsUnique, RMA.distE]; ring)
theorem separationQuotientMkEqMkEq (a : ℝ≥0) (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) (h : Inseparable x y) :
    mk (distTendstoNhdsUnique a x) = mk (distTendstoNhdsUnique a y) := by
  have hxy : mk x = mk y := SeparationQuotient.mk_eq_mk.2 h
  exact eq_of_dist_eq_zero (by rw [distEq_143, hxy, dist_self, mul_zero])
def smul (a : ℝ≥0) : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s → separationQuotientUltrafilter 𝒰 X (fun _ => 0) s :=
  SeparationQuotient.lift (fun x => mk (distTendstoNhdsUnique a x)) (separationQuotientMkEqMkEq a)
def zero : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s := mk ⟨fun _ => 0, 0, by simp⟩
theorem smulEqX (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul 1 x = x := by
  obtain ⟨x, rfl⟩ := surjectiveAux_2 x
  exact mk_congrImpl (.of_forall fun i => one_smul ℝ≥0 (x.val i))
theorem smulEq_14 (a b : ℝ≥0) (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul (a * b) x = smul a (smul b x) := by
  obtain ⟨x, rfl⟩ := surjectiveAux_2 x
  exact mk_congrImpl (.of_forall fun i => mul_smul a b (x.val i))
theorem zero_smul' (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : smul 0 x = zero := by
  obtain ⟨x, rfl⟩ := surjectiveAux_2 x
  exact mk_congrImpl (.of_forall fun i => RMA.valEqZero3 (x.val i))
theorem dist_smul_eq_mul (a : ℝ≥0) (x y : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) : dist (smul a x) (smul a y) = a * dist x y := by
  obtain ⟨x, rfl⟩ := surjectiveAux_2 x
  obtain ⟨y, rfl⟩ := surjectiveAux_2 y
  exact distEq_143 a x y
theorem distEq_153 (a b : ℝ≥0) (x : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) :
    dist (smul a x) (smul b x) = |(a:ℝ) - b| * dist x zero := by
  obtain ⟨x, rfl⟩ := surjectiveAux_2 x
  exact tendsto_nhds_unique (tendstoGtDist (distTendstoNhdsUnique a x) (distTendstoNhdsUnique b x))
    (((tendstoGtDist x _).const_mul |(a:ℝ) - b|).congr fun i => by simp only [distTendstoNhdsUnique, RMA.dist_smul_smul_eq_abs_sub]; ring)
end separationQuotientUltrafilter
instance {I : Type*} (𝒰 : Ultrafilter I) (X : I → Type*) [∀ i, MetricSpace (X i)] [∀ i, RMA (X i)]
    (s : I → ℝ) : RMA (separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) where
  zero := separationQuotientUltrafilter.zero
  smul := separationQuotientUltrafilter.smul
  one_smul := separationQuotientUltrafilter.smulEqX
  mul_smul := separationQuotientUltrafilter.smulEq_14
  zero_smul' := separationQuotientUltrafilter.zero_smul'
  dist_smul_eq_mul := separationQuotientUltrafilter.dist_smul_eq_mul
  dist_smul_smul_eq_abs_sub := separationQuotientUltrafilter.distEq_153
namespace separationQuotientUltrafilter
variable {I : Type*} {𝒰 : Ultrafilter I} {X : I → Type*} [∀ i, MetricSpace (X i)] [∀ i, RMA (X i)] {s : I → ℝ}
open RMA
theorem subfieldEqEq (a : ℝ≥0) (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) : a • mk x = mk (distTendstoNhdsUnique a x) := rfl
theorem const2 : (0 : separationQuotientUltrafilter 𝒰 X (fun _ => 0) s) = mk ⟨fun _ => 0, 0, by simp⟩ := rfl
theorem tendstoGtLam (x : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => |s i| * radius (x.val i)) 𝒰 (𝓝 (radius (mk x))) := tendstoGtDist x ⟨fun _ => 0, 0, by simp⟩
theorem tendstoGtLim (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    Tendsto (fun i => s i ^ 2 * cPair (x.val i) (y.val i)) 𝒰 (𝓝 (cPair (mk x) (mk y))) := by
  refine (((((tendstoGtLam x).pow 2).add ((tendstoGtLam y).pow 2)).sub ((tendstoGtDist x y).pow 2)).div_const 2).congr
    fun i => ?_
  simp only [cPair, mul_pow, sq_abs]
  ring
theorem existsDistBoundBox [∀ i, CAT0 (X i)] (x y : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s) :
    ∃ z : UltrafilterMetricSpaceBddData 𝒰 X (fun _ => 0) s, (∀ i, z.val i = (APF.RMA.box (x.val i) (y.val i))) ∧ (APF.RMA.box (mk x) (mk y)) = mk z := by
  obtain ⟨m, hm⟩ := distBd37 x y (t := 1 / 2) (by norm_num)
  refine ⟨distTendstoNhdsUnique 2 m, fun i => congrArg ((2 : ℝ≥0) • ·) (hm i), ?_⟩
  rw [box, CAT0.mid, pEqSurjectiveEq x y m (by norm_num) hm, subfieldEqEq]
end separationQuotientUltrafilter

end APF
end
end

/- P.M88553 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

namespace L2Pt
variable {L : Type*} [Lattice L] [ShiftLat L]
theorem integralEqEq_36 (F G : L2Pt L) {τ : ℝ} (h : τ ∈ Set.Icc (0:ℝ) 1) :
    (CAT0.geodesicPt F G τ).intE = (1 - τ) * F.intE + τ * G.intE := by
  by_contra ne
  set M := CAT0.geodesicPt F G τ
  set e := (1 - τ) * F.intE + τ * G.intE - M.intE with he
  have e₀ : e ≠ 0 := sub_ne_zero.2 (Ne.symm ne)
  have bound : ∀ s, 2 * (s * e) ≤ τ ^ 2 * dist F G ^ 2 := fun s => by
    have cn := CAT0.distle F G (F.shift s) h
    rw [dist43, dist43, dist43, dist_self] at cn
    rw [he]
    linarith [sq_nonneg (dist F M)]
  have := bound ((τ ^ 2 * dist F G ^ 2 + 1) / e)
  rw [div_mul_cancel₀ _ e₀] at this
  linarith [mul_nonneg (sq_nonneg τ) (sq_nonneg (dist F G))]
theorem integralEqEq_5 {c : ℝ} (ne : ∃ F : L2Pt L, F.intE = c) : CAT0.ClNonemp {F : L2Pt L | F.intE = c} where
  closed := isClosed_eq contInt continuous_const
  convex F hF G hG τ h := by
    rw [Set.mem_ofPred_eq] at hF hG ⊢
    rw [integralEqEq_36 F G h, hF, hG]; ring
  ne := ne
end L2Pt

end APF
end
end

/- P.M71062 -/
section
open Filter Topology
open scoped BigOperators
noncomputable section
namespace APF
namespace CAT0
variable {ι G : Type*} [Group G] {X : ι → Type*} [∀ a, MetricSpace (X a)] [∀ a, CAT0 (X a)]
  [∀ a, MulAction G (X a)] [∀ a, IsIsometricSMul G (X a)]

/-- 选取 p 使 X a, (∀ a, p a ∈ K a)。 -/
theorem distLeR_6 [Fintype ι] {w : ι → ℝ} (hw : ∀ a, 0 < w a) {K : ∀ a, Set (X a)} (hK : ∀ a, ClNonemp (K a))
    (x : ∀ a, X a) (hx : ∀ (g : G) a, g • x a ∈ K a) {r : ℝ}
    (hr : ∀ g : G, ∑ a, w a * dist (g • x a) (x a) ^ 2 ≤ r) :
    ∃ p : ∀ a, X a, (∀ a, p a ∈ K a) ∧ (∀ (g : G) a, g • p a = p a) ∧ ∑ a, w a * dist (p a) (x a) ^ 2 ≤ r := by
  let Y : ι → Type _ := fun a => metDist ⟨√(w a), Real.sqrt_pos.2 (hw a)⟩ (X a)
  let c : PiLp 2 Y → ∀ a, X a := fun p a => p.ofLp a
  have distsub : ∀ p q : PiLp 2 Y, dist p q ^ 2 = ∑ a, w a * dist (c p a) (c q a) ^ 2 := fun p q => by
    have e : ∑ a, w a * dist (c p a) (c q a) ^ 2 = ∑ a, dist (p.ofLp a) (q.ofLp a) ^ (2 : ℝ) :=
      Finset.sum_congr rfl fun a _ => by
        change _ = (√(w a) * dist (c p a) (c q a)) ^ (2 : ℝ)
        rw [Real.rpow_two, mul_pow, Real.sq_sqrt (hw a).le]
    rw [e, PiLp.dist_eq_sum (by norm_num), ENNReal.toReal_ofNat, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  let : MulAction G (PiLp 2 Y) :=
    { smul := fun g p => WithLp.toLp 2 fun a => (g • c p a : X a)
      one_smul := fun p => congrArg (WithLp.toLp 2) (funext fun a => one_smul G (c p a))
      mul_smul := fun g h p => congrArg (WithLp.toLp 2) (funext fun a => mul_smul g h (c p a)) }
  have smul_apply : ∀ (g : G) (p : PiLp 2 Y) a, c (g • p) a = g • c p a := fun _ _ _ => rfl
  have : IsIsometricSMul G (PiLp 2 Y) := ⟨fun g => Isometry.of_dist_eq fun p q => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, distsub, distsub]
    simp only [smul_apply, dist_smul]⟩
  have cont : ∀ a, Continuous fun p => c p a := fun a => by
    refine (LipschitzWith.of_dist_le_mul (K := (√(w a)).toNNReal⁻¹) fun p q => ?_).continuous
    rw [NNReal.coe_inv, Real.coe_toNNReal _ (Real.sqrt_nonneg _), le_inv_mul_iff₀ (Real.sqrt_pos.2 (hw a))]
    exact PiLp.dist_apply_le p q a
  have conv : ClNonemp {p : PiLp 2 Y | ∀ a, c p a ∈ K a} := by
    refine ⟨?_, fun p hp q hq t ht a => ?_, WithLp.toLp 2 fun a => (hK a).ne.some, fun a => (hK a).ne.some_mem⟩
    · rw [Set.ofPred_forall]
      exact isClosed_iInter fun a => (hK a).closed.preimage (cont a)
    · have e : c (geodesicPt p q t) a = geodesicPt (c p a) (c q a) t :=
        (ofLpEq p q ht a).trans (pEqDist (X := X a) _ _ _ ht)
      exact e ▸ (hK a).convex _ (hp a) _ (hq a) t ht
  have tendstoGtAtTop : 0 ≤ r := le_trans (Finset.sum_nonneg fun a _ => mul_nonneg (hw a).le (sq_nonneg _)) (hr 1)
  obtain ⟨p, hp, fix, opTgt⟩ := distLeR2 (G := G) conv (WithLp.toLp 2 x) √r hx fun g =>
    Real.le_sqrt_of_sq_le ((distsub _ _).trans_le (hr g))
  exact ⟨c p, hp, fun g a => congrArg (fun q => c q a) (fix g),
    (distsub p (WithLp.toLp 2 x)).symm.trans_le ((Real.le_sqrt dist_nonneg tendstoGtAtTop).1 opTgt)⟩

/-- 选取 p 使 (∀ a, p a ∈ K a)。 -/
theorem distBound_87 (s : Finset ι) {w : ι → ℝ} (hw : ∀ a ∈ s, 0 < w a) {K : ∀ a, Set (X a)}
    (hK : ∀ a, ClNonemp (K a)) (o : ∀ a, X a) (ho : ∀ (g : G) a, g • o a = o a) (x : ∀ a, X a)
    (hx : ∀ (g : G) a, g • x a ∈ K a) :
    ∃ (p : ∀ a, X a) (g₀ : G), (∀ a, p a ∈ K a) ∧ (∀ g : G, ∀ a ∈ s, g • p a = p a) ∧
      ∑ a ∈ s, w a * dist (p a) (x a) ^ 2 ≤ 2 * ∑ a ∈ s, w a * dist (g₀ • x a) (x a) ^ 2 := by
  classical
  let f : G → ℝ := fun g => ∑ a ∈ s, w a * dist (g • x a) (x a) ^ 2
  have bdd : BddAbove (Set.range f) := by
    refine ⟨∑ a ∈ s, w a * (2 * dist (x a) (o a)) ^ 2, Set.forall_mem_range.2 fun g => ?_⟩
    refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hw a ha).le
    have h := dist_triangle_right (g • x a) (x a) (o a)
    rw [← ho g a, dist_smul, ho g a, ← two_mul] at h
    exact pow_le_pow_left₀ dist_nonneg h 2
  have opTgt : ∃ g₀, ∀ g, f g ≤ 2 * f g₀ := by
    have one : f 1 = 0 := by simp [f]
    rcases (one.ge.trans (le_ciSup bdd 1)).eq_or_lt with h | h
    · exact ⟨1, fun g => by rw [one, mul_zero, h]; exact le_ciSup bdd g⟩
    · obtain ⟨g₀, h₀⟩ := exists_lt_of_lt_ciSup (half_lt_self h)
      exact ⟨g₀, fun g => by linarith [le_ciSup bdd g]⟩
  obtain ⟨g₀, h₀⟩ := opTgt
  obtain ⟨p, mem, fix, le⟩ := distLeR_6 (G := G) (X := fun a : s => X a) (w := fun a => w a)
    (fun a => hw a a.2) (fun a => hK a) (fun a => x a) (fun g a => hx g a) (r := 2 * f g₀)
    fun g => (Finset.sum_coe_sort s fun a => w a * dist (g • x a) (x a) ^ 2).trans_le (h₀ g)
  refine ⟨fun a => if h : a ∈ s then p ⟨a, h⟩ else x a, g₀, fun a => ?_, fun g a ha => ?_, le_trans ?_ le⟩
  · dsimp only
    split_ifs with h
    exacts [mem ⟨a, h⟩, by simpa using hx 1 a]
  · simpa only [dite_eq_left ha] using fix g ⟨a, ha⟩
  · rw [← Finset.sum_coe_sort s]
    exact (Finset.sum_congr rfl fun a _ => by simp only [dite_eq_left a.2]).le

end CAT0
end APF
end
end

/- P.M59505 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

namespace L2F
variable {L : Type*} [CRL L]

@[simp] theorem stepEq_40 {L' : Type*} [CRL L'] (f : L →o L') (C hvAux ht hb) (x : L2F L) (a : ℝ) :
    (stepStepGt f C hvAux ht hb x).step a = f (x.step a) := rfl
section shift8
variable {L' : Type*} [CRL L'] (f : L →o L') (hvAux : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
end shift8
end L2F

end APF
end
end

/- P.M79233 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace L2F.IntAemeasurable
variable {L : Type*} [CRL L]

section Comp
variable {φ : ℝ → ℝ} (h : PrimesPmin φ) (x : L2F L) {a : ℝ}

end Comp

theorem addEq_190 (φ ψ : ℝ → ℝ) (hφ : PrimesPmin φ) (hψ : PrimesPmin ψ) (h : PrimesPmin (φ + ψ)) (x : L2F L) :
    convolution (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [constEqAbs2, natAbsEqX] using add306 φ ψ hφ hψ h x (const 0)

end L2F.IntAemeasurable
end APF
end
end

/- P.M99878 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

namespace L2F
variable {L : Type*} [CRL L]
open RMA
theorem ioiDegBound_3 (deg : L → ℝ) (h0 : deg ⊥ = 0) (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    {x y : L2F L} (hx : (Set.range x.step).Finite) (hy : (Set.range y.step).Finite) :
    integratedDeg deg x + integratedDeg deg y ≤ integratedDeg deg (APF.RMA.box x y) := by
  rw [distIffEq]
  exact degBd2 deg ⊤ h0 (fun a _ b _ => sup a b) hx hy (fun _ => trivial) fun _ => trivial
theorem addEq_330 (φ ψ : ℝ → ℝ) (hφ : PrimesPmin φ) (hψ : PrimesPmin ψ) (h : PrimesPmin (φ + ψ)) (x : L2F L) :
    (APF.RMA.box (comp φ hφ x) (comp ψ hψ x)) = comp (φ + ψ) h x := by rw [distIffEq, IntAemeasurable.addEq_190]
end L2F

end APF
end
end

/- P.M81167 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.L2F.InfEqLeftStep
open RMA
variable {L : Type*} [CRL L]

private theorem stepBd14 (S : L) {x y : L2F L} (h : x ≤ y) (a : ℝ) :
    val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤ val (S ⊓ y.step a) - if a ≤ 0 then val S else 0 :=
  sub_le_sub_right (strictMonotoneLe (inf_le_inf_left S (h a))) _

theorem xEqY7 {x y : L2F L} (h : x ≤ y) (hm : y.mom1 ≤ x.mom1) : x = y := by
  rw [← top3, ← top3, stepE3, stepE3] at hm
  have ae := fEqVolume (intgGtStep ⊤ x) (intgGtStep ⊤ y)
    (.of_forall (stepBd14 ⊤ h)) hm
  refine xEqY3 (Measure.dense_of_ae ae) fun a ha => RLat.aEqB3 (h a) ?_
  have : val (⊤ ⊓ x.step a) = val (⊤ ⊓ y.step a) := sub_left_injective ha
  simpa only [top_inf_eq] using this.ge

private theorem sLeStep_9 (x : L2F L) (S : L) : cPair (ofLatEl S) x ≤ cPair (ofLatEl (x.step 0)) x ∧
    (cPair (ofLatEl (x.step 0)) x ≤ cPair (ofLatEl S) x → S ≤ x.step 0) := by
  have int := fun U => intgGtStep U x
  have low : ∀ a ≤ 0, x.step 0 ⊓ x.step a = x.step 0 := fun a ha => inf_eq_left.2 (x.anti ha)
  have le : ∀ a, val (S ⊓ x.step a) - (if a ≤ 0 then val S else 0) ≤
      val (x.step 0 ⊓ x.step a) - if a ≤ 0 then val (x.step 0) else 0 := fun a => by
    split_ifs with ha
    · rw [low a ha, sub_self]
      exact sub_nonpos.2 (strictMonotoneLe inf_le_left)
    · rw [inf_eq_right.2 (x.anti (not_le.1 ha).le)]
      exact sub_le_sub_right (strictMonotoneLe inf_le_right) _
  simp only [stepE3]
  refine ⟨integral_mono (int _) (int _) le, fun h => ?_⟩
  have ae := fEqVolume (int _) (int _) (.of_forall le) h
  rw [x.left]
  refine le_iInf₂ fun b hb => ?_
  obtain ⟨c, hc, hbc, hc₀⟩ := (Measure.dense_of_ae ae).exists_between (mem_Iio.1 hb)
  have e : val (S ⊓ x.step c) - val S = 0 := by simpa [hc₀.le, low c hc₀.le] using hc
  exact (RLat.aLeB (by rw [RLat.rel]; linarith)).trans (x.anti hbc.le)

theorem sLeStep_2 (x : L2F L) (a : ℝ) (S : L) :
    cPair (ofLatEl S) x - a * val S ≤ cPair (ofLatEl (x.step a)) x - a * val (x.step a) ∧
    (cPair (ofLatEl (x.step a)) x - a * val (x.step a) ≤ cPair (ofLatEl S) x - a * val S → S ≤ x.step a) := by
  simpa only [matE26, matIdEq, natAbsEqStep, zero_sub, neg_neg, neg_mul, ← sub_eq_add_neg] using
    sLeStep_9 (x.shift (-a)) S

end APF.L2F.InfEqLeftStep
end
end

/- P.M17602 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

namespace L2F
variable {L : Type*} [CRL L]
open RMA
theorem xEqY7 {x y : L2F L} (h : x ≤ y) (hm : y.mom1 ≤ x.mom1) : x = y := InfEqLeftStep.xEqY7 h hm
theorem sLeStep_2 (x : L2F L) (a : ℝ) (S : L) :
    cPair (ofLatEl S) x - a * val S ≤ cPair (ofLatEl (x.step a)) x - a * val (x.step a) ∧
    (cPair (ofLatEl (x.step a)) x - a * val (x.step a) ≤ cPair (ofLatEl S) x - a * val S → S ≤ x.step a) := InfEqLeftStep.sLeStep_2 x a S

section Shift
variable {n n' x y z : L2F L} (h : IsOpp n n')
include h
end Shift
section shift8
variable {L' : Type*} [CRL L'] (f : L →o L') (hvAux : ∀ a, val (f a) = val a) (ht : f ⊤ = ⊤)
variable (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
include hi
end shift8
end L2F

end APF
end
end

/- P.M36691 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RMA L2F
variable {L : Type*} [CRL L]

theorem degEqPairEqLe {f g : L → ℝ} (pairIdentity : f ⊥ = 0) (g0A : g ⊥ = 0) {x : L2F L} (hx : (range x.step).Finite)
    (pos : ∀ a > 0, f (x.step a) ≤ g (x.step a)) (neg : ∀ a ≤ 0, f (x.step a) - f ⊤ ≤ g (x.step a) - g ⊤) :
    integratedDeg f x ≤ integratedDeg g x := by
  rw [deg2 (intgGtStep10 pairIdentity hx), deg2 (intgGtStep10 g0A hx)]
  refine integral_mono (intgGtStep10 pairIdentity hx) (intgGtStep10 g0A hx) fun a => ?_
  dsimp only
  split_ifs with h
  exacts [neg a h, by simpa using pos a (not_le.1 h)]

theorem rangeStep_5 (S : L) : (range (ofLatEl S).step).Finite :=
  (toFinite {⊤, S, ⊥}).subset (range_subset_iff.2 fun a => by rw [stepEqBot2]; split_ifs <;> simp)

theorem stepIocEq {f : L → ℝ} (h0 : f ⊥ = 0) (S : L) : integratedDeg f (ofLatEl S) = f S := by
  have e : (fun a => f ((ofLatEl S).step a) - if a ≤ 0 then f ⊤ else 0) = (Ioc (0 : ℝ) 1).indicator fun _ => f S := by
    funext a
    rw [stepEqBot2]
    by_cases h₀ : a ≤ 0 <;> by_cases h₁ : a ≤ 1 <;> simp [indicator, h₀, h₁, h0, not_le.1, not_lt.2]
  rw [deg2 (intgGtStep10 h0 (rangeStep_5 S)), e, integral_indicator_const _ measurableSet_Ioc]
  simp

private theorem stepEqIoc_6 {x : L2F L} {n : ℕ} {β : Fin (n + 1) → ℝ} (hβ : StrictMono β)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) {f : L → ℝ} (h0 : f ⊥ = 0) {a : ℝ} (ha : β 0 < a) :
    f (x.step a) = ∑ i : Fin n, (Ioc (β i.castSucc) (β i.succ)).indicator (fun _ => f (x.step (β i.succ))) a := by
  by_cases h : ∃ i : Fin n, a ∈ Ioc (β i.castSucc) (β i.succ)
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => indicator_of_notMem (fun hj' => ?_) _) (by simp), indicator_of_mem hi]
    · congr 1
      refine le_antisymm ((hx a).trans_le (iSup₂_le fun j hj => x.anti (hβ.monotone ?_))) (x.anti hi.2)
      exact Fin.castSucc_lt_iff_succ_le.1 (hβ.lt_iff_lt.1 (hi.1.trans_le hj))
    · have h₁ := Fin.castSucc_lt_succ_iff.1 (hβ.lt_iff_lt.1 (hi.1.trans_le hj'.2))
      have h₂ := Fin.castSucc_lt_succ_iff.1 (hβ.lt_iff_lt.1 (hj'.1.trans_le hi.2))
      exact hj (le_antisymm h₂ h₁)
  · have high : ∀ i, β i < a := fun i => by
      induction i using Fin.induction with
      | zero => exact ha
      | succ i ih => exact not_le.1 fun hi => h ⟨i, ih, hi⟩
    rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem (fun hi => h ⟨i, hi⟩) _, hx a, ← h0]
    congr 1
    exact le_bot_iff.1 (iSup₂_le fun i hi => absurd hi (high i).not_ge)

/-- 求出 integratedDeg f x 的等价表达式。 -/
theorem succEq_4 {x : L2F L} {n : ℕ} {β : Fin (n + 1) → ℝ} (hβ : StrictMono β) (top : x.step (β 0) = ⊤)
    (hx : ∀ a, x.step a = ⨆ i, ⨆ _ : a ≤ β i, x.step (β i)) (fin : (range x.step).Finite) {f : L → ℝ}
    (h0 : f ⊥ = 0) :
    integratedDeg f x = β 0 * f ⊤ + ∑ i : Fin n, (β i.succ - β i.castSucc) * f (x.step (β i.succ)) := by
  have int : ∀ (u v c : ℝ), Integrable ((Ioc u v).indicator fun _ => c) := fun u v c =>
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  have e : ∀ a, (f (x.step a) - if a ≤ 0 then f ⊤ else 0) =
      ((Ioc 0 (β 0)).indicator (fun _ => f ⊤) a - (Ioc (β 0) 0).indicator (fun _ => f ⊤) a) +
      ∑ i : Fin n, (Ioc (β i.castSucc) (β i.succ)).indicator (fun _ => f (x.step (β i.succ))) a := fun a => by
    rcases le_or_gt a (β 0) with h | h
    · rw [Finset.sum_eq_zero fun i _ => indicator_of_notMem
        (fun hi => (hi.1.trans_le h).not_ge (hβ.monotone (Fin.zero_le _))) _, top_le_iff.1 (top.ge.trans (x.anti h))]
      by_cases h₀ : a ≤ 0 <;> simp [indicator, h₀, h, not_le.1, not_lt.2]
    · rw [← stepEqIoc_6 hβ hx h0 h]
      by_cases h₀ : a ≤ 0 <;> simp [indicator, h₀, h, h.not_ge, sub_eq_neg_add]
  rw [deg2 (intgGtStep10 h0 fin)]
  simp only [e]
  have isIntIff : Integrable fun a => (Ioc 0 (β 0)).indicator (fun _ => f ⊤) a - (Ioc (β 0) 0).indicator (fun _ => f ⊤) a :=
    (int _ _ _).sub (int _ _ _)
  rw [integral_add isIntIff (integrable_finsetSum _ fun i _ => int _ _ _),
    integral_sub (int _ _ _) (int _ _ _), integral_finsetSum _ fun i _ => int _ _ _]
  simp only [integral_indicator_const _ measurableSet_Ioc, smul_eq_mul]
  congr 1
  · rw [Real.volume_real_Ioc, Real.volume_real_Ioc, ← sub_mul, sub_zero, zero_sub, max_zero_sub_max_neg_zero_eq_self]
  · exact Finset.sum_congr rfl fun i _ => by rw [Real.volume_real_Ioc_of_le (hβ i.castSucc_lt_succ).le]

private theorem eNNRealBound_46 (x : L2F L) {f : ℝ → ℝ} (hf : ∀ a, f a ^ (2 : ℝ) ≤ a ^ 2) :
    ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂x.rankMes ≤ ENNReal.ofReal (radius x ^ 2) := by
  rw [powEqInt, ofReal_integral_eq_lintegral_ofReal (memLpA x).integrable_sq (.of_forall fun a => sq_nonneg a)]
  exact lintegral_mono fun a => ENNReal.ofReal_le_ofReal (hf a)

private theorem lelengthzero {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (h : ∀ t > 0, g t = μ.real (s t)) : ∫⁻ t in Ioi 0, ENNReal.ofReal (t * g t) ≤
      ENNReal.ofReal 2 * ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) := by
  refine le_trans (le_of_eq ?_) (le_mul_of_one_le_left zero_le (by simp))
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

theorem ioiLeReal (x : L2F L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * val (x.step t)) ≤ ENNReal.ofReal (radius x ^ 2) := by
  refine le_trans ?_ (eNNRealBound_46 x (f := fun a => max a 0) fun a => ?_)
  · rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      (by fun_prop) two_pos]
    refine lelengthzero fun t ht => ?_
    rw [← rankstep]
    congr 1
    ext a
    simp [ht.not_ge]
  · rcases le_total a 0 with h | h <;> simp [h, sq_nonneg]

theorem ioiLeReal2 (x : L2F L) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (t * (totalRank L - val (x.step (-t)))) ≤ ENNReal.ofReal (radius x ^ 2) := by
  refine le_trans ?_ (eNNRealBound_46 x (f := fun a => max (-a) 0) fun a => ?_)
  · rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) (by fun_prop) two_pos]
    refine lelengthzero fun t ht => ?_
    rw [← realEqStep2]
    congr 1
    ext a
    simp [ht.le.not_gt, lt_neg]
  · rcases le_total a 0 with h | h <;> simp [h]

end ValBotLiminfLe
end APF
end
end

/- P.M00188 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF

theorem iocEq_22 (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + (N + 1 : ℕ)), f i = ∑ i ∈ Finset.Ioc m (m + N), f i + f (m + N + 1) := by
  have : Finset.Ioc m (m + (N + 1 : ℕ)) = insert (m + N + 1) (Finset.Ioc m (m + N)) := by
    ext i
    simp only [Finset.mem_Ioc, Finset.mem_insert]
    omega
  rw [this, Finset.sum_insert (by simp), add_comm]

theorem iocEqAdd (f : ℤ → ℝ) (m : ℤ) (N : ℕ) :
    ∑ i ∈ Finset.Ioc m (m + N), (f i - f (i + 1)) = f (m + 1) - f (m + N + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [iocEq_22, ih]
    push_cast
    ring_nf

/-- 用归纳法证明和式的比较关系。 -/
theorem iocSucc {g h : ℝ → ℝ} {φ ε δ : ℝ} (hδ : 0 < δ) (hφ : 0 ≤ φ)
    (int : ∀ a b, IntervalIntegrable g volume a b) (anti : Antitone h)
    (evalBd : ∀ a b, a ≤ b → |g a - g b| ≤ φ * (h a - h b) + ε) (m : ℤ) (N : ℕ) :
    |(∫ a in (m * δ)..((m + N) * δ), g a) - δ * ∑ i ∈ Finset.Ioc m (m + N), g (i * δ)| ≤
      δ * (φ * (h (m * δ) - h ((m + N) * δ)) + N * ε) := by
  induction N with
  | zero => simp
  | succ N ih =>
    set a : ℝ := (m + N) * δ with ha
    have e : ((m : ℝ) + (N + 1 : ℕ)) * δ = a + δ := by push_cast; ring
    have e' : ((m + N + 1 : ℤ) : ℝ) * δ = a + δ := by push_cast; ring
    have last : |(∫ s in a..(a + δ), g s) - δ * g (a + δ)| ≤ δ * (φ * (h a - h (a + δ)) + ε) := by
      have : (∫ s in a..(a + δ), g s) - δ * g (a + δ) = ∫ s in a..(a + δ), (g s - g (a + δ)) := by
        rw [intervalIntegral.integral_sub (int _ _) intervalIntegrable_const, intervalIntegral.integral_const]
        simp
      rw [this]
      have bound := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := a + δ)
        (f := fun s => g s - g (a + δ)) (C := φ * (h a - h (a + δ)) + ε) fun s hs => by
          rw [uIoc_of_le (by linarith)] at hs
          have := mul_le_mul_of_nonneg_left (anti hs.1.le) hφ
          exact (evalBd s _ hs.2).trans (by linarith)
      rwa [add_sub_cancel_left, abs_of_pos hδ, mul_comm] at bound
    rw [iocEq_22, e, e', ← intervalIntegral.integral_add_adjacent_intervals (int _ a) (int a _)]
    have := abs_add_le _ _ |>.trans (add_le_add ih last)
    convert this using 2
    · ring
    · push_cast; ring

namespace L2F
open RMA RLat
variable {L : Type*} [CRL L]

theorem stepBoundAux_7 (x : L2F L) {δ : ℝ} (hδ : 0 < δ) (a : ℝ) : (x.discretize δ 0 hδ).step a ≤ x.step a := by
  refine x.anti ?_
  rw [zero_add, sub_zero, ← div_le_iff₀' hδ]
  exact Int.le_ceil _

theorem LowS.discretize {x : L2F L} {R δ : ℝ} (h : LowS x R) (hδ : 0 < δ) : LowS (x.discretize δ 0 hδ) (R + δ) where
  low a ha := h.low _ <| by
    have := mul_lt_mul_of_pos_left (Int.ceil_lt_add_one (a / δ)) hδ
    rw [mul_add, mul_div_cancel₀ _ hδ.ne'] at this
    rw [zero_add, sub_zero]
    linarith
  high a ha := le_bot_iff.1 ((stepBoundAux_7 x hδ a).trans (h.high a (by linarith)).le)

theorem LowS.rangeInlBound_2 {x : L2F L} {R δ : ℝ} (h : LowS x R) (hδ : 0 < δ) :
    (range (x.discretize δ 0 hδ).step).Finite := by
  have := rangeInlBd x 0 hδ (R + δ).toNNReal
  rwa [((h.discretize hδ).mono (Real.le_coe_toNNReal _)).lamE2] at this

theorem LowS.inlBoundEqIoc {x : L2F L} {R δ : ℝ} (h : LowS x R) (hδ : 0 < δ) (χ : L → ℝ) (h₀ : χ ⊥ = 0)
    (h₁ : χ ⊤ = 0) {K : ℕ} (hK : R + δ ≤ K * δ) :
    ∫ a, χ ((x.discretize δ 0 hδ).step a) = δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ)) := by
  have normLePow : ∀ i : ℤ, (x.discretize δ 0 hδ).step (δ * i) = x.step (δ * i) := fun i => by
    rw [inlEqStep, zero_add, sub_zero, mul_div_cancel_left₀ _ hδ.ne', Int.ceil_intCast]
  have hW := (h.discretize hδ).mono hK
  rw [intEqIoc hδ (r := K) (fun a => by rw [normLePow, inlEqStep, zero_add, sub_zero])
    (fun a ha => by rw [hW.low a ha, h₁]) fun a ha => by rw [hW.high a ha, h₀]]
  simp only [mul_comm _ δ, normLePow]

/-- 以 δ * (φ * totalRank L + 2 * K * ε) 为上界。 -/
theorem LowS.stepIoc {x : L2F L} {R φ ε δ : ℝ} (h : LowS x R) (fin : (range x.step).Finite)
    (hδ : 0 < δ) (hφ : 0 ≤ φ) (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0)
    (evalBd : ∀ a b, a ≤ b → |χ (x.step a) - χ (x.step b)| ≤ φ * (val (x.step a) - val (x.step b)) + ε)
    {K : ℕ} (hK : R ≤ K * δ) :
    |(∫ a, χ (x.step a)) - δ * ∑ i ∈ Finset.Ioc (-(K : ℤ)) K, χ (x.step (i * δ))| ≤
      δ * (φ * totalRank L + 2 * K * ε) := by
  have int := intgGtStep3 fin χ h₀ h₁
  have main := iocSucc hδ hφ (fun a b => int.intervalIntegrable)
    (fun a b hab => strictMonotoneLe (x.anti hab)) evalBd (-K) (2 * K)
  have e₁ : -(K : ℤ) + (2 * K : ℕ) = K := by push_cast; ring
  have e₂ : (((-K : ℤ) : ℝ) + (2 * K : ℕ)) * δ = K * δ := by push_cast; ring
  have e₃ : ((-K : ℤ) : ℝ) * δ = -(K * δ) := by push_cast; ring
  have hW := h.mono hK
  rw [e₁, e₂, e₃, intervalIntegral.integral_eq_integral_of_support_subset] at main
  · refine main.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left ?_ hφ) (by simp)) hδ.le)
    linarith [leTopNonnegLe (x.step (-(K * δ))), padicNonneg (x.step (K * δ))]
  · intro a ha
    by_contra hn
    refine ha (?_ : χ (x.step a) = 0)
    rcases not_and_or.1 hn with h' | h'
    · rw [hW.low a (not_lt.1 h'), h₁]
    · rw [hW.high a (not_le.1 h'), h₀]

theorem distBound_103 (hm : totalRank L = 1) (x y : L2F L) : dist x.negShift y.negShift ≤ 2 * dist x y := by
  have h₁ := dist_triangle x.negShift (y.shift (-x.mom1)) y.negShift
  have h₂ : dist x.negShift (y.shift (-x.mom1)) = dist x y := dist17 x y _
  have h₃ : dist (y.shift (-x.mom1)) y.negShift = |y.mom1 - x.mom1| := by
    rw [← dist14 hm y.negShift, negShift, natAbsE]
    congr 2
    ring
  have h₄ := subLeDist2 hm y x
  rw [dist_comm] at h₄
  linarith

end L2F
end APF
end
end

/- P.M96917 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF.AemeasurableFst
universe u
open RMA L2F

section One
variable {L : Type*} [CRL L]

theorem distLeMul_22 (x : L2F L) (c d : ℝ) : dist (x.shift c) (x.shift d) ≤ |c - d| * √(totalRank L) :=
  distLeMul4 (abs_nonneg _) (fun a => x.anti (by linarith [le_abs_self (c - d)]))
    fun a => x.anti (by linarith [neg_abs_le (c - d)])

end One

variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CRL (L i)] {N : Type u} [CRL N]
  {U : CRL.UFProd 𝒰 L N} {x y : ∀ i, L2F (L i)} {z w : L2F N}

namespace StepIci

theorem shift (hx : StepIci U x z) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    StepIci U (fun i => (x i).shift (c i)) (z.shift γ) := by
  have fixed : StepIci U (fun i => (x i).shift γ) (z.shift γ) := by
    simpa only [constEqAbs] using hx.box (const U γ)
  refine fixed.evalBd4 (squeeze_zero (fun _ => dist_nonneg) (fun i => distLeMul_22 _ _ _) ?_)
  simpa only [sub_self, abs_zero, zero_mul] using (hc.const_sub γ).abs.mul U.tendstoGtLam4.sqrt

end StepIci
end APF.AemeasurableFst
end
end

/- P.M33755 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

open RMA
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CRL (L i)] {N : Type u} [CRL N]
theorem L2F.FilterDist.lowInt {x : ∀ i, L2F (L i)} (A : ℝ≥0) (h : ∀ᶠ i in (𝒰 : Filter I), (x i).truncate A = x i) : L2F.FilterDist 𝒰 x :=
  fun _ hε => ⟨A, h.mono fun _ e => by rw [e, dist_self]; exact hε.le⟩
namespace CRL.UFProd
variable (U : CRL.UFProd 𝒰 L N)
variable {x y : ∀ i, L2F (L i)}
private theorem lamGtIsomorphic (h : L2F.FilterDist 𝒰 x) : AemeasurableFst.StepIci U x (U.mvPIffHyperfilter x) := ⟨h, U.stepEqIio h⟩
private theorem limsupReal {z : L2F N} (h : AemeasurableFst.StepIci U x z) : L2F.FilterDist 𝒰 x ∧ U.mvPIffHyperfilter x = z := ⟨h.lamGt, (U.lamGtIsomorphic h.lamGt).isomorphicA h⟩
theorem natAbsEq_18 (hx : L2F.FilterDist 𝒰 x) {c : I → ℝ} {γ : ℝ} (hc : Tendsto c 𝒰 (𝓝 γ)) :
    L2F.FilterDist 𝒰 (fun i => (x i).shift (c i)) ∧
      U.mvPIffHyperfilter (fun i => (x i).shift (c i)) = (U.mvPIffHyperfilter x).shift γ := U.limsupReal ((U.lamGtIsomorphic hx).shift hc)
end CRL.UFProd

end APF
end
end

/- P.M38654 -/
section

end

/- P.M18542 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

namespace SMS
variable {R : Type} [CommRing R] {M : SMS.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

end SMS

namespace FMS
open RMA SMS
variable {R : Type} [CommRing R] {M N : FMS.{u} R} {ι : Type} [Fintype ι]

section genCl
variable {𝒰 𝒰' : Set (M.Sub Unit)} {𝒱 : Set (N.Sub Unit)}

variable {φ : M.toSMS.Hom N.toSMS} (hφ : ∀ S : M.Sub ι, rank (M := N) (φ.app ι S) = rank S)
include hφ

end genCl

/-- 由双向不等式得到 φ.app ι S = S。 -/
theorem appEqS_3 {𝒰 : Set (M.Sub Unit)} {φ : M.toSMS.Hom M.toSMS} (hφ : ∀ S : M.Sub ι, rank (φ.app ι S) = rank S)
    (h : ∀ U ∈ 𝒰, φ.app Unit U = U) {S : M.Sub ι} (hS : S ∈ M.genCl 𝒰 ι) : φ.app ι S = S := by
  refine RLat.aEqB5 (L := M.Sub ι) (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (RLat.valNonneg8 _ _))
  obtain ⟨B, hB, hd⟩ := hS _ (half_pos hε)
  have fix : φ.app ι B = B := φ.app15 (ψ := Hom.idA _) h hB
  have h₁ := subApp hφ S B
  have h₂ := RLat.relBd4 (L := M.Sub ι) (φ.app ι S) B S
  rw [fix] at h₁
  rw [RLat.supInfCommEq B S] at h₂
  linarith

section stepCan
variable {x x' : M.F} (h : L2F.IsOpp x x') (hm : x.mom1 = 0)
include h hm

end stepCan

end FMS

end APF
end
end

/- P.M70840 -/
section
open Filter Topology MeasureTheory Set
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RLat
variable {L : Type*} [CRL L]

structure SublatticeBotMemTopMemIioData (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  existsIdealWellFoundedGt : ∀ T c, (∀ ε > 0, ∃ S ∈ P, rkDist S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C

def IioCond (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S

def matrixGtUpperBounds (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)

variable {P : Sublattice L} {d : L → ℝ}

theorem IioCond.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ} (h : a < a') {S S' : L}
    (hS : IioCond P d a S) (hS' : IioCond P d a' S') : S' ≤ S := by
  have h₁ := hS.2 _ (P.sup_mem hS'.1 hS.1)
  have h₂ := hS'.2 _ (P.inf_mem hS'.1 hS.1)
  have h₃ := sup _ hS'.1 _ hS.1
  have h₄ : val (S' ⊔ S) = val S' + val S - val (S' ⊓ S) := by linarith [val_sup_add_val_inf S' S]
  rw [h₄] at h₁
  refine aLeB (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  rw [rel]
  linarith

private theorem aNonpos2 {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra! pos
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  exact (h n).not_gt ((div_lt_iff₀ pos).1 hn)

namespace SublatticeBotMemTopMemIioData
variable (hd : SublatticeBotMemTopMemIioData P d)
include hd

theorem andLimMem {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => rkDist (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.existsIdealWellFoundedGt T c fun ε hε => ?_
  obtain ⟨i, h₁, h₂, h₃⟩ :=
    (hS.and ((lim.eventually_lt_const hε).and (hu.eventually_const_lt (sub_lt_self c hε)))).exists
  exact ⟨S i, h₁.1, h₂, h₃.trans_le h₁.2⟩

theorem bddAboveGtMul (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * totalRank L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have h₁ : -a * val S ≤ |a| * val S := mul_le_mul_of_nonneg_right (neg_le_abs a) (CRL.padicNonneg S)
  have h₂ := mul_le_mul_of_nonneg_left (CRL.leTopNonnegLe S) (abs_nonneg a)
  have h₃ := hC S hS
  dsimp only
  linarith

theorem mulBoundAux_172 (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ matrixGtUpperBounds P d a :=
  le_csSup (hd.bddAboveGtMul a) ⟨S, hS, rfl⟩

theorem genEqEval (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ S ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := exists_lt_of_lt_csSup (s := (fun S => d S - a * val S) '' P)
    ⟨_, ⊥, hd.bot_mem, rfl⟩ (sub_lt_self (matrixGtUpperBounds P d a) hε)
  exact ⟨S, hS, h⟩

theorem antitoneAux_12 : Antitone (matrixGtUpperBounds P d) := fun a b h =>
  csSup_le ⟨_, ⊥, hd.bot_mem, rfl⟩ <| by
    rintro _ ⟨S, hS, rfl⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (CRL.padicNonneg S)) _).trans (hd.mulBoundAux_172 a hS)

theorem valuationEqOne_71 {a r : ℝ} (h : HasDerivAt (matrixGtUpperBounds P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  have small := (hasDerivAt_iff_isLittleO_nhds_zero.1 h).def (half_pos hη)
  obtain ⟨t₂, ht₂, ht⟩ := Metric.eventually_nhds_iff.1 small
  obtain ⟨t, pos, lt⟩ : ∃ t > 0, t < t₂ := ⟨t₂ / 2, half_pos ht₂, half_lt_self ht₂⟩
  have up := ht (y := t) (by rwa [Real.dist_0_eq_abs, abs_of_pos pos])
  have down := ht (y := -t) (by rwa [Real.dist_0_eq_abs, abs_neg, abs_of_pos pos])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at up down
  rw [abs_of_pos pos] at up
  rw [abs_neg t, abs_of_pos pos] at down
  refine ⟨η / 2 * t, by positivity, fun S hS opTgt => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hd.mulBoundAux_172 (a + t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (matrixGtUpperBounds P d (a + t) - matrixGtUpperBounds P d a - t * -r)]
  · have := hd.mulBoundAux_172 (a + -t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (matrixGtUpperBounds P d (a + -t) - matrixGtUpperBounds P d a - -t * -r)]

theorem mulBd54 {a : ℝ} (h : DifferentiableAt ℝ (matrixGtUpperBounds P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, matrixGtUpperBounds P d a - ε < d S - a * val S → matrixGtUpperBounds P d a - ε < d T - a * val T →
      rkDist S T < η := by
  obtain ⟨ε, hε, opTgt⟩ := hd.valuationEqOne_71 (a := a) (r := -deriv (matrixGtUpperBounds P d) a) (by simpa using h.hasDerivAt)
    (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT h₁ h₂ => ?_⟩
  have h₃ := hd.sup S hS T hT
  have h₄ : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by rw [← mul_add, val_sup_add_val_inf, mul_add]
  have h₅ := hd.mulBoundAux_172 a (P.sup_mem hS hT)
  have h₆ := hd.mulBoundAux_172 a (P.inf_mem hS hT)
  have h₇ := abs_le.1 (opTgt _ (P.sup_mem hS hT) (by linarith))
  have h₈ := abs_le.1 (opTgt _ (P.inf_mem hS hT) (by linarith))
  rw [rkDist]
  linarith [h₇.2, h₈.1]

theorem existsOneDivPosOfNatTendstoOneDivAdd {a : ℝ} (h : DifferentiableAt ℝ (matrixGtUpperBounds P d) a) : ∃ S, IioCond P d a S := by
  choose S hS opTgt using fun n : ℕ => hd.genEqEval a (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have hTendstoGtSub := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨T, hT⟩ := exLimSig S fun η hη => by
    obtain ⟨ε, hε, close⟩ := hd.mulBd54 h hη
    obtain ⟨k, hk⟩ := eventually_atTop.1 (hTendstoGtSub.eventually_lt_const hε)
    exact ⟨k, fun m hm n hn => close _ (hS m) _ (hS n) (by linarith [opTgt m, hk m hm])
      (by linarith [opTgt n, hk n hn])⟩
  have hTendstoEq_19 : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => subBd _ _) hT)
  have := hd.andLimMem (u := fun n : ℕ => matrixGtUpperBounds P d a - 1 / (n + 1) + a * val (S n))
    (.of_forall fun n => ⟨hS n, by linarith [opTgt n]⟩) hT ((hTendstoGtSub.const_sub _).add (hTendstoEq_19.const_mul a))
  exact ⟨T, this.1, fun U hU => by linarith [hd.mulBoundAux_172 a hU, this.2]⟩

theorem denseAux_12 : Dense {a | ∃ S, IioCond P d a S} := by
  refine (Measure.dense_of_ae (μ := volume) ?_)
  filter_upwards [hd.antitoneAux_12.neg.ae_differentiableAt] with a ha
  exact hd.existsOneDivPosOfNatTendstoOneDivAdd (differentiableAt_neg_iff.1 ha)

/-- 逐步推得 IioCond P d a (⨅ b ∈ G ∩ Iio a, m b)。 -/
theorem iioMembership {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, IioCond P d b (m b)) (a : ℝ) :
    IioCond P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have anti : ∀ b ∈ G, ∀ c ∈ G, b ≤ c → m c ≤ m b := fun b hb c hc h =>
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (hm b hb).le hd.sup l (hm c hc)
  have ne : (𝓝[G ∩ Iio a] a).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal ?_ isClosed_closure
      (show a ∈ closure (Iio a) by simp))
    rw [inter_comm]
    exact hG.open_subset_closure_inter isOpen_Iio
  have : Nonempty (G ∩ Iio a :) := (ne.nonempty_of_mem self_mem_nhdsWithin).to_subtype
  have dir : Directed (· ≥ ·) fun b : (G ∩ Iio a :) => m b := fun b c =>
    ⟨max b c, anti _ b.2.1 _ (max b c).2.1 (le_max_left b c), anti _ c.2.1 _ (max b c).2.1 (le_max_right b c)⟩
  have ballContinuousAt := CRL.isGLBGt dir
  rw [iInf_subtype''] at ballContinuousAt
  -- 用 T 代表上式，随后只需处理这个新变量。
  generalize hT : ⨅ b ∈ G ∩ Iio a, m b = T at ballContinuousAt ⊢
  have le : ∀ b ∈ G ∩ Iio a, T ≤ m b := fun b hb => hT ▸ iInf₂_le b hb
  have hTendstoEq_19 : Tendsto (fun b => val (m b)) (𝓝[G ∩ Iio a] a) (𝓝 (val T)) := by
    refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b hb =>
      hc.trans_le (strictMonotoneLe (le b hb)), fun c hc => ?_⟩
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := ballContinuousAt.exists_between hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds b.2.2)] with b' h₁ h₂
    exact (strictMonotoneLe (anti _ b.2.1 _ h₁.1 (le_of_lt h₂))).trans_lt hb
  have hTendstoEqBy_8 : Tendsto (fun b => rkDist (m b) T) (𝓝[G ∩ Iio a] a) (𝓝 0) := by
    refine (sub_self (val T) ▸ hTendstoEq_19.sub_const (val T)).congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
    exact (subE3 (le b hb)).symm.trans (supInfCommEq _ _)
  have hTendstoEqTendstoNhdsWithinOf : Tendsto (fun b => b) (𝓝[G ∩ Iio a] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have key : ∀ S ∈ P, T ∈ P ∧ d S - a * val S + a * val T ≤ d T := fun S hS =>
    hd.andLimMem (l := 𝓝[G ∩ Iio a] a) (S := m) (u := fun b => d S - b * val S + b * val (m b))
      (eventually_nhdsWithin_of_forall fun b hb => ⟨(hm b hb.1).1, by linarith [(hm b hb.1).2 S hS]⟩) hTendstoEqBy_8
      (((hTendstoEqTendstoNhdsWithinOf.mul_const _).const_sub _).add (hTendstoEqTendstoNhdsWithinOf.mul hTendstoEq_19))
  exact ⟨(key ⊥ hd.bot_mem).1, fun S hS => by linarith [(key S hS).2]⟩

/-- 由双向不等式得到 L, Antitone s 等条件。 -/
theorem evalEqTotalDeg : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧ ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧
    ∀ a, IioCond P d a (s a) := by
  have hG := hd.denseAux_12
  generalize hG' : {a | ∃ S, IioCond P d a S} = G at hG
  have ex : ∀ a ∈ G, ∃ S, IioCond P d a S := fun a ha => by rwa [← hG'] at ha
  choose! m hm using ex
  have max := hd.iioMembership hG hm
  have anti : Antitone fun a => ⨅ b ∈ G ∩ Iio a, m b := fun a a' h =>
    biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨_, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun c hc => ?_),
    CRL.aEqTop ?_, CRL.aEqBot ?_, max⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between (show c < a from hc.2)
    exact iInf₂_le_of_le b hba (iInf₂_le c ⟨hc.1, hcb⟩)
  · refine sub_nonpos.1 (aNonpos2 (C := C - d ⊤) fun n => ?_)
    have h₁ := (max (-n)).2 ⊤ hd.top_mem
    have h₂ := mul_le_mul_of_nonneg_left (strictMonotoneLe (le_iSup (fun a => ⨅ b ∈ G ∩ Iio a, m b) (-n))) n.cast_nonneg
    rw [totalRank]
    linarith [hC _ (max (-n)).1]
  · refine aNonpos2 (C := C) fun n => ?_
    have h₁ := (max n).2 ⊥ hd.bot_mem
    have h₂ := mul_le_mul_of_nonneg_left (strictMonotoneLe (iInf_le (fun a => ⨅ b ∈ G ∩ Iio a, m b) n)) n.cast_nonneg
    rw [hd.bot, CRL.val_bot] at h₁
    linarith [hC _ (max n).1]

end SublatticeBotMemTopMemIioData
end ValBotLiminfLe
end APF
end
end

/- P.M31527 -/
section
open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
namespace ValBotLiminfLe
open RMA L2F
variable {L : Type*} [CRL L] {P : Sublattice L} {d : L → ℝ}

/-- 用归纳法证明 V c - V a ≤ ∫ b in a..c, r b。 -/
theorem subLeIntegral {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have step : ∀ δ, 0 ≤ δ → ∀ n : ℕ,
      V (a + n * δ) - V a - ∫ b in a..(a + n * δ), r b ≤ δ * (r a - r (a + n * δ)) := fun δ hδ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : a + n * δ ≤ a + n * δ + δ := le_add_of_nonneg_right hδ
      have h₁ := h _ _ hy
      have h₂ := mulLeInt2 anti hy
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := a + n * δ) anti.intervalIntegrable anti.intervalIntegrable]
      rw [add_sub_cancel_left] at h₁ h₂
      linarith [h₂.1]
  have lim : Tendsto (fun n : ℕ => (c - a) / n * (r a - r c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c - a)).mul_const (r a - r c)
  rw [← sub_nonpos]
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := step ((c - a) / n) (div_nonneg (sub_nonneg.2 hac) n.cast_nonneg) n
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), add_sub_cancel] at this

theorem mulEqIntegral_3 {s : ℝ → L} (anti : Antitone s) (max : ∀ a, IioCond P d a (s a)) {a c : ℝ} (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have := subEqIntg (V := fun b => b * val (s b) - d (s b)) (r := fun b => val (s b))
    (fun x y e => strictMonotoneLe (anti e)) h fun x y _ _ =>
      ⟨by linarith [(max x).2 _ (max y).1], by linarith [(max y).2 _ (max x).1]⟩
  linarith

theorem topGtMatrix (x : L2F L) (a : ℝ) : IioCond ⊤ (fun S => cPair (ofLatEl S) x) a (x.step a) :=
  ⟨trivial, fun S _ => (sLeStep_2 x a S).1⟩

theorem matBd113 (S : L) (x : L2F L) : cPair (ofLatEl S) x ≤ radius x * √(val S) := by
  have := matTop S ⊥ x
  rw [matEqZero16, sub_zero, RLat.supInfCommEq, RLat.subE3 bot_le, CRL.val_bot, sub_zero] at this
  exact (le_abs_self _).trans this

/-- 由双向不等式得到IsL2Fil的比较关系。 -/
theorem readGt2 {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ} (hR : 0 ≤ R) :
    IsL2Fil fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ → L, t = fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := ⟨_, rfl⟩
  have low : ∀ a ≤ -R, t a = ⊤ := fun a ha => by simp [ht, ha]
  have high : ∀ a > R, t a = ⊥ := fun a ha => by simp [ht, ha.not_ge, show ¬a ≤ -R by linarith]
  have mid : ∀ a, -R < a → a ≤ R → t a = s a := fun a h₁ h₂ => by simp [ht, h₁.not_ge, h₂]
  have hAddEqZero : Antitone t := fun a b hab => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [low a h₁]; exact le_top
    rcases le_or_gt b R with h₂ | h₂
    · rw [mid a h₁ (hab.trans h₂), mid b (h₁.trans_le hab) h₂]; exact anti hab
    · rw [high b h₂]; exact bot_le
  rw [← ht]
  refine ⟨hAddEqZero, fun a => le_antisymm (le_iInf₂ fun b hb => hAddEqZero (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (intOnGtIoi hAddEqZero low high).1, (intOnGtIoi hAddEqZero low high).2⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · rw [low a h₁]; exact le_top
  rcases le_or_gt a R with h₂ | h₂
  · rw [mid a h₁ h₂, left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨c, hc, hca⟩ := exists_between (max_lt h₁ hb)
    exact iInf₂_le_of_le c hca ((mid c ((le_max_left _ _).trans_lt hc) (hca.le.trans h₂)).trans_le
      (anti ((le_max_right _ _).trans hc.le)))
  · obtain ⟨c, hc, hca⟩ := exists_between h₂
    exact iInf₂_le_of_le c hca ((high c hc).trans_le bot_le)

section Cut
variable {s : ℝ → L} (hd : SublatticeBotMemTopMemIioData P d) (anti : Antitone s) (max : ∀ a, IioCond P d a (s a)) {R : ℝ} {x : L2F L}
  (hx : LowS x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

/-- 逐步推得 cPair (ofLatEl (s a)) x ≤ d (s a) 等条件。 -/
theorem matrixBound_129 {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    cPair (ofLatEl (s a)) x ≤ d (s a) ∧ cPair (ofLatEl (s a)) x - cPair (ofLatEl ⊤) x ≤ d (s a) - d ⊤ := by
  have statement_eq_proof_type : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → ∫ b in u..v, val (x.step b) = ∫ b in u..v, val (s b) :=
    fun u v hu huv hvAux => by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      exact setIntegral_congr_fun measurableSet_Ioc fun b hb => by rw [mid b (hu.trans_lt hb.1) (hb.2.trans hvAux)]
  constructor
  · have e₁ := mulEqIntegral_3 anti max h₂
    have e₂ := mulEqIntegral_3 x.anti (topGtMatrix x) h₂
    have h₃ := (max R).2 ⊥ hd.bot_mem
    have h₄ : cPair (ofLatEl (s R)) x ≤ R * val (s R) := by
      refine (matBd49 _ (y := const R) fun b => ?_).trans_eq (by rw [matE, matEqMul, matIdEq])
      rcases le_or_gt b R with h | h
      · rw [constEqTop2 h]; exact le_top
      · rw [hx.high b h]; exact bot_le
    rw [statement_eq_proof_type a R h₁.le h₂ le_rfl, mid a h₁ h₂, mid R (h₁.trans_le h₂) le_rfl] at e₂
    rw [hd.bot, CRL.val_bot] at h₃
    linarith
  · have e₁ := mulEqIntegral_3 anti max h₁.le
    have e₂ := mulEqIntegral_3 x.anti (topGtMatrix x) h₁.le
    rw [statement_eq_proof_type (-R) a le_rfl h₁.le h₂, mid a h₁ h₂, hx.low _ le_rfl] at e₂
    linarith [(max (-R)).2 ⊤ hd.top_mem]

/-- 逐步推得 radius x ≤ |B|。 -/
theorem memStepLe (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) : radius x ≤ |B| := by
  have mem : ∀ a, x.step a ∈ P := fun a => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hx.low a h₁]; exact hd.top_mem
    rcases le_or_gt a R with h₂ | h₂
    · rw [mid a h₁ h₂]; exact (max a).1
    · rw [hx.high a h₂]; exact hd.bot_mem
  have pos : ∀ a > 0, cPair (ofLatEl (x.step a)) x ≤ d (x.step a) := fun a ha => by
    rcases le_or_gt a R with h | h
    · rw [mid a (by linarith) h]; exact (matrixBound_129 hd anti max hx mid (by linarith) h).1
    · rw [hx.high a h, matEqZero16, hd.bot]
  have neg : ∀ a ≤ 0, cPair (ofLatEl (x.step a)) x - cPair (ofLatEl ⊤) x ≤ d (x.step a) - d ⊤ := fun a ha => by
    rcases le_or_gt a (-R) with h | h
    · rw [hx.low a h, sub_self, sub_self]
    · rw [mid a h (by linarith)]; exact (matrixBound_129 hd anti max hx mid h (by linarith)).2
  have key : ∀ δ (hδ : 0 < δ), cPair (x.discretize δ 0 hδ) x ≤ B * radius (x.discretize δ 0 hδ) := fun δ hδ => by
    rw [degTopGt]
    refine (degEqPairEqLe (matEqZero16 x) hd.bot (hx.rangeInlBound_2 hδ) (fun a ha => pos _ ?_)
      fun a ha => neg _ ?_).trans (hB _ (hx.rangeInlBound_2 hδ) fun a => mem _)
    · have : 0 < ⌈(a - 0) / δ⌉ := Int.ceil_pos.2 (by rw [sub_zero]; positivity)
      rw [zero_add]; positivity
    · have : ⌈(a - 0) / δ⌉ ≤ 0 := Int.ceil_nonpos.2 (by rw [sub_zero]; exact div_nonpos_of_nonpos_of_nonneg ha hδ.le)
      rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
  have lim : Tendsto (fun n : ℕ => x.discretize (1 / (n + 1)) 0 Nat.one_div_pos_of_nat) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (distLeMul _ x)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const √(totalRank L)
  have sq : cPair x x ≤ B * radius x := le_of_tendsto_of_tendsto'
    (((contGtMat.comp (Continuous.prodMk_left x)).tendsto x).comp lim) ((lim.dist tendsto_const_nhds).const_mul B)
    fun n => key _ _
  rw [matEqPow] at sq
  nlinarith [le_abs_self B, valNN x, abs_nonneg B]
end Cut

/-- 逐步推得积的等式。 -/
theorem integrableOnGtIoi_10 {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → L2F L} (hx : ∀ n, radius (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧ IntegrableOn (fun a => a * (totalRank L - val (s a))) (Iio 0) := by
  have ev : ∀ a, ∀ᶠ n in atTop, (x n).step a = s a := fun a => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
    exact mid n a (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
  have measGt : ∀ t : ℝ → L, Antitone t → Measurable fun a => val (t a) := fun t ht =>
    Antitone.measurable fun a b h => strictMonotoneLe (ht h)
  have eNNRealLeB : ∀ (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ), (∀ n, Measurable (F n)) → Measurable G → (∀ a > 0, 0 ≤ G a) →
      (∀ a, ∀ᶠ n in atTop, F n a = G a) →
      (∀ n, ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a) ≤ ENNReal.ofReal (radius (x n) ^ 2)) → IntegrableOn G (Ioi 0) :=
    fun F G hF hG pos ev bound => by
      refine ⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi pos)).2 (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C ^ 2)))⟩
      calc ∫⁻ a in Ioi 0, ENNReal.ofReal (G a) = ∫⁻ a in Ioi 0, liminf (fun n => ENNReal.ofReal (F n a)) atTop :=
            lintegral_congr fun a => ((tendsto_const_nhds.congr' ((ev a).mono fun n hn => by rw [hn])).liminf_eq).symm
        _ ≤ liminf (fun n => ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a)) atTop :=
            lintegral_liminf_le fun n => (hF n).ennreal_ofReal
        _ ≤ ENNReal.ofReal (C ^ 2) := liminf_le_of_frequently_le' (.of_forall fun n => (bound n).trans
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (valNN _) (hx n) 2)))
  refine ⟨eNNRealLeB (fun n a => a * val ((x n).step a)) _ (fun n => measurable_id.mul (measGt _ (x n).anti))
    (measurable_id.mul (measGt _ anti)) (fun a ha => mul_nonneg ha.le (padicNonneg _))
    (fun a => (ev a).mono fun n hn => by rw [hn]) fun n => ioiLeReal _, ?_⟩
  have neg := eNNRealLeB (fun n a => a * (totalRank L - val ((x n).step (-a)))) (fun a => a * (totalRank L - val (s (-a))))
    (fun n => measurable_id.mul (((measGt _ (x n).anti).comp measurable_neg).const_sub _))
    (measurable_id.mul (((measGt _ anti).comp measurable_neg).const_sub _))
    (fun a ha => mul_nonneg ha.le (sub_nonneg.2 (leTopNonnegLe _)))
    (fun a => (ev (-a)).mono fun n hn => by rw [hn]) fun n => ioiLeReal2 _
  rw [← neg_zero] at neg
  simpa using neg.comp_neg_Iio.neg

section Max
variable (hd : SublatticeBotMemTopMemIioData P d) {h : L2F L} (max : ∀ a, IioCond P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

/-- 分情况证明 d S ≤ cPair (ofLatEl S) h。 -/
theorem matrixBound_172 {S : L} (hS : S ∈ P) : d S ≤ cPair (ofLatEl S) h := by
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.inf_mem hS (max b).1
  have anti : Antitone fun b => val (S ⊓ h.step b) := fun a b e => strictMonotoneLe (inf_le_inf_left S (h.anti e))
  have botBotGt : ∀ x y, x ≤ y → y * val (S ⊓ h.step y) - d (S ⊓ h.step y) - (x * val (S ⊓ h.step x) - d (S ⊓ h.step x)) ≤
      (y - x) * val (S ⊓ h.step x) := fun x y hxy => by
    have h₁ := hd.sup _ (mem x) _ (max y).1
    have h₂ := (max y).2 _ (P.sup_mem (mem x) (max y).1)
    have h₃ := RLat.val_sup_add_val_inf (S ⊓ h.step x) (h.step y)
    rw [inf_assoc, inf_eq_right.2 (h.anti hxy)] at h₁ h₃
    rw [eq_sub_of_add_eq h₃] at h₂
    linarith
  have bound : ∀ n : ℕ, d S ≤ |B| * √(val (h.step n)) +
      ∫ b in (-n : ℝ)..n, (val (S ⊓ h.step b) - if b ≤ 0 then val S else 0) := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h₁ := subLeIntegral (V := fun b => b * val (S ⊓ h.step b) - d (S ⊓ h.step b)) anti
      (show (-n : ℝ) ≤ n by linarith) botBotGt
    have h₂ := hd.sup _ hS _ (max (-n)).1
    have h₃ := (max (-n)).2 _ (P.sup_mem hS (max (-n)).1)
    have h₄ : d (S ⊓ h.step n) ≤ |B| * √(val (h.step n)) := (hB _ (mem n)).trans (mul_le_mul (le_abs_self B)
      (Real.sqrt_le_sqrt (strictMonotoneLe inf_le_right)) (Real.sqrt_nonneg _) (abs_nonneg B))
    have h₅ := mul_nonneg hn (padicNonneg (S ⊓ h.step n))
    have hAddEqZero : Antitone fun b : ℝ => if b ≤ 0 then val S else 0 := fun a b e => by
      dsimp only
      split_ifs with hb ha ha
      exacts [le_rfl, absurd (e.trans hb) ha, padicNonneg S, le_rfl]
    have h₆ : ∫ b in (-n : ℝ)..n, (if b ≤ 0 then val S else 0) = n * val S := by
      have e : (fun b : ℝ => if b ≤ 0 then val S else 0) = (Iic 0).indicator fun _ => val S := by
        ext b; simp [indicator]
      rw [intervalIntegral.integral_of_le (by linarith), e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        min_eq_right hn, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [eq_sub_of_add_eq (RLat.val_sup_add_val_inf S (h.step (-n)))] at h₃
    rw [intervalIntegral.integral_sub anti.intervalIntegrable hAddEqZero.intervalIntegrable, h₆]
    linarith
  have lim := (((tendstoGtStep6 h).sqrt).const_mul |B|).add (intervalIntegral_tendsto_integral
    (intgGtStep S h) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    tendsto_natCast_atTop_atTop)
  rw [Real.sqrt_zero, mul_zero, zero_add, ← stepE3] at lim
  exact ge_of_tendsto' lim bound

omit hB in
theorem matrixLeStep_4 (a : ℝ) : cPair (ofLatEl (h.step a)) h ≤ d (h.step a) := by
  have lim := (((tendstoGtStep6 h).sqrt).const_mul (radius h)).const_add (d (h.step a))
  rw [Real.sqrt_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn
  have e₁ := mulEqIntegral_3 h.anti max hn
  have e₂ := mulEqIntegral_3 h.anti (topGtMatrix h) hn
  have h₃ := (max n).2 ⊥ hd.bot_mem
  have h₄ := matBd113 (h.step n) h
  have h₅ := mul_nonneg (n.cast_nonneg (α := ℝ)) (padicNonneg (h.step n))
  rw [hd.bot, CRL.val_bot] at h₃
  linarith
end Max

theorem mulBoundAux_101 (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have := hB (ofLatEl S) (rangeStep_5 S) fun a => by rw [stepEqBot2]; split_ifs <;> assumption
  rwa [stepIocEq h0, ← Real.sqrt_sq (valNN _), pow5] at this

/-- 选取 h 使 (∀ S ∈ P, d S ≤ cPair (ofLatEl S) h)。 -/
theorem SublatticeBotMemTopMemIioData.filterEqLim (hd : SublatticeBotMemTopMemIioData P d) {B : ℝ}
    (hB : ∀ y : L2F L, (range y.step).Finite → (∀ a, y.step a ∈ P) → integratedDeg d y ≤ B * radius y) :
    ∃ h : L2F L, (∀ S ∈ P, d S ≤ cPair (ofLatEl S) h) ∧ (∀ a, h.step a ∈ P ∧ d (h.step a) = cPair (ofLatEl (h.step a)) h) ∧
      radius h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.evalEqTotalDeg
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  let x : ℕ → L2F L := fun n => .ofIsFil _ (readGt2 anti left (pos n).le)
  have exComputableCase : ∀ n, LowS (x n) (n + 1) := fun n => ⟨fun a ha => ite_eq_left ha, fun a ha =>
    (ite_eq_right (by linarith [pos n])).trans (ite_eq_right ha.not_ge)⟩
  have mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a := fun n a h₁ h₂ =>
    (ite_eq_right h₁.not_ge).trans (ite_eq_left h₂)
  have norm : ∀ n, radius (x n) ≤ |B| := fun n => memStepLe hd anti max (exComputableCase n) (mid n) (pos n) hB
  have int := integrableOnGtIoi_10 anti norm mid
  let h : L2F L := ⟨s, anti, left, top, bot, int.1, int.2⟩
  have le : ∀ S ∈ P, d S ≤ cPair (ofLatEl S) h := fun S hS =>
    matrixBound_172 (h := h) hd max (fun _ => mulBoundAux_101 hd.bot hd.bot_mem hd.top_mem hB) hS
  refine ⟨h, le, fun a => ⟨(max a).1, (le _ (max a).1).antisymm (matrixLeStep_4 (h := h) hd max a)⟩, ?_⟩
  have cut : ∀ n : ℕ, h.truncate (n + 1 : ℕ) = x n := fun n => by
    refine L2F.ext (funext fun a => ?_)
    rw [stepE, NNReal.coe_natCast, Nat.cast_succ]
  have lim := ((tendstoGtDist2 h).comp (tendsto_add_atTop_nat 1)).add_const |B|
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun n => ?_
  rw [Function.comp_apply, cut]
  exact (dist_triangle h (x n) 0).trans (add_le_add le_rfl (norm n))

end ValBotLiminfLe
end APF
end
end

/- P.M42501 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u

namespace L2F
variable {L : Type*} [CRL L]
open RMA
private theorem DegBot.degBoundAux_8 {deg : L → EReal} (hd : DegBot deg) : ∃ P : Sublattice L, (∀ S, S ∈ P ↔ deg S ≠ ⊥) ∧
    ∀ a ∈ P, ∀ b ∈ P, (deg a).toReal + (deg b).toReal ≤ (deg (a ⊔ b)).toReal + (deg (a ⊓ b)).toReal := by
  have fin : ∀ a b, deg a ≠ ⊥ → deg b ≠ ⊥ → deg (a ⊔ b) ≠ ⊥ ∧ deg (a ⊓ b) ≠ ⊥ := fun a b ha hb =>
    EReal.add_ne_bot_iff.1 (ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (hd.sup a b))
  refine ⟨⟨{S | deg S ≠ ⊥}, fun a ha b hb => (fin a b ha hb).1, fun a ha b hb => (fin a b ha hb).2⟩,
    fun _ => .rfl, fun a ha b hb => ?_⟩
  have := hd.sup a b
  rw [← EReal.coe_toReal (hd.ne_top a) ha, ← EReal.coe_toReal (hd.ne_top b) hb,
    ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).1, ← EReal.coe_toReal (hd.ne_top _) (fin a b ha hb).2] at this
  exact_mod_cast this
private theorem DegBot.eLeDeg {deg : L → EReal} (hd : DegBot deg) {T : L} {c : ℝ}
    (h : ∀ ε > 0, ∃ S, RLat.rkDist S T < ε ∧ ((c - ε : ℝ) : EReal) < deg S) : (c : EReal) ≤ deg T := by
  let _ := RLat.metSpace (L := L)
  by_contra! lt
  obtain ⟨c', h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.1 lt
  obtain ⟨δ, hδ, opTgt⟩ := Metric.eventually_nhds_iff.1 (hd.existsIdealWellFoundedGt T c' h₁)
  obtain ⟨S, h₃, h₄⟩ := h (min δ (c - c')) (lt_min hδ (sub_pos.2 (EReal.coe_lt_coe_iff.1 h₂)))
  have := EReal.coe_lt_coe_iff.1 (h₄.trans (opTgt (h₃.trans_le (min_le_left _ _))))
  linarith [min_le_right δ (c - c')]
/-- 选取 h 使 DegMat deg h。 -/
theorem DegBot.degBoundAux_10 {deg : L → EReal} (hd : DegBot deg) (B : ℝ) (hB : ∀ x : L2F L, (Set.range x.step).Finite →
    (∀ a, deg (x.step a) ≠ ⊥) → integratedDeg (fun S => (deg S).toReal) x ≤ B * radius x) :
    ∃ h : L2F L, DegMat deg h ∧ radius h ≤ |B| := by
  obtain ⟨P, mem, sup⟩ := hd.degBoundAux_8
  have coe : ∀ S ∈ P, ((deg S).toReal : EReal) = deg S := fun S hS => EReal.coe_toReal (hd.ne_top S) ((mem S).1 hS)
  have hB' : ∀ x : L2F L, (Set.range x.step).Finite → (∀ a, x.step a ∈ P) →
      integratedDeg (fun S => (deg S).toReal) x ≤ B * radius x := fun x hx hx' => hB x hx fun a => (mem _).1 (hx' a)
  have bot : ⊥ ∈ P := (mem _).2 (by simp [hd.bot])
  have top : ⊤ ∈ P := (mem _).2 hd.top
  have h0 : (deg ⊥).toReal = 0 := by simp [hd.bot]
  have real : ValBotLiminfLe.SublatticeBotMemTopMemIioData P fun S => (deg S).toReal := by
    refine ⟨bot, top, h0, sup, fun T c opTgt => ?_, |B| * √(totalRank L), fun S hS => ?_⟩
    · have le : (c : EReal) ≤ deg T := hd.eLeDeg fun ε hε =>
        let ⟨S, hS, h₁, h₂⟩ := opTgt ε hε
        ⟨S, h₁, (EReal.coe_lt_coe_iff.2 h₂).trans_eq (coe S hS)⟩
      have hT : T ∈ P := (mem T).2 (ne_bot_of_le_ne_bot (EReal.coe_ne_bot c) le)
      exact ⟨hT, EReal.coe_le_coe_iff.1 (le.trans_eq (coe T hT).symm)⟩
    · exact (ValBotLiminfLe.mulBoundAux_101 h0 bot top hB' hS).trans (mul_le_mul (le_abs_self B)
        (Real.sqrt_le_sqrt (leTopNonnegLe S)) (Real.sqrt_nonneg _) (abs_nonneg B))
  obtain ⟨h, le, eq, norm⟩ := real.filterEqLim hB'
  refine ⟨h, ⟨fun S => ?_, fun a => by rw [← (eq a).2, coe _ (eq a).1]⟩, norm⟩
  rcases eq_or_ne (deg S) ⊥ with e | e
  · rw [e]; exact bot_le
  · exact (coe S ((mem S).2 e)).ge.trans (EReal.coe_le_coe_iff.2 (le S ((mem S).2 e)))
private theorem eRealEqSum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∑ i ∈ s, (f i : EReal) = (∑ i ∈ s, f i : ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, EReal.coe_add]
/-- 选取 h 使 DegMat deg h。 -/
theorem degBoundAux_10 (deg : L → EReal) (h0 : deg ⊥ = 0) (h1 : deg ⊤ ≠ ⊥) (hT : ∀ a, deg a ≠ ⊤)
    (sup : ∀ a b, deg a + deg b ≤ deg (a ⊔ b) + deg (a ⊓ b))
    (existsIdealWellFoundedGt : @UpperSemicontinuous L _ (RLat.metSpace (L := L)).toUniformSpace.toTopologicalSpace _ deg)
    (B : ℝ) (hB : ∀ (n : ℕ) (S : Fin n → L) (w : Fin n → ℝ≥0) (c : ℝ≥0) (x : L2F L), Antitone S →
      (∀ z, cPair z x = ∑ i, w i * cPair z (ofLatEl (S i)) - c * z.mom1) →
      ∑ i, ((w i : ℝ) : EReal) * deg (S i) - ((c : ℝ) : EReal) * deg ⊤ ≤ (B * radius x : ℝ)) :
    ∃ h : L2F L, DegMat deg h := by
  refine (DegBot.degBoundAux_10 ⟨h0, h1, hT, sup, existsIdealWellFoundedGt⟩ B fun x fin hx => ?_).imp fun _ => And.left
  obtain ⟨n, β, hβ, top, chain⟩ := strictEqStep fin
  let w : Fin (n + 1) → ℝ≥0 := Fin.cons (β 0).toNNReal fun i => (β i.succ - β i.castSucc).toNNReal
  have sum : ∀ f : L → ℝ, f ⊥ = 0 →
      integratedDeg f x = ∑ i, w i * f (x.step (β i)) - (-β 0).toNNReal * f ⊤ := fun f hf => by
    rw [ValBotLiminfLe.succEq_4 hβ top chain fin hf, Fin.sum_univ_succ, top]
    simp only [w, Fin.cons_zero, Fin.cons_succ, Real.coe_toNNReal',
      fun i : Fin n => max_eq_left (sub_nonneg.2 (hβ i.castSucc_lt_succ).le)]
    linear_combination -f ⊤ * max_zero_sub_max_neg_zero_eq_self (β 0)
  have key := hB (n + 1) (fun i => x.step (β i)) w (-β 0).toNNReal x (x.anti.comp_monotone hβ.monotone) fun z => by
    rw [matE, degTopGt, sum _ (ValBotLiminfLe.matEqZero16 z), top3]
    simp only [matE z]
  rw [sum _ (by simp [h0]), ← EReal.coe_le_coe_iff]
  refine le_of_eq_of_le ?_ key
  rw [EReal.coe_sub, ← eRealEqSum, EReal.coe_mul, EReal.coe_toReal (hT _) h1]
  exact congrArg (· - _) (Finset.sum_congr rfl fun i _ => by rw [EReal.coe_mul, EReal.coe_toReal (hT _) (hx _)])
variable {deg totalDegreeLeMul : L → EReal} {h h' : L2F L}
end L2F

end APF
end
end

/- P.M84332 -/
section

end

/- P.M91773 -/
section

end

/- P.M75980 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0

namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
end Ring
namespace Frobenius
variable (Λ : Frobenius K)
@[simp] theorem ackMembershipEqOne (f : ℕ) : (ackMem K).Q f = 1 := by simp [Q, ackMem]
end Frobenius

end BinFm
end APF
end
end

/- P.M86677 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
end Ring
namespace Frobenius
variable (Λ : Frobenius K)
@[simp] theorem ackMembershipEqS (f : ℕ) (s : OnePoint K) : (ackMem K).down f s = s := by
  cases s with
  | infty => rfl
  | coe a => exact congrArg _ (Function.iterate_fixed rfl f)
end Frobenius
end BinFm
end APF
end
end

/- P.M38925 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}

namespace SatF
variable (𝔟 : SatF M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem matrixEq_317 {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.intSubr g z = cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z := by
  have hz : z.LowS (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.step47 hg hz, L2F.stepE3, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [stepA5, 𝔟.add212 hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.arCoordEq hg,
      ite_eq_right ha.1.not_ge]
    simp [FMS.subCardEq]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, CRL.val_bot, sub_zero]

end SatF

end BinFm
end APF
end
end

/- P.M75561 -/
section
open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
namespace BinFm
variable {K : Type} [Field K] {M : FMS.{0} K}

section PadicPure
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 lim3 : SatF M) (c c' : SaturatedFil M)
theorem SaturatedFil.stepHpEq {p p' : K × K} (hp : p ≠ 0) (hp' : p' ≠ 0) : (c.fiber p).rankMes = (c.fiber p').rankMes :=
  L2F.mesIciEq _ fun a => (L2F.rankstep _ a).trans (((c.step a).tendstoUniqueEq hp').trans ((c.step a).tendstoUniqueEq hp).symm)
include hg
theorem SatF.matrixEq_154 {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥) :
    𝔟.intSubr g z = cPair (L2F.ofLatEl (𝔟.fiber (oneMat g))) z := by
  have rk : FMS.rank (𝔟.fiber (oneMat g)) = 𝔟.rank := 𝔟.tendstoUniqueEq fun h => hg (by
    rw [oneMat, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have mvPPoly4 := 𝔟.matrixEq_317 hg (z := z.shift (-a))
    (fun b hb => top_le_iff.1 (h₀ ▸ z.anti (by linarith))) fun b hb => h₁ _ (by linarith)
  rw [𝔟.natAbsEqAdd2 hg, L2F.matE26, L2F.matIdEq, FMS.subCardEq, rk] at mvPPoly4
  exact add_right_cancel mvPPoly4
end PadicPure
end BinFm
end APF
end
end

/- P.M87291 -/
section
open scoped BigOperators
noncomputable section
namespace APF.PPM.WittGeo.EvalQ
open FMS SMS Matrix

variable {K : Type} [Field K] {ι : Type} [Fintype ι]

structure IsFrame (b : Submodule K (ι → K)) {r : ℕ} (t : Matrix ι (Fin r) K) (s : Matrix (Fin r) ι K) : Prop where
  left_inv : s * t = 1
  wMembership_3 : ∀ j, (fun i => t i j) ∈ b
  fix : ∀ v ∈ b, t *ᵥ s *ᵥ v = v

theorem existsMatrixFinrank_2 (b : Submodule K (ι → K)) :
    ∃ (t : Matrix ι (Fin (Module.finrank K b)) K) (s : Matrix (Fin (Module.finrank K b)) ι K), IsFrame b t s := by
  classical
  let e := (Module.finBasis K b).equivFun.symm
  let T : (Fin (Module.finrank K b) → K) →ₗ[K] (ι → K) := b.subtype ∘ₗ e.toLinearMap
  obtain ⟨S, hS⟩ := T.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (b.subtype_injective.comp e.injective))
  refine ⟨LinearMap.toMatrix' T, LinearMap.toMatrix' S, ?_, fun j => ?_, fun v hvAux => ?_⟩
  · rw [← LinearMap.toMatrix'_comp, hS, LinearMap.toMatrix'_id]
  · exact (e (Pi.single j 1)).2
  · obtain ⟨c, rfl⟩ : ∃ c, T c = v := ⟨e.symm ⟨v, hvAux⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    rw [LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← LinearMap.comp_apply S, hS, LinearMap.id_apply]

section Action
variable {W : Type} [AddCommGroup W] [Module K W] {κ : Type}

theorem arithmeticActionEq_27 (t : Matrix κ ι K) (v : ι → K) (w : W) : arAct W t (fun i => v i • w) = fun k => (t *ᵥ v) k • w := by
  funext k
  simp [arEqSum, mulVec, dotProduct, Finset.sum_smul, mul_smul]

theorem arithmeticActionEqSum_5 (t : Matrix κ ι K) (y : ι → W) : arAct W t y = ∑ j, fun k => t k j • y j := by
  funext k
  simp [arEqSum]

theorem arithmeticActionEq_85 (l : Module.Dual K W) (t : Matrix κ ι K) (x : ι → W) :
    (fun k => l (arAct W t x k)) = t *ᵥ fun i => l (x i) := by
  funext k
  simp [arEqSum, mulVec, dotProduct]
end Action

variable {M : FMS.{0} K} {b : Submodule K (ι → K)} {r : ℕ} {t : Matrix ι (Fin r) K} {s : Matrix (Fin r) ι K}

abbrev submodPowerSeries (b : Submodule K (ι → K)) (U : M.Sub Unit) : Submodule K (ι → M.toSMS.W) :=
  Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSMS.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w}

theorem subSmulMemMem {κ : Type} [Fintype κ] {U : M.Sub Unit} (v : κ → K) {w : M.toSMS.W}
    (hw : (fun _ : Unit => w) ∈ U.1) : (fun i => v i • w) ∈ (U.pow κ).1 :=
  Sub.evalSm3.2 fun i => U.1.smul_mem (v i) hw

theorem IsFrame.leAntisymmSubmodEq (h : IsFrame b t s) (U : M.Sub Unit) : ((U.pow (Fin r)).map t).1 = submodPowerSeries b U := by
  refine le_antisymm ?_ (Submodule.span_le.2 ?_)
  · rintro _ ⟨y, hy, rfl⟩
    rw [arithmeticActionEqSum_5]
    exact Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨_, h.wMembership_3 j, y j, Sub.evalSm3.1 hy j, rfl⟩
  · rintro _ ⟨v, hvAux, w, hw, rfl⟩
    exact ⟨_, subSmulMemMem (s *ᵥ v) hw, by rw [arithmeticActionEq_27, h.fix v hvAux]⟩

theorem IsFrame.subEqMul_2 (h : IsFrame b t s) (U : M.Sub Unit) : rank ((U.pow (Fin r)).map t : M.Sub ι) = r * rank U := by
  have ker : (Sub.comap t ⊥ : M.Sub (Fin r)) = ⊥ := bot_unique fun y hy => by
    have e : arAct M.toSMS.W t y = 0 := hy
    have := congrArg (arAct M.toSMS.W s) e
    rwa [arAct4, h.left_inv, arEqEval, map_zero] at this
  have := rankMapKer t (U.pow (Fin r))
  rw [ker, inf_bot_eq, FMS.rank_bot, add_zero, subEqCard2, Fintype.card_fin] at this
  exact this.symm

/-- 逐点验证x的等价条件。 -/
theorem dualIff_2 {U : M.Sub Unit} {x : ι → M.toSMS.W} :
    x ∈ submodPowerSeries b U ↔ x ∈ (U.pow ι).1 ∧ ∀ l : Module.Dual K M.toSMS.W, (fun i => l (x i)) ∈ b := by
  obtain ⟨t, s, h⟩ := existsMatrixFinrank_2 b
  rw [← h.leAntisymmSubmodEq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨Sub.arMemLe t U ⟨y, hy, rfl⟩, fun l => ?_⟩
    have e : (t *ᵥ fun j => l (y j)) = ∑ j, l (y j) • fun i => t i j := by
      funext i
      simp [mulVec, dotProduct, mul_comm]
    rw [arithmeticActionEq_85, e]
    exact b.sum_mem fun j _ => b.smul_mem _ (h.wMembership_3 j)
  · rintro ⟨hx, hl⟩
    refine ⟨arAct _ s x, Sub.arMemLe s U ⟨x, hx, rfl⟩, funext fun i => ?_⟩
    refine Module.eval_apply_injective K (LinearMap.ext fun l => ?_)
    have e := arithmeticActionEq_85 l t (arAct _ s x)
    rw [arithmeticActionEq_85 l s, h.fix _ (hl l)] at e
    exact congrFun e i

end APF.PPM.WittGeo.EvalQ
end
end

/- P.M32817 -/
section
open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace APF.PPM.WittGeo
open FMS SMS

variable {K : Type} [Field K] {M : FMS.{0} K}

namespace SASupp
variable {ι : Type} (G : SASupp M ι)
theorem univEqTop : G.midFldGt Set.univ = ⊤ := by rw [midFldGt, univEqOne2, Sub.aId4]
end SASupp

section monotoneL
variable {ι : Type} [Fintype ι]
theorem subEqEval (b : Submodule K (ι → K)) (U : M.Sub Unit) : ∃ S : M.Sub ι,
    S.1 = Submodule.span K {x | ∃ v ∈ b, ∃ w : M.toSMS.W, (fun _ : Unit => w) ∈ U.1 ∧ x = fun i => v i • w} :=
  let ⟨_, _, h⟩ := EvalQ.existsMatrixFinrank_2 b
  ⟨_, h.leAntisymmSubmodEq U⟩
def single2 (b : Submodule K (ι → K)) (U : M.Sub Unit) : M.Sub ι := (subEqEval b U).choose
private theorem singleEqEq_11 (b : Submodule K (ι → K)) (U : M.Sub Unit) : (single2 b U).1 = EvalQ.submodPowerSeries b U :=
  (subEqEval b U).choose_spec
theorem singleEqIffScalarColumnImage {b : Submodule K (ι → K)} {U : M.Sub Unit} {S : M.Sub ι} :
    single2 b U ≤ S ↔ ∀ v ∈ b, U.colImage v ≤ S := by
  rw [Sub.iffIffConst, singleEqEq_11, Submodule.span_le]
  exact ⟨fun h v hvAux x hx => h ⟨v, hvAux, Sub.scalarImIff.1 hx⟩, fun h x ⟨v, hvAux, hx⟩ => h v hvAux (Sub.scalarImIff.2 hx)⟩
theorem singleEqEq_5 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : single2 (b ⊔ b') U = single2 b U ⊔ single2 b' U := by
  refine le_antisymm (singleEqIffScalarColumnImage.2 fun v hvAux x hx => ?_) (sup_le
    (singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_left hvAux))
    (singleEqIffScalarColumnImage.2 fun v hvAux => singleEqIffScalarColumnImage.1 le_rfl v (Submodule.mem_sup_right hvAux)))
  obtain ⟨c, hc, c', hc', rfl⟩ := Submodule.mem_sup.1 hvAux
  obtain ⟨w, hw, rfl⟩ := Sub.scalarImIff.1 hx
  exact Submodule.mem_sup.2 ⟨_, singleEqIffScalarColumnImage.1 le_rfl c hc (Sub.scalarImIff.2 ⟨w, hw, rfl⟩),
    _, singleEqIffScalarColumnImage.1 le_rfl c' hc' (Sub.scalarImIff.2 ⟨w, hw, rfl⟩), funext fun i => (add_smul _ _ _).symm⟩
theorem singleEqEq_3 (b b' : Submodule K (ι → K)) (U : M.Sub Unit) : single2 (b ⊓ b') U = single2 b U ⊓ single2 b' U :=
  Sub.ext fun x => by
    simp only [Sub.subMatEq, Submodule.mem_inf, singleEqEq_11, EvalQ.dualIff_2, forall_and]
    exact and_and_left
theorem singleEqRk (b : Submodule K (ι → K)) (U : M.Sub Unit) : rank (single2 b U) = Module.finrank K b * rank U := by
  obtain ⟨t, s, h⟩ := EvalQ.existsMatrixFinrank_2 b
  rw [← h.subEqMul_2 U]
  exact congrArg rank (Subtype.ext ((singleEqEq_11 b U).trans (h.leAntisymmSubmodEq U).symm))
end monotoneL

section Matrix2g
variable {κ : Type} [Fintype κ] {A B : M.Sub κ}
end Matrix2g

end APF.PPM.WittGeo
end
end

/- P.M93406 -/
section
open Filter Topology
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T : CSys} {ι κ : Type} [Fintype ι] [Fintype κ] {S S' X Y : T.toSMS.Sub ι} {n : T.toSMS.Sub Unit}

theorem valueNonneg_80 {φ : ℝ} (h : T.scale φ T.o ≤ T.scale (-φ) T.o) : 0 ≤ φ := by
  have := (T.toLatSys.strictGtInt Unit).monotone
    (show (⟨_, hSTendstoMem φ smsSubMem2⟩ : T.L Unit) ≤ ⟨_, hSTendstoMem (-φ) smsSubMem2⟩ from h)
  simp only [intE6 _ smsSubMem2, Fintype.card_unit, Nat.cast_one] at this
  linarith

theorem relLeENNReal_6 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') {φ : ℝ} (hφ : 0 ≤ φ)
    (hn : T.scale φ T.o ≤ n) : T.rel (T.scale (-φ) S') (n.pow ι) ≤
      ENNReal.ofReal (2 * φ * (T.locRank S' - T.locRank S)) + T.rel (T.scale (-φ) S) (n.pow ι) := by
  have ho : T.scale φ (T.o.pow ι) ≤ n.pow ι := by
    rw [univSupEq _ (T.L_le_C _ smsSubMem2)]
    exact relLe hn
  refine (T.relBd2 _ (T.scale (-φ) S ⊔ n.pow ι) _).trans (add_le_add ?_ (T.relE _ _).le)
  have hw := hS'.relLeReal2 hS (by positivity : 0 ≤ 2 * φ)
  rw [inf_eq_right.2 h, subA, ← relEqReal (-φ) hS'.1 ((T.C ι).sup_mem hS.1 (T.scaleC _ _ hSSIdMem)),
    supMemHSEq _ hS.1 (T.scaleC _ _ hSSIdMem), ← CSys.singleEqMul _ _ hSSIdMem, show -φ + 2 * φ = φ by ring] at hw
  exact (T.relBd _ (sup_le_sup_left ho _)).trans hw

end APF.ZeroNeTopSupMem
end
end

/- P.M88024 -/
section
open MeasureTheory Filter Topology Set
open scoped ENNReal
noncomputable section
namespace APF.ZeroNeTopSupMem
open SMS SMS.Sub CSys
variable {T : CSys} {n : T.toSMS.Sub Unit}

variable {A A' B B' : T.toSMS.Sub Unit}

/-- 给出 dist x x' ^ 2 的上界。 -/
theorem oneLeCard (x x' : T.toLatSys.X) {φ : ℝ} (h₁ : T.scale φ T.o ≤ x.pt.1) (h₂ : x.pt.1 ≤ T.scale (-φ) T.o)
    (h₁' : T.scale φ T.o ≤ x'.pt.1) (h₂' : x'.pt.1 ≤ T.scale (-φ) T.o) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) := by
  have hφ := valueNonneg_80 (h₁.trans h₂)
  set c := (T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal with hc
  have hpos : ∀ r, 0 ≤ drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r := fun r =>
    (add_nonneg) (dropNonneg _ _ r) (dropNonneg _ _ r)
  have hle : ∫ r in Ioi (0 : ℝ), (drop x.pt.1 x'.pt.1 r + drop x'.pt.1 x.pt.1 r) ≤
      ∫ r in Ioi (0 : ℝ), (Iic (2 * φ)).indicator (fun _ => c) r := by
    refine integral_mono_of_nonneg (.of_forall hpos) ?_ ?_
    · rw [integrable_indicator_iff measurableSet_Iic, IntegrableOn, Measure.restrict_restrict measurableSet_Iic,
        Iic_inter_Ioi]
      exact integrableOn_const measure_Ioc_lt_top.ne
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun r hr => ?_)
      by_cases hr' : r ≤ 2 * φ
      · rw [indicator_of_mem (mem_Iic.2 hr'), hc, ← dropEqRel x'.pt.2, ← dropEqRel x.pt.2]
        exact add_le_add (antitoneDrop x.pt.2 x'.pt.2 (le_of_lt hr)) (antitoneDrop x'.pt.2 x.pt.2 (le_of_lt hr))
      · have rA3 : φ + φ ≤ r := by linarith [not_le.1 hr']
        simp only [indicator_of_notMem  (show r ∉ Iic (2 * φ) from hr'), dropEqZero x'.pt.2 h₂ h₁' rA3,
          dropEqZero x.pt.2 h₂' h₁         rA3, add_zero, le_refl]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
    setIntegral_const, Real.volume_real_Ioc_of_le (by positivity), smul_eq_mul] at hle
  rw [dist11, Real.sq_sqrt (mul_nonneg zero_le_two (integral_nonneg hpos))]
  linarith

end APF.ZeroNeTopSupMem
end
end

/- P.M58991 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0 ZeroNeTopSupMem
namespace CSys
variable (T : CSys) {ι κ : Type} [Fintype ι] [Fintype κ]

variable {T} {S S' : T.toSMS.Sub ι} {n n' : T.toSMS.Sub Unit}

theorem subLeMul_2 (hS : T.IsPure S) (hS' : T.IsPure S') (h : S ≤ S') (hn : n ∈ T.L Unit) {φ : ℝ}
    (hb : T.BddDegA n φ) : |T.limTop2 S' n - T.limTop2 S n| ≤ φ * (T.locRank S' - T.locRank S) := by
  have hφ := valueNonneg_80 (hb.1.trans hb.2)
  have h₁ : (T.rel (T.scale (-φ) S) (n.pow ι)).toReal ≤ (T.rel (T.scale (-φ) S') (n.pow ι)).toReal :=
    ENNReal.toReal_mono (relNe14 hS' hn _) (T.relBd3 ((monotoneA _ hS.1 hS'.1).2 h) _)
  have h₂ := ENNReal.toReal_le_add (relLeENNReal_6 hS hS' h hφ hb.1) ENNReal.ofReal_ne_top
    (relNe14 hS hn _)
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sub_nonneg.2 (hSLe hS' h)))] at h₂
  rw [comapNeE hS hn hb.2, comapNeE hS' hn hb.2, comapNeEqRel3 hS hn, comapNeEqRel3 hS' hn, abs_le]
  constructor <;> linarith

theorem distLeRel (x x' : T.toLatSys.X) {φ : ℝ} (h : T.BddDegA x.pt.1 φ) (h' : T.BddDegA x'.pt.1 φ) :
    dist x x' ^ 2 ≤ 4 * φ * ((T.rel x.pt.1 x'.pt.1).toReal + (T.rel x'.pt.1 x.pt.1).toReal) :=
  oneLeCard x x' h.1 h.2 h'.1 h'.2

end CSys
end APF
end
end

/- P.M21712 -/
section
open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
open RMA CAT0
universe u

namespace CSys

namespace Action
variable {T : CSys} {Γ : Type} [Group Γ] (a : T.Action Γ) {ι κ : Type} [Fintype ι] [Fintype κ]
  {S S' : T.Sub ι}
theorem existsToFunInvFun : ∃ mv : Γ →* (T.X ≃ᵢ T.X), ∀ g n, mv g n = a.shiftBdSubty g n := by
  let e : Γ → (T.X ≃ᵢ T.X) := fun g =>
    { toFun := a.shiftBdSubty g
      invFun := a.shiftBdSubty g⁻¹
      left_inv := fun n => by rw [← mul475, inv_mul_cancel, nE21]
      right_inv := fun n => by rw [← mul475, mul_inv_cancel, nE21]
      isometry_toFun := a.iso3 g }
  exact ⟨MonoidHom.mk' e fun g h => IsometryEquiv.ext (a.mul475 g h), fun _ _ => rfl⟩
end Action

end CSys

end APF
end
end

/- P.M98024 -/
section

end

/- P.M34333 -/
section

end

/- P.M21827 -/
section
noncomputable section
namespace APF.PPM.WCP.FinsuppWt
open MvPolynomial

variable {σ τ : Type} {f : σ → τ} {e : σ → ℕ}

variable (f e) in
theorem inj8 (hf : Function.Injective f) (he : ∀ v, e v ≠ 0) : Function.Injective (up f e) := by
  intro a b h
  ext v
  have := DFunLike.congr_fun h (f v)
  rw [mul229 hf, mul229 hf] at this
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (he v)) this

variable {K : Type} [CommRing K]

end APF.PPM.WCP.FinsuppWt
end
end
