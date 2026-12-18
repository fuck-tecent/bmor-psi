import Mathlib

/-! 以并与交的秩差定义距离，研究子模的直和、矩阵作用和有向上确界。
Project 11, Apache 2.0. Adapted for 4.36. Alpöge, anonymous collaborator and Claude. Readable edition by Andrew V. Sutherland. -/
/-- 保留投影的依赖参数类型。 -/
private abbrev projectionType1 {T:Sort*} (_:T) := T

/- P.M01175 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 格上严格保序的实值秩，满足并交加法公式和有界单调列极限条件。 -/
class RLat (L:Type*) [Lattice L] where
  val:L → ℝ
  val_sup_add_val_inf: ∀ a b, val (a ⊔ b)+val (a ⊓ b) = val a+val b
  strict:StrictMono val
  up: ∀ a:ℕ → L, Monotone a → BddAbove (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
  down: ∀ a:ℕ → L, Antitone a → BddBelow (Set.range fun n => val (a n)) →
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => val (a n)) atTop (𝓝 (val b))
export RLat (val)
namespace RLat
variable {L:Type*} [Lattice L] [RLat L]
/-- 取rel为val a-val (a⊓b) -/
def rel (a b:L):ℝ := val a-val (a ⊓ b)
/-- 并的秩减去交的秩，度量两个格元的差异。 -/
def rkDist (a b:L):ℝ := val (a ⊔ b)-val (a ⊓ b)
end RLat
/-- 底元秩为零的完备秩格。 -/
class CRL (L:Type*) extends CompleteLattice L, RLat L where
  val_bot:val (⊥ : L) = 0
/-- 取totalRank为val (⊤:L) -/
def totalRank (L:Type*) [CRL L]:ℝ := val (⊤ : L)
/-- ShiftLat含秩及平移 -/
class ShiftLat (L:Type*) [Lattice L] extends RLat L where
  rank:ℝ
  shift:ℝ → L ≃o L
  shift_add: ∀ s t a, shift (s+t) a = shift s (shift t a)
  val_shift: ∀ s a, val (shift s a) = val a+s*rank
  base:L
  val_base:val base = 0
  base_le_shift: ∀ s, 0 ≤ s → base ≤ shift s base
end APF
end
end

/- P.M54777 -/
section
namespace APF.LatInfComm
variable {L α β:Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
  {x:α → L} {y:β → L}
/-- 取distBd6为x p.1⊓y p.2 -/
def distBd6 (x:α → L) (y:β → L) (p:α × β):L := x p.1 ⊓ y p.2
omit [OrderBot L] [IsModularLattice L] in
/-- 比较distBd6在q和p处 -/
theorem distBdBd5 (hx:Antitone x) (hy:Antitone y) {p q:α × β} (h₁:p.1 ≤ q.1) (h₂:p.2 ≤ q.2) :
    distBd6 x y q ≤ distBd6 x y p := inf_le_inf (hx h₁) (hy h₂)
open Classical in
/-- 用像定义inlLeDist -/
noncomputable def inlLeDist (a:α) (s:Finset (α × β)):Finset (α × β) := s.image fun p => (max p.1 a, p.2)
/-- 分情形时用上确界控制交 -/
theorem supBd2 (hx:Antitone x) (hy:Antitone y) (s:Finset (α × β)) (a:α) :
    s.sup (distBd6 x y) ⊓ x a ≤ (inlLeDist a s).sup (distBd6 x y) := by
  classical
  set R := (inlLeDist a s).sup (distBd6 x y)
  have hR: ∀ p ∈ s, distBd6 x y (max p.1 a, p.2) ≤ R := fun p hp => Finset.le_sup (Finset.mem_image_of_mem _ hp)
  have hlowAux: ∀ p ∈ s, a ≤ p.1 → distBd6 x y p ≤ R := fun p hp h => by
    have := hR p hp
    rwa [max_eq_left h] at this
  have hRLeA:R ≤ x a := Finset.sup_le fun q hq => by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hq
    exact inf_le_of_left_le (hx (le_max_right ..))
  rcases (s.filter fun p => p.1 < a).eq_empty_or_nonempty with h | h
  · exact inf_le_of_left_le (Finset.sup_le fun p hp => hlowAux p hp (not_lt.1 (Finset.filter_eq_empty_iff.1 h hp)))
  obtain ⟨p₀, hp₀, hminAux⟩ := Finset.exists_min_image _ Prod.snd h
  rw [Finset.mem_filter] at hp₀
  have hs:s.sup (distBd6 x y) ≤ R ⊔ y p₀.2 := Finset.sup_le fun p hp => by
    rcases le_or_gt a p.1 with h | h
    · exact le_sup_of_le_left (hlowAux p hp h)
    · exact le_sup_of_le_right (inf_le_of_right_le (hy (hminAux p (Finset.mem_filter.2 ⟨hp, h⟩))))
  calc s.sup (distBd6 x y) ⊓ x a ≤ (R ⊔ y p₀.2) ⊓ x a := inf_le_inf_right _ hs
    _ = R ⊔ y p₀.2 ⊓ x a := sup_inf_assoc_of_le _ hRLeA
    _ ≤ R := sup_le le_rfl <| le_trans (by rw [max_eq_right hp₀.2.le, inf_comm]; rfl) (hR p₀ hp₀.1)
/-- 用z控制交 -/
def CardBd (x:α → L) (y:β → L) (z:L) (n:ℕ):Prop :=
  ∀ s t:Finset (α × β), s.card+t.card ≤ n → (∀ p ∈ s, ∀ q ∈ t, distBd6 x y p ⊓ distBd6 x y q ≤ z) →
    s.sup (distBd6 x y) ⊓ t.sup (distBd6 x y) ≤ z
variable {z:L} {n:ℕ}
omit [LinearOrder α] [LinearOrder β] in
/-- 用z控制交 -/
theorem supLeZ (ih:CardBd x y z n) {s t:Finset (α × β)} (hn:s.card+t.card ≤ n+1)
    (H: ∀ p ∈ s, ∀ q ∈ t, distBd6 x y p ⊓ distBd6 x y q ≤ z) {u v:α × β} (hu:u ∈ s) (hvAux:v ∈ t)
    (huv:distBd6 x y v ≤ distBd6 x y u):s.sup (distBd6 x y) ⊓ t.sup (distBd6 x y) ≤ z := by
  classical
  have hcard := Finset.card_erase_add_one hvAux
  rw [← Finset.insert_erase hvAux, Finset.sup_insert, inf_comm, sup_inf_assoc_of_le _ (huv.trans (Finset.le_sup hu)),
    inf_comm]
  exact sup_le ((le_inf huv le_rfl).trans (H u hu v hvAux))
    (ih s _ (by omega) fun p hp q hq => H p hp q (Finset.mem_of_mem_erase hq))
/-- 分情形时用z控制交 -/
theorem supLeZ2 (hx:Antitone x) (hy:Antitone y) (ih:CardBd x y z n) {s t:Finset (α × β)}
    (hn:s.card+t.card ≤ n+1) (H: ∀ p ∈ s, ∀ q ∈ t, distBd6 x y p ⊓ distBd6 x y q ≤ z) {u v:α × β}
    (hu:u ∈ s) (hvAux:v ∈ t) (huv:u.1 ≤ v.1) (hminAux: ∀ q ∈ t, v.1 ≤ q.1) :
    s.sup (distBd6 x y) ⊓ t.sup (distBd6 x y) ≤ z := by
  classical
  have ht:t.sup (distBd6 x y) ≤ x v.1 := Finset.sup_le fun q hq => inf_le_of_left_le (hx (hminAux q hq))
  have hSupE:s.sup (distBd6 x y) ⊓ t.sup (distBd6 x y) ≤ (inlLeDist v.1 s).sup (distBd6 x y) ⊓ t.sup (distBd6 x y) :=
    le_inf ((inf_le_inf_left _ ht).trans (supBd2 hx hy s v.1)) inf_le_right
  have hcard:(inlLeDist v.1 s).card ≤ s.card := Finset.card_image_le
  have H': ∀ p ∈ inlLeDist v.1 s, ∀ q ∈ t, distBd6 x y p ⊓ distBd6 x y q ≤ z := fun p' hp' q hq => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hp'
    exact (inf_le_inf_right _ (inf_le_inf_right _ (hx (le_max_left ..)))).trans (H p hp q hq)
  have hu':(v.1, u.2) ∈ inlLeDist v.1 s := Finset.mem_image.2 ⟨u, hu, by rw [max_eq_right huv]⟩
  refine hSupE.trans ?_
  rcases le_total u.2 v.2 with h | h
  · exact supLeZ ih (by omega) H' hu' hvAux (distBdBd5 hx hy le_rfl h)
  · rw [inf_comm]
    exact supLeZ ih (by omega) (fun q hq p hp => (inf_comm ..).le.trans (H' p hp q hq)) hvAux hu'
      (distBdBd5 hx hy le_rfl h)
/-- 对n归纳得CardBd x y z n -/
theorem cardEqZeroCard (hx:Antitone x) (hy:Antitone y) (z:L) (n:ℕ):CardBd x y z n := by
  induction n with
  | zero =>
    intro s t hn _
    rw [Finset.card_eq_zero.1 (show s.card = 0 by omega), Finset.sup_empty, bot_inf_eq]
    exact bot_le
  | succ n ih =>
    intro s t hn H
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simp
    obtain ⟨u, hu, hExMinIm4⟩ := s.exists_min_image Prod.fst hs
    obtain ⟨v, hvAux, hTrivSqZeroExt_5⟩ := t.exists_min_image Prod.fst ht
    rcases le_total u.1 v.1 with h | h
    · exact supLeZ2 hx hy ih hn H hu hvAux h hTrivSqZeroExt_5
    · rw [inf_comm]
      exact supLeZ2 hx hy ih (by omega) (fun q hq p hp => (inf_comm ..).le.trans (H p hp q hq)) hvAux hu h hExMinIm4
omit [OrderBot L] [IsModularLattice L] in
/-- 由map_sup推得distBdEqMax -/
theorem distBdEqMax (hx:Antitone x) (hy:Antitone y) (p q:α × β) :
    distBd6 x y p ⊓ distBd6 x y q = x (max p.1 q.1) ⊓ y (max p.2 q.2) := by
  rw [hx.map_sup, hy.map_sup, distBd6, distBd6, inf_inf_inf_comm]
/-- 由distBdEqMax推得sup12 -/
theorem sup12 (hx:Antitone x) (hy:Antitone y) (s t:Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := by
  simp only [← distBdEqMax hx hy]
  refine le_antisymm (cardEqZeroCard hx hy _ _ s t le_rfl fun p hp q hq => ?_) (Finset.sup_le fun q hq => ?_)
  · exact Finset.le_sup (f := fun q:(α × β) × α × β => distBd6 x y q.1 ⊓ distBd6 x y q.2)
      (Finset.mk_mem_product hp hq)
  · rw [Finset.mem_product] at hq
    exact inf_le_inf (Finset.le_sup (f := distBd6 x y) hq.1) (Finset.le_sup (f := distBd6 x y) hq.2)
end APF.LatInfComm
end

/- P.M49428 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace RLat
variable {L:Type*} [Lattice L] [RLat L]
/-- 线性组合得IsModularLattice L -/
theorem isModularLat:IsModularLattice L := ⟨fun {x} y {z} h => by
  have l:x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := val_sup_add_val_inf (x ⊔ y) z
  have e₂ := val_sup_add_val_inf y z
  have e₃ := val_sup_add_val_inf x (y ⊓ z)
  have e₄ := val_sup_add_val_inf x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
/-- 赋予L模律 -/
instance (priority := 100) priorityIsLat:IsModularLattice L := isModularLat
/-- 比较val在a和b处 -/
theorem strictMonotoneLe {a b:L} (h:a ≤ b):val a ≤ val b := strict.monotone h
/-- 子模系中有a=b -/
theorem aEqB3 {a b:L} (h:a ≤ b) (h':val b ≤ val a):a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
/-- 子模系中有0≤rel a b -/
theorem relNonneg (a b:L):0 ≤ rel a b := sub_nonneg.2 (strictMonotoneLe inf_le_left)
/-- 改写得rel a b=val (a⊔b)-val b -/
theorem relEqSub2 (a b:L):rel a b = val (a ⊔ b)-val b := by rw [rel]; linarith [val_sup_add_val_inf a b]
/-- 改写得rel a b=0 -/
theorem relEqZero {a b:L} (h:a ≤ b):rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
/-- 子模系中有a≤b -/
theorem aLeB {a b:L} (h:rel a b ≤ 0):a ≤ b :=
  inf_eq_left.1 (aEqB3 inf_le_left (sub_nonpos.1 h))
/-- 改写得rel a b≤rel a' b -/
theorem relBd3 {a a':L} (h:a ≤ a') (b:L):rel a b ≤ rel a' b := by
  rw [relEqSub2, relEqSub2]; exact sub_le_sub_right (strictMonotoneLe (sup_le_sup_right h b)) _
/-- 比较rel在b'和b处 -/
theorem relBd (a:L) {b b':L} (h:b ≤ b'):rel a b' ≤ rel a b :=
  sub_le_sub_left (strictMonotoneLe (inf_le_inf_left a h)) _
/-- 推出rel (a⊓c) (b⊓c)≤rel a b -/
theorem relBd7 (a b c:L):rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := relBd3 (inf_le_left:a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
/-- 推出rel (a⊔c) (b⊔c)≤rel a b -/
theorem relLeReal (a b c:L):rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := relBd a (le_sup_left:b ≤ b ⊔ c)
  rwa [relEqSub2, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← relEqSub2] at this
/-- 化简得rel a c≤rel a b+rel b c -/
theorem relBd2 (a b c:L):rel a c ≤ rel a b+rel b c := by
  have h₁ := relBd7 b c a
  have h₂ := strictMonotoneLe (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
/-- 改写证证rel对并次可加 -/
theorem relBd13 (a a' b:L):rel (a ⊔ a') b ≤ rel a b+rel a' b := by
  have h := relBd2 (a ⊔ a') (b ⊔ a') b
  have h₁ := relLeReal a b a'
  have h₂ := relLeReal a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
/-- 改写证证rel对交次可加 -/
theorem relBd14 (a b b':L):rel a (b ⊓ b') ≤ rel a b+rel a b' := by
  have h := relBd2 a (a ⊓ b') (b ⊓ b')
  have h₁ := relBd7 a b b'
  have h₂ := relBd7 a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
/-- 改写得rkDist a b=rel a b+rel b a -/
theorem rel2 (a b:L):rkDist a b = rel a b+rel b a := by
  rw [relEqSub2 a b, rel, rkDist, inf_comm b a]; ring
/-- 子模系中有0≤rkDist a b -/
theorem valNonneg8 (a b:L):0 ≤ rkDist a b := sub_nonneg.2 (strictMonotoneLe inf_le_sup)
/-- 改写得rkDist a b=val b-val a -/
theorem subE3 {a b:L} (h:a ≤ b):rkDist a b = val b-val a := by rw [rkDist, sup_eq_right.2 h, inf_eq_left.2 h]
/-- 改写得val a-val b=rel a b-rel b a -/
theorem subEqRel (a b:L):val a-val b = rel a b-rel b a := by rw [rel, rel, inf_comm]; ring
/-- 改写得|val a-val b|≤rkDist a b -/
theorem subBd (a b:L): |val a-val b| ≤ rkDist a b := by
  rw [rel2, subEqRel, abs_le]; constructor <;> linarith [relNonneg a b, relNonneg b a]
/-- 用rkDist a b控制rkDist -/
theorem relLeAddLe2 (a b c:L):rkDist (a ⊔ c) (b ⊔ c) ≤ rkDist a b := by
  rw [rel2, rel2]; exact add_le_add (relLeReal ..) (relLeReal ..)
/-- 用rkDist a b控制rkDist -/
theorem relLeAddLe (a b c:L):rkDist (a ⊓ c) (b ⊓ c) ≤ rkDist a b := by
  rw [rel2, rel2]; exact add_le_add (relBd7 ..) (relBd7 ..)
/-- 改写得rel (f a) (f b)≤rel a b -/
theorem relBd5 {L':Type*} [Lattice L'] [RLat L'] {f:L → L'} (hf:Monotone f)
    (hvAux: ∀ a, val (f a) = val a) (a b:L):rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, hvAux, ← hvAux (a ⊓ b)]; exact sub_le_sub_left (strictMonotoneLe (hf.map_inf_le a b)) _
/-- 推出rkDist (f a) (f b)≤rkDist a b -/
theorem subBd4 {L':Type*} [Lattice L'] [RLat L'] {f:L → L'} (hf:Monotone f)
    (hvAux: ∀ a, val (f a) = val a) (a b:L):rkDist (f a) (f b) ≤ rkDist a b := by
  rw [rel2, rel2]; exact add_le_add (relBd5 hf hvAux a b) (relBd5 hf hvAux b a)
/-- 化简得rkDist a a=0 -/
theorem valEqZero30 (a:L):rkDist a a = 0 := by simp [rkDist]
/-- 改写证rkDist的对称性 -/
theorem supInfCommEq (a b:L):rkDist a b = rkDist b a := by rw [rkDist, rkDist, sup_comm, inf_comm]
/-- 用和控制rkDist a c -/
theorem relBd4 (a b c:L):rkDist a c ≤ rkDist a b+rkDist b c := by
  simp only [rel2]; linarith [relBd2 a b c, relBd2 c b a]
/-- 线性组合证双向比较得a=b -/
theorem aEqB5 {a b:L} (h:rkDist a b = 0):a = b := by
  rw [rel2] at h
  exact le_antisymm (aLeB (by linarith [relNonneg b a])) (aLeB (by linarith [relNonneg a b]))
/-- 用距离定义metSpace -/
abbrev metSpace:MetricSpace L where
  dist := rkDist
  dist_self := valEqZero30
  dist_comm := supInfCommEq
  dist_triangle := relBd4
  eq_of_dist_eq_zero := aEqB5
/-- 改写得rel a b=val a-val b -/
private theorem relEqSub4 {a b:L} (h:b ≤ a):rel a b = val a-val b := by rw [rel, inf_eq_right.2 h]
/-- 线性组合得rel a b≤rkDist a b -/
private theorem relBound_10P1800 (a b:L):rel a b ≤ rkDist a b := by linarith [rel2 a b, relNonneg b a]
/-- 选取取值相容的上确界 -/
private theorem exIsLUB5 {s:Set L} (hs:DirectedOn (· ≤ ·) s) (ne:s.Nonempty)
    (hb:BddAbove (val '' s)): ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a hasAux hau using hus
  obtain rfl:u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc: ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, hasAux 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', heAux, h₁, h₂⟩ := hs e he _ (hasAux (n+1))
      exact ⟨e', heAux, (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM: ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (strictMonotoneLe hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab: ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have hbMAux:val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => strictMonotoneLe (hab n))
  have h0:Tendsto (fun n => M-val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => aLeB (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => aLeB (ge_of_tendsto' h0 fun n => ?_)⟩, hbMAux ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (hasAux n)
    calc rel x b ≤ rel e (a n) := (relBd x (hab n)).trans (relBd3 h₁ _)
      _ ≤ M-val (a n) := (relEqSub4 h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (relBd b (hy (hasAux n))).trans (by rw [relEqSub4 (hab n), hbMAux])
/-- 选取取值相容的上确界 -/
private theorem isLUBLeAdd (u:ℕ → L) {ε:ℝ} (hε:0 ≤ ε)
    (h: ∀ k, rel (u (k+1)) (u k) ≤ ε*(1/2)^k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0)+2*ε := by
  have hc: ∀ k, val (partialSups u k) ≤ val (u 0)+2*ε-2*ε*(1/2)^k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (relBd (u (k+1)) (le_partialSups u k)).trans (h k)
      rw [relEqSub2, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have hubAux:val (u 0)+2*ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, hvAux⟩ := exIsLUB5 (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, hubAux⟩
  refine ⟨b, ?_, hvAux.2 hubAux⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
/-- 选取x满足Tendsto -/
private theorem tendstoGtTop106 (u:ℕ → L) (h: ∀ N n m, N ≤ n → N ≤ m → rkDist (u n) (u m) < (1/2)^N) :
    ∃ x, Tendsto (fun n => rkDist (u n) x) atTop (𝓝 0) := by
  have hb: ∀ n, ∃ b, IsLUB (Set.range fun k => u (n+k)) b ∧ val b ≤ val (u n)+2*(1/2)^n := fun n =>
    isLUBLeAdd _ (by positivity) fun k =>
      (relBound_10P1800 ..).trans ((h (n+k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb hvAux using hb
  have hubAux: ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti:Antitone b := antitone_nat_of_succ_le fun n => (hb (n+1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k+1, congrArg u (by omega)⟩
  have bdd:BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0)-1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((subBd (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [strictMonotoneLe (hubAux n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0:Tendsto (fun n:ℕ => 2*(1/2:ℝ)^n+(val (b n)-val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => valNonneg8 ..) (fun n => ?_) h0⟩
  have h₁ := relBd4 (u n) (b n) x
  rw [subE3 (hubAux n), supInfCommEq (b n), subE3 (hx n)] at h₁
  linarith [hvAux n]
/-- 构造isAdicIdeal3的见证 -/
theorem isAdicIdeal3: @CompleteSpace L (metSpace (L := L)).toUniformSpace := by
  let := metSpace (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1/2)^n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := tendstoGtTop106 u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
/-- 选取取值相容的上确界 -/
theorem exIsLUB {s:Set L} (hs:DirectedOn (· ≤ ·) s) (ne:s.Nonempty) (hb:BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := exIsLUB5 hs ne hb
/-- 用差定义evalE3 -/
private abbrev evalE3:RLat Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  val_sup_add_val_inf a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [val_sup_add_val_inf (OrderDual.ofDual a) (OrderDual.ofDual b)]
  strict _ _ h := neg_lt_neg (strict (L := L) h)
  up a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := down (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => neg_le.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
  down a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := up (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => le_neg.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
/-- 选取取值相容的下确界 -/
theorem exIsGLB {s:Set L} (hs:DirectedOn (· ≥ ·) s) (ne:s.Nonempty) (hb:BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, hvAux⟩ := @exIsLUB Lᵒᵈ _ evalE3 s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => strictMonotoneLe (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (hvAux.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
/-- 选取b满足Tendsto -/
theorem exLimSig (a:ℕ → L) (h: ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, rkDist (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => rkDist (a n) b) atTop (𝓝 0) := by
  let := metSpace (L := L)
  have := isAdicIdeal3 (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
/-- 由单调性得x≤y -/
theorem xLeY2 {α:Type*} {l:Filter α} [l.NeBot] {a b:α → L} {x y:L}
    (ha:Tendsto (fun i => rkDist (a i) x) l (𝓝 0)) (hb:Tendsto (fun i => rkDist (b i) y) l (𝓝 0))
    (h: ∀ᶠ i in l, a i ≤ b i):x ≤ y := by
  refine aLeB (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := relBd2 x (a i) y
  have h₂ := (relBd3 hi y).trans (relBound_10P1800 ..)
  linarith [relBound_10P1800 x (a i), supInfCommEq x (a i)]
/-- 由单调性得∃b,IsLUB s b -/
theorem exIsLUB2 [BoundedOrder L] (s:Set L): ∃ b, IsLUB s b := by
  have mono:Monotone fun t:Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := exIsLUB mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => strictMonotoneLe le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
/-- 选取b使IsGLB s b -/
theorem exIsGLB2 [BoundedOrder L] (s:Set L): ∃ b, IsGLB s b :=
  @exIsLUB2 Lᵒᵈ _ evalE3 _ s
/-- 取可任意逼近的元素 -/
def isAlgIsRing (s:Set L):Set L := {a | ∀ ε > 0, ∃ b ∈ s, rkDist a b < ε}
/-- 改写得s⊆isAlgIsRing s -/
theorem sInc2 (s:Set L):s ⊆ isAlgIsRing s := fun a ha ε hε => ⟨a, ha, by rwa [valEqZero30]⟩
/-- 合并嵌套的isAlgIsRing -/
theorem sAntisymmEq (s:Set L):isAlgIsRing (isAlgIsRing s) = isAlgIsRing s := by
  refine (sInc2 _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [relBd4 a b c]⟩
/-- 改写得SupClosed (isAlgIsRing s) -/
theorem supCl {s:Set L} (h:SupClosed s):SupClosed (isAlgIsRing s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := relLeAddLe2 b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [relBd4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), relLeAddLe2 a a' b]
/-- 改写得InfClosed (isAlgIsRing s) -/
theorem infCl {s:Set L} (h:InfClosed s):InfClosed (isAlgIsRing s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := relLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [relBd4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), relLeAddLe a a' b]
end RLat
namespace CRL
/-- 选取上下确界补全格结构 -/
abbrev sSupInf (L:Type*) [i:Lattice L] [j:BoundedOrder L] [v:RLat L] (h:val (⊥ : L) = 0) :
    CRL L where
  __ := i
  __ := j
  sSup s := (RLat.exIsLUB2 s).choose
  sInf s := (RLat.exIsGLB2 s).choose
  isLUB_sSup s := (RLat.exIsLUB2 s).choose_spec
  isGLB_sInf s := (RLat.exIsGLB2 s).choose_spec
  toRLat := v
  val_bot := h
variable {L:Type*} [CRL L]
/-- 子模系中有0≤val a -/
theorem padicNonneg (a:L):0 ≤ val a := val_bot (L := L) ▸ RLat.strictMonotoneLe bot_le
/-- 推出val a≤totalRank L -/
theorem leTopNonnegLe (a:L):val a ≤ totalRank L := RLat.strictMonotoneLe le_top
/-- 子模系中有0≤totalRank L -/
theorem ordNonneg:0 ≤ totalRank L := padicNonneg ⊤
/-- 改写得a=⊥ -/
theorem aEqBot {a:L} (h:val a ≤ 0):a = ⊥ := (RLat.aEqB3 bot_le (by rwa [val_bot])).symm
/-- 子模系中有a=⊤ -/
theorem aEqTop {a:L} (h:totalRank L ≤ val a):a = ⊤ := RLat.aEqB3 le_top h
section Directed
variable {ι:Type*} [Nonempty ι] {a:ι → L}
/-- 改写证Set.range为上确界 -/
theorem isLUBGt (h:Directed (· ≤ ·) a):IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hvAux⟩ := RLat.exIsLUB h.directedOn_range (Set.range_nonempty a)
    ⟨totalRank L, Set.forall_mem_image.2 fun x _ => leTopNonnegLe x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at hvAux
/-- 改写证Set.range为下确界 -/
theorem isGLBGt (h:Directed (· ≥ ·) a):IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hvAux⟩ := RLat.exIsGLB h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => padicNonneg x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at hvAux
omit [Nonempty ι] in
/-- 按定义证多项式估算得r≤0 -/
private theorem rNonpos2 {g:ι → ℝ} (hg:IsGLB (Set.range g) 0) {r C:ℝ} (h: ∀ i, r ≤ C*g i) :
    r ≤ 0 := by
  have hC:0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
/-- 推出f (⨆ i,a i)=⨆ i,f (a i) -/
private theorem isLUBGtIsGLBEq {L':Type*} [CRL L'] {f:L → L'} (hf:Monotone f) {C:ℝ}
    (hvAux: ∀ x y, y ≤ x → val (f x)-val (f y) ≤ C*(val x-val y)) (h:Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := isLUBGt h
  have hg:IsGLB (Set.range fun i => val (⨆ i, a i)-val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (RLat.aEqB3 hf.le_map_iSup (sub_nonpos.1 (rNonpos2 hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (RLat.strictMonotoneLe (le_iSup (fun i => f (a i)) i)) _).trans (hvAux _ _ (le_iSup a i))
/-- 推出f (⨅ i,a i)=⨅ i,f (a i) -/
private theorem isGLBGtIsGLBEq {L':Type*} [CRL L'] {f:L → L'} (hf:Monotone f) {C:ℝ}
    (hvAux: ∀ x y, y ≤ x → val (f x)-val (f y) ≤ C*(val x-val y)) (h:Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := isGLBGt h
  have hg:IsGLB (Set.range fun i => val (a i)-val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine RLat.aEqB3 hf.map_iInf_le (sub_nonpos.1 (rNonpos2 hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (RLat.strictMonotoneLe (iInf_le (fun i => f (a i)) i)) _).trans (hvAux _ _ (iInf_le a i))
/-- 改写得b⊓⨆ i,a i=⨆ i,b⊓a i -/
theorem infLeInfLeftBdEq (h:Directed (· ≤ ·) a) (b:L):b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine isLUBGtIsGLBEq (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := RLat.relBd7 x y b
  rw [RLat.relEqSub4 (inf_le_inf_right b hxy), RLat.relEqSub4 hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
/-- 改写得b⊔⨅ i,a i=⨅ i,b⊔a i -/
theorem supLeSupLeftSupLeSupRightEq (h:Directed (· ≥ ·) a) (b:L):b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine isGLBGtIsGLBEq (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := RLat.relLeReal x y b
  rw [RLat.relEqSub4 (sup_le_sup_right hxy b), RLat.relEqSub4 hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
/-- 推出f (⨆ i,a i)=⨆ i,f (a i) -/
theorem monotoneDirectedEq {L':Type*} [CRL L'] {f:L → L'} (hf:Monotone f) {C:ℝ}
    (hvAux: ∀ x y, y ≤ x → val (f x)-val (f y) ≤ C*(val x-val y)) (h:Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := isLUBGtIsGLBEq hf hvAux h
/-- 推出f (⨅ i,a i)=⨅ i,f (a i) -/
theorem directedSupEq {L':Type*} [CRL L'] {f:L → L'} (hf:Monotone f) {C:ℝ}
    (hvAux: ∀ x y, y ≤ x → val (f x)-val (f y) ≤ C*(val x-val y)) (h:Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := isGLBGtIsGLBEq hf hvAux h
end Directed
/-- 证明取值收敛到上确界处 -/
theorem tendstoGtTop7 {ι:Type*} [SemilatticeSup ι] [Nonempty ι] {a:ι → L} (h:Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => RLat.strictMonotoneLe (h hij)) (isLUBGt h.directed_le)
/-- 验证tendstoGtTop6 -/
theorem tendstoGtTop6 {ι:Type*} [SemilatticeSup ι] [Nonempty ι] {a:ι → L} (h:Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => RLat.strictMonotoneLe (h hij)) (isGLBGt h.directed_ge)
/-- 选取有限集控制上确界 -/
theorem supStrictBd {ι:Type*} (a:ι → L) {ε:ℝ} (hε:0 < ε) :
    ∃ s:Finset ι, val (⨆ i, a i) < val (s.sup a)+ε := by
  have mono:Monotone fun s:Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle: ⨆ i, a i ≤ ⨆ s:Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (isLUBGt mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [RLat.strictMonotoneLe hle]⟩
/-- 选取有限集控制val -/
theorem infLtAdd {ι:Type*} (a:ι → L) {ε:ℝ} (hε:0 < ε) :
    ∃ s:Finset ι, val (s.inf a) < val (⨅ i, a i)+ε := by
  have anti:Antitone fun s:Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle: ⨅ s:Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (isGLBGt anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [RLat.strictMonotoneLe hle]⟩
/-- 选取d控制c n -/
theorem tendstoBd23 {b a:L} (c:ℕ → Set.Icc b a) (h:Monotone c) :
    ∃ d:Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1-val b) atTop (𝓝 (val d.1-val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (tendstoGtTop7 (a := fun n => (c n).1) h).sub_const _⟩
/-- 选取d控制d -/
theorem tendstoBd19 {b a:L} (c:ℕ → Set.Icc b a) (h:Antitone c) :
    ∃ d:Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1-val b) atTop (𝓝 (val d.1-val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (tendstoGtTop6 (a := fun n => (c n).1) h).sub_const _⟩
/-- 用和定义icc12 -/
abbrev icc12 (b a:L):RLat (Set.Icc b a) where
  val c := val c.1-val b
  val_sup_add_val_inf c d := by
    have := RLat.val_sup_add_val_inf c.1 d.1
    change val (c.1 ⊔ d.1)-_+(val (c.1 ⊓ d.1)-_) = _
    linarith
  strict _ _ h := sub_lt_sub_right (RLat.strict (L := L) h) _
  up c h _ := tendstoBd23 c h
  down c h _ := tendstoBd19 c h
/-- 为Set.Icc b a给出CRL -/
instance instIcc (b a:L) [Fact (b ≤ a)]:CRL (Set.Icc b a) :=
  @sSupInf (Set.Icc b a) _ _ (icc12 b a) (sub_self (val b))
/-- 按定义得val c=val c.1-val b -/
theorem subE19 {b a:L} [Fact (b ≤ a)] (c:Set.Icc b a):val c = val c.1-val b := rfl
end CRL
/-- 核验子模系中的sup -/
theorem sup5 {L α β:Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x:α → L} {y:β → L} (hx:Antitone x) (hy:Antitone y) (s t:Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := LatInfComm.sup12 hx hy s t
end APF
end
end

/- P.M64373 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- 逐坐标求和定义线性映射 -/
def arAct {R:Type} [CommRing R] (W:Type u) [AddCommGroup W] [Module R W] {ι κ:Type} [Fintype ι]
    (t:Matrix κ ι R):(ι → W) →ₗ[R] (κ → W) where
  toFun x k := ∑ i, t k i • x i
  map_add' x y := by ext k; simp [Finset.sum_add_distrib]
  map_smul' c x := by ext k; simp [Finset.smul_sum, smul_comm c]
/-- 用交定义directSum -/
def directSum {R:Type} [CommRing R] {W:Type u} [AddCommGroup W] [Module R W] {ι κ:Type}
    (A:Submodule R (ι → W)) (B:Submodule R (κ → W)):Submodule R (ι ⊕ κ → W) :=
  A.comap (LinearMap.funLeft R W Sum.inl) ⊓ B.comap (LinearMap.funLeft R W Sum.inr)
section Calculus
variable {R:Type} [CommRing R] {W:Type u} [AddCommGroup W] [Module R W] {ι κ μ ι' κ':Type}
/-- 推出arAct W t x k=∑i,t k i•x i -/
theorem arEqSum [Fintype ι] (t:Matrix κ ι R) (x:ι → W) (k:κ):arAct W t x k = ∑ i, t k i • x i := rfl
/-- 逐点，将arAct化为复合 -/
theorem arAct12 [Fintype ι] [Fintype κ] (s:Matrix μ κ R) (t:Matrix κ ι R) :
    arAct W (s*t) = arAct W s ∘ₗ arAct W t := by
  ext1 x; funext m
  simp only [arEqSum, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  exact Finset.sum_comm
/-- 改写核对arAct的等式 -/
theorem arAct4 [Fintype ι] [Fintype κ] (s:Matrix μ κ R) (t:Matrix κ ι R) (x:ι → W) :
    arAct W s (arAct W t x) = arAct W (s*t) x := by rw [arAct12]; rfl
/-- 单位元作用为恒等映射 -/
@[simp] theorem arActEqMap [Fintype ι] [DecidableEq ι]:arAct W (1:Matrix ι ι R) = LinearMap.id := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arEqSum, Matrix.one_apply]
/-- 逐点证arAct为零 -/
@[simp] theorem arEqZero2 [Fintype ι]:arAct W (0:Matrix κ ι R) = 0 := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arEqSum]
/-- 逐点证arAct保持加法 -/
theorem arAct26 [Fintype ι] (s t:Matrix κ ι R):arAct W (s+t) = arAct W s+arAct W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arEqSum, add_smul, Finset.sum_add_distrib]
/-- 逐点得arAct W (-t)=-arAct W t -/
theorem arAct28 [Fintype ι] (t:Matrix κ ι R):arAct W (-t) = -arAct W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arEqSum]
/-- 证明arAct保持减法 -/
theorem arAct110 [Fintype ι] (s t:Matrix κ ι R):arAct W (s-t) = arAct W s-arAct W t := by
  rw [sub_eq_add_neg, arAct26, arAct28, sub_eq_add_neg]
/-- 证明arAct与数乘相容 -/
theorem arAct22 [Fintype ι] (c:R) (t:Matrix κ ι R):arAct W (c • t) = c • arAct W t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arEqSum, Finset.smul_sum, mul_smul]
/-- 改写证arAct为零 -/
theorem arEqZero [Fintype ι] (x:ι → W):arAct W (0:Matrix κ ι R) x = 0 := by rw [arEqZero2]; rfl
/-- 证明arAct保持加法 -/
theorem arAct5 [Fintype ι] (s t:Matrix κ ι R) (x:ι → W):arAct W (s+t) x = arAct W s x+arAct W t x := by
  rw [arAct26]; rfl
/-- 改写得arAct W (-t) x=-arAct W t x -/
theorem arAct11 [Fintype ι] (t:Matrix κ ι R) (x:ι → W):arAct W (-t) x = -arAct W t x := by rw [arAct28]; rfl
/-- 证明arAct保持减法 -/
theorem arAct8 [Fintype ι] (s t:Matrix κ ι R) (x:ι → W):arAct W (s-t) x = arAct W s x-arAct W t x := by
  rw [arAct110]; rfl
/-- 证明arAct与数乘相容 -/
theorem actE [Fintype ι] (c:R) (t:Matrix κ ι R) (x:ι → W):arAct W (c • t) x = c • arAct W t x := by
  rw [arAct22]; rfl
/-- 按定义，将arAct值化为x -/
theorem arEqEval [Fintype ι] [DecidableEq ι] (x:ι → W):arAct W (1:Matrix ι ι R) x = x := by rw [arActEqMap]; rfl
/-- 核对arAct W (s*t) x与arAct相等 -/
theorem arActE [Fintype ι] [Fintype κ] (s:Matrix μ κ R) (t:Matrix κ ι R) (x:ι → W) :
    arAct W (s*t) x = arAct W s (arAct W t x) := (arAct4 s t x).symm
/-- 逐点，把arAct化为Sum.elim -/
theorem arEqElim [Fintype ι] (s:Matrix κ ι R) (t:Matrix κ' ι R) (x:ι → W) :
    arAct W (Matrix.fromRows s t) x = Sum.elim (arAct W s x) (arAct W t x) := by
  funext k; cases k <;> simp [arEqSum]
/-- 逐点，将arAct化为和 -/
theorem arAct6 [Fintype ι] [Fintype ι'] (s:Matrix κ ι R) (t:Matrix κ ι' R) (x:ι ⊕ ι' → W) :
    arAct W (Matrix.fromCols s t) x = arAct W s (fun i => x (.inl i))+arAct W t fun k => x (.inr k) := by
  funext k; simp [arEqSum, Fintype.sum_sum_type]
/-- 逐点，把arAct化为Sum.elim -/
theorem arEqElim2 [Fintype ι] [Fintype ι'] (a:Matrix κ ι R) (b:Matrix κ ι' R) (c:Matrix κ' ι R)
    (d:Matrix κ' ι' R) (x:ι ⊕ ι' → W):arAct W (Matrix.fromBlocks a b c d) x =
      Sum.elim (arAct W a (fun i => x (.inl i))+arAct W b fun k => x (.inr k))
        (arAct W c (fun i => x (.inl i))+arAct W d fun k => x (.inr k)) := by
  funext k; cases k <;> simp [arEqSum, Fintype.sum_sum_type]
/-- 逐点，将arAct化为复合 -/
theorem arAct18 [Fintype ι] [Fintype ι'] (t:Matrix κ ι R) (f:κ' → κ) (e:ι' ≃ ι) (x:ι' → W) :
    arAct W (t.submatrix f e) x = arAct W t (x ∘ e.symm) ∘ f := by
  funext k
  simp only [arEqSum, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv e _ _ fun i => by simp
open Classical in
/-- 按条件分段定义selA -/
def selA (R:Type) [CommRing R] (f:κ → ι):Matrix κ ι R := fun k i => if i = f k then 1 else 0
/-- 用外延性求arAct的值 -/
@[simp] theorem arEqMap2 [Fintype ι] (f:κ → ι):arAct W (selA R f) = LinearMap.funLeft R W f := by
  refine LinearMap.ext fun x => funext fun k => ?_
  rw [arEqSum, Finset.sum_eq_single (f k) (fun i _ h => by simp [selA, h]) (by simp)]
  simp [selA, LinearMap.funLeft_apply]
/-- 改写得arAct W (selA R f) x=x∘f -/
theorem arAct7 [Fintype ι] (f:κ → ι) (x:ι → W):arAct W (selA R f) x = x ∘ f := by
  rw [arEqMap2]; rfl
/-- 用外延性，将积写作selA值 -/
theorem selE [Fintype κ] (g:μ → κ) (f:κ → ι):selA R g*selA R f = selA R (f ∘ g) := by
  ext m i
  rw [Matrix.mul_apply, Finset.sum_eq_single (g m) (fun i _ h => by simp [selA, h]) (by simp)]
  simp [selA]
/-- 用外延性证selA为一 -/
theorem one6 [DecidableEq ι]:selA R (id:ι → ι) = 1 := by
  ext i j; simp [selA, Matrix.one_apply, eq_comm]
/-- 化简得(selA R f).map φ=selA S f -/
theorem mulLin2 {S:Type} [CommRing S] (φ:R →+* S) (f:κ → ι):(selA R f).map φ = selA S f := by
  ext k i; simp [selA, apply_ite φ]
/-- 按定义证属于直和的判据 -/
theorem dirIffInl3 {A:Submodule R (ι → W)} {B:Submodule R (κ → W)} {x:ι ⊕ κ → W} :
    x ∈ directSum A B ↔ (fun i => x (.inl i)) ∈ A ∧ (fun k => x (.inr k)) ∈ B := Iff.rfl
end Calculus
end APF
end
end

/- P.M52415 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
/-- SMS含W及mod -/
structure SMS (R:Type) [CommRing R]:Type (max 1 (u+1)) where
  W:Type u
  [addCommGroup:AddCommGroup W]
  [mod:Module R W]
  D: ∀ ι:Type, Set (Submodule R (ι → W))
  bot_mem: ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem: ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem: ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {A}, A ∈ D ι → A.map (arAct W t) ∈ D κ
  comap_mem: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {B}, B ∈ D κ → B.comap (arAct W t) ∈ D ι
/-- 实现projectionType1实例 -/
instance gi1821x22x0:projectionType1 @SMS.addCommGroup := @SMS.addCommGroup
/-- 为@SMS.mod给出projectionType1 -/
instance gi1821x22x1:projectionType1 @SMS.mod := @SMS.mod
namespace SMS
variable {R:Type} [CommRing R] (M:SMS.{u} R)
/-- 用外延性得⊤∈M.D ι -/
theorem cone10 (ι:Type) [Fintype ι]: ⊤ ∈ M.D ι := by
  have h := M.comap_mem (ι := ι) (κ := ι) 0 (M.bot_mem ι)
  convert h using 1
  ext x; simp [arAct, funext_iff]
/-- 推出directSum A B∈M.D (ι ⊕ κ) -/
theorem dirSubmodulesMem2 {ι κ:Type} [Fintype ι] [Fintype κ] {A B} (hA:A ∈ M.D ι) (hB:B ∈ M.D κ) :
    directSum A B ∈ M.D (ι ⊕ κ) := by
  simpa [directSum] using M.inf_mem (M.comap_mem (selA R Sum.inl) hA) (M.comap_mem (selA R Sum.inr) hB)
/-- 改写得⨅ j,A j∈M.D ι -/
theorem limInfMem {ι J:Type} [Fintype ι] [Finite J] {A:J → Submodule R (ι → M.W)} (h: ∀ j, A j ∈ M.D ι) :
    ⨅ j, A j ∈ M.D ι := by
  have := Fintype.ofFinite J
  rw [← Finset.inf_univ_eq_iInf]
  exact Finset.inf_induction (M.cone10 ι) (fun _ ha _ hb => M.inf_mem ha hb) fun j _ => h j
/-- 取满足A∈M.D ι的子型 -/
def Sub (ι:Type):Type u := {A // A ∈ M.D ι}
variable {M} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 赋予M.Sub ι格结构 -/
instance:Lattice (M.Sub ι) := Subtype.lattice (fun _ _ => M.sup_mem) (fun _ _ => M.inf_mem)
/-- 为M.Sub ι给出BoundedOrder -/
instance:BoundedOrder (M.Sub ι) where
  top := ⟨⊤, M.cone10 ι⟩
  le_top _ := (le_top:_ ≤ (⊤ : Submodule R (ι → M.W)))
  bot := ⟨⊥, M.bot_mem ι⟩
  bot_le _ := (bot_le:(⊥ : Submodule R (ι → M.W)) ≤ _)
/-- 取矩阵作用下的像 -/
def Sub.map (t:Matrix κ ι R) (A:M.Sub ι):M.Sub κ := ⟨A.1.map (arAct M.W t), M.map_mem t A.2⟩
/-- 取矩阵作用下的逆像 -/
def Sub.comap (t:Matrix κ ι R) (B:M.Sub κ):M.Sub ι := ⟨B.1.comap (arAct M.W t), M.comap_mem t B.2⟩
/-- 在子模系中构造直和 -/
def Sub.directSum (A:M.Sub ι) (B:M.Sub κ):M.Sub (ι ⊕ κ) := ⟨APF.directSum A.1 B.1, M.dirSubmodulesMem2 A.2 B.2⟩
/-- 化简证下确界属于M.D (ι×J) -/
theorem comapMem {J:Type} [Fintype J] (A:J → M.Sub ι) :
    (⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j))) ∈ M.D (ι × J) :=
  M.limInfMem fun j => by simpa using M.comap_mem (selA R fun i => (i, j)) (A j).2
/-- 取各投影逆像之交 -/
def Sub.pi {J:Type} [Fintype J] (A:J → M.Sub ι):M.Sub (ι × J) :=
  ⟨⨅ j, (A j).1.comap (LinearMap.funLeft R M.W fun i => (i, j)), comapMem A⟩
/-- 改写证下确界属于M.D ι -/
theorem comapLinMap (ι:Type) [Fintype ι] (U:M.Sub Unit) :
    (⨅ i:ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i):Submodule R (ι → M.W)) ∈ M.D ι :=
  M.limInfMem fun i => by
    have h := M.comap_mem (selA R fun _:Unit => i) U.2
    rw [arEqMap2] at h
    exact h
/-- 取各投影逆像之交 -/
def Sub.pow (ι:Type) [Fintype ι] (U:M.Sub Unit):M.Sub ι :=
  ⟨⨅ i:ι, U.1.comap (LinearMap.pi fun _ => LinearMap.proj i), comapLinMap ι U⟩
/-- 用映射定义colImage -/
def Sub.colImage (v:ι → R) (U:M.Sub Unit):M.Sub ι := U.map (Matrix.of fun i _ => v i)
/-- Hom含app及app_map -/
structure Hom (M:SMS.{u} R) (N:SMS.{u} R) where
  app: ∀ (ι:Type) [Fintype ι], BoundedLatticeHom (M.Sub ι) (N.Sub ι)
  app_map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) A, app κ (A.map t) = (app ι A).map t
  app_comap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) B, app ι (B.comap t) = (app κ B).comap t
/-- RealZMODCond含le及of_le -/
structure RealZMODCond (M:SMS.{u} R) where
  le: ∀ {ι:Type} [Fintype ι], M.Sub ι → M.Sub ι → Prop
  of_le: ∀ {ι} [Fintype ι] {A B:M.Sub ι}, A ≤ B → le A B
  trans: ∀ {ι} [Fintype ι] {A B C:M.Sub ι}, le A B → le B C → le A C
  inf: ∀ {ι} [Fintype ι] {A B:M.Sub ι} (C), le A B → le (A ⊓ C) (B ⊓ C)
  sup: ∀ {ι} [Fintype ι] {A B:M.Sub ι} (C), le A B → le (A ⊔ C) (B ⊔ C)
  map: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {A B:M.Sub ι}, le A B → le (A.map t) (B.map t)
  comap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {A B:M.Sub κ},
    le A B → le (A.comap t) (B.comap t)
end SMS
namespace SMS
variable {R:Type} [CommRing R] {M:SMS.{u} R}
/-- 规定GeneratedBy的归纳类型 -/
inductive GeneratedBy (𝒰:Set (M.Sub Unit)): ∀ (ι:Type) [Fintype ι], M.Sub ι → Prop
  | gen {U}:U ∈ 𝒰 → GeneratedBy 𝒰 Unit U
  | bot (ι) [Fintype ι]:GeneratedBy 𝒰 ι ⊥
  | inf {ι} [Fintype ι] {A B}:GeneratedBy 𝒰 ι A → GeneratedBy 𝒰 ι B → GeneratedBy 𝒰 ι (A ⊓ B)
  | sup {ι} [Fintype ι] {A B}:GeneratedBy 𝒰 ι A → GeneratedBy 𝒰 ι B → GeneratedBy 𝒰 ι (A ⊔ B)
  | map {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {A}:GeneratedBy 𝒰 ι A → GeneratedBy 𝒰 κ (A.map t)
  | comap {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {B}:GeneratedBy 𝒰 κ B → GeneratedBy 𝒰 ι (B.comap t)
end SMS
/-- Action含hom及one -/
structure SMS.Action {R:Type} [CommRing R] (G:Type) [Group G] (M:SMS.{u} R) where
  hom:G → M.Hom M
  one: ∀ ι [Fintype ι] A, (hom 1).app ι A = A
  mul: ∀ g h ι [Fintype ι] A, (hom (g*h)).app ι A = (hom g).app ι ((hom h).app ι A)
/-- SmBotInfBotMem含bot_mem及inf_mem -/
structure SmBotInfBotMem (R:Type) [CommRing R] (W:Type u) [AddCommGroup W] [Module R W]
    (D: ∀ ι:Type, Set (Submodule R (ι → W))):Prop where
  bot_mem: ∀ ι [Fintype ι], ⊥ ∈ D ι
  inf_mem: ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊓ B ∈ D ι
  sup_mem: ∀ {ι} [Fintype ι] {A B}, A ∈ D ι → B ∈ D ι → A ⊔ B ∈ D ι
  map_mem: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {A}, A ∈ D ι → A.map (arAct W t) ∈ D κ
  aMemComap: ∀ {ι κ} [Fintype ι] [Fintype κ] (t:Matrix κ ι R) {B}, B ∈ D κ → B.comap (arAct W t) ∈ D ι
/-- 以交并封闭性组装结构 -/
abbrev SMS.srMap {R:Type} [CommRing R] (W:Type u) [AddCommGroup W] [Module R W]
    (D: ∀ ι:Type, Set (Submodule R (ι → W))) (h:SmBotInfBotMem R W D):SMS.{u} R where
  W := W
  D := D
  bot_mem := h.bot_mem
  inf_mem := h.inf_mem
  sup_mem := h.sup_mem
  map_mem := h.map_mem
  comap_mem := h.aMemComap
end APF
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
variable {R:Type} [CommRing R] {M N P:SMS.{u} R} {ι κ μ J:Type} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype J]
namespace Sub
omit [Fintype ι] in
/-- 用外延性得A=B -/
theorem ext {A B:M.Sub ι} (h: ∀ x, x ∈ A.1 ↔ x ∈ B.1):A = B := Subtype.ext (Submodule.ext h)
/-- 按定义得(A⊓B).1=A.1⊓B.1 -/
@[simp] theorem subMatEq (A B:M.Sub ι):(A ⊓ B).1 = A.1 ⊓ B.1 := rfl
/-- 按定义得(A⊔B).1=A.1⊔B.1 -/
@[simp] theorem subMatEq2 (A B:M.Sub ι):(A ⊔ B).1 = A.1 ⊔ B.1 := rfl
/-- 按定义证(⊤:M.Sub ι).1为顶元 -/
@[simp] theorem subEqTop6:(⊤ : M.Sub ι).1 = ⊤ := rfl
/-- 按定义证(⊥:M.Sub ι).1为底元 -/
@[simp] theorem subEqBot3:(⊥ : M.Sub ι).1 = ⊥ := rfl
/-- 把(A.map t).1化为映射 -/
@[simp] theorem arAct14 (t:Matrix κ ι R) (A:M.Sub ι):(A.map t).1 = A.1.map (arAct M.W t) := rfl
/-- 核对(B.comap t).1与逆像相等 -/
@[simp] theorem comapEqComap (t:Matrix κ ι R) (B:M.Sub κ):(B.comap t).1 = B.1.comap (arAct M.W t) := rfl
/-- 用存在性刻画y -/
theorem specIffTop {t:Matrix κ ι R} {A:M.Sub ι} {y}:y ∈ (A.map t).1 ↔ ∃ x ∈ A.1, arAct M.W t x = y := Iff.rfl
/-- 用arAct刻画x∈(B.comap t).1 -/
theorem sysActIff {t:Matrix κ ι R} {B:M.Sub κ} {x}:x ∈ (B.comap t).1 ↔ arAct M.W t x ∈ B.1 := Iff.rfl
/-- 属于(A.directSum B).1的判据 -/
theorem dirIffInl {A:M.Sub ι} {B:M.Sub κ} {x} :
    x ∈ (A.directSum B).1 ↔ (fun i => x (.inl i)) ∈ A.1 ∧ (fun k => x (.inr k)) ∈ B.1 := Iff.rfl
/-- 用量化式刻画x∈(Sub.pi A).1 -/
theorem smsIff {A:J → M.Sub ι} {x}:x ∈ (Sub.pi A).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (A j).1 :=
  Submodule.mem_iInf _
/-- 用量化式刻画x∈(U.pow ι).1 -/
theorem evalSm3 {U:M.Sub Unit} {x}:x ∈ (U.pow ι).1 ↔ ∀ i, (fun _:Unit => x i) ∈ U.1 :=
  Submodule.mem_iInf _
/-- 用存在性刻画x -/
theorem scalarImIff {v:ι → R} {U:M.Sub Unit} {x} :
    x ∈ (U.colImage v).1 ↔ ∃ w:M.W, (fun _:Unit => w) ∈ U.1 ∧ x = fun i => v i • w := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y (), hy, funext fun i => by simp [arEqSum]⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨_, hw, funext fun i => by simp [arEqSum]⟩
/-- 赋予M.Sub ι模律 -/
instance:IsModularLattice (M.Sub ι) := ⟨fun {x} y {z} h => sup_inf_le_assoc_of_le (x := x.1) y.1 (z := z.1) h⟩
omit [Fintype J] in
/-- 把(s.sup A).1化为上确界 -/
theorem supId2L (s:Finset J) (A:J → M.Sub ι):(s.sup A).1 = s.sup fun j => (A j).1 :=
  Finset.apply_sup_eq_sup_comp (fun A:M.Sub ι => A.1) (fun _ _ => rfl) rfl
omit [Fintype J] in
/-- 把(s.inf A).1化为下确界 -/
theorem infE (s:Finset J) (A:J → M.Sub ι):(s.inf A).1 = s.inf fun j => (A j).1 :=
  Finset.apply_inf_eq_inf_comp (fun A:M.Sub ι => A.1) (fun _ _ => rfl) rfl
/-- 验证两映射为伽罗瓦连接 -/
theorem galConnectionSub2 (t:Matrix κ ι R):GaloisConnection (Sub.map (M := M) t) (Sub.comap t) :=
  fun _ _ => Submodule.map_le_iff_le_comap
/-- 推出A.map t≤B↔A≤B.comap t -/
theorem comapSmIff {t:Matrix κ ι R} {A:M.Sub ι} {B:M.Sub κ}:A.map t ≤ B ↔ A ≤ B.comap t :=
  galConnectionSub2 t A B
/-- 推出A.map t≤B.map t -/
theorem monoE (t:Matrix κ ι R) {A B:M.Sub ι} (h:A ≤ B):A.map t ≤ B.map t :=
  (galConnectionSub2 t).monotone_l h
/-- 推出A.comap t≤B.comap t -/
theorem monotoneSetoid (t:Matrix κ ι R) {A B:M.Sub κ} (h:A ≤ B):A.comap t ≤ B.comap t :=
  (galConnectionSub2 t).monotone_u h
/-- 推出(A⊔B).map t=A.map t⊔B.map t -/
theorem subSubmodules (t:Matrix κ ι R) (A B:M.Sub ι):(A ⊔ B).map t = A.map t ⊔ B.map t := (galConnectionSub2 t).l_sup
/-- 把逆像化为交 -/
theorem comapSmId3 (t:Matrix κ ι R) (A B:M.Sub κ):(A ⊓ B).comap t = A.comap t ⊓ B.comap t :=
  (galConnectionSub2 t).u_inf
/-- 子模系中映射为底元 -/
@[simp] theorem subEqBot2 (t:Matrix κ ι R):(⊥ : M.Sub ι).map t = ⊥ := (galConnectionSub2 t).l_bot
/-- 子模系中逆像为顶元 -/
@[simp] theorem subEqTop2 (t:Matrix κ ι R):(⊤ : M.Sub κ).comap t = ⊤ := (galConnectionSub2 t).u_top
/-- 化简得(A.map t).map s=A.map (s*t) -/
theorem hIdL (s:Matrix μ κ R) (t:Matrix κ ι R) (A:M.Sub ι):(A.map t).map s = A.map (s*t) :=
  Subtype.ext <| by simp [arAct12, Submodule.map_comp]
/-- 将逆像写作C.comap值 -/
theorem comapEqV (s:Matrix μ κ R) (t:Matrix κ ι R) (C:M.Sub μ):(C.comap s).comap t = C.comap (s*t) :=
  Subtype.ext <| by simp [arAct12, Submodule.comap_comp]
/-- 用外延性，将map值化为A -/
@[simp] theorem matEqS [DecidableEq ι] (A:M.Sub ι):A.map (1:Matrix ι ι R) = A := Subtype.ext <| by simp
/-- 用外延性，将comap值化为A -/
@[simp] theorem comapIffVal4 [DecidableEq ι] (A:M.Sub ι):A.comap (1:Matrix ι ι R) = A := Subtype.ext <| by simp
/-- 用外延性证映射为底元 -/
@[simp] theorem matEqBot (A:M.Sub ι):A.map (0:Matrix κ ι R) = ⊥ := Subtype.ext <| by simp
/-- 用外延性证逆像为顶元 -/
@[simp] theorem comapEqTop (B:M.Sub κ):B.comap (0:Matrix κ ι R) = ⊤ := Subtype.ext <| by simp
/-- 用外延性，把映射化为交 -/
theorem comapSm2 (t:Matrix κ ι R) (A:M.Sub ι) (B:M.Sub κ):(A ⊓ B.comap t).map t = A.map t ⊓ B :=
  Subtype.ext Submodule.map_inf_eq_map_inf_comap.symm
/-- 把映射化为交 -/
theorem comapEqSub (t:Matrix κ ι R) (B:M.Sub κ):(B.comap t).map t = (⊤ : M.Sub ι).map t ⊓ B := by
  rw [← comapSm2, top_inf_eq]
/-- 用外延性，把逆像化为并 -/
theorem algEqI (t:Matrix κ ι R) (A:M.Sub ι):(A.map t).comap t = A ⊔ (⊥ : M.Sub κ).comap t :=
  Subtype.ext (Submodule.comap_map_eq _ _)
/-- 双向比较得A.map t=A.comap s -/
theorem comapSmE [DecidableEq ι] [DecidableEq κ] {t:Matrix κ ι R} {s:Matrix ι κ R} (h:t*s = 1)
    (h':s*t = 1) (A:M.Sub ι):A.map t = A.comap s := by
  refine le_antisymm (comapSmIff.2 ?_) ?_
  · rw [comapEqV, h', comapIffVal4]
  · intro y hy
    exact ⟨_, hy, by rw [arAct4, h, arEqEval]⟩
/-- 改写证属于B.comap的判据 -/
theorem comapSmIff2 {f:κ → ι} {B:M.Sub κ} {x}:x ∈ (B.comap (selA R f)).1 ↔ x ∘ f ∈ B.1 := by
  rw [sysActIff, arAct7]
/-- 化简证属于A.map的判据 -/
theorem selIff {f:κ → ι} {A:M.Sub ι} {y}:y ∈ (A.map (selA R f)).1 ↔ ∃ x ∈ A.1, x ∘ f = y := by
  simp only [specIffTop, arAct7]
/-- 将A.directSum化为交 -/
theorem dirEqComap (A:M.Sub ι) (B:M.Sub κ):A.directSum B = A.comap (selA R Sum.inl) ⊓ B.comap (selA R Sum.inr) :=
  Sub.ext fun _ => dirIffInl.trans (and_congr comapSmIff2.symm comapSmIff2.symm)
/-- 把Sub.pi A化为下确界 -/
theorem subEqUniv (A:J → M.Sub ι):Sub.pi A = Finset.univ.inf fun j => (A j).comap (selA R fun i => (i, j)) :=
  Sub.ext fun x => by
    simp only [smsIff, infE, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, comapSmIff2]
    rfl
/-- 把U.pow ι化为下确界 -/
theorem powEqReal (U:M.Sub Unit):U.pow ι = Finset.univ.inf fun i => U.comap (selA R fun _:Unit => i) :=
  Sub.ext fun x => by
    simp only [evalSm3, infE, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, comapSmIff2]
    rfl
/-- 推出A.directSum B≤A'.directSum B' -/
theorem dirBd {A A':M.Sub ι} {B B':M.Sub κ} (h:A ≤ A') (h':B ≤ B'):A.directSum B ≤ A'.directSum B' :=
  fun _ hx => ⟨h hx.1, h' hx.2⟩
/-- 比较pi在A和B处 -/
theorem subBd5 {A B:J → M.Sub ι} (h: ∀ j, A j ≤ B j):Sub.pi A ≤ Sub.pi B :=
  fun _ hx => smsIff.2 fun j => h j (smsIff.1 hx j)
/-- 推出U.pow ι≤V.pow ι -/
theorem spanBd2 {U V:M.Sub Unit} (h:U ≤ V):U.pow ι ≤ V.pow ι :=
  fun _ hx => evalSm3.2 fun j => h (evalSm3.1 hx j)
/-- 推出U.colImage v≤V.colImage v -/
theorem scalarInc (v:ι → R) {U V:M.Sub Unit} (h:U ≤ V):U.colImage v ≤ V.colImage v := monoE _ h
/-- 化简证直和为顶元 -/
@[simp] theorem subEqTop11:(⊤ : M.Sub ι).directSum (⊤ : M.Sub κ) = ⊤ := by simp [dirEqComap]
/-- 子模系中Sub.pi为顶元 -/
@[simp] theorem subEqTop7:Sub.pi (fun _:J => (⊤ : M.Sub ι)) = ⊤ := top_unique fun _ _ => smsIff.2 fun _ => trivial
/-- 子模系中幂为顶元 -/
@[simp] theorem subEqTop3:(⊤ : M.Sub Unit).pow ι = ⊤ := top_unique fun _ _ => evalSm3.2 fun _ => trivial
/-- 逐点证直和为底元 -/
@[simp] theorem subEqBot12:(⊥ : M.Sub ι).directSum (⊥ : M.Sub κ) = ⊥ := bot_unique fun x hx => by
  funext k; cases k with
  | inl i => exact congrFun (show x ∘ Sum.inl = 0 from hx.1) i
  | inr i => exact congrFun (show x ∘ Sum.inr = 0 from hx.2) i
/-- 逐点证Sub.pi为底元 -/
@[simp] theorem subEqBot10:Sub.pi (fun _:J => (⊥ : M.Sub ι)) = ⊥ := bot_unique fun x hx => by
  funext p; exact congrFun (show (fun i => x (i, p.2)) = 0 from smsIff.1 hx p.2) p.1
/-- 逐点证幂为底元 -/
@[simp] theorem subEqBot8:(⊥ : M.Sub Unit).pow ι = ⊥ := bot_unique fun x hx => by
  funext i; exact congrFun (show (fun _:Unit => x i) = 0 from evalSm3.1 hx i) ()
/-- 把交化为直和 -/
theorem dirSubmodules3 (A A':M.Sub ι) (B B':M.Sub κ):A.directSum B ⊓ A'.directSum B' = (A ⊓ A').directSum (B ⊓ B') := by
  simp only [dirEqComap, comapSmId3]; ac_rfl
/-- 用外延性证pi保持交 -/
theorem subE8 (A B:J → M.Sub ι):(Sub.pi fun j => A j ⊓ B j) = Sub.pi A ⊓ Sub.pi B :=
  Sub.ext fun x => by simp only [subMatEq, Submodule.mem_inf, smsIff, forall_and]
/-- 用外延性，把幂化为交 -/
theorem subSmEq (U V:M.Sub Unit):(U ⊓ V).pow ι = U.pow ι ⊓ V.pow ι :=
  Sub.ext fun x => by simp only [subMatEq, Submodule.mem_inf, evalSm3, forall_and]
/-- 逐点证pi保持并 -/
theorem sub10 (A B:J → M.Sub ι):(Sub.pi fun j => A j ⊔ B j) = Sub.pi A ⊔ Sub.pi B := by
  refine le_antisymm (fun x hx => ?_) (sup_le (subBd5 fun _ => le_sup_left) (subBd5 fun _ => le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (smsIff.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun p => a p.2 p.1, smsIff.2 ha, fun p => b p.2 p.1, smsIff.2 hb,
    funext fun p => congrFun (e p.2) p.1⟩
/-- 双向比较，把幂化为并 -/
theorem leSupLeEq (U V:M.Sub Unit):(U ⊔ V).pow ι = U.pow ι ⊔ V.pow ι := by
  refine le_antisymm (fun x hx => ?_) (sup_le (spanBd2 le_sup_left) (spanBd2 le_sup_right))
  choose a ha b hb e using fun j => Submodule.mem_sup.1 (evalSm3.1 hx j)
  exact Submodule.mem_sup.2 ⟨fun i => a i (), evalSm3.2 ha, fun i => b i (), evalSm3.2 hb,
    funext fun i => congrFun (e i) ()⟩
/-- 双向比较，把直和化为并 -/
theorem dirSubmodules5 (A A':M.Sub ι) (B B':M.Sub κ):(A ⊔ A').directSum (B ⊔ B') = A.directSum B ⊔ A'.directSum B' := by
  refine le_antisymm (fun x hx => ?_)
    (sup_le (dirBd le_sup_left le_sup_left) (dirBd le_sup_right le_sup_right))
  obtain ⟨a, ha, a', ha', e⟩ := Submodule.mem_sup.1 hx.1
  obtain ⟨b, hb, b', hb', e'⟩ := Submodule.mem_sup.1 hx.2
  refine Submodule.mem_sup.2 ⟨Sum.elim a b, ⟨ha, hb⟩, Sum.elim a' b', ⟨ha', hb'⟩, funext fun k => ?_⟩
  cases k with
  | inl i => exact congrFun e i
  | inr i => exact congrFun e' i
/-- 按定义，把映射化为U.colImage -/
theorem scalarIm3 (t:Matrix κ ι R) (v:ι → R) (U:M.Sub Unit):(U.colImage v).map t = U.colImage (t.mulVec v) := by
  rw [colImage, hIdL]; rfl
end Sub
namespace Hom
/-- 逐点得φ=ψ -/
theorem ext {φ ψ:M.Hom N} (h: ∀ ι [Fintype ι] A, φ.app ι A = ψ.app ι A):φ = ψ := by
  cases φ; cases ψ
  congr
  funext ι _
  exact BoundedLatticeHom.ext (h ι)
/-- 逐指标取格恒等同态 -/
protected def idA (M:SMS.{u} R):M.Hom M := ⟨fun _ _ => BoundedLatticeHom.id _, fun _ _ => rfl, fun _ _ => rfl⟩
/-- 以映射复合构造comp -/
def comp (ψ:N.Hom P) (φ:M.Hom N):M.Hom P where
  app ι _ := (ψ.app ι).comp (φ.app ι)
  app_map t A := by simp only [BoundedLatticeHom.comp_apply, φ.app_map, ψ.app_map]
  app_comap t A := by simp only [BoundedLatticeHom.comp_apply, φ.app_comap, ψ.app_comap]
/-- 按定义得(Hom.idA M).app ι A=A -/
@[simp] theorem appEqA (A:M.Sub ι):(Hom.idA M).app ι A = A := rfl
/-- 展开证复合映射逐次作用 -/
@[simp] theorem app10 (ψ:N.Hom P) (φ:M.Hom N) (A:M.Sub ι):(ψ.comp φ).app ι A = ψ.app ι (φ.app ι A) := rfl
variable (φ:M.Hom N)
/-- 证明app保持交 -/
@[simp] theorem appE (A B:M.Sub ι):φ.app ι (A ⊓ B) = φ.app ι A ⊓ φ.app ι B := InfHomClass.map_inf _ A B
/-- 证明app保持并 -/
@[simp] theorem appE3 (A B:M.Sub ι):φ.app ι (A ⊔ B) = φ.app ι A ⊔ φ.app ι B := SupHomClass.map_sup _ A B
/-- 推出φ.app ι⊤=⊤ -/
@[simp] theorem appEqTop:φ.app ι ⊤ = ⊤ := (φ.app ι).map_top'
/-- 推出φ.app ι⊥=⊥ -/
@[simp] theorem appEqBot:φ.app ι ⊥ = ⊥ := (φ.app ι).map_bot'
omit [Fintype J] in
/-- app与上确界换序 -/
theorem appEqSup (s:Finset J) (A:J → M.Sub ι):φ.app ι (s.sup A) = s.sup fun j => φ.app ι (A j) :=
  map_finset_sup _ s A
omit [Fintype J] in
/-- app与下确界换序 -/
theorem appEqInf (s:Finset J) (A:J → M.Sub ι):φ.app ι (s.inf A) = s.inf fun j => φ.app ι (A j) :=
  map_finset_inf _ s A
/-- 由单调性，比较app在A和B处 -/
theorem mono {A B:M.Sub ι} (h:A ≤ B):φ.app ι A ≤ φ.app ι B := OrderHomClass.mono _ h
/-- 把φ.app化为直和 -/
theorem app9 (A:M.Sub ι) (B:M.Sub κ):φ.app _ (A.directSum B) = (φ.app ι A).directSum (φ.app κ B) := by
  simp only [Sub.dirEqComap, appE, φ.app_comap]
/-- 化简证app与pi换序 -/
theorem appEqSub (A:J → M.Sub ι):φ.app _ (Sub.pi A) = Sub.pi fun j => φ.app ι (A j) := by
  simp only [Sub.subEqUniv, map_finset_inf, Function.comp_def, φ.app_comap]
/-- 将φ.app化为幂 -/
theorem app11 (U:M.Sub Unit):φ.app ι (U.pow ι) = (φ.app Unit U).pow ι := by
  simp only [Sub.powEqReal, map_finset_inf, Function.comp_def, φ.app_comap]
/-- 把φ.app化为colImage -/
theorem app6 (v:ι → R) (U:M.Sub Unit):φ.app ι (U.colImage v) = (φ.app Unit U).colImage v := φ.app_map _ U
/-- 用h推出GeneratedBy -/
theorem matNeAbs {𝒰:Set (M.Sub Unit)} {𝒱:Set (N.Sub Unit)} (h: ∀ U ∈ 𝒰, GeneratedBy 𝒱 Unit (φ.app Unit U))
    {A:M.Sub ι} (hA:GeneratedBy 𝒰 ι A):GeneratedBy 𝒱 ι (φ.app ι A) := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [appEqBot]; exact .bot _
  | inf _ _ a b => rw [appE]; exact a.inf b
  | sup _ _ a b => rw [appE3]; exact a.sup b
  | map t _ a => rw [φ.app_map]; exact a.map t
  | comap t _ a => rw [φ.app_comap]; exact a.comap t
/-- 对hA归纳得φ.app ι A=ψ.app ι A -/
theorem app15 {ψ:M.Hom N} {𝒰:Set (M.Sub Unit)} (h: ∀ U ∈ 𝒰, φ.app Unit U = ψ.app Unit U)
    {A:M.Sub ι} (hA:GeneratedBy 𝒰 ι A):φ.app ι A = ψ.app ι A := by
  induction hA with
  | gen hU => exact h _ hU
  | bot => rw [appEqBot, appEqBot]
  | inf _ _ a b => rw [appE, appE, a, b]
  | sup _ _ a b => rw [appE3, appE3, a, b]
  | map t _ a => rw [φ.app_map, ψ.app_map, a]
  | comap t _ a => rw [φ.app_comap, ψ.app_comap, a]
end Hom
namespace GeneratedBy
variable {𝒰:Set (M.Sub Unit)}
/-- 化简得GeneratedBy 𝒰 ι⊤ -/
theorem top (ι:Type) [Fintype ι]:GeneratedBy 𝒰 ι ⊤ := by
  simpa using (GeneratedBy.bot (𝒰 := 𝒰) ι).comap (0:Matrix ι ι R)
omit [Fintype J] in
/-- 归纳证取并保持GeneratedBy -/
theorem srSup (s:Finset J) {A:J → M.Sub ι} (h: ∀ j ∈ s, GeneratedBy 𝒰 ι (A j)):GeneratedBy 𝒰 ι (s.sup A) :=
  Finset.sup_induction (.bot ι) (fun _ a _ b => a.sup b) h
omit [Fintype J] in
/-- 归纳证取交保持GeneratedBy -/
theorem infGtPow (s:Finset J) {A:J → M.Sub ι} (h: ∀ j ∈ s, GeneratedBy 𝒰 ι (A j)):GeneratedBy 𝒰 ι (s.inf A) :=
  Finset.inf_induction (.top ι) (fun _ a _ b => a.inf b) h
/-- 取直和保持GeneratedBy -/
theorem dirSubmodules {A:M.Sub ι} {B:M.Sub κ} (a:GeneratedBy 𝒰 ι A) (b:GeneratedBy 𝒰 κ B):GeneratedBy 𝒰 _ (A.directSum B) := by
  rw [Sub.dirEqComap]; exact (a.comap _).inf (b.comap _)
/-- 用infGtPow推出GeneratedBy -/
theorem prodSubms {A:J → M.Sub ι} (h: ∀ j, GeneratedBy 𝒰 ι (A j)):GeneratedBy 𝒰 _ (Sub.pi A) := by
  rw [Sub.subEqUniv]; exact infGtPow _ fun j _ => (h j).comap _
/-- 推出GeneratedBy 𝒱 ι A -/
theorem mono {𝒱:Set (M.Sub Unit)} (h: ∀ U ∈ 𝒰, GeneratedBy 𝒱 Unit U) {A:M.Sub ι} (hA:GeneratedBy 𝒰 ι A):GeneratedBy 𝒱 ι A :=
  (Hom.idA M).matNeAbs h hA
end GeneratedBy
namespace Action
variable {G:Type} [Group G] (a:Action G M)
/-- 用逆作用还原A -/
@[simp] theorem appEqS (g:G) (A:M.Sub ι):(a.hom g⁻¹).app ι ((a.hom g).app ι A) = A := by
  rw [← a.mul, inv_mul_cancel, a.one]
/-- 用逆作用还原A -/
@[simp] theorem appEqS2 (g:G) (A:M.Sub ι):(a.hom g).app ι ((a.hom g⁻¹).app ι A) = A := by
  rw [← a.mul, mul_inv_cancel, a.one]
/-- 由toFun和invFun构造sub109 -/
def sub109 (g:G) (ι:Type) [Fintype ι]:M.Sub ι ≃o M.Sub ι where
  toFun := (a.hom g).app ι
  invFun := (a.hom g⁻¹).app ι
  left_inv := a.appEqS g
  right_inv := a.appEqS2 g
  map_rel_iff' := ⟨fun h => by simpa using (a.hom g⁻¹).mono h, (a.hom g).mono⟩
/-- 按定义，把a.sub109化为app -/
@[simp] theorem app26 (g:G) (A:M.Sub ι):a.sub109 g ι A = (a.hom g).app ι A := rfl
/-- 由h和A构造comapSm -/
def comapSm {H:Type} [Group H] (f:H →* G):Action H M where
  hom h := a.hom (f h)
  one ι _ A := by rw [map_one, a.one]
  mul g h ι _ A := by rw [map_mul, a.mul]
end Action
end SMS
end APF
end
end

/- P.M06216 -/
section
open scoped BigOperators
noncomputable section
namespace APF.CompLeftRows
open SMS
universe u
variable {R:Type} [CommRing R] {M N:SMS.{u} R} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 用x刻画x∈Γ.1 -/
def InrInl4 (Γ:M.Sub (Unit ⊕ Unit)) (f:M.W →ₗ[R] M.W):Prop := ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f (x (.inl ()))
/-- 用外延性得Γ=Δ -/
theorem InrInl4.subEq {Γ Δ:M.Sub (Unit ⊕ Unit)} {f} (h:InrInl4 Γ f) (h':InrInl4 Δ f):Γ = Δ :=
  Sub.ext fun x => (h x).trans (h' x).symm
/-- 用外延性得f=g -/
theorem InrInl4.htEqRk4 {Γ:M.Sub (Unit ⊕ Unit)} {f g} (h:InrInl4 Γ f) (h':InrInl4 Γ g):f = g :=
  LinearMap.ext fun w => (h' (Sum.elim (fun _ => w) fun _ => f w)).1 ((h _).2 rfl)
/-- 按定义证映射为顶元 -/
theorem InrInl4.disjointUnionA {Γ:M.Sub (Unit ⊕ Unit)} {f} (h:InrInl4 Γ f):Γ.map (selA R Sum.inl) = ⊤ :=
  top_unique fun y _ => Sub.selIff.2 ⟨Sum.elim y fun _ => f (y ()), (h _).2 rfl, rfl⟩
/-- 逐点证交为底元 -/
theorem InrInl4.derEqSeries {Γ:M.Sub (Unit ⊕ Unit)} {f} (h:InrInl4 Γ f) :
    Γ ⊓ Sub.comap (selA R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
  have left:x (.inl ()) = 0 := congrFun (Sub.comapSmIff2.1 hx.2) ()
  have right:x (.inr ()) = 0 := by rw [(h x).1 hx.1, left, map_zero]
  funext k
  cases k
  exacts [left, right]
/-- 逐点得∃f,InrInl4 Γ f -/
theorem exLinProj {Γ:M.Sub (Unit ⊕ Unit)} (total:Γ.map (selA R Sum.inl) = ⊤)
    (single:Γ ⊓ Sub.comap (selA R Sum.inl) ⊥ = ⊥): ∃ f, InrInl4 Γ f := by
  let p:Γ.1 →ₗ[R] M.W := LinearMap.proj (Sum.inl ()) ∘ₗ Γ.1.subtype
  have inj:Function.Injective p := (injective_iff_map_eq_zero p).2 fun x hx =>
    Subtype.ext (single.le ⟨x.2, Sub.comapSmIff2.2 (funext fun _ => hx)⟩)
  have surj:Function.Surjective p := fun w => by
    have mem:(fun _ => w) ∈ (Γ.map (selA R Sum.inl)).1 := total.ge trivial
    obtain ⟨x, hx, e⟩ := Sub.selIff.1 mem
    exact ⟨⟨x, hx⟩, congrFun e ()⟩
  let e := LinearEquiv.ofBijective p ⟨inj, surj⟩
  refine ⟨LinearMap.proj (Sum.inr ()) ∘ₗ Γ.1.subtype ∘ₗ e.symm.toLinearMap, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · exact congrArg (fun y:Γ.1 => y.1 (.inr ())) (e.symm_apply_apply ⟨x, hx⟩).symm
  · refine Set.mem_of_eq_of_mem (funext fun k => ?_) (e.symm (x (.inl ()))).2
    cases k
    exacts [(e.apply_symm_apply _).symm, hx]
/-- 选取g满足InrInl4 -/
theorem InrInl4.eNNRealId {Γ:M.Sub (Unit ⊕ Unit)} {f} (h:InrInl4 Γ f) (φ:M.Hom N): ∃ g, InrInl4 (φ.app _ Γ) g :=
  exLinProj (by rw [← φ.app_map, h.disjointUnionA, φ.appEqTop])
    (by rw [← φ.appEqBot, ← φ.app_comap, ← φ.appE, h.derEqSeries, φ.appEqBot])
/-- 用逆像定义evalEqZero -/
def evalEqZero (Γ:M.Sub (Unit ⊕ Unit)) (a b:μ):M.Sub μ := Γ.comap (selA R (Sum.elim (fun _ => a) fun _ => b))
/-- 用x b=f (x a)刻画x -/
theorem InrInl4.iffSub6 {Γ:M.Sub (Unit ⊕ Unit)} {f} (h:InrInl4 Γ f) {a b:μ} {x} :
    x ∈ (evalEqZero Γ a b).1 ↔ x b = f (x a) := Sub.comapSmIff2.trans (h _)
/-- app与evalEqZero换序 -/
theorem app50 (φ:M.Hom N) (Γ:M.Sub (Unit ⊕ Unit)) (a b:μ) :
    φ.app μ (evalEqZero Γ a b) = evalEqZero (φ.app _ Γ) a b := φ.app_comap _ Γ
/-- 用逆像定义sub154 -/
def sub154 (M:SMS.{u} R) (r:R):M.Sub (Unit ⊕ Unit) :=
  Sub.comap (selA R Sum.inr-r • selA R Sum.inl) (⊥ : M.Sub Unit)
/-- 构造InrInl4所需见证 -/
theorem algEnd (r:R):InrInl4 (sub154 M r) (algebraMap R (Module.End R M.W) r) := fun x => by
  rw [sub154, Sub.sysActIff, arAct8, actE, arAct7, arAct7, Sub.subEqBot3, Submodule.mem_bot,
    sub_eq_zero]
  exact ⟨fun h => congrFun h (), fun h => funext fun _ => h⟩
/-- 将app值化为sub154 N r -/
theorem app39 (φ:M.Hom N) (r:R):φ.app _ (sub154 M r) = sub154 N r := by
  rw [sub154, φ.app_comap, φ.appEqBot, sub154]
/-- 用映射定义sub149 -/
def sub149 (Γ Δ:M.Sub (Unit ⊕ Unit)):M.Sub (Unit ⊕ Unit) :=
  (evalEqZero Δ (0:Fin 3) 1 ⊓ evalEqZero Γ 1 2).map (selA R (Sum.elim (fun _ => 0) fun _ => 2))
/-- 逐点得InrInl4 (sub149 Γ Δ) (f*g) -/
theorem InrInl4.mul {Γ Δ:M.Sub (Unit ⊕ Unit)} {f g:Module.End R M.W} (hf:InrInl4 Γ f) (hg:InrInl4 Δ g) :
    InrInl4 (sub149 Γ Δ) (f*g) := fun x => Sub.selIff.trans <| by
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact (hf.iffSub6.1 h₂).trans (congrArg f (hg.iffSub6.1 h₁))
  · intro hx
    refine ⟨![x (.inl ()), g (x (.inl ())), x (.inr ())], ⟨hg.iffSub6.2 rfl, hf.iffSub6.2 hx⟩, funext fun k => ?_⟩
    cases k <;> rfl
/-- 改写证app与sub149换序 -/
theorem app38 (φ:M.Hom N) (Γ Δ:M.Sub (Unit ⊕ Unit)) :
    φ.app _ (sub149 Γ Δ) = sub149 (φ.app _ Γ) (φ.app _ Δ) := by
  rw [sub149, φ.app_map, φ.appE, app50, app50, sub149]
/-- 用映射定义sub160 -/
def sub160 (Γ Δ:M.Sub (Unit ⊕ Unit)):M.Sub (Unit ⊕ Unit) :=
  (evalEqZero Γ (0:Fin 3) 1 ⊓ evalEqZero Δ 0 2).map
    (Matrix.fromRows (selA R fun _ => 0) (selA R (fun _ => 1)+selA R fun _ => 2))
/-- 逐点得InrInl4 (sub160 Γ Δ) (f+g) -/
theorem InrInl4.add {Γ Δ:M.Sub (Unit ⊕ Unit)} {f g:Module.End R M.W} (hf:InrInl4 Γ f) (hg:InrInl4 Δ g) :
    InrInl4 (sub160 Γ Δ) (f+g) := fun x => Sub.specIffTop.trans <| by
  simp only [arEqElim, arAct5, arAct7]
  constructor
  · rintro ⟨y, ⟨h₁, h₂⟩, rfl⟩
    exact congrArg₂ (· + ·) (hf.iffSub6.1 h₁) (hg.iffSub6.1 h₂)
  · intro hx
    refine ⟨![x (.inl ()), f (x (.inl ())), g (x (.inl ()))], ⟨hf.iffSub6.2 rfl, hg.iffSub6.2 rfl⟩,
      funext fun k => ?_⟩
    cases k
    exacts [rfl, hx.symm]
/-- 改写证app与sub160换序 -/
theorem app37 (φ:M.Hom N) (Γ Δ:M.Sub (Unit ⊕ Unit)) :
    φ.app _ (sub160 Γ Δ) = sub160 (φ.app _ Γ) (φ.app _ Δ) := by
  rw [sub160, φ.app_map, φ.appE, app50, app50, sub160]
/-- 用映射定义sub128 -/
def sub128 (G:M.Sub (ι ⊕ κ)) (A:M.Sub ι):M.Sub κ := (G ⊓ A.comap (selA R Sum.inl)).map (selA R Sum.inr)
/-- 用映射定义sub126 -/
def sub126 (G:M.Sub (ι ⊕ κ)) (B:M.Sub κ):M.Sub ι := (G ⊓ B.comap (selA R Sum.inr)).map (selA R Sum.inl)
section
variable {G:M.Sub (ι ⊕ κ)} {F:(ι → M.W) →ₗ[R] (κ → M.W)}
  (hG: ∀ x, x ∈ G.1 ↔ (fun k => x (.inr k)) = F fun i => x (.inl i))
include hG
/-- 按定义得(sub128 G A).1=A.1.map F -/
theorem smSubEq (A:M.Sub ι):(sub128 G A).1 = A.1.map F := Submodule.ext fun y => Sub.selIff.trans
  ⟨fun ⟨x, hx, e⟩ => ⟨_, Sub.comapSmIff2.1 hx.2, ((hG x).1 hx.1).symm.trans e⟩,
    fun ⟨x, hx, e⟩ => ⟨Sum.elim x y, ⟨(hG _).2 e.symm, Sub.comapSmIff2.2 hx⟩, rfl⟩⟩
/-- 推出(sub126 G B).1=B.1.comap F -/
theorem comapE12 (B:M.Sub κ):(sub126 G B).1 = B.1.comap F :=
  Submodule.ext fun y => Sub.selIff.trans
    ⟨by rintro ⟨x, hx, rfl⟩
        exact Submodule.mem_comap.2 (Set.mem_of_eq_of_mem ((hG x).1 hx.1).symm (Sub.comapSmIff2.1 hx.2)),
      fun hy => ⟨Sum.elim y (F y), ⟨(hG _).2 rfl, Sub.comapSmIff2.2 hy⟩, rfl⟩⟩
end
/-- 改写证app与sub128换序 -/
theorem app36 (φ:M.Hom N) (G:M.Sub (ι ⊕ κ)) (A:M.Sub ι) :
    φ.app κ (sub128 G A) = sub128 (φ.app _ G) (φ.app ι A) := by
  rw [sub128, φ.app_map, φ.appE, φ.app_comap, sub128]
/-- 改写证app与sub126换序 -/
theorem app32 (φ:M.Hom N) (G:M.Sub (ι ⊕ κ)) (B:M.Sub κ) :
    φ.app ι (sub126 G B) = sub126 (φ.app _ G) (φ.app κ B) := by
  rw [sub126, φ.app_map, φ.appE, φ.app_comap, sub126]
/-- 用下确界定义sub119 -/
def sub119 (ι:Type) [Fintype ι] (Γ:M.Sub (Unit ⊕ Unit)):M.Sub (ι ⊕ ι) :=
  Finset.univ.inf fun i => evalEqZero Γ (.inl i) (.inr i)
/-- 属于(sub119 ι Γ).1的判据 -/
theorem InrInl4.inrIff7 {Γ:M.Sub (Unit ⊕ Unit)} {f} (h:InrInl4 Γ f) (x) :
    x ∈ (sub119 ι Γ).1 ↔ (fun i => x (.inr i)) = f.compLeft ι fun i => x (.inl i) := by
  simp only [sub119, Sub.infE, Submodule.mem_finsetInf, Finset.mem_univ, forall_const, h.iffSub6]
  exact funext_iff.symm
/-- 化简证app与sub119换序 -/
theorem app27 (φ:M.Hom N) (Γ:M.Sub (Unit ⊕ Unit)):φ.app _ (sub119 ι Γ) = sub119 ι (φ.app _ Γ) := by
  simp only [sub119, φ.appEqInf, app50]
/-- 用映射定义sub115 -/
def sub115 (Γ:κ → ι → M.Sub (Unit ⊕ Unit)):M.Sub (ι ⊕ κ) :=
  (Finset.univ.inf fun p:κ × ι => evalEqZero (Γ p.1 p.2) (Sum.inl p.2:ι ⊕ κ × ι) (.inr p)).map
    (Matrix.fromRows (selA R Sum.inl) (Matrix.fromCols 0 (selA R Prod.fst).transpose))
/-- 逐项证属于(sub115 Γ).1的判据 -/
theorem inrIff8 {Γ:κ → ι → M.Sub (Unit ⊕ Unit)} {f:κ → ι → M.W →ₗ[R] M.W}
    (h: ∀ k i, InrInl4 (Γ k i) (f k i)) (x) :
    x ∈ (sub115 Γ).1 ↔ ∀ k, x (.inr k) = ∑ i, f k i (x (.inl i)) := by
  have fibre: ∀ (z:κ × ι → M.W) k, arAct M.W (selA R Prod.fst).transpose z k = ∑ i, z (k, i) := fun z k => by
    classical
    simp [arEqSum, selA, Fintype.sum_prod_type_right]
  simp only [sub115, Sub.specIffTop, Sub.infE, Submodule.mem_finsetInf, Finset.mem_univ, forall_const,
    (h _ _).iffSub6, arEqElim, arAct6, arEqZero, zero_add, arAct7]
  constructor
  · rintro ⟨y, hy, rfl⟩ k
    exact (fibre _ k).trans (Finset.sum_congr rfl fun i _ => hy (k, i))
  · intro hx
    refine ⟨Sum.elim (fun i => x (.inl i)) fun p => f p.1 p.2 (x (.inl p.2)), fun _ => rfl, funext fun k => ?_⟩
    cases k with
    | inl i => rfl
    | inr k => exact (fibre _ k).trans (hx k).symm
/-- 选取Γ满足InrInl4 -/
theorem recNe {A B:M.Sub Unit} (h:IsCompl A B): ∃ (Γ:M.Sub (Unit ⊕ Unit)) (e:M.W →ₗ[R] M.W),
    InrInl4 Γ e ∧ ∀ w v, v = e w ↔ (fun _ => v) ∈ A.1 ∧ (fun _ => w-v) ∈ B.1 := by
  let Γ:M.Sub (Unit ⊕ Unit) := A.comap (selA R Sum.inr) ⊓ B.comap (selA R Sum.inl-selA R Sum.inr)
  have mem: ∀ x, x ∈ Γ.1 ↔ x ∘ Sum.inr ∈ A.1 ∧ x ∘ Sum.inl-x ∘ Sum.inr ∈ B.1 := fun x =>
    and_congr Sub.comapSmIff2 (by rw [SetLike.mem_coe, Sub.sysActIff, arAct8, arAct7, arAct7])
  have total:Γ.map (selA R Sum.inl) = ⊤ := top_unique fun y hy => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (h.sup_eq_top.ge hy)
    exact Sub.selIff.2 ⟨Sum.elim (a+b) a, (mem _).2 ⟨ha, by simpa using hb⟩, rfl⟩
  have single:Γ ⊓ Sub.comap (selA R Sum.inl) ⊥ = ⊥ := bot_unique fun x hx => by
    have left:x ∘ Sum.inl = 0 := Sub.comapSmIff2.1 hx.2
    obtain ⟨ha, hb⟩ := (mem x).1 hx.1
    have right:x ∘ Sum.inr = 0 := h.inf_eq_bot.le ⟨ha, by simpa [left] using hb⟩
    funext k
    cases k
    exacts [congrFun left _, congrFun right _]
  obtain ⟨e, he⟩ := exLinProj total single
  exact ⟨Γ, e, he, fun w v => (he (Sum.elim (fun _ => w) fun _ => v)).symm.trans (mem _)⟩
end APF.CompLeftRows
end
end

/- P.M63154 -/
section
open scoped BigOperators
noncomputable section
namespace APF.CompLeftRows
universe u
section Over
variable {R X Y Q X' Y' Q':Type*} [CommRing R] [AddCommGroup X] [Module R X] [AddCommGroup Y] [Module R Y]
  [AddCommGroup Q] [Module R Q] [AddCommGroup X'] [Module R X'] [AddCommGroup Y'] [Module R Y']
  [AddCommGroup Q'] [Module R Q']
/-- 取evalEqZero3为(S.comap q).map j -/
def evalEqZero3 (j:X →ₗ[R] Y) (q:X →ₗ[R] Q) (S:Submodule R Q):Submodule R Y := (S.comap q).map j
variable {j:X →ₗ[R] Y} {q:X →ₗ[R] Q} {j':X' →ₗ[R] Y'} {q':X' →ₗ[R] Q'}
/-- 用S≤T刻画evalEqZero3 -/
theorem valLeOne8 (hj:Function.Injective j) (hq:Function.Surjective q) {S T:Submodule R Q} :
    evalEqZero3 j q S ≤ evalEqZero3 j q T ↔ S ≤ T := by
  rw [evalEqZero3, evalEqZero3, Submodule.map_le_map_iff_of_injective hj, Submodule.comap_le_comap_iff_of_surjective hq]
/-- 证明evalEqZero3保持交 -/
theorem above2 (hj:Function.Injective j) (S T:Submodule R Q) :
    evalEqZero3 j q (S ⊓ T) = evalEqZero3 j q S ⊓ evalEqZero3 j q T := by
  rw [evalEqZero3, Submodule.comap_inf, Submodule.map_inf _ hj, evalEqZero3, evalEqZero3]
/-- 整理evalEqZero3与map的次序 -/
theorem bot31 (Z:Submodule R X):evalEqZero3 j q (Z.map q) = Z.map j ⊔ evalEqZero3 j q ⊥ := by
  rw [evalEqZero3, Submodule.comap_map_eq, Submodule.map_sup, evalEqZero3, Submodule.comap_bot]
/-- 证明evalEqZero3保持并 -/
theorem aboveE (hq:Function.Surjective q) (S T:Submodule R Q) :
    evalEqZero3 j q (S ⊔ T) = evalEqZero3 j q S ⊔ evalEqZero3 j q T := by
  have image:S ⊔ T = (S.comap q ⊔ T.comap q).map q := by
    rw [Submodule.map_sup, Submodule.map_comap_eq_of_surjective hq, Submodule.map_comap_eq_of_surjective hq]
  rw [image, bot31, Submodule.map_sup]
  exact sup_eq_left.2 (le_sup_of_le_left (Submodule.map_mono (Submodule.comap_mono bot_le)))
/-- 用交与并展开evalEqZero3 -/
theorem comapEqBot (Z:Submodule R Y):evalEqZero3 j q ((Z.comap j).map q) = Z ⊓ evalEqZero3 j q ⊤ ⊔ evalEqZero3 j q ⊥ := by
  rw [bot31, Submodule.map_comap_eq, inf_comm, evalEqZero3, evalEqZero3, Submodule.comap_top, Submodule.map_top]
variable {a:Q →ₗ[R] Q'} {b:X →ₗ[R] X'} {c:Y →ₗ[R] Y'}
/-- 将evalEqZero3化为并 -/
theorem subE7 (hq:Function.Surjective q) (hab:a ∘ₗ q = q' ∘ₗ b) (hcb:c ∘ₗ j = j' ∘ₗ b)
    (S:Submodule R Q):evalEqZero3 j' q' (S.map a) = (evalEqZero3 j q S).map c ⊔ evalEqZero3 j' q' ⊥ := by
  have image:S.map a = ((S.comap q).map b).map q' := by
    rw [← Submodule.map_comp, ← hab, Submodule.map_comp, Submodule.map_comap_eq_of_surjective hq]
  rw [image, bot31, ← Submodule.map_comp, ← hcb, Submodule.map_comp, evalEqZero3, evalEqZero3]
/-- 将evalEqZero3化为交 -/
theorem comap8 (hj':Function.Injective j') (hab:a ∘ₗ q = q' ∘ₗ b) (hcb:c ∘ₗ j = j' ∘ₗ b)
    (S:Submodule R Q'):evalEqZero3 j q (S.comap a) = (evalEqZero3 j' q' S).comap c ⊓ evalEqZero3 j q ⊤ := by
  have preimage:(S.comap a).comap q = ((evalEqZero3 j' q' S).comap c).comap j := by
    rw [← Submodule.comap_comp, hab, ← Submodule.comap_comp, hcb, Submodule.comap_comp, Submodule.comap_comp, evalEqZero3,
      Submodule.comap_map_eq_of_injective hj']
  rw [evalEqZero3, preimage, Submodule.map_comap_eq, inf_comm, evalEqZero3, evalEqZero3, Submodule.comap_top, Submodule.map_top]
end Over
section TruncCarrier
variable {R:Type} [CommRing R] {W:Type u} [AddCommGroup W] [Module R W] {ι ι' κ:Type}
/-- 由toFun构造toFunMapAdd4 -/
def toFunMapAdd4 (A:Submodule R (κ → W)) (ι:Type):(ι → A) →ₗ[R] (ι × κ → W) where
  toFun y p := (y p.1).1 p.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- 逐点证toFunMapAdd4为单射 -/
theorem inj69 (A:Submodule R (κ → W)):Function.Injective (toFunMapAdd4 A ι) :=
  fun _ _ e => funext fun i => Subtype.ext (funext fun k => congrFun e (i, k))
/-- 子模系中q.compLeft为满射 -/
theorem surjLeft {X Q:Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    {q:X →ₗ[R] Q} (hq:Function.Surjective q):Function.Surjective (q.compLeft ι) :=
  hq.comp_left
/-- 逐点证展开线性映射复合 -/
theorem arEqLeft [Fintype ι] {X Q:Type u} [AddCommGroup X] [Module R X] [AddCommGroup Q] [Module R Q]
    (q:X →ₗ[R] Q) (t:Matrix ι' ι R):arAct Q t ∘ₗ q.compLeft ι = q.compLeft ι' ∘ₗ arAct X t := by
  refine LinearMap.ext fun x => funext fun k => ?_
  simp [arEqSum]
open Classical in
/-- 由arEqSum推得arAct58 -/
theorem arAct58 [Fintype ι] [Fintype κ] (A:Submodule R (κ → W)) (t:Matrix ι' ι R) :
    arAct W (Matrix.kroneckerMap (· * ·) t (1:Matrix κ κ R)) ∘ₗ toFunMapAdd4 A ι = toFunMapAdd4 A ι' ∘ₗ arAct A t := by
  refine LinearMap.ext fun x => funext fun p => ?_
  simp [arEqSum, toFunMapAdd4, Fintype.sum_prod_type, Matrix.one_apply]
/-- 逐点证fun与arAct换序 -/
theorem arAct23 [Fintype ι] {I:Type} {V:I → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module R (V i)]
    (t:Matrix ι' ι R) (x:ι → ∀ i, V i) (i:I) :
    (fun k => arAct (∀ i, V i) t x k i) = arAct (V i) t fun k => x k i := by
  funext k
  simp [arEqSum]
end TruncCarrier
end APF.CompLeftRows
end
end

/- P.M31575 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 用add_mem_sup推出SmBotInfBotMem -/
theorem subGt22 {I:Type} (M:I → SMS.{u} R):SmBotInfBotMem R (∀ i, (M i).W)
    fun ι => {A | ∃ S: ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1} where
  bot_mem ι _ := ⟨fun _ => ⊥, fun x => ⟨fun hx i => funext fun k => congrFun (congrFun hx k) i,
    fun hx => funext fun k => funext fun i => congrFun (hx i) k⟩⟩
  inf_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    exact ⟨fun i => S i ⊓ T i, fun x => (and_congr (hS x) (hT x)).trans forall_and.symm⟩
  sup_mem := by
    rintro ι _ A B ⟨S, hS⟩ ⟨T, hT⟩
    refine ⟨fun i => S i ⊔ T i, fun x => Submodule.mem_sup.trans ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, z, hz, rfl⟩ i
      exact Submodule.add_mem_sup ((hS y).1 hy i) ((hT z).1 hz i)
    · choose y hy z hz e using fun i => Submodule.mem_sup.1 (hx i)
      exact ⟨fun k i => y i k, (hS _).2 hy, fun k i => z i k, (hT _).2 hz,
        funext fun k => funext fun i => congrFun (e i) k⟩
  map_mem := by
    rintro ι κ _ _ t A ⟨S, hS⟩
    refine ⟨fun i => (S i).map t, fun x => ⟨?_, fun hx => ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩ i
      exact ⟨_, (hS y).1 hy i, (CompLeftRows.arAct23 t y i).symm⟩
    · choose y hy e using hx
      exact ⟨fun k i => y i k, (hS _).2 hy,
        funext fun k => funext fun i => congrFun ((CompLeftRows.arAct23 t (fun k i => y i k) i).trans (e i)) k⟩
  aMemComap := by
    rintro ι κ _ _ t B ⟨S, hS⟩
    refine ⟨fun i => (S i).comap t, fun x => (hS _).trans (forall_congr' fun i => ?_)⟩
    rw [CompLeftRows.arAct23, Sub.sysActIff]
/-- 由srMap构造prodSubms -/
def prodSubms {I:Type} (M:I → SMS.{u} R):SMS.{u} R := srMap (∀ i, (M i).W)
  (fun ι => {A | ∃ S: ∀ i, (M i).Sub ι, ∀ x, x ∈ A ↔ ∀ i, (fun k => x k i) ∈ (S i).1}) (subGt22 M)
/-- 用条件集定义smQuotient3 -/
def smQuotient3 (A B:M.Sub κ) {ι:Type} (S:Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)):Set (ι × κ → M.W) :=
  {x | ∃ h: ∀ i, (fun k => x (i, k)) ∈ A.1, (fun i => Submodule.Quotient.mk ⟨_, h i⟩) ∈ S}
omit [Fintype κ] in
/-- 推出x+y∈smQuotient3 A B S -/
theorem addQuotient (A B:M.Sub κ) {ι:Type} (S:Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    {x y} (hx:x ∈ smQuotient3 A B S) (hy:y ∈ smQuotient3 A B S):x+y ∈ smQuotient3 A B S := by
  obtain ⟨h, hx⟩ := hx
  obtain ⟨h', hy⟩ := hy
  exact ⟨fun i => A.1.add_mem (h i) (h' i), S.add_mem hx hy⟩
omit [Fintype κ] in
/-- 推出0∈smQuotient3 A B S -/
theorem zeroQuotient (A B:M.Sub κ) {ι:Type} (S:Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    0 ∈ smQuotient3 A B S := ⟨fun _ => A.1.zero_mem, S.zero_mem⟩
omit [Fintype κ] in
/-- 推出c•x∈smQuotient3 A B S -/
theorem smQuotientMem (A B:M.Sub κ) {ι:Type} (S:Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype))
    (c:R) {x} (hx:x ∈ smQuotient3 A B S):c • x ∈ smQuotient3 A B S := by
  obtain ⟨h, hx⟩ := hx
  exact ⟨fun i => A.1.smul_mem c (h i), S.smul_mem c hx⟩
/-- 构造子模sm129 -/
def sm129 (A B:M.Sub κ) {ι:Type} (S:Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    Submodule R (ι × κ → M.W) := {
  carrier := smQuotient3 A B S, add_mem' := addQuotient A B S
  zero_mem' := zeroQuotient A B S
  smul_mem' := smQuotientMem A B S }
section appA9
variable (A B:M.Sub κ) {ι ι':Type}
omit [Fintype κ] in
/-- 用外延性求sm129的值 -/
private theorem smEqComap2 (S:Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    sm129 A B S = CompLeftRows.evalEqZero3 (CompLeftRows.toFunMapAdd4 A.1 ι) ((B.1.comap A.1.subtype).mkQ.compLeft ι) S :=
  Submodule.ext fun _ => ⟨fun ⟨h, hx⟩ => ⟨fun i => ⟨_, h i⟩, hx, rfl⟩, fun ⟨y, hy, e⟩ => e ▸ ⟨fun i => (y i).2, hy⟩⟩
omit [Fintype κ] in
/-- 子模系中mkQ为满射 -/
private theorem surjComap (ι:Type):Function.Surjective ((B.1.comap A.1.subtype).mkQ.compLeft ι) :=
  CompLeftRows.surjLeft (Submodule.mkQ_surjective _)
omit [Fintype κ] in
/-- 改写证sm129的等价判据 -/
private theorem smIff46 {S T:Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)} :
    sm129 A B S ≤ sm129 A B T ↔ S ≤ T := by
  rw [smEqComap2, smEqComap2, CompLeftRows.valLeOne8 (CompLeftRows.inj69 _) (surjComap A B ι)]
omit [Fintype κ] in
/-- 证明sm129保持交 -/
private theorem smId163 (S T:Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    sm129 A B (S ⊓ T) = sm129 A B S ⊓ sm129 A B T := by
  rw [smEqComap2, smEqComap2, smEqComap2, CompLeftRows.above2 (CompLeftRows.inj69 _)]
omit [Fintype κ] in
/-- 证明sm129保持并 -/
private theorem sm121 (S T:Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    sm129 A B (S ⊔ T) = sm129 A B S ⊔ sm129 A B T := by
  simp only [smEqComap2, CompLeftRows.aboveE (surjComap A B ι)]
omit [Fintype κ] in
/-- 用量化式刻画x∈sm129 A B⊤ -/
private theorem smIff85 {x:ι × κ → M.W}:x ∈ sm129 A B ⊤ ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
omit [Fintype κ] in
/-- 逐点证属于sm129的判据 -/
private theorem iffSm (hBA:B.1 ≤ A.1) {x:ι × κ → M.W} :
    x ∈ sm129 A B ⊥ ↔ ∀ i, (fun k => x (i, k)) ∈ B.1 :=
  ⟨fun ⟨_, hx⟩ i => (Submodule.Quotient.mk_eq_zero (B.1.comap A.1.subtype)).1 (congrFun hx i),
    fun h => ⟨fun i => hBA (h i), funext fun i => (Submodule.Quotient.mk_eq_zero _).2 (h i)⟩⟩
/-- 用量化式刻画x -/
private theorem subIff7 [Fintype ι] {x:ι × κ → M.W} :
    x ∈ ((Sub.pi fun _:ι => A).comap (selA R Prod.swap)).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.comapSmIff2.trans Sub.smsIff
/-- 计算sm129在顶元处的值 -/
private theorem sm420 [Fintype ι] :
    sm129 A B (ι := ι) ⊤ = ((Sub.pi fun _:ι => A).comap (selA R Prod.swap)).1 :=
  Submodule.ext fun _ => (smIff85 A B).trans (subIff7 A).symm
/-- 计算sm129在底元处的值 -/
private theorem sm386 [Fintype ι] (hBA:B ≤ A) :
    sm129 A B (ι := ι) ⊥ = ((Sub.pi fun _:ι => B).comap (selA R Prod.swap)).1 :=
  Submodule.ext fun _ => (iffSm A B hBA).trans (subIff7 B).symm
open Classical in
/-- 将sm129化为并 -/
private theorem smId110 [Fintype ι] (t:Matrix ι' ι R) (S:Submodule R (ι → A.1 ⧸ B.1.comap A.1.subtype)) :
    sm129 A B (S.map (arAct _ t)) =
      (sm129 A B S).map (arAct M.W (Matrix.kroneckerMap (· * ·) t (1:Matrix κ κ R))) ⊔ sm129 A B ⊥ := by
  simp only [smEqComap2]
  exact CompLeftRows.subE7 (surjComap A B ι) (CompLeftRows.arEqLeft _ t) (CompLeftRows.arAct58 _ t) S
open Classical in
/-- 将sm129化为交 -/
private theorem sm153 [Fintype ι] (t:Matrix ι' ι R) (S:Submodule R (ι' → A.1 ⧸ B.1.comap A.1.subtype)) :
    sm129 A B (S.comap (arAct _ t)) =
      (sm129 A B S).comap (arAct M.W (Matrix.kroneckerMap (· * ·) t (1:Matrix κ κ R))) ⊓ sm129 A B ⊤ := by
  simp only [smEqComap2]
  exact CompLeftRows.comap8 (CompLeftRows.inj69 _) (CompLeftRows.arEqLeft _ t) (CompLeftRows.arAct58 _ t) S
omit [Fintype κ] in
/-- 选取S实现sm129 A B S等式 -/
private theorem sm116 (X:Submodule R (ι × κ → M.W)) :
    ∃ S, sm129 A B S = X ⊓ sm129 A B ⊤ ⊔ sm129 A B ⊥ := by
  simp only [smEqComap2]
  exact ⟨_, CompLeftRows.comapEqBot X⟩
end appA9
/-- 用prop推出SmBotInfBotMem -/
theorem comapGtSm (A B:M.Sub κ) (hBA:B ≤ A):SmBotInfBotMem R (A.1 ⧸ B.1.comap A.1.subtype)
    fun ι => {S | sm129 A B S ∈ M.D (ι × κ)} := by
  have top: ∀ ι [Fintype ι], sm129 A B ⊤ ∈ M.D (ι × κ) := fun ι _ => by
    rw [sm420]
    exact Subtype.prop _
  have bot: ∀ ι [Fintype ι], sm129 A B ⊥ ∈ M.D (ι × κ) := fun ι _ => by
    rw [sm386 A B hBA]
    exact Subtype.prop _
  refine ⟨bot, fun hS hT => ?_, fun hS hT => ?_, fun t _ hS => ?_, fun t _ hS => ?_⟩ <;> rw [Set.mem_ofPred_eq]
  · exact smId163 A B _ _ ▸ M.inf_mem hS hT
  · exact sm121 A B _ _ ▸ M.sup_mem hS hT
  · exact smId110 A B t _ ▸ M.sup_mem (M.map_mem _ hS) (bot _)
  · exact sm153 A B t _ ▸ M.inf_mem (M.comap_mem _ hS) (top _)
/-- 由srMap构造sNeMass -/
def sNeMass (A B:M.Sub κ) (hBA:B ≤ A):SMS.{u} R :=
  srMap (A.1 ⧸ B.1.comap A.1.subtype) (fun ι => {S | sm129 A B S ∈ M.D (ι × κ)}) (comapGtSm A B hBA)
/-- 取各投影逆像之交 -/
def prodSubmsSub {I:Type} {M:I → SMS.{u} R} {ι:Type} (S: ∀ i, (M i).Sub ι):(prodSubms M).Sub ι :=
  ⟨(⨅ i, (S i).1.comap ((LinearMap.proj i:(∀ i, (M i).W) →ₗ[R] (M i).W).compLeft ι) :
    Submodule R (ι → ∀ i, (M i).W)), S, fun _ => Submodule.mem_iInf _⟩
section appA8
variable {I:Type} {N:I → SMS.{u} R}
omit [Fintype ι] in
/-- 属于(prodSubmsSub S).1的判据 -/
theorem iffInf2 {S: ∀ i, (N i).Sub ι} {x}:x ∈ (prodSubmsSub S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  Submodule.mem_iInf (M := ι → ∀ i, (N i).W) _
omit [Fintype ι] in
/-- 选取y满足等价条件 -/
private theorem subIff44 (i:I) (x:ι → (N i).W) :
    ∃ y:ι → ∀ i, (N i).W, ∀ S: ∀ i, (N i).Sub ι, y ∈ (prodSubmsSub S).1 ↔ x ∈ (S i).1 := by
  classical
  refine ⟨fun k => Pi.single i (x k), fun S => iffInf2.trans ⟨fun h => by simpa using h i, fun h j => ?_⟩⟩
  rcases eq_or_ne j i with rfl | hj
  · simpa using h
  · simp only [Pi.single_eq_of_ne hj]
    exact (S j).1.zero_mem
omit [Fintype ι] in
/-- 逐点证prodSubmsSub为双射 -/
theorem bijSub:Function.Bijective (prodSubmsSub:(∀ i, (N i).Sub ι) → (prodSubms N).Sub ι) := by
  refine ⟨fun S T e => funext fun i => Sub.ext fun x => ?_,
    fun ⟨A, S, hS⟩ => ⟨S, Sub.ext fun x => iffInf2.trans (hS x).symm⟩⟩
  obtain ⟨y, hy⟩ := subIff44 i x
  rw [← hy, ← hy, e]
/-- 用S≤T刻画prodSubmsSub -/
theorem iffSubIffSub {S T: ∀ i, (N i).Sub ι}:prodSubmsSub S ≤ prodSubmsSub T ↔ S ≤ T := by
  refine ⟨fun h i x hx => ?_, fun h x hx => iffInf2.2 fun i => h i (iffInf2.1 hx i)⟩
  obtain ⟨y, hy⟩ := subIff44 i x
  exact (hy T).1 (h ((hy S).2 hx))
/-- 用保序双射给出序同构 -/
private def subSubmSys2:(∀ i, (N i).Sub ι) ≃o (prodSubms N).Sub ι := ⟨Equiv.ofBijective prodSubmsSub bijSub, iffSubIffSub⟩
/-- 证明prodSubmsSub保持交 -/
theorem mapInfSubEq (S T: ∀ i, (N i).Sub ι):prodSubmsSub (S ⊓ T) = prodSubmsSub S ⊓ prodSubmsSub T := subSubmSys2.map_inf S T
/-- 证明prodSubmsSub保持并 -/
theorem mapSupSubEq (S T: ∀ i, (N i).Sub ι):prodSubmsSub (S ⊔ T) = prodSubmsSub S ⊔ prodSubmsSub T := subSubmSys2.map_sup S T
/-- 子模系中prodSubmsSub为顶元 -/
theorem subEqTop8:prodSubmsSub (⊤ : ∀ i, (N i).Sub ι) = ⊤ := subSubmSys2.map_top
/-- 子模系中prodSubmsSub为底元 -/
theorem subEqBot11:prodSubmsSub (⊥ : ∀ i, (N i).Sub ι) = ⊥ := subSubmSys2.map_bot
/-- 逐点，把prodSubmsSub化为映射 -/
theorem subTheoreGt (t:Matrix κ ι R) (S: ∀ i, (N i).Sub ι):prodSubmsSub (fun i => (S i).map t) = (prodSubmsSub S).map t := by
  refine Sub.ext fun x => iffInf2.trans ⟨fun hx => ?_, ?_⟩
  · choose y hy e using hx
    exact ⟨fun k i => y i k, iffInf2.2 hy,
      funext fun k => funext fun i => congrFun ((CompLeftRows.arAct23 t (fun k i => y i k) i).trans (e i)) k⟩
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, iffInf2.1 hy i, (CompLeftRows.arAct23 t y i).symm⟩
/-- 把prodSubmsSub化为逆像 -/
theorem comapSm9 (t:Matrix κ ι R) (S: ∀ i, (N i).Sub κ) :
    prodSubmsSub (fun i => (S i).comap t) = (prodSubmsSub S).comap t :=
  Sub.ext fun x => iffInf2.trans <| (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ (S i).1) (CompLeftRows.arAct23 t x i).symm)).trans (Sub.sysActIff.trans iffInf2).symm
/-- 取sub52为A.2.choose i -/
def sub52 (A:(prodSubms N).Sub ι) (i:I):(N i).Sub ι := A.2.choose i
omit [Fintype ι] in
/-- 推出prodSubmsSub (sub52 A)=A -/
theorem aE11 (A:(prodSubms N).Sub ι):prodSubmsSub (sub52 A) = A :=
  Sub.ext fun x => iffInf2.trans (A.2.choose_spec x).symm
omit [Fintype ι] in
/-- 推出sub52 (prodSubmsSub S)=S -/
theorem sE10 (S: ∀ i, (N i).Sub ι):sub52 (prodSubmsSub S) = S := bijSub.1 (aE11 _)
/-- 由A和B构造prodSubms2 -/
def Hom.prodSubms2 (φ: ∀ i, M.Hom (N i)):M.Hom (prodSubms N) where
  app ι _ :=
    { toFun A := prodSubmsSub fun i => (φ i).app ι A
      map_sup' A B := by rw [← mapSupSubEq]; congr; funext i; exact (φ i).appE3 A B
      map_inf' A B := by rw [← mapInfSubEq]; congr; funext i; exact (φ i).appE A B
      map_top' := by rw [← subEqTop8]; congr; funext i; exact (φ i).appEqTop
      map_bot' := by rw [← subEqBot11]; congr; funext i; exact (φ i).appEqBot }
  app_map t A := (congrArg prodSubmsSub (funext fun i => (φ i).app_map t A)).trans (subTheoreGt t _)
  app_comap t A := (congrArg prodSubmsSub (funext fun i => (φ i).app_comap t A)).trans (comapSm9 t _)
/-- 按定义，把app化为prodSubmsSub -/
theorem Hom.prodEqApp (φ: ∀ i, M.Hom (N i)) (A:M.Sub ι):(Hom.prodSubms2 φ).app ι A = prodSubmsSub fun i => (φ i).app ι A := rfl
/-- 选取φ实现φ.app等式 -/
theorem app19 (i:I): ∃ φ:(prodSubms N).Hom (N i), ∀ ι [Fintype ι] S, φ.app ι (prodSubmsSub S) = S i := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨fun A => sub52 A i, fun A B => ?_⟩, fun A B => ?_⟩, ?_, ?_⟩, fun t A => ?_, fun t A => ?_⟩,
    fun ι _ S => congrFun (sE10 S) i⟩
  · rw [← aE11 A, ← aE11 B, ← mapSupSubEq]
    simp only [sE10, Pi.sup_apply]
  · rw [← aE11 A, ← aE11 B, ← mapInfSubEq]
    simp only [sE10, Pi.inf_apply]
  · rw [← subEqTop8]
    exact congrFun (sE10 _) i
  · rw [← subEqBot11]
    exact congrFun (sE10 _) i
  · change sub52 (A.map t) i = (sub52 A i).map t
    rw [← aE11 A, ← subTheoreGt, sE10, sE10]
  · change sub52 (A.comap t) i = (sub52 A i).comap t
    rw [← aE11 A, ← comapSm9, sE10, sE10]
end appA8
section Matrix2g
variable {A B:M.Sub κ} {hBA:B ≤ A}
/-- 组合Sub数据得到sub58 -/
def sub58 (S:(sNeMass A B hBA).Sub ι):M.Sub (ι × κ) := ⟨sm129 A B S.1, S.2⟩
/-- 用逆像定义mvPIffEval -/
def Sub.mvPIffEval (ι:Type) [Fintype ι] (A:M.Sub κ):M.Sub (ι × κ) := (Sub.pi fun _:ι => A).comap (selA R Prod.swap)
/-- 属于A.mvPIffEval的判据 -/
theorem Sub.subIff7 {A:M.Sub κ} {x}:x ∈ (A.mvPIffEval ι).1 ↔ ∀ i, (fun k => x (i, k)) ∈ A.1 :=
  Sub.comapSmIff2.trans Sub.smsIff
/-- 推出sub58 S≤sub58 T↔S≤T -/
theorem iffSmIffSub {S T:(sNeMass A B hBA).Sub ι}:sub58 S ≤ sub58 T ↔ S ≤ T := smIff46 A B
/-- 逐点证sub58保持交 -/
theorem subtypeSmEq2 (S T:(sNeMass A B hBA).Sub ι):sub58 (S ⊓ T) = sub58 S ⊓ sub58 T :=
  Subtype.ext (smId163 A B S.1 T.1)
/-- 逐点证sub58保持并 -/
theorem subtypeSmEq3 (S T:(sNeMass A B hBA).Sub ι):sub58 (S ⊔ T) = sub58 S ⊔ sub58 T :=
  Subtype.ext (sm121 A B S.1 T.1)
/-- 将sub58的顶元值化为mvPIffEval -/
theorem subE24:sub58 (⊤ : (sNeMass A B hBA).Sub ι) = A.mvPIffEval ι := Subtype.ext (sm420 A B)
/-- 将sub58的底元值化为mvPIffEval -/
theorem subE27:sub58 (⊥ : (sNeMass A B hBA).Sub ι) = B.mvPIffEval ι := Subtype.ext (sm386 A B hBA)
open Classical in
/-- 用外延性，将sub58化为并 -/
theorem mat187 {ι':Type} [Fintype ι'] (t:Matrix ι' ι R) (S:(sNeMass A B hBA).Sub ι) :
    sub58 (S.map t) = (sub58 S).map (Matrix.kroneckerMap (· * ·) t (1:Matrix κ κ R)) ⊔ B.mvPIffEval ι' :=
  Subtype.ext ((smId110 A B t S.1).trans (congrArg _ (sm386 A B hBA)))
open Classical in
/-- 用外延性，将sub58化为交 -/
theorem comapSm22 {ι':Type} [Fintype ι'] (t:Matrix ι' ι R) (S:(sNeMass A B hBA).Sub ι') :
    sub58 (S.comap t) = (sub58 S).comap (Matrix.kroneckerMap (· * ·) t (1:Matrix κ κ R)) ⊓ A.mvPIffEval ι :=
  Subtype.ext ((sm153 A B t S.1).trans (congrArg _ (sm420 A B)))
/-- 选取S实现sub58 S等式 -/
theorem exSub9 (hBA:B ≤ A) (X:M.Sub (ι × κ)) :
    ∃ S:(sNeMass A B hBA).Sub ι, sub58 S = X ⊓ A.mvPIffEval ι ⊔ B.mvPIffEval ι := by
  obtain ⟨S, hS⟩ := sm116 A B X.1
  rw [sm420, sm386 A B hBA] at hS
  have mem:sm129 A B S ∈ M.D (ι × κ) := Set.mem_of_eq_of_mem hS (X ⊓ A.mvPIffEval ι ⊔ B.mvPIffEval ι).2
  exact ⟨⟨S, mem⟩, Subtype.ext hS⟩
/-- 取值为(exSub9 hBA X).choose -/
def sub67 (hBA:B ≤ A) (X:M.Sub (ι × κ)):(sNeMass A B hBA).Sub ι := (exSub9 hBA X).choose
/-- 用交与并展开sub58 -/
theorem exSubInjEq (X:M.Sub (ι × κ)):sub58 (sub67 hBA X) = X ⊓ A.mvPIffEval ι ⊔ B.mvPIffEval ι :=
  (exSub9 hBA X).choose_spec
/-- 双向比较证sub58为单射 -/
private theorem injSub2:Function.Injective (sub58:(sNeMass A B hBA).Sub ι → _) :=
  fun _ _ e => le_antisymm (iffSmIffSub.1 e.le) (iffSmIffSub.1 e.ge)
/-- 改写得sub58 (sub67 hBA X)=X -/
private theorem xE36 {X:M.Sub (ι × κ)} (hB:B.mvPIffEval ι ≤ X) (hA:X ≤ A.mvPIffEval ι) :
    sub58 (sub67 hBA X) = X := by rw [exSubInjEq, inf_eq_left.2 hA, sup_eq_left.2 hB]
/-- 推出B.mvPIffEval ι≤sub58 S -/
private theorem subBotLeLe (S:(sNeMass A B hBA).Sub ι):B.mvPIffEval ι ≤ sub58 S :=
  subE27.ge.trans (iffSmIffSub.2 bot_le)
/-- 推出sub58 S≤A.mvPIffEval ι -/
private theorem leTopSubLe (S:(sNeMass A B hBA).Sub ι):sub58 S ≤ A.mvPIffEval ι :=
  (iffSmIffSub.2 le_top).trans subE24.le
/-- 改写得sub67 hBA X≤sub67 hBA Y -/
theorem supLeSupRightInfLeInfRightLe {X Y:M.Sub (ι × κ)} (h:X ≤ Y):sub67 hBA X ≤ sub67 hBA Y :=
  iffSmIffSub.1 (by rw [exSubInjEq, exSubInjEq]; exact sup_le_sup_right (inf_le_inf_right _ h) _)
/-- 把φ.app化为mvPIffEval -/
private theorem Hom.app24 {N:SMS.{u} R} (φ:M.Hom N) (A:M.Sub κ) :
    φ.app _ (A.mvPIffEval ι) = (φ.app κ A).mvPIffEval ι := by rw [Sub.mvPIffEval, φ.app_comap, φ.appEqSub, Sub.mvPIffEval]
/-- 整理sub58与app的次序 -/
theorem Hom.tagEqMul {N:SMS.{u} R} (φ:M.Hom N) (hBA:B ≤ A) {A' B':N.Sub κ} (hA:φ.app κ A = A')
    (hB:φ.app κ B = B') (h':B' ≤ A'): ∃ ψ:(sNeMass A B hBA).Hom (sNeMass A' B' h'),
      ∀ ι [Fintype ι] S, sub58 (ψ.app ι S) = φ.app _ (sub58 S) := by
  subst hA hB
  have trace: ∀ ι [Fintype ι] (S:(sNeMass A B hBA).Sub ι), ∃ T:(sNeMass _ _ h').Sub ι, sub58 T = φ.app _ (sub58 S) :=
    fun ι _ S => ⟨_, xE36 ((φ.app24 B).ge.trans (φ.mono (subBotLeLe S)))
      ((φ.mono (leTopSubLe S)).trans (φ.app24 A).le)⟩
  choose ψ lift using trace
  refine ⟨⟨fun ι _ => ⟨⟨⟨ψ ι, fun S T => injSub2 ?_⟩,
    fun S T => injSub2 ?_⟩, injSub2 ?_, injSub2 ?_⟩,
    fun t S => injSub2 ?_, fun t S => injSub2 ?_⟩, lift⟩
  · simp only [lift, subtypeSmEq3, appE3]
  · simp only [lift, subtypeSmEq2, appE]
  · simp only [lift, subE24, app24]
  · simp only [lift, subE27, app24]
  · refine (lift _ _).trans ?_
    rw [mat187, mat187, appE3, φ.app_map, app24]
    exact congrArg (fun X => Sub.map _ X ⊔ _) (lift _ S).symm
  · refine (lift _ _).trans ?_
    rw [comapSm22, comapSm22, appE, φ.app_comap, app24]
    exact congrArg (fun X => Sub.comap _ X ⊓ _) (lift _ S).symm
/-- 选取b实现sub58等式 -/
theorem Action.tagEqMul {G:Type} [Group G] (a:Action G M) (hBA:B ≤ A) (hA: ∀ g, (a.hom g).app κ A = A)
    (hB: ∀ g, (a.hom g).app κ B = B): ∃ b:Action G (sNeMass A B hBA),
      ∀ g ι [Fintype ι] S, sub58 ((b.hom g).app ι S) = (a.hom g).app _ (sub58 S) := by
  choose ψ hψ using fun g => (a.hom g).tagEqMul hBA (hA g) (hB g) hBA
  refine ⟨⟨ψ, fun ι _ S => injSub2 ?_, fun g h ι _ S => injSub2 ?_⟩, hψ⟩
  · rw [hψ, a.one]
  · rw [hψ, hψ, hψ, a.mul]
end Matrix2g
/-- 选取Φ实现Φ.app等式 -/
theorem Hom.app40 {I:Type} {N N':I → SMS.{u} R} (φ: ∀ i, (N i).Hom (N' i)) :
    ∃ Φ:(prodSubms N).Hom (prodSubms N'), ∀ ι [Fintype ι] S, Φ.app ι (prodSubmsSub S) = prodSubmsSub fun i => (φ i).app ι (S i) := by
  choose π hπ using fun i => app19 (N := N) i
  exact ⟨Hom.prodSubms2 fun i => (φ i).comp (π i), fun ι _ S => by simp only [Hom.prodEqApp, Hom.app10, hπ]⟩
end SMS
end APF
end
end

/- P.M19394 -/
section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace APF
universe u
namespace SMS
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ]
/-- 要求存在Γ满足等价条件 -/
def InrInl6 (M:SMS.{u} R) (f:M.W →ₗ[R] M.W):Prop :=
  ∃ Γ ∈ M.D (Unit ⊕ Unit), ∀ x, x ∈ Γ ↔ x (.inr ()) = f (x (.inl ()))
/-- 用存在性刻画InrInl6 -/
private theorem iffEnd {f:M.W →ₗ[R] M.W}:M.InrInl6 f ↔ ∃ Γ, CompLeftRows.InrInl4 Γ f :=
  ⟨fun ⟨Γ, hΓ, h⟩ => ⟨⟨Γ, hΓ⟩, h⟩, fun ⟨Γ, h⟩ => ⟨Γ.1, Γ.2, h⟩⟩
/-- 子模系中有M.InrInl6 (f*g) -/
theorem InrInl6.mul {f g:Module.End R M.W} (hf:M.InrInl6 f) (hg:M.InrInl6 g):M.InrInl6 (f*g) := by
  obtain ⟨Γ, hΓ⟩ := iffEnd.1 hf
  obtain ⟨Δ, hΔ⟩ := iffEnd.1 hg
  exact iffEnd.2 ⟨_, hΓ.mul hΔ⟩
/-- 子模系中有M.InrInl6 (f+g) -/
theorem InrInl6.add {f g:Module.End R M.W} (hf:M.InrInl6 f) (hg:M.InrInl6 g):M.InrInl6 (f+g) := by
  obtain ⟨Γ, hΓ⟩ := iffEnd.1 hf
  obtain ⟨Δ, hΔ⟩ := iffEnd.1 hg
  exact iffEnd.2 ⟨_, hΓ.add hΔ⟩
/-- 验证代数映射满足M.InrInl6 -/
theorem algEnd2 (r:R):M.InrInl6 (algebraMap R (Module.End R M.W) r) :=
  iffEnd.2 ⟨_, CompLeftRows.algEnd r⟩
/-- 用条件集定义saEnd -/
def saEnd (M:SMS.{u} R):Subalgebra R (Module.End R M.W) := {
  carrier := {f | M.InrInl6 f}
  mul_mem' := InrInl6.mul, add_mem' := InrInl6.add
  algebraMap_mem' := algEnd2 }
/-- 映射属于M.D ι -/
theorem linMapMem (f:M.saEnd) (A:M.Sub ι):A.1.map (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := iffEnd.1 f.2
  exact CompLeftRows.smSubEq hΓ.inrIff7 A ▸ Subtype.prop _
/-- 取左复合映射的像 -/
def Sub.sub3 (f:M.saEnd) (A:M.Sub ι):M.Sub ι := ⟨A.1.map (LinearMap.compLeft f.1 ι), linMapMem f A⟩
/-- 逆像属于M.D ι -/
theorem comapMem4 (f:M.saEnd) (A:M.Sub ι):A.1.comap (LinearMap.compLeft f.1 ι) ∈ M.D ι := by
  obtain ⟨Γ, hΓ⟩ := iffEnd.1 f.2
  exact CompLeftRows.comapE12 hΓ.inrIff7 A ▸ Subtype.prop _
/-- 取左复合映射的逆像 -/
def Sub.sub18 (f:M.saEnd) (A:M.Sub ι):M.Sub ι := ⟨A.1.comap (LinearMap.compLeft f.1 ι), comapMem4 f A⟩
/-- 用存在性刻画y -/
theorem Sub.iffIffSub {f:M.saEnd} {A:M.Sub ι} {y} :
    y ∈ (A.sub3 f).1 ↔ ∃ x ∈ A.1, (fun i => f.1 (x i)) = y := Iff.rfl
/-- 用f.1刻画x∈(A.sub18 f).1 -/
theorem Sub.iffIffSub2 {f:M.saEnd} {A:M.Sub ι} {x} :
    x ∈ (A.sub18 f).1 ↔ (fun i => f.1 (x i)) ∈ A.1 := Iff.rfl
/-- 验证两映射为伽罗瓦连接 -/
theorem Sub.galConnectionSub (f:M.saEnd):GaloisConnection (Sub.sub3 (ι := ι) f) (Sub.sub18 f) :=
  fun _ _ => Submodule.map_le_iff_le_comap
/-- 推出A.sub3 (f*g)=(A.sub3 g).sub3 f -/
theorem Sub.mul15 (f g:M.saEnd) (A:M.Sub ι):A.sub3 (f*g) = (A.sub3 g).sub3 f :=
  Sub.ext fun _ => ⟨fun ⟨x, hx, e⟩ => ⟨_, ⟨x, hx, rfl⟩, e⟩, fun ⟨_, ⟨x, hx, e'⟩, e⟩ => ⟨x, hx, by subst e' e; rfl⟩⟩
/-- 用外延性得A.sub3 1=A -/
theorem Sub.aId4 (A:M.Sub ι):A.sub3 1 = A :=
  Sub.ext fun x => ⟨fun ⟨_, hy, e⟩ => e ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
/-- 子模系中有A.sub3 0=⊥ -/
theorem Sub.botE (A:M.Sub ι):A.sub3 0 = ⊥ := bot_unique fun _ ⟨_, _, e⟩ => e.symm
/-- 用并控制A.sub3 -/
theorem Sub.addBd11 (f g:M.saEnd) (A:M.Sub ι):A.sub3 (f+g) ≤ A.sub3 f ⊔ A.sub3 g := by
  rintro _ ⟨x, hx, rfl⟩
  exact Submodule.mem_sup.2 ⟨_, ⟨x, hx, rfl⟩, _, ⟨x, hx, rfl⟩, rfl⟩
/-- 用外延性，把sub3化为映射 -/
theorem Sub.subtySubmEq (f:M.saEnd) (t:Matrix κ ι R) (A:M.Sub ι) :
    (A.map t).sub3 f = (A.sub3 f).map t := Subtype.ext <| by
  change (A.1.map _).map _ = (A.1.map _).map _
  rw [← Submodule.map_comp, ← CompLeftRows.arEqLeft, Submodule.map_comp]
/-- 用外延性，把sub3化为幂 -/
theorem Sub.subMatEq4 (f:M.saEnd) (U:M.Sub Unit):(U.pow ι).sub3 f = (U.sub3 f).pow ι := by
  refine Sub.ext fun y => ⟨?_, fun hy => ?_⟩
  · rintro ⟨x, hx, rfl⟩
    exact Sub.evalSm3.2 fun i => ⟨_, Sub.evalSm3.1 hx i, rfl⟩
  · choose x hx e using Sub.evalSm3.1 hy
    exact ⟨fun i => x i (), Sub.evalSm3.2 hx, funext fun i => congrFun (e i) ()⟩
/-- 逐坐标求和定义线性映射 -/
def linProj (t:Matrix κ ι M.saEnd):(ι → M.W) →ₗ[R] (κ → M.W) :=
  LinearMap.pi fun k => ∑ i, (t k i).1 ∘ₗ LinearMap.proj i
omit [Fintype κ] in
/-- 将linProj t x k展开为求和 -/
theorem sum15 (t:Matrix κ ι M.saEnd) (x:ι → M.W) (k:κ):linProj t x k = ∑ i, (t k i).1 (x i) := by
  simp [linProj]
/-- 选取Γ满足等价条件 -/
theorem inrIff3 (t:Matrix κ ι M.saEnd) :
    ∃ Γ ∈ M.D (ι ⊕ κ), ∀ x, x ∈ Γ ↔ (fun k => x (.inr k)) = linProj t fun i => x (.inl i) := by
  choose Γ hΓ using fun k i => iffEnd.1 (t k i).2
  refine ⟨_, (CompLeftRows.sub115 Γ).2, fun x => (CompLeftRows.inrIff8 hΓ x).trans ?_⟩
  simp only [funext_iff, sum15]
/-- 推出A.1.map (linProj t)∈M.D κ -/
theorem memInrIffMem (t:Matrix κ ι M.saEnd) (A:M.Sub ι):A.1.map (linProj t) ∈ M.D κ := by
  obtain ⟨Γ, hΓ, mem⟩ := inrIff3 t
  exact CompLeftRows.smSubEq (G := ⟨Γ, hΓ⟩) mem A ▸ Subtype.prop _
/-- 推出B.1.comap (linProj t)∈M.D ι -/
theorem comapMem2 (t:Matrix κ ι M.saEnd) (B:M.Sub κ):B.1.comap (linProj t) ∈ M.D ι := by
  obtain ⟨Γ, hΓ, mem⟩ := inrIff3 t
  exact CompLeftRows.comapE12 (G := ⟨Γ, hΓ⟩) mem B ▸ Subtype.prop _
/-- 取线性投影下的像 -/
def Sub.sub34 (t:Matrix κ ι M.saEnd) (A:M.Sub ι):M.Sub κ := ⟨A.1.map (linProj t), memInrIffMem t A⟩
/-- 取线性投影下的逆像 -/
def Sub.sub53 (t:Matrix κ ι M.saEnd) (B:M.Sub κ):M.Sub ι := ⟨B.1.comap (linProj t), comapMem2 t B⟩
/-- 取存在见证及其条件 -/
def evalNeEqSm (f:M.saEnd):M.Sub (Unit ⊕ Unit) := ⟨f.2.choose, f.2.choose_spec.1⟩
/-- 属于(evalNeEqSm f).1的判据 -/
theorem comapIffInr {f:M.saEnd} {x}:x ∈ (evalNeEqSm f).1 ↔ x (.inr ()) = f.1 (x (.inl ())) := f.2.choose_spec.2 x
/-- 选取e满足Sub.sub3 -/
theorem mulEqSub {A B:M.Sub Unit} (h:IsCompl A B) :
    ∃ e:M.saEnd, e*e = e ∧ Sub.sub3 e ⊤ = A ∧ Sub.sub3 (1-e) ⊤ = B := by
  obtain ⟨Γ, e, hΓ, he⟩ := CompLeftRows.recNe h
  have fix: ∀ w, (fun _ => w) ∈ A.1 → w = e w := fun w hw => (he w w).2 ⟨hw, by rw [sub_self]; exact B.1.zero_mem⟩
  have kill: ∀ w, (fun _ => w) ∈ B.1 → 0 = e w := fun w hw => (he w 0).2 ⟨A.1.zero_mem, by rwa [sub_zero]⟩
  refine ⟨⟨e, iffEnd.2 ⟨Γ, hΓ⟩⟩, Subtype.ext (LinearMap.ext fun w => (fix _ ((he w _).1 rfl).1).symm),
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => (fix _ hy).symm⟩⟩,
    Sub.ext fun y => ⟨?_, fun hy => ⟨y, trivial, funext fun _ => sub_eq_self.2 (kill _ hy).symm⟩⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).1
  · rintro ⟨x, -, rfl⟩
    exact ((he (x ()) _).1 rfl).2
/-- 由同余性得e.1 (e.1 w)=e.1 w -/
private theorem linFunEq {e:M.saEnd} (he:e*e = e) (w:M.W):e.1 (e.1 w) = e.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val he) w
/-- 用外延性得e=e' -/
theorem eId7 {e e':M.saEnd} (_he:e*e = e) (heAux:e'*e' = e')
    (h₁:Sub.sub3 e (⊤ : M.Sub Unit) = Sub.sub3 e' ⊤)
    (h₂:Sub.sub3 (1-e) (⊤ : M.Sub Unit) = Sub.sub3 (1-e') ⊤):e = e' := by
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  obtain ⟨a, -, ha⟩ := h₁.le (Sub.iffIffSub.2 ⟨fun _ => w, trivial, rfl⟩)
  obtain ⟨b, -, hb⟩ := h₂.le (Sub.iffIffSub.2 ⟨fun _ => w, trivial, rfl⟩)
  have ha:e'.1 (a ()) = e.1 w := congrFun ha ()
  have hb:b ()-e'.1 (b ()) = w-e.1 w := congrFun hb ()
  have fix:e'.1 (e.1 w) = e.1 w := by rw [← ha, linFunEq heAux]
  have kill:e'.1 (w-e.1 w) = 0 := by rw [← hb, map_sub, linFunEq heAux, sub_self]
  rw [map_sub, fix, sub_eq_zero] at kill
  exact kill.symm
/-- 用并刻画S.sub3 e≤S -/
theorem subIff10 {e:M.saEnd} (he:e*e = e) (S:M.Sub ι) :
    S.sub3 e ≤ S ↔ S = S ⊓ Sub.sub3 e ⊤ ⊔ S ⊓ Sub.sub3 (1-e) ⊤ := by
  constructor
  · intro h
    refine le_antisymm (fun x hx => ?_) (sup_le inf_le_left inf_le_left)
    have hex:(fun i => e.1 (x i)) ∈ S.1 := h ⟨x, hx, rfl⟩
    exact Submodule.mem_sup.2 ⟨_, ⟨hex, x, trivial, rfl⟩, _, ⟨S.1.sub_mem hx hex, x, trivial, rfl⟩,
      (add_sub_cancel) _ x⟩
  · rintro h _ ⟨x, hx, rfl⟩
    obtain ⟨_, ⟨hy, y, -, rfl⟩, _, ⟨-, z, -, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (h.le hx)
    exact Set.mem_of_eq_of_mem (funext fun i => by simp [linFunEq he]) hy
/-- 逐点得A.sub3 f.1=A.sub18 f⁻¹.1 -/
private theorem Sub.leAntisymmSubEq (f:M.saEndˣ) (A:M.Sub ι):A.sub3 f.1 = A.sub18 f⁻¹.1 := by
  refine le_antisymm ((Sub.galConnectionSub _ _ _).1 ?_) fun x hx => ⟨_, hx, funext fun i => ?_⟩
  · rw [← Sub.mul15, Units.inv_mul, Sub.aId4]
  · exact LinearMap.congr_fun (congrArg Subtype.val f.mul_inv) (x i)
/-- 用外延性，把sub18化为逆像 -/
private theorem Sub.comapSm91 (f:M.saEnd) (t:Matrix κ ι R) (B:M.Sub κ) :
    (B.comap t).sub18 f = (B.sub18 f).comap t := Subtype.ext <| by
  change (B.1.comap _).comap _ = (B.1.comap _).comap _
  rw [← Submodule.comap_comp, CompLeftRows.arEqLeft, Submodule.comap_comp]
/-- 选取φ实现φ.app ι A等式 -/
theorem app12 (f:M.saEndˣ): ∃ φ:M.Hom M, ∀ ι [Fintype ι] A, φ.app ι A = A.sub3 f.1 := by
  refine ⟨⟨fun ι _ => ⟨⟨⟨Sub.sub3 f.1, fun _ _ => (Sub.galConnectionSub _).l_sup⟩, fun A B => ?_⟩, ?_,
    (Sub.galConnectionSub _).l_bot⟩, fun t A => Sub.subtySubmEq _ t A, fun t B => ?_⟩, fun _ _ _ => rfl⟩
  · simp only [Sub.leAntisymmSubEq]
    exact (Sub.galConnectionSub _).u_inf
  · exact (Sub.leAntisymmSubEq f ⊤).trans (Sub.galConnectionSub _).u_top
  · change (B.comap t).sub3 f.1 = (B.sub3 f.1).comap t
    simp only [Sub.leAntisymmSubEq, Sub.comapSm91]
/-- 核验子模系中的InrInl4 -/
private theorem saEndSub (f:M.saEnd):CompLeftRows.InrInl4 (evalNeEqSm f) f.1 := fun _ => comapIffInr
/-- 用外延性求A.sub3的值 -/
private theorem subtyInrIffEq (f:M.saEnd) (A:M.Sub ι):A.sub3 f = CompLeftRows.sub128 (CompLeftRows.sub119 ι (evalNeEqSm f)) A :=
  Subtype.ext (CompLeftRows.smSubEq (saEndSub f).inrIff7 A).symm
/-- 用外延性求A.sub18的值 -/
private theorem subtyComapIdEq (f:M.saEnd) (A:M.Sub ι) :
    A.sub18 f = CompLeftRows.sub126 (CompLeftRows.sub119 ι (evalNeEqSm f)) A :=
  Subtype.ext (CompLeftRows.comapE12 (saEndSub f).inrIff7 A).symm
/-- 化简证使φ.app与evalNeEqSm相等 -/
theorem Hom.app29 {N:SMS.{u} R} (φ:M.Hom N): ∃ ψ:M.saEnd →ₐ[R] N.saEnd,
    (∀ f, φ.app _ (evalNeEqSm f) = evalNeEqSm (ψ f)) ∧
    (∀ f ι [Fintype ι] (A:M.Sub ι), φ.app ι (A.sub3 f) = (φ.app ι A).sub3 (ψ f)) ∧
    ∀ f ι [Fintype ι] (A:M.Sub ι), φ.app ι (A.sub18 f) = (φ.app ι A).sub18 (ψ f) := by
  choose g hg using fun f:M.saEnd => (saEndSub f).eNNRealId φ
  let ψ:M.saEnd → N.saEnd := fun f => ⟨g f, iffEnd.2 ⟨_, hg f⟩⟩
  have spec: ∀ {f:M.saEnd} {f':N.saEnd} {Γ}, CompLeftRows.InrInl4 Γ f.1 → CompLeftRows.InrInl4 (φ.app _ Γ) f'.1 → ψ f = f' :=
    fun hΓ h => Subtype.ext ((hg _).htEqRk4 ((saEndSub _).subEq hΓ ▸ h))
  have scalar: ∀ r, ψ (algebraMap R _ r) = algebraMap R _ r := fun r =>
    spec (CompLeftRows.algEnd r) (CompLeftRows.app39 φ r ▸ CompLeftRows.algEnd r)
  have hAppEqSubEq: ∀ f, φ.app _ (evalNeEqSm f) = evalNeEqSm (ψ f) := fun f => (hg f).subEq (saEndSub (ψ f))
  refine ⟨{ toFun := ψ
            map_one' := by simpa using scalar 1
            map_zero' := by simpa using scalar 0
            map_mul' f f' := spec ((saEndSub f).mul (saEndSub f'))
              (CompLeftRows.app38 φ _ _ ▸ (hg f).mul (hg f'))
            map_add' f f' := spec ((saEndSub f).add (saEndSub f'))
              (CompLeftRows.app37 φ _ _ ▸ (hg f).add (hg f'))
            commutes' := scalar }, hAppEqSubEq, fun f ι _ A => ?_, fun f ι _ A => ?_⟩
  · rw [subtyInrIffEq, subtyInrIffEq, CompLeftRows.app36, CompLeftRows.app27, hAppEqSubEq]
    rfl
  · rw [subtyComapIdEq, subtyComapIdEq, CompLeftRows.app32, CompLeftRows.app27, hAppEqSubEq]
    rfl
end SMS
end APF
end
end

/- P.M72098 -/
section
noncomputable section
namespace APF.ElimPull
open SMS Function Set
universe u v
variable {R:Type} [CommRing R] {M:SMS.{u} R} {X:Type v} {ι κ μ:Type} [Fintype ι] [Fintype κ] [Fintype μ]
/-- 选取n满足Injective -/
theorem surjectiveBd {t:Set X} (ht:t.Finite): ∃ (n:ℕ) (w:Fin n → X), Injective w ∧ range w = t := by
  obtain ⟨n, w, hw⟩ := ht.fin_embedding
  exact ⟨n, w, w.injective, hw⟩
/-- 选取f使x=w∘f -/
theorem evalEqEval {α β:Type} {x:α → X} {w:β → X} (h:range x ⊆ range w): ∃ f:α → β, x = w ∘ f := by
  choose f hf using fun i => h (mem_range_self i)
  exact ⟨f, funext fun i => (hf i).symm⟩
/-- 选取n满足Injective -/
theorem polyNeNum (x:ι → X) (y:κ → X) :
    ∃ (n:ℕ) (w:Fin n → X) (f:ι → Fin n) (g:κ → Fin n), Injective w ∧ x = w ∘ f ∧ y = w ∘ g := by
  obtain ⟨n, w, hw, e⟩ := surjectiveBd ((finite_range x).union (finite_range y))
  obtain ⟨f, hf⟩ := evalEqEval (x := x) (w := w) (e ▸ subset_union_left)
  obtain ⟨g, hg⟩ := evalEqEval (x := y) (w := w) (e ▸ subset_union_right)
  exact ⟨n, w, f, g, hw, hf, hg⟩
/-- 用外延性，把映射化为S -/
theorem comapEqS {f:ι → κ} (hf:Injective f) (S:M.Sub ι):(S.comap (selA R f)).map (selA R f) = S := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.selIff.1 h
    exact Sub.comapSmIff2.1 hx
  · have e:extend f y 0 ∘ f = y := extend_comp hf y 0
    exact Sub.selIff.2 ⟨_, Sub.comapSmIff2.2 (e.symm ▸ h), e⟩
/-- 逐点，把映射化为逆像 -/
theorem comapEqSel2 (f:ι → κ) (T:M.Sub (ι ⊕ μ)) :
    (T.comap (selA R (Sum.map f id))).map (selA R Sum.inl) = (T.map (selA R Sum.inl)).comap (selA R f) := by
  refine Sub.ext fun y => ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Sub.selIff.1 h
    exact Sub.comapSmIff2.2 (Sub.selIff.2 ⟨_, Sub.comapSmIff2.1 hx, rfl⟩)
  · obtain ⟨x, hx, e⟩ := Sub.selIff.1 (Sub.comapSmIff2.1 h)
    refine Sub.selIff.2 ⟨Sum.elim y (x ∘ Sum.inr), Sub.comapSmIff2.2 ?_, rfl⟩
    convert hx using 1
    funext k
    cases k with
    | inl i => exact (congrFun e i).symm
    | inr j => rfl
/-- 改写得c.le (S⊓S') (T⊓T') -/
theorem infInfComm (c:M.RealZMODCond) {S T S' T':M.Sub ι} (h:c.le S T) (h':c.le S' T'):c.le (S ⊓ S') (T ⊓ T') := by
  refine c.trans (c.inf S' h) ?_
  rw [inf_comm T S', inf_comm T T']
  exact c.inf T h'
/-- 用逆像定义pull -/
def pull {α:Type} (x:α → X) (S:M.Sub α):Submodule R (X → M.W) := S.1.comap (LinearMap.funLeft R M.W x)
/-- 推出ω∈pull x S↔ω∘x∈S.1 -/
theorem frameIff {α:Type} {x:α → X} {S:M.Sub α} {ω:X → M.W}:ω ∈ pull x S ↔ ω ∘ x ∈ S.1 := Iff.rfl
/-- 用外延性核对pull的等式 -/
theorem pull9 (z:κ → X) (f:ι → κ) (S:M.Sub ι):pull (z ∘ f) S = pull z (S.comap (selA R f)) :=
  Submodule.ext fun _ => by rw [frameIff, frameIff, Sub.comapSmIff2]; rfl
/-- 证明pull保持交 -/
theorem pull20 (x:ι → X) (S T:M.Sub ι):pull x (S ⊓ T) = pull x S ⊓ pull x T := rfl
/-- 改写得S≤T -/
theorem sLeT5 {z:ι → X} (hz:Injective z) {S T:M.Sub ι} (h:pull z S ≤ pull z T):S ≤ T := by
  intro y hy
  have e:extend z y 0 ∘ z = y := extend_comp hz y 0
  have := frameIff.1 (h (frameIff.2 (e.symm ▸ hy)))
  rwa [e] at this
/-- 要求存在ι满足各项条件 -/
def sr3 (M:SMS.{u} R) (s:Set X) (A:Submodule R (X → M.W)):Prop :=
  ∃ (ι:Type) (_:Fintype ι) (x:ι → X) (S:M.Sub ι), range x ⊆ s ∧ A = pull x S
/-- 按定义得sr3 M s (pull x S) -/
theorem srPull {s:Set X} {x:ι → X} (h:range x ⊆ s) (S:M.Sub ι):sr3 M s (pull x S) :=
  ⟨ι, inferInstance, x, S, h, rfl⟩
/-- 按定义得sr3 M t A -/
theorem sr3.mono {s t:Set X} {A} (h:sr3 M s A) (hst:s ⊆ t):sr3 M t A := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := h
  exact srPull (hx.trans hst) S
/-- 按定义得sr3 M s⊤ -/
theorem srTop (s:Set X):sr3 M s ⊤ := ⟨Empty, inferInstance, Empty.elim, ⊤, fun _ ⟨e, _⟩ => e.elim, rfl⟩
/-- 化简得sr3 M s (A⊓B) -/
theorem sr3.degLeN {s:Set X} {A B} (hA:sr3 M s A) (hB:sr3 M s B):sr3 M s (A ⊓ B) := by
  obtain ⟨ι, _, x, S, hx, rfl⟩ := hA
  obtain ⟨κ, _, y, T, hy, rfl⟩ := hB
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim x y, S.directSum T, by simp [hx, hy], rfl⟩
/-- 归纳证取交保持sr3 -/
theorem srInf {J:Type*} {s:Set X} (G:Finset J) {A:J → Submodule R (X → M.W)}
    (h: ∀ j ∈ G, sr3 M s (A j)):sr3 M s (G.inf A) :=
  Finset.inf_induction (srTop s) (fun _ a _ b => a.degLeN b) h
/-- 要求存在ι满足有界条件 -/
def Le (c:M.RealZMODCond) (A B:Submodule R (X → M.W)):Prop :=
  ∃ (ι:Type) (_:Fintype ι) (x:ι → X) (S T:M.Sub ι), A ≤ pull x S ∧ c.le S T ∧ pull x T ≤ B
variable {c:M.RealZMODCond} {A B C:Submodule R (X → M.W)}
/-- 推出Le c (pull x S) (pull x T) -/
theorem pull4 (x:ι → X) {S T:M.Sub ι} (h:c.le S T):Le c (pull x S) (pull x T) :=
  ⟨ι, _, x, S, T, le_rfl, h, le_rfl⟩
/-- 子模系中有Le c A C -/
theorem Le.relBd17 (h:Le c B C) (hAB:A ≤ B):Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, hAB.trans h₁, h₂, h₃⟩
/-- 子模系中有Le c A C -/
theorem Le.pullA (h:Le c A B) (hBC:B ≤ C):Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  exact ⟨ι, _, x, S, T, h₁, h₂, h₃.trans hBC⟩
/-- 按定义得Le c A A -/
theorem sr3.pullLe {s:Set X} (h:sr3 M s A):Le c A A := by
  obtain ⟨ι, _, x, S, -, rfl⟩ := h
  exact pull4 x (c.of_le le_rfl)
/-- 子模系中有Le c A⊤ -/
theorem srTopUniv:Le c A ⊤ := (srTop univ).pullLe.relBd17 le_top
/-- 化简得Le c A C -/
theorem Le.trans (h:Le c A B) (h':Le c B C):Le c A C := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := polyNeNum x y
  simp only [pull9] at h₁ h₃ h₁' h₃'
  have mid := c.of_le (sLeT5 hw (h₃.trans h₁'))
  exact ⟨_, _, w, _, _, h₁, c.trans (c.comap _ h₂) (c.trans mid (c.comap _ h₂')), h₃'⟩
/-- 化简得Le c A (B⊓C) -/
theorem Le.degLeN (h:Le c A B) (h':Le c A C):Le c A (B ⊓ C) := by
  obtain ⟨ι, _, x, S, T, h₁, h₂, h₃⟩ := h
  obtain ⟨κ, _, y, S', T', h₁', h₂', h₃'⟩ := h'
  obtain ⟨n, w, f, g, -, rfl, rfl⟩ := polyNeNum x y
  simp only [pull9] at h₁ h₃ h₁' h₃'
  exact ((pull4 w (infInfComm c (c.comap _ h₂) (c.comap _ h₂'))).relBd17 (le_inf h₁ h₁')).pullA
    (inf_le_inf h₃ h₃')
/-- 化简得c.le S T -/
theorem Le.congr {z:ι → X} (hz:Injective z) {S T:M.Sub ι} (h:Le c (pull z S) (pull z T)):c.le S T := by
  obtain ⟨κ, _, y, S', T', h₁, h₂, h₃⟩ := h
  obtain ⟨n, w, f, g, hw, rfl, rfl⟩ := polyNeNum z y
  simp only [pull9] at h₁ h₃
  have h := c.trans (c.of_le (sLeT5 hw h₁)) (c.trans (c.comap _ h₂) (c.of_le (sLeT5 hw h₃)))
  simpa only [comapEqS hz.of_comp] using c.map (selA R f) h
/-- 由同余性证映射保持Le -/
theorem Le.elim {s:Set X} (hC:sr3 M s C) (hA:sr3 M s A) {x:ι → X} (hx:range x ⊆ s) {y:μ → X}
    (hy:Injective y) (hysAux: ∀ j, y j ∉ s) {T:M.Sub (ι ⊕ μ)} (h:Le c (C ⊓ pull (Sum.elim x y) T) A) :
    Le c (C ⊓ pull x (T.map (selA R Sum.inl))) A := by
  obtain ⟨α, _, a, C', ha, rfl⟩ := hC
  obtain ⟨β, _, b, A', hb, rfl⟩ := hA
  obtain ⟨n, w, hw, e⟩ := surjectiveBd (((finite_range a).union (finite_range b)).union (finite_range x))
  have hws:range w ⊆ s := e ▸ union_subset (union_subset ha hb) hx
  obtain ⟨fa, rfl⟩ := evalEqEval (x := a) (w := w) (e ▸ subset_union_left.trans subset_union_left)
  obtain ⟨fb, rfl⟩ := evalEqEval (x := b) (w := w) (e ▸ subset_union_right.trans subset_union_left)
  obtain ⟨f, rfl⟩ := evalEqEval (x := x) (w := w) (e ▸ subset_union_right)
  have hwy:Injective (Sum.elim w y) := hw.sumElim hy fun i j h => hysAux j (hws ⟨i, h⟩)
  have e₁: ∀ S:M.Sub (Fin n), pull w S = pull (Sum.elim w y) (S.comap (selA R Sum.inl)) := fun S =>
    pull9 (Sum.elim w y) Sum.inl S
  have e₂:Sum.elim (w ∘ f) y = Sum.elim w y ∘ Sum.map f id := by rw [Sum.elim_comp_map]; rfl
  rw [e₂] at h
  simp only [pull9] at h ⊢
  rw [e₁, e₁, ← pull20] at h
  have h' := c.map (selA R Sum.inl) (h.congr hwy)
  rw [comapEqS Sum.inl_injective, inf_comm, Sub.comapSm2, comapEqSel2, inf_comm] at h'
  exact pull4 w h'
/-- 由i和ω构造ev -/
def ev (M:SMS.{u} R) {α:Type} (v:α → X →₀ R):(X → M.W) →ₗ[R] (α → M.W) where
  toFun ω i := Finsupp.linearCombination R ω (v i)
  map_add' ω ω' := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_add_distrib]
  map_smul' r ω := by funext i; simp [Finsupp.linearCombination_apply, Finsupp.sum, Finset.smul_sum, smul_comm r]
/-- 取值为Finsupp.single (x i) 1 -/
def lift4 (R:Type) [CommRing R] {α:Type} (x:α → X):α → X →₀ R := fun i => Finsupp.single (x i) 1
/-- 按定义求ev的值 -/
theorem dep2 {α:Type} (v:α → X →₀ R) (ω:X → M.W) (i:α):ev M v ω i = Finsupp.linearCombination R ω (v i) := rfl
/-- 逐点得ev M (lift4 R x) ω=ω∘x -/
theorem lift14 {α:Type} (x:α → X) (ω:X → M.W):ev M (lift4 R x) ω = ω ∘ x := by
  funext i; simp [dep2, lift4]
omit [Fintype κ] in
/-- 逐点证ev与arAct换序 -/
theorem arAct61 (t:Matrix κ ι R) (v:ι → X →₀ R) (ω:X → M.W) :
    ev M (arAct (X →₀ R) t v) ω = arAct M.W t (ev M v ω) := by
  funext k; simp [dep2, arEqSum]
/-- 逐点证ev保持加法 -/
theorem add16 {α:Type} (v v':α → X →₀ R) (ω:X → M.W):ev M (v+v') ω = ev M v ω+ev M v' ω := by
  funext i; simp [dep2]
/-- 逐点证ev保持减法 -/
theorem evalE16 {α:Type} (v v':α → X →₀ R) (ω:X → M.W):ev M (v-v') ω = ev M v ω-ev M v' ω := by
  funext i; simp [dep2]
/-- 证明ev与数乘相容 -/
theorem mvP11 {α:Type} (r:R) (v:α → X →₀ R) (ω:X → M.W):ev M (r • v) ω = r • ev M v ω := by
  funext i; simp [dep2]
/-- 逐点证ev为零 -/
theorem depEqConstCoeff {α:Type} (ω:X → M.W):ev M (0:α → X →₀ R) ω = 0 := by
  funext i; simp [dep2]
/-- 以矩阵作用表示v -/
theorem isUnitEqFinsupp (v:ι → X →₀ R) :
    ∃ (n:ℕ) (x:Fin n → X) (V:Matrix ι (Fin n) R), v = arAct (X →₀ R) V (lift4 R x) := by
  classical
  obtain ⟨n, x, hx, e⟩ := surjectiveBd (finite_iUnion fun i => (v i).support.finite_toSet)
  refine ⟨n, x, Matrix.of fun i k => v i (x k), funext fun i => Finsupp.ext fun a => ?_⟩
  simp only [arEqSum, lift4, Matrix.of_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
  by_cases ha:a ∈ range x
  · obtain ⟨k, rfl⟩ := ha
    simp [hx.eq_iff]
  · have h0:v i a = 0 := by
      by_contra h
      exact ha (e ▸ mem_iUnion.2 ⟨i, Finsupp.mem_support_iff.2 h⟩)
    have: ∀ k, x k ≠ a := fun k h => ha ⟨k, h⟩
    simp [h0, this]
/-- 取midFldGt为S.1.comap (ev M v) -/
def midFldGt {α:Type} (v:α → X →₀ R) (S:M.Sub α):Submodule R (X → M.W) := S.1.comap (ev M v)
/-- 按定义证属于midFldGt的判据 -/
theorem iffSelf {α:Type} {v:α → X →₀ R} {S:M.Sub α} {ω:X → M.W}:ω ∈ midFldGt v S ↔ ev M v ω ∈ S.1 := Iff.rfl
/-- 推出midFldGt (lift4 R x) S=pull x S -/
theorem liftEqPull {α:Type} (x:α → X) (S:M.Sub α):midFldGt (lift4 R x) S = pull x S :=
  Submodule.ext fun ω => by rw [iffSelf, lift14, frameIff]
/-- 用外延性核对midFldGt的等式 -/
theorem arEqSm (t:Matrix κ ι R) (v:ι → X →₀ R) (S:M.Sub κ) :
    midFldGt (arAct (X →₀ R) t v) S = midFldGt v (S.comap t) :=
  Submodule.ext fun ω => by rw [iffSelf, arAct61, iffSelf, Sub.sysActIff]
/-- 用pull4推出Le -/
theorem pullComap (v:ι → X →₀ R) {S T:M.Sub ι} (h:c.le S T):Le c (midFldGt v S) (midFldGt v T) := by
  obtain ⟨n, x, V, rfl⟩ := isUnitEqFinsupp v
  rw [arEqSm, arEqSm, liftEqPull, liftEqPull]
  exact pull4 x (c.comap V h)
end APF.ElimPull
end
end

/- P.M56427 -/
section
open scoped BigOperators
noncomputable section
namespace APF.CompLeftRows
open SMS
universe u
variable {R:Type} [CommRing R] {M:SMS.{u} R} {ι κ:Type} [Fintype ι] [Fintype κ] {𝒰:Set (M.Sub Unit)}
/-- 要求存在n满足等价条件 -/
def SubEqCases (𝒰:Set (M.Sub Unit)) {ι:Type} (A:M.Sub ι):Prop :=
  ∃ (n m:Type) (_:Fintype n) (_:Fintype m) (U:n → M.Sub Unit) (k:Matrix m n R) (p:Matrix ι n R),
    (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧
      ∀ y, y ∈ A.1 ↔ ∃ x, (∀ j, (fun _ => x j) ∈ (U j).1) ∧ arAct M.W k x = 0 ∧ arAct M.W p x = y
/-- 化简得Sum.elim f g=0↔f=0∧g=0 -/
private theorem elimIff2 {α β:Type} {f:α → M.W} {g:β → M.W}:Sum.elim f g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [funext_iff]
/-- 化简得SubEqCases 𝒰 U -/
theorem SubEqCases.gen {U} (hU:U ∈ 𝒰):SubEqCases 𝒰 U := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => U, 0, 1, fun _ => .inl hU, fun y => ?_⟩
  simp only [arEqZero, arEqEval]
  exact ⟨fun hy => ⟨y, fun _ => hy, trivial, rfl⟩, fun ⟨x, hx, _, e⟩ => e ▸ hx ()⟩
/-- 构造SubEqCases所需见证 -/
theorem SubEqCases.numEqOne:SubEqCases 𝒰 (⊥ : M.Sub ι) := by
  refine ⟨Unit, Unit, inferInstance, inferInstance, fun _ => ⊤, 0, 0, fun _ => .inr rfl, fun y => ?_⟩
  simp only [arEqZero]
  exact ⟨fun hy => ⟨0, fun _ => trivial, trivial, hy.symm⟩, fun ⟨_, _, _, e⟩ => e.symm⟩
/-- 化简证映射保持SubEqCases -/
theorem SubEqCases.map (t:Matrix κ ι R) {A:M.Sub ι} (h:SubEqCases 𝒰 A):SubEqCases 𝒰 (A.map t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  refine ⟨n, m, inferInstance, inferInstance, U, k, t*p, hU, fun y => ?_⟩
  simp only [Sub.specIffTop, hA, arActE]
  exact ⟨fun ⟨_, ⟨x, hx, hk, e⟩, e'⟩ => ⟨x, hx, hk, e ▸ e'⟩, fun ⟨x, hx, hk, e⟩ => ⟨_, ⟨x, hx, hk, rfl⟩, e⟩⟩
/-- 取逆像保持SubEqCases -/
theorem SubEqCases.comapSm (t:Matrix κ ι R) {B:M.Sub κ} (h:SubEqCases 𝒰 B):SubEqCases 𝒰 (B.comap t) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hB⟩ := h
  refine ⟨ι ⊕ n, m ⊕ κ, inferInstance, inferInstance, Sum.elim (fun _ => ⊤) U, Matrix.fromBlocks 0 k (-t) p,
    selA R Sum.inl, Sum.forall.2 ⟨fun _ => .inr rfl, hU⟩, fun y => ?_⟩
  simp only [Sub.sysActIff, hB, arEqElim2, arEqZero, zero_add, arAct11, arAct7, elimIff2,
    neg_add_eq_zero]
  exact ⟨fun ⟨x, hx, hk, e⟩ => ⟨Sum.elim y x, Sum.forall.2 ⟨fun _ => trivial, hx⟩, ⟨hk, e.symm⟩, rfl⟩,
    fun ⟨x, hx, ⟨hk, e⟩, e'⟩ => ⟨_, fun j => hx (.inr j), hk, e' ▸ e.symm⟩⟩
/-- 化简得SubEqCases 𝒰 (A⊔B) -/
theorem SubEqCases.smEqTop {A B:M.Sub ι} (h:SubEqCases 𝒰 A) (h':SubEqCases 𝒰 B):SubEqCases 𝒰 (A ⊔ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', m ⊕ m', inferInstance, inferInstance, Sum.elim U U', Matrix.fromBlocks k 0 0 k',
    Matrix.fromCols p p', Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.subMatEq2, Submodule.mem_sup, hA, hB, arEqElim2, arAct6, arEqZero, zero_add, add_zero,
    elimIff2]
  constructor
  · rintro ⟨_, ⟨x, hx, hk, rfl⟩, _, ⟨x', hx', hk', rfl⟩, rfl⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨hk, hk'⟩, rfl⟩
  · rintro ⟨x, hx, ⟨hk, hk'⟩, rfl⟩
    exact ⟨_, ⟨_, fun j => hx (.inl j), hk, rfl⟩, _, ⟨_, fun j => hx (.inr j), hk', rfl⟩, rfl⟩
/-- 化简得SubEqCases 𝒰 (A⊓B) -/
theorem SubEqCases.degLeN {A B:M.Sub ι} (h:SubEqCases 𝒰 A) (h':SubEqCases 𝒰 B):SubEqCases 𝒰 (A ⊓ B) := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  obtain ⟨n', m', _, _, U', k', p', hU', hB⟩ := h'
  refine ⟨n ⊕ n', (m ⊕ m') ⊕ ι, inferInstance, inferInstance, Sum.elim U U',
    Matrix.fromRows (Matrix.fromBlocks k 0 0 k') (Matrix.fromCols (-p) p'), Matrix.fromCols p 0,
    Sum.forall.2 ⟨hU, hU'⟩, fun y => ?_⟩
  simp only [Sub.subMatEq, Submodule.mem_inf, hA, hB, arEqElim, arEqElim2, arAct6, arEqZero, arAct11,
    zero_add, add_zero, elimIff2, neg_add_eq_zero]
  constructor
  · rintro ⟨⟨x, hx, hk, rfl⟩, x', hx', hk', e⟩
    exact ⟨Sum.elim x x', Sum.forall.2 ⟨hx, hx'⟩, ⟨⟨hk, hk'⟩, e.symm⟩, rfl⟩
  · rintro ⟨x, hx, ⟨⟨hk, hk'⟩, e⟩, rfl⟩
    exact ⟨⟨_, fun j => hx (.inl j), hk, rfl⟩, _, fun j => hx (.inr j), hk', e.symm⟩
/-- 对h归纳得SubEqCases 𝒰 A -/
theorem genBot2 {A:M.Sub ι} (h:GeneratedBy 𝒰 ι A):SubEqCases 𝒰 A := by
  induction h with
  | gen hU => exact .gen hU
  | bot => exact .numEqOne
  | inf _ _ a b => exact a.degLeN b
  | sup _ _ a b => exact a.smEqTop b
  | map t _ a => exact a.map t
  | comap t _ a => exact a.comapSm t
/-- 选取n满足U -/
theorem SubEqCases.fin {A:M.Sub ι} (h:SubEqCases 𝒰 A) :
    ∃ (n m:ℕ) (U:Fin n → M.Sub Unit) (k:Matrix (Fin m) (Unit × Fin n) R) (p:Matrix ι (Unit × Fin n) R),
      (∀ j, U j ∈ 𝒰 ∨ U j = ⊤) ∧ A = (Sub.pi U ⊓ Sub.comap k ⊥).map p := by
  obtain ⟨n, m, _, _, U, k, p, hU, hA⟩ := h
  let a := (Fintype.equivFin n).symm
  let b := (Fintype.equivFin m).symm
  let e:Unit × Fin (Fintype.card n) ≃ n := (Equiv.uniqueProd _ _).trans a
  refine ⟨_, _, U ∘ a, k.submatrix b e, p.submatrix id e, fun j => hU _, Sub.ext fun y => ?_⟩
  have kernel: ∀ z:m → M.W, z ∘ b = 0 ↔ z = 0 := fun z =>
    ⟨fun hz => funext (b.surjective.forall.2 (congrFun hz)), fun hz => hz ▸ rfl⟩
  simp only [hA, Sub.specIffTop, Sub.subMatEq, Submodule.mem_inf, Sub.smsIff, Sub.sysActIff, arAct18, Sub.subEqBot3,
    Submodule.mem_bot, kernel, Function.comp_id]
  constructor
  · rintro ⟨x, hx, hk, rfl⟩
    have back:(x ∘ e) ∘ e.symm = x := funext fun j => congrArg x (e.apply_symm_apply j)
    exact ⟨x ∘ e, ⟨fun j => hx (a j), by rwa [back]⟩, by rw [back]⟩
  · rintro ⟨x, ⟨hx, hk⟩, rfl⟩
    refine ⟨x ∘ e.symm, a.surjective.forall.2 fun j => ?_, hk, rfl⟩
    exact Set.mem_of_eq_of_mem (funext fun _ => congrArg x (e.symm_apply_apply ((), j))) (hx j)
end APF.CompLeftRows
end
end

/- Q.M04127 -/
section
namespace W
open Finset
/-- 取F为ZMod 2 -/
abbrev F := ZMod 2
variable {μ:ℕ}
end W
end
