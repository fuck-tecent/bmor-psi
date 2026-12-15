import Conjectures.Goldbach.PcSphericalMeanSquare.Product1
import Conjectures.Goldbach.PcSphericalMeanSquare.BaseEvenCycleMatchingGap

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β : Type} [DecidableEq β]

def fiber (s : Finset α) (k : α → β) (x : α) := s.filter fun y => k y = k x
def pr (s : Finset α) (k : α → β) (f : α → ℝ) (x : α) := mean (fiber s k x) f
def stable (s : Finset α) (k : α → β) (f : α → ℝ) :=
  ∀ x ∈ s, ∀ y ∈ s, k y = k x → f y = f x
def en (s : Finset α) (f : α → ℝ) := ∑ x ∈ s, f x ^ 2
def tst (s : Finset α) (f g : α → ℝ) := ∑ x ∈ s, (2*f x*g x - g x ^ 2)

variable {s : Finset α} {k : α → β} {f g : α → ℝ}

theorem pr_same (s : Finset α) (k : α → β) (f : α → ℝ) {x y : α} (h : k y = k x) :
    pr s k f y = pr s k f x := by simp only [pr,fiber,h]

theorem pr_st (s : Finset α) (k : α → β) (f : α → ℝ) : stable s k (pr s k f) :=
  fun _ _ _ _ => pr_same _ _ _

theorem st_eq (h : stable s k f) {x} (hx : x ∈ s) : pr s k f x = f x := by
  have hne : (fiber s k x).Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  refine Eq.trans ?_ (mean_const hne (f x))
  exact congrArg (_ * ·) (sum_congr rfl fun y hy => h x hx y (mem_filter.mp hy).1 (mem_filter.mp hy).2)

theorem pr_cancel (s : Finset α) (k : α → β) (f : α → ℝ) (v : β) :
    ∑ y ∈ s.filter (fun y => k y = v), (f y - pr s k f y) = 0 := by
  let t := s.filter (fun y => k y = v)
  by_cases he : t.Nonempty
  · rw [sum_sub_distrib,sub_eq_zero]
    have h (y) (hy : y ∈ t) : pr s k f y = mean t f := by
      simp only [pr,fiber,(mem_filter.mp hy).2,t]
    rw [sum_congr (g := fun _ => mean t f) rfl h,sum_const,nsmul_eq_mul,mean,
      mul_inv_cancel_left₀ (Nat.cast_ne_zero.mpr he.card_pos.ne')]
  exact sum_eq_zero (fun y hy => False.elim (he ⟨y,hy⟩))

theorem perp (f : α → ℝ) (hg : stable s k g) :
    ∑ x ∈ s, (f x - pr s k f x) * g x = 0 := by
  rw [← partition_sum s k]
  refine sum_eq_zero ?_
  intro v hv
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  have he (x) (hx : x ∈ s.filter (fun y => k y = k a)) :
      (f x - pr s k f x) * g x = (f x - pr s k f x) * g a := by
    rw [hg a ha x (mem_filter.mp hx).1 (mem_filter.mp hx).2]
  rw [sum_congr rfl he,← sum_mul,pr_cancel,zero_mul]

theorem pyth (s : Finset α) (k : α → β) (f : α → ℝ) :
    en s (fun x => f x - pr s k f x) + en s (pr s k f) = en s f := by
  have h := perp f (pr_st s k f)
  unfold en
  rw [← sum_add_distrib,← sub_zero (∑ x ∈ s, f x ^ 2),← mul_zero (2:ℝ),← h,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem tst_eq (s : Finset α) (f g : α → ℝ) :
    tst s f g = 2*(∑ x ∈ s, f x * g x) - en s g := by
  simp only [tst,en,sum_sub_distrib,mul_assoc,mul_sum]

theorem tst_self (s : Finset α) (f : α → ℝ) : tst s f f = en s f := by
  exact sum_congr rfl fun _ _ => by ring

theorem tst_le (s : Finset α) (f g : α → ℝ) : tst s f g ≤ en s f := by
  exact sum_le_sum fun x _ => by nlinarith [sq_nonneg (f x-g x)]

theorem tst_pr (s : Finset α) (k : α → β) (f g : α → ℝ) :
    tst s (pr s k f) g ≤ tst s f (pr s k g) ∧
    tst s (fun x => f x - pr s k f x) g ≤ tst s f (fun x => g x - pr s k g x) := by
  have h1 := perp f (pr_st s k g)
  have h2 := perp g (pr_st s k f)
  simp only [sub_mul,sum_sub_distrib,mul_comm (g _) (pr s k f _),
    mul_comm (pr s k g _) (pr s k f _)] at h1 h2
  have ha := pyth s k g
  have hn (v : α → ℝ) : 0 ≤ en s v := sum_nonneg fun _ _ => sq_nonneg _
  simp only [tst_eq,sub_mul,mul_sub,sum_sub_distrib]
  constructor <;> linarith only [h1,h2,ha,hn (pr s k g),hn (fun x => g x - pr s k g x)]

theorem tst_split (s : Finset α) (k : α → β) (f g : α → ℝ) :
    tst s (pr s k f) (pr s k g) +
    tst s (fun x => f x - pr s k f x) (fun x => g x - pr s k g x) = tst s f g := by
  have h1 := perp f (pr_st s k g)
  have h2 := perp g (pr_st s k f)
  simp only [sub_mul,sum_sub_distrib,mul_comm (g _) (pr s k f _),
    mul_comm (pr s k g _) (pr s k f _)] at h1 h2
  simp only [tst_eq,sub_mul,mul_sub,sum_sub_distrib]
  linarith only [h1,h2,pyth s k g]

theorem tst_move (f : α → ℝ) (hg : stable s k g) : tst s (pr s k f) g = tst s f g := by
  have h := perp f hg
  rw [tst_eq,tst_eq]
  simp only [sub_mul,sum_sub_distrib] at h
  rw [sub_eq_zero.mp h]

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β γ ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Inhabited α]
  [DecidableEq β] [DecidableEq γ]

def axis (k : ι → α → β) (i : ι) (x : ι → α) := (update x i default,k i (x i))
def fix (t : ι → Finset α) (k : ι → α → β) (S : Finset ι) (f : (ι → α) → ℝ) :=
  ∀ i ∈ S, stable (grid t) (axis k i) f

variable {t : ι → Finset α} {k : ι → α → β} {c : ι → α → γ}
  {S : Finset ι} {i j : ι} {f : (ι → α) → ℝ}

theorem axis_iff {x y : ι → α} :
    axis k i y = axis k i x ↔ (∀ j, j ≠ i → y j = x j) ∧ k i (y i) = k i (x i) := by
  rw [axis,axis,Prod.mk.injEq]
  refine and_congr_left fun _ => ⟨fun h j hj => by simpa [hj] using congrFun h j,fun h => ?_⟩
  ext j
  by_cases he : j = i <;> simp [he,h]

theorem upd_axis (x : ι → α) {a : α} (he : k i a = k i (x i)) :
    axis k i (update x i a) = axis k i x := by simp [axis,he]

theorem slice_pr (k : ι → α → β) (i : ι) (f : (ι → α) → ℝ) {x} (hx : x ∈ grid t) :
    pr (grid t) (axis k i) f x = pr (t i) (k i) (fun a => f (update x i a)) (x i) := by
  let U := fiber (grid t) (axis k i) x
  let T := fiber (t i) (k i) (x i)
  have h1 (y) (hy : y ∈ U) : y i ∈ T ∧ update x i (y i) = y := by
    obtain ⟨h,h'⟩ := mem_filter.mp hy
    obtain ⟨ho,he⟩ := axis_iff.mp h'
    refine ⟨mem_filter.mpr ⟨mem.mp h i,he⟩,?_⟩
    funext j; by_cases hj : j = i
    · subst j; simp
    · rw [update_of_ne hj,ho j hj]
  have h2 (a) (ha : a ∈ T) : update x i a ∈ U :=
    mem_filter.mpr ⟨upd hx (mem_filter.mp ha).1,upd_axis x (mem_filter.mp ha).2⟩
  have hu : U.card = T.card :=
    card_bij' (fun y _ => y i) (fun a _ => update x i a) (fun _ h => (h1 _ h).1) h2
      (fun _ h => (h1 _ h).2) (fun _ _ => update_self ..)
  change mean U f = mean T _
  rw [mean,mean,hu]
  exact congrArg (_ * ·) (sum_bij' (fun y _ => y i) (fun a _ => update x i a)
    (fun _ h => (h1 _ h).1) h2 (fun _ h => (h1 _ h).2) (fun _ _ => update_self ..)
    (fun y h => congrArg f (h1 y h).2.symm))

theorem stable_slice (hf : stable (grid t) (axis k i) f) {x} (hx : x ∈ grid t) :
    stable (t i) (k i) (fun a => f (update x i a)) := by
  intro a ha b hb he
  exact hf _ (upd hx ha) _ (upd hx hb) (by simp [axis,he])

theorem keep_axis (hf : stable (grid t) (axis k j) f) (hne : i ≠ j) (c : ι → α → γ) :
    stable (grid t) (axis k j) (pr (grid t) (axis c i) f) := by
  intro x hx y hy he
  obtain ⟨ho,he⟩ := axis_iff.mp he
  rw [slice_pr _ _ _ hy,slice_pr _ _ _ hx,ho i hne]
  unfold pr mean
  refine congrArg (_ * ·) (sum_congr rfl ?_)
  intro a h
  have ha := (mem_filter.mp h).1
  exact hf _ (upd hx ha) _ (upd hy ha) (axis_iff.mpr ⟨fun l hl => by
      by_cases e : l = i
      · subst l; simp
      · rw [update_of_ne e,update_of_ne e,ho l hl],by simpa [hne.symm] using he⟩)

theorem keep_fix (hf : fix t k S f) (hi : i ∉ S) (c : ι → α → γ) :
    fix t k S (pr (grid t) (axis c i) f) :=
  fun j hj => keep_axis (i := i) (hf j hj) (fun h => hi (h ▸ hj)) c

theorem sub_fix {g} (hf : fix t k S f) (hg : fix t k S g) :
    fix t k S (fun x => f x - g x) := by
  intro j hj x hx y hy he
  dsimp only
  rw [hf j hj x hx y hy he,hg j hj x hx y hy he]

theorem extend_fix (hf : fix t k S f) (hi : i ∉ S) :
    fix t k (insert i S) (pr (grid t) (axis k i) f) := by
  intro j hj
  rcases mem_insert.mp hj with rfl|hj
  · exact pr_st _ (axis k _) f
  · exact keep_fix hf hi k _ hj

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β γ ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Inhabited α]
  [DecidableEq β] [DecidableEq γ]

theorem slice_le {t : ι → Finset α} (i : ι) (f g : (ι → α) → ℝ)
    (h : ∀ x ∈ grid t, ∑ u ∈ t i, f (update x i u) ≤ ∑ u ∈ t i, g (update x i u)) :
    ∑ x ∈ grid t, f x ≤ ∑ x ∈ grid t, g x := by
  by_cases he : (grid t).Nonempty
  · obtain ⟨x,hx⟩ := he
    have hp := card_pos.mpr (show (t i).Nonempty from ⟨x i,mem.mp hx i⟩)
    have scale (v : (ι → α) → ℝ) := raw_resample t (fun _ _ => 1) i v
    simp only [av,wt,prod_const_one,one_mul,sum_const,nsmul_eq_mul,mul_one] at scale
    apply le_of_mul_le_mul_left _ (show 0 < ((t i).card:ℝ) from Nat.cast_pos.mpr hp)
    rw [← scale,← scale]
    exact sum_le_sum h
  · simp [not_nonempty_iff_eq_empty.mp he]

def Gap (s : Finset α) (a b : α → β) (c : α → γ) (q : ℝ) :=
  (∀ x ∈ s, ∀ y ∈ s, a y = a x → c y = c x) ∧
  ∀ f : α → ℝ, stable s b f →
    let r : α → ℝ := fun x => f x - pr s c f x
    en s (pr s a r) ≤ q * en s r

variable {t : ι → Finset α} {a b : ι → α → β} {c : ι → α → γ}
  {S : Finset ι} {i : ι} {f : (ι → α) → ℝ} {q : ℝ}

theorem pr_at (a : ι → α → β) (f : (ι → α) → ℝ) {x} (hx : x ∈ grid t)
    {u} (hu : u ∈ t i) :
    pr (grid t) (axis a i) f (update x i u) =
      pr (t i) (a i) (fun v => f (update x i v)) u := by
  rw [slice_pr _ _ _ (upd hx hu)]
  simp only [update_self,update_idem]

theorem cut_gap (hg : Gap (t i) (a i) (b i) (c i) q) (hf : stable (grid t) (axis b i) f) :
    let r := fun x => f x - pr (grid t) (axis c i) f x
    en (grid t) (pr (grid t) (axis a i) r) ≤ q * en (grid t) r := by
  intro r
  rw [en,en,mul_sum]
  apply slice_le i
  intro x hx
  let u := fun v => f (update x i v)
  let v := fun z => u z - pr (t i) (c i) u z
  have hv (z) (hz : z ∈ t i) : r (update x i z) = v z := by
    dsimp only [r,v,u]
    rw [pr_at c f hx hz]
  have ha (z) (hz : z ∈ t i) :
      pr (grid t) (axis a i) r (update x i z) = pr (t i) (a i) v z := by
    rw [pr_at a r hx hz]
    exact congrArg (_ * ·) (sum_congr rfl fun j hj => hv j (mem_filter.mp hj).1)
  refine le_trans (le_of_eq (sum_congr (g := fun z => pr (t i) (a i) v z ^ 2) rfl
    (fun z hz => congrArg (· ^ 2) (ha z hz)))) ?_
  refine (hg.2 u (stable_slice hf hx)).trans_eq ?_
  change q * en (t i) v = _
  rw [en,mul_sum]
  exact sum_congr rfl fun z hz => by rw [hv z hz]

theorem gap_st (hg : Gap (t i) (a i) (b i) (c i) q)
    (hf : stable (grid t) (axis c i) f) : stable (grid t) (axis a i) f := by
  intro x hx y hy he
  have e := axis_iff.mp he
  exact hf x hx y hy (axis_iff.mpr ⟨e.1,hg.1 _ (mem.mp hx i) _ (mem.mp hy i) e.2⟩)

def Low (t : ι → Finset α) (c : ι → α → γ) (S : Finset ι) (d : ℕ) (M : ℝ)
    (f : (ι → α) → ℝ) :=
  ∀ U ⊆ S, S.card < U.card + d → ∀ g, fix t c U g → tst (grid t) f g ≤ M

variable {d : ℕ} {M : ℝ}

theorem low_head (hi : i ∉ S) (hf : Low t c (insert i S) d M f) :
    Low t c S d M (pr (grid t) (axis c i) f) := by
  intro U hu hd g hg
  have ni : i ∉ U := fun hi' => hi (hu hi')
  refine (tst_pr _ _ _ _).1.trans (hf (insert i U) (insert_subset_insert i hu) ?_
    _ (extend_fix hg ni))
  rw [card_insert_of_notMem hi,card_insert_of_notMem ni]
  omega

theorem low_tail (hi : i ∉ S) (hf : Low t c (insert i S) (d+1) M f) (a : ι → α → β) :
    Low t c S d M (pr (grid t) (axis a i) (fun x => f x - pr (grid t) (axis c i) f x)) := by
  intro U hu hd g hg
  have ni : i ∉ U := fun hi' => hi (hu hi')
  have h1 := keep_fix hg ni a
  refine (tst_pr _ _ _ _).1.trans ((tst_pr _ _ _ _).2.trans
    (hf U (hu.trans (subset_insert ..)) ?_ _ (sub_fix h1 (keep_fix h1 ni c))))
  rw [card_insert_of_notMem hi]
  omega

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β γ ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Inhabited α]
  [DecidableEq β] [DecidableEq γ]

theorem lift {t : ι → Finset α} {a b : ι → α → β} {c : ι → α → γ}
    {S : Finset ι} {q M : ℝ} {d : ℕ} {f g : (ι → α) → ℝ}
    (hq : 0 ≤ q) (hm : 0 ≤ M) (h : ∀ i ∈ S, Gap (t i) (a i) (b i) (c i) q)
    (hf : fix t b S f) (hg : fix t a S g) (hl : Low t c S d M f) :
    tst (grid t) f g ≤ q^d * en (grid t) f + 2^S.card * M := by
  induction S using Finset.induction_on generalizing d f g with
  | empty =>
    cases d with
    | zero =>
      rw [pow_zero,one_mul]
      exact (tst_le ..).trans (le_add_of_nonneg_right (by positivity))
    | succ d =>
      have h1 := hl ∅ (Subset.refl _) (by simp) g (fun i hi => (notMem_empty i hi).elim)
      have h2 : 0 ≤ en (grid t) f := sum_nonneg fun _ _ => sq_nonneg _
      simp only [card_empty,pow_zero,one_mul]
      exact h1.trans (le_add_of_nonneg_left (by positivity))
  | @insert i S hi ih =>
    cases d with
    | zero =>
      rw [pow_zero,one_mul]
      exact (tst_le ..).trans (le_add_of_nonneg_right (by positivity))
    | succ d =>
      have h' := fun j (hj : j ∈ S) => h j (mem_insert_of_mem hj)
      have hf' : fix t b S f := fun j hj => hf j (mem_insert_of_mem hj)
      have hg' : fix t a S g := fun j hj => hg j (mem_insert_of_mem hj)
      have h1 := keep_fix hf' hi c
      have h2 := keep_fix hg' hi c
      have hp := ih h' h1 h2 (low_head hi hl)
      have hr := ih h' (keep_fix (sub_fix hf' h1) hi a) (sub_fix hg' h2) (low_tail hi hl a)
      have H := h i (mem_insert_self ..)
      have he := cut_gap H (hf i (mem_insert_self ..))
      have hq' := mul_le_mul_of_nonneg_left he (pow_nonneg hq d)
      have ht : stable (grid t) (axis a i) (fun x => g x - pr (grid t) (axis c i) g x) := by
        intro x hx y hy e
        dsimp only
        rw [hg i (mem_insert_self ..) x hx y hy e,
          gap_st H (pr_st _ _ _) x hx y hy e]
      rw [tst_move _ ht] at hr
      rw [← tst_split _ (axis c i),card_insert_of_notMem hi,
        ← pyth _ (axis c i) f,pow_succ,pow_succ]
      rw [pow_succ] at hp
      exact (add_le_add hp hr).trans (by linarith only [hq'])

theorem lift_scaled {t : ι → Finset α} {a b : ι → α → β} {c : ι → α → γ}
    {S : Finset ι} {q M D : ℝ} {d : ℕ} {f g : (ι → α) → ℝ}
    (hq : 0 ≤ q) (hm : 0 ≤ M) (hd : 0 < D)
    (h : ∀ i ∈ S, Gap (t i) (a i) (b i) (c i) q)
    (hf : fix t b S f) (hg : fix t a S g) (hl : Low t c S d M f)
    (h1 : en (grid t) f ≤ (grid t).card) (h2 : en (grid t) g ≤ (grid t).card)
    (h3 : q^d * (grid t).card + 2^S.card * M ≤ D^2 * (grid t).card) :
    ∑ x ∈ grid t, f x * g x ≤ D * (grid t).card := by
  have hg' : fix t a S (fun x => D * g x) := by
    intro i hi x hx y hy e
    exact congrArg (D*·) (hg i hi x hx y hy e)
  have hp := (lift hq hm h hf hg' hl).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left h1 (pow_nonneg hq d)) _).trans h3)
  rw [tst_eq] at hp
  simp only [en,mul_pow,mul_left_comm _ D,← mul_sum] at hp
  apply le_of_mul_le_mul_left _ hd
  unfold en at h2
  linarith only [hp,mul_le_mul_of_nonneg_left h2 (sq_nonneg D)]

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β γ ι : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α] [Inhabited α]
  [DecidableEq β] [DecidableEq γ]

theorem fix_global {t : ι → Finset α} {k : ι → α → β} {S : Finset ι}
    {g : (ι → α) → ℝ} (hg : fix t k S g) {x y} (hx : x ∈ grid t) (hy : y ∈ grid t)
    (hk : ∀ i ∈ S, k i (y i) = k i (x i)) (ho : ∀ i ∉ S, y i = x i) : g y = g x := by
  suffices h : ∀ T ⊆ S, g (fun i => if i ∈ T then y i else x i) = g x by
    have he : (fun i => if i ∈ S then y i else x i) = y :=
      funext fun i => by split <;> [rfl; exact (ho i (by assumption)).symm]
    rw [← he,h S (Subset.refl _)]
  intro T
  induction T using Finset.induction_on with
  | empty => simp
  | @insert i T hi ih =>
    intro ht
    let z := fun j => if j ∈ T then y j else x j
    have hz : z ∈ grid t := mem.mpr fun j => by
      unfold z; split
      · exact mem.mp hy j
      · exact mem.mp hx j
    have he : (fun j => if j ∈ insert i T then y j else x j) = update z i (y i) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [h,z]
    have hu := ht (mem_insert_self ..)
    rw [he,hg i hu z hz _ (upd hz (mem.mp hy i)) (upd_axis z (by
      simp only [z,ite_eq_right hi];exact hk i hu))]
    exact ih ((subset_insert ..).trans ht)

theorem improve {t : ι → Finset α} {k : ι → α → β} {c : ι → α → γ}
    {S T : Finset ι} {f g : (ι → α) → ℝ}
    (hf : fix t k S f) (hg : fix t c T g) :
    ∃ u, fix t c T u ∧ fix t k (S \ T) u ∧ tst (grid t) f g ≤ tst (grid t) f u := by
  suffices h : ∀ U ⊆ S \ T, ∃ u, fix t c T u ∧ fix t k U u ∧
      tst (grid t) f g ≤ tst (grid t) f u from h _ (Subset.refl _)
  intro U
  induction U using Finset.induction_on with
  | empty => exact fun _ => ⟨g,hg,fun i hi => (notMem_empty i hi).elim,le_rfl⟩
  | @insert i U hi ih =>
    intro hu
    obtain ⟨u,h1,h2,h3⟩ := ih ((subset_insert ..).trans hu)
    obtain ⟨hi',hi''⟩ := mem_sdiff.mp (hu (mem_insert_self ..))
    refine ⟨_,keep_fix h1 hi'' k,extend_fix h2 hi,h3.trans ?_⟩
    · rw [tst_eq,tst_eq]
      simp only [mul_comm (f _)]
      have ha := perp u (hf i hi')
      simp only [sub_mul,sum_sub_distrib] at ha
      rw [sub_eq_zero.mp ha]
      have hh := pyth (grid t) (axis k i) u
      have hn (v : (ι → α) → ℝ) : 0 ≤ en (grid t) v := sum_nonneg fun _ _ => sq_nonneg _
      linarith only [hh,hn (fun x => u x - pr (grid t) (axis k i) u x)]

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC CycleBox
noncomputable section
namespace CheckDD

def cyc {r : ℕ} (L : Fin (2*r) → ℕ) := grid (fun i => range (L i))
def total {n : ℕ} (x : W n) := ∑ i, x i

def CycleGap (r : ℕ) (hr : 2 ≤ r) (q : ℝ) :=
  ∀ L : Fin (2*r) → ℕ, (∀ i, 2 ≤ L i) → (∀ i j, L i ≤ L j + 1) →
    ∀ f : W (2*r) → ℝ, (∀ z : ℕ, ∑ x ∈ (cyc L).filter (fun x => total x = z), f x = 0) →
      en (cyc L) (pr (cyc L) (first r) (pr (cyc L) (second r hr) f)) ≤ q * en (cyc L) f

theorem proj_eq {n r : ℕ} (U : Finset (W n)) (p : W n → Fin r → ℕ) (f : W n → ℝ) :
    pr U p f = proj U p f := by
  funext x
  simp only [pr,mean,fiber,proj,funext_iff]

theorem exists_gap (r : ℕ) (hr : 2 ≤ r) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ CycleGap r hr q := by
  obtain ⟨l,hl,h1,h⟩ := Conjectures.Goldbach.PcEvenCycleMatchingGap r hr
  refine ⟨l^2,by positivity,by nlinarith,?_⟩
  intro L hl he f hf
  rw [proj_eq,proj_eq]
  exact h L hl he f hf

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC CycleBox
noncomputable section
namespace CheckDD

variable {α β γ δ ν μ : Type} [DecidableEq β] [DecidableEq γ] [DecidableEq δ]
  [DecidableEq μ]

structure Chart (s : Finset α) (t : Finset ν) where
  u : ν → α
  v : α → ν
  onU : ∀ y ∈ t, u y ∈ s
  onV : ∀ x ∈ s, v x ∈ t
  uv : ∀ x ∈ s, u (v x) = x
  vu : ∀ y ∈ t, v (u y) = y

variable {s : Finset α} {t : Finset ν} {k : α → β} {l : ν → μ} {p : α → δ} {z : α}

theorem Chart.sum (c : Chart s t) (f : α → ℝ) :
    ∑ x ∈ s, f x = ∑ y ∈ t, f (c.u y) :=
  sum_bij' (fun x _ => c.v x) (fun y _ => c.u y) c.onV c.onU c.uv c.vu
    (fun x h => congrArg f (c.uv x h).symm)

def Refines (s : Finset α) (k : α → β) (p : α → δ) :=
  ∀ x ∈ s, ∀ y ∈ s, k y = k x → p y = p x

def Maps (c : Chart s t) (k : α → β) (l : ν → μ) :=
  ∀ x ∈ t, ∀ y ∈ t, k (c.u y) = k (c.u x) ↔ l y = l x

theorem pr_chart (c : Chart (fiber s p z) t) (hz : z ∈ s)
    (hk : Refines s k p) (hc : Maps c k l) (f : α → ℝ) {x} (hx : x ∈ t) :
    pr s k f (c.u x) = pr t l (fun y => f (c.u y)) x := by
  have hu := mem_filter.mp (c.onU x hx)
  have ha (w) (hw : w ∈ fiber s k (c.u x)) : w ∈ fiber s p z :=
    mem_filter.mpr ⟨(mem_filter.mp hw).1,(hk _ hu.1 w (mem_filter.mp hw).1
      (mem_filter.mp hw).2).trans hu.2⟩
  have h1 (w) (hw : w ∈ fiber s k (c.u x)) : c.v w ∈ fiber t l x :=
    mem_filter.mpr ⟨c.onV w (ha w hw),(hc x hx _ (c.onV _ (ha w hw))).mp
      (by rw [c.uv _ (ha w hw)];exact (mem_filter.mp hw).2)⟩
  have h2 (y) (hy : y ∈ fiber t l x) : c.u y ∈ fiber s k (c.u x) :=
    mem_filter.mpr ⟨(mem_filter.mp (c.onU y (mem_filter.mp hy).1)).1,
      (hc x hx _ (mem_filter.mp hy).1).mpr (mem_filter.mp hy).2⟩
  let d : Chart (fiber s k (c.u x)) (fiber t l x) :=
    ⟨c.u,c.v,h2,h1,fun w hw => c.uv _ (ha w hw),fun y hy => c.vu _ (mem_filter.mp hy).1⟩
  have eq : (fiber s k (c.u x)).card = (fiber t l x).card :=
    card_bij' (fun w _ => c.v w) (fun y _ => c.u y) h1 h2 d.uv d.vu
  rw [pr,pr,mean,mean,eq,d.sum f]

variable {a b : α → β} {w : α → γ} {r : ℕ} {hr : 2 ≤ r} {q : ℝ}

def LocalCharts (s : Finset α) (a b : α → β) (w : α → γ) (p : α → δ) (r : ℕ) (hr : 2 ≤ r) :=
  ∀ z ∈ s, ∃ L : Fin (2*r) → ℕ, (∀ i, 2 ≤ L i) ∧ (∀ i j, L i ≤ L j + 1) ∧
    ∃ c : Chart (fiber s p z) (cyc L), Maps c a (first r) ∧ Maps c b (second r hr) ∧
      Maps c w total

theorem chart_gap (hgap : CycleGap r hr q) (ha : Refines s a w) (hb : Refines s b w)
    (hw : Refines s w p) (h : LocalCharts s a b w p r hr) : Gap s a b w q := by
  refine ⟨ha,?_⟩
  intro f hf g
  have hg : stable s b g := by
    intro x hx y hy he
    exact congrArg₂ (· - ·) (hf x hx y hy he) (pr_same s w f (hb x hx y hy he))
  have hh : Refines s a p := fun x hx y hy e => hw x hx y hy (ha x hx y hy e)
  rw [en,en,← partition_sum s p,← partition_sum s p (fun x => g x ^ 2),mul_sum]
  refine sum_le_sum ?_
  intro v hv
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hv
  obtain ⟨L,hL,hL',c,h₁,h₂,h₃⟩ := h z hz
  let u := fun x => g (c.u x)
  have ue (x) (hx : x ∈ cyc L) :
      u x = f (c.u x) - pr (cyc L) total (fun y => f (c.u y)) x := by
    exact congrArg (f (c.u x) - ·) (pr_chart c hz hw h₃ f hx)
  have hu (n : ℕ) : ∑ x ∈ (cyc L).filter (fun x => total x = n), u x = 0 :=
    (sum_congr rfl fun x hx => ue x (mem_filter.mp hx).1).trans (pr_cancel ..)
  have hs : stable (cyc L) (second r hr) u := by
    intro x hx y hy he
    exact hg _ (mem_filter.mp (c.onU _ hx)).1 _ (mem_filter.mp (c.onU _ hy)).1
      ((h₂ x hx y hy).mpr he)
  have eu (x) (hx : x ∈ cyc L) : pr s a g (c.u x) =
      pr (cyc L) (first r) (pr (cyc L) (second r hr) u) x := by
    rw [pr_chart c hz hh h₁ g hx]
    exact congrArg (_ * ·) (sum_congr rfl (fun y hy => (st_eq hs (mem_filter.mp hy).1).symm))
  change (∑ x ∈ fiber s p z, pr s a g x ^ 2) ≤ q * ∑ x ∈ fiber s p z, g x ^ 2
  rw [c.sum,c.sum (fun x => g x ^ 2)]
  exact le_trans (le_of_eq (sum_congr rfl (fun x hx => congrArg (· ^ 2) (eu x hx))))
    (hgap L hL hL' u hu)

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC CycleBox
noncomputable section
namespace CheckDD

abbrev Row (r : ℕ) := Fin r → ℕ × ℕ
abbrev Label := ℤ × ℕ × ℕ

def lab (d : ℕ) (x y : ℕ) : Label := ((x:ℤ) - y,x % d,y % d)
def rowset (r a m : ℕ) := grid (fun _ : Fin r => Ico a (a+m) ×ˢ Ico a (a+m))
def pk {r} (d : ℕ) (z : Row r) := fun j => ((z j).1 % d,(z j).2 % d)
def tot {r} (z : Row r) := ∑ j, ((z j).1 - ((z j).2:ℤ))
def wk {r} (d : ℕ) (z : Row r) := (pk d z,tot z)
def mk {r} (d : ℕ) (π : Equiv.Perm (Fin r)) (z : Row r) (j : Fin r) :=
  lab d (z (π j)).1 (z j).2

variable {r : ℕ}

theorem mk_refine (s : Finset (Row r)) (d : ℕ) (π : Equiv.Perm (Fin r)) :
    Refines s (mk d π) (wk d) := by
  intro x _ y _ he
  have hu (j) := congrFun he j
  simp only [mk,lab,Prod.mk.injEq] at hu
  apply Prod.ext
  · change pk d y = pk d x
    funext j
    exact Prod.ext (by simpa [pk] using (hu (π.symm j)).2.1) (hu j).2.2
  · have h (z : Row r) : tot z = ∑ j, ((z (π j)).1 - ((z j).2:ℤ)) := by
      rw [tot,sum_sub_distrib,sum_sub_distrib,Equiv.sum_comp π (fun j => ((z j).1:ℤ))]
    exact (h y).trans ((sum_congr rfl fun j _ => (hu j).1).trans (h x).symm)

def ev (j : Fin r) : Fin (2*r) := ⟨2*j.val,by omega⟩
def od (j : Fin r) : Fin (2*r) := ⟨2*j.val+1,by omega⟩
def zip2 {α} (a b : Fin r → α) (i : Fin (2*r)) :=
  let j : Fin r := ⟨i.val/2,by omega⟩
  if i.val % 2 = 0 then a j else b j

theorem zip_ev {α} (a b : Fin r → α) (j : Fin r) : zip2 a b (ev j) = a j := by
  have h : (⟨(ev j).val/2,by have := (ev j).isLt; omega⟩ : Fin r) = j :=
    Fin.ext (by simp [ev])
  simpa [zip2,h,show (ev j).val % 2 = 0 by unfold ev;dsimp;omega]

theorem zip_od {α} (a b : Fin r → α) (j : Fin r) : zip2 a b (od j) = b j := by
  have h : (⟨(od j).val/2,by have := (od j).isLt; omega⟩ : Fin r) = j :=
    Fin.ext (by simp only [od];omega)
  simpa [zip2,h,show (od j).val % 2 ≠ 0 by unfold od;dsimp;omega]

theorem ev_od (i : Fin (2*r)) : ∃ j : Fin r, i = ev j ∨ i = od j := by
  refine ⟨⟨i.val/2,by omega⟩,?_⟩
  simp only [ev,od,Fin.ext_iff]
  omega

theorem total_split (x : W (2*r)) :
    total x = ∑ j : Fin r, (x (ev j) + x (od j)) := by
  let f : Fin r ⊕ Fin r → Fin (2*r) := Sum.elim ev od
  have hj : Injective f := by
    rintro (i|i) (j|j) <;> simp only [f,Sum.elim_inl,Sum.elim_inr,reduceCtorEq,
      Sum.inl.injEq,Sum.inr.injEq,ev,od,Fin.ext_iff] <;> omega
  have hs : Surjective f := by
    intro i
    obtain ⟨j,hj|hj⟩ := ev_od i
    · exact ⟨.inl j,hj.symm⟩
    · exact ⟨.inr j,hj.symm⟩
  let e := Equiv.ofBijective f ⟨hj,hs⟩
  rw [total,← e.sum_comp x,Fintype.sum_sum_type,sum_add_distrib]
  rfl

theorem second_eq (hr : 2 ≤ r) (x : W (2*r)) (j : Fin r) :
    second r hr x j = x (ev (finRotate r j)) + x (od j) := by
  letI : NeZero r := ⟨by omega⟩
  have hx : 2 * (finRotate r j).val = Nat.mod (2*j.val+2) (2*r) := by
    change _ = (2*j.val+2) % (2*r)
    rw [finRotate_apply,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < r by omega),
      show 2*j.val+2 = 2*(j.val+1) by omega,Nat.mul_mod_mul_left]
  unfold second od ev
  rw [add_comm]
  exact congrArg (· + _) (congrArg x (Fin.ext hx.symm))

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC CycleBox
noncomputable section
namespace CheckDD

def size (d a m v : ℕ) := (m + d - 1 - ((v - a) % d)) / d
def put (d a v n : ℕ) := a + (v-a) % d + d*n
def get (d a w : ℕ) := (w-a)/d
def lens {r} (d a m : ℕ) (z : Row r) :=
  zip2 (fun j => size d a m (z j).1) (fun j => size d a m (z j).2)

variable {d a m v w u : ℕ} {r : ℕ} {z : Row r}
theorem sizes (hd : d = 1 ∨ d = 2) (hm : 4 ≤ m) :
    2 ≤ size d a m v ∧ size d a m v ≤ size d a m w + 1 := by
  unfold size; rcases hd with rfl|rfl <;> omega

theorem put_in (hd : d = 1 ∨ d = 2) (hv : v ∈ Ico a (a+m)) (hu : u < size d a m v) :
    put d a v u ∈ Ico a (a+m) ∧ put d a v u % d = v % d ∧ get d a (put d a v u) = u := by
  rw [mem_Ico] at hv ⊢
  unfold size at hu
  unfold get put
  rcases hd with rfl|rfl <;> omega

theorem get_in (hd : d = 1 ∨ d = 2) (hv : v ∈ Ico a (a+m))
    (hw : w ∈ Ico a (a+m)) (he : w % d = v % d) :
    get d a w < size d a m v ∧ put d a v (get d a w) = w := by
  rw [mem_Ico] at hv hw
  unfold put get size
  rcases hd with rfl|rfl <;> omega

theorem length_ok (hd : d = 1 ∨ d = 2) (hm : 4 ≤ m) (z : Row r) (a : ℕ) :
    (∀ i, 2 ≤ lens d a m z i) ∧ (∀ i j, lens d a m z i ≤ lens d a m z j + 1) := by
  constructor
  · intro i
    obtain ⟨j,rfl|rfl⟩ := ev_od i <;> simp only [lens,zip_ev,zip_od] <;>
      exact (sizes (w := 0) hd hm).1
  · intro i j
    obtain ⟨k,rfl|rfl⟩ := ev_od i <;> obtain ⟨l,rfl|rfl⟩ := ev_od j <;>
      simp only [lens,zip_ev,zip_od] <;> exact (sizes hd hm).2

def pack (d a m : ℕ) (z : Row r) (x : W (2*r)) : Row r :=
  fun j => (put d a (z j).1 (x (ev j)),put d a (z j).2 (size d a m (z j).2-1-x (od j)))

def extract (d a m : ℕ) (z w : Row r) : W (2*r) :=
  zip2 (fun j => get d a (w j).1) (fun j => size d a m (z j).2 - 1 - get d a (w j).2)

theorem cyc_mem {x : W (2*r)} (hx : x ∈ cyc (lens d a m z)) (j : Fin r) :
    x (ev j) < size d a m (z j).1 ∧ x (od j) < size d a m (z j).2 := by
  constructor
  · simpa only [lens,zip_ev] using mem_range.mp (mem.mp hx (ev j))
  · simpa only [lens,zip_od] using mem_range.mp (mem.mp hx (od j))

theorem pack_mem (hd : d = 1 ∨ d = 2) (hz : z ∈ rowset r a m) {x} (hx : x ∈ cyc (lens d a m z)) :
    pack d a m z x ∈ fiber (rowset r a m) (pk d) z ∧ extract d a m z (pack d a m z x) = x := by
  have h (j) := mem_product.mp (mem.mp hz j)
  have h1 (j) := put_in hd (h j).1 (cyc_mem hx j).1
  have h2 (j) := put_in hd (h j).2
    (show size d a m (z j).2-1-x (od j) < size d a m (z j).2 by have := cyc_mem hx j; omega)
  refine ⟨mem_filter.mpr ⟨mem.mpr (fun j => mem_product.mpr ⟨(h1 j).1,(h2 j).1⟩),
    funext fun j => Prod.ext (h1 j).2.1 (h2 j).2.1⟩,?_⟩
  funext i
  obtain ⟨j,rfl|rfl⟩ := ev_od i
  · rw [extract,zip_ev]; exact (h1 j).2.2
  · rw [extract,zip_od]
    dsimp only [pack]
    rw [(h2 j).2.2]
    have := cyc_mem hx j
    omega

theorem extract_mem (hd : d = 1 ∨ d = 2) (hz : z ∈ rowset r a m) {w}
    (hw : w ∈ fiber (rowset r a m) (pk d) z) :
    extract d a m z w ∈ cyc (lens d a m z) ∧ pack d a m z (extract d a m z w) = w := by
  obtain ⟨hw,he⟩ := mem_filter.mp hw
  have h (j) := mem_product.mp (mem.mp hz j)
  have h' (j) := mem_product.mp (mem.mp hw j)
  have h1 (j) := get_in hd (h j).1 (h' j).1 (congrArg Prod.fst (congrFun he j))
  have h2 (j) := get_in hd (h j).2 (h' j).2 (congrArg Prod.snd (congrFun he j))
  constructor
  · refine mem.mpr fun i => mem_range.mpr ?_
    obtain ⟨j,rfl|rfl⟩ := ev_od i
    · rw [extract,lens,zip_ev,zip_ev]; exact (h1 j).1
    · rw [extract,lens,zip_od,zip_od]; have := (h2 j).1; omega
  · funext j
    apply Prod.ext
    · simp only [pack,extract,zip_ev,(h1 j).2]
    · simp only [pack,extract,zip_od]
      rw [show size d a m (z j).2 - 1 - (size d a m (z j).2 - 1 - get d a (w j).2) =
        get d a (w j).2 by have := (h2 j).1; omega,(h2 j).2]

def chart (hd : d = 1 ∨ d = 2) (hz : z ∈ rowset r a m) :
    Chart (fiber (rowset r a m) (pk d) z) (cyc (lens d a m z)) :=
  ⟨pack d a m z,extract d a m z,fun _ h => (pack_mem hd hz h).1,
    fun _ h => (extract_mem hd hz h).1,fun _ h => (extract_mem hd hz h).2,
    fun _ h => (pack_mem hd hz h).2⟩

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC CycleBox
noncomputable section
namespace CheckDD

variable {d a m : ℕ} {r : ℕ} {z : Row r}

def offset (d a m v w : ℕ) : ℤ :=
  ((v-a) % d:ℕ) - (((w-a) % d:ℕ):ℤ) - (d:ℤ) * ((size d a m w:ℤ)-1)

theorem pack_eq {x} (hx : x ∈ cyc (lens d a m z)) (i j : Fin r) :
    ((pack d a m z x i).1:ℤ) - (pack d a m z x j).2 =
      offset d a m (z i).1 (z j).2 + (d:ℤ) * ((x (ev i) + x (od j) : ℕ):ℤ) := by
  have h := (cyc_mem hx j).2
  unfold pack put offset
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_mul,Nat.cast_mul,
    Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
  push_cast
  ring

theorem map_one (hd : d = 1 ∨ d = 2) (hz : z ∈ rowset r a m)
    {x y} (hx : x ∈ cyc (lens d a m z)) (hy : y ∈ cyc (lens d a m z))
    (π : Equiv.Perm (Fin r)) (j : Fin r) :
    mk d π (pack d a m z y) j = mk d π (pack d a m z x) j ↔
      y (ev (π j)) + y (od j) = x (ev (π j)) + x (od j) := by
  have he := (mem_filter.mp (pack_mem hd hz hy).1).2.trans
    (mem_filter.mp (pack_mem hd hz hx).1).2.symm
  have e1 := congrArg Prod.fst (congrFun he (π j))
  have e2 := congrArg Prod.snd (congrFun he j)
  dsimp only [pk] at e1 e2
  have hn : (d:ℤ) ≠ 0 := by omega
  simp only [mk,lab,Prod.mk.injEq,e1,e2,and_true,pack_eq hx,pack_eq hy,add_right_inj,mul_right_inj' hn,Nat.cast_inj]

theorem pack_tot {x} (hx : x ∈ cyc (lens d a m z)) :
    tot (pack d a m z x) = (∑ j, offset d a m (z j).1 (z j).2) + (d:ℤ) * total x := by
  rw [total_split,Nat.cast_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => pack_eq hx j j

theorem row_gap {hr : 2 ≤ r} {q : ℝ} (h : CycleGap r hr q)
    (hd : d = 1 ∨ d = 2) (hm : 4 ≤ m) (a : ℕ) :
    Gap (rowset r a m) (mk d (Equiv.refl (Fin r))) (mk d (finRotate r)) (wk d) q := by
  refine chart_gap h (mk_refine _ _ _) (mk_refine _ _ _) (p := pk d)
    (fun _ _ _ _ e => congrArg Prod.fst e) ?_
  intro z hz
  obtain ⟨h1,h2⟩ := length_ok hd hm z a
  refine ⟨_,h1,h2,chart hd hz,?_,?_,?_⟩
  · intro x hx y hy
    rw [funext_iff,funext_iff]
    exact forall_congr' (fun j => map_one hd hz hx hy _ j)
  · intro x hx y hy
    rw [funext_iff,funext_iff]
    exact forall_congr' (fun j => by
      rw [second_eq,second_eq]; exact map_one hd hz hx hy _ j)
  · intro x hx y hy
    have he := (mem_filter.mp (pack_mem hd hz hy).1).2.trans
      (mem_filter.mp (pack_mem hd hz hx).1).2.symm
    have hn : (d:ℤ) ≠ 0 := by omega
    change wk d (pack d a m z y) = wk d (pack d a m z x) ↔ _
    simp only [wk,Prod.mk.injEq,he,true_and,pack_tot hx,pack_tot hy,add_right_inj,
      mul_right_inj' hn,Nat.cast_inj]

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β : Type}

theorem avg_mul (s : Finset α) (a : ℝ) (f : α → ℝ) :
    mean s (fun x => a * f x) = a * mean s f := by
  rw [mean,← mul_sum,mul_left_comm,mean]

theorem avg_mul' (s : Finset α) (a : ℝ) (f : α → ℝ) :
    mean s (fun x => f x * a) = mean s f * a := by
  rw [mean,← sum_mul,← mul_assoc,mean]

theorem avg_swap (s : Finset α) (t : Finset β) (f : α → β → ℝ) :
    mean s (fun x => mean t (f x)) = mean t (fun y => mean s (fun x => f x y)) := by
  simp only [mean,← mul_sum]
  rw [sum_comm,mul_left_comm]

theorem avg_congr {s : Finset α} {f g : α → ℝ} (he : ∀ a ∈ s, f a = g a) :
    mean s f = mean s g := congrArg (_ * ·) (sum_congr rfl he)

theorem avgsq {s : Finset α} (hs : s.Nonempty) (f : α → ℝ) :
    (mean s f)^2 ≤ mean s (fun a => f a^2) := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := f)
  have hn : 0 < (s.card:ℝ) := Nat.cast_pos.mpr hs.card_pos
  rw [mean,mean,mul_pow,inv_pow,inv_mul_le_iff₀ (by positivity),sq (s.card:ℝ),mul_assoc,
    mul_inv_cancel_left₀ hn.ne']
  exact h

theorem avgsq_mul {s : Finset α} (hs : s.Nonempty) {g : α → ℝ}
    (hg : ∀ x ∈ s, |g x| ≤ 1) (f : α → ℝ) :
    (mean s (fun x => f x*g x))^2 ≤ mean s (fun x => f x^2) := by
  refine (avgsq hs _).trans (mean_le (fun x hx => ?_))
  rw [mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (by have := abs_le.mp (hg x hx); nlinarith)

def kernel (t : Finset β) (A : α → β → ℝ) (x y : α) :=
  mean t fun z => A x z * A y z

def path (s : Finset α) (D : α → α → ℝ) : ℕ → α → α → ℝ
| 0 => D
| n+1 => fun x y => mean s fun z => D x z * path s D n z y

theorem path_add (s : Finset α) (D : α → α → ℝ) (m n : ℕ) (x y : α) :
    path s D (m+n+1) x y = mean s (fun z => path s D m x z * path s D n z y) := by
  induction m generalizing x with
  | zero => simp only [zero_add,path]
  | succ m ih =>
    rw [Nat.succ_add,path]
    simp only [ih,← avg_mul]
    rw [avg_swap]
    simp only [path]
    refine avg_congr fun z _ => ?_
    rw [← avg_mul']
    exact avg_congr fun _ _ => (mul_assoc ..).symm

theorem path_symm (s : Finset α) {D : α → α → ℝ} (h : ∀ x y, D x y = D y x)
    (n : ℕ) (x y : α) : path s D n x y = path s D n y x := by
  induction n generalizing x y with
  | zero => exact h _ _
  | succ n ih =>
    calc
      _ = mean s (fun z => path s D n y z * path s D 0 z x) := by
        rw [path]
        refine avg_congr fun z _ => ?_
        change D x z * path s D n z y = path s D n y z * D z x
        rw [ih z y,h x z,mul_comm]
      _ = _ := (path_add s D n 0 y x).symm

def form (s : Finset α) (f : α → ℝ) (D : α → α → ℝ) :=
  mean s fun x => (mean s fun y => D x y * f y) * f x

theorem form_kernel (s : Finset α) (t : Finset β) (f : α → ℝ) (A : α → β → ℝ) :
    form s f (kernel t A) = mean t (fun z => (mean s fun x => A x z * f x)^2) := by
  unfold form kernel
  simp only [← avg_mul']
  have he (x : α) : mean s (fun y => mean t fun z => A x z * A y z * f y * f x) =
      mean t (fun z => mean s fun y => A x z * A y z * f y * f x) :=
    avg_swap s t (fun y z => A x z * A y z * f y * f x)
  simp only [he]
  rw [avg_swap]
  refine avg_congr fun z _ => ?_
  rw [sq]
  simp only [← avg_mul',← avg_mul]
  exact avg_congr fun x _ => avg_congr fun y _ => by ring

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β : Type} {s : Finset α} {t : Finset β} {f : α → ℝ} {g : β → ℝ}
  {D : α → α → ℝ}

def pairing (s : Finset α) (t : Finset β) (f : α → ℝ) (g : β → ℝ) (A : α → β → ℝ) :=
  mean t (fun z => (mean s fun x => A x z * f x) * g z)

theorem path_double (s : Finset α) (h : ∀ x y, D x y = D y x) (n : ℕ) :
    path s D (n+n+1) = kernel s (path s D n) := by
  funext x y
  rw [path_add,kernel]
  exact avg_congr fun z _ => congrArg (_ * ·) (path_symm s h n z y)

theorem form_sq {D : α → α → ℝ} (h : ∀ x y, D x y = D y x)
    (hs : s.Nonempty) (hf : ∀ x ∈ s, |f x| ≤ 1) :
    (form s f D)^2 ≤ form s f (kernel s D) := by
  rw [form_kernel]
  refine le_trans (avgsq_mul hs hf (fun x => mean s fun y => D x y * f y)) ?_
  exact (avg_congr fun x _ => congrArg (· ^ 2)
    (avg_congr fun y _ => congrArg (· * f y) (h x y))).le

theorem form_diag {D : α → α → ℝ} (hs : s.Nonempty) (hf : ∀ x ∈ s, |f x| ≤ 1) :
    (form s f D)^2 ≤ mean s (fun x => kernel s D x x) := by
  refine le_trans (avgsq_mul hs hf (fun x => mean s fun y => D x y * f y)) ?_
  refine mean_le fun x _ => (avgsq_mul hs hf (D x)).trans_eq ?_
  exact avg_congr fun y _ => sq _

theorem pwr (A : α → β → ℝ) (hs : s.Nonempty) (ht : t.Nonempty)
    (hf : ∀ x ∈ s, |f x| ≤ 1) (hg : ∀ z ∈ t, |g z| ≤ 1) (k : ℕ) :
    (pairing s t f g A ^ 2)^(2^k) ≤ form s f (path s (kernel t A) (2^k-1)) := by
  induction k with
  | zero =>
    rw [pow_zero,pow_one,Nat.sub_self,path,form_kernel]
    exact avgsq_mul ht hg _
  | succ k ih =>
    have he : 2^(k+1)-1 = 2^k-1 + (2^k-1) + 1 := by
      have h : 0 < (2:ℕ)^k := by positivity
      rw [pow_succ]
      omega
    have he' (x y) : kernel t A x y = kernel t A y x :=
      avg_congr fun _ _ => mul_comm ..
    rw [he,path_double _ he',pow_succ (2:ℕ) k,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) ih 2).trans (form_sq (path_symm s he' _) hs hf)

def cube (s : Finset α) (n : ℕ) := grid (fun _ : Fin n => s)

theorem cons_mean (s : Finset α) (n : ℕ) (u : (Fin (n+1) → α) → ℝ) :
    mean (cube s (n+1)) u = mean s (fun x => mean (cube s n) fun z => u (Fin.cons x z)) := by
  have hu (z : Fin (n+1) → α) (hz : z ∈ cube s (n+1)) :
      (z 0,Fin.tail z) ∈ s ×ˢ cube s n :=
    mem_product.mpr ⟨mem.mp hz 0,mem.mpr fun j => mem.mp hz j.succ⟩
  have hv (w : α × (Fin n → α)) (hw : w ∈ s ×ˢ cube s n) :
      (Fin.cons w.1 w.2 : Fin (n+1) → α) ∈ cube s (n+1) := by
    obtain ⟨h1,h2⟩ := mem_product.mp hw
    refine mem.mpr ?_
    intro i
    cases i using Fin.cases with
    | zero => exact h1
    | succ j => simpa using mem.mp h2 j
  have he : (∑ z ∈ cube s (n+1), u z) =
      ∑ w ∈ s ×ˢ cube s n, u (Fin.cons w.1 w.2) :=
    sum_bij' (fun z _ => (z 0,Fin.tail z)) (fun w _ => Fin.cons w.1 w.2) hu hv
      (fun z _ => Fin.cons_self_tail z) (fun w _ => by simp) (fun z _ => by simp)
  have hc : (cube s n).card = s.card^n := by simp [cube,grid,Fintype.card_piFinset]
  have hc' : (cube s (n+1)).card = s.card * (cube s n).card := by
    rw [hc]; simp [cube,grid,Fintype.card_piFinset,pow_succ',mul_comm]
  rw [mean,he,hc',sum_product,mean]
  simp only [mean,← mul_sum,Nat.cast_mul,mul_inv, mul_assoc]

def cycMean (s : Finset α) (D : α → α → ℝ) (r : ℕ) :=
  mean (cube s r) fun z => ∏ j, D (z j) (z (finRotate r j))

theorem path_prod (s : Finset α) (D : α → α → ℝ) (n) (x y : α) :
    path s D n x y = mean (cube s n) fun z =>
      ∏ j : Fin (n+1), D (@Fin.cons n (fun _ => α) x z j) (@Fin.snoc n (fun _ => α) z y j) := by
  induction n generalizing x with
  | zero =>
    have he : (cube s 0).Nonempty := ⟨Fin.elim0,mem.mpr fun i => Fin.elim0 i⟩
    simp only [path,Fin.prod_univ_succ,Fin.cons_zero,Finset.univ_eq_empty,
      prod_empty,mul_one,show (0 : Fin (0+1)) = Fin.last 0 from rfl,Fin.snoc_last]
    exact (mean_const he _).symm
  | succ n ih =>
    rw [path,cons_mean]
    refine avg_congr fun w _ => ?_
    rw [ih,← avg_mul]
    refine avg_congr fun z _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ,← Fin.cons_snoc_eq_snoc_cons]
    simp only [Fin.cons_zero,Fin.cons_succ]

theorem cycle_trace (s : Finset α) (D : α → α → ℝ) (n) :
    cycMean s D (n+1) = mean s fun x => path s D n x x := by
  rw [cycMean,cons_mean]
  exact avg_congr fun x _ => by rw [path_prod]; simp only [Fin.snoc_eq_cons_rotate]

theorem cyclic (A : α → β → ℝ) (hs : s.Nonempty) (ht : t.Nonempty)
    (hf : ∀ x ∈ s, |f x| ≤ 1) (hg : ∀ z ∈ t, |g z| ≤ 1) (k : ℕ) :
    (pairing s t f g A ^ 2)^(2^(k+1)) ≤ cycMean s (kernel t A) (2^(k+1)) := by
  have h (x y) : kernel t A x y = kernel t A y x := avg_congr fun _ _ => mul_comm ..
  have he : 2^(k+1) = 2^k-1 + (2^k-1) + 1 + 1 := by
    have h : 0 < (2:ℕ)^k := by positivity
    rw [pow_succ]; omega
  conv_rhs => rw [he,cycle_trace]
  simp only [path_double _ h]
  rw [pow_succ (2:ℕ) k,pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (pwr A hs ht hf hg k) 2).trans (form_diag hs hf)

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {h r : ℕ} {α β : Type}

theorem Chart.card {s : Finset α} {t : Finset β} (c : Chart s t) : s.card = t.card :=
  card_bij' (fun x _ => c.v x) (fun y _ => c.u y) c.onV c.onU c.uv c.vu

theorem Chart.avg {s : Finset α} {t : Finset β} (c : Chart s t) (f : α → ℝ) :
    mean s f = mean t (fun x => f (c.u x)) := by rw [mean,mean,c.card,c.sum]

theorem mean_prod (s : Finset α) (t : Finset β) (f : α × β → ℝ) :
    mean (s ×ˢ t) f = mean s (fun a => mean t (fun b => f (a,b))) := by
  simp only [mean,card_product,Nat.cast_mul,mul_inv,sum_product,← mul_sum,mul_assoc]

theorem mean_pi {ι : Type} [Fintype ι] [DecidableEq ι]
    (t : ι → Finset α) (f : ι → α → ℝ) :
    mean (grid t) (fun z => ∏ i, f i (z i)) = ∏ i, mean (t i) (f i) := by
  simp only [mean,grid,Fintype.card_piFinset,Nat.cast_prod,prod_mul_distrib,prod_inv_distrib,
    prod_univ_sum]

def multi (k : α → β) (v : Fin r → α) := fun j => k (v j)
def copies (f : α → ℝ) (v : Fin r → α) := ∏ j, f (v j)

theorem pr_cube [DecidableEq β] (s : Finset α) (k : α → β) (f : α → ℝ)
    (z : Fin r → α) :
    pr (cube s r) (multi k) (copies f) z = ∏ j, pr s k f (z j) := by
  have h : fiber (cube s r) (multi k) z = grid (fun j => fiber s k (z j)) := by
    ext w
    simp only [fiber,cube,mem_filter,mem,multi,funext_iff,forall_and]
  rw [pr,h]
  exact mean_pi _ (fun _ => f)

abbrev Mat (h r : ℕ) := Fin h → Row r
abbrev Box (h : ℕ) := Fin h → Finset ℕ

def rows (r : ℕ) (s t : Box h) (i : Fin h) : Finset (Row r) :=
  cube (s i ×ˢ t i) r
def cols (π : Equiv.Perm (Fin r)) (x : Mat h r) (j : Fin r) : Two h :=
  (fun i => (x i (π j)).1,fun i => (x i j).2)
def uncols (π : Equiv.Perm (Fin r)) (z : Fin r → Two h) : Mat h r :=
  fun i j => ((z (π.symm j)).1 i,(z j).2 i)

def matChart (s t : Box h) (π : Equiv.Perm (Fin r)) :
    Chart (grid (rows r s t)) (cube (grid s ×ˢ grid t) r) where
  u := uncols π
  v := cols π
  onU z hz := mem.mpr fun i => mem.mpr fun j => mem_product.mpr
    ⟨mem.mp (mem_product.mp (mem.mp hz (π.symm j))).1 i,
      mem.mp (mem_product.mp (mem.mp hz j)).2 i⟩
  onV x hx := mem.mpr fun j => mem_product.mpr
    ⟨mem.mpr fun i => (mem_product.mp (mem.mp (mem.mp hx i) (π j))).1,
      mem.mpr fun i => (mem_product.mp (mem.mp (mem.mp hx i) j)).2⟩
  uv x _ := by ext i j <;> simp [cols,uncols]
  vu y _ := by ext j i <;> simp [cols,uncols]

def pairChart (s : Finset α) (t : Finset β) (r : ℕ) :
    Chart (cube (s ×ˢ t) r) (cube s r ×ˢ cube t r) where
  u z := fun j => (z.1 j,z.2 j)
  v x := (fun j => (x j).1,fun j => (x j).2)
  onU z hz := mem.mpr fun j => mem_product.mpr
    ⟨mem.mp (mem_product.mp hz).1 j,mem.mp (mem_product.mp hz).2 j⟩
  onV x hx := mem_product.mpr
    ⟨mem.mpr fun j => (mem_product.mp (mem.mp hx j)).1,
      mem.mpr fun j => (mem_product.mp (mem.mp hx j)).2⟩
  uv _ _ := rfl
  vu _ _ := rfl

def matrixVal (π : Equiv.Perm (Fin r)) (A : Two h → ℝ) (x : Mat h r) :=
  ∏ j, A (cols π x j)

theorem matrix_mean (s t : Box h) (A : Two h → ℝ) (r : ℕ) :
    mean (grid (rows r s t)) (fun x =>
      matrixVal (finRotate r) A x * matrixVal (Equiv.refl (Fin r)) A x) =
      cycMean (grid s) (kernel (grid t) (fun x y => A (x,y))) r := by
  rw [(matChart s t (Equiv.refl (Fin r))).avg,(pairChart _ _ r).avg,mean_prod,cycMean]
  refine avg_congr fun x _ => ?_
  rw [show (∏ j, kernel (grid t) (fun x y => A (x,y)) (x j) (x (finRotate r j))) =
    mean (cube (grid t) r) (fun y => ∏ j, A (x j,y j) * A (x (finRotate r j),y j))
    from (mean_pi (fun _ : Fin r => grid t)
      (fun j y => A (x j,y) * A (x (finRotate r j),y))).symm]
  refine avg_congr fun y _ => ?_
  rw [matrixVal,matrixVal,mul_comm,← prod_mul_distrib]
  rfl

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {h r d : ℕ} {π : Equiv.Perm (Fin r)} {s t : Box h} {V U : Finset (Fin h)}
  {f : Two h → ℝ}

def tags (d : ℕ) (V : Finset (Fin h)) (x : Two h) : Fin h → Label := tag d V x

def batch (s t : Box h) (d : ℕ) (V : Finset (Fin h)) (π : Equiv.Perm (Fin r))
    (f : Two h → ℝ) := matrixVal π (pr (grid s ×ˢ grid t) (tags d V) f)

def axisK (h d : ℕ) (π : Equiv.Perm (Fin r)) (_ : Fin h) := mk d π
def axisW (h d r : ℕ) (_ : Fin h) := @wk r d

theorem fixed_batch (π : Equiv.Perm (Fin r)) :
    fix (rows r s t) (axisK h d π) Vᶜ (batch s t d V π f) := by
  intro i hi x _ y _ he
  obtain ⟨ho,he⟩ := axis_iff.mp he
  unfold batch matrixVal
  exact prod_congr rfl fun j _ => pr_same (grid s ×ˢ grid t) (tags d V) f (y := cols π y j) (x := cols π x j) (by
    funext k
    by_cases hk : k = i
    · subst k
      simp only [tags,tag,ite_eq_right (mem_compl.mp hi)]
      exact congrFun he j
    · simp only [tags,tag,cols,ho _ hk])

def narrow (d : ℕ) (U : Finset (Fin h)) (x : Fin h → ℕ) :=
  fun i => if i ∈ U then x i % d else x i
def bucket (d : ℕ) (U : Finset (Fin h)) (z : Two h) := (narrow d U z.1,narrow d U z.2)
def delta (U : Finset (Fin h)) (z : Two h) := fun i =>
  if i ∈ U then (z.1 i:ℤ) - z.2 i else 0
def sumD (U : Finset (Fin h)) (z : Fin r → Two h) := ∑ j, delta U (z j)
def fullKey (d : ℕ) (U : Finset (Fin h)) (z : Fin r → Two h) :=
  (multi (bucket d U) z,sumD U z)

theorem delta_tot (z : Fin r → Two h) (i : Fin h) (hi : i ∈ U) :
    tot (uncols π z i) = sumD U z i := by
  simp only [tot,uncols,sumD,Finset.sum_apply,delta,hi,ite_true,sum_sub_distrib]
  rw [Equiv.sum_comp π.symm (fun j => ((z j).1 i:ℤ))]

theorem batch_high {g : Mat h r → ℝ}
    (hg : fix (rows r s t) (axisW h d r) U g) (π : Equiv.Perm (Fin r)) :
    stable (cube (grid s ×ˢ grid t) r) (fullKey d U) (fun z => g (uncols π z)) := by
  intro x hx y hy he
  have hu := (matChart s t π).onU
  refine fix_global hg (hu _ hx) (hu _ hy) ?_ ?_
  · intro i hi
    have h (j) := congrFun (congrArg Prod.fst he) j
    refine Prod.ext ?_ ?_
    · funext j
      have h1 := congrFun (congrArg Prod.fst (h (π.symm j))) i
      have h2 := congrFun (congrArg Prod.snd (h j)) i
      simpa only [axisW,wk,pk,uncols,fullKey,multi,bucket,narrow,hi,ite_true] using congrArg₂ Prod.mk h1 h2
    · change tot (uncols π y i) = tot (uncols π x i)
      rw [delta_tot y i hi,delta_tot x i hi]
      exact congrFun (congrArg Prod.snd he) i
  · intro i hi
    funext j
    have h (j) := congrFun (congrArg Prod.fst he) j
    have h1 := congrFun (congrArg Prod.fst (h (π.symm j))) i
    have h2 := congrFun (congrArg Prod.snd (h j)) i
    simpa only [uncols,fullKey,multi,bucket,narrow,hi,ite_false] using congrArg₂ Prod.mk h1 h2

def Pinned (s t : Box h) (V : Finset (Fin h)) :=
  ∀ i ∈ V, ∀ x ∈ s i ×ˢ t i, ∀ y ∈ s i ×ˢ t i, x = y

theorem batch_stable {g : Mat h r → ℝ} (hp : Pinned s t V)
    (hg : fix (rows r s t) (axisW h d r) U g)
    (ha : fix (rows r s t) (axisK h d π) (Vᶜ \ U) g) :
    stable (cube (grid s ×ˢ grid t) r) (multi (tags d V)) (fun z => g (uncols π z)) := by
  intro x hx y hy he
  have hu := (matChart s t π).onU
  have hk : fix (rows r s t) (axisK h d π) Vᶜ g := by
    intro i hi
    by_cases hh : i ∈ U
    · intro u hu' v hv' e
      obtain ⟨ho,e'⟩ := axis_iff.mp e
      refine hg i hh _ hu' _ hv' (axis_iff.mpr ⟨ho,?_⟩)
      exact mk_refine _ _ π _ (mem.mp hu' i) _ (mem.mp hv' i) e'
    · exact ha _ (mem_sdiff.mpr ⟨hi,hh⟩)
  refine fix_global hk (hu _ hx) (hu _ hy) ?_ ?_
  · intro i hi
    funext j
    have hh := congrFun (congrFun he j) i
    simpa only [show Nat.mod = (fun x y : ℕ => x % y) from rfl,axisK,mk,lab,matChart,uncols,Equiv.symm_apply_apply,multi,tags,tag,
      ite_eq_right (mem_compl.mp hi)] using hh
  · intro i hi
    funext j
    exact hp i (by simpa using hi) _ (mem.mp (mem.mp (hu _ hy) i) j)
      _ (mem.mp (mem.mp (hu _ hx) i) j)

end CheckDD
end
end SphMS

namespace SphMS
open Finset Function SpherePC
noncomputable section
namespace CheckDD

variable {α β : Type} {h r d : ℕ} {π : Equiv.Perm (Fin r)} {s t : Box h} {V U : Finset (Fin h)}
  {f : Two h → ℝ}

theorem pr_abs [DecidableEq β] {T : Finset α} {g : α → ℝ}
    (hg : ∀ x ∈ T, |g x| ≤ 1) (k : α → β) {x} (hx : x ∈ T) :
    |pr T k g x| ≤ 1 := by
  have hn : (fiber T k x).Nonempty := ⟨x,mem_filter.mpr ⟨hx,rfl⟩⟩
  rw [pr,mean,abs_mul,abs_of_nonneg (by positivity : 0 ≤ ((fiber T k x).card:ℝ)⁻¹)]
  refine le_trans (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)) ?_
  exact (mean_le (s := fiber T k x) (f := fun x => |g x|) (g := fun _ => 1)
    (fun z hz => hg z (mem_filter.mp hz).1)).trans_eq (mean_const hn 1)

theorem batch_en (hf : ∀ u ∈ grid s ×ˢ grid t, |f u| ≤ 1) :
    en (grid (rows r s t)) (batch s t d V π f) ≤ (grid (rows r s t)).card := by
  refine (sum_le_sum (g := fun _ => (1:ℝ)) (s := grid (rows r s t)) ?_).trans_eq (by simp)
  intro x hx
  have h : |batch s t d V π f x| ≤ 1 := by
    rw [batch,matrixVal,abs_prod]
    refine (prod_le_prod₀ (g := fun _ => (1:ℝ)) (fun _ _ => abs_nonneg _) ?_).trans_eq (by simp)
    exact fun j _ => pr_abs hf _ (mem.mp ((matChart s t π).onV _ hx) j)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) h

theorem chart_tst {S : Finset α} {T : Finset β} (ch : Chart S T) (f g : α → ℝ) :
    tst S f g = tst T (fun x => f (ch.u x)) (fun x => g (ch.u x)) := ch.sum _

def Dual (s t : Box h) (d r : ℕ) (U : Finset (Fin h)) (f : Two h → ℝ) (M : ℝ) :=
  let T := cube (grid s ×ˢ grid t) r
  ∀ g, stable T (fullKey d U) g → tst T (copies f) g ≤ (T.card:ℝ) * M

theorem batch_dual {g : Mat h r → ℝ} {M : ℝ} (hp : Pinned s t V)
    (hg : fix (rows r s t) (axisW h d r) U g)
    (ha : fix (rows r s t) (axisK h d π) (Vᶜ \ U) g) (hd : Dual s t d r U f M) :
    tst (grid (rows r s t)) (batch s t d V π f) g ≤
      ((grid (rows r s t)).card:ℝ) * M := by
  let K := tags d V
  let C := grid s ×ˢ grid t
  have he : (fun x => batch s t d V π f ((matChart s t π).u x)) =
      pr (cube C r) (multi K) (copies f) := by
    funext x
    rw [pr_cube,batch,matrixVal]
    exact prod_congr rfl fun j _ => congrArg (pr C K f) (show
      cols π ((matChart s t π).u x) j = x j by ext <;> simp [cols,matChart,uncols])
  rw [chart_tst (matChart s t π),he,(matChart s t π).card]
  exact (tst_move (copies f) (batch_stable hp hg ha)).le.trans (hd _ (batch_high hg π))

theorem batch_low {M : ℝ} (hp : Pinned s t V) (hv : V.card ≤ h/20000)
    (hd : ∀ U : Finset (Fin h), Uᶜ.card ≤ h/10000 → U ⊆ Vᶜ → Dual s t d r U f M) :
    Low (rows r s t) (axisW h d r) Vᶜ (h/20000) (((grid (rows r s t)).card:ℝ) * M)
      (batch s t d V π f) := by
  intro U hu hu' g hg
  obtain ⟨u,h1,h2,h3⟩ := improve (fixed_batch π (s := s) (t := t) (f := f)
    (V := V) (d := d)) hg
  have hx : Uᶜ.card ≤ h/10000 := by
    simp only [card_compl,Fintype.card_fin] at hu' ⊢
    omega
  exact h3.trans (batch_dual hp h1 h2 (hd U hx hu))

end CheckDD
end
end SphMS
