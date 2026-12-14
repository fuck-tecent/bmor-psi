import Mathlib

-- PlanarSigns

namespace TF079Planar

open Relation

variable {ι : Type*}

/-- A lattice edge; loops are harmless. -/
def Near (x y : ι → ℤ) (a b : ι) : Prop :=
  (x a = x b ∧ y a ≤ y b + 1 ∧ y b ≤ y a + 1) ∨
  (y a = y b ∧ x a ≤ x b + 1 ∧ x b ≤ x a + 1)

def Apart (x y : ι → ℤ) (a b : ι) : Prop := x a ≠ x b ∨ y a ≠ y b

def mark (x : ι → ℤ) (a b : ι) : ℤ := if x a < x b then 1 else 0

def jump (x y : ι → ℤ) (a b z : ι) : ℤ :=
  if y z ≤ y a then mark x a z - mark x b z else 0

def adjust (x y : ι → ℤ) (a z w : ι) : ℤ :=
  if y z ≤ y a then mark x a z - mark x a w else 0

variable {x y : ι → ℤ} {a b z w : ι}

lemma jumps (hab : Near x y a b) (hzw : Near x y z w)
    (haz : Apart x y a z) (haw : Apart x y a w)
    (hbz : Apart x y b z) (hbw : Apart x y b w) :
    jump x y a b z - jump x y a b w = adjust x y a z w - adjust x y b z w := by
  unfold Apart at *
  unfold jump adjust mark
  rcases hab with ⟨e,u,v⟩ | ⟨e,u,v⟩ <;> rcases hzw with ⟨d,k,l⟩ | ⟨d,k,l⟩
  · simp only [e,d,sub_self,ite_self]
  · simp only [e,d,sub_self,ite_self]
    split_ifs <;> omega
  · simp only [e,d,sub_self,ite_self]
    split_ifs <;> omega
  · simp only [e,d]
    split <;> ring

lemma top_adjust (ha : y a = 0) (hz : 0 ≤ y z)
    (hzw : Near x y z w) (haz : Apart x y a z) (haw : Apart x y a w) :
    adjust x y a z w = 0 := by
  unfold Near Apart at *
  unfold adjust mark
  split_ifs <;> omega


def Step (x y : ι → ℤ) (P : ι → Prop) (u v : ι) : Prop := P u ∧ P v ∧ Near x y u v

variable {P Q : ι → Prop}

lemma path_jumps (hsep : ∀ u v, P u → Q v → Apart x y u v)
    (hpath : ReflTransGen (Step x y P) a b) :
    ∃ J : ι → ℤ, (∀ u, y u = 0 → (∀ v, 0 ≤ y v) →
      J u = mark x a u - mark x b u) ∧
      ∀ u v, Step x y Q u v → J u - J v = adjust x y a u v - adjust x y b u v := by
  induction hpath with
  | refl => exact ⟨fun _ => 0, by simp⟩
  | @tail b c _ h ih =>
    obtain ⟨J,ht,hs⟩ := ih
    refine ⟨fun z => J z + jump x y b c z,?_,?_⟩
    · intro u hu hy
      dsimp only
      rw [ht u hu hy, jump, ite_eq_left (show y u ≤ y b by rw [hu]; exact hy b)]
      ring
    · intro u v huv
      have he := jumps h.2.2 huv.2.2 (hsep _ _ h.1 huv.1) (hsep _ _ h.1 huv.2.1)
        (hsep _ _ h.2.1 huv.1) (hsep _ _ h.2.1 huv.2.1)
      linarith only [he,hs u v huv]

lemma const_path {J : ι → ℤ} (hJ : ∀ u v, Step x y Q u v → J u = J v)
    (hpath : ReflTransGen (Step x y Q) z w) : J z = J w := by
  induction hpath with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hJ _ _ h)

/-- Elementary planar separation: two paths joining alternate endpoints
    of an integer-grid boundary cannot be disjoint. -/
theorem no_alternation (hy : ∀ v, 0 ≤ y v)
    (ha : y a = 0) (hz : y z = 0) (hb : y b = 0) (hw : y w = 0)
    (haz : x a < x z) (hzb : x z < x b) (hbw : x b < x w)
    (hsep : ∀ u v, P u → Q v → Apart x y u v) (hpa : P a) (hpb : P b)
    (hab : ReflTransGen (Step x y P) a b) (hzw : ReflTransGen (Step x y Q) z w) : False := by
  obtain ⟨J,ht,hs⟩ := path_jumps hsep hab
  have hJ : ∀ u v, Step x y Q u v → J u = J v := by
    intro u v h
    have h' := hs u v h
    rw [top_adjust ha (hy u) h.2.2 (hsep _ _ hpa h.1) (hsep _ _ hpa h.2.1),
      top_adjust hb (hy u) h.2.2 (hsep _ _ hpb h.1) (hsep _ _ hpb h.2.1),sub_zero] at h'
    exact sub_eq_zero.mp h'
  have h := const_path hJ hzw
  simp only [ht z hz hy,ht w hw hy,mark,ite_eq_left haz,ite_eq_right hzb.not_gt,
    ite_eq_left (haz.trans (hzb.trans hbw)),ite_eq_left hbw] at h
  omega

end TF079Planar

-- NodalIndex

noncomputable section
namespace TF079Planar

open Relation Set

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

abbrev Form (V : Type*) [AddCommGroup V] [Module ℝ V] := V →ₗ[ℝ] V →ₗ[ℝ] ℝ

def Null (B : Form V) (f : V) : Prop := ∀ v, B f v = 0

/-- The index-one condition as a codimension-one sign certificate. -/
def IndexOne (B : Form V) : Prop :=
  ∃ u, B u u < 0 ∧ ∀ v, B u v = 0 → 0 ≤ B v v

lemma null_tangent {B : Form V} (hs : ∀ a b, B a b = B b a)
    {u : V} (hu : B u u < 0) (ht : ∀ v, B u v = 0 → 0 ≤ B v v)
    {f : V} (hf : B u f = 0) (hn : B f f ≤ 0) : Null B f := by
  have hz := le_antisymm hn (ht f hf)
  have hw (w : V) (hw : B u w = 0) : B f w = 0 := by
    have h (t : ℝ) : 0 ≤ B (w + t • f) (w + t • f) := by
      apply ht
      rw [map_add, map_smul, hw, hf, smul_zero, add_zero]
    by_contra hne
    let t := -(B w w + 1)/(2*B f w)
    have he : B (w + t • f) (w + t • f) = -1 := by
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        hz, hs w f]
      unfold t
      field_simp
      ring
    exact (show (-1:ℝ) < 0 by norm_num).not_ge (he ▸ h t)
  intro v
  have h := hw (v - (B u v / B u u) • u) (by
    rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hu.ne,sub_self])
  rwa [map_sub,map_smul,smul_eq_mul,hs f u,hf,mul_zero,sub_zero] at h

lemma null_of_split {B : Form V} (hs : ∀ a b, B a b = B b a)
    (hi : IndexOne B) {g h : V}
    (hg : B g g ≤ 0) (hh : B h h ≤ 0) (hgh : B g h = 0) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ Null B (a • g + b • h) := by
  obtain ⟨u,hu,ht⟩ := hi
  by_cases h0 : B u g = 0
  · refine ⟨1,0,Or.inl one_ne_zero,?_⟩
    rw [one_smul,zero_smul,add_zero]
    exact null_tangent hs hu ht h0 hg
  refine ⟨B u h,-B u g,Or.inr (neg_ne_zero.mpr h0),?_⟩
  apply null_tangent hs hu ht
  · rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  · simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hs h g,
      hgh,mul_zero,zero_add,add_zero]
    nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (B u h)) hg,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (B u g)) hh]

variable {ι : Type*}

def Minimal (B : Form (ι → ℝ)) (f : ι → ℝ) : Prop :=
  ∀ g, Null B g → (∀ i, f i = 0 → g i = 0) →
    (∃ i, f i ≠ 0 ∧ g i = 0) → g = 0

structure Grid (B : Form (ι → ℝ)) (x y : ι → ℤ) : Prop where
  symm : ∀ a b, B a b = B b a
  offdiag : ∀ g h, (∀ i, 0 ≤ g i) → (∀ i, 0 ≤ h i) →
    (∀ i, g i * h i = 0) → B g h ≤ 0
  localize : ∀ g h, (∀ i j, g i ≠ 0 → h j ≠ 0 → ¬ Near x y i j) → B g h = 0

variable {B : Form (ι → ℝ)} {x y : ι → ℤ} {f : ι → ℝ}

lemma positive_path (hb : Grid B x y) (hi : IndexOne B) (hf : Null B f) (hm : Minimal B f)
    {a b z : ι} (ha : 0 < f a) (hbp : 0 < f b) (hz : f z < 0) :
    ReflTransGen (Step x y (fun i => 0 < f i)) a b := by
  classical
  let P := fun i => ReflTransGen (Step x y (fun j => 0 < f j)) a i
  let g := fun i => if 0 < f i ∧ P i then f i else 0
  let h := fun i => if 0 < f i ∧ ¬ P i then f i else 0
  let n := fun i => max (-f i) 0
  have hg : ∀ i, 0 ≤ g i := by intro i; unfold g; split <;> grind
  have hh : ∀ i, 0 ≤ h i := by intro i; unfold h; split <;> grind
  have hn : ∀ i, 0 ≤ n i := fun i => le_max_right _ _
  have hdecomp : f = g + h - n := by
    ext i
    simp only [g,h,n,Pi.add_apply,Pi.sub_apply]
    split_ifs <;> grind
  have hgh : B g h = 0 := by
    apply hb.localize
    intro i j hgi hhj he
    have h1 : 0 < f i ∧ P i := by by_contra h'; exact hgi (ite_eq_right h')
    have h2 : 0 < f j ∧ ¬ P j := by by_contra h'; exact hhj (ite_eq_right h')
    exact h2.2 (h1.2.tail ⟨h1.1,h2.1,he⟩)
  have hng : B n g ≤ 0 := by
    apply hb.offdiag _ _ hn hg
    intro i
    unfold n g
    split <;> grind
  have hnh : B n h ≤ 0 := by
    apply hb.offdiag _ _ hn hh
    intro i
    unfold n h
    split <;> grind
  have hgg : B g g ≤ 0 := by
    have h0 := hf g
    rw [hdecomp,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,hb.symm h g,hgh] at h0
    linarith
  have hhh : B h h ≤ 0 := by
    have h0 := hf h
    rw [hdecomp,map_sub,map_add,LinearMap.sub_apply,LinearMap.add_apply,hgh] at h0
    linarith
  obtain ⟨u,v,huv,hnull⟩ := null_of_split hb.symm hi hgg hhh hgh
  have hzero : u • g + v • h = 0 := by
    apply hm _ hnull
    · intro i h0
      simp [g,h,h0]
    · exact ⟨z,hz.ne, by simp [g,h,hz.not_gt]⟩
  by_contra hbad
  have hp : P a := .refl
  have hnp : ¬ P b := hbad
  rcases huv with hu|hv
  · have := congrFun hzero a
    simp [g,h,ha,hp,hu,ha.ne'] at this
  · have := congrFun hzero b
    simp [g,h,hbp,hnp,hv,hbp.ne'] at this


lemma minimal_neg (hm : Minimal B f) : Minimal B (-f) := by
  simpa only [Minimal,Pi.neg_apply,ne_eq,neg_eq_zero] using hm

lemma null_neg (hf : Null B f) : Null B (-f) := by
  intro i
  rw [map_neg,LinearMap.neg_apply,hf i,neg_zero]

def NoFour (x y : ι → ℤ) (f : ι → ℝ) : Prop :=
  ∀ a b c d, y a = 0 → y b = 0 → y c = 0 → y d = 0 →
    x a < x b → x b < x c → x c < x d →
    0 < f a → f b < 0 → 0 < f c → f d < 0 → False

theorem nodal_bound (hb : Grid B x y) (hi : IndexOne B) (hf : Null B f) (hm : Minimal B f)
    (hy : ∀ v, 0 ≤ y v) (hinj : ∀ i j, x i = x j → y i = y j → i = j) :
    NoFour x y f := by
  intro a b c d ha hb' hc hd hab hbc hcd hfa hfb hfc hfd
  have hp := positive_path hb hi hf hm hfa hfc hfb
  have hn := positive_path hb hi (null_neg hf) (minimal_neg hm)
    (a:=b) (b:=d) (z:=a) (neg_pos.mpr hfb) (neg_pos.mpr hfd) (neg_neg_of_pos hfa)
  apply no_alternation hy ha hb' hc hd hab hbc hcd _ hfa hfc hp hn
  intro i j hpi hnj
  by_contra h
  obtain ⟨hx,hy'⟩ := not_or.mp h
  have he : i = j := hinj _ _ (not_not.mp hx) (not_not.mp hy')
  subst j
  exact hpi.not_gt (neg_pos.mp hnj)

lemma minimal_exists [Fintype ι] (h : ∃ f, Null B f ∧ f ≠ 0) :
    ∃ f, Null B f ∧ f ≠ 0 ∧ Minimal B f := by
  classical
  let S := fun g : ι → ℝ => Finset.univ.filter (fun i => g i ≠ 0)
  let P := fun k : ℕ => ∃ f, Null B f ∧ f ≠ 0 ∧ (S f).card = k
  have he : ∃ k, P k := by
    obtain ⟨f,hf,hf'⟩ := h
    exact ⟨_,f,hf,hf',rfl⟩
  obtain ⟨f,hf,hf',hmin⟩ := Nat.find_spec he
  refine ⟨f,hf,hf',?_⟩
  intro g hg hle hlt
  by_contra hne
  have hss : S g ⊂ S f := by
    simp only [S,Finset.ssubset_def,Finset.subset_iff,Finset.mem_filter,Finset.mem_univ,true_and]
    obtain ⟨i,hi,hgi⟩ := hlt
    exact ⟨fun j hj hfj => hj (hle j hfj),fun hs => hs hi hgi⟩
  exact Nat.find_min he ((Finset.card_lt_card hss).trans_eq hmin) ⟨g,hg,hne,rfl⟩

/-- Select a single nonzero second mode with at most two boundary sign changes.
    No simplicity or assumption on its nodal zeros is required. -/
theorem choose_second_mode [Fintype ι] (hb : Grid B x y) (hi : IndexOne B)
    (hy : ∀ v, 0 ≤ y v) (hinj : ∀ i j, x i = x j → y i = y j → i = j)
    (h : ∃ f, Null B f ∧ f ≠ 0) :
    ∃ f, Null B f ∧ f ≠ 0 ∧ NoFour x y f ∧ NoFour x y (-f) := by
  obtain ⟨f,hf,hf',hm⟩ := minimal_exists h
  exact ⟨f,hf,hf',nodal_bound hb hi hf hm hy hinj,
    nodal_bound hb hi (null_neg hf) (minimal_neg hm) hy hinj⟩

end TF079Planar
end

-- JacobiLadder

noncomputable section
namespace TF079Planar

open Matrix
open scoped Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def hh (z : ι → ℝ) : Matrix ι ι ℝ := 1 - (2 / (z ⬝ᵥ z)) • vecMulVec z z

lemma hh_vec (z x : ι → ℝ) :
    hh z *ᵥ x = x - (2 / (z ⬝ᵥ z) * (z ⬝ᵥ x)) • z := by
  rw [hh,sub_mulVec,one_mulVec,smul_mulVec,vecMulVec_mulVec]
  ext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  rw [show MulOpposite.op (z ⬝ᵥ x) • z i = z i * (z ⬝ᵥ x) from rfl]
  ring

lemma hh_orth (z : ι → ℝ) : (hh z)ᵀ * hh z = 1 := by
  have he : (hh z)ᵀ = hh z := by
    rw [hh,transpose_sub,transpose_one,transpose_smul,transpose_vecMulVec]
  rw [he]
  by_cases hz : z = 0
  · subst z
    simp [hh]
  have hne : z ⬝ᵥ z ≠ 0 := mt dotProduct_self_eq_zero.mp hz
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec,hh_vec,hh_vec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
  ext j
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

lemma hh_maps {u v : ι → ℝ} (he : u ⬝ᵥ u = v ⬝ᵥ v) : hh (u-v) *ᵥ u = v := by
  by_cases h : u = v
  · subst v
    simp [hh_vec]
  have hne : (u-v) ⬝ᵥ (u-v) ≠ 0 := mt dotProduct_self_eq_zero.mp (sub_ne_zero.mpr h)
  have h1 : (2 / ((u-v) ⬝ᵥ (u-v)) * ((u-v) ⬝ᵥ u)) = 1 := by
    field_simp
    rw [sub_dotProduct,sub_dotProduct,dotProduct_sub,dotProduct_sub,
      dotProduct_comm v u,he]
    ring
  rw [hh_vec,h1,one_smul,sub_sub_cancel]

lemma hh_fixed {z x : ι → ℝ} (h : ∀ i, z i ≠ 0 → x i = 0) : hh z *ᵥ x = x := by
  have hz : z ⬝ᵥ x = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : z i = 0
    · rw [hi,zero_mul]
    · rw [h i hi,mul_zero]
  rw [hh_vec,hz,mul_zero,zero_smul,sub_zero]

omit [DecidableEq ι] in
lemma sq_nonnegative (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma hh_align (v : ι → ℝ) (j : ι) :
    hh (v - Pi.single j (Real.sqrt (v ⬝ᵥ v))) *ᵥ v = Pi.single j (Real.sqrt (v ⬝ᵥ v)) := by
  apply hh_maps
  rw [single_dotProduct,Pi.single_eq_same,← pow_two,Real.sq_sqrt (sq_nonnegative _)]

variable {n : ℕ}

abbrev Chain (n : ℕ) := Matrix (Fin (n+1)) (Fin (n+1)) ℝ

def Band (A : Chain n) (m : ℕ) : Prop :=
  ∀ i j : Fin (n+1), j.val < m → j < i → A i j ≤ 0 ∧ (j.val+1 < i.val → A i j = 0)

lemma hh_column (v : Fin (n+1) → ℝ) (k : Fin (n+1)) :
    ∃ U : Chain n, Uᵀ * U = 1 ∧
      (∀ z : Fin (n+1) → ℝ, (∀ i, k ≤ i → z i = 0) → U *ᵥ z = z) ∧
      (∀ i, k ≤ i → (U *ᵥ v) i ≤ 0 ∧ (k < i → (U *ᵥ v) i = 0)) := by
  let u := fun i => if k ≤ i then v i else 0
  let w : Fin (n+1) → ℝ := Pi.single k (-Real.sqrt (u ⬝ᵥ u))
  let U := hh (u-w)
  have hu : U *ᵥ u = w := by
    apply hh_maps
    unfold w
    rw [single_dotProduct,Pi.single_eq_same,← pow_two,neg_sq,Real.sq_sqrt (sq_nonnegative _)]
  have hfix (z : Fin (n+1) → ℝ) (hz : ∀ i, k ≤ i → z i = 0) : U *ᵥ z = z := by
    apply hh_fixed
    intro i h
    apply hz
    by_contra hi
    simp [u,w,hi,Pi.single_eq_of_ne (show i ≠ k by omega)] at h
  refine ⟨U,hh_orth _,hfix,?_⟩
  have he : U *ᵥ v = w + (v-u) := by
    have h := hfix (v-u) (by intro i hi; simp [u,hi])
    rw [mulVec_sub,hu] at h
    exact sub_eq_iff_eq_add'.mp h
  intro i hi
  rw [he,Pi.add_apply,Pi.sub_apply,show u i = v i from ite_eq_left hi,sub_self,add_zero]
  unfold w
  by_cases hik : i = k
  · subst i
    simp [Real.sqrt_nonneg]
  · simp [Pi.single_eq_of_ne hik]


lemma fixed_transpose {U : Chain n} (hU : Uᵀ * U = 1) {v : Fin (n+1) → ℝ}
    (hv : U *ᵥ v = v) : Uᵀ *ᵥ v = v := by
  have h : Uᵀ *ᵥ U *ᵥ v = v := by rw [mulVec_mulVec,hU,one_mulVec]
  rwa [hv] at h

lemma promote (A : Chain n) {m : ℕ} (hm : m < n) (hA : Band A m) :
    ∃ U : Chain n, Uᵀ * U = 1 ∧
      (∀ c : ℝ, U *ᵥ Pi.single 0 c = Pi.single 0 c) ∧ Band (U*A*Uᵀ) (m+1) := by
  let j : Fin (n+1) := ⟨m,by omega⟩
  let k : Fin (n+1) := ⟨m+1,by omega⟩
  obtain ⟨U,hU,hfix,hstep⟩ := hh_column (A.col j) k
  have he (r : Fin (n+1)) (hr : r < k) (c : ℝ) :
      U *ᵥ Pi.single r c = Pi.single r c :=
    hfix _ (fun i hi => by simp [show i ≠ r by omega])
  have hk : k.val = m+1 := rfl
  have hj : j.val = m := rfl
  refine ⟨U,hU,he 0 (by rw [Fin.lt_def,Fin.val_zero,hk]; omega),?_⟩
  intro i r hr hri
  have heq : (U*A*Uᵀ) i r = (U *ᵥ A.col r) i := by
    change (U*A*Uᵀ).col r i = _
    rw [← mulVec_single_one,← mulVec_mulVec,fixed_transpose hU (he r (by omega) 1),
      ← mulVec_mulVec,mulVec_single_one]
  rw [heq]
  by_cases h : r = j
  · subst r
    exact hstep i (by omega)
  have hrm : r.val < m := by omega
  have hz : U *ᵥ A.col r = A.col r := hfix _ (fun l hl =>
    (hA l r hrm (by omega)).2 (by omega))
  rw [hz]
  exact hA i r hrm hri

lemma align_band (A : Chain n) (v : Fin (n+1) → ℝ) (m : ℕ) (hm : m ≤ n) :
    ∃ Q : Chain n, Qᵀ * Q = 1 ∧ Q *ᵥ v = Pi.single 0 (Real.sqrt (v ⬝ᵥ v)) ∧
      Band (Q*A*Qᵀ) m := by
  induction m with
  | zero =>
    exact ⟨_,hh_orth _,hh_align v 0,fun i j hj _ => (Nat.not_lt_zero _ hj).elim⟩
  | succ m ih =>
    obtain ⟨Q,hQ,hv,hb⟩ := ih (by omega)
    obtain ⟨U,hU,he,hstep⟩ := promote _ hm hb
    refine ⟨U*Q,?_,?_,?_⟩
    · rw [transpose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᵀ,hU,one_mul,hQ]
    · rw [← mulVec_mulVec,hv,he]
    · simpa only [transpose_mul,Matrix.mul_assoc] using hstep

def Jacobi (J : Chain n) : Prop :=
  J.IsSymm ∧ ∀ i j : Fin (n+1), i ≠ j →
    J i j ≤ 0 ∧ (i.val+1 < j.val ∨ j.val+1 < i.val → J i j = 0)

/-- Transform finitely many independent scalar resolvents into a nearest-neighbor
    vertical chain, with the observation vector aligned exactly to the top vertex. -/
theorem tridiagonalize {A : Chain n} (hA : A.IsSymm) (v : Fin (n+1) → ℝ) :
    ∃ Q : Chain n, Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧
      Q *ᵥ v = Pi.single 0 (Real.sqrt (v ⬝ᵥ v)) ∧ Jacobi (Q*A*Qᵀ) := by
  obtain ⟨Q,hQ,hv,hb⟩ := align_band A v n le_rfl
  have hs : (Q*A*Qᵀ).IsSymm := by
    unfold Matrix.IsSymm
    rw [transpose_mul,transpose_mul,transpose_transpose,hA.eq,Matrix.mul_assoc]
  refine ⟨Q,hQ,mul_eq_one_comm.mp hQ,hv,hs,?_⟩
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · rw [← hs.apply]
    exact ⟨(hb j i (by omega) h).1,fun h' => (hb j i (by omega) h).2 (by omega)⟩
  · exact ⟨(hb i j (by omega) h).1,fun h' => (hb i j (by omega) h).2 (by omega)⟩

end TF079Planar
end

-- TraceDual

noncomputable section
namespace TF079Planar

open Matrix
open scoped Matrix

variable {V : Type*} [AddCommGroup V] [Module ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def euclidean (ι : Type*) [Fintype ι] [DecidableEq ι] : Form (ι → ℝ) :=
  Matrix.toBilin' (1 : Matrix ι ι ℝ)

lemma euclidean_apply (v w : ι → ℝ) : euclidean ι v w = v ⬝ᵥ w := by
  rw [euclidean,Matrix.toBilin'_apply',one_mulVec]

def dualForm (K : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (t : ℝ) : Form (ι → ℝ) :=
  t • euclidean ι - (euclidean ι).comp K

def extendForm (A : Form V) (T : V →ₗ[ℝ] (ι → ℝ)) (t : ℝ) : Form V :=
  t • A - (euclidean ι).compl₁₂ T T

lemma dual_apply (K : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) (t : ℝ) (v w : ι → ℝ) :
    dualForm K t v w = t * (v ⬝ᵥ w) - (K v ⬝ᵥ w) := by
  simp only [dualForm,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.comp_apply,
    smul_eq_mul,euclidean_apply]

lemma extend_apply (A : Form V) (T : V →ₗ[ℝ] (ι → ℝ)) (t : ℝ) (g h : V) :
    extendForm A T t g h = t * A g h - (T g ⬝ᵥ T h) := by
  simp only [extendForm,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.compl₁₂_apply,
    smul_eq_mul,euclidean_apply]

variable {A : Form V} {T : V →ₗ[ℝ] (ι → ℝ)} {t : ℝ}
  {E : (ι → ℝ) → V} {K : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)}

lemma transfer_pair (hg : ∀ v g, A (E v) g = v ⬝ᵥ T g) (hk : ∀ v, T (E v) = K v)
    (t : ℝ) (v : ι → ℝ) (g : V) :
    extendForm A T t (E v) g = dualForm K t v (T g) := by
  rw [extend_apply,dual_apply,hg,hk]

/-- Lifting to the local ladder preserves the single negative direction.
    Both inequalities are exact completions of squares. -/
lemma transfer_index (ht : 0 < t) (hs : ∀ g h, A g h = A h g)
    (hp : ∀ g, 0 ≤ A g g) (hg : ∀ v g, A (E v) g = v ⬝ᵥ T g)
    (hk : ∀ v, T (E v) = K v) (hi : IndexOne (dualForm K t)) :
    IndexOne (extendForm A T t) := by
  obtain ⟨v,hv,hv'⟩ := hi
  refine ⟨E v,?_,?_⟩
  · rw [transfer_pair hg hk,hk,dual_apply]
    rw [dual_apply] at hv
    have h := sq_nonnegative (t • v - K v)
    simp only [sub_dotProduct,dotProduct_sub,dotProduct_smul,smul_dotProduct,smul_eq_mul,
      dotProduct_comm (K v) v] at h
    rw [dotProduct_comm (K v) v] at hv
    linarith only [mul_neg_of_pos_of_neg ht hv,h]
  intro g h
  rw [transfer_pair hg hk] at h
  have hd := hv' _ h
  rw [dual_apply] at hd
  have h' := hp (t • g - E (T g))
  simp only [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,smul_eq_mul,
    hs g (E (T g)),hg,hk,dotProduct_comm (T g) (K (T g))] at h'
  rw [extend_apply]
  apply nonneg_of_mul_nonneg_right _ ht
  linarith only [hd,h']

lemma dual_null_iff (v : ι → ℝ) : Null (dualForm K t) v ↔ K v = t • v := by
  constructor
  · intro h
    ext i
    have h' := h (Pi.single i 1)
    rw [dual_apply,dotProduct_single,dotProduct_single] at h'
    rw [Pi.smul_apply,smul_eq_mul]
    linarith
  · intro h w
    rw [dual_apply,h,smul_dotProduct,smul_eq_mul,sub_self]

lemma inverse_transfer (hp : ∀ g, A g g = 0 → g = 0)
    (hg : ∀ v g, A (E v) g = v ⬝ᵥ T g)
    {g : V} (h : Null (extendForm A T t) g) : E (T g) = t • g := by
  apply sub_eq_zero.mp
  apply hp
  rw [map_sub A,map_smul A,LinearMap.sub_apply,LinearMap.smul_apply,hg,smul_eq_mul]
  have hh := h (E (T g) - t • g)
  rw [extend_apply] at hh
  exact (neg_eq_zero.mp (by rw [neg_sub]; exact hh))

lemma transfer_mode (ht : 0 < t) (hg : ∀ v g, A (E v) g = v ⬝ᵥ T g)
    (hk : ∀ v, T (E v) = K v) (h : ∃ f, Null (dualForm K t) f ∧ f ≠ 0) :
    ∃ g, Null (extendForm A T t) g ∧ g ≠ 0 := by
  obtain ⟨v,hv,hv'⟩ := h
  refine ⟨E v,fun g => (transfer_pair hg hk t v g).trans (hv (T g)),?_⟩
  intro he
  have hk' := hk v
  rw [he,map_zero,(dual_null_iff _).mp hv] at hk'
  exact (smul_ne_zero ht.ne' hv') hk'.symm

end TF079Planar
end

-- GridLadder

noncomputable section
namespace TF079Planar

open Matrix
open scoped Matrix

abbrev Sites (n : ℕ) := Fin (n+1)
abbrev Nodes (m n : ℕ) := Sites m × Sites n
abbrev Vals (m : ℕ) := Sites m → ℝ
abbrev Values (m n : ℕ) := Nodes m n → ℝ

variable {m n : ℕ}

def xpos (p : Nodes m n) : ℤ := p.1.val
def ypos (p : Nodes m n) : ℤ := p.2.val

def horiz (j : Sites n) : Values m n →ₗ[ℝ] Vals m :=
  LinearMap.pi fun i => LinearMap.proj (i,j)
def vert (i : Sites m) : Values m n →ₗ[ℝ] Vals n :=
  LinearMap.pi fun j => LinearMap.proj (i,j)

def tip (b : Vals m) : Values m n →ₗ[ℝ] Vals m :=
  LinearMap.pi fun i => b i • (LinearMap.proj (i,(0 : Sites n)) : Values m n →ₗ[ℝ] ℝ)

lemma horiz_apply (j : Sites n) (u : Values m n) (i : Sites m) : horiz j u i = u (i,j) := rfl
lemma vert_apply (i : Sites m) (u : Values m n) (j : Sites n) : vert i u j = u (i,j) := rfl
lemma tip_apply (b : Vals m) (u : Values m n) (i : Sites m) : tip b u i = b i * u (i,0) := rfl

def ladder (H : Chain m) (J : Chain n) : Form (Values m n) :=
  (∑ j : Sites n, (Matrix.toBilin' H).compl₁₂ (horiz j) (horiz j)) +
  (∑ i : Sites m, (Matrix.toBilin' J).compl₁₂ (vert i) (vert i))

lemma ladder_apply (H : Chain m) (J : Chain n) (u v : Values m n) :
    ladder H J u v = (∑ j, Matrix.toBilin' H (horiz j u) (horiz j v)) +
      (∑ i, Matrix.toBilin' J (vert i u) (vert i v)) := by
  simp only [ladder,LinearMap.add_apply,LinearMap.sum_apply,LinearMap.compl₁₂_apply]

lemma symm_bilin {H : Chain m} (h : H.IsSymm) (u v : Vals m) :
    Matrix.toBilin' H u v = Matrix.toBilin' H v u := by
  rw [Matrix.toBilin'_apply',Matrix.toBilin'_apply',dotProduct_mulVec,
    ← mulVec_transpose,h.eq,dotProduct_comm]

lemma ladder_symm {H : Chain m} {J : Chain n} (hH : H.IsSymm) (hJ : J.IsSymm)
    (u v : Values m n) : ladder H J u v = ladder H J v u := by
  rw [ladder_apply,ladder_apply]
  exact congrArg₂ (·+·) (Finset.sum_congr rfl fun _ _ => symm_bilin hH _ _)
    (Finset.sum_congr rfl fun _ _ => symm_bilin hJ _ _)

def Semipos (H : Chain m) : Prop := ∀ u : Vals m, 0 ≤ Matrix.toBilin' H u u
def Positive (H : Chain m) : Prop := ∀ u : Vals m, u ≠ 0 → 0 < Matrix.toBilin' H u u

lemma ladder_pos {H : Chain m} {J : Chain n} (hH : Semipos H) (hJ : Positive J)
    {u : Values m n} (hu : u ≠ 0) : 0 < ladder H J u u := by
  rw [ladder_apply]
  apply add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => hH _)
  have hex : ∃ i, vert i u ≠ 0 := by
    by_contra! h
    apply hu
    funext p
    exact congrFun (h p.1) p.2
  obtain ⟨i,hi⟩ := hex
  apply Finset.sum_pos' _ ⟨i,Finset.mem_univ _,hJ _ hi⟩
  intro j _
  by_cases h : vert j u = 0
  · rw [h,map_zero]
  · exact (hJ _ h).le

lemma chain_offdiag {H : Chain m} (h : Jacobi H) {u v : Vals m}
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) (hz : ∀ i, u i * v i = 0) :
    Matrix.toBilin' H u v ≤ 0 := by
  rw [Matrix.toBilin'_apply]
  refine Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => ?_
  by_cases he : i = j
  · subst j
    rw [mul_right_comm,hz,zero_mul]
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (hu _) (h.2 _ _ he).1) (hv _)

lemma chain_local {H : Chain m} (h : Jacobi H) {u v : Vals m}
    (hz : ∀ i j : Sites m, u i ≠ 0 → v j ≠ 0 →
      i.val+1 < j.val ∨ j.val+1 < i.val) : Matrix.toBilin' H u v = 0 := by
  rw [Matrix.toBilin'_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : u i = 0
  · rw [hi,zero_mul,zero_mul]
  by_cases hj : v j = 0
  · rw [hj,mul_zero]
  have he := hz i j hi hj
  rw [(h.2 i j (by omega)).2 he,mul_zero,zero_mul]

theorem ladder_grid {H : Chain m} {J : Chain n} (hH : Jacobi H) (hJ : Jacobi J)
    (b : Vals m) {t : ℝ} (ht : 0 < t) :
    Grid (extendForm (ladder H J) (tip b) t) xpos ypos := by
  constructor
  · intro u v
    rw [extend_apply,extend_apply,ladder_symm hH.1 hJ.1,dotProduct_comm]
  · intro u v hu hv hz
    rw [extend_apply,ladder_apply]
    have htop : tip b u ⬝ᵥ tip b v = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [tip_apply,tip_apply,mul_mul_mul_comm,hz,mul_zero]
    rw [htop,sub_zero]
    apply mul_nonpos_of_nonneg_of_nonpos ht.le
    apply add_nonpos
    · exact Finset.sum_nonpos fun j _ => chain_offdiag hH
        (fun i => hu (i,j)) (fun i => hv (i,j)) (fun i => hz (i,j))
    · exact Finset.sum_nonpos fun i _ => chain_offdiag hJ
        (fun j => hu (i,j)) (fun j => hv (i,j)) (fun j => hz (i,j))
  · intro u v hz
    rw [extend_apply,ladder_apply]
    have htop : tip b u ⬝ᵥ tip b v = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [tip_apply,tip_apply,mul_mul_mul_comm]
      by_cases hi : u (i,0) = 0
      · rw [hi,zero_mul,mul_zero]
      have h : v (i,0) = 0 := by
        by_contra h
        exact hz (i,0) (i,0) hi h (Or.inl ⟨rfl,by omega,by omega⟩)
      rw [h,mul_zero,mul_zero]
    have hh (j : Sites n) : Matrix.toBilin' H (horiz j u) (horiz j v) = 0 := by
      apply chain_local hH
      intro i k hi hk
      have h := hz (i,j) (k,j) hi hk
      unfold Near xpos ypos at h
      dsimp only at h
      omega
    have hv (i : Sites m) : Matrix.toBilin' J (vert i u) (vert i v) = 0 := by
      apply chain_local hJ
      intro j k hj hk
      have h := hz (i,j) (i,k) hj hk
      unfold Near xpos ypos at h
      dsimp only at h
      omega
    simp only [htop,hh,hv,Finset.sum_const_zero,add_zero,mul_zero,sub_zero]

end TF079Planar
end

-- SelectLadder

noncomputable section
namespace TF079Planar

open Matrix
open scoped Matrix

variable {m n : ℕ}

def RowNoFour (v : Vals m) : Prop :=
  ∀ i j k l, i < j → j < k → k < l → 0 < v i → v j < 0 → 0 < v k → v l < 0 → False

def RowBound (v : Vals m) : Prop := RowNoFour v ∧ RowNoFour (-v)

lemma top_bound {g : Values m n} (h : NoFour xpos ypos g)
    {c : ℝ} (hc : 0 ≤ c) {v : Vals m} (hv : ∀ i, v i = c * g (i,0)) : RowNoFour v := by
  intro a b d e hab hbd hde ha hb hd he
  have hp (i) (hi : 0 < v i) : 0 < g (i,0) := by
    rw [hv] at hi
    exact pos_of_mul_pos_right hi hc
  have hn (i) (hi : v i < 0) : g (i,0) < 0 := by
    rw [hv] at hi
    exact neg_of_mul_neg_right hi hc
  exact h (a,0) (b,0) (d,0) (e,0)
    (by simp [ypos]) (by simp [ypos]) (by simp [ypos]) (by simp [ypos])
    (Int.ofNat_lt.mpr hab) (Int.ofNat_lt.mpr hbd)
    (Int.ofNat_lt.mpr hde) (hp _ ha) (hn _ hb) (hp _ hd) (hn _ he)

theorem select_ladder {H : Chain m} {J : Chain n}
    (hH : Jacobi H) (hJ : Jacobi J) (hp : Semipos H) (hp' : Positive J)
    (b : Vals m) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    {K : Vals m →ₗ[ℝ] Vals m} {E : Vals m → Values m n} {F : Vals m → Vals m}
    (hg : ∀ v g, ladder H J (E v) g = v ⬝ᵥ tip b g)
    (hk : ∀ v, tip b (E v) = K v) (hf : ∀ v i, F v i = s * E v (i,0))
    (hi : IndexOne (dualForm K t)) (hn : ∃ f, Null (dualForm K t) f ∧ f ≠ 0) :
    ∃ f, K f = t • f ∧ f ≠ 0 ∧ RowBound (F f) := by
  have ha (g : Values m n) : 0 ≤ ladder H J g g := by
    by_cases h : g = 0
    · rw [h,map_zero]
    exact (ladder_pos hp hp' h).le
  have hb (g : Values m n) (h : ladder H J g g = 0) : g = 0 := by
    by_contra h'
    exact (ladder_pos hp hp' h').ne' h
  obtain ⟨g,hg0,hg',hn1,hn2⟩ := choose_second_mode (ladder_grid hH hJ b ht)
    (transfer_index ht (ladder_symm hH.1 hJ.1) ha hg hk hi)
    (fun p => by simp [ypos]) (by
      intro i j e e'
      unfold xpos at e
      unfold ypos at e'
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    (transfer_mode ht hg hk hn)
  have hh := inverse_transfer hb hg hg0
  have hv : K (tip b g) = t • tip b g := by rw [← hk, hh, map_smul]
  have hne : tip b g ≠ 0 := by
    intro h
    have hz := hg (tip b g) g
    rw [hh,map_smul,LinearMap.smul_apply,smul_eq_mul,h,zero_dotProduct] at hz
    exact (mul_pos ht (ladder_pos hp hp' hg')).ne' hz
  have he (i) : F (tip b g) i = s*t*g (i,0) := by
    rw [hf,hh,Pi.smul_apply,smul_eq_mul,mul_assoc]
  refine ⟨tip b g,hv,hne,top_bound hn1 (mul_nonneg hs ht.le) he,?_⟩
  apply top_bound hn2 (mul_nonneg hs ht.le)
  intro i
  rw [Pi.neg_apply,Pi.neg_apply,he,mul_neg]

end TF079Planar
end

-- GreenChannels

noncomputable section
namespace TF079Planar
open Matrix
open scoped Matrix

variable {m n : ℕ}

/-- An unweighted observation on all sites, including sites with b=0. -/
def observe (D : Sites n → Chain m) (a : Vals n) (b : Vals m) : Vals m →ₗ[ℝ] Vals m :=
  (∑ j, a j • (D j).mulVecLin).comp (diagonal b).mulVecLin

def mix (D : Sites n → Chain m) (a : Vals n) (b : Vals m) : Vals m →ₗ[ℝ] Vals m :=
  (diagonal b).mulVecLin.comp (observe D a b)

lemma observe_apply (D : Sites n → Chain m) (a : Vals n) (b f : Vals m) (i : Sites m) :
    observe D a b f i = ∑ j, a j * (D j *ᵥ diagonal b *ᵥ f) i := by
  simp only [observe,LinearMap.comp_apply,mulVecLin_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma mix_apply (D : Sites n → Chain m) (a : Vals n) (b f : Vals m) (i : Sites m) :
    mix D a b f i = b i * observe D a b f i := by
  rw [mix,LinearMap.comp_apply,mulVecLin_apply,mulVec_diagonal]

def Resolvent (H D : Chain m) (p d : ℝ) : Prop :=
  ∀ (f : Vals m) i, (H *ᵥ D *ᵥ f) i + p * (D *ᵥ f) i = d * f i

def modes (D : Sites n → Chain m) (v d : Vals n) (b f : Vals m) (i : Sites m) : Vals n :=
  fun j => (v j/d j) * (D j *ᵥ diagonal b *ᵥ f) i

def lift (Q : Chain n) (D : Sites n → Chain m) (v d : Vals n) (b f : Vals m) : Values m n :=
  fun ij => (Q *ᵥ modes D v d b f ij.1) ij.2

lemma mulvec_dot {u z : Vals n} {Q : Chain n} (hQ : Qᵀ * Q = 1) :
    (Q *ᵥ u) ⬝ᵥ (Q *ᵥ z) = u ⬝ᵥ z := by
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,hQ,one_mulVec]

lemma lift_top (D : Sites n → Chain m) (a b' : Vals n) (b f : Vals m)
    {Q : Chain n} (hQ : Qᵀ * Q = 1) {v : Vals n} {s : ℝ} (he : Q *ᵥ v = Pi.single 0 s)
    (ha : ∀ j, v j * (v j/b' j) = a j) (i : Sites m) :
    observe D a b f i = s * lift Q D v b' b f (i,0) := by
  have h := mulvec_dot (u:=v) (z:=modes D v b' b f i) hQ
  rw [he,single_dotProduct] at h
  rw [observe_apply]
  change _ = s * (Q *ᵥ modes D v b' b f i) 0
  rw [h,dotProduct]
  apply Finset.sum_congr rfl
  intro j _
  rw [modes,← mul_assoc,ha]

lemma lift_horiz (H : Chain m) (Q : Chain n) (D : Sites n → Chain m)
    (v d : Vals n) (b f : Vals m) (i : Sites m) (j : Sites n) :
    (H *ᵥ horiz j (lift Q D v d b f)) i =
      (Q *ᵥ fun k => (v k / d k) * (H *ᵥ D k *ᵥ diagonal b *ᵥ f) i) j := by
  simp only [mulVec_apply,dotProduct,row_apply,horiz_apply,lift,modes,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma lift_vert (p : Vals n) {Q : Chain n} (hQ : Qᵀ * Q = 1)
    (D : Sites n → Chain m) (v d : Vals n) (b f : Vals m) (i : Sites m) :
    (Q * diagonal p * Qᵀ) *ᵥ vert i (lift Q D v d b f) =
      Q *ᵥ diagonal p *ᵥ modes D v d b f i := by
  change (Q * diagonal p * Qᵀ) *ᵥ (Q *ᵥ modes D v d b f i) = _
  rw [mulVec_mulVec,Matrix.mul_assoc _ Qᵀ Q,hQ,mul_one,mulVec_mulVec]

lemma lift_eq {p d : Vals n} {H : Chain m} {D : Sites n → Chain m}
    (hr : ∀ j, Resolvent H (D j) (p j) (d j)) (hd : ∀ j, d j ≠ 0)
    {Q : Chain n} (hQ : Qᵀ * Q = 1) {v : Vals n} {s : ℝ} (he : Q *ᵥ v = Pi.single 0 s)
    (b f : Vals m) (i : Sites m) (j : Sites n) :
    (H *ᵥ horiz j (lift Q D v d b f)) i +
      ((Q * diagonal p * Qᵀ) *ᵥ vert i (lift Q D v d b f)) j =
        (b i * f i) * (Pi.single 0 s : Vals n) j := by
  rw [lift_horiz,lift_vert p hQ]
  have hl :
      (fun k => (v k / d k) * (H *ᵥ D k *ᵥ diagonal b *ᵥ f) i) +
        diagonal p *ᵥ modes D v d b f i = (b i*f i) • v := by
    funext k
    rw [Pi.add_apply,mulVec_diagonal,modes,Pi.smul_apply,smul_eq_mul]
    have h := hr k (diagonal b *ᵥ f) i
    rw [mulVec_diagonal] at h
    rw [show (H *ᵥ D k *ᵥ diagonal b *ᵥ f) i =
      d k * (b i * f i) - p k * (D k *ᵥ diagonal b *ᵥ f) i by linarith]
    have hk := hd k
    field_simp
    ring
  rw [← Pi.add_apply,← mulVec_add,hl,mulVec_smul,he,Pi.smul_apply,smul_eq_mul]

end TF079Planar
end

-- GreenSelect

noncomputable section
namespace TF079Planar

open Matrix
open scoped Matrix

variable {m n : ℕ}

lemma ladder_pair (H : Chain m) (J : Chain n) (u v : Values m n) :
    ladder H J u v = ∑ i, ∑ j, u (i,j) *
      ((H *ᵥ horiz j v) i + (J *ᵥ vert i v) j) := by
  simp only [ladder_apply,Matrix.toBilin'_apply',dotProduct,horiz_apply,vert_apply,
    mul_add,Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

lemma rotated_positive {Q : Chain n} (hQ : Q * Qᵀ = 1)
    {p : Vals n} (hp : ∀ j, 0 < p j) : Positive (Q * diagonal p * Qᵀ) := by
  intro u hu
  have h : Qᵀ *ᵥ u ≠ 0 := by
    intro h
    have he := congrArg (Q *ᵥ ·) h
    rw [mulVec_mulVec,hQ,one_mulVec,mulVec_zero] at he
    exact hu he
  rw [Matrix.toBilin'_apply',← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  have hp' (j : Sites n) : 0 ≤ (Qᵀ *ᵥ u) j * (diagonal p *ᵥ Qᵀ *ᵥ u) j := by
    rw [mulVec_diagonal,← mul_assoc,mul_comm _ (p j),mul_assoc]
    exact mul_nonneg (hp _).le (mul_self_nonneg _)
  refine Finset.sum_pos' (fun j _ => hp' j) ⟨i,Finset.mem_univ i,?_⟩
  rw [mulVec_diagonal,← mul_assoc,mul_comm _ (p i),mul_assoc,← pow_two]
  exact mul_pos (hp _) (sq_pos_of_ne_zero hi)

lemma lift_green {p d : Vals n} {H : Chain m} {D : Sites n → Chain m} (hH : H.IsSymm)
    (hr : ∀ j, Resolvent H (D j) (p j) (d j)) (hd : ∀ j, d j ≠ 0)
    {Q : Chain n} (hQ : Qᵀ * Q = 1) {v : Vals n} {s : ℝ} (he : Q *ᵥ v = Pi.single 0 s)
    (hs : (Q * diagonal p * Qᵀ).IsSymm) (b f : Vals m) (g : Values m n) :
    ladder H (Q * diagonal p * Qᵀ) (lift Q D v d b f) g =
      f ⬝ᵥ tip (fun i => s*b i) g := by
  rw [ladder_symm hH hs,ladder_pair,dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lift_eq hr hd hQ he,tip_apply]
  rw [Finset.sum_eq_single (0 : Sites n)]
  · rw [Pi.single_eq_same]
    ring
  · intro j _ hj
    simp [hj]
  · simp

/-- The local index-one bound applies to arbitrary nonnegative finite
    mixtures of resolvents of a single nonnegative Jacobi matrix. -/
theorem green_select {p d : Vals n} {H : Chain m} {D : Sites n → Chain m}
    (hH : Jacobi H) (hH' : Semipos H) (hp : ∀ j, 0 < p j) (hd : ∀ j, 0 < d j)
    (hr : ∀ j, Resolvent H (D j) (p j) (d j)) {a : Vals n} (ha : ∀ j, 0 ≤ a j)
    (b : Vals m) {t : ℝ} (ht : 0 < t)
    (hi : IndexOne (dualForm (mix D a b) t))
    (hn : ∃ f, Null (dualForm (mix D a b) t) f ∧ f ≠ 0) :
    ∃ f, mix D a b f = t • f ∧ f ≠ 0 ∧ RowBound (observe D a b f) := by
  let v := fun j => Real.sqrt (a j * d j)
  let s := Real.sqrt (v ⬝ᵥ v)
  have hv (j) : v j * (v j/d j) = a j := by
    rw [← mul_div_assoc,← pow_two,Real.sq_sqrt (mul_nonneg (ha j) (hd j).le),
      mul_div_cancel_right₀ _ (hd j).ne']
  obtain ⟨Q,hQ,hQ',he,hJ⟩ := tridiagonalize (Matrix.isSymm_diagonal p) v
  have ho := fun f => lift_top D a d b f (Q:=Q) hQ he hv
  have hg := lift_green hH.1 hr (fun j => (hd j).ne') hQ he hJ.1 b
  have hk : ∀ f, tip (fun i => s * b i) (lift Q D v d b f) = mix D a b f := by
    intro f
    ext i
    rw [mix_apply,ho,tip_apply]
    unfold s
    ring
  exact select_ladder hH hJ hH' (rotated_positive hQ' hp) (fun i => s * b i)
    (Real.sqrt_nonneg _) ht hg hk ho hi hn

end TF079Planar
end

-- FreeKernel

noncomputable section
namespace TF079Planar

variable {m n : ℕ}

def free (q : ℝ) : Chain m :=
  Matrix.of fun i k => q ^ Nat.dist i.val k.val

def RowNoThree (f : Vals m) : Prop :=
  ∀ i j k, i < j → j < k → 0 < f i → f j < 0 → 0 < f k → False

def FreeSelect : Prop :=
  ∀ {m n : ℕ} (q a : Vals n) (b : Vals m) (t : ℝ),
    (∀ j, 0 < q j) → (∀ j, q j < 1) → (∀ j, j ≠ 0 → q j < q 0) →
    (∀ j, 0 ≤ a j) → 0 < a 0 → (∀ i, 0 ≤ b i) → 0 < t →
    let K := mix (fun j => free (q j)) a b
    IndexOne (dualForm K t) →
    (∃ f, Null (dualForm K t) f ∧ f ≠ 0) →
    ∃ f, K f = t • f ∧ f ≠ 0 ∧ RowNoThree f ∧
      (∑ i : Sites m, (q 0)⁻¹ ^ i.val * b i * f i) ≤ 0

end TF079Planar
end

-- FreeSymm

noncomputable section
open Matrix
open scoped Matrix
namespace TF079Planar
variable {m n : ℕ}

lemma free_symm (q : ℝ) : (free (m:=m) q).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp [free,Nat.dist_comm j.val i.val]

lemma free_mix_symm (q a : Vals n) (b v w : Vals m) :
    (mix (fun j => free (q j)) a b v) ⬝ᵥ w =
      (mix (fun j => free (q j)) a b w) ⬝ᵥ v := by
  let D := fun j => (free (m:=m) (q j))
  have he (u z : Vals m) :
      (mix D a b u) ⬝ᵥ z =
      ∑ j, a j * Matrix.toBilin' (D j) (diagonal b *ᵥ z) (diagonal b *ᵥ u) := by
    simp only [dotProduct,mix_apply,observe_apply,Matrix.toBilin'_apply',mulVec_diagonal,
      Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he v w,he w v]
  exact Finset.sum_congr rfl fun j _ => congrArg (a j * ·) (symm_bilin (free_symm _) _ _)

end TF079Planar
end

-- DirichletChain

noncomputable section
namespace TF079Planar
open Matrix
open scoped Matrix

variable {m : ℕ}

def line : Chain m := Matrix.of fun i j =>
  (if i = j then 2 else 0) - (if j.val = i.val+1 then 1 else 0) -
    (if i.val = j.val+1 then 1 else 0)

lemma line_jacobi : Jacobi (line (m:=m)) := by
  constructor
  · apply Matrix.IsSymm.ext
    intro i j
    simp only [line,Matrix.of_apply,eq_comm (a:=j) (b:=i)]
    ring
  intro i j hij
  simp only [line,Matrix.of_apply,ite_eq_right hij]
  constructor
  · split_ifs <;> norm_num
  · intro h
    rw [ite_eq_right (show j.val ≠ i.val+1 by omega),
      ite_eq_right (show i.val ≠ j.val+1 by omega)]
    ring

def ahead (f : Vals m) (i : Sites m) : ℝ :=
  if h : i.val < m then f ⟨i.val+1,by omega⟩ else 0

def behind (f : Vals m) (i : Sites m) : ℝ :=
  if h : 0 < i.val then f ⟨i.val-1,by omega⟩ else 0

lemma sum_ahead (f : Vals m) (i : Sites m) :
    (∑ j : Sites m, if j.val = i.val+1 then f j else 0) = ahead f i := by
  unfold ahead
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i.val+1,by omega⟩ : Sites m)]
    · exact ite_eq_left rfl
    · intro j _ hj
      exact ite_eq_right (fun he => hj (Fin.ext (by dsimp only; omega)))
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (by omega)

lemma sum_behind (f : Vals m) (i : Sites m) :
    (∑ j : Sites m, if i.val = j.val+1 then f j else 0) = behind f i := by
  unfold behind
  split
  next h =>
    rw [Finset.sum_eq_single (⟨i.val-1,by omega⟩ : Sites m)]
    · exact ite_eq_left (by dsimp only; omega)
    · intro j _ hj
      exact ite_eq_right (fun he => hj (Fin.ext (by dsimp only; omega)))
    · simp
  next h =>
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (by omega)

lemma line_mul (f : Vals m) (i : Sites m) :
    (line *ᵥ f) i = 2 * f i - ahead f i - behind f i := by
  simp only [mulVec_apply,dotProduct,row_apply,line,Matrix.of_apply,sub_mul,ite_mul,
    one_mul,zero_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    sum_ahead,sum_behind]

lemma line_positive : Semipos (line (m:=m)) := by
  intro f
  rw [Matrix.toBilin'_apply',dotProduct]
  let S := ∑ i, f i * f i
  have hle : (∑ i, f i * ahead f i) ≤ S := by
    have h : (∑ i, ahead f i * ahead f i) ≤ S := by
      let u := fun i => f i * f i
      have he (i) : ahead f i * ahead f i =
          ∑ j : Sites m, if j.val = i.val+1 then u j else 0 := by
        rw [sum_ahead]
        unfold ahead u
        split <;> simp
      simp_rw [he]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro j _
      rw [show (∑ i : Sites m, if j.val = i.val+1 then u j else 0) =
        behind (fun _ : Sites m => u j) j from sum_behind (fun _ => u j) j]
      unfold behind u
      split
      · exact le_rfl
      · exact mul_self_nonneg _
    have h' : (∑ i, 2 * (f i * ahead f i)) ≤ S + ∑ i, ahead f i * ahead f i := by
      unfold S
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (f i - ahead f i)]
    rw [← Finset.mul_sum] at h'
    linarith
  have he : (∑ i, f i * behind f i) = ∑ i, f i * ahead f i := by
    simp_rw [← sum_behind,← sum_ahead,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split <;> ring
  simp only [line_mul,mul_sub,Finset.sum_sub_distrib,he]
  have hs : (∑ i, f i * (2 * f i)) = 2 * S := by
    unfold S
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

end TF079Planar
end

-- DirichletKernel

noncomputable section
namespace TF079Planar
open Matrix
open scoped Matrix

variable {m : ℕ} {q : ℝ}

def sinhP (q : ℝ) (k : ℕ) := q⁻¹ ^ k - q ^ k

lemma q_lt_inv (hq : 0 < q) (hq' : q < 1) : q < q⁻¹ :=
  hq'.trans ((one_lt_inv₀ hq).mpr hq')

lemma sinh_pos (hq : 0 < q) (hq' : q < 1) {k : ℕ} (hk : 0 < k) :
    0 < sinhP q k := sub_pos.mpr (pow_lt_pow_left₀ (q_lt_inv hq hq') hq.le hk.ne')

lemma sinh_add_two (hq : 0 < q) (k : ℕ) :
    sinhP q (k+2) + sinhP q k = (q⁻¹ + q) * sinhP q (k+1) := by
  simp only [sinhP,pow_add,pow_one]
  field_simp
  ring

lemma wronskian (hq : 0 < q) (a b : ℕ) :
    sinhP q (a+1)*sinhP q (b+1)-sinhP q a*sinhP q b =
      (q⁻¹ - q) * sinhP q (a+b+1) := by
  simp only [sinhP,pow_add,pow_one]
  field_simp
  ring

def spot (q : ℝ) (m i k : ℕ) :=
  sinhP q (min i k) * sinhP q (m+2-max i k) / sinhP q (m+2)

def dir (q : ℝ) : Chain m :=
  Matrix.of fun i k => spot q m (i.val+1) (k.val+1)

lemma dir_ahead (q : ℝ) (i k : Sites m) :
    ahead ((dir q).col k) i = spot q m (i.val+2) (k.val+1) := by
  unfold ahead
  split
  · rfl
  next hi =>
    have he : m + 2 - max (i.val + 2) (k.val + 1) = 0 := by omega
    simp [spot,he,sinhP]

lemma dir_behind (q : ℝ) (i k : Sites m) :
    behind ((dir q).col k) i = spot q m i.val (k.val+1) := by
  unfold behind
  split
  next hi =>
    change spot q m (i.val-1+1) _ = _
    rw [Nat.sub_add_cancel hi]
  next hi =>
    have he : min i.val (k.val + 1) = 0 := by omega
    rw [spot,he,sinhP,pow_zero,pow_zero,sub_self,zero_mul,zero_div]

lemma spot_eq (hq : 0 < q) (hq' : q < 1) (i k : Sites m) :
    (q⁻¹ + q) * spot q m (i.val+1) (k.val+1) -
      spot q m (i.val+2) (k.val+1) - spot q m i.val (k.val+1) =
      if i = k then q⁻¹ - q else 0 := by
  have hn := (sinh_pos hq hq' (show 0 < m+2 by omega)).ne'
  rcases lt_trichotomy i k with h|h|h
  · have hi : i.val < k.val := h
    have h2 : i.val + 2 ≤ k.val+1 := by omega
    have h1 : i.val + 1 ≤ k.val+1 := by omega
    have h0 : i.val ≤ k.val+1 := by omega
    simp only [spot,min_eq_left h2,max_eq_right h2,min_eq_left h1,max_eq_right h1,
      min_eq_left h0,max_eq_right h0,ite_eq_right h.ne]
    rw [← mul_div_assoc,← mul_assoc,← sinh_add_two hq]
    ring
  · subst k
    have h1 : i.val + 1 ≤ i.val+2 := by omega
    have h0 : i.val ≤ i.val+1 := by omega
    simp only [spot,min_self,max_self,min_eq_right h1,max_eq_left h1,min_eq_left h0,
      max_eq_right h0,ite_true,show m+2-(i.val+1) = m-i.val+1 by omega,
      show m+2-(i.val+2) = m-i.val by omega]
    have hw := wronskian hq i.val (m-i.val+1)
    rw [show i.val + (m-i.val+1) + 1 = m+2 by omega] at hw
    have ha := sinh_add_two hq (m-i.val)
    rw [← mul_div_assoc,← sub_div,← sub_div,div_eq_iff hn]
    linear_combination hw - sinhP q (i.val+1) * ha
  · have hi : k.val < i.val := h
    have h2 : k.val+1 ≤ i.val+2 := by omega
    have h1 : k.val+1 ≤ i.val+1 := by omega
    have h0 : k.val+1 ≤ i.val := by omega
    simp only [spot,min_eq_right h2,max_eq_left h2,min_eq_right h1,max_eq_left h1,
      min_eq_right h0,max_eq_left h0,ite_eq_right h.ne',show m+2-(i.val+1) = m-i.val+1 by omega,
      show m+2-(i.val+2) = m-i.val by omega,show m+2-i.val = m-i.val+2 by omega]
    rw [← mul_div_assoc,mul_left_comm,← sinh_add_two hq]
    ring

lemma dir_resolvent (hq : 0 < q) (hq' : q < 1) :
    Resolvent (line (m:=m)) (dir q) (q⁻¹+q-2) (q⁻¹-q) := by
  have he : line * dir q + (q⁻¹+q-2) • dir q = (q⁻¹-q) • (1 : Chain m) := by
    ext i k
    have h1 : (line * dir q : Chain m) i k = (line *ᵥ (dir q).col k) i := rfl
    change (line * dir q : Chain m) i k + (q⁻¹+q-2) * (dir q : Chain m) i k =
      (q⁻¹-q) * (1 : Chain m) i k
    rw [h1,line_mul,dir_ahead,dir_behind,col_apply,Matrix.one_apply]
    change 2 * spot q m (i.val+1) (k.val+1) - _ - _ +
      _ * spot q m (i.val+1) (k.val+1) = _
    have h := spot_eq hq hq' i k
    split <;> split_ifs at h <;> first | contradiction | linarith
  intro f i
  have he' := congrArg (fun A => A *ᵥ f) he
  simp only [add_mulVec,← mulVec_mulVec,smul_mulVec,one_mulVec] at he'
  exact congrFun he' i

end TF079Planar
end

-- Orientation

noncomputable section
namespace TF079Planar

variable {m n : ℕ}

lemma no_three_neg {g : Vals m} (h : RowNoFour g) (hl : g (Fin.last m) < 0) :
    RowNoThree g := by
  intro i j k hij hjk hi hj hk
  have he : k ≠ Fin.last m := by intro he; exact hk.not_gt (he ▸ hl)
  exact h i j k _ hij hjk (lt_of_le_of_ne (Fin.le_last _) he) hi hj hk hl

lemma orient {g : Vals m} (h : RowBound g) :
    (RowNoThree g ∧ g (Fin.last m) ≤ 0) ∨ (RowNoThree (-g) ∧ (-g) (Fin.last m) ≤ 0) := by
  rcases lt_trichotomy (g (Fin.last m)) 0 with h₁|h₁|h₁
  · exact Or.inl ⟨no_three_neg h.1 h₁,h₁.le⟩
  · by_cases hh : RowNoThree g
    · exact Or.inl ⟨hh,h₁.le⟩
    refine Or.inr ⟨?_,by simp [h₁]⟩
    unfold RowNoThree at hh
    push Not at hh
    obtain ⟨a,b,c,hab,hbc,ha,hb,hc,-⟩ := hh
    intro i j k hij hjk hi hj hk
    rcases lt_trichotomy c k with hck|hck|hck
    · exact h.1 a b c k hab hbc hck ha hb hc (neg_pos.mp hk)
    · subst k
      exact hc.not_gt (neg_pos.mp hk)
    · exact h.2 i j k c hij hjk hck hi hj hk (neg_neg_of_pos hc)
  · have h' : (-g) (Fin.last m) < 0 := neg_neg_of_pos h₁
    exact Or.inr ⟨no_three_neg h.2 h',h'.le⟩

lemma transfer_sign {D : Sites n → Chain m} {a : Vals n} {b f : Vals m}
    (hb : ∀ i, 0 ≤ b i) {t : ℝ} (ht : 0 < t)
    (hf : mix D a b f = t • f) (hg : RowNoThree (observe D a b f)) : RowNoThree f := by
  have he (i) := congrFun hf i
  simp only [mix_apply,Pi.smul_apply,smul_eq_mul] at he
  have hp (i) (h : 0 < f i) : 0 < observe D a b f i :=
    pos_of_mul_pos_right ((he i).symm ▸ (mul_pos ht h)) (hb i)
  have hn (i) (h : f i < 0) : observe D a b f i < 0 :=
    neg_of_mul_neg_right ((he i).symm ▸ (mul_neg_of_pos_of_neg ht h)) (hb i)
  intro i j k hij hjk hi hj hk
  exact hg _ _ _ hij hjk (hp _ hi) (hn _ hj) (hp _ hk)

lemma dir_select (q a : Vals n) (b : Vals m) (t : ℝ)
    (hq : ∀ j, 0 < q j) (hq' : ∀ j, q j < 1)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ i, 0 ≤ b i) (ht : 0 < t)
    (hi : IndexOne (dualForm (mix (fun j => dir (q j)) a b) t))
    (hn : ∃ f, Null (dualForm (mix (fun j => dir (q j)) a b) t) f ∧ f ≠ 0) :
    ∃ f, mix (fun j => dir (q j)) a b f = t • f ∧ f ≠ 0 ∧ RowNoThree f ∧
      observe (fun j => dir (q j)) a b f (Fin.last m) ≤ 0 := by
  have hp (j) : 0 < (q j)⁻¹ + q j - 2 := by
    apply pos_of_mul_pos_left _ (hq j).le
    have h := sq_pos_of_ne_zero (sub_ne_zero.mpr (hq' j).ne)
    nlinarith [inv_mul_cancel₀ (hq j).ne']
  obtain ⟨f,hf,hf',he⟩ := green_select line_jacobi line_positive hp
    (fun j => sub_pos.mpr (q_lt_inv (hq j) (hq' j)))
    (fun j => dir_resolvent (hq j) (hq' j)) ha b ht hi hn
  rcases orient he with h|h
  · exact ⟨f,hf,hf',transfer_sign hb ht hf h.1,h.2⟩
  · have hn' : mix (fun j => dir (q j)) a b (-f) = t • (-f) := by
      rw [map_neg,hf,smul_neg]
    exact ⟨-f,hn',neg_ne_zero.mpr hf',transfer_sign hb ht hn' (by rw [map_neg]; exact h.1),
      by rw [map_neg]; exact h.2⟩

end TF079Planar
end

-- CropGrid

noncomputable section
namespace TF079Planar
open Matrix
open scoped Matrix

variable {m r n : ℕ}

def place (I : Sites m ↪o Sites r) (u : Vals m) : Vals r :=
  fun l => ∑ i, if I i = l then u i else 0

def crop (I : Sites m ↪o Sites r) (D : Sites n → Chain r) : Sites n → Chain m :=
  fun j => Matrix.of fun i k => D j (I i) (I k)

lemma place_apply (I : Sites m ↪o Sites r) (u : Vals m) (i : Sites m) :
    place I u (I i) = u i := by
  simp [place,I.injective.eq_iff]

lemma place_dot (I : Sites m ↪o Sites r) (u : Vals m) (v : Vals r) :
    place I u ⬝ᵥ v = u ⬝ᵥ (v ∘ I) := by
  simp only [place,dotProduct,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

lemma place_comp (I : Sites m ↪o Sites r) (u : Vals m) : place I u ∘ I = u :=
  funext (place_apply I u)

lemma place_sq (I : Sites m ↪o Sites r) (u : Vals r) :
    (u ∘ I) ⬝ᵥ (u ∘ I) ≤ u ⬝ᵥ u := by
  have h := sq_nonnegative (u - place I (u ∘ I))
  rw [sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm u (place _ _),
    place_dot,place_dot,place_comp] at h
  linarith

lemma place_mix (I : Sites m ↪o Sites r) (D : Sites n → Chain r) (a : Vals n)
    (b : Vals m) (f : Vals r) (i : Sites r) :
    observe D a (place I b) f i = ∑ j, a j *
      ∑ k, D j i (I k) * (b k * f (I k)) := by
  rw [observe_apply]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have h := place_dot I b (fun l => D j i l * f l)
  rw [mulVec_apply,dotProduct]
  simp only [row_apply,mulVec_diagonal]
  simp only [Function.comp_apply,dotProduct] at h
  calc
    _ = ∑ l, place I b l * (D j i l * f l) := Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ k, b k * (D j i (I k) * f (I k)) := h
    _ = _ := Finset.sum_congr rfl fun _ _ => by ring

lemma place_K (I : Sites m ↪o Sites r) (D : Sites n → Chain r) (a : Vals n)
    (b : Vals m) (f : Vals r) :
    mix D a (place I b) f = place I (mix (crop I D) a b (f ∘ I)) := by
  funext l
  by_cases h : ∃ i, I i = l
  · obtain ⟨i,rfl⟩ := h
    rw [place_apply,mix_apply,mix_apply,place_apply,place_mix,observe_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [mulVec_apply,dotProduct]
    simp only [row_apply,mulVec_diagonal,crop,Matrix.of_apply,Function.comp_apply]
  push Not at h
  rw [mix_apply]
  simp [place,h]

lemma place_dual (I : Sites m ↪o Sites r) (D : Sites n → Chain r) (a : Vals n)
    (b : Vals m) (t : ℝ) (u : Vals m) (v : Vals r) :
    dualForm (mix D a (place I b)) t (place I u) v =
      dualForm (mix (crop I D) a b) t u (v ∘ I) := by
  rw [dual_apply,dual_apply,place_dot,place_K,place_comp,place_dot]

lemma place_index (I : Sites m ↪o Sites r) (D : Sites n → Chain r) (a : Vals n)
    (b : Vals m) {t : ℝ} (ht : 0 < t) (hi : IndexOne (dualForm (mix (crop I D) a b) t)) :
    IndexOne (dualForm (mix D a (place I b)) t) := by
  obtain ⟨u,hu,htan⟩ := hi
  refine ⟨place I u,by rwa [place_dual,place_comp],?_⟩
  intro v hv
  rw [place_dual] at hv
  have h := htan _ hv
  rw [dual_apply] at h
  rw [dual_apply,place_K,place_dot]
  exact h.trans (sub_le_sub (mul_le_mul_of_nonneg_left (place_sq I v) ht.le) le_rfl)

lemma place_null (I : Sites m ↪o Sites r) (D : Sites n → Chain r) (a : Vals n)
    (b : Vals m) (t : ℝ) (hn : ∃ f, Null (dualForm (mix (crop I D) a b) t) f ∧ f ≠ 0) :
    ∃ f, Null (dualForm (mix D a (place I b)) t) f ∧ f ≠ 0 := by
  obtain ⟨f,hf,hf'⟩ := hn
  refine ⟨place I f,fun v => (place_dual I D a b t f v).trans (hf _),?_⟩
  intro h
  apply hf'
  rw [← place_comp I f,h]
  rfl

end TF079Planar
end

-- WindowKernel

noncomputable section
namespace TF079Planar
open Matrix Filter Topology
open scoped Matrix

variable {m r n : ℕ}

lemma crop_select (I : Sites m ↪o Sites r) (q a : Vals n) (b : Vals m) (t : ℝ)
    (hq : ∀ j, 0 < q j) (hq' : ∀ j, q j < 1)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ i, 0 ≤ b i) (ht : 0 < t)
    (hi : IndexOne (dualForm (mix (crop I (fun j => dir (q j))) a b) t))
    (hn : ∃ f, Null (dualForm (mix (crop I (fun j => dir (q j))) a b) t) f ∧ f ≠ 0) :
    ∃ f, mix (crop I (fun j => dir (q j))) a b f = t • f ∧ f ≠ 0 ∧ RowNoThree f ∧
      (∑ j, a j * ∑ k, dir (q j) (Fin.last r) (I k) * (b k * f k)) ≤ 0 := by
  let D := fun j => (dir (q j) : Chain r)
  have hbp (i) : 0 ≤ place I b i :=
    Finset.sum_nonneg fun j _ => by split; exact hb j; exact le_rfl
  obtain ⟨g,hg,hg',hs,htail⟩ := dir_select q a (place I b) t hq hq' ha hbp ht
    (place_index I D a b ht hi) (place_null I D a b t hn)
  rw [place_K] at hg
  rw [place_mix] at htail
  refine ⟨g ∘ I,?_,?_,?_,htail⟩
  · funext i
    have he := congrFun hg (I i)
    rw [place_apply] at he
    exact he
  · intro h
    rw [h,map_zero,show place I (0 : Vals m) = 0 by funext i; simp [place]] at hg
    exact smul_ne_zero ht.ne' hg' hg.symm
  · intro i j k hij hjk
    exact hs _ _ _ (I.strictMono hij) (I.strictMono hjk)

def window (m l : ℕ) : Sites m ↪o Sites (l+m+l) where
  toFun := fun i => ⟨l+i.val,by omega⟩
  inj' := by
    intro i j h
    have he := congrArg Fin.val h
    dsimp only at he
    exact Fin.ext (by omega)
  map_rel_iff' := by
    intro i j
    change l+i.val ≤ l+j.val ↔ i.val ≤ j.val
    omega

def trunc (q : ℝ) (l : ℕ) : Chain m :=
  Matrix.of fun i k => dir q (window m l i) (window m l k)

def edge (q : ℝ) (l : ℕ) (k : Sites m) :=
  dir q (Fin.last (l+m+l)) (window m l k)

def shortfall (q : ℝ) (k : ℕ) := 1 - q ^ (2*k)

lemma sinh_exp {q : ℝ} (hq : 0 < q) (k : ℕ) :
    sinhP q k = shortfall q k / q^k := by
  rw [sinhP,shortfall,pow_mul',inv_pow]
  field_simp

lemma dir_exp {q : ℝ} (hq : 0 < q) (i k : Sites m) :
    dir q i k = q ^ Nat.dist i.val k.val *
      shortfall q (min i.val k.val+1) * shortfall q (m+1-max i.val k.val) /
      shortfall q (m+2) := by
  let a := min i.val k.val+1
  let b := m+1-max i.val k.val
  have he : a + b + Nat.dist i.val k.val = m+2 := by
    unfold a b Nat.dist
    omega
  change spot q m (i.val+1) (k.val+1) = _
  rw [spot,show min (i.val+1) (k.val+1) = a by unfold a; omega,
    show m+2-max (i.val+1) (k.val+1) = b by unfold b; omega,sinh_exp hq,sinh_exp hq,sinh_exp hq]
  have hpow : q ^ (m+2) = q^a * q^b * q^(Nat.dist i.val k.val) := by
    rw [← he,pow_add,pow_add]
  rw [hpow,div_div_eq_mul_div]
  change _ = q ^ Nat.dist i.val k.val * shortfall q a * shortfall q b / shortfall q (m+2)
  congr 1
  field_simp


lemma shortfall_limit {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (u : ℕ → ℕ) (hu : ∀ l, l ≤ u l) :
    Tendsto (fun l => shortfall q (u l)) atTop (𝓝 1) := by
  have h : Tendsto (fun l => 2 * u l) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun l => by dsimp only [id]; have := hu l; omega) tendsto_id
  simpa only [Function.comp_def,sub_zero,shortfall] using
    (tendsto_const_nhds (x:=(1:ℝ))).sub ((tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').comp h)

lemma trunc_limit {q : ℝ} (hq : 0 < q) (hq' : q < 1) (i k : Sites m) :
    Tendsto (fun l => trunc q l i k) atTop (𝓝 (free q i k)) := by
  have he l : Nat.dist (window m l i).val (window m l k).val = Nat.dist i.val k.val := by
    change Nat.dist (l+i.val) (l+k.val) = _
    unfold Nat.dist
    omega
  have h1 := shortfall_limit hq hq'
    (fun l => min (window m l i).val (window m l k).val + 1)
    (by intro l; change l ≤ min (l+i.val) (l+k.val)+1; omega)
  have h2 := shortfall_limit hq hq'
    (fun l => l+m+l+1-max (window m l i).val (window m l k).val)
    (by intro l; change l ≤ l+m+l+1-max (l+i.val) (l+k.val); omega)
  have h3 := shortfall_limit hq hq' (fun l => l+m+l+2) (by intro l; omega)
  have hh := (((tendsto_const_nhds (x:=q^Nat.dist i.val k.val)).mul h1).mul h2).div h3 one_ne_zero
  simpa only [trunc,free,Matrix.of_apply,dir_exp hq,he,mul_one,div_one,Pi.div_def] using hh

def lastWeight (q p : ℝ) (l : ℕ) (k : Sites m) : ℝ := edge q l k / p^(l+m)

lemma lastWeight_eq {q p : ℝ} (hq : 0 < q) (l : ℕ) (k : Sites m) :
    lastWeight q p l k =
      (q/p)^(l+m) * q⁻¹ ^ k.val * shortfall q (l+k.val+1) * shortfall q 1 /
        shortfall q (l+m+l+2) := by
  rw [lastWeight,edge,dir_exp hq,Fin.val_last]
  change q ^ Nat.dist (l+m+l) (l+k.val) * shortfall q (min (l+m+l) (l+k.val)+1) *
    shortfall q (l+m+l+1-max (l+m+l) (l+k.val)) / shortfall q (l+m+l+2) / p^(l+m) = _
  have hk : l+k.val ≤ l+m+l := by omega
  have hd : Nat.dist (l+m+l) (l+k.val) + k.val = l+m := by unfold Nat.dist; omega
  have hpow : q ^ Nat.dist (l+m+l) (l+k.val) = q^(l+m)*q⁻¹^k.val := by
    have hp' : q ^ Nat.dist (l+m+l) (l+k.val) * q^k.val = q^(l+m) := by rw [←pow_add,hd]
    rw [← hp',inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hq.ne'),mul_one]
  rw [min_eq_right hk,max_eq_left hk,Nat.add_sub_cancel_left,hpow,div_pow]
  ring

lemma lastWeight_limit {q p : ℝ} (hq : 0 < q) (hq' : q < 1)
    {c : ℝ} (h : Tendsto (fun l : ℕ => (q/p)^(l+m)) atTop (𝓝 c)) (k : Sites m) :
    Tendsto (fun l => lastWeight q p l k) atTop
      (𝓝 (c * q⁻¹^k.val * (1-q^2))) := by
  have h1 := shortfall_limit hq hq' (fun l => l+k.val+1) (by intro l; omega)
  have h2 := shortfall_limit hq hq' (fun l => l+m+l+2) (by intro l; omega)
  have hh := (((h.mul (tendsto_const_nhds (x:=q⁻¹^k.val))).mul h1).mul
    (tendsto_const_nhds (x:=shortfall q 1))).div h2 one_ne_zero
  simp_rw [lastWeight_eq hq]
  simpa only [shortfall,mul_one,div_one,Pi.div_def] using hh

end TF079Planar
end

-- WindowMoves

noncomputable section
namespace TF079Planar
open Matrix Filter Topology Set Metric
open scoped Matrix

variable {m n : ℕ}
abbrev Op (m : ℕ) := Vals m →ₗ[ℝ] Vals m

def Moves (K' : ℕ → Op m) (K : Op m) : Prop :=
  ∀ {l : ℕ → ℕ}, Tendsto l atTop atTop → ∀ {u : ℕ → Vals m} {u₀ : Vals m},
    Tendsto u atTop (𝓝 u₀) → Tendsto (fun j => K' (l j) (u j)) atTop (𝓝 (K u₀))

def windowOp (q a : Vals n) (b : Vals m) (l : ℕ) : Op m :=
  mix (fun j => trunc (q j) l) a b

lemma obs_sum (D : Sites n → Chain m) (a : Vals n) (b u : Vals m) (i : Sites m) :
    mix D a b u i = b i * ∑ j, a j * ∑ k, D j i k * (b k * u k) := by
  rw [mix_apply,observe_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mulVec_apply,dotProduct]
  simp only [row_apply,mulVec_diagonal]

lemma window_moves {q : Vals n} (hq : ∀ j, 0 < q j) (hq' : ∀ j, q j < 1)
    (a : Vals n) (b : Vals m) :
    Moves (windowOp q a b) (mix (fun j => free (q j)) a b) := by
  intro l hl u u₀ hu
  apply tendsto_pi_nhds.mpr
  intro i
  simp only [windowOp,obs_sum]
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro j _
  apply Tendsto.const_mul
  apply tendsto_finsetSum
  intro k _
  exact ((trunc_limit (hq j) (hq' j) i k).comp hl).mul
    ((tendsto_pi_nhds.mp hu k).const_mul _)

lemma window_symm (q a : Vals n) (b v w : Vals m) (l : ℕ) :
    windowOp q a b l v ⬝ᵥ w = windowOp q a b l w ⬝ᵥ v := by
  have hs (j : Sites n) (i k : Sites m) :
      trunc (q j) l i k = trunc (q j) l k i := by
    simp only [trunc,Matrix.of_apply,dir,spot,min_comm _ ((window m l k).val+1),
      max_comm _ ((window m l k).val+1)]
  simp only [windowOp,dotProduct,obs_sum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm (f:=fun i j => ∑ k, b i * (a j * (trunc (q j) l i k *
    (b k * v k))) * w i), Finset.sum_comm (f:=fun i j => ∑ k, b i * (a j * (trunc (q j) l i k *
    (b k * w k))) * v i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hs j k i]
  ring

lemma dual_cont (K : Op m) :
    Continuous (fun p : ℝ × Vals m × Vals m => dualForm K p.1 p.2.1 p.2.2) := by
  simp only [dual_apply,dotProduct]
  have h : Continuous K := K.continuous_of_finiteDimensional
  fun_prop

lemma dual_symm {K : Op m} (hs : ∀ v w, K v ⬝ᵥ w = K w ⬝ᵥ v) (t : ℝ) (v w : Vals m) :
    dualForm K t v w = dualForm K t w v := by
  rw [dual_apply,dual_apply,dotProduct_comm v w,hs]

lemma moving_dual {K' : ℕ → Op m} {K : Op m} (h : Moves K' K)
    {l : ℕ → ℕ} (hl : Tendsto l atTop atTop) {u v : ℕ → Vals m} {u₀ v₀ : Vals m}
    (hu : Tendsto u atTop (𝓝 u₀)) (hv : Tendsto v atTop (𝓝 v₀)) (t : ℝ) :
    Tendsto (fun j => dualForm (K' (l j)) t (u j) (v j)) atTop (𝓝 (dualForm K t u₀ v₀)) := by
  have hk := h hl hu
  simp only [dual_apply,dotProduct]
  exact ((tendsto_finsetSum _ (fun i _ => (tendsto_pi_nhds.mp hu i).mul
    (tendsto_pi_nhds.mp hv i))).const_mul t).sub
    (tendsto_finsetSum _ (fun i _ => (tendsto_pi_nhds.mp hk i).mul (tendsto_pi_nhds.mp hv i)))

end TF079Planar
end

-- WindowFar

noncomputable section
namespace TF079Planar
open Filter Topology Set Metric

variable {m n : ℕ} {q : Vals n}

def farMass (p : ℝ) (b f : Vals m) :=
  ∑ i : Sites m, p⁻¹ ^ i.val * b i * f i

def farMixed (q a : Vals n) (b : Vals m) (l : ℕ) (f : Vals m) :=
  ∑ j, a j * ∑ k, lastWeight (q j) (q 0) l k * (b k * f k)

lemma weight_limit (hq : ∀ j, 0 < q j) (hq' : ∀ j, q j < 1)
    (hmax : ∀ j, j ≠ 0 → q j < q 0) (j : Sites n) (k : Sites m) :
    Tendsto (fun l => lastWeight (q j) (q 0) l k) atTop
      (𝓝 (if j = 0 then (q 0)⁻¹^k.val * (1-(q 0)^2) else 0)) := by
  by_cases hj : j = 0
  · subst j
    have h : Tendsto (fun l : ℕ => (q 0/q 0)^(l+m)) atTop (𝓝 1) := by
      simp [div_self (hq 0).ne']
    simpa only [ite_true,one_mul] using lastWeight_limit (hq 0) (hq' 0) h k
  have ht : Tendsto (fun l : ℕ => l+m) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun l => Nat.le_add_right _ _) tendsto_id
  have h : Tendsto (fun l : ℕ => (q j/q 0)^(l+m)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (hq j).le (hq 0).le)
      ((div_lt_one (hq 0)).mpr (hmax j hj))).comp ht
  simpa only [ite_eq_right hj,zero_mul] using lastWeight_limit (hq j) (hq' j) h k

lemma far_limit (hq : ∀ j, 0 < q j) (hq' : ∀ j, q j < 1)
    (hmax : ∀ j, j ≠ 0 → q j < q 0) (a : Vals n) (b : Vals m)
    {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    {u : ℕ → Vals m} {u₀ : Vals m} (hu : Tendsto u atTop (𝓝 u₀)) :
    Tendsto (fun i => farMixed q a b (l i) (u i)) atTop
      (𝓝 (a 0 * (1-(q 0)^2) * farMass (q 0) b u₀)) := by
  let w := fun (j : Sites n) (k : Sites m) =>
    if j = 0 then (q 0)⁻¹^k.val * (1-(q 0)^2) else 0
  have h : Tendsto (fun i => farMixed q a b (l i) (u i)) atTop
      (𝓝 (∑ j, a j * ∑ k, w j k * (b k * u₀ k))) := by
    unfold farMixed
    apply tendsto_finsetSum
    intro j _
    apply Tendsto.const_mul
    apply tendsto_finsetSum
    intro k _
    exact ((weight_limit hq hq' hmax j k).comp hl).mul ((tendsto_pi_nhds.mp hu k).const_mul _)
  convert h using 2
  rw [Finset.sum_eq_single (0 : Sites n)]
  · simp only [w,ite_true,farMass,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · intro j _ hj
    simp [w,hj]
  · simp

lemma far_nonpos (hq : 0 < q 0) {a : Vals n} {b f : Vals m} {l : ℕ}
    (h : (∑ j, a j * ∑ k, edge (q j) l k * (b k * f k)) ≤ 0) :
    farMixed q a b l f ≤ 0 := by
  have he : farMixed q a b l f =
      (∑ j, a j * ∑ k, edge (q j) l k * (b k * f k)) / (q 0)^(l+m) := by
    simp only [farMixed,lastWeight,Finset.sum_div,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg h (by positivity)

lemma far_smul (q a : Vals n) (b : Vals m) (l : ℕ) (u : Vals m) (c : ℝ) :
    farMixed q a b l (c • u) = c * farMixed q a b l u := by
  simp only [farMixed,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma row_scale {u : Vals m} (h : RowNoThree u) {c : ℝ} (hc : 0 ≤ c) :
    RowNoThree (c • u) := by
  intro i j k hij hjk hi hj hk
  exact h i j k hij hjk (pos_of_mul_pos_right hi hc) (neg_of_mul_neg_right hj hc)
    (pos_of_mul_pos_right hk hc)

lemma row_closed {u : ℕ → Vals m} {u₀ : Vals m} (hu : Tendsto u atTop (𝓝 u₀))
    (h : ∀ i, RowNoThree (u i)) : RowNoThree u₀ := by
  intro i j k hij hjk hi hj hk
  obtain ⟨l,h1,h2,h3⟩ := (((tendsto_pi_nhds.mp hu i).eventually (lt_mem_nhds hi)).and
    (((tendsto_pi_nhds.mp hu j).eventually (gt_mem_nhds hj)).and
      ((tendsto_pi_nhds.mp hu k).eventually (lt_mem_nhds hk)))).exists
  exact h l i j k hij hjk h1 h2 h3

end TF079Planar
end

-- FiniteCross

noncomputable section
open Set Metric Filter Topology
namespace TF079Planar

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem finite_crossing (B : ℝ → Form V)
    (hc : Continuous (fun p : ℝ × V × V => B p.1 p.2.1 p.2.2))
    (hs : ∀ t x y, B t x y = B t y x)
    {lo hi : ℝ} (hle : lo ≤ hi) (u : V) (hu : ∀ t ∈ Icc lo hi, B t u u < 0)
    (hl : ∃ v, B lo u v = 0 ∧ B lo v v < 0)
    (hh : ∀ v, B hi u v = 0 → v ≠ 0 → 0 < B hi v v) :
    ∃ t ∈ Icc lo hi, IndexOne (B t) ∧ ∃ v, Null (B t) v ∧ v ≠ 0 := by
  let S : Set (ℝ × V) := (Icc lo hi ×ˢ sphere (0:V) 1) ∩
    {p | B p.1 u p.2 = 0 ∧ B p.1 p.2 p.2 ≤ 0}
  have hS : IsCompact S := by
    have := FiniteDimensional.proper ℝ V
    apply (isCompact_Icc.prod (isCompact_sphere (0:V) 1)).inter_right
    have h₁ : Continuous (fun p : ℝ × V => B p.1 u p.2) :=
      hc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    have h₂ : Continuous (fun p : ℝ × V => B p.1 p.2 p.2) :=
      hc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_snd))
    exact (isClosed_eq h₁ continuous_const).inter (isClosed_le h₂ continuous_const)
  have normalize (t) (ht : t ∈ Icc lo hi) (v : V) (hv : B t u v = 0) (hn : B t v v < 0) :
      ∃ w, (t,w) ∈ S := by
    have hz : v ≠ 0 := by intro h; rw [h,map_zero] at hn; exact (lt_irrefl (0:ℝ)) hn
    refine ⟨‖v‖⁻¹ • v,⟨ht,?_⟩,?_,?_⟩
    · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos
        (inv_pos.mpr (norm_pos_iff.mpr hz)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
    · simp only [map_smul,hv,smul_zero]
    · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le)
  obtain ⟨v,hv,hv'⟩ := hl
  obtain ⟨w,hw⟩ := normalize lo (left_mem_Icc.mpr hle) v hv hv'
  obtain ⟨⟨t,y⟩,⟨⟨ht,hy⟩,huy,hyy⟩,hmax⟩ :=
    hS.exists_isMaxOn ⟨(lo,w),hw⟩ continuous_fst.continuousOn
  have hy' : y ≠ 0 := by
    change y ∈ sphere (0:V) 1 at hy
    rw [mem_sphere,dist_zero_right] at hy
    exact norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  have ht' : t < hi := lt_of_le_of_ne ht.2 (by
    intro h
    subst hi
    exact hyy.not_gt (hh y huy hy'))
  have hn := hu t ht
  have htan (x : V) (hx : B t u x = 0) : 0 ≤ B t x x := by
    by_contra! h
    let Z := fun s : ℝ => B s u u • x - B s u x • u
    have hz : Continuous Z :=
      ((hc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).smul
        continuous_const).sub
        ((hc.comp (continuous_id.prodMk (continuous_const.prodMk continuous_const))).smul
          continuous_const)
    have hb : Continuous (fun s => B s (Z s) (Z s)) :=
      hc.comp (continuous_id.prodMk (hz.prodMk hz))
    have hneg : B t (Z t) (Z t) < 0 := by
      simp only [Z,hx,zero_smul,sub_zero,map_smul,LinearMap.smul_apply,smul_eq_mul]
      exact mul_neg_of_neg_of_pos hn (mul_pos_of_neg_of_neg hn h)
    have he : ∀ᶠ s in 𝓝[>] t, B s (Z s) (Z s) < 0 :=
      (hb.continuousWithinAt.eventually (gt_mem_nhds hneg))
    have ha : ∀ᶠ s in 𝓝[>] t, t < s := self_mem_nhdsWithin
    have hb' : ∀ᶠ s in 𝓝[>] t, s < hi := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht')
    obtain ⟨s,hst,hsi,hs'⟩ := (ha.and (hb'.and he)).exists
    have hst' : t < s := hst
    have hsz : B s u (Z s) = 0 := by simp only [Z,map_sub,map_smul,smul_eq_mul]; ring
    obtain ⟨z,hz'⟩ := normalize s ⟨ht.1.trans hst'.le,(show s < hi from hsi).le⟩ _ hsz hs'
    exact hst'.not_ge (hmax hz')
  exact ⟨t,ht,⟨u,hn,htan⟩,y,null_tangent (hs t) hn htan huy hyy,hy'⟩

end TF079Planar
end

-- CrossWindow

noncomputable section
namespace TF079Planar
open Filter Topology Set Metric
open scoped Matrix

variable {m : ℕ} {K : Op m} {K' : ℕ → Op m}
variable {u z : Vals m} {t a b : ℝ}

lemma dual_mono (K : Op m) (x : Vals m) (hab : a ≤ b) :
    dualForm K a x x ≤ dualForm K b x x := by
  rw [dual_apply,dual_apply]
  exact sub_le_sub (mul_le_mul_of_nonneg_right hab (sq_nonnegative _)) le_rfl

lemma dual_strict (K : Op m) {x : Vals m} (hx : x ≠ 0) (hab : a < b) :
    dualForm K a x x < dualForm K b x x := by
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne (sq_nonnegative x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  rw [dual_apply,dual_apply]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_right hab hp) _

def orth (B : Form (Vals m)) (u v : Vals m) : Vals m := B u u • v - B u v • u

lemma orth_zero (B : Form (Vals m)) (u v : Vals m) : B u (orth B u v) = 0 := by
  simp only [orth,map_sub,map_smul,smul_eq_mul]
  ring

lemma orth_eval (B C : Form (Vals m)) (u v : Vals m)
    (hs : ∀ x y, B x y = B y x) (h : B u v = 0) :
    B (orth C u v) (orth C u v) = (C u u)^2 * B v v + (C u v)^2 * B u u := by
  simp only [orth,map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,
    smul_eq_mul,hs v u,h]
  ring

lemma below_crossing
    (hs : ∀ s x y, dualForm K s x y = dualForm K s y x)
    (hu : dualForm K t u u < 0) (hz : Null (dualForm K t) z) (hz' : z ≠ 0)
    (ha : a < t) :
    dualForm K a (orth (dualForm K a) u z) (orth (dualForm K a) u z) < 0 := by
  by_cases h : dualForm K a u z = 0
  · have hn := lt_of_le_of_lt (dual_mono K u ha.le) hu
    have hv := lt_of_lt_of_eq (dual_strict K hz' ha) (hz z)
    rw [orth,h,zero_smul,sub_zero,map_smul (dualForm K a),LinearMap.smul_apply,map_smul,smul_eq_mul,smul_eq_mul]
    exact mul_neg_of_neg_of_pos hn (mul_pos_of_neg_of_neg hn hv)
  apply lt_of_le_of_lt (dual_mono K _ ha.le)
  rw [orth_eval _ _ _ _ (hs t) ((hs t u z).trans (hz u)),hz z,mul_zero,zero_add]
  exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h) hu

lemma above_crossing
    (hs : ∀ s x y, dualForm K s x y = dualForm K s y x)
    (hu : dualForm K b u u < 0) (ht : ∀ v, dualForm K t u v = 0 → 0 ≤ dualForm K t v v)
    (hb : t < b) {v : Vals m} (hv : dualForm K b u v = 0) (hv' : v ≠ 0) :
    0 < dualForm K b v v := by
  by_cases h : dualForm K t u v = 0
  · exact lt_of_le_of_lt (ht v h) (dual_strict K hv' hb)
  have h0 := (ht _ (orth_zero (dualForm K t) u v)).trans (dual_mono K _ hb.le)
  rw [orth_eval _ _ _ _ (hs b) hv] at h0
  by_contra! hn
  exact (add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hn)
    (mul_neg_of_pos_of_neg (sq_pos_of_ne_zero h) hu)).not_ge h0

lemma below_eventual (h : Moves K' K)
    (hs : ∀ s x y, dualForm K s x y = dualForm K s y x)
    (hu : dualForm K t u u < 0) (hz : Null (dualForm K t) z) (hz' : z ≠ 0) (ha : a < t) :
    ∀ᶠ l in atTop, ∃ v, dualForm (K' l) a u v = 0 ∧ dualForm (K' l) a v v < 0 := by
  let g := fun l => orth (dualForm (K' l) a) u z
  have hg : Tendsto g atTop (𝓝 (orth (dualForm K a) u z)) :=
    ((moving_dual h tendsto_id tendsto_const_nhds tendsto_const_nhds a).smul
      tendsto_const_nhds).sub
      ((moving_dual h tendsto_id tendsto_const_nhds tendsto_const_nhds a).smul tendsto_const_nhds)
  filter_upwards [(moving_dual h tendsto_id hg hg a).eventually
    (gt_mem_nhds (below_crossing hs hu hz hz' ha))] with l hl
  exact ⟨g l,orth_zero _ _ _,hl⟩

lemma above_eventual (h : Moves K' K)
    (hs : ∀ s x y, dualForm K s x y = dualForm K s y x)
    (hu : dualForm K b u u < 0) (ht : ∀ v, dualForm K t u v = 0 → 0 ≤ dualForm K t v v)
    (hb : t < b) :
    ∀ᶠ l in atTop, ∀ v, dualForm (K' l) b u v = 0 → v ≠ 0 → 0 < dualForm (K' l) b v v := by
  rw [eventually_atTop]
  by_contra! he
  choose k hk v hv hv' hq using he
  let w := fun l => ‖v l‖⁻¹ • v l
  have hw (l) : w l ∈ sphere (0:Vals m) 1 := by
    rw [mem_sphere,dist_zero_right,show w l = _ from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr (hv' l))),inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv' l))]
  have hw0 (l) : dualForm (K' (k l)) b u (w l) = 0 := by
    simp only [w,map_smul,hv,smul_zero]
  have hww (l) : dualForm (K' (k l)) b (w l) (w l) ≤ 0 := by
    simp only [w,map_smul,LinearMap.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hq l))
  obtain ⟨x,hx,φ,hφ,hl⟩ := (isCompact_sphere (0:Vals m) 1).tendsto_subseq hw
  have hk' : Tendsto (k ∘ φ) atTop atTop :=
    (tendsto_atTop_mono (f:=id) hk tendsto_id).comp hφ.tendsto_atTop
  have hux : dualForm K b u x = 0 :=
    tendsto_nhds_unique (moving_dual h hk' tendsto_const_nhds hl b)
      (tendsto_const_nhds.congr (fun j => (hw0 (φ j)).symm))
  have hxx : dualForm K b x x ≤ 0 :=
    le_of_tendsto (moving_dual h hk' hl hl b) (Eventually.of_forall fun j => hww (φ j))
  rw [mem_sphere,dist_zero_right] at hx
  exact (above_crossing hs hu ht hb hux (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))).not_ge hxx


lemma crossing_window (h : Moves K' K)
    (hs : ∀ s x y, dualForm K s x y = dualForm K s y x)
    (hs' : ∀ l s x y, dualForm (K' l) s x y = dualForm (K' l) s y x)
    (ht : 0 < t) (hi : IndexOne (dualForm K t))
    (hn : ∃ f, Null (dualForm K t) f ∧ f ≠ 0) {ε : ℝ} (hε : 0 < ε) (n : ℕ) :
    ∃ l ≥ n, ∃ s > (0:ℝ), dist s t < ε ∧ IndexOne (dualForm (K' l) s) ∧
      ∃ f, Null (dualForm (K' l) s) f ∧ f ≠ 0 := by
  obtain ⟨u,hu,hu'⟩ := hi
  obtain ⟨z,hz,hz'⟩ := hn
  obtain ⟨a,ha,hat⟩ := exists_between (max_lt ht (sub_lt_self t hε))
  have hc : Continuous (fun b => dualForm K b u u) := by simp only [dual_apply]; fun_prop
  have h₁ : ∀ᶠ b in 𝓝[>] t, dualForm K b u u < 0 :=
    hc.continuousWithinAt.eventually (gt_mem_nhds hu)
  have h₂ : ∀ᶠ b in 𝓝[>] t, b < t + ε := mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (lt_add_of_pos_right _ hε))
  have h₃ : ∀ᶠ b in 𝓝[>] t, t < b := self_mem_nhdsWithin
  obtain ⟨b,hb,hbε,htb⟩ := (h₁.and (h₂.and h₃)).exists
  have ha' := below_eventual h hs hu hz hz' hat
  have hb' := above_eventual h hs hb hu' htb
  have hc' : ∀ᶠ l in atTop, dualForm (K' l) b u u < 0 :=
    (moving_dual h tendsto_id tendsto_const_nhds tendsto_const_nhds b).eventually (gt_mem_nhds hb)
  obtain ⟨l,hl,hlo,hhi,hc''⟩ := ((eventually_ge_atTop n).and (ha'.and (hb'.and hc'))).exists
  obtain ⟨s,hsab,hs0,hs1⟩ := finite_crossing (dualForm (K' l)) (dual_cont _) (hs' l)
    (hat.trans htb).le u (fun s hsb => lt_of_le_of_lt (dual_mono _ _ hsb.2) hc'') hlo hhi
  have hx := max_lt_iff.mp ha
  refine ⟨l,hl,s,hx.1.trans_le hsab.1,?_,hs0,hs1⟩
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [hx.2,hsab.1,hsab.2]

end TF079Planar
end

-- FreeSelect

noncomputable section
namespace TF079Planar
open Filter Topology Set Metric

variable {m n : ℕ} {q : Vals n} {t : ℝ}

lemma approximate_choice (hq : ∀ j, 0 < q j) (hq' : ∀ j, q j < 1)
    {a : Vals n} {b : Vals m} (ha : ∀ j, 0 ≤ a j)
    (hb : ∀ i, 0 ≤ b i) (ht : 0 < t)
    (hi : IndexOne (dualForm (mix (fun j => free (q j)) a b) t))
    (hn : ∃ f, Null (dualForm (mix (fun j => free (q j)) a b) t) f ∧ f ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    ∃ l ≥ r, ∃ s : ℝ, dist s t < ε ∧ ∃ u : Vals m, u ∈ sphere (0:Vals m) 1 ∧
      windowOp q a b l u = s • u ∧ RowNoThree u ∧ farMixed q a b l u ≤ 0 := by
  obtain ⟨l,hl,s,hs,hs',hidx,hnull⟩ := crossing_window (window_moves hq hq' a b)
    (dual_symm (free_mix_symm q a b))
    (fun l => dual_symm (fun v w => window_symm q a b v w l)) ht hi hn hε r
  obtain ⟨f,hf,hf',hrow,hedge⟩ :=
    crop_select (window m l) q a b s hq hq' ha hb hs hidx hnull
  let c := ‖f‖⁻¹
  have hc : 0 < c := inv_pos.mpr (norm_pos_iff.mpr hf')
  refine ⟨l,hl,s,hs',c • f,?_,?_,row_scale hrow hc.le,?_⟩
  · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hf')
  · have he : windowOp q a b l f = s • f := hf
    rw [map_smul,he,smul_comm]
  · rw [far_smul]
    exact mul_nonpos_of_nonneg_of_nonpos hc.le (far_nonpos (hq 0) hedge)

/-- Finite positive mixtures of geometric kernels have an oriented
    second eigenvector with no positive-negative-positive pattern.
    Orientation uses the exact far mass of the slowest geometric decay. -/
theorem free_select : FreeSelect := by
  intro m n q a b t hq hq' hmax ha ha0 hb ht K hi hn
  obtain ⟨ε,-,hε,hε'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose l hl s hs u hu hmode hrow hfar using
    fun r => approximate_choice hq hq' ha hb ht hi hn (hε r) r
  have htend : Tendsto s atTop (𝓝 t) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hε'.eventually (gt_mem_nhds hδ)] with r hr
    exact (hs r).trans hr
  obtain ⟨f,hf,φ,hφ,hlim⟩ := (isCompact_sphere (0:Vals m) 1).tendsto_subseq hu
  have hl' : Tendsto (l ∘ φ) atTop atTop :=
    (tendsto_atTop_mono (f:=id) hl tendsto_id).comp hφ.tendsto_atTop
  have hf' : f ≠ 0 := by
    rw [mem_sphere,dist_zero_right] at hf
    exact norm_ne_zero_iff.mp (hf.trans_ne one_ne_zero)
  refine ⟨f,?_,hf',row_closed hlim (fun j => hrow (φ j)),?_⟩
  · exact tendsto_nhds_unique (window_moves hq hq' a b hl' hlim)
      (((htend.comp hφ.tendsto_atTop).smul hlim).congr (fun j => (hmode (φ j)).symm))
  · have h := le_of_tendsto (far_limit hq hq' hmax a b hl' hlim)
      (Eventually.of_forall fun j => hfar (φ j))
    have hh : 0 < a 0 * (1 - (q 0)^2) := mul_pos ha0 (sub_pos.mpr
      (by nlinarith [hq 0,hq' 0]))
    exact nonpos_of_mul_nonpos_right h hh

end TF079Planar
end
