import Conjectures.Goldbach.FfsumOdd.CriticalEnergy

section

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
A low rank multiplication form on two polynomial windows admits a short
annihilator. Moving one coefficient from the shorter to the longer window
does not increase the rank when the longer window already has a kernel.
-/

scoped instance finiteWindow (m : ℕ) : Finite (Window m) :=
  Module.finite_of_finite 𝓚

scoped instance fintypeWindow (m : ℕ) : Fintype (Window m) :=
  Fintype.ofFinite _

scoped instance finiteDual (m : ℕ) : Finite (ShortDual m) :=
  Module.finite_of_finite 𝓚

scoped instance fintypeDual (m : ℕ) : Fintype (ShortDual m) :=
  Fintype.ofFinite _

variable {f : Frequency} {m n k j r : ℕ}

theorem card_win (m : ℕ) : Fintype.card (Window m) = 𝓺^m := by
  rw [← Nat.card_eq_fintype_card,Module.natCard_eq_pow_finrank (K := 𝓚),window_finrank,
    Nat.card_eq_fintype_card,order_card]

theorem in_vectors (a : Window m) : a.val ∈ vectors m :=
  mem_vectors.mpr (mem_degreeLT.mp a.property)

theorem vectors_le {a : Poly} (ha : a ∈ vectors m) (h : m ≤ n) : a ∈ vectors n :=
  mem_vectors.mpr ((mem_vectors.mp ha).trans_le (by exact_mod_cast h))

def byX (a : Window m) : Window (m+1) :=
  ⟨X*a.val,mem_degreeLT.mpr (mem_vectors.mp (by
    have h := (vector_mul (X_ne_zero (R := 𝓚))).mpr (in_vectors a)
    rwa [natDegree_X,add_comm] at h))⟩

def hankel (f : Frequency) (m k : ℕ) : Window m →ₗ[𝓚] ShortDual k where
  toFun a := (f.comp (LinearMap.mul 𝓚 Poly a.val)).comp (degreeLT 𝓚 k).subtype
  map_add' a b := by
    apply LinearMap.ext
    intro t
    change f ((a.val+b.val)*t.val) = f (a.val*t.val) + f (b.val*t.val)
    rw [add_mul,map_add]
  map_smul' c a := by
    apply LinearMap.ext
    intro t
    change f ((c • a.val)*t.val) = c • f (a.val*t.val)
    rw [smul_mul_assoc,map_smul]

theorem hankel_apply (f : Frequency) (x : Window m) (t : Window k) :
    hankel f m k x t = f (x.val*t.val) := rfl

def hRank (f : Frequency) (m k : ℕ) : ℕ :=
  finrank 𝓚 (LinearMap.range (hankel f m k))

theorem hRank_le (f : Frequency) (m k : ℕ) : hRank f m k ≤ m :=
  (hankel f m k).finrank_range_le.trans_eq (window_finrank m)

theorem hRank_switch (f : Frequency) (m k : ℕ) : hRank f m k ≤ hRank f k m := by
  have hsub : LinearMap.range (hankel f m k) ≤ LinearMap.range (hankel f k m).dualMap := by
    rintro _ ⟨x,rfl⟩
    refine ⟨Module.Dual.eval 𝓚 (Window m) x, ?_⟩
    apply LinearMap.ext
    intro t
    change f (t.val*x.val) = f (x.val*t.val)
    rw [mul_comm]
  have he := Submodule.finrank_mono hsub
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range] at he
  exact he

theorem hankel_ker (a : Window m) :
    a ∈ LinearMap.ker (hankel f m k) ↔ ∀ b : Window k, f (a.val*b.val) = 0 := by
  rw [LinearMap.mem_ker]
  exact ⟨fun h b => congrArg (fun v : ShortDual k => v b) h,fun h => LinearMap.ext h⟩

theorem rank_null (f : Frequency) (m k : ℕ) :
    hRank f m k + finrank 𝓚 (LinearMap.ker (hankel f m k)) = m := by
  exact (hankel f m k).finrank_range_add_finrank_ker.trans (window_finrank m)

set_option maxHeartbeats 600000 in
/-- Multiplication by X gives one extra independent kernel vector. -/
theorem slide_rank (h : hRank f m (k+1) < m) :
    hRank f (m+1) k ≤ hRank f m (k+1) := by
  let A := LinearMap.ker (hankel f m (k+1))
  let B := LinearMap.ker (hankel f (m+1) k)
  let ι : A →ₗ[𝓚] Window (m+1) :=
    (Submodule.inclusion (degreeLT_mono (Nat.le_succ m))).comp A.subtype
  have hi : Function.Injective ι := by
    exact (Submodule.inclusion_injective (degreeLT_mono (R := 𝓚) (Nat.le_succ m))).comp
      (Submodule.subtype_injective A)
  have hsub : LinearMap.range ι ≤ B := by
    rintro _ ⟨a,rfl⟩
    apply (hankel_ker _).mpr
    intro b
    exact (hankel_ker _).mp a.property ⟨b.val, degreeLT_mono (Nat.le_succ k) b.property⟩
  have ha : hRank f m (k+1) + finrank 𝓚 A = m := rank_null _ _ _
  have hb : hRank f (m+1) k + finrank 𝓚 B = m+1 := rank_null _ _ _
  have hn : A ≠ ⊥ := by
    intro he
    rw [he,finrank_bot] at ha
    omega
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  let S := (univ : Finset (Window m)).filter (fun a => a ∈ A ∧ a ≠ 0)
  obtain ⟨a,ha',hmax⟩ := exists_max_image S (fun a => a.val.natDegree)
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx,hne⟩⟩
  obtain ⟨hA,h0⟩ := (mem_filter.mp ha').2
  have hx0 : a.val ≠ 0 := fun e => h0 (Subtype.ext e)
  have hm : byX a ∈ B := by
    apply (hankel_ker _).mpr
    intro t
    change f (X*a.val*t.val) = 0
    rw [mul_assoc,mul_left_comm]
    exact (hankel_ker a).mp hA (byX t)
  have hlt : LinearMap.range ι < B := by
    refine lt_of_le_not_ge hsub ?_
    intro he
    obtain ⟨b,hb'⟩ := he hm
    have heq : b.val.val = X * a.val := congrArg Subtype.val hb'
    have hn' : b.val ≠ 0 := by
      intro hz
      rw [hz,Submodule.coe_zero] at heq
      exact mul_ne_zero X_ne_zero hx0 heq.symm
    have hh := hmax b.val (mem_filter.mpr ⟨mem_univ _,b.property,hn'⟩)
    rw [heq,natDegree_mul X_ne_zero hx0,natDegree_X] at hh
    omega
  have hl := Submodule.finrank_lt_finrank_of_lt hlt
  rw [LinearMap.finrank_range_of_inj hi] at hl
  omega

theorem slide_many (h : hRank f m k ≤ j) (hj : j < m) (hk : j < k) :
    hRank f (m+k-(j+1)) (j+1) ≤ j := by
  induction k generalizing m with
  | zero => omega
  | succ k ih =>
    by_cases he : k = j
    · subst k
      simpa using h
    have h' := (slide_rank (lt_of_le_of_lt h hj)).trans h
    rw [show m+(k+1)-(j+1) = m+1+k-(j+1) by omega]
    exact ih h' (by omega) (by omega)

/-- A common polynomial relation on every shift in the shortened window. -/
theorem relation_of_rank (h : hRank f k m ≤ j) (hk : j < k) (hm : k ≤ m) :
    ∃ D ∈ vectors (j+1), D ≠ 0 ∧ ∀ t ∈ vectors (m+k-(j+1)), f (D*t) = 0 := by
  have he := slide_many ((hRank_switch f m k).trans h) (hk.trans_le hm) hk
  have hr := (hRank_switch f _ _).trans he
  obtain ⟨a,ha,hz⟩ := short_relation (hankel f (j+1) (m+k-(j+1))) hr
  refine ⟨a.val,in_vectors a,fun h0 => ha (Subtype.ext h0),fun t ht => ?_⟩
  exact (hankel_ker a).mp (LinearMap.mem_ker.mpr hz) ⟨t,mem_degreeLT.mpr (mem_vectors.mp ht)⟩

end
end OddGoldbach.Critical.Wide

end

section

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Finite field duality in cardinal form. The sizes of the two kernels
determine each other, including when the image fails to have full dimension.
-/

section
variable {V W : Type} [AddCommGroup V] [AddCommGroup W] [Module 𝓚 V]
  [Module 𝓚 W] [Module.Finite 𝓚 V] [Module.Finite 𝓚 W]

theorem filter_count [Fintype V] (S : Submodule 𝓚 V) (P : V → Prop)
    [DecidablePred P] (h : ∀ v, P v ↔ v ∈ S) :
    (univ.filter P).card = 𝓺 ^ finrank 𝓚 S := by
  let : Finite S := Module.finite_of_finite 𝓚
  let : Fintype S := Fintype.ofFinite _
  have hc : Nat.card S = (univ.filter P).card := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_of_subtype _ (fun v => by rw [mem_filter, and_iff_right (mem_univ v), h v])
  rw [← hc,Module.natCard_eq_pow_finrank (K := 𝓚),Nat.card_eq_fintype_card,order_card]

omit [Module.Finite 𝓚 W] in
theorem kernel_count [Fintype V] (L : V →ₗ[𝓚] W) (P : V → Prop)
    [DecidablePred P] (h : ∀ v, P v ↔ L v = 0) :
    (univ.filter P).card = 𝓺 ^ (finrank 𝓚 V - finrank 𝓚 (LinearMap.range L)) := by
  rw [filter_count (LinearMap.ker L) P (fun v => (h v).trans LinearMap.mem_ker.symm)]
  have he := L.finrank_range_add_finrank_ker
  congr 1
  omega

omit [Module.Finite 𝓚 V] in
theorem dual_count [Fintype (Dual 𝓚 W)] (L : V →ₗ[𝓚] W) (P : Dual 𝓚 W → Prop)
    [DecidablePred P] (h : ∀ u, P u ↔ ∀ v, u (L v) = 0) :
    (univ.filter P).card = 𝓺 ^ (finrank 𝓚 W - finrank 𝓚 (LinearMap.range L)) := by
  have hz (u : Dual 𝓚 W) : P u ↔ L.dualMap u = 0 := by
    rw [h u]
    exact ⟨fun f => LinearMap.ext f, fun e v => congrArg (fun w : Dual 𝓚 V => w v) e⟩
  rw [kernel_count L.dualMap P hz, LinearMap.finrank_range_dualMap_eq_finrank_range,
    Subspace.dual_finrank_eq]

theorem kernel_identity [Fintype V] [Fintype (Dual 𝓚 W)] (L : V →ₗ[𝓚] W)
    (P : V → Prop) (Q : Dual 𝓚 W → Prop) [DecidablePred P] [DecidablePred Q]
    (hP : ∀ v, P v ↔ L v = 0) (hQ : ∀ u, Q u ↔ ∀ v, u (L v) = 0) :
    (univ.filter P).card * 𝓺 ^ finrank 𝓚 W =
      𝓺 ^ finrank 𝓚 V * (univ.filter Q).card := by
  rw [kernel_count L P hP,dual_count L Q hQ,← pow_add,← pow_add]
  have h₁ := L.finrank_range_le
  have h₂ := (LinearMap.range L).finrank_le
  congr 1
  omega

end

variable {D : Poly} {m k n j : ℕ}

def timesPoly (D : Poly) (h : D.natDegree+m ≤ n) : Window m →ₗ[𝓚] Window n :=
  ((LinearMap.mul 𝓚 Poly D).comp (degreeLT 𝓚 m).subtype).codRestrict (degreeLT 𝓚 n) (by
    intro t
    apply mem_degreeLT.mpr
    change (D*t.val).degree < n
    by_cases hd : D = 0
    · simp [hd]
    exact mem_vectors.mp (vectors_le ((vector_mul hd).mpr (in_vectors t)) h))

theorem timesPoly_inj (hd : D ≠ 0) (h : D.natDegree+m ≤ n) :
    Function.Injective (timesPoly D h) := by
  intro x y he
  have heq : D*x.val = D*y.val := congrArg (fun v : Window n => v.val) he
  exact Subtype.ext (mul_left_cancel₀ hd heq)

def kills (n m : ℕ) (D : Poly) : Finset (ShortDual n) :=
  univ.filter (fun u => ∀ t ∈ vectors m, extendFreq u (D*t) = 0)

theorem count_kills (hd : D ≠ 0) (h : D.natDegree+m ≤ n) :
    (kills n m D).card = 𝓺^(n-m) := by
  have he (u : ShortDual n) :
      (∀ t ∈ vectors m, extendFreq u (D*t) = 0) ↔ ∀ t, u (timesPoly D h t) = 0 := by
    constructor
    · intro hu t
      rw [← extend_apply]
      exact hu _ (in_vectors t)
    · intro hu t ht
      let a : Window m := ⟨t,mem_degreeLT.mpr (mem_vectors.mp ht)⟩
      exact (extend_apply u (timesPoly D h a)).trans (hu a)
  rw [kills,dual_count (timesPoly D h) _ he,
    LinearMap.finrank_range_of_inj (timesPoly_inj hd h),window_finrank,window_finrank]

def smallRank (m k j : ℕ) : Finset (ShortDual (m+k)) :=
  univ.filter (fun u => hRank (extendFreq u) k m ≤ j)

theorem count_smallRank (hk : j < k) (hm : k ≤ m) :
    (smallRank m k j).card ≤ 𝓺^(2*j+2) := by
  let S := (vectors (j+1)).erase 0
  let T := kills (m+k) (m+k-(j+1))
  have hs : smallRank m k j ⊆ S.biUnion T := by
    intro u hu
    obtain ⟨D,hD,hd,ht⟩ := relation_of_rank (mem_filter.mp hu).2 hk hm
    exact mem_biUnion.mpr ⟨D,mem_erase.mpr ⟨hd,hD⟩,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  have ht (D) (hd : D ∈ S) : (T D).card ≤ 𝓺^(j+1) := by
    obtain ⟨hd0,hd'⟩ := mem_erase.mp hd
    have hl := short_degree hd' hd0
    unfold T
    rw [count_kills hd0 (by omega), show m+k-(m+k-(j+1)) = j+1 by omega]
  have hc : S.card ≤ 𝓺^(j+1) := (card_le_card (erase_subset _ _)).trans_eq (card_vectors _)
  exact (card_le_card hs).trans ((card_biUnion_le_card_mul _ _ _ ht).trans
    ((Nat.mul_le_mul_right _ hc).trans_eq (by rw [← pow_add]; congr 1; omega)))

end
end OddGoldbach.Critical.Wide

end

section

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Organize the dual pairs by the larger of their two Hankel ranks. Each
coordinate of a pair of right vectors then satisfies that many constraints.
-/

abbrev Col (k : ℕ) := Window k × Window k
abbrev Twin (n : ℕ) := Dual 𝓚 (Col n)
abbrev Vec (k : ℕ) := Fin 𝓹 → Window k

scoped instance finiteTwin (n : ℕ) : Finite (Twin n) := Module.finite_of_finite 𝓚
scoped instance fintypeTwin (n : ℕ) : Fintype (Twin n) := Fintype.ofFinite _

variable {m k n j r : ℕ}

def projL (w : Twin n) : ShortDual n := w.comp (LinearMap.inl 𝓚 (Window n) (Window n))
def projR (w : Twin n) : ShortDual n := w.comp (LinearMap.inr 𝓚 (Window n) (Window n))

theorem twin_apply (w : Twin n) (a : Col n) : w a = projL w a.1 + projR w a.2 := by
  change w a = w (a.1,0) + w (0,a.2)
  rw [← map_add]
  simp

theorem twin_inj (n : ℕ) :
    Function.Injective (fun w : Twin n => (projL w,projR w)) := by
  intro v w he
  apply LinearMap.ext
  intro x
  have h₁ : projL v = projL w := congrArg Prod.fst he
  have h₂ : projR v = projR w := congrArg Prod.snd he
  rw [twin_apply,twin_apply w,h₁,h₂]

def rankPair (m k : ℕ) (w : Twin (m+k)) : ℕ :=
  max (hRank (extendFreq (projL w)) k m) (hRank (extendFreq (projR w)) k m)

theorem rankPair_le (m k : ℕ) (w : Twin (m+k)) : rankPair m k w ≤ k :=
  max_le (hRank_le _ _ _) (hRank_le _ _ _)

theorem count_rankPair (hm : k ≤ m) (hj : j < k) (T : Finset (Twin (m+k)))
    (ht : ∀ w ∈ T, rankPair m k w ≤ j) : T.card ≤ 𝓺^(4*j+4) := by
  let S := smallRank m k j
  have hs : T.image (fun w => (projL w,projR w)) ⊆ S ×ˢ S := by
    intro a ha
    obtain ⟨w,hw,rfl⟩ := mem_image.mp ha
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp (ht w hw)
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,h₁⟩,mem_filter.mpr ⟨mem_univ _,h₂⟩⟩
  have he := card_le_card hs
  rw [card_image_of_injective T (twin_inj _),card_product] at he
  refine he.trans ((Nat.mul_le_mul (count_smallRank hj hm) (count_smallRank hj hm)).trans_eq ?_)
  rw [← pow_add]
  congr 1
  omega

def pairMap (m k : ℕ) (w : Twin (m+k)) : Col k →ₗ[𝓚] ShortDual m :=
  (hankel (extendFreq (projL w)) k m).coprod (hankel (extendFreq (projR w)) k m)

theorem pairRank_bound (m k : ℕ) (w : Twin (m+k)) :
    rankPair m k w ≤ finrank 𝓚 (LinearMap.range (pairMap m k w)) := by
  let L := hankel (extendFreq (projL w)) k m
  let R := hankel (extendFreq (projR w)) k m
  apply max_le
  · apply Submodule.finrank_mono
    rintro _ ⟨a,rfl⟩
    refine ⟨(a,0),?_⟩
    change L a + R 0 = L a
    rw [map_zero,add_zero]
  · apply Submodule.finrank_mono
    rintro _ ⟨b,rfl⟩
    refine ⟨(0,b),?_⟩
    change L 0 + R b = R b
    rw [map_zero,zero_add]

def allowed (m k : ℕ) (w : Twin (m+k)) : Finset (Col k) :=
  univ.filter (fun a => pairMap m k w a = 0)

theorem mem_allowed {w : Twin (m+k)} {a : Col k} :
    a ∈ allowed m k w ↔ ∀ t : Window m,
      extendFreq (projL w) (a.1.val*t.val) + extendFreq (projR w) (a.2.val*t.val) = 0 := by
  rw [allowed,mem_filter,and_iff_right (mem_univ _)]
  exact ⟨fun e t => congrArg (fun v : ShortDual m => v t) e,fun h => LinearMap.ext h⟩

theorem count_allowed (m k : ℕ) (w : Twin (m+k)) :
    (allowed m k w).card ≤ 𝓺^(2*k-rankPair m k w) := by
  rw [allowed,kernel_count (pairMap m k w) _ (fun _ => Iff.rfl),finrank_prod,window_finrank]
  apply Nat.pow_le_pow_right order_pos
  have := pairRank_bound m k w
  omega

def MatchPair (m k : ℕ) (w : Twin (m+k)) (y z : Vec k) : Prop :=
  ∀ i, (y i,z i) ∈ allowed m k w

def Same (D : Poly) (l : ℕ) (y y' : Vec k) : Prop :=
  ∀ i, D ∣ (y i).val-(y' i).val ∧ (y i).val-(y' i).val ∈ vectors l

def Project (S : Finset (Vec k)) (W : Vec k → ℝ) (l r : ℕ) (E : ℝ) : Prop :=
  ∀ D : Poly, D.Monic → D.natDegree < r → ∀ P : Vec k → Prop,
    (∀ y ∈ S, ∀ y' ∈ S, Same D l y y' → (P y ↔ P y')) →
    |∑ y ∈ S, if P y then W y else 0| ≤ E

theorem low_fixed (hm : k ≤ m) (hr : r ≤ k) {w : Twin (m+k)} (hw : rankPair m k w < r) :
    ∃ D : Poly, D.Monic ∧ D.natDegree < r ∧ ∀ y y' : Vec k, Same D (k-r) y y' →
      ∀ z, MatchPair m k w y z ↔ MatchPair m k w y' z := by
  let j := rankPair m k w
  have hj : hRank (extendFreq (projL w)) k m ≤ j := le_max_left _ _
  obtain ⟨D,hD,hd,ht⟩ := relation_of_rank hj (hw.trans_le hr) hm
  have hl := short_degree hD hd
  change j < r at hw
  refine ⟨normalize D,monic_normalize hd,by rw [natDegree_normalize]; omega,?_⟩
  intro y y' h z
  apply forall_congr'
  intro i
  rw [mem_allowed,mem_allowed]
  apply forall_congr'
  intro t
  have he : extendFreq (projL w) ((y i).val*t.val) =
      extendFreq (projL w) ((y' i).val*t.val) := by
    apply sub_eq_zero.mp
    rw [← map_sub,← sub_mul]
    obtain ⟨a,ha⟩ := normalize_dvd_iff.mp (h i).1
    have hv := (h i).2
    rw [ha] at hv
    have hh : a ∈ vectors (k-r) := (vector_mul hd).mp
      (vectors_le hv (Nat.le_add_left _ _))
    rw [ha,mul_assoc]
    exact ht _ (vectors_le (vector_product hh (in_vectors t)) (by omega))
  simp only [he]

theorem projection_sum {S : Finset (Vec k)} {W : Vec k → ℝ} {E : ℝ}
    (hm : k ≤ m) (hr : r ≤ k) (hp : Project S W (k-r) r E)
    {w : Twin (m+k)} (hw : rankPair m k w < r) (z : Vec k) :
    |∑ y ∈ S, if MatchPair m k w y z then W y else 0| ≤ E := by
  obtain ⟨D,hD,hd,hf⟩ := low_fixed hm hr hw
  exact hp D hD hd _ (fun y _ y' _ h => hf y y' h z)

end
end OddGoldbach.Critical.Wide

end

section

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Pair a pair of right vectors against the same left vector. Counting
simultaneous zeros reduces to counting the compatible pairs of duals.
-/

variable {m k n j r : ℕ}

theorem coord_bound (a : Window k) : a.val.natDegree ≤ k := by
  by_cases ha : a.val = 0
  · simp [ha]
  exact (short_degree (in_vectors a) ha).le

def multiply (m : ℕ) (a : Window k) : Window m →ₗ[𝓚] Window (m+k) :=
  timesPoly a.val (show a.val.natDegree+m ≤ m+k by have := coord_bound a; omega)

def column (m : ℕ) (a : Col k) : Window m →ₗ[𝓚] Col (m+k) :=
  (multiply m a.1).prod (multiply m a.2)

theorem column_left (a : Col k) (t : Window m) :
    (column m a t).1.val = a.1.val*t.val := rfl

theorem column_right (a : Col k) (t : Window m) :
    (column m a t).2.val = a.2.val*t.val := rfl

theorem column_test {w : Twin (m+k)} {a : Col k} :
    a ∈ allowed m k w ↔ ∀ t, w (column m a t) = 0 := by
  rw [mem_allowed]
  apply forall_congr'
  intro t
  rw [twin_apply,← extend_apply,← extend_apply (projR w),column_left,column_right]

def rawDot (m : ℕ) (v : Fin 𝓹 → Poly) : Vec m →ₗ[𝓚] Poly where
  toFun x := ∑ i, v i * (x i).val
  map_add' a b := by simp only [Pi.add_apply,Submodule.coe_add,mul_add,sum_add_distrib]
  map_smul' c a := by
    simp only [Pi.smul_apply,Submodule.coe_smul,mul_smul_comm,Finset.smul_sum,RingHom.id_apply]

def dotMap (m k : ℕ) (v : Fin 𝓹 → Poly) (h : ∀ i, (v i).natDegree ≤ k) :
    Vec m →ₗ[𝓚] Window (m+k) :=
  (rawDot m v).codRestrict (degreeLT 𝓚 (m+k)) (by
    intro x
    change (∑ i, v i * (x i).val) ∈ degreeLT 𝓚 (m+k)
    apply Submodule.sum_mem
    intro i _
    apply mem_degreeLT.mpr
    by_cases hz : v i = 0
    · simp [hz]
    exact mem_vectors.mp (vectors_le ((vector_mul hz).mpr (in_vectors (x i)))
      (by have := h i; omega)))

def coords (y : Vec k) : Fin 𝓹 → Poly := fun i => (y i).val

def testDot (m : ℕ) (y : Vec k) : Vec m →ₗ[𝓚] Window (m+k) :=
  dotMap m k (coords y) (fun i => coord_bound (y i))

def joint (m : ℕ) (y z : Vec k) : Vec m →ₗ[𝓚] Col (m+k) :=
  (testDot m y).prod (testDot m z)

def ZeroDot (x : Vec m) (y : Vec k) : Prop :=
  (∑ i, (y i).val*(x i).val) = 0

theorem test_zero (x : Vec m) (y : Vec k) : ZeroDot x y ↔ testDot m y x = 0 :=
  ⟨fun h => Subtype.ext h, fun h => congrArg (fun t : Window (m+k) => t.val) h⟩

theorem joint_zero (x : Vec m) (y z : Vec k) :
    ZeroDot x y ∧ ZeroDot x z ↔ joint m y z x = 0 := by
  rw [test_zero,test_zero]
  exact ⟨fun h => Prod.ext h.1 h.2,fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩⟩

theorem test_single (y : Vec k) (i : Fin 𝓹) (t : Window m) :
    testDot m y (Pi.single i t) = multiply m (y i) t := by
  apply Subtype.ext
  change (∑ j, (y j).val * ((Pi.single i t : Vec m) j).val) = (y i).val*t.val
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,Submodule.coe_zero,mul_zero]
  · simp

theorem joint_single (y z : Vec k) (i : Fin 𝓹) (t : Window m) :
    joint m y z (Pi.single i t) = column m (y i,z i) t :=
  Prod.ext (test_single y i t) (test_single z i t)

theorem match_iff {w : Twin (m+k)} (y z : Vec k) :
    MatchPair m k w y z ↔ ∀ x, w (joint m y z x) = 0 := by
  constructor
  · intro h x
    have he : (∑ i, (Pi.single i (x i) : Vec m)) = x := by
      funext j
      rw [Finset.sum_apply,sum_eq_single j]
      · rw [Pi.single_eq_same]
      · intro i _ hi
        exact Pi.single_eq_of_ne (Ne.symm hi) _
      · simp
    rw [← he,map_sum,map_sum]
    apply sum_eq_zero
    intro i _
    rw [joint_single]
    exact column_test.mp (h i) (x i)
  · intro h i
    apply column_test.mpr
    intro t
    rw [← joint_single]
    exact h _

theorem dim_vec (m : ℕ) : finrank 𝓚 (Vec m) = 𝓹*m := by
  rw [Module.finrank_pi_fintype]
  simp only [window_finrank,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem dim_col (n : ℕ) : finrank 𝓚 (Col n) = 2*n := by
  rw [finrank_prod,window_finrank,two_mul]

def leftSolutions (m : ℕ) (y z : Vec k) : Finset (Vec m) :=
  univ.filter (fun x => ZeroDot x y ∧ ZeroDot x z)

def dualSolutions (m : ℕ) (y z : Vec k) : Finset (Twin (m+k)) :=
  univ.filter (fun w => MatchPair m k w y z)

theorem joint_count (m : ℕ) (y z : Vec k) :
    (leftSolutions m y z).card * 𝓺^(2*(m+k)) = 𝓺^(𝓹*m) * (dualSolutions m y z).card := by
  rw [← dim_vec,← dim_col]
  exact kernel_identity (joint m y z) _ _ (fun x => joint_zero x y z) (fun _ => match_iff y z)

def Minor (a b : Col k) : Prop := a.1.val*b.2.val ≠ a.2.val*b.1.val

def Indep (y z : Vec k) : Prop := ∃ i j, Minor (y i,z i) (y j,z j)

def twoColumns (m : ℕ) (a b : Col k) : Col m →ₗ[𝓚] Col (m+k) :=
  (column m a).coprod (column m b)

theorem twoColumns_inj {a b : Col k} (hab : Minor a b) (m : ℕ) :
    Function.Injective (twoColumns m a b) := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  rintro ⟨t,u⟩ he
  have h₁ : a.1.val*t.val + b.1.val*u.val = 0 :=
    congrArg (fun v : Col (m+k) => v.1.val) he
  have h₂ : a.2.val*t.val + b.2.val*u.val = 0 :=
    congrArg (fun v : Col (m+k) => v.2.val) he
  have hd : a.1.val*b.2.val - a.2.val*b.1.val ≠ 0 := sub_ne_zero.mpr hab
  apply Prod.ext
  · apply Subtype.ext
    change t.val = 0
    apply (mul_eq_zero.mp (show (a.1.val*b.2.val - a.2.val*b.1.val)*t.val = 0 by
      linear_combination b.2.val*h₁ - b.1.val*h₂)).resolve_left hd
  · apply Subtype.ext
    change u.val = 0
    apply (mul_eq_zero.mp (show (a.1.val*b.2.val - a.2.val*b.1.val)*u.val = 0 by
      linear_combination a.1.val*h₂ - a.2.val*h₁)).resolve_left hd

theorem twoColumns_test {w : Twin (m+k)} (a b : Col k) :
    a ∈ allowed m k w ∧ b ∈ allowed m k w ↔ ∀ v, w (twoColumns m a b v) = 0 := by
  rw [column_test,column_test]
  constructor
  · rintro ⟨ha,hb⟩ ⟨x,y⟩
    change w (column m a x + column m b y) = 0
    rw [map_add,ha,hb,add_zero]
  · intro h
    constructor
    · intro x
      have he : w (column m a x + column m b 0) = 0 := h (x,0)
      rwa [map_zero,add_zero] at he
    · intro y
      have he : w (column m a 0 + column m b y) = 0 := h (0,y)
      rwa [map_zero,zero_add] at he

theorem count_twoColumns {a b : Col k} (hab : Minor a b) (m : ℕ) :
    (univ.filter (fun w : Twin (m+k) => a ∈ allowed m k w ∧ b ∈ allowed m k w)).card =
      𝓺^(2*k) := by
  rw [dual_count (twoColumns m a b) _ (fun _ => twoColumns_test a b),
    LinearMap.finrank_range_of_inj (twoColumns_inj hab m),dim_col,dim_col]
  congr 1
  omega

section Cover

variable {α β γ : Type}

theorem swap_filter (T : Finset α) (B : Finset β) (P : α → β → Prop)
    [∀ a, DecidablePred (P a)] [∀ b, DecidablePred (fun a => P a b)] :
    (∑ a ∈ T, (B.filter (P a)).card) =
    ∑ b ∈ B, (T.filter fun a => P a b).card := by
  simp only [card_filter]
  rw [sum_comm]

theorem sum_cover [DecidableEq α] [DecidableEq β] (T : Finset α) (B : α → Finset β)
    (Ω : Finset γ) (A : γ → Finset α) (F : γ → α → Finset β)
    (L : γ → ℕ)
    (hc : ∀ a ∈ T, ∀ b ∈ B a, ∃ g ∈ Ω, a ∈ A g ∧ b ∈ F g a)
    (hb : ∀ g ∈ Ω, ∑ a ∈ A g, (F g a).card ≤ L g) :
    (∑ a ∈ T, (B a).card) ≤ ∑ g ∈ Ω, L g := by
  let U (a : α) (g : γ) := if a ∈ A g then F g a else ∅
  have hsub (a) (ha : a ∈ T) : B a ⊆ Ω.biUnion (U a) := by
    intro b h
    obtain ⟨g,hg,hm,hb'⟩ := hc a ha b h
    exact mem_biUnion.mpr ⟨g,hg,by simpa only [U,ite_eq_left hm] using hb'⟩
  calc
    _ ≤ ∑ a ∈ T, ∑ g ∈ Ω, (U a g).card :=
      sum_le_sum fun a ha => (card_le_card (hsub a ha)).trans card_biUnion_le
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro g hg
      have he (a : α) : (U a g).card = if a ∈ A g then (F g a).card else 0 := by
        unfold U
        split <;> simp
      simp_rw [he]
      rw [← sum_filter]
      exact (sum_le_sum_of_subset (fun _ h => (mem_filter.mp h).2)).trans (hb g hg)

end Cover

def samples (m k : ℕ) (S : Finset (Vec k)) (w : Twin (m+k)) :
    Finset (Vec k × Vec k) :=
  (S ×ˢ S).filter (fun b => MatchPair m k w b.1 b.2)

def samplePart (m k : ℕ) (S : Finset (Vec k)) (P : Vec k → Vec k → Prop)
    (w : Twin (m+k)) : Finset (Vec k × Vec k) :=
  ((S ×ˢ S).filter (fun b => P b.1 b.2)).filter (fun b => MatchPair m k w b.1 b.2)

theorem sample_split (m k : ℕ) (S : Finset (Vec k)) (w : Twin (m+k)) :
    (samples m k S w).card = (samplePart m k S Indep w).card +
      (samplePart m k S (fun y z => ¬Indep y z) w).card := by
  have he := card_filter_add_card_filter_not (s := samples m k S w) (fun b => Indep b.1 b.2)
  rw [← he]
  simp only [samplePart,samples,filter_filter,and_comm]

theorem swap_part (m k : ℕ) (S : Finset (Vec k)) (P : Vec k → Vec k → Prop) :
    (∑ w, (samplePart m k S P w).card) =
      ∑ b ∈ (S ×ˢ S).filter (fun b => P b.1 b.2), (dualSolutions m b.1 b.2).card := by
  simp only [samplePart,dualSolutions,card_filter]
  rw [sum_comm]

end
end OddGoldbach.Critical.Wide

end

section

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Bounds for the middle ranks and the independent part of full rank. A
nonzero minor uses two prescribed columns, and fixes all but at most 2k
of the coefficients of the pair of duals.
-/

variable {m k r : ℕ}

def atCol (b : Vec k × Vec k) (i : Fin 𝓹) : Col k := (b.1 i,b.2 i)

theorem count_free (T : Finset (Vec k × Vec k)) (J : Finset (Fin 𝓹)) (A : Finset (Col k))
    (h : ∀ b ∈ T, ∀ i, atCol b i ∈ A)
    (he : ∀ b ∈ T, ∀ c ∈ T, ∀ i, i ∉ J → atCol b i = atCol c i) :
    T.card ≤ A.card ^ J.card := by
  let f : ↥T → ↥J → ↥A := fun b i => ⟨atCol b.val i.val,h b.val b.property i.val⟩
  have hi : Function.Injective f := by
    intro b c hf
    have hh (i) : atCol b.val i = atCol c.val i := by
      by_cases hi : i ∈ J
      · exact congrArg Subtype.val (congrFun hf ⟨i,hi⟩)
      exact he _ b.property _ c.property i hi
    exact Subtype.ext (Prod.ext (funext fun i => congrArg Prod.fst (hh i))
      (funext fun i => congrArg Prod.snd (hh i)))
  have hl := Nat.card_le_card_of_injective f hi
  rwa [Nat.card_fun,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hl

theorem samples_bound (m k : ℕ) (S : Finset (Vec k)) (w : Twin (m+k)) :
    (samples m k S w).card ≤ 𝓺^(𝓹*(2*k-rankPair m k w)) := by
  refine (count_free (samples m k S w) univ (allowed m k w)
    (fun _ hb i => (mem_filter.mp hb).2 i) (fun _ _ _ _ i hi => (hi (mem_univ i)).elim)).trans ?_
  rw [card_univ,Fintype.card_fin,mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (count_allowed m k w) _

theorem medium_bound (hm : k ≤ m) (hp : 5 ≤ 𝓹) (S : Finset (Vec k))
    (T : Finset (Twin (m+k)))
    (ht : ∀ w ∈ T, r ≤ rankPair m k w ∧ rankPair m k w < k) :
    (∑ w ∈ T, (samples m k S w).card)*𝓺^r ≤ k*𝓺^(2*𝓹*k+4) := by
  let J := (range k).filter (fun j => r ≤ j)
  let A (j : ℕ) := T.filter (fun w => rankPair m k w = j)
  let B (j : ℕ) := 𝓺^(4*j+4) * 𝓺^(𝓹*(2*k-j))
  have hc : (∑ w ∈ T, (samples m k S w).card) ≤ ∑ j ∈ J, B j := by
    refine sum_cover T (samples m k S) J A (fun _ w => samples m k S w) B ?_ ?_
    · intro w hw b hb
      exact ⟨_,mem_filter.mpr ⟨mem_range.mpr (ht w hw).2,(ht w hw).1⟩,
        mem_filter.mpr ⟨hw,rfl⟩,hb⟩
    · intro j hj
      have ha := count_rankPair hm (mem_range.mp (mem_filter.mp hj).1) (A j)
        (fun _ hw => (mem_filter.mp hw).2.le)
      calc
        _ ≤ ∑ _ ∈ A j, 𝓺^(𝓹*(2*k-j)) := by
          apply sum_le_sum
          intro w hw
          exact (samples_bound m k S w).trans_eq (by rw [(mem_filter.mp hw).2])
        _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ ha
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _ ∈ J, 𝓺^(2*𝓹*k+4) := by
      apply sum_le_sum
      intro j hj
      have hjl := (mem_filter.mp hj).2
      have hjh := mem_range.mp (mem_filter.mp hj).1
      unfold B
      rw [← pow_add,← pow_add]
      apply Nat.pow_le_pow_right order_pos
      have h₁ := Nat.mul_le_mul_right j hp
      rw [Nat.mul_sub,show 𝓹 * (2*k) = 2*𝓹*k by ring]
      have h₂ : 𝓹*j ≤ 2*𝓹*k := by
        rw [show 2*𝓹*k = 𝓹*(2*k) by ring]
        exact Nat.mul_le_mul_left _ (by omega)
      omega
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans_eq (card_range k))

abbrev PivotData (k : ℕ) := (Fin 𝓹 × Fin 𝓹) × (Col k × Col k)

def pivots (k : ℕ) : Finset (PivotData k) :=
  univ.filter (fun g => g.1.1 ≠ g.1.2 ∧ Minor g.2.1 g.2.2)

def pivotDuals (T : Finset (Twin (m+k))) (g : PivotData k) : Finset (Twin (m+k)) :=
  T.filter (fun w => g.2.1 ∈ allowed m k w ∧ g.2.2 ∈ allowed m k w)

def pivotRows (S : Finset (Vec k)) (g : PivotData k) (w : Twin (m+k)) :
    Finset (Vec k × Vec k) :=
  (samples m k S w).filter (fun b => atCol b g.1.1 = g.2.1 ∧ atCol b g.1.2 = g.2.2)

theorem pivotRows_bound (S : Finset (Vec k)) (g : PivotData k) (hg : g ∈ pivots k)
    (w : Twin (m+k)) (hw : rankPair m k w = k) :
    (pivotRows S g w).card ≤ 𝓺^(k*(𝓹-2)) := by
  let J := (univ : Finset (Fin 𝓹)) \ {g.1.1,g.1.2}
  have hc : J.card = 𝓹-2 := by
    rw [card_univ_sdiff,Fintype.card_fin,card_pair (mem_filter.mp hg).2.1]
  have he (b) (hb : b ∈ pivotRows S g w) (c) (hc : c ∈ pivotRows S g w) (i) (hi : i ∉ J) :
      atCol b i = atCol c i := by
    have hmem : i ∈ ({g.1.1,g.1.2} : Finset (Fin 𝓹)) :=
      by_contra fun h => hi (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    obtain ⟨h₁,h₂⟩ := (mem_filter.mp hb).2
    obtain ⟨h₃,h₄⟩ := (mem_filter.mp hc).2
    rcases mem_insert.mp hmem with he|he
    · rw [he,h₁,h₃]
    · rw [mem_singleton.mp he,h₂,h₄]
  have hh := count_allowed m k w
  rw [hw,show 2*k-k = k by omega] at hh
  refine (count_free (pivotRows S g w) J (allowed m k w)
    (fun _ hb i => (mem_filter.mp (mem_filter.mp hb).1).2 i) he).trans ?_
  rw [hc,pow_mul]
  exact Nat.pow_le_pow_left hh _

theorem indep_bound (S : Finset (Vec k)) (T : Finset (Twin (m+k)))
    (ht : ∀ w ∈ T, rankPair m k w = k) :
    (∑ w ∈ T, (samplePart m k S Indep w).card) ≤ 𝓹^2 * 𝓺^((𝓹+4)*k) := by
  let C := 𝓺^(2*k) * 𝓺^(k*(𝓹-2))
  have hc : (∑ w ∈ T, (samplePart m k S Indep w).card) ≤ ∑ _ ∈ pivots k, C := by
    refine sum_cover T _ (pivots k) (pivotDuals T) (pivotRows S) (fun _ => C) ?_ ?_
    · intro w hw b hb
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hb
      obtain ⟨h₃,i,j,hij⟩ := mem_filter.mp h₁
      have hn : i ≠ j := by
        rintro rfl
        exact hij (mul_comm _ _)
      refine ⟨((i,j),(atCol b i,atCol b j)),mem_filter.mpr ⟨mem_univ _,hn,hij⟩,
        mem_filter.mpr ⟨hw,h₂ i,h₂ j⟩,mem_filter.mpr ⟨mem_filter.mpr ⟨h₃,h₂⟩,rfl,rfl⟩⟩
    · intro g hg
      have hcard : (pivotDuals T g).card ≤ 𝓺^(2*k) := by
        rw [← count_twoColumns (mem_filter.mp hg).2.2 m]
        exact card_le_card (filter_subset_filter _ (subset_univ _))
      calc
        _ ≤ ∑ _ ∈ pivotDuals T g, 𝓺^(k*(𝓹-2)) := sum_le_sum fun w hw =>
          pivotRows_bound S g hg w (ht w (mem_filter.mp hw).1)
        _ ≤ C := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ hcard
  rw [sum_const,smul_eq_mul] at hc
  have hn : (pivots k).card ≤ 𝓹^2 * 𝓺^(4*k) := by
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_univ]
    simp only [PivotData,Col,Fintype.card_prod,Fintype.card_fin,card_win,← pow_add]
    rw [sq,show k+k+(k+k) = 4*k by omega]
  refine hc.trans ((Nat.mul_le_mul_right _ hn).trans_eq ?_)
  unfold C
  rw [mul_assoc,← pow_add,← pow_add]
  have hp := char_ge
  rw [show 4*k+(2*k+k*(𝓹-2)) = (𝓹+4)*k by
    rw [Nat.mul_sub,mul_comm k 𝓹,add_mul]
    have := Nat.mul_le_mul_right k hp
    omega]

end
end OddGoldbach.Critical.Wide

end

section

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
The dependent pairs lie on primitive polynomial lines. Polynomial division
by a maximal coordinate makes the short dot product surjective. We count
these pairs on the original side of the duality.
-/

abbrev PolynomialVec := Fin 𝓹 → Poly

def Scaled (v : PolynomialVec) (d : Poly) : PolynomialVec := fun i => d*v i

structure Direction (v : PolynomialVec) (h : ℕ) : Prop where
  unit : ∃ a : PolynomialVec, ∑ i, v i*a i = 1
  bound : ∀ i, (v i).natDegree ≤ h
  peak : ∃ i, v i ≠ 0 ∧ (v i).natDegree = h

variable {m h k : ℕ} {v : PolynomialVec} {y z : Vec k}

theorem coords_injective (k : ℕ) : Function.Injective (coords (k := k)) :=
  fun _ _ he => funext fun i => Subtype.ext (congrFun he i)

theorem common_line (hy : y ≠ 0) (hdep : ¬Indep y z) :
    ∃ h < k, ∃ v, Direction v h ∧
      ∃ d ∈ vectors (k-h), ∃ e ∈ vectors (k-h), d ≠ 0 ∧
        coords y = Scaled v d ∧ coords z = Scaled v e := by
  let d := univ.gcd (coords y)
  have hd : d ≠ 0 := by
    intro he
    exact hy (funext fun i => Subtype.ext (Finset.gcd_eq_zero_iff.mp he i (mem_univ _)))
  choose v hv using fun i => (show d ∣ (y i).val from Finset.gcd_dvd (mem_univ i))
  obtain ⟨a,ha⟩ := Finset.gcd_eq_sum_mul univ (coords y)
  have hunit : ∑ i, v i*a i = 1 := by
    apply mul_left_cancel₀ hd
    rw [mul_one,mul_sum]
    exact (sum_congr rfl fun i _ => (mul_assoc _ _ _).symm.trans
      (congrArg (fun t => t * a i) (hv i).symm)).trans ha.symm
  have hrel (i j : Fin 𝓹) : v i * (z j).val = (z i).val * v j := by
    have he : (y i).val * (z j).val = (z i).val * (y j).val :=
      by_contra fun hn => hdep ⟨i,j,hn⟩
    rw [hv i,hv j,mul_assoc,mul_left_comm (z i).val] at he
    exact mul_left_cancel₀ hd he
  let e := ∑ i, (z i).val * a i
  have hz (j) : (z j).val = e*v j := by
    calc
      _ = (∑ i, v i*a i) * (z j).val := by rw [hunit,one_mul]
      _ = _ := by
        unfold e
        rw [sum_mul,sum_mul]
        apply sum_congr rfl
        intro i _
        rw [mul_right_comm,hrel,mul_right_comm]
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i => (v i).degree) univ_nonempty
  have hj0 : v j ≠ 0 := by
    intro he
    have hz' (i) : v i = 0 := by
      have h := hj i (mem_univ _)
      rwa [he,degree_zero,le_bot_iff,degree_eq_bot] at h
    simp [hz'] at hunit
  let h := (v j).natDegree
  have hl := in_vectors (y j)
  rw [hv j] at hl
  have hd' := short_degree hl (mul_ne_zero hd hj0)
  rw [natDegree_mul hd hj0] at hd'
  have hk : h < k := lt_of_le_of_lt (Nat.le_add_left _ _) hd'
  have hscale (c : Poly) (hc : c*v j ∈ vectors k) : c ∈ vectors (k-h) := by
    rw [mul_comm,← show h+(k-h) = k from Nat.add_sub_of_le hk.le] at hc
    exact (vector_mul hj0).mp hc
  refine ⟨h,hk,v,⟨⟨a,hunit⟩,?_,j,hj0,rfl⟩,d,hscale _ hl,e,
    hscale _ (by rw [← hz]; exact in_vectors _),hd,funext hv,funext hz⟩
  intro i
  exact natDegree_le_natDegree (hj i (mem_univ _))

theorem raw_single (v : PolynomialVec) (i : Fin 𝓹) (a : Window m) :
    rawDot m v (Pi.single i a) = v i * a.val := by
  change (∑ j, v j * ((Pi.single i a : Vec m) j).val) = _
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj,Submodule.coe_zero,mul_zero]
  · simp

theorem reduce_mod_pivot (v : PolynomialVec) (j : Fin 𝓹) (hj : v j ≠ 0)
    (hd : (v j).natDegree = h) (hm : h ≤ m)
    (F : Window (m+h)) (a : PolynomialVec) (ha : ∑ i, v i*a i = 1) :
    ∃ x : Vec m, v j ∣ F.val - rawDot m v x := by
  let u := fun i => a i * F.val
  have he : ∑ i, v i * u i = F.val := by
    unfold u
    simp only [← mul_assoc,← sum_mul,ha,one_mul]
  let x : Vec m := fun i =>
    ⟨u i % v j,mem_degreeLT.mpr ((degree_mod_lt _ hj).trans_le (by
      rw [degree_eq_natDegree hj,hd]
      exact_mod_cast hm))⟩
  refine ⟨x,?_⟩
  · change v j ∣ F.val - ∑ i, v i * (x i).val
    rw [← he,← sum_sub_distrib]
    apply Finset.dvd_sum
    intro i _
    rw [← mul_sub]
    apply dvd_mul_of_dvd_right
    refine ⟨u i / v j,?_⟩
    change u i - u i % v j = _
    linear_combination -EuclideanDomain.mod_add_div (u i) (v j)

theorem dotMap_val (hv : Direction v h) (x : Vec m) :
    (dotMap m h v hv.bound x).val = rawDot m v x := rfl

theorem correction (v : PolynomialVec) (j : Fin 𝓹) (x : Vec m) (b : Window m)
    (F : Poly) (hg : F - rawDot m v x = v j * b.val) :
    rawDot m v (x + Pi.single j b) = F := by
  rw [map_add,raw_single,← hg,add_comm,sub_add_cancel]

theorem fill_pivot (hv : Direction v h)
    (j : Fin 𝓹) (hj : v j ≠ 0) (hd : (v j).natDegree = h)
    (F : Window (m+h)) (x : Vec m) (hdvd : v j ∣ F.val - rawDot m v x) :
    ∃ y, dotMap m h v hv.bound y = F := by
  obtain ⟨g,hg⟩ := hdvd
  have hw := in_vectors (dotMap m h v hv.bound x)
  rw [dotMap_val hv] at hw
  have hs := vector_sub (in_vectors F) hw
  rw [hg,show m+h = (v j).natDegree + m by omega] at hs
  let b : Window m := ⟨g,mem_degreeLT.mpr (mem_vectors.mp ((vector_mul hj).mp hs))⟩
  refine ⟨x + Pi.single j b,Subtype.ext ?_⟩
  rw [dotMap_val hv]
  exact correction v j x b F.val hg

theorem Direction.onto (hv : Direction v h) (hm : h ≤ m) :
    Function.Surjective (dotMap m h v hv.bound) := by
  intro F
  obtain ⟨a,ha⟩ := hv.unit
  obtain ⟨j,hj,hd⟩ := hv.peak
  obtain ⟨x,hx⟩ := reduce_mod_pivot v j hj hd hm F a ha
  exact fill_pivot hv j hj hd F x hx

def orthSpace (m : ℕ) (v : PolynomialVec) : Finset (Vec m) :=
  univ.filter fun x => rawDot m v x = 0

theorem orthSpace_card (hv : Direction v h) (hm : h ≤ m) :
    (orthSpace m v).card = 𝓺^(𝓹*m-(m+h)) := by
  have he (x : Vec m) : rawDot m v x = 0 ↔ dotMap m h v hv.bound x = 0 :=
    ⟨fun e => Subtype.ext e,fun e => congrArg (fun t : Window (m+h) => t.val) e⟩
  rw [orthSpace,kernel_count (dotMap m h v hv.bound) _ he,
    LinearMap.range_eq_top.mpr (hv.onto hm),finrank_top,dim_vec,window_finrank]

theorem orthSpace_contains {x : Vec m} {d : Poly} (hd : d ≠ 0)
    (he : coords y = Scaled v d) (hx : ZeroDot x y) : x ∈ orthSpace m v := by
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  change (∑ i, v i * (x i).val) = 0
  apply mul_left_cancel₀ hd
  rw [mul_zero,mul_sum]
  change (∑ i, coords y i * (x i).val) = 0 at hx
  rw [he] at hx
  simpa only [Scaled,mul_assoc] using hx

def directions (h : ℕ) : Finset PolynomialVec :=
  (Fintype.piFinset fun _ : Fin 𝓹 => vectors (h+1)).filter fun v => Direction v h

theorem mem_directions : v ∈ directions h ↔ Direction v h := by
  refine ⟨fun hv => (mem_filter.mp hv).2,fun hv => mem_filter.mpr ⟨?_,hv⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases hi : v i = 0
  · simp [hi,mem_vectors]
  rw [mem_vectors,degree_eq_natDegree hi]
  exact_mod_cast Nat.lt_succ_of_le (hv.bound i)

theorem directions_bound (h : ℕ) :
    (directions h).card ≤ 𝓺^(𝓹*(h+1)) := by
  refine (card_filter_le _ _).trans_eq ?_
  rw [Fintype.card_piFinset]
  simp only [card_vectors,prod_const,card_univ,Fintype.card_fin,← pow_mul,mul_comm (h+1)]

def linePairs (S : Finset (Vec k)) (h : ℕ) (v : PolynomialVec) : Finset (Vec k × Vec k) :=
  (S ×ˢ S).filter (fun b => ∃ d ∈ vectors (k-h), ∃ e ∈ vectors (k-h), d ≠ 0 ∧
    coords b.1 = Scaled v d ∧ coords b.2 = Scaled v e)

theorem linePairs_bound (S : Finset (Vec k)) (h : ℕ) (v : PolynomialVec) :
    (linePairs S h v).card ≤ 𝓺^(2*(k-h)) := by
  let A := (vectors (k-h)).image (Scaled v)
  have hc : A.card ≤ 𝓺^(k-h) := card_image_le.trans_eq (card_vectors _)
  have hi : Function.Injective (fun b : Vec k × Vec k => (coords b.1,coords b.2)) := by
    intro a b e
    exact Prod.ext (coords_injective k (congrArg Prod.fst e))
      (coords_injective k (congrArg Prod.snd e))
  refine (card_le_card_of_injOn (t := A ×ˢ A) _ ?_ hi.injOn).trans ?_
  · intro b hb
    obtain ⟨d,hd,e,he,_,h₁,h₂⟩ := (mem_filter.mp hb).2
    exact mem_product.mpr ⟨mem_image.mpr ⟨d,hd,h₁.symm⟩,mem_image.mpr ⟨e,he,h₂.symm⟩⟩
  · rw [card_product,two_mul,pow_add]
    exact Nat.mul_le_mul hc hc

def leftSum (m : ℕ) (T : Finset (Vec k × Vec k)) : ℕ :=
  ∑ b ∈ T, (leftSolutions m b.1 b.2).card

theorem line_bound (hm : h ≤ m) (S : Finset (Vec k)) (hv : Direction v h) :
    leftSum m (linePairs S h v) ≤ 𝓺^(2*(k-h)+(𝓹*m-(m+h))) := by
  have he (b) (hb : b ∈ linePairs S h v) :
      leftSolutions m b.1 b.2 ⊆ orthSpace m v := by
    obtain ⟨_,_,_,_,hd,hy,_⟩ := (mem_filter.mp hb).2
    intro x hx
    exact orthSpace_contains hd hy (mem_filter.mp hx).2.1
  calc
    _ ≤ ∑ _ ∈ linePairs S h v, (orthSpace m v).card :=
      sum_le_sum fun b hb => card_le_card (he b hb)
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul,orthSpace_card hv hm,pow_add]
      exact Nat.mul_le_mul_right _ (linePairs_bound S h v)

def layerPairs (S : Finset (Vec k)) (h : ℕ) : Finset (Vec k × Vec k) :=
  (directions h).biUnion (linePairs S h)

theorem layer_bound (hm : k ≤ m) (hh : h < k) (S : Finset (Vec k)) :
    leftSum m (layerPairs S h) ≤ 𝓺^((𝓹-1)*(m+k)+𝓹) := by
  have hc : leftSum m (layerPairs S h) ≤
      ∑ _ ∈ directions h, 𝓺^(2*(k-h)+(𝓹*m-(m+h))) := by
    refine sum_cover (layerPairs S h) (fun b => leftSolutions m b.1 b.2)
      (directions h) (linePairs S h) (fun _ b => leftSolutions m b.1 b.2)
      (fun _ => 𝓺^(2*(k-h)+(𝓹*m-(m+h)))) ?_ ?_
    · intro b hb x hx
      obtain ⟨v,hv,he⟩ := mem_biUnion.mp hb
      exact ⟨v,hv,he,hx⟩
    · exact fun v hv => line_bound (by omega) S (mem_directions.mp hv)
  rw [sum_const,smul_eq_mul] at hc
  refine hc.trans ((Nat.mul_le_mul_right _ (directions_bound h)).trans ?_)
  rw [← pow_add]
  apply Nat.pow_le_pow_right order_pos
  have h₁ := Nat.mul_le_mul_right m char_ge
  have h₂ := Nat.mul_le_mul_right (k-h) char_ge
  rw [Nat.mul_sub 𝓹] at h₂
  rw [mul_add,mul_one,Nat.sub_mul,mul_add,one_mul]
  have h₃ := Nat.mul_le_mul_left 𝓹 hh.le
  omega

theorem dependent_bound (hm : k ≤ m) (S : Finset (Vec k)) (hn : ∀ y ∈ S, y ≠ 0) :
    leftSum m ((S ×ˢ S).filter (fun b => ¬Indep b.1 b.2)) ≤
      k * 𝓺^((𝓹-1)*(m+k)+𝓹) := by
  let T := (S ×ˢ S).filter (fun b => ¬Indep b.1 b.2)
  have hc : leftSum m T ≤ ∑ _ ∈ range k, 𝓺^((𝓹-1)*(m+k)+𝓹) := by
    refine sum_cover T (fun b => leftSolutions m b.1 b.2)
      (range k) (layerPairs S) (fun _ b => leftSolutions m b.1 b.2)
      (fun _ => 𝓺^((𝓹-1)*(m+k)+𝓹)) ?_ ?_
    · intro b hb x hx
      obtain ⟨hs,hd⟩ := mem_filter.mp hb
      obtain ⟨h,hh,v,hv,he⟩ := common_line (hn _ (mem_product.mp hs).1) hd
      exact ⟨h,mem_range.mpr hh,mem_biUnion.mpr
        ⟨v,mem_directions.mpr hv,mem_filter.mpr ⟨hs,he⟩⟩,hx⟩
    · exact fun _ hh => layer_bound hm (mem_range.mp hh) S
  rwa [sum_const,smul_eq_mul,card_range] at hc

end
end OddGoldbach.Critical.Wide

end

section

open OddCarrier
variable {baseChar : ℕ} [ctx : OddCarrier.Data baseChar]

open Polynomial Finset Module
open scoped Classical

namespace OddGoldbach.Critical.Wide

noncomputable section

/-!
Weighted second moment on polynomial boxes of characteristic at least
five. The low-rank contribution uses only the projection hypothesis.
-/

variable {m k r : ℕ} {S : Finset (Vec k)} {W : Vec k → ℝ} {C E : ℝ}

def row (S : Finset (Vec k)) (W : Vec k → ℝ) (x : Vec m) : ℝ :=
  ∑ y ∈ S, if ZeroDot x y then W y else 0

def factor (m k : ℕ) : ℝ := (𝓺:ℝ)^(𝓹*m) / (𝓺:ℝ)^(2*(m+k))

theorem factor_nonneg (m k : ℕ) : 0 ≤ factor m k := by unfold factor; positivity

def mass (m : ℕ) (S : Finset (Vec k)) (W : Vec k → ℝ) (w : Twin (m+k)) : ℝ :=
  ∑ b ∈ samples m k S w, W b.1 * W b.2

theorem joint_real (m : ℕ) (y z : Vec k) :
    ((leftSolutions m y z).card : ℝ) = factor m k * (dualSolutions m y z).card := by
  have hp := order_pos_real
  rw [factor,div_mul_eq_mul_div,eq_div_iff (by positivity)]
  exact_mod_cast joint_count m y z

theorem pair_expand (m : ℕ) (S : Finset (Vec k)) (W : Vec k → ℝ) :
    (∑ x : Vec m, row S W x ^ 2) =
      ∑ b ∈ S ×ˢ S, (leftSolutions m b.1 b.2).card * (W b.1 * W b.2) := by
  rw [sum_product]
  unfold row
  simp only [pow_two,mul_sum,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← nsmul_eq_mul,← sum_const,leftSolutions,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  by_cases hz : ZeroDot x z <;> by_cases hy : ZeroDot x y <;> simp [hz,hy,mul_comm]

theorem dual_expand (m : ℕ) (S : Finset (Vec k)) (W : Vec k → ℝ) :
    (∑ x : Vec m, row S W x ^ 2) = factor m k * ∑ w, mass m S W w := by
  rw [pair_expand]
  unfold mass samples
  simp_rw [sum_filter]
  rw [sum_comm (s := (univ : Finset (Twin (m+k)))) (t := S ×ˢ S),mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [joint_real,mul_assoc,← nsmul_eq_mul,← sum_const,dualSolutions,sum_filter]

theorem scale_part (m : ℕ) (S : Finset (Vec k)) (P : Vec k → Vec k → Prop) :
    factor m k * (↑(∑ w, (samplePart m k S P w).card) : ℝ) =
      leftSum m ((S ×ˢ S).filter (fun b => P b.1 b.2)) := by
  rw [swap_part,leftSum,Nat.cast_sum,Nat.cast_sum,mul_sum]
  exact sum_congr rfl fun _ _ => (joint_real _ _ _).symm

theorem mass_low (hm : k ≤ m) (hr : r ≤ k) (hp : Project S W (k-r) r E)
    (he : 0 ≤ E) (hw : ∀ y ∈ S, |W y| ≤ C)
    {w : Twin (m+k)} (hl : rankPair m k w < r) :
    mass m S W w ≤ S.card * E * C := by
  rw [mass,samples,sum_filter,sum_product,sum_comm,mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro z hz
  have hh : (∑ y ∈ S, if MatchPair m k w y z then W y*W z else (0:ℝ)) =
      (∑ y ∈ S, if MatchPair m k w y z then W y else (0:ℝ))*W z := by
    rw [sum_mul]
    exact sum_congr rfl fun y _ => by split <;> simp
  rw [hh]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul (projection_sum hm hr hp hl z) (hw z hz) (abs_nonneg _) he

theorem mass_abs (hw : ∀ y ∈ S, |W y| ≤ C) (m : ℕ) (w : Twin (m+k)) :
    mass m S W w ≤ (samples m k S w).card * C^2 := by
  rw [mass,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro b hb
  obtain ⟨hy,hz⟩ := mem_product.mp (mem_filter.mp hb).1
  apply (le_abs_self _).trans
  rw [abs_mul,sq]
  exact mul_le_mul (hw _ hy) (hw _ hz) (abs_nonneg _) ((abs_nonneg _).trans (hw _ hy))

theorem total_abs (hw : ∀ y ∈ S, |W y| ≤ C) (m : ℕ) (T : Finset (Twin (m+k))) :
    (∑ w ∈ T, mass m S W w) ≤ (↑(∑ w ∈ T, (samples m k S w).card) : ℝ) * C^2 := by
  rw [Nat.cast_sum,sum_mul]
  exact sum_le_sum fun w _ => mass_abs hw m w

theorem total_low (hm : k ≤ m) (hr : r ≤ k) (hr0 : 0 < r)
    (hp : Project S W (k-r) r E) (he : 0 ≤ E) (hc : 0 ≤ C) (hw : ∀ y ∈ S, |W y| ≤ C)
    (T : Finset (Twin (m+k))) (ht : ∀ w ∈ T, rankPair m k w < r) :
    (∑ w ∈ T, mass m S W w) ≤ (𝓺:ℝ)^(4*r+4) * (S.card * E * C) := by
  have hb : T.card ≤ 𝓺^(4*r+4) := by
    refine (count_rankPair hm (show r-1 < k by omega) T
      (fun w h => by have := ht w h; omega)).trans ?_
    exact Nat.pow_le_pow_right order_pos (by omega)
  have h := sum_le_sum (s := T) (fun w h => mass_low hm hr hp he hw (ht w h))
  rw [sum_const,nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity))

theorem total_medium (hm : k ≤ m) (hp : 5 ≤ 𝓹) (hw : ∀ y ∈ S, |W y| ≤ C)
    (T : Finset (Twin (m+k)))
    (ht : ∀ w ∈ T, r ≤ rankPair m k w ∧ rankPair m k w < k) :
    (∑ w ∈ T, mass m S W w) ≤ (k:ℝ) * (𝓺:ℝ)^(2*𝓹*k+4) / (𝓺:ℝ)^r * C^2 := by
  have hq := order_pos_real
  refine (total_abs hw m T).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [le_div_iff₀ (by positivity)]
  exact_mod_cast medium_bound hm hp S T ht

theorem total_full (hm : k ≤ m) (hn : ∀ y ∈ S, y ≠ 0) (hw : ∀ y ∈ S, |W y| ≤ C)
    (T : Finset (Twin (m+k))) (ht : ∀ w ∈ T, rankPair m k w = k) :
    factor m k * (∑ w ∈ T, mass m S W w) ≤
      factor m k * ((𝓹:ℝ)^2 * (𝓺:ℝ)^((𝓹+4)*k) * C^2) +
      (k:ℝ) * (𝓺:ℝ)^((𝓹-1)*(m+k)+𝓹)*C^2 := by
  refine (mul_le_mul_of_nonneg_left (total_abs hw m T) (factor_nonneg m k)).trans ?_
  simp_rw [sample_split,sum_add_distrib,Nat.cast_add]
  rw [add_mul,mul_add]
  apply add_le_add
  · apply mul_le_mul_of_nonneg_left _ (factor_nonneg _ _)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast indep_bound S T ht) (sq_nonneg _)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hsub : (∑ w ∈ T, (samplePart m k S (fun y z => ¬Indep y z) w).card) ≤
      ∑ w, (samplePart m k S (fun y z => ¬Indep y z) w).card :=
    sum_le_sum_of_subset (subset_univ _)
  have he := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hsub) (factor_nonneg m k)
  rw [scale_part] at he
  have hb := Nat.cast_le (α := ℝ) |>.mpr (dependent_bound hm S hn)
  push_cast at hb
  refine he.trans ((le_of_eq ?_).trans hb)
  apply congrArg (Nat.cast : ℕ → ℝ)
  apply congrArg (leftSum m)
  ext b
  simp only [mem_filter]

def estimate (m k r s : ℕ) (C E : ℝ) : ℝ :=
  factor m k * ((𝓺:ℝ)^(4*r+4) * (s * E * C)) +
  (factor m k * ((k:ℝ) * (𝓺:ℝ)^(2*𝓹*k+4) / (𝓺:ℝ)^r * C^2) +
   (factor m k * ((𝓹:ℝ)^2 * (𝓺:ℝ)^((𝓹+4)*k) * C^2) +
    (k:ℝ) * (𝓺:ℝ)^((𝓹-1)*(m+k)+𝓹)*C^2))

theorem estimate_nonneg (m k r s : ℕ) (hc : 0 ≤ C) (he : 0 ≤ E) :
    0 ≤ estimate m k r s C E := by
  unfold estimate factor
  positivity

theorem weighted_square (hm : k ≤ m) (hp : 5 ≤ 𝓹) (hr : r ≤ k) (hr0 : 0 < r)
    (hn : ∀ y ∈ S, y ≠ 0) (ht : Project S W (k-r) r E)
    (he : 0 ≤ E) (hc : 0 ≤ C) (hw : ∀ y ∈ S, |W y| ≤ C) :
    (∑ x : Vec m, row S W x ^ 2) ≤ estimate m k r S.card C E := by
  let A (w : Twin (m+k)) := rankPair m k w < r
  let B (w : Twin (m+k)) := rankPair m k w < k
  let T := univ.filter (fun w => ¬ A w)
  have h₁ := sum_filter_add_sum_filter_not univ A (mass m S W)
  have h₂ := sum_filter_add_sum_filter_not T B (mass m S W)
  have hlow := total_low hm hr hr0 ht he hc hw (univ.filter A)
    (fun _ h => (mem_filter.mp h).2)
  have hmid := total_medium (r := r) hm hp hw (T.filter B) (fun _ h =>
    ⟨le_of_not_gt (mem_filter.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩)
  have hfull := total_full hm hn hw (T.filter (fun w => ¬ B w)) (fun w h =>
    le_antisymm (rankPair_le m k w) (le_of_not_gt (mem_filter.mp h).2))
  rw [dual_expand,← h₁,mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left hlow (factor_nonneg _ _)) ?_
  rw [← h₂,mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_left hmid (factor_nonneg _ _)) hfull

end
end OddGoldbach.Critical.Wide

end
