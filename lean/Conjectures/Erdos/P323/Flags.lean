import Mathlib
/-
Erdős 323. Peilin Liu and OpenAI Dot, adapted for Goldbach and v4.36.0.
https://github.com/peilinliu66-dev/number-theory-notes/tree/4806cba98f15e64781335a06422da12e14761411/Erdos323
Arithmetic Jacobian results by OpenAI Math, with community ports on Goldbach.
https://github.com/openai/math/tree/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI
Count and statement copyright 2025–2026 The Formal Conjectures Authors.
Apache License 2.0, https://www.apache.org/licenses/LICENSE-2.0
Changes include grouping files, expanding local abbreviations, making instances
explicit, updating proofs, and identifying the two counting functions.
-/
-- SieveSpec
section
open Filter
namespace JSP269

def SieveSpec : Prop :=
  ∀ (m k : ℕ), 2 ≤ m → m ≤ k → ∀ η : ℝ, 0 ≤ η → (m = k → 0 < η) →
  ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ P : ℕ in atTop,
  ∃ (B : Fin m → ℕ) (S : Finset (Fin m → ℕ)),
    (∀ i, 0 < B i ∧ B i ≤ P) ∧
    ((P : ℝ) ^ ((m : ℝ) - η) ≤ C * (S.card : ℝ)) ∧
    ∀ x ∈ S, (∀ i, 0 < x i ∧ x i ≤ B i) ∧
    ∀ v : Fin m → ℤ, (∑ i, (x i : ℤ) ^ (k - 1) * v i) = 0 →
      (∀ i, |(v i : ℝ)| ≤ (B i : ℝ) * (P : ℝ) ^ δ) → v = 0

end JSP269
end

-- ShortFlagDet
section
noncomputable section
open Finset Matrix Module
open scoped Classical
namespace JSP269.ShortFlag
variable {m : ℕ}

def rat (z : Fin m → ℤ) : Fin m → ℚ := fun i => z i

def bounded (R : Fin m → ℝ) (v : Fin m → ℚ) : Prop :=
  ∃ z : Fin m → ℤ, rat z = v ∧ ∀ i, |(z i : ℝ)| ≤ R i

theorem square {G : Set (Fin m → ℚ)} {R : Fin m → ℝ} {i : Fin m}
    (hR : ∀ u, 1 ≤ R u) (hG : ∀ v ∈ G, bounded R v)
    (hi : Pi.single i (1 : ℚ) ∉ Submodule.span ℚ G) :
    ∃ (A : Matrix (Fin m) (Fin m) ℤ) (j : Fin m),
      A.det ≠ 0 ∧ (∀ u t, |(A u t : ℝ)| ≤ R u) ∧
      (fun u => A u j) = Pi.single i 1 ∧
      ∀ w : Fin m → ℤ, rat w ∈ Submodule.span ℚ G → A.cramer w j = 0 := by
  let S := {v : Fin m → ℚ | bounded R v}
  let e := Pi.basisFun ℚ (Fin m)
  have he (l : Fin m) : e l ∈ S := by
    refine ⟨Pi.single l 1, ?_, ?_⟩
    · ext u
      simp [e, rat, Pi.single_apply, apply_ite]
    · intro u
      by_cases hu : u = l
      · simpa [Pi.single_apply, hu] using hR l
      · simpa [Pi.single_apply, hu] using le_trans zero_le_one (hR u)
  have spanS : ⊤ ≤ Submodule.span ℚ S := by
    rw [← e.span_eq]
    exact Submodule.span_mono (Set.range_subset_iff.mpr he)
  obtain ⟨T,hT,hsp,hli⟩ := exists_linearIndependent ℚ G
  have hli' : LinearIndepOn ℚ id T := hli
  have hl : LinearIndepOn ℚ id (insert (e i) T) :=
    hli'.insert (by simpa [e,hsp] using hi)
  have ht : insert (e i) T ⊆ S := Set.insert_subset (he i) fun v hv => hG v (hT hv)
  let b' := Basis.extendLe hl ht spanS
  let b := b'.reindex (b'.indexEquiv e)
  have hb : Set.range b ⊆ S := by
    rw [show Set.range b = Set.range b' from Basis.range_reindex _ _]
    exact Basis.extendLe_subset hl ht spanS
  have hb' : insert (e i) T ⊆ Set.range b := by
    rw [show Set.range b = Set.range b' from Basis.range_reindex _ _]
    exact Basis.subset_extendLe hl ht spanS
  choose z hz hr using fun l => show bounded R (b l) from hb (Set.mem_range_self l)
  let A : Matrix (Fin m) (Fin m) ℤ := Matrix.of fun u l => z l u
  let B : Matrix (Fin m) (Fin m) ℚ := e.toMatrix b
  have hB (u t : Fin m) : B u t = b t u := Pi.basisFun_repr ℚ (Fin m) (b t) u
  have cast : A.map (fun x => (x : ℚ)) = B := by
    ext u t
    exact (congrFun (hz t) u).trans (hB u t).symm
  obtain ⟨j,hj⟩ := hb' (Set.mem_insert (e i) T)
  refine ⟨A,j,?_,fun u t => hr t u,?_,?_⟩
  · have hh : (A.det : ℚ) ≠ 0 := by
      rw [Int.cast_det,cast]
      exact (e.isUnit_det b).ne_zero
    exact_mod_cast hh
  · ext u
    have hh := congrFun ((hz j).trans hj) u
    change (A u j : ℚ) = e i u at hh
    rw [show e i = _ from Pi.basisFun_apply _ _ _, Pi.single_apply] at hh
    simp only [Pi.single_apply]
    exact_mod_cast hh
  · intro w hw
    rw [← hsp] at hw
    have vanish : ∀ y ∈ Submodule.span ℚ T, B.cramer y j = 0 := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem v hv =>
        obtain ⟨t,htv⟩ := hb' (Set.mem_insert_of_mem _ hv)
        have htj : t ≠ j := by
          rintro rfl
          have hc : e i ∈ Submodule.span ℚ G :=
            Submodule.subset_span (hT (show e i ∈ T by rwa [← hj,htv]))
          exact hi (by simpa [e] using hc)
        have eq : v = (fun u => B u t) := by ext u; rw [hB,htv]
        rw [eq, cramer_apply]
        exact Matrix.det_updateCol_eq_zero htj
      | zero => simp
      | add a b _ _ ha hb => simp [ha,hb]
      | smul a v _ hv => simp [hv]
    have hh : (A.cramer w j : ℚ) = 0 := by
      rw [cramer_apply, Int.cast_det, Matrix.map_updateCol, cast]
      exact vanish (rat w) hw
    exact_mod_cast hh

theorem det_bound {R : Fin m → ℝ} {A : Matrix (Fin m) (Fin m) ℤ} {i j : Fin m}
    (hR : ∀ u, 1 ≤ R u) (hA : ∀ u t, |(A u t : ℝ)| ≤ R u)
    (hj : (fun u => A u j) = Pi.single i 1) :
    |(A.det : ℝ)| * R i ≤ m.factorial * (∏ u, R u) := by
  have hr (u : Fin m) : 0 ≤ R u := le_trans zero_le_one (hR u)
  have hh (σ : Equiv.Perm (Fin m)) :
      |∏ u, (A (σ u) u : ℝ)| * R i ≤ ∏ u, R u := by
    have hp := prod_le_prod₀ (s := univ.erase j)
      (fun t _ => abs_nonneg (A (σ t) t : ℝ)) (fun t _ => hA (σ t) t)
    have hji : A (σ j) j = if σ j = i then 1 else 0 :=
      (congrFun hj (σ j)).trans (Pi.single_apply _ _ _)
    rw [abs_prod, ← prod_erase_mul univ _ (mem_univ j)]
    rw [← Equiv.prod_comp σ R, ← prod_erase_mul univ (fun t => R (σ t)) (mem_univ j)]
    by_cases hσ : σ j = i
    · rw [hji,ite_eq_left hσ,Int.cast_one,abs_one,mul_one,hσ]
      exact mul_le_mul_of_nonneg_right hp (hr i)
    · rw [hji,ite_eq_right hσ,Int.cast_zero,abs_zero,mul_zero,zero_mul]
      exact mul_nonneg (prod_nonneg fun t _ => hr (σ t)) (hr _)
  rw [Int.cast_det, Matrix.det_apply']
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (hr i)).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin m), ∏ u, R u := by
      refine sum_le_sum fun σ _ => ?_
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;>
        simpa [h] using hh σ
    _ = _ := by simp [Fintype.card_perm]

def change (i : Fin m) (h g : ℕ) (w : Fin m → ℤ) : Fin m → ℤ :=
  fun l => if l = i then h * w l else g * w l

theorem cramer_dvd {A : Matrix (Fin m) (Fin m) ℤ} {i j : Fin m}
    (hj : (fun u => A u j) = Pi.single i 1)
    {h g : ℕ} {w : Fin m → ℤ} (h0 : A.cramer (change i h g w) j = 0)
    (hc : g.Coprime (h * (w i).natAbs)) : g ∣ A.det.natAbs := by
  have eq : change i h g w =
      (g : ℤ) • w + ((h : ℤ) * w i - (g : ℤ) * w i) • (fun u => A u j) := by
    rw [hj]
    ext u
    by_cases hu : u = i <;> simp [change,hu]
  rw [eq, map_add, map_smul, map_smul, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, cramer_apply A (fun u => A u j), updateCol_eq_self] at h0
  have dvd : (g : ℤ) ∣ ((h : ℤ) * w i) * A.det := by
    refine ⟨w i * A.det - A.cramer w j, ?_⟩
    linear_combination h0
  rw [Int.natCast_dvd,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at dvd
  exact hc.dvd_of_dvd_mul_left dvd

theorem transport_bound {G : Set (Fin m → ℚ)} {R : Fin m → ℝ} {i : Fin m}
    (hR : ∀ u, 1 ≤ R u) (hG : ∀ v ∈ G, bounded R v)
    (hi : Pi.single i (1 : ℚ) ∉ Submodule.span ℚ G)
    {h g : ℕ} {w : Fin m → ℤ} (hc : g.Coprime (h * (w i).natAbs))
    (hm : rat (change i h g w) ∈ Submodule.span ℚ G) :
    (g : ℝ) * R i ≤ m.factorial * (∏ u, R u) := by
  obtain ⟨A,j,ha,he,hj,hker⟩ := square hR hG hi
  have dvd := cramer_dvd hj (hker _ hm) hc
  have gle : (g : ℝ) ≤ |(A.det : ℝ)| := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs]
    exact_mod_cast Nat.le_of_dvd (Int.natAbs_pos.mpr ha) dvd
  exact (mul_le_mul_of_nonneg_right gle (le_trans zero_le_one (hR i))).trans
    (det_bound hR he hj)

end JSP269.ShortFlag
end
end

-- ShortFlagAlgebra
section
noncomputable section
open Finset Module
open scoped Classical
namespace JSP269.ShortFlag
variable {m r j : ℕ} {B x y : Fin m → ℕ} {D T U : ℝ} {i : Fin m}

def Bad (r : ℕ) (B : Fin m → ℕ) (D : ℝ) (x : Fin m → ℕ) : Prop :=
  ∃ w : Fin m → ℤ, w ≠ 0 ∧ (∑ i, (x i : ℤ) ^ r * w i) = 0 ∧
    ∀ i, |(w i : ℝ)| ≤ (B i : ℝ) * D

def gen (r : ℕ) (B : Fin m → ℕ) (D : ℝ) (x : Fin m → ℕ) : Set (Fin m → ℚ) :=
  {v | ∃ w : Fin m → ℤ, rat w = v ∧ (∑ i, (x i : ℤ) ^ r * w i) = 0 ∧
    ∀ i, |(w i : ℝ)| ≤ (B i : ℝ) * D}

def flag (r : ℕ) (B : Fin m → ℕ) (D T : ℝ) (x : Fin m → ℕ) (j : ℕ) :=
  Submodule.span ℚ (gen r B (D * (T^r)^j) x)

def stable (r : ℕ) (B : Fin m → ℕ) (D T : ℝ) (x : Fin m → ℕ) (j : ℕ) : Prop :=
  flag r B D T x j = flag r B D T x (j+1)

theorem long_active (i₀ : Fin m) (hx : 0 < x i₀) {w : Fin m → ℤ}
    (hw : w ≠ 0) (he : (∑ i, (x i : ℤ)^r * w i) = 0) :
    ∃ i, i ≠ i₀ ∧ w i ≠ 0 := by
  by_contra! hall
  rw [sum_eq_single_of_mem i₀ (mem_univ i₀) (fun u _ hu => by rw [hall u hu,mul_zero])] at he
  apply hw
  ext i
  by_cases hi : i = i₀
  · subst i
    exact (mul_eq_zero.mp he).resolve_left (by positivity)
  · exact hall i hi

theorem axis_not_mem (hx : 0 < x i) :
    Pi.single i (1 : ℚ) ∉ Submodule.span ℚ (gen r B D x) := by
  have hz : ∀ v ∈ Submodule.span ℚ (gen r B D x), (∑ u, (x u : ℚ)^r * v u) = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w,rfl,he,_⟩ := hv
      unfold rat
      exact_mod_cast he
    | zero => simp
    | add u v _ _ hu hv => simp [mul_add,sum_add_distrib,hu,hv]
    | smul a v _ hv =>
      simp only [Pi.smul_apply,smul_eq_mul,mul_left_comm _ a,← mul_sum,hv,mul_zero]
  intro hi
  have h := hz _ hi
  rw [sum_eq_single_of_mem i (mem_univ i) (fun u _ hu => by simp [hu])] at h
  simp only [Pi.single_eq_same,mul_one] at h
  exact (by positivity : 0 < (x i : ℚ)^r).ne' h

theorem flag_mono (hD : 1 ≤ D) (hT : 1 ≤ T) (r : ℕ) (B x : Fin m → ℕ) :
    Monotone (flag r B D T x) := by
  intro a b hab
  refine Submodule.span_mono ?_
  rintro v ⟨w,hw,he,hb⟩
  refine ⟨w,hw,he,fun u => (hb u).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ hT) hab) (by positivity))
    (by positivity)

theorem some_stable (hD : 1 ≤ D) (hT : 1 ≤ T) (r : ℕ) (B x : Fin m → ℕ) :
    ∃ j : Fin (m+1), stable r B D T x j := by
  by_contra! hall
  have low : ∀ n ≤ m+1, n ≤ finrank ℚ (flag r B D T x n) := by
    intro n hn
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have lt := lt_of_le_of_ne (flag_mono hD hT r B x (Nat.le_succ n))
        (show flag r B D T x n ≠ _ from hall ⟨n,hn⟩)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega))
        (Submodule.finrank_lt_finrank_of_lt lt))
  have hu := (low (m+1) le_rfl).trans (Submodule.finrank_le _)
  simp at hu

def axisMap (i : Fin m) (a b : ℕ) : (Fin m → ℚ) →ₗ[ℚ] (Fin m → ℚ) where
  toFun v l := (if l = i then (a : ℚ) else b) * v l
  map_add' v w := by ext; simp [mul_add]
  map_smul' c v := by ext; simp [mul_left_comm]

theorem axisMap_rat (i : Fin m) (a b : ℕ) (w : Fin m → ℤ) :
    axisMap i a b (rat w) = rat (change i a b w) := by
  ext l
  by_cases h : l = i <;> simp [axisMap,rat,change,h]

theorem kernel_move (r : ℕ) {a b : ℕ}
    (hxy : x i * b = y i * a) (ho : ∀ l, l ≠ i → x l = y l)
    (w : Fin m → ℤ) (he : (∑ l, (x l : ℤ)^r * w l) = 0) :
    (∑ l, (y l : ℤ)^r * change i (a^r) (b^r) w l) = 0 := by
  have h : (x i : ℤ) * b = (y i : ℤ) * a := by exact_mod_cast hxy
  calc
    _ = (b : ℤ)^r * (∑ l, (x l : ℤ)^r * w l) := by
      rw [mul_sum]
      refine sum_congr rfl fun l _ => ?_
      by_cases hl : l = i
      · subst l
        simp only [change,ite_true,Nat.cast_pow]
        rw [← mul_assoc,← mul_pow,← h,mul_pow]
        ring
      · simp [change,hl,ho l hl]; ring
    _ = 0 := by rw [he,mul_zero]

theorem move (r : ℕ) {a b : ℕ} (ha : (a : ℝ) ≤ T) (hb : (b : ℝ) ≤ T)
    (hxy : x i * b = y i * a) (ho : ∀ l, l ≠ i → x l = y l)
    (hs : stable r B D T y j)
    {v : Fin m → ℚ} (hv : v ∈ flag r B D T x j) :
    axisMap i (a^r) (b^r) v ∈ flag r B D T y j := by
  rw [show flag r B D T y j = _ from hs]
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨w,rfl,he,hw⟩ := hv
    rw [axisMap_rat]
    refine Submodule.subset_span ⟨_,rfl,kernel_move r hxy ho w he,fun l => ?_⟩
    have hh (c : ℕ) (hc : (c : ℝ) ≤ T) :
        |((((c^r : ℕ) : ℤ) * w l : ℤ) : ℝ)| ≤
          (B l : ℝ) * (D * (T^r)^(j+1)) := by
      rw [Int.cast_mul,Int.cast_natCast,Nat.cast_pow,abs_mul,abs_of_nonneg (by positivity)]
      calc
        _ ≤ T^r * ((B l : ℝ) * (D * (T^r)^j)) :=
          mul_le_mul (pow_le_pow_left₀ (by positivity) hc _) (hw l) (abs_nonneg _)
            (by have := ha.trans' (Nat.cast_nonneg (α := ℝ) a); positivity)
        _ = _ := by rw [pow_succ]; ring
    by_cases hl : l = i
    · simpa only [change,ite_eq_left hl] using hh a ha
    · simpa only [change,ite_eq_right hl] using hh b hb
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c v _ hv => rw [map_smul]; exact Submodule.smul_mem _ _ hv

theorem move_change (r : ℕ) {a b h g : ℕ} {w : Fin m → ℤ}
    (ha : (a : ℝ) ≤ T) (hb : (b : ℝ) ≤ T)
    (hxy : x i * b = y i * a) (ho : ∀ l, l ≠ i → x l = y l)
    (hs : stable r B D T y j)
    (hv : rat (change i (h^r) (g^r) w) ∈ flag r B D T x j) :
    rat (change i ((a*h)^r) ((b*g)^r) w) ∈ flag r B D T y j := by
  have hm := move r ha hb hxy ho hs hv
  rw [axisMap_rat] at hm
  have eq : change i (a^r) (b^r) (change i (h^r) (g^r) w) =
      change i ((a*h)^r) ((b*g)^r) w := by
    ext u
    by_cases hu : u = i <;> simp [change,hu,mul_pow,mul_assoc]
  rwa [eq] at hm

theorem final_bound (hB : ∀ l, 1 ≤ B l) (hD : 1 ≤ D) (hT : 1 ≤ T)
    {a b : ℕ} {w : Fin m → ℤ} (hx : 0 < x i)
    (hc : b.Coprime a) (hc' : b.Coprime (w i).natAbs)
    (hj : j ≤ m) (hv : rat (change i (a^r) (b^r) w) ∈ flag r B D T x j) :
    (b : ℝ)^r * ((B i : ℝ)*(D*(T^r)^m)) ≤
    (m.factorial : ℝ) * (∏ u, ((B u:ℝ) * (D * (T^r)^m))) := by
  let R := fun l => (B l : ℝ) * (D * (T^r)^m)
  have hR (l) : 1 ≤ R l := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hB l) (one_le_mul_of_one_le_of_one_le hD
      (one_le_pow₀ (one_le_pow₀ hT)))
  have hG : ∀ v ∈ gen r B (D * (T^r)^m) x, bounded R v := by
    rintro v ⟨z,hz,_,hb⟩
    exact ⟨z,hz,hb⟩
  have result := transport_bound hR hG (axis_not_mem hx)
    (((hc.pow_right r).mul_right hc').pow_left r)
    (flag_mono hD hT r B x hj hv)
  rw [Nat.cast_pow] at result
  exact result
end JSP269.ShortFlag
end
end

-- ShortFlagPeel
section
noncomputable section
open Finset Module
open scoped Classical
namespace JSP269.ShortFlag
variable {m r j : ℕ} {B x y : Fin m → ℕ} {D T U : ℝ} {i : Fin m}

variable {C : ℕ} {S : Finset (Fin m → ℕ)} {p : (Fin m → ℕ) → ℕ}

def bone (i : Fin m) (p : (Fin m → ℕ) → ℕ) (x : Fin m → ℕ) :=
  Function.update x i (x i / p x)

theorem bone_self (i : Fin m) (hx : p x ∣ x i) :
    bone i p x i * p x = x i := by
  rw [bone, Function.update_self, Nat.div_mul_cancel hx]

theorem bone_eq (hx : p x ∣ x i) (hy : p y ∣ y i)
    (he : bone i p x = bone i p y) :
    x i * p y = y i * p x ∧ ∀ l, l ≠ i → x l = y l := by
  constructor
  · calc
      _ = bone i p x i * p x * p y := by rw [bone_self i hx]
      _ = bone i p y i * p y * p x := by rw [he]; ring
      _ = _ := by rw [bone_self i hy]
  · intro l hl
    simpa [bone, hl] using congrFun he l

theorem image_bound (hU : 1 < U) (hS : ∀ x ∈ S, ∀ l, 0 < x l ∧ x l ≤ B l)
    (hp : ∀ x ∈ S, p x ∣ x i ∧ U ≤ (p x : ℝ)) :
    ((S.image (bone i p)).card : ℝ) * U ≤ ∏ l, (B l : ℝ) := by
  have up : 0 < U := lt_trans zero_lt_one hU
  let W := Function.update B i ⌊(B i : ℝ) / U⌋₊
  have hsub : S.image (bone i p) ⊆ Fintype.piFinset (fun l => Icc 1 (W l)) := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    rw [Fintype.mem_piFinset]
    intro l
    rw [mem_Icc]
    by_cases hl : l = i
    · subst l
      obtain ⟨hd,hu⟩ := hp x hx
      have eq := bone_self i hd
      constructor
      · have pos : 0 < bone i p x i * p x := eq.symm ▸ (hS x hx i).1
        exact Nat.pos_of_mul_pos_right pos
      · rw [show W i = _ from Function.update_self ..]
        refine Nat.le_floor ((le_div_iff₀ up).mpr ?_)
        calc
          _ ≤ (bone i p x i : ℝ) * (p x : ℝ) :=
            mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg _)
          _ = (x i : ℝ) := by exact_mod_cast eq
          _ ≤ _ := Nat.cast_le.mpr (hS x hx i).2
    · simpa [W,bone,hl] using (show 1 ≤ x l ∧ x l ≤ B l from hS x hx l)
  have hcard : (S.image (bone i p)).card ≤ ∏ l, W l := by
    simpa [Fintype.card_piFinset, Nat.card_Icc] using card_le_card hsub
  calc
    _ ≤ ((∏ l, W l : ℕ) : ℝ) * U := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) up.le
    _ ≤ _ := by
      rw [Nat.cast_prod, ← prod_erase_mul univ _ (mem_univ i),
        ← prod_erase_mul univ (fun u => (B u : ℝ)) (mem_univ i),mul_assoc]
      have eq : ∏ l ∈ univ.erase i, (W l : ℝ) = ∏ l ∈ univ.erase i, (B l : ℝ) := by
        exact prod_congr rfl fun l hl => by simp [W, (mem_erase.mp hl).1]
      rw [eq, show W i = _ from Function.update_self ..]
      exact mul_le_mul_of_nonneg_left
        ((le_div_iff₀ up).mp (Nat.floor_le (by positivity))) (by positivity)

theorem prime_count {A : Finset ℕ} {Z : ℕ} (hU : 1 < U)
    (hZ : 0 < Z) (hC : (Z : ℝ) < U^(C+1))
    (hp : ∀ a ∈ A, a.Prime ∧ a ∣ Z ∧ U ≤ (a : ℝ)) :
    A.card ≤ C := by
  have dvd := prod_primes_dvd (s := A) Z (fun a ha => (hp a ha).1.prime)
    (fun a ha => (hp a ha).2.1)
  by_contra! hc
  apply hC.not_ge
  calc
    _ ≤ U ^ A.card := pow_le_pow_right₀ hU.le hc
    _ = ∏ _a ∈ A, U := (prod_const _).symm
    _ ≤ ∏ a ∈ A, (a : ℝ) := prod_le_prod₀ (fun a _ => le_trans zero_le_one hU.le)
        (fun a ha => (hp a ha).2.2)
    _ ≤ _ := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (Nat.le_of_dvd hZ dvd)

theorem peel (hU : 1 < U) (hS : ∀ x ∈ S, ∀ l, 0 < x l ∧ x l ≤ B l)
    (hp : ∀ x ∈ S, (p x).Prime ∧ p x ∣ x i ∧ U ≤ (p x : ℝ))
    (hbad : ∀ x ∈ S, ∃ Z : ℕ, 0 < Z ∧ (Z : ℝ) < U^(C+1) ∧
      ∀ y ∈ S, bone i p x = bone i p y → p y ∣ Z) :
    (S.card : ℝ) * U ≤ (C : ℝ) * (∏ l, (B l : ℝ)) := by
  have card : S.card ≤ C * (S.image (bone i p)).card := by
    refine card_le_mul_card_image S C ?_
    intro v hv
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
    obtain ⟨Z,hZ,hC,hd⟩ := hbad x hx
    let T := S.filter fun y => bone i p y = bone i p x
    have inj : Set.InjOn p ↑T := by
      intro y hy z hz eq
      obtain ⟨hy',hey⟩ := mem_filter.mp hy
      obtain ⟨hz',hez⟩ := mem_filter.mp hz
      have same := hey.trans hez.symm
      have hd1 := (hp y hy').2.1
      have hd2 := (hp z hz').2.1
      ext l
      by_cases hl : l = i
      · subst l
        exact (bone_self i hd1).symm.trans (by rw [eq,same,bone_self i hd2])
      · exact (bone_eq hd1 hd2 same).2 l hl
    change T.card ≤ C
    rw [← card_image_of_injOn inj]
    apply prime_count hU hZ hC
    intro q hq
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
    obtain ⟨hy',hey⟩ := mem_filter.mp hy
    exact ⟨(hp y hy').1, hd y hy' hey.symm,(hp y hy').2.2⟩
  calc
    _ ≤ ((C * (S.image (bone i p)).card : ℕ) : ℝ) * U :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card) (le_trans zero_le_one hU.le)
    _ ≤ _ := by
      rw [Nat.cast_mul,mul_assoc]
      exact mul_le_mul_of_nonneg_left (image_bound hU hS (fun x hx => (hp x hx).2)) (by positivity)
end JSP269.ShortFlag
end
end

