import Conjectures.Cuts.Refutee5fac875bf3e33f4b59347cb.Part016

section
open Matrix

section
variable {V : Type*} [AddCommGroup V]

def SqTwSat (T : Submodule ℤ V) : Submodule ℤ V := {
  carrier := {x | ∃ d : ℤ, d ≠ 0 ∧ d • x ∈ T}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩, add_mem' := by
    rintro x y ⟨d,hd,hx⟩ ⟨e,he,hy⟩
    refine ⟨d*e,mul_ne_zero hd he,?_⟩
    rw [smul_add, mul_smul, mul_smul, smul_comm d e]
    exact T.add_mem (T.smul_mem e hx) (T.smul_mem d hy)
  smul_mem' := by
    rintro a x ⟨d, hd, hx⟩
    exact ⟨d,hd,by rw [smul_comm]; exact T.smul_mem _ hx⟩ }

theorem SqTwSat_le (T : Submodule ℤ V) : T ≤ SqTwSat T :=
  fun x hx => ⟨1,one_ne_zero,by simpa only [one_smul] using hx⟩

theorem SqTwSat_torsionFree (T : Submodule ℤ V) :
    Module.IsTorsionFree ℤ (V ⧸ SqTwSat T) := by
  apply Module.isTorsionFree_iff_smul_eq_zero.mpr
  intro d x hx
  by_cases hd : d = 0
  · exact Or.inl hd
  right
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective (SqTwSat T) x
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hx
  obtain ⟨e,he,h⟩ := hx
  exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨e*d, mul_ne_zero he hd, by rwa [mul_smul]⟩

theorem SqTwSat_free [Module.Finite ℤ V] (T : Submodule ℤ V) :
    Module.Free ℤ (V ⧸ SqTwSat T) := by
  let _ := SqTwSat_torsionFree T
  infer_instance

end

section
variable {ι κ J : Type*} [Fintype ι]

theorem SqTwRows_le {R : Matrix ι κ ℤ} {T : Submodule ℤ (κ → ℤ)} :
    SqTwRows R ≤ T ↔ ∀ i, R i ∈ T := by
  rw [SqTwRows, Matrix.mulVecLin_transpose, range_vecMulLinear,
    Submodule.span_le]
  exact ⟨fun h i => h (Set.mem_range_self i), by
    rintro h _ ⟨i, rfl⟩
    exact h i⟩



theorem SqTwSat_clear [DecidableEq ι] (R : Matrix ι κ ℤ) (e : ι → κ)
    {x : κ → ℤ} (hx : x ∈ SqTwSat (SqTwRows R)) :
    (R.submatrix id e).det • x ∈ SqTwRows R := by
  obtain ⟨d, hd, hd'⟩ := hx
  obtain ⟨z, hz⟩ := SqTwRows_mem.mp hd'
  let D := R.submatrix id e
  have he : z ᵥ* D = d • (x ∘ e) := by
    funext j
    exact congrFun hz (e j)
  refine SqTwRows_mem.mpr ⟨(x ∘ e) ᵥ* D.adjugate, ?_⟩
  apply smul_right_injective (κ → ℤ) hd
  dsimp only
  rw [← smul_vecMul, ← smul_vecMul, ← he, vecMul_vecMul z D D.adjugate, mul_adjugate,
    vecMul_smul, vecMul_one, smul_vecMul, hz, smul_comm]

variable [Fintype κ]

theorem SqTwSat_kills [DecidableEq ι] {R : Matrix ι κ ℤ} (e : ι → κ)
    {m : ℕ} {u : κ → ℤ} (hk : SqTwKills R m u)
    (hc : Nat.Coprime m (R.submatrix id e).det.natAbs) :
    SqTwSat (SqTwRows R) ≤ (SqTwEval m u).toIntLinearMap.ker := by
  intro x hx
  let d := (R.submatrix id e).det
  have h : IsCoprime (m : ℤ) d :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hc)
  have he : (((d • x ⬝ᵥ u : ℤ) : ZMod m)) = 0 :=
    (SqTwKills_iff.mp hk) (SqTwSat_clear R e hx)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd, smul_dotProduct, smul_eq_mul] at he
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h.dvd_of_dvd_mul_left he)


abbrev SqTwMain (R : Matrix ι κ ℤ) := (κ → ℤ) ⧸ SqTwSat (SqTwRows R)


def SqTwDesc {m : ℕ} {u : κ → ℤ} {S : Submodule ℤ (κ → ℤ)}
    (hk : S ≤ (SqTwEval m u).toIntLinearMap.ker) :
    ((κ → ℤ) ⧸ S) →+ ZMod m :=
  (S.liftQ (SqTwEval m u).toIntLinearMap hk).toAddMonoidHom

theorem SqTwDesc_apply {m : ℕ} {u : κ → ℤ} {S : Submodule ℤ (κ → ℤ)}
    (hk : S ≤ (SqTwEval m u).toIntLinearMap.ker) (x : κ → ℤ) :
    SqTwDesc hk (Submodule.Quotient.mk x) = SqTwEval m u x := rfl

theorem SqTwDesc_surjective {m : ℕ} {u : κ → ℤ} {S : Submodule ℤ (κ → ℤ)}
    (hk : S ≤ (SqTwEval m u).toIntLinearMap.ker)
    (hm : 0 < m) (hp : SqTwPrimitive m u) :
    Function.Surjective (SqTwDesc hk) := by
  intro z
  obtain ⟨x, rfl⟩ := SqTwEval_surjective hm hp z
  exact ⟨Submodule.Quotient.mk x, rfl⟩

theorem SqTwLocal_quotient [DecidableEq κ] {A : Matrix κ κ ℤ}
    {m L : ℕ} {u : κ → ℤ} {S : Submodule ℤ (κ → ℤ)}
    (ha : SqTwLocal A m L u) (hle : SqTwRows A ≤ S)
    (hk : S ≤ (SqTwEval m u).toIntLinearMap.ker) :
    Nat.card ((κ → ℤ) ⧸ S) ∣ A.det.natAbs ∧
    Finite ((κ → ℤ) ⧸ S) ∧ Function.Surjective (SqTwDesc hk) ∧
    SqTwRough L (Nat.card (SqTwDesc hk).ker) := by
  have hd : Nat.card ((κ → ℤ) ⧸ S) ∣ A.det.natAbs := by
    rw [← SqTwQuot_card _ ha.det_ne]
    exact AddSubgroup.index_dvd_of_le (H := (SqTwRows A).toAddSubgroup)
      (K := S.toAddSubgroup) hle
  have hf := SqTwDesc_surjective hk ha.pos ha.primitive
  refine ⟨hd, ?_, hf, ?_⟩
  · have hn := ne_zero_of_dvd_ne_zero (Int.natAbs_ne_zero.mpr ha.det_ne) hd
    exact (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero hn)).2
  · obtain ⟨r, hr, hrough⟩ := ha.order
    rw [← SqTwKernel_card_zmod _ hf, hr, mul_comm m] at hd
    exact SqTwRough_dvd hrough ((mul_dvd_mul_iff_right ha.pos.ne').mp hd)

variable [Fintype J]


def SqTwRelations (R : Matrix ι κ ℤ) (K : Matrix J κ ℤ) :
    Submodule ℤ (κ → ℤ) := SqTwSat (SqTwRows R) ⊔ SqTwRows K

abbrev SqTwReduced (R : Matrix ι κ ℤ) (K : Matrix J κ ℤ) :=
  (κ → ℤ) ⧸ SqTwRelations R K

theorem SqTwRelations_kills [DecidableEq ι] {R : Matrix ι κ ℤ} {K : Matrix J κ ℤ}
    (e : ι → κ) {m : ℕ} {u : κ → ℤ}
    (hr : SqTwKills R m u) (hk : SqTwKills K m u)
    (hc : Nat.Coprime m (R.submatrix id e).det.natAbs) :
    SqTwRelations R K ≤ (SqTwEval m u).toIntLinearMap.ker :=
  sup_le (SqTwSat_kills e hr hc) (SqTwKills_iff.mp hk)


def SqTwReduce (R : Matrix ι κ ℤ) (K : Matrix J κ ℤ) :
    SqTwMain R →ₗ[ℤ] SqTwReduced R K :=
  (SqTwSat (SqTwRows R)).mapQ (SqTwRelations R K) LinearMap.id le_sup_left

omit [Fintype κ] in
theorem SqTwReduce_surjective (R : Matrix ι κ ℤ) (K : Matrix J κ ℤ) :
    Function.Surjective (SqTwReduce R K) := by
  intro y
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

omit [Fintype κ] in
theorem SqTwReduce_ker (R : Matrix ι κ ℤ) (K : Matrix J κ ℤ) :
    (SqTwReduce R K).ker = (SqTwRows K).map (SqTwSat (SqTwRows R)).mkQ := by
  ext x
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [LinearMap.mem_ker]
  change (Submodule.Quotient.mk x : SqTwReduced R K) = 0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero, SqTwRelations, Submodule.mem_sup, Submodule.mem_map]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨b, hb, by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_add,
        (Submodule.Quotient.mk_eq_zero _).mpr ha, zero_add]⟩
  · rintro ⟨b,hb,h⟩
    refine ⟨x - b, ?_, b, hb, sub_add_cancel _ _⟩
    exact (Submodule.Quotient.eq _).mp h.symm

end
end





section
open Matrix

abbrev SqTwSlots (B I K : Type*) := ((B ⊕ I) ⊕ K) ⊕ K

def SqTwE {B I K : Type*} : I ⊕ K → SqTwSlots B I K
  | .inl i => .inl (.inl (.inr i))
  | .inr k => .inr k

def SqTwB {B I K : Type*} : B ⊕ K → SqTwSlots B I K
  | .inl b => .inl (.inl (.inl b))
  | .inr k => .inl (.inr k)



def SqTwR {B I K : Type*} (A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ) :
    Matrix (I ⊕ K) (SqTwSlots B I K) ℤ := A.submatrix SqTwE id

def SqTwShort {B I K : Type*} (A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ) :
    Matrix (B ⊕ K) (SqTwSlots B I K) ℤ := A.submatrix SqTwB id

section
variable {B I K : Type*}

theorem SqTwSplit {T : Sort*} (f : SqTwSlots B I K → T) (P : T → Prop)
    (hR : ∀ i, P (f (SqTwE i))) (hK : ∀ i, P (f (SqTwB i))) :
    ∀ x, P (f x) := by
  rintro (((b | i) | k) | k)
  · exact hK (.inl b)
  · exact hR (.inl i)
  · exact hK (.inr k)
  · exact hR (.inr k)

theorem SqTwSplit_sum [Fintype B] [Fintype I] [Fintype K]
    {T : Type*} [AddCommMonoid T] (f : SqTwSlots B I K → T) :
    ∑ i, f i = (∑ j, f (SqTwE j)) + ∑ j, f (SqTwB j) := by
  simp only [SqTwSlots, Fintype.sum_sum_type, SqTwE, SqTwB]
  ac_rfl

variable [Fintype B] [Fintype I] [Fintype K]
  {A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ}
  {m L : ℕ} {u : SqTwSlots B I K → ℤ}

theorem SqTwRows_split (A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ) :
    SqTwRows A = SqTwRows (SqTwR A) ⊔ SqTwRows (SqTwShort A) := by
  refine le_antisymm (SqTwRows_le.mpr ?_) (sup_le (SqTwRows_le.mpr ?_) (SqTwRows_le.mpr ?_))
  · exact SqTwSplit A (fun x => x ∈ SqTwRows (SqTwR A) ⊔ SqTwRows (SqTwShort A))
      (fun i => (le_sup_left : SqTwRows (SqTwR A) ≤ _ ⊔ SqTwRows (SqTwShort A))
        (SqTwRows_row (SqTwR A) i))
      (fun i => (le_sup_right : SqTwRows (SqTwShort A) ≤ SqTwRows (SqTwR A) ⊔ _)
        (SqTwRows_row (SqTwShort A) i))
  · exact fun i => SqTwRows_row A (SqTwE i)
  · exact fun i => SqTwRows_row A (SqTwB i)

theorem SqTwKills_split (h : SqTwKills A m u) :
    SqTwKills (SqTwR A) m u ∧ SqTwKills (SqTwShort A) m u :=
  ⟨fun i => h (SqTwE i), fun i => h (SqTwB i)⟩

variable [DecidableEq I] [DecidableEq K]

theorem SqTwSplit_kills (h : SqTwKills A m u)
    (hc : Nat.Coprime m ((SqTwR A).submatrix id SqTwE).det.natAbs) :
    SqTwRelations (SqTwR A) (SqTwShort A) ≤ (SqTwEval m u).toIntLinearMap.ker :=
  SqTwRelations_kills SqTwE (SqTwKills_split h).1 (SqTwKills_split h).2 hc

theorem SqTwSplit_reduced [DecidableEq B] (h : SqTwLocal A m L u)
    (hc : Nat.Coprime m ((SqTwR A).submatrix id SqTwE).det.natAbs) :
    let f := SqTwDesc (SqTwSplit_kills h.kills hc)
    Nat.card (SqTwReduced (SqTwR A) (SqTwShort A)) ∣ A.det.natAbs ∧
    Finite (SqTwReduced (SqTwR A) (SqTwShort A)) ∧ Function.Surjective f ∧
    SqTwRough L (Nat.card f.ker) := by
  apply SqTwLocal_quotient h
  rw [SqTwRows_split, SqTwRelations]
  exact sup_le_sup (SqTwSat_le _) le_rfl

variable (T : Matrix B B ℤ) (R : I → B ⊕ I → ℤ)
    (C : Matrix K (B ⊕ I) ℤ) (U V : Matrix K K ℤ)

omit [Fintype B] [Fintype I] [Fintype K] [DecidableEq I] in
theorem SqTwMixed_minor :
    (SqTwR (SqMdTowerMatrix T R C U V)).submatrix id SqTwE =
      fromBlocks (SqMdRight R) 0 0 V := by
  ext i j
  cases i <;> cases j <;> rfl

omit [Fintype B] in
theorem SqTwMixed_coprime (h : Nat.Coprime m (SqMdRight R).det.natAbs)
    (hv : Nat.Coprime m V.det.natAbs) :
    Nat.Coprime m ((SqTwR (SqMdTowerMatrix T R C U V)).submatrix id SqTwE).det.natAbs := by
  rw [SqTwMixed_minor, det_fromBlocks_zero₁₂, Int.natAbs_mul]
  exact h.mul_right hv

theorem SqTwMixed_det [DecidableEq B] :
    (SqMdTowerMatrix T R C U V).det = T.det * (SqMdRight R).det * V.det := by
  simp only [SqMdTowerMatrix, SqTwAdjoin_det, det_one, mul_one]



theorem SqTwMixed_exists [DecidableEq B] {P : Type*} [Fintype P]
    {p : P → ℕ} (hp : ∀ i, (p i).Prime) (hl : ∀ i, p i ≤ L)
    {l : ℕ} {v : B → ℤ} (ha : SqTwLocal T (SqTwProduct p ^ l) L v)
    (hR : (SqMdRight R).det ≠ 0) (hr : SqTwRough L (SqMdRight R).det.natAbs)
    (hV : V.det ≠ 0) (hv : SqTwRough L V.det.natAbs) :
    ∃ (w : I → ℤ) (z : K → ℤ),
      SqTwLocal (SqMdTowerMatrix T R C U V) (SqTwProduct p ^ l) L
        (SqMdTowerEval v w C z) := by
  obtain ⟨w, hw⟩ := SqTwLocal_extend ha (SqMdLeft R) (SqMdRight R) hR hr
    (SqTwProduct_coprime hp hl hr l)
  obtain ⟨z, hz⟩ := SqTwLocal_extend (SqTwLocal_graph hw C)
    (Matrix.of fun i => Sum.elim (fun _ => 0) (U i)) V hV hv
    (SqTwProduct_coprime hp hl hv l)
  exact ⟨w,z,hz⟩

omit [Fintype B] [Fintype I] [Fintype K] [DecidableEq I] in
theorem SqTwMixed_base_row (b : B) :
    SqTwShort (SqMdTowerMatrix T R C U V) (Sum.inl b) =
      SqTwPut K (SqTwPut K (SqTwPut I (T b))) := by
  funext j
  rcases j with (((b | i) | k) | k) <;> rfl

omit [Fintype B] [Fintype I] [Fintype K] [DecidableEq I] in
theorem SqTwMixed_graph_row (k : K) :
    SqTwShort (SqMdTowerMatrix T R C U V) (Sum.inr k) =
      SqTwPut K (Sum.elim (-(C k)) ((1 : Matrix K K ℤ) k)) := by
  funext j
  rcases j with ((bi | i) | i) <;> rfl

omit [Fintype B] [Fintype I] [Fintype K] [DecidableEq I] in
theorem SqTwMixed_Rbase (i : I) :
    SqTwR (SqMdTowerMatrix T R C U V) (Sum.inl i) =
      SqTwPut K (SqTwPut K (R i)) := by
  funext j
  rcases j with (((b | i) | k) | k) <;> rfl

omit [Fintype B] [Fintype I] [Fintype K] [DecidableEq I] in
theorem SqTwMixed_Rmix (k : K) :
    SqTwR (SqMdTowerMatrix T R C U V) (Sum.inr k) =
      Sum.elim (Sum.elim (0 : B ⊕ I → ℤ) (U k)) (V k) := by
  funext j
  rcases j with ((bi | i) | i) <;> rfl

end
end




section
open Finset Matrix
open scoped BigOperators Classical

variable {J I Γ K : Type} [Fintype J] [DecidableEq J] [AddCommGroup Γ]
    {m q M : ℕ} {ρ : J → ℤ} {A : Matrix J J ℤ} {T : SqAnTower}
    {s L : ℝ} {v : J → Γ} {e g : Γ} {f : Γ →+ UnitAddCircle}
    {R : I → J → ℤ} {W : SqAnSpace R →ₗ[ℝ] (Γ →+ ℝ)} {π grade : Γ →+ ℤ}
    {Z : K → J → ℤ} {z : K → ℤ}

lemma sqMDot_int (w a : J → ℤ) : SqAnDot w a = w ⬝ᵥ a := by
  simp [SqAnDot,dotProduct,zsmul_eq_mul]

lemma sqMCode_scalar (hl : SqTrLattice R ((q:ℝ) • T.phase m ρ) v e g W s L π grade M)
    (hm : 0 < m) (w : J → ℤ) (z k : ℤ) :
    (m:ℝ)*SqTrScalarMap W L (SqAnForm v e g w z k) =
      (((q:ℤ)*(w ⬝ᵥ SqMdRep ρ m)+(m:ℤ)*z:ℤ):ℝ) := by
  rw [SqTrScalarMap_form hl.model hl.scalarScale,SqAnDot_scale,mul_add,mul_left_comm _ (q:ℝ),
    T.phase_dot hm,sqMDot_int]
  push_cast
  ring

lemma sqMCodeRel_of_physical (hl : SqTrLattice R ((q:ℝ) • T.phase m ρ) v e g W s L π grade M)
    (h : SqTwKills A m ρ) (hm : 0 < m) (hM : 0 < M)
    (hk : ∀ i, ∃ z : ℤ, π (SqAnForm v e g (A i) z 0) = 0 ∧
      f (SqAnForm v e g (A i) z 0) = 0) :
    sqMCodeRel h q v e g f := by
  intro i
  obtain ⟨z,hz,hf⟩ := hk i
  have he := sqMCode_scalar hl hm (A i) z 0
  rw [hl.scalar_zero hM hz,mul_zero] at he
  exact ⟨z,(sqMCodeMap_zero h q _ _).mpr ⟨SqTwRows_row A i,by exact_mod_cast he.symm⟩,hf⟩

lemma sqMCodeRel_of_rows (hl : SqTrLattice R ((q:ℝ) • T.phase m ρ) v e g W s L π grade M)
    (h : SqTwKills A m ρ) (hm : 0 < m) (hM : 0 < M)
    (hs : ∀ i, (∃ j, A i = R j) ∨ ∃ j, A i = Z j)
    {n : I → ℤ} (hr : SqAnRelations R n q v e)
    (hk : ∀ j, π (SqTrKernelRows v e g Z z j) = 0)
    (hf : ∀ j, f (SqTrKernelRows v e g Z z j) = 0) :
    sqMCodeRel h q v e g f := by
  apply sqMCodeRel_of_physical hl h hm hM
  intro i
  rcases hs i with ⟨j,hj⟩|⟨j,hj⟩
  · have he : SqAnForm v e g (A i) (-(n j * q)) 0 = 0 := by
      rw [SqAnForm,hj,hr j,neg_smul,mul_smul,natCast_zsmul,zero_smul,add_neg_cancel,zero_add]
    exact ⟨_,by rw [he,map_zero],by rw [he,map_zero]⟩
  · rw [hj]
    exact ⟨z j,hk j,hf j⟩

lemma sqMCode_kernel_exists (T : SqAnTower) (hm : 0 < m)
    (h : SqTwKills (Matrix.of Z) m ρ) (q : ℕ) :
    ∃ z : K → ℤ, ∀ i, (z i:ℝ)+SqAnDot (Z i) ((q:ℝ) • T.phase m ρ) = 0 := by
  obtain ⟨n,hn⟩ := T.phase_relations hm ρ Z h
  refine ⟨fun i => -(q:ℤ)*n i,?_⟩
  intro i
  rw [SqAnDot_scale,hn]
  push_cast
  ring

lemma sqMCode_rows_cover {B I K : Type}
    (A : Matrix (SqTwSlots B I K) (SqTwSlots B I K) ℤ) :
    ∀ i, (∃ j, A i = SqTwR A j) ∨ ∃ j, A i = SqTwShort A j :=
  SqTwSplit A (fun x => (∃ j, x = SqTwR A j) ∨ ∃ j, x = SqTwShort A j)
    (fun j => Or.inl ⟨j,rfl⟩) (fun j => Or.inr ⟨j,rfl⟩)

end




section
open Finset
open scoped BigOperators Classical

variable {W Ω A Z : Type} [Fintype W] [DecidableEq W] [Fintype Ω] [Nonempty Ω]
  [Fintype A] {K n : ℕ} {N : ℕ → ℕ} {u : ℝ}

lemma sqMDistinctProb (f : Ω → Z) (hu : 0 ≤ u)
    (h : ∀ z, SqAnProb (fun x => f x = z) ≤ u) :
    SqAnProb (fun s : W → Ω => ¬Function.Injective (f ∘ s)) ≤ (Fintype.card W:ℝ)^2*u := by
  let P (p : W × W) (s : W → Ω) := p.1 ≠ p.2 ∧ f (s p.1) = f (s p.2)
  have he (s : W → Ω) (hs : ¬Function.Injective (f ∘ s)) : ∃ p, P p s := by
    unfold Function.Injective at hs
    push Not at hs
    obtain ⟨i,j,hij,hi⟩ := hs
    exact ⟨(i,j),hi,hij⟩
  rw [pow_two,←Nat.cast_mul,←Fintype.card_prod]
  refine (SqAnProb_mono he).trans (SqAnProb_union_le P ?_)
  rintro ⟨i,j⟩
  by_cases hij : i = j
  · simpa [SqAnProb,P,SqAnInd,hij] using hu
  rw [SqAnProb,SqMdReplace i]
  change i ≠ j at hij
  simp only [P,Function.update_self,Function.update_of_ne hij.symm]
  refine expect_le univ_nonempty (fun s _ => le_trans ?_ (h (f (s j))))
  exact expect_le_expect fun v _ => SqAnInd_mono And.right

lemma sqMOneDigit {n d : ℕ} (f : Fin n → Z) (hf : Function.Injective f)
    (hd : 0 < d) (hn : d ≤ n) (z : Z) :
    SqAnProb (fun i => f i = z) ≤ 1/(d:ℝ) := by
  rw [SqAnProb_card,Fintype.card_fin]
  have hc : (univ.filter fun i => f i = z).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    exact hf ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hc) (Nat.cast_nonneg _)).trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hn))

lemma sqMSampleAtom [Nonempty A] (f : sqMSample A K N → Z) (hn : 0 < n) (hN : ∀ i ≤ K, n ≤ N i)
    (he : ∀ i ≤ K, ∀ a : sqMBackground A K N,
      Function.Injective (fun y => f (sqMAt A K N i (a,y)))) (z : Z) :
    SqAnProb (fun x => f x = z) ≤ 1/(n:ℝ) := by
  let : ∀ i : Fin (K+1), Nonempty (Fin (N i.val)) :=
    fun i => ⟨⟨0,hn.trans_le (hN _ (Nat.le_of_lt_succ i.isLt))⟩⟩
  rw [SqAnProb,sqMSampleAverage (fun i hi => hn.trans_le (hN i hi))]
  refine expect_le (by simp) ?_
  intro i hi
  have hh := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [SqMdExpectProd]
  exact expect_le univ_nonempty (fun a _ => sqMOneDigit _ (he i hh a) hn (hN i hh) z)

theorem sqMSample_distinct [Nonempty A] (f : sqMSample A K N → Z)
    (hn : 0 < n) (hN : ∀ i ≤ K, n ≤ N i)
    (he : ∀ i ≤ K, ∀ a : sqMBackground A K N,
      Function.Injective (fun y => f (sqMAt A K N i (a,y)))) :
    SqAnProb (fun s : W → sqMSample A K N => ¬Function.Injective (f ∘ s)) ≤
      (Fintype.card W:ℝ)^2*(1/(n:ℝ)) := by
  let : ∀ i : Fin (K+1), Nonempty (Fin (N i.val)) :=
    fun i => ⟨⟨0,hn.trans_le (hN _ (Nat.le_of_lt_succ i.isLt))⟩⟩
  exact sqMDistinctProb _ (by positivity) (sqMSampleAtom f hn hN he)

end




section
open Finset
open scoped BigOperators Classical

variable {W A : Type} {T : SqAnTower} {G j k q B : ℕ}

def sqMLayerMod (T : SqAnTower) (G j : ℕ) := G^(T.J-j)

def sqMPhysical (T : SqAnTower) (G j : ℕ) (ρ : A → ℤ) (w : T.Sample A q B j) : ℤ :=
  ((G^j:ℕ):ℤ)*T.localStep j w.2*T.localLabel j (sqMLayerMod T G j) ρ w.2 w

lemma sqMLayerMod_mul (G : ℕ) (hj : j ≤ T.J) :
    G^j*sqMLayerMod T G j = G^T.J := by
  rw [sqMLayerMod,←pow_add,Nat.add_sub_of_le hj]

lemma sqMLayerMod_pos (hG : 0 < G) (T : SqAnTower) (j : ℕ) :
    0 < sqMLayerMod T G j := pow_pos hG _

lemma sqMPhysical_pos (hG : 0 < G) (hj : j < T.J) (ht : 2 ≤ T.t) (hF : 2 ≤ T.F)
    (hq : q ≤ T.t) (hB : B ≤ T.t) (ρ : A → ℤ) (w : T.Sample A q B j) :
    0 < sqMPhysical T G j ρ w := by
  have he := T.localLabel_pos hj (sqMLayerMod_pos hG T j) ht hF hq hB ρ w.2 w
  have hQ : 0 < T.localStep j w.2 := T.Q_pos _
  unfold sqMPhysical
  positivity

lemma sqMPhysical_eval (hj : j < T.J) (G : ℕ) (ρ : A → ℤ) (w : T.Sample A q B j) :
    sqMPhysical T G j ρ w =
      ((G^T.J:ℕ):ℤ) * ((T.R (T.index j w.2):ℤ) + (T.localStep j w.2:ℤ)*(w.1.2 w.2).val) +
      ((G^j:ℕ):ℤ)*T.Q T.V*SqMdEval (SqMdRep ρ (sqMLayerMod T G j)) w.1.1 := by
  rw [sqMPhysical,mul_assoc,T.localLabel_mul hj,←sqMLayerMod_mul G hj.le,Nat.cast_mul]
  ring

lemma sqMPhysical_digits (hG : 0 < G) (hj : j < T.J) (ρ : A → ℤ)
    (i : ℕ) (hi : i ≤ T.K)
    (a : sqMBackground (Fin q → SqMdDraw A B) T.K (T.N j)) :
    Function.Injective (fun y => sqMPhysical T G j ρ (sqMAt _ T.K (T.N j) i (a,y))) := by
  let l : Fin T.L := ⟨i,Nat.lt_succ_of_le hi⟩
  let f (z : Fin (T.N j i)) := sqMAt (Fin q → SqMdDraw A B) T.K (T.N j) i (a,z)
  have he (z : Fin (T.N j i)) :
      sqMPhysical T G j ρ (f z) =
        ((G^T.J:ℕ):ℤ) * ((T.R (T.index j l):ℤ)+(T.localStep j l:ℤ)*z.val) +
        ((G^j:ℕ):ℤ)*T.Q T.V*SqMdEval (SqMdRep ρ (sqMLayerMod T G j)) a.1 := by
    have hl : (f z).2 = l := Fin.ext (sqMAtLevel hi _)
    have hv : (f z).1.1 = a.1 ∧ (f z).1.2 l = z := sqMAtValue l (a,z)
    rw [sqMPhysical_eval hj,hl,hv.1,hv.2]
  intro y z h
  change sqMPhysical T G j ρ (f y) = sqMPhysical T G j ρ (f z) at h
  rw [he,he,add_left_inj,mul_right_inj' (by positivity),add_right_inj] at h
  have hn : 0 < T.localStep j l := T.Q_pos _
  rw [mul_right_inj' (by positivity),Int.natCast_inj] at h
  exact Fin.ext h

theorem sqMPhysical_distinct [Fintype W] [DecidableEq W] [Fintype A] [Nonempty A] [NeZero B]
    (hG : 0 < G) (hj : j < T.J) (ht : 0 < T.t) (hF : 15 ≤ T.F) (ρ : A → ℤ) :
    SqAnProb (fun s : W → T.Sample A q B j => ¬Function.Injective (sqMPhysical T G j ρ ∘ s)) ≤
      (Fintype.card W:ℝ)^2*(1/(T.t:ℝ)^30) := by
  rw [← Nat.cast_pow T.t 30]
  refine sqMSample_distinct (W:=W) (n:=T.t^30) (sqMPhysical (q:=q) (B:=B) T G j ρ) (by positivity) ?_
    (sqMPhysical_digits hG hj ρ)
  intro i hi
  have hv := (T.level_lt j hi).trans_le (SqAnTower.end_le hj)
  have hh := SqAnTower.exponent_ge hv
  have hn := SqMdStart_one (T.Q_pos T.V) (T.Q_dvd hv.le)
  exact (Nat.pow_le_pow_right ht (show 30 ≤ T.exponent (T.level j i) by omega)).trans
    ((Nat.le_mul_of_pos_left _ hn).trans (Nat.le_succ _))

end





section
open Finset
open scoped BigOperators Classical

section

variable {W Ω K : Type*} {p P y : ℕ} {level : Ω → K} {L : K → Ω → ℤ}
  {d : K → K → ℕ} {j : K} {Z : Finset K} {X : W → Ω} {S : Finset W}

lemma SqMdFrequent_mono {M N : Ω → Prop} (h : SqMdFrequent M X S)
    (hi : ∀ i ∈ S, M (X i) → N (X i)) : SqMdFrequent N X S := by
  refine le_trans h (Nat.cast_le.mpr (card_le_card ?_))
  intro i hi'
  obtain ⟨his,hw⟩ := mem_filter.mp hi'
  exact mem_filter.mpr ⟨his,hi i his hw⟩

lemma SqMdFrequent_dvd (h : SqMdFrequent (SqMdMask level L d j Z P y) X S)
    (hp : p ∣ P) : SqMdFrequent (SqMdMask level L d j Z p y) X S :=
  SqMdFrequent_mono h (fun _ _ hi => ⟨hi.1,(Int.natCast_dvd_natCast.mpr hp).trans hi.2⟩)

lemma SqMdFilter_tally (X : W → Ω) (S : Finset W) (M : Ω → Prop) (Z : Finset K)
    (level : Ω → K) (U : K → Finset W)
    (hu : ∀ l ∈ Z, U l ⊆ S)
    (hl : ∀ l ∈ Z, ∀ i ∈ U l, level (X i) = l)
    (hm : ∀ l ∈ Z, ∀ i ∈ U l, M (X i)) :
    ∑ l ∈ Z, (U l).card ≤ (S.filter fun i => M (X i)).card := by
  let T := S.filter fun i => M (X i)
  have hc (l : K) (hh : l ∈ Z) : U l ⊆ T.filter fun i => level (X i) = l :=
    fun i hi => mem_filter.mpr ⟨mem_filter.mpr ⟨hu l hh hi,hm l hh i hi⟩,hl l hh i hi⟩
  have hh := sum_le_sum (s := Z) (fun l h => card_le_card (hc l h))
  rw [sum_card_fiberwise_eq_card_filter T Z (fun i => level (X i))] at hh
  exact hh.trans (card_le_card (filter_subset _ _))




theorem SqMdFrequent_of_classes (U : K → Finset W) (Y : K → W → ℕ)
    (hu : ∀ l ∈ Z, U l ⊆ S)
    (hl : ∀ l ∈ Z, ∀ i ∈ U l, level (X i) = l)
    (hy : ∀ l ∈ Z, ∀ i ∈ U l, L l (X i) = (Y l i:ℤ))
    (ht : 8*S.card ≤ 100 * ∑ l ∈ Z, (U l).card)
    (he : ∀ l ∈ Z, 20*(SqCgFail (U l) fun i => d j l*Y l i ≡ y [MOD P]).card ≤ (U l).card) :
    SqMdFrequent (SqMdMask level L d j Z P y) X S := by
  let R (l : K) (i : W) := d j l*Y l i ≡ y [MOD P]
  let T (l : K) := (U l).filter (R l)
  have ha (l : K) (h : l ∈ Z) : 19*(U l).card ≤ 20*(T l).card := by
    have aux (P : W → Prop) [DecidablePred P] :
        ((U l).filter P).card + (SqCgFail (U l) P).card = (U l).card := by
      have he : SqCgFail (U l) P = (U l).filter (fun i => ¬ P i) := by
        ext i
        rw [SqCgFail_mem,mem_filter]
      rw [he]
      exact card_filter_add_card_filter_not _
    have hh : (T l).card + (SqCgFail (U l) (R l)).card = (U l).card := aux (R l)
    have hb : 20*(SqCgFail (U l) (R l)).card ≤ (U l).card := he l h
    omega
  have hb := sum_le_sum ha
  rw [← mul_sum, ← mul_sum] at hb
  have hc : ∑ l ∈ Z, (T l).card ≤
      (S.filter fun i => SqMdMask level L d j Z P y (X i)).card := by
    refine SqMdFilter_tally X S _ Z level T
      (fun l h => (filter_subset _ _).trans (hu l h))
      (fun l h i hi => hl l h i (mem_filter.mp hi).1) ?_
    intro l h i hi
    obtain ⟨his,he'⟩ := mem_filter.mp hi
    have hz := hl l h i his
    have hn : L (level (X i)) (X i) = (Y l i:ℤ) := by rw [hz,hy l h i his]
    rw [SqMdMask_natural hn,hz]
    exact ⟨h,he'⟩
  unfold SqMdFrequent
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 100)]
  exact_mod_cast (show 7*S.card ≤
    (S.filter fun i => SqMdMask level L d j Z P y (X i)).card * 100 by omega)

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {W I A : Type*} [Fintype I] [Fintype A] {B : ℕ} {u : ℝ} {S : Finset W}

lemma SqMdDigit_real (d : Fin B × Fin B) : |(SqMdEps d:ℝ)| ≤ B := by
  exact_mod_cast SqMdEps_abs d

lemma SqMdWord_energy (w : I → SqMdDraw A B) (ψ : A → ℝ) :
    (SqMdEval ψ w)^2 ≤ ((Fintype.card I:ℝ)*B)^2 *
      ∑ a, SqMdInd (SqMdHit a w) * (ψ a)^2 := by
  let Z := ∑ a, SqMdInd (SqMdHit a w) * (ψ a)^2
  have hh (i : I) : (ψ (w i).1)^2 ≤ Z := by
    have hm : SqMdHit (w i).1 w := ⟨i,rfl⟩
    exact le_trans (le_of_eq (by rw [SqMdInd_one hm, one_mul]))
      (single_le_sum (s := univ) (f := fun a => SqMdInd (SqMdHit a w) * (ψ a)^2)
        (fun _ _ => mul_nonneg (SqMdInd_nonneg _) (sq_nonneg _)) (mem_univ (w i).1))
  have hi (i : I) : (SqMdEps (w i).2 • ψ (w i).1)^2 ≤ (B:ℝ)^2*Z := by
    rw [zsmul_eq_mul, mul_pow]
    have hb := pow_le_pow_left₀ (abs_nonneg _) (SqMdDigit_real (w i).2) 2
    rw [sq_abs] at hb
    exact mul_le_mul hb (hh i) (sq_nonneg _) (sq_nonneg _)
  unfold SqMdEval
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [card_univ]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s := univ) (fun i _ => hi i))
    (Nat.cast_nonneg _)).trans ?_
  rw [sum_const, nsmul_eq_mul, card_univ]
  change _ ≤ _ * Z
  exact le_of_eq (by ring)

omit [Fintype I] in
lemma SqMdMeeting_swap (S : Finset W) (hit : A → W → Prop) (ψ : A → ℝ) :
    (∑ i ∈ S, ∑ a, SqMdInd (hit a i) * (ψ a)^2) =
      ∑ a, ((S.filter (hit a)).card:ℝ) * (ψ a)^2 := by
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul]
  change (∑ i ∈ S, SqAnInd (hit a i)) * (ψ a)^2 = _
  rw [SqAnSum_ind]

theorem SqMdMeeting_energy (w : W → I → SqMdDraw A B)
    (hu : ∀ a, ((S.filter fun i => SqMdHit a (w i)).card:ℝ) ≤ u)
    (ψ : A → ℝ) :
    (∑ i ∈ S, (SqMdEval ψ (w i))^2) ≤
      ((Fintype.card I:ℝ)*B)^2 * (∑ a, (ψ a)^2) * u := by
  refine (sum_le_sum (s := S) (fun i _ => SqMdWord_energy (w i) ψ)).trans ?_
  rw [← mul_sum, SqMdMeeting_swap S (fun a i => SqMdHit a (w i)), mul_assoc, sum_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun a _ => ?_) (sq_nonneg _)
  rw [mul_comm _ u]
  exact mul_le_mul_of_nonneg_right (hu a) (sq_nonneg _)

theorem SqMdMeeting_difference (w : W → I → SqMdDraw A B)
    (hu : ∀ a, ((S.filter fun i => SqMdHit a (w i)).card:ℝ) ≤ u)
    (ψ ψ' : A → ℝ) :
    (∑ i ∈ S, (SqMdEval ψ (w i) - SqMdEval ψ' (w i))^2) ≤
      ((Fintype.card I:ℝ)*B)^2 * (∑ a, (ψ a - ψ' a)^2) * u := by
  have he (v : I → SqMdDraw A B) : SqMdEval (ψ - ψ') v = SqMdEval ψ v - SqMdEval ψ' v := by
    simp only [SqMdEval, Pi.sub_apply, smul_sub, sum_sub_distrib]
  simpa only [he, Pi.sub_apply] using SqMdMeeting_energy w hu (ψ - ψ')

lemma SqMdCoeff_difference {ψ ψ' : A → ℝ} (h : (∑ a, (ψ a)^2) ≤ u)
    (h' : (∑ a, (ψ' a)^2) ≤ u) : (∑ a, (ψ a - ψ' a)^2) ≤ 4*u := by
  have hh (a : A) : (ψ a - ψ' a)^2 ≤ 2*((ψ a)^2+(ψ' a)^2) := by
    linarith [sq_nonneg (ψ a + ψ' a)]
  refine (sum_le_sum (s := univ) (fun a _ => hh a)).trans ?_
  rw [← mul_sum, sum_add_distrib]
  linarith

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {P : SqTrLaw} {g : P.ι → UnitAddCircle} {K : ℕ}

theorem SqMdSeparated_pair {Z : Type} (h : sqMFlat P g K) (hg : 1/2 ≤ P.prob P.good)
    (code : P.ι → Z) (D : Finset Z) (hc : ∀ x ∈ P.good, code x ∈ D)
    (hk : 8*D.card+1 ≤ K) :
    ∃ x ∈ P.good, ∃ y ∈ P.good, code x = code y ∧
      1 < 128*(D.card:ℝ)*‖g x - g y‖ := by
  by_contra! hsmall
  let T (a : Z) := P.good.filter fun x => code x = a
  let M := 8*D.card+1
  have ht (x : P.ι) (hx : x ∈ P.good) : ∃ a ∈ D, x ∈ T a :=
    ⟨code x,hc x hx,mem_filter.mpr ⟨hx,rfl⟩⟩
  have hu (a : Z) (_ : a ∈ D) : P.prob (T a) * (M:ℝ) ≤ 4 := by
    by_cases hn : (T a).Nonempty
    · obtain ⟨y,hy⟩ := hn
      obtain ⟨hy₁,hy₂⟩ := mem_filter.mp hy
      refine sqMArcBound h (g y) hk ((filter_subset _ _).trans P.subset) ?_
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_filter.mp hx
      have hh := hsmall x hx₁ y hy₁ (hx₂.trans hy₂.symm)
      rw [show M-1 = 8*D.card by unfold M; omega]
      push_cast
      linarith
    simp [not_nonempty_iff_eq_empty.mp hn, SqTrLaw.prob]
  have hh := sqMUnionMass D T ht hu hg
  unfold M at hh
  omega

end

section

variable {W : Type*} {S : Finset W} {E : ℝ} {a b : UnitAddCircle}

lemma SqMdReal_norm (x : ℝ) : ‖(x : UnitAddCircle)‖ ≤ |x| := by
  rcases le_total |x| (1/2) with hx | hx
  · exact (SqMdShort hx).le
  · exact (SqMdHalf _).trans hx

lemma SqMdDist_row (a b u : UnitAddCircle) (x y : ℝ) :
    ‖a-b‖ ≤ ‖u+a+(x:UnitAddCircle)‖ + ‖u+b+(y:UnitAddCircle)‖ + |x-y| := by
  have he : a-b = (u+a+(x:UnitAddCircle) - (u+b+(y:UnitAddCircle))) -
      ((x-y:ℝ):UnitAddCircle) := by
    rw [AddCircle.coe_sub]
    abel
  conv_lhs => rw [he]
  exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) (SqMdReal_norm _))

lemma SqMdDist_sum (u v : W → UnitAddCircle) (f g : W → ℝ)
    (hu : ∀ i ∈ S, u i = v i)
    (ha : (∑ i ∈ S, ‖u i + a + (f i:UnitAddCircle)‖) ≤ E)
    (hb : (∑ i ∈ S, ‖v i + b + (g i:UnitAddCircle)‖) ≤ E) :
    S.card * ‖a-b‖ ≤ 2*E + ∑ i ∈ S, |f i-g i| := by
  have hh (i : W) (hi : i ∈ S) : ‖a-b‖ ≤
      ‖u i + a + (f i:UnitAddCircle)‖ + ‖v i + b + (g i:UnitAddCircle)‖ + |f i-g i| := by
    rw [hu i hi]
    exact SqMdDist_row a b (v i) (f i) (g i)
  have he := sum_le_sum hh
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at he
  linarith

lemma SqMdDist_energy {V r : ℝ} (f g : W → ℝ)
    (hr : 0 ≤ r) (hn : S.Nonempty)
    (h : S.card * ‖a-b‖ ≤ 2*E + ∑ i ∈ S, |f i-g i|)
    (h₁ : 4*r*E ≤ S.card)
    (h₂ : (∑ i ∈ S, (f i-g i)^2) ≤ V)
    (h₃ : 4*r^2*V ≤ S.card) : r * ‖a-b‖ ≤ 1 := by
  let Y := ∑ i ∈ S, |f i-g i|
  have hy : Y^2 ≤ S.card*V := by
    refine sq_sum_le_card_mul_sum_sq.trans ?_
    simp only [sq_abs]
    exact mul_le_mul_of_nonneg_left h₂ (by positivity)
  have hm : 2*r*Y ≤ S.card := by
    have hh := mul_le_mul_of_nonneg_left hy (show 0 ≤ 4*r^2 by positivity)
    have ht := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) S.card)
    apply le_of_sq_le_sq _ (by positivity)
    linarith
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < S.card by exact_mod_cast hn.card_pos)
  change S.card*‖a-b‖ ≤ 2*E+Y at h
  linarith [mul_le_mul_of_nonneg_left h hr]

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {P : SqTrLaw} {g τ : P.ι → UnitAddCircle} {K : ℕ}
  {W I A : Type*} [Fintype I] [Fintype A] {B : ℕ} {S T : Finset W}
  {ε V u r E : ℝ} {w : W → I → SqMdDraw A B}
  {ψ : P.ι → A → ℝ} {χ : P.ι → W → UnitAddCircle}


def SqMdApprox (P : SqTrLaw) (g : P.ι → UnitAddCircle) (χ : P.ι → W → UnitAddCircle)
    (ψ : P.ι → A → ℝ) (w : W → I → SqMdDraw A B) (S : Finset W) (E : ℝ) : Prop :=
  ∀ x ∈ P.good, (∑ i ∈ S, ‖χ x i + g x + ((SqMdEval (ψ x) (w i):ℝ):UnitAddCircle)‖) ≤ E

omit [Fintype A] in
lemma SqMdApprox_subset (h : SqMdApprox P g χ ψ w S E) (ht : T ⊆ S) :
    SqMdApprox P g χ ψ w T E :=
  fun x hx => (sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => norm_nonneg _)).trans (h x hx)

omit [Fintype A] in
lemma SqMdApprox_grade (h : SqMdApprox P τ χ ψ w S E)
    (hg : ∀ x ∈ P.good, ‖g x - τ x‖ ≤ ε) (he : E+S.card*ε ≤ r) :
    SqMdApprox P g χ ψ w S r := by
  intro x hx
  have hh (i : W) :
      ‖χ x i + g x + ((SqMdEval (ψ x) (w i):ℝ):UnitAddCircle)‖ ≤
      ‖χ x i + τ x + ((SqMdEval (ψ x) (w i):ℝ):UnitAddCircle)‖ + ε := by
    refine le_trans ?_ (add_le_add le_rfl (hg x hx))
    refine le_trans ?_ (norm_add_le _ _)
    exact le_of_eq (congrArg norm (by abel))
  refine (sum_le_sum (s := S) (fun i _ => hh i)).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact (add_le_add_left (h x hx) _).trans he


def SqMdCodeBudget (N q B K M : ℕ) (u V E : ℝ) : Prop :=
  8*M+1 ≤ K ∧ 512*(M:ℝ)*E ≤ N ∧
  262144*(M:ℝ)^2*((q:ℝ)*B)^2*V*u ≤ N

omit [Fintype A] in
lemma SqMdCodeBudget_more {n m q b k a : ℕ} (h : SqMdCodeBudget n q b k a u V E)
    (hn : n ≤ m) : SqMdCodeBudget m q b k a u V E :=
  ⟨h.1,h.2.1.trans (Nat.cast_le.mpr hn),h.2.2.trans (Nat.cast_le.mpr hn)⟩



theorem SqMdNoCode {Z : Type} (h : sqMFlat P g K) (hg : 1/2 ≤ P.prob P.good)
    (code : P.ι → Z) (D : Finset Z) (hc : ∀ x ∈ P.good, code x ∈ D)
    (hn : S.Nonempty) (hu : 0 ≤ u)
    (hm : ∀ a, ((S.filter fun i => SqMdHit a (w i)).card:ℝ) ≤ u)
    (hv : ∀ x ∈ P.good, (∑ a, (ψ x a)^2) ≤ V)
    (ha : SqMdApprox P g χ ψ w S E)
    (he : ∀ x ∈ P.good, ∀ y ∈ P.good, code x = code y → ∀ i ∈ S, χ x i = χ y i)
    (hb : SqMdCodeBudget S.card (Fintype.card I) B K D.card u V E) : False := by
  obtain ⟨x,hx,y,hy,hxy,hd⟩ := SqMdSeparated_pair h hg code D hc hb.1
  have hh := SqMdDist_sum (χ x) (χ y)
    (fun i => SqMdEval (ψ x) (w i)) (fun i => SqMdEval (ψ y) (w i))
    (he x hx y hy hxy) (ha x hx) (ha y hy)
  have hc' := SqMdCoeff_difference (hv x hx) (hv y hy)
  have hm' := (SqMdMeeting_difference w hm (ψ x) (ψ y)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc' (sq_nonneg _)) hu)
  exact hd.not_ge (SqMdDist_energy _ _ (by positivity) hn hh
    (by linarith [hb.2.1]) hm' (by linarith [hb.2.2]))

end
end




section
open Filter Finset

section

variable {t M q B : ℕ} {D H a l b c : ℝ}

noncomputable def SqMdCoeffPrice (t : ℕ) := (t:ℝ)^(-(96/100:ℝ))
noncomputable def SqMdAnglePrice (t : ℕ) := (t:ℝ)^(1/100:ℝ)

lemma SqMdRaw_energy (ht : 0 < t) (hm : 0 < M) (l : ℝ) :
    262144*(M:ℝ)^2*((q:ℝ)*B)^2*SqMdCoeffPrice t *
      (H*(t:ℝ)^l*SqMdMeetingBound t q D M) =
    (262144*H)*(Real.log t)^4*((M:ℝ)^2*((q:ℝ)*B)^2*SqMdCoeffPrice t*(t:ℝ)^l) +
    (4194304*D*H)*(Real.log t)^2*((M:ℝ)*((q:ℝ)*B)^2*SqMdCoeffPrice t*(t:ℝ)^l*
      (t:ℝ)^(9/10:ℝ)*q) := by
  unfold SqMdMeetingBound
  field_simp
  ring

lemma SqMdEnergy_powers (ht : 0 < t) (a l : ℝ) :
    ((t:ℝ)^a)^2 * ((t:ℝ)^(1/1000:ℝ)*(t:ℝ)^(1/1000:ℝ))^2 *
        SqMdCoeffPrice t * (t:ℝ)^l = (t:ℝ)^(2*a + l - 956/1000) ∧
    (t:ℝ)^a * ((t:ℝ)^(1/1000:ℝ)*(t:ℝ)^(1/1000:ℝ))^2 *
        SqMdCoeffPrice t * (t:ℝ)^l * (t:ℝ)^(9/10:ℝ) * (t:ℝ)^(1/1000:ℝ) =
        (t:ℝ)^(a + l - 55/1000) := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  unfold SqMdCoeffPrice
  simp only [pow_two, ← Real.rpow_add ht']
  constructor <;> exact congrArg (fun z : ℝ => (t:ℝ)^z) (by ring)

lemma SqMdCode_energy (ht : 0 < t) (hd : 0 ≤ D) (hh : 0 ≤ H) (hm : 0 < M)
    (hu : (M:ℝ) ≤ (t:ℝ)^a) (hq : (q:ℝ) ≤ (t:ℝ)^(1/1000:ℝ))
    (hB : (B:ℝ) ≤ (t:ℝ)^(1/1000:ℝ)) (l : ℝ) :
    262144*(M:ℝ)^2*((q:ℝ)*B)^2*SqMdCoeffPrice t *
      (H*(t:ℝ)^l*SqMdMeetingBound t q D M) ≤
    (262144*H)*(Real.log t)^4*(t:ℝ)^(2*a + l - 956/1000) +
    (4194304*D*H)*(Real.log t)^2*(t:ℝ)^(a + l - 55/1000) := by
  obtain ⟨h₁,h₂⟩ := SqMdEnergy_powers ht a l
  have hc : 0 ≤ SqMdCoeffPrice t := by unfold SqMdCoeffPrice; positivity
  rw [SqMdRaw_energy ht hm, ← h₁, ← h₂]
  gcongr

lemma SqMdPrice_compare (hc : 0 < c) (hab : a < b) (R : ℝ) (n : ℕ) :
    ∀ᶠ t : ℕ in atTop, R*(Real.log (t:ℝ))^n*(t:ℝ)^a ≤ c*(t:ℝ)^b := by
  filter_upwards [SqMdPower_compare hab (R/c) n] with t ht
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ hc] at ht
  linarith

def SqMdPrice (t : ℕ) (D H a l b c : ℝ) : Prop :=
  ∀ N q B K M : ℕ, c*(t:ℝ)^b ≤ N → (q:ℝ) ≤ (t:ℝ)^(1/1000:ℝ) →
    (B:ℝ) ≤ (t:ℝ)^(1/1000:ℝ) → (t:ℝ)^(998/1000:ℝ) ≤ K → 0 < M → (M:ℝ) ≤ (t:ℝ)^a →
    SqMdCodeBudget N q B K M (H*(t:ℝ)^l*SqMdMeetingBound t q D M)
      (SqMdCoeffPrice t) (SqMdAnglePrice t)

theorem SqMdPrice_eventually (hd : 0 ≤ D) (hh : 0 ≤ H) (hc : 0 < c)
    (ha : a < 998/1000) (he : a + 1/100 < b) (h₁ : 2*a + l - 956/1000 < b)
    (h₂ : a + l - 55/1000 < b) :
    ∀ᶠ t : ℕ in atTop, SqMdPrice t D H a l b c := by
  have hc' : 0 < c/2 := by positivity
  filter_upwards [eventually_gt_atTop (0:ℕ), SqMdPower_const ha 9,
    SqMdPrice_compare hc he 512 0, SqMdPrice_compare hc' h₁ (262144*H) 4,
    SqMdPrice_compare hc' h₂ (4194304*D*H) 2] with t ht hk he' hu hv
  intro N q B K M hn hq hb hK hm hM
  refine ⟨?_,?_,?_⟩
  · have hm' : (1:ℝ) ≤ M := by exact_mod_cast hm
    exact_mod_cast (show 8*(M:ℝ)+1 ≤ K by linarith)
  · rw [pow_zero,mul_one,Real.rpow_add (by positivity)] at he'
    unfold SqMdAnglePrice
    linarith [mul_le_mul_of_nonneg_right hM (show 0 ≤ (t:ℝ)^(1/100:ℝ) by positivity)]
  · refine (SqMdCode_energy ht hd hh hm hM hq hb l).trans ?_
    linarith

theorem SqMdPrice_level (hd : 0 ≤ D) :
    ∀ᶠ t : ℕ in atTop, SqMdPrice t D 1 (880/1000) 0 (895/1000) (1/2) :=
  SqMdPrice_eventually hd (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num)

theorem SqMdPrice_order (hd : 0 ≤ D) (hh : 0 ≤ H) (hc : 0 < c) :
    ∀ᶠ t : ℕ in atTop, SqMdPrice t D H (915/1000) (1/10) 1 c :=
  SqMdPrice_eventually hd hh hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end
end




section
open Finset
open scoped Pointwise Classical

section

variable {ι κ : Type*} {S : Finset ι} {T : Finset κ} {e : ℕ}



lemma SqCgGoodRows (P : ι → κ → Prop) (ht : T.Nonempty)
    (h : ∀ x ∈ T, (SqCgFail S fun i => P i x).card ≤ e) :
    (SqCgFail S fun i => 5 * (SqCgFail T (P i)).card ≤ T.card).card ≤ 5 * e := by
  let f (i : ι) := (SqCgFail T (P i)).card
  let D := SqCgFail S fun i => 5 * f i ≤ T.card
  have hsum : ∑ i ∈ S, f i ≤ T.card * e := by
    calc
      _ = ∑ i ∈ S, ∑ x ∈ T, if ¬P i x then 1 else 0 := by
        simp only [f, SqCgFail, Finset.sum_boole, Nat.cast_id]
      _ = ∑ x ∈ T, ∑ i ∈ S, if ¬P i x then 1 else 0 := sum_comm
      _ ≤ ∑ _x ∈ T, e := by
        apply sum_le_sum
        intro x hx
        simpa only [SqCgFail, Finset.sum_boole, Nat.cast_id] using h x hx
      _ = _ := by simp
  have hd : D ⊆ S := fun _ hi => (SqCgFail_mem.mp hi).1
  apply le_of_mul_le_mul_right _ (card_pos.mpr ht)
  change D.card * T.card ≤ 5 * e * T.card
  calc
    D.card * T.card = ∑ _i ∈ D, T.card := by simp
    _ ≤ ∑ i ∈ D, 5 * f i := by
      exact sum_le_sum fun i hi => (lt_of_not_ge (SqCgFail_mem.mp hi).2).le
    _ ≤ ∑ i ∈ S, 5 * f i := sum_le_sum_of_subset hd
    _ = 5 * ∑ i ∈ S, f i := (Finset.mul_sum _ _ _).symm
    _ ≤ 5 * (T.card * e) := Nat.mul_le_mul_left _ hsum
    _ = 5 * e * T.card := by ring

variable {H : Finset UnitAddCircle} {a b : ℕ} {ε : ℝ}



lemma SqCgMajorityShift (hg : SqCgGroup H) {P : UnitAddCircle → Prop}
    (hp : 2 * (SqCgFail H P).card < H.card) {x : UnitAddCircle} (hx : x ∈ H) :
    ∃ y ∈ H, P y ∧ P (x+y) := by
  have hc : (SqCgFail H (fun y => P (x+y))).card ≤ (SqCgFail H P).card := by
    refine card_le_card_of_injOn (x + ·) ?_ (add_right_injective x).injOn
    intro y hy
    obtain ⟨hyH, hny⟩ := SqCgFail_mem.mp hy
    exact SqCgFail_mem.mpr ⟨hg.2 x hx y hyH, hny⟩
  apply SqCgFail_witness
    (SqCgFail_union (P := P) (fun _ _ hp hq => ⟨hp, hq⟩) le_rfl hc)
  omega

lemma SqCgPair (hg : SqCgGroup H) (hw : 4*ε ≤ 1/4) (τ : UnitAddCircle → UnitAddCircle)
    (ha : 5 * (SqCgFail H fun x => ‖a • x + τ x‖ ≤ ε).card ≤ H.card)
    (hb : 5 * (SqCgFail H fun x => ‖b • x + τ x‖ ≤ ε).card ≤ H.card) :
    a ≡ b [MOD H.card] := by
  let P (x : UnitAddCircle) := ‖a • x - b • x‖ ≤ ε+ε
  have hbad : 2 * (SqCgFail H P).card < H.card := by
    have hc := SqCgFail_union (P := fun x => ‖a • x + τ x‖ ≤ ε)
      (Q := fun x => ‖b • x + τ x‖ ≤ ε) (R := P) (S := H) (e :=
      (SqCgFail H fun x => ‖a • x + τ x‖ ≤ ε).card) (f :=
      (SqCgFail H fun x => ‖b • x + τ x‖ ≤ ε).card) (by
        intro x _ h₁ h₂
        have hle := (norm_sub_le _ _).trans (add_le_add h₁ h₂)
        rwa [add_sub_add_right_eq_sub] at hle) le_rfl le_rfl
    have := SqCgPos hg
    omega
  apply SqCgRigidity hg
  intro x hx
  obtain ⟨y, _, hy, hxy⟩ := SqCgMajorityShift hg hbad hx
  have hle : ‖(a • (x+y) - b • (x+y)) - (a • y - b • y)‖ ≤ ε+ε+(ε+ε) :=
    (norm_sub_le _ _).trans (add_le_add hxy hy)
  rw [smul_add, smul_add, add_sub_add_comm, add_sub_cancel_right] at hle
  linarith




theorem SqCgConcentrate {L : ι → ℕ} (hg : SqCgGroup H)
    (ht : ∀ x ∈ H, SqCgTest S L x ε e) (hw : 4 * ε ≤ 1/4) (he : 5 * e < S.card) :
    ∃ c < H.card, (SqCgFail S fun i => L i ≡ c [MOD H.card]).card ≤ 5 * e := by
  unfold SqCgTest at ht
  choose! τ hτ using ht
  let P (i : ι) (x : UnitAddCircle) := ‖L i • x + τ x‖ ≤ ε
  have hgood := SqCgGoodRows (S := S) (e := e) P ⟨0, hg.1.1⟩ hτ
  obtain ⟨i, _, hi⟩ := SqCgFail_witness hgood he
  refine ⟨L i % H.card, Nat.mod_lt _ (SqCgPos hg), ?_⟩
  refine le_trans (card_le_card (SqCgFail_mono ?_)) hgood
  intro j _ hj
  exact (SqCgPair hg hw τ hj hi).trans (Nat.mod_modEq _ _).symm


lemma SqCgAtClass {L : ι → ℕ} {x τ : UnitAddCircle} {c f : ℕ} (hg : SqCgGroup H)
    (hx : x ∈ H) (ht : SqCgPass S L x τ ε e)
    (hc : (SqCgFail S fun i => L i ≡ c [MOD H.card]).card ≤ f) (he : e + f < S.card) :
    ‖c • x + τ‖ ≤ ε := by
  obtain ⟨i, _, hi, hir⟩ := SqCgFail_witness
    (SqCgFail_union (fun _ _ h₁ h₂ => And.intro h₁ h₂) ht hc) he
  rwa [← (SqCgModEq hg).mpr hir x hx]

end
end





section
open Finset
open scoped Pointwise Classical

section

variable {Ω ι : Type*} {ζ τ : Ω → UnitAddCircle} {A : Finset UnitAddCircle}
variable {N P h r B C e : ℕ} {S : Finset ι} {L : ι → ℕ} {ε : ℝ}


def SqCgFamily (ζ : Ω → UnitAddCircle) (A : Finset UnitAddCircle) : Prop :=
  ∀ x, x ∈ A ↔ x = 0 ∨ ∃ ω, x = ζ ω ∨ x = -ζ ω

def SqCgDenoms (ζ : Ω → UnitAddCircle) (N P : ℕ) : Prop :=
  ∀ ω, ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (n * P) • ζ ω = 0

lemma SqCgFamily_denoms (ha : SqCgFamily ζ A) (hn : 0 < N)
    (hd : SqCgDenoms ζ N P) :
    ∀ x ∈ A, ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ (n * P) • x = 0 := by
  intro x hx
  rcases (ha x).mp hx with rfl | ⟨ω, hx⟩
  · exact ⟨N, hn, le_rfl, smul_zero _⟩
  obtain ⟨n, h1, h2, h3⟩ := hd ω
  refine ⟨n, h1, h2, ?_⟩
  rcases hx with rfl | rfl
  · exact h3
  · rw [smul_neg, h3, neg_zero]

lemma SqCgFamily_exists (hn : 0 < N) (hp : 0 < P) (hd : SqCgDenoms ζ N P) :
    ∃ A, SqCgFamily ζ A := by
  let T (n : ℕ) := {x : UnitAddCircle | (n * P) • x = 0}
  have hf : (⋃ n ∈ Set.Icc 1 N, T n).Finite :=
    (Set.finite_Icc 1 N).biUnion fun n h =>
      AddCircle.finite_torsion _ (Nat.mul_pos h.1 hp)
  let U := {x : UnitAddCircle | x = 0 ∨ ∃ ω, x = ζ ω ∨ x = -ζ ω}
  have hu : U.Finite := by
    refine hf.subset ?_
    intro x hx
    apply Set.mem_iUnion₂.mpr
    rcases hx with rfl | ⟨ω, hx⟩
    · exact ⟨N, ⟨hn, le_rfl⟩, smul_zero _⟩
    obtain ⟨n, h1, h2, h3⟩ := hd ω
    refine ⟨n, ⟨h1, h2⟩, ?_⟩
    change (n * P) • x = 0
    rcases hx with rfl | rfl
    · exact h3
    · rw [smul_neg, h3, neg_zero]
  exact ⟨hu.toFinset, fun x => hu.mem_toFinset⟩

lemma SqCgFamily_symm (ha : SqCgFamily ζ A) : SqCgSymm A := by
  refine ⟨(ha _).mpr (Or.inl rfl), ?_⟩
  intro x hx
  apply (ha _).mpr
  rcases (ha x).mp hx with rfl | ⟨ω, rfl | rfl⟩
  · exact Or.inl neg_zero
  · exact Or.inr ⟨ω, Or.inr rfl⟩
  · exact Or.inr ⟨ω, Or.inl (neg_neg _)⟩

lemma SqCgFamily_mem (ha : SqCgFamily ζ A) (ω : Ω) : ζ ω ∈ A :=
  (ha _).mpr (Or.inr ⟨ω, Or.inl rfl⟩)

lemma SqCgFamily_dilate (ha : SqCgFamily ζ A) (d : ℕ) :
    SqCgFamily (fun ω => d • ζ ω) (SqCgDilate d A) := by
  intro x
  rw [SqCgDilate_mem]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases (ha y).mp hy with rfl | ⟨ω, rfl | rfl⟩
    · exact Or.inl (smul_zero _)
    · exact Or.inr ⟨ω, Or.inl rfl⟩
    · exact Or.inr ⟨ω, Or.inr (smul_neg _ _)⟩
  · rintro (rfl | ⟨ω, rfl | rfl⟩)
    · exact ⟨0, (SqCgFamily_symm ha).1, smul_zero _⟩
    · exact ⟨_, SqCgFamily_mem ha ω, rfl⟩
    · exact ⟨_, (SqCgFamily_symm ha).2 _ (SqCgFamily_mem ha ω), smul_neg _ _⟩

lemma SqCgDenoms_dilate (hd : SqCgDenoms ζ N P) (d : ℕ) :
    SqCgDenoms (fun ω => d • ζ ω) N P := by
  intro ω
  obtain ⟨n, h1, h2, h3⟩ := hd ω
  exact ⟨n, h1, h2, by rw [smul_comm, h3, smul_zero]⟩

lemma SqCgFamily_tests (ha : SqCgFamily ζ A) (hε : 0 ≤ ε)
    (ht : ∀ ω, SqCgPass S L (ζ ω) (τ ω) ε e) :
    ∀ x ∈ A, SqCgTest S L x ε e := by
  intro x hx
  rcases (ha x).mp hx with rfl | ⟨ω, rfl | rfl⟩
  · exact ⟨0, SqCgPass_zero _ _ hε _⟩
  · exact ⟨_, ht ω⟩
  · exact ⟨_, SqCgPass_neg (ht ω)⟩


def SqCgClass (S : Finset ι) (L : ι → ℕ) (ζ τ : Ω → UnitAddCircle)
    (H : Finset UnitAddCircle) (ε : ℝ) (f c : ℕ) : Prop :=
  c < H.card ∧ (SqCgFail S fun i => L i ≡ c [MOD H.card]).card ≤ f ∧
  ∀ ω, ‖c • ζ ω + τ ω‖ ≤ ε



theorem SqCgLocalClass (ha : SqCgFamily ζ A) (hn : 0 < N) (hp : 0 < P)
    (hd : SqCgDenoms ζ N P) (hs : S.Nonempty)
    (ht : ∀ ω, SqCgPass S L (ζ ω) (τ ω) ε e) (hε : 0 ≤ ε)
    (he : h * e ≤ S.card / 100) (hw : h * ε ≤ 1/100)
    (hcp : SqCgEmpirical S L B C) (hc : 0 < C) (hb : C * (N * P) ≤ B)
    (hr : 3*r ≤ h) (hh : 0 < h) (hl : N * C < r * A.card) :
    SqCgGroup (h • A) ∧ (h • A).card ≤ C ∧ A.card ≤ (h • A).card ∧
    (∃ c, SqCgClass S L ζ τ (h • A) ε (5 * (h*e)) c) := by
  have hat := SqCgFamily_tests ha hε ht
  have hcp' := SqCgCap_of_empirical hat he hw hcp
  obtain ⟨hg, hsize, hlow, _⟩ := SqCgSaturate (SqCgFamily_symm ha) hcp' hr hh hp hc hb
    (SqCgFamily_denoms ha hn hd) hl
  have hpos := card_pos.mpr hs
  have he' : e ≤ h*e := Nat.le_mul_of_pos_left _ hh
  obtain ⟨c, hcl, hcc⟩ := SqCgConcentrate hg (SqCgTest_sums hat) (by linarith) (by omega)
  refine ⟨hg, hsize, hlow, c, hcl, hcc, ?_⟩
  intro ω
  exact SqCgAtClass hg (SqCgSeed (SqCgFamily_symm ha).1 hh (SqCgFamily_mem ha ω))
    (ht ω) hcc (by omega)

end
end




section
open Finset
open scoped Pointwise Classical

section

variable {A : Finset UnitAddCircle} {d a b c P h : ℕ} {ε : ℝ}



lemma SqCgScale_modEq (hp : 0 < P) :
    d * a ≡ d * b [MOD P] ↔ a ≡ b [MOD SqCgOrder P d] := by
  rw [SqCgOrder, ← ZMod.addOrderOf_coe d hp.ne', ← nsmul_eq_nsmul_iff_modEq,
    nsmul_eq_mul, nsmul_eq_mul, ← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff,
    Nat.mul_comm a d, Nat.mul_comm b d]

lemma SqCgClass_order_dvd (hp : 0 < P) (he : d * a ≡ c [MOD P]) :
    SqCgOrder P c ∣ SqCgOrder P d := by
  rw [SqCgOrder_dvd_iff hp, ← ((he.mul_left (SqCgOrder P d)).dvd_iff dvd_rfl),
    ← Nat.mul_assoc]
  exact dvd_mul_of_dvd_left ((SqCgOrder_dvd_iff hp).mp dvd_rfl) _

lemma SqCgCloseSums (ht : ∀ x ∈ A, ‖a • x - b • x‖ ≤ ε) :
    ∀ x ∈ h • A, ‖a • x - b • x‖ ≤ h * ε := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Finset.mem_add.mp hx
    rw [smul_add, smul_add, add_sub_add_comm]
    exact (norm_add_le _ _).trans (add_le_add (ih _ hy) (ht _ hz))

variable {Ω ι : Type*} {ζ τ : Ω → UnitAddCircle}



theorem SqCgCompatible (ha : SqCgFamily ζ A) (hg : SqCgGroup (h • A))
    (hε : 0 ≤ ε) (hw : h * ε ≤ 1/100)
    (hbase : ∀ ω, ‖c • ζ ω + τ ω‖ ≤ ε)
    (hnext : ∀ ω, ‖a • (d • ζ ω) + τ ω‖ ≤ ε) :
    d * a ≡ c [MOD (h • A).card] := by
  have he : ∀ ω, ‖(d * a) • ζ ω - c • ζ ω‖ ≤ ε + ε := by
    intro ω
    have hle := (norm_sub_le _ _).trans (add_le_add (hnext ω) (hbase ω))
    rw [add_sub_add_right_eq_sub, ← mul_smul, Nat.mul_comm a d] at hle
    exact hle
  have he' : ∀ x ∈ A, ‖(d * a) • x - c • x‖ ≤ ε + ε := by
    intro x hx
    rcases (ha x).mp hx with rfl | ⟨ω, rfl | rfl⟩
    · simpa only [smul_zero, sub_zero, norm_zero] using add_nonneg hε hε
    · exact he ω
    · rw [smul_neg, smul_neg, ← neg_sub', norm_neg]
      exact he ω
  apply SqCgRigidity hg
  intro x hx
  exact (SqCgCloseSums he' x hx).trans (by rw [mul_add]; linarith)

lemma SqCgCompatibleRows {S : Finset ι} {L : ι → ℕ} {e : ℕ}
    (ha : SqCgFamily ζ A) (hg : SqCgGroup (h • A)) (hε : 0 ≤ ε) (hw : h * ε ≤ 1/100)
    (hbase : ∀ ω, ‖c • ζ ω + τ ω‖ ≤ ε)
    (hnext : SqCgClass S L (fun ω => d • ζ ω) τ (h • SqCgDilate d A) ε e a) :
    SqCgOrder (h • A).card c ∣ (h • SqCgDilate d A).card ∧
    (SqCgFail S fun i => d * L i ≡ c [MOD (h • A).card]).card ≤ e := by
  have hc := SqCgCompatible ha hg hε hw hbase hnext.2.2
  have hd : (h • SqCgDilate d A).card = SqCgOrder (h • A).card d := by
    rw [← SqCgDilate_sum, SqCgDilate_card hg]
  rw [hd]
  refine ⟨SqCgClass_order_dvd (SqCgPos hg) hc, ?_⟩
  have hf := hnext.2.1
  rw [hd] at hf
  refine le_trans (card_le_card (SqCgFail_mono ?_)) hf
  intro i _ hi
  exact ((SqCgScale_modEq (SqCgPos hg)).mpr hi).trans hc




theorem SqCgAllLevels {J : Type*} {N P₀ r B C e : ℕ}
    (U : Finset J) (j₀ : J) (d : J → ℕ) (S : J → Finset ι) (L : J → ι → ℕ)
    (hj : j₀ ∈ U) (hd₀ : d j₀ = 1) (ha : SqCgFamily ζ A)
    (hn : 0 < N) (hp : 0 < P₀) (hden : SqCgDenoms ζ N P₀)
    (hs : ∀ j ∈ U, (S j).Nonempty)
    (ht : ∀ j ∈ U, ∀ ω, SqCgPass (S j) (L j) (d j • ζ ω) (τ ω) ε e)
    (hε : 0 ≤ ε) (he : ∀ j ∈ U, h * e ≤ (S j).card / 100) (hw : h * ε ≤ 1/100)
    (hcp : ∀ j ∈ U, SqCgEmpirical (S j) (L j) B C)
    (hc : 0 < C) (hb : C * (N * P₀) ≤ B) (hr : 3*r ≤ h) (hh : 0 < h)
    (hl : ∀ j ∈ U, N * C < r * (SqCgDilate (d j) A).card) :
    SqCgGroup (h • A) ∧ (h • A).card ≤ C ∧ A.card ≤ (h • A).card ∧
    ∃ c < (h • A).card, (∀ ω, ‖c • ζ ω + τ ω‖ ≤ ε) ∧
      ∀ j ∈ U, SqCgOrder (h • A).card c ∣ (h • SqCgDilate (d j) A).card ∧
        (SqCgFail (S j) fun i => d j * L j i ≡ c [MOD (h • A).card]).card ≤ 5 * (h*e) := by
  have hl₀ := hl j₀ hj
  have ht₀ := ht j₀ hj
  simp only [hd₀, SqCgDilate, one_smul, image_id'] at hl₀ ht₀
  obtain ⟨hg, hsize, hlow, c, hcl, _, hoff⟩ := SqCgLocalClass ha hn hp hden
    (hs j₀ hj) ht₀ hε (he j₀ hj) hw (hcp j₀ hj) hc hb hr hh hl₀
  refine ⟨hg, hsize, hlow, c, hcl, hoff, ?_⟩
  intro j hj'
  obtain ⟨_, _, _, a, hnext⟩ := SqCgLocalClass (SqCgFamily_dilate ha (d j)) hn hp
    (SqCgDenoms_dilate hden (d j)) (hs j hj') (ht j hj') hε (he j hj') hw
    (hcp j hj') hc hb hr hh (hl j hj')
  exact SqCgCompatibleRows ha hg hε hw hoff hnext

end
end




section
open Finset
open scoped BigOperators Pointwise Classical

section

variable {P : SqTrLaw} {g ζ τ : P.ι → UnitAddCircle}
  {W I A : Type*} [Fintype I] [Fintype A]
  {t q B K C D₀ N P₀ M e : ℕ} {S : Finset W} {Y : W → ℕ}
  {D ε : ℝ} {w : W → I → SqMdDraw A B}
  {ψ : P.ι → A → ℝ} {F : Finset UnitAddCircle}

structure SqMdGrade (P : SqTrLaw) (g : P.ι → UnitAddCircle) (ψ : P.ι → A → ℝ)
    (t q B K : ℕ) : Prop where
  pos : 0 < t
  flat : sqMFlat P g K
  mass : 1/2 ≤ P.prob P.good
  freq : (t:ℝ)^(998/1000:ℝ) ≤ K
  slots : (q:ℝ) ≤ (t:ℝ)^(1/1000:ℝ)
  digit : (B:ℝ) ≤ (t:ℝ)^(1/1000:ℝ)
  coeff : ∀ x ∈ P.good, (∑ a, (ψ x a)^2) ≤ SqMdCoeffPrice t

lemma SqMdMeeting_nonneg (hd : 0 ≤ D) : 0 ≤ SqMdMeetingBound t q D M := by
  unfold SqMdMeetingBound
  positivity

lemma SqMdMeeting_anti (hd : 0 ≤ D) (hm : 0 < N) (hn : N ≤ M) :
    SqMdMeetingBound t q D M ≤ SqMdMeetingBound t q D N := by
  unfold SqMdMeetingBound
  gcongr

omit [Fintype A] in
lemma SqMdFamily_half
    (hl : SqMdLargeTests S Y (fun a i => SqMdHit a (w i)) D₀ C
      (SqMdMeetingBound t (Fintype.card I) D))
    (hf : SqCgFamily (fun x : P.good => ζ x.val) F)
    (hn : 0 < N) (hp : 0 < P₀) (hb : N * P₀ ≤ D₀)
    (hden : SqCgDenoms (fun x : P.good => ζ x.val) N P₀)
    (hε : 0 ≤ ε) (hw : ε ≤ 1/100) (he : e ≤ S.card/100)
    (ht : ∀ x ∈ P.good, SqCgPass S Y (ζ x) (τ x) ε e) :
    ∃ U ⊆ S, S.card ≤ 2*U.card ∧ ∀ a,
      ((U.filter fun i => SqMdHit a (w i)).card:ℝ) ≤
        SqMdMeetingBound t (Fintype.card I) D F.card := by
  refine hl.2 F ⟨0,(SqCgFamily_symm hf).1⟩ ?_
  intro x hx
  obtain ⟨n,h1,h2,h3⟩ := SqCgFamily_denoms hf hn hden x hx
  obtain ⟨u,hu⟩ := SqCgFamily_tests (τ := fun x : P.good => τ x.val) hf hε
    (fun z => ht z.val z.property) x hx
  exact ⟨⟨n*P₀, Nat.mul_pos h1 hp, (Nat.mul_le_mul_right P₀ h2).trans hb, h3⟩,
    u, SqCgPass_weaken hu hw he⟩

theorem SqMdAbundance
    (hg : SqMdGrade P g ψ t (Fintype.card I) B K)
    (hd : 0 ≤ D) (hprice : SqMdPrice t D 1 (880/1000) 0 (895/1000) (1/2))
    (hs : (t:ℝ)^(895/1000:ℝ) ≤ S.card)
    (hl : SqMdLargeTests S Y (fun a i => SqMdHit a (w i)) D₀ C
      (SqMdMeetingBound t (Fintype.card I) D))
    (hf : SqCgFamily (fun x : P.good => ζ x.val) F)
    (hn : 0 < N) (hp : 0 < P₀) (hb : N*P₀ ≤ D₀)
    (hden : SqCgDenoms (fun x : P.good => ζ x.val) N P₀)
    (hε : 0 ≤ ε) (hw : ε ≤ 1/100) (he : e ≤ S.card/100)
    (ht : ∀ x ∈ P.good, SqCgPass S Y (ζ x) (τ x) ε e)
    (ha : SqMdApprox P g (fun x i => Y i • ζ x) ψ w S (SqMdAnglePrice t)) :
    (t:ℝ)^(880/1000:ℝ) < F.card := by
  obtain ⟨U,hu,hsize,hm⟩ := SqMdFamily_half hl hf hn hp hb hden hε hw he ht
  have hp' : 0 < F.card := card_pos.mpr ⟨0,(SqCgFamily_symm hf).1⟩
  have hsize' : 1/2*(t:ℝ)^(895/1000:ℝ) ≤ U.card := by
    have hu' : (S.card:ℝ) ≤ 2*U.card := by exact_mod_cast hsize
    linarith
  have ht' := hg.pos
  have hne : U.Nonempty := card_pos.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hsize'))
  by_contra! hsmall
  have hb' := hprice _ _ _ _ _ hsize' hg.slots hg.digit hg.freq hp' hsmall
  rw [Real.rpow_zero, one_mul, one_mul] at hb'
  exact SqMdNoCode hg.flat hg.mass ζ F (fun x hx => SqCgFamily_mem hf ⟨x,hx⟩)
    hne (SqMdMeeting_nonneg hd) hm hg.coeff (SqMdApprox_subset ha hu)
    (fun x _ y _ hxy i _ => congrArg (fun z => Y i • z) hxy) hb'

end
end




section
open Finset
open scoped BigOperators Pointwise Classical

section

variable {W A J : Type*} {S T : Finset W} {P : W → Prop} {Z : Finset J}
  {t q C D₀ d y e : ℕ} {D ε u : ℝ} {Y : W → ℕ} {hit : A → W → Prop}
  {G : Finset UnitAddCircle}

lemma SqMdThird [DecidablePred P] (hs : S.card ≤ 2*T.card) (ht : T ⊆ S)
    (hp : 20*(SqCgFail S P).card ≤ S.card) : S.card ≤ 3*(T.filter P).card := by
  have hh : T ⊆ T.filter P ∪ SqCgFail S P := by
    intro i hi
    by_cases h : P i
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,h⟩))
    · exact mem_union.mpr (Or.inr (SqCgFail_mem.mpr ⟨ht hi,h⟩))
  have hb := (card_le_card hh).trans (card_union_le _ _)
  omega

lemma SqMdGroup_third (hd : 0 ≤ D)
    (hl : SqMdLargeTests S Y hit D₀ C (SqMdMeetingBound t q D))
    (hg : SqCgGroup G) (hb : G.card ≤ D₀)
    (ht : ∀ x ∈ SqCgDilate d G, SqCgTest S Y x ε e)
    (hw : ε ≤ 1/100) (he : e ≤ S.card/100)
    (ho : SqCgOrder G.card y ∣ (SqCgDilate d G).card)
    (hf : (SqCgFail S fun i => d * Y i ≡ y [MOD G.card]).card ≤ 5*e) :
    ∃ T ⊆ S, S.card ≤ 3*T.card ∧ (∀ i ∈ T, d * Y i ≡ y [MOD G.card]) ∧
      ∀ a, ((T.filter (hit a)).card:ℝ) ≤ SqMdMeetingBound t q D (SqCgOrder G.card y) := by
  have hh := SqCgDilate_group hg d
  have hh' : (SqCgDilate d G).card ≤ G.card := card_image_le
  have htest (x : UnitAddCircle) (hx : x ∈ SqCgDilate d G) :
      (∃ n : ℕ, 0 < n ∧ n ≤ D₀ ∧ n • x = 0) ∧ SqCgTest S Y x (1/100) (S.card/100) := by
    obtain ⟨u,hu⟩ := ht x hx
    exact ⟨⟨_,SqCgPos hh,hh'.trans hb,SqCgGroup_killed hh hx⟩,u,SqCgPass_weaken hu hw he⟩
  obtain ⟨U,hu,hs,hmeet⟩ := hl.2 _ (card_pos.mp (SqCgPos hh)) htest
  let R (i : W) := d * Y i ≡ y [MOD G.card]
  let T := U.filter R
  have hf' : 20*(SqCgFail S R).card ≤ S.card :=
    (Nat.mul_le_mul_left 20 hf).trans (by omega)
  refine ⟨T, (filter_subset _ _).trans hu, SqMdThird hs hu hf',
    fun i hi => (mem_filter.mp hi).2, ?_⟩
  intro a
  exact (Nat.cast_le.mpr (card_le_card (filter_subset_filter (hit a)
    (filter_subset R U)))).trans ((hmeet a).trans
      (SqMdMeeting_anti hd (SqCgOrder_pos (SqCgPos hg)) (Nat.le_of_dvd (SqCgPos hh) ho)))

lemma SqMdUnion_size (L : W → J) (U V : J → Finset W)
    (hl : ∀ j ∈ Z, ∀ i ∈ V j, L i = j)
    (hs : ∀ j ∈ Z, (U j).card ≤ 3*(V j).card) :
    ∑ j ∈ Z, (U j).card ≤ 3*(Z.biUnion V).card := by
  have hdis : (Z : Set J).PairwiseDisjoint V := by
    intro i hi j hj hij
    exact Finset.disjoint_left.mpr fun w hwi hwj =>
      hij ((hl i hi w hwi).symm.trans (hl j hj w hwj))
  rw [card_biUnion hdis, mul_sum]
  exact sum_le_sum hs

lemma SqMdUnion_meeting (V : J → Finset W) (R : W → Prop)
    (hm : ∀ j ∈ Z, (((V j).filter R).card:ℝ) ≤ u) :
    (((Z.biUnion V).filter R).card:ℝ) ≤ Z.card*u := by
  have hs : (Z.biUnion V).filter R ⊆ Z.biUnion (fun j => (V j).filter R) := by
    intro i hi
    obtain ⟨hi,hR⟩ := mem_filter.mp hi
    obtain ⟨j,hj,hij⟩ := mem_biUnion.mp hi
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨hij,hR⟩⟩
  have hh := (Nat.cast_le (α := ℝ)).mpr ((card_le_card hs).trans card_biUnion_le)
  rw [Nat.cast_sum] at hh
  simpa only [sum_const,nsmul_eq_mul] using hh.trans (sum_le_sum hm)

end
end




section
open Finset
open scoped BigOperators Pointwise Classical

section

variable {W A J : Type*} {S : Finset W} {Z : Finset J} {U : J → Finset W}
  {t q C D₀ y e : ℕ} {D ε H c : ℝ} {Y : J → W → ℕ} {hit : A → W → Prop}
  {G : Finset UnitAddCircle} {d : J → ℕ} {level : W → J}

lemma SqMdGroup_gather (hd : 0 ≤ D)
    (hl : ∀ j ∈ Z, SqMdLargeTests (U j) (Y j) hit D₀ C (SqMdMeetingBound t q D))
    (hg : SqCgGroup G) (hb : G.card ≤ D₀)
    (ht : ∀ j ∈ Z, ∀ x ∈ SqCgDilate (d j) G, SqCgTest (U j) (Y j) x ε e)
    (hw : ε ≤ 1/100) (he : ∀ j ∈ Z, e ≤ (U j).card/100)
    (ho : ∀ j ∈ Z, SqCgOrder G.card y ∣ (SqCgDilate (d j) G).card ∧
      (SqCgFail (U j) fun i => d j * Y j i ≡ y [MOD G.card]).card ≤ 5*e)
    (hu : ∀ j ∈ Z, U j ⊆ S) (hj : ∀ j ∈ Z, ∀ i ∈ U j, level i = j)
    (hz : (Z.card:ℝ) ≤ H*(t:ℝ)^(1/10:ℝ)) :
    ∃ T ⊆ S, ∑ j ∈ Z, (U j).card ≤ 3*T.card ∧
      (∀ i ∈ T, d (level i)*Y (level i) i ≡ y [MOD G.card]) ∧
      ∀ a, ((T.filter (hit a)).card:ℝ) ≤
        H*(t:ℝ)^(1/10:ℝ)*SqMdMeetingBound t q D (SqCgOrder G.card y) := by
  choose! V hv hsize hclass hm using fun j h => SqMdGroup_third hd (hl j h)
    hg hb (ht j h) hw (he j h) (ho j h).1 (ho j h).2
  have hj' : ∀ j ∈ Z, ∀ i ∈ V j, level i = j :=
    fun j h i hi => hj j h i (hv j h hi)
  refine ⟨Z.biUnion V, ?_, SqMdUnion_size level U V hj' hsize, ?_, ?_⟩
  · intro i hi
    obtain ⟨j,h,hij⟩ := mem_biUnion.mp hi
    exact hu j h (hv j h hij)
  · intro i hi
    obtain ⟨j,h,hij⟩ := mem_biUnion.mp hi
    rw [hj' j h i hij]
    exact hclass j h i hij
  · intro a
    exact (SqMdUnion_meeting V (hit a) (fun j h => hm j h a)).trans
      (mul_le_mul_of_nonneg_right hz (SqMdMeeting_nonneg hd))

variable {I : Type*} [Fintype I] [Fintype A] {B K : ℕ} {P : SqTrLaw}
  {g ζ : P.ι → UnitAddCircle} {ψ : P.ι → A → ℝ} {w : W → I → SqMdDraw A B}

theorem SqMdOrder
    (hg : SqMdGrade P g ψ t (Fintype.card I) B K)
    (hd : 0 ≤ D) (hc : 0 < c) (hprice : SqMdPrice t D H (915/1000) (1/10) 1 c)
    (hl : ∀ j ∈ Z, SqMdLargeTests (U j) (Y j) (fun a i => SqMdHit a (w i)) D₀ C
      (SqMdMeetingBound t (Fintype.card I) D))
    (hG : SqCgGroup G) (hb : G.card ≤ D₀) (hζ : ∀ x ∈ P.good, ζ x ∈ G)
    (ht : ∀ j ∈ Z, ∀ x ∈ SqCgDilate (d j) G, SqCgTest (U j) (Y j) x ε e)
    (hw : ε ≤ 1/100) (he : ∀ j ∈ Z, e ≤ (U j).card/100)
    (ho : ∀ j ∈ Z, SqCgOrder G.card y ∣ (SqCgDilate (d j) G).card ∧
      (SqCgFail (U j) fun i => d j * Y j i ≡ y [MOD G.card]).card ≤ 5*e)
    (hu : ∀ j ∈ Z, U j ⊆ S) (hj : ∀ j ∈ Z, ∀ i ∈ U j, level i = j)
    (hz : (Z.card:ℝ) ≤ H*(t:ℝ)^(1/10:ℝ))
    (hs : 3*c*t ≤ ((∑ j ∈ Z, (U j).card:ℕ):ℝ))
    (ha : SqMdApprox P g (fun x i => Y (level i) i • (d (level i) • ζ x))
      ψ w S (SqMdAnglePrice t)) :
    (t:ℝ)^(915/1000:ℝ) < SqCgOrder G.card y := by
  obtain ⟨T,ht',hsize,hclass,hm⟩ := SqMdGroup_gather hd hl hG hb ht hw he ho hu hj hz
  have htpos := hg.pos
  have hsize' : c*(t:ℝ)^(1:ℝ) ≤ T.card := by
    have hu' : ((∑ j ∈ Z, (U j).card:ℕ):ℝ) ≤ 3*T.card := by exact_mod_cast hsize
    rw [Real.rpow_one]
    linarith
  have hne : T.Nonempty := card_pos.mp
    (Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hsize'))
  have hh : 0 ≤ H*(t:ℝ)^(1/10:ℝ) := (Nat.cast_nonneg _).trans hz
  have hcode (x : P.ι) (hx : x ∈ P.good) : y • ζ x ∈ SqCgDilate y G :=
    SqCgDilate_mem.mpr ⟨_,hζ x hx,rfl⟩
  by_contra! hsmall
  have hb' := hprice _ _ _ _ _ hsize' hg.slots hg.digit hg.freq
    (SqCgOrder_pos (SqCgPos hG)) hsmall
  rw [← SqCgDilate_card hG] at hb' hm
  refine SqMdNoCode hg.flat hg.mass (fun x => y • ζ x) _ hcode hne
    (mul_nonneg hh (SqMdMeeting_nonneg hd)) hm hg.coeff
    (SqMdApprox_subset ha ht') ?_ hb'
  intro x hx z hz' h i hi
  have hc' := (SqCgModEq hG).mpr (hclass i hi)
  rw [← mul_smul, ← mul_smul, Nat.mul_comm (Y _ i), hc' _ (hζ x hx), hc' _ (hζ z hz')]
  exact h

end
end



section
open Filter Finset
open scoped BigOperators Classical

section

variable {α : ℝ} {R n : ℕ}

lemma SqMdThousand (R : ℕ) {z : ℝ} (hz : 1000*z = (n:ℝ)) :
    ((R^1000:ℕ):ℝ)^z = (R:ℝ)^n := by
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (by positivity),
    show ((1000:ℕ):ℝ) = 1000 by norm_num,hz,Real.rpow_natCast]

lemma SqMdThousand_coeff (R : ℕ) : SqMdCoeffPrice (R^1000) = 1/(R:ℝ)^960 := by
  rw [SqMdCoeffPrice,Real.rpow_neg (by positivity),
    SqMdThousand R (n:=960) (by norm_num),one_div]

lemma SqMdThousand_angle (R : ℕ) : SqMdAnglePrice (R^1000) = (R:ℝ)^10 :=
  SqMdThousand R (by norm_num)

lemma SqMdThousand_cap (R : ℕ) : SqMdCap (R^1000) = R^1006 := by
  rw [SqMdCap,SqMdThousand R (n:=1006) (by norm_num),← Nat.cast_pow, Nat.floor_natCast]

lemma SqMdThousand_small (R : ℕ) : ((R^1000:ℕ):ℝ)^(1/1000:ℝ) = R := by
  rw [SqMdThousand R (n:=1) (by norm_num),pow_one]

lemma SqMdThousand_draws (hα : 0 < α) (hα' : α ≤ 1/1000) :
    ∀ᶠ R : ℕ in atTop, SqMdQ α (R^1000) ≤ R ∧ SqMdB α (R^1000) ≤ R := by
  have ht : Tendsto (fun R : ℕ => R^1000) atTop atTop :=
    tendsto_pow_atTop (by decide)
  filter_upwards [ht.eventually (SqMdB_bounds hα),ht.eventually (SqMdQ_bounds hα),
    eventually_ge_atTop (1:ℕ)] with R hb hq hr
  have hR : (1:ℝ) ≤ ((R^1000:ℕ):ℝ) := by exact_mod_cast one_le_pow₀ hr
  have h : SqMdQ α (R^1000) ≤ R :=
    Nat.cast_le.mp (hq.2.2.trans ((Real.rpow_le_rpow_of_exponent_le hR hα').trans
      (SqMdThousand_small R).le))
  exact ⟨h,hb.2.2.2.trans h⟩

end

section

variable {A : Type*} [Fintype A] {P : SqTrLaw} {g : P.ι → UnitAddCircle}
  {ψ : P.ι → A → ℝ} {R q B : ℕ}

theorem SqMdGrade_root (hr : 0 < R) (h : sqMFlat P g (R^998)) (hg : 1/2 ≤ P.prob P.good)
    (hq : q ≤ R) (hb : B ≤ R) (hψ : ∀ x ∈ P.good, (∑ a, (ψ x a)^2) ≤ 1/(R:ℝ)^960) :
    SqMdGrade P g ψ (R^1000) q B (R^998) := by
  refine ⟨by positivity,h,hg,?_,?_,?_,?_⟩
  · rw [SqMdThousand R (n:=998) (by norm_num),Nat.cast_pow]
  · rw [SqMdThousand_small]
    exact_mod_cast hq
  · rw [SqMdThousand_small]
    exact_mod_cast hb
  · rw [SqMdThousand_coeff]
    exact hψ

end
end



section
open Finset
open scoped BigOperators Classical

section

variable {W I A : Type*} [Fintype I] [Fintype A] {B R : ℕ} {S T : Finset W}
  {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle} {ψ : P.ι → A → ℝ}
  {w : W → I → SqMdDraw A B} {χ : P.ι → W → UnitAddCircle} {Y : W → ℕ}
  {E : ℝ}

omit [Fintype A] in
lemma SqMdApprox_restrict (ha : SqMdApprox P g χ ψ w S E)
    (ht : T ⊆ S) (he : ∀ x ∈ P.good, ∀ i ∈ T, χ x i = Y i • ζ x) :
    SqMdApprox P g (fun x i => Y i • ζ x) ψ w T E := by
  intro x hx
  refine le_trans (le_of_eq (sum_congr rfl ?_)) (SqMdApprox_subset ha ht x hx)
  intro i hi
  rw [he x hx i hi]

theorem SqMdWord_abs (hr : 0 < R) (hq : Fintype.card I ≤ R) (hb : B ≤ R)
    {f : A → ℝ} (hf : (∑ a, (f a)^2) ≤ 1/(R:ℝ)^960)
    (v : I → SqMdDraw A B) : |SqMdEval f v| ≤ 1/(R:ℝ)^470 := by
  have hr' : (1:ℝ) ≤ R := by exact_mod_cast hr
  have h₁ : ∑ a, SqMdInd (SqMdHit a v) * (f a)^2 ≤ 1/(R:ℝ)^960 := by
    refine le_trans (sum_le_sum (fun a _ => ?_)) hf
    exact mul_le_of_le_one_left (sq_nonneg _) (SqMdInd_le _)
  have h₂ : ((Fintype.card I:ℝ)*B)^2 ≤ (R:ℝ)^4 := by
    rw [show (R:ℝ)^4 = ((R:ℝ)*R)^2 by ring]
    gcongr
  apply abs_le_of_sq_le_sq _ (by positivity)
  refine (SqMdWord_energy v f).trans ((mul_le_mul h₂ h₁
    (sum_nonneg (fun _ _ => mul_nonneg (SqMdInd_nonneg _) (sq_nonneg _))) (by positivity)).trans ?_)
  rw [div_pow,one_pow,← pow_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul,← pow_add]
  exact pow_le_pow_right₀ hr' (by decide)

theorem SqMdPure
    (hg : SqMdGrade P g ψ (R^1000) (Fintype.card I) B (R^998))
    (ha : SqMdApprox P g (fun x i => Y i • ζ x) ψ w S (SqMdAnglePrice (R^1000))) :
    ∀ x ∈ P.good, SqCgPass S Y (ζ x) (g x) (2/(R:ℝ)^470) (R^480) := by
  intro x hx
  have hr : 0 < R := Nat.pos_of_ne_zero (fun he => by
    have := hg.pos
    simp [he] at this)
  have hq := hg.slots
  have hb := hg.digit
  have hf := hg.coeff x hx
  rw [SqMdThousand_small] at hq hb
  rw [SqMdThousand_coeff] at hf
  have hδ (i : W) (_ : i ∈ S) :
      ‖((SqMdEval (ψ x) (w i):ℝ):UnitAddCircle)‖ ≤ 1/(R:ℝ)^470 :=
    (SqMdReal_norm _).trans (SqMdWord_abs hr (Nat.cast_le.mp hq) (Nat.cast_le.mp hb) hf (w i))
  have he : SqMdAnglePrice (R^1000) ≤ ((R^480:ℕ):ℝ)*(1/(R:ℝ)^470) := by
    rw [SqMdThousand_angle, Nat.cast_pow, ← mul_div_assoc, mul_one,
      le_div_iff₀ (by positivity), ← pow_add]
  rw [show 2/(R:ℝ)^470 = 1/(R:ℝ)^470+1/(R:ℝ)^470 by ring]
  exact SqCgPass_energy _ (by positivity) hδ ((ha x hx).trans he)

end
end




section

section

variable {R p n : ℕ}

lemma SqMdFactor (hr : 1100 ≤ R) : 16+2*(R*R^100) ≤ R^102 := by
  have hp : 0 < R := lt_of_lt_of_le (by decide : 0 < 1100) hr
  have hh : 1 ≤ R^101 := Nat.one_le_pow _ _ hp
  rw [← pow_succ', show R^102 = R*R^101 from pow_succ' R 101]
  exact le_trans (by omega : 16+2*R^101 ≤ 1100*R^101) (Nat.mul_le_mul_right _ hr)

lemma SqMdFactorial_power {k n : ℕ} (h : k ≤ n) : k.factorial ≤ n^k :=
  (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left h _)

theorem SqMdMaxDet (hr : 1100 ≤ R) : sqMMaxDet R ≤ R^600000 := by
  have hp : 0 < R := lt_of_lt_of_le (by decide : 0 < 1100) hr
  have hd : (16+2*(R*R^100))*R^380 + 1 ≤ R^483 := by
    have hh := Nat.mul_le_mul_right (R^380) (SqMdFactor hr)
    rw [← pow_add] at hh
    exact (Nat.succ_le_of_lt (lt_of_le_of_lt hh
      (pow_lt_pow_right₀ (lt_of_lt_of_le (by decide : 1 < 1100) hr) (by decide))))
  have hf : Nat.factorial 1100 ≤ R^1100 :=
    SqMdFactorial_power hr
  unfold sqMMaxDet sqMDetBound
  refine (Nat.mul_le_mul hf (pow_le_pow_left₀ (Nat.zero_le _) hd 1100)).trans ?_
  rw [← pow_mul, ← pow_add]
  exact pow_le_pow_right₀ (show 1 ≤ R from hp) (by decide)

theorem SqMdMaxError (hr : 1100 ≤ R) (W : ℕ) :
    sqMMaxError R W ≤ R^601000 * W := by
  have hp : 0 < R := lt_of_lt_of_le (by decide : 0 < 1100) hr
  have h2 : 2 ≤ R := by omega
  have h₁ : 1100*(2*R^380)*(1100*sqMMaxDet R*((16+2*(R*R^100))*W)) ≤
      R^600485 * W := by
    refine (Nat.mul_le_mul (Nat.mul_le_mul hr (Nat.mul_le_mul_right _ h2))
      (Nat.mul_le_mul (Nat.mul_le_mul hr (SqMdMaxDet hr))
        (Nat.mul_le_mul_right _ (SqMdFactor hr)))).trans ?_
    rw [← pow_succ', ← pow_succ', ← pow_succ',
      ← Nat.mul_assoc _ (R^102) W, ← Nat.mul_assoc _ _ W, ← pow_add, ← pow_add]
  have h₂ : sqMMaxDet R * (2*W) ≤ R^600485 * W := by
    refine (Nat.mul_le_mul (SqMdMaxDet hr) (Nat.mul_le_mul_right W h2)).trans ?_
    rw [← Nat.mul_assoc, ← pow_succ]
    exact Nat.mul_le_mul_right _ (pow_le_pow_right₀ (show 1 ≤ R from hp) (by decide))
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← two_mul, ← Nat.mul_assoc]
  refine Nat.mul_le_mul_right W ((Nat.mul_le_mul_right _ h2).trans ?_)
  rw [← pow_succ']
  exact pow_le_pow_right₀ (show 1 ≤ R from hp) (by decide)

lemma SqMdGroup_denom (hr : 1100 ≤ R) (hp : p ≤ sqMMaxDet R) :
    R^1006 * (R*p) ≤ (R^1000)^10000 := by
  refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (hp.trans (SqMdMaxDet hr)))).trans ?_
  rw [← pow_succ',← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (le_trans (by decide : 1 ≤ 1100) hr) (by decide)

lemma SqMdGroup_error (hr : 1100 ≤ R) (hn : R^895 ≤ n) :
    R^300 * R^480 ≤ n/100 := by
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mpr
  rw [← pow_add]
  refine (Nat.mul_le_mul_left _ (show 100 ≤ R by omega)).trans ?_
  rw [← pow_succ]
  exact (pow_le_pow_right₀ (le_trans (by decide : 1 ≤ 1100) hr) (by decide)).trans hn

lemma SqMdGroup_width (hr : 1100 ≤ R) :
    ((R^300:ℕ):ℝ)*(2/(R:ℝ)^470) ≤ 1/100 := by
  have hr' : (200:ℝ) ≤ R := by exact_mod_cast (show 200 ≤ R by omega)
  have hp : (0:ℝ) < R := by linarith
  rw [Nat.cast_pow,← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num),
    one_mul, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (by linarith : (2:ℝ)*100 ≤ R)
    (pow_nonneg hp.le 300)).trans ?_
  rw [← pow_succ]
  exact pow_le_pow_right₀ (by linarith) (by decide)

lemma SqMdGroup_growth (hr : 1100 ≤ R) (hn : R^880 < n) :
    R * R^1006 < R^299 * n := by
  rw [← pow_succ']
  have hp : 0 < R := lt_of_lt_of_le (by decide : 0 < 1100) hr
  refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left hn (show 0 < R^299 by positivity))
  rw [← pow_add]
  exact pow_le_pow_right₀ (show 1 ≤ R from hp) (by decide)

lemma SqMdTimes_three {k : ℕ} (hr : 3 ≤ R) : 3 * R^k ≤ R^(k+1) := by
  rw [pow_succ']
  exact Nat.mul_le_mul_right _ hr

lemma SqMdGroup_radius (hr : 1100 ≤ R) : 3*R^299 ≤ R^300 := by
  rw [show (300:ℕ) = 299+1 by decide]
  exact SqMdTimes_three (k:=299) (le_trans (by decide : 3 ≤ 1100) hr)

end
end




section
open Filter Finset
open scoped BigOperators Pointwise Classical

section

variable {W I A : Type*} [Fintype I] [Fintype A] {B R p : ℕ} {S : Finset W}
  {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle} {ψ : P.ι → A → ℝ}
  {w : W → I → SqMdDraw A B} {Y : W → ℕ}
  {D H c : ℝ} {F : Finset UnitAddCircle}

structure SqMdGradeCost (R : ℕ) (D H c : ℝ) : Prop where
  large : 1100 ≤ R
  nonneg : 0 ≤ D
  size : 0 < c
  localPrice : SqMdPrice (R^1000) D 1 (880/1000) 0 (895/1000) (1/2)
  orderPrice : SqMdPrice (R^1000) D H (915/1000) (1/10) 1 c

theorem SqMdGradeCost_eventually (hd : 0 ≤ D) (hh : 0 ≤ H) (hc : 0 < c) :
    ∀ᶠ R : ℕ in atTop, SqMdGradeCost R D H c := by
  have ht : Tendsto (fun R : ℕ => R^1000) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [eventually_ge_atTop (1100:ℕ),ht.eventually (SqMdPrice_level hd),
    ht.eventually (SqMdPrice_order hd hh hc)] with R hr hl ho
  exact ⟨hr,hd,hc,hl,ho⟩

def SqMdRootTests (w : W → I → SqMdDraw A B) (S : Finset W) (Y : W → ℕ) (R : ℕ) (D : ℝ) :=
  SqMdLargeTests S Y (fun a i => SqMdHit a (w i))
    ((R^1000)^10000) (R^1006) (SqMdMeetingBound (R^1000) (Fintype.card I) D)

set_option maxRecDepth 16384 in
theorem SqMdGroup_floor
    (hc : SqMdGradeCost R D H c)
    (hg : SqMdGrade P g ψ (R^1000) (Fintype.card I) B (R^998))
    (hf : SqCgFamily (fun x : P.good => ζ x.val) F)
    (hp : 0 < p) (hmax : p ≤ sqMMaxDet R)
    (hden : SqCgDenoms (fun x : P.good => ζ x.val) R p)
    (hs : R^895 ≤ S.card)
    (hl : SqMdRootTests w S Y R D)
    (ha : SqMdApprox P g (fun x i => Y i • ζ x) ψ w S (SqMdAnglePrice (R^1000))) :
    R * R^1006 < R^299 * F.card := by
  have hr : 0 < R := lt_of_lt_of_le (by decide : 0 < 1100) hc.large
  have hε : 0 ≤ 2/(R:ℝ)^470 := div_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg _) _)
  have hw : 2/(R:ℝ)^470 ≤ 1/100 := by
    refine le_trans ?_ (SqMdGroup_width hc.large)
    exact le_mul_of_one_le_left hε (Nat.one_le_cast.mpr (pow_pos hr _))
  have he : R^480 ≤ S.card/100 := by
    exact (Nat.le_mul_of_pos_left _ (pow_pos hr _)).trans (SqMdGroup_error hc.large hs)
  have hsize : ((R^1000:ℕ):ℝ)^(895/1000:ℝ) ≤ S.card := by
    rw [SqMdThousand R (n:=895) (by norm_num)]
    exact_mod_cast hs
  have hb : R*p ≤ (R^1000)^10000 :=
    (Nat.le_mul_of_pos_left _ (pow_pos hr _)).trans (SqMdGroup_denom hc.large hmax)
  have h := SqMdAbundance hg hc.nonneg hc.localPrice hsize hl hf hr hp hb
    hden hε hw he (SqMdPure hg ha) ha
  rw [SqMdThousand R (n:=880) (by norm_num)] at h
  exact SqMdGroup_growth hc.large (by exact_mod_cast h)

omit [Fintype I] [Fintype A] in
lemma SqMdGroup_tests {d : ℕ} (hf : SqCgFamily (fun x : P.good => ζ x.val) F)
    (ht : ∀ x ∈ P.good, SqCgPass S Y (d • ζ x) (g x) (2/(R:ℝ)^470) (R^480)) :
    ∀ x ∈ SqCgDilate d (R^300 • F),
    SqCgTest S Y x (((R^300:ℕ):ℝ)*(2/(R:ℝ)^470)) (R^300*R^480) := by
  rw [SqCgDilate_sum]
  exact SqCgTest_sums (SqCgFamily_tests (τ:=fun x : P.good => g x.val)
    (SqCgFamily_dilate hf d) (div_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg _) _)) (fun x => ht x.val x.property))

end
end




section
open Finset
open scoped BigOperators Pointwise Classical

section

variable {W I A J : Type*} [Fintype I] [Fintype A] {B R p : ℕ} {S : Finset W}
  {P : SqTrLaw} {g ζ : P.ι → UnitAddCircle} {ψ : P.ι → A → ℝ}
  {w : W → I → SqMdDraw A B} {U : J → Finset W} {Y : J → W → ℕ}
  {D H c : ℝ} {d : J → ℕ} {Z : Finset J} {j₀ : J} {level : W → J}

structure SqMdActual (P : SqTrLaw) (g ζ : P.ι → UnitAddCircle) (R : ℕ)
    (Z : Finset J) (d : J → ℕ) (U : J → Finset W) (Y : J → W → ℕ)
    (G : Finset UnitAddCircle) (y : ℕ) : Prop where
  group : SqCgGroup G
  cap : G.card ≤ R^1006
  mem : ∀ x ∈ P.good, ζ x ∈ G
  residue : y < G.card
  order : R^915 < SqCgOrder G.card y
  near : ∀ x ∈ P.good, ‖y • ζ x + g x‖ ≤ 2/(R:ℝ)^470
  dvd : ∀ j ∈ Z, SqCgOrder G.card y ∣ (SqCgDilate (d j) G).card
  few : ∀ j ∈ Z, 20*(SqCgFail (U j) fun i => d j * Y j i ≡ y [MOD G.card]).card ≤ (U j).card

set_option maxRecDepth 16384 in
theorem SqMdActual_exists
    (hc : SqMdGradeCost R D H c)
    (hg : SqMdGrade P g ψ (R^1000) (Fintype.card I) B (R^998))
    (h₀ : j₀ ∈ Z) (hd₀ : d j₀ = 1)
    (hp : 0 < p) (hmax : p ≤ sqMMaxDet R)
    (hden : SqCgDenoms (fun x : P.good => ζ x.val) R p)
    (hlarge : ∀ j ∈ Z, R^895 ≤ (U j).card)
    (hl : ∀ j ∈ Z, SqMdRootTests w (U j) (Y j) R D)
    (hu : ∀ j ∈ Z, U j ⊆ S) (hj : ∀ j ∈ Z, ∀ i ∈ U j, level i = j)
    (hz : (Z.card:ℝ) ≤ H*((R^1000:ℕ):ℝ)^(1/10:ℝ))
    (hs : 3*c*((R^1000:ℕ):ℝ) ≤ ((∑ j ∈ Z, (U j).card:ℕ):ℝ))
    (ha : SqMdApprox P g (fun x i => Y (level i) i • (d (level i) • ζ x))
      ψ w S (SqMdAnglePrice (R^1000))) :
    ∃ G y, SqMdActual P g ζ R Z d U Y G y := by
  have hr : 0 < R := lt_of_lt_of_le (by decide : 0 < 1100) hc.large
  have hε : 0 ≤ 2/(R:ℝ)^470 := div_nonneg zero_le_two (pow_nonneg (Nat.cast_nonneg _) _)
  obtain ⟨F,hf⟩ := SqCgFamily_exists hr hp hden
  have hlocal (j : J) (h : j ∈ Z) :
      SqMdApprox P g (fun x i => Y j i • (d j • ζ x)) ψ w (U j) (SqMdAnglePrice (R^1000)) :=
    SqMdApprox_restrict (ζ:=fun x => d j • ζ x) ha (hu j h) (fun x _ i hi => by rw [hj j h i hi])
  have ht (j : J) (h : j ∈ Z) := SqMdPure hg (hlocal j h)
  have he (j : J) (h : j ∈ Z) := SqMdGroup_error hc.large (hlarge j h)
  have hne (j : J) (h : j ∈ Z) := card_pos.mp ((pow_pos hr _).trans_le (hlarge j h))
  have hlower (j : J) (h : j ∈ Z) := SqMdGroup_floor (ζ:=fun x => d j • ζ x)
    hc hg (SqCgFamily_dilate hf (d j)) hp hmax (SqCgDenoms_dilate hden (d j))
    (hlarge j h) (hl j h) (hlocal j h)
  have hw := SqMdGroup_width hc.large
  have hh : 0 < R^300 := pow_pos hr _
  obtain ⟨hG,hcap,_,y,hy,hnear,ho⟩ := SqCgAllLevels (τ:=fun x : P.good => g x.val)
    Z j₀ d U Y h₀ hd₀ hf hr hp hden hne (fun j h x => ht j h x.val x.property)
    hε he hw (fun j h => (hl j h).1) (pow_pos hr _) (SqMdGroup_denom hc.large hmax)
    (SqMdGroup_radius hc.large) hh hlower
  let G := R^300 • F
  have hmem (x : P.ι) (hx : x ∈ P.good) : ζ x ∈ G :=
    SqCgSeed (SqCgFamily_symm hf).1 hh (SqCgFamily_mem hf ⟨x,hx⟩)
  have ho' (j : J) (h : j ∈ Z) :
      SqCgOrder G.card y ∣ (SqCgDilate (d j) G).card ∧
        (SqCgFail (U j) fun i => d j * Y j i ≡ y [MOD G.card]).card ≤ 5*(R^300*R^480) := by
    unfold G
    rw [SqCgDilate_sum]
    exact ho j h
  have hb : G.card ≤ (R^1000)^10000 :=
    hcap.trans ((Nat.le_mul_of_pos_right _ (Nat.mul_pos hr hp)).trans
      (SqMdGroup_denom hc.large hmax))
  have hor := SqMdOrder hg hc.nonneg hc.size hc.orderPrice hl hG hb hmem
    (fun j h => SqMdGroup_tests hf (ht j h)) hw he ho' hu hj hz hs ha
  rw [SqMdThousand R (n:=915) (by norm_num)] at hor
  refine ⟨G,y,hG,hcap,hmem,hy,by exact_mod_cast hor,fun x hx => hnear ⟨x,hx⟩,
    fun j h => (ho' j h).1,?_⟩
  intro j h
  exact (Nat.mul_le_mul_left 20 (ho' j h).2).trans (by
    rw [← Nat.mul_assoc]
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 100)).mp (he j h)
      |>.trans' (Nat.mul_comm _ _).le)

end
end




section
open Finset
open scoped BigOperators Classical

section

variable {X Ω : Type} [AddCommGroup X] {P : SqTrLaw}
  {b : P.ι → X →+ UnitAddCircle} {L : X →+ ℤ} {R W p : ℕ} {u : ℝ}
  {z : P.ι → UnitAddCircle} {η : P.ι → ℝ}

structure SqMdReadout (P : SqTrLaw) (b : P.ι → X →+ UnitAddCircle) (L : X →+ ℤ)
    (R W : ℕ) (u : ℝ) (p : ℕ) (z : P.ι → UnitAddCircle) (η : P.ι → ℝ) : Prop where
  pos : 0 < p
  cap : p ≤ sqMMaxDet R
  den : SqCgDenoms (fun x : P.good => z x.val) R p
  small : ∀ x ∈ P.good, |η x| ≤ sqMMaxError R W * u
  eval : ∀ x ∈ P.good, ∀ v, b x v = L v • z x + (((L v:ℝ)*η x:ℝ) : UnitAddCircle)

theorem SqMdReadout_exists (h : sqMResult P b L R W u) :
    ∃ p z η, SqMdReadout P b L R W u p z η := by
  obtain ⟨p,hp,hmax,hlabel⟩ := h
  choose! n z η hn hn' hd hs he using fun x hx => hlabel (b x) (mem_image_of_mem b hx)
  refine ⟨p,z,η,hp,hmax,?_,hs,he⟩
  intro x
  exact ⟨_,hn x.val x.property, hn' x.val x.property, by
    rw [Nat.mul_comm]
    exact hd x.val x.property⟩

lemma SqMdReadout_close (h : SqMdReadout P b L R W u p z η) {x : P.ι} (hx : x ∈ P.good)
    (v : X) :
    ‖b x v - L v • z x‖ ≤ |(L v:ℝ)| * (sqMMaxError R W * u) := by
  rw [h.eval x hx v,add_sub_cancel_left]
  refine (SqMdReal_norm _).trans ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.small x hx) (abs_nonneg _)

lemma SqMdReadout_error (hr : 1100 ≤ R) (hu : 0 ≤ u) (v : X) :
    |(L v:ℝ)| * (sqMMaxError R W * u) ≤
      (R:ℝ)^601000*W * |(L v:ℝ)*u| := by
  have hh : (sqMMaxError R W:ℝ) ≤ (R:ℝ)^601000*W := by
    exact_mod_cast SqMdMaxError hr W
  rw [abs_mul, abs_of_nonneg hu, mul_left_comm ((R:ℝ)^601000*W)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hu) (abs_nonneg _)

variable {A I T J : Type*} [Fintype I] {B d₀ i : ℕ} {d : J → ℕ} {Y : J → T → ℕ}
    {level : T → J} {l : Ω → ℕ} {S : Finset T}
    {g : P.ι → UnitAddCircle} {f : P.ι → Ω → UnitAddCircle} {φ : P.ι → Ω → ℝ}
    {row : Ω → X} {s : T → Ω} {w : T → I → SqMdDraw A B}
    {ψ : P.ι → A → ℝ} {E δ : ℝ}

lemma SqMdReading_phase (h : SqMdReadout P b L R W u p z η)
    (hf : sqMDisplay P g b f φ row l i)
    (hl : ∀ a ∈ S, i ≤ l (s a))
    (hY : ∀ a ∈ S, L (row (s a)) = ((d₀*d (level a)*Y (level a) a:ℕ):ℤ))
    (hφ : ∀ x ∈ P.good, ∀ a ∈ S, φ x (s a) = SqMdEval (ψ x) (w a))
    (hsmall : ∀ a ∈ S, |(L (row (s a)):ℝ)| * (sqMMaxError R W * u) ≤ δ)
    (he : ∀ x ∈ P.good, (∑ a ∈ S, ‖f x (s a)‖) ≤ E)
    (hbudget : E+S.card*δ ≤ SqMdAnglePrice (R^1000)) :
    SqMdApprox P g (fun x a => Y (level a) a • (d (level a) • (d₀ • z x)))
      ψ w S (SqMdAnglePrice (R^1000)) := by
  intro x hx
  have hh (a : T) (ha : a ∈ S) :
      ‖Y (level a) a • (d (level a) • (d₀ • z x)) + g x +
      ((SqMdEval (ψ x) (w a):ℝ):UnitAddCircle)‖ ≤ ‖f x (s a)‖+δ := by
    have hc := (SqMdReadout_close h hx (row (s a))).trans (hsmall a ha)
    have hZ : L (row (s a)) • z x = Y (level a) a • (d (level a) • (d₀ • z x)) := by
      rw [hY a ha, natCast_zsmul, Nat.mul_comm _ (Y _ _), mul_smul,
        Nat.mul_comm d₀, mul_smul]
    rw [← hZ, hf x hx _ (hl a ha), hφ x hx a ha]
    refine le_trans ?_ (add_le_add le_rfl hc)
    refine le_trans ?_ (norm_sub_le _ _)
    exact le_of_eq (congrArg norm (by abel))
  refine (sum_le_sum hh).trans ?_
  rw [sum_add_distrib, sum_const, nsmul_eq_mul]
  exact (add_le_add_left (he x hx) _).trans hbudget

end
end




section
open Filter Finset
open scoped BigOperators Classical

section

variable {W : Type} {J : Type*} [Fintype J] [DecidableEq J] {T : Finset W}
  {R i u : ℕ} {l : W → J} {a : J → ℕ}

def SqMdFiber (T : Finset W) (l : W → J) (j : J) : Finset W :=
  T.filter fun w => l w = j

def SqMdLater (T : Finset W) (l : W → J) (a : J → ℕ) (i R : ℕ) : Finset J :=
  univ.filter fun j => i < a j ∧ R^895 ≤ (SqMdFiber T l j).card

def SqMdKeep (T : Finset W) (l : W → J) (a : J → ℕ) (i R : ℕ) : Finset W :=
  T.filter fun w => l w ∈ SqMdLater T l a i R

lemma SqMdLater_mem {j : J} :
    j ∈ SqMdLater T l a i R ↔ i < a j ∧ R^895 ≤ (SqMdFiber T l j).card := by
  simp [SqMdLater]

lemma SqMdKeep_sum (T : Finset W) (l : W → J) (a : J → ℕ) (i R : ℕ) :
    ∑ j ∈ SqMdLater T l a i R, (SqMdFiber T l j).card = (SqMdKeep T l a i R).card :=
  sum_card_fiberwise_eq_card_filter T (SqMdLater T l a i R) l

lemma SqMdKeep_fiber {j : J} (hj : j ∈ SqMdLater T l a i R) :
    SqMdFiber T l j ⊆ SqMdKeep T l a i R := by
  intro w hw
  obtain ⟨hw,hj'⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw,hj'.symm ▸ hj⟩

lemma SqMdKeep_tally (T : Finset W) (l : W → J) (a : J → ℕ) (i R : ℕ) :
    T.card ≤ sqMCumul T (a ∘ l) i + (SqMdKeep T l a i R).card + Fintype.card J * R^895 := by
  let Z := SqMdLater T l a i R
  let M := univ.filter fun j => (SqMdFiber T l j).card < R^895
  have hh : T ⊆ ((T.filter fun w => (a ∘ l) w ≤ i) ∪ SqMdKeep T l a i R) ∪
      (T.filter fun w => l w ∈ M) := by
    intro w hw
    by_cases h : a (l w) ≤ i
    · exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inl (mem_filter.mpr ⟨hw,h⟩))))
    rcases lt_or_ge (SqMdFiber T l (l w)).card (R^895) with hsize | hsize
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hw,mem_filter.mpr ⟨mem_univ _,hsize⟩⟩))
    · have hmem : l w ∈ Z := SqMdLater_mem.mpr ⟨lt_of_not_ge h,hsize⟩
      exact mem_union.mpr (Or.inl (mem_union.mpr (Or.inr (mem_filter.mpr ⟨hw,hmem⟩))))
  refine (card_le_card hh).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) ?_))
  rw [← sum_card_fiberwise_eq_card_filter]
  refine (sum_le_sum (s:=M) (fun j hj => (mem_filter.mp hj).2.le)).trans ?_
  rw [sum_const, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (card_le_univ M)

lemma SqMdKeep_size (h : sqMCumul T (a ∘ l) i ≤ 801*u) (hu : 1000*u ≤ T.card)
    (hsmall : 10*(Fintype.card J * R^895) ≤ T.card) :
    8*T.card ≤ 100 * ∑ j ∈ SqMdLater T l a i R, (SqMdFiber T l j).card := by
  rw [SqMdKeep_sum]
  have ht := SqMdKeep_tally T l a i R
  omega

lemma SqMdFirst (h : sqMCumul T (a ∘ l) i ≤ 801*u) (hu : 1000*u ≤ T.card)
    (hp : 0 < u) (hsmall : 10*(Fintype.card J * R^895) ≤ T.card) :
    ∃ j₀ ∈ SqMdLater T l a i R, ∀ j ∈ SqMdLater T l a i R, a j₀ ≤ a j := by
  have hne : (SqMdLater T l a i R).Nonempty := by
    by_contra! hne
    have hc := SqMdKeep_size h hu hsmall
    rw [hne, sum_empty] at hc
    omega
  exact exists_min_image _ a hne

end
end
