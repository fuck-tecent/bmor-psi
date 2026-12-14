import Conjectures.Goldbach.Ogp14SecondUnion14.SmallOrders

open OAI.NumberTheory.Transcendence Arith Local ArtinTwo Matrix
open scoped Classical Matrix
noncomputable section

namespace Conjectures.Goldbach.Ogp14SecondUnion14_aux

lemma unramified_trivial {grp : Type} [Group grp] (quot : GQ →* grp)
    (lc : IsLocallyConstant quot) (clean : ∀ prime, CleanAt quot prime) : ∀ elem, quot elem = 1 := by
  obtain ⟨field,inst,eq⟩ := exists_GK_eq quot.ker (lc.isOpen_fiber 1)
  have degree : Module.finrank ℚ field = 1 := by
    have pos : 0 < Module.finrank ℚ field := Module.finrank_pos
    by_contra ne
    have bound := NumberField.abs_discr_gt_two (K := field) (by omega)
    rw [← Int.natCast_natAbs] at bound
    obtain ⟨prime,hp,dvd⟩ := Nat.exists_prime_and_dvd (n := (NumberField.discr field).natAbs) (by omega)
    let _ : Fact prime.Prime := ⟨hp⟩
    refine (not_dvd_discr_iff prime field).mpr ?_ (Int.natCast_dvd.mpr dvd)
    intro emb elem mem
    rw [mem_localGal,eq,MonoidHom.mem_ker]
    exact clean ⟨prime,hp⟩ emb elem mem
  have top : quot.ker = ⊤ := Subgroup.index_eq_one.mp (by rw [← eq,index_GK,degree])
  exact fun elem => MonoidHom.mem_ker.mp (show elem ∈ quot.ker by rw [top]; trivial)

variable {ell : ℕ} [Fact ell.Prime]

def StableVector (vec : Vec ell) : Prop := ∀ elem : GQ,
  ∃ scalar : ZMod ell, (linearRep ell elem).val.mulVec vec = scalar • vec

def HasShear (ell : ℕ) [Fact ell.Prime] : Prop := ∃ mat ∈ (linearRep ell).range,
  mat ≠ 1 ∧ GeneralLinearGroup.det mat = 1 ∧ ∃ vec : Vec ell, vec ≠ 0 ∧ mat.val.mulVec vec = vec

lemma parallel_of_cross {left right : Vec ell} (nz : left ≠ 0)
    (cross : left 0 * right 1 - right 0 * left 1 = 0) :
    ∃ scalar : ZMod ell, right = scalar • left := by
  by_cases first : left 0 = 0
  · have second : left 1 ≠ 0 := by
      intro eq
      apply nz
      funext idx
      fin_cases idx <;> assumption
    have hz : right 0 = 0 := by simpa [first,second] using cross
    refine ⟨right 1 / left 1,?_⟩
    funext idx
    fin_cases idx <;> simp [first,hz,second]
  · refine ⟨right 0 / left 0,?_⟩
    funext idx
    fin_cases idx
    · simp [first]
    · change right 1 = right 0 / left 0 * left 1
      field_simp
      linear_combination cross

lemma shear_powers {sub : Subgroup (GLQ ell)} {row col : Fin 2} (diff : row ≠ col)
    {coeff : ZMod ell} (nz : coeff ≠ 0)
    (mem : SpecialLinearGroup.toGL (SpecialLinearGroup.transvection diff coeff) ∈ sub)
    (arg : ZMod ell) : SpecialLinearGroup.toGL (SpecialLinearGroup.transvection diff arg) ∈ sub := by
  have pow := sub.pow_mem mem (arg / coeff).val
  rwa [← map_pow,transPower,ZMod.natCast_zmod_val,div_mul_cancel₀ _ nz] at pow

lemma shear_axis {sub : Subgroup (GLQ ell)} {row col : Fin 2} (diff : row ≠ col)
    {mat : GLQ ell} (mem : mat ∈ sub) (ne : mat ≠ 1) (det : GeneralLinearGroup.det mat = 1)
    (fix : mat.val.mulVec (Pi.single row 1) = Pi.single row 1) (arg : ZMod ell) :
    SpecialLinearGroup.toGL (SpecialLinearGroup.transvection diff arg) ∈ sub := by
  rw [mulVec_single_one] at fix
  have fst : mat.val 0 row = (Pi.single row 1 : Vec ell) 0 := congrFun fix 0
  have snd : mat.val 1 row = (Pi.single row 1 : Vec ell) 1 := congrFun fix 1
  have determinant : mat.val.det = 1 := congrArg Units.val det
  rw [det_fin_two] at determinant
  have eq : mat = SpecialLinearGroup.toGL (SpecialLinearGroup.transvection diff (mat.val row col)) := by
    apply Units.ext
    change mat.val = (SpecialLinearGroup.transvection diff (mat.val row col) : Mat ell)
    rw [SpecialLinearGroup.transvection_coe]
    fin_cases row <;> fin_cases col <;> try exact (diff rfl).elim
    all_goals
      simp at fst snd
      simp [fst,snd] at determinant
      ext ii jj
      fin_cases ii <;> fin_cases jj <;> simp [fst,snd,determinant]
  refine shear_powers diff (coeff := mat.val row col) ?_ ?_ arg
  · intro zero
    rw [zero,SpecialLinearGroup.transvection_coeff_zero,map_one] at eq
    exact ne eq
  · rwa [← eq]

omit [Fact ell.Prime] in
lemma det_conj (changeMat mat : GLQ ell) :
    GeneralLinearGroup.det (MulAut.conj changeMat mat) = GeneralLinearGroup.det mat := by
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,mul_comm (GeneralLinearGroup.det changeMat),
    mul_inv_cancel_right]

lemma conj_fix (changeMat mat : GLQ ell) (vec : Vec ell)
    (fix : mat.val.mulVec vec = vec) :
    (MulAut.conj changeMat mat).val.mulVec (changeMat.val.mulVec vec) = changeMat.val.mulVec vec := by
  rw [MulAut.conj_apply,Units.val_mul,Units.val_mul,← mulVec_mulVec,matCancel,← mulVec_mulVec,fix]

theorem image_contains_special (shear : HasShear ell)
    (irr : ∀ vec : Vec ell, vec ≠ 0 → ¬ StableVector vec) :
    GeneralLinearGroup.det.ker ≤ (linearRep ell).range := by
  obtain ⟨mat,mem,ne,det,vec,nz,fix⟩ := shear
  have moves := irr vec nz
  unfold StableVector at moves
  push Not at moves
  obtain ⟨elem,out⟩ := moves
  let move := linearRep ell elem
  let nextVec := move.val.mulVec vec
  let basisMat : Mat ell := !![vec 0, nextVec 0; vec 1, nextVec 1]
  have ind : basisMat.det ≠ 0 := by
    intro eq
    rw [det_fin_two] at eq
    obtain ⟨scalar,same⟩ := parallel_of_cross (right := nextVec) nz eq
    exact out scalar same
  let basis := GeneralLinearGroup.mkOfDetNeZero basisMat ind
  let changeMat := MulAut.conj basis
  let sub := (linearRep ell).range.comap changeMat.toMonoidHom
  have symm : changeMat.symm = MulAut.conj basis⁻¹ := by
    apply MulEquiv.ext
    intro elt
    rw [show changeMat = MulAut.conj basis from rfl,MulAut.conj_symm_apply,MulAut.conj_apply,inv_inv]
  have axis {row col : Fin 2} (diff : row ≠ col) {shearMat : GLQ ell}
      (inside : shearMat ∈ (linearRep ell).range) (notId : shearMat ≠ 1)
      (unit : GeneralLinearGroup.det shearMat = 1)
      (fixed : shearMat.val.mulVec (basis.val.mulVec (Pi.single row 1)) = basis.val.mulVec (Pi.single row 1))
      (arg : ZMod ell) : SpecialLinearGroup.toGL (SpecialLinearGroup.transvection diff arg) ∈ sub := by
    refine shear_axis diff (mat := changeMat.symm shearMat) ?_ ?_ ?_ ?_ arg
    · change changeMat (changeMat.symm shearMat) ∈ (linearRep ell).range
      rwa [MulEquiv.apply_symm_apply]
    · exact fun eq => notId (changeMat.symm.injective (eq.trans (map_one _).symm))
    · rwa [symm,det_conj]
    · have lifted := conj_fix basis⁻¹ shearMat _ fixed
      rw [matCancel] at lifted
      rwa [symm]
  have allSpecial (special : SLQ ell) : SpecialLinearGroup.toGL special ∈ sub := by
    apply Matrix.SL2.transvection_induction (fun elt => SpecialLinearGroup.toGL elt ∈ sub) _ _ special
    · intro row col diff arg
      fin_cases row
      · refine axis diff mem ne det ?_ arg
        have eq : basis.val.mulVec (Pi.single 0 1) = vec := by
          rw [mulVec_single_one]
          funext idx
          fin_cases idx <;> rfl
        erw [eq]
        exact fix
      · have inside : move ∈ (linearRep ell).range := ⟨elem,rfl⟩
        refine axis diff (shearMat := MulAut.conj move mat)
          ((linearRep ell).range.mul_mem ((linearRep ell).range.mul_mem inside mem)
            ((linearRep ell).range.inv_mem inside)) (fun eq => ne ((MulAut.conj move).injective
              (eq.trans (map_one _).symm))) ((det_conj move mat).trans det) ?_ arg
        have eq : basis.val.mulVec (Pi.single 1 1) = nextVec := by
          rw [mulVec_single_one]
          funext idx
          fin_cases idx <;> rfl
        erw [eq]
        exact conj_fix move mat vec fix
    · intro left right hl hr
      rw [map_mul]
      exact sub.mul_mem hl hr
  intro elt inside
  have ker : changeMat.symm elt ∈ GeneralLinearGroup.det.ker := by
    rw [symm,MonoidHom.mem_ker,det_conj]
    exact inside
  rw [← SpecialLinearGroup.range_toGL_eq_ker_det] at ker
  obtain ⟨special,eq⟩ := ker
  have result : changeMat (SpecialLinearGroup.toGL special) ∈ (linearRep ell).range := allSpecial special
  rwa [eq,MulEquiv.apply_symm_apply] at result

theorem full_of_special (shear : HasShear ell)
    (irr : ∀ vec : Vec ell, vec ≠ 0 → ¬ StableVector vec) : Function.Surjective (linearRep ell) := by
  intro mat
  obtain ⟨emb,elem,_,eq⟩ := inertia_full ell (GeneralLinearGroup.det mat)
  let lift := resQ emb elem
  have ker : mat * (linearRep ell lift)⁻¹ ∈ GeneralLinearGroup.det.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,← eq]
    exact mul_inv_cancel _
  obtain ⟨pre,hpre⟩ := image_contains_special shear irr ker
  exact ⟨pre * lift,by rw [map_mul,hpre,inv_mul_cancel_right]⟩

end Conjectures.Goldbach.Ogp14SecondUnion14_aux
