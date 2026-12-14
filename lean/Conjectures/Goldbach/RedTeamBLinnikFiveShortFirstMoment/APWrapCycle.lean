import Conjectures.Goldbach.RedTeamBLinnikFiveShortFirstMoment.APWrapSmooth

/- Cyclic translation on one residue class agrees with ordinary translation
   outside two intervals of total length at most twice the shift. -/
noncomputable section
open Finset
open scoped SchwartzMap
namespace Five.AP.Cyclic

variable {M T s s' : ℕ} [NeZero T] {v v' : ZMod T} {h : ℤ}

private def site (M s : ℕ) (t : ZMod T) : ℤ := (s:ℤ) + M*t.val

private theorem site_mem (hs : 0 < s) (hsM : s < M) (t : ZMod T) :
    0 < site M s t ∧ site M s t < ((M*T:ℕ):ℤ) := by
  have ht := Nat.mul_le_mul_left M (Nat.succ_le_of_lt t.val_lt)
  rw [Nat.mul_succ] at ht
  unfold site
  exact_mod_cast (show 0 < s + M*t.val ∧ s + M*t.val < M*T by omega)

private theorem site_inj (hs : 0 < M) (s : ℕ) (v : ZMod T) :
    Function.Injective (fun t => site M s (t+v)) := by
  intro t t' he
  have hev : M*(t+v).val = M*(t'+v).val := by
    unfold site at he
    exact_mod_cast add_left_cancel he
  exact add_right_cancel (ZMod.val_injective T (Nat.eq_of_mul_eq_mul_left hs hev))

private theorem site_add (M s : ℕ) (t v : ZMod T) :
    ((site M s (t+v)):ZMod (M*T)) =
      (s:ZMod (M*T)) + M*v.val + M*t.val := by
  have eq : (t+v).val ≡ t.val + v.val [MOD T] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_add]
    simp
  have eq' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (eq.mul_left' M)
  unfold site
  push_cast at eq' ⊢
  rw [eq']
  ring

private theorem site_shift
    (ha : (s' : ZMod (M*T)) + M*v'.val = (s : ZMod (M*T)) + M*v.val + h)
    (hs' : 0 < s') (hsM' : s' < M) (t : ZMod T)
    (hl : 0 ≤ site M s (t+v) + h) (hr : site M s (t+v) + h < ((M*T:ℕ):ℤ)) :
    site M s' (t+v') = site M s (t+v) + h := by
  have heq : ((site M s' (t+v')):ZMod (M*T)) =
      ((site M s (t+v)+h:ℤ):ZMod (M*T)) := by
    rw [Int.cast_add, site_add, site_add, ha]
    ring
  rw [ZMod.intCast_eq_intCast_iff] at heq
  obtain ⟨hp,hq⟩ := site_mem hs' hsM' (t+v')
  unfold Int.ModEq at heq
  rwa [Int.emod_eq_of_lt hp.le hq, Int.emod_eq_of_lt hl hr] at heq

omit [NeZero T] in
theorem unit_of_alignment (hsc : s'.Coprime M)
    (ha : (s' : ZMod (M*T)) + M*v'.val = (s : ZMod (M*T)) + M*v.val + h) :
    IsUnit ((s:ZMod M) + h) := by
  have hh := congrArg (ZMod.castHom (dvd_mul_right M T) (ZMod M)) ha
  simp only [map_add, map_mul, map_natCast, map_intCast, ZMod.natCast_self, zero_mul, add_zero] at hh
  rw [← hh]
  exact (ZMod.isUnit_iff_coprime _ _).mpr hsc

theorem transfer_bound {w : 𝓢(ℝ,ℂ)} {ε : ℝ} (hw : Cut w ε)
    (hs : 0 < s) (hsM : s < M) (hs' : 0 < s') (hsM' : s' < M)
    (ha : (s' : ZMod (M*T)) + M*v'.val = (s : ZMod (M*T)) + M*v.val + h)
    {f : ℤ → ℝ} (hnn : ∀ n, 0 ≤ f n) {B : ℝ}
    (hB : ∀ n : ℕ, 0 < n → n ≤ M*T → |f n| ≤ B) :
    (∑ t : ZMod T, f ((s:ℤ)+M*(t+v).val) * f ((s':ℤ)+M*(t+v').val)) ≤
      smooth w M s (M*T) f h + 2*(h.natAbs:ℝ)*B^2 := by
  let X := M*T
  have hx : 0 < X := Nat.mul_pos (hs.trans hsM) (NeZero.pos T)
  let I := Icc (-2*(X:ℤ)) (2*X)
  let bad := Icc (1:ℤ) (h.natAbs:ℤ) ∪ Icc ((X:ℤ)-h.natAbs) ((X:ℤ)-1)
  have hcard : bad.card ≤ 2*h.natAbs := by
    apply (card_union_le _ _).trans
    rw [Int.card_Icc, Int.card_Icc]
    omega
  let term (n : ℤ) := if (n:ZMod M) = s then
    (w ((n:ℝ)/X)).re * f n * f (n+h) else 0
  have hnn' (n : ℤ) : 0 ≤ term n := by
    unfold term
    split
    · exact mul_nonneg (mul_nonneg (hw.nn _) (hnn _)) (hnn _)
    · exact le_rfl
  have hb {r : ℕ} (hr : 0 < r) (hrM : r < M) (t : ZMod T) : f (site M r t) ≤ B := by
    unfold site
    rw [← Int.natCast_mul, ← Int.natCast_add]
    exact (le_abs_self _).trans (hB _ (by positivity) (GBLin.Fiber.Wrap.site_le hrM t))
  change (∑ t : ZMod T, f (site M s (t+v)) * f (site M s' (t+v'))) ≤
    (∑ n ∈ I, term n) + 2*(h.natAbs:ℝ)*B^2
  calc
    _ ≤ ∑ n ∈ I, (term n + if n ∈ bad then B^2 else 0) := by
      refine sum_le_sum_of_injOn (fun t => site M s (t+v))
        (site_inj (hs.trans hsM) s v).injOn ?_ ?_ ?_
      · intro n hn
        obtain ⟨t,_,rfl⟩ := mem_image.mp hn
        obtain ⟨hl,hr⟩ := site_mem hs hsM (t+v)
        change _ < (X:ℤ) at hr
        exact mem_Icc.mpr (by omega)
      · intro t _
        obtain ⟨hl,hr⟩ := site_mem hs hsM (t+v)
        change _ < (X:ℤ) at hr
        by_cases ht : site M s (t+v) ∈ bad
        · rw [ite_eq_left ht]
          refine le_add_of_nonneg_of_le (hnn' _) ?_
          rw [sq]
          exact mul_le_mul (hb hs hsM _) (hb hs' hsM' _) (hnn _)
            ((hnn _).trans (hb hs hsM (t+v)))
        · rw [ite_eq_right ht, add_zero]
          simp only [bad, mem_union, mem_Icc] at ht
          have he := site_shift ha hs' hsM' t (by omega) (by change _ < (X:ℤ); omega)
          have hc : ((site M s (t+v)):ZMod M) = s := by simp [site, ZMod.natCast_self]
          have hw1 : (w ((site M s (t+v):ℝ)/X)).re = 1 := by
            apply hw.one
            · positivity
            · rw [div_le_one (by positivity : 0 < (X:ℝ))]
              exact_mod_cast hr.le
          unfold term
          rw [ite_eq_left hc, hw1, one_mul, he]
      · intro n _ _
        exact add_nonneg (hnn' _) (by split <;> positivity)
    _ ≤ _ := by
      rw [sum_add_distrib]
      refine add_le_add le_rfl ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have hsub : I.filter (fun n => n ∈ bad) ⊆ bad := fun _ hn => (mem_filter.mp hn).2
      exact_mod_cast (card_le_card hsub).trans hcard

end Five.AP.Cyclic
