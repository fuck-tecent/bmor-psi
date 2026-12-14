import Conjectures.Goldbach.FixedDiameterClusterPowerExceptions.Scales

/-! Geometry of the two shifted prime arguments on the selected interval. -/

namespace FixedCluster

def leftRoots (K U : ℕ) (i : Fin K) : ℤ := -((U*i.val : ℕ) : ℤ)
def rightRoots {k K : ℕ} (U : ℕ) (ι : Fin k ↪ Fin K) (i : Fin k) : ℤ :=
  ((U*(ι i).val : ℕ) : ℤ)

private theorem shifts_separate {K U D p : ℕ} (hU : 0 < U) (hD : U*K ≤ D)
    (hp : D < p) (i j : Fin K) (hij : i ≠ j) :
    ¬(p : ℤ) ∣ ((U*i.val : ℕ) : ℤ) - ((U*j.val : ℕ) : ℤ) := by
  intro hd
  have hm : U*j.val ≡ U*i.val [MOD p] := Nat.modEq_iff_dvd.mpr hd
  have hb (l : Fin K) : U*l.val < p :=
    ((Nat.mul_le_mul_left U l.isLt.le).trans hD).trans_lt hp
  exact hij (Fin.ext (Nat.eq_of_mul_eq_mul_left hU (hm.eq_of_lt_of_lt (hb j) (hb i)).symm))

theorem leftRoots_sep {K U D : ℕ} (hU : 0 < U) (hD : U*K ≤ D) :
    ∀ p : ℕ, p.Prime → D < p → ∀ i j : Fin K, i ≠ j →
      ¬(p : ℤ) ∣ leftRoots K U i - leftRoots K U j := by
  intro p _ hp i j hij hd
  apply shifts_separate hU hD hp j i hij.symm
  simpa only [leftRoots,neg_sub_neg] using hd

theorem rightRoots_sep {k K U D : ℕ} (ι : Fin k ↪ Fin K) (hU : 0 < U) (hD : U*K ≤ D) :
    ∀ p : ℕ, p.Prime → D < p → ∀ i j : Fin k, i ≠ j →
      ¬(p : ℤ) ∣ rightRoots U ι i - rightRoots U ι j := by
  intro p _ hp i j hij
  exact shifts_separate hU hD hp (ι i) (ι j) (fun h => hij (ι.injective h))

theorem shift_geometry {K U D R X N a b n : ℕ}
    (hU : U = (2*K).factorial) (hR : 100*R ≤ X) (hK : U*K ≤ X/100)
    (hX : 100 ≤ X) (hN : X ≤ N) (hN' : N ≤ 2*X)
    (hm : N % primorial D = a % primorial D)
    (hb : b ∈ wheelShifts K D a) (hn : n ∈ starts X (primorial D) b) (i : Fin K) :
    n+U*i.val ≤ 2*X ∧ n+U*i.val < N ∧ R < n+U*i.val ∧
      (n+U*i.val).Coprime (primorial D) ∧ R < N-n-U*i.val ∧
      (N-n-U*i.val).Coprime (primorial D) := by
  subst U
  obtain ⟨hl,hu,hb'⟩ := mem_starts.mp hn
  have hstep := (Nat.mul_le_mul_left _ i.isLt.le).trans hK
  have hlt : n+(2*K).factorial*i.val < N := by omega
  obtain ⟨hc,hc'⟩ := wheelShifts_coprime hb i.isLt hm hb' hlt.le
  exact ⟨hlt.le.trans hN',hlt,by omega,hc,by omega,by rwa [Nat.sub_sub]⟩

theorem leftRoots_sub {K : ℕ} (U n : ℕ) (i : Fin K) :
    (n : ℤ) - leftRoots K U i = ((n+U*i.val : ℕ) : ℤ) := by
  rw [leftRoots,sub_neg_eq_add,Nat.cast_add]

theorem rightRoots_sub {k K U N n : ℕ} (ι : Fin k ↪ Fin K) (i : Fin k)
    (hle : n+U*(ι i).val ≤ N) :
    ((N-n : ℕ) : ℤ) - rightRoots U ι i = ((N-n-U*(ι i).val : ℕ) : ℤ) := by
  exact (Nat.cast_sub (show U*(ι i).val ≤ N-n by omega)).symm

end FixedCluster
