import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChunks00To04
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChunks05To09
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChunks10To14
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChunks15To19
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChunks20To24
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChunks25To29
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChunks30To34
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChunks35To39
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChunks40To44
import Conjectures.EmberEdisonNumberTheory.BuchstabK3Regime2PrimeTable.Sieve.Regime2SlabBridge.SlabCertInstPrimeTableChunks45To49

namespace BuchstabSwitching.SieveInst

noncomputable section

open PrimeTable

def primeChunks : List (List ℕ) :=
  chunks00To04 ++
  chunks05To09 ++
  chunks10To14 ++
  chunks15To19 ++
  chunks20To24 ++
  chunks25To29 ++
  chunks30To34 ++
  chunks35To39 ++
  chunks40To44 ++
  chunks45To49

def primesLt27000 : List ℕ := primeChunks.flatten

lemma primesLt27000_chain_ok : checkPrimesChunks 1 primeChunks = true := by
  have h : checkPrimesChunks 1 (chunks00To04 ++ (chunks05To09 ++ (chunks10To14 ++ (chunks15To19 ++ (chunks20To24 ++ (chunks25To29 ++ (chunks30To34 ++ (chunks35To39 ++ (chunks40To44 ++ (chunks45To49 ++ [])))))))))) = true :=
    chunks00To04_ok ((chunks05To09 ++ (chunks10To14 ++ (chunks15To19 ++ (chunks20To24 ++ (chunks25To29 ++ (chunks30To34 ++ (chunks35To39 ++ (chunks40To44 ++ (chunks45To49 ++ [])))))))))) <|
    chunks05To09_ok ((chunks10To14 ++ (chunks15To19 ++ (chunks20To24 ++ (chunks25To29 ++ (chunks30To34 ++ (chunks35To39 ++ (chunks40To44 ++ (chunks45To49 ++ []))))))))) <|
    chunks10To14_ok ((chunks15To19 ++ (chunks20To24 ++ (chunks25To29 ++ (chunks30To34 ++ (chunks35To39 ++ (chunks40To44 ++ (chunks45To49 ++ [])))))))) <|
    chunks15To19_ok ((chunks20To24 ++ (chunks25To29 ++ (chunks30To34 ++ (chunks35To39 ++ (chunks40To44 ++ (chunks45To49 ++ []))))))) <|
    chunks20To24_ok ((chunks25To29 ++ (chunks30To34 ++ (chunks35To39 ++ (chunks40To44 ++ (chunks45To49 ++ [])))))) <|
    chunks25To29_ok ((chunks30To34 ++ (chunks35To39 ++ (chunks40To44 ++ (chunks45To49 ++ []))))) <|
    chunks30To34_ok ((chunks35To39 ++ (chunks40To44 ++ (chunks45To49 ++ [])))) <|
    chunks35To39_ok ((chunks40To44 ++ (chunks45To49 ++ []))) <|
    chunks40To44_ok ((chunks45To49 ++ [])) <|
    chunks45To49_ok ([]) <|
    checkPrimesChunks_tail_ok
  simpa only [primeChunks, List.append_assoc, List.append_nil] using h

theorem primesLt27000_pairwise_lt : primesLt27000.Pairwise (· < ·) :=
  (checkPrimesChunks_sound primeChunks 1 le_rfl primesLt27000_chain_ok).1

theorem primesLt27000_nodup : primesLt27000.Nodup :=
  primesLt27000_pairwise_lt.imp (fun {_ _} h => Nat.ne_of_lt h)

theorem mem_primesLt27000_iff {p : ℕ} : p ∈ primesLt27000 ↔ p < 27000 ∧ p.Prime := by
  have hs := checkPrimesChunks_sound primeChunks 1 le_rfl primesLt27000_chain_ok
  constructor
  · intro hp
    exact (hs.2.1 p hp).2
  · rintro ⟨hp27, hp_pr⟩
    by_contra hmem
    exact hs.2.2 p hp_pr.two_le hp27 hmem hp_pr

theorem oddPrimesBelow_eq_filter {z : ℕ} (hz : z ≤ 27000) :
    BuchstabSwitching.fullOddPrimesBelow z =
      (primesLt27000.filter (fun p => 3 ≤ p ∧ p < z)).toFinset := by
  ext p
  simp only [BuchstabSwitching.fullOddPrimesBelow_mem_iff, List.mem_toFinset, List.mem_filter,
    decide_eq_true_eq, mem_primesLt27000_iff]
  constructor
  · rintro ⟨hpz, hp_pr, hp2⟩
    exact ⟨⟨lt_of_lt_of_le hpz hz, hp_pr⟩, ⟨by omega, hpz⟩⟩
  · rintro ⟨⟨_, hp_pr⟩, ⟨hp3, hpz⟩⟩
    exact ⟨hpz, hp_pr, by omega⟩

def oddPrimesLt27000 : List ℕ := primesLt27000.drop 1

def smallOddPrimes40 : List ℕ :=
  [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
   79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179]

lemma smallOddPrimes40_eq_take : oddPrimesLt27000.take 40 = smallOddPrimes40 := rfl

lemma oddPrimesLt27000_cons : primesLt27000 = 2 :: oddPrimesLt27000 := rfl

lemma mem_oddPrimesLt27000_iff {p : ℕ} : p ∈ oddPrimesLt27000 ↔ p < 27000 ∧ p.Prime ∧ 3 ≤ p := by
  have hmem := @mem_primesLt27000_iff p
  rw [oddPrimesLt27000_cons, List.mem_cons] at hmem
  constructor
  · intro hp
    have h1 := hmem.mp (Or.inr hp)
    have hne : p ≠ 2 := fun h2 => by
      have hnd := primesLt27000_nodup
      rw [oddPrimesLt27000_cons, List.nodup_cons] at hnd
      exact hnd.1 (h2 ▸ hp)
    exact ⟨h1.1, h1.2, lt_of_le_of_ne h1.2.two_le hne.symm⟩
  · rintro ⟨hp27, hpr, hp3⟩
    rcases hmem.mpr ⟨hp27, hpr⟩ with rfl | hp
    · omega
    · exact hp

lemma oddPrimesLt27000_nodup : oddPrimesLt27000.Nodup := by
  have hnd := primesLt27000_nodup
  rw [oddPrimesLt27000_cons, List.nodup_cons] at hnd
  exact hnd.2

end

end BuchstabSwitching.SieveInst
