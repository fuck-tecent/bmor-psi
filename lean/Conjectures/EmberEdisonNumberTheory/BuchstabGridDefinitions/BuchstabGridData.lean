import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.BTab
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataPhiHiTabPart1
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataPhiHiTabPart2
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataPhiLoTabPart1
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataPhiLoTabPart2
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataWHiTabPart1
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataWHiTabPart2
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataWLoTabPart1
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataWLoTabPart2
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataphiHiTabPart1
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataphiHiTabPart2
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataphiLoTabPart1
import Conjectures.EmberEdisonNumberTheory.BuchstabGridDefinitions.DataphiLoTabPart2

/-
Visio-Vanitas and contributors.
https://github.com/Visio-Vanitas/buchstab-switching/blob/bd6b2eeb802459cd7be6f2c1a357faed43134ae9
Adapted for Goldbach Proofs.
-/

namespace OnePlusA.Numerics

def gridM : Nat := 500
def gridKMax : Nat := 9
def gridN : Nat := 4500
def cLoNat : Nat := 3562140000000
def cHiNat : Nat := 3562150000000

def PhiLoTab : BTab Nat := (.node 0 (.node 3562140000000 (.node 3562140000000 (.node 3562140000000 (.node 3562140000000 PhiLoTab_sub_31 PhiLoTab_sub_47) (.node 3562140000000 PhiLoTab_sub_39 PhiLoTab_sub_55)) (.node 3562140000000 (.node 3562140000000 PhiLoTab_sub_35 PhiLoTab_sub_51) (.node 3562140000000 PhiLoTab_sub_43 PhiLoTab_sub_59))) (.node 3562140000000 (.node 3562140000000 (.node 3562140000000 PhiLoTab_sub_33 PhiLoTab_sub_49) (.node 3562140000000 PhiLoTab_sub_41 PhiLoTab_sub_57)) (.node 3562140000000 (.node 3562140000000 PhiLoTab_sub_37 PhiLoTab_sub_53) (.node 3562140000000 PhiLoTab_sub_45 PhiLoTab_sub_61)))) (.node 3562140000000 (.node 3562140000000 (.node 3562140000000 (.node 3562140000000 PhiLoTab_sub_32 PhiLoTab_sub_48) (.node 3562140000000 PhiLoTab_sub_40 PhiLoTab_sub_56)) (.node 3562140000000 (.node 3562140000000 PhiLoTab_sub_36 PhiLoTab_sub_52) (.node 3562140000000 PhiLoTab_sub_44 PhiLoTab_sub_60))) (.node 3562140000000 (.node 3562140000000 (.node 3562140000000 PhiLoTab_sub_34 PhiLoTab_sub_50) (.node 3562140000000 PhiLoTab_sub_42 PhiLoTab_sub_58)) (.node 3562140000000 (.node 3562140000000 PhiLoTab_sub_38 PhiLoTab_sub_54) (.node 3562140000000 PhiLoTab_sub_46 PhiLoTab_sub_62)))))

def PhiHiTab : BTab Nat := (.node 0 (.node 3562150000000 (.node 3562150000000 (.node 3562150000000 (.node 3562150000000 PhiHiTab_sub_31 PhiHiTab_sub_47) (.node 3562150000000 PhiHiTab_sub_39 PhiHiTab_sub_55)) (.node 3562150000000 (.node 3562150000000 PhiHiTab_sub_35 PhiHiTab_sub_51) (.node 3562150000000 PhiHiTab_sub_43 PhiHiTab_sub_59))) (.node 3562150000000 (.node 3562150000000 (.node 3562150000000 PhiHiTab_sub_33 PhiHiTab_sub_49) (.node 3562150000000 PhiHiTab_sub_41 PhiHiTab_sub_57)) (.node 3562150000000 (.node 3562150000000 PhiHiTab_sub_37 PhiHiTab_sub_53) (.node 3562150000000 PhiHiTab_sub_45 PhiHiTab_sub_61)))) (.node 3562150000000 (.node 3562150000000 (.node 3562150000000 (.node 3562150000000 PhiHiTab_sub_32 PhiHiTab_sub_48) (.node 3562150000000 PhiHiTab_sub_40 PhiHiTab_sub_56)) (.node 3562150000000 (.node 3562150000000 PhiHiTab_sub_36 PhiHiTab_sub_52) (.node 3562150000000 PhiHiTab_sub_44 PhiHiTab_sub_60))) (.node 3562150000000 (.node 3562150000000 (.node 3562150000000 PhiHiTab_sub_34 PhiHiTab_sub_50) (.node 3562150000000 PhiHiTab_sub_42 PhiHiTab_sub_58)) (.node 3562150000000 (.node 3562150000000 PhiHiTab_sub_38 PhiHiTab_sub_54) (.node 3562150000000 PhiHiTab_sub_46 PhiHiTab_sub_62)))))

def phiLoTab : BTab Nat := (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 phiLoTab_sub_31 phiLoTab_sub_47) (.node 0 phiLoTab_sub_39 phiLoTab_sub_55)) (.node 0 (.node 0 phiLoTab_sub_35 phiLoTab_sub_51) (.node 0 phiLoTab_sub_43 phiLoTab_sub_59))) (.node 0 (.node 0 (.node 0 phiLoTab_sub_33 phiLoTab_sub_49) (.node 0 phiLoTab_sub_41 phiLoTab_sub_57)) (.node 0 (.node 0 phiLoTab_sub_37 phiLoTab_sub_53) (.node 0 phiLoTab_sub_45 phiLoTab_sub_61)))) (.node 0 (.node 0 (.node 0 (.node 0 phiLoTab_sub_32 phiLoTab_sub_48) (.node 0 phiLoTab_sub_40 phiLoTab_sub_56)) (.node 0 (.node 0 phiLoTab_sub_36 phiLoTab_sub_52) (.node 0 phiLoTab_sub_44 phiLoTab_sub_60))) (.node 0 (.node 0 (.node 0 phiLoTab_sub_34 phiLoTab_sub_50) (.node 0 phiLoTab_sub_42 phiLoTab_sub_58)) (.node 0 (.node 0 phiLoTab_sub_38 phiLoTab_sub_54) (.node 0 phiLoTab_sub_46 phiLoTab_sub_62)))))

def phiHiTab : BTab Nat := (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 phiHiTab_sub_31 phiHiTab_sub_47) (.node 0 phiHiTab_sub_39 phiHiTab_sub_55)) (.node 0 (.node 0 phiHiTab_sub_35 phiHiTab_sub_51) (.node 0 phiHiTab_sub_43 phiHiTab_sub_59))) (.node 0 (.node 0 (.node 0 phiHiTab_sub_33 phiHiTab_sub_49) (.node 0 phiHiTab_sub_41 phiHiTab_sub_57)) (.node 0 (.node 0 phiHiTab_sub_37 phiHiTab_sub_53) (.node 0 phiHiTab_sub_45 phiHiTab_sub_61)))) (.node 0 (.node 0 (.node 0 (.node 0 phiHiTab_sub_32 phiHiTab_sub_48) (.node 0 phiHiTab_sub_40 phiHiTab_sub_56)) (.node 0 (.node 0 phiHiTab_sub_36 phiHiTab_sub_52) (.node 0 phiHiTab_sub_44 phiHiTab_sub_60))) (.node 0 (.node 0 (.node 0 phiHiTab_sub_34 phiHiTab_sub_50) (.node 0 phiHiTab_sub_42 phiHiTab_sub_58)) (.node 0 (.node 0 phiHiTab_sub_38 phiHiTab_sub_54) (.node 0 phiHiTab_sub_46 phiHiTab_sub_62)))))

def WLoTab : BTab Nat := (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 WLoTab_sub_31 WLoTab_sub_47) (.node 0 WLoTab_sub_39 WLoTab_sub_55)) (.node 0 (.node 0 WLoTab_sub_35 WLoTab_sub_51) (.node 0 WLoTab_sub_43 WLoTab_sub_59))) (.node 0 (.node 0 (.node 0 WLoTab_sub_33 WLoTab_sub_49) (.node 0 WLoTab_sub_41 WLoTab_sub_57)) (.node 0 (.node 0 WLoTab_sub_37 WLoTab_sub_53) (.node 0 WLoTab_sub_45 WLoTab_sub_61)))) (.node 0 (.node 0 (.node 0 (.node 0 WLoTab_sub_32 WLoTab_sub_48) (.node 0 WLoTab_sub_40 WLoTab_sub_56)) (.node 0 (.node 0 WLoTab_sub_36 WLoTab_sub_52) (.node 0 WLoTab_sub_44 WLoTab_sub_60))) (.node 0 (.node 0 (.node 0 WLoTab_sub_34 WLoTab_sub_50) (.node 0 WLoTab_sub_42 WLoTab_sub_58)) (.node 0 (.node 0 WLoTab_sub_38 WLoTab_sub_54) (.node 0 WLoTab_sub_46 WLoTab_sub_62)))))

def WHiTab : BTab Nat := (.node 0 (.node 0 (.node 0 (.node 0 (.node 0 WHiTab_sub_31 WHiTab_sub_47) (.node 0 WHiTab_sub_39 WHiTab_sub_55)) (.node 0 (.node 0 WHiTab_sub_35 WHiTab_sub_51) (.node 0 WHiTab_sub_43 WHiTab_sub_59))) (.node 0 (.node 0 (.node 0 WHiTab_sub_33 WHiTab_sub_49) (.node 0 WHiTab_sub_41 WHiTab_sub_57)) (.node 0 (.node 0 WHiTab_sub_37 WHiTab_sub_53) (.node 0 WHiTab_sub_45 WHiTab_sub_61)))) (.node 0 (.node 0 (.node 0 (.node 0 WHiTab_sub_32 WHiTab_sub_48) (.node 0 WHiTab_sub_40 WHiTab_sub_56)) (.node 0 (.node 0 WHiTab_sub_36 WHiTab_sub_52) (.node 0 WHiTab_sub_44 WHiTab_sub_60))) (.node 0 (.node 0 (.node 0 WHiTab_sub_34 WHiTab_sub_50) (.node 0 WHiTab_sub_42 WHiTab_sub_58)) (.node 0 (.node 0 WHiTab_sub_38 WHiTab_sub_54) (.node 0 WHiTab_sub_46 WHiTab_sub_62)))))

end OnePlusA.Numerics
