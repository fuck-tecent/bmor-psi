import Lean

open Lean Elab Command

namespace PaperPortInventory

private def belongsTo (moduleName : Name) (prefixName : String) : Bool :=
  let moduleText := moduleName.toString
  moduleText == prefixName || moduleText.startsWith (prefixName ++ ".")

private def declarationKind : ConstantInfo → Option String
  | .axiomInfo _ => some "axiom"
  | .thmInfo _ => some "theorem"
  | .defnInfo _ => some "definition"
  | .opaqueInfo _ => some "opaque"
  | .inductInfo _ => some "inductive"
  | _ => none

private def sortedNames (names : Array Name) : Array String :=
  (names.map Name.toString).qsort (· < ·)

elab "#paper_port_snapshot" modulePrefix:str outputPath:str : command => do
  let env ← getEnv
  let prefixName := modulePrefix.getString
  let mut declarations := #[]
  for (name, info) in env.constants do
    if isPrivateName name then continue
    let some idx := env.getModuleIdxFor? name | continue
    let some moduleName := env.allImportedModuleNames[idx.toNat]? | continue
    unless belongsTo moduleName prefixName do continue
    let some kind := declarationKind info | continue
    declarations := declarations.push (name, moduleName, kind, info)
  if declarations.isEmpty then
    throwError "No declarations found in imported modules matching {prefixName}"
  declarations := declarations.qsort fun a b => a.1.toString < b.1.toString
  let mut rows := #[]
  for (name, moduleName, kind, info) in declarations do
    let printedType ← liftTermElabM <|
      withOptions (fun opts => opts.setBool `pp.fullNames true) (Meta.ppExpr info.type)
    let body := info.value? (allowOpaque := true)
    let axioms ← collectAxioms name
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson moduleName.toString),
      ("kind", toJson kind),
      ("type", toJson printedType.pretty),
      ("typeDependencies", toJson (sortedNames info.type.getUsedConstants)),
      ("bodyDependencies", toJson (body.map fun expr => sortedNames expr.getUsedConstants)),
      ("axioms", toJson (sortedNames axioms)),
      ("usesSorry", toJson (axioms.contains `sorryAx))]
    rows := rows.push row.compress
  IO.FS.writeFile outputPath.getString (String.intercalate "\n" rows.toList ++ "\n")
  logInfo m!"Exported {rows.size} declarations from {prefixName}"

end PaperPortInventory
