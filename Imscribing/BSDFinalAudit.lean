import Lean
import Imscribing.Millennium.BSD
import Imscribing.Millennium.BSD_11a3_Selmer2
import Imscribing.Millennium.BSD_ABC_ThetaBridge
import Imscribing.Millennium.BSD_AnalyticLFunction
import Imscribing.Millennium.BSD_Complete_Witness
import Imscribing.Millennium.BSD_GateInhabitants
import Imscribing.Millennium.BSD_GeneralDescent
import Imscribing.Millennium.BSD_Global_Bridge
import Imscribing.Millennium.BSD_MathBridge
import Imscribing.Millennium.BSD_Resolution
import Imscribing.Millennium.BSD_Unconditional
import Imscribing.Millennium.BSD_Universal_Components
import Imscribing.Millennium.BSD_VariableChange
import Imscribing.Millennium.BSD_W11a1_Descent
import Imscribing.Millennium.BSD_W11a1_Modularity
import Imscribing.Millennium.BSD_Witness
import Imscribing.Millennium.TrilatticeBSD
import Imscribing.Millennium.TrilatticeBSD11a1Analytic
import Imscribing.Millennium.TrilatticeBSD11a1Fourier
import Imscribing.Millennium.TrilatticeBSD11a1Global
import Imscribing.Millennium.TrilatticeBSDArithmetic
import Imscribing.Millennium.TrilatticeBSDArithmeticGeometry
import Imscribing.Millennium.TrilatticeBSDCoreProofs
import Imscribing.Millennium.TrilatticeBSDLeadingTerm
import Imscribing.Millennium.TrilatticeBSDResolution
import Imscribing.Millennium.TrilatticeBSDUnconditional
import Imscribing.MillenniumParaconsistent.ParaconsistentBSD
import Imscribing.Millennium.BSD_AnalyticBase
import Imscribing.Millennium.BSD_LSeriesBugAudit
import Imscribing.Millennium.BSD_ArithmeticStrict
import Imscribing.Millennium.BSD_W11a1_ModularityBridge
import Imscribing.Millennium.BSD_GeneralDescentBridge

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let stdAxs : Array Name :=
    #[`propext, `Classical.choice, `Quot.sound, `Lean.ofReduceBool, `Lean.trustCompiler]
  let containsSub (s sub : String) : Bool := (s.splitOn sub).length != 1
  let isTargetMod (m : String) : Bool :=
    !m.startsWith "Mathlib." && !m.startsWith "Init." && !m.startsWith "Lean." &&
    !m.startsWith "Std." && !m.startsWith "Batteries." &&
    (containsSub m "BSD" || containsSub m "Selmer" || containsSub m "Mordell" ||
     containsSub m "Shafarevich" || containsSub m "Neron" || containsSub m "Weierstrass")
  let isAux (n : Name) : Bool :=
    let s := n.toString
    containsSub s "_private." || containsSub s "._proof_" || containsSub s "._unary" ||
    containsSub s ".eq_" || containsSub s ".match_" || containsSub s ".noConfusion" ||
    containsSub s ".sizeOf_spec" ||
    s.endsWith ".rec" || s.endsWith ".recOn" || s.endsWith ".casesOn" ||
    s.endsWith ".below" || s.endsWith ".ibelow" || s.endsWith ".brecOn" ||
    s.endsWith ".binductionOn" || s.endsWith ".inj" || s.endsWith ".injEq" ||
    s.endsWith ".mk"
  let pp (e : Expr) : CommandElabM String :=
    liftTermElabM do
      return (← Meta.ppExpr e).pretty

  let mut modNames : Array String := #[]
  for m in env.header.moduleNames do
    let ms := m.toString
    if isTargetMod ms && !modNames.contains ms then
      modNames := modNames.push ms
  modNames := modNames.qsort (fun a b => compare a b == .lt)
  logInfo m!"Target BSD modules loaded ({modNames.size}):\n{String.intercalate "\n" modNames.toList}"

  let mut entries : Array (String × Name × ConstantInfo) := #[]
  for (n, ci) in env.constants do
    if !isAux n then
      match ci with
      | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
      | _ =>
        let modName : String :=
          match env.getModuleIdxFor? n with
          | some idx =>
            match env.header.moduleNames[idx]? with
            | some m => m.toString
            | none => "<unknown>"
          | none => env.mainModule.toString
        if isTargetMod modName then
          entries := entries.push (modName, n, ci)

  entries := entries.qsort (fun a b =>
    if a.1 != b.1 then compare a.1 b.1 == .lt
    else compare a.2.1.toString b.2.1.toString == .lt)

  let mut customAxiomUses : Array String := #[]
  let mut lines : Array String := #[]
  for (modName, n, ci) in entries do
    let axs ← collectAxioms n
    let custom := axs.filter (fun a => !stdAxs.contains a)
    if !custom.isEmpty then
      customAxiomUses := customAxiomUses.push s!"{modName} :: {n} -> {custom.toList}"
    let tyStr ← pp ci.type
    let axTag := if custom.isEmpty then s!"std:{axs.toList}" else s!"CUSTOM:{custom.toList}"
    match ci with
    | .axiomInfo _ =>
      lines := lines.push s!"[AXIOM] {modName} :: {n} : {tyStr}"
    | .inductInfo iv =>
      let mut ctorStrs : List String := []
      for c in iv.ctors do
        if let some cci := env.find? c then
          ctorStrs := ctorStrs ++ [s!"  | {c} : {← pp cci.type}"]
      lines := lines.push s!"[IND] {modName} :: {n} : {tyStr}\n{String.intercalate "\n" ctorStrs}"
    | .defnInfo v =>
      if !containsSub modName "Fourier" then
        let valStr ← pp v.value
        let body := if valStr.length ≤ 1500 then valStr else s!"<body {valStr.length} chars>"
        lines := lines.push s!"[DEF] {modName} :: {n} [{axTag}] : {tyStr} := {body}"
      else
        lines := lines.push s!"[DEF] {modName} :: {n} [{axTag}] : {tyStr}"
    | .thmInfo _ =>
      lines := lines.push s!"[THM] {modName} :: {n} [{axTag}] : {tyStr}"
    | .opaqueInfo _ =>
      lines := lines.push s!"[OPAQUE] {modName} :: {n} [{axTag}] : {tyStr}"
    | _ => pure ()

  logInfo m!"Declarations with non-standard axioms ({customAxiomUses.size}):\n{String.intercalate "\n" customAxiomUses.toList}"
  for l in lines do
    logInfo m!"{l}"
