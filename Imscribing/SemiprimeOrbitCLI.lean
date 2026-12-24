/-
  SemiprimeOrbitCLI.lean
  Native command-line entry point for the kernel-verified semiprime
  factorizer in Imscribing.SemiprimeOrbit.

  Usage:
    semiprime_orbit N [maxRounds] [batchSize]

  Output on success:
    p q
  where p * q = N is checked by the FactorCert produced by
  MathematicalGarden.P4raFactorizer.factorStandalone.
  Output on failure:
    none
-/

import Imscribing.SemiprimeOrbit

open MathematicalGarden.P4raFactorizer

def parseNat (s : String) : Option Nat := s.toNat?

def emit {n : Nat} : Option (FactorCert n) → IO Unit
  | some cert => IO.println s!"{cert.p} {cert.q}"
  | none => IO.println "none"

def runY (args : List String) : IO Unit :=
  match yMembraneClock (Lean.Sixteen3.ofMask 6) with
  | none => IO.eprintln "Y clock certification failed" *> IO.Process.exit 3
  | some m =>
    match args with
    | [nStr] =>
      match parseNat nStr with
      | some n => emit (factorWithYMembrane m n)
      | none => IO.eprintln "invalid N" *> IO.Process.exit 2
    | [nStr, rStr] =>
      match parseNat nStr, parseNat rStr with
      | some n, some r => emit (factorWithYMembrane m n r)
      | _, _ => IO.eprintln "invalid arguments" *> IO.Process.exit 2
    | [nStr, rStr, bStr] =>
      match parseNat nStr, parseNat rStr, parseNat bStr with
      | some n, some r, some b => emit (factorWithYMembrane m n r b)
      | _, _, _ => IO.eprintln "invalid arguments" *> IO.Process.exit 2
    | _ => IO.eprintln "usage: semiprime_orbit y N [maxRounds] [batchSize]" *> IO.Process.exit 2

def runStandalone (args : List String) : IO Unit := do
  let ns := args
  match ns with
  | [nStr] =>
      match parseNat nStr with
      | some n =>
          match factorStandalone n with
          | some cert => IO.println s!"{cert.p} {cert.q}"
          | none => IO.println "none"
      | none => IO.eprintln "invalid N" *> IO.Process.exit 2
  | [nStr, rStr] =>
      match parseNat nStr, parseNat rStr with
      | some n, some r =>
          match factorStandalone n r with
          | some cert => IO.println s!"{cert.p} {cert.q}"
          | none => IO.println "none"
      | _, _ => IO.eprintln "invalid arguments" *> IO.Process.exit 2
  | [nStr, rStr, bStr] =>
      match parseNat nStr, parseNat rStr, parseNat bStr with
      | some n, some r, some b =>
          match factorStandalone n r b with
          | some cert => IO.println s!"{cert.p} {cert.q}"
          | none => IO.println "none"
      | _, _, _ => IO.eprintln "invalid arguments" *> IO.Process.exit 2
  | _ => IO.eprintln "usage: semiprime_orbit N [maxRounds] [batchSize]" *> IO.Process.exit 2

def main (args : List String) : IO Unit :=
  match args with
  | "y" :: rest => runY rest
  | _ => runStandalone args
