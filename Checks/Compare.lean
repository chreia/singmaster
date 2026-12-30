import Lake.Check.Axioms
import Lake.Check.Compare

open Lake.Check

/-- Read two exports without loading either project into the Lean environment. -/
def main (args : List String) : IO Unit := do
  let [a, b] := args | throw <| IO.userError "expected CHALLENGE.ndjson SOLUTION.ndjson"
  let challenge ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk a .read)
  let solution ← LeanExport.parseStream <| .ofHandle (← IO.FS.Handle.mk b .read)
  let targets := #[`Singmaster.singmaster]
  let legal := #[`propext, `Quot.sound, `Classical.choice]
  -- Primitive names used in Lake.Check.primitiveTargets.
  let prim := #[`Nat.add, `Nat.sub, `Nat.mul, `Nat.pow, `Nat.gcd,
                `Nat.div, `Nat.mod, `Nat.beq, `Nat.ble, `Nat.land,
                `Nat.lor, `Nat.xor, `Nat.shiftLeft, `Nat.shiftRight, `String.ofList,
                `Char.ofNat, `List, `eagerReduce, `Nat, `String,
                `String.mk, `Char, `optParam, `autoParam, `semiOutParam,
                `outParam]
  IO.ofExcept <| compareAt challenge solution (targets ++ legal) #[] prim
  IO.println "Lake.Check.compareAt accepted Singmaster.singmaster"
  IO.ofExcept <| checkAxioms solution targets #[] legal
  IO.println "Lake.Check.checkAxioms accepted Singmaster.singmaster"
