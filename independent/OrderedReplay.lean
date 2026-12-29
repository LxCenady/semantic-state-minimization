import OrderedWireReplay
import Lean.Data.Json

/-! Standalone JSON-lines replay of small finite ordered dictionaries.
Every line produces the complete sequence [index, decoded word, re-encoded rank].
Use only small synthetic examples, as enumeration is intentionally exhaustive. -/
namespace OrderedReplay
open Lean SSM.OrderedWorkload SSM.OrderedWorkload.Wire

def build (j : Json) : Except String (Book ℕ) := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "runs" | "colex" | "auto" =>
    let n ← j.getObjValAs? Nat "n"
    let s := Runs.compress (← j.getObjValAs? (List Nat) "pattern")
    if kind == "colex" then
      if s.isEmpty || !decide s.Nodup then throw "expected distinct nonempty cells"
      return ordinary .colex s n
    else if kind == "runs" then return ordinary .runs s n
    else return ordinary .auto s n
  | "weighted" | "anchors" =>
    let pairs := Runs.compress (← j.getObjValAs? (List (Nat × Nat)) "pairs")
    let x ← j.getObjValAs? (List Nat) "old"
    if kind == "weighted" then return conditionalBook false pairs x
    let a := Runs.compress (pairs.map Prod.fst)
    if !decide a.Nodup || !decide (List.Sublist (Runs.compress x) a) then
      throw "expected reachable old word and connected old cells"
    return conditionalBook true pairs x
  | _ => throw "unknown kind"

def replay (b : Book ℕ) : Json :=
  let table := (List.range b.states).map fun i =>
    let word := b.decode i
    Json.arr #[toJson i,toJson word,toJson (b.encode word)]
  Json.mkObj [("states",toJson b.states),("bits",toJson (Nat.clog 2 b.states)),
    ("rows",toJson table)]

end OrderedReplay

def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    if line.trim.isEmpty then continue
    match (Lean.Json.parse line).bind OrderedReplay.build with
    | .ok b => output.putStrLn (OrderedReplay.replay b).compress
    | .error e => output.putStrLn (Lean.Json.mkObj [("error",Lean.toJson e)]).compress
    output.flush
