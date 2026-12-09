import Laszlo.Checker.Parse
import Laszlo.Checker.Check

open Laszlo

/-- `laszlo_check DIR` runs exactly `check` on the certificate in DIR.
    `laszlo_check DIR --stages` runs the same component functions stage by stage with timings
    (development diagnostics; the acceptance verdict is the one of `check`). -/
def main (args : List String) : IO UInt32 := do
  let dir : System.FilePath := args.headD "."
  let stages := args.contains "--stages"
  let t0 ← IO.monoMsNow
  let el := fun () => do return s!"{((← IO.monoMsNow) - t0) / 1000} s"
  let c ← Parse.readCert dir (fun s => IO.println s)
  IO.println s!"certificate read: {c.levels.size} levels, {c.blocks.size} blocks  ({← el ()})"
  if !stages then
    let ok := check c
    let t ← el ()
    IO.println (if ok then s!"ACCEPTED  ({t})" else s!"REJECTED  ({t})")
    return (if ok then 0 else 1)
  let kt := collectKeys c
  IO.println s!"keys: {kt.keys.size}  ({← el ()})"
  let K := kt.keys.size
  let idxs := c.levels.map (fun L => L.idxTab kt)
  let okIdx := idxs.all (fun t => t.all (· < K))
  IO.println s!"index tables: sizes {idxs.toList.map (·.size)}, all found: {okIdx}  ({← el ()})"
  let okLevels := c.levels.all (fun L => L.twoTerms && L.r ≤ 6)
  let okTgt := targetComm.all (fun x => keyIdx kt (targetDiag 8 x) < K) &&
    targetD.all (fun x => keyIdx kt (targetDiag 6 x) < K)
  IO.println s!"levels ok {okLevels}, target keys found {okTgt}"
  let mut total : Array Rat := Array.replicate K 0
  let mut allOk := true
  for blk in c.blocks do
    let tb ← IO.monoMsNow
    match blockContribution c K idxs blk with
    | some a =>
      total := addArr total a
      IO.println s!"block ({blk.r}, {blk.name}): ok, {((← IO.monoMsNow) - tb)} ms  ({← el ()})"
    | none =>
      allOk := false
      IO.println s!"block ({blk.r}, {blk.name}): FAILED (representation or positive-definiteness check)  ({← el ()})"
  let tgt := targetAcc kt
  let bad := (List.range K).filter (fun k => total.getD k 0 != tgt.getD k 0)
  IO.println s!"target nonzero keys: {((List.range K).filter (fun k => tgt.getD k 0 != 0)).length}; mismatching keys: {bad.length}"
  for k in bad.take 5 do
    IO.println s!"  key {k}: certificate {total.getD k 0}, target {tgt.getD k 0}"
  let ok := okIdx && okLevels && okTgt && allOk && bad.isEmpty
  let t ← el ()
  IO.println (if ok then s!"all stages passed  ({t})" else s!"FAILED  ({t})")
  return (if ok then 0 else 1)
