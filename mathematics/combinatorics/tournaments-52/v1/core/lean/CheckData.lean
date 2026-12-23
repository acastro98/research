import Index52
set_option autoImplicit false
open EP.Flag EP.Audit EP.Audit.Mask

def main (args : List String) : IO Unit := do
  let [cap,small,special,large,rr,moves] := args
    | throw (IO.userError "expected two certificate/table pairs, catalogue and moves")
  let (p,b) ← readPair 4 cap small
  let (q,c) ← readPair 26 special large
  let T ← readEntries rr
  let W ← readFile moves (readList readMove)
  let x : Data := ⟨p,q,b,c,T,W⟩
  let t ← IO.monoMsNow
  IO.println s!"BEGIN checked data. {T.length} entries, {W.length} maps"
  (← IO.getStdout).flush
  unless checks x do throw (IO.userError "false flag or catalogue premise")
  IO.println s!"PASS EP.Audit.Mask.checks milliseconds {(←IO.monoMsNow)-t}"
  let keep := x.catalogue.zipIdx.filter (fun row => eligible row.1)
  IO.println s!"ELIGIBLE {keep.length}"
  for (s,index) in keep do
    let ids := (List.range 11).map (fun i => indexBits 11 (mat s i))
    IO.println s!"KEEP {index} {ids}"
  unless keep.length==551 && T.length==1223 && W.length==31405 do
    throw (IO.userError "unexpected catalogue dimensions")
  IO.println "BOTH SIGNED CHECKS AND CATALOGUE CHECK PASSED"
  IO.println "BEGIN VERIFIED INDEX"
  let states := x.catalogue.filter eligible
  let mut count := 0
  for s in states do
    let wins := (List.range 11).map (fun i => indexBits 11 (mat s i))
    IO.println s!"TYPE {wins}"
  for q in listed do
    let ms := masks q
    count := count + ms.length
    IO.println s!"COMMAND {q.d} {q.r} {q.c} {q.a} {q.b} {q.h} {ms}"
  IO.println s!"TOTAL {listed.length} {states.length} {count} {count*states.length}"
