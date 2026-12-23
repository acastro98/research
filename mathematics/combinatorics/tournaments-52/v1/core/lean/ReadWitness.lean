import ScalarRun
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

abbrev Read := StateT (List Int) (Except String)

def readI : Read Int := do
  let a :: l ← get | throw "early end"
  set l
  return a
def readN : Read Nat := do
  let a ← readI
  if a < 0 then throw "negative index"
  return a.toNat
def many {α : Type} (n : Nat) (r : Read α) : Read (List α) := do
  let mut out := []
  for _ in [:n] do
    out := (←r) :: out
  return out.reverse
def readList {α : Type} (r : Read α) : Read (List α) := do many (←readN) r
def readP (d : Nat) : Read (Poly d) := do
  let t ← readList (do return (←readI,←readList readN))
  if h : t.all (fun a => decide (a.2.length ≤ d)) = true then
    return ⟨t, fun a z => of_decide_eq_true (List.all_eq_true.mp h a z)⟩
  else throw "bad degree"
def readA {α : Type} (r : Read α) : Read (List (Atom α)) :=
  readList (do return ⟨←readN,←readN,←r⟩)
def readVec (n : Nat) : Read (Int → Int) := do
  let data := (←many n readI).toArray
  return (fun i => if i < 0 then 0 else data[i.toNat]?.getD 0)
def readC : Read (Int × Cert) := do
  let m ← readI
  let p1 ← readP 6
  let p2 ← readP 5
  let p3c ← readP 4
  let p3t ← readP 4
  let a1 ← readA (readVec 64)
  let a2 ← readA (readVec 16)
  let a3c ← readA (readVec 64)
  let a3t ← readA (readVec 64)
  let a4 := (←many 64 (readA (readP 1))).toArray
  return (m,⟨p1,p2,fun b => if b then p3t else p3c,a1,a2,
    fun b => if b then a3t else a3c,fun key => if key < 0 then [] else a4[key.toNat]?.getD []⟩)
def readFile {α : Type} (file : String) (r : Read α) : IO α := do
  let s ← IO.FS.readFile file
  let vs ← (s.splitOn "\n").filter (· != "") |>.mapM fun item => do
    let some v := item.toInt? | throw (IO.userError "bad integer")
    pure v
  match r.run vs with
  | .error msg => throw (IO.userError msg)
  | .ok (v,[]) => pure v
  | .ok _ => throw (IO.userError "extra data")

end Audit
end EP
