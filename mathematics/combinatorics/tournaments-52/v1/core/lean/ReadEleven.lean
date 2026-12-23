import Restrict
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Direct

def readEntry (line : String) : IO State := do
  let row ← (line.splitOn " ").mapM fun item => do
    let some v := item.toNat? | throw (IO.userError "bad catalogue integer")
    pure v
  unless row.length==16 do throw (IO.userError "bad catalogue length")
  unless (row.drop 5).all (· < 2048) do throw (IO.userError "catalogue mask too large")
  let bits := (row.drop 5).map fun v => ((List.range 11).map (fun i => v.testBit i)).toArray
  return ⟨bits.toArray,0,#[],#[]⟩

def readEntries (path : String) : IO (List State) := do
  let contents ← IO.FS.readFile path
  let L ← ((contents.splitOn "\n").filter (· != "")).mapM readEntry
  unless L.length==1223 do throw (IO.userError "bad catalogue size")
  return L

end Audit
end EP
