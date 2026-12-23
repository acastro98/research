import Sound
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

def readMove : Read Move := do
  return ⟨←readN,(←readList readN).toArray⟩
def readBit : Read Bool := do
  let i ← readN
  if i>1 then throw "bad bit"
  return (i==1)
def readState (n : Nat) : Read State := do
  let v ← readI
  let g ← many n (do return (←many n readBit).toArray)
  return ⟨g.toArray,v,(←readList readMove).toArray,(←readList readMove).toArray⟩
def readB : Read (Int × Book) := do
  let m ← readI
  let b ← (List.range 8).mapM fun n => readList (readState n)
  return (m,fun i => b[i]?.getD [])

def readPair (m : Int) (cert table : String) : IO (Cert × Book) := do
  let (m₁,p) ← readFile cert readC
  let (m₂,B) ← readFile table readB
  unless m==m₁ && m==m₂ do throw (IO.userError "inconsistent parameter")
  return (p,B)

end Audit
end EP
