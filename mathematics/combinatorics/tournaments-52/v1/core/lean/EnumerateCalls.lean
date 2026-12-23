import LocalArithmetic
set_option autoImplicit false
set_option grind.warning false
namespace EP.Audit.Mask
open EP.Direct

structure Call where
  d : Int
  r : Int
  c : Int
  a : Int
  b : Int
  h : Int
deriving Repr, DecidableEq

def Call.accept (q : Call) : Prop := scheduled q.d q.r q.c q.a q.b q.h
set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 4000 in
def acceptD (q : Call) : Decidable q.accept := by
  unfold Call.accept scheduled
  infer_instance

def spanN (n : Nat) : List Int := (List.range (n+1)).map (fun i : Nat => (i:Int))
theorem inSpan {j : Int} {n : Nat} :
    j ∈ spanN n ↔ 0 ≤ j ∧ j ≤ (n:Int) := by
  simp only [spanN,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨i,h,rfl⟩;omega
  · intro h; exact ⟨j.toNat,by omega,by omega⟩

def menu : List Call :=
  ([3,4] : List Int).flatMap fun d =>
    (spanN 2).flatMap fun r =>
      (spanN 4).flatMap fun c =>
        (spanN 7).flatMap fun a =>
          (spanN 14).flatMap fun b =>
            (spanN 11).map fun h => ⟨d,r,c,a,b,h⟩

def listed := menu.filter fun q => @decide q.accept (acceptD q)

set_option maxHeartbeats 1000000 in
theorem limits (q : Call) (s : q.accept) :
    (q.d=3 ∨ q.d=4) ∧ (0 ≤ q.r ∧ q.r≤2) ∧ (0 ≤ q.c ∧ q.c≤4) ∧
    (0 ≤ q.a ∧ q.a≤7) ∧ (0 ≤ q.b ∧ q.b≤14) ∧ 1 ≤ q.h ∧ q.h≤11 := by
  unfold Call.accept scheduled at s
  omega

theorem exact_listing (q : Call) : q ∈ listed ↔ q.accept := by
  simp only [listed,List.mem_filter,decide_eq_true_eq]
  refine ⟨fun h => h.2,fun s => ⟨?_,s⟩⟩
  obtain ⟨hd,hr,hc,ha,hb,h⟩ := limits q s
  simp only [menu,List.mem_flatMap,List.mem_map,inSpan]
  exact ⟨q.d,by simpa using hd,q.r,hr,q.c,hc,q.a,ha,q.b,hb,q.h,by omega,rfl⟩

def bits (m : Nat) : Int := tot cols (fun i => if m.testBit i then 1 else 0)
def masks (q : Call) := words.filter fun m => decide (bits m = q.h)

theorem bits_true (m : Nat) : bits m = weight m := by
  unfold bits weight
  apply tot_congr
  intro i _
  by_cases b : m.testBit i=true
  · exact (if_pos b).trans (Ipos (show has m i from b)).symm
  · exact (if_neg b).trans (Ineg (show ¬has m i from b)).symm

theorem exact_masks (q : Call) (m : Nat) :
    m ∈ masks q ↔ m ∈ words ∧ weight m=q.h := by
  simp [masks,bits_true]

end EP.Audit.Mask
#print axioms EP.Audit.Mask.exact_listing
#print axioms EP.Audit.Mask.exact_masks
