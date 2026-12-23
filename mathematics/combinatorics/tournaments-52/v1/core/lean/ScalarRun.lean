import Decision
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

abbrev Player := Bool × Int
def nums (n : Nat) := (List.range n).map Int.ofNat
def actors (m : Int) : List Player :=
  ([false,true].flatMap fun b => (nums 27).map fun a => (b,a)).filter fun v =>
    @decide (player m v.1 v.2) (by unfold player; infer_instance)
def links (a b : Player) : List Int :=
  (nums 39).filter fun x =>
    @decide (edge a.1 b.1 a.2 b.2 x) (by unfold edge law2; infer_instance)
def legal3 (t : Bool) (a b c : Player) (x y z u : Int) :=
  if t then @decide (law3 49 (25+a.2) (24+b.2) (23+c.2) (12+x) (12+y) (11+z) (5+u))
        (by unfold law3; infer_instance)
  else @decide (law3 49 (24+a.2) (24+b.2) (24+c.2) (12+x) (12+y) (12+z) (5+u))
        (by unfold law3; infer_instance)
def checkOne (m : Int) (p : Cert) :=
  (actors m).all (fun a => decide (0 ≤ eval p.p1 [a.2]))
def checkTwo (m : Int) (p : Cert) :=
  (actors m).all fun a => (actors m).all fun b =>
    (links a b).all fun x => decide (0 ≤ eval p.p2 [a.2,b.2,x])
def linkSide (t : Bool) (a c : Player) := if t then links a c else links c a
def checkThree (m : Int) (p : Cert) (t : Bool) :=
  (actors m).all fun a => (actors m).all fun b =>
    let X := links a b
    (actors m).all fun c =>
      let Y := linkSide t a c
      let Z := links b c
      X.all fun x => Y.all fun y => Z.all fun z => (nums 46).all fun u =>
        !legal3 t a b c x y z u || decide (0 ≤ eval (p.p3 t) [a.2,b.2,c.2,x,y,z,u])

def signs (m : Int) (p : Cert) :=
  checkOne m p && checkTwo m p && checkThree m p false && checkThree m p true

theorem mem_nums {n : Nat} {x : Int} (a : 0 ≤ x) (b : x < n) : x ∈ nums n :=
  List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr (by omega),Int.toNat_of_nonneg a⟩

theorem actor {m : Int} {A : Prop} [Decidable A] {a : Int} (h : player m A a) :
    (decide A, a) ∈ actors m := by
  have bd : a < 27 := by unfold player at h; omega
  unfold actors
  apply List.mem_filter.mpr
  exact ⟨List.mem_flatMap.mpr ⟨decide A,by cases decide A <;> simp,List.mem_map.mpr
    ⟨a,mem_nums (n := 27) h.1 bd,rfl⟩⟩,by simpa only [decide_eq_true_eq] using h⟩

theorem link {A B : Prop} [Decidable A] [Decidable B] {a b x : Int}
    (h : edge A B a b x) : x ∈ links (decide A,a) (decide B,b) := by
  have bd : x < 39 := by unfold edge law2 at h; omega
  exact List.mem_filter.mpr ⟨mem_nums (n := 39) h.1 bd,by simpa only [decide_eq_true_eq] using h⟩

theorem linked {A B : Prop} {a b x u : Int}
    (h : edge A B a b x) (v : 0 ≤ u) (l : 5+u ≤ 12+x) :
    u ∈ nums 46 := by
  apply mem_nums v
  unfold edge law2 at h
  omega

theorem signs_ok {m : Int} (p : Cert) (h : signs m p = true) : Scalar m p := by
  classical
  simp only [signs,checkOne,checkTwo,checkThree,Bool.and_eq_true,List.all_eq_true,
    decide_eq_true_eq,Bool.or_eq_true] at h
  obtain ⟨⟨⟨one,two⟩,cy⟩,tr⟩ := h
  refine ⟨fun A a r => one _ (actor r),fun A B a b x r s t => two _ (actor r) _ (actor s) x (link t),?_⟩
  intro t A B C a b c x y z u j k l q
  cases t
  · rcases q with ⟨X,Z,nn,left,T⟩
    have H := cy _ (actor j) _ (actor k) _ (actor l) _ (link X) _ (link left) _
      (link Z) _ (linked X nn T.1)
    have ok : legal3 false (decide A,a) (decide B,b) (decide C,c) x y z u = true := by
      simpa only [legal3,Bool.false_eq_true,if_false,decide_eq_true_eq] using T
    exact H.resolve_left (by rw [ok]; decide)
  · rcases q with ⟨X,Z,nn,left,T⟩
    have H := tr _ (actor j) _ (actor k) _ (actor l) _ (link X) _ (link left) _
      (link Z) _ (linked X nn T.1)
    have ok : legal3 true (decide A,a) (decide B,b) (decide C,c) x y z u = true := by
      simpa only [legal3,if_true,decide_eq_true_eq] using T
    exact H.resolve_left (by rw [ok]; decide)

end Audit
end EP
#print axioms EP.Audit.signs_ok
