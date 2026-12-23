import Book
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

theorem choices_all (n : Nat) (p : Nat → Prop) :
    ∃ b ∈ choices n, ∀ i, i<n → (b i = true ↔ p i) := by
  induction n with
  | zero => exact ⟨_,.head _,fun i x => by omega⟩
  | succ n ih =>
    obtain ⟨f,h,E⟩ := ih
    refine ⟨fun i => if i=n then decide (p n) else f i,
      List.mem_flatMap.mpr ⟨f,h,?_⟩,?_⟩
    · cases decide (p n) <;> simp
    · intro i hi
      by_cases a : i=n
      · subst i; simp
      · simp [a,E i (by omega)]

def isGame (L : List α) (r : Rel α) :=
  L.Nodup ∧ (∀ a ∈ L, ∀ b ∈ L, r a b → ¬r b a) ∧
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → r a b ∨ r b a)

variable {n : Nat} {L : List α} {x : α} {r : Rel α} {f : α → Nat} {s : Matrix}

theorem extend_head (g : isGame (x :: L) r)
    (h : Iso L r (List.range n) (rel s) f) :
    ∃ b ∈ choices n, ∃ e, Iso (x :: L) r (List.range (n+1)) (rel (addPoint n s b)) e := by
  obtain ⟨b,hb,hit⟩ := choices_all n (fun i => ∃ a ∈ L, f a=i ∧ r x a)
  have old {a : α} (ha : a ∈ L) : f a < n := List.mem_range.mp (h.mem a ha)
  have gt {a : α} (ha : a ∈ L) : a ≠ x := by
    rintro rfl
    exact (List.nodup_cons.mp g.1).1 ha
  have law {a : α} (ha : a ∈ L) : b (f a) = true ↔ r x a := by
    rw [hit _ (old ha)]
    refine ⟨?_,fun t => ⟨a,ha,rfl,t⟩⟩
    rintro ⟨v,hv,eq,w⟩
    rwa [h.inj v hv a ha eq] at w
  let e (a : α) := if a=x then n else f a
  have ex : e x = n := by simp [e]
  have ey {a : α} (ha : a ∈ L) : e a = f a := if_neg (gt ha)
  refine ⟨b,hb,e,?_,?_,?_,?_⟩
  · intro a ha
    apply List.mem_range.mpr
    rcases List.mem_cons.mp ha with h|h
    · rw [h,ex]; omega
    · rw [ey h]; have := old h; omega
  · intro i hi
    have := List.mem_range.mp hi
    by_cases v : i=n
    · exact ⟨x,.head _,ex.trans v.symm⟩
    · obtain ⟨a,A,T⟩ := h.onto i (List.mem_range.mpr (by omega))
      exact ⟨a,.tail _ A,(ey A).trans T⟩
  · intro a ha c hc eq
    rcases List.mem_cons.mp ha with h1|h1 <;> rcases List.mem_cons.mp hc with h2|h2
    · exact h1.trans h2.symm
    · rw [h1,ex,ey h2] at eq
      have := old h2; omega
    · rw [h2,ex,ey h1] at eq
      have := old h1; omega
    · rw [ey h1,ey h2] at eq
      exact h.inj _ h1 _ h2 eq
  · intro a ha c hc
    rcases List.mem_cons.mp ha with h1|h1 <;> rcases List.mem_cons.mp hc with h2|h2
    · rw [h1,h2,ex]
      have nx : ¬r x x := fun a => g.2.1 x (.head _) x (.head _) a a
      simp [rel,addPoint,nx]
    · rw [h1,ex,ey h2]
      simp [rel,addPoint,Nat.ne_of_lt (old h2),law h2]
    · rw [h2,ex,ey h1]
      have v : r a x ↔ ¬ r x a :=
        ⟨g.2.1 a ha x (.head _),fun u => (g.2.2 a ha x (.head _) (gt h1)).resolve_right u⟩
      simp only [rel,addPoint,if_neg (Nat.ne_of_lt (old h1)),if_true,v,←law h1]
      cases b (f a) <;> decide
    · rw [ey h1,ey h2,h.ar h1 h2]
      simp [rel,addPoint,Nat.ne_of_lt (old h1),Nat.ne_of_lt (old h2)]

theorem covered (B : Book) (zero : (B 0).isEmpty = false)
    (up : ∀ i, i<7 → upCheck B i = true)
    (n : Nat) (size : L.length=n) (hi : n≤7) (g : isGame L r) :
    ∃ t ∈ B n, ∃ f, Iso L r (List.range n) (rel (mat t)) f := by
  induction n generalizing L with
  | zero =>
    have ex : ∃ t ∈ B 0, True := by
      cases u : B 0 with
      | nil => simp [u] at zero
      | cons t ts => exact ⟨t,.head _,trivial⟩
    obtain ⟨t,mt,_⟩ := ex
    rw [List.eq_nil_of_length_eq_zero size]
    refine ⟨t,mt,fun _ => 0,?_⟩
    constructor <;> simp
  | succ n ih =>
    cases L with
    | nil => simp at size
    | cons x L =>
      have old : isGame L r := ⟨(List.nodup_cons.mp g.1).2,
         fun a i b j => g.2.1 a (.tail _ i) b (.tail _ j),
         fun a i b j => g.2.2 a (.tail _ i) b (.tail _ j)⟩
      obtain ⟨s,ms,f,h⟩ := ih (by simpa using size) (by omega) old
      obtain ⟨b,hb,e,q⟩ := extend_head g h
      have A := up n (by omega)
      simp only [upCheck,List.all_eq_true] at A
      obtain ⟨t,mt,H,_⟩ := sound_move (A s ms b hb)
      exact ⟨t,mt,_,q.trans H⟩

end
end Audit
end EP
#print axioms EP.Audit.extend_head
#print axioms EP.Audit.covered
