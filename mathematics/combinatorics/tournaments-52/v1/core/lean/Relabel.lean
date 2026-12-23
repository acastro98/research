import Matching
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

variable {L : List α} {M : List β} {f : α → β} {r : Rel α} {s : Rel β}
  {a b c d : α}

theorem Iso.count1 (h : Iso L r M s f) (D : L.Nodup) (E : M.Nodup) (A : a ∈ L) :
    c1 L r a = c1 M s (f a) := by
  apply congrArg (· - (25 : Int))
  apply h.total D E
  intro i U
  simp only [h.ar U A]

theorem Iso.count2 (h : Iso L r M s f) (D : L.Nodup) (E : M.Nodup) (A : a ∈ L) (B : b ∈ L) :
    c2 L r a b = c2 M s (f a) (f b) := by
  apply congrArg (· - (12 : Int))
  apply h.total D E
  intro i U
  simp only [h.ar U A,h.ar U B]

theorem Iso.count3 (h : Iso L r M s f) (D : L.Nodup) (E : M.Nodup)
    (A : a ∈ L) (B : b ∈ L) (C : c ∈ L) :
    c3 L r a b c = c3 M s (f a) (f b) (f c) := by
  apply congrArg (· - (5 : Int))
  apply h.total D E
  intro i U
  simp only [h.ar U A,h.ar U B,h.ar U C]

theorem Iso.count4 (h : Iso L r M s f) (D : L.Nodup) (E : M.Nodup)
    (A : a ∈ L) (B : b ∈ L) (C : c ∈ L) (T : d ∈ L) :
    c4 L r a b c d = c4 M s (f a) (f b) (f c) (f d) := by
  apply congrArg (· - (1 : Int))
  apply h.total D E
  intro i U
  simp only [h.ar U A,h.ar U B,h.ar U C,h.ar U T]

theorem Iso.arc4 (h : Iso L r M s f) (A : a ∈ L) (B : b ∈ L) (C : c ∈ L) (T : d ∈ L) :
    arcs r a b c d = arcs s (f a) (f b) (f c) (f d) := by
  unfold arcs
  rw [h.ar A B,h.ar A C,h.ar A T,h.ar B C,h.ar B T,h.ar C T]
theorem Iso.dif4 (h : Iso L r M s f) (A : a ∈ L) (B : b ∈ L) (C : c ∈ L) (T : d ∈ L) :
    diff4 a b c d = diff4 (f a) (f b) (f c) (f d) := by
  simp only [diff4,diff3,Ne,h.equal A B,h.equal A C,h.equal A T,h.equal B C,h.equal B T,h.equal C T]

theorem Iso.fst (h : Iso L r M s f) (D : L.Nodup) (E : M.Nodup) (p : Cert) :
    F1 p r L = F1 p s M := by
  apply h.total D E
  intro a A
  unfold value1
  rw [h.count1 D E A]
  congr 2
  funext y
  apply h.total D E
  intro x X
  apply h.total D E
  intro i U
  apply h.total D E
  intro j J
  unfold extra1
  rw [h.dif4 A X U J,h.arc4 A X U J]

theorem Iso.snd (h : Iso L r M s f) (D : L.Nodup) (E : M.Nodup) (p : Cert) (m : Int) :
    F2 p m r L = F2 p m s M := by
  apply h.total D E
  intro a A
  apply h.total D E
  intro b B
  dsimp only [value2,z2,f2]
  rw [h.ar A B,h.count1 D E A,h.count1 D E B,h.count2 D E A B]
  congr 3
  funext y
  apply h.total D E
  intro x X
  apply h.total D E
  intro i U
  simp only [extra2,Ne,bits,h.ar X U,h.ar X A,h.ar X B,h.ar U A,h.ar U B,
    h.equal X A,h.equal X B,h.equal U A,h.equal U B]

theorem Iso.third (h : Iso L r M s f) (D : L.Nodup) (E : M.Nodup) (p : Cert) :
    F3 p r L = F3 p s M := by
  apply h.total D E
  intro a A
  apply h.total D E
  intro b B
  apply h.total D E
  intro c C
  have dec : decide (r a c) = decide (s (f a) (f c)) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,h.ar A C]
  simp only [value3,z3,dec,Ne,h.ar A B,h.ar B C,h.equal A C,h.count1 D E A,
    h.count1 D E B,h.count1 D E C,h.count2 D E A B,h.count2 D E A C,h.count2 D E B C,
    h.count3 D E A B C]
  congr 3
  funext y
  apply h.total D E
  intro x X
  apply h.total D E
  intro i U
  simp only [extra3,Ne,bits3,bits,h.ar X U,h.ar X A,h.ar X B,h.ar U A,h.ar U B,
    h.equal X A,h.equal X B,h.equal U A,h.equal U B,h.ar X C,h.ar U C,h.equal X C,h.equal U C]

theorem Iso.fourth (h : Iso L r M s f) (D : L.Nodup) (E : M.Nodup) (p : Cert) :
    F4 p r L = F4 p s M := by
  apply h.total D E
  intro a A
  apply h.total D E
  intro b B
  apply h.total D E
  intro c C
  apply h.total D E
  intro d T
  simp only [value4,z4,f4,h.dif4 A B C T,h.arc4 A B C T,
    h.count1 D E A,h.count1 D E B,h.count1 D E C,h.count1 D E T,
    h.count2 D E A B,h.count2 D E A C,h.count2 D E A T,
    h.count2 D E B C,h.count2 D E B T,h.count2 D E C T,
    h.count3 D E A B C,h.count3 D E A B T,h.count3 D E A C T,h.count3 D E B C T,
    h.count4 D E A B C T]

end
end Audit
end EP
#print axioms EP.Audit.Iso.snd
#print axioms EP.Audit.Iso.fourth
