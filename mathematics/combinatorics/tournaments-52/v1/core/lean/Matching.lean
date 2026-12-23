import Concrete
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

theorem atom_one {L : List α} (d : L.Nodup) {v : α} (h : v ∈ L) :
    tot L (fun i => I (i = v)) = 1 := by
  induction L with
  | nil => simp at h
  | cons a t ih =>
    rw [List.nodup_cons] at d
    rcases List.mem_cons.mp h with e|h
    · subst v
      rw [tot_cons,Ipos rfl,tot_congr t (g := fun _ => 0)
         (fun i hi => Ineg (show i ≠ a by rintro rfl; exact d.1 hi)),tot_zero,Int.add_zero]
    · have ne : a ≠ v := by rintro rfl; exact d.1 h
      rw [tot_cons,Ineg ne,Int.zero_add,ih d.2 h]

structure Iso (L : List α) (r : Rel α) (M : List β) (s : Rel β) (f : α → β) : Prop where
  mem : ∀ a ∈ L, f a ∈ M
  onto : ∀ b ∈ M, ∃ a ∈ L, f a = b
  inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b
  edge : ∀ a ∈ L, ∀ b ∈ L, r a b ↔ s (f a) (f b)

variable {L : List α} {M : List β} {N : List γ} {f : α → β} {g : β → γ}
  {r : Rel α} {s : Rel β} {t : Rel γ}

theorem Iso.equal (h : Iso L r M s f) {i j : α} (a : i ∈ L) (b : j ∈ L) :
    (i = j) = (f i = f j) := propext ⟨congrArg f,h.inj _ a _ b⟩
theorem Iso.ar (h : Iso L r M s f) {i j : α} (a : i ∈ L) (b : j ∈ L) :
    r i j = s (f i) (f j) := propext (h.edge _ a _ b)
theorem Iso.trans (h : Iso L r M s f) (k : Iso M s N t g) : Iso L r N t (g ∘ f) where
  mem a ha := k.mem _ (h.mem _ ha)
  onto b hb := by
    obtain ⟨v,hv,rfl⟩ := k.onto b hb
    obtain ⟨u,hu,rfl⟩ := h.onto v hv
    exact ⟨u,hu,rfl⟩
  inj a ha b hb eq := h.inj _ ha _ hb (k.inj _ (h.mem _ ha) _ (h.mem _ hb) eq)
  edge a ha b hb := (h.edge _ ha _ hb).trans (k.edge _ (h.mem _ ha) _ (h.mem _ hb))

theorem Iso.cut (h : Iso L r M s f) {v : α} (hv : v ∈ L) :
    Iso (trim L (fun i => i ≠ v)) r (trim M (fun j => j ≠ f v)) s f := by
  simp only [trim]
  constructor
  · intro a ha
    simp at ha ⊢
    exact ⟨h.mem _ ha.1,fun e => ha.2 (h.inj _ ha.1 _ hv e)⟩
  · intro b hb
    simp at hb ⊢
    obtain ⟨a,ma,rfl⟩ := h.onto b hb.1
    exact ⟨a,⟨ma,fun e => hb.2 (congrArg f e)⟩,rfl⟩
  · exact fun _ a _ b => h.inj _ (List.mem_filter.mp a).1 _ (List.mem_filter.mp b).1
  · exact fun _ a _ b => h.edge _ (List.mem_filter.mp a).1 _ (List.mem_filter.mp b).1

theorem Iso.total (h : Iso L r M s f) (d : L.Nodup) (e : M.Nodup)
    {A : α → Int} {B : β → Int} (v : ∀ a ∈ L, A a = B (f a)) :
    tot L A = tot M B := by
  calc
    _ = tot L (fun i => tot M (fun j => I (j = f i) * B (f i))) := by
      apply tot_congr
      intro i hi
      rw [tot_rmul,atom_one e (h.mem i hi),Int.one_mul,v i hi]
    _ = _ := by
      rw [tot_swap]
      apply tot_congr
      intro j hj
      obtain ⟨u,hu,rfl⟩ := h.onto j hj
      rw [tot_congr L (g := fun i => I (i = u)*B (f u)) (by
        intro i hi
        dsimp only
        by_cases H : i = u
        · subst i; simp [I]
        · rw [Ineg H,Ineg (show f u ≠ f i by
            intro eq; exact H (h.inj i hi u hu eq.symm)),Int.zero_mul,Int.zero_mul])]
      rw [tot_rmul,atom_one d hu,Int.one_mul]

end
end Audit
end EP
#print axioms EP.Audit.Iso.total
