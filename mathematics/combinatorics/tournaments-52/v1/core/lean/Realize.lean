import Place
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

open Direct

variable {L : List α} {r : Rel α}

theorem match_regular {f : α → Nat} {s : Matrix}
    (d : L.Nodup) (h : Iso L r (List.range 11) (rel s) f)
    (reg : ∀ a ∈ L, cnt L (fun i => r i a)=5) :
    ∀ a, a<11 → amount 11 (fun j => s j a)=5 := by
  intro a ha
  obtain ⟨i,u,rfl⟩ := h.onto a (List.mem_range.mpr ha)
  rw [←reg i u]
  symm
  apply h.total d List.nodup_range
  intro j hj
  simp only [unit_eq,h.ar hj u,rel]

theorem same_block {M N : Matrix} (P Q : Matrix)
    (e : ∀ i, i<5 → ∀ j, j<5 → N i j = M i j)
    (i j : Nat) (a : i<11) (b : j<11) :
    joined P Q M i j = joined P Q N i j := by
  unfold joined
  split
  · rfl
  split
  · rfl
  split
  · split
    · rfl
    · rw [e (i-1) (by omega) (j-6) (by omega)]
  · split
    · rw [e (j-1) (by omega) (i-6) (by omega)]
    · rfl

theorem realize (T : isGame L r) (sz : L.length=11)
    (reg : ∀ a ∈ L, cnt L (fun i => r i a)=5)
    (B : Book) (zero : (B 0).isEmpty=false)
    (up : ∀ i, i<7 → upCheck B i = true) :
    ∃ p ∈ B 5, ∃ q ∈ B 5, ∃ G ∈ completeSet (mat p) (mat q),
      ∃ f, Iso L r (List.range 11) (rel G) f := by
  have one : ∃ v, v ∈ L := by
    cases L with
    | nil => simp at sz
    | cons a t => exact ⟨a,.head _⟩
  obtain ⟨v,hv⟩ := one
  obtain ⟨a,b⟩ := parts_length T hv sz (reg v hv)
  obtain ⟨p,hp,f,A⟩ := covered B zero up 5 a (by decide)
    (part_games T (fun i => r i v))
  obtain ⟨q,hq,g,C⟩ := covered B zero up 5 b (by decide)
    (part_games T (r v))
  obtain ⟨e,H⟩ := putSides T hv A C
  obtain ⟨N,ok,E⟩ := margins _ _ _ (match_regular T.1 H reg)
  refine ⟨p,hp,q,hq,joined (mat p) (mat q) N,List.mem_map.mpr ⟨N,ok,rfl⟩,
    e,H.mem,H.onto,H.inj,?_⟩
  intro i hi j hj
  rw [H.ar hi hj]
  unfold rel
  rw [same_block (mat p) (mat q) E _ _ (List.mem_range.mp (H.mem i hi)) (List.mem_range.mp (H.mem j hj))]

end
end Audit
end EP
#print axioms EP.Audit.realize
