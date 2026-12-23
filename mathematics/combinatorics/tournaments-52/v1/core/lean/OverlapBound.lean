import Moments
set_option autoImplicit false
set_option grind.warning false
open Classical
noncomputable section
namespace EP

variable {V : Type} [G : Game V]

namespace Local
variable {i j w u v z : V} {d : Int}

def moment1 (W Y : V → Prop) := wt Y (fun u => num (fun w => W w ∧ D u w))
def moment2 (W Y : V → Prop) := twos Y (fun u v => num (fun w => W w ∧ R u v w))
def moment3 (W Y : V → Prop) := threes Y (fun u v z => num (fun w => W w ∧ T u v z w))
def blanks (W Y : V → Prop) := num (fun w => W w ∧ dots Y w = 0)
def cubic (k : Int) := 24 - 18*k + 6*(k*(k-1)) - k*(k-1)*(k-2)
def incExc (k : Int) := 6 - 6*k + 3*(k*(k-1)) - k*(k-1)*(k-2)

theorem low_cubic {k : Int} (a : 0 ≤ k) (b : k ≤ 4) :
    24 * I (k = 0) ≤ cubic k := by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 := by omega
  rcases H with rfl|rfl|rfl|rfl|rfl <;> simp [cubic,I]

theorem low_inc {k : Int} (a : 0 ≤ k) (b : k ≤ 3) :
    6 * I (k = 0) = incExc k := by
  have H : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases H with rfl|rfl|rfl|rfl <;> simp [incExc,I]

theorem cubic_bound (W Y : V → Prop) (h : ∀ w, W w → dots Y w ≤ 4) :
    24 * blanks W Y ≤ 24 * num W - 18 * moment1 W Y +
        6 * moment2 W Y - moment3 W Y := by
  have E := wt_le (P := W) (f := fun w => 24 * I (dots Y w = 0))
    (g := fun w => cubic (dots Y w))
    (fun w a => low_cubic (num_nn _) (h w a))
  rw [wt_mul,wt_I] at E
  unfold cubic at E
  rw [wt_sub,wt_add,wt_sub,wt_const,wt_mul,wt_mul,← sum1,← sum2,← sum3] at E
  rw [Int.mul_comm 24 (num W)]
  exact E

theorem misses (W Y : V → Prop) (h : num Y = 3) :
    6 * blanks W Y = 6 * num W - 6 * moment1 W Y +
        3 * moment2 W Y - moment3 W Y := by
  have lim (w : V) : dots Y w ≤ 3 := by
    rw [← h]
    exact num_le (P := fun i => Y i ∧ w ▷ i) (fun _ z => z.1)
  have E := wt_congr (P := W) (f := fun w => 6 * I (dots Y w = 0))
    (g := fun w => incExc (dots Y w))
    (fun w _ => low_inc (num_nn _) (lim w))
  rw [wt_mul,wt_I] at E
  unfold incExc at E
  rw [wt_sub,wt_add,wt_sub,wt_const,wt_mul,wt_mul,← sum1,← sum2,← sum3] at E
  rw [Int.mul_comm 6 (num W)]
  exact E

def comp (i j u k : V) := R i j k ∧ ¬ u ▷ k

theorem comp_size (h : Tight i j) (six : len i j u = 6) : num (comp i j u) = 5 := by
  have E := split_num (R i j) (fun k => u ▷ k)
  change len i j u + num (comp i j u) = _ at E
  rw [h.2] at E
  omega

theorem avoids (s : S4 V) (h : Tight i j) (six : len i j u = 6) (w : V) :
    dots (comp i j u) w ≤ 4 := by
  let Y := comp i j u
  obtain ⟨k,a,b,c⟩ := no_cover s i j u w
  have n : ¬ (Y k ∧ w ▷ k) := fun x => rev c x.2
  have le : num (fun t => (Y t ∧ w ▷ t) ∨ t = k) ≤ num Y := by
    apply num_le
    intro t ht
    rcases ht with e|rfl
    · exact e.1
    · exact ⟨a,rev b⟩
  rw [one_more (P := fun t => Y t ∧ w ▷ t) n,show num Y = 5 from comp_size h six] at le
  change dots Y w + 1 ≤ 5 at le
  change dots Y w ≤ 4
  omega

theorem comp_bound (s : S4 V) (h : Tight i j) (six : len i j u = 6) (W : V → Prop) :
    let Y := comp i j u
    24 * blanks W Y ≤ 24 * num W - 18 * moment1 W Y +
        6 * moment2 W Y - moment3 W Y :=
  cubic_bound W _ (fun w _ => avoids s h six w)

end Local
end EP
#print axioms EP.Local.misses
#print axioms EP.Local.comp_bound
