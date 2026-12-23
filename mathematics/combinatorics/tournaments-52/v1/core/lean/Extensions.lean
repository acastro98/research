import TotalBands
set_option autoImplicit false
set_option grind.warning false
namespace EP
namespace Audit
open Flag Sample

open Classical
noncomputable section
variable {α β γ : Type}

open Direct

namespace Mask

namespace Instance
variable (D : Instance) {m z i j k p u : Nat}

def delta (n : Int) := 6-n
def debit (n : Int) := delta n*(9-delta n)/2
def cost (L : Mass) (F : Int → Int) (z : Nat) :=
  tot words (fun m => L m * I (sub z m) * F (weight m))
def load (L : Mass) := cost L delta
def fee (L : Mass) := cost L debit

theorem internal_links {k : Int} (z : Nat)
    (F : Int) (h : ∀ m, weight m=5 → number z m k = I (sub z m)*F) :
    band z top k D.core = D.core z*F := by
  rw [D.internal,D.n_core,cnt,←tot_rmul]
  exact tot_congr cols (fun x hx => h _ (D.reg.out x hx))

theorem internal12 (w : i ∈ words) (a : weight i = 1) :
    band i top 2 D.core = 20 := by
  have E := D.internal_links (k:=2) i 4 (fun m h => by rw [extend_two w a,h];rfl)
  rw [D.one_core a] at E
  exact E
theorem internal23p (w : p ∈ words) (a : weight p = 2) :
    band p top 3 D.core = 3 * D.core p := by
  rw [D.internal_links (k:=3) p 3 (fun m h => by rw [extend_three w a,h];rfl),Int.mul_comm]
theorem internal13 (w : i ∈ words) (a : weight i = 1) :
    band i top 3 D.core = 30 := by
  have E := D.internal_links (k:=3) i 6 (fun m h => by rw [links w a,h];rfl)
  rw [D.one_core a] at E
  exact E

theorem kept_links {k : Int} (z : Nat)
    (a : Int) (F : Int → Int)
    (h : ∀ m ∈ words, 0 < D.M m →
        number z m k = I (sub z m)*(a-F (weight m))) :
    band z top k D.kept = a * D.kept z - cost D.mu F z := by
  unfold kept cost
  rw [band_all z k words D.mu id (fun _ hm => hm)]
  unfold incidence
  rw [←tot_mul,←tot_sub]
  apply tot_congr
  intro m hm
  dsimp only [id_eq]
  by_cases u : 0 < D.M m
  · rw [h m hm u,←Int.mul_assoc,Int.mul_sub,Int.mul_comm a]
  have e : D.mu m=0 := by have := D.mu_le hm; omega
  simp [e]

theorem kept12 (w : i ∈ words) (a : weight i = 1) :
    band i top 2 D.kept = 5 * D.kept i - load D.mu i := by
  apply D.kept_links
  intro m _ _
  rw [extend_two w a]
  congr 1
  unfold delta
  omega

theorem kept23 (w : p ∈ words) (a : weight p = 2) :
    band p top 3 D.kept = 4 * D.kept p - load D.mu p := by
  apply D.kept_links
  intro m _ _
  rw [extend_three w a]
  congr 1
  unfold delta
  omega

theorem kept13 (w : i ∈ words) (a : weight i = 1) :
    band i top 3 D.kept = 10 * D.kept i - fee D.mu i := by
  apply D.kept_links
  intro m hm t
  rw [links w a]
  congr 1
  rcases D.length hm t with e|e|e|e <;> rw [e] <;> rfl

theorem trim_links (B A : Nat) :
    band B A 3 D.raw = band B A 3 D.kept + D.drop * band B A 3 D.M := by
  rw [←band_scale,←band_add]
  apply band_change
  intro u w a
  exact D.restore w a.2.2

theorem point (w : i ∈ words) (a : weight i=1) :
    band i top 2 D.x = 5 * D.e i - load D.mu i := by
  unfold x e
  rw [band_sub,band_add,D.kept12 w a,D.internal12 w a,band_const,
      extend_two w a,eleven,Ipos (full _)]
  omega
theorem onPair (w : p ∈ words) (a : weight p=2) :
    band p top 3 D.t =
    3-D.core p+4*D.x p - load D.mu p + D.drop * band p top 3 D.M := by
  unfold t x
  rw [band_sub,band_add,D.trim_links,D.kept23 w a,D.internal23p w a,band_const,
      extend_three w a,eleven,Ipos (full _)]
  omega

theorem onPoint (w : i ∈ words) (a : weight i=1) :
    band i top 3 D.t =
    5+10*D.e i - fee D.mu i + D.drop * band i top 3 D.M := by
  unfold t e
  rw [band_sub,band_add,D.trim_links,D.kept13 w a,D.internal13 w a,band_const,
      links w a,eleven,Ipos (full _),show c2 (11-1)=45 by decide]
  omega

end Instance

end Mask

end
end Audit
end EP
#print axioms EP.Audit.Mask.Instance.onPoint
