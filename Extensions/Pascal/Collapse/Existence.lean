module

public import Pascal.Collapse.Caps
public import Pascal.Collapse.Independent
import Pascal.Contact.Determinant

/-!
# A nonzero auxiliary polynomial of small row weight

The determinant columns and the high product columns form an independent
family. Its dimension exceeds the dimension lost on removing the high
base degrees, leaving a nonzero polynomial supported in the small triangle.
-/

@[expose] public section

namespace Singmaster.Collapse

open Singmaster.Contact Singmaster.Graph Slot Fintype

variable {K : Type*} [Field K] {p M A B c l h : ℕ}

private theorem in_larger_box {a b d : ℕ} {f : Poly K} (h : a ≤ b) (hf : InBox a d f) :
    InBox b d f := by
  intro e he
  exact ⟨(hf e he).1.trans_le h,(hf e he).2⟩

private theorem remove_high [Fintype K] (L N : W p (Poly K)) (hp : 0 < p) (hh : 0 < h)
    (hb : ∀ a, InBox (601*p*h) 3200 (assemble h L N a)) :
    ∃ a, a ≠ 0 ∧ InBox (370*p*h) 3200 (assemble h L N a) := by
  let T : (Vectors p h → K) →+ (Unit → Grid (601*p*h) 3200 → K) :=
    AddMonoidHom.mk' (fun a _ => truncate (601*p*h) 3200 (assemble h L N a))
      (by intro a b; funext i; rw [Pi.add_apply,map_add,map_add])
  let S : (Grid (370*p*h) 3200 → K) →+ (Grid (601*p*h) 3200 → K) :=
    (truncate _ _).comp (encode gridExp)
  have hle : 370*p*h ≤ 601*p*h :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  have hi : Function.Injective S := by
    intro a b e
    exact encode_inj gridExp_inj (truncate_ext (in_larger_box hle (grid_in_box a))
      (in_larger_box hle (grid_in_box b)) e)
  have hd : card Unit * card (Grid (601*p*h) 3200) <
      card (Vectors p h) + card Unit * card (Grid (370*p*h) 3200) := by
    rw [card_unit,one_mul,one_mul,Nat.add_comm (card (Vectors p h))]
    exact dimension hp hh
  obtain ⟨a,ha,hs⟩ := Contact.auxiliary hd T S hi
  obtain ⟨w,hw⟩ := hs ()
  refine ⟨a,ha,?_⟩
  rw [truncate_ext (hb a) (in_larger_box hle (grid_in_box w)) hw]
  exact grid_in_box w

private theorem row_weight {f : Poly K} (hm : 10000 ≤ M) (hl : 10000*l ≤ M)
    (hf : InBox (370*p*(M+3*l)) 3200 f) : Bounds p M M f := by
  intro e he
  obtain ⟨hb,hz,hw⟩ := hf e he
  refine ⟨hz,hw,?_⟩
  rw [← Nat.add_mul]
  apply Nat.mul_le_mul_right
  calc
    _ = e x + e y + p*(e z+e w) := by ring
    _ ≤ 370*p*(M+3*l) + p*6400 := Nat.add_le_add hb.le (Nat.mul_le_mul_left _ (by omega))
    _ = p*(370*(M+3*l)+6400) := by ring
    _ ≤ p*(375*M) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-- The auxiliary polynomial for the two enlarged rows has the required
determinant representation and the row bounds for elimination. -/
theorem exists_built {p M A B c l : ℕ} [Fact p.Prime]
    (hM : A+B=M) (hm : 10000 ≤ M) (hl : 10000*l ≤ M) (hp : M+3*l < p) :
    ∃ f : Poly (ZMod p), f ≠ 0 ∧ Built (M+3*l) (bigP p M l) (bigQ p A B c l) f ∧
      Bounds p M M f := by
  obtain ⟨a,ha,hbox⟩ := remove_high (bigP (K := ZMod p) p M l) (bigQ p A B c l)
    (Fact.out : p.Prime).pos (show 0 < M+3*l by omega) (assemble_box hM)
  refine ⟨_,?_,assemble_built _ _ a,row_weight hm hl hbox⟩
  intro he
  exact ha (big_injective (c := c) hM hp (he.trans (map_zero _).symm))

end Singmaster.Collapse
