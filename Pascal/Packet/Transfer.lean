module

public import Pascal.Packet.Allowance
public import Pascal.Packet.Wire

/-!
# A common path and a family of individual paths

The same initial transport goes to every target and helper. Extending
the denominator of the target after this shared part makes all forward
and backward entries agree with the helper entries modulo the selected
prime. The two ranks remain separate.
-/

@[expose] public section

namespace Singmaster.Packet

open Singmaster.Transport Fintype

variable {Λ σ X : Type*} [Fintype X] [DecidableEq X]
    {d e u q h b c : ℕ}

/-- Compose the common layer with the layer at a particular center. -/
def pathLayer (P : σ → Layer X X d) (S : Λ → σ → Layer X X e) (l : Λ) (i : σ) :
    Layer X X (d*e) := (P i).follow (S l i)

/-- Use the same larger denominator for all target centers. -/
def enlarge (T : Λ → σ → Layer X X e) (hd : e ∣ u) (hu : 0 < u)
    (l : Λ) (i : σ) : Layer X X u := pad (T l i) hd hu

variable {P : σ → Layer X X d} {T : Λ → σ → Layer X X e} {H : Λ → σ → Layer X X u}

theorem pathLayer_matches (P : σ → Layer X X d)
    (hd : e ∣ u) (hu : 0 < u) (hc : q.Coprime e)
    (h : ∀ l i, Layer.Compatible q (T l i) (H l i)) (l : Λ) (i : σ) :
    Matches q (pathLayer P (enlarge T hd hu) l i).num (pathLayer P H l i).num ∧
    Matches q (pathLayer P (enlarge T hd hu) l i).back (pathLayer P H l i).back := by
  obtain ⟨hr,hs⟩ := pad_matches (h l i) hd hc
  exact ⟨hr.mul (Matches.refl q (P i).num), (Matches.refl q (P i).back).mul hs⟩

theorem pathLayer_modEq [Fintype σ] (P : σ → Layer X X d)
    (hd : e ∣ u) (hu : 0 < u) (hc : q.Coprime e)
    (h : ∀ l i, Layer.Compatible q (T l i) (H l i))
    (l : Λ) (y x : σ → X) :
    wireNum (channelNum (pathLayer P H)) l y x ≡
      wireNum (channelNum (pathLayer P (enlarge T hd hu))) l y x [ZMOD (q : ℤ)] :=
  (wire_modEq (Z := channelNum (pathLayer P (enlarge T hd hu))) (Z' := channelNum (pathLayer P H))
    (fun j i => (pathLayer_matches P hd hu hc h j i).1) l y x).symm

theorem pathLayer_height (hp : ∀ i, (P i).Height (2^h))
    (ht : ∀ l i, (T l i).Height (2^b)) (l : Λ) (i : σ) :
    (pathLayer P T l i).Height (2^(h+b)) := by
  rw [pow_add]
  exact (hp i).follow (ht l i)

theorem enlarge_height (ht : ∀ l i, (T l i).Height (2^b))
    (hd : e ∣ u) (hu : 0 < u) (hb : u ≤ 2^c) (l : Λ) (i : σ) :
    (enlarge T hd hu l i).Height (2^(b+c)) := by
  apply (pad_height (ht l i) hd hu).mono
  rw [pow_add, Nat.mul_comm]
  exact Nat.mul_le_mul_left _ ((Nat.div_le_self u e).trans hb)

theorem wire_bits [Fintype σ] [DecidableEq σ]
    (ht : ∀ l i, (T l i).Height (2^b)) (l : Λ) (y x : σ → X) :
    (wireNum (channelNum T) l y x).natAbs ≤ 2^(b*card σ) := by
  rw [pow_mul]
  exact wire_entry (Z := channelNum T) (fun l i => (ht l i).2.1) l y x

theorem wire_sum_bits [Fintype σ] [DecidableEq σ]
    (ht : ∀ l i, (T l i).Height (2^b)) (l : Λ) (y : σ → X) :
    ∑ x, (wireNum (channelNum T) l y x).natAbs ≤ 2^(b*card σ) := by
  rw [pow_mul]
  exact wire_rows (Z := channelNum T) (fun l i => (ht l i).2.1) l y

variable {M B K : Type*} [Field K] {p N A : ℕ} [Fact p.Prime] [CharP K p]
  {s t : ℚ}

local notation "F" => (fun m => fullSection N A (reduceMask p K m))

theorem pathLayer_repair (input : X → M) (output : X → B) (source : M → Mask)
    (target : Λ → σ → B → Mask) (mid : σ → X → Mask)
    (hp : ∀ i, Estimate F (source ∘ input) (mid i) (P i) h t)
    (ht : ∀ l i, Estimate F (mid i) (target l i ∘ output) (T l i) b s) :
    Nonempty ((packetBank p N A K input output source target
      (channelNum (pathLayer P T)) (fun _ _ => 1)).Repair
      (allowance p N A (card X) t) (allowance p N A (card X) s)) :=
  estimate_repair input output source target (fun _ _ => 1) mid P T hp ht

theorem enlarged_repair (input : X → M) (output : X → B) (source : M → Mask)
    (target : Λ → σ → B → Mask) (mid : σ → X → Mask)
    (hp : ∀ i, Estimate F (source ∘ input) (mid i) (P i) h t)
    (ht : ∀ l i, Estimate F (mid i) (target l i ∘ output) (T l i) b s)
    (hd : e ∣ u) (hu : 0 < u) (hb : u ≤ 2^c) :
    Nonempty ((packetBank p N A K input output source target
      (channelNum (pathLayer P (enlarge T hd hu))) (fun _ _ => 1)).Repair
      (allowance p N A (card X) t) (allowance p N A (card X) s)) :=
  pathLayer_repair input output source target mid hp
    (fun l i => pad_estimate (ht l i) hd hu hb)

end Singmaster.Packet

