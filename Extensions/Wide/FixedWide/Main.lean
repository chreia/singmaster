module

public import Wide.FixedWide.Normalized
public import Wide.FixedWide.Window
public import Wide.FixedWide.Centers
public import Pascal.Decoder.Window

/-!
# Coded scalar representatives for the fixed short column
-/

@[expose] public section

noncomputable section
namespace Singmaster.FixedWide

open Graph Decoder
open Products (targetRow)
open Products.Plan.BankReady (Label)
open Contact.Elimination (contactBudget)

variable {p a t n m N k b D L c T J : ℕ} [Fact p.Prime]

def blockCap (k D : ℕ) := cost k D (Pair.totalBudget contactBudget D)

def contactFloor (k : ℕ) := 375*(contactBudget*k)+3200

theorem normalized_window (h : Left t n m) (H : Left t N k) (hb : b ≤ m)
    (hk : 2 ≤ k) (hm : contactFloor k ≤ m+b)
    (hp : Grid.transferThreshold contactBudget (m+b) k n N < p)
    (hp' : 3200*3200 ≤ p)
    (hD : 6*contactBudget+6 ≤ D) (hc : blockCap k D ≤ c)
    (hL : ordinaryScale D ≤ L) (hT : 0 < T) (hJ : J ≤ T)
    (a : ℕ) (i : Fin (b+1) × Fin 1) :
    ∃ A B H' : Mixed a (ZMod p),
      Normalized p (m+b) k L T J c (D+382) ((target a h H hb).input i) A B H' := by
  obtain ⟨f,g,hfg,he⟩ := exists_tight h H hb hk hm hp hp' hD
  refine normalized (target a h H hb) i (Nat.add_pos_left h.1.1 _) H.1.1 hL
    ⟨hc,hT,hJ⟩ hfg ?_
  unfold codeCenter
  rw [Family.unpack_input]
  change wEval ((centerLift (ZMod p) p (targetRow h hb)
    (fun _ : Fin 1 => targetRow H (Nat.zero_le k) 0)).point i) f ≠ 0
  rw [wEval_center]
  exact he i.1 0

variable {σ : Products.Plan} {h : Left t n m}

theorem Prepared.normalized (s : Prepared σ k a h) (H : Left t N k)
    (hk : 2 ≤ k) (hm : contactFloor k ≤ σ.side m)
    (hp : Grid.transferThreshold contactBudget (σ.side m) k n N < p)
    (hp' : 3200*3200 ≤ p)
    (hD : 6*contactBudget+6 ≤ D) (hc : blockCap k D ≤ c)
    (hL : ordinaryScale D ≤ σ.e) (hT : 0 < T) (hJ : J ≤ T)
    (i : Label σ m (k*a)) :
    ∃ A B H' : Mixed a (ZMod p),
      Normalized p (σ.side m) k σ.e T J c (D+382) ((s.main H).input (i.1,0)) A B H' :=
  normalized_window h H s.window.le hk hm hp hp' hD hc hL hT hJ a (i.1,0)

end Singmaster.FixedWide
