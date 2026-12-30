module

public import Bridge.Endpoints
public import Pascal.Cuts.Outer

/-!
# Three rank estimates suffice for the entire rectangle
-/

@[expose] public section

open ArithmeticProofFramework Finset
noncomputable section
namespace Singmaster.Arithmetic.Stage.Frame

variable {p : ℕ} [Fact p.Prime] {V X L M R T : Type} [Fintype V] [DecidableEq V]
    [Fintype X] [Fintype L] [Fintype M] [Fintype R] [Fintype T]
    [Nonempty T] [Nonempty L] [Nonempty M] [Nonempty R]
    {Z : L × X → M → R × T → ZMod p} {s : Stage V} (f : Frame s)
    {W U : ℝ}

theorem from_ranks {n j : ℕ} (hj : 0 < j) (hjn : j ≤ 2^n)
    {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h₁ : Cuts.RankLE (fun x (q : M × (R × T)) => Z x q.1 q.2) a)
    (h₂ : Cuts.RankLE (fun y (q : M × (L × X)) => Z q.2 q.1 y) b)
    (h₃ : Cuts.RankLE (fun (w : X × T) (q : L × M × R) =>
      Z (q.1,w.1) q.2.1 (q.2.2,w.2)) c)
    (hg : Flat.Vleft s.y ≤ W) (hw : 0 < W)
    (hl : Real.log (Fintype.card L) ≤ U)
    (hm : Real.log (Fintype.card M) ≤ U)
    (hr : Real.log (Fintype.card R) ≤ U) :
    s.Upper (power j (five f.u f.l f.m f.r f.t Z))
      (j*((dist (s.y f.u) (s.y f.z) * Real.log a
         + dist (s.y f.z) (s.y f.v) * Real.log b
         + dist (s.y f.u) (s.y f.w) * Real.log c)/2) + error W U n) := by
  have : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  have : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have : Nonempty (Fin c) := ⟨⟨0,hc⟩⟩
  obtain ⟨A,C,B,hh⟩ := Cuts.RankLE.simultaneous (Z := Z) h₁ h₂
  obtain ⟨F,G,hv⟩ := h₃
  simpa only [Fintype.card_fin] using f.from_factors hj hjn A C B hh F
    (fun i l m r => G i (l,m,r)) (fun x m y => hv (x.2,y.2) (x.1,m,y.1))
    hg hw hl hm hr

end Singmaster.Arithmetic.Stage.Frame
