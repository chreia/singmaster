module

public import Pascal.Cuts.Channel

/-!
# Simultaneous ordinary and packet slices

A rectangle has two vertices on the left, a middle vertex carrying the
center tag and the order, and two vertices on the right. The bottom
vertices carry the input and output packet indices. Each cut uses a
different pair of ordinary index sets.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

open Fintype

abbrev Features (K Λ J L P R S : Type*) := Λ → J → L → P → R → S → K
abbrev Packet (K Λ X I Y V : Type*) := Λ → X → I → Y → V → K

abbrev Left (X L I P : Type*) := (X × L) × (I × P)
abbrev Middle (Λ J Y : Type*) := Λ × J × Y
abbrev Right (R V S : Type*) := R × (V × S)
abbrev Bottom (I P V S : Type*) := (I × P) × (V × S)
abbrev Top (Λ X L J Y R : Type*) := Λ × (X × L) × (J × Y) × R

variable {K Λ J L P R S X I Y V : Type*} [Field K]

def rectangle (O : Features K Λ J L P R S) (U : Packet K Λ X I Y V)
    (x : Left X L I P) (m : Middle Λ J Y) (y : Right R V S) : K :=
  O m.1 m.2.1 x.1.2 x.2.2 y.1 y.2.2 * U m.1 x.1.1 x.2.1 m.2.2 y.2.1

variable (Z : Left X L I P → Middle Λ J Y → Right R V S → K)

def first (x : Left X L I P) (q : Middle Λ J Y × Right R V S) := Z x q.1 q.2

def second (y : Right R V S) (q : Middle Λ J Y × Left X L I P) := Z q.2 q.1 y

def third (w : Bottom I P V S) (q : Top Λ X L J Y R) :=
  Z (q.2.1,w.1) (q.1,q.2.2.1) (q.2.2.2,w.2)

/-- Global bounds g and h use ordinary coefficients before translating.
The smaller local bound k uses the truncated orders at a single center. -/
structure Slices (O : Features K Λ J L P R S) (g h k : ℕ) : Prop where
  left : RankLE (fun (lp : L × P) (q : Λ × J × R × S) =>
    O q.1 q.2.1 lp.1 lp.2 q.2.2.1 q.2.2.2) g
  right : RankLE (fun (rs : R × S) (q : Λ × J × L × P) =>
    O q.1 q.2.1 q.2.2.1 q.2.2.2 rs.1 rs.2) h
  left_at : ∀ l, RankLE (fun (lp : L × P) (q : J × R × S) =>
    O l q.1 lp.1 lp.2 q.2.1 q.2.2) k
  bottom_at : ∀ l, RankLE (fun (ps : P × S) (q : J × L × R) =>
    O l q.1 q.2.1 ps.1 q.2.2 ps.2) k

namespace Slices

variable {O : Features K Λ J L P R S} {g h k r : ℕ} (o : Slices O g h k)
  {U : Packet K Λ X I Y V}

include o

theorem first_common
    (hu : RankLE (fun (xi : X × I) (q : Λ × Y × V) =>
      U q.1 xi.1 xi.2 q.2.1 q.2.2) r) :
    RankLE (first (rectangle O U)) (g*r) := by
  have ha := o.left.pull (fun x : Left X L I P => (x.1.2,x.2.2))
    (fun q : Middle Λ J Y × Right R V S => (q.1.1,q.1.2.1,q.2.1,q.2.2.2))
  have hb := hu.pull (fun x : Left X L I P => (x.1.1,x.2.1))
    (fun q : Middle Λ J Y × Right R V S => (q.1.1,q.1.2.2,q.2.2.1))
  exact ha.mul hb

theorem first_individual [Fintype Λ]
    (hu : ∀ l, RankLE (fun (xi : X × I) (yv : Y × V) => U l xi.1 xi.2 yv.1 yv.2) r) :
    RankLE (first (rectangle O U)) (card Λ * (k*r)) := by
  have ha (l : Λ) := (o.left_at l).pull (fun x : Left X L I P => (x.1.2,x.2.2))
    (fun q : (J × Y) × Right R V S => (q.1.1,q.2.1,q.2.2.2))
  have hb (l : Λ) := (hu l).pull (fun x : Left X L I P => (x.1.1,x.2.1))
    (fun q : (J × Y) × Right R V S => (q.1.2,q.2.2.1))
  have ht := (RankLE.tagged (fun l => (ha l).mul (hb l))).pull id
    (fun q : Middle Λ J Y × Right R V S => (q.1.1,q.1.2,q.2))
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at ht
  exact ht

theorem second_cut [Fintype V] (U : Packet K Λ X I Y V) :
    RankLE (second (rectangle O U)) (h * card V) := by
  have ha := o.right.pull (fun y : Right R V S => (y.1,y.2.2))
    (fun q : Middle Λ J Y × Left X L I P => (q.1.1,q.1.2.1,q.2.1.2,q.2.2.2))
  have hb := (RankLE.rows (fun (v : V) (q : Middle Λ J Y × Left X L I P) =>
    U q.1.1 q.2.1.1 q.2.2.1 q.1.2.2 v)).pull (fun y : Right R V S => y.2.1) id
  exact ha.mul hb

theorem third_cut [Fintype Λ]
    (hu : ∀ l, RankLE (fun (iv : I × V) (xy : X × Y) => U l xy.1 iv.1 xy.2 iv.2) r) :
    RankLE (third (rectangle O U)) (card Λ * (k*r)) := by
  have ha (l : Λ) := (o.bottom_at l).pull (fun w : Bottom I P V S => (w.1.2,w.2.2))
    (fun q : (X × L) × (J × Y) × R => (q.2.1.1,q.1.2,q.2.2))
  have hb (l : Λ) := (hu l).pull (fun w : Bottom I P V S => (w.1.1,w.2.1))
    (fun q : (X × L) × (J × Y) × R => (q.1.1,q.2.1.2))
  have ht := RankLE.tagged (fun l => (ha l).mul (hb l))
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul] at ht
  exact ht

end Slices

end Singmaster.Cuts

