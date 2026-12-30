module

public import Pascal.Cuts.Patterns

/-!
# Packet discrepancies on horizontal and vertical cuts

A channel sends the small input basis I to V. The matrices depend either
on the input symbol or on the output symbol. Keeping the two packet indices
on the same side of a cut makes the discrepancy expansion a linear
combination of products of those matrices, without a pattern-count cost.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Cuts

open Fintype

/-- The transport and the two families of sections for every center and channel.
The section and transport entries are in row, column order. -/
structure Bank (K Λ σ X Y I V A N : Type*) where
  transport : Λ → σ → Y → X → K
  input : X → A
  output : Y → N
  F : A → V → I → K
  G : Λ → σ → N → V → I → K

namespace Bank

variable {K Λ σ X Y I V A N : Type*} [Field K] (T : Bank K Λ σ X Y I V A N)

def good (l : Λ) (b : σ) (x : X) (i : I) (y : Y) (v : V) : K :=
  T.transport l b y x * T.G l b (T.output y) v i

def diff (l : Λ) (b : σ) (x : X) (i : I) (y : Y) (v : V) : K :=
  T.transport l b y x * T.F (T.input x) v i - T.good l b x i y v

def entry (l : Λ) (b : σ) (d : Bool) (x : X) (i : I) (y : Y) (v : V) : K :=
  if d then T.diff l b x i y v else T.good l b x i y v

/-- Common compression on all centers for the first part, separate
compression at each center for the second. -/
structure Repair (r s : ℕ) where
  common : Λ → σ → X → I → Y → V → K
  individual : Λ → σ → X → I → Y → V → K
  split : ∀ l b x i y v, T.diff l b x i y v =
    common l b x i y v + individual l b x i y v
  shared : ∀ b, RankLE (fun (xi : X × I) (q : Λ × Y × V) =>
    common q.1 b xi.1 xi.2 q.2.1 q.2.2) r
  separate : ∀ l b, RankLE (fun (xi : X × I) (yv : Y × V) =>
    individual l b xi.1 xi.2 yv.1 yv.2) s

theorem block_vertical [Fintype A] [Fintype N] (l : Λ) (b : σ) :
    RankLE (fun (iv : I × V) (q : X × Y × Bool) =>
      T.entry l b q.2.2 q.1 iv.1 q.2.1 iv.2) (card A + card N) := by
  have ha := ((RankLE.cols (fun (iv : I × V) a => T.F a iv.2 iv.1)).pull id
    (fun q : X × Y × Bool => T.input q.1)).scale_cols
      (fun q => if q.2.2 then T.transport l b q.2.1 q.1 else 0)
  have hb := ((RankLE.cols (fun (iv : I × V) a => T.G l b a iv.2 iv.1)).pull id
    (fun q : X × Y × Bool => T.output q.2.1)).scale_cols
      (fun q => if q.2.2 then -T.transport l b q.2.1 q.1 else T.transport l b q.2.1 q.1)
  apply (ha.add hb).congr
  rintro ⟨i,v⟩ ⟨x,y,d⟩
  cases d <;> simp [entry, diff, good, sub_eq_add_neg]

variable [Fintype σ] [DecidableEq σ]

/-- The portion of the packet product with more than t discrepancies. -/
def error (t : ℕ) (l : Λ) (x : σ → X) (i : σ → I) (y : σ → Y) (v : σ → V) : K :=
  ∑ S : Heavy σ t, ∏ b, T.entry l b (decide (b ∈ S.val)) (x b) (i b) (y b) (v b)

theorem vertical [Fintype A] [Fintype N] (t : ℕ) (l : Λ) :
    RankLE (fun (iv : (σ → I) × (σ → V)) (xy : (σ → X) × (σ → Y)) =>
      T.error t l xy.1 iv.1 xy.2 iv.2) ((card A + card N) ^ card σ) := by
  let W := ((σ → X) × (σ → Y)) × Heavy σ t
  have h (b : σ) := (T.block_vertical l b).pull
    (fun iv : (σ → I) × (σ → V) => (iv.1 b, iv.2 b))
    (fun q : W => (q.1.1 b, q.1.2 b, decide (b ∈ q.2.val)))
  have hh := (RankLE.prod h).sum_cols
    (fun (xy : (σ → X) × (σ → Y)) (S : Heavy σ t) => (xy,S))
  simpa only [error, Finset.prod_const, Finset.card_univ] using hh


namespace Repair

variable {T} {r s : ℕ} (D : T.Repair r s)

def piece (l : Λ) (b : σ) (u : Label) : X → I → Y → V → K :=
  match u with
  | none => T.good l b
  | some true => D.common l b
  | some false => D.individual l b

def term (p : σ → Label) (l : Λ)
    (x : σ → X) (i : σ → I) (y : σ → Y) (v : σ → V) : K :=
  ∏ b, D.piece l b (p b) (x b) (i b) (y b) (v b)

theorem expansion (t : ℕ) (l : Λ) (x : σ → X) (i : σ → I) (y : σ → Y) (v : σ → V) :
    T.error t l x i y v = ∑ p : Pattern σ t, D.term p.val l x i y v := by
  simpa only [error, term, entry, decide_eq_true_eq, piece, D.split] using
    expand_heavy (fun b u => D.piece l b u (x b) (i b) (y b) (v b)) t

variable [Fintype X] [Fintype I]

omit [Fintype σ] [DecidableEq σ] in
theorem one_common (b : σ) (u : Label) :
    RankLE (fun (xi : X × I) (q : Λ × Y × V) =>
      D.piece q.1 b u xi.1 xi.2 q.2.1 q.2.2)
      (if u = some true then r else card X * card I) := by
  by_cases h : u = some true
  · rw [ite_eq_left h, h]
    exact D.shared b
  · rw [ite_eq_right h, ← Fintype.card_prod]
    exact RankLE.rows _

omit [Fintype σ] [DecidableEq σ] in
theorem one_individual (l : Λ) (b : σ) (u : Label) :
    RankLE (fun (xi : X × I) (yv : Y × V) => D.piece l b u xi.1 xi.2 yv.1 yv.2)
      (if u = some false then s else card X * card I) := by
  by_cases h : u = some false
  · rw [ite_eq_left h, h]
    exact D.separate l b
  · rw [ite_eq_right h, ← Fintype.card_prod]
    exact RankLE.rows _

omit [DecidableEq σ] in
theorem all_common (p : σ → Label) :
    RankLE (fun (xi : (σ → X) × (σ → I)) (q : Λ × (σ → Y) × (σ → V)) =>
      D.term p q.1 xi.1 xi.2 q.2.1 q.2.2)
      (r ^ count p true * (card X * card I) ^ (card σ - count p true)) := by
  rw [← count_prod]
  exact RankLE.prod fun b => (D.one_common b (p b)).pull
    (fun xi : (σ → X) × (σ → I) => (xi.1 b,xi.2 b))
    (fun q : Λ × (σ → Y) × (σ → V) => (q.1,q.2.1 b,q.2.2 b))

omit [DecidableEq σ] in
theorem all_individual (p : σ → Label) (l : Λ) :
    RankLE (fun (xi : (σ → X) × (σ → I)) (yv : (σ → Y) × (σ → V)) =>
      D.term p l xi.1 xi.2 yv.1 yv.2)
      (s ^ count p false * (card X * card I) ^ (card σ - count p false)) := by
  rw [← count_prod]
  exact RankLE.prod fun b => (D.one_individual l b (p b)).pull
    (fun xi : (σ → X) × (σ → I) => (xi.1 b,xi.2 b))
    (fun yv : (σ → Y) × (σ → V) => (yv.1 b,yv.2 b))

end Repair
end Bank
end Singmaster.Cuts

