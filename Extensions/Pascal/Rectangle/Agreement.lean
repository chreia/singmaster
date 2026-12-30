module

public import Pascal.Rectangle.PassTest
public import Pascal.Prices.Bank

/-!
# Common dimensions and tag conventions

The error arrays in the coefficient identities and the rank bounds
are definitionally equal. The displayed lower alphabet retains a
single center and a jet through the smaller order.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products
open Products.Plan (Sample)

variable {σ : Plan} {t j g p n m n' m' : ℕ} {h : Left t n m} {h' : Left t n' m'}
  {H : Type} (z : σ.BankReady t j g) (s : σ.Prepared h h')

abbrev Visible (σ : Plan) (t m m' : ℕ) :=
  Tag (σ.labels m) (σ.labels m') (σ.jet t/4)

abbrev Nodes (σ : Plan) (t m m' : ℕ) :=
  ↥(diagBox (σ.side m) (σ.side m') σ.e σ.blocks (σ.power t) σ.C σ.D)

theorem visible_card (σ : Plan) (t m m' : ℕ) :
    Fintype.card (Visible σ t m m') = Prices.retainedSize σ t m m' :=
  Nat.card_eq_fintype_card.symm

theorem nodes_card (σ : Plan) (t m m' : ℕ) :
    Fintype.card (Nodes σ t m m') = Prices.diagonalSize σ t m m' :=
  Fintype.card_coe _

theorem visible_nonempty (σ : Plan) (t m m' : ℕ) :
    Nonempty (Visible σ t m m') :=
  ⟨firstTag (Nat.succ_pos _) (Nat.succ_pos _) _⟩

theorem nodes_nonempty (σ : Plan) (t m m' : ℕ) :
    Nonempty (Nodes σ t m m') := by
  rw [← Fintype.card_pos_iff, nodes_card]
  exact diagBox_positive _ _ _ _ _ _ _

theorem probes_nonempty (σ : Plan) (t m m' : ℕ) :
    Nonempty (σ.Probes t m m') :=
  ⟨Sum.inl ⟨0,first_zero _ _ _ _ _ _⟩⟩

theorem rows_nonempty (σ : Plan) (t m m' : ℕ) :
    Nonempty (BaseRow (σ.labels m) (σ.labels m') (σ.jet t)) :=
  ⟨⟨0,zero_row (Nat.succ_pos _) (Nat.succ_pos _) _⟩⟩


theorem cell_nonempty (m m' : ℕ) :
    Nonempty (σ.SiteData z.Wire t m m') := by
  let x := Classical.choice (Fintype.card_pos_iff.mp z.wire_pos)
  let r := Classical.choice (rows_nonempty σ t m m')
  exact ⟨((x,x),firstTag (Nat.succ_pos _) (Nat.succ_pos _) (σ.jet t),
    (r,r),r,Classical.choice (probes_nonempty σ t m m'))⟩

include s in
theorem main_readable [Fintype (σ.Probes t m m')] :
    Nonempty (Readable
      (fun i j b c r e => (lowFeatures σ h h' i j b c r e : ℚ)) (Jet (σ.jet t / 4))) :=
  target_lower s.center

theorem stack_upper (ν : H → Sample t) :
    Nonempty (Decomposition
      (fun i j b c r e => (stackColumns s ν i j b c r e : ℚ))
      (Nodes σ t m m')) :=
  helper_upper s.shape (stackPoints s ν)

theorem cell_stack (ν : H → Sample t) (η : H) (a u l b r v : σ.SiteData z.Wire t m m') :
    let tag := fun x : Plan.BankReady.Label σ m m' => (η,x)
    cellValue (input z) (output z) (stackColumns s ν) (stackWires z s ν)
      (labelBy tag a) (labelBy tag u) (labelBy tag l)
      (labelBy tag b) (labelBy tag r) (labelBy tag v) =
    auxCell z s (ν η) a u l b r v := rfl

variable [Fact p.Prime] {τ W K : ℝ}

theorem main_agrees :
    mainError z p h h' = Prices.mainError z p h h' := rfl

theorem stack_agrees (ν : H → Sample t) :
    stackError z s p ν = Prices.stackError z s p ν := rfl

include s in
theorem main_oracle (tuned : Prices.Tuned σ j g τ W K) (hp : bits t^3 ≤ p) :
    Prices.CutOracle z p m m' (mainError z p h h') :=
  tuned.main_cut s z hp

theorem stack_oracle [Fintype H] (tuned : Prices.Tuned σ j g τ W K)
    (hp : bits t^3 ≤ p) (ν : H → Sample t) (hh : Fintype.card H ≤ σ.m^2) :
    Prices.CutOracle z p m m' (stackError z s p ν) :=
  tuned.stack_cut s z hp ν hh

theorem subset_oracle (tuned : Prices.Tuned σ j g τ W K)
    (hp : bits t^3 ≤ p) {J : Finset ℕ} (hj : J ⊆ samplePrimes t) (hh : J.card ≤ σ.m^2) :
    Prices.CutOracle z p m m' (stackError z s p (sampleSubset hj)) :=
  stack_oracle z s tuned hp _ ((Fintype.card_coe _).le.trans hh)

end Singmaster.Rectangle

