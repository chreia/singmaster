module

public import Pascal.Rectangle.Extraction
public import Pascal.Rectangle.Entries
public import Pascal.Rectangle.Budget
public import Pascal.Products.Main
public import Pascal.Products.RectangleHeight

/-!
# Ordinary interpolation for a family of helper moduli

One diagonal suffices for the entire stack. Every individual helper
and the ideal target have rational local maps onto the same alphabet.
The error bounds use only the degree box and are valid in any field.
-/

@[expose] public section

noncomputable section
namespace Singmaster.Rectangle

open Products Real

variable {K ι : Type*} [Field K] {x y M N e L k u J C D c a t v : ℕ}

def stacked (f : ι → Centers x y) (z : ι × Label x y) : Fin 4 → ℤ :=
  (f z.1).point z.2

/-- Ordinary input to the two rational restrictions and the error cuts. -/
structure Endpoints (K : Type*) [Field K] (g : Centers x y) (f : ι → Centers x y)
    (M N e L k u J C D c : ℕ) [Fintype (Probe M N e L u C D)] : Prop where
  positive : 0 < Nat.card (Tag x y (J/4))
  retained : Nat.card (Tag x y J) ≤ 4^4 * Nat.card (Tag x y (J/4))
  cost : log (Nat.card (Tag x y J)) ≤ log (Nat.card (Tag x y (J/4))) + 4 * log 4
  upperSize : (diagBox M N e L u C D).card ≤ c * Nat.card (Tag x y J)
  upperCost : log (diagBox M N e L u C D).card ≤ log c + log (Nat.card (Tag x y J))
  cutBound : cutSize M N e L u C D ≤ c * Nat.card (Tag x y J)
  upper : Nonempty (Decomposition
    (actual ℚ (stacked f) (interpolation x y J) (difference M N e L k u J C D) J)
    (diagBox M N e L u C D))
  helper : ∀ i, Nonempty (Readable
    (actual ℚ (f i).point (interpolation x y J) (difference M N e L k u J C D) J)
    (Jet (J/4)))
  target : Nonempty (Readable
    (ideal ℚ g.point (interpolation x y J) J) (Jet (J/4)))
  primaryCuts : Cuts.Slices
    (actual K g.point (interpolation x y J) (primary M N e L u C D) J)
    (cutSize M N e L u C D) (cutSize M N e L u C D) (Fintype.card (Jet J))
  helperCuts : Cuts.Slices
    (actual K (stacked f) (interpolation x y J) (difference M N e L k u J C D) J)
    (cutSize M N e L u C D) (cutSize M N e L u C D) (Fintype.card (Jet J))

theorem endpoints (K : Type*) [Field K] {g : Centers x y} {f : ι → Centers x y}
    {q : ι → ℕ} [Fintype (Probe M N e L u C D)] (hx : 0 < x) (hy : 0 < y)
    (h : OrdinaryShape x y M N e L k u J C D c)
    (hg : OrdinaryTarget g M N e L k u J C D a t)
    (hf : ∀ i, OrdinaryHelper g (f i) M N e L k u J C D v t (q i)) :
    Endpoints K g f M N e L k u J C D c :=
  ⟨tag_positive hx hy _, tag_retained x y J, tag_log_retained hx hy J,
    diagBox_size h, diagBox_log h, cut_size h, helper_upper h _,
    fun i => helper_lower (hf i), ideal_lower hg, target_slices K h _,
    helper_slices K h _⟩

/-- The endpoint data at any list of admissible moduli. The probe
alphabet is finite by the same ordinary shape estimate. -/
theorem of_system (K : Type*) [Field K] {n m n' m' r p R : ℕ}
    {h : Left t n m} {h' : Left t n' m'}
    (s : OrdinarySystem h h' r p v e L k u J C D a R)
    (q : ι → ℕ) (hlo : ∀ i, bits t ≤ q i)
    (hhi : ∀ i, q i ≤ bits t ^ p) (hc : ∀ i, (q i).Coprime t) :
    let M := m+m/r
    let N := m'+m'/r
    let g := targetGrid h h' (Nat.div_le_self m r) (Nat.div_le_self m' r) ℤ
    let f := fun i => helperGrid h h' (Nat.div_le_self m r) (Nat.div_le_self m' r)
      ℤ ((Nat.succ_pos _).trans_le (hlo i)) (hc i)
    ∃ _ : Fintype (Probe M N e L u C D),
      Endpoints K g f M N e L k u J C D (rowConstant r e L C D R) := by
  let hfinite := s.2.1.finite
  let hProbe := Fintype.ofFinite (Probe (m+m/r) (m'+m'/r) e L u C D)
  exact ⟨hProbe, endpoints K (q := q) (Nat.succ_pos _) (Nat.succ_pos _)
    s.2.1 s.2.2.1 (fun i => s.2.2.2 _ (hlo i) (hhi i) (hc i))⟩

end Singmaster.Rectangle
