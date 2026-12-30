module

public import Bridge.Cell
public import Bridge.Height
public import Wide.Growing.Data
public import Wide.Growing.Scheduled

/-!
# The marked-word comparison on the ordinary integer arrays

The two target arrays share a transport. At sample primes, the second
array reduces to the corresponding auxiliary array. At the guaranteed
power of the binomial value, it reduces to the first array.
-/

@[expose] public section

open ArithmeticProofFramework
noncomputable section

namespace Singmaster.Growing.Data

open Arithmetic
open Products (Plan samplePrimes)

variable {σ : Plan} {t m m' j g : ℕ} {τ W K : ℝ}
  {centers : σ.Family t m m'} (d : Data σ j g τ W K centers)

abbrev alphabet (_ : Site) := σ.SiteData d.bank.Wire t m m'

def mainArr : Arr d.alphabet ℤ :=
  letter (Rectangle.readIn d.bank) (Rectangle.readOut d.bank)
    (Rectangle.lowFeaturesWide centers) (d.bank.mainNumWide centers)

def diffArr : Arr d.alphabet ℤ :=
  letter (Rectangle.readIn d.bank) (Rectangle.readOut d.bank)
    (Rectangle.highFeaturesWide centers) (d.bank.mainNumWide centers)

def auxArr (ℓ : Plan.Sample t) : Arr d.alphabet ℤ :=
  letter (Rectangle.readIn d.bank) (Rectangle.readOut d.bank)
    (Rectangle.auxFeaturesWide centers ℓ) (d.bank.auxNumWide centers ℓ)

def family (p : ℕ) : Arr d.alphabet ℤ :=
  if hp : p ∈ samplePrimes t then d.auxArr ⟨p,hp⟩ else 0

theorem family_at {p : ℕ} (hp : p ∈ samplePrimes t) :
    d.family p = d.auxArr ⟨p,hp⟩ := dite_eq_left hp

theorem mainArr_apply (f : ∀ i, d.alphabet i) :
    d.mainArr f = Rectangle.mainCellWide d.bank centers
      (f .a) (f .u) (f .l) (f .m) (f .r) (f .t) := rfl

theorem diffArr_apply (f : ∀ i, d.alphabet i) :
    d.diffArr f = Rectangle.differenceCellWide d.bank centers
      (f .a) (f .u) (f .l) (f .m) (f .r) (f .t) := rfl

theorem auxArr_apply (ℓ : Plan.Sample t) (f : ∀ i, d.alphabet i) :
    d.auxArr ℓ f = Rectangle.auxCellWide d.bank centers ℓ
      (f .a) (f .u) (f .l) (f .m) (f .r) (f .t) := rfl

theorem mainArr_ne : d.mainArr ≠ 0 := by
  obtain ⟨x,hx⟩ := Rectangle.main_neWide d.bank centers
  exact Function.ne_iff.mpr ⟨fun _ => x,hx⟩

theorem diffArr_ne : d.diffArr ≠ 0 := by
  obtain ⟨x,hx⟩ := Rectangle.difference_neWide d.bank centers
  exact Function.ne_iff.mpr ⟨fun _ => x,hx⟩

theorem auxArr_ne (ℓ : Plan.Sample t) : d.auxArr ℓ ≠ 0 := by
  obtain ⟨x,hx⟩ := Rectangle.aux_neWide d.bank centers ℓ
  exact Function.ne_iff.mpr ⟨fun _ => x,hx⟩

theorem family_ne (p : ℕ) (hp : p ∈ samplePrimes t) : d.family p ≠ 0 := by
  rw [d.family_at hp]
  exact d.auxArr_ne _

theorem reduce_diff :
    reduce (σ.guaranteedPower t) d.diffArr = reduce (σ.guaranteedPower t) d.mainArr := by
  funext f
  exact Rectangle.main_castWide d.bank centers (f .a) (f .u) (f .l) (f .m) (f .r) (f .t)

theorem reduce_family (p : ℕ) (hp : p ∈ samplePrimes t) :
    reduce p (d.family p) = reduce p d.diffArr := by
  rw [d.family_at hp]
  funext f
  exact Rectangle.aux_castWide d.bank centers ⟨p,hp⟩ (f .a) (f .u) (f .l) (f .m) (f .r) (f .t)

theorem reads_main : Reads Site.active d.mainArr :=
  reads_letter _ _ _ _

theorem reads_diff : Reads Site.active d.diffArr :=
  reads_letter _ _ _ _

theorem reads_aux (ℓ : Plan.Sample t) : Reads Site.active (d.auxArr ℓ) :=
  reads_letter _ _ _ _

theorem reads_family (p : ℕ) : Reads Site.active (d.family p) := by
  by_cases hp : p ∈ samplePrimes t
  · rw [d.family_at hp]
    exact d.reads_aux _
  · rw [family, dite_eq_right hp]
    exact fun _ _ _ => rfl

theorem reads_stack (J : Finset ℕ) :
    Reads Site.active (Stage.stacked Site.m d.family J) :=
  reads_stacked (by decide) (fun p : J => d.reads_family p.val)

theorem stack_aux {J : Finset ℕ} (hJ : J ⊆ samplePrimes t) :
    Stage.stacked Site.m d.family J =
      stack Site.m (fun ℓ : J => d.auxArr ⟨ℓ.val,hJ ℓ.property⟩) := by
  unfold Stage.stacked
  exact congrArg (stack Site.m) (funext fun ℓ : J => d.family_at (hJ ℓ.property))

theorem stack_ne {J : Finset ℕ} (hJ : J ⊆ samplePrimes t) (hn : J.Nonempty) :
    Stage.stacked Site.m d.family J ≠ 0 := by
  obtain ⟨p,hp⟩ := hn
  exact Arithmetic.stack_ne Site.m (i := (⟨p,hp⟩ : J)) (d.family_ne p (hJ hp))

theorem pad_main_ne {J : Finset ℕ} (hn : J.Nonempty) : pad J d.mainArr ≠ 0 := by
  have : Nonempty J := hn.to_subtype
  exact pad_ne d.mainArr_ne

theorem marked_ne {J : Finset ℕ} (hJ : J ⊆ samplePrimes t) (hn : J.Nonempty) :
    marked σ.m Site.m (pad J d.mainArr) (Stage.stacked Site.m d.family J) ≠ 0 :=
  Arithmetic.marked_ne Site.m d.tuned.m_pos (d.pad_main_ne hn) (d.stack_ne hJ hn)

theorem alphabet_nonempty (i : Site) : Nonempty (d.alphabet i) := by
  obtain ⟨x,_⟩ := Rectangle.main_neWide d.bank centers
  exact ⟨x⟩

variable [Fintype (σ.Probes t m m')]

theorem mainArr_small : Small d.mainArr (Real.log (centers.lowLetter d.bank.mainBound)) :=
  fun f => Rectangle.main_smallWide d.bank centers (f .a) (f .u) (f .l) (f .m) (f .r) (f .t)

theorem diffArr_small : Small d.diffArr (Real.log (centers.highLetter d.bank.mainBound)) :=
  fun f => Rectangle.difference_smallWide d.bank centers (f .a) (f .u) (f .l) (f .m) (f .r) (f .t)

theorem family_small (p : ℕ) (hp : p ∈ samplePrimes t) :
    Small (d.family p) (Real.log (centers.helperLetter d.bank.auxBound)) := by
  rw [d.family_at hp]
  exact fun f => Rectangle.aux_smallWide d.bank centers ⟨p,hp⟩
    (f .a) (f .u) (f .l) (f .m) (f .r) (f .t)

instance alphabetFintype (i : Site) : Fintype (d.alphabet i) :=
  inferInstanceAs (Fintype (σ.SiteData d.bank.Wire t m m'))

/-- One nonempty helper stack suffices for both arithmetic comparisons. -/
theorem exists_marked (s : Stage Site) (hw : Flat.Vleft s.y ≤ W) (hW : 0 < W) :
    ∃ J : Finset ℕ, J ⊆ samplePrimes t ∧ J.Nonempty ∧ J.card ≤ σ.m^2 ∧
      Stage.stacked Site.m d.family J ≠ 0 ∧
      s.cost (marked σ.m Site.m (pad J d.mainArr) (Stage.stacked Site.m d.family J)) ≤
        σ.m * s.cost (Stage.stacked Site.m d.family J) + Stage.charge W (Prices.xi σ.D) := by
  have hp (p : ℕ) (hp : p ∈ samplePrimes t) : p.Prime := d.bank.sim_prime ⟨p,hp⟩
  have hP : (samplePrimes t).Nonempty := by
    obtain ⟨ℓ⟩ := centers.sample_nonempty
    exact ⟨ℓ.val,ℓ.property⟩
  have hg : 0 < σ.guaranteedPower t :=
    Nat.pow_pos (Nat.zero_lt_of_lt centers.ready.value_gt_one)
  obtain ⟨hl,hk,hl'⟩ := d.tests Site.count
  exact Stage.exists_marked (s := s) (X := d.alphabet) Site.m d.family hw hW
    d.tuned.m_pos hp hP hg d.mainArr_ne d.family_ne d.reduce_family d.reduce_diff
    d.diffArr_small d.family_small (Real.log_natCast_nonneg _) d.mainArr_small hl hk hl'

end Singmaster.Growing.Data
