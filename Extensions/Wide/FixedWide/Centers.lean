module

public import Wide.FixedWide.Prepared

/-!
# The ordinary centers and their signed shifts
-/

@[expose] public section

namespace Singmaster.FixedWide

open Products Polarization
open Products.Plan.BankReady (Channels Label)

variable {t n m N k a x M q : ℕ} {σ : Plan} {h : Left t n m}

def Family.rows (F : Family x t M k a) (y : ℕ) : Centers x y where
  x i := (F.first i).x
  y _ := F.numeral.radix
  u i := (F.first i.1).v
  v _ := F.second.v

def Family.signs (F : Family x t M k a) (y : ℕ) {ι : Type} (A : ι → Inputs a → ℤ)
    (i : Fin x × Fin y) (j : ι) : ℤ := F.encode A (i.1,0) j

namespace Prepared

variable (s : Prepared σ k a h) (H : Left t N k) {A : Channels σ → Inputs a → ℤ}

include s in
theorem labels : σ.labels (k*a) = 1 := by
  rw [Plan.labels, Nat.div_eq_of_lt s.upper]

include s in
theorem side : σ.side (k*a) = k*a := by
  rw [Plan.side, Nat.div_eq_of_lt s.upper, Nat.add_zero]

include s in
theorem shape :
    OrdinaryShape (σ.labels m) (σ.labels (k*a)) (σ.side m) (σ.side (k*a)) σ.e σ.blocks
      σ.errors (σ.power t) (σ.jet t) σ.C σ.D σ.ratio :=
  ordinary_shape h.1.1 (Nat.zero_lt_of_lt s.lower) s.window.pos σ.weight s.ready.budget
    s.ready.schedule.jet_window

include s in
theorem sizes :
    AlphabetSizes (σ.labels m) (σ.labels (k*a)) (σ.side m) (σ.side (k*a)) σ.e σ.blocks
      (σ.power t) (σ.jet t) σ.C σ.D (dataHeight t) :=
  s.shape.sizes (label_le_height h _) (by rw [s.labels]; exact Nat.pow_pos (by decide))
    s.ready.jet_le s.ready.ratio_fit s.ready.exponential

def main (_s : Prepared σ k a h) (H : Left t N k) : Family (σ.labels m) t (σ.side m) k a :=
  target a h H (Nat.div_le_self _ _)

include s in
theorem modulus (p : Plan.Sample t) :
    bits t ≤ p.val^2 ∧ p.val^2 ≤ bits t ^ 12 ∧ (p.val^2).Coprime t :=
  sample_modulus s.ready.bits_large p.property

def aux (p : Plan.Sample t) :
    Family (σ.labels m) (positiveLift (p.val^2) t) (σ.side m) k a :=
  (s.main H).lift (Nat.add_pos_left h.1.1 _) H.1.1
    ((Nat.succ_pos _).trans_le (s.modulus p).1) (s.modulus p).2.2

theorem center :
    OrdinaryTarget ((s.main H).rows (σ.labels (k*a))) (σ.side m) (σ.side (k*a)) σ.e
      σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D σ.a t := by
  rw [s.side, s.labels]
  exact ordinary_target h H s.window σ.weight σ.window_target σ.window_weight
    s.lower.le s.ready.budget σ.target_degree s.digits

theorem helper (p : Plan.Sample t) :
    OrdinaryHelper ((s.main H).rows (σ.labels (k*a))) ((s.aux H p).rows (σ.labels (k*a)))
      (σ.side m) (σ.side (k*a)) σ.e σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D
      σ.helper t (p.val^2) := by
  rw [s.side, s.labels]
  obtain ⟨hlo,hhi,hc⟩ := s.modulus p
  exact ordinary_helper h H s.window.le s.positive σ.weight hlo hc s.ready.budget
    ((Nat.pow_le_pow_right (helperBase_pos _ _ _) (Nat.le_succ _)).trans (s.base hhi))

theorem main_cap (hA : Signs A) (i : Label σ m (k*a)) (j : Channels σ) :
    ((s.main H).signs _ A i j).natAbs ≤ 2^(depth t σ.v) := by
  have hc := target_cost h H s.window s.positive ((by decide : 3 ≤ 900).trans σ.target_large)
    σ.window_target s.lower s.far s.digits hA s.target_margin (i.1,0) j
  have hx := coordinate_cap (Nat.zero_lt_of_lt s.ready.value_gt_one)
    s.ready.target_fit σ.target_depth hc
  exact (Nat.le_succ _).trans hx.le

theorem aux_cap (hA : Signs A) (p : Plan.Sample t) (i : Label σ m (k*a)) (j : Channels σ) :
    ((s.aux H p).signs _ A i j).natAbs ≤ 2^(depth t σ.inner) := by
  obtain ⟨hlo,hhi,hcop⟩ := s.modulus p
  have hc := (s.main H).helper_cost (Nat.add_pos_left h.1.1 _) H.1.1
    s.positive σ.weight ((Nat.succ_pos _).trans_le hlo) hcop
    (s.large.trans (Nat.le_add_right _ _)) hA s.helper_margin (s.base hhi) (i.1,0) j
  have hx := coordinate_cap (Nat.zero_lt_of_lt s.ready.value_gt_one)
    s.ready.depth_fit σ.helper_depth hc
  exact (Nat.le_succ _).trans hx.le

theorem congruent (A : Channels σ → Inputs a → ℤ) (p : Plan.Sample t)
    (i : Label σ m (k*a)) (j : Channels σ) :
    (s.aux H p).signs _ A i j ≡ (s.main H).signs _ A i j [ZMOD (↑(p.val^2 : ℕ) : ℤ)] :=
  (s.main H).signed_congruent (Nat.add_pos_left h.1.1 _) H.1.1
    ((Nat.succ_pos _).trans_le (s.modulus p).1) (s.modulus p).2.2 (i.1,0) (A j)

def family (s : Prepared σ k a h) (H : Left t N k) (hA : Signs A) : σ.Family t m (k*a) where
  target := (s.main H).rows _
  auxiliary p := (s.aux H p).rows _
  mainShift := (s.main H).signs _ A
  auxShift p := (s.aux H p).signs _ A
  ready := s.ready
  shape := s.shape
  sizes := s.sizes
  center := s.center H
  helper := s.helper H
  main_cap := s.main_cap H hA
  aux_cap := s.aux_cap H hA
  shift_congruent := s.congruent H A

end Prepared
end Singmaster.FixedWide
