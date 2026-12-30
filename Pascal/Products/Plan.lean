module

public import Pascal.Products.FixedSizes
public import Pascal.Products.TransportCosts

/-!
# Choice of the fixed ordinary parameters

The window depends on the target depth, degree constants and row
weight. Neither the word length nor the extra helper depth enters its
definition. All large-height conditions are absorbed by one threshold
on the smaller width and the two separation exponents.
-/

@[expose] public section

namespace Singmaster.Products

/-- The three dyadic exponents are indexed by n, j and d, respectively.
The target depth is v and the gap between the transport scales is R. -/
structure Plan where
  D : ℕ
  C : ℕ
  e : ℕ
  n : ℕ
  j : ℕ
  d : ℕ
  v : ℕ
  R : ℕ
  m : ℕ
  divisor_nine : 9 ≤ D
  weight : 0 < e
  order : 80*(C+25) ≤ 4^j
  error : max (20*C) (270*D) ≤ 157*4^d
  count : d ≤ n

namespace Plan

variable (σ : Plan) {t n n' m m' B : ℕ}

theorem divisor : 0 < σ.D := (by decide : 0 < 9).trans_le σ.divisor_nine

def blocks := 4^σ.n
def P := 4^σ.j
def Q := 4^σ.d
def errors := σ.blocks/σ.Q
def power (t : ℕ) := dataHeight t/σ.blocks
def jet (t : ℕ) := σ.power t/σ.P
def a := max 900 (max (6*σ.D) (4^σ.v))
def r := max (8*σ.a+2) (8*σ.e+2)
def inner := σ.v + 2*σ.R
def helper := max (100*σ.m*(σ.D+σ.C+12)) (4^σ.inner)
def ratio := rowConstant σ.r σ.e σ.blocks σ.C σ.D σ.P
def ratioBits := bits (rowConstant σ.r σ.e 1 σ.C σ.D σ.P) + 8*σ.n

theorem ratio_le : σ.ratio ≤ 2^σ.ratioBits := rowConstant_bits _ _ _ _ _ _

theorem ratio_pos : 0 < σ.ratio :=
  rowConstant_pos _ σ.weight (Nat.pow_pos (by decide : 0 < 4)) _ _
    (Nat.pow_pos (by decide : 0 < 4))

theorem target_large : 900 ≤ σ.a := le_max_left _ _
theorem target_degree : 6*σ.D ≤ σ.a := (le_max_left _ _).trans (le_max_right _ _)
theorem target_depth : 4^σ.v ≤ σ.a := (le_max_right _ _).trans (le_max_right _ _)
theorem helper_large : 100*σ.m*(σ.D+σ.C+12) ≤ σ.helper := le_max_left _ _
theorem helper_depth : 4^σ.inner ≤ σ.helper := le_max_right _ _
theorem helper_pos : 0 < σ.helper := (Nat.pow_pos (by decide : 0 < 4)).trans_le σ.helper_depth
theorem window_target : 2*σ.a+1 ≤ σ.r :=
  Nat.le_trans (by omega : 2*σ.a+1 ≤ 8*σ.a+2) (le_max_left _ _)
theorem window_weight : 2*σ.e+1 ≤ σ.r :=
  Nat.le_trans (by omega : 2*σ.e+1 ≤ 8*σ.e+2) (le_max_right _ _)

structure Ready (t : ℕ) : Prop where
  bits_large : 24 ≤ bits t
  blocks_fit : σ.n+σ.j+1 ≤ heightIndex t
  depth_fit : σ.inner ≤ heightIndex t
  ratio_fit : σ.ratio ≤ dataHeight t
  exponential : expThreshold 84 ≤ dataHeight t
  modulus : expThreshold (12*4^σ.inner) ≤ dataHeight t
  word : 400*(σ.m+1) ≤ dataHeight t

/-- An arbitrary application-specific lower bound B is permitted. -/
def threshold (B : ℕ) :=
  max (ordinaryThreshold σ.r 12 σ.e σ.helper)
    (max B (max 24 (max (4^(σ.n+σ.j+1)) (max (4^σ.inner)
      (max σ.ratio (max (expThreshold 84) (max (expThreshold (12*4^σ.inner))
        (400*(σ.m+1)))))))))

theorem threshold_le (h : Left t n m) (hm : σ.threshold B ≤ m) :
    ordinaryThreshold σ.r 12 σ.e σ.helper ≤ m ∧ B ≤ bits t ∧ σ.Ready t := by
  simp only [threshold, max_le_iff] at hm
  obtain ⟨ho,hB,hb,hn,hv,hr,he,hq,hw⟩ := hm
  have h₁ : m ≤ bits t := h.index_le_log2.trans (Nat.le_succ _)
  have h₂ : m ≤ dataHeight t := h₁.trans (bits_le_height _)
  exact ⟨ho,hB.trans h₁,hb.trans h₁,heightIndex_ge (hn.trans h₁),
    heightIndex_ge (hv.trans h₁),hr.trans h₂,he.trans h₂,hq.trans h₂,hw.trans h₂⟩

variable {σ}

theorem Ready.schedule (h : σ.Ready t) :
    BlockSchedule (dataHeight t) σ.blocks σ.P σ.Q σ.C σ.D :=
  dyadic_schedule σ.divisor_nine σ.order σ.error σ.count ((Nat.le_succ _).trans h.blocks_fit)

theorem Ready.budget (h : σ.Ready t) :
    Majority.Budget σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D := h.schedule.budget

theorem Ready.total (h : σ.Ready t) : σ.blocks * σ.power t = dataHeight t := h.schedule.total

theorem Ready.jet_le (h : σ.Ready t) : σ.jet t + 1 ≤ dataHeight t :=
  (Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans h.schedule.order_le

theorem Ready.target_fit (h : σ.Ready t) : σ.v ≤ heightIndex t :=
  (Nat.le_add_right _ _).trans h.depth_fit

theorem Ready.sample_le (h : σ.Ready t) {p : ℕ} (hp : p ∈ samplePrimes t) :
    p^2 ≤ 2^(depth t σ.inner) := sample_cap h.bits_large hp h.depth_fit h.modulus

end Plan

end Singmaster.Products
