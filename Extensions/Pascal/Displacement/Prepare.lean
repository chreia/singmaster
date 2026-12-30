module

public import Pascal.Displacement.PrepareHeight
public import Pascal.Products.Scheduled

/-!
# Preparation for a fixed displacement schedule

The coordinate exponent and the lower bound on the displacement are
separate. The former controls the simulation heights. The latter can
include any further threshold on the binary length.
-/

@[expose] public section

namespace Singmaster.Displacement

open Products

variable {a b x y A B q t : ℕ} {σ : Plan}

structure Prepared (σ : Plan) (_h : Directions.Shift a b x y) : Prop where
  ready : σ.Ready (W a b y)
  frame : Frame a b x ((a+b)/(σ.r-2)) σ.r
  window_target : 7*σ.a ≤ σ.r
  window_weight : 6*σ.e ≤ σ.r
  side_bits : a+b+3*((a+b)/(σ.r-2)) ≤ bits (W a b y)
  margin : ∀ {q : ℕ}, q ≤ bits (W a b y)^12 →
    (5*helperBase (a+b+3*((a+b)/(σ.r-2))) q σ.e)^σ.helper ≤ W a b y

private theorem base_step {M w : ℕ} (hM : 4 ≤ M) (hw : 0 < w) (q : ℕ) :
    5*helperBase M q w ≤ helperBase (M+1) q w := by
  have h₁ : 5 ≤ (M+1+q^2+1)^w :=
    (show 5 ≤ M+1+q^2+1 by omega).trans (Nat.le_self_pow hw.ne' _)
  have h₂ : helperBase M q w ≤ (M+1+q^2+1)^(M*w) := Nat.pow_le_pow_left (by omega) _
  exact (Nat.mul_le_mul h₁ h₂).trans_eq (by rw [← pow_add,helperBase,Nat.succ_mul,Nat.add_comm w])

theorem prepare (h : Directions.Shift a b x y)
    (h₁ : 7*σ.a ≤ σ.r) (h₂ : 6*σ.e ≤ σ.r) (hd : σ.r ≤ a+b)
    (ha : σ.r ≤ A) (hp : 5*(helperExponent 12 σ.e σ.helper)^2 ≤ A)
    (hf : (a+b)^A ≤ x) (hr : σ.Ready (W a b y)) :
    Prepared σ h := by
  have hx := σ.target_large
  have hr' : 5 ≤ σ.r := by omega
  have hd' : 4 ≤ a+b := by omega
  have hd₀ : 0 < a+b := by omega
  have hfar : 4^σ.r ≤ x :=
    (Nat.pow_le_pow_left hd' _).trans ((Nat.pow_le_pow_right hd₀ ha).trans hf)
  have h₃ : 3*(a+b) ≤ x := by
    apply le_trans _ ((Nat.pow_le_pow_right hd₀ (show 2 ≤ A by omega)).trans hf)
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  have f := frame_of_div hr' hd hfar h₃
  have he : 4*((a+b)/(σ.r-2)) ≤ a+b := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left _ (show 4 ≤ σ.r-2 by omega)).trans f.extra
  have he₀ := f.positive
  have hy : a+b ≤ y := by have := h.range.2; omega
  have hb := bits_W_lower a b (hd'.trans hy)
  exact ⟨hr,f,h₁,h₂,by omega,fun hq =>
    (Nat.pow_le_pow_left (base_step (by omega) σ.weight _) _).trans
      (helper_height hd' hy (by omega) hq hp (hf.trans h.range.2))⟩

def powerFloor (σ : Plan) := max σ.r (5*(helperExponent 12 σ.e σ.helper)^2)

def heightFloor (σ : Plan) :=
  max 24 (max (4^(σ.n+σ.j+1)) (max (4^σ.inner)
    (max σ.ratio (max (expThreshold 84) (max (expThreshold (12*4^σ.inner))
      (400*(σ.m+1)))))))

def threshold (σ : Plan) (B : ℕ) := max σ.r (max B (heightFloor σ))

theorem ready_of_bits (hb : heightFloor σ ≤ bits t) : σ.Ready t := by
  simp only [heightFloor,max_le_iff] at hb
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hb
  have h := bits_le_height t
  exact ⟨h₀,heightIndex_ge h₁,heightIndex_ge h₂,h₃.trans h,h₄.trans h,
    h₅.trans h,h₆.trans h⟩

theorem prepare_large (h : Directions.Shift a b x y)
    (h₁ : 7*σ.a ≤ σ.r) (h₂ : 6*σ.e ≤ σ.r)
    (hd : threshold σ B ≤ a+b) (hf : (a+b)^(powerFloor σ) ≤ x) :
    B ≤ bits (W a b y) ∧ Prepared σ h := by
  simp only [threshold,max_le_iff] at hd
  obtain ⟨hr,hB,hH⟩ := hd
  have ha : σ.r ≤ powerFloor σ := le_max_left _ _
  have hx := σ.target_large
  have hy : 4 ≤ y := by
    have h₃ := (Nat.le_self_pow (by omega : powerFloor σ ≠ 0) (a+b)).trans (hf.trans h.range.2)
    omega
  have hl : a+b ≤ bits (W a b y) := by have := bits_W_lower a b hy; omega
  exact ⟨hB.trans hl,prepare h h₁ h₂ hr ha (le_max_right _ _) hf
    (ready_of_bits (hH.trans hl))⟩

namespace Prepared

variable {h : Directions.Shift a b x y} (s : Prepared σ h)

include s

theorem base (hq : q ≤ bits (W a b y)^12) :
    helperBase (a+b+3*((a+b)/(σ.r-2))) q σ.e ^ σ.helper ≤ W a b y :=
  (Nat.pow_le_pow_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 5)) _).trans (s.margin hq)

theorem modulus (p : Plan.Sample (W a b y)) :
    bits (W a b y) ≤ p.val^2 ∧ p.val^2 ≤ bits (W a b y)^12 ∧
      (p.val^2).Coprime (W a b y) :=
  sample_modulus s.ready.bits_large p.property

theorem labels_le : (a+b)/(σ.r-2)+1 ≤ a+b+3*((a+b)/(σ.r-2)) := by
  have := s.frame.positive
  omega

theorem shape :
    let e := (a+b)/(σ.r-2)
    let M := a+b+3*e
    let t := W a b y
    OrdinaryShape (e+1) (e+1) M M σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D σ.ratio := by
  have hr : 3 ≤ σ.r := by have := s.frame.large; omega
  have hk : 0 < a+b+2*((a+b)/(σ.r-2)) := by have := s.frame.positive; omega
  have ho := ordinary_shape hk hk (show 0 < σ.r by omega) σ.weight
    s.ready.budget s.ready.schedule.jet_window
  rw [index_side (a+b) hr,index_div (a+b) hr] at ho
  exact ho

theorem sizes :
    let e := (a+b)/(σ.r-2)
    let M := a+b+3*e
    let t := W a b y
    AlphabetSizes (e+1) (e+1) M M σ.e σ.blocks
      (σ.power t) (σ.jet t) σ.C σ.D (dataHeight t) := by
  have hl := (s.labels_le.trans s.side_bits).trans (bits_le_height _)
  exact s.shape.sizes hl hl s.ready.jet_le s.ready.ratio_fit s.ready.exponential

theorem center :
    let e := (a+b)/(σ.r-2)
    let M := a+b+3*e
    let t := W a b y
    OrdinaryTarget (ordinary ℤ (target a b x y e)) M M σ.e σ.blocks σ.errors
      (σ.power t) (σ.jet t) σ.C σ.D σ.a t :=
  Displacement.ordinary_target h s.frame σ.weight s.window_target s.window_weight
    s.ready.budget σ.target_degree

theorem helper (p : Plan.Sample (W a b y)) :
    let e := (a+b)/(σ.r-2)
    let M := a+b+3*e
    let t := W a b y
    OrdinaryHelper (ordinary ℤ (target a b x y e)) (ordinary ℤ (auxiliary a b x y e (p.val^2)))
      M M σ.e σ.blocks σ.errors (σ.power t) (σ.jet t) σ.C σ.D σ.helper t (p.val^2) := by
  obtain ⟨hl,hu,hc⟩ := s.modulus p
  exact Displacement.ordinary_helper h s.frame σ.weight ((by decide : 16 ≤ 24).trans
    (s.ready.bits_large.trans hl)) (s.side_bits.trans hl) hc s.ready.budget (s.base hu)

theorem target_valid :
    let e := (a+b)/(σ.r-2)
    Valid a b e (target a b x y e) :=
  Displacement.target_valid h s.frame.le s.frame.ample

theorem auxiliary_valid (p : Plan.Sample (W a b y)) :
    let e := (a+b)/(σ.r-2)
    Valid a b e (auxiliary a b x y e (p.val^2)) :=
  Displacement.auxiliary_valid a b x y ((s.labels_le.trans s.side_bits).trans (s.modulus p).1)

end Prepared
end Singmaster.Displacement
