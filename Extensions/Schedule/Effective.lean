module

public import Pascal.Final.Data
public import Pascal.Uniform

/-!
# A finite sparse criterion and a quadratic height estimate

These lemmas have no asymptotic thresholds. The last counting step takes
a bound on the finite interior set as a separate input.
-/

@[expose] public section

namespace Singmaster.Effective

open Products Prices Graph Decoder Final

variable {n m p q d t N M A B b e : ℕ}

theorem quadratic (hn : 5 ≤ n) : n * (n+1) ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [pow_succ]
    exact le_trans (show (n+1)*(n+1+1) ≤ n*(n+1)*2 by nlinarith)
      (Nat.mul_le_mul_right _ ih)

theorem power_cap (h : 5*p^2 ≤ n) : (n+1)^p ≤ 2^n := by
  rcases Nat.eq_zero_or_pos p with rfl|hp
  · rw [pow_zero]
    exact Nat.one_le_pow _ _ (by decide)
  let u := n / p
  have hu : 5*p ≤ u := (Nat.le_div_iff_mul_le hp).mpr
    (by rw [mul_assoc, ← pow_two]; exact h)
  have hn : n+1 ≤ (u+1)*p := Nat.lt_mul_div_succ n hp |>.trans_eq (Nat.mul_comm _ _)
  have he : n+1 ≤ 2^u := by
    apply le_trans hn
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (show p ≤ u by omega)).trans (quadratic (by omega))
  apply (Nat.pow_le_pow_left he p).trans
  rw [← Nat.pow_mul]
  exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n p)

theorem sample_cap (hb : 24 ≤ bits t) (hs : p ∈ samplePrimes t)
    (hd : d ≤ heightIndex t) (h : 5 * (12*4^d)^2 ≤ dataHeight t) :
    p^2 ≤ 2^(depth t d) := by
  apply (sample_modulus hb hs).2.1.trans
  apply (Nat.pow_le_pow_left ((bits_le_height t).trans (Nat.le_succ _)) 12).trans
  apply (Nat.pow_le_pow_iff_left (pow_ne_zero d (by decide : 4 ≠ 0))).mp
  rw [← Nat.pow_mul, ← Nat.pow_mul, depth_mul hd]
  exact power_cap h

theorem bit_power (h : Left t n m) (hm : 2 ≤ m)
    (hp : 5*(2*p)^2 ≤ B) (hf : m^B ≤ n) :
    bits t ^ p ≤ n := by
  have hn := h.1.1.trans h.1.2.1
  have hl : B ≤ Nat.log2 n := (Nat.le_log2 hn.ne').mpr
    ((Nat.pow_le_pow_left hm _).trans hf)
  have hq : 2*p ≤ B := (Nat.le_self_pow (by decide : 2 ≠ 0) (2*p)).trans
    ((Nat.le_mul_of_pos_left _ (show 0 < 5 by decide)).trans hp)
  have h₁ : m^(2*p) ≤ n := (Nat.pow_le_pow_right h.1.1 hq).trans hf
  have h₂ : bits n ^ (2*p) ≤ n :=
    (power_cap (hp.trans hl)).trans ((Nat.le_log2 hn.ne').mp le_rfl)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  rw [pow_right_comm, ← Nat.pow_mul]
  apply (Nat.pow_le_pow_left (bits_choose_le h) _).trans
  rw [Nat.mul_pow, sq n]
  exact Nat.mul_le_mul h₁ h₂

variable {σ : Plan} {j g : ℕ} {τ W K : ℝ}

theorem prepare (h : Left t n m) (h' : Left t N M) (hmm : m ≤ M)
    (hm : 4 ≤ m) (hr : σ.r ≤ m) (hb : 2*σ.r ≤ B)
    (hp : 5*(2*helperExponent 12 σ.e σ.helper)^2 ≤ B)
    (hf : m^B ≤ n) (hf' : M^B ≤ N) (s : σ.Ready t) :
    σ.Prepared h h' := by
  have hr₂ : 2 ≤ σ.r := by
    have := σ.window_weight
    have := σ.weight
    omega
  have w := Window.of_far (by omega : 0 < σ.r) hm hr
    ((Nat.pow_le_pow_right h.1.1 hb).trans hf)
  have w' := Window.of_far (by omega : 0 < σ.r) (hm.trans hmm) (hr.trans hmm)
    ((Nat.pow_le_pow_right h'.1.1 hb).trans hf')
  have hMN : m + m/σ.r ≤ M + M/σ.r := Nat.add_le_add hmm (Nat.div_le_div_right hmm)
  refine ⟨s,hMN,ordinary_shape h.1.1 h'.1.1 w.pos σ.weight s.budget s.schedule.jet_window,
    ordinary_target h h' w w' σ.weight σ.window_target σ.window_weight s.budget σ.target_degree,?_⟩
  intro q hlo hq hc
  apply ordinary_helper h h' _ _ σ.weight hlo hc s.budget
  have hR : max (m+m/σ.r) (M+M/σ.r) ≤ 2*M := by
    rw [max_eq_right hMN]
    have := Nat.div_le_self M σ.r
    omega
  apply w'.helperBase_le h' hr₂ hR
  apply (Nat.pow_le_pow_left (modulus_bound h' (hr₂.trans w'.long) hR hq) _).trans
  rw [← Nat.pow_mul]
  exact bit_power h' (by omega) hp hf'



variable {D U I : ℕ}

def Windows (B D U : ℕ) : Prop :=
  ∀ {t n m N M : ℕ} (h : Left t n m) (h' : Left t N M), B ≤ m → m < M →
    (¬ ∃ w, NearLine B M n N w) → WindowPairs D U h h'

open Pair Contact.Elimination

theorem known_windows (hb : 1000 ≤ B) (hbb : 2500*contactBudget ≤ B)
    (hd : 6*contactBudget+6 ≤ D) :
    Windows B D (totalBudget contactBudget D) := by
  intro t n m N M h h' hm hmm hf
  apply windowPairs_of_far h h' (hb.trans hm) (hbb.trans (hm.trans hmm.le)) _ hd
  rintro ⟨w,hw⟩
  exact hf ⟨w,hw.mono ((Nat.mul_le_mul_right _ (by decide : 200 ≤ 2500)).trans hbb)⟩

structure Bounds (σ : Plan) (j g B : ℕ) : Prop where
  large : 5 ≤ B
  windows : 2*σ.r ≤ B
  coordinates : 5*(2*helperExponent 12 σ.e σ.helper)^2 ≤ B
  heights : ∀ t : ℕ, B ≤ bits t → σ.Ready t
  bank : σ.bankThreshold j g ≤ B
  expense : σ.expenseFloor ≤ B

theorem lines (hc : Compatible σ D U) (hi : Windows B D U) (z : Tuned σ j g τ W K)
    (hbad : Contradiction σ.D g τ W K) (hb : Bounds σ j g B)
    (h : Left t n m) (h' : Left t N M) (hm : B ≤ m) (hmm : m < M)
    (hf : m^B < n) (hf' : M^B < N) : ∃ w, NearLine B M n N w := by
  by_contra hn
  have hl : B ≤ bits t := hm.trans (h.index_le_log2.trans (Nat.le_succ _))
  have ready := hb.heights t hl
  have h₁ := hb.large
  have h₂ := hb.windows
  have pre := prepare h h' hmm.le (by omega) (by omega) hb.windows hb.coordinates
    hf.le hf'.le ready
  exact hbad (h := h) (h' := h') (j := j) rfl
    ⟨z,hmm,pre,z.bank pre (hb.bank.trans hl), hb.expense.trans hl,
      hc.available ready (hi h h' hm hmm hn) hmm.le⟩

theorem count (hc : Compatible σ D U) (hi : Windows B D U) (z : Tuned σ j g τ W K)
    (hbad : Contradiction σ.D g τ W K) (hb : Bounds σ j g B)
    (interior : ((leftPairs t).filter fun p => p.1 ≤ p.2^B).card ≤ I) :
    (countedPairs t).ncard ≤ 2*(B+I+(B+1)^2) :=
  (solutions_ncard_le t).trans (Nat.mul_le_mul_left 2
    ((left_card_cover t B).trans (Nat.add_le_add (Nat.add_le_add_left interior _)
      (sparse_card_le t B hb.large (lines hc hi z hbad hb)))))



/-- All height conditions from the unchanged ordinary schedule. -/
def heightFloor (σ : Plan) : ℕ :=
  max 24 (max (4^(σ.n+σ.j+1)) (max (4^σ.inner)
    (max σ.ratio (max (expThreshold 84) (max (expThreshold (12*4^σ.inner))
      (400*(σ.m+1)))))))

theorem ready_native (hb : heightFloor σ ≤ bits t) : σ.Ready t := by
  simp only [heightFloor,max_le_iff] at hb
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hb
  have h := bits_le_height t
  exact ⟨h₀,heightIndex_ge h₁,heightIndex_ge h₂,h₃.trans h,h₄.trans h,
    h₅.trans h,h₆.trans h⟩

/-- The full finite bound with the original contact and rank estimates. -/
def nativeFloor (σ : Plan) (j g : ℕ) : ℕ :=
  max 1000 (max (2500*contactBudget)
    (max (2*σ.r) (max (5*(2*helperExponent 12 σ.e σ.helper)^2)
      (max (heightFloor σ) (max (σ.bankThreshold j g) σ.expenseFloor)))))

theorem count_native (hc : Compatible σ D (totalBudget contactBudget D))
    (hd : 6*contactBudget+6 ≤ D) (z : Tuned σ j g τ W K)
    (hbad : Contradiction σ.D g τ W K) (hb : nativeFloor σ j g ≤ B)
    (interior : ((leftPairs t).filter fun p => p.1 ≤ p.2^B).card ≤ I) :
    (countedPairs t).ncard ≤ 2*(B+I+(B+1)^2) := by
  simp only [nativeFloor,max_le_iff] at hb
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := hb
  exact count hc (known_windows h₀ h₁ hd) z hbad
    ⟨by omega,h₂,h₃,fun _ hh => ready_native (h₄.trans hh),h₅,h₆⟩ interior


end Singmaster.Effective
