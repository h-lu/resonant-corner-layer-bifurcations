module
public import Resonant.Strip.Gap

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}
variable {P : Problem S}


def projectionCoeff (S : Scale) (q : Index) (u : graph S.A) :=
    ⟪vector S.L q,J S.A u⟫_ℂ / (period:ℂ)

def dyad (S : Scale) (y : H) : Op S :=
  (((period:ℂ)⁻¹) • ((innerSL ℂ y).comp (J S.A))).smulRight (dual S y)

def block (S : Scale) (I : Finset Index) : Op S := ∑ q ∈ I, dyad S (vector S.L q)

def adjust (S : Scale) (T : Op S) (a c : ℝ) (I : Finset Index) : Op S :=
  plus S T (-a) + (c:ℂ) • block S I

def amount (S : Scale) (u : graph S.A) (q : Index) := ‖⟪vector S.L q,J S.A u⟫_ℂ‖^2 / period

lemma amount_nonneg (u : graph S.A) (q : Index) : 0 ≤ amount S u q :=
  div_nonneg (sq_nonneg _) positive.le

lemma dyad_apply (y : H) (u : graph S.A) :
    dyad S y u = (⟪y,J S.A u⟫_ℂ / (period:ℂ)) • dual S y := by
  rw [div_eq_inv_mul]
  rfl

lemma dyad_pair (y : H) (u w : graph S.A) :
    ⟪w,dyad S y u⟫_ℂ = (⟪y,J S.A u⟫_ℂ / (period:ℂ)) * ⟪J S.A w,y⟫_ℂ := by
  rw [dyad_apply,inner_scale_right,dual_pair]

lemma dyad_self (q : Index) (u : graph S.A) :
    ⟪u,dyad S (vector S.L q) u⟫_ℂ = (amount S u q:ℂ) := by
  rw [dyad_pair,div_mul_eq_mul_div,amount,Complex.ofReal_div,Complex.ofReal_pow,
    ← inner_conj_symm (J S.A u) (vector S.L q),Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.ofReal_pow]

lemma adjust_self (I : Finset Index) (T : Op S) (a c : ℝ) (u : graph S.A) :
    (⟪u,adjust S T a c I u⟫_ℂ).re =
    (⟪u,T u⟫_ℂ).re + (-a)*‖J S.A u‖^2 + c*(∑ q ∈ I, amount S u q) := by
  simp only [adjust,block,add_apply,smul_apply,sum_apply,inner_add_right,inner_scale_right,
    inner_sum,dyad_self,← Complex.ofReal_sum,← Complex.ofReal_mul,Complex.add_re,
    Complex.ofReal_re,plus_self]



lemma low_sum (S : Scale) (u : graph S.A) (I : Finset Index) :
    HasSum (fun q => if q ∈ I then amount S u q else 0) (∑ q ∈ I, amount S u q) := by
  let f := fun q => if q ∈ I then amount S u q else 0
  have h : HasSum f (∑ q ∈ I, f q) :=
    hasSum_sum_of_ne_finset_zero (fun q hq => by simp [f,hq])
  rw [Finset.sum_congr (s₂ := I) (g := amount S u) rfl (fun q hq => by simp [f,hq])] at h
  exact h

lemma low_bound (S : Scale) (c : ℝ) (hb : 0 < b) :
    ∃ I : Finset Index, ∀ u : graph S.A,
      c * ‖J S.A u‖^2 ≤ c*(∑ q ∈ I, amount S u q) + b*‖u‖^2 := by
  let I := (level_finite S (c/b)).toFinset
  refine ⟨I,fun u => ?_⟩
  refine hasSum_le ?_ ((parseval S.L (J S.A u)).mul_left c)
    (((low_sum S u I).mul_left c).add ((energy_sum S u).mul_left b))
  intro q
  change c * amount S u q ≤ c * (if q ∈ I then amount S u q else 0) +
    b * (level S q * amount S u q)
  split_ifs with hq
  · exact le_add_of_nonneg_right (mul_nonneg hb.le
      (mul_nonneg (zero_le_one.trans (level_ge S q)) (amount_nonneg u q)))
  · have he : c / b ≤ level S q :=
      le_of_not_gt fun h => hq ((level_finite S _).mem_toFinset.mpr h)
    rw [mul_zero,zero_add,← mul_assoc,mul_comm b]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp he) (amount_nonneg _ _)

def Strong (T : Op S) := ∃ c > 0, ∀ u, c * ‖u‖^2 ≤ (⟪u,T u⟫_ℂ).re

lemma Strong.invert {T : Op S} (hT : Strong T) : T.IsInvertible := by
  obtain ⟨c,hc,h⟩ := hT
  apply T.isInvertible_of_coercive hc
  intro u
  have he : (⟪T u,u⟫_ℂ).re = (⟪u,T u⟫_ℂ).re := by
    exact (congrArg Complex.re (inner_conj_symm (T u) u)).symm.trans (Complex.conj_re _)
  exact (h u).trans_eq he.symm

lemma Problem.stabilize (P : Problem S) (a : ℝ) :
    ∃ c > 0, ∃ I, Strong (adjust S P.T a c I) := by
  let c := |P.shift+a|+1
  have hc : 0 < c := by unfold c; positivity
  have h := half_pos P.pos
  obtain ⟨I,hI⟩ := low_bound S c h
  refine ⟨c,hc,I,P.coef/2,h,fun u => ?_⟩
  rw [adjust_self]
  have h₀ : P.shift + a ≤ c := (le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)
  linarith only [P.bound u,hI u,mul_le_mul_of_nonneg_right h₀ (sq_nonneg ‖J S.A u‖)]


end Corner.Meridian
